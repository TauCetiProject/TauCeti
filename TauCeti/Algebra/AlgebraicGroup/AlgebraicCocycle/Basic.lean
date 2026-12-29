/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.Cocharacter
public import TauCeti.GroupTheory.CrossedCocycle.Basic
public import Mathlib.GroupTheory.GroupExtension.Defs
import TauCeti.Algebra.Bialgebra.Hom.Convolution
import TauCeti.Algebra.Bialgebra.Tensor.Product
import TauCeti.GroupTheory.CrossedCocycle.Inflation
import TauCeti.GroupTheory.GroupExtension.Basic

/-!
# Algebraic 1-cocycles

Let `L/k` be a field extension and let `1 → Lˣ → W → Gal(L/k) → 1` be an extension of groups, such
as the Weil group of `ℝ` for `ℂ/ℝ`. Let `W` act on the points `G(L)` of an affine group `G` over
`k` through `Gal(L/k)`. Following Kottwitz, an **algebraic 1-cocycle** of `W` in `G(L)` is a pair
`(ν, x)` of a cocharacter `ν : 𝔾ₘ → G_L` and a 1-cocycle `x` of `W` in `G(L)` such that

* `x(z) = ν(z)` for `z ∈ Lˣ`;
* `Ad(x(w)) ∘ σ(ν) = ν` if `w ∈ W` maps to `σ ∈ Gal(L/k)`.

The cocharacter `ν` is the **Newton point** of `(ν, x)`. The group `G(L)` acts on the algebraic
1-cocycles by `g • (ν, x) = (g ν g⁻¹, w ↦ g x(w) w(g)⁻¹)`.

If `L` is an infinite field, then `ν` is determined by `x`. If moreover `W` acts on `Lˣ` by
conjugation as `Gal(L/k)` does, then the second condition follows from the first. So an algebraic
1-cocycle is then a 1-cocycle whose restriction to `Lˣ` is algebraic. The first condition cannot be
omitted: it is what makes `x` algebraic.

## Main definitions

* `TauCeti.AlgebraicCocycle S H`: the algebraic 1-cocycles of an extension `S` of `Gal(L/k)` by
  `Lˣ` in the affine group with coordinate Hopf algebra `H`, with the action of `G(L)`.
* `TauCeti.AlgebraicCocycle.ofCrossedCocycle`: the algebraic 1-cocycle of a 1-cocycle whose
  restriction to `Lˣ` is given by a cocharacter.
* `TauCeti.AlgebraicCocycle.ofCocharacter`: for trivial `Gal(L/k)`, the algebraic 1-cocycle of a
  cocharacter.
* `TauCeti.AlgebraicCocycle.map`: functoriality in `G`.
* `TauCeti.AlgebraicCocycle.inflate`: a 1-cocycle of `Gal(L/k)` as an algebraic 1-cocycle.

## Main results

* `TauCeti.AlgebraicCocycle.toCrossedCocycle_injective`: if `L` is a domain with infinitely many
  units, `(ν, x)` is determined by `x`.
* `TauCeti.AlgebraicCocycle.newtonPoint_bijective`: if `Gal(L/k)` is trivial, `(ν, x)` is the same
  as `ν`.
* `TauCeti.AlgebraicCocycle.mem_range_inflate_iff`: the algebraic 1-cocycles that come from
  `Gal(L/k)` are those with trivial Newton point.

## References

* R. E. Kottwitz, *B(G) for all local and global fields*, arXiv:1401.5728 (2014), §2.2
  for the extensions, §2.3 for the algebraic 1-cocycles and §2.4 for the action of `G(L)`.
-/

public section

open TauCeti.GaloisPoints
open scoped TensorProduct

namespace TauCeti

variable {k L W : Type*} [CommSemiring k] [CommSemiring L] [Algebra k L] [Group W]

/-- An **algebraic 1-cocycle** of an extension `1 → Lˣ → W → Gal(L/k) → 1` in the points `G(L)` of
the affine group `G` over `k` with coordinate Hopf algebra `H`: a cocharacter `ν` of `G_L` and a
1-cocycle `x` of `W` in `G(L)` with `x(z) = ν(z)` for `z ∈ Lˣ`, and `Ad(x(w)) ∘ σ(ν) = ν` if `w`
maps to `σ`. -/
@[ext]
structure AlgebraicCocycle (S : GroupExtension Lˣ W (L ≃ₐ[k] L)) (H : Type*) [CommSemiring H]
    [HopfAlgebra k H] where
  /-- The Newton point `ν : 𝔾ₘ → G_L`. -/
  newtonPoint : L ⊗[k] H →ₐc[L] LaurentPolynomial L
  /-- The 1-cocycle `x` of `W` in `G(L)`. -/
  toCrossedCocycle : CrossedCocycle
    ((MulDistribMulAction.toMulAut (L ≃ₐ[k] L) (GaloisPoints k H L)).comp S.rightHom)
  /-- On `Lˣ` the cocycle is given by the Newton point. -/
  apply_inl (z : Lˣ) : toCrossedCocycle (S.inl z) = ofCocharacter newtonPoint z
  /-- The values of the cocycle conjugate the Galois conjugates of the Newton point to it. -/
  apply_smul_scalarConjCocharacter (w : W) :
    toCrossedCocycle w • newtonPoint.scalarConjCocharacter (S.rightHom w) = newtonPoint

namespace AlgebraicCocycle

variable {S : GroupExtension Lˣ W (L ≃ₐ[k] L)} {H H' : Type*} [CommSemiring H]
  [HopfAlgebra k H] [CommSemiring H'] [HopfAlgebra k H']

attribute [simp] apply_inl apply_smul_scalarConjCocharacter

/-- The cocycle identity `x(v w) = x(v) σ(x(w))`, where `v` maps to `σ`. -/
theorem apply_mul (b : AlgebraicCocycle S H) (v w : W) :
    b.toCrossedCocycle (v * w) =
      b.toCrossedCocycle v * S.rightHom v • b.toCrossedCocycle w :=
  b.toCrossedCocycle.apply_mul v w

section Infinite

variable {L : Type*} [CommRing L] [IsDomain L] [Infinite Lˣ] [Algebra k L]
  {S : GroupExtension Lˣ W (L ≃ₐ[k] L)}

/-- **The Newton point is determined by the cocycle** if `L` is a domain with infinitely many units,
for instance an infinite field. -/
theorem toCrossedCocycle_injective :
    Function.Injective (toCrossedCocycle : AlgebraicCocycle S H → _) := fun b b' h ↦
  AlgebraicCocycle.ext (ofCocharacter_injective <| MonoidHom.ext fun z ↦ by
    rw [← b.apply_inl, h, b'.apply_inl]) h

/-- **A 1-cocycle that is algebraic on `Lˣ` is an algebraic 1-cocycle.** If `L` is a domain with
infinitely many units, for instance an infinite field, and `W` acts on `Lˣ` by conjugation as
`Gal(L/k)` does, the condition `Ad(x(w)) ∘ σ(ν) = ν` holds automatically. -/
def ofCrossedCocycle (hS : ∀ w z, w * S.inl z * w⁻¹ = S.inl (S.rightHom w • z))
    (ν : L ⊗[k] H →ₐc[L] LaurentPolynomial L)
    (x : CrossedCocycle
      ((MulDistribMulAction.toMulAut (L ≃ₐ[k] L) (GaloisPoints k H L)).comp S.rightHom))
    (hx : ∀ z, x (S.inl z) = ofCocharacter ν z) : AlgebraicCocycle S H where
  newtonPoint := ν
  toCrossedCocycle := x
  apply_inl := hx
  apply_smul_scalarConjCocharacter w := smul_scalarConjCocharacter_eq_self_iff.mpr fun z ↦ by
    -- Evaluate `x` on both sides of `w * z = σ(z) * w`, where `w` maps to `σ`.
    have h := congrArg x (mul_inv_eq_iff_eq_mul.mp (hS w z))
    rw [x.apply_mul, x.apply_mul, hx, hx] at h
    simpa using h

variable (hS : ∀ w z, w * S.inl z * w⁻¹ = S.inl (S.rightHom w • z))
  (ν : L ⊗[k] H →ₐc[L] LaurentPolynomial L)
  (x : CrossedCocycle
    ((MulDistribMulAction.toMulAut (L ≃ₐ[k] L) (GaloisPoints k H L)).comp S.rightHom))
  (hx : ∀ z, x (S.inl z) = ofCocharacter ν z)

@[simp]
theorem newtonPoint_ofCrossedCocycle : (ofCrossedCocycle hS ν x hx).newtonPoint = ν :=
  (rfl)

@[simp]
theorem toCrossedCocycle_ofCrossedCocycle : (ofCrossedCocycle hS ν x hx).toCrossedCocycle = x :=
  (rfl)

end Infinite

section TrivialGalois

variable [Subsingleton (L ≃ₐ[k] L)]

/-- If `Gal(L/k)` is trivial, for instance if `L = k`, then `W = Lˣ`, and a cocharacter `ν` gives
the algebraic 1-cocycle `(ν, x)` with `x(z) = ν(z)`. -/
protected noncomputable def ofCocharacter (ν : L ⊗[k] H →ₐc[L] LaurentPolynomial L) :
    AlgebraicCocycle S H :=
  let e : Lˣ ≃* W := MulEquiv.ofBijective S.inl ⟨S.inl_injective, S.inl_surjective⟩
  have he (z : Lˣ) : e.symm (S.inl z) = z :=
    e.symm_apply_eq.mpr (MulEquiv.ofBijective_apply S.inl _ z).symm
  have h₁ (w : W) : S.rightHom w = 1 := Subsingleton.elim _ _
  have hν (v w : W) : ((MulDistribMulAction.toMulAut (L ≃ₐ[k] L) (GaloisPoints k H L)).comp
      S.rightHom) v (((ofCocharacter ν).comp e.symm.toMonoidHom) w) =
        ((ofCocharacter ν).comp e.symm.toMonoidHom) w := by simp [h₁]
  { newtonPoint := ν
    toCrossedCocycle := .ofMonoidHom _ hν
    apply_inl z := by
      rw [CrossedCocycle.ofMonoidHom_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, he]
    apply_smul_scalarConjCocharacter w := by
      rw [CrossedCocycle.ofMonoidHom_apply, h₁, BialgHom.scalarConjCocharacter_one]
      exact ofCocharacter_smul_self ν _ }

@[simp]
theorem newtonPoint_ofCocharacter (ν : L ⊗[k] H →ₐc[L] LaurentPolynomial L) :
    (AlgebraicCocycle.ofCocharacter ν : AlgebraicCocycle S H).newtonPoint = ν :=
  (rfl)

/-- **Algebraic 1-cocycles for a trivial Galois group.** If `Gal(L/k)` is trivial, for instance if
`L = k`, then `W = Lˣ` and an algebraic 1-cocycle is the same as its Newton point. The inverse is
`TauCeti.AlgebraicCocycle.ofCocharacter`. -/
theorem newtonPoint_bijective :
    Function.Bijective (newtonPoint : AlgebraicCocycle S H → _) := by
  refine ⟨fun b b' h ↦ AlgebraicCocycle.ext h (CrossedCocycle.ext fun w ↦ ?_),
    fun ν ↦ ⟨.ofCocharacter ν, newtonPoint_ofCocharacter ν⟩⟩
  obtain ⟨z, rfl⟩ := S.inl_surjective w
  rw [b.apply_inl, b'.apply_inl, h]

end TrivialGalois

/-! ### The action of `G(L)` -/

/-- The point `g ∈ G(L)` sends `(ν, x)` to `(g ν g⁻¹, w ↦ g x(w) w(g)⁻¹)`. -/
noncomputable instance : SMul (GaloisPoints k H L) (AlgebraicCocycle S H) where
  smul g b :=
    { newtonPoint := g • b.newtonPoint
      toCrossedCocycle := g • b.toCrossedCocycle
      apply_inl z := by simp
      apply_smul_scalarConjCocharacter w := by
        simp [scalarConjCocharacter_smul, mul_smul] }

@[simp]
theorem newtonPoint_smul (g : GaloisPoints k H L) (b : AlgebraicCocycle S H) :
    (g • b).newtonPoint = g • b.newtonPoint :=
  (rfl)

@[simp]
theorem toCrossedCocycle_smul (g : GaloisPoints k H L) (b : AlgebraicCocycle S H) :
    (g • b).toCrossedCocycle = g • b.toCrossedCocycle :=
  (rfl)

noncomputable instance : MulAction (GaloisPoints k H L) (AlgebraicCocycle S H) where
  one_smul _ := AlgebraicCocycle.ext (one_smul ..) (one_smul ..)
  mul_smul _ _ _ := AlgebraicCocycle.ext (mul_smul ..) (mul_smul ..)

/-! ### Functoriality -/

/-- The image `(f ∘ ν, f ∘ x)` of an algebraic 1-cocycle under a homomorphism `f : G → G'` over `k`,
given by its coordinate map `φ`. -/
noncomputable def map (φ : H' →ₐc[k] H) (b : AlgebraicCocycle S H) : AlgebraicCocycle S H' where
  newtonPoint := b.newtonPoint.comp (Bialgebra.TensorProduct.map (BialgHom.id L L) φ)
  toCrossedCocycle := b.toCrossedCocycle.map (GaloisPoints.map L φ).toMonoidHom
    fun w g ↦ GaloisPoints.map_smul φ (S.rightHom w) g
  apply_inl z := by simp
  apply_smul_scalarConjCocharacter w := by
    rw [BialgHom.scalarConjCocharacter_comp, BialgHom.scalarConj_baseChange]
    simp [← smul_cocharacter_comp]

@[simp]
theorem newtonPoint_map (φ : H' →ₐc[k] H) (b : AlgebraicCocycle S H) :
    (b.map φ).newtonPoint = b.newtonPoint.comp (Bialgebra.TensorProduct.map (BialgHom.id L L) φ) :=
  (rfl)

@[simp]
theorem toCrossedCocycle_map_apply (φ : H' →ₐc[k] H) (b : AlgebraicCocycle S H) (w : W) :
    (b.map φ).toCrossedCocycle w = GaloisPoints.map L φ (b.toCrossedCocycle w) := by
  simp [map]

variable (S H) in
@[simp]
theorem map_id : (map (BialgHom.id k H) : AlgebraicCocycle S H → _) = id := by
  refine funext fun b ↦ AlgebraicCocycle.ext ?_ (CrossedCocycle.ext fun w ↦ by simp)
  rw [newtonPoint_map, TauCeti.Bialgebra.TensorProduct.map_id, BialgHom.comp_id, id_eq]

@[simp]
theorem map_comp {H'' : Type*} [CommSemiring H''] [HopfAlgebra k H''] (φ : H' →ₐc[k] H)
    (ψ : H'' →ₐc[k] H') (b : AlgebraicCocycle S H) : b.map (φ.comp ψ) = (b.map φ).map ψ := by
  refine AlgebraicCocycle.ext ?_ (CrossedCocycle.ext fun w ↦ by simp [GaloisPoints.map_comp])
  simp only [newtonPoint_map, TauCeti.Bialgebra.TensorProduct.map_id_comp, BialgHom.comp_assoc]

/-- Functoriality is equivariant: `f(g • b) = f(g) • f(b)`. -/
@[simp]
theorem map_smul (φ : H' →ₐc[k] H) (g : GaloisPoints k H L) (b : AlgebraicCocycle S H) :
    (g • b).map φ = GaloisPoints.map L φ g • b.map φ :=
  AlgebraicCocycle.ext (by simp [smul_cocharacter_comp]) (CrossedCocycle.ext fun w ↦ by simp)

/-! ### Inflation from the Galois group -/

variable (S) in
/-- **Inflation**: a 1-cocycle of `Gal(L/k)` in `G(L)` gives an algebraic 1-cocycle of `W` with
trivial Newton point. -/
noncomputable def inflate
    (c : CrossedCocycle (MulDistribMulAction.toMulAut (L ≃ₐ[k] L) (GaloisPoints k H L))) :
    AlgebraicCocycle S H where
  newtonPoint := trivialCocharacter L (L ⊗[k] H)
  toCrossedCocycle := c.comap S.rightHom
  apply_inl z := by simp
  apply_smul_scalarConjCocharacter w := by simp

variable (c : CrossedCocycle (MulDistribMulAction.toMulAut (L ≃ₐ[k] L) (GaloisPoints k H L)))

@[simp]
theorem newtonPoint_inflate : (inflate S c).newtonPoint = trivialCocharacter L (L ⊗[k] H) :=
  (rfl)

@[simp]
theorem toCrossedCocycle_inflate : (inflate S c).toCrossedCocycle = c.comap S.rightHom :=
  (rfl)

variable (S H) in
theorem inflate_injective : Function.Injective (inflate S (H := H)) := fun _ _ h ↦
  CrossedCocycle.comap_injective S.rightHom_surjective (congrArg toCrossedCocycle h)

/-- Inflation is equivariant for the actions of `G(L)`. -/
@[simp]
theorem inflate_smul (g : GaloisPoints k H L) : inflate S (g • c) = g • inflate S c :=
  AlgebraicCocycle.ext (by simp) (CrossedCocycle.ext fun w ↦ by simp)

/-- **The algebraic 1-cocycles with trivial Newton point** are those inflated from `Gal(L/k)`. -/
theorem mem_range_inflate_iff {b : AlgebraicCocycle S H} :
    b ∈ Set.range (inflate S (H := H)) ↔
      b.newtonPoint = trivialCocharacter L (L ⊗[k] H) := by
  refine ⟨by rintro ⟨c, rfl⟩; simp, fun hb ↦ ?_⟩
  obtain ⟨c, hc⟩ := (CrossedCocycle.exists_comap_eq_iff S.rightHom_surjective
      (c := b.toCrossedCocycle)).mpr <| by
    rw [← S.range_inl_eq_ker_rightHom]
    rintro _ ⟨z, rfl⟩
    rw [b.apply_inl, hb, ofCocharacter_trivialCocharacter]
  exact ⟨c, AlgebraicCocycle.ext hb.symm hc⟩

/-- The trivial algebraic 1-cocycle. -/
noncomputable instance : One (AlgebraicCocycle S H) := ⟨inflate S 1⟩

variable (S H) in
@[simp]
theorem inflate_one : inflate S (1 : CrossedCocycle
    (MulDistribMulAction.toMulAut (L ≃ₐ[k] L) (GaloisPoints k H L))) = 1 :=
  (rfl)

@[simp]
theorem newtonPoint_one :
    (1 : AlgebraicCocycle S H).newtonPoint = trivialCocharacter L (L ⊗[k] H) :=
  (rfl)

@[simp]
theorem toCrossedCocycle_one : (1 : AlgebraicCocycle S H).toCrossedCocycle = 1 :=
  CrossedCocycle.one_comap _

@[simp]
theorem map_one (φ : H' →ₐc[k] H) : (1 : AlgebraicCocycle S H).map φ = 1 :=
  AlgebraicCocycle.ext (by simp) (CrossedCocycle.ext fun w ↦ by simp)

/-- Functoriality commutes with inflation. -/
@[simp]
theorem map_inflate (φ : H' →ₐc[k] H) : (inflate S c).map φ =
    inflate S (c.map (GaloisPoints.map L φ).toMonoidHom
      fun σ g ↦ GaloisPoints.map_smul φ σ g) :=
  AlgebraicCocycle.ext (by simp) (CrossedCocycle.ext fun w ↦ by simp)

end AlgebraicCocycle

end TauCeti
