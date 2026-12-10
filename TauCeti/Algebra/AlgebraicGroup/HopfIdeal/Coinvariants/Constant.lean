/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Basic
import TauCeti.Algebra.AlgebraicGroup.CharacterValue
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normal.Conjugation
import TauCeti.Algebra.AlgebraicGroup.Representation.ExteriorStabilizer.Character
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.SemiInvariant
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Submodule
import TauCeti.LinearAlgebra.TensorProduct.Basis

/-!
# Normal subgroups with only constant invariant functions

Let `H` be a commutative Hopf algebra over a field `k`, the coordinate ring of an affine group
`G`, and let `I` be a finitely generated normal Hopf ideal, cutting out the normal closed subgroup
`N`. The coinvariants `H^{co H/I}` are the functions on `G` invariant under right translation by
`N`. This file proves that `N` is the whole group as soon as the constants are the only such
functions (`TauCeti.HopfIdeal.IsNormal.eq_bot_of_coinvariants_eq_bot`). Neither `G` nor `N` is
assumed reduced, and `H` need not be of finite type.

By Chevalley's theorem, `N` is the stabilizer of a line `L` in a finite-dimensional
representation `V` of `G`, and `N` acts on `L` through a character `χ`. The proof has three
steps.

* Conjugation by a point of `G` does not change the values of `χ`. The value of `χ` at the
  conjugate of the universal point of `N` by the universal point of `G` is a function on `G` with
  values in `H ⧸ I`. It is invariant under right translation by `N`, because a character is
  constant on conjugacy classes of `N`; so it is constant.
* For vectors `v`, `w` on which `N` acts through `χ`, and functionals `φ`, `ψ` on `V`, the
  function `g ↦ φ(g v) ψ(g⁻¹ w)` is therefore invariant under right translation by `N`, hence
  constant, with value `φ(v) ψ(w)`.
* Taking `v = w` shows that `g ↦ φ(g w)` vanishes whenever `φ(w) = 0`: every such `w` spans a
  line stable under `G`. So `G` stabilizes `L`, and the universal point of `G` is a point of `N`.

## Main declarations

* `TauCeti.HopfIdeal.IsNormal.eq_bot_of_coinvariants_eq_bot`: a finitely generated normal Hopf
  ideal whose coinvariants are the constants is zero.
* `TauCeti.HopfIdeal.IsNormal.coinvariants_eq_bot_iff`: the coinvariants are the constants
  exactly when the ideal is zero.

## References

* W. C. Waterhouse, *Introduction to Affine Group Schemes*, §§16.1 and 16.3. The argument is a
  variant of the construction of quotients there, which uses the same semi-invariant line.
* M. Takeuchi, *A correspondence between Hopf ideals and sub-Hopf algebras*, Manuscripta Math.
  **7** (1972), 251–270, Theorem 4.3, of which the statement is a special case.
-/

public section

open WithConv
open scoped TensorProduct

namespace TauCeti.HopfIdeal

universe u v w

section Conjugation

variable {R : Type u} [CommRing R] {H : Type v} [CommRing H] [HopfAlgebra R H]
  {I : HopfIdeal R H}

/-- The value of a character of a normal closed subgroup `N` at the conjugate of the universal
point of `N` by the universal point of the ambient group specializes, along an algebra map
`θ` out of `H ⊗ (H ⧸ I)`, to its value at the conjugate of the two points that `θ` classifies. -/
private theorem IsNormal.apply_ofConv_conjPoints_includeLeft_includeRight (hI : I.IsNormal)
    {A : Type w} [CommRing A] [Algebra R A] (θ : H ⊗[R] (H ⧸ I.toIdeal) →ₐ[R] A)
    (c : H ⧸ I.toIdeal) :
    θ ((hI.conjPoints (H ⊗[R] (H ⧸ I.toIdeal)) (toConv Algebra.TensorProduct.includeLeft)
        (toConv Algebra.TensorProduct.includeRight)).ofConv c) =
      (hI.conjPoints A (toConv (θ.comp Algebra.TensorProduct.includeLeft))
        (toConv (θ.comp Algebra.TensorProduct.includeRight))).ofConv c := by
  have h := hI.mapValue_conjPoints θ (toConv Algebra.TensorProduct.includeLeft)
    (toConv Algebra.TensorProduct.includeRight)
  simp only [AlgHom.mapValue_apply] at h
  rw [← h, ofConv_toConv, AlgHom.comp_apply]

end Conjugation

section Field

variable {k : Type u} [Field k] {H : _root_.CommHopfAlgCat.{v} k} {I : HopfIdeal k H}

/-- The value of a character `χ` of a normal closed subgroup `N` at the conjugate of the universal
point of `N` by the universal point of the ambient group is a function on the ambient group with
values in `H ⧸ I`. Each of its coordinates is invariant under right translation by `N`, because
characters are constant on conjugacy classes of `N`. -/
private theorem IsNormal.tensorComponent_ofConv_conjPoints_mem_coinvariants (hI : I.IsNormal)
    (χ : GroupLike k (H ⧸ I.toIdeal)) (ℓ : Module.Dual k (H ⧸ I.toIdeal)) :
    LinearMap.tensorComponent ℓ
        ((hI.conjPoints (H ⊗[k] (H ⧸ I.toIdeal)) (toConv Algebra.TensorProduct.includeLeft)
          (toConv Algebra.TensorProduct.includeRight)).ofConv χ.val) ∈ I.coinvariants := by
  set w : H ⊗[k] (H ⧸ I.toIdeal) :=
    (hI.conjPoints (H ⊗[k] (H ⧸ I.toIdeal)) (toConv Algebra.TensorProduct.includeLeft)
      (toConv Algebra.TensorProduct.includeRight)).ofConv χ.val
  rw [mem_coinvariants_iff_forall_mul]
  rintro A g _ ⟨m, rfl⟩
  have key (p : HopfAlgebra.points (R := k) (H := H) A) :
      p.ofConv (LinearMap.tensorComponent ℓ w) = LinearMap.tensorComponent ℓ
        ((hI.conjPoints (A ⊗[k] (H ⧸ I.toIdeal))
          (AlgHom.mapValue Algebra.TensorProduct.includeLeft p)
          (toConv Algebra.TensorProduct.includeRight)).ofConv χ.val) := by
    have h₁ := hI.apply_ofConv_conjPoints_includeLeft_includeRight
      (Algebra.TensorProduct.map p.ofConv (AlgHom.id k (H ⧸ I.toIdeal))) χ.val
    rw [Algebra.TensorProduct.map_comp_includeLeft,
      Algebra.TensorProduct.map_comp_includeRight, AlgHom.comp_id] at h₁
    rw [AlgHom.mapValue_apply, ← h₁]
    exact (LinearMap.tensorComponent_map ℓ p.ofConv.toLinearMap LinearMap.id w).symm
  rw [key, key, map_mul, map_mul, MulAut.mul_apply]
  have hm : AlgHom.mapValue Algebra.TensorProduct.includeLeft
      (CommHopfAlgCat.quotientPointsHom H I A m) =
      BialgHom.mapDomain (Bialgebra.Quotient.mkBialgHom I.toIdeal)
        (AlgHom.mapValue (Algebra.TensorProduct.includeLeft :
          A →ₐ[k] A ⊗[k] (H ⧸ I.toIdeal)) m) := by
    rw [BialgHom.mapDomain_mapValue_apply, CommHopfAlgCat.coe_quotientPointsHom,
      CommHopfAlgCat.hom_mkQuotient]
  rw [hm, hI.conjPoints_mapDomain]
  -- A character takes the same value on conjugate points of the subgroup.
  have hconj (e : MulAut (WithConv ((H ⧸ I.toIdeal) →ₐ[k] A ⊗[k] (H ⧸ I.toIdeal))))
      (a b : WithConv ((H ⧸ I.toIdeal) →ₐ[k] A ⊗[k] (H ⧸ I.toIdeal))) :
      (e (a * b * a⁻¹)).ofConv χ.val = (e b).ofConv χ.val := by
    rw [← GroupLike.val_characterValue, ← GroupLike.val_characterValue, map_mul, map_mul,
      map_inv e a, map_mul, map_mul, map_inv (χ.characterValue _) (e a)]
    exact congrArg Units.val
      (mul_inv_cancel_comm (χ.characterValue _ (e a)) (χ.characterValue _ (e b)))
  exact congrArg (LinearMap.tensorComponent ℓ) (hconj _ _ _)

/-- If the only functions invariant under a normal closed subgroup `N` are the constants, then
conjugation by a point of the ambient group does not change the value of a character of `N`:
the value of the character at the conjugate of the universal point of `N` by the universal point
of the ambient group has invariant coordinates, so it does not depend on the ambient point. -/
private theorem IsNormal.ofConv_conjPoints_apply_of_coinvariants_eq_bot (hI : I.IsNormal)
    (h : I.coinvariants = ⊥) (χ : GroupLike k (H ⧸ I.toIdeal)) {A : Type w} [CommRing A]
    [Algebra k A] (g : WithConv (H →ₐ[k] A)) (n : WithConv ((H ⧸ I.toIdeal) →ₐ[k] A)) :
    (hI.conjPoints A g n).ofConv χ.val = n.ofConv χ.val := by
  -- The value of `χ` at the universal conjugate.
  let w : H ⊗[k] (H ⧸ I.toIdeal) :=
    (hI.conjPoints (H ⊗[k] (H ⧸ I.toIdeal)) (toConv Algebra.TensorProduct.includeLeft)
      (toConv Algebra.TensorProduct.includeRight)).ofConv χ.val
  have hinv (ℓ : Module.Dual k (H ⧸ I.toIdeal)) :
      LinearMap.tensorComponent ℓ w ∈ Subalgebra.toSubmodule I.coinvariants :=
    hI.tensorComponent_ofConv_conjPoints_mem_coinvariants χ ℓ
  -- Hence `w` lies in `k ⊗ (H ⧸ I)`: it is `1 ⊗ c` for some `c`.
  obtain ⟨z, hz⟩ := (Submodule.tensor_mem_range_iff_forall_tensorComponent_mem _ w).mpr hinv
  have hconst (z : ↥(Subalgebra.toSubmodule I.coinvariants) ⊗[k] (H ⧸ I.toIdeal)) :
      ∃ c : H ⧸ I.toIdeal, TensorProduct.map (Subalgebra.toSubmodule I.coinvariants).subtype
        LinearMap.id z = 1 ⊗ₜ[k] c := by
    induction z using TensorProduct.inductionOn with
    | tmul b c =>
      have hb : (b : H) ∈ (⊥ : Subalgebra k H) := h ▸ b.property
      obtain ⟨a, ha⟩ := Algebra.mem_bot.mp hb
      exact ⟨a • c, by rw [TensorProduct.map_tmul, Submodule.subtype_apply, LinearMap.id_apply,
        ← ha, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]⟩
    | add x y hx hy =>
      obtain ⟨c, hc⟩ := hx
      obtain ⟨d, hd⟩ := hy
      exact ⟨c + d, by rw [map_add, hc, hd, TensorProduct.tmul_add]⟩
  obtain ⟨c, hc⟩ := hconst z
  rw [hz] at hc
  -- Specializing the ambient point to the identity identifies `c` with `χ`.
  have h₀ : (Algebra.TensorProduct.lift (1 : WithConv (H →ₐ[k] H ⧸ I.toIdeal)).ofConv
      (AlgHom.id k (H ⧸ I.toIdeal)) fun _ _ ↦ .all _ _) w = _ :=
    hI.apply_ofConv_conjPoints_includeLeft_includeRight _ χ.val
  rw [Algebra.TensorProduct.lift_comp_includeLeft,
    show (Algebra.TensorProduct.lift (1 : WithConv (H →ₐ[k] H ⧸ I.toIdeal)).ofConv
      (AlgHom.id k (H ⧸ I.toIdeal)) fun _ _ ↦ .all _ _).comp
        Algebra.TensorProduct.includeRight = AlgHom.id k (H ⧸ I.toIdeal) from
      AlgHom.ext fun x ↦ by simp,
    toConv_ofConv, map_one, MulAut.one_apply, ofConv_toConv, AlgHom.id_apply, hc,
    Algebra.TensorProduct.lift_tmul, map_one, one_mul, AlgHom.id_apply] at h₀
  have h₁ : (Algebra.TensorProduct.lift g.ofConv n.ofConv fun _ _ ↦ .all _ _) w = _ :=
    hI.apply_ofConv_conjPoints_includeLeft_includeRight _ χ.val
  rw [Algebra.TensorProduct.lift_comp_includeLeft,
    show (Algebra.TensorProduct.lift g.ofConv n.ofConv fun _ _ ↦ .all _ _).comp
        Algebra.TensorProduct.includeRight = n.ofConv from AlgHom.ext fun x ↦ by simp,
    toConv_ofConv, toConv_ofConv, hc, Algebra.TensorProduct.lift_tmul, map_one, one_mul,
    h₀] at h₁
  exact h₁.symm

/-- If the only functions invariant under a normal closed subgroup `N` are the constants, then
for vectors `v`, `w` on which `N` acts through the same character the function
`g ↦ φ(g v) ψ(g⁻¹ w)` is constant. In coordinates, the product of the matrix coefficient of `v`
with the antipode of the matrix coefficient of `w` is the scalar `φ(v) ψ(w)`. -/
private theorem IsNormal.matrixCoefficient_mul_antipode_matrixCoefficient {V : Type w}
    [AddCommGroup V] [Module k V] [Comodule k H V] (hI : I.IsNormal)
    (h : I.coinvariants = ⊥) (χ : GroupLike k (H ⧸ I.toIdeal)) {v w : V}
    (hv : v ∈ I.weightSpace V χ) (hw : w ∈ I.weightSpace V χ) (φ ψ : Module.Dual k V) :
    Comodule.matrixCoefficient (C := H) φ v *
        HopfAlgebra.antipode k (Comodule.matrixCoefficient (C := H) ψ w) =
      algebraMap k H (φ v * ψ w) := by
  have hmem : Comodule.matrixCoefficient (C := H) φ v *
      HopfAlgebra.antipode k (Comodule.matrixCoefficient (C := H) ψ w) ∈ I.coinvariants := by
    rw [mem_coinvariants_iff_forall_mul]
    rintro A g _ ⟨n, rfl⟩
    -- Right translation by a point of `N` rescales a coefficient of a weight vector.
    have hsemi (p : WithConv (H →ₐ[k] A)) (q : WithConv ((H ⧸ I.toIdeal) →ₐ[k] A))
        {u : V} (hu : u ∈ I.weightSpace V χ) (η : Module.Dual k V) :
        (p * BialgHom.mapDomain (Bialgebra.Quotient.mkBialgHom I.toIdeal) q).ofConv
            (Comodule.matrixCoefficient (C := H) η u) =
          q.ofConv χ.val * p.ofConv (Comodule.matrixCoefficient (C := H) η u) := by
      have := I.convMul_apply_orbitCoordinates_of_mem_weightSpace χ hu p q
        (SymmetricAlgebra.ι_mem_homogeneousSubmodule k (Module.Dual k V) η)
      rw [Comodule.orbitCoordinates_ι, pow_one] at this
      rw [BialgHom.mapDomain_apply]
      exact this
    have hn : CommHopfAlgCat.quotientPointsHom H I A n =
        BialgHom.mapDomain (Bialgebra.Quotient.mkBialgHom I.toIdeal) n := by
      rw [CommHopfAlgCat.coe_quotientPointsHom, CommHopfAlgCat.hom_mkQuotient]
    -- `(g n)⁻¹ = g⁻¹ (g n⁻¹ g⁻¹)`, and the second factor is a point of `N`.
    have hinv : (g * BialgHom.mapDomain (Bialgebra.Quotient.mkBialgHom I.toIdeal) n)⁻¹ =
        g⁻¹ * BialgHom.mapDomain (Bialgebra.Quotient.mkBialgHom I.toIdeal)
          (hI.conjPoints A g n⁻¹) := by
      rw [hI.mapDomain_conjPoints, map_inv]
      group
    have hχ : n.ofConv χ.val * (n⁻¹).ofConv χ.val = 1 := by
      rw [← GroupLike.val_characterValue, ← GroupLike.val_characterValue,
        map_inv (χ.characterValue A) n, Units.mul_inv]
    rw [hn, map_mul, map_mul, ← WithConv.algHom_inv_apply, ← WithConv.algHom_inv_apply, hinv,
      hsemi g n hv φ, hsemi g⁻¹ _ hw ψ, hI.ofConv_conjPoints_apply_of_coinvariants_eq_bot h χ]
    linear_combination (g.ofConv (Comodule.matrixCoefficient (C := H) φ v) *
      (g⁻¹).ofConv (Comodule.matrixCoefficient (C := H) ψ w)) * hχ
  obtain ⟨a, ha⟩ := Algebra.mem_bot.mp (h ▸ hmem)
  have hε := congrArg (Coalgebra.counit (R := k) (A := H)) ha
  rw [Bialgebra.counit_algebraMap, Bialgebra.counit_mul, HopfAlgebra.counit_antipode,
    Comodule.counit_matrixCoefficient, Comodule.counit_matrixCoefficient] at hε
  rw [← ha, hε]

/-- If the only functions invariant under a normal closed subgroup `N` are the constants, then
every vector on which `N` acts through a character spans a line stable under the ambient group:
the matrix coefficient of such a vector against a functional vanishing on it is zero. -/
private theorem IsNormal.matrixCoefficient_eq_zero_of_mem_weightSpace {V : Type w}
    [AddCommGroup V] [Module k V] [Comodule k H V] (hI : I.IsNormal)
    (h : I.coinvariants = ⊥) (χ : GroupLike k (H ⧸ I.toIdeal)) {w : V}
    (hw : w ∈ I.weightSpace V χ) {φ : Module.Dual k V} (hφ : φ w = 0) :
    Comodule.matrixCoefficient (C := H) φ w = 0 := by
  rcases eq_or_ne w 0 with rfl | hw0
  · exact Comodule.matrixCoefficient_zero φ
  obtain ⟨ψ, hψ⟩ := Module.Projective.exists_dual_eq_one k hw0
  have h₁ := hI.matrixCoefficient_mul_antipode_matrixCoefficient h χ hw hw ψ ψ
  have h₂ := hI.matrixCoefficient_mul_antipode_matrixCoefficient h χ hw hw φ ψ
  rw [hψ, mul_one, map_one] at h₁
  rw [hφ, zero_mul, map_zero] at h₂
  calc Comodule.matrixCoefficient (C := H) φ w
      _ = Comodule.matrixCoefficient (C := H) φ w *
            HopfAlgebra.antipode k (Comodule.matrixCoefficient (C := H) ψ w) *
          Comodule.matrixCoefficient (C := H) ψ w := by
        rw [mul_assoc, mul_comm (HopfAlgebra.antipode k _), h₁, mul_one]
      _ = 0 := by rw [h₂, zero_mul]

attribute [local instance] Comodule.exteriorPower in
/-- **A normal closed subgroup with only constant invariant functions is the whole group.** Let
`I` be a finitely generated normal Hopf ideal of a commutative Hopf algebra `H` over a field,
cutting out the normal closed subgroup `N` of `G = Spec H`. If every right `N`-invariant function
on `G` is constant, then `I = ⊥`, that is `N = G`. Neither `G` nor `N` needs to be reduced. -/
theorem IsNormal.eq_bot_of_coinvariants_eq_bot (hI : I.IsNormal) (hfg : I.toIdeal.FG)
    (h : I.coinvariants = ⊥) : I = ⊥ := by
  -- Chevalley: `N` is the stabilizer of a line `L` on which it acts through a character.
  obtain ⟨U, n, -, hL⟩ := I.exists_finite_subcomodule_exteriorPower_line_stabilizer.{u, v, v} hfg
  let : AddCommGroup U := Module.addCommMonoidToAddCommGroup k
  obtain ⟨L, -, ⟨χ, hχ, -⟩, hstab⟩ := hL
  -- Every point of `G` preserves `L`, because every vector of `L` spans a stable line.
  have hmaps (p : WithConv (H →ₐ[k] H)) : Set.MapsTo (Comodule.endOfPoint (⋀[k]^n U) p.ofConv)
      (L.baseChange H) (L.baseChange H) := by
    rw [Submodule.mapsTo_endOfPoint_baseChange_iff]
    intro ψ w hw
    rw [hI.matrixCoefficient_eq_zero_of_mem_weightSpace h χ (hχ hw)
      (by rw [LinearMap.comp_apply, Submodule.mkQ_apply,
        (Submodule.Quotient.mk_eq_zero L).mpr hw, map_zero]), map_zero]
  -- So the universal point of `G` is a point of `N`.
  have hg := (hstab (CommAlgCat.of k H) (toConv (AlgHom.id k H))).mpr
    (Comodule.map_endOfPoint_eq_of_mapsTo _ _ _ (mul_inv_cancel _) _ (hmaps _) (hmaps _))
  rw [eq_bot_iff]
  intro x hx
  exact mem_bot.mpr ((CommHopfAlgCat.mem_quotientPointsSubgroup_iff H I _ _).mp hg x hx)

/-- A finitely generated normal Hopf ideal of a commutative Hopf algebra over a field is zero
exactly when its coinvariants are the constants: a normal closed subgroup is the whole group
exactly when its only invariant functions are the constants. -/
theorem IsNormal.coinvariants_eq_bot_iff (hI : I.IsNormal) (hfg : I.toIdeal.FG) :
    I.coinvariants = ⊥ ↔ I = ⊥ :=
  ⟨hI.eq_bot_of_coinvariants_eq_bot hfg, fun h ↦ h ▸ coinvariants_bot⟩

end Field

end TauCeti.HopfIdeal
