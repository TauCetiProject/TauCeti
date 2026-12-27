/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupExtension.Defs
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CocharacterClass.Galois
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Points
public import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.Conjugation
public import TauCeti.GroupTheory.CrossedCocycle.Basic
import TauCeti.GroupTheory.GroupExtension.Basic

/-!
# Algebraic cocycles of an extension of a Galois group by the multiplicative group

Let `L/k` be an extension of commutative rings and let `1 → Lˣ → E → Gal(L/k) → 1` be an extension
of groups. Let `G` be an affine group over `k`. An **algebraic 1-cocycle** of `E` in `G(L)` is a
pair `(ν, x)` of a cocharacter `ν : 𝔾ₘ → G_L` and a 1-cocycle `x` of `E` in `G(L)`, where `E` acts
through `Gal(L/k)`, such that

* `x(z) = ν(z)` for `z ∈ Lˣ`, and
* `Ad(x(w)) ∘ σ(ν) = ν` for `w ∈ E` with image `σ` in `Gal(L/k)`.

The group `G(L)` acts by `g • (ν, x) = (Ad(g) ∘ ν, w ↦ g x(w) σ(g)⁻¹)`, and the quotient is the
algebraic cohomology set `H¹_alg(E, G(L))` of Kottwitz. The conjugacy class of `ν` depends only on
the class of `(ν, x)`; this is the Newton map.

For the Weil group of `ℝ` or `ℂ` this set is Kottwitz's set `B(G)`. For a local field and a finite
Galois extension `L/k`, `E` is the extension given by the fundamental class.

Affine groups are represented by their coordinate Hopf algebras, so a cocharacter is given by its
coordinate map `O(G_L) → L[T;T⁻¹]`.

## Main definitions

* `TauCeti.AlgebraicCocycle S H`: the algebraic 1-cocycles of the extension `S` in the affine group
  with coordinate Hopf algebra `H`, with the action of `G(L)`.
* `TauCeti.AlgebraicCocycle.ofCocharacter`: for `Gal(L/k) = 1`, the algebraic 1-cocycle of a
  cocharacter.
* `TauCeti.AlgebraicH1 S H`: the classes of algebraic 1-cocycles.
* `TauCeti.AlgebraicCocycle.map` and `TauCeti.AlgebraicH1.map`: functoriality in the affine group.
* `TauCeti.AlgebraicH1.newton`: the Newton map to the conjugacy classes of cocharacters.

## Main results

* `TauCeti.AlgebraicH1.smul_newton`: the values of the Newton map are Galois-invariant.
* `TauCeti.AlgebraicH1.newton_map`: the Newton map is natural in the affine group.
* `TauCeti.AlgebraicH1.newton_bijective`: for `Gal(L/k) = 1` the Newton map is bijective.

## References

* R. Kottwitz, *B(G) for all local and global fields*, arXiv:1401.5728, §§2.3–2.7.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti

universe u

open TauCeti.CommHopfAlgCat GaloisPoints Cocharacter CocharacterClass

variable {k L : Type u} [CommRing k] [CommRing L] [Algebra k L] {E : Type*} [Group E]
  {H H' H'' : _root_.CommHopfAlgCat.{u} k}

/-- The Galois conjugate of the cocharacter `Ad(g) ∘ ν` is `Ad(σ g) ∘ σ(ν)`. -/
theorem GaloisPoints.scalarConjCocharacter_conjIso_hom_comp (σ : L ≃ₐ[k] L)
    (g : GaloisPoints k H L)
    (ν : baseChange (K := L) H ⟶ _root_.CommHopfAlgCat.of L (LaurentPolynomial L)) :
    scalarConjCocharacter σ ((conjIso g).hom ≫ ν) =
      (conjIso (σ • g)).hom ≫ scalarConjCocharacter σ ν := by
  rw [conjIso_def, conjIso_def, scalarConjCocharacter_innerConjugation,
    toPointsAut_standard_baseChangeEquiv]

/-- The cocharacter `Ad(g) ∘ ν` has the conjugacy class of `ν`. -/
@[simp]
theorem GaloisPoints.ofHom_conjIso_hom_comp (g : GaloisPoints k H L)
    (ν : baseChange (K := L) H ⟶ _root_.CommHopfAlgCat.of L (LaurentPolynomial L)) :
    ofHom ((conjIso g).hom ≫ ν) = ofHom ν := by
  rw [conjIso_def, ofHom_innerConjugation]

/-- An **algebraic 1-cocycle** of the extension `1 → Lˣ → E → Gal(L/k) → 1` in the affine group `G`
over `k` with coordinate Hopf algebra `H`: a cocharacter `ν` of `G_L` and a 1-cocycle `x` of `E` in
`G(L)` with `x(z) = ν(z)` for `z ∈ Lˣ` and `Ad(x(w)) ∘ σ(ν) = ν` for `w ∈ E` over `σ`. -/
structure AlgebraicCocycle (S : GroupExtension Lˣ E (L ≃ₐ[k] L))
    (H : _root_.CommHopfAlgCat.{u} k) where
  /-- The coordinate map `O(G_L) → L[T;T⁻¹]` of the cocharacter `ν : 𝔾ₘ → G_L`. -/
  cocharacter : baseChange (K := L) H ⟶ _root_.CommHopfAlgCat.of L (LaurentPolynomial L)
  /-- The 1-cocycle `x` of `E` in `G(L)`. -/
  cocycle : CrossedCocycle
    ((MulDistribMulAction.toMulAut (L ≃ₐ[k] L) (GaloisPoints k H L)).comp S.rightHom)
  /-- The relation `x(z) = ν(z)` for `z ∈ Lˣ`. -/
  baseChangeEquiv_cocycle_inl (z : Lˣ) :
    baseChangeEquiv k L H (cocycle (S.inl z)) = pointsHom L cocharacter.hom z
  /-- The relation `Ad(x(w)) ∘ σ(ν) = ν` for `w` over `σ`. -/
  conjIso_cocycle_comp (w : E) :
    (conjIso (cocycle w)).hom ≫ scalarConjCocharacter (S.rightHom w) cocharacter = cocharacter

attribute [simp] AlgebraicCocycle.baseChangeEquiv_cocycle_inl AlgebraicCocycle.conjIso_cocycle_comp

namespace AlgebraicCocycle

variable {S : GroupExtension Lˣ E (L ≃ₐ[k] L)}

@[ext]
theorem ext {b c : AlgebraicCocycle S H} (hν : b.cocharacter = c.cocharacter)
    (hx : b.cocycle = c.cocycle) : b = c := by
  cases b
  cases c
  cases hν
  cases hx
  rfl

/-- The 1-cocycle identity `x(vw) = x(v) σ(x(w))` for `v` over `σ`. -/
theorem cocycle_mul (b : AlgebraicCocycle S H) (v w : E) :
    b.cocycle (v * w) = b.cocycle v * S.rightHom v • b.cocycle w :=
  b.cocycle.apply_mul v w

/-- A point `g ∈ G(L)` acts by `g • (ν, x) = (Ad(g) ∘ ν, w ↦ g x(w) σ(g)⁻¹)`. -/
noncomputable instance : SMul (GaloisPoints k H L) (AlgebraicCocycle S H) where
  smul g b :=
    { cocharacter := (conjIso g).hom ≫ b.cocharacter
      cocycle := g • b.cocycle
      baseChangeEquiv_cocycle_inl := fun z ↦ by
        have h : (g • b.cocycle) (S.inl z) = mapOver (conjIso g).hom (b.cocycle (S.inl z)) := by
          simp
        rw [h, baseChangeEquiv_mapOver, b.baseChangeEquiv_cocycle_inl, pointsHom_apply,
          pointsHom_apply, _root_.CommHopfAlgCat.hom_comp, BialgHom.mapDomain_comp,
          MonoidHom.comp_apply]
      conjIso_cocycle_comp := fun w ↦ by
        have h : (g • b.cocycle) w = g * b.cocycle w * (S.rightHom w • g)⁻¹ :=
          CrossedCocycle.smul_apply g b.cocycle w
        rw [h, scalarConjCocharacter_conjIso_hom_comp, conjIso_mul, conjIso_mul, conjIso_inv,
          Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Category.assoc, Category.assoc,
          Iso.inv_hom_id_assoc, b.conjIso_cocycle_comp] }

/-- The cocharacter of `g • (ν, x)` is `Ad(g) ∘ ν`. -/
@[simp]
theorem smul_cocharacter (g : GaloisPoints k H L) (b : AlgebraicCocycle S H) :
    (g • b).cocharacter = (conjIso g).hom ≫ b.cocharacter :=
  (rfl)

/-- The cocycle of `g • (ν, x)` is the gauge transform of `x` by `g`. -/
@[simp]
theorem smul_cocycle (g : GaloisPoints k H L) (b : AlgebraicCocycle S H) :
    (g • b).cocycle = g • b.cocycle :=
  (rfl)

noncomputable instance : MulAction (GaloisPoints k H L) (AlgebraicCocycle S H) where
  one_smul b := ext (by simp) (by simp)
  mul_smul g h b := ext (by simp) (by simp [mul_smul])

section Map

/-- **Functoriality in the affine group**: a homomorphism `f : G → G'` over `k`, given by its
coordinate map `O(G') → O(G)`, sends `(ν, x)` to `(f ∘ ν, f ∘ x)`. -/
noncomputable def map (f : H' ⟶ H) (b : AlgebraicCocycle S H) : AlgebraicCocycle S H' where
  cocharacter := baseChangeMap (K := L) f ≫ b.cocharacter
  cocycle := b.cocycle.map (GaloisPoints.map L f.hom : GaloisPoints k H L →* GaloisPoints k H' L)
    fun w g ↦ by simp
  baseChangeEquiv_cocycle_inl z := by
    rw [CrossedCocycle.map_apply, MonoidHom.coe_ofClass, ← mapOver_baseChangeMap,
      baseChangeEquiv_mapOver, b.baseChangeEquiv_cocycle_inl, pointsHom_apply, pointsHom_apply,
      _root_.CommHopfAlgCat.hom_comp, BialgHom.mapDomain_comp, MonoidHom.comp_apply]
  conjIso_cocycle_comp w := by
    rw [CrossedCocycle.map_apply, MonoidHom.coe_ofClass, ← mapOver_baseChangeMap,
      scalarConjCocharacter_baseChangeMap_comp, conjIso_mapOver_hom_comp_assoc,
      b.conjIso_cocycle_comp]

@[simp]
theorem map_cocharacter (f : H' ⟶ H) (b : AlgebraicCocycle S H) :
    (b.map f).cocharacter = baseChangeMap (K := L) f ≫ b.cocharacter :=
  (rfl)

@[simp]
theorem map_cocycle_apply (f : H' ⟶ H) (b : AlgebraicCocycle S H) (w : E) :
    (b.map f).cocycle w = GaloisPoints.map L f.hom (b.cocycle w) :=
  CrossedCocycle.map_apply _ _ _ w

@[simp]
theorem map_id (b : AlgebraicCocycle S H) : b.map (𝟙 H) = b :=
  ext (by simp) (CrossedCocycle.ext fun w ↦ by simp)

theorem map_comp (f : H'' ⟶ H') (g : H' ⟶ H) (b : AlgebraicCocycle S H) :
    b.map (f ≫ g) = (b.map g).map f :=
  ext (by simp [baseChangeMap_comp]) (CrossedCocycle.ext fun w ↦ by simp [GaloisPoints.map_comp])

/-- A homomorphism `f : G → G'` is compatible with the change of basis by `g` and by `f(g)`. -/
@[simp]
theorem map_smul (f : H' ⟶ H) (g : GaloisPoints k H L) (b : AlgebraicCocycle S H) :
    (g • b).map f = GaloisPoints.map L f.hom g • b.map f :=
  ext (by
    rw [map_cocharacter, smul_cocharacter, smul_cocharacter, map_cocharacter,
      ← mapOver_baseChangeMap, conjIso_mapOver_hom_comp_assoc])
    (CrossedCocycle.ext fun w ↦ by simp)

end Map

section OfCocharacter

variable [Subsingleton (L ≃ₐ[k] L)]

/-- For trivial `Gal(L/k)`, the algebraic 1-cocycle `(ν, x)` with `x(z) = ν(z)` of a cocharacter
`ν`. -/
noncomputable def ofCocharacter
    (ν : baseChange (K := L) H ⟶ _root_.CommHopfAlgCat.of L (LaurentPolynomial L)) :
    AlgebraicCocycle S H :=
  let e : Lˣ ≃* E := MulEquiv.ofBijective S.inl ⟨S.inl_injective, S.inl_surjective⟩
  let x : E →* GaloisPoints k H L := (baseChangeEquiv k L H).symm.toMonoidHom.comp
    ((pointsHom L ν.hom).comp e.symm.toMonoidHom)
  have hx (z : Lˣ) : x (S.inl z) = (baseChangeEquiv k L H).symm (pointsHom L ν.hom z) := by
    have he : e.symm (S.inl z) = z :=
      e.symm_apply_eq.mpr (MulEquiv.ofBijective_apply S.inl _ z).symm
    simp only [x, MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, he]
  { cocharacter := ν
    cocycle := CrossedCocycle.ofMonoidHom x fun v w ↦ by
      rw [MonoidHom.comp_apply, Subsingleton.elim (S.rightHom v) 1, map_one, MulAut.one_apply]
    baseChangeEquiv_cocycle_inl := fun z ↦ by
      rw [CrossedCocycle.ofMonoidHom_apply, hx, MulEquiv.apply_symm_apply]
    conjIso_cocycle_comp := fun w ↦ by
      obtain ⟨z, rfl⟩ := S.inl_surjective w
      rw [CrossedCocycle.ofMonoidHom_apply, hx, S.rightHom_inl, scalarConjCocharacter_one,
        conjIso_def, MulEquiv.apply_symm_apply, innerConjugationIso_pointsHom_comp] }

@[simp]
theorem ofCocharacter_cocharacter
    (ν : baseChange (K := L) H ⟶ _root_.CommHopfAlgCat.of L (LaurentPolynomial L)) :
    (ofCocharacter ν : AlgebraicCocycle S H).cocharacter = ν :=
  (rfl)

/-- If `Gal(L/k)` is trivial, the cocharacter determines the algebraic 1-cocycle. -/
theorem cocharacter_injective :
    Function.Injective (cocharacter : AlgebraicCocycle S H → _) := fun b b' hν ↦ by
  refine ext hν (CrossedCocycle.ext fun w ↦ ?_)
  obtain ⟨z, rfl⟩ := S.inl_surjective w
  apply (baseChangeEquiv k L H).injective
  rw [baseChangeEquiv_cocycle_inl, baseChangeEquiv_cocycle_inl, hν]

end OfCocharacter

end AlgebraicCocycle

/-- **The algebraic cohomology set** `H¹_alg(E, G(L))`: the algebraic 1-cocycles of the extension
`1 → Lˣ → E → Gal(L/k) → 1` in `G`, up to the action of `G(L)`. -/
abbrev AlgebraicH1 (S : GroupExtension Lˣ E (L ≃ₐ[k] L)) (H : _root_.CommHopfAlgCat.{u} k) :
    Type _ :=
  MulAction.orbitRel.Quotient (GaloisPoints k H L) (AlgebraicCocycle S H)

namespace AlgebraicH1

variable {S : GroupExtension Lˣ E (L ≃ₐ[k] L)}

/-- The class of an algebraic 1-cocycle. -/
noncomputable def mk (b : AlgebraicCocycle S H) : AlgebraicH1 S H :=
  Quotient.mk _ b

theorem mk_surjective : Function.Surjective (mk : AlgebraicCocycle S H → AlgebraicH1 S H) :=
  Quotient.mk_surjective

/-- Two algebraic 1-cocycles have the same class exactly when a point of `G(L)` transforms the first
into the second. -/
theorem mk_eq_mk_iff {b c : AlgebraicCocycle S H} :
    mk b = mk c ↔ ∃ g : GaloisPoints k H L, g • b = c := by
  rw [eq_comm]
  exact Quotient.eq.trans (MulAction.orbitRel_apply.trans MulAction.mem_orbit_iff)

/-- An algebraic 1-cocycle and its transform by a point of `G(L)` have the same class. -/
@[simp]
theorem mk_smul (g : GaloisPoints k H L) (b : AlgebraicCocycle S H) : mk (g • b) = mk b :=
  mk_eq_mk_iff.mpr ⟨g⁻¹, inv_smul_smul g b⟩

/-- To prove a property of every class, it suffices to prove it for the class of each algebraic
1-cocycle. -/
@[elab_as_elim]
theorem induction_on {motive : AlgebraicH1 S H → Prop} (c : AlgebraicH1 S H)
    (h : ∀ b, motive (mk b)) : motive c :=
  Quotient.inductionOn c h

/-- A function on algebraic 1-cocycles that is constant on the orbits of `G(L)` defines a function
on the classes. -/
noncomputable def lift {α : Sort*} (f : AlgebraicCocycle S H → α)
    (hf : ∀ (g : GaloisPoints k H L) b, f (g • b) = f b) : AlgebraicH1 S H → α :=
  Quotient.lift f fun b c h ↦ by
    obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
    exact hf g c

@[simp]
theorem lift_mk {α : Sort*} (f : AlgebraicCocycle S H → α)
    (hf : ∀ (g : GaloisPoints k H L) b, f (g • b) = f b) (b : AlgebraicCocycle S H) :
    lift f hf (mk b) = f b :=
  (rfl)

/-- **The Newton map**: the conjugacy class of the cocharacter `ν` of `(ν, x)`. -/
noncomputable def newton : AlgebraicH1 S H → CocharacterClass (baseChange (K := L) H) :=
  lift (fun b ↦ ofHom b.cocharacter) fun g b ↦ by
    simp

@[simp]
theorem newton_mk (b : AlgebraicCocycle S H) : newton (mk b) = ofHom b.cocharacter :=
  lift_mk _ _ b

/-- **The Newton point is Galois-invariant**: this is the relation `Ad(x(w)) ∘ σ(ν) = ν` on
conjugacy classes. -/
@[simp]
theorem smul_newton (σ : L ≃ₐ[k] L) (c : AlgebraicH1 S H) : σ • newton c = newton c := by
  induction c using induction_on with | h b =>
  obtain ⟨w, rfl⟩ := S.rightHom_surjective σ
  have h := congrArg ofHom (b.conjIso_cocycle_comp w)
  rwa [ofHom_conjIso_hom_comp, ← smul_ofHom, ← newton_mk] at h

/-- **Functoriality of `H¹_alg(E, G(L))` in `G`**: the map given by a homomorphism `G → G'` over
`k` with coordinate map `f`. -/
noncomputable def map (f : H' ⟶ H) : AlgebraicH1 S H → AlgebraicH1 S H' :=
  lift (fun b ↦ mk (b.map f)) fun g b ↦ by
    rw [AlgebraicCocycle.map_smul, mk_smul]

@[simp]
theorem map_mk (f : H' ⟶ H) (b : AlgebraicCocycle S H) : map f (mk b) = mk (b.map f) :=
  lift_mk _ _ b

@[simp]
theorem map_id (c : AlgebraicH1 S H) : map (𝟙 H) c = c := by
  induction c using induction_on with | h b =>
  rw [map_mk, AlgebraicCocycle.map_id]

theorem map_comp (f : H'' ⟶ H') (g : H' ⟶ H) (c : AlgebraicH1 S H) :
    map (f ≫ g) c = map f (map g c) := by
  induction c using induction_on with | h b =>
  rw [map_mk, map_mk, map_mk, AlgebraicCocycle.map_comp]

/-- **The Newton map is natural in `G`.** -/
@[simp]
theorem newton_map (f : H' ⟶ H) (c : AlgebraicH1 S H) :
    newton (map f c) = CocharacterClass.map (baseChangeMap (K := L) f) (newton c) := by
  induction c using induction_on with | h b =>
  rw [map_mk, newton_mk, newton_mk, map_ofHom, AlgebraicCocycle.map_cocharacter]

/-- If `Gal(L/k)` is trivial, an algebraic 1-cocycle is the same as a cocharacter, by
`TauCeti.AlgebraicCocycle.ofCocharacter`, and the **Newton map is bijective**. -/
theorem newton_bijective [Subsingleton (L ≃ₐ[k] L)] :
    Function.Bijective (newton : AlgebraicH1 S H → CocharacterClass (baseChange (K := L) H)) := by
  constructor
  · intro c c' h
    obtain ⟨b, rfl⟩ := mk_surjective c
    obtain ⟨b', rfl⟩ := mk_surjective c'
    obtain ⟨g, hg⟩ := ofHom_eq_ofHom_iff.mp h
    obtain ⟨g, rfl⟩ := (baseChangeEquiv k L H).surjective g
    refine mk_eq_mk_iff.mpr ⟨g, AlgebraicCocycle.cocharacter_injective ?_⟩
    rw [AlgebraicCocycle.smul_cocharacter, conjIso_def, ← _root_.CommHopfAlgCat.smul_hom_def, hg]
  · intro C
    refine CocharacterClass.induction_on C fun ν ↦ ⟨mk (.ofCocharacter ν), ?_⟩
    rw [newton_mk, AlgebraicCocycle.ofCocharacter_cocharacter]

end AlgebraicH1

end TauCeti
