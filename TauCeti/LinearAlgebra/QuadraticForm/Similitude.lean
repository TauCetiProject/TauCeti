/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.QuadraticForm.HalfDiscriminant
public import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Basic
import TauCeti.Algebra.Group.Prod
import TauCeti.Algebra.Group.Subgroup.Map
import TauCeti.LinearAlgebra.QuadraticForm.DiscrNondegenerate

/-!
# Similitudes of a quadratic map

A *similitude* of a quadratic map `Q : M → N` over a commutative semiring `R` is a pair `(g, c)` of
a linear automorphism `g` of `M` and a unit `c` of `R` with `Q (g m) = c • Q m` for all `m`. The
unit `c` is the *multiplier*. It is part of the data, because `g` need not determine it: for `Q = 0`
every unit is a multiplier of every automorphism. For a nondegenerate form of positive rank `g`
does determine `c` (`QuadraticForm.IsDiscrNondegenerate.similitudeToLinearEquiv_injective`). The
similitudes with multiplier `1` are the orthogonal group `TauCeti.QuadraticMap.orthogonalGroup Q`.

For bilinear and sesquilinear forms the analogous group is `LinearMap.similitudeGroup`. A similitude
of `Q` is one of the polar form of `Q`
(`QuadraticMap.similitudeGroup_le_similitudeGroup_polarBilin`); the converse can fail when `2` is a
zero divisor.

## Main declarations

* `QuadraticMap.similitudeGroup`: the group of similitudes `(g, c)`.
* `QuadraticMap.similitudeToLinearEquiv` and `QuadraticMap.similitudeMultiplier`: the automorphism
  `(g, c) ↦ g` and the multiplier `(g, c) ↦ c`.
* `QuadraticMap.kerSimilitudeMultiplierMulEquiv`: the kernel of the multiplier is the orthogonal
  group.
* `QuadraticMap.similitudeGroup_le_similitudeGroup_polarBilin`: similitudes of `Q` are similitudes
  of its polar form.
* `QuadraticForm.IsDiscrNondegenerate.similitudeToLinearEquiv_injective`: the automorphism
  determines the multiplier, for a nondegenerate form of positive rank.
* `QuadraticMap.IsometryEquiv.similitudeGroupCongr`: isometric quadratic maps have isomorphic
  groups of similitudes, compatibly with identities, composition and inverses.
-/

public section

namespace QuadraticMap

open TauCeti.QuadraticMap (orthogonalGroup mem_orthogonalGroup_iff)

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N]

/-- **The group of similitudes** of a quadratic map `Q`: the pairs `(g, c)` of a linear automorphism
and a unit with `Q (g m) = c • Q m` for all `m`. -/
def similitudeGroup (Q : QuadraticMap R M N) : Subgroup ((M ≃ₗ[R] M) × Rˣ) where
  carrier := {p | ∀ m, Q (p.1 m) = (p.2 : R) • Q m}
  one_mem' m := by simp
  mul_mem' {p p'} hp hp' m := by
    rw [Prod.fst_mul, Prod.snd_mul, mul_apply_eq_comp, hp, hp', Units.val_mul, mul_smul]
  inv_mem' {p} hp m := by
    have h := hp (p.1⁻¹ m)
    rw [← mul_apply_eq_comp, mul_inv_cancel, one_apply_eq_self] at h
    rw [Prod.fst_inv, Prod.snd_inv, h, smul_smul, Units.inv_mul, one_smul]

variable {Q : QuadraticMap R M N}

/-- Membership in the group of similitudes. -/
@[simp]
theorem mem_similitudeGroup_iff {p : (M ≃ₗ[R] M) × Rˣ} :
    p ∈ similitudeGroup Q ↔ ∀ m, Q (p.1 m) = (p.2 : R) • Q m :=
  Iff.rfl

/-- A pair `(g, 1)` is a similitude exactly when `g` is orthogonal. -/
theorem mk_one_mem_similitudeGroup_iff {g : M ≃ₗ[R] M} :
    (g, 1) ∈ similitudeGroup Q ↔ g ∈ orthogonalGroup Q := by
  simp [mem_orthogonalGroup_iff]

variable (Q)

/-- The linear automorphism `(g, c) ↦ g` underlying a similitude, as a group homomorphism. -/
def similitudeToLinearEquiv : similitudeGroup Q →* M ≃ₗ[R] M :=
  (MonoidHom.fst _ _).comp (similitudeGroup Q).subtype

/-- The linear automorphism underlying a similitude is its first component. -/
@[simp]
theorem similitudeToLinearEquiv_apply (p : similitudeGroup Q) :
    similitudeToLinearEquiv Q p = (p : (M ≃ₗ[R] M) × Rˣ).1 :=
  (rfl)

/-- **The multiplier** `(g, c) ↦ c` of a similitude. -/
def similitudeMultiplier : similitudeGroup Q →* Rˣ :=
  (MonoidHom.snd _ _).comp (similitudeGroup Q).subtype

/-- The multiplier of a similitude is its unit component. -/
@[simp]
theorem similitudeMultiplier_apply (p : similitudeGroup Q) :
    similitudeMultiplier Q p = (p : (M ≃ₗ[R] M) × Rˣ).2 :=
  (rfl)

variable {Q} in
private theorem snd_eq_one (p : (similitudeMultiplier Q).ker) :
    ((p : similitudeGroup Q) : (M ≃ₗ[R] M) × Rˣ).2 = 1 :=
  (similitudeMultiplier_apply Q p).symm.trans (MonoidHom.mem_ker.mp p.property)

/-- **The orthogonal group is the kernel of the multiplier**: `(g, 1) ↦ g` identifies the
similitudes with multiplier `1` with the orthogonal automorphisms. -/
def kerSimilitudeMultiplierMulEquiv : (similitudeMultiplier Q).ker ≃* orthogonalGroup Q where
  toFun p := ⟨((p : similitudeGroup Q) : (M ≃ₗ[R] M) × Rˣ).1,
    mk_one_mem_similitudeGroup_iff.mp <| by
      rw [← snd_eq_one p]
      exact (p : similitudeGroup Q).property⟩
  invFun g := ⟨⟨(g, 1), mk_one_mem_similitudeGroup_iff.mpr g.property⟩,
    MonoidHom.mem_ker.mpr (similitudeMultiplier_apply Q _)⟩
  left_inv p := Subtype.ext <| Subtype.ext <| Prod.ext rfl (snd_eq_one p).symm
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- The orthogonal automorphism of a similitude with multiplier `1` is its linear component. -/
@[simp]
theorem coe_kerSimilitudeMultiplierMulEquiv (p : (similitudeMultiplier Q).ker) :
    (kerSimilitudeMultiplierMulEquiv Q p : M ≃ₗ[R] M) =
      ((p : similitudeGroup Q) : (M ≃ₗ[R] M) × Rˣ).1 :=
  (rfl)

/-- The similitude of an orthogonal automorphism `g` is `(g, 1)`. -/
@[simp]
theorem coe_kerSimilitudeMultiplierMulEquiv_symm (g : orthogonalGroup Q) :
    (((kerSimilitudeMultiplierMulEquiv Q).symm g : similitudeGroup Q) : (M ≃ₗ[R] M) × Rˣ) =
      ((g : M ≃ₗ[R] M), 1) :=
  (rfl)

/-- **A similitude of a quadratic map is a similitude of its polar form**, with the same
multiplier. -/
theorem similitudeGroup_le_similitudeGroup_polarBilin {R M N : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] (Q : QuadraticMap R M N) :
    Q.similitudeGroup ≤ Q.polarBilin.similitudeGroup R := fun p hp ↦ by
  rw [mem_similitudeGroup_iff] at hp
  refine LinearMap.mem_similitudeGroup_iff.mpr fun x y ↦ ?_
  rw [polarBilin_apply_apply, polarBilin_apply_apply, polar, polar, ← map_add, hp, hp, hp,
    Units.smul_def, smul_sub, smul_sub]

end QuadraticMap

/-- **For a nondegenerate quadratic form of positive rank, the automorphism determines the
multiplier**: the projection `(g, c) ↦ g` is injective on similitudes. Nondegeneracy is in the sense
of `QuadraticForm.IsDiscrNondegenerate`, with no assumption on `2`. -/
theorem QuadraticForm.IsDiscrNondegenerate.similitudeToLinearEquiv_injective {R V ι : Type*}
    [CommRing R] [AddCommGroup V] [Module R V] [Finite ι] [Nonempty ι] {q : QuadraticForm R V}
    (hq : q.IsDiscrNondegenerate) (b : Module.Basis ι R V) :
    Function.Injective q.similitudeToLinearEquiv := by
  intro p p' h
  -- `(c - c') q(x) = 0` for every `x`, and the values of `q` generate the unit ideal.
  refine Subtype.ext (Prod.ext h (Units.ext (sub_eq_zero.mp
    (QuadraticForm.eq_zero_of_forall_mul_eq_zero b hq fun x ↦ ?_))))
  have hp := QuadraticMap.mem_similitudeGroup_iff.mp p.property x
  have hp' := QuadraticMap.mem_similitudeGroup_iff.mp p'.property x
  simp only [smul_eq_mul] at hp hp'
  rw [sub_mul, ← hp, ← hp', sub_eq_zero]
  exact congrArg (fun g : V ≃ₗ[R] V ↦ q (g x)) h

namespace QuadraticMap.IsometryEquiv

variable {R M₁ M₂ M₃ N : Type*} [CommSemiring R] [AddCommMonoid M₁] [Module R M₁]
  [AddCommMonoid M₂] [Module R M₂] [AddCommMonoid M₃] [Module R M₃] [AddCommMonoid N] [Module R N]
  {Q₁ : QuadraticMap R M₁ N} {Q₂ : QuadraticMap R M₂ N} {Q₃ : QuadraticMap R M₃ N}

/-- **Conjugation by an isometry preserves and reflects similitudes**: `(e g e⁻¹, c)` is a
similitude of `Q₂` exactly when `(g, c)` is a similitude of `Q₁`. -/
theorem autCongr_mem_similitudeGroup_iff (e : Q₁.IsometryEquiv Q₂) {g : M₁ ≃ₗ[R] M₁} {c : Rˣ} :
    (LinearEquiv.autCongr e.toLinearEquiv g, c) ∈ Q₂.similitudeGroup ↔
      (g, c) ∈ Q₁.similitudeGroup := by
  rw [mem_similitudeGroup_iff, mem_similitudeGroup_iff, e.toLinearEquiv.surjective.forall]
  simp only [LinearEquiv.autCongr_apply_apply, LinearEquiv.symm_apply_apply]
  simp only [coe_toLinearEquiv, map_app]

/-- **Isometric quadratic maps have isomorphic groups of similitudes**: conjugation by the isometry
on the linear component, and the identity on the multiplier. -/
def similitudeGroupCongr (e : Q₁.IsometryEquiv Q₂) : Q₁.similitudeGroup ≃* Q₂.similitudeGroup :=
  TauCeti.Subgroup.congrOfMapEq ((LinearEquiv.autCongr e.toLinearEquiv).prodCongr (.refl Rˣ)) <|
    Subgroup.map_equiv_eq_of_forall_mem_iff _ fun p ↦ by
      rw [MulEquiv.prodCongr_apply, MulEquiv.refl_apply, autCongr_mem_similitudeGroup_iff]

/-- The linear component of a transported similitude is the conjugate by the underlying linear
equivalence of the isometry. -/
theorem coe_similitudeGroupCongr_fst (e : Q₁.IsometryEquiv Q₂) (p : Q₁.similitudeGroup) :
    (e.similitudeGroupCongr p : (M₂ ≃ₗ[R] M₂) × Rˣ).1 =
      LinearEquiv.autCongr e.toLinearEquiv (p : (M₁ ≃ₗ[R] M₁) × Rˣ).1 := by
  rw [similitudeGroupCongr, TauCeti.Subgroup.coe_congrOfMapEq_apply, MulEquiv.prodCongr_apply]

/-- The value of the linear component of a transported similitude. -/
@[simp]
theorem coe_similitudeGroupCongr_fst_apply (e : Q₁.IsometryEquiv Q₂) (p : Q₁.similitudeGroup)
    (m : M₂) :
    (e.similitudeGroupCongr p : (M₂ ≃ₗ[R] M₂) × Rˣ).1 m =
      e ((p : (M₁ ≃ₗ[R] M₁) × Rˣ).1 (e.symm m)) := by
  simp [similitudeGroupCongr, TauCeti.Subgroup.coe_congrOfMapEq_apply,
    LinearEquiv.autCongr_apply_apply]

/-- Transport along an isometry preserves the multiplier. -/
@[simp]
theorem coe_similitudeGroupCongr_snd (e : Q₁.IsometryEquiv Q₂) (p : Q₁.similitudeGroup) :
    (e.similitudeGroupCongr p : (M₂ ≃ₗ[R] M₂) × Rˣ).2 = (p : (M₁ ≃ₗ[R] M₁) × Rˣ).2 := by
  simp [similitudeGroupCongr, TauCeti.Subgroup.coe_congrOfMapEq_apply]

/-- The linear component of a similitude transported back is the conjugate by the inverse
isometry. -/
@[simp]
theorem coe_similitudeGroupCongr_symm_fst_apply (e : Q₁.IsometryEquiv Q₂)
    (p : Q₂.similitudeGroup) (m : M₁) :
    (e.similitudeGroupCongr.symm p : (M₁ ≃ₗ[R] M₁) × Rˣ).1 m =
      e.symm ((p : (M₂ ≃ₗ[R] M₂) × Rˣ).1 (e m)) := by
  simp [similitudeGroupCongr, TauCeti.Subgroup.coe_congrOfMapEq_symm_apply]

/-- Transport back along an isometry preserves the multiplier. -/
@[simp]
theorem coe_similitudeGroupCongr_symm_snd (e : Q₁.IsometryEquiv Q₂) (p : Q₂.similitudeGroup) :
    (e.similitudeGroupCongr.symm p : (M₁ ≃ₗ[R] M₁) × Rˣ).2 = (p : (M₂ ≃ₗ[R] M₂) × Rˣ).2 := by
  simp [similitudeGroupCongr, TauCeti.Subgroup.coe_congrOfMapEq_symm_apply]

/-- Transporting similitudes along the identity isometry is the identity. -/
@[simp]
theorem similitudeGroupCongr_refl :
    (refl Q₁).similitudeGroupCongr = MulEquiv.refl Q₁.similitudeGroup :=
  MulEquiv.ext fun p ↦ Subtype.ext <| Prod.ext
    (LinearEquiv.ext fun m ↦ coe_similitudeGroupCongr_fst_apply _ p m)
    (coe_similitudeGroupCongr_snd _ p)

/-- Transport of similitudes respects composition of isometries. -/
@[simp]
theorem similitudeGroupCongr_trans (e₁₂ : Q₁.IsometryEquiv Q₂) (e₂₃ : Q₂.IsometryEquiv Q₃) :
    (e₁₂.trans e₂₃).similitudeGroupCongr =
      e₁₂.similitudeGroupCongr.trans e₂₃.similitudeGroupCongr := by
  refine MulEquiv.ext fun p ↦ Subtype.ext <| Prod.ext (LinearEquiv.ext fun m ↦ ?_) (by simp)
  rw [coe_similitudeGroupCongr_fst_apply, MulEquiv.trans_apply,
    coe_similitudeGroupCongr_fst_apply, coe_similitudeGroupCongr_fst_apply]
  -- Mathlib has no lemma evaluating `IsometryEquiv.trans`; it is by definition the composite.
  rfl

/-- Inverting transport of similitudes is transport along the inverse isometry. -/
theorem similitudeGroupCongr_symm (e : Q₁.IsometryEquiv Q₂) :
    e.similitudeGroupCongr.symm = e.symm.similitudeGroupCongr := by
  refine MulEquiv.ext fun p ↦ Subtype.ext <| Prod.ext (LinearEquiv.ext fun m ↦ ?_) (by simp)
  rw [coe_similitudeGroupCongr_symm_fst_apply, coe_similitudeGroupCongr_fst_apply]
  -- `e.symm.symm` is `e` by definition; Mathlib has no lemma for it.
  rfl

end QuadraticMap.IsometryEquiv
