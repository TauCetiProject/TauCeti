/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Basic
import TauCeti.Algebra.Group.Subgroup.Map

/-!
# Similitudes of a quadratic map

A *similitude* of a quadratic map `Q : M → N` over a commutative ring `R` is a pair `(g, c)` of a
linear automorphism `g` of `M` and a unit `c` of `R` with `Q (g m) = c • Q m` for all `m`. The unit
`c` is the *multiplier*. It is part of the data, because `g` need not determine it: for `Q = 0`
every unit is a multiplier of every automorphism. The similitudes with multiplier `1` are the
orthogonal group `TauCeti.QuadraticMap.orthogonalGroup Q`.

For bilinear and sesquilinear forms the analogous group is `LinearMap.similitudeGroup`. A similitude
of `Q` is one of the polar form of `Q`; the converse can fail when `2` is a zero divisor.

## Main declarations

* `TauCeti.QuadraticMap.similitudeGroup`: the group of similitudes `(g, c)`.
* `TauCeti.QuadraticMap.similitudeMultiplier`: the multiplier `(g, c) ↦ c`.
* `TauCeti.QuadraticMap.kerSimilitudeMultiplierMulEquiv`: its kernel is the orthogonal group.
* `QuadraticMap.IsometryEquiv.similitudeGroupCongr`: isometric quadratic maps have isomorphic
  groups of similitudes.
-/

public section

namespace TauCeti

namespace QuadraticMap

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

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

/-- **The multiplier** `(g, c) ↦ c` of a similitude. -/
def similitudeMultiplier : similitudeGroup Q →* Rˣ :=
  (MonoidHom.snd _ _).comp (similitudeGroup Q).subtype

/-- The multiplier of a similitude is its unit component. -/
@[simp]
theorem similitudeMultiplier_apply (p : similitudeGroup Q) :
    similitudeMultiplier Q p = (p : (M ≃ₗ[R] M) × Rˣ).2 :=
  (rfl)

/-- **The orthogonal group is the kernel of the multiplier**: `(g, 1) ↦ g` identifies the
similitudes with multiplier `1` with the orthogonal automorphisms. -/
def kerSimilitudeMultiplierMulEquiv : (similitudeMultiplier Q).ker ≃* orthogonalGroup Q where
  toFun p := ⟨((p : similitudeGroup Q) : (M ≃ₗ[R] M) × Rˣ).1,
    mk_one_mem_similitudeGroup_iff.mp <| by
      -- Membership in the kernel is by definition the equation `c = 1`.
      have h : ((p : similitudeGroup Q) : (M ≃ₗ[R] M) × Rˣ).2 = 1 := p.property
      rw [← h]
      exact (p : similitudeGroup Q).property⟩
  invFun g := ⟨⟨(g, 1), mk_one_mem_similitudeGroup_iff.mpr g.property⟩, rfl⟩
  left_inv p := Subtype.ext <| Subtype.ext <| Prod.ext rfl (Eq.symm p.property)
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

end QuadraticMap

end TauCeti

namespace QuadraticMap.IsometryEquiv

variable {R M₁ M₂ N : Type*} [CommRing R] [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂]
  [Module R M₂] [AddCommGroup N] [Module R N] {Q₁ : QuadraticMap R M₁ N} {Q₂ : QuadraticMap R M₂ N}

open TauCeti.QuadraticMap (similitudeGroup mem_similitudeGroup_iff)

/-- Conjugation by an isometric equivalence carries the similitudes of `Q₁` onto those of `Q₂`. -/
private theorem map_similitudeGroup (e : Q₁.IsometryEquiv Q₂) :
    (similitudeGroup Q₁).map
        ((LinearEquiv.autCongr e.toLinearEquiv).prodCongr (MulEquiv.refl Rˣ) : _ →* _) =
      similitudeGroup Q₂ := by
  have key : ∀ x : M₁, Q₂ (e.toLinearEquiv x) = Q₁ x := e.map_app
  ext p
  refine (Subgroup.mem_map_equiv (f := (LinearEquiv.autCongr e.toLinearEquiv).prodCongr
    (MulEquiv.refl Rˣ))).trans ?_
  rw [mem_similitudeGroup_iff, mem_similitudeGroup_iff]
  refine (forall_congr' fun x ↦ ?_).trans e.toLinearEquiv.toEquiv.forall_congr_right
  -- `MulEquiv.prodCongr` acts componentwise by definition, and so does its inverse.
  change Q₁ ((LinearEquiv.autCongr e.toLinearEquiv).symm p.1 x) = (p.2 : R) • Q₁ x ↔
    Q₂ (p.1 (e.toLinearEquiv x)) = (p.2 : R) • Q₂ (e.toLinearEquiv x)
  rw [LinearEquiv.autCongr_symm_apply_apply, ← key, ← key, LinearEquiv.apply_symm_apply]

/-- **Conjugation by an isometry preserves and reflects similitudes**: `(e g e⁻¹, c)` is a
similitude of `Q₂` exactly when `(g, c)` is a similitude of `Q₁`. -/
theorem autCongr_mem_similitudeGroup_iff (e : Q₁.IsometryEquiv Q₂) {g : M₁ ≃ₗ[R] M₁} {c : Rˣ} :
    (LinearEquiv.autCongr e.toLinearEquiv g, c) ∈ similitudeGroup Q₂ ↔
      (g, c) ∈ similitudeGroup Q₁ := by
  rw [← map_similitudeGroup e]
  exact Subgroup.mem_map_iff_mem (f := ((LinearEquiv.autCongr e.toLinearEquiv).prodCongr
    (MulEquiv.refl Rˣ)).toMonoidHom) (MulEquiv.injective _) (x := (g, c))

/-- **Conjugation by an isometry preserves and reflects orthogonality**: `e g e⁻¹` is orthogonal
for `Q₂` exactly when `g` is orthogonal for `Q₁`. -/
theorem autCongr_mem_orthogonalGroup_iff (e : Q₁.IsometryEquiv Q₂) {g : M₁ ≃ₗ[R] M₁} :
    LinearEquiv.autCongr e.toLinearEquiv g ∈ TauCeti.QuadraticMap.orthogonalGroup Q₂ ↔
      g ∈ TauCeti.QuadraticMap.orthogonalGroup Q₁ := by
  rw [← TauCeti.QuadraticMap.mk_one_mem_similitudeGroup_iff, autCongr_mem_similitudeGroup_iff,
    TauCeti.QuadraticMap.mk_one_mem_similitudeGroup_iff]

/-- **Isometric quadratic maps have isomorphic groups of similitudes**: conjugation by the isometry
on the linear component, and the identity on the multiplier. -/
def similitudeGroupCongr (e : Q₁.IsometryEquiv Q₂) : similitudeGroup Q₁ ≃* similitudeGroup Q₂ :=
  TauCeti.Subgroup.congrOfMapEq
    ((LinearEquiv.autCongr e.toLinearEquiv).prodCongr (MulEquiv.refl Rˣ)) (map_similitudeGroup e)

/-- The linear component of a transported similitude is the conjugate by the isometry. -/
@[simp]
theorem coe_similitudeGroupCongr_fst_apply (e : Q₁.IsometryEquiv Q₂) (p : similitudeGroup Q₁)
    (m : M₂) :
    (e.similitudeGroupCongr p : (M₂ ≃ₗ[R] M₂) × Rˣ).1 m =
      e ((p : (M₁ ≃ₗ[R] M₁) × Rˣ).1 (e.symm m)) := by
  rw [similitudeGroupCongr, TauCeti.Subgroup.coe_congrOfMapEq_apply]
  -- `MulEquiv.prodCongr` acts componentwise by definition.
  exact LinearEquiv.autCongr_apply_apply e.toLinearEquiv _ m

/-- Transport along an isometry preserves the multiplier. -/
@[simp]
theorem coe_similitudeGroupCongr_snd (e : Q₁.IsometryEquiv Q₂) (p : similitudeGroup Q₁) :
    (e.similitudeGroupCongr p : (M₂ ≃ₗ[R] M₂) × Rˣ).2 = (p : (M₁ ≃ₗ[R] M₁) × Rˣ).2 := by
  rw [similitudeGroupCongr, TauCeti.Subgroup.coe_congrOfMapEq_apply]
  -- `MulEquiv.prodCongr` acts componentwise by definition.
  rfl

/-- The identity isometry transports similitudes trivially. -/
@[simp]
theorem similitudeGroupCongr_refl :
    (refl Q₁).similitudeGroupCongr = MulEquiv.refl (similitudeGroup Q₁) :=
  MulEquiv.ext fun p ↦ Subtype.ext <| Prod.ext
    (LinearEquiv.ext fun m ↦ coe_similitudeGroupCongr_fst_apply _ p m)
    (coe_similitudeGroupCongr_snd _ p)

end QuadraticMap.IsometryEquiv
