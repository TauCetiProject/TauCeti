/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.FixingSubgroup
public import Mathlib.LinearAlgebra.Determinant
public import TauCeti.LinearAlgebra.Prod.Shear
import TauCeti.LinearAlgebra.Determinant.Prod

/-!
# Block-triangular parametrization of pointwise fixing subgroups

Given a submodule `H ≤ V` and a linear equivalence `e : V ≃ₗ[k] H × W` identifying `H` with the
first factor (`∀ h : H, e h = (h, 0)`), the pointwise fixer
`fixingSubgroup (Module.End k V)ˣ (H : Set V)` is parametrized bijectively by
`(Module.End k W)ˣ × (W →ₗ[k] H)` via block upper triangular automorphisms
(`LinearEquiv.fixingSubgroupEquivProd`), with determinant equal to the determinant of the
`W`-block (`LinearEquiv.det_fixingSubgroupEquivProd`).

## Main definitions and results

* `LinearEquiv.conj_apply_inl_of_mem_fixingSubgroup`: `e.conj u (h, 0) = (h, 0)` for `u` fixing `H`.
* `LinearEquiv.fixingSubgroupEquivProd`: bijection
  `((Module.End k W)ˣ × (W →ₗ[k] H)) ≃ fixingSubgroup (Module.End k V)ˣ (H : Set V)`.
* `LinearEquiv.coe_fixingSubgroupEquivProd_apply`,
  `LinearEquiv.fixingSubgroupEquivProd_symm_apply_fst`,
  `LinearEquiv.fixingSubgroupEquivProd_symm_apply_snd`: characterizing lemmas.
* `LinearEquiv.det_fixingSubgroupEquivProd`: determinant formula.
-/

public section

namespace LinearEquiv

section FixingSubgroup

variable {k V W : Type*} [CommRing k] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] {H : Submodule k V}

/-- If `u` fixes `H` pointwise and `e` identifies `H` with `H × {0}`, then `e.conj u` fixes
`(h, 0)`. -/
theorem conj_apply_inl_of_mem_fixingSubgroup (e : V ≃ₗ[k] H × W) (he : ∀ h : H, e h = (h, 0))
    {u : (Module.End k V)ˣ} (hu : u ∈ fixingSubgroup (Module.End k V)ˣ (H : Set V)) (h : H) :
    e.conj (u : Module.End k V) (h, 0) = (h, 0) := by
  have hfix : (u : Module.End k V) h = h := (mem_fixingSubgroup_iff _).mp hu h h.property
  simp [LinearEquiv.conj_apply, e.symm_apply_eq.mpr (he h).symm, hfix, he]

/-- If `u` fixes `H` pointwise and `e` identifies `H` with `H × {0}`, then `e.conj u` acts on
`p : H × W` as `(p.1 + (e.conj u (0, p.2)).1, (e.conj u (0, p.2)).2)`. -/
theorem conj_apply_of_mem_fixingSubgroup (e : V ≃ₗ[k] H × W) (he : ∀ h : H, e h = (h, 0))
    {u : (Module.End k V)ˣ} (hu : u ∈ fixingSubgroup (Module.End k V)ˣ (H : Set V)) (p : H × W) :
    e.conj (u : Module.End k V) p =
      (p.1 + (e.conj (u : Module.End k V) (0, p.2)).1,
        (e.conj (u : Module.End k V) (0, p.2)).2) := by
  have hp : p = (p.1, 0) + (0, p.2) := by ext <;> simp
  conv_lhs => rw [hp, map_add]
  rw [conj_apply_inl_of_mem_fixingSubgroup e he hu p.1]
  ext <;> simp

private theorem conj_snd_comp_inr_mul (e : V ≃ₗ[k] H × W) (he : ∀ h : H, e h = (h, 0))
    {u v : (Module.End k V)ˣ} (hu : u ∈ fixingSubgroup (Module.End k V)ˣ (H : Set V)) (c : W) :
    (e.conj (u : Module.End k V) (0, (e.conj (v : Module.End k V) (0, c)).snd)).snd =
      (e.conj ((u * v : (Module.End k V)ˣ) : Module.End k V) (0, c)).snd := by
  have hmul : e.conj ((u * v : (Module.End k V)ˣ) : Module.End k V) (0, c) =
      e.conj (u : Module.End k V) (e.conj (v : Module.End k V) (0, c)) := by
    simp [LinearEquiv.conj_apply]
  conv_rhs => rw [hmul, conj_apply_of_mem_fixingSubgroup e he hu]

/-- Given `e : V ≃ₗ[k] H × W` identifying `H` with the first factor, the pointwise fixer
`fixingSubgroup (Module.End k V)ˣ (H : Set V)` is parametrized bijectively by
`(Module.End k W)ˣ × (W →ₗ[k] H)` via block upper triangular automorphisms. -/
def fixingSubgroupEquivProd (e : V ≃ₗ[k] H × W) (he : ∀ h : H, e h = (h, 0)) :
    ((Module.End k W)ˣ × (W →ₗ[k] H)) ≃ fixingSubgroup (Module.End k V)ˣ (H : Set V) where
  toFun p :=
    ⟨{ val := e.symm.conj (Module.End.blockTriangular (1 : Module.End k H) p.fst.val p.snd)
       inv := e.symm.conj (Module.End.blockTriangular (1 : Module.End k H) p.fst⁻¹.val
         (-p.snd.comp p.fst⁻¹.val))
       val_inv := LinearMap.ext fun v ↦ by
         have h1 : p.fst.val (p.fst⁻¹.val (e v).snd) = (e v).snd :=
           LinearMap.congr_fun p.fst.mul_inv (e v).snd
         simp [LinearEquiv.conj_apply, h1, -Units.val_inv_eq_inv_val]
       inv_val := LinearMap.ext fun v ↦ by
         have h1 : p.fst⁻¹.val (p.fst.val (e v).snd) = (e v).snd :=
           LinearMap.congr_fun p.fst.inv_mul (e v).snd
         simp [LinearEquiv.conj_apply, h1, -Units.val_inv_eq_inv_val] },
     (mem_fixingSubgroup_iff _).mpr fun v hv ↦ by
       simp [LinearEquiv.conj_apply, he ⟨v, hv⟩, e.symm_apply_eq.mpr (he ⟨v, hv⟩).symm]⟩
  invFun u :=
    ({ val := (LinearMap.snd k H W).comp ((e.conj u.val.val).comp (LinearMap.inr k H W))
       inv := (LinearMap.snd k H W).comp ((e.conj u.val⁻¹.val).comp (LinearMap.inr k H W))
       val_inv := LinearMap.ext fun c ↦ by
         simpa [LinearEquiv.conj_apply] using
           conj_snd_comp_inr_mul e he u.property (v := u.val⁻¹) c
       inv_val := LinearMap.ext fun c ↦ by
         simpa [LinearEquiv.conj_apply] using
           conj_snd_comp_inr_mul e he (inv_mem u.property) (v := u.val) c },
     (LinearMap.fst k H W).comp ((e.conj u.val.val).comp (LinearMap.inr k H W)))
  left_inv p := by
    refine Prod.ext (Units.ext (LinearMap.ext fun c ↦ ?_)) (LinearMap.ext fun c ↦ ?_) <;>
      simp [LinearEquiv.conj_apply]
  right_inv u := Subtype.ext <| Units.ext <| LinearMap.ext fun v ↦ by
    simpa [LinearEquiv.conj_apply] using
      congrArg e.symm (conj_apply_of_mem_fixingSubgroup e he u.property (e v)).symm

/-- Underlying endomorphism of `e.fixingSubgroupEquivProd he p`. -/
@[simp]
theorem coe_fixingSubgroupEquivProd_apply (e : V ≃ₗ[k] H × W) (he : ∀ h : H, e h = (h, 0))
    (p : (Module.End k W)ˣ × (W →ₗ[k] H)) :
    ((e.fixingSubgroupEquivProd he p).val : Module.End k V) =
      e.symm.conj (Module.End.blockTriangular (1 : Module.End k H) p.fst.val p.snd) :=
  (rfl)

/-- The `W`-block of `(e.fixingSubgroupEquivProd he).symm u`. -/
@[simp]
theorem fixingSubgroupEquivProd_symm_apply_fst (e : V ≃ₗ[k] H × W) (he : ∀ h : H, e h = (h, 0))
    (u : fixingSubgroup (Module.End k V)ˣ (H : Set V)) :
    (((e.fixingSubgroupEquivProd he).symm u).fst : Module.End k W) =
      (LinearMap.snd k H W).comp ((e.conj u.val.val).comp (LinearMap.inr k H W)) :=
  (rfl)

/-- The `W →ₗ[k] H` shear block of `(e.fixingSubgroupEquivProd he).symm u`. -/
@[simp]
theorem fixingSubgroupEquivProd_symm_apply_snd (e : V ≃ₗ[k] H × W) (he : ∀ h : H, e h = (h, 0))
    (u : fixingSubgroup (Module.End k V)ˣ (H : Set V)) :
    ((e.fixingSubgroupEquivProd he).symm u).snd =
      (LinearMap.fst k H W).comp ((e.conj u.val.val).comp (LinearMap.inr k H W)) :=
  (rfl)

end FixingSubgroup

/-- The determinant of `e.fixingSubgroupEquivProd he (g, x)` equals the determinant of its
quotient-block automorphism `g : (Module.End k W)ˣ`. -/
theorem det_fixingSubgroupEquivProd {k V W : Type*} [Field k] [AddCommGroup V] [Module k V]
    [Module.Finite k V] [AddCommGroup W] [Module k W] {H : Submodule k V}
    (e : V ≃ₗ[k] H × W) (he : ∀ h : H, e h = (h, 0)) (g : (Module.End k W)ˣ) (x : W →ₗ[k] H) :
    LinearMap.det ((e.fixingSubgroupEquivProd he (g, x)).val : Module.End k V) =
      LinearMap.det (g : Module.End k W) := by
  have : Module.Finite k W :=
    Module.Finite.of_surjective ((LinearMap.snd k H W).comp e.toLinearMap)
      fun w ↦ ⟨e.symm (0, w), by simp⟩
  rw [coe_fixingSubgroupEquivProd_apply, LinearEquiv.conj_apply, LinearMap.comp_assoc,
    LinearMap.det_conj, Module.End.det_blockTriangular, map_one, one_mul]

end LinearEquiv
