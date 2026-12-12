/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Star.Unitary
public import TauCeti.Algebra.Star.Rosati
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Isometries of a real algebra with a positive involution

Let `E` be a real algebra with an `ℝ`-linear involution `star` and a linear functional
`t : E →ₗ[ℝ] ℝ` which is cyclic, `t (x * y) = t (y * x)`, and positive,
`t (x * star x) > 0` for `x ≠ 0`. This is the shape of `ℝ ⊗_ℚ End⁰(A)` for a polarized abelian
variety `A`, with the Rosati involution and the trace, and of every real matrix algebra with its
transpose and trace. The isometries of `E` are its unitary elements, `star u * u = 1`, and its
positive similitudes are the units `f` with `star f * f` a positive real scalar.

Every unit `f` of `E` is the product `f = u * r` of a unitary element `u` and a Rosati-positive
unit `r`, namely the Rosati-positive square root of `star f * f`, and this decomposition is unique.
The correction `u = f * r⁻¹` preserves intertwining relations: if `f * a = b * f` and
`f * star a = star b * f`, then also `u * a = b * u`. A positive similitude is a positive real
multiple of a unitary element.

If `E` is finite-dimensional, then for every topology making `E` a Hausdorff topological ring and
a topological vector space, the unitary group of `E` is compact: unitary elements satisfy
`t (u * star u) = t 1`, and the positive definite quadratic form `x ↦ t (x * star x)` has
compact sublevel sets. Hence the group of positive similitudes of `E` is compact modulo the
positive reals.

## Main results

* `IsLeftRegular.isRosatiPositive_star_mul_self`: `star f * f` is Rosati-positive when `f` is left
  regular.
* `TauCeti.exists_mem_unitary_isRosatiPositive_mul_eq`: every unit is `u * r` with `u` unitary and
  `r` a Rosati-positive unit squaring to `star f * f`, and `u` intertwines every pair `a`, `b`
  intertwined by `f` together with their adjoints.
* `TauCeti.eq_and_eq_of_mul_eq_mul`: uniqueness of this decomposition.
* `TauCeti.inv_sqrt_smul_mem_unitary`: a positive similitude with multiplier `c` is `√c` times a
  unitary element.
* `TauCeti.isCompact_unitary`: in finite dimension, the unitary group is compact.

## References

* M. Kisin, K. Madapusi Pera and S. W. Shin, *Honda–Tate theory for Shimura varieties*,
  Duke Math. J. 171 (2022), §2.1.3 and the proof of Lemma 2.3.13.
* J. S. Milne, *Abelian Varieties* (2008), §14, for the positivity of the Rosati involution.
-/

public section

variable {E : Type*} [Ring E] [Algebra ℝ E] [StarRing E] {t : E →ₗ[ℝ] ℝ}

/-- For a cyclic positive functional, `star f * f` is Rosati-positive for every left regular `f`,
in particular for every unit `f`. -/
theorem IsLeftRegular.isRosatiPositive_star_mul_self (hcyc : ∀ x y : E, t (x * y) = t (y * x))
    (hpos : ∀ x : E, x ≠ 0 → 0 < t (x * star x)) {f : E} (hf : IsLeftRegular f) :
    TauCeti.IsRosatiPositive t (star f * f) := by
  refine ⟨.star_mul_self f, fun x hx ↦ ?_⟩
  have hfx : f * x ≠ 0 := fun h ↦ hx (hf (h.trans (mul_zero f).symm))
  -- Cycling `star f` to the end turns the form into `t ((f * x) * star (f * x))`.
  have heq : t (star f * f * x * star x) = t ((f * x) * star (f * x)) := by
    rw [star_mul, mul_assoc, mul_assoc, hcyc]
    simp only [mul_assoc]
  exact heq ▸ hpos _ hfx

namespace TauCeti

section Polar

variable [StarModule ℝ E] [Algebra.IsIntegral ℝ E]

/-- **Polar decomposition.** For a cyclic positive functional on a real algebra with involution,
integral over `ℝ`, every unit `f` is `u * r` with `u` unitary and `r` a Rosati-positive unit with
`r * r = star f * f`. Moreover `u` intertwines `a` and `b` whenever `f` intertwines both `a` with
`b` and `star a` with `star b`. -/
theorem exists_mem_unitary_isRosatiPositive_mul_eq (hcyc : ∀ x y : E, t (x * y) = t (y * x))
    (hpos : ∀ x : E, x ≠ 0 → 0 < t (x * star x)) (f : Eˣ) :
    ∃ u ∈ unitary E, ∃ r : Eˣ, IsRosatiPositive t (r : E) ∧ (r : E) * r = star (f : E) * f ∧
      (f : E) = u * r ∧ ∀ a b : E, (f : E) * a = b * f → (f : E) * star a = star b * f →
        u * a = b * u := by
  set s := star (f : E) * f with hs_def
  have hs : IsRosatiPositive t s := f.isUnit.isRegular.left.isRosatiPositive_star_mul_self hcyc hpos
  obtain ⟨r, hr, hrr, -, -, hcomm, -⟩ := hs.exists_sqrt hcyc hpos (Algebra.IsIntegral.isIntegral s)
  have hrinv : IsSelfAdjoint ((r⁻¹ : Eˣ) : E) := Ring.inverse_unit r ▸ hr.isSelfAdjoint.ringInverse
  refine ⟨(f : E) * ↑r⁻¹, ?_, r, hr, hrr, by simp, fun a b hab hab' ↦ ?_⟩
  · -- `star (f r⁻¹) (f r⁻¹) = r⁻¹ s r⁻¹ = r⁻¹ r r r⁻¹ = 1`.
    refine ((f * r⁻¹).isUnit.mem_unitary_iff_star_mul_self).mpr ?_
    rw [Units.val_mul, star_mul, hrinv.star_eq, mul_assoc, ← mul_assoc (star (f : E)), ← hs_def,
      ← hrr]
    simp [mul_assoc]
  · -- `s` commutes with `a`, hence so does `r⁻¹`.
    have hsa : Commute a s := by
      have h := congrArg star hab'
      simp only [star_mul, star_star] at h
      rw [Commute, SemiconjBy, hs_def, ← mul_assoc, h, mul_assoc, ← hab, mul_assoc]
    rw [mul_assoc, ← (hcomm a hsa).2.eq, ← mul_assoc, hab, mul_assoc]

/-- **Uniqueness of the polar decomposition.** If `u * r = u' * r'` with `u`, `u'` unitary and
`r`, `r'` Rosati-positive, then `u = u'` and `r = r'`. -/
theorem eq_and_eq_of_mul_eq_mul (hpos : ∀ x : E, x ≠ 0 → 0 < t (x * star x)) {u u' r r' : E}
    (hu : u ∈ unitary E) (hu' : u' ∈ unitary E) (hr : IsRosatiPositive t r)
    (hr' : IsRosatiPositive t r') (h : u * r = u' * r') : u = u' ∧ r = r' := by
  -- Both `r * r` and `r' * r'` equal `star (u r) (u r)`.
  have hsq (v w : E) (hv : v ∈ unitary E) (hw : IsSelfAdjoint w) :
      star (v * w) * (v * w) = w * w := by
    rw [star_mul, hw.star_eq, mul_assoc, ← mul_assoc (star v), Unitary.star_mul_self_of_mem hv,
      one_mul]
  have hrr : r = r' := hr.eq_of_mul_self_eq_mul_self hpos hr'
    (Algebra.IsIntegral.isIntegral _) (by rw [← hsq u r hu hr.isSelfAdjoint, h,
      hsq u' r' hu' hr'.isSelfAdjoint])
  subst hrr
  exact ⟨(hr.isUnit (Algebra.IsIntegral.isIntegral r)).mul_left_injective h, rfl⟩

end Polar

/-- A positive similitude is a positive real multiple of a unitary element: if `f` is a unit with
`star f * f = c` for a real `c > 0`, then `(√c)⁻¹ • f` is unitary. -/
theorem inv_sqrt_smul_mem_unitary [StarModule ℝ E] {f : E} (hf : IsUnit f) {c : ℝ} (hc : 0 < c)
    (h : star f * f = algebraMap ℝ E c) : (√c)⁻¹ • f ∈ unitary E := by
  have hsc : (√c)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hc).ne'
  have hu : IsUnit ((√c)⁻¹ • f) := by
    rw [Algebra.smul_def]
    exact ((isUnit_iff_ne_zero.mpr hsc).map (algebraMap ℝ E)).mul hf
  refine hu.mem_unitary_iff_star_mul_self.mpr ?_
  have hcc : (√c)⁻¹ * (√c)⁻¹ * c = 1 := by
    rw [← mul_inv, Real.mul_self_sqrt hc.le, inv_mul_cancel₀ hc.ne']
  rw [star_smul, star_trivial, smul_mul_smul_comm, h, Algebra.smul_def, ← map_mul, hcc, map_one]

section Similitude

variable [StarModule ℝ E]

variable (E) in
/-- The **positive similitudes** of a real algebra with involution: the units `f` with
`star f * f = c` for a real `c > 0`, the multiplier of `f`. They form a subgroup of the units
containing the unitary elements and the nonzero real scalars. -/
def positiveSimilitudes : Subgroup Eˣ where
  carrier := {f | ∃ c : ℝ, 0 < c ∧ star (f : E) * f = algebraMap ℝ E c}
  one_mem' := ⟨1, one_pos, by simp⟩
  mul_mem' := by
    rintro f g ⟨c, hc, hf⟩ ⟨d, hd, hg⟩
    refine ⟨c * d, mul_pos hc hd, ?_⟩
    rw [Units.val_mul, star_mul, mul_assoc, ← mul_assoc (star (f : E)), hf, Algebra.left_comm,
      hg, ← map_mul]
  inv_mem' := by
    rintro f ⟨c, hc, hf⟩
    refine ⟨c⁻¹, inv_pos.mpr hc, ?_⟩
    have hc0 : algebraMap ℝ E c * algebraMap ℝ E c⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hc.ne', map_one]
    -- The inverse of `f` is `c⁻¹ * star f`, so `f * star f = c` as well.
    have hinv : ((f⁻¹ : Eˣ) : E) = algebraMap ℝ E c⁻¹ * star (f : E) :=
      Units.inv_eq_of_mul_eq_one_left (by rw [mul_assoc, hf, ← map_mul, inv_mul_cancel₀ hc.ne',
        map_one])
    have hf' : (f : E) * star (f : E) = algebraMap ℝ E c := by
      have h := f.mul_inv
      rw [hinv, Algebra.left_comm] at h
      rw [← one_mul ((f : E) * _), ← hc0, mul_assoc, h, mul_one]
    rw [hinv, star_mul, star_star, ← algebraMap_star_comm, star_trivial, ← Algebra.commutes,
      mul_assoc, Algebra.left_comm (f : E), hf', ← map_mul, ← map_mul, inv_mul_cancel₀ hc.ne',
      mul_one]

/-- A unit is a positive similitude exactly when `star f * f` is a positive real scalar. -/
theorem mem_positiveSimilitudes_iff {f : Eˣ} :
    f ∈ positiveSimilitudes E ↔ ∃ c : ℝ, 0 < c ∧ star (f : E) * f = algebraMap ℝ E c :=
  Iff.rfl

end Similitude

section Compact

variable [StarModule ℝ E] [TopologicalSpace E] [IsTopologicalRing E] [T2Space E]
  [ContinuousSMul ℝ E] [FiniteDimensional ℝ E]

/-- The involution of a finite-dimensional real algebra is continuous: it is `ℝ`-linear. -/
private theorem continuous_star' : Continuous (star : E → E) :=
  ({ toFun := star
     map_add' := star_add
     map_smul' := fun c x ↦ by simp [star_smul] } : E →ₗ[ℝ] E).continuous_of_finiteDimensional

/-- The quadratic form `x ↦ t (x * star x)` of a positive functional on a finite-dimensional real
algebra with involution has compact sublevel sets. -/
private theorem isCompact_setOf_le (hpos : ∀ x : E, x ≠ 0 → 0 < t (x * star x)) (C : ℝ) :
    IsCompact {x : E | t (x * star x) ≤ C} := by
  set q : E → ℝ := fun x ↦ t (x * star x) with hq_def
  have hqc : Continuous q :=
    t.continuous_of_finiteDimensional.comp (continuous_id.mul continuous_star')
  have hqs (c : ℝ) (x : E) : q (c • x) = c ^ 2 * q x := by
    simp only [hq_def, star_smul, star_trivial, smul_mul_smul_comm, map_smul, smul_eq_mul, sq]
  have hclosed : IsClosed {x : E | q x ≤ C} := isClosed_le hqc continuous_const
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact Set.Subsingleton.isCompact fun _ _ _ _ ↦ Subsingleton.elim _ _
  -- Compare `q` with the sup norm of the coordinates in a basis.
  let e : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) :=
    (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv
  have : Nonempty (Fin (Module.finrank ℝ E)) := ⟨⟨0, Module.finrank_pos⟩⟩
  have hne : (Metric.sphere (0 : Fin (Module.finrank ℝ E) → ℝ) 1).Nonempty := by
    obtain ⟨y, hy⟩ := exists_ne (0 : Fin (Module.finrank ℝ E) → ℝ)
    exact ⟨‖y‖⁻¹ • y, by simp [norm_smul, hy]⟩
  obtain ⟨y₀, hy₀, hmin⟩ := (isCompact_sphere (0 : Fin (Module.finrank ℝ E) → ℝ) 1).exists_isMinOn
    hne (hqc.comp e.symm.continuous).continuousOn
  set m := q (e.symm y₀)
  have hm : 0 < m := hpos _ (by
    rw [ne_eq, e.symm.map_eq_zero_iff]
    rintro rfl
    simp at hy₀)
  -- On the sublevel set, `m ‖e x‖² ≤ q x ≤ C`.
  have hbound (x : E) (hx : q x ≤ C) : ‖e x‖ ≤ √(C / m) := by
    rw [← abs_norm]
    refine Real.abs_le_sqrt ((le_div_iff₀ hm).mpr ?_)
    rcases eq_or_ne (e x) 0 with h0 | h0
    · obtain rfl : x = 0 := e.map_eq_zero_iff.mp h0
      simpa [hq_def] using hx
    have hnorm : ‖e x‖ ≠ 0 := norm_ne_zero_iff.mpr h0
    have h1 : m ≤ q (e.symm (‖e x‖⁻¹ • e x)) := hmin (by simp [norm_smul, hnorm])
    rw [map_smul, hqs, e.symm_apply_apply] at h1
    calc ‖e x‖ ^ 2 * m ≤ ‖e x‖ ^ 2 * ((‖e x‖⁻¹) ^ 2 * q x) := by gcongr
      _ = q x := by field_simp
      _ ≤ C := hx
  have hK : IsCompact (e ⁻¹' Metric.closedBall 0 √(C / m)) :=
    e.toHomeomorph.isCompact_preimage.mpr (isCompact_closedBall _ _)
  exact hK.of_isClosed_subset hclosed fun x hx ↦ by simpa using hbound x hx

/-- **Compactness of the isometry group.** For a positive functional `t` on a finite-dimensional
real algebra with involution, the unitary elements form a compact set, for every topology making
the algebra a Hausdorff topological ring and topological vector space. -/
theorem isCompact_unitary (hpos : ∀ x : E, x ≠ 0 → 0 < t (x * star x)) :
    IsCompact (unitary E : Set E) := by
  have : ContinuousStar E := ⟨continuous_star'⟩
  refine (isCompact_setOf_le hpos (t 1)).of_isClosed_subset isClosed_unitary fun u hu ↦ ?_
  simp [Unitary.mul_star_self_of_mem hu]

/-- **The positive similitudes are compact modulo scalars.** For a positive functional `t` on a
finite-dimensional real algebra with involution, the quotient of the group of positive similitudes
by the nonzero real scalars is compact. -/
theorem compactSpace_positiveSimilitudes_quotient (hpos : ∀ x : E, x ≠ 0 → 0 < t (x * star x)) :
    CompactSpace (positiveSimilitudes E ⧸
      (Units.map (algebraMap ℝ E).toMonoidHom).range.subgroupOf (positiveSimilitudes E)) := by
  have : ContinuousStar E := ⟨continuous_star'⟩
  have : CompactSpace (unitary E) := isCompact_iff_compactSpace.mp (isCompact_unitary hpos)
  let φ : unitary E → positiveSimilitudes E := fun u ↦ ⟨Unitary.toUnits u, 1, one_pos, by simp⟩
  have hφ : Continuous φ := Continuous.subtype_mk
    (Units.continuous_iff.mpr ⟨continuous_subtypeVal, continuous_subtypeVal.comp continuous_inv⟩) _
  -- A similitude with multiplier `c` is `√c` times the unitary element `(√c)⁻¹ • f`.
  have hsurj : Function.Surjective fun u ↦ (QuotientGroup.mk (φ u) : _ ⧸
      (Units.map (algebraMap ℝ E).toMonoidHom).range.subgroupOf (positiveSimilitudes E)) := by
    intro x
    obtain ⟨⟨f, c, hc, hf⟩, rfl⟩ := QuotientGroup.mk_surjective x
    refine ⟨⟨_, inv_sqrt_smul_mem_unitary f.isUnit hc hf⟩, QuotientGroup.eq.mpr ?_⟩
    rw [Subgroup.mem_subgroupOf]
    refine ⟨Units.mk0 √c (Real.sqrt_pos.mpr hc).ne', Units.ext ?_⟩
    have hsc : √c = (√c)⁻¹ * c :=
      (eq_inv_mul_iff_mul_eq₀ (Real.sqrt_pos.mpr hc).ne').mpr (Real.mul_self_sqrt hc.le)
    simp only [φ, Algebra.smul_def, Units.coe_map, Units.val_mk0, Subgroup.coe_mul,
      Subgroup.coe_inv, Units.val_mul, Unitary.val_inv_toUnits_apply, ← Unitary.star_eq_inv,
      Unitary.coe_star, star_mul, ← algebraMap_star_comm, star_trivial, mul_assoc,
      Algebra.left_comm (star (f : E)), hf, ← map_mul, ← hsc, RingHom.coe_toMonoidHom]
  exact ⟨hsurj.range_eq ▸ isCompact_range (QuotientGroup.continuous_mk.comp hφ)⟩

end Compact

end TauCeti
