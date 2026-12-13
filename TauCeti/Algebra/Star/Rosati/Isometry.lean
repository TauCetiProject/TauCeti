/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Star.Unitary
public import TauCeti.Algebra.Star.Rosati
public import TauCeti.Algebra.Star.Unitary.Similitude
import TauCeti.Analysis.Normed.Module.QuadraticMap
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Isometries of a real algebra with a positive involution

Let `E` be a real algebra with an `ℝ`-linear involution `star` and a linear functional
`t : E →ₗ[ℝ] ℝ` which is cyclic, `t (x * y) = t (y * x)`, and positive,
`t (x * star x) > 0` for `x ≠ 0`. This is the shape of `ℝ ⊗_ℚ End⁰(A)` for a polarized abelian
variety `A`, with the Rosati involution and the trace, and of every real matrix algebra with its
transpose and trace. The isometries of `E` are its unitary elements, `star u * u = 1`, and its
positive similitudes (`TauCeti.positiveSimilitudes`) are the units `f` with `star f * f` a positive
real scalar.

Every unit `f` of `E` with `star f * f` integral over `ℝ`, for instance every unit when `E` is
finite-dimensional, is the product `f = u * r` of a unitary element `u` and a Rosati-positive
unit `r`, namely the Rosati-positive square root of `star f * f`. This decomposition is unique
among factorizations with `r` integral over `ℝ`. The correction `u = f * r⁻¹` preserves
intertwining relations: if `f * a = b * f` and `f * star a = star b * f`, then also
`u * a = b * u`.

If `E` is finite-dimensional, then for every topology making `E` a Hausdorff topological ring and
a topological vector space, the unitary group of `E` is compact: unitary elements satisfy
`t (u * star u) = t 1`, and the positive definite quadratic form `x ↦ t (x * star x)` has
compact sublevel sets. Since a positive similitude is a positive real multiple of a unitary
element, the group of positive similitudes of `E` is compact modulo the nonzero real scalars.

## Main results

* `TauCeti.exists_mem_unitary_isRosatiPositive_mul_eq`: every unit `f` with `star f * f` integral
  over `ℝ` is `u * r` with `u` unitary and `r` a Rosati-positive unit squaring to `star f * f`,
  and `u` intertwines every pair `a`, `b` intertwined by `f` together with their adjoints.
* `TauCeti.IsRosatiPositive.eq_and_eq_of_unitary_mul_eq_unitary_mul`: uniqueness of this
  decomposition.
* `TauCeti.isCompact_setOf_apply_mul_star_le`: in finite dimension, the sublevel sets of
  `x ↦ t (x * star x)` are compact.
* `TauCeti.isCompact_unitary`: in finite dimension, the unitary group is compact.
* `TauCeti.compactSpace_positiveSimilitudes_quotient`: in finite dimension, the positive
  similitudes are compact modulo the nonzero real scalars.

## References

* M. Kisin, K. Madapusi Pera and S. W. Shin, *Honda–Tate theory for Shimura varieties*,
  Duke Math. J. 171 (2022), §2.1.3 and the proof of Lemma 2.3.13.
* J. S. Milne, *Abelian Varieties* (2008), §14, for the positivity of the Rosati involution.
-/

public section

variable {E : Type*} [Ring E] [Algebra ℝ E] [StarRing E] {t : E →ₗ[ℝ] ℝ}

namespace TauCeti

section Polar

variable [StarModule ℝ E]

/-- **Polar decomposition.** For a cyclic positive functional on a real algebra with involution,
every unit `f` with `star f * f` integral over `ℝ` is `u * r` with `u` unitary and `r` a
Rosati-positive unit with `r * r = star f * f`. Moreover `u` intertwines `a` and `b` whenever `f`
intertwines both `a` with `b` and `star a` with `star b`. -/
theorem exists_mem_unitary_isRosatiPositive_mul_eq (hcyc : ∀ x y : E, t (x * y) = t (y * x))
    (hpos : ∀ x : E, x ≠ 0 → 0 < t (x * star x)) (f : Eˣ) (hi : IsIntegral ℝ (star (f : E) * f)) :
    ∃ u ∈ unitary E, ∃ r : Eˣ, IsRosatiPositive t (r : E) ∧ (r : E) * r = star (f : E) * f ∧
      (f : E) = u * r ∧ ∀ a b : E, (f : E) * a = b * f → (f : E) * star a = star b * f →
        u * a = b * u := by
  set s := star (f : E) * f with hs_def
  have hs : IsRosatiPositive t s := f.isUnit.isRegular.left.isRosatiPositive_star_mul_self hcyc hpos
  obtain ⟨r, hr, hrr, -, -, hcomm, -⟩ := hs.exists_sqrt hcyc hpos hi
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
`r`, `r'` Rosati-positive, with `r` integral over `ℝ`, then `u = u'` and `r = r'`. -/
theorem IsRosatiPositive.eq_and_eq_of_unitary_mul_eq_unitary_mul
    (hpos : ∀ x : E, x ≠ 0 → 0 < t (x * star x)) {u u' r r' : E} (hu : u ∈ unitary E)
    (hu' : u' ∈ unitary E) (hr : IsRosatiPositive t r) (hr' : IsRosatiPositive t r')
    (hi : IsIntegral ℝ r) (h : u * r = u' * r') : u = u' ∧ r = r' := by
  -- Both `r * r` and `r' * r'` equal `star (u r) (u r)`.
  have hsq (v w : E) (hv : v ∈ unitary E) (hw : IsSelfAdjoint w) :
      star (v * w) * (v * w) = w * w := by
    rw [star_mul, hw.star_eq, mul_assoc, ← mul_assoc (star v), Unitary.star_mul_self_of_mem hv,
      one_mul]
  have hrr : r = r' := hr.eq_of_mul_self_eq_mul_self hpos hr' (by simpa [sq] using hi.pow 2)
    (by rw [← hsq u r hu hr.isSelfAdjoint, h, hsq u' r' hu' hr'.isSelfAdjoint])
  subst hrr
  exact ⟨(hr.isUnit hi).mul_left_injective h, rfl⟩

end Polar

section Compact

variable [StarModule ℝ E] [TopologicalSpace E]

/-- The quadratic form `x ↦ t (x * star x)` of a positive functional on a finite-dimensional real
algebra with involution has compact sublevel sets, for every Hausdorff topological vector space
topology on the algebra. -/
theorem isCompact_setOf_apply_mul_star_le [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [T2Space E] [FiniteDimensional ℝ E] (hpos : ∀ x : E, x ≠ 0 → 0 < t (x * star x)) (C : ℝ) :
    IsCompact {x : E | t (x * star x) ≤ C} := by
  have := isModuleTopologyOfFiniteDimensional (𝕜 := ℝ) (E := E)
  let Q : QuadraticForm ℝ E := t.compQuadraticMap (QuadraticMap.linMulLin LinearMap.id
    { starLinearEquiv ℝ (A := E) with map_smul' := fun r x ↦ by simp })
  have hQ (x : E) : Q x = t (x * star x) := rfl
  have hQ0 (x : E) : 0 ≤ Q x := by
    rcases eq_or_ne x 0 with rfl | hx
    · simp [hQ]
    · exact (hpos x hx).le
  have hQa : Q.Anisotropic := fun x hx ↦ by_contra fun h ↦ (hpos x h).ne' hx
  have hset : {x : E | t (x * star x) ≤ C} = {x | ‖Q x‖ ≤ C} := by
    ext x
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, Real.norm_of_nonneg (hQ0 x), hQ]
  exact hset ▸ hQa.isCompact_setOf_norm_apply_le C

variable [IsTopologicalRing E] [T2Space E] [ContinuousSMul ℝ E] [FiniteDimensional ℝ E]

/-- **Compactness of the isometry group.** For a positive functional `t` on a finite-dimensional
real algebra with involution, the unitary elements form a compact set, for every topology making
the algebra a Hausdorff topological ring and topological vector space. -/
theorem isCompact_unitary (hpos : ∀ x : E, x ≠ 0 → 0 < t (x * star x)) :
    IsCompact (unitary E : Set E) := by
  have := FiniteDimensional.continuousStar ℝ E
  refine (isCompact_setOf_apply_mul_star_le hpos (t 1)).of_isClosed_subset isClosed_unitary
    fun u hu ↦ ?_
  simp [Unitary.mul_star_self_of_mem hu]

/-- **The positive similitudes are compact modulo scalars.** For a positive functional `t` on a
finite-dimensional real algebra with involution, the quotient of the group of positive similitudes
by the nonzero real scalars is compact. -/
theorem compactSpace_positiveSimilitudes_quotient (hpos : ∀ x : E, x ≠ 0 → 0 < t (x * star x)) :
    CompactSpace (positiveSimilitudes E ⧸
      (Units.map (algebraMap ℝ E).toMonoidHom).range.subgroupOf (positiveSimilitudes E)) := by
  have := FiniteDimensional.continuousStar ℝ E
  have : CompactSpace (unitary E) := isCompact_iff_compactSpace.mp (isCompact_unitary hpos)
  let φ : unitary E → positiveSimilitudes E := fun u ↦ ⟨_, toUnits_mem_positiveSimilitudes u⟩
  have hφ : Continuous φ := Continuous.subtype_mk
    (Units.continuous_iff.mpr ⟨continuous_subtypeVal, continuous_subtypeVal.comp continuous_inv⟩) _
  -- A similitude `f` with multiplier `c` is the unitary element `(√c)⁻¹ • f` times the scalar `√c`.
  have hsurj : Function.Surjective fun u ↦ (QuotientGroup.mk (φ u) : _ ⧸
      (Units.map (algebraMap ℝ E).toMonoidHom).range.subgroupOf (positiveSimilitudes E)) := by
    intro x
    obtain ⟨⟨f, hfmem⟩, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨c, hc, hf⟩ := mem_positiveSimilitudes_iff.mp hfmem
    have hc' : √c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
    let d : ℝˣ := Units.mk0 √c hc'
    let s : positiveSimilitudes E := ⟨_, map_algebraMap_mem_positiveSimilitudes d⟩
    have hs : s ∈ (Units.map (algebraMap ℝ E).toMonoidHom).range.subgroupOf
        (positiveSimilitudes E) := ⟨d, rfl⟩
    have hfs : (f : E) = (√c)⁻¹ • (f : E) * algebraMap ℝ E √c := by
      rw [smul_mul_assoc, ← Algebra.commutes, ← Algebra.smul_def, smul_smul, inv_mul_cancel₀ hc',
        one_smul]
    refine ⟨⟨_, inv_sqrt_smul_mem_unitary f.isUnit hc hf⟩, ?_⟩
    exact (QuotientGroup.mk_mul_of_mem _ hs).symm.trans
      (congrArg _ (Subtype.ext (Units.ext hfs.symm)))
  exact ⟨hsurj.range_eq ▸ isCompact_range (QuotientGroup.continuous_mk.comp hφ)⟩

end Compact

end TauCeti
