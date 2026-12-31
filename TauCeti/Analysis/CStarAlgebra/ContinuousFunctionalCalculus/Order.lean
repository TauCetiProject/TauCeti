/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.Convex.Basic
import TauCeti.Algebra.Order.Star.Basic
import TauCeti.Algebra.Star.Projection.Commute
import TauCeti.Algebra.Star.SelfAdjoint
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Projection
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unital

/-!
# Order properties of star-ordered algebras with a continuous functional calculus

In a star-ordered algebra `A` carrying a continuous functional calculus over a star-ordered
scalar semiring `R`, `TauCeti.starModule_of_cfc` gives `StarModule R A`, so `A` is an ordered
`R`-module (`TauCeti.isOrderedModule_of_cfc`) without needing a separate `StarModule R A`
assumption.

Over `ℝ`, the square-root congruence argument also generalizes Mathlib's C⋆-algebra theorems
`IsStrictlyPositive.add_nonneg` and `IsStrictlyPositive.nonneg_add` to arbitrary star-ordered
algebras with a real continuous functional calculus (`IsStrictlyPositive.add_nonneg_of_cfc`,
`IsStrictlyPositive.nonneg_add_of_cfc`): if `a` is strictly positive and `0 ≤ b`, then
`a + b = √a (1 + √a⁻¹ b √a⁻¹) √a` is strictly positive. Consequently the cone
`{p : A | IsStrictlyPositive p}` of strictly positive elements is convex over `ℝ`
(`TauCeti.convex_setOf_isStrictlyPositive`).

## Main declarations

* `TauCeti.isOrderedModule_of_cfc`: a star-ordered algebra with a continuous functional calculus
  over a star-ordered scalar semiring `R` is an ordered `R`-module.
* `IsStrictlyPositive.add_nonneg_of_cfc`, `IsStrictlyPositive.nonneg_add_of_cfc`: adding a
  nonnegative element to a strictly positive element (on either side) yields a strictly positive
  element in any real-CFC star-ordered algebra.
* `TauCeti.convex_setOf_isStrictlyPositive`: `{p : A | IsStrictlyPositive p}` is convex over `ℝ`.
* `TauCeti.smul_le_mul_self_iff_spectrum_subset`,
  `TauCeti.smul_le_mul_self_iff_smul_one_sub_cfc_indicator_zero_le`,
  `Finset.smul_sum_one_sub_cfc_indicator_zero_le_sum`, and
  `Finset.smul_one_sub_noncommProd_cfc_indicator_zero_le_sum`: quadratic spectral-gap
  characterizations `γ • a ≤ a * a` and sum/product lower bounds for nonnegative elements of a
  star-ordered real-CFC algebra.
* `IsSelfAdjoint.le_norm_smul_one`: a self-adjoint element of a unital C⋆-algebra is at most
  its norm times `1`.
-/

public section

namespace TauCeti

section OrderedModule

variable {R A : Type*} [CommSemiring R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [MetricSpace R] [IsTopologicalSemiring R] [ContinuousStar R]
  [Ring A] [PartialOrder A] [StarRing A] [StarOrderedRing A]
  [TopologicalSpace A] [Algebra R A]

/-- In a star-ordered algebra carrying a continuous functional calculus over a star-ordered
scalar semiring `R`, the scalar action makes `A` an ordered `R`-module without requiring an
explicit `StarModule R A` instance. -/
theorem isOrderedModule_of_cfc {p : A → Prop} [ContinuousFunctionalCalculus R A p] :
    IsOrderedModule R A :=
  have : StarModule R A := starModule_of_cfc (p := p)
  inferInstance

end OrderedModule

end TauCeti

section StrictPositivity

variable {A : Type*} [Ring A] [PartialOrder A] [StarRing A] [StarOrderedRing A]
  [TopologicalSpace A] [Algebra ℝ A] [ContinuousFunctionalCalculus ℝ A IsSelfAdjoint]
  [NonnegSpectrumClass ℝ A] [IsSemitopologicalRing A] [T2Space A]

/-- Adding a nonnegative element `b` to a strictly positive element `a` in a real-CFC star-ordered
algebra yields a strictly positive element `a + b` (generalizing `IsStrictlyPositive.add_nonneg`
from C⋆-algebras to any algebra with a real continuous functional calculus). -/
theorem IsStrictlyPositive.add_nonneg_of_cfc {a b : A} (ha : IsStrictlyPositive a) (hb : 0 ≤ b) :
    IsStrictlyPositive (a + b) := by
  have hs : IsStrictlyPositive (CFC.sqrt a) := ha.sqrt
  let u : Aˣ := hs.isUnit.unit
  have hu_sa : IsSelfAdjoint (u : A) := hs.isSelfAdjoint
  have hinv_sa : IsSelfAdjoint (↑u⁻¹ : A) := Units.isSelfAdjoint_coe_inv hu_sa
  let q : A := (↑u⁻¹ : A) * b * star (↑u⁻¹ : A)
  have hq0 : 0 ≤ q := star_right_conjugate_nonneg hb (↑u⁻¹ : A)
  have h1q : IsStrictlyPositive (1 + q) := by
    have hcfc : cfc (fun x : ℝ ↦ 1 + x) q = 1 + q := by
      rw [cfc_add .., cfc_const _ _ hq0.isSelfAdjoint, cfc_id' ℝ q, Algebra.algebraMap_eq_smul_one,
        one_smul]
    rw [← hcfc]
    exact (cfc_isStrictlyPositive_iff (fun x : ℝ ↦ 1 + x) q).2 fun x hx ↦
      add_pos_of_pos_of_nonneg one_pos (spectrum_nonneg_of_nonneg hq0 hx)
  have hconj : (u : A) * (1 + q) * (u : A) = a + b := by
    have huu : (u : A) * (u : A) = a := by
      simpa only [u, IsUnit.unit_spec] using CFC.sqrt_mul_sqrt_self a ha.nonneg
    calc (u : A) * (1 + q) * (u : A)
        = (u : A) * (u : A) + ((u : A) * ↑u⁻¹) * b * (↑u⁻¹ * (u : A)) := by
            simp only [q, hinv_sa.star_eq, mul_add, add_mul, mul_one, mul_assoc]
      _ = a + b := by rw [huu, u.mul_inv, u.inv_mul, one_mul, mul_one]
  rw [← hconj]
  exact IsStrictlyPositive.conjugate_of_isUnit_of_isSelfAdjoint (1 + q) (u : A) u.isUnit hu_sa h1q

/-- Adding a strictly positive element `b` to a nonnegative element `a` in a real-CFC star-ordered
algebra yields a strictly positive element `a + b` (generalizing `IsStrictlyPositive.nonneg_add`
from C⋆-algebras to any algebra with a real continuous functional calculus). -/
theorem IsStrictlyPositive.nonneg_add_of_cfc {a b : A} (ha : 0 ≤ a) (hb : IsStrictlyPositive b) :
    IsStrictlyPositive (a + b) :=
  add_comm b a ▸ hb.add_nonneg_of_cfc ha

/-- The cone `{p : A | IsStrictlyPositive p}` of strictly positive elements is convex over `ℝ`. -/
theorem TauCeti.convex_setOf_isStrictlyPositive : Convex ℝ {p : A | IsStrictlyPositive p} := by
  have : IsOrderedModule ℝ A := TauCeti.isOrderedModule_of_cfc
  rw [convex_iff_forall_pos]
  intro p hp q hq u v hu hv _
  exact (hp.smul hu).add_nonneg_of_cfc (smul_nonneg hv.le hq.nonneg)

end StrictPositivity

section QuadraticGap

variable {A : Type*} [Ring A] [PartialOrder A] [StarRing A] [StarOrderedRing A]
  [TopologicalSpace A] [Algebra ℝ A] [ContinuousFunctionalCalculus ℝ A IsSelfAdjoint]
  [NonnegSpectrumClass ℝ A]

/-- A nonnegative element `a` of a star-ordered algebra with a real continuous functional calculus
satisfies `γ • a ≤ a * a` iff its real spectrum lies in `{0} ∪ [γ, ∞)`. -/
theorem TauCeti.smul_le_mul_self_iff_spectrum_subset {a : A} (ha : 0 ≤ a) (γ : ℝ) :
    γ • a ≤ a * a ↔ spectrum ℝ a ⊆ {0} ∪ Set.Ici γ := by
  have hsa : IsSelfAdjoint a := ha.isSelfAdjoint
  rw [← pow_two, ← cfc_const_mul_id γ a hsa, ← cfc_pow_id (R := ℝ) a 2 hsa,
    cfc_le_iff (γ * ·) (· ^ 2) a (continuousOn_const.mul continuousOn_id)
      (continuousOn_id.pow 2) hsa]
  refine ⟨fun h x hx => ?_, fun h x hx => ?_⟩
  · have hx0 : 0 ≤ x := spectrum_nonneg_of_nonneg ha hx
    rcases eq_or_lt_of_le hx0 with rfl | hxpos
    · exact Or.inl rfl
    · refine Or.inr (Set.mem_Ici.2 ?_)
      have h' : γ * x ≤ x * x := by simpa only [sq] using h x hx
      exact le_of_mul_le_mul_right h' hxpos
  · rcases h hx with rfl | hγ
    · simp
    · have hx0 : 0 ≤ x := spectrum_nonneg_of_nonneg ha hx
      simpa only [sq] using mul_le_mul_of_nonneg_right (Set.mem_Ici.1 hγ) hx0

private theorem continuousOn_indicator_zero_of_subset {s : Set ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hs : s ⊆ {0} ∪ Set.Ici γ) :
    ContinuousOn (Set.indicator {0} (1 : ℝ → ℝ)) s := by
  intro x hx
  rcases hs hx with rfl | hxγ
  · refine (continuousWithinAt_const (b := (1 : ℝ))).congr_of_eventuallyEq ?_ (by simp)
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hγ), self_mem_nhdsWithin] with y hy hys
    rcases hs hys with rfl | hyγ
    · simp
    · exact False.elim (not_lt_of_ge hyγ hy)
  · refine (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (lt_of_lt_of_le hγ hxγ))] with y hy
      simp [ne_of_gt hy]
    · simp [ne_of_gt (lt_of_lt_of_le hγ hxγ)]

/-- A nonnegative element `a` of a star-ordered algebra with a real continuous functional calculus
satisfies `γ • a ≤ a * a` iff `γ • (1 - cfc ({0}.indicator 1) a) ≤ a`. -/
theorem TauCeti.smul_le_mul_self_iff_smul_one_sub_cfc_indicator_zero_le {a : A} (ha : 0 ≤ a)
    (γ : ℝ) :
    γ • a ≤ a * a ↔ γ • (1 - cfc (Set.indicator {0} (1 : ℝ → ℝ)) a) ≤ a := by
  have hsa : IsSelfAdjoint a := ha.isSelfAdjoint
  have hiff (hf : ContinuousOn (Set.indicator {0} (1 : ℝ → ℝ)) (spectrum ℝ a)) :
      γ • a ≤ a * a ↔ γ • (1 - cfc (Set.indicator {0} (1 : ℝ → ℝ)) a) ≤ a := by
    have hsub : ContinuousOn (fun x : ℝ => 1 - Set.indicator {0} (1 : ℝ → ℝ) x) (spectrum ℝ a) :=
      continuousOn_const.sub hf
    have hc : cfc (fun x : ℝ => γ * (1 - Set.indicator {0} (1 : ℝ → ℝ) x)) a =
        γ • (1 - cfc (Set.indicator {0} (1 : ℝ → ℝ)) a) := by
      rw [cfc_const_mul γ _ a hsub,
        cfc_sub (fun _ => (1 : ℝ)) (Set.indicator {0} (1 : ℝ → ℝ)) a continuousOn_const hf,
        cfc_const_one ℝ a hsa]
    rw [TauCeti.smul_le_mul_self_iff_spectrum_subset ha]
    conv_rhs => rw [← hc]; arg 2; rw [← cfc_id' ℝ a hsa]
    rw [cfc_le_iff (fun x : ℝ => γ * (1 - Set.indicator {0} (1 : ℝ → ℝ) x)) (fun x : ℝ => x) a
      (continuousOn_const.mul hsub) continuousOn_id hsa]
    refine forall₂_congr fun x _ => ?_
    by_cases hx : x = 0 <;> simp [hx, Set.mem_Ici]
  rcases le_or_gt γ 0 with hγ | hγ
  · have : IsOrderedModule ℝ A := TauCeti.isOrderedModule_of_cfc
    have hP := TauCeti.isStarProjection_cfc_indicator a ({0} : Set ℝ)
    exact iff_of_true
      ((smul_nonpos_of_nonpos_of_nonneg hγ ha).trans
        (by simpa only [hsa.star_eq] using star_mul_self_nonneg a))
      ((smul_nonpos_of_nonpos_of_nonneg hγ hP.one_sub.nonneg).trans ha)
  · refine ⟨fun h => ?_, fun h => ?_⟩
    · have hf := continuousOn_indicator_zero_of_subset hγ
        ((TauCeti.smul_le_mul_self_iff_spectrum_subset ha γ).1 h)
      exact (hiff hf).1 h
    · by_cases hf : ContinuousOn (Set.indicator {0} (1 : ℝ → ℝ)) (spectrum ℝ a)
      · exact (hiff hf).2 h
      · rw [cfc_apply_of_not_continuousOn a hf, sub_zero, ← Algebra.algebraMap_eq_smul_one,
          ← cfc_const γ a hsa] at h
        conv_rhs at h => rw [← cfc_id' ℝ a hsa]
        have hspec := (cfc_le_iff (fun _ : ℝ => γ) (fun x : ℝ => x) a
          continuousOn_const continuousOn_id hsa).1 h
        exact (TauCeti.smul_le_mul_self_iff_spectrum_subset ha γ).2 fun x hx =>
          Or.inr (Set.mem_Ici.2 (hspec x hx))

/-- Lower bound by the sum of complementary zero-spectral projectors in a star-ordered
real-CFC algebra: if each nonnegative term `G i` satisfies `γ • G i ≤ G i * G i`, then
`γ • ∑ i ∈ s, (1 - cfc ({0}.indicator 1) (G i)) ≤ ∑ i ∈ s, G i`. -/
theorem Finset.smul_sum_one_sub_cfc_indicator_zero_le_sum {ι : Type*} (s : Finset ι)
    {G : ι → A} {γ : ℝ} (hG : ∀ i ∈ s, 0 ≤ G i)
    (hgap : ∀ i ∈ s, γ • G i ≤ G i * G i) :
    γ • ∑ i ∈ s, (1 - cfc (Set.indicator {0} (1 : ℝ → ℝ)) (G i)) ≤ ∑ i ∈ s, G i := by
  rw [Finset.smul_sum]
  exact Finset.sum_le_sum fun i hi =>
    (TauCeti.smul_le_mul_self_iff_smul_one_sub_cfc_indicator_zero_le (hG i hi) γ).1 (hgap i hi)

/-- Lower bound by the complement of the product of zero-spectral projectors in a
star-ordered real-CFC algebra: if nonnegative terms `G i` with pairwise commuting
zero-spectral projectors satisfy `γ • G i ≤ G i * G i`, then
`γ • (1 - ∏ i ∈ s, cfc ({0}.indicator 1) (G i)) ≤ ∑ i ∈ s, G i`. -/
theorem Finset.smul_one_sub_noncommProd_cfc_indicator_zero_le_sum {ι : Type*}
    (s : Finset ι) {G : ι → A} {γ : ℝ} (hG : ∀ i ∈ s, 0 ≤ G i)
    (hC : (s : Set ι).Pairwise
      (Function.onFun Commute fun i => cfc (Set.indicator {0} (1 : ℝ → ℝ)) (G i)))
    (hgap : ∀ i ∈ s, γ • G i ≤ G i * G i) :
    γ • (1 - s.noncommProd (fun i => cfc (Set.indicator {0} (1 : ℝ → ℝ)) (G i)) hC) ≤
      ∑ i ∈ s, G i := by
  have : IsOrderedModule ℝ A := TauCeti.isOrderedModule_of_cfc
  have hP : ∀ i ∈ s, IsStarProjection (cfc (Set.indicator {0} (1 : ℝ → ℝ)) (G i)) :=
    fun i _ => TauCeti.isStarProjection_cfc_indicator (G i) _
  by_cases hγ : 0 ≤ γ
  · exact (smul_le_smul_of_nonneg_left (s.one_sub_noncommProd_le_sum_one_sub _ hP hC)
      hγ).trans (s.smul_sum_one_sub_cfc_indicator_zero_le_sum hG hgap)
  · push Not at hγ
    have hprod := s.isStarProjection_noncommProd _ hP hC
    exact (smul_nonpos_of_nonpos_of_nonneg hγ.le hprod.one_sub.nonneg).trans
      (Finset.sum_nonneg hG)

end QuadraticGap

/-- A self-adjoint element of a unital C⋆-algebra is at most its norm times `1`: the scalar
multiplication form of `IsSelfAdjoint.le_algebraMap_norm_self`. -/
theorem IsSelfAdjoint.le_norm_smul_one {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {a : A} (ha : IsSelfAdjoint a) : a ≤ ‖a‖ • (1 : A) := by
  rw [← Algebra.algebraMap_eq_smul_one]
  exact ha.le_algebraMap_norm_self

/-- A nonnegative scalar in a complex C⋆-algebra is the image of its norm. -/
theorem TauCeti.eq_algebraMap_norm_of_nonneg {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {x : A} (hx : 0 ≤ x) (h : x ∈ Set.range (algebraMap ℂ A)) :
    x = algebraMap ℂ A (‖x‖ : ℂ) := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact Subsingleton.elim _ _
  obtain ⟨z, rfl⟩ := h
  have hz : (‖algebraMap ℂ A z‖ : ℂ) = z := by
    simpa [spectrum.scalar_eq] using
      spectrum.algebraMap_mem ℂ (CStarAlgebra.norm_mem_spectrum_of_nonneg _ hx)
  exact congrArg (algebraMap ℂ A) hz.symm
