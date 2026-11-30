/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Group

/-!
# Finite Bessel functions and orbital Kloosterman sums

Extend weights on the left cosets of `U ∩ K` in `U` by zero to a right `K`-invariant
function on `G`. The orbital integral of a pair of right translates of this function
is the volume of `K` times a weighted count of matching coset pairs. In applications
`K` is a principal congruence subgroup and the weights come from a character of the
unipotent subgroup `U` trivial on `U ∩ K`.

The orbital sum is in the tradition of Jacquet and Ye, *Germs of Kloosterman integrals
for GL(3)* (1999). The finite-level formula here corresponds to
`besselOrbitalIntegral_besselVector_apply` in `New/Spanning/MainTerm/KloostermanSum.lean`
of [lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead1/grh/src).
-/

public section

open MeasureTheory
open QuotientGroup renaming mk → cosetMk
open scoped BigOperators ComplexConjugate Pointwise

namespace Subgroup

variable {G : Type*} [Group G] (K U : Subgroup G)

/-- The function on `G` equal to `c` on cosets from `U`, and zero on all other cosets.
For weights coming from a character this is the finite Bessel function. -/
noncomputable def besselFunction [Fintype (U ⧸ K.subgroupOf U)]
    (c : U ⧸ K.subgroupOf U → ℂ) (y : G) : ℂ := by
  classical
  exact ∑ q, (((q.out : U) : G) • (K : Set G)).indicator (fun _ ↦ c q) y

/-- The defining coset expansion of the finite Bessel function. -/
theorem besselFunction_def [Fintype (U ⧸ K.subgroupOf U)]
    (c : U ⧸ K.subgroupOf U → ℂ) (y : G) :
    K.besselFunction U c y = ∑ q, (((q.out : U) : G) • (K : Set G)).indicator (fun _ ↦ c q) y :=
  (rfl)

/-- On `U`, the finite Bessel function recovers the original coset weights. -/
@[simp] theorem besselFunction_apply_coe [Fintype (U ⧸ K.subgroupOf U)]
    (c : U ⧸ K.subgroupOf U → ℂ) (u : U) : K.besselFunction U c (u : G) = c (cosetMk u) := by
  classical
  rw [besselFunction_def, Finset.sum_eq_single (cosetMk u)]
  · apply Set.indicator_of_mem
    rw [mem_leftCoset_iff]
    exact (QuotientGroup.eq (s := K.subgroupOf U)).mp (Quotient.out_eq' (cosetMk u))
  · intro q _ hq
    apply Set.indicator_of_notMem
    rw [mem_leftCoset_iff]
    exact fun h ↦ hq ((Quotient.out_eq' q).symm.trans (QuotientGroup.eq.mpr h))
  · simp

/-- The finite Bessel function vanishes away from the cosets meeting `U`. -/
theorem besselFunction_eq_zero_of_notMem [Fintype (U ⧸ K.subgroupOf U)]
    (c : U ⧸ K.subgroupOf U → ℂ) {y : G} (hy : y ∉ (U : Set G) * (K : Set G)) :
    K.besselFunction U c y = 0 := by
  rw [besselFunction_def]
  refine Finset.sum_eq_zero fun q _ ↦ Set.indicator_of_notMem ?_ _
  rintro ⟨k, hk, h⟩
  exact hy (Set.mem_mul.mpr ⟨q.out, q.out.property, k, hk, h⟩)

/-- Right multiplication by `K` leaves the finite Bessel function unchanged. -/
@[simp] theorem besselFunction_mul_of_mem [Fintype (U ⧸ K.subgroupOf U)]
    (c : U ⧸ K.subgroupOf U → ℂ) (y : G) {k : G} (hk : k ∈ K) :
    K.besselFunction U c (y * k) = K.besselFunction U c y := by
  classical
  simp only [besselFunction_def, Set.indicator_apply, mem_leftCoset_iff, ← mul_assoc,
    SetLike.mem_coe, K.mul_mem_cancel_right hk]

/-- The finite orbital Kloosterman sum at `x` and a coset `sK` in the normalizer of `K`.
It counts pairs of cosets in `U` for which `u⁻¹ * x * v` lies in `sK`, with weights
`c(u) * conj (c(v))`. The normalizer condition ensures independence of the representatives
of `u` and `v`. -/
noncomputable def orbitalKloostermanSum [Fintype (U ⧸ K.subgroupOf U)]
    (c : U ⧸ K.subgroupOf U → ℂ) (x : G) (s : normalizer (K : Set G)) : ℂ := by
  classical
  exact ∑ q, ∑ r, if (q.out : G)⁻¹ * x * (r.out : G) ∈ (s : G) • (K : Set G)
    then c q * conj (c r) else 0

open scoped Classical in
/-- The defining double sum, testing membership in the left coset `sK`. -/
theorem orbitalKloostermanSum_def [Fintype (U ⧸ K.subgroupOf U)]
    (c : U ⧸ K.subgroupOf U → ℂ) (x : G) (s : normalizer (K : Set G)) :
    K.orbitalKloostermanSum U c x s =
      ∑ q, ∑ r, if (q.out : G)⁻¹ * x * (r.out : G) ∈ (s : G) • (K : Set G)
        then c q * conj (c r) else 0 := (rfl)

/-- The orbital Kloosterman sum depends on the coset `sK`, not the representative `s`. -/
theorem orbitalKloostermanSum_eq_of_leftCoset_eq [Fintype (U ⧸ K.subgroupOf U)]
    (c : U ⧸ K.subgroupOf U → ℂ) (x : G) {s t : normalizer (K : Set G)}
    (h : (s : G) • (K : Set G) = (t : G) • (K : Set G)) :
    K.orbitalKloostermanSum U c x s = K.orbitalKloostermanSum U c x t := by
  classical
  rw [orbitalKloostermanSum_def, orbitalKloostermanSum_def]
  refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  exact if_congr (by rw [h]) rfl rfl

/-- For a normalizer representative, the orbital coset test is independent of the
representatives in `U` of both input cosets. -/
theorem mk_inv_mul_mul_eq_iff_of_mk_eq {x s : G} (hs : s ∈ normalizer (K : Set G))
    {u u' v v' : U} (hu : (cosetMk u : U ⧸ K.subgroupOf U) = cosetMk u')
    (hv : (cosetMk v : U ⧸ K.subgroupOf U) = cosetMk v') :
    (cosetMk s : G ⧸ K) = cosetMk ((u : G)⁻¹ * x * (v : G)) ↔
      (cosetMk s : G ⧸ K) = cosetMk ((u' : G)⁻¹ * x * (v' : G)) := by
  have huK : (u : G)⁻¹ * u' ∈ K := (QuotientGroup.eq (s := K.subgroupOf U)).mp hu
  have hvK : (v : G)⁻¹ * v' ∈ K := (QuotientGroup.eq (s := K.subgroupOf U)).mp hv
  have hc := (mem_normalizer_iff''.mp hs ((u : G)⁻¹ * u')⁻¹).mp (K.inv_mem huK)
  simp only [QuotientGroup.eq]
  have he : s⁻¹ * ((u' : G)⁻¹ * x * v') =
      (s⁻¹ * ((u : G)⁻¹ * u')⁻¹ * s) * (s⁻¹ * ((u : G)⁻¹ * x * v)) * ((v : G)⁻¹ * v') := by
    group
  rw [he, K.mul_mem_cancel_right hvK, K.mul_mem_cancel_left hc]

open scoped Classical in
/-- The summand for one pair of unipotent cosets: the integrand is its coefficient on
one coset if the two translated supports agree, and zero otherwise. -/
private theorem orbitalSummand_eq (x : G) (a b : normalizer (K : Set G))
    (u v y : G) (c d : ℂ) :
    (u • (K : Set G)).indicator (fun _ ↦ c) (y * (a : G)⁻¹) *
      conj ((v • (K : Set G)).indicator (fun _ ↦ d) (x⁻¹ * y * (b : G)⁻¹)) =
    ((u * (a : G)) • (K : Set G)).indicator (fun _ ↦
      if (cosetMk ((a : G) * (b : G)⁻¹) : G ⧸ K) = cosetMk (u⁻¹ * x * v)
        then c * conj d else 0) y := by
  have hshift (w z : G) (g : normalizer (K : Set G)) :
      z * (g : G)⁻¹ ∈ w • (K : Set G) ↔ z ∈ (w * (g : G)) • (K : Set G) := by
    simp only [mem_leftCoset_iff, mul_inv_rev, ← mul_assoc, SetLike.mem_coe]
    rw [mul_assoc (g : G)⁻¹]
    exact mem_normalizer_iff'.mp (inv_mem g.property : (g : G)⁻¹ ∈ normalizer (K : Set G)) _
  have hleft : x⁻¹ * y ∈ (v * (b : G)) • (K : Set G) ↔
      y ∈ (x * v * (b : G)) • (K : Set G) := by
    simp [mem_leftCoset_iff, mul_assoc]
  have hmatch : (cosetMk ((a : G) * (b : G)⁻¹) : G ⧸ K) = cosetMk (u⁻¹ * x * v) ↔
      (u * (a : G)) • (K : Set G) = (x * v * (b : G)) • (K : Set G) := by
    rw [QuotientGroup.eq, leftCoset_eq_iff]
    simp only [mul_inv_rev, inv_inv, mul_assoc]
    simpa only [mul_assoc] using
      (mem_normalizer_iff'.mp b.property ((a : G)⁻¹ * (u⁻¹ * (x * v)))).symm
  simp only [Set.indicator_apply, hshift, hleft, hmatch]
  by_cases hu : y ∈ (u * (a : G)) • (K : Set G)
  · have hv : y ∈ (x * v * (b : G)) • (K : Set G) ↔
        (u * (a : G)) • (K : Set G) = (x * v * (b : G)) • (K : Set G) := by
      rw [mem_leftCoset_iff, SetLike.mem_coe, ← leftCoset_eq_iff K] at hu ⊢
      exact ⟨fun h ↦ hu.trans h.symm, fun h ↦ h.symm.trans hu⟩
    simp [hu, hv, apply_ite conj]
  · simp [hu]

variable [MeasurableSpace G] [MeasurableConstSMul G G] {μ : Measure G}

/-- The orbital integral of two coordinates of the finite Bessel vector. A pair of
unipotent cosets contributes exactly when their relative position belongs to `ab⁻¹K`.
In particular, the formula applies to representatives `a, b` in any intermediate level
subgroup contained in the normalizer of `K`. -/
theorem integral_besselFunction_eq_orbitalKloostermanSum
    [Fintype (U ⧸ K.subgroupOf U)] [μ.IsMulLeftInvariant]
    (hK : MeasurableSet (K : Set G))
    (c : U ⧸ K.subgroupOf U → ℂ) (x : G) (a b : normalizer (K : Set G)) :
    ∫ y, K.besselFunction U c (y * (a : G)⁻¹) *
      conj (K.besselFunction U c (x⁻¹ * y * (b : G)⁻¹)) ∂μ =
      μ.real K • K.orbitalKloostermanSum U c x (a * b⁻¹) := by
  classical
  let C (q : U ⧸ K.subgroupOf U) (r : U ⧸ K.subgroupOf U) : ℂ :=
    if (cosetMk ((a : G) * (b : G)⁻¹) : G ⧸ K) = cosetMk ((q.out : G)⁻¹ * x * (r.out : G))
      then c q * conj (c r) else 0
  have hm (q : U ⧸ K.subgroupOf U) : MeasurableSet (((q.out : G) * a) • (K : Set G)) :=
    hK.const_smul _
  have expand (y : G) : K.besselFunction U c (y * (a : G)⁻¹) *
      conj (K.besselFunction U c (x⁻¹ * y * (b : G)⁻¹)) =
        ∑ q, ∑ r, (((q.out : G) * a) • (K : Set G)).indicator (fun _ ↦ C q r) y := by
    simp only [besselFunction_def, map_sum]
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum, orbitalSummand_eq, C]
  simp_rw [expand]
  by_cases hfin : μ K = ⊤
  · rw [measureReal_def, hfin, ENNReal.toReal_top, zero_smul]
    -- With infinite coset measure, an integrable function constant on cosets vanishes there.
    let f (y : G) : ℂ :=
      ∑ q, ∑ r, (((q.out : G) * a) • (K : Set G)).indicator (fun _ ↦ C q r) y
    by_cases hf : Integrable f μ
    · have hf₀ (y : G) : f y = 0 := by
        have hconst : Set.EqOn f (fun _ ↦ f y) (y • (K : Set G)) := by
          rintro _ ⟨k, hk, rfl⟩
          simp only [f, smul_eq_mul, Set.indicator_apply, mem_leftCoset_iff, ← mul_assoc,
            SetLike.mem_coe, K.mul_mem_cancel_right hk]
        have hc : IntegrableOn (fun _ ↦ f y) (y • (K : Set G)) μ :=
          hf.integrableOn.congr_fun hconst (hK.const_smul y)
        simpa [measure_smul, hfin] using (integrableOn_const_iff (C := f y)).mp hc
      exact (integral_congr_ae (Filter.Eventually.of_forall hf₀)).trans (integral_zero G ℂ)
    · exact integral_undef hf
  have hi (q r : U ⧸ K.subgroupOf U) : Integrable
      ((((q.out : G) * a) • (K : Set G)).indicator (fun _ ↦ C q r)) μ :=
    (integrable_indicator_iff (hm q)).mpr <|
      integrableOn_const (C := C q r) (by rwa [measure_smul])
  rw [integral_finsetSum _ (fun q _ ↦ integrable_finsetSum _ (fun r _ ↦ hi q r))]
  simp_rw [integral_finsetSum _ (fun r _ ↦ hi _ r), integral_indicator_const _ (hm _),
    measureReal_def, measure_smul]
  simp only [orbitalKloostermanSum_def, Finset.smul_sum, C, coe_mul, coe_inv,
    mem_leftCoset_iff, SetLike.mem_coe, QuotientGroup.eq]

end Subgroup
