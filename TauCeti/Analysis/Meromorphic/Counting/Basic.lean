/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Meromorphic.Divisor
import TauCeti.Analysis.Analytic.IsolatedZeros

/-!
# Counting zeros and poles in a region

`TauCeti.divisorCount` sums the signed meromorphic divisor in a region, while
`TauCeti.zeroCount` sums its positive multiplicities. The signed count is appropriate for
argument principles; the natural count records zeros without subtracting poles.

`TauCeti.zeroCount_eq_finsum_posPart` expresses the cast zero count using the positive divisor.
The sums use `finsum`, which returns zero on infinite support. The finite-support results
below justify their use on bounded regions whose closures lie in a meromorphic domain.
Infinite order contributes zero, following Mathlib's divisor convention, so these counts
do not detect functions which vanish identically near a point.
-/

public section

open Set Filter
open scoped Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {f : 𝕜 → E} {U R S : Set 𝕜}

namespace TauCeti

/-- The sum of zero multiplicities minus pole multiplicities in `R`, using the divisor on `U`.
On infinite support this takes the default value zero. -/
noncomputable def divisorCount (f : 𝕜 → E) (U R : Set 𝕜) : ℤ :=
  ∑ᶠ z ∈ R, MeromorphicOn.divisor f U z

/-- The sum of positive divisor multiplicities in `R`; poles and infinite order contribute zero.
On infinite support this takes the default value zero. -/
noncomputable def zeroCount (f : 𝕜 → E) (U R : Set 𝕜) : ℕ :=
  ∑ᶠ z ∈ R, (MeromorphicOn.divisor f U z).toNat

/-- The signed count is the finite sum of divisor values in the region. -/
theorem divisorCount_def (f : 𝕜 → E) (U R : Set 𝕜) :
    divisorCount f U R = ∑ᶠ z ∈ R, MeromorphicOn.divisor f U z := (rfl)

/-- The zero count is the finite sum of positive divisor multiplicities in the region. -/
theorem zeroCount_def (f : 𝕜 → E) (U R : Set 𝕜) :
    zeroCount f U R = ∑ᶠ z ∈ R, (MeromorphicOn.divisor f U z).toNat := (rfl)

/-- After casting to a characteristic-zero additive group with one, the zero count is the
`finsum` of the positive part of the meromorphic divisor. Injectivity of the cast preserves the
infinite-support convention. -/
theorem zeroCount_eq_finsum_posPart {M : Type*} [AddCommGroupWithOne M] [CharZero M] :
    (zeroCount f U R : M) = ∑ᶠ z ∈ R, ((MeromorphicOn.divisor f U)⁺ z : M) := by
  have hcast := (Nat.castAddMonoidHom M).map_finsum_of_injective Nat.cast_injective
    (fun z ↦ ∑ᶠ _ : z ∈ R, (MeromorphicOn.divisor f U z).toNat)
  simp only [AddMonoidHom.map_finsum_Prop, Nat.coe_castAddMonoidHom] at hcast
  rw [zeroCount_def, hcast]
  refine finsum_congr fun z ↦ finsum_congr fun _ ↦ ?_
  simp only [Function.locallyFinsuppWithin.posPart_apply]
  have hpos : ((MeromorphicOn.divisor f U z).toNat : ℤ) =
      (MeromorphicOn.divisor f U z)⁺ := by
    simpa only [posPart_def] using Int.toNat_eq_max (MeromorphicOn.divisor f U z)
  simpa only [Int.cast_natCast] using congrArg (fun n : ℤ ↦ (n : M)) hpos

/-- Finite signed divisor support also gives finite support for the positive multiplicities. -/
theorem zeroCount_support_finite
    (hR : (R ∩ Function.support (MeromorphicOn.divisor f U)).Finite) :
    (R ∩ Function.support (fun z ↦ (MeromorphicOn.divisor f U z).toNat)).Finite :=
  hR.subset (inter_subset_inter_right R (Function.support_comp_subset Int.toNat_zero _))

/-- The signed count of an empty region is zero. -/
@[simp] theorem divisorCount_empty (f : 𝕜 → E) (U : Set 𝕜) :
    divisorCount f U ∅ = 0 := by simp [divisorCount_def]

/-- The zero count of an empty region is zero. -/
@[simp] theorem zeroCount_empty (f : 𝕜 → E) (U : Set 𝕜) :
    zeroCount f U ∅ = 0 := by simp [zeroCount_def]

/-- Constant functions have zero signed count, including the identically zero function. -/
@[simp] theorem divisorCount_const (c : E) (U R : Set 𝕜) :
    divisorCount (fun _ ↦ c) U R = 0 := by simp [divisorCount_def]

/-- Constant functions have zero zero count, including the identically zero function. -/
@[simp] theorem zeroCount_const (c : E) (U R : Set 𝕜) :
    zeroCount (fun _ ↦ c) U R = 0 := by simp [zeroCount_def]

/-- Scaling by a nonzero constant leaves the zero count unchanged. -/
@[simp] theorem zeroCount_const_smul {c : 𝕜} (hc : c ≠ 0) (U R : Set 𝕜) :
    zeroCount (c • f) U R = zeroCount f U R := by
  simp only [zeroCount_def, MeromorphicOn.divisor_const_smul hc]

/-- Without negative divisor values, the signed count agrees with the natural zero count. -/
theorem divisorCount_eq_zeroCount
    (hnonneg : ∀ z ∈ R, 0 ≤ MeromorphicOn.divisor f U z) :
    divisorCount f U R = (zeroCount f U R : ℤ) := by
  rw [divisorCount_def, zeroCount_eq_finsum_posPart (M := ℤ)]
  exact finsum_congr fun z ↦ finsum_congr fun hz ↦ by
    simp only [Int.cast_id, Function.locallyFinsuppWithin.posPart_apply,
      posPart_of_nonneg (hnonneg z hz)]

/-- Counting over the whole domain of the divisor sums every divisor value, since the divisor is
supported in its domain. -/
theorem divisorCount_self (f : 𝕜 → E) (U : Set 𝕜) :
    divisorCount f U U = ∑ᶠ z, MeromorphicOn.divisor f U z := by
  rw [divisorCount_def, finsum_mem_def,
    indicator_eq_self.2 (MeromorphicOn.divisor f U).supportWithinDomain]

/-- The signed count is additive on disjoint regions with finite divisor support. -/
theorem divisorCount_union (hRS : Disjoint R S)
    (hR : (R ∩ Function.support (MeromorphicOn.divisor f U)).Finite)
    (hS : (S ∩ Function.support (MeromorphicOn.divisor f U)).Finite) :
    divisorCount f U (R ∪ S) = divisorCount f U R + divisorCount f U S :=
  finsum_mem_union' hRS hR hS

/-- The zero count is additive on disjoint regions with finite positive support. -/
theorem zeroCount_union (hRS : Disjoint R S)
    (hR : (R ∩ Function.support (fun z ↦ (MeromorphicOn.divisor f U z).toNat)).Finite)
    (hS : (S ∩ Function.support (fun z ↦ (MeromorphicOn.divisor f U z).toNat)).Finite) :
    zeroCount f U (R ∪ S) = zeroCount f U R + zeroCount f U S :=
  finsum_mem_union' hRS hR hS

/-- Enlargement splits the zero count into the original region and the added region. -/
theorem zeroCount_add_sdiff (hRS : R ⊆ S)
    (hS : (S ∩ Function.support (fun z ↦ (MeromorphicOn.divisor f U z).toNat)).Finite) :
    zeroCount f U R + zeroCount f U (S \ R) = zeroCount f U S :=
  finsum_mem_add_sdiff' hRS hS

/-- The zero count is monotone under enlargement, even when the function has poles. -/
theorem zeroCount_mono (hRS : R ⊆ S)
    (hS : (S ∩ Function.support (fun z ↦ (MeromorphicOn.divisor f U z).toNat)).Finite) :
    zeroCount f U R ≤ zeroCount f U S := by
  rw [← zeroCount_add_sdiff hRS hS]
  exact Nat.le_add_right _ _

/-- If `f` is analytic and nonzero somewhere on a preconnected set `U`, its distinct zeros
in a compact subset `S` of `U` are finite and number at most `TauCeti.zeroCount f U S`. -/
theorem _root_.AnalyticOnNhd.ncard_zeros_le_zeroCount (hf : AnalyticOnNhd 𝕜 f U)
    (hU : IsPreconnected U) (hne : ∃ z ∈ U, f z ≠ 0) (hS : IsCompact S) (hSU : S ⊆ U) :
    {z ∈ S | f z = 0}.Finite ∧ {z ∈ S | f z = 0}.ncard ≤ zeroCount f U S := by
  obtain ⟨w, hw, hw0⟩ := hne
  have hfin := hf.finite_setOf_mem_and_eq_zero_of_isCompact hU hw hw0 hS hSU
  have hsupp := zeroCount_support_finite <|
    MeromorphicOn.divisor_finite_inter_support_of_isCompact (f := f) hS hSU subset_rfl
  have hsub : {z ∈ S | f z = 0} ⊆ S := fun _ hz ↦ hz.1
  refine ⟨hfin, le_trans ?_ (zeroCount_mono hsub hsupp)⟩
  classical
  rw [Set.ncard_eq_toFinset_card _ hfin, zeroCount_def,
    finsum_mem_eq_sum_of_subset _ (t := hfin.toFinset)
      (fun z hz ↦ hfin.mem_toFinset.mpr hz.1) (fun z hz ↦ hfin.mem_toFinset.mp hz)]
  calc
    hfin.toFinset.card = ∑ _ ∈ hfin.toFinset, (1 : ℕ) := by simp
    _ ≤ _ := Finset.sum_le_sum fun z hz ↦ by
      obtain ⟨hzS, hz0'⟩ := hfin.mem_toFinset.mp hz
      have h := hf.one_le_divisor_of_eq_zero hU ⟨w, hw, hw0⟩ (hSU hzS) hz0'
      omega

/-- The zero count over `S`, with respect to any domain `U`, is at most the count over a larger
region `T` with respect to a domain `V ⊇ T` of meromorphy. The divisors on `U` and `V` agree on
`U ∩ V` when `f` is meromorphic on both, and the divisor on `U` vanishes otherwise. -/
theorem zeroCount_le_zeroCount_of_subset {V T : Set 𝕜} (hf : MeromorphicOn f V) (hST : S ⊆ T)
    (hTV : T ⊆ V)
    (hT : (T ∩ Function.support (fun z ↦ (MeromorphicOn.divisor f V z).toNat)).Finite) :
    zeroCount f U S ≤ zeroCount f V T := by
  have hle : ∀ z ∈ S, (MeromorphicOn.divisor f U z).toNat ≤
      (MeromorphicOn.divisor f V z).toNat := by
    intro z hz
    by_cases hU : MeromorphicOn f U
    · by_cases hzU : z ∈ U
      · rw [hU.divisor_apply hzU, hf.divisor_apply (hTV (hST hz))]
      · simp [hzU]
    · simp [hU]
  have hS := hT.subset (inter_subset_inter_left _ hST)
  refine le_trans ?_ (zeroCount_mono hST hT)
  have hsub : (hS.toFinset : Set 𝕜) ⊆ S := fun z hz ↦ (hS.mem_toFinset.1 hz).1
  rw [zeroCount_def, zeroCount_def,
    finsum_mem_eq_sum_of_subset _ (t := hS.toFinset) (fun z hz ↦ hS.mem_toFinset.2
      ⟨hz.1, fun h ↦ hz.2 (Nat.eq_zero_of_le_zero (h ▸ hle z hz.1))⟩) hsub,
    finsum_mem_eq_sum_of_subset _ (t := hS.toFinset) (fun z hz ↦ hS.mem_toFinset.2 hz) hsub]
  exact Finset.sum_le_sum fun z hz ↦ hle z (hsub hz)

/-- For `f` analytic on a compact set `K`, the zero count over any `S ⊆ K`, with respect to any
domain `U`, is at most the total divisor of `f` on `K`. This is how bounds for divisor sums,
such as Jensen's bound on a disc, become bounds for zero counts. -/
theorem _root_.AnalyticOnNhd.zeroCount_le_finsum_divisor {K : Set 𝕜}
    (hf : AnalyticOnNhd 𝕜 f K) (hK : IsCompact K) (U : Set 𝕜) (hS : S ⊆ K) :
    (zeroCount f U S : ℤ) ≤ ∑ᶠ z, MeromorphicOn.divisor f K z := by
  have hfin : (K ∩ Function.support (fun z ↦ (MeromorphicOn.divisor f K z).toNat)).Finite :=
    zeroCount_support_finite <|
      MeromorphicOn.divisor_finite_inter_support_of_isCompact hK subset_rfl subset_rfl
  rw [← divisorCount_self, divisorCount_eq_zeroCount fun z _ ↦
    MeromorphicOn.AnalyticOnNhd.divisor_nonneg hf z]
  exact_mod_cast zeroCount_le_zeroCount_of_subset hf.meromorphicOn hS subset_rfl hfin

/-- A finite zero count vanishes exactly when each positive multiplicity vanishes. -/
theorem zeroCount_eq_zero_iff
    (hR : (R ∩ Function.support (fun z ↦ (MeromorphicOn.divisor f U z).toNat)).Finite) :
    zeroCount f U R = 0 ↔ ∀ z ∈ R, (MeromorphicOn.divisor f U z).toNat = 0 := by
  classical
  rw [zeroCount_def, finsum_mem_eq_sum _ hR, Finset.sum_eq_zero_iff]
  simp only [Finite.mem_toFinset, mem_inter_iff, Function.mem_support]
  constructor
  · intro h z hz
    by_contra hne
    exact hne (h z ⟨hz, hne⟩)
  · intro h z hz
    exact h z hz.1

/-- An enlargement leaves the count unchanged exactly when no positive multiplicity is added. -/
theorem zeroCount_eq_iff_of_subset (hRS : R ⊆ S)
    (hS : (S ∩ Function.support (fun z ↦ (MeromorphicOn.divisor f U z).toNat)).Finite) :
    zeroCount f U R = zeroCount f U S ↔
      ∀ z ∈ S \ R, (MeromorphicOn.divisor f U z).toNat = 0 := by
  have hdiff : ((S \ R) ∩ Function.support (fun z ↦ (MeromorphicOn.divisor f U z).toNat)).Finite :=
    hS.subset fun _ hz ↦ ⟨hz.1.1, hz.2⟩
  rw [← zeroCount_eq_zero_iff hdiff, ← zeroCount_add_sdiff hRS hS]
  omega

/-- Enlargements inside a region with finite positive divisor support eventually have the
original zero count if membership eventually introduces no supported points. -/
theorem eventuallyEq_zeroCount_of_eventually_subset {α : Type*} {l : Filter α}
    {R : α → Set 𝕜} {R₀ K : Set 𝕜}
    (hfin : (K ∩ Function.support (fun z ↦ (MeromorphicOn.divisor f U z).toNat)).Finite)
    (hsub : ∀ᶠ p in l, R₀ ⊆ R p ∧ R p ⊆ K)
    (hmem : ∀ z ∈ K ∩ Function.support (fun z ↦ (MeromorphicOn.divisor f U z).toNat),
      ∀ᶠ p in l, z ∈ R p → z ∈ R₀) :
    (fun p ↦ zeroCount f U (R p)) =ᶠ[l] fun _ ↦ zeroCount f U R₀ := by
  filter_upwards [hsub, hfin.eventually_all.mpr hmem] with p hp hstable
  refine ((zeroCount_eq_iff_of_subset hp.1
    (hfin.subset fun z hz ↦ ⟨hp.2 hz.1, hz.2⟩)).2 ?_).symm
  intro z hz
  by_contra hne
  exact hz.2 (hstable z ⟨hp.2 hz.1, hne⟩ hz.1)

/-- If divisor values on the added region are nonnegative, unchanged count means zero divisor
on that difference. No regularity of the chosen values at removable singularities is needed. -/
theorem zeroCount_eq_iff_divisor_eq_zero (hRS : R ⊆ S)
    (hS : (S ∩ Function.support (fun z ↦ (MeromorphicOn.divisor f U z).toNat)).Finite)
    (hnonneg : ∀ z ∈ S \ R, 0 ≤ MeromorphicOn.divisor f U z) :
    zeroCount f U R = zeroCount f U S ↔ ∀ z ∈ S \ R, MeromorphicOn.divisor f U z = 0 := by
  rw [zeroCount_eq_iff_of_subset hRS hS]
  exact forall₂_congr fun z hz ↦ by
    have := hnonneg z hz
    omega

/-- The zero counts of pairwise disjoint subregions of `S` add up to at most the zero count of
`S`, provided `S` has finitely many points of positive multiplicity. -/
theorem sum_zeroCount_le {Rs : List (Set 𝕜)} (hdisj : Rs.Pairwise Disjoint)
    (hsub : ∀ R ∈ Rs, R ⊆ S)
    (hS : (S ∩ Function.support (fun z ↦ (MeromorphicOn.divisor f U z).toNat)).Finite) :
    (Rs.map (zeroCount f U)).sum ≤ zeroCount f U S := by
  induction Rs generalizing S with
  | nil => simp
  | cons R Rs ih =>
    rw [List.pairwise_cons] at hdisj
    have hRS : R ⊆ S := hsub R List.mem_cons_self
    rw [List.map_cons, List.sum_cons, ← zeroCount_add_sdiff hRS hS]
    refine Nat.add_le_add_left (ih hdisj.2 (fun T hT ↦ ?_) ?_) _
    · exact subset_sdiff.2 ⟨hsub T (List.mem_cons_of_mem _ hT), (hdisj.1 T hT).symm⟩
    · exact hS.subset fun z hz ↦ ⟨hz.1.1, hz.2⟩

/-- Intersecting `R` with a set `S` that contains every point of `R` of positive divisor leaves
the zero count unchanged, without any finite-support hypothesis. -/
theorem zeroCount_inter_eq_self (h : ∀ z ∈ R, 0 < MeromorphicOn.divisor f U z → z ∈ S) :
    zeroCount f U (R ∩ S) = zeroCount f U R := by
  rw [zeroCount_def, zeroCount_def]
  refine finsum_mem_inter_support_eq' _ (R ∩ S) R fun z hz ↦ ⟨fun hz' ↦ hz'.1, fun hzR ↦ ⟨hzR, ?_⟩⟩
  exact h z hzR (by have := Function.mem_support.mp hz; omega)

/-- If the divisor vanishes on the frontier of a region, then the region and its interior have
the same zero count. -/
theorem zeroCount_interior (hfr : ∀ z ∈ frontier R, MeromorphicOn.divisor f U z = 0) :
    zeroCount f U (interior R) = zeroCount f U R := by
  rw [← inter_eq_right.mpr interior_subset]
  exact zeroCount_inter_eq_self fun z hz hpos ↦ by_contra fun hint ↦
    hpos.ne' (hfr z ⟨subset_closure hz, hint⟩)

/-- Equal divisor values on `R` give equal signed divisor counts on `R`. -/
theorem divisorCount_congr_divisor {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {g : 𝕜 → F} {V : Set 𝕜}
    (h : ∀ z ∈ R, MeromorphicOn.divisor f U z = MeromorphicOn.divisor g V z) :
    divisorCount f U R = divisorCount g V R := by
  rw [divisorCount_def, divisorCount_def]
  exact finsum_mem_congr rfl h

/-- Equal positive divisor multiplicities on `R` give equal zero counts on `R`. -/
theorem zeroCount_congr_divisor_toNat {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {g : 𝕜 → F} {V : Set 𝕜}
    (h : ∀ z ∈ R, (MeromorphicOn.divisor f U z).toNat = (MeromorphicOn.divisor g V z).toNat) :
    zeroCount f U R = zeroCount g V R := by
  rw [zeroCount_def, zeroCount_def]
  exact finsum_mem_congr rfl h

/-- Functions with equal punctured germs at every point of `U` have the same signed divisor count
on every region `R`. -/
theorem divisorCount_congr_nhdsNE {g : 𝕜 → E} (h : ∀ z ∈ U, f =ᶠ[𝓝[≠] z] g) :
    divisorCount f U R = divisorCount g U R := by
  rw [divisorCount_def, divisorCount_def, MeromorphicOn.divisor_congr_nhdsNE h]

/-- Functions with equal punctured germs at every point of `U` have the same zero count on every
region `R`. -/
theorem zeroCount_congr_nhdsNE {g : 𝕜 → E} (h : ∀ z ∈ U, f =ᶠ[𝓝[≠] z] g) :
    zeroCount f U R = zeroCount g U R := by
  rw [zeroCount_def, zeroCount_def, MeromorphicOn.divisor_congr_nhdsNE h]

end TauCeti

