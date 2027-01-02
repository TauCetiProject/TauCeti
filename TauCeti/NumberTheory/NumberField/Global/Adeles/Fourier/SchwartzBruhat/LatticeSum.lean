/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.SchwartzBruhat.Pi
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Decay
import TauCeti.Analysis.Normed.Group.Pi
import TauCeti.LinearAlgebra.Matrix.ToLin
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.IdealLattice
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.MixedImage
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CompletedIdeal
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.FractionalIdeal
import TauCeti.Topology.Algebra.InfiniteSum.PiProd
import TauCeti.Topology.Algebra.Support

/-!
# Summable majorants of lattice sums on `𝔸_K^ι`

Let `K` be a number field with adeles `𝔸 = K_∞ × 𝔸_f` and let `ι` be a finite type. For
`f ∈ S(𝔸^ι)` (`adelePiSchwartzBruhat`), a family `T p` of `𝔸`-linear automorphisms of `𝔸^ι` whose
inverses vary continuously in `p`, and a compact set `S` of pairs `(p, x)`, this file gives a
summable majorant on `K^ι` for `‖f (T p (x + γ))‖`, uniform in `(p, x) ∈ S`
(`exists_summable_forall_norm_comp_linearEquiv_add_algebraMap_le`). It is the common input of the
uniform convergence of lattice sums on `𝔸_K`, with ideles acting by scalars
(`exists_summable_forall_norm_comp_mul_add_algebraMap_le`, the case `ι = Unit`), and on adelic
vector spaces `V_𝔸 = 𝔸 ⊗[K] V`, read in the coordinates of a basis
(`exists_summable_forall_norm_comp_linearEquiv_add_one_tmul_le`).

By `adelePiSchwartzBruhat_induction` it suffices to treat a tensor `φ ⊗ ∏ᵢ gᵢ` with `φ` Schwartz on
`(ℝ^{r₁} × ℂ^{r₂})^ι` and `gᵢ` test functions on `𝔸_f`. Write `x + γ = T⁻¹ z` with
`z = T (x + γ)` and expand `T⁻¹` in its matrix coefficients, which depend continuously on the
parameter. At the finite places `z_f` lies in the compact support of `∏ᵢ gᵢ`, so the coordinates of
`γ ∈ K^ι` lie in one fractional ideal `I` for all parameters in the compact set. At the infinite
places the coefficients are bounded, so `1 + ‖σ γᵢ‖ ≤ A (1 + ‖z_∞‖)`, and the decay of `φ` bounds
the term by `C ∏ᵢ (1 + ‖σ γᵢ‖)^(-k)` on `I^ι`, which is summable for `k > [K : ℚ]`
(`NumberField.mixedEmbedding.summable_indicator_one_add_norm_pow_inv`,
`Summable.prod_pi_of_nonneg`).

The same estimates without the translation `x` control the sums over nonzero `ξ ∈ K^ι` of
`f (T p (2_∞ ^ k ξ))` as `k → ±∞`: now `2 ^ k ‖σ ξ‖ ≤ M ‖z_∞‖`, so the term is at most
`C (2 ^ k) ^ (-r) ‖σ ξ‖ ^ (-r)`, and `∑ ‖σ ξ‖ ^ (-r)` converges over nonzero vectors of `I^ι` for
`r > [K : ℚ] * #ι` (`Submodule.summable_norm_mixedEmbedding_rpow`).

Only the inverse `R = T⁻¹` enters the second estimate, through `R z = 2_∞ ^ k ξ`. So it is proved
for families `R p` of `𝔸`-linear endomorphisms, not necessarily invertible, while the first is
stated for automorphisms `T p`. A compact set of matrices over `𝔸` may contain the inverses of
matrices `T` which do not lie in a compact subset of `GL_ι(𝔸)`; this is what gives bounds of
polynomial growth in `T`.

## Main results

* `TauCeti.GlobalNumberFields.exists_summable_forall_norm_comp_linearEquiv_add_algebraMap_le`:
  a summable majorant for `‖f (T p (x + γ))‖` over `γ ∈ K^ι`, uniform on compact sets.
* `TauCeti.GlobalNumberFields.exists_summable_forall_norm_le_of_eq_twoInf_zpow_smul`: for
  `r > [K : ℚ] * #ι` and linear maps `R p`, a summable `u` with `‖f z‖ ≤ (2 ^ k) ^ (-r) u ξ`
  whenever `R p z = 2_∞ ^ k ξ` with `k ∈ ℤ` and `ξ ∈ K^ι` nonzero, uniform on compact sets of
  parameters.

## References

* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, in J. W. S. Cassels
  and A. Fröhlich, eds., *Algebraic Number Theory* (1967), §4.2.
* A. Weil, *Basic Number Theory*, Chapter VII, §2.
-/

public section

noncomputable section

open Function Module NumberField NumberField.mixedEmbedding IsDedekindDomain
  IsDedekindDomain.FiniteAdeleRing Set
open scoped NumberField.AdeleRing SchwartzMap nonZeroDivisors

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]
  {X : Type*} [TopologicalSpace X]

local notation "𝔸f" => FiniteAdeleRing (𝓞 K) K

local notation "eMixed" => InfiniteAdeleRing.continuousAddEquivMixedSpace K

omit [Fintype ι] in
/-- For a continuous family `R` of linear endomorphisms of `𝔸^ι`, a compact set `S` of pairs
`(p, x)` and compact sets `Cⱼ ⊆ 𝔸_f`, the `γ ∈ K^ι` with `x + γ = R p z` for a `z` which lies in
`∏ⱼ Cⱼ` at the finite places have all their coordinates in one fractional ideal. -/
private theorem exists_forall_mem_fractionalIdeal [Finite ι]
    (R : X → (ι → 𝔸[K]) →ₗ[𝔸[K]] (ι → 𝔸[K]))
    (hR : ∀ y, Continuous fun p ↦ R p y) {S : Set (X × (ι → 𝔸[K]))} (hS : IsCompact S)
    {C : ι → Set 𝔸f} (hC : ∀ j, IsCompact (C j)) :
    ∃ I : (FractionalIdeal (𝓞 K)⁰ K)ˣ, ∀ p ∈ S, ∀ (γ : ι → K) (z : ι → 𝔸[K]),
      R p.1 z = (p.2 + fun i ↦ algebraMap K 𝔸[K] (γ i)) → (∀ j, (z j).2 ∈ C j) →
        ∀ i, γ i ∈ (I : FractionalIdeal (𝓞 K)⁰ K) := by
  classical
  have := Fintype.ofFinite ι
  let F : ι → (X × (ι → 𝔸[K])) × (ι → 𝔸f) → 𝔸f := fun i q ↦
    ∑ j, (R q.1.1 (Pi.single j 1) i).2 * q.2 j - (q.1.2 i).2
  have hF (i : ι) : Continuous (F i) := by
    refine (continuous_finsetSum _ fun j _ ↦ ?_).sub
      (continuous_snd.comp ((continuous_apply i).comp (continuous_snd.comp continuous_fst)))
    exact (continuous_snd.comp ((continuous_apply i).comp ((hR _).comp
      (continuous_fst.comp continuous_fst)))).mul ((continuous_apply j).comp continuous_snd)
  obtain ⟨t, ht⟩ := exists_subset_finiteAdelicIdeal_of_isCompact
    (isCompact_iUnion fun i ↦ (hS.prod (isCompact_univ_pi hC)).image (hF i))
  refine ⟨toFractionalIdeal t, fun p hp γ z hz hzC i ↦ ?_⟩
  rw [← algebraMap_mem_finiteAdelicIdeal_iff]
  refine ht (mem_iUnion.2 ⟨i, ⟨(p, fun j ↦ (z j).2), ⟨hp, fun j _ ↦ hzC j⟩, ?_⟩⟩)
  simp only [F, ← AdeleRing.snd_mul, ← AdeleRing.snd_sum]
  rw [LinearMap.sum_apply_single_one_mul_apply, hz, Pi.add_apply, AdeleRing.snd_add,
    AdeleRing.algebraMap_snd_def, add_sub_cancel_left]

open scoped Classical in
/-- For a continuous family `R` of linear endomorphisms of `𝔸^ι` and a compact set `S` of
parameters, there is `M ≥ 0` with `‖((R p z)ᵢ)_∞‖ ≤ M ‖z_∞‖` for all `p ∈ S`, `z ∈ 𝔸^ι` and `i`, the
infinite parts read in `ℝ^{r₁} × ℂ^{r₂}`. -/
private theorem exists_norm_linearMap_fst_le_mul_norm (R : X → (ι → 𝔸[K]) →ₗ[𝔸[K]] (ι → 𝔸[K]))
    (hR : ∀ y, Continuous fun p ↦ R p y) {S : Set X} (hS : IsCompact S) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ S, ∀ (z : ι → 𝔸[K]) (i : ι),
      ‖eMixed (R p z i).1‖ ≤ M * ‖fun j ↦ eMixed (z j).1‖ := by
  classical
  let e := InfiniteAdeleRing.ringEquiv_mixedSpace K
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn (f := fun p ↦
    ∑ i, ∑ j, ‖e (R p (Pi.single j 1) i).1‖) (Continuous.continuousOn <|
      continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦ continuous_norm.comp <|
        (InfiniteAdeleRing.continuous_ringEquiv_mixedSpace K).comp <| continuous_fst.comp <|
          (continuous_apply i).comp (hR _))
  refine ⟨max M 0, le_max_right _ _, fun p hp z i ↦ ?_⟩
  set w : ι → mixedSpace K := fun j ↦ eMixed (z j).1
  -- Infinite part of `R z`, in the matrix coefficients `mᵢⱼ` of `R`: it is `∑ⱼ e (mᵢⱼ) wⱼ`.
  have hy : eMixed (R p z i).1 = ∑ j, e (R p (Pi.single j 1) i).1 * w j := by
    have h := congrArg (fun a : 𝔸[K] ↦ eMixed a.1)
      (LinearMap.sum_apply_single_one_mul_apply (R p) z i)
    simp only [AdeleRing.fst_sum, AdeleRing.fst_mul, map_sum] at h
    simp only [w, e, InfiniteAdeleRing.continuousAddEquivMixedSpace_apply, map_mul] at h ⊢
    exact h.symm
  rw [hy]
  refine (Pi.norm_sum_mul_le _ w).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  refine le_trans ?_ ((le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans
    ((hM p hp).trans (le_max_left _ _))))
  exact Finset.single_le_sum (f := fun i ↦ ∑ j, ‖e (R p (Pi.single j 1) i).1‖)
    (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ norm_nonneg _) (Finset.mem_univ i)

open scoped Classical in
/-- For a family `T` of automorphisms of `𝔸^ι` whose inverses vary continuously and a compact set
`S` of pairs `(p, x)`, there is `A ≥ 1` with `1 + ‖σ γᵢ‖ ≤ A (1 + ‖(T p (x + γ))_∞‖)` for all
`(p, x) ∈ S`, `γ ∈ K^ι` and `i`, the infinite part read in `(ℝ^{r₁} × ℂ^{r₂})^ι`. -/
private theorem exists_one_add_norm_le (T : X → (ι → 𝔸[K]) ≃ₗ[𝔸[K]] (ι → 𝔸[K]))
    (hT : ∀ y, Continuous fun p ↦ (T p).symm y) {S : Set (X × (ι → 𝔸[K]))} (hS : IsCompact S) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ p ∈ S, ∀ γ : ι → K, ∀ i : ι,
      1 + ‖mixedEmbedding K (γ i)‖ ≤
        A * (1 + ‖fun j ↦ eMixed (T p.1 (p.2 + fun i ↦ algebraMap K 𝔸[K] (γ i)) j).1‖) := by
  obtain ⟨M, hM0, hM⟩ :=
    exists_norm_linearMap_fst_le_mul_norm (fun p ↦ (T p).symm.toLinearMap) hT
      (hS.image continuous_fst)
  obtain ⟨N, hN⟩ := hS.exists_bound_of_continuousOn (f := fun p ↦ fun i ↦ eMixed (p.2 i).1)
    (continuous_pi fun i ↦ (InfiniteAdeleRing.continuousAddEquivMixedSpace K).continuous.comp
      (continuous_fst.comp ((continuous_apply i).comp continuous_snd))).continuousOn
  refine ⟨(1 + max N 0) * (1 + M), one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_right (le_max_right _ _)) (le_add_of_nonneg_right hM0),
    fun p hp γ i ↦ ?_⟩
  have hy := hM p.1 (mem_image_of_mem _ hp)
    (T p.1 (p.2 + fun i ↦ algebraMap K 𝔸[K] (γ i))) i
  set w : ι → mixedSpace K :=
    fun j ↦ eMixed (T p.1 (p.2 + fun i ↦ algebraMap K 𝔸[K] (γ i)) j).1
  rw [LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply, Pi.add_apply, AdeleRing.fst_add,
    map_add, AdeleRing.continuousAddEquivMixedSpace_algebraMap_fst] at hy
  have hx : ‖eMixed (p.2 i).1‖ ≤ max N 0 :=
    (norm_le_pi_norm (fun i ↦ eMixed (p.2 i).1) i).trans ((hN p hp).trans (le_max_left _ _))
  have hle : ‖mixedEmbedding K (γ i)‖ ≤ M * ‖w‖ + max N 0 :=
    (norm_le_add_norm_add' _ _).trans (add_le_add hy hx)
  nlinarith [norm_nonneg w, le_max_right N 0, mul_nonneg hM0 (norm_nonneg w)]

open scoped Classical in
/-- A generator `φ ⊗ ∏ⱼ gⱼ` of `S(𝔸^ι)` is bounded by a constant multiple of `|φ|` at the infinite
places, and it vanishes at `z` unless `(zⱼ)_f` lies in the support of `gⱼ` for every `j`. -/
private theorem exists_norm_adelePiTensor_le (φ : 𝓢(ι → mixedSpace K, ℂ)) {g : ι → 𝔸f → ℂ}
    (hg : ∀ j, IsLocallyConstant (g j)) (hgc : ∀ j, HasCompactSupport (g j)) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ z : ι → 𝔸[K], ‖adelePiTensor K φ (fun b ↦ ∏ j, g j (b j)) z‖ ≤
        ‖φ fun j ↦ eMixed (z j).1‖ * C) ∧
      ∀ z : ι → 𝔸[K], (¬ ∀ j, (z j).2 ∈ tsupport (g j)) →
        adelePiTensor K φ (fun b ↦ ∏ j, g j (b j)) z = 0 := by
  obtain ⟨C, hC⟩ := (continuous_finsetProd _ fun j _ ↦ (hg j).continuous.comp
    (continuous_apply j)).bounded_above_of_compact_support (HasCompactSupport.fintype_prod hgc)
  refine ⟨C, (norm_nonneg _).trans (hC 0), fun z ↦ ?_, fun z hz ↦ ?_⟩
  · rw [adelePiTensor_apply, norm_mul]
    exact mul_le_mul_of_nonneg_left (hC fun j ↦ (z j).2) (norm_nonneg _)
  · obtain ⟨j, hj⟩ := not_forall.1 hz
    have h0 : g j (z j).2 = 0 := image_eq_zero_of_notMem_tsupport hj
    rw [adelePiTensor_apply, Finset.prod_eq_zero (Finset.mem_univ j) h0, mul_zero]

open scoped Classical in
/-- The majorant of `exists_summable_forall_norm_comp_linearEquiv_add_algebraMap_le` for a
generator `φ ⊗ ∏ⱼ gⱼ` of `S(𝔸^ι)`. -/
private theorem exists_summable_forall_norm_adelePiTensor_le
    (T : X → (ι → 𝔸[K]) ≃ₗ[𝔸[K]] (ι → 𝔸[K])) (hT : ∀ y, Continuous fun p ↦ (T p).symm y)
    (φ : 𝓢(ι → mixedSpace K, ℂ)) {g : ι → 𝔸f → ℂ} (hg : ∀ j, IsLocallyConstant (g j))
    (hgc : ∀ j, HasCompactSupport (g j)) {S : Set (X × (ι → 𝔸[K]))} (hS : IsCompact S) :
    ∃ u : (ι → K) → ℝ, Summable u ∧ ∀ γ : ι → K, ∀ p ∈ S,
      ‖adelePiTensor K φ (fun b ↦ ∏ j, g j (b j))
        (T p.1 (p.2 + fun i ↦ algebraMap K 𝔸[K] (γ i)))‖ ≤ u γ := by
  obtain ⟨I, hI⟩ := exists_forall_mem_fractionalIdeal (fun p ↦ (T p).symm.toLinearMap) hT hS
    (C := fun j ↦ tsupport (g j)) hgc
  obtain ⟨A, hA1, hA⟩ := exists_one_add_norm_le T hT hS
  obtain ⟨C, hC0, hC, hCz⟩ := exists_norm_adelePiTensor_le φ hg hgc
  set k := finrank ℤ (idealLattice K I) + 1
  set n := Fintype.card ι
  obtain ⟨D, hD0, hD⟩ := φ.exists_norm_le_mul_one_add_norm_pow_inv (E' := ι → mixedSpace K)
    (k * n)
  set v : K → ℝ := ((I : FractionalIdeal (𝓞 K)⁰ K) : Set K).indicator
    fun ξ ↦ ((1 + ‖mixedEmbedding K ξ‖) ^ k)⁻¹
  have hv0 : 0 ≤ v := Set.indicator_nonneg fun _ _ ↦ by positivity
  refine ⟨fun γ ↦ D * A ^ (k * n) * (∏ i, v (γ i)) * C,
    ((Summable.prod_pi_of_nonneg (fun _ ↦ summable_indicator_one_add_norm_pow_inv I
      (Nat.lt_succ_self _)) fun _ ↦ hv0).mul_left (D * A ^ (k * n))).mul_right _,
    fun γ p hp ↦ ?_⟩
  set z := T p.1 (p.2 + fun i ↦ algebraMap K 𝔸[K] (γ i))
  by_cases hz : ∀ j, (z j).2 ∈ tsupport (g j)
  · have hγ := hI p hp γ z ((T p.1).symm_apply_apply _) hz
    -- The sup-norm vector `s = (σ γᵢ)ᵢ` satisfies the Peetre-type bound.
    set s : ι → mixedSpace K := fun i ↦ mixedEmbedding K (γ i)
    set w : ι → mixedSpace K := fun j ↦ eMixed (z j).1
    have hs : 1 + ‖s‖ ≤ A * (1 + ‖w‖) := by
      have h0 : 0 ≤ A * (1 + ‖w‖) - 1 := by nlinarith [norm_nonneg w]
      have := (pi_norm_le_iff_of_nonneg (x := s) h0).2 fun i ↦ by linarith [hA p hp γ i]
      linarith
    have hv : ((1 + ‖s‖) ^ (k * n))⁻¹ ≤ ∏ i, v (γ i) := by
      rw [Finset.prod_congr rfl fun i _ ↦ Set.indicator_of_mem (hγ i) _]
      exact Pi.inv_one_add_norm_pow_le_prod s k
    have hφ : ‖φ w‖ ≤ D * A ^ (k * n) * ∏ i, v (γ i) :=
      (hD A w s hs).trans (mul_le_mul_of_nonneg_left hv (by positivity))
    exact (hC z).trans (mul_le_mul_of_nonneg_right hφ hC0)
  · rw [hCz z hz, norm_zero]
    exact mul_nonneg (mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ ↦ hv0 _)) hC0

/-- **Uniform domination of lattice sums on `𝔸^ι`.** Let `T p` be `𝔸`-linear automorphisms of
`𝔸^ι`, indexed by a topological space `X`, such that `p ↦ (T p)⁻¹ y` is continuous for every `y`.
For `f ∈ S(𝔸^ι)` and a compact set `S` of pairs `(p, x)`, there is a summable `u` on `K^ι` with
`‖f (T p (x + γ))‖ ≤ u γ` for all `γ ∈ K^ι` and `(p, x) ∈ S`. -/
theorem exists_summable_forall_norm_comp_linearEquiv_add_algebraMap_le
    (T : X → (ι → 𝔸[K]) ≃ₗ[𝔸[K]] (ι → 𝔸[K])) (hT : ∀ y, Continuous fun p ↦ (T p).symm y)
    {f : (ι → 𝔸[K]) → ℂ} (hf : f ∈ adelePiSchwartzBruhat K ι) {S : Set (X × (ι → 𝔸[K]))}
    (hS : IsCompact S) :
    ∃ u : (ι → K) → ℝ, Summable u ∧ ∀ γ : ι → K, ∀ p ∈ S,
      ‖f (T p.1 (p.2 + fun i ↦ algebraMap K 𝔸[K] (γ i)))‖ ≤ u γ := by
  induction hf using adelePiSchwartzBruhat_induction with
  | tensor φ g hg hgc => exact exists_summable_forall_norm_adelePiTensor_le T hT φ hg hgc hS
  | zero => exact ⟨0, summable_zero, fun _ _ _ ↦ by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨u, hu, hfu⟩ := hf
    obtain ⟨v, hv, hgv⟩ := hg
    exact ⟨u + v, hu.add hv, fun γ p hp ↦
      (norm_add_le _ _).trans (add_le_add (hfu γ p hp) (hgv γ p hp))⟩
  | smul c f _ hf =>
    obtain ⟨u, hu, hfu⟩ := hf
    exact ⟨fun γ ↦ ‖c‖ * u γ, hu.mul_left _, fun γ p hp ↦ by
      rw [_root_.Pi.smul_apply, _root_.norm_smul]
      exact mul_le_mul_of_nonneg_left (hfu γ p hp) (norm_nonneg c)⟩

open scoped Classical in
/-- The infinite part of the majorant of
`exists_summable_forall_norm_le_of_eq_twoInf_zpow_smul`: for a Schwartz function `φ`,
`|φ (z_∞)| ≤ D (2 ^ k) ^ (-r) ‖σ ξ‖ ^ (-r)` if `R p z = 2_∞ ^ k ξ`. -/
private theorem exists_norm_le_of_eq_twoInf_zpow_smul
    (R : X → (ι → 𝔸[K]) →ₗ[𝔸[K]] (ι → 𝔸[K])) (hR : ∀ y, Continuous fun p ↦ R p y)
    (φ : 𝓢(ι → mixedSpace K, ℂ)) {S : Set X} (hS : IsCompact S) {r : ℝ} (hr : 0 ≤ r) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ ξ : ι → K, ξ ≠ 0 → ∀ p ∈ S, ∀ (k : ℤ) (z : ι → 𝔸[K]),
      R p z = (twoInf K ^ k • fun i ↦ algebraMap K 𝔸[K] (ξ i)) →
        ‖φ fun j ↦ eMixed (z j).1‖ ≤
          D * (((2 : ℝ) ^ k) ^ (-r) * ‖fun i ↦ mixedEmbedding K (ξ i)‖ ^ (-r)) := by
  obtain ⟨M, hM0, hM⟩ := exists_norm_linearMap_fst_le_mul_norm R hR hS
  obtain ⟨D, hD⟩ := φ.exists_norm_le_mul_one_add_norm_rpow (-r)
  have hD0 : 0 ≤ D := by simpa using (norm_nonneg _).trans (hD 0)
  refine ⟨D / (M + 1) ^ (-r), by positivity, fun ξ hξ p hp k z hz ↦ ?_⟩
  set s : ι → mixedSpace K := fun i ↦ mixedEmbedding K (ξ i)
  set w : ι → mixedSpace K := fun j ↦ eMixed (z j).1
  have hs : 0 < ‖s‖ := norm_pos_iff.2 fun h ↦ hξ <| funext fun i ↦
    (map_eq_zero_iff _ (mixedEmbedding_injective K)).1 (congrFun h i)
  have hsw : 2 ^ k * ‖s‖ / (M + 1) ≤ 1 + ‖w‖ := by
    rw [div_le_iff₀' (by positivity), ← le_div_iff₀' (by positivity)]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
    have h := hM p hp z i
    rw [hz, Pi.smul_apply, Units.smul_def, smul_eq_mul,
      norm_continuousAddEquivMixedSpace_fst_twoInf_zpow_mul,
      AdeleRing.continuousAddEquivMixedSpace_algebraMap_fst] at h
    rw [le_div_iff₀' (by positivity)]
    exact h.trans (by nlinarith [norm_nonneg w])
  calc ‖φ w‖ ≤ D * (1 + ‖w‖) ^ (-r) := hD w
    _ ≤ D * (2 ^ k * ‖s‖ / (M + 1)) ^ (-r) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (by positivity) hsw (neg_nonpos.2 hr)) hD0
    _ = D / (M + 1) ^ (-r) * (((2 : ℝ) ^ k) ^ (-r) * ‖s‖ ^ (-r)) := by
      rw [Real.div_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) hs.le]
      ring

open scoped Classical in
/-- The majorant of `exists_summable_forall_norm_le_of_eq_twoInf_zpow_smul` for a generator
`φ ⊗ ∏ⱼ gⱼ` of `S(𝔸^ι)`. -/
private theorem exists_summable_forall_norm_adelePiTensor_le_of_eq_twoInf_zpow_smul
    (R : X → (ι → 𝔸[K]) →ₗ[𝔸[K]] (ι → 𝔸[K])) (hR : ∀ y, Continuous fun p ↦ R p y)
    (φ : 𝓢(ι → mixedSpace K, ℂ)) {g : ι → 𝔸f → ℂ} (hg : ∀ j, IsLocallyConstant (g j))
    (hgc : ∀ j, HasCompactSupport (g j)) {S : Set X} (hS : IsCompact S) {r : ℝ}
    (hr : (finrank ℚ K * Fintype.card ι : ℕ) < r) :
    ∃ u : (ι → K) → ℝ, Summable u ∧ (∀ ξ, 0 ≤ u ξ) ∧
      ∀ ξ : ι → K, ξ ≠ 0 → ∀ p ∈ S, ∀ (k : ℤ) (z : ι → 𝔸[K]),
        R p z = (twoInf K ^ k • fun i ↦ algebraMap K 𝔸[K] (ξ i)) →
          ‖adelePiTensor K φ (fun b ↦ ∏ j, g j (b j)) z‖ ≤ ((2 : ℝ) ^ k) ^ (-r) * u ξ := by
  obtain ⟨I, hI⟩ := exists_forall_mem_fractionalIdeal R hR (hS.prod (isCompact_singleton (x := 0)))
    (C := fun j ↦ tsupport (g j)) hgc
  obtain ⟨D, hD0, hD⟩ := exists_norm_le_of_eq_twoInf_zpow_smul R hR φ hS
    ((Nat.cast_nonneg _).trans hr.le)
  obtain ⟨C, hC0, hC, hCz⟩ := exists_norm_adelePiTensor_le φ hg hgc
  -- the vectors with coordinates in `I` form a finitely generated module
  let Λ : Submodule (𝓞 K) (ι → K) :=
    Submodule.pi univ fun _ ↦ ((I : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K)
  have : Module.Finite (𝓞 K) Λ :=
    Module.Finite.iff_fg.2 (Submodule.fg_pi fun _ ↦ FractionalIdeal.fg_unit I)
  let v : (ι → K) → ℝ := (Λ : Set (ι → K)).indicator fun ξ ↦ ‖fun i ↦ mixedEmbedding K (ξ i)‖ ^ (-r)
  have hv : Summable v :=
    summable_subtype_iff_indicator.1 (Λ.summable_norm_mixedEmbedding_rpow (neg_lt_neg hr))
  have hv0 (ξ) : 0 ≤ v ξ := Set.indicator_nonneg (fun _ _ ↦ by positivity) ξ
  refine ⟨fun ξ ↦ D * C * v ξ, hv.mul_left _,
    fun ξ ↦ mul_nonneg (by positivity) (hv0 ξ), fun ξ hξ p hp k z hRz ↦ ?_⟩
  by_cases hz : ∀ j, (z j).2 ∈ tsupport (g j)
  · -- `2_∞ ^ k` does not change the finite part, so the coordinates of `ξ` lie in `I`
    have hξI : ξ ∈ Λ := Submodule.mem_pi.2 fun i _ ↦ FractionalIdeal.mem_coeToSubmodule.2 <|
      hI (p, 0) ⟨hp, rfl⟩ ξ (((twoInf K ^ k)⁻¹ : 𝔸[K]ˣ) • z) (by
        rw [Units.smul_def, map_smul, hRz, zero_add, ← Units.smul_def, inv_smul_smul]) (fun j ↦ by
        rw [← _root_.zpow_neg, Pi.smul_apply, Units.smul_def, smul_eq_mul, snd_twoInf_zpow_mul]
        exact hz j) i
    have hvξ : v ξ = ‖fun i ↦ mixedEmbedding K (ξ i)‖ ^ (-r) := Set.indicator_of_mem hξI _
    calc _ ≤ D * (((2 : ℝ) ^ k) ^ (-r) * v ξ) * C :=
          (hC z).trans (mul_le_mul_of_nonneg_right (hvξ ▸ hD ξ hξ p hp k z hRz) hC0)
      _ = ((2 : ℝ) ^ k) ^ (-r) * (D * C * v ξ) := by ring
  · rw [hCz z hz, norm_zero]
    exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (hv0 ξ))

/-- **Domination of dyadically scaled lattice sums on `𝔸^ι`.** Let `R p` be `𝔸`-linear
endomorphisms of `𝔸^ι`, indexed by a topological space `X`, such that `p ↦ R p y` is continuous
for every `y`. For `f ∈ S(𝔸^ι)`, a compact set `S` of parameters and a real `r > [K : ℚ] * #ι`,
there is a summable `u ≥ 0` on `K^ι` such that `‖f z‖ ≤ (2 ^ k) ^ (-r) u ξ` whenever
`R p z = 2_∞ ^ k ξ` with `ξ ∈ K^ι` nonzero, `p ∈ S` and `k ∈ ℤ`. If `R p` is invertible with
inverse `T`, this is a bound for `f (T (2_∞ ^ k ξ))`. -/
theorem exists_summable_forall_norm_le_of_eq_twoInf_zpow_smul
    (R : X → (ι → 𝔸[K]) →ₗ[𝔸[K]] (ι → 𝔸[K])) (hR : ∀ y, Continuous fun p ↦ R p y)
    {f : (ι → 𝔸[K]) → ℂ} (hf : f ∈ adelePiSchwartzBruhat K ι) {S : Set X} (hS : IsCompact S) {r : ℝ}
    (hr : (finrank ℚ K * Fintype.card ι : ℕ) < r) :
    ∃ u : (ι → K) → ℝ, Summable u ∧ (∀ ξ, 0 ≤ u ξ) ∧
      ∀ ξ : ι → K, ξ ≠ 0 → ∀ p ∈ S, ∀ (k : ℤ) (z : ι → 𝔸[K]),
        R p z = (twoInf K ^ k • fun i ↦ algebraMap K 𝔸[K] (ξ i)) →
          ‖f z‖ ≤ ((2 : ℝ) ^ k) ^ (-r) * u ξ := by
  induction hf using adelePiSchwartzBruhat_induction with
  | tensor φ g hg hgc =>
    exact exists_summable_forall_norm_adelePiTensor_le_of_eq_twoInf_zpow_smul R hR φ hg hgc hS hr
  | zero => exact ⟨0, summable_zero, fun _ ↦ le_rfl, fun _ _ _ _ _ _ _ ↦ by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨u, hu, hu0, hfu⟩ := hf
    obtain ⟨v, hv, hv0, hgv⟩ := hg
    refine ⟨u + v, hu.add hv, fun ξ ↦ add_nonneg (hu0 ξ) (hv0 ξ), fun ξ hξ p hp k z hz ↦ ?_⟩
    rw [Pi.add_apply, Pi.add_apply, mul_add]
    exact (norm_add_le _ _).trans (add_le_add (hfu ξ hξ p hp k z hz) (hgv ξ hξ p hp k z hz))
  | smul c f _ hf =>
    obtain ⟨u, hu, hu0, hfu⟩ := hf
    refine ⟨fun ξ ↦ ‖c‖ * u ξ, hu.mul_left _, fun ξ ↦ mul_nonneg (norm_nonneg c) (hu0 ξ),
      fun ξ hξ p hp k z hz ↦ ?_⟩
    rw [_root_.Pi.smul_apply, _root_.norm_smul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hfu ξ hξ p hp k z hz) (norm_nonneg c)

end TauCeti.GlobalNumberFields
