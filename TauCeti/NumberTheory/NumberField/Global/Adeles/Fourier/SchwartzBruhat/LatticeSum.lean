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
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CompletedIdeal
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.FractionalIdeal
import TauCeti.Topology.Algebra.InfiniteSum.PiProd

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

## Main results

* `TauCeti.GlobalNumberFields.exists_summable_forall_norm_comp_linearEquiv_add_algebraMap_le`:
  a summable majorant for `‖f (T p (x + γ))‖` over `γ ∈ K^ι`, uniform on compact sets.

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
/-- For a family `T` of automorphisms of `𝔸^ι` whose inverses vary continuously, a compact set `S`
of pairs `(p, x)` and compact sets `Cⱼ ⊆ 𝔸_f`, the `γ ∈ K^ι` with `(T p (x + γ))ⱼ` in `Cⱼ` at the
finite places for all `j` have all their coordinates in one fractional ideal. -/
private theorem exists_forall_mem_fractionalIdeal [Finite ι]
    (T : X → (ι → 𝔸[K]) ≃ₗ[𝔸[K]] (ι → 𝔸[K]))
    (hT : ∀ y, Continuous fun p ↦ (T p).symm y) {S : Set (X × (ι → 𝔸[K]))} (hS : IsCompact S)
    {C : ι → Set 𝔸f} (hC : ∀ j, IsCompact (C j)) :
    ∃ I : (FractionalIdeal (𝓞 K)⁰ K)ˣ, ∀ p ∈ S, ∀ γ : ι → K,
      (∀ j, (T p.1 (p.2 + fun i ↦ algebraMap K 𝔸[K] (γ i)) j).2 ∈ C j) →
        ∀ i, γ i ∈ (I : FractionalIdeal (𝓞 K)⁰ K) := by
  classical
  have := Fintype.ofFinite ι
  let F : ι → (X × (ι → 𝔸[K])) × (ι → 𝔸f) → 𝔸f := fun i q ↦
    ∑ j, ((T q.1.1).symm (Pi.single j 1) i).2 * q.2 j - (q.1.2 i).2
  have hF (i : ι) : Continuous (F i) := by
    refine (continuous_finsetSum _ fun j _ ↦ ?_).sub
      (continuous_snd.comp ((continuous_apply i).comp (continuous_snd.comp continuous_fst)))
    exact (continuous_snd.comp ((continuous_apply i).comp ((hT _).comp
      (continuous_fst.comp continuous_fst)))).mul ((continuous_apply j).comp continuous_snd)
  obtain ⟨t, ht⟩ := exists_subset_finiteAdelicIdeal_of_isCompact
    (isCompact_iUnion fun i ↦ (hS.prod (isCompact_univ_pi hC)).image (hF i))
  refine ⟨toFractionalIdeal t, fun p hp γ hγ i ↦ ?_⟩
  rw [← algebraMap_mem_finiteAdelicIdeal_iff]
  refine ht (mem_iUnion.2 ⟨i, ⟨(p, fun j ↦ (T p.1 (p.2 + fun i ↦ algebraMap K 𝔸[K] (γ i)) j).2),
    ⟨hp, fun j _ ↦ hγ j⟩, ?_⟩⟩)
  simp only [F, ← AdeleRing.snd_mul, ← AdeleRing.snd_sum]
  rw [LinearEquiv.sum_symm_apply_single_one_mul_apply, Pi.add_apply, AdeleRing.snd_add,
    AdeleRing.algebraMap_snd_def, add_sub_cancel_left]

open scoped Classical in
/-- For a family `T` of automorphisms of `𝔸^ι` whose inverses vary continuously and a compact set
`S` of pairs `(p, x)`, there is `A ≥ 1` with `1 + ‖σ γᵢ‖ ≤ A (1 + ‖(T p (x + γ))_∞‖)` for all
`(p, x) ∈ S`, `γ ∈ K^ι` and `i`, the infinite part read in `(ℝ^{r₁} × ℂ^{r₂})^ι`. -/
private theorem exists_one_add_norm_le (T : X → (ι → 𝔸[K]) ≃ₗ[𝔸[K]] (ι → 𝔸[K]))
    (hT : ∀ y, Continuous fun p ↦ (T p).symm y) {S : Set (X × (ι → 𝔸[K]))} (hS : IsCompact S) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ p ∈ S, ∀ γ : ι → K, ∀ i : ι,
      1 + ‖mixedEmbedding K (γ i)‖ ≤
        A * (1 + ‖fun j ↦ eMixed (T p.1 (p.2 + fun i ↦ algebraMap K 𝔸[K] (γ i)) j).1‖) := by
  classical
  let R := InfiniteAdeleRing.ringEquiv_mixedSpace K
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn (f := fun p ↦
    ∑ i, ∑ j, ‖R ((T p.1).symm (Pi.single j 1) i).1‖) (Continuous.continuousOn <|
      continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦ continuous_norm.comp <|
        (InfiniteAdeleRing.continuous_ringEquiv_mixedSpace K).comp <| continuous_fst.comp <|
          (continuous_apply i).comp <| (hT _).comp continuous_fst)
  obtain ⟨N, hN⟩ := hS.exists_bound_of_continuousOn (f := fun p ↦ fun i ↦ eMixed (p.2 i).1)
    (continuous_pi fun i ↦ (InfiniteAdeleRing.continuousAddEquivMixedSpace K).continuous.comp
      (continuous_fst.comp ((continuous_apply i).comp continuous_snd))).continuousOn
  refine ⟨(1 + max N 0) * (1 + max M 0), one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_right (le_max_right _ _)) (le_add_of_nonneg_right (le_max_right _ _)),
    fun p hp γ i ↦ ?_⟩
  set z := T p.1 (p.2 + fun i ↦ algebraMap K 𝔸[K] (γ i))
  set w : ι → mixedSpace K := fun j ↦ eMixed (z j).1
  have h : ∑ j, (T p.1).symm (Pi.single j 1) i * z j = (p.2 + fun i ↦ algebraMap K 𝔸[K] (γ i)) i :=
    LinearEquiv.sum_symm_apply_single_one_mul_apply _ _ _
  clear_value z
  -- Infinite part of `x + γ = T⁻¹ z`: `σ γᵢ + xᵢ,∞ = ∑ⱼ R (mᵢⱼ) wⱼ`.
  have hσ : mixedEmbedding K (γ i) = ∑ j, R ((T p.1).symm (Pi.single j 1) i).1 * w j -
      eMixed (p.2 i).1 := by
    have h' := congrArg (fun a : 𝔸[K] ↦ eMixed a.1) h
    simp only [AdeleRing.fst_sum, AdeleRing.fst_mul, Pi.add_apply, AdeleRing.fst_add, map_add,
      map_sum, AdeleRing.continuousAddEquivMixedSpace_algebraMap_fst] at h'
    simp only [w, R, InfiniteAdeleRing.continuousAddEquivMixedSpace_apply, map_mul] at h' ⊢
    rw [h', add_sub_cancel_left]
  have hsum : ‖∑ j, R ((T p.1).symm (Pi.single j 1) i).1 * w j‖ ≤ max M 0 * ‖w‖ := by
    refine (Pi.norm_sum_mul_le _ w).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    refine le_trans ?_ ((le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans
      ((hM p hp).trans (le_max_left _ _))))
    exact Finset.single_le_sum (f := fun i ↦ ∑ j, ‖R ((T p.1).symm (Pi.single j 1) i).1‖)
      (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ norm_nonneg _) (Finset.mem_univ i)
  have hx : ‖eMixed (p.2 i).1‖ ≤ max N 0 :=
    (norm_le_pi_norm (fun i ↦ eMixed (p.2 i).1) i).trans ((hN p hp).trans (le_max_left _ _))
  have hle : ‖mixedEmbedding K (γ i)‖ ≤ max M 0 * ‖w‖ + max N 0 := by
    rw [hσ]
    exact (norm_sub_le _ _).trans (add_le_add hsum hx)
  nlinarith [norm_nonneg w, le_max_right N 0, le_max_right M 0,
    mul_nonneg (le_max_right M 0) (norm_nonneg w)]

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
  obtain ⟨I, hI⟩ := exists_forall_mem_fractionalIdeal T hT hS (C := fun j ↦ tsupport (g j)) hgc
  obtain ⟨A, hA1, hA⟩ := exists_one_add_norm_le T hT hS
  have hb (j : ι) : ∃ c, ∀ y, ‖g j y‖ ≤ c :=
    ((hg j).continuous.norm.bddAbove_range_of_hasCompactSupport (hgc j).norm).imp
      fun _ h y ↦ h ⟨y, rfl⟩
  choose c hc using hb
  set k := finrank ℤ (idealLattice K I) + 1
  set n := Fintype.card ι
  obtain ⟨D, hD0, hD⟩ := φ.exists_norm_le_mul_one_add_norm_pow_inv (E' := ι → mixedSpace K)
    (k * n)
  set v : K → ℝ := ((I : FractionalIdeal (𝓞 K)⁰ K) : Set K).indicator
    fun ξ ↦ ((1 + ‖mixedEmbedding K ξ‖) ^ k)⁻¹
  have hv0 : 0 ≤ v := Set.indicator_nonneg fun _ _ ↦ by positivity
  have hcpos : 0 ≤ ∏ j, max (c j) 0 := Finset.prod_nonneg fun j _ ↦ le_max_right _ _
  refine ⟨fun γ ↦ D * A ^ (k * n) * (∏ i, v (γ i)) * ∏ j, max (c j) 0,
    ((Summable.prod_pi_of_nonneg (fun _ ↦ summable_indicator_one_add_norm_pow_inv I
      (Nat.lt_succ_self _)) fun _ ↦ hv0).mul_left (D * A ^ (k * n))).mul_right _,
    fun γ p hp ↦ ?_⟩
  set z := T p.1 (p.2 + fun i ↦ algebraMap K 𝔸[K] (γ i))
  rw [adelePiTensor_apply, norm_mul, norm_prod]
  by_cases hz : ∀ j, (z j).2 ∈ tsupport (g j)
  · have hγ := hI p hp γ hz
    have hprod : ∏ j, ‖g j (z j).2‖ ≤ ∏ j, max (c j) 0 :=
      Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ (hc j _).trans (le_max_left _ _)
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
    exact mul_le_mul hφ hprod (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
      (mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ ↦ hv0 _))
  · push Not at hz
    obtain ⟨j, hj⟩ := hz
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by rw [image_eq_zero_of_notMem_tsupport hj,
      norm_zero]), mul_zero]
    exact mul_nonneg (mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ ↦ hv0 _)) hcpos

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

end TauCeti.GlobalNumberFields
