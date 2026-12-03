/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.AdeleTensor.SchwartzBruhat
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
import TauCeti.Algebra.Module.Equiv.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Decay
import TauCeti.LinearAlgebra.TensorProduct.Basis
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.IdealLattice
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CompletedIdeal
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.FractionalIdeal
import TauCeti.Topology.Algebra.InfiniteSum.PiProd
import TauCeti.Topology.Algebra.Module.ModuleTopology

/-!
# Uniform convergence of lattice sums on adelic vector spaces

Let `K` be a number field with adeles `𝔸 = K_∞ × 𝔸_f`, let `V` be a finite-dimensional `K`-vector
space with `V_𝔸 = 𝔸 ⊗[K] V`, and let `f ∈ S(V_𝔸)` (`adeleTensorSchwartzBruhat`). This file proves
that the lattice sums `∑_{v ∈ V} |f (g (x + 1 ⊗ v))|` converge uniformly for `x` and `g` in
compact sets (`tendstoUniformlyOn_tsum_norm_comp_linearEquiv_add_one_tmul`), and the same for the
transform `f̂` for any nondegenerate `B`
(`tendstoUniformlyOn_tsum_norm_fourierIntegral_comp_linearEquiv_add_one_tmul`).

Mathlib puts no topology on the group `V_𝔸 ≃ₗ[𝔸] V_𝔸`, so `g` runs through a family `G p`
indexed by a topological space `X` such that `p ↦ (G p)⁻¹ y` is continuous for every `y`. This
covers every topology on `GL(V_𝔸)` making `g ↦ g⁻¹ y` continuous (take `X = GL(V_𝔸)` and
`G = id`), for instance `GL_n(𝔸)` acting through a basis, and the ideles acting by scalars
(`tendstoUniformlyOn_tsum_norm_smul_add_one_tmul`). Only the continuity of the inverses enters,
since the bound uses that `x + 1 ⊗ v = g⁻¹ (g (x + 1 ⊗ v))` stays controlled by `g (x + 1 ⊗ v)`.
It cannot be dropped: over `ℚ`, the adeles `aₙ` equal to `1` except for `pₙ` at the `n`-th prime
tend to `1` in `𝔸`, but `∑_{ξ ∈ ℚ} |f (aₙ ξ)|` for `f = exp (-π x_∞²) ⊗ 1_{∏ ℤ_p}` grows like `pₙ`.

The proof gives a summable majorant
(`exists_summable_forall_norm_comp_linearEquiv_add_one_tmul_le`). In the coordinates of a
basis, `g` becomes an `𝔸`-linear automorphism `T` of `𝔸^n` and `f` an element of `S(𝔸^n)`,
spanned by the tensors `φ ⊗ ∏ᵢ gᵢ` with `φ` Schwartz on `(ℝ^{r₁} × ℂ^{r₂})^n` and `gᵢ` test
functions on `𝔸_f`
(`exists_summable_forall_norm_comp_linearEquiv_add_algebraMap_le`). For such a tensor, write
`x + γ = T⁻¹ z` with `z = T (x + γ)` and expand `T⁻¹` in its matrix coefficients, which depend
continuously on the parameter. At the finite places `z_f` lies in the compact support of `∏ᵢ gᵢ`,
so the coordinates of `γ ∈ K^n` lie in one fractional ideal `I` for all parameters in the compact
set. At the infinite places the coefficients are bounded, so `1 + ‖σ γᵢ‖ ≤ A (1 + ‖z_∞‖)`, and the
decay of `φ` bounds the term by `C ∏ᵢ (1 + ‖σ γᵢ‖)^(-k)` on `I^n`, which is summable for
`k > [K : ℚ]` (`NumberField.mixedEmbedding.summable_indicator_one_add_norm_pow_inv`,
`Summable.prod_pi_of_nonneg`). This is the vector-space form of
`exists_summable_forall_norm_comp_mul_add_algebraMap_le` for `𝔸_K`.

## Main results

* `TauCeti.GlobalNumberFields.exists_summable_forall_norm_comp_linearEquiv_add_algebraMap_le`:
  a summable majorant for `‖f (T (x + γ))‖` over `γ ∈ K^n`, on `𝔸^n`.
* `TauCeti.GlobalNumberFields.exists_summable_forall_norm_comp_linearEquiv_add_one_tmul_le`:
  the same over `v ∈ V`, on `V_𝔸`.
* `TauCeti.GlobalNumberFields.tendstoUniformlyOn_tsum_norm_comp_linearEquiv_add_one_tmul`,
  `TauCeti.GlobalNumberFields.tendstoUniformlyOn_tsum_comp_linearEquiv_add_one_tmul`: uniform
  convergence of `∑_{v ∈ V} |f (g (x + 1 ⊗ v))|` and `∑_{v ∈ V} f (g (x + 1 ⊗ v))` on compact sets.
* `tendstoUniformlyOn_tsum_norm_fourierIntegral_comp_linearEquiv_add_one_tmul` (in
  `TauCeti.GlobalNumberFields`): the same for the transform `f̂`.
* `TauCeti.GlobalNumberFields.tendstoUniformlyOn_tsum_norm_smul_add_one_tmul`: the case of ideles
  acting by scalars.

## References

* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, in J. W. S. Cassels
  and A. Fröhlich, eds., *Algebraic Number Theory* (1967), §4.2.
* A. Weil, *Basic Number Theory*, Chapter VII, §2.
-/

public section

noncomputable section

open Function Module NumberField NumberField.mixedEmbedding IsDedekindDomain
  IsDedekindDomain.FiniteAdeleRing Set
open scoped NumberField.AdeleRing TensorProduct SchwartzMap nonZeroDivisors

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]
  {X : Type*} [TopologicalSpace X]

local notation "𝔸f" => FiniteAdeleRing (𝓞 K) K

local notation "eMixed" => InfiniteAdeleRing.continuousAddEquivMixedSpace K

/-! ### Lattice sums on `𝔸^ι` -/

open scoped Classical in
/-- An `𝔸`-linear endomorphism of `𝔸^ι` acts through its matrix coefficients. -/
private theorem linearMap_apply_eq_sum (L : (ι → 𝔸[K]) →ₗ[𝔸[K]] (ι → 𝔸[K])) (z : ι → 𝔸[K])
    (i : ι) : L z i = ∑ j, L (Pi.single j 1) i * z j := by
  rw [LinearMap.pi_apply_eq_sum_univ L z, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Pi.smul_apply, smul_eq_mul, mul_comm, show (fun j' ↦ if j = j' then (1 : 𝔸[K]) else 0) =
    Pi.single j 1 from funext fun j' ↦ by simp [Pi.single_apply, eq_comm]]

/-- The finite component of a finite sum of adeles is the sum of the finite components. -/
private theorem snd_sum (a : ι → 𝔸[K]) : (∑ j, a j).2 = ∑ j, (a j).2 :=
  Prod.snd_sum ..

/-- The infinite component of a finite sum of adeles is the sum of the infinite components. -/
private theorem fst_sum (a : ι → 𝔸[K]) : (∑ j, a j).1 = ∑ j, (a j).1 :=
  Prod.fst_sum ..

/-- A matrix row against a vector in sup norm: `‖∑ⱼ aⱼ wⱼ‖ ≤ (∑ⱼ ‖aⱼ‖) ‖w‖`. -/
private theorem norm_sum_mul_le {E : Type*} [SeminormedRing E] (a w : ι → E) :
    ‖∑ j, a j * w j‖ ≤ (∑ j, ‖a j‖) * ‖w‖ := by
  rw [Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ (norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm w j) (norm_nonneg _)))

/-- In sup norm, `(1 + ‖s‖) ^ (-k |ι|) ≤ ∏ᵢ (1 + ‖sᵢ‖) ^ (-k)`. -/
private theorem inv_one_add_norm_pow_le_prod {E : Type*} [SeminormedAddCommGroup E] (s : ι → E)
    (k : ℕ) : ((1 + ‖s‖) ^ (k * Fintype.card ι))⁻¹ ≤ ∏ i, ((1 + ‖s i‖) ^ k)⁻¹ := by
  rw [Finset.prod_inv_distrib, pow_mul, ← Finset.card_univ, ← Finset.prod_const]
  exact inv_anti₀ (Finset.prod_pos fun _ _ ↦ by positivity) (Finset.prod_le_prod₀
    (fun _ _ ↦ by positivity) fun i _ ↦
      pow_le_pow_left₀ (by positivity) (by linarith [norm_le_pi_norm s i]) k)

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
  have h := congrFun ((T p.1).symm_apply_apply (p.2 + fun i ↦ algebraMap K 𝔸[K] (γ i))) i
  rw [← LinearEquiv.coe_toLinearMap, linearMap_apply_eq_sum] at h
  simp only [LinearEquiv.coe_toLinearMap] at h
  simp only [F, ← AdeleRing.snd_mul, ← snd_sum]
  rw [h, Pi.add_apply, AdeleRing.snd_add, AdeleRing.algebraMap_snd_def, add_sub_cancel_left]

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
  have h : (T p.1).symm z i = (p.2 + fun i ↦ algebraMap K 𝔸[K] (γ i)) i :=
    congrFun ((T p.1).symm_apply_apply _) i
  clear_value z
  rw [← LinearEquiv.coe_toLinearMap, linearMap_apply_eq_sum] at h
  simp only [LinearEquiv.coe_toLinearMap] at h
  -- Infinite part of `x + γ = T⁻¹ z`: `σ γᵢ + xᵢ,∞ = ∑ⱼ R (mᵢⱼ) wⱼ`.
  have hσ : mixedEmbedding K (γ i) = ∑ j, R ((T p.1).symm (Pi.single j 1) i).1 * w j -
      eMixed (p.2 i).1 := by
    have h' := congrArg (fun a : 𝔸[K] ↦ eMixed a.1) h
    simp only [fst_sum, AdeleRing.fst_mul, Pi.add_apply, AdeleRing.fst_add, map_add, map_sum,
      AdeleRing.continuousAddEquivMixedSpace_algebraMap_fst] at h'
    simp only [w, R, InfiniteAdeleRing.continuousAddEquivMixedSpace_apply, map_mul] at h' ⊢
    rw [h', add_sub_cancel_left]
  have hsum : ‖∑ j, R ((T p.1).symm (Pi.single j 1) i).1 * w j‖ ≤ max M 0 * ‖w‖ := by
    refine (norm_sum_mul_le _ w).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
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
      exact inv_one_add_norm_pow_le_prod s k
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

/-! ### Lattice sums on `V_𝔸` -/

variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [TopologicalSpace (𝔸[K] ⊗[K] V)] [IsModuleTopology 𝔸[K] (𝔸[K] ⊗[K] V)]

/-- **Uniform domination of lattice sums on `V_𝔸`.** Let `G p` be `𝔸`-linear automorphisms of
`V_𝔸`, indexed by a topological space `X`, such that `p ↦ (G p)⁻¹ y` is continuous for every `y`.
For `f ∈ S(V_𝔸)` and a compact set `S` of pairs `(p, x)`, there is a summable `u` on `V` with
`‖f (G p (x + 1 ⊗ v))‖ ≤ u v` for all `v ∈ V` and `(p, x) ∈ S`. -/
theorem exists_summable_forall_norm_comp_linearEquiv_add_one_tmul_le
    (G : X → (𝔸[K] ⊗[K] V) ≃ₗ[𝔸[K]] (𝔸[K] ⊗[K] V)) (hG : ∀ y, Continuous fun p ↦ (G p).symm y)
    {f : 𝔸[K] ⊗[K] V → ℂ} (hf : f ∈ adeleTensorSchwartzBruhat K V)
    {S : Set (X × (𝔸[K] ⊗[K] V))} (hS : IsCompact S) :
    ∃ u : V → ℝ, Summable u ∧ ∀ v : V, ∀ p ∈ S, ‖f (G p.1 (p.2 + 1 ⊗ₜ v))‖ ≤ u v := by
  set b := Module.finBasis K V
  set e := TauCeti.ModuleTopology.equivFunHomeomorph (b.baseChange 𝔸[K])
  let T : X → _ := fun p ↦ (b.baseChange 𝔸[K]).equivFun.symm.trans
    ((G p).trans (b.baseChange 𝔸[K]).equivFun)
  have hT (y : Fin (finrank K V) → 𝔸[K]) : Continuous fun p ↦ (T p).symm y := by
    convert e.continuous.comp (hG (e.symm y)) using 1
    funext p
    simp [T, e]
  obtain ⟨u, hu, hfu⟩ := exists_summable_forall_norm_comp_linearEquiv_add_algebraMap_le T hT
    ((mem_adeleTensorSchwartzBruhat_iff b).1 hf)
    (hS.image (continuous_fst.prodMk (e.continuous.comp continuous_snd)))
  refine ⟨fun v ↦ u (b.equivFun v), hu.comp_injective b.equivFun.injective, fun v p hp ↦ ?_⟩
  convert hfu (b.equivFun v) (p.1, e p.2) ⟨p, hp, rfl⟩ using 2
  rw [← funext (b.baseChange_equivFun_one_tmul v)]
  simp only [T, e, comp_apply, TauCeti.ModuleTopology.equivFunHomeomorph_apply]
  rw [← map_add, LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
    LinearEquiv.symm_apply_apply]

/-- **Uniform convergence of lattice sums on `V_𝔸`.** For `f ∈ S(V_𝔸)` the series
`∑_{v ∈ V} |f (g (x + 1 ⊗ v))|` converges uniformly for `(g, x)` in a compact set, where `g = G p`
runs through `𝔸`-linear automorphisms of `V_𝔸` such that `p ↦ g⁻¹ y` is continuous for every
`y`. -/
theorem tendstoUniformlyOn_tsum_norm_comp_linearEquiv_add_one_tmul
    (G : X → (𝔸[K] ⊗[K] V) ≃ₗ[𝔸[K]] (𝔸[K] ⊗[K] V)) (hG : ∀ y, Continuous fun p ↦ (G p).symm y)
    {f : 𝔸[K] ⊗[K] V → ℂ} (hf : f ∈ adeleTensorSchwartzBruhat K V)
    {S : Set (X × (𝔸[K] ⊗[K] V))} (hS : IsCompact S) :
    TendstoUniformlyOn (fun s p ↦ ∑ v ∈ s, ‖f (G p.1 (p.2 + 1 ⊗ₜ v))‖)
      (fun p ↦ ∑' v : V, ‖f (G p.1 (p.2 + 1 ⊗ₜ v))‖) Filter.atTop S := by
  obtain ⟨u, hu, hfu⟩ := exists_summable_forall_norm_comp_linearEquiv_add_one_tmul_le G hG hf hS
  exact tendstoUniformlyOn_tsum hu fun v p hp ↦ (norm_norm _).trans_le (hfu v p hp)

/-- For `f ∈ S(V_𝔸)` the series `∑_{v ∈ V} f (g (x + 1 ⊗ v))` converges uniformly for `(g, x)` in a
compact set, where `g = G p` runs through `𝔸`-linear automorphisms of `V_𝔸` such that
`p ↦ g⁻¹ y` is continuous for every `y`. -/
theorem tendstoUniformlyOn_tsum_comp_linearEquiv_add_one_tmul
    (G : X → (𝔸[K] ⊗[K] V) ≃ₗ[𝔸[K]] (𝔸[K] ⊗[K] V)) (hG : ∀ y, Continuous fun p ↦ (G p).symm y)
    {f : 𝔸[K] ⊗[K] V → ℂ} (hf : f ∈ adeleTensorSchwartzBruhat K V)
    {S : Set (X × (𝔸[K] ⊗[K] V))} (hS : IsCompact S) :
    TendstoUniformlyOn (fun s p ↦ ∑ v ∈ s, f (G p.1 (p.2 + 1 ⊗ₜ v)))
      (fun p ↦ ∑' v : V, f (G p.1 (p.2 + 1 ⊗ₜ v))) Filter.atTop S := by
  obtain ⟨u, hu, hfu⟩ := exists_summable_forall_norm_comp_linearEquiv_add_one_tmul_le G hG hf hS
  exact tendstoUniformlyOn_tsum hu hfu

/-- **Uniform convergence of lattice sums on `V_𝔸` for ideles acting by scalars.** For
`f ∈ S(V_𝔸)` the series `∑_{v ∈ V} |f (a (x + 1 ⊗ v))|` converges uniformly for `(a, x)` in a
compact set of pairs of an idele and a point of `V_𝔸`. -/
theorem tendstoUniformlyOn_tsum_norm_smul_add_one_tmul {f : 𝔸[K] ⊗[K] V → ℂ}
    (hf : f ∈ adeleTensorSchwartzBruhat K V) {S : Set (IdeleGroup (𝓞 K) K × (𝔸[K] ⊗[K] V))}
    (hS : IsCompact S) :
    TendstoUniformlyOn (fun s p ↦ ∑ v ∈ s, ‖f ((p.1 : 𝔸[K]) • (p.2 + 1 ⊗ₜ v))‖)
      (fun p ↦ ∑' v : V, ‖f ((p.1 : 𝔸[K]) • (p.2 + 1 ⊗ₜ v))‖) Filter.atTop S := by
  have hG (y : 𝔸[K] ⊗[K] V) :
      Continuous fun a : IdeleGroup (𝓞 K) K ↦ (LinearEquiv.smulOfUnit a).symm y := by
    refine (Units.continuous_coe_inv.smul (continuous_const (y := y))).congr fun a ↦ ?_
    rw [eq_comm, LinearEquiv.symm_apply_eq, LinearEquiv.smulOfUnit_apply]
    change y = (a : 𝔸[K]) • ((a⁻¹ : IdeleGroup (𝓞 K) K) : 𝔸[K]) • y
    rw [smul_smul, Units.mul_inv, one_smul]
  simpa only [LinearEquiv.smulOfUnit_apply] using
    tendstoUniformlyOn_tsum_norm_comp_linearEquiv_add_one_tmul (fun a ↦ LinearEquiv.smulOfUnit a)
      hG hf hS

variable [MeasurableSpace (𝔸[K] ⊗[K] V)] [BorelSpace (𝔸[K] ⊗[K] V)]

/-- **Uniform convergence of lattice sums of the transform on `V_𝔸`.** For a nondegenerate
bilinear form `B` on `V` and `f ∈ S(V_𝔸)`, the series `∑_{v ∈ V} |f̂ (g (x + 1 ⊗ v))|` of the
transform `f̂` for `ψ (B_𝔸 (·, ·))` and the self-dual measure converges uniformly for `(g, x)` in a
compact set, where `g = G p` runs through `𝔸`-linear automorphisms of `V_𝔸` such that
`p ↦ g⁻¹ y` is continuous for every `y`. -/
theorem tendstoUniformlyOn_tsum_norm_fourierIntegral_comp_linearEquiv_add_one_tmul
    {B : LinearMap.BilinForm K V} (hB : B.Nondegenerate)
    (G : X → (𝔸[K] ⊗[K] V) ≃ₗ[𝔸[K]] (𝔸[K] ⊗[K] V)) (hG : ∀ y, Continuous fun p ↦ (G p).symm y)
    {f : 𝔸[K] ⊗[K] V → ℂ} (hf : f ∈ adeleTensorSchwartzBruhat K V)
    {S : Set (X × (𝔸[K] ⊗[K] V))} (hS : IsCompact S) :
    TendstoUniformlyOn (fun s p ↦ ∑ v ∈ s, ‖VectorFourier.fourierIntegral (adeleAddChar K)
        (adeleTensorSelfDualHaar K V) (B.baseChange 𝔸[K]) f (G p.1 (p.2 + 1 ⊗ₜ v))‖)
      (fun p ↦ ∑' v : V, ‖VectorFourier.fourierIntegral (adeleAddChar K)
        (adeleTensorSelfDualHaar K V) (B.baseChange 𝔸[K]) f (G p.1 (p.2 + 1 ⊗ₜ v))‖)
      Filter.atTop S :=
  tendstoUniformlyOn_tsum_norm_comp_linearEquiv_add_one_tmul G hG
    (fourierIntegral_mem_adeleTensorSchwartzBruhat hB hf) hS

end TauCeti.GlobalNumberFields
