/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Embedding
public import TauCeti.Analysis.Holder.Iterated
public import TauCeti.MeasureTheory.Function.Lp.BoundedContinuous
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Topology.MetricSpace.Holder

/-!
# The critical embedding of Besov spaces into the bounded `C^k` functions

Let `n` be the dimension of `E`. For every real `s`, `1 ≤ p ≤ ∞` and `k : ℕ` with `k ≤ s - n / p`,
where `n / ∞ = 0`, every element `u` of the Besov space `B^s_{p,1}(E, F)` is the tempered
distribution of a `C^k` function `f` with bounded derivatives through order `k`, and

`∑_{m ≤ k} ‖D^m f‖_∞ ≤ C ‖u‖_{B^s_{p,1}}`.

The critical case is `s = k + n / p`. There the fine index `1` is what makes the series of blocks
converge in `C^k`. For `0 < α < 1` and any fine index `q`, the embedding `B^s_{p,q} ⊆ C_b^{k,α}` is
the composite of the Bernstein embedding `B^s_{p,q} ⊆ B^{s - n / p}_{∞,q}`
(`TauCeti.BesovSpace.inclusionOfExponentLE`), the inclusion in `B^{k+α}_{∞,∞}`
(`TauCeti.BesovSpace.inclusion`) and `TauCeti.BesovSpace.toCkHolderSpace`, whose domain is
`B^{k+α}_{∞,∞}`. It needs `k + α ≤ s - n / p`, so it does not reach the critical order.

## The argument

By the Bernstein embedding `B^s_{p,1} ⊆ B^{s - n / p}_{∞,1}` it is enough to treat `B^k_{∞,1}`. Each
block `Δⱼ u` has spectrum in the ball of radius `2^j φ.rOut`, so it has a smooth, everywhere-defined
representative `Gⱼ` satisfying Bernstein's inequalities at every point:

`‖D^m Gⱼ‖_∞ ≤ C_m 2^{jm} ‖Δⱼ u‖_∞`

(`exists_contDiff_ae_eq_and_norm_iteratedFDeriv_le_of_littlewoodPaleyBlock_eq` in the namespace
`TemperedDistribution`). For `m ≤ k` the right-hand sides have a sum of at most
`C_m ∑ⱼ 2^{jk} ‖Δⱼ u‖_∞ = C_m ‖u‖`. So `f = ∑ⱼ Gⱼ` is `C^k` with `D^m f = ∑ⱼ D^m Gⱼ`. The blocks are
absolutely summable in `L^∞`, with sum the class of `f`, and they sum to `u` in `𝓢'`, so `f`
represents `u`.

## Main declarations

* `TauCeti.BesovSpace.apply_eq_of_forall_toLpTop_eq`,
  `TauCeti.BesovSpace.map_add_of_forall_toLpTop_eq` and
  `TauCeti.BesovSpace.map_smul_of_forall_toLpTop_eq`: a choice of bounded continuous representatives
  of the elements of `B^s_{p,q}` is unique and linear.
* `TemperedDistribution.exists_toLpTop_eq_and_contDiff_and_iteratedFDeriv_eq_tsum`: a tempered
  distribution is the sum of `C^k` representatives of its blocks if their derivatives have summable
  bounds.
* `TauCeti.BesovSpace.exists_toLpTop_eq_and_contDiff_and_norm_iteratedFDeriv_le`:
  `B^k_{∞,1} ⊆ C^k_b`, with a norm bound.
* `TauCeti.BesovSpace.toCkHolderSpaceExponentZero`: the embedding `B^s_{p,1} → C^k_b` for
  `k ≤ s - n / p`, as a continuous linear map, characterised by
  `TauCeti.BesovSpace.toCkHolderSpaceExponentZero_eq_iff` and
  `TauCeti.BesovSpace.coe_toCkHolderSpaceExponentZero_eq_of_toDistr_eq`.
* `TemperedDistribution.MemBesov.exists_ckHolderSpace_exponent_zero_eq`: the unbundled form.

## References

* J. Bergh and J. Löfström, *Interpolation Spaces: An Introduction*, Springer, 1976, Theorem 6.5.1.
* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren der mathematischen Wissenschaften 343, Springer, 2011, Sections 2.1
  and 2.7 (Bernstein's inequalities and inhomogeneous Besov spaces).
* H. Triebel, *Theory of Function Spaces*, Birkhäuser, 1983, Section 2.7.1.
-/

public section

noncomputable section

open MeasureTheory TemperedDistribution Module
open scoped ENNReal NNReal SchwartzMap ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-! ### Summing the blocks -/

namespace TemperedDistribution

open BoundedContinuousFunction

/-- **Summing smooth representatives of the blocks.** Let `u` be a tempered distribution whose
Littlewood–Paley blocks `Δⱼ u` are `L^∞` functions with `C^k` representatives `Gⱼ`, `k ≤ ∞`, and
suppose that for every finite `m ≤ k` the derivatives `D^m Gⱼ` are bounded by the terms of a
summable series. Then `u` is the tempered distribution of a bounded `C^k` function, whose
derivatives of finite order `m ≤ k` are the sums of those of the `Gⱼ`. -/
theorem exists_toLpTop_eq_and_contDiff_and_iteratedFDeriv_eq_tsum {φ : ContDiffBump (0 : E)}
    {k : ℕ∞} {u : 𝓢'(E, F)} {g : ℕ → Lp F ∞ (volume : Measure E)}
    (hu : ∀ j, littlewoodPaleyBlock F φ j u = g j) {G : ℕ → E → F}
    (hG : ∀ j, g j =ᵐ[volume] G j) (hGk : ∀ j, ContDiff ℝ k (G j))
    {v : ℕ → ℕ → ℝ} (hv : ∀ m : ℕ, m ≤ k → Summable (v m))
    (hGv : ∀ m : ℕ, m ≤ k → ∀ j x, ‖iteratedFDeriv ℝ m (G j) x‖ ≤ v m j) :
    ∃ f : E →ᵇ F, (toLpTop volume ℂ f : 𝓢'(E, F)) = u ∧ ContDiff ℝ k f ∧
      ∀ m : ℕ, m ≤ k → iteratedFDeriv ℝ m f = fun x ↦ ∑' j, iteratedFDeriv ℝ m (G j) x := by
  have hGv' (m j : ℕ) (x : E) (hm : m ≤ k) : ‖iteratedFDeriv ℝ m (G j) x‖ ≤ v m j := hGv m hm j x
  have hv0 : Summable (v 0) := hv 0 zero_le
  have h0 (j : ℕ) (x : E) : ‖G j x‖ ≤ v 0 j := by
    simpa only [norm_iteratedFDeriv_zero] using hGv 0 zero_le j x
  have hk : ContDiff ℝ k fun x ↦ ∑' j, G j x := contDiff_tsum hGk hv hGv'
  refine ⟨ofNormedAddCommGroup _ hk.continuous (∑' j, v 0 j) fun x ↦
    tsum_of_norm_bounded hv0.hasSum (h0 · x), ?_, hk, fun m hm ↦ iteratedFDeriv_tsum hGk hv hGv' hm⟩
  set f : E →ᵇ F := ofNormedAddCommGroup _ hk.continuous _ _
  -- The blocks are absolutely summable in `L^∞`, and their sum is the class of `f`.
  have hsum : Summable fun j ↦ ‖g j‖ := hv0.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun j ↦
    Lp.norm_le_of_ae_bound_top ((norm_nonneg _).trans (h0 j 0)) <| by
      filter_upwards [hG j] with x hx
      exact hx ▸ h0 j x
  have hf : toLpTop volume ℂ f = ∑' j, g j := Lp.ext <| by
    filter_upwards [coeFn_toLpTop (𝕜 := ℂ) volume f,
      Lp.coeFn_tsum (tsum_eNorm_ne_top_iff_summable_norm.2 hsum), ae_all_iff.2 hG] with x h₁ h₂ h₃
    rw [h₁, h₂, tsum_congr h₃, coe_ofNormedAddCommGroup]
  -- In `𝓢'` the blocks sum to `u`.
  have h := hsum.of_norm.hasSum.mapL (Lp.toTemperedDistributionCLM F volume ∞)
  simp only [Lp.toTemperedDistributionCLM_apply, ← hu] at h
  rw [hf]
  exact h.unique (hasSum_littlewoodPaleyBlock φ u)

end TemperedDistribution

namespace TauCeti

namespace BesovSpace

open BoundedContinuousFunction

variable (φ : ContDiffBump (0 : E))

/-! ### Bounded continuous representatives -/

section Representative

variable {φ} {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] {R : BesovSpace F φ s p q → E →ᵇ F}

/-- If `R` sends every element of `B^s_{p,q}` to a bounded continuous function representing it, then
every bounded continuous function representing `u` is `R u`. -/
theorem apply_eq_of_forall_toLpTop_eq (hR : ∀ u, (toLpTop volume ℂ (R u) : 𝓢'(E, F)) = u.toDistr)
    {u : BesovSpace F φ s p q} {f : E →ᵇ F}
    (hf : (toLpTop volume ℂ f : 𝓢'(E, F)) = u.toDistr) : R u = f :=
  toTemperedDistribution_toLpTop_injective (μ := volume) ((hR u).trans hf.symm)

/-- A map sending every element of `B^s_{p,q}` to a bounded continuous function representing it is
additive. -/
theorem map_add_of_forall_toLpTop_eq
    (hR : ∀ u, (toLpTop volume ℂ (R u) : 𝓢'(E, F)) = u.toDistr) (u v : BesovSpace F φ s p q) :
    R (u + v) = R u + R v :=
  apply_eq_of_forall_toLpTop_eq hR <| by
    rw [map_add, Lp.toTemperedDistribution_add, hR, hR, toDistr_add]

/-- A map sending every element of `B^s_{p,q}` to a bounded continuous function representing it is
homogeneous over `ℂ`. -/
theorem map_smul_of_forall_toLpTop_eq
    (hR : ∀ u, (toLpTop volume ℂ (R u) : 𝓢'(E, F)) = u.toDistr) (c : ℂ)
    (u : BesovSpace F φ s p q) : R (c • u) = c • R u :=
  apply_eq_of_forall_toLpTop_eq hR <| by
    rw [map_smul, Lp.toTemperedDistribution_smul, hR, toDistr_smul]

end Representative

/-- **`B^k_{∞,1}` consists of bounded `C^k` functions.** There is a constant `C`, depending only on
`E`, `k` and `φ`, such that every `u ∈ B^k_{∞,1}`, with values in any complex Banach space `F`, is
the tempered distribution of a bounded continuous `C^k` function whose derivatives through order `k`
are bounded by `C ‖u‖`. -/
theorem exists_toLpTop_eq_and_contDiff_and_norm_iteratedFDeriv_le (k : ℕ) :
    ∃ C : ℝ≥0, ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
      (u : BesovSpace F φ k ∞ 1), ∃ f : E →ᵇ F,
      (toLpTop volume ℂ f : 𝓢'(E, F)) = u.toDistr ∧ ContDiff ℝ k f ∧
        ∀ m ≤ k, ∀ x, ‖iteratedFDeriv ℝ m f x‖ ≤ C * ‖u‖ := by
  obtain ⟨C, hC⟩ :=
    exists_contDiff_ae_eq_and_norm_iteratedFDeriv_le_of_littlewoodPaleyBlock_eq φ
  refine ⟨(Finset.range (k + 1)).sup C, fun {F} _ _ _ u ↦ ?_⟩
  -- The norm of `u` is the sum of the weighted blocks `2^{jk} ‖Δⱼ u‖`, and these bound the
  -- derivatives through order `k` of the smooth representatives `Gⱼ` of the blocks.
  choose G hG hGs hGC using fun j ↦ hC (u.coe_block j).symm
  have hu : HasSum (fun j : ℕ ↦ ((2 : ℝ) ^ j) ^ k * ‖u.block j‖) ‖u‖ := by
    simpa [← Real.rpow_natCast, ← Real.rpow_mul, mul_comm] using hasSum_norm ENNReal.one_ne_top u
  have hbound (m : ℕ) (hm : m ≤ k) (j : ℕ) (x : E) :
      ‖iteratedFDeriv ℝ m (G j) x‖ ≤ C m * (((2 : ℝ) ^ j) ^ k * ‖u.block j‖) := by
    refine (hGC j m x).trans ?_
    rw [mul_assoc]
    gcongr
    exact one_le_pow₀ one_le_two
  obtain ⟨f, hf, hfk, hfD⟩ := exists_toLpTop_eq_and_contDiff_and_iteratedFDeriv_eq_tsum (k := k)
    (fun j ↦ (u.coe_block j).symm) hG (fun j ↦ (hGs j).of_le (by exact_mod_cast le_top))
    (fun m _ ↦ hu.summable.mul_left (C m : ℝ)) fun m hm ↦ hbound m (by exact_mod_cast hm)
  refine ⟨f, hf, hfk, fun m hm x ↦ ?_⟩
  rw [hfD m (by exact_mod_cast hm)]
  refine (tsum_of_norm_bounded (hu.mul_left (C m : ℝ)) (hbound m hm · x)).trans ?_
  gcongr
  exact Finset.le_sup (Finset.mem_range_succ_iff.2 hm)

/-! ### The embedding as a bounded operator -/

section Operator

variable {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ}

/-- **The critical embedding, elementwise.** There is `C` such that every `u ∈ B^s_{p,1}`,
`k ≤ s - n / p`, is represented by some `f` in `C^k_b` with `‖f‖ ≤ C ‖u‖`. -/
private theorem exists_ckHolderSpace_exponent_zero_eq (h : k ≤ s - finrank ℝ E / p.toReal) :
    ∃ C : ℝ, ∀ u : BesovSpace F φ s p 1, ∃ f : CkHolderSpace k 0 E F,
      (toLpTop volume ℂ f.toBoundedContinuousFunction : 𝓢'(E, F)) = u.toDistr ∧
        ‖f‖ ≤ C * ‖u‖ := by
  obtain ⟨C, hC⟩ := exists_toLpTop_eq_and_contDiff_and_norm_iteratedFDeriv_le φ k
  -- The Bernstein embedding `B^s_{p,1} ⊆ B^{s - n / p}_{∞,1}`, followed by the inclusion in
  -- `B^k_{∞,1}`.
  let S : BesovSpace F φ s p 1 →L[ℂ] BesovSpace F φ k ∞ 1 :=
    inclusion F φ ∞ (h.trans_eq (by simp [div_eq_mul_inv])) le_rfl ∘L
      inclusionOfExponentLE F φ 1 le_top
  refine ⟨(k + 3) * C * ‖S‖, fun u ↦ ?_⟩
  obtain ⟨f, hf, hfk, hfC⟩ := hC (S u)
  have hH : HolderWith (2 * (C * ‖S u‖₊)) 0 (iteratedFDeriv ℝ k f) :=
    holderWith_zero_of_nnnorm_le fun x ↦ NNReal.coe_le_coe.1 <| by
      simpa only [NNReal.coe_mul, coe_nnNorm] using hfC k le_rfl x
  refine ⟨.ofContDiff f hfk (fun m hm ↦ ⟨_, hfC m hm⟩) hH.memHolder, ?_, ?_⟩
  · rw [show (CkHolderSpace.ofContDiff f hfk (fun m hm ↦ ⟨_, hfC m hm⟩)
      hH.memHolder).toBoundedContinuousFunction = f from BoundedContinuousFunction.ext fun x ↦ by
        rw [CkHolderSpace.coe_toBoundedContinuousFunction, CkHolderSpace.coe_ofContDiff], hf]
    exact (toDistr_inclusion _ _ _).trans (toDistr_inclusionOfExponentLE _ _)
  · refine (CkHolderSpace.norm_le_of_norm_iteratedFDeriv_le_of_holderWith (M := C * ‖S u‖)
      (fun m hm x ↦ by rw [CkHolderSpace.coe_ofContDiff]; exact hfC m hm x)
      (by rw [CkHolderSpace.coe_ofContDiff]; exact hH)).trans ?_
    calc _ = (k + 3) * C * ‖S u‖ := by push_cast; ring
      _ ≤ (k + 3) * C * (‖S‖ * ‖u‖) := by gcongr; exact S.le_opNorm u
      _ = _ := by ring

variable (F) in
/-- **The critical embedding `B^s_{p,1} ⊆ C^k_b`**, for `k ≤ s - n / p`, where `n` is the dimension
of `E` and `n / ∞ = 0`: the bounded operator sending an element of the Besov space `B^s_{p,1}` to
the `C^k` function with bounded derivatives through order `k` representing it
(`TauCeti.BesovSpace.toLpTop_toCkHolderSpaceExponentZero`). The space `C^k_b` is
`CkHolderSpace k 0`, whose norm is equivalent to the sum of the supremum norms of the derivatives
through order `k`. -/
def toCkHolderSpaceExponentZero (h : k ≤ s - finrank ℝ E / p.toReal) :
    BesovSpace F φ s p 1 →L[ℝ] CkHolderSpace k 0 E F :=
  have hf := (exists_ckHolderSpace_exponent_zero_eq (F := F) φ h).choose_spec
  -- The representative as a bounded continuous function is linear.
  have hR (u : BesovSpace F φ s p 1) := (hf u).choose_spec.1
  LinearMap.mkContinuous
    { toFun u := (hf u).choose
      map_add' u v := CkHolderSpace.toBoundedContinuousFunction_injective <|
        (map_add_of_forall_toLpTop_eq hR u v).trans
          (CkHolderSpace.toBoundedContinuousFunction_add _ _).symm
      map_smul' c u := CkHolderSpace.toBoundedContinuousFunction_injective <|
        (map_smul_of_forall_toLpTop_eq hR (c : ℂ) u).trans
          (CkHolderSpace.toBoundedContinuousFunction_smul _ _).symm }
    (exists_ckHolderSpace_exponent_zero_eq (F := F) φ h).choose fun u ↦ (hf u).choose_spec.2

variable {φ} {h : k ≤ s - finrank ℝ E / p.toReal}

/-- The `C^k` function `toCkHolderSpaceExponentZero F φ h u` represents `u`: its tempered
distribution is `u`. -/
@[simp]
theorem toLpTop_toCkHolderSpaceExponentZero (u : BesovSpace F φ s p 1) :
    (toLpTop volume ℂ (toCkHolderSpaceExponentZero F φ h u).toBoundedContinuousFunction :
      𝓢'(E, F)) = u.toDistr :=
  ((exists_ckHolderSpace_exponent_zero_eq (F := F) φ h).choose_spec u).choose_spec.1

/-- Any bounded continuous function whose tempered distribution is `u` is the function
`toCkHolderSpaceExponentZero F φ h u`. -/
theorem coe_toCkHolderSpaceExponentZero_eq_of_toDistr_eq {u : BesovSpace F φ s p 1} {f : E →ᵇ F}
    (hf : (toLpTop volume ℂ f : 𝓢'(E, F)) = u.toDistr) :
    ⇑(toCkHolderSpaceExponentZero F φ h u) = f := by
  rw [← CkHolderSpace.coe_toBoundedContinuousFunction]
  exact congrArg DFunLike.coe
    (apply_eq_of_forall_toLpTop_eq (toLpTop_toCkHolderSpaceExponentZero (h := h)) hf)

/-- `toCkHolderSpaceExponentZero F φ h u` is the only element of `C^k_b` representing `u`. -/
theorem toCkHolderSpaceExponentZero_eq_iff {u : BesovSpace F φ s p 1} {f : CkHolderSpace k 0 E F} :
    toCkHolderSpaceExponentZero F φ h u = f ↔
      (toLpTop volume ℂ f.toBoundedContinuousFunction : 𝓢'(E, F)) = u.toDistr :=
  ⟨fun hf ↦ hf ▸ toLpTop_toCkHolderSpaceExponentZero u, fun hf ↦ CkHolderSpace.ext fun x ↦ by
    rw [coe_toCkHolderSpaceExponentZero_eq_of_toDistr_eq hf,
      CkHolderSpace.coe_toBoundedContinuousFunction]⟩

end Operator

end BesovSpace

end TauCeti

/-- **Distributions in `B^s_{p,1}` are `C^k` functions**, for `k ≤ s - n / p`: such a tempered
distribution is a `C^k` function with bounded derivatives through order `k`. -/
theorem TemperedDistribution.MemBesov.exists_ckHolderSpace_exponent_zero_eq
    {φ : ContDiffBump (0 : E)} {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {u : 𝓢'(E, F)}
    (hu : u.MemBesov φ s p 1) {k : ℕ} (h : k ≤ s - finrank ℝ E / p.toReal) :
    ∃ f : TauCeti.CkHolderSpace k 0 E F,
      (BoundedContinuousFunction.toLpTop volume ℂ f.toBoundedContinuousFunction : 𝓢'(E, F)) = u :=
  ⟨TauCeti.BesovSpace.toCkHolderSpaceExponentZero F φ h hu.toBesovSpace, by
    rw [TauCeti.BesovSpace.toLpTop_toCkHolderSpaceExponentZero, hu.toDistr_toBesovSpace]⟩
