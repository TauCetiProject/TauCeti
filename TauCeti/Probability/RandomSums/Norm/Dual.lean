/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomSums.Norm
import Mathlib.Analysis.LocallyConvex.Bipolar
import Mathlib.Analysis.LocallyConvex.WeakDual
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic
import TauCeti.Analysis.Normed.Operator.Norming
import TauCeti.Probability.RandomSums.Norm.Map
import TauCeti.Probability.RandomSums.Norm.Semicontinuity
import TauCeti.Topology.Algebra.Module.Spaces.ContinuousLinearMap
import TauCeti.Topology.Instances.ENNReal

/-!
# Random norms of tuples of operators and functionals

The random norm `MeasureTheory.Measure.lawNorm ν s f` of a finite tuple `f` of bounded operators
`E → F`, in particular of functionals on `E`, can be computed from the values of the operators on
vectors of `E`.

* `MeasureTheory.Measure.exists_finset_lawNorm_le_ofReal_mul`: finitely many vectors of norm at
  most one recover the random norm of `f` up to a factor `A > 1`, for all coefficient laws and
  exponents at once.
* `MeasureTheory.Measure.lawNorm_le_liminf_of_tendsto_apply`: the random norm is lower
  semicontinuous under pointwise convergence of the operators, for every coefficient law and
  exponent. For functionals this is weak-star lower semicontinuity.
* `MeasureTheory.Measure.lawNorm_le_of_forall_norm_sum_apply_le_one`: for `1 ≤ q`, the ball of any
  radius for the random norm at moment `q` of the tuples in `E⋆` is its own bipolar with respect to
  the pairing `∑ i, fᵢ (xᵢ)` with the tuples in `E`.
* `MeasureTheory.Measure.lawNorm_strongDual_le_mul`: let `1 ≤ q`, and suppose that the random norms
  at moment `p` of all tuples `x` in `E` are at most `K` times the supremum of `‖∑ i, gᵢ (xᵢ)‖` over
  the tuples `g` in `E⋆` of random norm at most one at moment `q`. Then a tuple `f` in `E⋆` with
  `‖∑ i, fᵢ (xᵢ)‖ ≤ C ‖x‖` for all tuples `x`, in terms of the random norm at moment `p`, has random
  norm at most `K C` at moment `q`.

The last result exchanges the roles of `E` and `E⋆` without a loss in the constant and without
reflexivity or completeness of `E`. It follows from the bipolar theorem, which applies since the
random balls in `E⋆` are weak-star closed by the lower semicontinuity.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.4 and 8.4.1–8.4.3, pp. 211–213.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal ComplexOrder

namespace MeasureTheory.Measure

variable {ι : Type*} [Fintype ι] {𝕜 E F : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜]
  [OpensMeasurableSpace 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Evaluating a tuple of operators on finitely many vectors of norm at most one does not
increase its random norm. The values are measured in the supremum norm. The coefficient law and
the exponent are arbitrary. -/
theorem lawNorm_apply_finset_le (ν : Measure 𝕜) (s : ℝ≥0∞) (f : ι → E →L[𝕜] F) {t : Finset E}
    (ht : ∀ e ∈ t, ‖e‖ ≤ 1) :
    lawNorm ν s (fun i (e : t) ↦ f i e) ≤ lawNorm ν s f := by
  rw [lawNorm_def, lawNorm_def]
  refine eLpNorm_mono (by fun_prop : Continuous _).aestronglyMeasurable fun z ↦ ?_
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun e ↦ ?_
  have h := (∑ i, z i • f i).le_of_opNorm_le_of_le le_rfl (ht e e.property)
  simpa using h

/-- A finite tuple of operators is almost normed by its values on finitely many vectors of norm
at most one. For every `A > 1` a single finite set of such vectors serves all coefficient laws
and all exponents. -/
theorem exists_finset_lawNorm_le_ofReal_mul (f : ι → E →L[𝕜] F) {A : ℝ} (hA : 1 < A) :
    ∃ t : Finset E, (∀ e ∈ t, ‖e‖ ≤ 1) ∧ ∀ (ν : Measure 𝕜) (s : ℝ≥0∞),
      lawNorm ν s f ≤ ENNReal.ofReal A * lawNorm ν s (fun i (e : t) ↦ f i e) := by
  have : FiniteDimensional 𝕜 (Submodule.span 𝕜 (range f)) := .span_of_finite 𝕜 (finite_range f)
  obtain ⟨t, ht, htn⟩ := (Submodule.span 𝕜 (range f)).exists_finset_norming hA
  refine ⟨t, ht, lawNorm_le_ofReal_mul_of_forall_norm_sum_le fun z ↦ ?_⟩
  obtain ⟨e, he, hz⟩ := htn (∑ i, z i • f i) <| Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))
  refine hz.trans (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hA.le))
  simpa using norm_le_pi_norm (∑ i, z i • fun e : t ↦ f i e) ⟨e, he⟩

/-- The random norm of a tuple of operators is lower semicontinuous under pointwise convergence
of the operators, for every coefficient law and every exponent. For scalar-valued operators this
is weak-star lower semicontinuity on a dual space, tested only against the predual. -/
theorem lawNorm_le_liminf_of_tendsto_apply {α : Type*} {l : Filter α} (ν : Measure 𝕜)
    (s : ℝ≥0∞) {f : α → ι → E →L[𝕜] F} {g : ι → E →L[𝕜] F}
    (h : ∀ i e, Tendsto (fun a ↦ f a i e) l (𝓝 (g i e))) :
    lawNorm ν s g ≤ l.liminf fun a ↦ lawNorm ν s (f a) := by
  refine ENNReal.le_of_forall_one_lt_le_ofReal_pow_mul 1 fun A hA ↦ ?_
  obtain ⟨t, ht, htA⟩ := exists_finset_lawNorm_le_ofReal_mul g hA
  rw [pow_one]
  refine (htA ν s).trans (mul_le_mul_right ?_ _)
  have hlim : Tendsto (fun a i (e : t) ↦ f a i e) l (𝓝 fun i (e : t) ↦ g i e) :=
    tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun e ↦ h i e
  calc lawNorm ν s (fun i (e : t) ↦ g i e)
      ≤ (𝓝 fun i (e : t) ↦ g i e).liminf (lawNorm ν s) :=
        (lowerSemicontinuous_lawNorm ν s).le_liminf _
    _ ≤ l.liminf fun a ↦ lawNorm ν s (fun i (e : t) ↦ f a i e) := liminf_le_liminf_of_le hlim
    _ ≤ l.liminf fun a ↦ lawNorm ν s (f a) :=
        liminf_le_liminf (.of_forall fun a ↦ lawNorm_apply_finset_le ν s (f a) ht)

/-- **The bipolar theorem for random balls.** Let `1 ≤ q`. If a tuple `f` of functionals on `E`
satisfies `‖∑ i, fᵢ (xᵢ)‖ ≤ 1` for every tuple `x` in `E` with `‖∑ i, gᵢ (xᵢ)‖ ≤ 1` for all tuples
`g` of functionals of random norm at most `R` at moment `q`, then the random norm of `f` at moment
`q` is at most `R`. The coefficient law and the radius are arbitrary, and `E` need not be
complete. -/
theorem lawNorm_le_of_forall_norm_sum_apply_le_one {ν : Measure 𝕜} {q R : ℝ≥0∞} (hq : 1 ≤ q)
    {f : ι → StrongDual 𝕜 E}
    (h : ∀ x : ι → E, (∀ g : ι → StrongDual 𝕜 E, lawNorm ν q g ≤ R → ‖∑ i, g i (x i)‖ ≤ 1) →
      ‖∑ i, f i (x i)‖ ≤ 1) :
    lawNorm ν q f ≤ R := by
  classical
  -- The ball of radius `R`, as a set of functionals on the space of tuples of vectors, is
  -- absolutely convex and weak-star closed.
  let e := ContinuousLinearMap.piDomainEquivL 𝕜 𝕜 (fun _ : ι ↦ E) 𝕜
  let L : WeakDual 𝕜 (ι → E) →ₗ[𝕜] ι → StrongDual 𝕜 E :=
    e.toLinearEquiv.toLinearMap ∘ₗ WeakDual.toStrongDual.toLinearMap
  have hL (φ : WeakDual 𝕜 (ι → E)) (i : ι) (v : E) : L φ i v = φ (Pi.single i v) :=
    ContinuousLinearMap.piDomainEquivL_apply ..
  have hsum (φ : WeakDual 𝕜 (ι → E)) (x : ι → E) : ∑ i, L φ i (x i) = φ x := by
    simp only [hL]
    rw [← _root_.map_sum φ, Finset.univ_sum_single]
  have hLe (g : ι → StrongDual 𝕜 E) : L (StrongDual.toWeakDual (e.symm g)) = g :=
    e.apply_symm_apply g
  let B : Set (WeakDual 𝕜 (ι → E)) := L ⁻¹' {g | lawNorm ν q g ≤ R}
  have hBconv : AbsConvex 𝕜 B := by
    refine ⟨balanced_iff_smul_mem.2 fun {a} ha φ hφ ↦ ?_,
      (convex_setOf_lawNorm_le hq R).linear_preimage L⟩
    change lawNorm ν q (L (a • φ)) ≤ R
    rw [map_smul, lawNorm_smul]
    refine (mul_le_of_le_one_left' ?_).trans hφ
    rwa [← ofReal_norm, ENNReal.ofReal_le_one]
  have hBclosed : IsClosed B := isClosed_iff_forall_filter.2 fun φ l _ hlB hlφ ↦ by
    have hlim (i : ι) (v : E) : Tendsto (fun ψ ↦ L ψ i v) l (𝓝 (L φ i v)) := by
      simpa only [hL] using WeakDual.tendsto_iff_forall_eval_tendsto.1 hlφ (Pi.single i v)
    have hB : ∀ᶠ ψ in l, lawNorm ν q (L ψ) ≤ R := le_principal_iff.1 hlB
    exact (lawNorm_le_liminf_of_tendsto_apply ν q hlim).trans
      (liminf_le_of_frequently_le' hB.frequently)
  -- So it is its own bipolar, and the hypothesis says that `f` lies in the bipolar.
  have hf : StrongDual.toWeakDual (e.symm f) ∈
      (WeakDual.pairing 𝕜 (ι → E)).flip.polar ((WeakDual.pairing 𝕜 (ι → E)).polar B) := by
    intro x hx
    change ‖StrongDual.toWeakDual (e.symm f) x‖ ≤ 1
    rw [← hsum, hLe]
    refine h x fun g hg ↦ ?_
    rw [← hLe g, hsum]
    exact hx _ (show lawNorm ν q (L (StrongDual.toWeakDual (e.symm g))) ≤ R by rwa [hLe])
  rw [LinearMap.flip_polar_polar _ ⟨0, by simp [B]⟩] at hf
  simpa only [B, mem_preimage, mem_ofPred_eq, hLe] using
    closedAbsConvexHull_min Subset.rfl hBconv hBclosed hf

/-- **Exchanging the roles of a space and its dual in norming random sums.** Let `1 ≤ q`, and let
`K` bound the random norm at moment `p` of every tuple `x` in `E` by the supremum of
`‖∑ i, gᵢ (xᵢ)‖` over the tuples `g` in `E⋆` of random norm at most one at moment `q`. If a tuple
`f` in `E⋆` satisfies `‖∑ i, fᵢ (xᵢ)‖ ≤ C ‖x‖` for every tuple `x` in `E` with its random norm at
moment `p`, then the random norm of `f` at moment `q` is at most `K C`. The coefficient law is
arbitrary, and `E` need not be complete. -/
theorem lawNorm_strongDual_le_mul {ν : Measure 𝕜} {p q K C : ℝ≥0∞} (hq : 1 ≤ q)
    (hK : ∀ x : ι → E, lawNorm ν p x ≤
      K * ⨆ (g : ι → StrongDual 𝕜 E) (_ : lawNorm ν q g ≤ 1), ‖∑ i, g i (x i)‖ₑ)
    {f : ι → StrongDual 𝕜 E}
    (hf : ∀ x : ι → E, ‖∑ i, f i (x i)‖ₑ ≤ C * lawNorm ν p x) :
    lawNorm ν q f ≤ K * C := by
  rcases eq_or_ne (K * C) ∞ with hKC | hKC
  · exact hKC ▸ le_top
  refine lawNorm_le_of_forall_norm_sum_apply_le_one hq fun x hx ↦ ?_
  -- Scaling the tuples of random norm at most one by `c` tests `x` on the ball of radius `K * C`.
  let c : 𝕜 := ((K * C).toReal : 𝕜)
  have hc : ‖c‖ₑ = K * C := by
    rw [← ofReal_norm, RCLike.norm_ofReal, abs_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hKC]
  have hle (g : ι → StrongDual 𝕜 E) (hg : lawNorm ν q g ≤ 1) :
      K * C * ‖∑ i, g i (x i)‖ₑ ≤ 1 := by
    have h := hx (c • g) (by rw [lawNorm_smul, hc]; exact mul_le_of_le_one_right' hg)
    rw [← ENNReal.ofReal_le_one, ofReal_norm] at h
    simpa [← Finset.mul_sum, eNorm_mul, hc] using h
  rw [← ENNReal.ofReal_le_one, ofReal_norm]
  calc ‖∑ i, f i (x i)‖ₑ ≤ C * lawNorm ν p x := hf x
    _ ≤ C * (K * ⨆ (g : ι → StrongDual 𝕜 E) (_ : lawNorm ν q g ≤ 1), ‖∑ i, g i (x i)‖ₑ) := by
        gcongr
        exact hK x
    _ = ⨆ (g : ι → StrongDual 𝕜 E) (_ : lawNorm ν q g ≤ 1), K * C * ‖∑ i, g i (x i)‖ₑ := by
        simp only [← mul_assoc, mul_comm C K, ENNReal.mul_iSup]
    _ ≤ 1 := iSup₂_le hle

end MeasureTheory.Measure
