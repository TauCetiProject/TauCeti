/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.DoubleDual
public import TauCeti.Topology.Algebra.Module.Spaces.StrongDual
public import TauCeti.MeasureTheory.Function.Lp.Biorthogonal.Dual
import TauCeti.Analysis.Normed.Module.Dual.LocalReflexivity
import TauCeti.Analysis.Normed.Operator.HomogeneousBound
import TauCeti.MeasureTheory.Function.Lp.BochnerDual
import TauCeti.MeasureTheory.Function.Lp.Duality.Norming
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp
import TauCeti.MeasureTheory.Function.SimpleFunc.Lp
import TauCeti.MeasureTheory.Integral.Bochner.SimpleFunc

/-!
# The bidual norm of a finite coefficient space

Let `a i`, `i ∈ ι`, be finitely many scalar functions in `Lᵖ(μ)`, `1 ≤ p ≤ ∞`. Tuples `x : ι → X`
carry the coefficient norm `TauCeti.jointSumNorm a p μ x = ‖∑ i, a i • x i‖_{Lᵖ(μ; X)}`, and tuples
`f : ι → X⋆` of functionals carry the dual norm `TauCeti.jointDualNorm a p μ f` of the coefficient
functional `x ↦ ∑ i, f i (x i)`. A tuple `z : ι → X⋆⋆` of bidual vectors acts on tuples of
functionals by `f ↦ ∑ i, z i (f i)`. We show that the norm of this action with respect to
`TauCeti.jointDualNorm` is the coefficient norm `TauCeti.jointSumNorm a p μ z` of `z`, computed
in `Lᵖ(μ; X⋆⋆)`. Thus the coefficient norm on `X⋆⋆` is the norm dual to the dual coefficient
norm. When the coordinates have biorthogonal tests, the tuples of functionals with the norm
`TauCeti.jointDualNorm` are the dual of the finite coefficient space
(`TauCeti.BiorthogonalAt.finiteDualEquiv`), so this computes the bidual norm of that space.

Neither biorthogonality, independence nor completeness of `X` is needed, and both endpoint
exponents are included. The norm identity uses σ-finiteness of the measure, through the norming of
`Lᵖ(μ; X⋆⋆)` by simple functions.

Dualizing an identification `A` of a seminormed space `W` with tuples of functionals,
isometric for `TauCeti.jointDualNorm`, gives coordinates `A.dualPi` of the dual of `W` by
tuples of bidual vectors, and these are isometric for the coefficient norm computed in
`Lᵖ(μ; X⋆⋆)` on a σ-finite measure space (`TauCeti.enorm_dualPi_symm`). For biorthogonal
coordinates this applies to `W` the dual of the finite coefficient space and
`A = TauCeti.BiorthogonalAt.finiteDualEquiv` with
`TauCeti.BiorthogonalAt.enorm_finiteDualEquiv_symm`: the bidual of the finite coefficient space is
the finite coefficient space over `X⋆⋆`, and its canonical embedding is the coefficientwise
canonical embedding of `X`
(`TauCeti.BiorthogonalAt.finiteDualEquiv_dualPi_inclusionInDoubleDual`).

For biorthogonal systems, a coefficient bound on `Y` gives the transposed bound on `Y⋆`
using only the canonical image of `Y` for testing. Here the measure need only be semifinite
at the exponent `∞`. The simple-function argument adapts
`TauCeti.BiorthogonalAt.jointSumNorm_le_enorm_truncation_mul` and the canonical norming
subspace argument of
`MeasureTheory.AEStronglyMeasurable.eLpNorm_le_of_forall_enorm_integral_apply_simpleFunc_le`.

## Main results

* `TauCeti.enorm_sum_bidual_apply_le_jointDualNorm_mul_jointSumNorm`: Hölder's inequality for
  this pairing.
* `TauCeti.jointSumNorm_eq_iSup_jointDualNorm_le_one`: the coefficient norm of a bidual tuple is
  the supremum of its pairings with the tuples of functionals of dual norm at most one.
* `TauCeti.BiorthogonalAt.jointDualNorm_inclusionInDoubleDual_le_jointSumNorm`: if the coordinates
  have biorthogonal tests `b i`, then the dual norm of the canonical image of a tuple `x` of vectors
  for the coordinates `conj (b i)` at the conjugate exponent is at most the coefficient norm of `x`.
* `TauCeti.enorm_dualPi_symm`, `TauCeti.jointSumNorm_dualPi`: dual coordinates that are
  isometric for the joint dual norm induce bidual coordinates that are isometric for the
  coefficient norm.

## Implementation notes

For the upper bound on the pairing, the principle of local reflexivity
(`TauCeti.exists_forall_mem_apply_eq_and_norm_sum_smul_le`) replaces the `z i` by vectors of `X`
with the same pairings with the `f i`, distorting the norms of linear combinations by at most
`1 + ε`. The resulting tuple
in `X` has coefficient norm at most `(1 + ε)` times that of `z`, and its pairing with `f` is
bounded by the dual norm. For the lower bound, simple `X⋆`-valued functions norm `Lᵖ(μ; X⋆⋆)`
(`MeasureTheory.AEStronglyMeasurable.eLpNorm_le_of_forall_enorm_integral_apply_simpleFunc_le`).
The moments `∫ a i • g dμ` of such a test function `g` form a tuple of functionals whose dual
norm is at most `‖g‖_{p'}`, by Hölder's inequality, and whose pairing with `z` is the integral
pairing of `g` with the coefficient sum of `z` (`TauCeti.sum_apply_integral_smul`).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Proposition 6.3.4 and its proof, pp. 29–33, and §7.4, pp. 109–113.
-/

public section

open Filter MeasureTheory
open scoped ENNReal ComplexConjugate Topology

namespace TauCeti

variable {Ω ι 𝕜 X : Type*} [MeasurableSpace Ω] [RCLike 𝕜] [NormedAddCommGroup X]
  [NormedSpace 𝕜 X] {μ : Measure Ω} {p : ℝ≥0∞} [Fintype ι] {a : ι → Ω → 𝕜}

/-- **Hölder's inequality for bidual coefficients.** A tuple of functionals of finite dual norm
pairs with a tuple of bidual vectors to at most the product of the dual norm and the coefficient
norm of the bidual tuple. -/
theorem enorm_sum_bidual_apply_le_jointDualNorm_mul_jointSumNorm (ha : ∀ i, MemLp (a i) p μ)
    {f : ι → StrongDual 𝕜 X} (hf : jointDualNorm a p μ f ≠ ∞)
    (z : ι → StrongDual 𝕜 (StrongDual 𝕜 X)) :
    ‖∑ i, z i (f i)‖ₑ ≤ jointDualNorm a p μ f * jointSumNorm a p μ z := by
  set D := jointDualNorm a p μ f
  set J := jointSumNorm a p μ z with hJ_def
  have hJ : J ≠ ∞ := by
    rw [hJ_def, jointSumNorm_def]
    exact (memLp_sum_smul_const ha z).eLpNorm_ne_top
  -- Local reflexivity moves the bidual coefficients into `X` with distortion `1 + ε`, keeping
  -- their pairings with the functionals `f i`.
  have key (ε : ℝ) (hε : 0 < ε) : ‖∑ i, z i (f i)‖ₑ ≤ ENNReal.ofReal (1 + ε) * (D * J) := by
    have := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range f)
    obtain ⟨x, hxG, hx⟩ :=
      exists_forall_mem_apply_eq_and_norm_sum_smul_le z (Submodule.span 𝕜 (Set.range f)) hε
    have hfx : ∑ i, f i (x i) = ∑ i, z i (f i) :=
      Finset.sum_congr rfl fun i _ ↦ hxG i (f i) (Submodule.subset_span ⟨i, rfl⟩)
    have hxJ : jointSumNorm a p μ x ≤ ENNReal.ofReal (1 + ε) * J := by
      rw [hJ_def, jointSumNorm_def, jointSumNorm_def]
      exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul
        (memLp_sum_smul_const ha _).aestronglyMeasurable (ae_of_all _ fun ω ↦ (hx _).2) p
    rw [← hfx]
    calc ‖∑ i, f i (x i)‖ₑ ≤ D * jointSumNorm a p μ x :=
          enorm_sum_apply_le_jointDualNorm_mul_jointSumNorm hf
            (ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hJ) hxJ)
      _ ≤ D * (ENNReal.ofReal (1 + ε) * J) := by gcongr
      _ = ENNReal.ofReal (1 + ε) * (D * J) := by ring
  -- Let the distortion tend to zero.
  rcases eq_or_ne (D * J) ∞ with h | h
  · exact h ▸ le_top
  have hc : Continuous fun ε : ℝ ↦ ENNReal.ofReal (1 + ε) :=
    ENNReal.continuous_ofReal.comp (continuous_const_add 1)
  have hlim : Tendsto (fun ε : ℝ ↦ ENNReal.ofReal (1 + ε) * (D * J)) (𝓝[>] 0) (𝓝 (D * J)) := by
    simpa using ENNReal.Tendsto.mul_const ((hc.tendsto 0).mono_left nhdsWithin_le_nhds) (Or.inr h)
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall key)

/-- Hölder's inequality for the tests of a biorthogonal system and vectors `x i`: the supremum of
`|∑ i, y i (x i)|` over the functionals with `‖∑ i, conj (b i) • y i‖_{p'} ≤ 1` is at most the
coefficient norm of `x`. The supremum is written as the joint dual norm of the canonical image of
`x` in the bidual. -/
theorem BiorthogonalAt.jointDualNorm_inclusionInDoubleDual_le_jointSumNorm [Fact (1 ≤ p)]
    {b : ι → Ω → 𝕜} (h : BiorthogonalAt a b p μ) (x : ι → X) :
    jointDualNorm (fun i ω ↦ conj (b i ω)) p.conjExponent μ
        (fun i ↦ NormedSpace.inclusionInDoubleDual 𝕜 X (x i)) ≤ jointSumNorm a p μ x := by
  refine (h.jointDualNorm_conj_le_jointSumNorm _).trans_eq ?_
  -- The canonical embedding is an isometry and commutes with coefficient sums.
  simp only [jointSumNorm_def, ← map_smul, ← map_sum]
  exact LinearIsometry.eLpNorm_comp (NormedSpace.inclusionInDoubleDualLi 𝕜 (E := X)) _ p μ

/-- **The coefficient norm of a bidual tuple is a bidual norm.** For scalar coordinates
`a i ∈ Lᵖ(μ)`, `1 ≤ p ≤ ∞`, on a σ-finite measure space, the coefficient norm
`‖∑ i, a i • z i‖_{Lᵖ(μ; X⋆⋆)}` of a tuple `z` of bidual vectors is the supremum of
`‖∑ i, z i (f i)‖` over the tuples `f` of functionals with `TauCeti.jointDualNorm a p μ f ≤ 1`. -/
theorem jointSumNorm_eq_iSup_jointDualNorm_le_one [Fact (1 ≤ p)] [SigmaFinite μ]
    (ha : ∀ i, MemLp (a i) p μ) (z : ι → StrongDual 𝕜 (StrongDual 𝕜 X)) :
    jointSumNorm a p μ z =
      ⨆ (f : ι → StrongDual 𝕜 X) (_ : jointDualNorm a p μ f ≤ 1), ‖∑ i, z i (f i)‖ₑ := by
  refine le_antisymm ?_ (iSup₂_le fun f hf ↦ ?_)
  · -- Simple `X⋆`-valued functions norm the coefficient sum; their moments are admissible tuples.
    set S := ⨆ (f : ι → StrongDual 𝕜 X) (_ : jointDualNorm a p μ f ≤ 1), ‖∑ i, z i (f i)‖ₑ
    rw [jointSumNorm_def]
    refine (memLp_sum_smul_const ha z).aestronglyMeasurable
      |>.eLpNorm_le_of_forall_enorm_integral_apply_simpleFunc_le (p := p.conjExponent)
        fun g hg ↦ ?_
    have hgm : MemLp g p.conjExponent μ := by
      rcases eq_or_ne p.conjExponent ∞ with h | h
      · exact h ▸ g.memLp_top μ
      · exact (SimpleFunc.memLp_iff_integrable h).2 hg
    set c := eLpNorm g p.conjExponent μ
    have hc : c ≠ ∞ := hgm.eLpNorm_ne_top
    rcases eq_or_ne c 0 with h0 | h0
    · -- A test function of norm zero pairs to zero, by Hölder's inequality.
      refine (enorm_integral_clm_apply_le (p := p) (q := p.conjExponent)).trans ?_
      exact (mul_eq_zero_of_right _ h0).le.trans zero_le
    -- Normalize the test function to have norm one in `L^{p'}(μ; X⋆)`.
    refine ENNReal.le_mul_of_forall_enorm_mul_le 𝕜 h0 hc fun r hr ↦ ?_
    have hrg : MemLp (r • (g : Ω → StrongDual 𝕜 X)) p.conjExponent μ := hgm.const_smul r
    have hf : jointDualNorm a p μ (fun i ↦ ∫ ω, a i ω • (r • (g : Ω → StrongDual 𝕜 X)) ω ∂μ) ≤ 1 :=
      (jointDualNorm_le_eLpNorm ha hrg fun i ↦ rfl).trans_eq
        ((eLpNorm_const_smul r _ _ _).trans hr)
    have h := le_iSup₂ (f := fun (f : ι → StrongDual 𝕜 X) (_ : jointDualNorm a p μ f ≤ 1) ↦
      ‖∑ i, z i (f i)‖ₑ) _ hf
    rw [sum_apply_integral_smul ha hrg z] at h
    simpa only [Pi.smul_apply, map_smul, smul_eq_mul, integral_const_mul, eNorm_mul] using h
  · calc ‖∑ i, z i (f i)‖ₑ ≤ jointDualNorm a p μ f * jointSumNorm a p μ z :=
          enorm_sum_bidual_apply_le_jointDualNorm_mul_jointSumNorm ha
            (ne_top_of_le_ne_top ENNReal.one_ne_top hf) z
      _ ≤ jointSumNorm a p μ z := mul_le_of_le_one_left' hf

section Norming

open NormedSpace

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- For a contractive pairing, the joint dual norm of the image of a tuple under `J`
is at most that of its canonical image in the bidual. -/
theorem _root_.ContinuousLinearMap.jointDualNorm_comp_le_of_opNorm_le_one
    (J : Y →L[𝕜] StrongDual 𝕜 X)
    (hJ : ‖J‖ ≤ 1) (y : ι → Y) :
    jointDualNorm a p μ (J ∘ y) ≤
      jointDualNorm a p μ (fun i ↦ inclusionInDoubleDual 𝕜 Y (y i)) := by
  refine jointDualNorm_le_iff.2 fun x hx ↦ ?_
  have hle : jointSumNorm a p μ (J.flip ∘ x) ≤ 1 := by
    refine le_trans ?_ hx
    simp only [jointSumNorm_def, Function.comp_apply, ← map_smul, ← map_sum]
    refine J.flip.eLpNorm_comp_le.trans (mul_le_of_le_one_left' ?_)
    rw [ContinuousLinearMap.opENorm_flip, ← ofReal_norm]
    exact ENNReal.ofReal_le_one.2 hJ
  simpa only [Function.comp_apply, dual_def, ContinuousLinearMap.flip_apply] using
    enorm_sum_apply_le_jointDualNorm (f := fun i ↦ inclusionInDoubleDual 𝕜 Y (y i)) hle

variable [Fact (1 ≤ p)] {b : ι → Ω → 𝕜}

/-- To bound a coefficient sum it suffices to bound its pairings with tuples in a
norming subspace by the joint dual norm times the proposed bound. At `p = ∞` the
measure is assumed semifinite. -/
theorem jointSumNorm_le_of_forall_enorm_sum_apply_le (ha : ∀ i, MemLp (a i) p μ)
    (hμ : p ≠ ∞ ∨ ∀ s, MeasurableSet s → μ s ≠ 0 → ∃ u ⊆ s, MeasurableSet u ∧ μ u ≠ 0 ∧ μ u < ∞)
    {V : Submodule 𝕜 (StrongDual 𝕜 X)}
    (hV : ∀ x : X, ∀ r < ‖x‖, ∃ y ∈ V, ‖y‖ ≤ 1 ∧ r < ‖y x‖) {x : ι → X} {C : ℝ≥0∞}
    (hC : ∀ y : ι → StrongDual 𝕜 X, (∀ i, y i ∈ V) → ‖∑ i, y i (x i)‖ₑ ≤
      C * jointDualNorm a p μ y) :
    jointSumNorm a p μ x ≤ C := by
  have hx := memLp_sum_smul_const ha x
  rw [jointSumNorm_def]
  have key (g : SimpleFunc Ω (StrongDual 𝕜 X)) (hgV : ∀ ω, g ω ∈ V) (hg : Integrable g μ) :
      ‖∫ ω, g ω (∑ i, a i ω • x i) ∂μ‖ₑ ≤ C * eLpNorm g p.conjExponent μ := by
    have hg' := SimpleFunc.memLp_of_integrable hg p.conjExponent
    rw [← sum_integral_smul_apply ha hg']
    exact (hC _ fun i ↦ g.integral_smul_mem (.of_forall hgV) (a i)).trans
      (mul_le_mul' le_rfl (jointDualNorm_le_eLpNorm ha hg' fun _ ↦ rfl))
  rcases eq_or_ne p ∞ with rfl | hp
  · have h1 : (∞ : ℝ≥0∞).conjExponent = 1 := ENNReal.HolderConjugate.conjExponent_eq
    simp only [h1] at key
    exact hx.aestronglyMeasurable
      |>.eLpNorm_top_le_of_forall_enorm_integral_apply_le_of_semifinite
        (hμ.resolve_left (not_not.2 rfl)) hV key
  · exact hx.eLpNorm_le_of_forall_enorm_integral_apply_le_of_ne_top hV hp key

/-- A bound for the conjugated tests on `Y` implies the transposed bound on `Y⋆` using
only the canonical copy of `Y` for testing. No completeness or reflexivity is needed.
At `p = ∞` the measure is assumed semifinite. -/
theorem BiorthogonalAt.jointSumNorm_le_mul_jointDualNorm_of_forall
    (h : BiorthogonalAt a b p μ)
    (hμ : p ≠ ∞ ∨ ∀ s, MeasurableSet s → μ s ≠ 0 → ∃ u ⊆ s, MeasurableSet u ∧ μ u ≠ 0 ∧ μ u < ∞)
    {K : ℝ≥0∞}
    (hK : ∀ y : ι → Y, jointSumNorm (fun i ω ↦ conj (b i ω)) p.conjExponent μ y ≤
      K * jointDualNorm a p μ (fun i ↦ inclusionInDoubleDual 𝕜 Y (y i)))
    (z : ι → StrongDual 𝕜 Y) :
    jointSumNorm a p μ z ≤ K * jointDualNorm (fun i ω ↦ conj (b i ω)) p.conjExponent μ z := by
  refine jointSumNorm_le_of_forall_enorm_sum_apply_le h.memLp_left hμ
    (V := LinearMap.range (inclusionInDoubleDual 𝕜 Y).toLinearMap)
    (fun φ r hr ↦ ?_) fun f hf ↦ ?_
  · obtain ⟨y, hy, hry⟩ := φ.exists_lt_apply_of_lt_opNorm hr
    exact ⟨inclusionInDoubleDual 𝕜 Y y, ⟨y, rfl⟩, (double_dual_bound 𝕜 Y y).trans hy.le,
      by simpa only [dual_def] using hry⟩
  choose y hy using fun i ↦ LinearMap.mem_range.1 (hf i)
  have he : f = fun i ↦ inclusionInDoubleDual 𝕜 Y (y i) := funext fun i ↦ (hy i).symm
  rw [he, mul_comm K, mul_assoc]
  simp only [dual_def]
  exact (enorm_sum_apply_le_jointDualNorm_mul_jointSumNorm (h.jointDualNorm_conj_ne_top z)
    (jointSumNorm_ne_top (fun i ↦ (h.memLp_right i).star) y)).trans (mul_le_mul' le_rfl (hK y))

/-- If evaluation embeds `X` isometrically into `Y⋆`, a coefficient bound on `Y` controls
the dual test restricted to the image of `J`. At `p = ∞` the measure is assumed semifinite. -/
theorem BiorthogonalAt.jointSumNorm_le_mul_jointDualNorm_of_norming
    (h : BiorthogonalAt a b p μ)
    (hμ : p ≠ ∞ ∨ ∀ s, MeasurableSet s → μ s ≠ 0 → ∃ u ⊆ s, MeasurableSet u ∧ μ u ≠ 0 ∧ μ u < ∞)
    (J : Y →L[𝕜] StrongDual 𝕜 X) (hJ : Isometry J.flip) {K : ℝ≥0∞}
    (hK : ∀ y : ι → Y, jointSumNorm (fun i ω ↦ conj (b i ω)) p.conjExponent μ y ≤
      K * jointDualNorm a p μ (fun i ↦ inclusionInDoubleDual 𝕜 Y (y i))) (x : ι → X) :
    jointSumNorm a p μ x ≤ K * jointDualNorm (fun i ω ↦ conj (b i ω)) p.conjExponent μ
      (J.flip ∘ x) := by
  have he : jointSumNorm a p μ (J.flip ∘ x) = jointSumNorm a p μ x := by
    simp only [jointSumNorm_def, Function.comp_apply, ← map_smul, ← map_sum]
    exact hJ.eLpNorm_comp_of_map_zero (map_zero _) _ _ _
  rw [← he]
  exact h.jointSumNorm_le_mul_jointDualNorm_of_forall hμ hK _

end Norming

section BidualCoordinates

variable [Fact (1 ≤ p)] [DecidableEq ι] {W : Type*} [SeminormedAddCommGroup W]
  [NormedSpace 𝕜 W]

/-- **The bidual of a space with finite coefficient duality.** Suppose `A` identifies a seminormed
space `W` with the tuples of functionals on `X`, and the norm of each element is the joint dual
norm of its coordinates. Then the induced dual coordinates `A.dualPi` are isometric for the
coefficient norm: the functional on `W` given by a tuple `w` of bidual vectors has norm
`‖∑ i, a i • w i‖_{Lᵖ(μ; X⋆⋆)}`. When `W` is the dual of a space `V`, these are bidual
coordinates of `V`. -/
theorem enorm_dualPi_symm [SigmaFinite μ] (ha : ∀ i, MemLp (a i) p μ)
    (A : W ≃L[𝕜] (ι → StrongDual 𝕜 X))
    (hA : ∀ f, ‖A.symm f‖ₑ = jointDualNorm a p μ f) (w : ι → StrongDual 𝕜 (StrongDual 𝕜 X)) :
    ‖A.dualPi.symm w‖ₑ = jointSumNorm a p μ w := by
  refine le_antisymm (ContinuousLinearMap.opENorm_le_bound _ fun L ↦ ?_) ?_
  · -- Hölder's inequality for the coordinate pairing, with the dual norm of the coordinates.
    have hL : ‖L‖ₑ = jointDualNorm a p μ (A L) := by rw [← hA, A.symm_apply_apply]
    rw [ContinuousLinearEquiv.dualPi_symm_apply, hL, mul_comm]
    exact enorm_sum_bidual_apply_le_jointDualNorm_mul_jointSumNorm ha (hL ▸ eNorm_ne_top) w
  · -- The coefficient norm is the supremum of the pairings with tuples of dual norm at most one.
    rw [jointSumNorm_eq_iSup_jointDualNorm_le_one ha]
    refine iSup₂_le fun f hf ↦ ?_
    have h := (A.dualPi.symm w).le_opENorm_of_le ((hA f).trans_le hf)
    rwa [ContinuousLinearEquiv.dualPi_symm_apply, A.apply_symm_apply, mul_one] at h

/-- Under the hypotheses of `TauCeti.enorm_dualPi_symm`, the coefficient norm of the coordinates
of a functional on `W` is its norm. -/
theorem jointSumNorm_dualPi [SigmaFinite μ] (ha : ∀ i, MemLp (a i) p μ)
    (A : W ≃L[𝕜] (ι → StrongDual 𝕜 X))
    (hA : ∀ f, ‖A.symm f‖ₑ = jointDualNorm a p μ f) (Φ : StrongDual 𝕜 W) :
    jointSumNorm a p μ (A.dualPi Φ) = ‖Φ‖ₑ := by
  rw [← enorm_dualPi_symm ha A hA, ContinuousLinearEquiv.symm_apply_apply]

/-- The bidual coordinates of the canonical image of a coefficient sum `∑ i, a i • x i` are the
canonical images of the vectors `x i`. -/
@[simp]
theorem BiorthogonalAt.finiteDualEquiv_dualPi_inclusionInDoubleDual {b : ι → Ω → 𝕜}
    (hab : BiorthogonalAt a b p μ) (x : ι → X) :
    (hab.finiteDualEquiv (X := X)).dualPi
        (NormedSpace.inclusionInDoubleDual 𝕜 _ ((synthesisLp hab.memLp_left).rangeRestrict x)) =
      fun i ↦ NormedSpace.inclusionInDoubleDual 𝕜 X (x i) := by
  ext i f
  simp [Pi.single_apply, DFunLike.ite_apply]

end BidualCoordinates

end TauCeti
