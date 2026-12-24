/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Variational.PolynomialJet.Electromagnetic.FieldVariation
public import TauCeti.Geometry.Manifold.VectorField.Derivation.Integral
public import Mathlib.Analysis.Calculus.Deriv.Basic
import TauCeti.Geometry.Manifold.Algebra.SmoothFunctions
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.MeasureTheory.Measure.AEMeasurable
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Action variation and charge conservation with a smooth external source

We use constant directions `vᵢ`, a constant inverse metric `g` and a translation-invariant
measure on a real normed space with measurable open sets. The forward identities allow
arbitrary dimension. The converses use finite dimension, finiteness on compact sets and
positivity on nonempty open sets.
In spacetime coordinates one takes the coordinate vectors and `g = diag(1,-1,-1,-1)`.

The integral of the **difference** of densities along a compactly supported variation
makes sense even when the background fields have infinite action. The exact quadratic
expansion of this difference gives an ordinary derivative at zero without any interchange
of an integral and a limit.

## Main results

* `PolynomialJet.hasDerivAt_maxwellActionChange` gives the derivative in a compactly
  supported direction as the integral pairing with the evaluated polynomial Euler expression.
* `PolynomialJet.hasDerivAt_integral_sourcedMaxwellDensity` differentiates the action itself
  when the background density is integrable.
* `PolynomialJet.hasDerivAt_maxwellActionChange_zero_iff` characterizes all stationary fields.
* `PolynomialJet.maxwellActionChange_gauge` computes the finite change along a gradient.
* `PolynomialJet.maxwellActionChange_gauge_eq_zero_iff` characterizes conservation of
  the fixed current by invariance under every compactly supported gauge parameter.

The background current is not varied. A dynamical matter current would require a coupled
variational identity.
-/

public section

open Manifold MeasureTheory
open scoped ContDiff Manifold

namespace TauCeti.PolynomialJet

noncomputable section

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] (v : ι → E)

local notation "𝒜" => C^∞⟮𝓘(ℝ, E), E; ℝ⟯
local notation "∂ᵥ" => (fun i ↦ lineDerivation ℝ (v i))

/-- Changing a potential by a compactly supported field changes the density only
on the union of the supports of the components of that field. In particular the
difference is integrable, regardless of the behavior of the background at infinity. -/
theorem hasCompactSupport_sourcedMaxwellDensity_sub (g : Matrix ι ι ℝ) (A J H : ι → 𝒜)
    (hH : ∀ i, HasCompactSupport (H i)) (t : ℝ) :
    HasCompactSupport ⇑(sourcedMaxwellDensity ∂ᵥ g (A + t • H) J -
      sourcedMaxwellDensity ∂ᵥ g A J) := by
  refine HasCompactSupport.intro (isCompact_iUnion fun i ↦ hH i) fun x hx ↦ ?_
  have h (i : ι) : x ∉ tsupport (H i) := fun hi ↦ hx (Set.mem_iUnion.mpr ⟨i, hi⟩)
  have h0 (i : ι) : H i x = 0 := image_eq_zero_of_notMem_tsupport (h i)
  have hd (i j : ι) : ∂ᵥ i (H j) x = 0 :=
    image_eq_zero_of_notMem_tsupport fun hx ↦
      h j (tsupport_lineDerivation_apply_subset (v i) (H j) hx)
  simp only [sourcedMaxwellDensity_def, maxwellPairing_def, maxwellFlux_def, Pi.add_apply,
    Pi.smul_apply, map_add, Derivation.map_smul, ContMDiffMap.coe_sub, ContMDiffMap.coe_sum,
    ContMDiffMap.coe_mul, ContMDiffMap.coe_smul, ContMDiffMap.coe_add, Pi.sub_apply,
    Pi.mul_apply, Finset.sum_apply, hd, h0, smul_zero, add_zero, sub_self]

/-- Compactly supported potentials have compactly supported densities, even for
noncompact external currents. -/
theorem hasCompactSupport_sourcedMaxwellDensity (g : Matrix ι ι ℝ) (H J : ι → 𝒜)
    (hH : ∀ i, HasCompactSupport (H i)) :
    HasCompactSupport ⇑(sourcedMaxwellDensity ∂ᵥ g H J) := by
  have hz : sourcedMaxwellDensity ∂ᵥ g 0 J = 0 := by
    simp [sourcedMaxwellDensity_def, maxwellPairing_def]
  simpa only [one_smul, zero_add, hz, sub_zero] using
    hasCompactSupport_sourcedMaxwellDensity_sub v g 0 J H hH 1

variable [MeasurableSpace E] (μ : Measure E)

/-- Action increment for perturbation `t H` of the potential, defined by integrating
the difference of the densities with a common background current. -/
def maxwellActionChange (g : Matrix ι ι ℝ) (A J H : ι → 𝒜) (t : ℝ) : ℝ :=
  ∫ x, (sourcedMaxwellDensity ∂ᵥ g (A + t • H) J - sourcedMaxwellDensity ∂ᵥ g A J) x ∂μ

theorem maxwellActionChange_def (g : Matrix ι ι ℝ) (A J H : ι → 𝒜) (t : ℝ) :
    maxwellActionChange v μ g A J H t =
      ∫ x, (sourcedMaxwellDensity ∂ᵥ g (A + t • H) J - sourcedMaxwellDensity ∂ᵥ g A J) x ∂μ :=
  (rfl)

variable [OpensMeasurableSpace E] [μ.IsAddLeftInvariant]

-- For invariant measures not finite on compact sets, the totalized integral of every
-- continuous scalar function is zero.
private theorem integral_eq_zero_of_not_finiteOnCompacts (hμ : ¬IsFiniteMeasureOnCompacts μ)
    (F : 𝒜) : (∫ x, F x ∂μ) = 0 := by
  by_contra h
  have hi := Integrable.of_integral_ne_zero h
  obtain ⟨x, hx⟩ := exists_ne_zero_of_integral_ne_zero h
  have hp := half_pos (norm_pos_iff.2 hx)
  let U := {y | ‖F x‖ / 2 < ‖F y‖}
  have ho : IsOpen U := isOpen_lt continuous_const F.contMDiff.continuous.norm
  have hxU : x ∈ U := half_lt_self (norm_pos_iff.2 hx)
  have hfin : μ U < ⊤ := hi.measure_norm_gt_lt_top hp
  refine hμ ⟨fun K hK ↦ ?_⟩
  have hne : (interior U).Nonempty := ho.interior_eq.symm ▸ (show U.Nonempty from ⟨x, hxU⟩)
  obtain ⟨s, hs⟩ := compact_covered_by_add_left_translates hK hne
  refine (measure_mono hs).trans_lt (measure_biUnion_lt_top s.finite_toSet fun y _ ↦ ?_)
  have he := map_add_left_eq_self μ y
  rw [← Measure.map_apply_of_aemeasurable (Measure.aemeasurable_of_map_eq_self he)
    ho.measurableSet, he]
  exact hfin

/-- **Action expansion.** The integral of the divergence in the linear term vanishes by
compact support of the perturbation. -/
theorem maxwellActionChange_eq {g : Matrix ι ι ℝ} (hg : g.IsSymm)
    (A J H : ι → 𝒜) (hH : ∀ i, HasCompactSupport (H i)) (t : ℝ) :
    maxwellActionChange v μ g A J H t =
      t * (∫ x, (∑ j, H j * ((∑ i, ∂ᵥ i (maxwellFlux ∂ᵥ g A i j)) - J j)) x ∂μ) +
        t ^ 2 * ∫ x, sourcedMaxwellDensity ∂ᵥ g H 0 x ∂μ := by
  by_cases hμ : IsFiniteMeasureOnCompacts μ
  case neg =>
    simp only [maxwellActionChange, integral_eq_zero_of_not_finiteOnCompacts μ hμ,
      mul_zero, add_zero]
  have hc (i : ι) : HasCompactSupport (⇑(∑ j, H j * maxwellFlux ∂ᵥ g A i j)) := by
    simp only [ContMDiffMap.coe_sum, ContMDiffMap.coe_mul]
    exact HasCompactSupport.finset_sum fun j _ ↦ (hH j).mul_right
  obtain ⟨hd, hz⟩ := integral_sum_lineDerivation_eq_zero (μ := μ) v hc
  have he : Integrable (⇑(∑ j, H j * ((∑ i, ∂ᵥ i (maxwellFlux ∂ᵥ g A i j)) - J j))) μ := by
    refine Continuous.integrable_of_hasCompactSupport ((ContMDiffMap.contMDiff _).continuous) ?_
    simp only [ContMDiffMap.coe_sum, ContMDiffMap.coe_mul]
    exact HasCompactSupport.finset_sum fun j _ ↦ (hH j).mul_right
  have hq : Integrable ⇑(sourcedMaxwellDensity ∂ᵥ g H 0) μ :=
    (sourcedMaxwellDensity ∂ᵥ g H 0).contMDiff.continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_sourcedMaxwellDensity v g H 0 hH)
  simp only [maxwellActionChange, sourcedMaxwellDensity_add_smul_sub _ hg, ContMDiffMap.coe_add,
    ContMDiffMap.coe_smul, ContMDiffMap.coe_sub, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
    smul_eq_mul]
  rw [integral_add ((he.sub' hd).const_mul t) (hq.const_mul _), integral_const_mul,
    integral_const_mul, integral_sub he hd, hz, sub_zero]

/-- **First variation of the action.** The coefficient paired with `H` is obtained by
evaluating the potential Euler expressions of the polynomial Lagrangian. The coordinate
slot in `fieldEval` is immaterial since the density contains no bare base coordinates. -/
theorem hasDerivAt_maxwellActionChange {g : Matrix ι ι ℝ} (hg : g.IsSymm)
    (A J H : ι → 𝒜) (hH : ∀ i, HasCompactSupport (H i)) :
    HasDerivAt (maxwellActionChange v μ g A J H)
      (∫ x, (∑ j, H j * fieldEval ∂ᵥ (fun i k ↦ commute_lineDerivation (v i) (v k))
        0 (Sum.elim A J) (euler (Sum.inl j) (sourcedMaxwellLagrangian g))) x ∂μ) 0 := by
  have h (a b : ℝ) : HasDerivAt (fun t : ℝ ↦ t * a + t ^ 2 * b) a 0 := by
    simpa [Pi.add_def] using (((hasDerivAt_id' (0 : ℝ)).mul_const a).add
      (((hasDerivAt_id' (0 : ℝ)).pow 2).mul_const b))
  rw [funext (maxwellActionChange_eq v μ hg A J H hH)]
  simp only [fieldEval_euler_inl_sourcedMaxwellLagrangian_eq _ _ _ _ _ hg]
  exact h _ _

/-- When the background density is integrable one can differentiate the action
itself. Compact support of the perturbation gives integrability at every amplitude. -/
theorem hasDerivAt_integral_sourcedMaxwellDensity {g : Matrix ι ι ℝ} (hg : g.IsSymm)
    (A J H : ι → 𝒜) (hA : Integrable ⇑(sourcedMaxwellDensity ∂ᵥ g A J) μ)
    (hH : ∀ i, HasCompactSupport (H i)) :
    HasDerivAt (fun t : ℝ ↦ ∫ x, sourcedMaxwellDensity ∂ᵥ g (A + t • H) J x ∂μ)
      (∫ x, (∑ j, H j * ((∑ i, ∂ᵥ i (maxwellFlux ∂ᵥ g A i j)) - J j)) x ∂μ) 0 := by
  have he (t : ℝ) : (∫ x, sourcedMaxwellDensity ∂ᵥ g (A + t • H) J x ∂μ) =
      maxwellActionChange v μ g A J H t + ∫ x, sourcedMaxwellDensity ∂ᵥ g A J x ∂μ := by
    by_cases hμ : IsFiniteMeasureOnCompacts μ
    case neg =>
      simp only [maxwellActionChange, integral_eq_zero_of_not_finiteOnCompacts μ hμ, add_zero]
    have hi := Continuous.integrable_of_hasCompactSupport (μ := μ)
      (ContMDiffMap.contMDiff _).continuous
      (hasCompactSupport_sourcedMaxwellDensity_sub v g A J H hH t)
    rw [maxwellActionChange_def, ← integral_add hi hA]
    simp only [ContMDiffMap.coe_sub, Pi.sub_apply, sub_add_cancel]
  rw [funext he]
  have hd := hasDerivAt_maxwellActionChange v μ hg A J H hH
  simp only [fieldEval_euler_inl_sourcedMaxwellLagrangian_eq _ _ _ _ _ hg] at hd
  exact hd.add_const _

omit [μ.IsAddLeftInvariant] in
private theorem eq_zero_of_test [FiniteDimensional ℝ E] [IsFiniteMeasureOnCompacts μ]
    [μ.IsOpenPosMeasure] (F : 𝒜)
    (h : ∀ χ : 𝒜, HasCompactSupport χ → (∫ x, χ x * F x ∂μ) = 0) :
    F = 0 := by
  have hz := isOpen_univ.eqOn_zero_of_integral_contDiff_smul_eq_zero (μ := μ)
    F.contMDiff.continuous.continuousOn (fun χ hχ hc _ ↦ h ⟨χ, hχ.contMDiff⟩ hc)
  exact ContMDiffMap.ext fun x ↦ hz (Set.mem_univ x)

/-- Stationarity under arbitrary compactly supported variations of the potential is
equivalent to all components of the sourced Maxwell equations, pointwise. -/
theorem hasDerivAt_maxwellActionChange_zero_iff [FiniteDimensional ℝ E]
    [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure] {g : Matrix ι ι ℝ} (hg : g.IsSymm)
    (A J : ι → 𝒜) :
    (∀ H : ι → 𝒜, (∀ i, HasCompactSupport (H i)) →
      HasDerivAt (maxwellActionChange v μ g A J H) 0 0) ↔
      ∀ j, (∑ i, ∂ᵥ i (maxwellFlux ∂ᵥ g A i j)) = J j := by
  have hd := hasDerivAt_maxwellActionChange v μ hg A J
  simp only [fieldEval_euler_inl_sourcedMaxwellLagrangian_eq _ _ _ _ _ hg] at hd
  constructor
  · intro h j
    classical
    apply sub_eq_zero.mp
    refine eq_zero_of_test μ _ fun χ hc ↦ ?_
    have hs (i : ι) : HasCompactSupport ⇑((Pi.single j χ : ι → 𝒜) i) := by
      by_cases e : i = j
      · subst i
        simpa using hc
      simp [Pi.single_eq_of_ne e, HasCompactSupport.zero]
    have hz := (hd _ hs).unique (h _ hs)
    simpa [Pi.single_apply, ite_mul] using hz
  · intro h H hc
    simpa [h] using hd H hc

private theorem integral_smul_sub_divergence (F : 𝒜)
    {B : ι → 𝒜} (hB : ∀ i, HasCompactSupport (B i)) (t : ℝ) :
    (∫ x, (t • (F - ∑ i, ∂ᵥ i (B i))) x ∂μ) = t * ∫ x, F x ∂μ := by
  by_cases hμ : IsFiniteMeasureOnCompacts μ
  case neg => simp only [integral_eq_zero_of_not_finiteOnCompacts μ hμ, mul_zero]
  obtain ⟨hd, hz⟩ := integral_sum_lineDerivation_eq_zero (μ := μ) v hB
  simp only [ContMDiffMap.coe_smul, ContMDiffMap.coe_sub, Pi.smul_apply, Pi.sub_apply,
    smul_eq_mul]
  rw [integral_const_mul]
  by_cases hi : Integrable F μ
  · rw [integral_sub hi hd, hz, sub_zero]
  · have hn : ¬Integrable (fun x ↦ F x - (∑ i, ∂ᵥ i (B i)) x) μ :=
      fun h ↦ hi (by simpa only [Pi.add_def, sub_add_cancel] using h.add hd)
    rw [integral_undef hi, integral_undef hn]

/-- The finite action change along a gradient is exactly linear in its amplitude.
The compact support of the gauge parameter removes the boundary term. -/
theorem maxwellActionChange_gauge (g : Matrix ι ι ℝ) (A J : ι → 𝒜)
    (χ : 𝒜) (hχ : HasCompactSupport χ) (t : ℝ) :
    maxwellActionChange v μ g A J (fun i ↦ ∂ᵥ i χ) t =
      t * ∫ x, χ x * (∑ i, ∂ᵥ i (J i)) x ∂μ := by
  have hc (i : ι) : HasCompactSupport ⇑(χ * J i) := by
    rw [ContMDiffMap.coe_mul]
    exact hχ.mul_right
  rw [maxwellActionChange_def, sourcedMaxwellDensity_gauge_sub ∂ᵥ
    (fun i k ↦ commute_lineDerivation (v i) (v k)) g A J χ t]
  exact integral_smul_sub_divergence v μ (χ * ∑ i, ∂ᵥ i (J i)) hc t

/-- The first variation in a gauge direction pairs the parameter with the divergence
of the fixed external current. -/
theorem hasDerivAt_maxwellActionChange_gauge (g : Matrix ι ι ℝ) (A J : ι → 𝒜)
    (χ : 𝒜) (hχ : HasCompactSupport χ) :
    HasDerivAt (maxwellActionChange v μ g A J (fun i ↦ ∂ᵥ i χ))
      (∫ x, χ x * (∑ i, ∂ᵥ i (J i)) x ∂μ) 0 := by
  rw [funext (maxwellActionChange_gauge v μ g A J χ hχ)]
  simpa using (hasDerivAt_id' (0 : ℝ)).mul_const (∫ x, χ x * (∑ i, ∂ᵥ i (J i)) x ∂μ)

variable [FiniteDimensional ℝ E] [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]

/-- **Gauge invariance and charge conservation.** The action is invariant under every
compactly supported gauge transformation precisely when the smooth current is conserved.
The fundamental lemma gives the converse for a single fixed background potential. -/
theorem maxwellActionChange_gauge_eq_zero_iff (g : Matrix ι ι ℝ) (A J : ι → 𝒜) :
    (∀ χ : 𝒜, HasCompactSupport χ → ∀ t : ℝ,
      maxwellActionChange v μ g A J (fun i ↦ ∂ᵥ i χ) t = 0) ↔
      (∑ i, ∂ᵥ i (J i)) = 0 := by
  constructor
  · intro h
    refine eq_zero_of_test μ _ fun χ hχ ↦ ?_
    simpa only [maxwellActionChange_gauge v μ g A J χ hχ, one_mul] using h χ hχ 1
  · intro h χ hχ t
    rw [maxwellActionChange_gauge v μ g A J χ hχ, h]
    simp

/-- Infinitesimal gauge invariance yields the same conservation criterion. -/
theorem hasDerivAt_maxwellActionChange_gauge_zero_iff (g : Matrix ι ι ℝ) (A J : ι → 𝒜) :
    (∀ χ : 𝒜, HasCompactSupport χ →
      HasDerivAt (maxwellActionChange v μ g A J (fun i ↦ ∂ᵥ i χ)) 0 0) ↔
      (∑ i, ∂ᵥ i (J i)) = 0 := by
  constructor
  · intro h
    refine eq_zero_of_test μ _ fun χ hc ↦ ?_
    exact (hasDerivAt_maxwellActionChange_gauge v μ g A J χ hc).unique (h χ hc)
  · intro h χ hc
    simpa [h] using hasDerivAt_maxwellActionChange_gauge v μ g A J χ hc

end

end TauCeti.PolynomialJet
