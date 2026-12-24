/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.ConservationLaws.ConservativeScheme
public import TauCeti.NumericalAnalysis.ConservationLaws.Grid.Basic
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import TauCeti.Algebra.Order.Pi

/-!
# Contractive and total variation diminishing schemes

An operator `S` on real grid functions is an `ℓ¹` contraction on the data with values in a set
`I` (`TauCeti.IsL1ContractiveOn`) if `∑ ‖S v - S w‖ₑ ≤ ∑ ‖v - w‖ₑ` in `ℝ≥0∞`, total variation
diminishing on `I` (`TauCeti.IsTVDOn`) if `gridTV (S v) ≤ gridTV v`, and monotonicity preserving
on `I` (`TauCeti.IsMonotonicityPreservingOn`) if it maps monotone (antitone) data of finite
variation to monotone (antitone) grid functions. Monotonicity on `I` is written, as in
`TauCeti.NumericalAnalysis.ConservationLaws.MonotoneScheme`, as `MonotoneOn` the set
`Set.univ.pi fun _ ↦ I` of grid functions.

## Main results

* `TauCeti.IsTVDOn.iterate`: the iterates of a total variation diminishing operator that preserves
  the admissible data are total variation diminishing.
* `TauCeti.conservativeUpdate_mem_Icc_of_monotoneOn`: a conservative update monotone on the data
  with values in `[m, M]` maps such data to such data.
* `TauCeti.isL1ContractiveOn_of_monotoneOn` (Crandall–Tartar): a conservative update with
  locally Lipschitz flux that is monotone on the data with values in `[m, M]` is an `ℓ¹`
  contraction there.
* `TauCeti.isTVDOn_of_isL1ContractiveOn`: an `ℓ¹` contraction that commutes with translation is
  total variation diminishing.
* `TauCeti.isMonotonicityPreservingOn_of_isTVDOn`: a total variation diminishing conservative
  update with continuous flux preserves monotonicity.

The monotonicity of the Lax–Friedrichs scheme under the CFL condition is
`TauCeti.monotoneOn_conservativeUpdate_laxFriedrichsFlux`.

## References

* H. Holden and N. H. Risebro, *Front Tracking for Hyperbolic Conservation Laws*, 2nd ed.,
  Springer, 2015: Lemma 2.13, p. 82 (Crandall–Tartar), Theorem 3.6, pp. 107–108.
* M. G. Crandall and L. Tartar, *Some relations between nonexpansive and order preserving
  mappings*, Proceedings of the American Mathematical Society 78 (1980), 385–390.
-/

public section

open Filter Set
open scoped ENNReal NNReal Topology

namespace TauCeti

section Properties

/-- A grid operator is an `ℓ¹` contraction on the data with values in `I`. -/
def IsL1ContractiveOn (S : (ℤ → ℝ) → ℤ → ℝ) (I : Set ℝ) : Prop :=
  ∀ v w : ℤ → ℝ, (∀ j, v j ∈ I) → (∀ j, w j ∈ I) →
    ∑' j, ‖S v j - S w j‖ₑ ≤ ∑' j, ‖v j - w j‖ₑ

/-- The defining condition of `IsL1ContractiveOn`. -/
theorem isL1ContractiveOn_iff {S : (ℤ → ℝ) → ℤ → ℝ} {I : Set ℝ} :
    IsL1ContractiveOn S I ↔ ∀ v w : ℤ → ℝ, (∀ j, v j ∈ I) → (∀ j, w j ∈ I) →
      ∑' j, ‖S v j - S w j‖ₑ ≤ ∑' j, ‖v j - w j‖ₑ :=
  Iff.rfl

/-- A grid operator is total variation diminishing on the data with values in `I`. -/
def IsTVDOn (S : (ℤ → ℝ) → ℤ → ℝ) (I : Set ℝ) : Prop :=
  ∀ v : ℤ → ℝ, (∀ j, v j ∈ I) → gridTV (S v) ≤ gridTV v

/-- The defining condition of `IsTVDOn`. -/
theorem isTVDOn_iff {S : (ℤ → ℝ) → ℤ → ℝ} {I : Set ℝ} :
    IsTVDOn S I ↔ ∀ v : ℤ → ℝ, (∀ j, v j ∈ I) → gridTV (S v) ≤ gridTV v :=
  Iff.rfl

/-- If `S` is total variation diminishing on the data with values in `I` and maps such data to such
data, then so are its iterates. -/
theorem IsTVDOn.iterate {S : (ℤ → ℝ) → ℤ → ℝ} {I : Set ℝ} (hS : IsTVDOn S I)
    (hI : MapsTo S (univ.pi fun _ ↦ I) (univ.pi fun _ ↦ I)) (n : ℕ) : IsTVDOn S^[n] I := by
  refine isTVDOn_iff.2 fun v hv ↦ ?_
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (isTVDOn_iff.1 hS _ fun j ↦ hI.iterate n (fun j _ ↦ hv j) j (mem_univ j)).trans ih

/-- A grid operator preserves the monotonicity of data of finite variation with values
in `I`. -/
def IsMonotonicityPreservingOn (S : (ℤ → ℝ) → ℤ → ℝ) (I : Set ℝ) : Prop :=
  ∀ v : ℤ → ℝ, (∀ j, v j ∈ I) → gridTV v ≠ ⊤ →
    (Monotone v → Monotone (S v)) ∧ (Antitone v → Antitone (S v))

/-- The defining condition of `IsMonotonicityPreservingOn`. -/
theorem isMonotonicityPreservingOn_iff {S : (ℤ → ℝ) → ℤ → ℝ} {I : Set ℝ} :
    IsMonotonicityPreservingOn S I ↔ ∀ v : ℤ → ℝ, (∀ j, v j ∈ I) → gridTV v ≠ ⊤ →
      (Monotone v → Monotone (S v)) ∧ (Antitone v → Antitone (S v)) :=
  Iff.rfl

end Properties

section CrandallTartar

variable {p q : ℕ}

/-- A conservative update monotone on the data with values in `[m, M]` maps such data to such
data, since constants are fixed points. -/
theorem conservativeUpdate_mem_Icc_of_monotoneOn {R : Type*} [NonUnitalNonAssocRing R] [Preorder R]
    {F : (Fin (p + q + 1) → R) → R} {μ m M : R}
    (hmono : MonotoneOn (conservativeUpdate p q F μ) (univ.pi fun _ ↦ Icc m M))
    {v : ℤ → R} (hv : ∀ j, v j ∈ Icc m M) (j : ℤ) : conservativeUpdate p q F μ v j ∈ Icc m M := by
  have hm : m ≤ M := (hv 0).1.trans (hv 0).2
  have hpi : v ∈ univ.pi fun _ ↦ Icc m M := fun j _ ↦ hv j
  constructor
  · simpa using hmono (fun _ _ ↦ ⟨le_rfl, hm⟩) hpi (fun i ↦ (hv i).1) j
  · simpa using hmono hpi (fun _ _ ↦ ⟨hm, le_rfl⟩) (fun i ↦ (hv i).2) j

variable {F : (Fin (p + q + 1) → ℝ) → ℝ} {μ : ℝ}

/-- **Crandall–Tartar.** A conservative update monotone on data with values in `[m, M]` is an
`ℓ¹` contraction there if the flux is locally Lipschitz on the corresponding stencil box. -/
theorem isL1ContractiveOn_of_monotoneOn {m M : ℝ}
    (hF : LocallyLipschitzOn (univ.pi fun _ ↦ Icc m M) F)
    (hmono : MonotoneOn (conservativeUpdate p q F μ) (univ.pi fun _ ↦ Icc m M)) :
    IsL1ContractiveOn (conservativeUpdate p q F μ) (Icc m M) := by
  intro v w hv hw
  set S := conservativeUpdate p q F μ
  by_cases htop : ∑' j, ‖v j - w j‖ₑ = ⊤
  · exact htop ▸ le_top
  have hs : Summable fun j ↦ |v j - w j| := by
    simpa only [Real.norm_eq_abs] using tsum_eNorm_ne_top_iff_summable_norm.1 htop
  obtain ⟨K, hK⟩ := hF.exists_lipschitzOnWith_of_compact
    (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hsup (j : ℤ) : (v ⊔ w) j ∈ Icc m M := ⟨le_sup_of_le_left (hv j).1, sup_le (hv j).2 (hw j).2⟩
  have hinf (j : ℤ) : (v ⊓ w) j ∈ Icc m M := ⟨le_inf (hv j).1 (hw j).1, inf_le_left.trans (hv j).2⟩
  have hdiff (j : ℤ) : (v ⊔ w) j - (v ⊓ w) j = |v j - w j| := by
    simp only [Pi.sup_apply, Pi.inf_apply, max_sub_min_eq_abs']
  have hsum := hasSum_conservativeUpdate_sub (μ := μ) hK hsup hinf
    (hs.abs.congr fun j ↦ by rw [Real.norm_eq_abs, hdiff])
  simp only [hdiff] at hsum
  have hle := hmono.abs_apply_sub_le hv hw
  calc ∑' j, ‖S v j - S w j‖ₑ ≤ ∑' j, ENNReal.ofReal (S (v ⊔ w) j - S (v ⊓ w) j) :=
        tsum_le_tsum fun j ↦ by
          rw [Real.eNorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal (hle j)
    _ = ∑' j, ‖v j - w j‖ₑ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ (abs_nonneg _).trans (hle j)) hsum.summable,
        hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun j ↦ abs_nonneg _) hs]
      simp only [Real.eNorm_eq_ofReal_abs]

end CrandallTartar

/-- An `ℓ¹` contraction that commutes with translation is total variation diminishing. -/
theorem isTVDOn_of_isL1ContractiveOn {S : (ℤ → ℝ) → ℤ → ℝ} {I : Set ℝ}
    (hS : ∀ v j, S (fun i ↦ v (i + 1)) j = S v (j + 1)) (hL : IsL1ContractiveOn S I) :
    IsTVDOn S I := by
  intro v hv
  simpa only [gridTV_def, hS] using hL (fun i ↦ v (i + 1)) v (fun j ↦ hv _) hv

section MonotonicityPreserving

variable {p q : ℕ} {F : (Fin (p + q + 1) → ℝ) → ℝ} {μ : ℝ}

/-- A total variation diminishing conservative update with continuous flux preserves
monotonicity. -/
theorem isMonotonicityPreservingOn_of_isTVDOn (hF : Continuous F) {I : Set ℝ}
    (hT : IsTVDOn (conservativeUpdate p q F μ) I) :
    IsMonotonicityPreservingOn (conservativeUpdate p q F μ) I := by
  intro v hv htop
  obtain ⟨A, B, hA, hB⟩ := exists_tendsto_of_gridTV_ne_top htop
  have hS := hT v hv
  have hA' := tendsto_conservativeUpdate (μ := μ)
    (fun c ↦ tendsto_atBot_add_const_right _ c tendsto_id) hF.continuousAt hA
  have hB' := tendsto_conservativeUpdate (μ := μ)
    (fun c ↦ tendsto_atTop_add_const_right _ c tendsto_id) hF.continuousAt hB
  refine ⟨fun hmono ↦ monotone_of_gridTV_le hA' hB' ?_, fun hanti ↦ ?_⟩
  · exact hS.trans (gridTV_eq_of_monotone hmono hA hB).le
  · -- apply the monotone case to `-v` and `-S v`, which have the variations of `v` and `S v`
    have h := gridTV_eq_of_monotone hanti.neg hA.neg hB.neg
    have := monotone_of_gridTV_le hA'.neg hB'.neg
      ((gridTV_neg _).trans_le (hS.trans ((gridTV_neg v).symm.trans h).le))
    simpa using this.neg

end MonotonicityPreserving

end TauCeti
