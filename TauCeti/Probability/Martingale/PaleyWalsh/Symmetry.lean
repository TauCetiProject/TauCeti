/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.PaleyWalsh.Basic
public import TauCeti.Probability.Martingale.Difference.Finite
public import TauCeti.Probability.Process.Filtration.Comp
public import TauCeti.Probability.IdentDistrib.Conditional
public import TauCeti.Logic.Equiv.BitFlip
import TauCeti.Probability.Distributions.Uniform.Finite.Basic

/-!
# Conditional symmetry of Paley–Walsh increments

On a finite uniform Boolean cube, each Paley–Walsh increment is conditionally symmetric
given the preceding coordinates. Flipping its current bit preserves the uniform law and
the preceding prefix, while negating the increment. These identities allow real sign
transforms to be tested as conditionally exchangeable martingale pairs.
The same conditional law holds on every Paley–Walsh filtration by pullback along
the prefix map, even with changes of the levels on null sets.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.4, pp. 324–328.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TauCeti

/-- Flipping the next bit of a finite Boolean word leaves its preceding prefix unchanged. -/
@[simp]
theorem bitPrefix_finiteWordBits_bitFlip {n : ℕ} (j : Fin n) (ω : Fin n → Bool) :
    bitPrefix (finiteWordBits n) j (bitFlip j ω) = bitPrefix (finiteWordBits n) j ω := by
  ext i
  simp only [bitPrefix_apply, finiteWordBits_apply (lt_trans i.isLt j.isLt)]
  exact bitFlip_apply_of_ne (fun h ↦ (Nat.ne_of_lt i.isLt) (Fin.ext_iff.mp h)) ω

/-- Flipping the current bit negates its Paley–Walsh increment. -/
theorem paleyWalshIncrement_finiteWordBits_bitFlip {E : Type*} [InvolutiveNeg E]
    {n : ℕ} (v : (k : ℕ) → (Fin k → Bool) → E) (j : Fin n) (ω : Fin n → Bool) :
    paleyWalshIncrement (finiteWordBits n) v j (bitFlip j ω) =
      -paleyWalshIncrement (finiteWordBits n) v j ω := by
  simp only [paleyWalshIncrement_apply, bitPrefix_finiteWordBits_bitFlip,
    finiteWordBits_apply j.isLt, bitFlip_apply_self]
  cases ω j <;> simp

/-- A Paley–Walsh increment on the finite uniform cube is conditionally symmetric given
its preceding prefix. The amplitudes take values in an arbitrary measurable space with
involutive negation; no measurability of negation is required. -/
theorem condIdentDistrib_paleyWalshIncrement_neg {E : Type*} [MeasurableSpace E]
    [InvolutiveNeg E] {n : ℕ}
    (v : (k : ℕ) → (Fin k → Bool) → E) (j : Fin n) :
    CondIdentDistrib (MeasurableSpace.comap (bitPrefix (finiteWordBits n) j) inferInstance)
      (paleyWalshIncrement (finiteWordBits n) v j)
      (-paleyWalshIncrement (finiteWordBits n) v j)
      (uniformOn (univ : Set (Fin n → Bool))) := by
  have hp := (bitFlip j).measurePreserving_uniformOn_univ Measurable.of_discrete
  have h := hp.hasLaw.identDistrib (MeasurePreserving.id (uniformOn univ)).hasLaw
  have hfun : Measurable (fun ω : Fin n → Bool ↦
    (paleyWalshIncrement (finiteWordBits n) v j ω,
      bitPrefix (finiteWordBits n) j ω)) := .of_discrete
  have hpair := h.comp hfun
  have hjoint : IdentDistrib
      (fun ω ↦ (-paleyWalshIncrement (finiteWordBits n) v j ω,
        bitPrefix (finiteWordBits n) j ω))
      (fun ω ↦ (paleyWalshIncrement (finiteWordBits n) v j ω,
        bitPrefix (finiteWordBits n) j ω))
      (uniformOn (univ : Set (Fin n → Bool))) (uniformOn univ) := by
    simpa only [Function.comp_def, id_eq, paleyWalshIncrement_finiteWordBits_bitFlip,
      bitPrefix_finiteWordBits_bitFlip] using hpair
  exact hjoint.symm.condIdentDistrib_comap

/-- A real sign transform of a Paley–Walsh increment forms a conditionally exchangeable
pair with that increment, given the preceding prefix. -/
theorem condIdentDistrib_paleyWalshIncrement_smul_swap {E : Type*}
    [AddCommGroup E] [Module ℝ E] [MeasurableSpace E]
    {n : ℕ} (v : (k : ℕ) → (Fin k → Bool) → E) (j : Fin n) {c : ℝ}
    (hc : ‖c‖ = 1) :
    CondIdentDistrib (MeasurableSpace.comap (bitPrefix (finiteWordBits n) j) inferInstance)
      (fun ω ↦ (paleyWalshIncrement (finiteWordBits n) v j ω,
        c • paleyWalshIncrement (finiteWordBits n) v j ω))
      (fun ω ↦ (c • paleyWalshIncrement (finiteWordBits n) v j ω,
        paleyWalshIncrement (finiteWordBits n) v j ω))
      (uniformOn (univ : Set (Fin n → Bool))) := by
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).1 hc with rfl | rfl
  · simp only [one_smul]
    exact CondIdentDistrib.refl Measurable.of_discrete.aemeasurable
  · have hneg := condIdentDistrib_paleyWalshIncrement_neg (fun k a ↦ (v k a, -v k a)) j
    convert hneg using 1 <;> funext ω <;>
      cases hb : ω j <;> simp [paleyWalshIncrement_apply, hb]

namespace IsPaleyWalshFiltration

variable {Ω E : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  {F : Filtration ℤ m} {r : ℕ → Ω → Bool}

/-- On any Paley–Walsh filtration, including levels specified only up to null sets,
an increment and its real sign transform are conditionally exchangeable. -/
theorem condIdentDistrib_paleyWalshIncrement_smul_swap
    [AddCommGroup E] [Module ℝ E] [MeasurableSpace E]
    (hF : IsPaleyWalshFiltration μ F r) (v : (k : ℕ) → (Fin k → Bool) → E)
    (j : ℕ) {c : ℝ} (hc : ‖c‖ = 1) :
    CondIdentDistrib (F j)
      (fun ω ↦ (paleyWalshIncrement r v j ω, c • paleyWalshIncrement r v j ω))
      (fun ω ↦ (c • paleyWalshIncrement r v j ω, paleyWalshIncrement r v j ω)) μ := by
  have hπ : MeasurePreserving (bitPrefix r (j + 1)) μ (uniformOn univ) :=
    ⟨measurable_bitPrefix (fun i ↦ hF.measurable i),
      map_bitPrefix_eq_uniformOn hF.measurable hF.iIndepFun hF.measure_preimage_singleton _⟩
  have h := (TauCeti.condIdentDistrib_paleyWalshIncrement_smul_swap v (Fin.last j) hc)
    |>.comp_measurePreserving Measurable.of_discrete.comap_le hπ
  have he : bitPrefix (finiteWordBits (j + 1)) j ∘ bitPrefix r (j + 1) = bitPrefix r j :=
    funext (bitPrefix_finiteWordBits_bitPrefix r j.le_succ)
  rw [Fin.val_last, MeasurableSpace.comap_comp, he] at h
  rw [condIdentDistrib_iff]
  intro s hs
  obtain ⟨t, ht, hst⟩ := hF.exists_ae_eq_comap j s hs
  rw [Int.toNat_natCast] at ht
  rw [Measure.restrict_congr_set hst]
  simpa only [Function.comp_def, paleyWalshIncrement_apply, finiteWordBits_apply j.lt_succ_self,
    bitPrefix_apply, bitPrefix_finiteWordBits_bitPrefix r j.le_succ] using
    condIdentDistrib_iff.mp h t ht

/-- The first `n` Paley–Walsh increments form an Lᵖ difference sequence at every
extended exponent, even if the filtration is only generated by the bits modulo null sets. -/
theorem lpDifferences_paleyWalshIncrement [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (hF : IsPaleyWalshFiltration μ F r)
    (n : ℕ) (v : (k : ℕ) → (Fin k → Bool) → E) (p : ℝ≥0∞) :
    LpDifferences μ (F.comp Nat.mono_cast) p (fun i : Fin n ↦ paleyWalshIncrement r v i) := by
  have := hF.iIndepFun.isProbabilityMeasure
  borelize E
  rw [lpDifferences_iff]
  intro i
  refine ⟨?_, ?_, fun s hs _ ↦
    ⟨(integrable_paleyWalshIncrement hF.measurable v i).integrableOn, ?_⟩⟩
  · rw [paleyWalshIncrement_eq_comp_bitPrefix]
    have hm := hF.aestronglyMeasurable_comp_bitPrefix (β := E) ((i.val + 1 : ℕ) : ℤ)
    simp only [Int.toNat_natCast] at hm
    rw [Filtration.comp_apply]
    exact hm (fun e ↦ if e (Fin.last i.val) then v i (Fin.init e) else -v i (Fin.init e))
  · rw [paleyWalshIncrement_eq_comp_bitPrefix]
    exact MemLp.comp_of_map .of_discrete
      (measurable_bitPrefix (fun j ↦ hF.measurable j)).aemeasurable
  · have hneg : CondIdentDistrib (F i.val) (paleyWalshIncrement r v i)
        (-paleyWalshIncrement r v i) μ := by
      simpa only [Function.comp_def, neg_one_smul, Pi.neg_def] using
        (hF.condIdentDistrib_paleyWalshIncrement_smul_swap v i
          (by simp : ‖(-1 : ℝ)‖ = 1)).comp measurable_fst
    rw [Filtration.comp_apply] at hs
    exact hneg.setIntegral_eq_zero_of_neg hs

end IsPaleyWalshFiltration

end TauCeti
