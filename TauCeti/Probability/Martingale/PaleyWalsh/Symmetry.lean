/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.PaleyWalsh.Basic
public import TauCeti.Probability.IdentDistrib.Conditional
public import TauCeti.Logic.Equiv.BitFlip
import TauCeti.Probability.Distributions.Uniform.Finite.Basic

/-!
# Conditional symmetry of Paley–Walsh increments

On a finite uniform Boolean cube, each Paley–Walsh increment is conditionally symmetric
given the preceding coordinates. Flipping its current bit preserves the uniform law and
the preceding prefix, while negating the increment. These identities allow real sign
transforms to be tested as conditionally exchangeable martingale pairs.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.4, pp. 324–328.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set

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

end TauCeti
