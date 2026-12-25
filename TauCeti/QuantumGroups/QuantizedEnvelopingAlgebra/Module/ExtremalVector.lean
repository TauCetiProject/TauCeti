/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Coxeter
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.Weight
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.RankOneString

/-!
# Extremal weights of integrable modules

Let `M` be an integrable module over the quantized enveloping algebra of a Cartan datum, where every
`qᵢ = q^dᵢ` is generic. The set of weights of `M` is stable under the Weyl group. In particular the
extremal weights `wλ` of a module with highest weight `λ` are weights.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.IsIntegrable.weightSpace_weightAction_ne_bot_iff`: if all `qᵢ`
  are generic, the weights of an integrable module are stable under the Weyl group.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Chapter 5.
-/

public section

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K} {M : Type*} [AddCommGroup M] [Module K M]
  [Module (QuantizedEnvelopingAlgebra D q) M] [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M]

/-- **The weights of an integrable module are stable under the Weyl group**, if all `qᵢ` are
generic. -/
theorem IsIntegrable.weightSpace_weightAction_ne_bot_iff (hM : IsIntegrable D q M)
    (hgen : ∀ i, IsGenericQuantumParameter (q ^ D.symmetrizer i)) (w : D.weylGroup) {mu : X} :
    weightSpace D q M (D.weightAction w mu) ≠ ⊥ ↔ weightSpace D q M mu ≠ ⊥ := by
  have key (w : D.weylGroup) {mu : X} (h : weightSpace D q M mu ≠ ⊥) :
      weightSpace D q M (D.weightAction w mu) ≠ ⊥ := by
    induction w using D.weylCoxeterSystem.simple_induction_left with
    | one => simpa using h
    | mul_simple_left w i ih =>
      rw [map_mul, mul_apply_eq_comp, D.weightAction_weylCoxeterSystem_simple]
      exact hM.weightSpace_reflection_ne_bot i (hgen i) ih
  exact ⟨fun h => by simpa [← mul_apply_eq_comp, ← map_mul] using key w⁻¹ h, key w⟩

end TauCeti.QuantizedEnvelopingAlgebra
