/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.YangMills.InvariantForm
public import TauCeti.Analysis.PDE.YangMills.Rough.CharacteristicNumber.Basic
public import TauCeti.Analysis.PDE.YangMills.Rough.Connection.TopologicalClass
import TauCeti.Analysis.PDE.YangMills.Rough.CharacteristicNumber.Vanishing

/-!
# Characteristic numbers of topologically trivial connections

Let `S` be a compact matrix structure group with Lie algebra `𝔤`, let `E` be a real inner product
space of dimension `d = 2k ≥ 4`, and let `A` be a global potential on `E` of class `W^{1,k}_loc`.
Its connection is topologically trivial
(`TauCeti.CompactMatrixStructureGroup.RoughConnection.IsTopologicallyTrivial`) if a gauge
transformation `P ∈ G^{2,k}_loc(E)` puts `A` in `\dot W^{1,k}(E; 𝔤)`. Characteristic numbers are
gauge invariant and vanish on `\dot W^{1,k}(E; 𝔤)`, so then `χ_f(A) = ∫ f(F ∧ ⋯ ∧ F) = 0` for every
`Ad(G)`-invariant `k`-linear form `f` on `𝔤`.

A potential with a characteristic number `χ_f ≠ 0` is therefore gauge equivalent to no potential in
`\dot W^{1,k}(E; 𝔤)`. An example is the BPST instanton in dimension four
(`TauCeti.YangMills.not_isTopologicallyTrivial_bpstPotential`).

## Main results

In the namespace `TauCeti.CompactMatrixStructureGroup.RoughConnection.IsTopologicallyTrivial`:

* `characteristicNumber_eq_zero`: characteristic numbers of `Ad(G)`-invariant forms vanish on
  topologically trivial potentials.
* `characteristicNumber_negInner_eq_zero`: `χ = -∫ ⟨F ∧ F⟩ = 0` in dimension four.

## References

* S.-J. Oh and D. Tataru, *The hyperbolic Yang–Mills equation for connections in an arbitrary
  topological class*, Comm. Math. Phys. 365 (2019), arXiv:1709.08604, Section 1.
-/

public section

open MeasureTheory Module TopologicalSpace
open scoped ENNReal

namespace TauCeti.CompactMatrixStructureGroup.RoughConnection.IsTopologicallyTrivial

universe w

variable {n E : Type*} [Fintype n] [DecidableEq n] {S : CompactMatrixStructureGroup n}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {A : E → E →L[ℝ] S.NormedLieAlgebra}
  {hA : S.IsRoughPotential ⊤ A μ}

/-- **Characteristic numbers vanish on topologically trivial potentials.** Let `A` be a global
potential on a space of dimension `2k ≥ 4`. If `A` is gauge equivalent to a potential in
`\dot W^{1,k}`, then `χ_f(A) = ∫ f(F ∧ ⋯ ∧ F) = 0` for every `Ad(G)`-invariant `k`-linear form
`f`. -/
theorem characteristicNumber_eq_zero {k : ℕ} {e : OrthonormalBasis (Fin (2 * k)) ℝ E}
    {f : S.NormedLieAlgebra [×k]→L[ℝ] ℝ} (h : (ofPotential.{w} hA).IsTopologicallyTrivial)
    (hk : 2 ≤ k)
    (hf : ∀ (g : S.group) (X : Fin k → S.NormedLieAlgebra), f (fun i ↦ S.Ad g (X i)) = f X) :
    S.characteristicNumber ⊤ e f A μ = 0 := by
  have hE : finrank ℝ E = 2 * k := by simp [finrank_eq_card_basis e.toBasis]
  have hd : 3 ≤ finrank ℝ E := by omega
  obtain ⟨P, A', hP, hPA, hA'⟩ := (isTopologicallyTrivial_ofPotential_iff hA hd).1 h
  have hdiv : ((2 * k : ℕ) : ℝ≥0∞) / 2 = k := by
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_comm,
      ENNReal.mul_div_cancel_right two_ne_zero ENNReal.ofNat_ne_top]
  rw [hE, hdiv, Nat.cast_mul, Nat.cast_ofNat] at hA'
  exact (hPA.characteristicNumber_eq hP hd hA hf).symm.trans
    (characteristicNumber_eq_zero_of_memD1p (by omega) hf hA')

/-- **The characteristic number `χ` vanishes on topologically trivial potentials**: in dimension
four, a potential that is gauge equivalent to one in `\dot H¹` has `χ(A) = -∫ ⟨F ∧ F⟩ = 0`. -/
theorem characteristicNumber_negInner_eq_zero {e : OrthonormalBasis (Fin 4) ℝ E}
    (h : (ofPotential.{w} hA).IsTopologicallyTrivial) :
    S.characteristicNumber (k := 2) ⊤ e S.negInner A μ = 0 :=
  h.characteristicNumber_eq_zero le_rfl S.negInner_Ad

end TauCeti.CompactMatrixStructureGroup.RoughConnection.IsTopologicallyTrivial
