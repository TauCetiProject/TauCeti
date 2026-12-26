/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.FiniteType.LongestElement
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.IrreducibleIntegrable
import Mathlib.Algebra.Group.Submonoid.Finsupp
import Mathlib.Data.Set.Finite.List
import TauCeti.LinearAlgebra.Finsupp.LinearCombination
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.ExtremalVector
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.IrreducibleIntegrable.Integrable

/-!
# `V(λ)` is finite-dimensional in finite type

Let `D` be a Cartan datum of finite type, `q` a generic quantum parameter and `λ ∈ X`. The
integrable highest-weight module `V(λ)` (`TauCeti.QuantizedEnvelopingAlgebra.IrreducibleIntegrable`)
is finite-dimensional.

The weights of an integrable module are stable under the simple reflections, by the rank-one string
decomposition, so under the Weyl group, and in particular under its longest element `w₀`. Every
weight `μ` of `V(λ)` lies in `λ - Q⁺`, so `w₀μ` does too, and since `-w₀` preserves `Q⁺` the weight
`μ` lies in `w₀λ + Q⁺`. Let `λ - w₀λ = Σ eᵢαᵢ`. If a word `Fᵢ₁ ⋯ Fᵢₙ` does not kill `u_λ`, then
`λ - αᵢ₁ - ⋯ - αᵢₙ` is a weight, so the word uses each index `i` at most `eᵢ` times, because the
simple roots are linearly independent. So `V(λ)`, which is spanned by the `F`-words on `u_λ`, is
spanned by finitely many of them.

The weight `λ` need not be dominant: `V(λ) = 0` otherwise.

## Main results

For `D` of finite type and `q` generic:

* `TauCeti.QuantizedEnvelopingAlgebra.sub_weightAction_longestElement_mem_closure_of_ne_bot`:
  the weights of `V(λ)` lie in `w₀λ + Q⁺`.
* `TauCeti.QuantizedEnvelopingAlgebra.length_le_of_list_prod_f_smul_highestVector_ne_zero`:
  the `F`-words that do not kill `u_λ` have length at most `Σ eᵢ`,
  where `λ - w₀λ = Σ eᵢαᵢ`.
* `TauCeti.QuantizedEnvelopingAlgebra.finite_irreducibleIntegrable`: **`V(λ)` is
  finite-dimensional**.

## References

* M. Kashiwara, *On crystal bases of the q-analogue of universal enveloping algebras*, Duke Math.
  J. 63 (1991), 465--516, §2.
* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §§5.2, 6.2.
-/

public section

open Set

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K} [Fintype ι] (hD : D.IsFiniteType) {lam : X}

/-- **Every weight `μ` of `V(λ)` lies in `w₀λ + Q⁺`**, for `D` of finite type and `q` generic.
Together with `sub_mem_closure_of_weightSpace_irreducibleIntegrable_ne_bot` this puts the weights
between `w₀λ` and `λ`. -/
theorem sub_weightAction_longestElement_mem_closure_of_ne_bot
    (hq : IsGenericQuantumParameter q) {μ : X}
    (h : weightSpace D q (IrreducibleIntegrable D q lam) μ ≠ ⊥) :
    μ - D.weightAction hD.longestElement lam ∈ AddSubmonoid.closure (range D.root) := by
  have h₀ := sub_mem_closure_of_weightSpace_irreducibleIntegrable_ne_bot hq
    (((isIntegrable_irreducibleIntegrable hq).weightSpace_weightAction_ne_bot_iff
      (fun i ↦ hq.pow (D.symmetrizer_pos i)) hD.longestElement).mpr h)
  rw [← hD.neg_weightAction_longestElement_mem_closure_iff] at h₀
  simpa using h₀

/-- **An `F`-word that does not kill `u_λ` has length at most `Σ eᵢ`**, where `λ - w₀λ = Σ eᵢαᵢ`,
for `D` of finite type and `q` generic. -/
theorem length_le_of_list_prod_f_smul_highestVector_ne_zero (hq : IsGenericQuantumParameter q)
    {c : ι →₀ ℕ}
    (hc : lam - D.weightAction hD.longestElement lam = Finsupp.linearCombination ℕ D.root c)
    {w : List ι} (hw : (w.map (f D q)).prod • highestVector D q lam ≠ 0) :
    w.length ≤ c.degree := by
  obtain ⟨d, hd⟩ := AddSubmonoid.exists_finsupp_of_mem_closure_range _ _
    (sub_weightAction_longestElement_mem_closure_of_ne_bot hD hq
      ((Submodule.ne_bot_iff _).mpr
        ⟨_, list_prod_f_smul_mem_weightSpace highestVector_mem_weightSpace w, hw⟩))
  -- `b` counts the letters of `w`; then `Σ bᵢαᵢ + Σ dᵢαᵢ = λ - w₀λ = Σ cᵢαᵢ`, so `b + d = c`.
  let b : ι →₀ ℕ := (w.map fun i ↦ Finsupp.single i 1).sum
  have hdeg : b.degree = w.length := by
    simp [b, map_list_sum, Function.comp_def]
  have hbd : b + d = c := by
    refine D.linearIndependent_root.restrict_scalars' ℕ ?_
    rw [map_add, ← List.sum_map_eq_linearCombination, ← hc, Finsupp.linearCombination_apply,
      ← hd]
    abel
  rw [← hdeg, ← hbd, map_add]
  exact Nat.le_add_right _ _

include hD in
/-- **`V(λ)` is finite-dimensional**, for `D` of finite type and `q` generic: it is spanned by the
`F`-words on `u_λ`, and only finitely many of them are nonzero, by
`length_le_of_list_prod_f_smul_highestVector_ne_zero`. -/
theorem finite_irreducibleIntegrable (hq : IsGenericQuantumParameter q) (lam : X) :
    Module.Finite K (IrreducibleIntegrable D q lam) := by
  let F (w : List ι) : IrreducibleIntegrable D q lam := (w.map (f D q)).prod • highestVector D q lam
  have hF : Submodule.span K (range F) = ⊤ := span_list_prod_f_smul_highestVector_eq_top
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ w, F w ≠ 0 → w.length ≤ N := by
    by_cases hu : highestVector D q lam = 0
    · exact ⟨0, fun w hw ↦ absurd (by simp [F, hu]) hw⟩
    obtain ⟨c, hc⟩ := AddSubmonoid.exists_finsupp_of_mem_closure_range _ _
      (sub_weightAction_longestElement_mem_closure_of_ne_bot hD hq
        ((Submodule.ne_bot_iff _).mpr ⟨_, highestVector_mem_weightSpace, hu⟩))
    exact ⟨c.degree, fun w ↦ length_le_of_list_prod_f_smul_highestVector_ne_zero hD hq hc⟩
  have hfin : (range F \ {0}).Finite := ((List.finite_length_le ι N).image F).subset <| by
    rintro _ ⟨⟨w, rfl⟩, hw⟩
    exact ⟨w, hN w hw, rfl⟩
  exact ⟨by simpa [hF] using Submodule.fg_span (R := K) hfin⟩

end TauCeti.QuantizedEnvelopingAlgebra
