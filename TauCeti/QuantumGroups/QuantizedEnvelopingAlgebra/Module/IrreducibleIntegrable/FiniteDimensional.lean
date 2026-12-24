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
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.IrreducibleIntegrable.Integrable
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.RankOneString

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

* `QuantizedEnvelopingAlgebra.sub_weightAction_longestElement_mem_closure_of_weightSpace_ne_bot`:
  the weights of `V(λ)` lie in `w₀λ + Q⁺`.
* `TauCeti.QuantizedEnvelopingAlgebra.exists_length_le_of_list_prod_f_smul_highestVector_ne_zero`:
  the `F`-words that do not kill `u_λ` have bounded length.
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
  {D : CartanDatum ι X Y} {q : K}

/-- The weights of an integrable module are stable under the Weyl group. A nonzero `u ∈ M_λ` has a
nonzero term `uₙ` in its string decomposition, of weight `λ + nαᵢ` and killed by `Eᵢ`, with
`k = n + ⟨λ, hᵢ⟩ ≥ 0`; then `Fᵢᵏ uₙ` is a nonzero vector of weight `sᵢλ`. -/
private theorem weightSpace_weightAction_ne_bot_of_isIntegrable {M : Type*} [AddCommGroup M]
    [Module K M] [Module (QuantizedEnvelopingAlgebra D q) M]
    [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M] (hM : IsIntegrable D q M)
    (hq : IsGenericQuantumParameter q) (w : D.weylGroup) {lam : X}
    (h : weightSpace D q M lam ≠ ⊥) : weightSpace D q M (D.weightAction w lam) ≠ ⊥ := by
  induction w using D.weylCoxeterSystem.simple_induction_left with
  | one => simpa using h
  | mul_simple_left w i ih =>
    rw [map_mul, mul_apply_eq_comp, D.weightAction_weylCoxeterSystem_simple]
    generalize D.weightAction w lam = μ at ih
    have hgen := hq.pow (D.symmetrizer_pos i)
    obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ih
    obtain ⟨us, hus, -⟩ := hM.existsUnique_isStringDecomposition_f i hgen hu
    rw [hus.eq_sum] at hu0
    obtain ⟨n, hn, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu0
    rw [Finsupp.mem_support_iff] at hn
    have hle := hus.le_pairing hn
    have hp := D.pairing_add_nsmul_root_coroot_self μ i n
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (a := n + D.pairing μ (D.coroot i)) (by omega)
    have hw : μ + n • D.root i - k • D.root i = D.reflection i μ := by
      rw [D.reflection_apply, ← natCast_zsmul, ← natCast_zsmul, ← hk]
      module
    exact (Submodule.ne_bot_iff _).mpr
      ⟨_, hw ▸ f_pow_smul_mem_weightSpace (hus.mem_weightSpace n) i k,
        f_pow_smul_ne_zero i hgen (hus.mem_weightSpace n) (hus.e_smul_eq_zero n) hn (by omega)⟩

variable [Fintype ι] (hD : D.IsFiniteType) {lam : X}

/-- **Every weight `μ` of `V(λ)` lies in `w₀λ + Q⁺`**, for `D` of finite type and `q` generic.
Together with `sub_mem_closure_of_weightSpace_irreducibleIntegrable_ne_bot` this puts the weights
between `w₀λ` and `λ`. -/
theorem sub_weightAction_longestElement_mem_closure_of_weightSpace_ne_bot
    (hq : IsGenericQuantumParameter q) {μ : X}
    (h : weightSpace D q (IrreducibleIntegrable D q lam) μ ≠ ⊥) :
    μ - D.weightAction hD.longestElement lam ∈ AddSubmonoid.closure (range D.root) := by
  have h₀ := sub_mem_closure_of_weightSpace_irreducibleIntegrable_ne_bot hq
    (weightSpace_weightAction_ne_bot_of_isIntegrable (isIntegrable_irreducibleIntegrable hq) hq
      hD.longestElement h)
  rw [← hD.neg_weightAction_longestElement_mem_closure_iff] at h₀
  simpa using h₀

include hD in
/-- **The `F`-words that do not kill `u_λ` have bounded length**, for `D` of finite type and `q`
generic: if `λ - w₀λ = Σ eᵢαᵢ`, then such a word has length at most `Σ eᵢ`. -/
theorem exists_length_le_of_list_prod_f_smul_highestVector_ne_zero
    (hq : IsGenericQuantumParameter q) (lam : X) :
    ∃ N : ℕ, ∀ w : List ι, (w.map (f D q)).prod • highestVector D q lam ≠ 0 → w.length ≤ N := by
  by_cases hu : highestVector D q lam = 0
  · exact ⟨0, fun w hw ↦ absurd (by rw [hu, smul_zero]) hw⟩
  have hweight {μ : X} {v : IrreducibleIntegrable D q lam} (hv : v ∈ weightSpace D q _ μ)
      (hv0 : v ≠ 0) : ∃ c : ι →₀ ℕ,
        μ - D.weightAction hD.longestElement lam = Finsupp.linearCombination ℕ D.root c :=
    AddSubmonoid.exists_finsupp_of_mem_closure_range _ _
      (sub_weightAction_longestElement_mem_closure_of_weightSpace_ne_bot hD hq
        ((Submodule.ne_bot_iff _).mpr ⟨v, hv, hv0⟩))
  obtain ⟨c, hc⟩ := hweight highestVector_mem_weightSpace hu
  refine ⟨c.degree, fun w hw ↦ ?_⟩
  obtain ⟨d, hd⟩ := hweight (list_prod_f_smul_mem_weightSpace highestVector_mem_weightSpace w) hw
  -- `b` counts the letters of `w`; then `Σ bᵢαᵢ + Σ dᵢαᵢ = λ - w₀λ = Σ cᵢαᵢ`, so `b + d = c`.
  let b : ι →₀ ℕ := (w.map fun i ↦ Finsupp.single i 1).sum
  have hb : Finsupp.linearCombination ℕ D.root b = (w.map D.root).sum := by
    simp [b, map_list_sum, Function.comp_def]
  have hdeg : b.degree = w.length := by
    simp [b, map_list_sum, Function.comp_def]
  have hbd : b + d = c := by
    refine D.linearIndependent_root.restrict_scalars' ℕ ?_
    rw [map_add, hb, ← hc, ← hd]
    abel
  rw [← hdeg, ← hbd, map_add]
  exact Nat.le_add_right _ _

include hD in
/-- **`V(λ)` is finite-dimensional**, for `D` of finite type and `q` generic: it is spanned by the
`F`-words on `u_λ`, and only finitely many of them are nonzero
(`exists_length_le_of_list_prod_f_smul_highestVector_ne_zero`). -/
theorem finite_irreducibleIntegrable (hq : IsGenericQuantumParameter q) (lam : X) :
    Module.Finite K (IrreducibleIntegrable D q lam) := by
  obtain ⟨N, hN⟩ := exists_length_le_of_list_prod_f_smul_highestVector_ne_zero hD hq lam
  let F (w : List ι) : IrreducibleIntegrable D q lam := (w.map (f D q)).prod • highestVector D q lam
  have hF : Submodule.span K (range F) = ⊤ := span_list_prod_f_smul_highestVector_eq_top
  have hfin : (range F \ {0}).Finite := ((List.finite_length_le ι N).image F).subset <| by
    rintro _ ⟨⟨w, rfl⟩, hw⟩
    exact ⟨w, hN w hw, rfl⟩
  exact ⟨by simpa [hF] using Submodule.fg_span (R := K) hfin⟩

end TauCeti.QuantizedEnvelopingAlgebra
