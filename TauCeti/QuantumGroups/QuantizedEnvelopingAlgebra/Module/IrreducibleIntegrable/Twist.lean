/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.ChevalleyTwist
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.IrreducibleIntegrable
import Mathlib.Data.Set.Finite.List
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.FiniteWeights
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.IrreducibleIntegrable.Integrable

/-!
# The Chevalley twist of `V(λ)`

Let `^ωV(λ)` be the vector space `V(λ)` with `u ∈ U` acting as `ω(u)`, where `ω` is the Chevalley
involution. The highest vector `u_λ`, seen in `^ωV(λ)`, is a lowest vector `ξ` of weight `-λ`: it is
killed by every `Fᵢ` and generates `^ωV(λ)`. For generic `q` the weights of `^ωV(λ)` lie in
`-λ + Q⁺`.

For generic `q` the module `^ωV(λ)` is integrable, by `isIntegrable_irreducibleIntegrable` and
`isIntegrable_chevalleyTwist_iff`, but in general it is not in Kashiwara's category `O_int`. If the
index set is finite, it is in `O_int` exactly when `V(λ)` is finite-dimensional.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.inOint_chevalleyTwist_iff`: the twist of a module `M` lies in
  `O_int` exactly when `M` is integrable and every vector is killed by all words of some length in
  the `Fᵢ`.
* `TauCeti.QuantizedEnvelopingAlgebra.chevalleyTwist_highestVector_mem_weightSpace`,
  `TauCeti.QuantizedEnvelopingAlgebra.f_smul_chevalleyTwist_highestVector`,
  `TauCeti.QuantizedEnvelopingAlgebra.span_chevalleyTwist_highestVector`: the lowest vector.
* `TauCeti.QuantizedEnvelopingAlgebra.add_mem_closure_of_weightSpace_chevalleyTwist_ne_bot`: the
  weights of `^ωV(λ)`.
* `TauCeti.QuantizedEnvelopingAlgebra.inOint_chevalleyTwist_irreducibleIntegrable_iff`: `^ωV(λ)`
  lies in `O_int` exactly when `V(λ)` is finite-dimensional.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §3.4.
* H. Bao, W. Wang, *Canonical bases in tensor products revisited*, Amer. J. Math. 138 (2016),
  1731–1738, §2.2.
-/

public section

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K}

/-- The Chevalley twist of `M` lies in `O_int` exactly when `M` is integrable and every vector of
`M` is killed by all words of some length in the `Fᵢ`. -/
theorem inOint_chevalleyTwist_iff {M : Type*} [AddCommGroup M] [Module K M]
    [Module (QuantizedEnvelopingAlgebra D q) M]
    [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M] :
    InOint D q (ChevalleyTwist D q M) ↔ IsIntegrable D q M ∧
      ∀ m : M, ∃ l : ℕ, ∀ w : List ι, w.length = l → (w.map (f D q)).prod • m = 0 := by
  rw [inOint_iff, isIntegrable_chevalleyTwist_iff, (chevalleyTwist D q M).surjective.forall]
  simp only [smul_chevalleyTwist, map_list_prod, List.map_map, Function.comp_def,
    chevalleyInvolution_e, EmbeddingLike.map_eq_zero_iff]

variable {lam : X}

/-- The lowest vector `ξ = u_λ` of `^ωV(λ)` has weight `-λ`. -/
theorem chevalleyTwist_highestVector_mem_weightSpace :
    chevalleyTwist D q _ (highestVector D q lam) ∈
      weightSpace D q (ChevalleyTwist D q (IrreducibleIntegrable D q lam)) (-lam) := by
  rw [chevalleyTwist_mem_weightSpace_iff, neg_neg]
  exact highestVector_mem_weightSpace

/-- The lowest vector `ξ = u_λ` of `^ωV(λ)` is killed by every `Fᵢ`. -/
theorem f_smul_chevalleyTwist_highestVector (i : ι) :
    f D q i • chevalleyTwist D q _ (highestVector D q lam) = 0 := by
  simp

/-- The lowest vector `ξ = u_λ` generates `^ωV(λ)`. -/
theorem span_chevalleyTwist_highestVector :
    Submodule.span (QuantizedEnvelopingAlgebra D q)
      {chevalleyTwist D q _ (highestVector D q lam)} = ⊤ := by
  refine eq_top_iff.2 fun x _ => Submodule.mem_span_singleton.2 ?_
  obtain ⟨v, rfl⟩ := (chevalleyTwist D q _).surjective x
  obtain ⟨u, rfl⟩ := exists_smul_highestVector_eq v
  exact ⟨chevalleyInvolution D q u, by simp⟩

/-- For generic `q`, the weights of `^ωV(λ)` lie in `-λ + Q⁺`: if `^ωV(λ)_μ ≠ 0` then `μ + λ` is a
sum of simple roots. -/
theorem add_mem_closure_of_weightSpace_chevalleyTwist_ne_bot (hq : IsGenericQuantumParameter q)
    {μ : X} (h : weightSpace D q (ChevalleyTwist D q (IrreducibleIntegrable D q lam)) μ ≠ ⊥) :
    μ + lam ∈ AddSubmonoid.closure (Set.range D.root) := by
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 h
  obtain ⟨v, rfl⟩ := (chevalleyTwist D q _).surjective x
  rw [add_comm, ← sub_neg_eq_add]
  exact sub_mem_closure_of_weightSpace_irreducibleIntegrable_ne_bot hq <|
    (Submodule.ne_bot_iff _).2 ⟨v, chevalleyTwist_mem_weightSpace_iff.1 hx, by simpa using hx0⟩

/-- **When `^ωV(λ)` lies in `O_int`.** Let the index set be finite and `q` generic. Then the
Chevalley twist of `V(λ)` lies in `O_int` exactly when `V(λ)` is finite-dimensional. -/
theorem inOint_chevalleyTwist_irreducibleIntegrable_iff [Finite ι]
    (hq : IsGenericQuantumParameter q) :
    InOint D q (ChevalleyTwist D q (IrreducibleIntegrable D q lam)) ↔
      Module.Finite K (IrreducibleIntegrable D q lam) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨l, hl⟩ := (inOint_chevalleyTwist_iff.1 h).2 (highestVector D q lam)
    -- A word of length at least `l` kills `u_λ`, because its last `l` letters do.
    have hlong (w : List ι) (hw : l ≤ w.length) :
        (w.map (f D q)).prod • highestVector D q lam = 0 := by
      rw [← w.take_append_drop (w.length - l), List.map_append, List.prod_append, mul_smul,
        hl _ (by rw [List.length_drop]; lia), smul_zero]
    let F (w : List ι) : IrreducibleIntegrable D q lam :=
      (w.map (f D q)).prod • highestVector D q lam
    have hF : Submodule.span K (Set.range F) = ⊤ := span_list_prod_f_smul_highestVector_eq_top
    have hfin : (Set.range F \ {0}).Finite := ((List.finite_length_lt ι l).image F).subset <| by
      rintro _ ⟨⟨w, rfl⟩, hw⟩
      exact ⟨w, not_le.1 fun h => hw (hlong w h), rfl⟩
    exact ⟨by simpa [hF] using Submodule.fg_span (R := K) hfin⟩
  · have : Module.Finite K (ChevalleyTwist D q (IrreducibleIntegrable D q lam)) :=
      .equiv (chevalleyTwist D q _)
    exact isTypeOneWeightModule_irreducibleIntegrable.chevalleyTwist
      |>.inOint_of_finite_of_isGenericQuantumParameter hq

end TauCeti.QuantizedEnvelopingAlgebra
