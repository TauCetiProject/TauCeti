/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.ChevalleyTwist
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.GradedAction

/-!
# The graded action of the negative half and the Chevalley twist

Let `U = QuantizedEnvelopingAlgebra D q` over a field, for any `q`. On the Chevalley twist of a
`U`-module `M`, an element `x⁺` of the positive half acts as `x⁻` acts on `M`. So statements about
the graded action of the positive half give statements about the negative half. In particular, local
finiteness of the action of the negative half on `M` is `IsPositiveLocallyFinite` for the twist.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.isPositiveLocallyFinite_chevalleyTwist_iff`: the positive half
  acts locally finitely on the Chevalley twist of `M` if and only if each vector of `M` is killed by
  all but finitely many components of the negative half.
* `TauCeti.QuantizedEnvelopingAlgebra.negativeHalf_smul_eq_zero_of_f_smul_f_smul_eq_zero`: the
  components of the negative half of degree other than `0` and `αᵢ` kill a vector `m` with
  `Fⱼ m = 0` for `j ≠ i` and `Fⱼ Fᵢ m = 0` for all `j`.
-/

public section

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K}
  {M : Type*} [AddCommGroup M] [Module (QuantizedEnvelopingAlgebra D q) M]

/-- The positive half acts locally finitely on the Chevalley twist of `M` if and only if each vector
of `M` is killed by all but finitely many components of the negative half. -/
theorem isPositiveLocallyFinite_chevalleyTwist_iff :
    IsPositiveLocallyFinite D q (ChevalleyTwist D q M) ↔
      ∀ m : M, {γ : ι →₀ ℕ | ∃ x ∈ halfGradedPiece _ (cartanBraiding_symm D q) γ,
        negativeHalf D q x • m ≠ 0}.Finite := by
  -- `K` acts on `M` through `U`.
  let := Module.compHom M (algebraMap K (QuantizedEnvelopingAlgebra D q))
  simp only [isPositiveLocallyFinite_iff, (chevalleyTwist D q M).surjective.forall,
    smul_chevalleyTwist, chevalleyInvolution_positiveHalf, ne_eq, EmbeddingLike.map_eq_zero_iff]

/-- If every `Fⱼ` with `j ≠ i` kills `m`, and every `Fⱼ` kills `Fᵢ m`, then the components of the
negative half of degree other than `0` and `αᵢ` kill `m`. -/
theorem negativeHalf_smul_eq_zero_of_f_smul_f_smul_eq_zero {m : M} {i : ι}
    (h1 : ∀ j ≠ i, f D q j • m = 0) (h2 : ∀ j, f D q j • f D q i • m = 0) {γ : ι →₀ ℕ}
    (hγ : γ ≠ 0) (hγ' : γ ≠ Finsupp.single i 1)
    {x : Half (cartanBraiding D q) (cartanBraiding_symm D q)}
    (hx : x ∈ halfGradedPiece (cartanBraiding D q) (cartanBraiding_symm D q) γ) :
    negativeHalf D q x • m = 0 := by
  -- `K` acts on `M` through `U`.
  let := Module.compHom M (algebraMap K (QuantizedEnvelopingAlgebra D q))
  have h := positiveHalf_smul_eq_zero_of_e_smul_e_smul_eq_zero (m := chevalleyTwist D q M m)
    (i := i) (fun j hj => by rw [smul_chevalleyTwist, chevalleyInvolution_e, h1 j hj, map_zero])
    (fun j => by rw [smul_chevalleyTwist, smul_chevalleyTwist, chevalleyInvolution_e,
      chevalleyInvolution_e, h2, map_zero]) hγ hγ' hx
  rwa [smul_chevalleyTwist, chevalleyInvolution_positiveHalf,
    EmbeddingLike.map_eq_zero_iff] at h

end TauCeti.QuantizedEnvelopingAlgebra
