/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.Shuffle.GroupAlgebra
public import TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal.Specht

/-!
# The Specht induction model of a seminormal shuffle at parameter one

The seminormal block of a partition at Hecke parameter one is the Specht module of that
partition. Thus its shuffle is ordinary symmetric-group parabolic induction of the external
tensor product of the trivial representation and that Specht module. The equivalence below
retains the mask-length sign of the shuffle convention and gives its inverse on induced
generators. It applies over every field satisfying the nonvanishing criterion for the rest block
and includes zero selected or rest strands.

This comparison identifies the shape labels on the seminormal shuffle carrier with the
ordinary Specht labels, so symmetric-group induction rules can compute its multiplicities.

## References

* R. Dipper and G. James, *Representations of Hecke algebras of general linear groups*,
  Proc. London Math. Soc. (3) 52 (1986), 20–52.
* G. D. James, *The Representation Theory of the Symmetric Groups*, Lecture Notes in Mathematics
  682, Springer (1978), Chapter 4.
-/

public section

namespace TauCeti.TypeAHeckeAlgebra

open _root_.Representation TensorProduct

variable (K : Type*) [Field K] (k : ℕ) {l : ℕ} (ν : l.Partition)
  (hn : ∀ d : ℕ, 0 < d → d ≤ l → additiveContent (((1 : Kˣ) : K) ^ 2) d ≠ 0)

/-- At parameter one the shuffle of the seminormal block of `ν` is parabolic induction of
`triv_k ⊠ S^ν`, with the ordinary Specht module over the same field. -/
noncomputable def seminormalShuffleSpechtIndEquiv :
    (groupRepresentationEquiv (permCoxeterSystem (k + l)) inv_one.symm
      (shuffleRep k (seminormalBlockRep hn ν))).Equiv
        (Representation.ind (Equiv.Perm.finSumPermHom k l)
          ((Representation.trivial K (Equiv.Perm (Fin k)) K).externalTensor
            (spechtModule (R := K) ν).ρ)) :=
  (shuffleGroupAlgebraOneEquiv k (seminormalBlockRep hn ν)).trans
    (((Representation.Equiv.refl (Representation.trivial K (Equiv.Perm (Fin k)) K)).externalTensor
      (spechtEquivSeminormalBlock K ν hn).symm).ind (Equiv.Perm.finSumPermHom k l))

/-- A vector at a single mask goes to its shuffle coset generator, with the mask-length sign
and the inverse Specht-to-tableau comparison on the rest vector. -/
-- The bundled Specht action unfolds in the induced carrier, so this is not a simp normal form.
theorem seminormalShuffleSpechtIndEquiv_single (S : ShuffleMask k l)
    (v : StandardYoungTableau (YoungDiagram.ofPartition ν) → K) :
    seminormalShuffleSpechtIndEquiv K k ν hn (Pi.single S v) =
      (-1 : K) ^ S.length • IndV.mk (Equiv.Perm.finSumPermHom k l) _ S.toPerm⁻¹
        (1 ⊗ₜ[K] (spechtEquivSeminormalBlock K ν hn).symm v) := by
  rw [seminormalShuffleSpechtIndEquiv, Representation.Equiv.trans_apply,
    shuffleGroupAlgebraOneEquiv_single, map_smul, Representation.Equiv.ind_mk,
    Representation.Equiv.externalTensor_tmul, Representation.Equiv.refl_apply]

/-- On an induced generator, the inverse applies the corresponding Hecke word to the
initial mask, using the tableau vector of the given Specht vector. -/
theorem seminormalShuffleSpechtIndEquiv_symm_mk (σ : Equiv.Perm (Fin (k + l)))
    (c : K) (v : spechtModule (R := K) ν) :
    (seminormalShuffleSpechtIndEquiv K k ν hn).symm
        (IndV.mk (Equiv.Perm.finSumPermHom k l) _ σ (c ⊗ₜ[K] v)) =
      c • shuffleRep k (seminormalBlockRep hn ν) (Tw 1 (permCoxeterSystem (k + l)) σ⁻¹)
        (Pi.single ShuffleMask.initial (spechtEquivSeminormalBlock K ν hn v)) := by
  refine EquivLike.injective (seminormalShuffleSpechtIndEquiv K k ν hn) ?_
  rw [Representation.Equiv.apply_symm_apply,
    ← shuffleGroupAlgebraOneEquiv_symm_mk (seminormalBlockRep hn ν) σ c,
    seminormalShuffleSpechtIndEquiv, Representation.Equiv.trans_apply,
    Representation.Equiv.apply_symm_apply, Representation.Equiv.ind_mk,
    Representation.Equiv.externalTensor_tmul, Representation.Equiv.refl_apply,
    Representation.Equiv.symm_apply_apply]

end TauCeti.TypeAHeckeAlgebra
