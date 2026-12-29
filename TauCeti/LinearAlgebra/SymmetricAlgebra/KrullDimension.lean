/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
public import Mathlib.RingTheory.Ideal.Height
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Grading
import Mathlib.RingTheory.KrullDimension.Polynomial
import TauCeti.LinearAlgebra.SymmetricAlgebra.Functoriality
import TauCeti.RingTheory.KrullDimension.FiniteType

/-!
# Krull dimension of the symmetric algebra of a finite free module

Let `M` be a finite free module over a Noetherian ring `R`. A basis of `M` identifies the symmetric
algebra `Sym M` with a polynomial ring over `R` in `finrank R M` variables
(`SymmetricAlgebra.equivMvPolynomial`). Transporting the corresponding facts about polynomial rings,
`Sym M` has Krull dimension `dim R + finrank R M`. Over a field `k` this is `finrank k M`, and so is
the height of each maximal ideal of `Sym M`. In particular this applies to the irrelevant ideal of
elements with zero constant term, the ideal of the origin when `M = V*`, so the local ring of the
affine space `V` at the origin has dimension `dim V`. Conversely, if the irrelevant ideal has finite
height, then `M` is finite-dimensional.

## Main results

* `TauCeti.SymmetricAlgebra.ringKrullDim_of_isNoetherianRing`: over a Noetherian ring `R`, the
  symmetric algebra of a finite free module `M` has Krull dimension `dim R + finrank R M`.
* `TauCeti.SymmetricAlgebra.ringKrullDim_eq_finrank`: over a field `k`, `Sym M` has Krull
  dimension `finrank k M`.
* `Ideal.height_symmetricAlgebra_eq_finrank_of_isMaximal`: over a field `k`, every maximal ideal
  of `Sym M` has height `finrank k M`.
* `TauCeti.SymmetricAlgebra.finite_of_height_irrelevant_ne_top`: over a field `k`, if the irrelevant
  ideal of `Sym M` has finite height, then `M` is finite-dimensional.
-/

public section

namespace TauCeti.SymmetricAlgebra

/-- Over a Noetherian ring `R`, the symmetric algebra of a finite free module `M` has Krull
dimension `dim R + finrank R M`. -/
theorem ringKrullDim_of_isNoetherianRing (R M : Type*) [CommRing R] [IsNoetherianRing R]
    [AddCommMonoid M] [Module R M] [Module.Free R M] [Module.Finite R M] :
    ringKrullDim (SymmetricAlgebra R M) = ringKrullDim R + Module.finrank R M := by
  cases subsingleton_or_nontrivial R
  · have : Subsingleton (SymmetricAlgebra R M) := Module.subsingleton R _
    rw [ringKrullDim_eq_bot_of_subsingleton, ringKrullDim_eq_bot_of_subsingleton, WithBot.bot_add]
  let b := Module.Free.chooseBasis R M
  rw [ringKrullDim_eq_of_ringEquiv (SymmetricAlgebra.equivMvPolynomial b).toRingEquiv,
    MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, Module.finrank_eq_nat_card_basis b]

variable (k M : Type*) [Field k] [AddCommGroup M] [Module k M] [FiniteDimensional k M]

/-- The symmetric algebra of a finite-dimensional vector space has Krull dimension the dimension of
the space. -/
theorem ringKrullDim_eq_finrank :
    ringKrullDim (SymmetricAlgebra k M) = Module.finrank k M := by
  rw [ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add]

variable {k M} in
/-- Every maximal ideal of the symmetric algebra of a finite-dimensional vector space has height
the dimension of the space. -/
theorem _root_.Ideal.height_symmetricAlgebra_eq_finrank_of_isMaximal
    (P : Ideal (SymmetricAlgebra k M)) [P.IsMaximal] :
    P.height = Module.finrank k M := by
  let b := Module.Free.chooseBasis k M
  let e := (SymmetricAlgebra.equivMvPolynomial b).toRingEquiv
  have := Ideal.map_isMaximal_of_equiv e (p := P)
  rw [← e.height_map P, MvPolynomial.height_eq_natCard_of_isMaximal,
    Module.finrank_eq_nat_card_basis b]

/-- If the irrelevant ideal of the symmetric algebra of a vector space `M`, the ideal of elements
with zero constant term, has finite height, then `M` is finite-dimensional. -/
theorem finite_of_height_irrelevant_ne_top {k M : Type*} [Field k] [AddCommGroup M] [Module k M]
    (h : (HomogeneousIdeal.irrelevant (homogeneousSubmodule k M)).toIdeal.height ≠ ⊤) :
    Module.Finite k M := by
  by_contra hM
  refine h (ENat.eq_top_iff_forall_ge.2 fun n ↦ ?_)
  let b := Module.Basis.ofVectorSpace k M
  have : Infinite (Module.Basis.ofVectorSpaceIndex k M) :=
    not_finite_iff_infinite.1 fun _ ↦ hM (.of_basis b)
  -- Part of a basis gives a surjection `p` of `M` onto a space of dimension `n`.
  obtain ⟨p, hp⟩ := (Finsupp.linearCombination k _).exists_leftInverse_of_injective <|
    LinearMap.ker_eq_bot.2 <| linearIndependent_iff_injective_finsuppLinearCombination.1 <|
      b.linearIndependent.comp _
        ((Infinite.natEmbedding _).injective.comp (Fin.val_injective (n := n)))
  -- Primes of the target pull back along `Sym p` strictly monotonically, and the irrelevant ideal
  -- pulls back to the irrelevant ideal.
  have hmono := RingHom.strictMono_comap_of_surjective (f := (SymmetricAlgebra.map k p).toRingHom)
    (SymmetricAlgebra.map_surjective k p (LinearMap.surjective_of_comp_eq_id _ _ hp))
  have hmap : SymmetricAlgebra.algebraMapInv.comp (SymmetricAlgebra.map k p) =
      SymmetricAlgebra.algebraMapInv := by
    ext m
    simp [SymmetricAlgebra.algebraMapInv_ι]
  let Q : PrimeSpectrum (SymmetricAlgebra k (Fin n →₀ k)) :=
    ⟨(HomogeneousIdeal.irrelevant (homogeneousSubmodule k (Fin n →₀ k))).toIdeal, inferInstance⟩
  have hQ : (PrimeSpectrum.comap (SymmetricAlgebra.map k p).toRingHom Q).asIdeal =
      (HomogeneousIdeal.irrelevant (homogeneousSubmodule k M)).toIdeal := by
    ext x
    simp only [Q, PrimeSpectrum.comap_asIdeal, Ideal.mem_comap,
      toIdeal_irrelevant_eq_ker_algebraMapInv, RingHom.mem_ker]
    exact Eq.congr_left (DFunLike.congr_fun hmap x)
  have hn := Ideal.height_symmetricAlgebra_eq_finrank_of_isMaximal
    (HomogeneousIdeal.irrelevant (homogeneousSubmodule k (Fin n →₀ k))).toIdeal
  rw [Module.finrank_finsupp_self, Fintype.card_fin] at hn
  rw [← hQ, ← hn]
  exact (PrimeSpectrum.height_eq_orderHeight Q).le.trans <|
    (Order.height_le_height_apply_of_strictMono _ hmono Q).trans
      (PrimeSpectrum.height_eq_orderHeight _).ge

end TauCeti.SymmetricAlgebra
