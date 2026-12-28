/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Diagonalizable
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Centralizer.Smooth
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BigCell
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Smooth.LieAlgebra
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Cocharacter

/-!
# Centralizers of regular cocharacters

Let `G` be a smooth connected affine group over a field, and let `D(X) → G` be a homomorphism from
a diagonalizable group. A cocharacter `ψ` of `D(X)` is *regular* when `⟨χ, ψ⟩ ≠ 0` for every
nontrivial weight `χ` of `D(X)` on the Lie algebra of `G`. This file proves that the centralizer of
a regular cocharacter is the centralizer of `D(X)`, in every characteristic. Both groups have the
trivial weight space as Lie algebra; the centralizer of `D(X)` is smooth, and that of a cocharacter
is connected.

A split torus has regular cocharacters, so the centralizer of a split torus in a smooth connected
affine group is connected.

## Main declarations

* `BialgHom.leviDefiningHopfIdeal_cocharacter_eq_centralizerHopfIdeal`: the centralizer of a
  regular cocharacter of `D(X)` is the centralizer of `D(X)`.
* `BialgHom.geometricallyConnectedCommHopfAlgProperty_quotient_centralizerHopfIdeal`: **the
  centralizer of a split torus in a smooth connected affine group is connected.**

## References

* J. S. Milne, *Algebraic Groups* (2017), Theorem 13.33, for the connectedness of
  centralizers of cocharacters, and Chapter 17, for centralizers of tori.
* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, 2nd ed. (2015), §2.1.
-/

public section

open TauCeti

namespace BialgHom

universe u

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]
  [ConnectedSpace (PrimeSpectrum H)]

/-- **The centralizer of a regular cocharacter is the centralizer of the whole diagonalizable
group.** Let `G` be a smooth connected affine group over a field. If the cocharacter `ψ` of `D(X)`
pairs to a nonzero integer with every nontrivial adjoint weight of `D(X)`, then its centralizer in
`G` is that of `D(X)`. -/
theorem leviDefiningHopfIdeal_cocharacter_eq_centralizerHopfIdeal {X : Type u} [CommGroup X]
    {π : H →ₐc[k] MonoidAlgebra k X} {ψ : X →* Multiplicative ℤ}
    (hψ : ∀ χ ∈ Derivation.nontrivialAdjointWeights π, DiagonalizableGroup.pairing χ ψ ≠ 0) :
    Cocharacter.leviDefiningHopfIdeal (π.cocharacter ψ) = centralizerHopfIdeal π := by
  have hZ : Algebra.Smooth k (H ⧸ (centralizerHopfIdeal π).toIdeal) :=
    (smoothCommHopfAlgProperty_iff _).mp <|
      smoothCommHopfAlgProperty_quotient_centralizerHopfIdeal
        (H := FiniteTypeCommHopfAlgCat.of k H) π
  refine HopfIdeal.eq_of_le_of_lieSubalgebra_le_of_geometricallyConnected
    (K := _root_.CommHopfAlgCat.of k H)
    (geometricallyConnectedCommHopfAlgProperty_quotient_leviDefiningHopfIdeal _) ?_
    (LieSubalgebra.toSubmodule_le_toSubmodule _ _ |>.mp ?_)
  · rw [leviDefiningHopfIdeal_eq_centralizerHopfIdeal, toMultiplicativeBialgEquiv_comp_cocharacter]
    exact centralizerHopfIdeal_comp_le _ _
  · rw [lieSubalgebra_leviDefiningHopfIdeal_cocharacter_toSubmodule,
      lieSubalgebra_centralizerHopfIdeal_toSubmodule]
    refine Submodule.map_mono (iSup₂_le fun χ hχ ↦ ?_)
    by_cases h₁ : χ = 1
    · exact h₁ ▸ le_rfl
    · exact (Derivation.adjointWeightSpace_eq_bot_of_notMem_nontrivialAdjointWeights h₁
        fun h ↦ hψ χ h hχ).le.trans bot_le

/-- **The centralizer of a split torus is connected**, for a homomorphism from a split torus to a
smooth connected affine group over a field. -/
theorem geometricallyConnectedCommHopfAlgProperty_quotient_centralizerHopfIdeal {σ : Type u}
    (π : H →ₐc[k] MonoidAlgebra k (Multiplicative (σ →₀ ℤ))) :
    geometricallyConnectedCommHopfAlgProperty k
      (CommHopfAlgCat.quotient (_root_.CommHopfAlgCat.of k H) (centralizerHopfIdeal π)) := by
  obtain ⟨ψ, hψ⟩ := SplitTorus.exists_forall_pairing_ne_zero
    (Derivation.finite_nontrivialAdjointWeights π)
    fun h ↦ ((Derivation.mem_nontrivialAdjointWeights ..).mp h).1 rfl
  rw [← leviDefiningHopfIdeal_cocharacter_eq_centralizerHopfIdeal hψ]
  exact geometricallyConnectedCommHopfAlgProperty_quotient_leviDefiningHopfIdeal _

end BialgHom
