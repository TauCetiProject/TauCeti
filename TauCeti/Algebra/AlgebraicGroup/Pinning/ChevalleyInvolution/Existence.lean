/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Pinning.ChevalleyInvolution.Basic
import TauCeti.Algebra.AlgebraicGroup.Pinning.LieAlgebra
import TauCeti.Algebra.AlgebraicGroup.Reductive.Integration
import TauCeti.Algebra.Lie.Reductive.Pinning

/-!
# Existence of the Chevalley involution

Let `G` be a split reductive group over a field `k` of characteristic zero with a pinning `p`. This
file proves that `(G, p)` has exactly one Chevalley involution
(`TauCeti.Pinning.IsChevalleyInvolution`). The group need not be semisimple, and no root datum has
to be given.

The Lie algebra of `G` is pinned in the sense of Lie algebras (`TauCeti.KacMoody.IsPinning`) by
`Lie T`, the simple root vectors `x_α` and the opposite vectors `y_α`; see
`TauCeti.Pinning.exists_isPinning`.

Negating `Lie T` and replacing `x_α` and `y_α` by `-y_α` and `-x_α` gives another pinning along the
same realization, so by the isomorphism theorem for pinned Lie algebras there is an automorphism of
`Lie G` which is `-1` on `Lie T` and sends `x_α` to `-y_α`. On `Lie T` it is the differential of
inversion, so it integrates to an automorphism of `G`.

## Main results

* `TauCeti.Pinning.existsUnique_isChevalleyInvolution`: existence and uniqueness of the Chevalley
  involution.

## References

* J. S. Milne, *Algebraic Groups* (2017), Theorem 23.25.
* B. Conrad, *Reductive Group Schemes* (2014), Theorem 6.1.17 and §7.1.
-/

public section

open CategoryTheory Module

namespace TauCeti.Pinning

universe u

variable {k : Type u} [Field k] [CharZero k] {H : _root_.CommHopfAlgCat.{u} k}
  [Algebra.FiniteType k H] [Algebra.Smooth k H] {r : ℕ}

/-- **Existence and uniqueness of the Chevalley involution** of a pinned split reductive group over
a field of characteristic zero. -/
theorem existsUnique_isChevalleyInvolution (p : Pinning k H r) :
    ∃! θ : H ≅ H, p.IsChevalleyInvolution θ := by
  obtain ⟨A, R, F, hdiag, hF⟩ := p.exists_isPinning
  obtain ⟨θ, ⟨hT, hE⟩, -⟩ :=
    hF.existsUnique_lieEquiv_of_finiteDimensional hF.neg_swap hdiag (.refl _)
  have hp := p.reductive.reductiveCommHopfAlgProperty
  obtain ⟨e, ⟨he, he'⟩, -⟩ := p.torus.existsUnique_iso_dualCotangentMap_eq hp
    hp.geometricallyConnected p.torus (.neg _) θ fun c ↦ by
      have hc : c ∘ₗ (AddEquiv.neg _).toIntLinearEquiv.toLinearMap = -c := by
        ext
        simp
      rw [hT, CartanRealization.Iso.refl_toLinearEquiv, LinearEquiv.refl_apply,
        LinearMap.neg_apply, hc, map_neg]
  have key : p.IsChevalleyInvolution e := ⟨he, fun α ↦ by
    have hy : -Derivation.dualCotangentMap e.hom.hom (p.rootVector α) = F α := by
      simp only [he', hE, CartanRealization.Iso.refl_indexEquiv, Equiv.refl_apply, Pi.neg_apply,
        neg_neg]
    rw [hy]
    refine ⟨_, hF.isSerreSystem.isSl2Triple (hdiag α) ?_⟩
    rw [ne_eq, map_eq_zero_iff _ hF.injective]
    exact R.coroot_linearIndependent.ne_zero _⟩
  exact ⟨e, key, fun e' h ↦ h.unique key⟩

end TauCeti.Pinning
