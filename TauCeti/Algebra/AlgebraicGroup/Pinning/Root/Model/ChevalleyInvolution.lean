/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Pinning.ChevalleyInvolution
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.Basic
import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.LieAlgebra
import TauCeti.Algebra.AlgebraicGroup.Reductive.Integration
import TauCeti.Algebra.Lie.Reductive.Pinning

/-!
# Existence of the Chevalley involution

Let `G` be a split reductive group over a field of characteristic zero with a pinning `p`, and let a
based root datum be realized on the torus of `p` by a root model
(`TauCeti.SplitMaximalTorus.RootModel`). This file proves that `(G, p)` has exactly one Chevalley
involution (`TauCeti.Pinning.IsChevalleyInvolution`). The group need not be semisimple.

The Lie algebra of `G` is pinned by `Lie T`, the simple root vectors `x_i` and the opposite vectors
`y_i`. Negating `Lie T` and replacing `x_i` and `y_i` by `-y_i` and `-x_i` gives another pinning
along the same realization, so by the isomorphism theorem for pinned Lie algebras there is an
automorphism of `Lie G` which is `-1` on `Lie T` and sends `x_i` to `-y_i`. On `Lie T` it is the
differential of inversion, so it integrates to an automorphism of `G`.

## Main results

* `TauCeti.SplitMaximalTorus.RootModel.existsUnique_isChevalleyInvolution`: existence and uniqueness
  of the Chevalley involution.

## References

* J. S. Milne, *Algebraic Groups* (2017), Theorem 23.25.
* B. Conrad, *Reductive Group Schemes* (2014), Theorem 6.1.17 and §7.1.
-/

public section

open CategoryTheory Module

namespace TauCeti.SplitMaximalTorus.RootModel

universe u

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {k : Type u} [Field k] [CharZero k]
  {H : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] [Algebra.Smooth k H] {r : ℕ}
  {P : RootDatum ι X Y} {b : P.Base} {p : Pinning k H r}

/-- **Existence and uniqueness of the Chevalley involution** of a pinned split reductive group over
a field of characteristic zero, whose based root datum is realized on the torus of the pinning. -/
theorem existsUnique_isChevalleyInvolution (M : p.torus.RootModel p.borel b) :
    ∃! θ : H ≅ H, p.IsChevalleyInvolution θ := by
  obtain ⟨F, hF⟩ := M.exists_isPinning
  obtain ⟨θ, ⟨hT, hE⟩, -⟩ :=
    hF.existsUnique_lieEquiv_of_finiteDimensional hF.neg_swap (by simp) (.refl _)
  have hp := p.reductive.reductiveCommHopfAlgProperty
  obtain ⟨e, ⟨he, he'⟩, -⟩ := p.torus.existsUnique_iso_dualCotangentMap_eq hp
    hp.geometricallyConnected p.torus (.neg _) θ fun c ↦ by
      have h := hT (c ∘ₗ M.characterEquiv.toLinearMap)
      rw [LinearMap.neg_apply, ← map_neg] at h
      simp only [CartanRealization.Iso.refl_toLinearEquiv, LinearEquiv.refl_apply,
        torusVector_apply] at h
      convert h using 2 <;> congr 1 <;> ext <;> simp
  have key : p.IsChevalleyInvolution e := ⟨he, fun ⟨α, hα⟩ ↦ by
    obtain ⟨i, hi, rfl⟩ := (M.isSimpleRoot_iff α).mp hα
    have hy : -Derivation.dualCotangentMap e.hom.hom (M.simpleRootVector ⟨i, hi⟩) = F ⟨i, hi⟩ := by
      simp [he', hE]
    rw [← M.simpleRootVector_eq_rootVector ⟨i, hi⟩, hy]
    refine ⟨M.torusVector ((b.cartanRealization k).coroot ⟨i, hi⟩), ?_,
      hF.lie_positive_negative_self _, ?_, ?_⟩
    · rw [ne_eq, map_eq_zero_iff _ hF.injective]
      exact (b.cartanRealization k).coroot_linearIndependent.ne_zero _
    · rw [hF.lie_cartan_positive]
      simp [two_smul]
    · rw [hF.lie_cartan_negative]
      simp [two_smul]⟩
  exact ⟨e, key, fun e' h ↦ h.eq key⟩

end TauCeti.SplitMaximalTorus.RootModel
