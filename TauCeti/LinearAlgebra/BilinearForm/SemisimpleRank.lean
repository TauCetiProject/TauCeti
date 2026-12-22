/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.RingTheory.FiniteLength
import Mathlib.RingTheory.SimpleModule.InjectiveProjective
import TauCeti.Algebra.Module.Projective.Semilocal
import TauCeti.LinearAlgebra.Dual.Basic
import TauCeti.LinearAlgebra.Dual.Rank
import TauCeti.RingTheory.Spectrum.Prime.Rank.Exact

/-!
# Component ranks of orthogonals over a commutative semisimple ring

For a right-separating pairing on a finite module and any submodule `W`, the ambient
module modulo the orthogonal of `W` is the dual of `W`. Thus the ranks of `W` and
its orthogonal add to the ambient rank at every prime. In particular a self-orthogonal
submodule of a free module of rank `2d` is free of rank `d`, even over a product of fields.
-/

public section

open Module

namespace LinearMap.BilinForm

variable {E M : Type*} [CommRing E] [IsSemisimpleRing E] [AddCommGroup M] [Module E M]
  {B : LinearMap.BilinForm E M}

/-- The submodule and its right orthogonal have complementary ranks at every prime. -/
theorem rankAtStalk_eq_add_orthogonal [Module.Finite E M] (hB : B.SeparatingRight)
    (W : Submodule E M) :
    rankAtStalk (R := E) M = rankAtStalk (B.orthogonal W) + rankAtStalk W := by
  have := Module.projective_of_isSemisimpleRing E M
  have := Module.projective_of_isSemisimpleRing E W
  obtain ⟨e⟩ : Nonempty (Module.Dual E M ≃ₗ[E] M) :=
    Module.nonempty_linearEquiv_iff_rankAtStalk_eq.mpr (TauCeti.Module.rankAtStalk_dual E M)
  have hs : Function.Surjective B.flip := by
    have h := IsArtinian.surjective_of_injective_endomorphism (e.toLinearMap ∘ₗ B.flip)
      (e.injective.comp hB.flip_injective)
    intro f
    obtain ⟨x, hx⟩ := h (e f)
    exact ⟨x, e.injective hx⟩
  have hf : Function.Surjective (W.dualRestrict ∘ₗ B.flip) :=
    (Submodule.dualRestrict_surjective_of_isComplemented (exists_isCompl W)).comp hs
  have he : Function.Exact (B.orthogonal W).subtype (W.dualRestrict ∘ₗ B.flip) := by
    rw [LinearMap.exact_iff, Submodule.range_subtype]
    exact Submodule.comap_dualAnnihilator_eq_orthogonalBilin B W
  have h := he.rankAtStalk_eq_add (B.orthogonal W).injective_subtype hf
  rwa [TauCeti.Module.rankAtStalk_dual] at h

/-- A submodule equal to its orthogonal in a free module of rank `2d` is free of rank `d`.
No choice of component fields is required. -/
theorem nonempty_linearEquiv_pi_of_eq_orthogonal (hB : B.SeparatingRight) {d : ℕ}
    (e : M ≃ₗ[E] (Fin (2 * d) → E)) {W : Submodule E M} (hW : W = B.orthogonal W) :
    Nonempty (W ≃ₗ[E] (Fin d → E)) := by
  have := Module.Finite.equiv e.symm
  have := Module.projective_of_isSemisimpleRing E W
  apply Module.nonempty_linearEquiv_iff_rankAtStalk_eq.mpr
  funext p
  have := p.nontrivial
  have h := rankAtStalk_eq_add_orthogonal hB W
  rw [← hW, rankAtStalk_eq_of_equiv e] at h
  have hp := congrFun h p
  simp only [rankAtStalk_eq_finrank_of_free, finrank_pi, Fintype.card_fin, Pi.add_apply,
    Pi.natCast_apply, Nat.cast_id] at hp ⊢
  omega

end LinearMap.BilinForm
