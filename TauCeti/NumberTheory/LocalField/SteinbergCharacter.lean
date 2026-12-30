/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.Topology.Algebra.Group.Matrix
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.TitsSystem
public import TauCeti.RepresentationTheory.Smooth.TraceDistribution.Steinberg
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugacy.Elliptic
import TauCeti.NumberTheory.LocalField.ParabolicQuotient
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic

/-!
# The character of the Steinberg representation of `GL₂` at elliptic elements

Let `K` be a nonarchimedean local field and `B` the upper triangular subgroup of `GL₂(K)`. The
Steinberg representation `St` is the space of locally constant functions on the projective line
`GL₂(K) ⧸ B` modulo the constants. An element of `GL₂(K)` whose characteristic polynomial is
irreducible fixes no point of the projective line, so the character of `St` has the value `-1`
there.

## Main results

* `TauCeti.hasCharacterValueAt_steinberg_of_irreducible_charpoly`: the character of `St` is `-1` at
  elliptic elements.

## References

* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren der
  mathematischen Wissenschaften 335, Springer, 2006, §17.5 and §56.
* H. Jacquet, R. P. Langlands, *Automorphic Forms on GL(2)*, Lecture Notes in Mathematics 114,
  Springer (1970), §15.
-/

public section

open Matrix Representation

namespace TauCeti

/-- The set of simple reflections of `GL₂` has one element. -/
private theorem compl_singleton_glTitsSystemSimple (F : Type*) [Field F] :
    ({glTitsSystemSimple F 1 0}ᶜ : Set (glTitsSystem F 1).simple) = ∅ := by
  rw [Set.compl_empty_iff, Set.eq_univ_iff_forall]
  rintro ⟨w, hw⟩
  rw [glTitsSystem_simple] at hw
  obtain ⟨i, rfl⟩ := hw
  exact Subtype.ext (by simp [Subsingleton.elim i 0])

variable {A K : Type*} [CommRing A] [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- The full flag variety `GLₙ₊₁(K) ⧸ B`, in its description by the Tits system, is compact. -/
instance compactSpace_quotient_glTitsSystem_subgroupB (n : ℕ) :
    CompactSpace (GL (Fin (n + 1)) K ⧸ (glTitsSystem K n).subgroupB) := by
  rw [glTitsSystem_subgroupB, ← blockTriangularGroup_eq_upperTriangularGroup_of_strictMono
    strictMono_id]
  infer_instance

/-- The Steinberg representation of `GL₂(K)` has finite projective invariants under compact open
subgroups of invertible pro-order. -/
instance hasFiniteProjectiveInvariants_steinberg :
    ((glTitsSystem K 1).generalizedSteinberg A A ∅).HasFiniteProjectiveInvariants := by
  rw [← compl_singleton_glTitsSystemSimple]
  infer_instance

/-- **The character of the Steinberg representation of `GL₂(K)` is `-1` at elliptic elements.** -/
theorem hasCharacterValueAt_steinberg_of_irreducible_charpoly
    (hG : HasCofinalUnitProOrder A (GL (Fin 2) K)) {g : GL (Fin 2) K}
    (hg : Irreducible (g : Matrix (Fin 2) (Fin 2) K).charpoly) :
    ((glTitsSystem K 1).generalizedSteinberg A A ∅).HasCharacterValueAt hG g (-1) := by
  have key : ∀ J, J = {glTitsSystemSimple K 1 0}ᶜ →
      ∀ [((glTitsSystem K 1).generalizedSteinberg A A J).HasFiniteProjectiveInvariants],
        ((glTitsSystem K 1).generalizedSteinberg A A J).HasCharacterValueAt hG g (-1) := by
    rintro _ rfl _
    have hP : (glTitsSystem K 1).standardParabolic {glTitsSystemSimple K 1 0}ᶜ =
        upperTriangularGroup (Fin 2) K := by
      rw [compl_singleton_glTitsSystemSimple, TitsSystem.standardParabolic_empty,
        glTitsSystem_subgroupB]
    have : IsClosed
        ((glTitsSystem K 1).standardParabolic {glTitsSystemSimple K 1 0}ᶜ : Set (GL (Fin 2) K)) :=
      hP ▸ isClosed_upperTriangularGroup (Fin 2) K
    refine TitsSystem.hasCharacterValueAt_generalizedSteinberg_compl_singleton _ _ hG ?_
    rw [hP, ← blockTriangularGroup_eq_upperTriangularGroup_of_strictMono strictMono_id]
    exact smul_ne_of_irreducible_charpoly (b := id) (i := 0) (j := 1) Fin.zero_lt_one hg
  exact key ∅ (compl_singleton_glTitsSystemSimple K).symm

end TauCeti
