/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Relative
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.AlgebraicTopology.SimplicialSet.Nonempty

/-!
# Vanishing of relative homology and comparison with a point

The long exact homology sequence of a pair of simplicial sets `X ⟶ Y` turns statements about the
maps `Hₙ(X) ⟶ Hₙ(Y)` into vanishing statements for `Hₙ(Y, X)`. This file records the resulting
criterion, and its consequences when one of the two simplicial sets has the homology of a point.

"`X` has the homology of a point in degree `n`" is expressed by saying that the map from `X` to the
terminal simplicial set induces an isomorphism on `Hₙ`; no reduced homology is needed.

## Main results

* `SSetPair.isZero_homology_iff`: `Hₙ(Y, X) = 0` exactly when `Hₙ(X) ⟶ Hₙ(Y)` is an epimorphism and
  `Hₙ₋₁(X) ⟶ Hₙ₋₁(Y)` is a monomorphism.
* `SSetPair.isZero_homology_of_terminal`: if `Y` has the homology of a point, then `Hₙ(Y, X) = 0`
  as soon as the map to a point is an epimorphism on `Hₙ(X)` and a monomorphism on `Hₙ₋₁(X)`.
* `SSetPair.isIso_homologyMap_terminal_right`: if `X` has the homology of a point and
  `Hₙ(Y, X) = 0`, then `Y` has the homology of a point in degree `n`.

## References

* A. Hatcher, *Algebraic Topology*, Section 2.1, Theorem 2.16.
-/

public section

noncomputable section

open CategoryTheory Limits Simplicial

universe w

variable {A : Type*} [Category* A] [HasCoproducts.{w} A] [Abelian A]

namespace SSet

/-- The maps to a point induced on homology commute with maps of simplicial sets. -/
@[reassoc (attr := simp)]
lemma homologyMap_comp_homologyMap_terminal {X Y : SSet.{w}} (f : X ⟶ Y) (R : A) (n : ℕ) :
    SSet.homologyMap f R n ≫ SSet.homologyMap (terminal.from Y) R n =
      SSet.homologyMap (terminal.from X) R n := by
  rw [← SSet.homologyMap_comp, terminal.hom_ext (f ≫ terminal.from Y)]

/-- The terminal simplicial set has no homology in positive degrees. -/
lemma isZero_homology_terminal (R : A) {n : ℕ} (hn : n ≠ 0) :
    IsZero ((⊤_ SSet.{w}).homology R n) :=
  ((homologyFunctor R n).mapIso
    (terminalIsTerminal.uniqueUpToIso stdSimplex.isTerminalObj₀)).isZero_iff.2
      (isZero_homology_of_hasDimensionLT _ _ n 1)

/-- The map from a nonempty simplicial set to the terminal one is an epimorphism on homology. -/
lemma epi_homologyMap_terminal (X : SSet.{w}) [X.Nonempty] (R : A) (n : ℕ) :
    Epi (SSet.homologyMap (terminal.from X) R n) := by
  have : IsSplitEpi (terminal.from X) :=
    ⟨⟨{ section_ := SSet.const (Classical.arbitrary (X _⦋0⦌)), id := terminal.hom_ext _ _ }⟩⟩
  exact inferInstanceAs (Epi ((homologyFunctor R n).map (terminal.from X)))

end SSet

namespace SSetPair

variable (P : SSetPair.{w}) (R : A)

/-- The relative homology of a pair vanishes in degree `n` exactly when the homology of the
subspace maps epimorphically to that of the ambient simplicial set in degree `n` and
monomorphically in degree `n - 1`. -/
lemma isZero_homology_iff (n : ℕ) :
    IsZero (P.homology R n) ↔ Epi (SSet.homologyMap P.hom R n) ∧
      ∀ m, m + 1 = n → Mono (SSet.homologyMap P.hom R m) := by
  constructor
  · intro h
    exact ⟨(P.homology_exact₂ R n).epi_f (h.eq_of_tgt _ _),
      fun m hm ↦ (P.homology_exact₁ R n m hm).mono_g (h.eq_of_src _ _)⟩
  · rintro ⟨h, h'⟩
    have hπ : P.homologyπ R n = 0 :=
      (cancel_epi (SSet.homologyMap P.hom R n)).1 (by simp)
    obtain _ | m := n
    · exact IsZero.of_epi_eq_zero _ hπ
    · have := h' m rfl
      refine (P.homology_exact₃ R (m + 1) m).isZero_of_both_zeros hπ ?_
      exact (cancel_mono (SSet.homologyMap P.hom R m)).1 (by simp)

/-- Let the ambient simplicial set of a pair have the homology of a point in degree `n`. If the map
from the subspace to a point is an epimorphism on homology in degree `n` and a monomorphism in
degree `n - 1`, then the relative homology vanishes in degree `n`. -/
lemma isZero_homology_of_terminal {n : ℕ}
    (hright : IsIso (SSet.homologyMap (terminal.from P.right) R n))
    (hepi : Epi (SSet.homologyMap (terminal.from P.left) R n))
    (hmono : ∀ m, m + 1 = n → Mono (SSet.homologyMap (terminal.from P.left) R m)) :
    IsZero (P.homology R n) := by
  refine (P.isZero_homology_iff R n).2 ⟨?_, fun m hm ↦ ?_⟩
  · rw [← SSet.homologyMap_comp_homologyMap_terminal (X := P.left) (Y := P.right) P.hom] at hepi
    exact (epi_comp_iff_of_isIso _ _).1 hepi
  · have := hmono m hm
    exact mono_of_mono_fac
      (SSet.homologyMap_comp_homologyMap_terminal (X := P.left) (Y := P.right) P.hom R m)

/-- If the subspace of a pair has the homology of a point in degree `n` and the relative homology
vanishes there, then the ambient simplicial set has the homology of a point in degree `n`. -/
lemma isIso_homologyMap_terminal_right {n : ℕ}
    (hleft : IsIso (SSet.homologyMap (terminal.from P.left) R n))
    (h : IsZero (P.homology R n)) :
    IsIso (SSet.homologyMap (terminal.from P.right) R n) := by
  have hfac := SSet.homologyMap_comp_homologyMap_terminal (X := P.left) (Y := P.right) P.hom R n
  have := ((P.isZero_homology_iff R n).1 h).1
  have := mono_of_mono_fac hfac
  have := isIso_of_mono_of_epi (SSet.homologyMap P.hom R n)
  exact IsIso.of_isIso_fac_left hfac

end SSetPair
