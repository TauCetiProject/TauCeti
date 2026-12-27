/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.EilenbergSteenrod
import Mathlib.CategoryTheory.Abelian.DiagramLemmas.Four

/-!
# Comparing homology pretheories on pairs

Let `f` be a morphism of homology pretheories valued in an abelian category, both with
exact pair sequences. Suppose the complex shape relates degree `i` to degree `j`.
If `f` induces isomorphisms on `X` and `A` in both degrees, then it induces an isomorphism
on the relative homology of `(X, A)` in degree `i`. This requires no dimension axiom.

`TopPair.HomologyPretheory.Hom.isIso_homₚ_app` only requires an epimorphism and a
monomorphism at the two ends of the sequence
`Hᵢ(A) ⟶ Hᵢ(X) ⟶ Hᵢ(X, A) ⟶ Hⱼ(A) ⟶ Hⱼ(X)`.

## References

* A. Hatcher, *Algebraic Topology*, Proposition 3.17, for the cohomological comparison
  theorem. Here we isolate the passage from spaces to pairs in homology.
* Mathlib's five lemma, `CategoryTheory.Abelian.isIso_of_epi_of_isIso_of_isIso_of_mono`.
-/

public section

open CategoryTheory ComposableArrows

universe u

namespace TopPair.HomologyPretheory

/-- For degrees `i` and `j` with `c.Rel i j`, a morphism of homology pretheories with exact
pair sequences in an abelian category induces an isomorphism on `Hᵢ(X, A)` if it induces
isomorphisms on `Hᵢ(X)` and `Hⱼ(A)`, an epimorphism on `Hᵢ(A)` and a monomorphism on `Hⱼ(X)`. -/
theorem Hom.isIso_homₚ_app {C : Type*} [Category* C] [Abelian C]
    {ι : Type*} {c : ComplexShape ι} {H K : HomologyPretheory.{u} C c}
    [H.HasPairSequence] [K.HasPairSequence] (f : H ⟶ K) (P : TopPair.{u})
    (i j : ι) (hij : c.Rel i j)
    [h₀ : Epi ((f.hom i).app P.snd)] [h₁ : IsIso ((f.hom i).app P.fst)]
    [h₃ : IsIso ((f.hom j).app P.snd)] [h₄ : Mono ((f.hom j).app P.fst)] :
    IsIso ((f.homₚ i).app P) := by
  have h := Abelian.isIso_of_epi_of_isIso_of_isIso_of_mono
    (H.exact_pair_sequence P i j hij) (K.exact_pair_sequence P i j hij)
    (homMk₄ ((f.hom i).app P.snd) ((f.hom i).app P.fst) ((f.homₚ i).app P)
      ((f.hom j).app P.snd) ((f.hom j).app P.fst)
      ((f.hom i).naturality P.map) (Hom.hFstToHₚ_comm H f i P)
      (f.w_app i j P) ((f.hom j).naturality P.map))
  simp only [app', Fin.mk_zero, Fin.mk_one, homMk₄_app_zero, homMk₄_app_one,
    homMk₄_app_two, homMk₄_app_three, homMk₄_app_four] at h
  exact h h₀ h₁ h₃ h₄

end TopPair.HomologyPretheory
