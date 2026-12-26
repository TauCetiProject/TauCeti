/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FormalScheme.Spf.CompletedTilde.Basic
public import TauCeti.AlgebraicGeometry.FormalScheme.StrictComplex.Basic
import TauCeti.Algebra.Homology.HomologicalComplex.Acyclic
import TauCeti.Algebra.Homology.HomotopyCategory.Bounded.Functor
import TauCeti.AlgebraicGeometry.FormalScheme.Spf.CompletedTilde.FiniteLocallyFree

/-!
# Strict complexes on a formal spectrum

Let `A` be a noetherian adic ring and `K` a complex of `A`-modules. The functor `M ↦ i^* M~`
(`TauCeti.FormalScheme.Spf.pullbackTilde`), applied termwise, gives a complex `i^* K~` of modules on
`Spf A`. This file determines when `i^* K~` is a strict complex with support in the closed formal
subscheme `V(𝒥)` cut out by an ideal sheaf `𝒥` on `Spf A`
(`TauCeti.FormalScheme.IdealSheafData.strictComplexes`): this holds exactly when `K` is a bounded
complex of finitely generated projective modules and the modules `i^* H^n(K)~` are formally
supported on `V(𝒥)`.

The terms are treated by the affine criterion for local freeness
(`TauCeti.FormalScheme.Spf.isFiniteLocallyFree_pullbackTilde_obj_iff`). For the homology, the
functor `M ↦ i^* M~` is exact, so `H^n(i^* K~) ≅ i^* H^n(K)~`.

For the two extreme supports the condition on the homology can be stated in terms of `K`. It is
empty if `V(𝒥)` is all of `Spf A`, and it says that `K` is acyclic if `V(𝒥)` is empty.

## Main results

* `TauCeti.FormalScheme.Spf.strictComplexes_pullbackTilde_iff`: the criterion for a general `𝒥`.
* `TauCeti.FormalScheme.Spf.strictComplexes_bot_pullbackTilde_iff`,
  `TauCeti.FormalScheme.Spf.strictComplexes_top_pullbackTilde_iff`: the cases of full support and of
  empty support.

## References

* H. Gillet and C. Soulé, *Intersection theory using Adams operations*, Invent. Math. 90 (1987),
  243–277, Section 1.
* W. Zhang, *Weil representation and arithmetic fundamental lemma*, Ann. of Math. 193 (2021),
  863–978, Appendix B.1.
* A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique I*, Ch. I, 10.10.
-/

public section

universe u

open CategoryTheory HomologicalComplex

namespace TauCeti.FormalScheme.Spf

variable {A : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsAdicRing A]
  [IsNoetherianRing A] {K : CochainComplex (ModuleCat.{u} A) ℤ}

/-- For a complex `K` of modules over a noetherian adic ring `A`, the complex `i^* K~` on `Spf A` is
strict with support in `V(𝒥)` if and only if `K` is bounded with finitely generated projective terms
and the modules `i^* H^n(K)~` are formally supported on `V(𝒥)`. -/
theorem strictComplexes_pullbackTilde_iff {𝒥 : (ofSpf A).IdealSheafData} :
    𝒥.strictComplexes (((pullbackTilde A).mapHomologicalComplex (.up ℤ)).obj K) ↔
      CochainComplex.bounded _ K ∧
        (∀ n, Module.Finite A (K.X n) ∧ Module.Projective A (K.X n)) ∧
          ∀ n, 𝒥.formallySupported ((pullbackTilde A).obj (K.homology n)) := by
  rw [IdealSheafData.strictComplexes_iff, Functor.bounded_mapHomologicalComplex_iff,
    ← homologyIn_iff (c := .up ℤ), homologyIn_mapHomologicalComplex_iff, homologyIn_iff]
  simp only [Functor.mapHomologicalComplex_obj_X, isFiniteLocallyFree_pullbackTilde_obj_iff,
    ObjectProperty.prop_inverseImage_iff]

/-- For a complex `K` of modules over a noetherian adic ring `A`, the complex `i^* K~` on `Spf A` is
strict with full support if and only if `K` is a bounded complex of finitely generated projective
modules. -/
theorem strictComplexes_bot_pullbackTilde_iff :
    (⊥ : (ofSpf A).IdealSheafData).strictComplexes
        (((pullbackTilde A).mapHomologicalComplex (.up ℤ)).obj K) ↔
      CochainComplex.bounded _ K ∧
        ∀ n, Module.Finite A (K.X n) ∧ Module.Projective A (K.X n) := by
  simp only [IdealSheafData.strictComplexes_bot_iff, Functor.bounded_mapHomologicalComplex_iff,
    Functor.mapHomologicalComplex_obj_X, isFiniteLocallyFree_pullbackTilde_obj_iff]

/-- For a complex `K` of modules over a noetherian adic ring `A`, the complex `i^* K~` on `Spf A` is
strict with empty support if and only if `K` is an acyclic bounded complex of finitely generated
projective modules. -/
theorem strictComplexes_top_pullbackTilde_iff :
    (⊤ : (ofSpf A).IdealSheafData).strictComplexes
        (((pullbackTilde A).mapHomologicalComplex (.up ℤ)).obj K) ↔
      CochainComplex.bounded _ K ∧
        (∀ n, Module.Finite A (K.X n) ∧ Module.Projective A (K.X n)) ∧ K.Acyclic := by
  simp only [IdealSheafData.strictComplexes_top_iff, Functor.bounded_mapHomologicalComplex_iff,
    Functor.mapHomologicalComplex_obj_X, isFiniteLocallyFree_pullbackTilde_obj_iff,
    Functor.mapHomologicalComplex_obj_acyclic_iff]

end TauCeti.FormalScheme.Spf
