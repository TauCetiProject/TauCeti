/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Support.Adjunction
public import TauCeti.AlgebraicGeometry.Cohomology.Support.DerivedGlobalSections
public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Comp.SpectralSequenceAbutment

/-!
# The local-to-global spectral sequence of cohomology with supports

Let `X` be a scheme over a commutative ring `R`, `Z` a closed subset of `X` and `M` a sheaf of
`𝒪_X`-modules. The functor `Γ_Z(X, -)` of global sections supported in `Z` is the composite of the
functor `H_Z` of sections supported in `Z` (`Scheme.Modules.supportedSubsheafFunctor`) with global
sections. This gives the *local-to-global spectral sequence*

`E₂^{p,q} = Hᵖ(X, 𝓗^q_Z(M)) ⇒ H^{p+q}_Z(X, M)`

(Stacks, Section 20.21 (0A39); Grothendieck, *Local cohomology*, Proposition 1.4), from the local
cohomology sheaves `𝓗^q_Z(M) = R^q H_Z(M)` (`Scheme.Modules.localCohomologySheaf`) to cohomology
with supports. As in `TauCeti.AlgebraicGeometry.Cohomology.Support.Sheaf`, the sheaves
`𝓗^q_Z(M)` are kept as `𝒪_X`-modules supported in `Z`, so their cohomology is taken on `X`.

It is the spectral sequence of a composite of right derived functors
(`CategoryTheory.Functor.rightDerivedCompSpectralSequence`), for `H_Z` followed by the global
sections `Γ_R(X, -)` over `R`. It is first quadrant and strongly converges to the filtration of its
abutment defined by the truncations of `RH_Z(M)`. Its page-two terms are the cohomology modules
`Hᵖ(X, 𝓗^q_Z(M))` over `R`, because the right derived functors of `Γ_R(X, -)` are sheaf cohomology
(`Scheme.Modules.rightDerivedGlobalSectionsBaseFunctorIso`). Its abutment in degree `n` is
`Rⁿ Γ_Z(X, -)(M)`: `H_Z` sends K-injective complexes to K-injective complexes, being right adjoint
to the exact functor `M ↦ M_Z` (`Scheme.Modules.restrictToClosedAdjunction`). By
`Scheme.Modules.cohomologyWithSupportRightDerivedAddEquiv` this is `H^n_Z(X, M)`.

More generally, for a complex `K` in the derived category `D(𝒪_X)` there is the local-to-global
spectral sequence

`E₂^{p,q} = Hᵖ(X, 𝓗^q_Z(K)) ⇒ H^{p+q}(RΓ_Z(X, K))`

(`Scheme.Modules.derivedLocalToGlobalSpectralSequence`), from the cohomology of the local
cohomology sheaves `𝓗^q_Z(K) = Hᵠ(RH_Z(K))` to the cohomology of derived sections with supports
`RΓ_Z(X, -)` (`Scheme.Modules.derivedSectionsWithSupport`). It is the spectral sequence of
`H⁰ ∘ RΓ_R(X, -)` on the truncations of `RH_Z(K)`
(`CategoryTheory.Functor.rightDerivedFunctorCompSpectralSequence`), and its abutment is
`Hⁿ(RΓ(X, RH_Z(K))) ≅ Hⁿ(RΓ_Z(X, K))` (`Scheme.Modules.derivedSectionsWithSupportIso`). For `K`
bounded below it strongly converges; it is first quadrant when `K ≥ 0`, but for `K ≥ a` with
`a < 0` the rows `q` with `a ≤ q < 0` may be nonzero. On a sheaf placed in degree `0` its spectral
object is that of the spectral sequence of the sheaf
(`Scheme.Modules.singleFunctor_comp_derivedLocalToGlobalSpectralObjectFunctor`).

## Main declarations

* `Scheme.Modules.localToGlobalSpectralSequence M Z R`: the spectral sequence, with
  `Scheme.Modules.localToGlobalSpectralSequenceStrongConvergence`.
* `Scheme.Modules.localToGlobalSpectralSequenceSecondPageXIso`: `E₂^{p,q} ≅ Hᵖ(X, 𝓗^q_Z(M))`,
  natural in `M`.
* `Scheme.Modules.localToGlobalAbutmentIso`: the abutment in degree `n` is `Rⁿ Γ_Z(X, -)(M)`,
  naturally in `M`.
* `Scheme.Modules.localToGlobalAbutmentAddEquiv`: the abutment in degree `n` is `H^n_Z(X, M)`,
  naturally in `M`.
* `Scheme.Modules.derivedLocalToGlobalSpectralSequence Z R K`: the spectral sequence of a complex
  `K`, with `Scheme.Modules.derivedLocalToGlobalSpectralSequenceStrongConvergence` for `K ≥ a`.
* `Scheme.Modules.derivedLocalToGlobalSpectralSequenceSecondPageXIso`:
  `E₂^{p,q} ≅ Hᵖ(X, Hᵠ(RH_Z(K)))`, natural in `K`.
* `Scheme.Modules.derivedLocalToGlobalAbutmentIso`: the abutment in degree `n` is
  `Hⁿ(RΓ_Z(X, K))`, naturally in `K`.

## References

* [Stacks Project, Section 20.21 (Tag 0A39)](https://stacks.math.columbia.edu/tag/0A39)
* A. Grothendieck, *Local cohomology*, Lecture Notes in Mathematics 41, Proposition 1.4.
* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994,
  Section 5.7, for the hypercohomology spectral sequence of a bounded below complex.
-/

public section

noncomputable section

open CategoryTheory Limits TopologicalSpace DerivedCategory Abelian.SpectralObject
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe w w' u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (M : X.Modules) (Z : Closeds X) (R : Type u) [CommRing R]
  [X.Over (Spec (.of R))] [HasDerivedCategory.{w} X.Modules]
  [HasDerivedCategory.{w'} (ModuleCat.{u} R)]

/-- The spectral object of the local-to-global spectral sequence, functorial in the
`𝒪_X`-module: `Γ_R(X, -)` derived on the truncations of `RH_Z(M)`. -/
abbrev localToGlobalSpectralObjectFunctor :
    X.Modules ⥤ Abelian.SpectralObject (ModuleCat.{u} R) EInt :=
  (supportedSubsheafFunctor Z).rightDerivedCompSpectralObjectFunctor (globalSectionsBaseFunctor R X)

/-- **The local-to-global spectral sequence** `Hᵖ(X, 𝓗^q_Z(M)) ⇒ H^{p+q}_Z(X, M)` of cohomology
with supports in a closed subset `Z`, as a first-quadrant spectral sequence of `R`-modules. Its
page-two terms are given by `Scheme.Modules.localToGlobalSpectralSequenceSecondPageXIso` and its
abutment by `Scheme.Modules.localToGlobalAbutmentAddEquiv`. -/
abbrev localToGlobalSpectralSequence :=
  (supportedSubsheafFunctor Z).rightDerivedCompSpectralSequence (globalSectionsBaseFunctor R X) M

/-- The local-to-global spectral sequence strongly converges in every total degree to the finite
filtration of its abutment defined by the truncations of `RH_Z(M)`. -/
def localToGlobalSpectralSequenceStrongConvergence :
    (M.localToGlobalSpectralSequence Z R).StrongConvergence
      (TauCeti.BidegreeAssignment.cohomological 2) Set.univ
      ((localToGlobalSpectralObjectFunctor Z R).obj M).filteredAbutment :=
  (supportedSubsheafFunctor Z).rightDerivedCompSpectralSequenceStrongConvergence
    (globalSectionsBaseFunctor R X) M

/-- The degree `p, q` term on page `2` of the local-to-global spectral sequence is the cohomology
`Hᵖ(X, 𝓗^q_Z(M))` of the local cohomology sheaf `𝓗^q_Z(M)`, as an `R`-module. -/
def localToGlobalSpectralSequenceSecondPageXIso (p q : ℕ) :
    ((M.localToGlobalSpectralSequence Z R).page 2).X (p, q) ≅
      (integerCoherentCohomologyFunctor R X p).obj (M.localCohomologySheaf Z q) :=
  (supportedSubsheafFunctor Z).rightDerivedCompSpectralSequenceSecondPageXIso _ M p q ≪≫
    (rightDerivedGlobalSectionsBaseFunctorIso R X p).app _

/-- The page-two identification of the local-to-global spectral sequence is the page-two
identification `E₂^{p,q} ≅ Rᵖ Γ_R(X, -)(R^q H_Z(M))` of the composite spectral sequence, followed
by the identification of `Rᵖ Γ_R(X, -)` with sheaf cohomology. -/
lemma localToGlobalSpectralSequenceSecondPageXIso_hom (p q : ℕ) :
    (M.localToGlobalSpectralSequenceSecondPageXIso Z R p q).hom =
      ((supportedSubsheafFunctor Z).rightDerivedCompSpectralSequenceSecondPageXIso
          (globalSectionsBaseFunctor R X) M p q).hom ≫
        (rightDerivedGlobalSectionsBaseFunctorIso R X p).hom.app _ :=
  (rfl)

variable {M} in
/-- The page-two identification of the local-to-global spectral sequence is natural in the
`𝒪_X`-module. -/
@[reassoc]
lemma localToGlobalSpectralSequenceSecondPageXIso_hom_naturality {N : X.Modules} (f : M ⟶ N)
    (p q : ℕ) :
    spectralSequencePageXMap coreE₂Cohomological
        ((localToGlobalSpectralObjectFunctor Z R).map f) 2 le_rfl (p, q) ≫
        (N.localToGlobalSpectralSequenceSecondPageXIso Z R p q).hom =
      (M.localToGlobalSpectralSequenceSecondPageXIso Z R p q).hom ≫
        (integerCoherentCohomologyFunctor R X p).map
          (((supportedSubsheafFunctor Z).rightDerived q).map f) := by
  have h := Functor.rightDerivedCompSpectralSequenceSecondPageXIso_hom_naturality
    (supportedSubsheafFunctor Z) (globalSectionsBaseFunctor R X) f p q
  simp only [localToGlobalSpectralSequenceSecondPageXIso, Iso.trans_hom, Iso.app_hom,
    Category.assoc, ← NatTrans.naturality]
  exact (reassoc_of% h) _

/-- The abutment in degree `n` of the local-to-global spectral sequence is the `n`-th right
derived functor `Rⁿ Γ_Z(X, -)(M)` of global sections supported in `Z`. -/
def localToGlobalAbutmentIso (n : ℕ) :
    ((localToGlobalSpectralObjectFunctor Z R).obj M).abutment n ≅
      ((sectionsWithSupportBaseFunctor R Z).rightDerived n).obj M :=
  (supportedSubsheafFunctor Z).rightDerivedCompSpectralObjectAbutmentIsoOfAdjunction _
    (restrictToClosedAdjunction Z) M n

/-- The abutment identification of the local-to-global spectral sequence is the identification of
the abutment of the composite spectral sequence with `Rⁿ(Γ_R(X, -) ∘ H_Z)(M)`
(`rightDerivedCompHomologyIso`), which applies because `H_Z` is a right adjoint
(`Scheme.Modules.restrictToClosedAdjunction`). -/
lemma localToGlobalAbutmentIso_hom (n : ℕ) :
    (M.localToGlobalAbutmentIso Z R n).hom =
      (TStructure.t.abutmentMapHomologicalFunctorSpectralObjectIso
          ((globalSectionsBaseFunctor R X).rightDerivedFunctor ⋙ homologyFunctor _ 0)
          ((supportedSubsheafFunctor Z).rightDerivedFunctor.obj ((singleFunctor _ 0).obj M))
          n).hom ≫
        ((supportedSubsheafFunctor Z).rightDerivedCompHomologyIso (globalSectionsBaseFunctor R X)
          (fun I _ ↦ CochainComplex.isKInjective_map_of_adjunction (restrictToClosedAdjunction Z) I)
          n).inv.app M := by
  rw [localToGlobalAbutmentIso, Functor.rightDerivedCompSpectralObjectAbutmentIsoOfAdjunction_eq,
    Functor.rightDerivedCompSpectralObjectAbutmentIso_hom]

variable {M} in
/-- The identification of the abutment of the local-to-global spectral sequence with
`Rⁿ Γ_Z(X, -)(M)` is natural in the `𝒪_X`-module. -/
@[reassoc]
lemma localToGlobalAbutmentIso_hom_naturality {N : X.Modules} (f : M ⟶ N) (n : ℕ) :
    (((localToGlobalSpectralObjectFunctor Z R).map f).hom (n : ℤ)).app
        (ComposableArrows.mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤))) ≫
      (N.localToGlobalAbutmentIso Z R n).hom =
    (M.localToGlobalAbutmentIso Z R n).hom ≫
      ((sectionsWithSupportBaseFunctor R Z).rightDerived n).map f := by
  simp only [localToGlobalAbutmentIso,
    Functor.rightDerivedCompSpectralObjectAbutmentIsoOfAdjunction_eq]
  exact Functor.rightDerivedCompSpectralObjectAbutmentIso_hom_naturality
    (supportedSubsheafFunctor Z) _ _ f n

/-- The abutment in degree `n` of the local-to-global spectral sequence is the cohomology
`H^n_Z(X, M)` of `M` with supports in `Z`. -/
def localToGlobalAbutmentAddEquiv (n : ℕ) :
    ((localToGlobalSpectralObjectFunctor Z R).obj M).abutment n ≃+
      M.cohomologyWithSupport Z ⊤ n :=
  (M.localToGlobalAbutmentIso Z R n).toLinearEquiv.toAddEquiv.trans
    (M.cohomologyWithSupportRightDerivedAddEquiv R Z n).symm

/-- The abutment identification with `H^n_Z(X, M)` is `Scheme.Modules.localToGlobalAbutmentIso`
followed by the inverse of `Scheme.Modules.cohomologyWithSupportRightDerivedAddEquiv`. -/
lemma localToGlobalAbutmentAddEquiv_apply (n : ℕ)
    (x : ((localToGlobalSpectralObjectFunctor Z R).obj M).abutment n) :
    M.localToGlobalAbutmentAddEquiv Z R n x =
      (M.cohomologyWithSupportRightDerivedAddEquiv R Z n).symm
        ((M.localToGlobalAbutmentIso Z R n).hom x) :=
  (rfl)

variable {M} in
/-- The identification of the abutment of the local-to-global spectral sequence with `H^n_Z(X, M)`
is natural in the `𝒪_X`-module. -/
lemma localToGlobalAbutmentAddEquiv_naturality {N : X.Modules} (f : M ⟶ N) (n : ℕ)
    (x : ((localToGlobalSpectralObjectFunctor Z R).obj M).abutment n) :
    N.localToGlobalAbutmentAddEquiv Z R n
        ((((localToGlobalSpectralObjectFunctor Z R).map f).hom (n : ℤ)).app
          (ComposableArrows.mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤))) x) =
      cohomologyWithSupportMap Z ⊤ f n (M.localToGlobalAbutmentAddEquiv Z R n x) := by
  simp only [localToGlobalAbutmentAddEquiv, AddEquiv.trans_apply, AddEquiv.symm_apply_eq,
    LinearEquiv.coe_toAddEquiv,
    cohomologyWithSupportRightDerivedAddEquiv_cohomologyWithSupportMap, AddEquiv.apply_symm_apply]
  exact ConcreteCategory.congr_hom (localToGlobalAbutmentIso_hom_naturality Z R f n) x

/-! ### The local-to-global spectral sequence of a complex -/

section Complex

variable (K : DerivedCategory X.Modules)

/-- The spectral object of the local-to-global spectral sequence of a complex, functorial in
`K ∈ D(𝒪_X)`: `H⁰ ∘ RΓ_R(X, -)` on the truncations of `RH_Z(K)`. On a sheaf placed in degree `0`
it is `Scheme.Modules.localToGlobalSpectralObjectFunctor`
(`Scheme.Modules.singleFunctor_comp_derivedLocalToGlobalSpectralObjectFunctor`). -/
abbrev derivedLocalToGlobalSpectralObjectFunctor :
    DerivedCategory X.Modules ⥤ Abelian.SpectralObject (ModuleCat.{u} R) EInt :=
  (supportedSubsheafFunctor Z).rightDerivedFunctorCompSpectralObjectFunctor
    (globalSectionsBaseFunctor R X)

/-- On a sheaf placed in degree `0`, the local-to-global spectral object of a complex is that of
the sheaf. -/
lemma singleFunctor_comp_derivedLocalToGlobalSpectralObjectFunctor :
    singleFunctor X.Modules 0 ⋙ derivedLocalToGlobalSpectralObjectFunctor Z R =
      localToGlobalSpectralObjectFunctor Z R :=
  (rfl)

/-- **The local-to-global spectral sequence of a complex** `K ∈ D(𝒪_X)`,
`Hᵖ(X, 𝓗^q_Z(K)) ⇒ H^{p+q}(RΓ_Z(X, K))`, where `𝓗^q_Z(K) = Hᵠ(RH_Z(K))` are the local cohomology
sheaves of `K`, as a spectral sequence of `R`-modules. Its page-two terms are given by
`Scheme.Modules.derivedLocalToGlobalSpectralSequenceSecondPageXIso` and its abutment by
`Scheme.Modules.derivedLocalToGlobalAbutmentIso`; it converges for `K` bounded below
(`Scheme.Modules.derivedLocalToGlobalSpectralSequenceStrongConvergence`). -/
abbrev derivedLocalToGlobalSpectralSequence :=
  (supportedSubsheafFunctor Z).rightDerivedFunctorCompSpectralSequence
    (globalSectionsBaseFunctor R X) K

/-- For `K ≥ a`, the local-to-global spectral sequence of `K` strongly converges in every total
degree to the finite filtration of its abutment defined by the truncations of `RH_Z(K)`. -/
def derivedLocalToGlobalSpectralSequenceStrongConvergence (a : ℤ) [K.IsGE a] :
    (derivedLocalToGlobalSpectralSequence Z R K).StrongConvergence
      (TauCeti.BidegreeAssignment.cohomological 2) Set.univ
      ((derivedLocalToGlobalSpectralObjectFunctor Z R).obj K).filteredAbutment :=
  (supportedSubsheafFunctor Z).rightDerivedFunctorCompSpectralSequenceStrongConvergence
    (globalSectionsBaseFunctor R X) K a

/-- The comparison `E_∞^{p,q} ≅ gr^p` of `derivedLocalToGlobalSpectralSequenceStrongConvergence` is
the limit-page identification of any convergence bounds in total degree `p + q`; in particular it
does not depend on the lower bound `a` of `K`. -/
theorem derivedLocalToGlobalSpectralSequenceStrongConvergence_comparison (a : ℤ) [K.IsGE a]
    (pq : ℤ × ℤ) {a' b' : ℤ}
    (hab : ((derivedLocalToGlobalSpectralObjectFunctor Z R).obj K).HasConvergenceBounds
      (pq.1 + pq.2) a' b') :
    (derivedLocalToGlobalSpectralSequenceStrongConvergence Z R K a).comparison pq
        (Set.mem_univ _) =
      hab.limitPageIsoGr pq rfl :=
  (supportedSubsheafFunctor Z).rightDerivedFunctorCompSpectralSequenceStrongConvergence_comparison
    (globalSectionsBaseFunctor R X) K a pq hab

/-- The degree `p, q` term on page `2` of the local-to-global spectral sequence of a complex `K`
is the cohomology `Hᵖ(X, 𝓗^q_Z(K))` of the local cohomology sheaf `𝓗^q_Z(K) = Hᵠ(RH_Z(K))`, as an
`R`-module. The terms with `p < 0` vanish
(`TStructure.isZero_mapHomologicalFunctor_spectralObject_spectralSequence_page_two_X_of_add_le`). -/
def derivedLocalToGlobalSpectralSequenceSecondPageXIso (p : ℕ) (q : ℤ) :
    ((derivedLocalToGlobalSpectralSequence Z R K).page 2).X (p, q) ≅
      (integerCoherentCohomologyFunctor R X p).obj
        ((homologyFunctor X.Modules q).obj
          ((supportedSubsheafFunctor Z).rightDerivedFunctor.obj K)) :=
  (globalSectionsBaseFunctor R X).rightHyperderivedSpectralSequenceSecondPageXIso
      ((supportedSubsheafFunctor Z).rightDerivedFunctor.obj K) p q ≪≫
    (rightDerivedGlobalSectionsBaseFunctorIso R X p).app _

/-- The page-two identification of the local-to-global spectral sequence of a complex is the
page-two identification `E₂^{p,q} ≅ Rᵖ Γ_R(X, -)(Hᵠ(RH_Z(K)))` of the hypercohomology spectral
sequence of `Γ_R(X, -)` on `RH_Z(K)`, followed by the identification of `Rᵖ Γ_R(X, -)` with sheaf
cohomology. -/
lemma derivedLocalToGlobalSpectralSequenceSecondPageXIso_hom (p : ℕ) (q : ℤ) :
    (derivedLocalToGlobalSpectralSequenceSecondPageXIso Z R K p q).hom =
      ((globalSectionsBaseFunctor R X).rightHyperderivedSpectralSequenceSecondPageXIso
          ((supportedSubsheafFunctor Z).rightDerivedFunctor.obj K) p q).hom ≫
        (rightDerivedGlobalSectionsBaseFunctorIso R X p).hom.app _ :=
  (rfl)

variable {K} in
/-- The page-two identification of the local-to-global spectral sequence of a complex is natural
in the complex. -/
@[reassoc]
lemma derivedLocalToGlobalSpectralSequenceSecondPageXIso_hom_naturality
    {L : DerivedCategory X.Modules} (f : K ⟶ L) (p : ℕ) (q : ℤ) :
    spectralSequencePageXMap coreE₂Cohomological
        ((derivedLocalToGlobalSpectralObjectFunctor Z R).map f) 2 le_rfl (p, q) ≫
        (derivedLocalToGlobalSpectralSequenceSecondPageXIso Z R L p q).hom =
      (derivedLocalToGlobalSpectralSequenceSecondPageXIso Z R K p q).hom ≫
        (integerCoherentCohomologyFunctor R X p).map
          ((homologyFunctor X.Modules q).map
            ((supportedSubsheafFunctor Z).rightDerivedFunctor.map f)) := by
  have h := Functor.rightHyperderivedSpectralSequenceSecondPageXIso_hom_naturality
    (globalSectionsBaseFunctor R X) ((supportedSubsheafFunctor Z).rightDerivedFunctor.map f) p q
  simp only [derivedLocalToGlobalSpectralSequenceSecondPageXIso_hom, Category.assoc,
    ← NatTrans.naturality]
  exact (reassoc_of% h) _

/-- The abutment in degree `n` of the local-to-global spectral sequence of a complex `K` is the
cohomology `Hⁿ(RΓ_Z(X, K))` of derived sections with supports in `Z`. For a sheaf `M` placed in
degree `0` this is `H^n_Z(X, M)` (`Scheme.Modules.derivedSectionsWithSupportHomologyAddEquiv`). -/
def derivedLocalToGlobalAbutmentIso (n : ℤ) :
    ((derivedLocalToGlobalSpectralObjectFunctor Z R).obj K).abutment n ≅
      (homologyFunctor (ModuleCat.{u} R) n).obj ((derivedSectionsWithSupport R Z).obj K) :=
  (supportedSubsheafFunctor Z).rightDerivedFunctorCompSpectralObjectAbutmentIso _
    (fun I _ ↦ CochainComplex.isKInjective_map_of_adjunction (restrictToClosedAdjunction Z) I) K n

/-- The abutment identification of the local-to-global spectral sequence of a complex is the
identification of the abutment of the truncation spectral object of `RH_Z(K)` with
`Hⁿ(RΓ(X, RH_Z(K)))`, followed by the cohomology of the inverse of
`RΓ_Z(X, K) ≅ RΓ(X, RH_Z(K))` (`Scheme.Modules.derivedSectionsWithSupportIso`). -/
lemma derivedLocalToGlobalAbutmentIso_hom (n : ℤ) :
    (derivedLocalToGlobalAbutmentIso Z R K n).hom =
      (TStructure.t.abutmentMapHomologicalFunctorSpectralObjectIso
          ((globalSectionsBaseFunctor R X).rightDerivedFunctor ⋙ homologyFunctor _ 0)
          ((supportedSubsheafFunctor Z).rightDerivedFunctor.obj K) n).hom ≫
        (homologyFunctor (ModuleCat.{u} R) n).map
          ((derivedSectionsWithSupportIso R Z).inv.app K) := by
  rw [derivedLocalToGlobalAbutmentIso, Functor.rightDerivedFunctorCompSpectralObjectAbutmentIso_hom,
    derivedSectionsWithSupportIso_eq, Functor.rightDerivedFunctorCompIsoOfAdjunction_eq]

variable {K} in
/-- The identification of the abutment of the local-to-global spectral sequence of a complex with
`Hⁿ(RΓ_Z(X, K))` is natural in the complex. -/
@[reassoc]
lemma derivedLocalToGlobalAbutmentIso_hom_naturality {L : DerivedCategory X.Modules} (f : K ⟶ L)
    (n : ℤ) :
    (((derivedLocalToGlobalSpectralObjectFunctor Z R).map f).hom n).app
        (ComposableArrows.mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤))) ≫
      (derivedLocalToGlobalAbutmentIso Z R L n).hom =
    (derivedLocalToGlobalAbutmentIso Z R K n).hom ≫
      (homologyFunctor (ModuleCat.{u} R) n).map ((derivedSectionsWithSupport R Z).map f) :=
  Functor.rightDerivedFunctorCompSpectralObjectAbutmentIso_hom_naturality
    (supportedSubsheafFunctor Z) _ _ f n

end Complex

end AlgebraicGeometry.Scheme.Modules
