/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import TauCeti.Algebra.Homology.HomologySequenceLemmas
public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.Coefficients
public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.Functoriality
public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.Hom
public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.Pullback
public import TauCeti.AlgebraicTopology.Cohomology.WeakHomotopyEquivalence
public import TauCeti.AlgebraicTopology.LocalCoefficient.Exact

/-!
# Weak homotopy equivalences and cohomology with values in a local system

A weak homotopy equivalence `f : X → Y` induces isomorphisms

`Hⁿ(Y; L) ≅ Hⁿ(X; f*L)`

on singular cohomology with values in any local system `L` of modules over a ring, in every
degree (`ContinuousMap.IsWeakHomotopyEquivalence.isIso_cohomologyPullback`). These are the
cochains that assign to a simplex an element of the fibre of `L` at its initial vertex
(`TauCeti.LocalCoefficientSystem.cochainComplex`), with values in `L` itself and no hypothesis on
its fibres. The same holds for relative cohomology of a map of pairs that is a weak homotopy
equivalence on the ambient spaces and on the subspaces
(`TopPair.isIso_directCohomologyMap_of_isWeakHomotopyEquivalence`). No CW structure is needed. For
homotopy equivalences this is `ContinuousMap.HomotopyEquiv.isIso_cohomologyPullback`, and in
degree zero, where cohomology is the module of flat sections, it is
`TauCeti.LocalCoefficientSystem.isIso_cohomologyPullback_zero`.

The proof is by dimension shifting from the Hom systems `Hom_R(K, M)`, which are local systems
of `R`-modules when `R` is commutative. Over an arbitrary ring, the cochains with values in `L`
are, as abelian groups, the cochains with values in `L` regarded as a local system of abelian
groups, so it suffices to run the argument over `ℤ`.

* **Hom systems.** Cochains with values in `Hom_R(K, M)` are the cochains `Hom(C_*(X; K), M)` on
  the chains twisted by `K` (`TauCeti.LocalCoefficientSystem.cochainComplexHomSystemIso`),
  compatibly with pullback
  (`TauCeti.LocalCoefficientSystem.cochainComplexPullback_comp_cochainComplexHomSystemIso_hom`). A
  weak homotopy equivalence induces a chain homotopy equivalence of twisted chains
  (`ContinuousMap.IsWeakHomotopyEquivalence.isIso_twistedCohomologyMap`), so their cohomology is
  invariant.
* **Embedding into a Hom system.** The module `M = ∏ₓ L(x)` of families of coefficients, one at
  each point, detects every nonzero coefficient, so the evaluation
  `L ⟶ Hom_R(Hom_R(L, M), M)` is a monomorphism
  (`TauCeti.LocalCoefficientSystem.mono_homSystemEval`). Its cokernel `Q` gives a short exact
  sequence `0 → L → I → Q → 0` of local systems with `I` a Hom system.
* **Induction on the degree.** The coefficient long exact sequences of this sequence on `Y` and of
  its pullback on `X` are compared by pullback. If pullback is an isomorphism in degree `n` for
  every local system, the five lemma makes it injective in degree `n + 1` for every local
  system, `Q` included, and then bijective there.

## Main results

* `ContinuousMap.IsWeakHomotopyEquivalence.isIso_cohomologyPullback`,
  `ContinuousMap.IsWeakHomotopyEquivalence.quasiIso_cochainComplexPullback`: a weak homotopy
  equivalence induces isomorphisms on cohomology with values in a local system, and a
  quasi-isomorphism of cochains.
* `TopPair.isIso_directCohomologyMap_of_isWeakHomotopyEquivalence`,
  `TopPair.quasiIso_directCochainComplexMap_of_isWeakHomotopyEquivalence`: the same for relative
  cohomology of a map of pairs which is a weak homotopy equivalence on the ambient spaces and on
  the subspaces.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Proposition 4.21 and
  Section 3.H.
* K. S. Brown, *Cohomology of Groups*, GTM 87, Springer, 1982, Section III.1 (dimension shifting).
-/

public section

noncomputable section

open CategoryTheory Limits

universe u v

namespace TauCeti.LocalCoefficientSystem

section CommRing

variable {R : Type u} [CommRing R]

section HomSystem

variable {X Y : TopCat.{v}} (f : X ⟶ Y) (L : LocalCoefficientSystem.{u, v, v} R Y)
  (M : ModuleCat.{v} R)

/-- **Cohomology with values in a Hom system is invariant under weak homotopy equivalences**: it
is the cohomology of the cochains on twisted chains, which a weak homotopy equivalence turns
into a chain homotopy equivalence. -/
private lemma isIso_cohomologyPullback_homSystem (hf : f.hom.IsWeakHomotopyEquivalence) (n : ℕ) :
    IsIso (cohomologyPullback f (L.homSystem M) n) := by
  have h := (HomologicalComplex.homologyFunctor _ _ n).congr_map
    (cochainComplexPullback_comp_cochainComplexHomSystemIso_hom f L M)
  simp only [HomologicalComplex.homologyFunctor_map, HomologicalComplex.homologyMap_comp] at h
  have : IsIso (twistedCohomologyMap R M f L n) := hf.isIso_twistedCohomologyMap R M L n
  -- After pullback, the coefficient map and the comparison are both isomorphisms.
  let e := HomologicalComplex.homologyMap
      (cochainComplexCoefficientMap (pullbackHomSystemIso f.hom L M).hom) n ≫
    HomologicalComplex.homologyMap (((pullback f.hom).obj L).cochainComplexHomSystemIso M).hom n
  have : IsIso (cohomologyPullback f (L.homSystem M) n ≫ e) := by
    rw [cohomologyPullback_eq, h]
    infer_instance
  exact IsIso.of_isIso_comp_right _ e

end HomSystem

section DimensionShifting

variable {X Y : TopCat.{v}} (f : X ⟶ Y)

/-- Pullback along `f` of the cochains of the terms of a short complex of local systems, as a
morphism of short complexes of cochain complexes. -/
private def cochainComplexPullbackShortComplexHom
    (S : ShortComplex (LocalCoefficientSystem.{u, v, v} R Y)) :
    S.map (cochainComplexFunctor R Y) ⟶
      (S.map (pullback f.hom)).map (cochainComplexFunctor R X) where
  τ₁ := cochainComplexPullback f S.X₁
  τ₂ := cochainComplexPullback f S.X₂
  τ₃ := cochainComplexPullback f S.X₃
  comm₁₂ := (cochainComplexPullback_coefficient_naturality f S.X₁ S.f).symm
  comm₂₃ := (cochainComplexPullback_coefficient_naturality f S.X₂ S.g).symm

private lemma homologyMap_cochainComplexPullbackShortComplexHom_τ₁
    (S : ShortComplex (LocalCoefficientSystem.{u, v, v} R Y)) (n : ℕ) :
    HomologicalComplex.homologyMap (cochainComplexPullbackShortComplexHom f S).τ₁ n =
      cohomologyPullback f S.X₁ n :=
  (cohomologyPullback_eq f S.X₁ n).symm

private lemma homologyMap_cochainComplexPullbackShortComplexHom_τ₂
    (S : ShortComplex (LocalCoefficientSystem.{u, v, v} R Y)) (n : ℕ) :
    HomologicalComplex.homologyMap (cochainComplexPullbackShortComplexHom f S).τ₂ n =
      cohomologyPullback f S.X₂ n :=
  (cohomologyPullback_eq f S.X₂ n).symm

private lemma homologyMap_cochainComplexPullbackShortComplexHom_τ₃
    (S : ShortComplex (LocalCoefficientSystem.{u, v, v} R Y)) (n : ℕ) :
    HomologicalComplex.homologyMap (cochainComplexPullbackShortComplexHom f S).τ₃ n =
      cohomologyPullback f S.X₃ n :=
  (cohomologyPullback_eq f S.X₃ n).symm

/-- The short complex `L → Hom_R(Hom_R(L, M), M) → Q` of evaluation into the double Hom system
with values in `M = ∏ₓ L(x)`, followed by its cokernel. -/
private abbrev homSystemEvalShortComplex (L : LocalCoefficientSystem.{u, v, v} R Y) :
    ShortComplex (LocalCoefficientSystem.{u, v, v} R Y) :=
  ShortComplex.cokernelSequence
    (L.homSystemEval (ModuleCat.of R (∀ y : FundamentalGroupoid Y, L.obj y)))

/-- Evaluation into the double Hom system with values in `∏ₓ L(x)` is injective, since a nonzero
coefficient at `y` is detected by its inclusion at the factor `y`, so its short complex is
short exact. -/
private lemma shortExact_homSystemEvalShortComplex (L : LocalCoefficientSystem.{u, v, v} R Y) :
    (homSystemEvalShortComplex L).ShortExact := by
  classical
  have : Mono (homSystemEvalShortComplex L).f :=
    L.mono_homSystemEval _ fun y a ha ↦
      ⟨ModuleCat.ofHom (LinearMap.single R (fun y ↦ L.obj y) y), by simpa using ha⟩
  exact { exact := ShortComplex.cokernelSequence_exact _ }

variable {f}

/-- **One step of dimension shifting.** If pullback along a weak homotopy equivalence is an
isomorphism on cohomology in the degree before `n` for all local systems, then it is injective in
degree `n` for all local systems. -/
private lemma mono_cohomologyPullback_of_forall (hf : f.hom.IsWeakHomotopyEquivalence) (n : ℕ)
    (h : ∀ i, i + 1 = n → ∀ K : LocalCoefficientSystem.{u, v, v} R Y,
      IsIso (cohomologyPullback f K i))
    (L : LocalCoefficientSystem.{u, v, v} R Y) :
    Mono (cohomologyPullback f L n) := by
  have hS := shortExact_homSystemEvalShortComplex L
  have hI (i : ℕ) : IsIso (cohomologyPullback f (homSystemEvalShortComplex L).X₂ i) :=
    isIso_cohomologyPullback_homSystem f _ _ hf i
  have := HomologicalComplex.HomologySequence.mono_homologyMap_τ₁
    (cochainComplexPullbackShortComplexHom f _) hS.map_cochainComplexFunctor
    (hS.map_pullback f.hom).map_cochainComplexFunctor n
    (fun i _ ↦ by
      rw [homologyMap_cochainComplexPullbackShortComplexHom_τ₂]
      have := hI i
      infer_instance)
    (fun i hi ↦ by
      rw [homologyMap_cochainComplexPullbackShortComplexHom_τ₃]
      have := h i hi (homSystemEvalShortComplex L).X₃
      infer_instance)
    (by
      rw [homologyMap_cochainComplexPullbackShortComplexHom_τ₂]
      have := hI n
      infer_instance)
  rwa [homologyMap_cochainComplexPullbackShortComplexHom_τ₁] at this

/-- If pullback along a weak homotopy equivalence is an isomorphism on cohomology in the degree
before `n` for all local systems, then it is an isomorphism in degree `n` for all local
systems. -/
private lemma isIso_cohomologyPullback_of_forall (hf : f.hom.IsWeakHomotopyEquivalence) (n : ℕ)
    (h : ∀ i, i + 1 = n → ∀ K : LocalCoefficientSystem.{u, v, v} R Y,
      IsIso (cohomologyPullback f K i))
    (L : LocalCoefficientSystem.{u, v, v} R Y) :
    IsIso (cohomologyPullback f L n) := by
  have hS := shortExact_homSystemEvalShortComplex L
  have hI (i : ℕ) : IsIso (cohomologyPullback f (homSystemEvalShortComplex L).X₂ i) :=
    isIso_cohomologyPullback_homSystem f _ _ hf i
  have := HomologicalComplex.HomologySequence.isIso_homologyMap_τ₁
    (cochainComplexPullbackShortComplexHom f _) hS.map_cochainComplexFunctor
    (hS.map_pullback f.hom).map_cochainComplexFunctor n
    (fun i _ ↦ by
      rw [homologyMap_cochainComplexPullbackShortComplexHom_τ₂]
      have := hI i
      infer_instance)
    (fun i hi ↦ by rw [homologyMap_cochainComplexPullbackShortComplexHom_τ₃]; exact h i hi _)
    (by rw [homologyMap_cochainComplexPullbackShortComplexHom_τ₂]; exact hI n)
    (by
      rw [homologyMap_cochainComplexPullbackShortComplexHom_τ₃]
      exact mono_cohomologyPullback_of_forall hf n h _)
  rwa [homologyMap_cochainComplexPullbackShortComplexHom_τ₁] at this

/-- **Dimension shifting.** Over a commutative ring, pullback along a weak homotopy equivalence is
an isomorphism on cohomology with values in a local system in every degree. -/
private lemma isIso_cohomologyPullback_of_commRing (hf : f.hom.IsWeakHomotopyEquivalence) (n : ℕ)
    (L : LocalCoefficientSystem.{u, v, v} R Y) :
    IsIso (cohomologyPullback f L n) := by
  induction n using Nat.strong_induction_on generalizing L with
  | _ n ih =>
    exact isIso_cohomologyPullback_of_forall hf n (fun i hi K ↦ ih i (by omega) K) L

end DimensionShifting

end CommRing

section RestrictScalars

open SimplexCategory
open scoped Simplicial

variable {R : Type u} [Ring R] {X : TopCat.{v}} (L : LocalCoefficientSystem.{u, v, v} R X)

/-- The local system `L` regarded as a local system of abelian groups. -/
private abbrev restrictScalarsInt : LocalCoefficientSystem.{0, v, v} ℤ X :=
  L ⋙ ModuleCat.restrictScalars (algebraMap ℤ R)

/-- Forgetting the `R`-module structure of cochain complexes. -/
private abbrev forgetCochains (R : Type u) [Ring R] :
    CochainComplex (ModuleCat.{v} R) ℕ ⥤ CochainComplex (ModuleCat.{v} ℤ) ℕ :=
  (ModuleCat.restrictScalars (algebraMap ℤ R)).mapHomologicalComplex _

/-- The families of simplex coefficients in `L`, as an abelian group, are the families of simplex
coefficients in `L` regarded as a local system of abelian groups. -/
private def restrictScalarsCochainsAtIso (n : SimplexCategory) :
    (ModuleCat.restrictScalars (algebraMap ℤ R)).obj (cochainsAt L n) ≅
      cochainsAt (restrictScalarsInt L) n :=
  Iso.refl _

/-- In each degree, the cochains with values in `L`, as an abelian group, are the cochains with
values in `L` regarded as a local system of abelian groups. -/
private def forgetCochainsXIso (n : ℕ) :
    ((forgetCochains R).obj L.cochainComplex).X n ≅ (restrictScalarsInt L).cochainComplex.X n :=
  (ModuleCat.restrictScalars (algebraMap ℤ R)).mapIso (cochainComplexXIso L n) ≪≫
    restrictScalarsCochainsAtIso L ⦋n⦌ ≪≫
      (cochainComplexXIso (restrictScalarsInt L) n).symm

/-- `forgetCochainsXIso` keeps the value of a cochain on every simplex. -/
private lemma cochainComplexEval_forgetCochainsXIso_hom (n : ℕ)
    (c : ((forgetCochains R).obj L.cochainComplex).X n) (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    cochainComplexEval (restrictScalarsInt L) n σ ((forgetCochainsXIso L n).hom c) =
      cochainComplexEval L n σ c :=
  (cochainComplexXIso_inv_eval (restrictScalarsInt L) n _ σ).trans <| by
    change (ModuleCat.restrictScalars (algebraMap ℤ R)).map (cochainComplexXIso L n).hom c σ = _
    rw [ModuleCat.restrictScalars.map_apply]
    exact cochainComplexXIso_hom_apply L n c σ

/-- As a complex of abelian groups, the cochains with values in `L` are the cochains with values in
`L` regarded as a local system of abelian groups. -/
private def forgetCochainsIso :
    (forgetCochains R).obj L.cochainComplex ≅ (restrictScalarsInt L).cochainComplex :=
  HomologicalComplex.Hom.isoOfComponents (forgetCochainsXIso L) (by
    rintro n _ rfl
    ext c : 2
    refine cochainComplex_ext _ fun σ ↦ ?_
    rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply,
      cochainComplexEval_forgetCochainsXIso_hom, cochainComplex_d_eval,
      Functor.mapHomologicalComplex_obj_d]
    refine Eq.trans ?_ (cochainComplex_d_eval L n c σ).symm
    simp only [cochainComplexEval_forgetCochainsXIso_hom]
    -- The two sides differ only in the module structures on the fibres.
    rfl)

/-- `forgetCochainsIso` keeps the value of a cochain on every simplex. -/
private lemma cochainComplexEval_forgetCochainsIso_hom_f (n : ℕ)
    (c : ((forgetCochains R).obj L.cochainComplex).X n) (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    cochainComplexEval (restrictScalarsInt L) n σ ((forgetCochainsIso L).hom.f n c) =
      cochainComplexEval L n σ c :=
  cochainComplexEval_forgetCochainsXIso_hom L n c σ

/-- Pulling back `L` regarded as a local system of abelian groups is pulling back `L` and then
regarding it as a local system of abelian groups. -/
private def pullbackRestrictScalarsIntIso {Y : TopCat.{v}} (f : Y ⟶ X) :
    (pullback f.hom).obj (restrictScalarsInt L) ≅ restrictScalarsInt ((pullback f.hom).obj L) :=
  Iso.refl _

/-- Forgetting the `R`-module structure, pullback of cochains with values in `L` is pullback of
cochains with values in `L` regarded as a local system of abelian groups. -/
private lemma forgetCochains_map_cochainComplexPullback {Y : TopCat.{v}} (f : Y ⟶ X) :
    (forgetCochains R).map (cochainComplexPullback f L) =
      (forgetCochainsIso L).hom ≫ cochainComplexPullback f (restrictScalarsInt L) ≫
        cochainComplexCoefficientMap (pullbackRestrictScalarsIntIso L f).hom ≫
          (forgetCochainsIso ((pullback f.hom).obj L)).inv := by
  rw [← Category.assoc, ← Category.assoc, Iso.eq_comp_inv]
  ext n c : 3
  refine cochainComplex_ext _ fun σ ↦ ?_
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
    cochainComplexCoefficientMap_eval]
  rw [cochainComplexEval_forgetCochainsIso_hom_f]
  exact (cochainComplexPullback_eval f L n c σ).trans
    ((cochainComplexEval_forgetCochainsIso_hom_f L n c _).symm.trans
      (cochainComplexPullback_eval f (restrictScalarsInt L) n _ σ).symm)

end RestrictScalars

end TauCeti.LocalCoefficientSystem

namespace ContinuousMap.IsWeakHomotopyEquivalence

open TauCeti TauCeti.LocalCoefficientSystem

variable {R : Type u} [Ring R] {X Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
  {f : C(X, Y)}

/-- A weak homotopy equivalence induces a quasi-isomorphism of singular cochains with values in a
local system. -/
theorem quasiIso_cochainComplexPullback (hf : f.IsWeakHomotopyEquivalence)
    (L : LocalCoefficientSystem.{u, v, v} R (TopCat.of Y)) :
    QuasiIso (cochainComplexPullback (TopCat.ofHom f) L) := by
  -- Run the dimension shift over `ℤ`, where Hom systems are local systems again.
  have := quasiIso_cochainComplexPullback_of_isIso _ _ fun n ↦
    isIso_cohomologyPullback_of_commRing (f := TopCat.ofHom f) hf n (restrictScalarsInt L)
  have : QuasiIso ((forgetCochains R).map (cochainComplexPullback (TopCat.ofHom f) L)) := by
    rw [forgetCochains_map_cochainComplexPullback]
    infer_instance
  exact (HomologicalComplex.quasiIso_map_iff_of_preservesHomology _
    (ModuleCat.restrictScalars (algebraMap ℤ R))).1 this

/-- **A weak homotopy equivalence induces isomorphisms on cohomology with values in a local
system**: for a weak homotopy equivalence `f : X → Y` and a local system `L` on `Y`, the pullback
`Hⁿ(Y; L) ⟶ Hⁿ(X; f*L)` is an isomorphism in every degree. -/
theorem isIso_cohomologyPullback (hf : f.IsWeakHomotopyEquivalence)
    (L : LocalCoefficientSystem.{u, v, v} R (TopCat.of Y)) (n : ℕ) :
    IsIso (cohomologyPullback (TopCat.ofHom f) L n) := by
  have := hf.quasiIso_cochainComplexPullback L
  rw [cohomologyPullback_eq]
  exact (quasiIsoAt_iff_isIso_homologyMap _ n).1 inferInstance

end ContinuousMap.IsWeakHomotopyEquivalence

namespace TopPair

open TauCeti TauCeti.LocalCoefficientSystem

variable {R : Type u} [Ring R] {P Q : TopPair.{v}} (f : P ⟶ Q)
  (L : LocalCoefficientSystem.{u, v, v} R Q.fst)

/-- **A map of pairs which is a weak homotopy equivalence on the ambient spaces and on the
subspaces induces a quasi-isomorphism of relative cochains with values in a local system**. -/
theorem quasiIso_directCochainComplexMap_of_isWeakHomotopyEquivalence
    (hfst : (Hom.fst f).hom.IsWeakHomotopyEquivalence)
    (hsnd : (Hom.snd f).hom.IsWeakHomotopyEquivalence) :
    QuasiIso (directCochainComplexMap f L) :=
  have := hfst.quasiIso_cochainComplexPullback L
  have := hsnd.quasiIso_cochainComplexPullback (Q.subspaceSystem L)
  quasiIso_directCochainComplexMap_of_quasiIso f L

/-- **A map of pairs which is a weak homotopy equivalence on the ambient spaces and on the
subspaces induces isomorphisms on relative cohomology with values in a local system**
`Hⁿ(Y, B; L) ≅ Hⁿ(X, A; f*L)` in every degree. -/
theorem isIso_directCohomologyMap_of_isWeakHomotopyEquivalence
    (hfst : (Hom.fst f).hom.IsWeakHomotopyEquivalence)
    (hsnd : (Hom.snd f).hom.IsWeakHomotopyEquivalence) (n : ℕ) :
    IsIso (directCohomologyMap f L n) :=
  have := quasiIso_directCochainComplexMap_of_isWeakHomotopyEquivalence f L hfst hsnd
  (quasiIsoAt_iff_isIso_homologyMap _ n).1 inferInstance

end TopPair
