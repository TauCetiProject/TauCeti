/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Derived.DQCoh.Basic
public import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Abelian

import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Basic
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Instances

/-!
# Complexes with coherent cohomology

Let `X` be a scheme. This file defines the full subcategories of the derived category `D(𝒪_X)` of
all `𝒪_X`-modules given by finiteness and boundedness conditions on cohomology sheaves:

* `TauCeti.AlgebraicGeometry.Coherent.DCoh X`, written `D_Coh(𝒪_X)`: the complexes all of whose
  cohomology sheaves are finitely presented. On a locally Noetherian scheme the finitely presented
  `𝒪_X`-modules are the coherent ones, the quasi-coherent modules of finite type.
* `TauCeti.AlgebraicGeometry.Coherent.DQCohPlus X`, written `D⁺_QCoh(𝒪_X)`: the complexes with
  quasi-coherent cohomology sheaves that vanish in all sufficiently negative degrees.
* `TauCeti.AlgebraicGeometry.Coherent.DCohBounded X`, written `D^b_Coh(𝒪_X)`: the complexes with
  coherent cohomology sheaves, only finitely many of them nonzero.

On a locally Noetherian scheme, coherent `𝒪_X`-modules form a weak Serre subcategory of all
`𝒪_X`-modules: they are closed under kernels, cokernels and extensions
(`AlgebraicGeometry.Scheme.Modules.isFinitePresentation`). Hence `D_Coh(𝒪_X)` is a triangulated
subcategory of `D(𝒪_X)` with an induced t-structure, and `D^b_Coh(𝒪_X)` is a triangulated
subcategory; `D⁺_QCoh(𝒪_X)` is a triangulated subcategory on every scheme.

## Main results

* `DCoh.mem_iff`: membership in `D_Coh(𝒪_X)` is finite presentation of all cohomology sheaves.
* `DCoh.isTriangulated`, `DCoh.tStructure`: on a locally Noetherian scheme, `D_Coh(𝒪_X)` is a
  triangulated subcategory, and the standard t-structure of `D(𝒪_X)` induces one on it.
* `DCoh.le_DQCoh`: complexes with coherent cohomology have quasi-coherent cohomology.
* `DCoh.singleFunctor_obj_mem_iff`: a module sheaf placed in one degree lies in `D_Coh(𝒪_X)` if and
  only if it is finitely presented.
* `DCoh.restrict`, `DCoh.mem_iff_of_iSup_eq_top`: derived restriction along an open immersion
  preserves `D_Coh`, and membership in `D_Coh(𝒪_X)` is local on `X`.
* `DCoh.mapDerivedCategory_tildeFunctor_obj_iff`: for a commutative ring `A` and `M ∈ D(A)`, the
  complex `M~` lies in `D_Coh(𝒪_{Spec A})` if and only if every cohomology module of `M` is
  finitely presented; over a Noetherian ring, finitely generated.
* `DQCohPlus.isTriangulated`, `DCohBounded.isTriangulated`: the bounded variants are triangulated
  subcategories, and `DCohBounded.le_DQCohPlus`: `D^b_Coh(𝒪_X) ⊆ D⁺_QCoh(𝒪_X)`.
* `DCohBounded.mapDerivedCategory_tildeFunctor_obj_iff`: `M~` lies in `D^b_Coh(𝒪_{Spec A})` if and
  only if `M` is bounded with finitely presented cohomology modules.

## References

* [Stacks: Section 36.3](https://stacks.math.columbia.edu/tag/06YZ), complexes with quasi-coherent
  cohomology.
* [Stacks: Section 30.9](https://stacks.math.columbia.edu/tag/01XY), coherent sheaves on locally
  Noetherian schemes, which form a weak Serre subcategory of all `𝒪_X`-modules.
* The Stacks project, chapter Derived Categories: the triangulated subcategory `D_B(A)` of
  complexes with cohomology in a weak Serre subcategory `B` of an abelian category `A`.
-/

public section

open CategoryTheory Limits DerivedCategory

namespace TauCeti.AlgebraicGeometry.Coherent

open _root_.AlgebraicGeometry

universe w w' u

section DCoh

variable (X : Scheme.{u}) [HasDerivedCategory.{w} X.Modules]

/-- `D_Coh(𝒪_X)`: the objects of the derived category of `𝒪_X`-modules all of whose cohomology
sheaves are finitely presented. On a locally Noetherian scheme these are the coherent
`𝒪_X`-modules. -/
def DCoh : ObjectProperty (DerivedCategory X.Modules) :=
  homologyIn (Scheme.Modules.isFinitePresentation X)

variable {X} in
/-- An object of `D(𝒪_X)` lies in `D_Coh(𝒪_X)` if and only if all its cohomology sheaves are
finitely presented. -/
theorem DCoh.mem_iff {K : DerivedCategory X.Modules} :
    DCoh X K ↔ ∀ n : ℤ, ((homologyFunctor X.Modules n).obj K).IsFinitePresentation :=
  homologyIn_iff K

/-- Membership in `D_Coh(𝒪_X)` is invariant under isomorphism in `D(𝒪_X)`. -/
instance : (DCoh X).IsClosedUnderIsomorphisms :=
  inferInstanceAs (homologyIn (Scheme.Modules.isFinitePresentation X)).IsClosedUnderIsomorphisms

/-- Complexes with coherent cohomology have quasi-coherent cohomology:
`D_Coh(𝒪_X) ⊆ D_QCoh(𝒪_X)`. -/
theorem DCoh.le_DQCoh : DCoh X ≤ DQCoh X := fun _ hK ↦
  DQCoh.mem_iff.2 fun n ↦
    have := DCoh.mem_iff.1 hK n
    Scheme.Modules.isQuasicoherent_of_isFinitePresentation _

/-- On a locally Noetherian scheme, `D_Coh(𝒪_X)` is a triangulated subcategory of `D(𝒪_X)`: it
contains zero and is closed under shifts and extensions, hence under cones, since coherent
`𝒪_X`-modules form a weak Serre subcategory. -/
instance DCoh.isTriangulated [IsLocallyNoetherian X] : (DCoh X).IsTriangulated :=
  inferInstanceAs (homologyIn (Scheme.Modules.isFinitePresentation X)).IsTriangulated

/-- On a locally Noetherian scheme, `D_Coh(𝒪_X)` is stable under the truncations of the standard
t-structure of `D(𝒪_X)`: the cohomology sheaves of `τ^{≤ n} K` and `τ^{≥ n} K` are those of `K`
in the degrees they keep, and zero in the others. -/
instance DCoh.hasInducedTStructure [IsLocallyNoetherian X] :
    (DCoh X).HasInducedTStructure TStructure.t :=
  hasInducedTStructure_homologyIn (Scheme.Modules.isFinitePresentation X)

/-- The standard t-structure on `D_Coh(𝒪_X)` for a locally Noetherian scheme `X`, induced by the
standard t-structure of `D(𝒪_X)`: an object lies in degrees `≤ n` (resp. `≥ n`) when its
cohomology sheaves vanish in degrees `> n` (resp. `< n`). -/
noncomputable abbrev DCoh.tStructure [IsLocallyNoetherian X] :
    Triangulated.TStructure (DCoh X).FullSubcategory :=
  (DCoh X).tStructure TStructure.t

variable {X} in
/-- A sheaf of modules placed in one degree lies in `D_Coh(𝒪_X)` if and only if it is finitely
presented; for instance `𝒪_X[0] ∈ D_Coh(𝒪_X)`. -/
@[simp]
theorem DCoh.singleFunctor_obj_mem_iff (F : X.Modules) (n : ℤ) :
    DCoh X ((singleFunctor X.Modules n).obj F) ↔ F.IsFinitePresentation :=
  homologyIn_singleFunctor_obj_iff (P := Scheme.Modules.isFinitePresentation X) F n

end DCoh

section Restriction

variable {X U : Scheme.{u}} [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w'} U.Modules]

/-- Derived restriction along an open immersion `f : U ⟶ X`, the functor `D(𝒪_X) ⥤ D(𝒪_U)` induced
by the exact restriction functor, sends `D_Coh(𝒪_X)` into `D_Coh(𝒪_U)`. -/
theorem DCoh.restrict (f : U ⟶ X) [IsOpenImmersion f] {K : DerivedCategory X.Modules}
    (hK : DCoh X K) : DCoh U ((Scheme.Modules.restrictFunctor f).mapDerivedCategory.obj K) :=
  homologyIn_mapDerivedCategory_obj (P := Scheme.Modules.isFinitePresentation X)
    (P' := Scheme.Modules.isFinitePresentation U) _
    (fun F (_ : F.IsFinitePresentation) ↦
      inferInstanceAs ((Scheme.Modules.restrictFunctor f).obj F).IsFinitePresentation) hK

end Restriction

/-- Membership in `D_Coh(𝒪_X)` is local on `X`: for opens `U i` covering `X`, an object of
`D(𝒪_X)` lies in `D_Coh(𝒪_X)` if and only if each of its restrictions to the `U i` lies in
`D_Coh(𝒪_{U i})`. -/
theorem DCoh.mem_iff_of_iSup_eq_top {X : Scheme.{u}} [HasDerivedCategory.{w} X.Modules]
    {ι : Type*} (U : ι → X.Opens) (hU : iSup U = ⊤)
    [∀ i, HasDerivedCategory.{w'} (U i).toScheme.Modules] (K : DerivedCategory X.Modules) :
    DCoh X K ↔ ∀ i,
      DCoh (U i) ((Scheme.Modules.restrictFunctor (U i).ι).mapDerivedCategory.obj K) := by
  refine ⟨fun hK i ↦ DCoh.restrict _ hK, fun hK ↦ DCoh.mem_iff.2 fun n ↦ ?_⟩
  refine Scheme.Modules.isFinitePresentation_of_isFinitePresentation_restrict _ U hU fun i ↦ ?_
  exact (Scheme.Modules.isFinitePresentation _).prop_of_iso
    (((Scheme.Modules.restrictFunctor (U i).ι).mapDerivedCategoryCompHomologyFunctorIso n).app K)
    (DCoh.mem_iff.1 (hK i) n)

/-- For a commutative ring `A` and `M ∈ D(A)`, the image `M~` of `M` under the functor
`D(A) ⥤ D(𝒪_{Spec A})` induced by `M ↦ M~` lies in `D_Coh(𝒪_{Spec A})` if and only if every
cohomology module of `M` is finitely presented. Over a Noetherian ring, this means finitely
generated (`Module.finitePresentation_iff_finite`). -/
theorem DCoh.mapDerivedCategory_tildeFunctor_obj_iff (A : CommRingCat.{u})
    [HasDerivedCategory.{w} (Spec A).Modules] [HasDerivedCategory.{w'} (ModuleCat.{u} A)]
    (M : DerivedCategory (ModuleCat.{u} A)) :
    DCoh (Spec A) ((tilde.functor A).mapDerivedCategory.obj M) ↔
      ∀ n : ℤ, Module.FinitePresentation A ((homologyFunctor (ModuleCat.{u} A) n).obj M) := by
  refine DCoh.mem_iff.trans (forall_congr' fun n ↦ ?_)
  exact ((Scheme.Modules.isFinitePresentation _).prop_iff_of_iso
    (((tilde.functor A).mapDerivedCategoryCompHomologyFunctorIso n).app M)).trans
      (ModuleCat.isFinitePresentation_tilde_iff _)

section Bounded

variable (X : Scheme.{u}) [HasDerivedCategory.{w} X.Modules]

/-- `D⁺_QCoh(𝒪_X)`: the objects of the derived category of `𝒪_X`-modules whose cohomology sheaves
are quasi-coherent and vanish in all sufficiently negative degrees. -/
def DQCohPlus : ObjectProperty (DerivedCategory X.Modules) :=
  DQCoh X ⊓ TStructure.t.plus

variable {X} in
/-- An object of `D(𝒪_X)` lies in `D⁺_QCoh(𝒪_X)` if and only if it lies in `D_QCoh(𝒪_X)` and its
cohomology sheaves vanish in degrees `< n` for some `n`. -/
theorem DQCohPlus.mem_iff {K : DerivedCategory X.Modules} :
    DQCohPlus X K ↔ DQCoh X K ∧ ∃ n : ℤ, K.IsGE n :=
  Iff.rfl

/-- Membership in `D⁺_QCoh(𝒪_X)` is invariant under isomorphism in `D(𝒪_X)`. -/
instance : (DQCohPlus X).IsClosedUnderIsomorphisms :=
  inferInstanceAs (DQCoh X ⊓ TStructure.t.plus).IsClosedUnderIsomorphisms

/-- `D⁺_QCoh(𝒪_X)` is a triangulated subcategory of `D(𝒪_X)`. -/
instance DQCohPlus.isTriangulated : (DQCohPlus X).IsTriangulated :=
  inferInstanceAs (DQCoh X ⊓ TStructure.t.plus).IsTriangulated

/-- `D^b_Coh(𝒪_X)`: the objects of the derived category of `𝒪_X`-modules whose cohomology sheaves
are finitely presented, and nonzero in only finitely many degrees. On a locally Noetherian scheme
these are the bounded complexes with coherent cohomology. -/
def DCohBounded : ObjectProperty (DerivedCategory X.Modules) :=
  DCoh X ⊓ TStructure.t.bounded

variable {X} in
/-- An object of `D(𝒪_X)` lies in `D^b_Coh(𝒪_X)` if and only if it lies in `D_Coh(𝒪_X)` and its
cohomology sheaves vanish outside some interval of degrees. -/
theorem DCohBounded.mem_iff {K : DerivedCategory X.Modules} :
    DCohBounded X K ↔ DCoh X K ∧ (∃ m : ℤ, K.IsGE m) ∧ ∃ n : ℤ, K.IsLE n :=
  Iff.rfl

/-- Membership in `D^b_Coh(𝒪_X)` is invariant under isomorphism in `D(𝒪_X)`. -/
instance : (DCohBounded X).IsClosedUnderIsomorphisms :=
  inferInstanceAs (DCoh X ⊓ TStructure.t.bounded).IsClosedUnderIsomorphisms

/-- On a locally Noetherian scheme, `D^b_Coh(𝒪_X)` is a triangulated subcategory of `D(𝒪_X)`. -/
instance DCohBounded.isTriangulated [IsLocallyNoetherian X] : (DCohBounded X).IsTriangulated :=
  inferInstanceAs (DCoh X ⊓ TStructure.t.bounded).IsTriangulated

/-- `D^b_Coh(𝒪_X) ⊆ D⁺_QCoh(𝒪_X)`. -/
theorem DCohBounded.le_DQCohPlus : DCohBounded X ≤ DQCohPlus X := fun _ ⟨hK, hb, _⟩ ↦
  ⟨DCoh.le_DQCoh X _ hK, hb⟩

variable {X} in
/-- A sheaf of modules placed in one degree lies in `D⁺_QCoh(𝒪_X)` if and only if it is
quasi-coherent. -/
@[simp]
theorem DQCohPlus.singleFunctor_obj_mem_iff (F : X.Modules) (n : ℤ) :
    DQCohPlus X ((singleFunctor X.Modules n).obj F) ↔ F.IsQuasicoherent :=
  ⟨fun h ↦ (DQCoh.singleFunctor_obj_mem_iff F n).1 h.1,
    fun h ↦ ⟨(DQCoh.singleFunctor_obj_mem_iff F n).2 h, n, inferInstance⟩⟩

variable {X} in
/-- A sheaf of modules placed in one degree lies in `D^b_Coh(𝒪_X)` if and only if it is finitely
presented. -/
@[simp]
theorem DCohBounded.singleFunctor_obj_mem_iff (F : X.Modules) (n : ℤ) :
    DCohBounded X ((singleFunctor X.Modules n).obj F) ↔ F.IsFinitePresentation :=
  ⟨fun h ↦ (DCoh.singleFunctor_obj_mem_iff F n).1 h.1,
    fun h ↦ ⟨(DCoh.singleFunctor_obj_mem_iff F n).2 h, ⟨n, inferInstance⟩, n, inferInstance⟩⟩

end Bounded

/-- For a commutative ring `A` and `M ∈ D(A)`, the image `M~` of `M` under the functor
`D(A) ⥤ D(𝒪_{Spec A})` induced by `M ↦ M~` lies in `D^b_Coh(𝒪_{Spec A})` if and only if `M` has
finitely presented cohomology modules, only finitely many of them nonzero. -/
theorem DCohBounded.mapDerivedCategory_tildeFunctor_obj_iff (A : CommRingCat.{u})
    [HasDerivedCategory.{w} (Spec A).Modules] [HasDerivedCategory.{w'} (ModuleCat.{u} A)]
    (M : DerivedCategory (ModuleCat.{u} A)) :
    DCohBounded (Spec A) ((tilde.functor A).mapDerivedCategory.obj M) ↔
      (∀ n : ℤ, Module.FinitePresentation A ((homologyFunctor (ModuleCat.{u} A) n).obj M)) ∧
        (∃ m : ℤ, M.IsGE m) ∧ ∃ n : ℤ, M.IsLE n := by
  simp only [DCohBounded.mem_iff, DCoh.mapDerivedCategory_tildeFunctor_obj_iff,
    Functor.isGE_mapDerivedCategory_obj_iff, Functor.isLE_mapDerivedCategory_obj_iff]

end TauCeti.AlgebraicGeometry.Coherent
