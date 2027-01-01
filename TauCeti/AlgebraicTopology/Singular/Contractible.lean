/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.ReducedRelative
public import Mathlib.Topology.Homotopy.Contractible
public import TauCeti.Topology.Category.TopPair
public import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Singular homology of contractible spaces

A contractible space has the singular homology of a point: its homology vanishes in every positive
degree, and its reduced homology vanishes in every degree; so a constant map, which factors through
a point, induces zero in positive degrees (`TauCeti.singularHomologyFunctor_map_const_eq_zero`) and
on reduced homology (`TauCeti.reducedSingularHomologyFunctor_map_const`).
Every map between contractible spaces therefore induces an isomorphism on singular homology
(`TauCeti.isIso_singularHomologyFunctor_map_of_contractibleSpace`). More generally, when `Z` has
the homology of a point, a map `Y ⟶ Z` is a homology isomorphism exactly when `Y` has the homology
of a point (`TauCeti.isIso_singularHomologyMap_isTerminalPUnit_from_iff`). Likewise, the reduced
connecting morphism of a pair is an isomorphism whenever its ambient space is contractible. For
`TauCeti.diskBoundaryPair n`, this identifies the relative homology of a disk modulo its boundary
with the reduced homology of the boundary sphere.  Dually, the quotient map
`Hₖ₊₁(X) ⟶ Hₖ₊₁(X, A)` is an isomorphism whenever the subspace is contractible
(`TopPair.singularHomologyIsoOfContractibleSpace`); for a point this is
`TauCeti.singularHomologyIsoOfSubsetSingleton : Hₖ₊₁(X) ≅ Hₖ₊₁(X, {x})`. The connecting morphism
`Hₖ₊₁(X, A) ⟶ Hₖ(A)` then vanishes (`TopPair.singularHomologyδ_eq_zero_of_contractibleSpace`). In
terms of reduced homology, `H~ₖ(X) ⟶ Hₖ(X, A)` is an isomorphism in every degree
(`TopPair.isIso_reducedSingularHomologyπ_ofSubset`).

Reduced homology is the kernel of the map induced by a map into a contractible space
(`TauCeti.isLimitReducedSingularHomologyιOfContractibleSpace`). A point `x` of `X` therefore
determines a projection `Hₙ(X) ⟶ H~ₙ(X)` in every degree (`TauCeti.reducedSingularHomologyπ`), a
retraction of the inclusion whose composite with it is the identity minus the map induced by the
constant map at `x`.

Coefficients are an object `R` of an abelian category with coproducts, as everywhere in relative
singular homology.

With coefficients in a module `M`, the singular homology of a contractible space is free or
finitely generated when `M` is, it is trivial in positive degrees
(`ModuleCat.subsingleton_singularHomology_of_contractibleSpace`), and over a nontrivial ring it has
the rank of `M` in degree zero (`ModuleCat.finrank_singularHomology_of_contractibleSpace`).

The results follow Hatcher, *Algebraic Topology*, Section 2.1: the vanishing of reduced homology
for contractible spaces after Corollary 2.11 and Example 2.23 for the disk and its boundary sphere.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology

universe w v u

namespace TauCeti

section Contractible

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Preadditive C]
  [CategoryWithHomology C] (R : C)

/-- **The positive-degree singular homology of a contractible space vanishes.**  The identity of
a contractible space is homotopic to a map factoring through a point, whose positive-degree
homology vanishes. -/
theorem isZero_singularHomologyFunctor_of_contractibleSpace (X : TopCat.{w})
    [ContractibleSpace X] {n : ℕ} (hn : n ≠ 0) :
    IsZero (((singularHomologyFunctor C n).obj R).obj X) := by
  obtain ⟨x, ⟨H⟩⟩ := id_nullhomotopic X
  let pt : TopCat.{w} := TopCat.of PUnit
  let p : X ⟶ pt := TopCat.ofHom (ContinuousMap.const X PUnit.unit)
  let s : pt ⟶ X := TopCat.ofHom (ContinuousMap.const pt x)
  have hpt : IsZero (((singularHomologyFunctor C n).obj R).obj pt) :=
    isZero_singularHomologyFunctor_of_totallyDisconnectedSpace C n R pt hn
  have hid : ((singularHomologyFunctor C n).obj R).map (p ≫ s) = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_id]
    -- The underlying continuous maps of `p ≫ s` and `𝟙 X` are `ContinuousMap.const X x` and
    -- `ContinuousMap.id X` by definition, so `H.symm` is a homotopy between them.
    exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor (f := p ≫ s) (g := 𝟙 X)
      H.symm R n
  rw [IsZero.iff_id_eq_zero, ← hid, CategoryTheory.Functor.map_comp, hpt.eq_of_src
    (((singularHomologyFunctor C n).obj R).map s) 0, comp_zero]

/-- **A constant map induces zero on positive-degree singular homology**, since it factors through
a point, whose homology vanishes in positive degrees. -/
theorem singularHomologyFunctor_map_const_eq_zero {Y Z : Type w} [TopologicalSpace Y]
    [TopologicalSpace Z] (z : Z) {n : ℕ} (hn : n ≠ 0) :
    ((singularHomologyFunctor C n).obj R).map (TopCat.ofHom (ContinuousMap.const Y z)) = 0 := by
  have hfac : TopCat.ofHom (ContinuousMap.const Y z) =
      TopCat.ofHom (ContinuousMap.const Y PUnit.unit) ≫
        TopCat.ofHom (ContinuousMap.const PUnit.{w + 1} z) := rfl
  rw [hfac, CategoryTheory.Functor.map_comp,
    (isZero_singularHomologyFunctor_of_totallyDisconnectedSpace C n R
      (TopCat.of PUnit.{w + 1}) hn).eq_of_tgt
      (((singularHomologyFunctor C n).obj R).map (TopCat.ofHom (ContinuousMap.const Y PUnit.unit)))
      0, zero_comp]

/-- **A map between contractible spaces induces an isomorphism on singular homology.** In degree
zero it intertwines the augmentations, which are isomorphisms; in positive degrees both groups
vanish. -/
instance isIso_singularHomologyFunctor_map_of_contractibleSpace {X Y : TopCat.{w}}
    [ContractibleSpace X] [ContractibleSpace Y] (f : X ⟶ Y) (n : ℕ) :
    IsIso (((singularHomologyFunctor C n).obj R).map f) := by
  rcases n with _ | n
  · exact isIso_singularHomologyMap_zero_of_pathConnectedSpace R f
  · exact (isZero_singularHomologyFunctor_of_contractibleSpace R X n.succ_ne_zero).isIso
      (isZero_singularHomologyFunctor_of_contractibleSpace R Y n.succ_ne_zero) _

/-- **Having the homology of a point along a homology isomorphism.** If the map from `Z` to a
point induces an isomorphism on `Hₙ(-; R)`, then the map from `Y` to a point does if and only if
`f : Y ⟶ Z` does: the map from `Y` to a point factors through `f`. -/
theorem isIso_singularHomologyMap_isTerminalPUnit_from_iff {Y Z : TopCat.{w}} (f : Y ⟶ Z)
    (n : ℕ)
    (hZ : IsIso (((singularHomologyFunctor C n).obj R).map (TopCat.isTerminalPUnit.from Z))) :
    IsIso (((singularHomologyFunctor C n).obj R).map (TopCat.isTerminalPUnit.from Y)) ↔
      IsIso (((singularHomologyFunctor C n).obj R).map f) := by
  rw [TopCat.isTerminalPUnit.hom_ext (TopCat.isTerminalPUnit.from Y)
    (f ≫ TopCat.isTerminalPUnit.from Z), Functor.map_comp]
  exact isIso_comp_right_iff _ _

variable [HasKernels C]

/-- **The reduced singular homology of a contractible space vanishes in every degree.** -/
theorem isZero_reducedSingularHomologyFunctor_of_contractibleSpace (X : TopCat.{w})
    [ContractibleSpace X] (n : ℕ) :
    IsZero ((reducedSingularHomologyFunctor R n).obj X) := by
  cases n with
  | zero => exact isZero_reducedSingularHomologyFunctor_zero R X
  | succ n =>
    exact (isZero_singularHomologyFunctor_of_contractibleSpace R X n.succ_ne_zero).of_iso
      ((reducedSingularHomologySuccIso R n).app X)

/-- A map into a contractible space kills the reduced homology of its source. -/
@[reassoc (attr := simp)]
theorem reducedSingularHomologyι_app_comp_map_eq_zero_of_contractibleSpace {X Y : TopCat.{w}}
    [ContractibleSpace Y] (f : X ⟶ Y) (n : ℕ) :
    (reducedSingularHomologyι R n).app X ≫ ((singularHomologyFunctor C n).obj R).map f = 0 := by
  rw [← (reducedSingularHomologyι R n).naturality,
    (isZero_reducedSingularHomologyFunctor_of_contractibleSpace R Y n).eq_of_tgt
      ((reducedSingularHomologyFunctor R n).map f) 0, zero_comp]

/-- **The kernel of a map into a contractible space is reduced homology.** For a map `f : X ⟶ Y`
with `Y` contractible, the inclusion `H~ₙ(X) ⟶ Hₙ(X)` is a kernel of `f_* : Hₙ(X) ⟶ Hₙ(Y)`, in
every degree: in degree zero `f_*` followed by the augmentation of `Y`, an isomorphism, is the
augmentation of `X`, and in positive degrees `f_*` is zero. -/
def isLimitReducedSingularHomologyιOfContractibleSpace {X Y : TopCat.{w}} [ContractibleSpace Y]
    (f : X ⟶ Y) (n : ℕ) :
    IsLimit (KernelFork.ofι ((reducedSingularHomologyι R n).app X)
      (reducedSingularHomologyι_app_comp_map_eq_zero_of_contractibleSpace R f n)) := by
  cases n with
  | zero =>
    -- a morphism killed by `f_*` is killed by the augmentation `f_* ≫ ε_Y = ε_X`
    refine KernelFork.IsLimit.ofι _ _ (fun k hk ↦ kernel.lift (X.singularHomology₀ε R) k ?_ ≫
      eqToHom (reducedSingularHomologyFunctor_zero_obj R X).symm) ?_ ?_
    · rw [← singularHomologyMap_singularHomology₀ε R f, reassoc_of% hk, zero_comp]
    · intro _ _ _
      simp [reducedSingularHomologyι_zero_app]
    · intro _ _ _ m hm
      rw [← cancel_mono ((reducedSingularHomologyι R 0).app X), hm]
      simp [reducedSingularHomologyι_zero_app]
  | succ n =>
    -- in positive degrees the inclusion of reduced homology is an identity
    have : IsIso ((reducedSingularHomologyι R (n + 1)).app X) := by
      rw [reducedSingularHomologyι_succ_app]
      infer_instance
    exact KernelFork.IsLimit.ofι _ _
      (fun k _ ↦ k ≫ inv ((reducedSingularHomologyι R (n + 1)).app X))
      (fun _ _ ↦ by simp) (fun _ _ m hm ↦ by simp [← hm])

/-- A constant map kills reduced homology: it factors through a point. -/
@[reassoc (attr := simp)]
theorem reducedSingularHomologyι_app_comp_map_const_eq_zero {X Y : TopCat.{w}} (y : Y) (n : ℕ) :
    (reducedSingularHomologyι R n).app X ≫
      ((singularHomologyFunctor C n).obj R).map (TopCat.ofHom (ContinuousMap.const X y)) = 0 := by
  -- a constant map and its factorization through the point have the same values by definition
  have h : TopCat.ofHom (ContinuousMap.const X y) = TopCat.isTerminalPUnit.from X ≫
      TopCat.ofHom (ContinuousMap.const PUnit y) := rfl
  rw [h, Functor.map_comp, reducedSingularHomologyι_app_comp_map_eq_zero_of_contractibleSpace_assoc,
    zero_comp]

/-- A constant map induces zero on reduced homology. -/
@[simp]
theorem reducedSingularHomologyFunctor_map_const {X Y : Type w} [TopologicalSpace X]
    [TopologicalSpace Y] (y : Y) (k : ℕ) :
    (reducedSingularHomologyFunctor R k).map (TopCat.ofHom (ContinuousMap.const X y)) = 0 := by
  have h := reducedSingularHomologyι_app_comp_map_const_eq_zero R (X := TopCat.of X)
    (Y := TopCat.of Y) y k
  rw [← cancel_mono ((reducedSingularHomologyι R k).app (TopCat.of Y)),
    (reducedSingularHomologyι R k).naturality, h, zero_comp]

/-- The projection `Hₙ(X) ⟶ H~ₙ(X)` onto reduced homology determined by a point `x` of `X`: the
identity minus the map induced by the constant map at `x`
(`TauCeti.reducedSingularHomologyπ_comp_ι`). It is a retraction of the inclusion of reduced
homology (`TauCeti.reducedSingularHomologyι_comp_π`). -/
def reducedSingularHomologyπ {X : TopCat.{w}} (x : X) (n : ℕ) :
    ((singularHomologyFunctor C n).obj R).obj X ⟶ (reducedSingularHomologyFunctor R n).obj X :=
  (isLimitReducedSingularHomologyιOfContractibleSpace R (TopCat.isTerminalPUnit.from X) n).lift
    (KernelFork.ofι (𝟙 (((singularHomologyFunctor C n).obj R).obj X) -
      ((singularHomologyFunctor C n).obj R).map
        (TopCat.ofHom (ContinuousMap.const X x) : X ⟶ X)) (by
          rw [Preadditive.sub_comp, Category.id_comp, sub_eq_zero, ← Functor.map_comp]
          exact congrArg _ (TopCat.isTerminalPUnit.hom_ext _ _)))

/-- The projection onto reduced homology at `x`, followed by the inclusion, is the identity minus
the map induced by the constant map at `x`. -/
@[reassoc (attr := simp)]
theorem reducedSingularHomologyπ_comp_ι {X : TopCat.{w}} (x : X) (n : ℕ) :
    reducedSingularHomologyπ R x n ≫ (reducedSingularHomologyι R n).app X =
      𝟙 _ - ((singularHomologyFunctor C n).obj R).map (TopCat.ofHom (ContinuousMap.const X x)) :=
  (isLimitReducedSingularHomologyιOfContractibleSpace R (TopCat.isTerminalPUnit.from X) n).fac _
    WalkingParallelPair.zero

/-- The projection onto reduced homology at a point is a retraction of the inclusion. -/
@[reassoc (attr := simp)]
theorem reducedSingularHomologyι_comp_π {X : TopCat.{w}} (x : X) (n : ℕ) :
    (reducedSingularHomologyι R n).app X ≫ reducedSingularHomologyπ R x n = 𝟙 _ := by
  simp [← cancel_mono ((reducedSingularHomologyι R n).app X), Preadditive.comp_sub]

/-- The projection onto reduced homology is natural in pointed maps. -/
@[reassoc]
theorem reducedSingularHomologyπ_naturality {X Y : TopCat.{w}} (f : X ⟶ Y) (x : X) (n : ℕ) :
    ((singularHomologyFunctor C n).obj R).map f ≫ reducedSingularHomologyπ R (f x) n =
      reducedSingularHomologyπ R x n ≫ (reducedSingularHomologyFunctor R n).map f := by
  -- both composites are constant with value `f x`, by definition
  have h : f ≫ TopCat.ofHom (ContinuousMap.const Y (f x)) =
      TopCat.ofHom (ContinuousMap.const X x) ≫ f := rfl
  rw [← cancel_mono ((reducedSingularHomologyι R n).app Y)]
  simp [Preadditive.comp_sub, Preadditive.sub_comp, ← Functor.map_comp, h]

end Contractible

end TauCeti

namespace TopPair

open TauCeti

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (P : TopPair.{w}) (R : A)

/-- The reduced connecting morphism of a pair with contractible ambient space is an isomorphism
in every degree. -/
instance isIso_reducedSingularHomologyδ_of_contractibleSpace [ContractibleSpace P.fst] (k : ℕ) :
    IsIso (P.reducedSingularHomologyδ R k) :=
  P.isIso_reducedSingularHomologyδ R
    (isZero_reducedSingularHomologyFunctor_of_contractibleSpace R P.fst (k + 1))
    (isZero_reducedSingularHomologyFunctor_of_contractibleSpace R P.fst k)

/-- If the subspace of a pair is contractible, the quotient map `Hₖ₊₁(X) ⟶ Hₖ₊₁(X, A)` is an
isomorphism. -/
instance isIso_singularHomologyπ_of_contractibleSpace [ContractibleSpace P.snd] (k : ℕ) :
    IsIso (P.singularHomologyπ R (k + 1)) :=
  P.isIso_singularHomologyπ R
    (isZero_reducedSingularHomologyFunctor_of_contractibleSpace R P.snd (k + 1))
    (isZero_reducedSingularHomologyFunctor_of_contractibleSpace R P.snd k)

/-- If the subspace of a pair is contractible, the quotient map `Hₖ₊₁(X) ⟶ Hₖ₊₁(X, A)`
(`TopPair.isIso_singularHomologyπ_of_contractibleSpace`), as an isomorphism from the singular
homology of `X`. -/
def singularHomologyIsoOfContractibleSpace [ContractibleSpace P.snd] (k : ℕ) :
    ((AlgebraicTopology.singularHomologyFunctor A (k + 1)).obj R).obj P.fst ≅
      P.singularHomology R (k + 1) :=
  -- The source of `singularHomologyπ` is the homology of the singular simplicial set of `P.fst`,
  -- which is `((AlgebraicTopology.singularHomologyFunctor A (k + 1)).obj R).obj P.fst` by
  -- definition.
  @asIso _ _ _ _ (P.singularHomologyπ R (k + 1))
    (P.isIso_singularHomologyπ_of_contractibleSpace R k)

/-- The forward map of `TopPair.singularHomologyIsoOfContractibleSpace` is the quotient map
`Hₖ₊₁(X) ⟶ Hₖ₊₁(X, A)`. Clients use it to replace the isomorphism by `singularHomologyπ` and apply
the long exact sequence API of the pair.

Not `@[simp]`: the source of the quotient map agrees with the source of this isomorphism only up
to unfolding, so rewriting with this lemma inside composites leaves ill-typed motives. -/
lemma singularHomologyIsoOfContractibleSpace_hom [ContractibleSpace P.snd] (k : ℕ) :
    (P.singularHomologyIsoOfContractibleSpace R k).hom = P.singularHomologyπ R (k + 1) :=
  (rfl)

variable {P} in
/-- **Naturality of `Hₖ₊₁(X) ≅ Hₖ₊₁(X, A)`** for contractible subspaces, in maps of pairs. -/
@[reassoc]
lemma singularHomologyIsoOfContractibleSpace_hom_naturality {P' : TopPair.{w}} (f : P ⟶ P')
    [ContractibleSpace P.snd] [ContractibleSpace P'.snd] (k : ℕ) :
    ((AlgebraicTopology.singularHomologyFunctor A (k + 1)).obj R).map (Hom.fst f) ≫
        (P'.singularHomologyIsoOfContractibleSpace R k).hom =
      (P.singularHomologyIsoOfContractibleSpace R k).hom ≫
        TopPair.singularHomologyMap f R (k + 1) :=
  -- `singularHomologyFunctor` unfolds to the homology of the singular simplicial set, which is the
  -- source of the quotient map `singularHomologyπ`, so this is `singularHomologyπ_naturality` up to
  -- that unfolding.
  singularHomologyπ_naturality f R (k + 1)

/-- If the subspace of a pair is contractible, the connecting morphism `Hₖ₊₁(X, A) ⟶ Hₖ(A)`
vanishes. -/
@[simp]
theorem singularHomologyδ_eq_zero_of_contractibleSpace [ContractibleSpace P.snd] (k : ℕ) :
    P.singularHomologyδ R (k + 1) k = 0 := by
  rw [← cancel_epi (P.singularHomologyπ R (k + 1)),
    singularHomologyπ_comp_singularHomologyδ _ R (k + 1) k, comp_zero]

end TopPair

namespace TauCeti

variable {X : Type w} [TopologicalSpace X]
  {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C) (n : ℕ)

/-- **Relative homology modulo a point**: since a point is contractible, the quotient map
`Hₙ₊₁(X; R) ⟶ Hₙ₊₁(X, {x}; R)` is an isomorphism
(`TopPair.isIso_singularHomologyπ_of_contractibleSpace`). -/
def singularHomologyIsoOfSubsetSingleton (x : X) :
    ((singularHomologyFunctor C (n + 1)).obj R).obj (TopCat.of X) ≅
      (TopPair.ofSubset ({x} : Set (TopCat.of X))).singularHomology R (n + 1) :=
  -- Instance search does not see through the subspace of `TopPair.ofSubset`, so the
  -- contractibility of the point is supplied explicitly.
  @TopPair.singularHomologyIsoOfContractibleSpace _ _ _ _
    (TopPair.ofSubset ({x} : Set (TopCat.of X))) R
    (inferInstanceAs (ContractibleSpace ({x} : Set X))) n

-- Not `@[simp]`: the source of the quotient map is the homology of the singular simplicial set,
-- which agrees with `((singularHomologyFunctor C (n + 1)).obj R).obj (TopCat.of X)` only up to
-- unfolding, so rewriting with this lemma inside composites leaves ill-typed motives.
lemma singularHomologyIsoOfSubsetSingleton_hom (x : X) :
    (singularHomologyIsoOfSubsetSingleton R n x).hom =
      (TopPair.ofSubset ({x} : Set (TopCat.of X))).singularHomologyπ R (n + 1) :=
  (rfl)

/-- **Naturality of `Hₙ₊₁(X; R) ≅ Hₙ₊₁(X, {x}; R)`** in based maps `f : (X, x) → (Y, y)`. -/
@[reassoc]
lemma singularHomologyIsoOfSubsetSingleton_hom_naturality {Y : Type w} [TopologicalSpace Y]
    (f : C(X, Y)) {x : X} {y : Y} (hf : f x = y) :
    ((singularHomologyFunctor C (n + 1)).obj R).map (TopCat.ofHom f) ≫
        (singularHomologyIsoOfSubsetSingleton R n y).hom =
      (singularHomologyIsoOfSubsetSingleton R n x).hom ≫
        TopPair.singularHomologyMap (TopPair.ofSubsetMap (TopCat.ofHom f)
          (Set.mapsTo_singleton.2 (Set.mem_singleton_iff.2 hf))) R (n + 1) := by
  -- Instance search does not see through the subspaces of `TopPair.ofSubset`, so the
  -- contractibility of the points is supplied explicitly.
  have h := @TopPair.singularHomologyIsoOfContractibleSpace_hom_naturality _ _ _ _ _ R _
    (TopPair.ofSubsetMap (TopCat.ofHom f) (Set.mapsTo_singleton.2 (Set.mem_singleton_iff.2 hf)))
    (inferInstanceAs (ContractibleSpace ({x} : Set X)))
    (inferInstanceAs (ContractibleSpace ({y} : Set Y))) n
  rwa [TopPair.ofSubsetMap_fst] at h

end TauCeti

namespace TopPair

open TauCeti

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C)

/-- **Reduced homology is the homology relative to a contractible subspace.** -/
theorem isIso_reducedSingularHomologyπ_ofSubset {X : TopCat.{w}} (A : Set X) [ContractibleSpace A]
    (k : ℕ) : IsIso ((ofSubset A).reducedSingularHomologyπ R k) :=
  -- The subspace of the pair is by definition `A`.
  have : Nonempty (ofSubset A).snd := inferInstanceAs (Nonempty A)
  isIso_reducedSingularHomologyπ _ R
    (isZero_reducedSingularHomologyFunctor_of_contractibleSpace R (TopCat.of A) k)
    fun j _ ↦ isZero_reducedSingularHomologyFunctor_of_contractibleSpace R (TopCat.of A) j

end TopPair

namespace ModuleCat

open TauCeti

section Free

variable {k : Type w} [Ring k] (M : ModuleCat.{w} k) (X : TopCat.{w}) [ContractibleSpace X]

/-- The reduced singular homology of a contractible space is trivial. -/
instance subsingleton_reducedSingularHomology_of_contractibleSpace (q : ℕ) :
    Subsingleton ((reducedSingularHomologyFunctor M q).obj X) :=
  ModuleCat.isZero_iff_subsingleton.mp
    (isZero_reducedSingularHomologyFunctor_of_contractibleSpace M X q)

/-- The positive-degree singular homology of a contractible space is trivial. -/
instance subsingleton_singularHomology_of_contractibleSpace (q : ℕ) :
    Subsingleton (((singularHomologyFunctor (ModuleCat.{w} k) (q + 1)).obj M).obj X) :=
  ModuleCat.isZero_iff_subsingleton.mp
    (isZero_singularHomologyFunctor_of_contractibleSpace M X q.succ_ne_zero)

/-- The singular homology of a contractible space with coefficients in a free module is free. -/
instance free_singularHomology_of_contractibleSpace [Module.Free k M] (q : ℕ) :
    Module.Free k (((singularHomologyFunctor (ModuleCat.{w} k) q).obj M).obj X) :=
  free_singularHomology_of_free_reducedSingularHomology M q

/-- The singular homology of a contractible space with coefficients in a finitely generated module
is finitely generated. -/
instance finite_singularHomology_of_contractibleSpace [Module.Finite k M] (q : ℕ) :
    Module.Finite k (((singularHomologyFunctor (ModuleCat.{w} k) q).obj M).obj X) :=
  finite_singularHomology_of_finite_reducedSingularHomology M q

/-- **The homology of a contractible space** with coefficients in a module over a nontrivial ring
has the rank of the coefficients in degree zero and vanishes in positive degrees. -/
@[simp]
theorem finrank_singularHomology_of_contractibleSpace [Nontrivial k] (q : ℕ) :
    Module.finrank k (((singularHomologyFunctor (ModuleCat.{w} k) q).obj M).obj X) =
      if q = 0 then Module.finrank k M else 0 := by
  cases q with
  | zero =>
    rw [ite_eq_left rfl]
    let e := singularHomology₀SplitIso M (Classical.arbitrary X) ≪≫
      (isoZeroBiprod (isZero_reducedSingularHomologyFunctor_of_contractibleSpace M X 0)).symm
    exact e.toLinearEquiv.finrank_eq
  | succ q =>
    rw [ite_eq_right q.succ_ne_zero]
    exact Module.finrank_zero_of_subsingleton

end Free

end ModuleCat
