/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.BimoduleContinuation.Basic
public import TauCeti.Algebra.Homology.DG.Twisted.RestrictedCoefficients
public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.Family.Pullback
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.Augmentation

/-!
# Continuation cocycles through path chains are natural in the space

Let `f : B' → B` be a continuous map and `a`, `b` points of `B'`. A continuation cocycle `β` through
the chains of the Moore paths from `a` to `b`, between twisting cocycles over the chains of loops at
`a` and at `b`, pushes forward along `f` to a continuation cocycle through the chains of the Moore
paths from `f a` to `f b`, between the images of the two twisting cocycles under `C_*(Ωf)`
(`TauCeti.BimoduleContinuationCocycle.mapPathChain`).

For a DG local system `M` on `B` at `f a`, the continuation map of the push-forward with
coefficients in `M` is the continuation map of `β` with coefficients in `f^* M`, followed by the
comparison `f^* M ⊗ C_*(P_{a→b} B') → f^* (M ⊗ C_*(P_{f a→f b} B))` of the coefficients
(`TauCeti.DGLocalSystem.changeBasepointPullbackHom`), through the identifications of the twisted
complexes with pulled-back coefficients.

## Main definitions

* `TauCeti.BimoduleContinuationCocycle.mapPathChain`: the push-forward of a continuation cocycle
  through path chains.

## Main results

* `TauCeti.BimoduleContinuationCocycle.comp_continuationHom_eq_of_forall_ν_eq`: the continuation map
  of a cocycle whose entries are push-forwards, through any maps which are the identity of the
  underlying families.
* `twistedCochainComplexRestrictScalarsObjIso_hom_comp_continuationHom_mapPathChain`, in the
  namespace `TauCeti.BimoduleContinuationCocycle`: the continuation map of the push-forward.
* `TauCeti.BimoduleContinuationCocycle.cubicalChainModuleAugmentation_mapPathChain_ν`: its entries
  have the augmentations of the entries of the original cocycle.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §5.3, Chapter 6 and §7.1, for
  continuation cocycles, their pullback and the change of basepoint.
-/

public section

noncomputable section

open CategoryTheory

namespace TauCeti

open DGRightModuleCat (tensorBimoduleObj)

universe u uP w v

namespace BimoduleContinuationCocycle

variable {B B' : Type u} [TopologicalSpace B] [TopologicalSpace B'] {R : Type w} [CommRing R]
  {a b : B'} {P Q : Type uP} [Fintype P] [Fintype Q] {ind : P → ℤ} {indQ : Q → ℤ}
  {mP : TwistingCocycle (R := R) (A := loopChainAlgebra B' a R)
    (cubicalChainGrading (MooreLoopSpace B' a) R) (cubicalChainDifferential (MooreLoopSpace B' a) R)
    P ind}
  {mQ : TwistingCocycle (R := R) (A := loopChainAlgebra B' b R)
    (cubicalChainGrading (MooreLoopSpace B' b) R) (cubicalChainDifferential (MooreLoopSpace B' b) R)
    Q indQ}

/-- **The push-forward of a continuation cocycle through path chains** along `f : B' → B`: the
continuation cocycle through the chains of the Moore paths from `f a` to `f b`, between the images
of the two twisting cocycles under `C_*(Ωf)`, whose entries are the push-forwards of the entries. -/
def mapPathChain (β : BimoduleContinuationCocycle mP mQ (pathChainBimodule B' a b R))
    (f : C(B', B)) :
    BimoduleContinuationCocycle (mP.map (loopChainMap R f rfl)) (mQ.map (loopChainMap R f rfl))
      (pathChainBimodule B (f a) (f b) R) where
  ν x y := cubicalChainModuleLinearMap (G' := MooreLoopSpace B (f b)) R (MoorePathBetween.map f)
    (β.ν x y)
  mem_graded x y := cubicalChainModuleLinearMap_mem _ (β.mem_graded x y)
  continuation x y := by
    have h := β.continuation x y
    rw [pathChainBimodule_differential] at h ⊢
    rw [cubicalChainModuleDifferential_linearMap, h, map_add, map_sum, map_sum]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun z _ ↦ ?_) (Finset.sum_congr rfl fun z _ ↦ ?_)
    · rw [TwistingCocycle.map_m]
      exact cubicalChainModuleLinearMap_moorePathBetweenMap_smul f _ _
    · rw [map_zsmul_unit, TwistingCocycle.map_m]
      exact congrArg _ (cubicalChainModuleLinearMap_moorePathBetweenMap_op_smul f _ _)

/-- The entries of the push-forward are the push-forwards of the entries. -/
@[simp]
theorem mapPathChain_ν (β : BimoduleContinuationCocycle mP mQ (pathChainBimodule B' a b R))
    (f : C(B', B)) (x : P) (y : Q) :
    (β.mapPathChain f).ν x y =
      cubicalChainModuleLinearMap (G' := MooreLoopSpace B (f b)) R (MoorePathBetween.map f)
        (β.ν x y) :=
  (rfl)

/-- The push-forward has entries with the same augmentations. -/
theorem cubicalChainModuleAugmentation_mapPathChain_ν
    (β : BimoduleContinuationCocycle mP mQ (pathChainBimodule B' a b R)) (f : C(B', B)) (x : P)
    (y : Q) :
    cubicalChainModuleAugmentation (MoorePathBetween B (f a) (f b)) (MooreLoopSpace B (f b)) R
        ((β.mapPathChain f).ν x y) =
      cubicalChainModuleAugmentation (MoorePathBetween B' a b) (MooreLoopSpace B' b) R
        (β.ν x y) := by
  rw [mapPathChain_ν]
  exact cubicalChainModuleAugmentation_linearMap _ _

/-- **Continuation maps through path chains are natural in the space.** Let `β` be a continuation
cocycle through the chains of the Moore paths from `a` to `b`, and `β'` one through those of the
paths from `f a` to `f b` whose entries are the push-forwards of the entries of `β`. Let `e` and
`e'` be maps from the twisted complexes with coefficients pulled back along `f` to those with the
original coefficients which are the identity of the underlying families. Then `e` followed by the
continuation map of `β'` is the continuation map of `β`, followed by the comparison
`f^* M ⊗ C_*(P_{a→b} B') → f^* (M ⊗ C_*(P_{f a→f b} B))` of the coefficients and by `e'`. -/
theorem comp_continuationHom_eq_of_forall_ν_eq
    {β : BimoduleContinuationCocycle mP mQ (pathChainBimodule B' a b R)} {f : C(B', B)}
    {mP' : TwistingCocycle (R := R) (A := loopChainAlgebra B (f a) R)
      (cubicalChainGrading (MooreLoopSpace B (f a)) R)
      (cubicalChainDifferential (MooreLoopSpace B (f a)) R) P ind}
    {mQ' : TwistingCocycle (R := R) (A := loopChainAlgebra B (f b) R)
      (cubicalChainGrading (MooreLoopSpace B (f b)) R)
      (cubicalChainDifferential (MooreLoopSpace B (f b)) R) Q indQ}
    {β' : BimoduleContinuationCocycle mP' mQ' (pathChainBimodule B (f a) (f b) R)}
    (hβ : ∀ x y, β'.ν x y = cubicalChainModuleLinearMap (G' := MooreLoopSpace B (f b)) R
      (MoorePathBetween.map f) (β.ν x y))
    (M : DGLocalSystem.{max (max u w) v} B (f a) R)
    {e : mP.twistedCochainComplex ((DGLocalSystem.pullback R f rfl).obj M).differential
        ((DGLocalSystem.pullback R f rfl).obj M).isDGRightModule ⟶
      mP'.twistedCochainComplex M.differential M.isDGRightModule}
    (he : ∀ n c, (twistedCochainComplexXEquiv _ _ M.isDGRightModule n ((e.f n).hom c) : P → M) =
      fun x ↦ DGRightModuleCat.restrictScalarsEquiv (loopChainMap R f rfl) M
        ((twistedCochainComplexXEquiv _ _
          ((DGLocalSystem.pullback R f rfl).obj M).isDGRightModule n c).val x))
    {e' : mQ.twistedCochainComplex ((DGLocalSystem.pullback R f (rfl : f b = f b)).obj
        (tensorBimoduleObj.{w, max u w, max u w, max (max u w) v, max u w} M
          (pathChainBimodule B (f a) (f b) R))).differential
        ((DGLocalSystem.pullback R f (rfl : f b = f b)).obj
        (tensorBimoduleObj.{w, max u w, max u w, max (max u w) v, max u w} M
          (pathChainBimodule B (f a) (f b) R))).isDGRightModule ⟶
      mQ'.twistedCochainComplex
        (tensorBimoduleObj.{w, max u w, max u w, max (max u w) v, max u w} M
          (pathChainBimodule B (f a) (f b) R)).differential
        (tensorBimoduleObj.{w, max u w, max u w, max (max u w) v, max u w} M
          (pathChainBimodule B (f a) (f b) R)).isDGRightModule}
    (he' : ∀ n c, (twistedCochainComplexXEquiv _ _
        (tensorBimoduleObj.{w, max u w, max u w, max (max u w) v, max u w} M
          (pathChainBimodule B (f a) (f b) R)).isDGRightModule n ((e'.f n).hom c) :
          Q → tensorBimoduleObj M (pathChainBimodule B (f a) (f b) R)) =
      fun y ↦ DGRightModuleCat.restrictScalarsEquiv (loopChainMap R f rfl) _
        ((twistedCochainComplexXEquiv _ _ ((DGLocalSystem.pullback R f (rfl : f b = f b)).obj
          (tensorBimoduleObj.{w, max u w, max u w, max (max u w) v, max u w} M
            (pathChainBimodule B (f a) (f b) R))).isDGRightModule n c).val y)) :
    e ≫ continuationHom.{w, max u w, max u w, v, max u w, uP} M β' =
      continuationHom.{w, max u w, max u w, v, max u w, uP}
          ((DGLocalSystem.pullback R f rfl).obj M) β ≫
        mQ.twistedCochainComplexMap _ _ (DGLocalSystem.changeBasepointPullbackHom f M) ≫ e' := by
  refine TwistingCocycle.twistedCochainComplex_hom_ext _ _ fun n c ↦ ?_
  have h₁ := continuationHom_f_apply.{w, max u w, max u w, v, max u w, uP} M β' n
    ((e.f n).hom c)
  have h₂ := continuationHom_f_apply.{w, max u w, max u w, v, max u w, uP}
    ((DGLocalSystem.pullback R f rfl).obj M) β n c
  have h₃ := mQ.twistedCochainComplexXEquiv_twistedCochainComplexMap_f_apply _ _
    (DGLocalSystem.changeBasepointPullbackHom f M) n
    (((continuationHom.{w, max u w, max u w, v, max u w, uP}
        ((DGLocalSystem.pullback R f rfl).obj M) β).f n).hom c)
  -- Each side applies a composite `(_ ≫ _).f n` to `c`. By definition
  -- (`HomologicalComplex.comp_f`, `ModuleCat.comp_apply`), that is the factors applied in turn,
  -- which is the form the single-factor statements `h₁` to `h₃`, `he` and `he'` are chained in.
  refine h₁.trans ((congrArg (bimoduleContinuationMap M (pathChainBimodule B (f a) (f b) R) β'.ν)
    (he n c)).trans (Eq.trans ?_ (he' n _).symm))
  funext y
  refine Eq.trans ?_ (congrArg (DGRightModuleCat.restrictScalarsEquiv (loopChainMap R f rfl) _)
    ((congrFun h₃ y).trans (congrArg (DGLocalSystem.changeBasepointPullbackHom f M)
      (congrFun h₂ y)))).symm
  rw [bimoduleContinuationMap_apply, bimoduleContinuationMap_apply]
  refine Eq.trans ?_ (DGLocalSystem.restrictScalarsEquiv_changeBasepointPullbackHom_sum _ _).symm
  simp only [hβ]

/-- **The continuation map of the push-forward of a continuation cocycle through path chains**:
through the identifications `TwistingCocycle.twistedCochainComplexRestrictScalarsObjIso`, it is the
continuation map of the cocycle with pulled-back coefficients, followed by the comparison
`f^* M ⊗ C_*(P_{a→b} B') → f^* (M ⊗ C_*(P_{f a→f b} B))` of the coefficients. -/
@[reassoc]
theorem twistedCochainComplexRestrictScalarsObjIso_hom_comp_continuationHom_mapPathChain
    (β : BimoduleContinuationCocycle mP mQ (pathChainBimodule B' a b R)) (f : C(B', B))
    (M : DGLocalSystem.{max (max u w) v} B (f a) R) :
    (mP.twistedCochainComplexRestrictScalarsObjIso (loopChainMap R f rfl) M).hom ≫
        continuationHom.{w, max u w, max u w, v, max u w, uP} M (β.mapPathChain f) =
      continuationHom.{w, max u w, max u w, v, max u w, uP}
          ((DGLocalSystem.pullback R f rfl).obj M) β ≫
        mQ.twistedCochainComplexMap _ _ (DGLocalSystem.changeBasepointPullbackHom f M) ≫
        (mQ.twistedCochainComplexRestrictScalarsObjIso (loopChainMap R f rfl)
          (tensorBimoduleObj.{w, max u w, max u w, max (max u w) v, max u w} M
            (pathChainBimodule B (f a) (f b) R))).hom :=
  comp_continuationHom_eq_of_forall_ν_eq (β.mapPathChain_ν f) M
    (mP.twistedCochainComplexXEquiv_twistedCochainComplexRestrictScalarsObjIso_hom_f _ M)
    (mQ.twistedCochainComplexXEquiv_twistedCochainComplexRestrictScalarsObjIso_hom_f _ _)

/-- The form of `twistedCochainComplexRestrictScalarsObjIso_hom_comp_continuationHom_mapPathChain`
for the inverse identifications. -/
@[reassoc]
theorem continuationHom_mapPathChain_comp_twistedCochainComplexRestrictScalarsObjIso_inv
    (β : BimoduleContinuationCocycle mP mQ (pathChainBimodule B' a b R)) (f : C(B', B))
    (M : DGLocalSystem.{max (max u w) v} B (f a) R) :
    continuationHom.{w, max u w, max u w, v, max u w, uP} M (β.mapPathChain f) ≫
        (mQ.twistedCochainComplexRestrictScalarsObjIso (loopChainMap R f rfl)
          (tensorBimoduleObj.{w, max u w, max u w, max (max u w) v, max u w} M
            (pathChainBimodule B (f a) (f b) R))).inv =
      (mP.twistedCochainComplexRestrictScalarsObjIso (loopChainMap R f rfl) M).inv ≫
        continuationHom.{w, max u w, max u w, v, max u w, uP}
          ((DGLocalSystem.pullback R f rfl).obj M) β ≫
        mQ.twistedCochainComplexMap _ _ (DGLocalSystem.changeBasepointPullbackHom f M) := by
  rw [Iso.comp_inv_eq, Category.assoc, Category.assoc, Iso.eq_inv_comp]
  exact twistedCochainComplexRestrictScalarsObjIso_hom_comp_continuationHom_mapPathChain β f M

end BimoduleContinuationCocycle

end TauCeti

end
