/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Closed.Braided
public import Mathlib.RingTheory.Flat.CategoryTheory
public import TauCeti.Algebra.Homology.Monoidal.Homology.Tensor
import TauCeti.Algebra.Category.ModuleCat.Flat.Homology
import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# The homology of a complex with coefficients

Let `K` be a homological complex in a preadditive monoidal category and `M` an object. Write `K ⊗ M`
for the complex with terms `Kₙ ⊗ M` and differentials `d ⊗ M`. This file constructs the comparison
map `Hₙ(K) ⊗ M ⟶ Hₙ(K ⊗ M)` (`HomologicalComplex.homologyTensorToHomology`), which sends the class
of a cycle `z`, tensored with `m`, to the class of `z ⊗ m`. It is defined when `- ⊗ M` preserves
the cokernel of the boundaries of `K` in degree `n`, because `Hₙ(K) ⊗ M` is then the cokernel of
these boundaries tensored with `M`. The map on cycles
(`HomologicalComplex.cyclesTensorToCycles`) needs no such hypothesis. Both maps are natural in `K`
and in `M`.

If `- ⊗ M` preserves the left homology of `K` in degree `n`, the comparison map is the inverse of
`ShortComplex.mapHomologyIso`
(`HomologicalComplex.homologyTensorToHomology_eq_mapHomologyIso_inv`). So it is an isomorphism in
each degree out of which the differential of `K` is zero, and, for complexes of modules over a
commutative ring, in every degree when `M` is flat.

## Main definitions and results

* `HomologicalComplex.cyclesTensorToCycles`: the map `Zₙ(K) ⊗ M ⟶ Zₙ(K ⊗ M)`.
* `HomologicalComplex.homologyTensorToHomology`: the map `Hₙ(K) ⊗ M ⟶ Hₙ(K ⊗ M)`.
* `HomologicalComplex.homologyTensorToHomology_naturality_left` and
  `HomologicalComplex.homologyTensorToHomology_naturality_right`: naturality in `K` and in `M`.
* `HomologicalComplex.homologyMap_homologyTensorToHomology_tmul`: for modules, the value on `y ⊗ m`.
* `HomologicalComplex.isIso_homologyTensorToHomology_of_d_eq_zero` and
  `HomologicalComplex.isIso_homologyTensorToHomology_of_flat`: two cases of an isomorphism.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory

open scoped TensorProduct

namespace HomologicalComplex

section Preserves

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D] {I : Type*}
  {c : ComplexShape I} (K : HomologicalComplex C c) (n : I) [K.HasHomology n]

/-- A functor that preserves the left homology of `K` in degree `n` preserves the cokernel of the
boundaries `K.toCycles (c.prev n) n`. -/
-- Not an instance: for `F = tensorRight M` on modules it sends the instance search, which finds the
-- colimits preserved by a left adjoint, into the homology API until the search times out.
theorem preservesColimit_parallelPair_toCycles (F : C ⥤ D) [F.PreservesZeroMorphisms]
    [F.PreservesLeftHomologyOf (K.sc n)] :
    PreservesColimit (parallelPair (K.toCycles (c.prev n) n) 0) F :=
  -- `K.toCycles (c.prev n) n` is the map `f'` of the chosen left homology data of `K.sc n`
  ShortComplex.LeftHomologyData.IsPreservedBy.f' (h := (K.sc n).leftHomologyData) (F := F)

end Preserves

section Map

variable {C : Type*} [Category* C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
  {I : Type*} {c : ComplexShape I} (K : HomologicalComplex C c) (M : C) (n : I)
  [K.HasHomology n] [(((tensorRight M).mapHomologicalComplex c).obj K).HasHomology n]

/-- The map `Zₙ(K) ⊗ M ⟶ Zₙ(K ⊗ M)` which sends `z ⊗ m` to the cycle `z ⊗ m`. -/
def cyclesTensorToCycles :
    K.cycles n ⊗ M ⟶ (((tensorRight M).mapHomologicalComplex c).obj K).cycles n :=
  -- the differential of `K ⊗ M` is `K.d _ _ ▷ M` by definition of `tensorRight M`
  liftCycles _ (K.iCycles n ▷ M) (c.next n) rfl <|
    (comp_whiskerRight _ _ _).symm.trans <| by rw [iCycles_d, MonoidalPreadditive.zero_whiskerRight]

/-- The map `Zₙ(K) ⊗ M ⟶ Zₙ(K ⊗ M)`, followed by the inclusion of the cycles, is the inclusion of
the cycles of `K` tensored with `M`. -/
@[reassoc (attr := simp)]
lemma cyclesTensorToCycles_iCycles :
    cyclesTensorToCycles K M n ≫ (((tensorRight M).mapHomologicalComplex c).obj K).iCycles n =
      K.iCycles n ▷ M :=
  liftCycles_i _ _ _ _ _

/-- If `- ⊗ M` preserves the left homology of `K` in degree `n`, then
`HomologicalComplex.cyclesTensorToCycles` is the inverse of the canonical comparison
`Zₙ(K ⊗ M) ≅ Zₙ(K) ⊗ M`. -/
lemma cyclesTensorToCycles_eq_mapCyclesIso_inv
    [(tensorRight M).PreservesLeftHomologyOf (K.sc n)] :
    cyclesTensorToCycles K M n = ((K.sc n).mapCyclesIso (tensorRight M)).inv := by
  rw [← cancel_mono (iCycles _ n), cyclesTensorToCycles_iCycles]
  -- `(tensorRight M).map (K.iCycles n)` is `K.iCycles n ▷ M` by definition
  exact ((tensorRight M).mapCyclesIso_inv_comp_iCycles c n K).symm

/-- The map `Zₙ(K) ⊗ M ⟶ Zₙ(K ⊗ M)` carries boundaries to boundaries. -/
@[reassoc (attr := simp)]
lemma toCycles_whiskerRight_cyclesTensorToCycles :
    (K.toCycles (c.prev n) n ▷ M) ≫ cyclesTensorToCycles K M n =
      (((tensorRight M).mapHomologicalComplex c).obj K).toCycles (c.prev n) n := by
  rw [← cancel_mono (iCycles _ n), Category.assoc, cyclesTensorToCycles_iCycles,
    ← comp_whiskerRight, toCycles_i, toCycles_i]
  -- the differential of `K ⊗ M` is `K.d _ _ ▷ M` by definition of `tensorRight M`
  rfl

section

variable [PreservesColimit (parallelPair (K.toCycles (c.prev n) n) 0) (tensorRight M)]

/-- The map `Hₙ(K) ⊗ M ⟶ Hₙ(K ⊗ M)` which sends the class of a cycle `z`, tensored with `m`, to
the class of `z ⊗ m`; see `HomologicalComplex.homologyπ_homologyTensorToHomology`. It is induced by
`HomologicalComplex.cyclesTensorToCycles`, because `Hₙ(K) ⊗ M` is the cokernel of the boundaries of
`K` tensored with `M`. -/
def homologyTensorToHomology :
    K.homology n ⊗ M ⟶ (((tensorRight M).mapHomologicalComplex c).obj K).homology n :=
  Cofork.IsColimit.desc (homologyWhiskerRightIsCokernel K n M)
    (cyclesTensorToCycles K M n ≫ homologyπ _ n) <| by
      rw [zero_comp, reassoc_of% toCycles_whiskerRight_cyclesTensorToCycles K M n,
        toCycles_comp_homologyπ]

/-- The class of a cycle `z`, tensored with `m`, goes to the class of `z ⊗ m`. -/
@[reassoc (attr := simp)]
lemma homologyπ_homologyTensorToHomology :
    (K.homologyπ n ▷ M) ≫ homologyTensorToHomology K M n =
      cyclesTensorToCycles K M n ≫
        (((tensorRight M).mapHomologicalComplex c).obj K).homologyπ n :=
  Cofork.IsColimit.π_desc' (homologyWhiskerRightIsCokernel K n M) _ _

end

/-- If `- ⊗ M` preserves the left homology of `K` in degree `n`, then
`HomologicalComplex.homologyTensorToHomology` is the inverse of the canonical comparison
`Hₙ(K ⊗ M) ≅ Hₙ(K) ⊗ M`. -/
lemma homologyTensorToHomology_eq_mapHomologyIso_inv
    [(tensorRight M).PreservesLeftHomologyOf (K.sc n)] :
    -- the short complex of `K ⊗ M` in degree `n` is `(K.sc n).map (tensorRight M)` by definition
    haveI : ((K.sc n).map (tensorRight M)).HasHomology :=
      ‹(((tensorRight M).mapHomologicalComplex c).obj K).HasHomology n›
    haveI := K.preservesColimit_parallelPair_toCycles n (tensorRight M)
    homologyTensorToHomology K M n = ((K.sc n).mapHomologyIso (tensorRight M)).inv := by
  have : ((K.sc n).map (tensorRight M)).HasHomology :=
    ‹(((tensorRight M).mapHomologicalComplex c).obj K).HasHomology n›
  have := K.preservesColimit_parallelPair_toCycles n (tensorRight M)
  rw [← cancel_epi (K.homologyπ n ▷ M), homologyπ_homologyTensorToHomology,
    cyclesTensorToCycles_eq_mapCyclesIso_inv]
  exact ((K.sc n).map_homologyπ_comp_mapHomologyIso_inv (tensorRight M)).symm

/-- If `- ⊗ M` preserves the left homology of `K` in degree `n`, then
`HomologicalComplex.homologyTensorToHomology` is an isomorphism in this degree. -/
theorem isIso_homologyTensorToHomology_of_preservesLeftHomologyOf
    [(tensorRight M).PreservesLeftHomologyOf (K.sc n)] :
    haveI := K.preservesColimit_parallelPair_toCycles n (tensorRight M)
    IsIso (homologyTensorToHomology K M n) := by
  rw [homologyTensorToHomology_eq_mapHomologyIso_inv]
  exact Iso.isIso_inv _

/-- `HomologicalComplex.homologyTensorToHomology` is an isomorphism in each degree out of which the
differential is zero, if `- ⊗ M` preserves the cokernel of the boundaries. -/
theorem isIso_homologyTensorToHomology_of_d_eq_zero
    [PreservesColimit (parallelPair (K.toCycles (c.prev n) n) 0) (tensorRight M)]
    (hn : K.d n (c.next n) = 0) :
    IsIso (homologyTensorToHomology K M n) := by
  have := K.isIso_iCycles n (c.next n) rfl hn
  -- all chains of degree `n` are cycles, so the boundaries are the image of the differential
  let e : parallelPair (K.toCycles (c.prev n) n) 0 ≅ parallelPair (K.sc n).f 0 :=
    parallelPair.ext (Iso.refl _) (asIso (K.iCycles n)) (by simp) (by simp)
  have := preservesColimit_of_iso_diagram (tensorRight M) e
  have := (tensorRight M).preservesLeftHomology_of_zero_g (K.sc n) hn
  exact isIso_homologyTensorToHomology_of_preservesLeftHomologyOf K M n

end Map

section NaturalityLeft

variable {C : Type*} [Category* C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
  {I : Type*} {c : ComplexShape I} {K K' : HomologicalComplex C c} (φ : K ⟶ K') (M : C) (n : I)
  [K.HasHomology n] [(((tensorRight M).mapHomologicalComplex c).obj K).HasHomology n]
  [K'.HasHomology n] [(((tensorRight M).mapHomologicalComplex c).obj K').HasHomology n]

/-- `HomologicalComplex.cyclesTensorToCycles` is natural in the complex. -/
@[reassoc]
lemma cyclesTensorToCycles_naturality_left :
    (cyclesMap φ n ▷ M) ≫ cyclesTensorToCycles K' M n =
      cyclesTensorToCycles K M n ≫
        cyclesMap (((tensorRight M).mapHomologicalComplex c).map φ) n := by
  rw [← cancel_mono (iCycles _ n), Category.assoc, cyclesTensorToCycles_iCycles,
    ← comp_whiskerRight, cyclesMap_i]
  simp

/-- `HomologicalComplex.homologyTensorToHomology` is natural in the complex. -/
@[reassoc]
lemma homologyTensorToHomology_naturality_left
    [PreservesColimit (parallelPair (K.toCycles (c.prev n) n) 0) (tensorRight M)]
    [PreservesColimit (parallelPair (K'.toCycles (c.prev n) n) 0) (tensorRight M)] :
    (homologyMap φ n ▷ M) ≫ homologyTensorToHomology K' M n =
      homologyTensorToHomology K M n ≫
        homologyMap (((tensorRight M).mapHomologicalComplex c).map φ) n := by
  rw [← cancel_epi (K.homologyπ n ▷ M), ← comp_whiskerRight_assoc, homologyπ_naturality]
  simp [cyclesTensorToCycles_naturality_left_assoc]

end NaturalityLeft

section NaturalityRight

variable {C : Type*} [Category* C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
  {I : Type*} {c : ComplexShape I} (K : HomologicalComplex C c) {M M' : C} (f : M ⟶ M') (n : I)
  [K.HasHomology n] [(((tensorRight M).mapHomologicalComplex c).obj K).HasHomology n]
  [(((tensorRight M').mapHomologicalComplex c).obj K).HasHomology n]

/-- `HomologicalComplex.cyclesTensorToCycles` is natural in the coefficients. -/
@[reassoc]
lemma cyclesTensorToCycles_naturality_right :
    (K.cycles n ◁ f) ≫ cyclesTensorToCycles K M' n =
      cyclesTensorToCycles K M n ≫
        cyclesMap ((NatTrans.mapHomologicalComplex ((tensoringRight C).map f) c).app K) n := by
  rw [← cancel_mono (iCycles _ n), Category.assoc, cyclesTensorToCycles_iCycles, whisker_exchange]
  simp

/-- `HomologicalComplex.homologyTensorToHomology` is natural in the coefficients. -/
@[reassoc]
lemma homologyTensorToHomology_naturality_right
    [PreservesColimit (parallelPair (K.toCycles (c.prev n) n) 0) (tensorRight M)]
    [PreservesColimit (parallelPair (K.toCycles (c.prev n) n) 0) (tensorRight M')] :
    (K.homology n ◁ f) ≫ homologyTensorToHomology K M' n =
      homologyTensorToHomology K M n ≫
        homologyMap ((NatTrans.mapHomologicalComplex ((tensoringRight C).map f) c).app K) n := by
  rw [← cancel_epi (K.homologyπ n ▷ M), ← whisker_exchange_assoc]
  simp [cyclesTensorToCycles_naturality_right_assoc]

end NaturalityRight

section ModuleCat

universe u

variable {R : Type u} [CommRing R] {I : Type*} {c : ComplexShape I}
  (K : HomologicalComplex (ModuleCat.{u} R) c) (M : ModuleCat.{u} R)

variable {K M} in
/-- Let `e : K ⊗ M ⟶ L` and `ψ : K ⟶ L` be chain maps with `e (x ⊗ m) = ψ x` for a fixed `m` and
every chain `x` of degree `n`. Then `Hₙ(K) ⊗ M ⟶ Hₙ(K ⊗ M) ⟶ Hₙ(L)` sends `y ⊗ m` to the image of
`y` under `ψ`. -/
lemma homologyMap_homologyTensorToHomology_tmul {L : HomologicalComplex (ModuleCat.{u} R) c}
    (e : ((tensorRight M).mapHomologicalComplex c).obj K ⟶ L) (ψ : K ⟶ L) (n : I) (m : M)
    (h : ∀ x : K.X n, e.f n (x ⊗ₜ[R] m) = ψ.f n x) (y : K.homology n) :
    homologyMap e n (homologyTensorToHomology K M n (y ⊗ₜ[R] m)) = homologyMap ψ n y := by
  obtain ⟨z, rfl⟩ := K.moduleCat_homologyπ_surjective n y
  have hz : cyclesMap e n (cyclesTensorToCycles K M n (z ⊗ₜ[R] m)) = cyclesMap ψ n z := by
    refine L.moduleCat_iCycles_injective n ?_
    rw [moduleCat_iCycles_cyclesMap_apply, moduleCat_iCycles_cyclesMap_apply, ← h]
    -- `z ⊗ m ↦ K.iCycles n z ⊗ m` is `K.iCycles n ▷ M` on pure tensors, by definition
    exact congrArg (e.f n) (ConcreteCategory.congr_hom (cyclesTensorToCycles_iCycles K M n) _)
  have hy := ConcreteCategory.congr_hom (homologyπ_homologyTensorToHomology K M n) (z ⊗ₜ[R] m)
  refine (congrArg (homologyMap e n) hy).trans ?_
  refine (moduleCat_homologyMap_homologyπ e n _).trans ?_
  exact (congrArg (L.homologyπ n) hz).trans (moduleCat_homologyMap_homologyπ ψ n z).symm

/-- **Flat coefficients**: over every commutative ring, if `M` is flat, then
`Hₙ(K) ⊗ M ⟶ Hₙ(K ⊗ M)` is an isomorphism in every degree. -/
theorem isIso_homologyTensorToHomology_of_flat [Module.Flat R M] (n : I) :
    IsIso (homologyTensorToHomology K M n) :=
  have := TauCeti.ModuleCat.preservesHomology_tensorRight M
  isIso_homologyTensorToHomology_of_preservesLeftHomologyOf K M n

end ModuleCat

end HomologicalComplex
