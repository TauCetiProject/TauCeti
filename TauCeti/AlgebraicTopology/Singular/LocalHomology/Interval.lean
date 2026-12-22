/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Cube
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Cubical.Cube

/-!
# The local homology of the unit interval at its midpoint

The unit interval `I = [0, 1]` is a manifold with boundary whose interior is the open interval
`(0, 1)`, an open subset of `ℝ` (`TauCeti.unitIntervalInterior`) and so a manifold modelled on `ℝ`.
This file shows that the identity path of `I`, a relative cycle of `(I, {0, 1})`, generates the
local homology `H₁(I, I ∖ {1/2}; k)` at the midpoint
(`TauCeti.span_localHomologyRestriction_cubeOneInteriorClass_eq_top`), over every commutative
ring `k`.

The unit interval is read as the lifted one-dimensional cube `ULift (I^(Fin 1))`, the ambient space
of the cube pair `TauCeti.cubeBoundaryPair 1`, whose fundamental cycle
`TauCeti.cubeBoundaryPairCycle` is the identity cube. The interior is embedded by
`TauCeti.cubeOneInteriorEmbedding`, whose complement is the boundary of the cube
(`TauCeti.mem_compl_range_cubeOneInteriorEmbedding_iff`), so that the fundamental cycle is a class
`TauCeti.cubeOneInteriorClass` relative to the complement of the interior: the form in which a
factor `I` enters the local Künneth theorem
`TauCeti.span_homologyMap_cubicalChainComplexMap_cubicalHomologyKunnethPair_eq_top`, for instance
to compute the local degree of a sweep `I × L → Y`.

This is the case `m = 0`, at the midpoint, of the fact that the identity cube is a fundamental
chain of the cube `Iᵐ⁺¹` relative to its boundary
(`TauCeti.isFundamentalClassRel_homologyπ_cubeBoundaryPairCycle`), read relative to the complement
of the interior.

## Main definitions

* `TauCeti.unitIntervalInterior`: the open interval `(0, 1)`, as an open subset of `ℝ`.
* `TauCeti.cubeOneInteriorEmbedding`: its inclusion into the lifted one-dimensional cube.
* `TauCeti.cubeOneInteriorClass`: the class of the identity path relative to the ends.

## Main results

* `TauCeti.isOpenEmbedding_cubeOneInteriorEmbedding`: the interior is an open embedding.
* `TauCeti.isCubicalRepresentative_ofCube_upCube_cubeOneInteriorClass`: the identity path
  represents the class of the interval relative to its ends.
* `TauCeti.span_localHomologyRestriction_cubeOneInteriorClass_eq_top`: the identity path
  generates the local homology at the midpoint.
-/

public section

noncomputable section

open CategoryTheory HomologicalComplex Module Set Topology TopPair
open scoped unitInterval

namespace TauCeti

/-- The open interval `(0, 1)`, the interior of the unit interval, as an open subset of `ℝ`. -/
abbrev unitIntervalInterior : TopologicalSpace.Opens ℝ :=
  ⟨Ioo 0 1, isOpen_Ioo⟩

/-- The midpoint `1/2` of the unit interval, as a point of its interior. -/
abbrev unitIntervalInteriorHalf : unitIntervalInterior :=
  ⟨1 / 2, by norm_num, by norm_num⟩

/-- The inclusion of the open interval `(0, 1)` into the lifted one-dimensional cube. -/
def cubeOneInteriorEmbedding (t : unitIntervalInterior) : ULift.{0} (I^(Fin 1)) :=
  ⟨fun _ ↦ inclusion (Ioo_subset_Icc_self (a := (0 : ℝ)) (b := 1)) t⟩

@[simp]
theorem cubeOneInteriorEmbedding_down_apply (t : unitIntervalInterior) (i : Fin 1) :
    (cubeOneInteriorEmbedding t).down i =
      inclusion (Ioo_subset_Icc_self (a := (0 : ℝ)) (b := 1)) t :=
  (rfl)

/-- A point of the lifted one-cube lies off the interior exactly when it lies on the boundary of the
cube. -/
theorem mem_compl_range_cubeOneInteriorEmbedding_iff (y : ULift.{0} (I^(Fin 1))) :
    y ∈ (range cubeOneInteriorEmbedding)ᶜ ↔ y ∈ ULift.down ⁻¹' Cube.boundary (Fin 1) := by
  obtain ⟨y⟩ := y
  simp only [mem_compl_iff, mem_range, mem_preimage, Cube.boundary, mem_ofPred_eq,
    Fin.exists_fin_one, not_exists]
  constructor
  · intro h
    by_contra h'
    push Not at h'
    have h0 : (0 : ℝ) < y 0 :=
      lt_of_le_of_ne (y 0).property.1 (fun e ↦ h'.1 (Subtype.ext e.symm))
    have h1 : (y 0 : ℝ) < 1 :=
      lt_of_le_of_ne (y 0).property.2 (fun e ↦ h'.2 (Subtype.ext e))
    refine h ⟨y 0, h0, h1⟩ (congrArg ULift.up (funext fun i ↦ ?_))
    rw [Subsingleton.elim i 0]
  · rintro (h | h) ⟨t, ht⟩ he
    all_goals
      have := congrArg (fun z : ULift.{0} (I^(Fin 1)) ↦ (z.down 0 : ℝ)) he
      simp only [cubeOneInteriorEmbedding_down_apply, coe_inclusion, h, Icc.coe_zero,
        Icc.coe_one] at this
      linarith [ht.1, ht.2]

/-- The inclusion of the open interval `(0, 1)` into the lifted one-cube is an open embedding. -/
theorem isOpenEmbedding_cubeOneInteriorEmbedding : IsOpenEmbedding cubeOneInteriorEmbedding :=
  ((Homeomorph.ulift.{0}).symm.isOpenEmbedding.comp
    (Homeomorph.funUnique (Fin 1) I).symm.isOpenEmbedding).comp
      (.inclusion (Ioo_subset_Icc_self (a := (0 : ℝ)) (b := 1))
        (isOpen_Ioo.preimage continuous_subtypeVal))

variable (k : Type) [CommRing k]

/-- **The class of the unit interval relative to its ends**: the identity path, the fundamental
cycle of the cube pair, as a class of the lifted one-cube relative to the complement of its
interior. -/
def cubeOneInteriorClass :
    ((TopPair.ofSubset (X := TopCat.of (ULift.{0} (I^(Fin 1))))
      (range cubeOneInteriorEmbedding)ᶜ).cubicalChainComplex k).homology 1 :=
  (homologyMap (TopPair.cubicalChainComplexMap k
    (ofSubsetMap (𝟙 (TopCat.of (ULift.{0} (I^(Fin 1)))))
      fun y hy ↦ (mem_compl_range_cubeOneInteriorEmbedding_iff y).2 hy)) 1).hom
      ((((cubeBoundaryPair.{0} 1).cubicalChainComplex k).homologyπ 1).hom
        (cubeBoundaryPairCycle k 0))

/-- The class of the unit interval relative to its ends is the image of the fundamental cycle of
the cube pair under the identity of the lifted one-cube. -/
theorem cubeOneInteriorClass_def :
    cubeOneInteriorClass k =
      (homologyMap (TopPair.cubicalChainComplexMap k
        (ofSubsetMap (𝟙 (TopCat.of (ULift.{0} (I^(Fin 1)))))
          fun y hy ↦ (mem_compl_range_cubeOneInteriorEmbedding_iff y).2 hy)) 1).hom
          ((((cubeBoundaryPair.{0} 1).cubicalChainComplex k).homologyπ 1).hom
            (cubeBoundaryPairCycle k 0)) :=
  (rfl)

/-- **The identity path represents the class of the unit interval relative to its ends**: the
identity cube of the lifted one-cube is a relative cycle with class `TauCeti.cubeOneInteriorClass`.
-/
theorem isCubicalRepresentative_ofCube_upCube_cubeOneInteriorClass :
    (TopPair.ofSubset (X := TopCat.of (ULift.{0} (I^(Fin 1)))) (range cubeOneInteriorEmbedding)ᶜ
      ).IsCubicalRepresentative k (NormalizedCubicalChain.ofCube _ k (upCube.{0} 1))
        (cubeOneInteriorClass k) := by
  have hmaps : MapsTo (𝟙 (TopCat.of (ULift.{0} (I^(Fin 1)))))
      (ULift.down ⁻¹' Cube.boundary (Fin 1)) (range cubeOneInteriorEmbedding)ᶜ :=
    fun y hy ↦ (mem_compl_range_cubeOneInteriorEmbedding_iff y).2 hy
  have hmap := (isCubicalRepresentative_ofCube_upCube k 0).map (ofSubsetMap _ hmaps)
  rw [cubeOneInteriorClass_def]
  -- The identity of the lifted one-cube carries the identity cube to itself.
  convert hmap using 1
  simp only [ofSubsetMap_fst]
  exact (LinearMap.congr_fun (NormalizedCubicalChain.map_id k _) _).symm

/-- **The identity path generates the local homology of the unit interval at its midpoint.** For
every commutative ring `k`, the class of the identity path relative to the ends restricts to a
generator of `H₁(I, I ∖ {1/2}; k)`. -/
theorem span_localHomologyRestriction_cubeOneInteriorClass_eq_top :
    (k ∙ localHomologyRestriction (ModuleCat.of k k)
      (singleton_subset_iff.2 (mem_range_self unitIntervalInteriorHalf)) 1
        ((TopPair.singularCubicalHomologyIso k (TopPair.ofSubset
          (X := TopCat.of (ULift.{0} (I^(Fin 1)))) (range cubeOneInteriorEmbedding)ᶜ) 1).inv.hom
            (cubeOneInteriorClass k))) = ⊤ := by
  set x := cubeOneInteriorEmbedding unitIntervalInteriorHalf
  have hx : x ∉ ULift.down ⁻¹' Cube.boundary (Fin 1) := fun h ↦
    (mem_compl_range_cubeOneInteriorEmbedding_iff x).2 h (mem_range_self _)
  have h := (isFundamentalClassRel_iff _).1
    (isFundamentalClassRel_homologyπ_cubeBoundaryPairCycle.{0} k 0) x hx
  -- Read in singular homology, the class is the image of the identity cube of the cube pair.
  have e1 := congr(($(TopPair.singularCubicalHomologyIso_inv_naturality k
    (ofSubsetMap (𝟙 (TopCat.of (ULift.{0} (I^(Fin 1)))))
      fun y hy ↦ (mem_compl_range_cubeOneInteriorEmbedding_iff y).2 hy) 1)).hom
    ((((cubeBoundaryPair.{0} 1).cubicalChainComplex k).homologyπ 1).hom
      (cubeBoundaryPairCycle k 0)))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at e1
  rw [cubeOneInteriorClass_def, e1, localHomologyRestriction_def]
  -- The two restrictions compose to the restriction from the cube pair to the local pair. The
  -- composite is formed with `erw`, since the maps of pairs are typed on the ambient spaces of the
  -- pairs, which are the lifted cube only after unfolding `TopPair.ofSubset`.
  erw [← ModuleCat.comp_apply, ← TopPair.singularHomologyMap_comp]
  rw [show (_ ≫ _ : cubeBoundaryPair.{0} 1 ⟶ _) = ofSubsetMap
      (𝟙 (TopCat.of (ULift.{0} (I^(Fin 1))))) (subset_compl_singleton_iff.2 hx) from
    hom_ext_of_fst _ (by
      erw [Hom.fst_comp, ofSubsetMap_fst, ofSubsetMap_fst, ofSubsetMap_fst, Category.id_comp])]
  exact h

end TauCeti
