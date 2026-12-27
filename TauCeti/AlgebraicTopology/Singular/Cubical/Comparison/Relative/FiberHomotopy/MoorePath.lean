/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Category.TopCat.Limits.Pullbacks
public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Relative.FiberHomotopy.Basic
public import TauCeti.Topology.PathSpace.Moore.Pullback

/-!
# The action of Moore loops on a section of a path fibration

Let `θ : B → Y` be a map, `y₀` a point of `Y`, and `θ^*P_{y₀} Y → B` the pulled-back path fibration
(`TauCeti.MoorePathPullback`), whose points over `b` are the Moore paths from `y₀` to `θ b`. A map
`s : D → θ^*P_{y₀} Y` over a map `e : D → B` is a section of the pullback `e^*θ^*P_{y₀} Y` over `D`.
The Moore loops `Ω_{y₀} Y` act on the paths, so the section trivializes this pullback up to fibre
homotopy: the map `Ω_{y₀} Y × D → e^*θ^*P_{y₀} Y`, `(ω, d) ↦ (d, ω • s d)`, is a fibre homotopy
equivalence over `D` (`TauCeti.MoorePathPullback.fiberHomotopyEquiv`). Hence for every subset `S`
of `D` it induces isomorphisms

`H_*(Ω_{y₀} Y × (D, S)) ≃ H_*(e^*θ^*P_{y₀} Y, e^*θ^*P_{y₀} Y|_S)`

of relative cubical homology.

In the fibration theorem of Barraud, Damian, Humilière and Oancea, `D` is the compactified unstable
manifold of a critical point and `s` evaluates it into the path fibration.

## Main definitions

* `TauCeti.MoorePathPullback.actionPairMap`: the map `(ω, d) ↦ (d, ω • s d)`, as a map of pairs.

## Main results

* `TauCeti.MoorePathPullback.isIso_homologyMap_cubicalChainComplexMap_actionPairMap`: it induces
  isomorphisms on relative cubical homology.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §7.1 and §7.2.
-/

public noncomputable section

open CategoryTheory HomologicalComplex

universe u

namespace TauCeti.MoorePathPullback

variable {D B Y : Type u} [TopologicalSpace D] [TopologicalSpace B] [TopologicalSpace Y]
  {θ : C(B, Y)} {y₀ : Y} {e : TopCat.of D ⟶ TopCat.of B} (s : C(D, MoorePathPullback θ y₀))
  (hs : ∀ d, (s d).point = e d) (S : Set D)

/-- **The action of Moore loops on a section of a path fibration**: for a map
`s : D → θ^*P_{y₀} Y` over `e : D → B` and a subset `S` of `D`, the map of pairs
`(ω, d) ↦ (d, ω • s d)` from `Ω_{y₀} Y × (D, S)` to the pullback of `θ^*P_{y₀} Y` along `e`,
relative to its part over `S`. -/
def actionPairMap :
    (TopPair.ofSubset (X := TopCat.of D) S).prodLeft (TopCat.of (MooreLoopSpace Y y₀)) ⟶
      TopPair.ofSubset (TopCat.pullbackFst e (TopCat.ofHom (proj θ y₀)) ⁻¹' S) :=
  TopPair.ofHom
    (TopCat.ofHom ⟨fun z : MooreLoopSpace Y y₀ × D ↦ ⟨(z.2, z.1 • s z.2), by
      simp [smul_eq_leftAct, hs]⟩, by fun_prop⟩)
    (TopCat.ofHom ⟨fun z : MooreLoopSpace Y y₀ × S ↦ ⟨⟨(z.2.val, z.1 • s z.2.val), by
      simp [smul_eq_leftAct, hs]⟩, z.2.property⟩, by fun_prop⟩) rfl

/-- The action map sends `(ω, d)` to `(d, ω • s d)`. -/
theorem coe_actionPairMap_fst_apply (z : MooreLoopSpace Y y₀ × D) :
    (TopPair.Hom.fst (actionPairMap s hs S) z :
      {p : D × MoorePathPullback θ y₀ // e p.1 = TopCat.ofHom (proj θ y₀) p.2}).val =
        (z.2, z.1 • s z.2) :=
  (rfl)

/-- The pullback of `θ ∘ e` along the path fibration is the pullback along `e` of its pullback
along `θ`. -/
private def homeomorphPullbackFst (e : TopCat.of D ⟶ TopCat.of B) (θ : C(B, Y)) (y₀ : Y) :
    MoorePathPullback (θ.comp e.hom) y₀ ≃ₜ
      {p : D × MoorePathPullback θ y₀ // e p.1 = TopCat.ofHom (proj θ y₀) p.2} where
  toFun x := ⟨(x.point, paramMap e.hom x), by simp⟩
  invFun y := ⟨(y.val.1, toMoorePathFrom y.val.2), by
    have h := y.property
    simp only [TopCat.hom_ofHom, proj_apply] at h
    simp [h]⟩
  left_inv x := ext (by simp) (by simp)
  right_inv y := Subtype.ext (Prod.ext (by simp) (ext (by simpa using y.property) (by simp)))
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private theorem fst_homeomorphPullbackFst (x : MoorePathPullback (θ.comp e.hom) y₀) :
    (homeomorphPullbackFst e θ y₀ x).val.1 = x.point :=
  (rfl)

private theorem snd_homeomorphPullbackFst (x : MoorePathPullback (θ.comp e.hom) y₀) :
    (homeomorphPullbackFst e θ y₀ x).val.2 = paramMap e.hom x :=
  (rfl)

/-- The fibre homotopy equivalence `(ω, d) ↦ (d, ω • s d)`. -/
private def actionFiberHomotopyEquiv :
    FiberHomotopyEquiv (ContinuousMap.snd : C(MooreLoopSpace Y y₀ × D, D))
      (TopCat.pullbackFst e (TopCat.ofHom (proj θ y₀))).hom :=
  (FiberHomotopyEquiv.ofHomeomorph (Homeomorph.prodComm _ _) rfl).trans <|
    (fiberHomotopyEquiv (f := θ.comp e.hom) ⟨fun d ↦ (s d).path, by fun_prop⟩ (by simp)
      (by simp [hs])).trans (FiberHomotopyEquiv.ofHomeomorph
        (q := (TopCat.pullbackFst e (TopCat.ofHom (proj θ y₀))).hom) (homeomorphPullbackFst e θ y₀)
        (ContinuousMap.ext fun x ↦ (fst_homeomorphPullbackFst x).trans (proj_apply x).symm))

private theorem coe_actionFiberHomotopyEquiv_toFun_apply (z : MooreLoopSpace Y y₀ × D) :
    ((actionFiberHomotopyEquiv s hs).toFun z).val = (z.2, z.1 • s z.2) := by
  simp only [actionFiberHomotopyEquiv, FiberHomotopyEquiv.trans_toFun, ContinuousMap.comp_apply,
    FiberHomotopyEquiv.ofHomeomorph_toFun, fiberHomotopyEquiv_toFun]
  refine Prod.ext ((fst_homeomorphPullbackFst _).trans (point_trivializationMap ..))
    ((snd_homeomorphPullbackFst _).trans (ext ?_ ?_))
  · rw [point_paramMap, point_trivializationMap, smul_eq_leftAct, point_leftAct]
    exact (hs _).symm
  · rw [path_paramMap, path_trivializationMap, smul_eq_leftAct, path_leftAct]
    rfl

/-- **The action of Moore loops on a section computes the relative homology of a path fibration.**
For a map `s : D → θ^*P_{y₀} Y` over `e : D → B`, the action `(ω, d) ↦ (d, ω • s d)` induces
isomorphisms from the relative cubical homology of `Ω_{y₀} Y × (D, S)` to that of the pullback of
`θ^*P_{y₀} Y` along `e`, relative to its part over `S`. -/
theorem isIso_homologyMap_cubicalChainComplexMap_actionPairMap (k : Type u) [Ring k] (n : ℕ) :
    IsIso (homologyMap (TopPair.cubicalChainComplexMap k (actionPairMap s hs S)) n) := by
  let i : (TopPair.ofSubset (X := TopCat.of D) S).prodLeft (TopCat.of (MooreLoopSpace Y y₀)) ≅
      TopPair.ofSubset (X := TopCat.of (MooreLoopSpace Y y₀ × D)) (ContinuousMap.snd ⁻¹' S) :=
    TopPair.isoOfHomeo (Homeomorph.refl (MooreLoopSpace Y y₀ × D)) fun z ↦ by
      refine TopPair.mem_range_prodLeft_map.trans ?_
      rw [TopPair.range_ofSubset_map, TopPair.range_ofSubset_map]
      rfl
  have h : actionPairMap s hs S = i.hom ≫ (actionFiberHomotopyEquiv s hs).preimagePairMap S :=
    TopPair.hom_ext_of_fst _ <| by
      ext1 z
      rw [TopPair.Hom.fst_comp, FiberHomotopyEquiv.preimagePairMap_fst]
      exact Subtype.ext ((congrArg _ (congrArg (actionFiberHomotopyEquiv s hs).toFun
        (TopPair.isoOfHomeo_hom_fst_apply _ _ z))).trans
          (coe_actionFiberHomotopyEquiv_toFun_apply s hs z)).symm
  rw [h, TopPair.cubicalChainComplexMap_comp, homologyMap_comp]
  have : IsIso (homologyMap (TopPair.cubicalChainComplexMap k
      ((actionFiberHomotopyEquiv s hs).preimagePairMap S)) n) := by
    rw [← FiberHomotopyEquiv.relativeCubicalChainHomotopyEquiv_hom]
    infer_instance
  infer_instance

end TauCeti.MoorePathPullback
