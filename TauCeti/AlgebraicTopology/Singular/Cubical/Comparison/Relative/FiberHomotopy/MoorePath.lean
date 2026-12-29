/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Category.TopCat.Limits.Pullbacks
public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Relative.FiberHomotopy.Basic
public import TauCeti.Topology.PathSpace.Moore.Pullback
public import TauCeti.Topology.PathSpace.Moore.Replacement.Append.Pullback

/-!
# Trivializing pullbacks of path fibrations and homotopy pullbacks along a section

Let `θ : B → Y` be a map, `y₀` a point of `Y`, and `θ^*P_{y₀} Y → B` the pulled-back path fibration
(`TauCeti.MoorePathPullback`), whose points over `b` are the Moore paths from `y₀` to `θ b`. A map
`s : D → θ^*P_{y₀} Y` over a map `e : D → B` is a section of the pullback `e^*θ^*P_{y₀} Y` over `D`.
The Moore loops `Ω_{y₀} Y` act on the paths, so the section trivializes this pullback up to fibre
homotopy: the map `Ω_{y₀} Y × D → e^*θ^*P_{y₀} Y`, `(ω, d) ↦ (d, ω • s d)`, is a fibre homotopy
equivalence over `D` (`TauCeti.MoorePathPullback.liftFiberHomotopyEquiv`, with the factors
interchanged). Hence for every subset `S` of `D` it induces isomorphisms

`H_*(Ω_{y₀} Y × (D, S)) ≃ H_*(e^*θ^*P_{y₀} Y, e^*θ^*P_{y₀} Y|_S)`

of relative cubical homology.

The homotopy pullback `B ×_Y Z'` of `θ` and a map `p : Z → Y` (`TauCeti.MooreReplacementPullback`),
where `Z'` is the Moore-path replacement of `p`, is trivialized by the same section. Appending the
path `s d` to a point of the fibre `F'` of `Z'` over `y₀` gives a fibre homotopy equivalence from
`F' × D` to the pullback of `B ×_Y Z'` to `D`, and so isomorphisms on the homology of these spaces
relative to their parts over `S`. Here `e` may take values in a space `X` containing `B`.

In the fibration theorem of Barraud, Damian, Humilière and Oancea, `D` is the compactified unstable
manifold of a critical point and `s` evaluates it into the path fibration. When `B` is a region of
the manifold, `X` is the manifold.

## Main definitions

* `TauCeti.MoorePathPullback.actionPairMap`: the map `(ω, d) ↦ (d, ω • s d)`, as a map of pairs.
* `TauCeti.MooreReplacementPullback.baseProj`: the projection `B ×_Y Z' → B → X`.
* `TauCeti.MooreReplacementPullback.appendPairMap`: the map `(x, d) ↦ (d, append (x, s d))`, as a
  map of pairs.

## Main results

* `TauCeti.MoorePathPullback.isIso_homologyMap_cubicalChainComplexMap_actionPairMap`: it induces
  isomorphisms on relative cubical homology.
* `TauCeti.MooreReplacementPullback.isIso_homologyMap_cubicalChainComplexMap_appendPairMap`: so does
  the appending map, when `B → X` is injective.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §7.1 and §7.2.
-/

public noncomputable section

open CategoryTheory HomologicalComplex

universe u

namespace TauCeti

variable {F D T : Type u} [TopologicalSpace F] [TopologicalSpace D] [TopologicalSpace T]

/-- A map of pairs `F × (D, S) ⟶ (T, q⁻¹(S))` which underlies a fibre homotopy equivalence over `D`
induces isomorphisms on relative cubical homology. -/
private theorem isIso_homologyMap_cubicalChainComplexMap_of_fiberHomotopyEquiv
    {q : TopCat.of T ⟶ TopCat.of D}
    (φ : FiberHomotopyEquiv (ContinuousMap.snd : C(F × D, D)) q.hom) (S : Set D)
    (Φ : (TopPair.ofSubset (X := TopCat.of D) S).prodLeft (TopCat.of F) ⟶
      TopPair.ofSubset (q ⁻¹' S))
    (hΦ : ∀ z : F × D, TopPair.Hom.fst Φ z = φ.toFun z) (k : Type u) [Ring k] (n : ℕ) :
    IsIso (homologyMap (TopPair.cubicalChainComplexMap k Φ) n) := by
  let i : (TopPair.ofSubset (X := TopCat.of D) S).prodLeft (TopCat.of F) ≅
      TopPair.ofSubset (X := TopCat.of (F × D)) (ContinuousMap.snd ⁻¹' S) :=
    TopPair.isoOfHomeo (Homeomorph.refl (F × D)) fun z ↦ by
      refine TopPair.mem_range_prodLeft_map.trans ?_
      rw [TopPair.range_ofSubset_map, TopPair.range_ofSubset_map]
      -- the identity homeomorphism sends `z` to `z` by definition
      exact Set.mem_preimage.symm
  have h : Φ = i.hom ≫ φ.preimagePairMap S :=
    TopPair.hom_ext_of_fst _ <| by
      ext1 z
      rw [TopPair.Hom.fst_comp, FiberHomotopyEquiv.preimagePairMap_fst]
      exact (hΦ z).trans (congrArg φ.toFun (TopPair.isoOfHomeo_hom_fst_apply _ _ z)).symm
  rw [h, TopPair.cubicalChainComplexMap_comp, homologyMap_comp]
  have : IsIso (homologyMap (TopPair.cubicalChainComplexMap k (φ.preimagePairMap S)) n) := by
    rw [← FiberHomotopyEquiv.relativeCubicalChainHomotopyEquiv_hom]
    infer_instance
  infer_instance

end TauCeti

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

/-- The fibre homotopy equivalence `(ω, d) ↦ (d, ω • s d)`. -/
private def actionFiberHomotopyEquiv :
    FiberHomotopyEquiv (ContinuousMap.snd : C(MooreLoopSpace Y y₀ × D, D))
      (TopCat.pullbackFst e (TopCat.ofHom (proj θ y₀))).hom :=
  (FiberHomotopyEquiv.ofHomeomorph (Homeomorph.prodComm _ _) rfl).trans
    (liftFiberHomotopyEquiv e.hom s hs)

private theorem coe_actionFiberHomotopyEquiv_toFun_apply (z : MooreLoopSpace Y y₀ × D) :
    ((actionFiberHomotopyEquiv s hs).toFun z).val = (z.2, z.1 • s z.2) := by
  rw [actionFiberHomotopyEquiv, FiberHomotopyEquiv.trans_toFun, ContinuousMap.comp_apply,
    FiberHomotopyEquiv.ofHomeomorph_toFun]
  exact coe_liftFiberHomotopyEquiv_toFun_apply e.hom s hs (z.2, z.1)

/-- **The action of Moore loops on a section computes the relative homology of a path fibration.**
For a map `s : D → θ^*P_{y₀} Y` over `e : D → B`, the action `(ω, d) ↦ (d, ω • s d)` induces
isomorphisms from the relative cubical homology of `Ω_{y₀} Y × (D, S)` to that of the pullback of
`θ^*P_{y₀} Y` along `e`, relative to its part over `S`. -/
theorem isIso_homologyMap_cubicalChainComplexMap_actionPairMap (k : Type u) [Ring k] (n : ℕ) :
    IsIso (homologyMap (TopPair.cubicalChainComplexMap k (actionPairMap s hs S)) n) :=
  isIso_homologyMap_cubicalChainComplexMap_of_fiberHomotopyEquiv (actionFiberHomotopyEquiv s hs) S
    _ (fun z ↦ Subtype.ext ((coe_actionPairMap_fst_apply s hs S z).trans
      (coe_actionFiberHomotopyEquiv_toFun_apply s hs z).symm)) k n

end TauCeti.MoorePathPullback

namespace TauCeti.MooreReplacementPullback

open MooreReplacement

variable {D B X Y Z : Type u} [TopologicalSpace D] [TopologicalSpace B] [TopologicalSpace X]
  [TopologicalSpace Y] [TopologicalSpace Z] (p : C(Z, Y)) {θ : C(B, Y)} {y₀ : Y} {j : C(B, X)}
  {e : TopCat.of D ⟶ TopCat.of X} (s : C(D, MoorePathPullback θ y₀))
  (hs : ∀ d, j (s d).point = e d) (S : Set D)

variable (θ j) in
/-- The projection `(b, (z, γ)) ↦ j b` of the homotopy pullback `B ×_Y Z'` of `θ : B → Y` and
`p : Z → Y` to `B`, followed by a map `j : B → X`. -/
def baseProj : C(MooreReplacementPullback p θ, X) := ⟨fun y ↦ j y.fst, by fun_prop⟩

@[simp]
theorem baseProj_apply (y : MooreReplacementPullback p θ) : baseProj p θ j y = j y.fst := (rfl)

/-- **Appending a section of a path fibration.** Let `s : D → θ^*P_{y₀} Y` be a family of Moore
paths, and `e : D → X` the map under `s` followed by a map `j : B → X`. The map
`(x, d) ↦ (d, append (x, s d))` appends the path of `s d` to a point `x` of the fibre `F'_{y₀}` of
the Moore-path replacement of `p : Z → Y`. It is a map of pairs from `F'_{y₀} × (D, S)` to the
pullback along `e` of the homotopy pullback `B ×_Y Z'`, relative to its part over `S`. -/
def appendPairMap :
    (TopPair.ofSubset (X := TopCat.of D) S).prodLeft (TopCat.of (Fiber p y₀)) ⟶
      TopPair.ofSubset (TopCat.pullbackFst e (TopCat.ofHom (baseProj p θ j)) ⁻¹' S) :=
  TopPair.ofHom
    (TopCat.ofHom ⟨fun z : Fiber p y₀ × D ↦ ⟨(z.2, appendFromMap p θ y₀ (z.1, s z.2)), by
      simp [hs]⟩, by fun_prop⟩)
    (TopCat.ofHom ⟨fun z : Fiber p y₀ × S ↦
      ⟨⟨(z.2.val, appendFromMap p θ y₀ (z.1, s z.2.val)), by simp [hs]⟩, z.2.property⟩,
        by fun_prop⟩) rfl

/-- The appending map sends `(x, d)` to `(d, append (x, s d))`. -/
theorem coe_appendPairMap_fst_apply (z : Fiber p y₀ × D) :
    (TopPair.Hom.fst (appendPairMap p s hs S) z :
      {q : D × MooreReplacementPullback p θ // e q.1 = TopCat.ofHom (baseProj p θ j) q.2}).val =
        (z.2, appendFromMap p θ y₀ (z.1, s z.2)) :=
  (rfl)

include hs in
/-- For injective `j`, a point `(d, y)` of the pullback along `e` lies over `(s d).point`. -/
private theorem point_eq_fst (hj : Function.Injective j)
    (q : {q : D × MooreReplacementPullback p θ // e q.1 = TopCat.ofHom (baseProj p θ j) q.2}) :
    (s q.val.1).point = q.val.2.fst :=
  hj ((hs _).trans q.property)

/-- For injective `j`, the pullback of `B ×_Y Z'` along `e` is the homotopy pullback of `p` and the
map `d ↦ θ (s d).point`. -/
private def pullbackHomeomorph (hj : Function.Injective j) :
    MooreReplacementPullback p (θ.comp ⟨fun d ↦ (s d).point, by fun_prop⟩) ≃ₜ
      {q : D × MooreReplacementPullback p θ // e q.1 = TopCat.ofHom (baseProj p θ j) q.2} where
  toFun y := ⟨(y.fst, ⟨((s y.fst).point, y.snd), y.property⟩),
    (hs _).symm⟩
  invFun q := ⟨(q.val.1, q.val.2.snd),
    (congrArg θ (point_eq_fst p s hs hj q)).trans q.val.2.property⟩
  left_inv _ := rfl
  right_inv q := Subtype.ext (Prod.ext rfl (Function.Pullback.ext (point_eq_fst p s hs hj q) rfl))
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The fibre homotopy equivalence `(x, d) ↦ (d, append (x, s d))`. -/
private def appendFiberHomotopyEquiv (hj : Function.Injective j) :
    FiberHomotopyEquiv (ContinuousMap.snd : C(Fiber p y₀ × D, D))
      (TopCat.pullbackFst e (TopCat.ofHom (baseProj p θ j))).hom :=
  (FiberHomotopyEquiv.ofHomeomorph (Homeomorph.prodComm _ _) rfl).trans
    ((fiberHomotopyEquiv (p := p) (f := θ.comp ⟨fun d ↦ (s d).point, by fun_prop⟩)
      ⟨fun d ↦ (s d).path, by fun_prop⟩
      (fun d ↦ MoorePathPullback.source_path _) fun d ↦ MoorePathPullback.target_path _).trans
        (FiberHomotopyEquiv.ofHomeomorph
          (q := (TopCat.pullbackFst e (TopCat.ofHom (baseProj p θ j))).hom)
          (pullbackHomeomorph p s hs hj) (ContinuousMap.ext fun y ↦
            (congrFun (ContinuousMap.coe_pullbackFst _ _) y).symm)))

private theorem coe_appendFiberHomotopyEquiv_toFun_apply (hj : Function.Injective j)
    (z : Fiber p y₀ × D) :
    ((appendFiberHomotopyEquiv p s hs hj).toFun z).val =
      (z.2, appendFromMap p θ y₀ (z.1, s z.2)) := by
  rw [appendFiberHomotopyEquiv, FiberHomotopyEquiv.trans_toFun, FiberHomotopyEquiv.trans_toFun,
    FiberHomotopyEquiv.ofHomeomorph_toFun, FiberHomotopyEquiv.ofHomeomorph_toFun,
    fiberHomotopyEquiv_toFun, ContinuousMap.comp_apply, ContinuousMap.comp_apply]
  have h₁ (y) : ((pullbackHomeomorph p s hs hj).toContinuousMap y).val =
      (y.fst, ⟨((s y.fst).point, y.snd), y.property⟩) := rfl
  refine (h₁ _).trans (Prod.ext (fst_trivializationMap _ _ _ _) (Function.Pullback.ext ?_ ?_))
  · exact (congrArg (fun d ↦ (s d).point) (fst_trivializationMap _ _ _ _)).trans
      (fst_appendFromMap (z.1, s z.2)).symm
  · refine (snd_trivializationMap _ _ _ _).trans (Eq.trans ?_ (snd_appendFromMap (z.1, s z.2)).symm)
    exact congrArg z.1.appendFrom (MoorePathFrom.ext ((MoorePathFrom.toMoorePath_mk _ _).trans
      (MoorePathPullback.toMoorePathFrom_toMoorePath _).symm))

/-- **Appending a section computes the relative homology of a homotopy pullback.** For a family of
Moore paths `s : D → θ^*P_{y₀} Y` and an injective map `j : B → X`, the map
`(x, d) ↦ (d, append (x, s d))` induces isomorphisms from the relative cubical homology of
`F'_{y₀} × (D, S)` to that of the pullback of `B ×_Y Z'` along `d ↦ j (s d).point`, relative to its
part over `S`. -/
theorem isIso_homologyMap_cubicalChainComplexMap_appendPairMap (hj : Function.Injective j)
    (k : Type u) [Ring k] (n : ℕ) :
    IsIso (homologyMap (TopPair.cubicalChainComplexMap k (appendPairMap p s hs S)) n) :=
  isIso_homologyMap_cubicalChainComplexMap_of_fiberHomotopyEquiv
    (appendFiberHomotopyEquiv p s hs hj) S _ (fun z ↦ Subtype.ext
      ((coe_appendPairMap_fst_apply p s hs S z).trans
        (coe_appendFiberHomotopyEquiv_toFun_apply p s hs hj z).symm)) k n

end TauCeti.MooreReplacementPullback
