/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.TrivialFibration
import Mathlib.AlgebraicTopology.ModelCategory.Instances
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.BaseChange
import TauCeti.AlgebraicTopology.SimplicialSet.Fiber.HomotopyEquivalence

/-!
# Weak homotopy equivalences and pullbacks along Kan fibrations

Pullbacks along Kan fibrations over Kan complexes are invariant under weak homotopy equivalence.

* The base change of a weak homotopy equivalence `Y ⟶ X`, with `X` a Kan complex, along a Kan
  fibration `E ⟶ X` is a weak homotopy equivalence
  (`SSet.isWeakHomotopyEquivalence_fst_of_isPullback`): this is right properness, over Kan
  complexes. It follows from the base change of anodyne extensions
  (`SSet.anodyneExtensions.of_isPullback`) and of trivial fibrations.
* Let `E ⟶ X ⟵ Y` and `E' ⟶ X' ⟵ Y'` be cospans over Kan complexes `X` and `X'`, in which the
  corresponding legs `E ⟶ X` and `E' ⟶ X'` are both Kan fibrations. A map between them whose
  three components are weak homotopy equivalences induces a weak homotopy equivalence on pullbacks
  (`SSet.isWeakHomotopyEquivalence_of_isPullback_of_isPullback`). This is the dual of the gluing
  lemma, which is deduced from it, by mapping into Kan complexes, in
  `TauCeti/AlgebraicTopology/SimplicialSet/WeakHomotopyEquivalence/Pushout.lean`.

## References

* P. G. Goerss and J. F. Jardine, *Simplicial homotopy theory*, Progress in Mathematics 174,
  Birkhäuser, 1999, Section II.8.
* J. Lurie, *Kerodon*, Section 3.4.1.
-/

public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits MorphismProperty
  HomotopicalAlgebra

open scoped Simplicial

namespace SSet

open modelCategoryQuillen

variable {E X Y P : SSet.{u}} {fst : P ⟶ E} {snd : P ⟶ Y} {p : E ⟶ X} {w : Y ⟶ X}

/-- **Right properness** over Kan complexes: the base change of a weak homotopy equivalence
`w : Y ⟶ X`, with `X` a Kan complex, along a Kan fibration is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_fst_of_isPullback (sq : IsPullback fst snd p w) [Fibration p]
    [KanComplex X] [IsWeakHomotopyEquivalence w] :
    IsWeakHomotopyEquivalence fst := by
  -- Factor `w` as an anodyne extension followed by a Kan fibration, which is a trivial fibration.
  let d := factorizationData anodyneExtensions (fibrations SSet.{u}) w
  have : Fibration d.p := (fibration_iff _).2 d.hp
  have : KanComplex d.Z := isFibrant_of_fibration d.p
  have := d.hi.isWeakHomotopyEquivalence
  have : IsWeakHomotopyEquivalence (d.i ≫ d.p) := by rwa [d.fac]
  have hd := (rlp_monomorphisms_iff_isWeakHomotopyEquivalence d.p).2 (.of_precomp d.i d.p)
  -- Its base change along `p` is a trivial fibration, and that of the extension is anodyne.
  have sq₁ := IsPullback.of_hasPullback p d.p
  have sq₂ := IsPullback.of_right' (by rwa [d.fac] : IsPullback fst snd p (d.i ≫ d.p)) sq₁
  have := (anodyneExtensions.of_isPullback sq₂.flip d.hi).isWeakHomotopyEquivalence
  have := isWeakHomotopyEquivalence_of_rlp_monomorphisms
    ((monomorphisms SSet.{u}).rlp.of_isPullback sq₁.flip hd)
  rw [← sq₁.lift_fst fst (snd ≫ d.i) (by rw [sq.w, Category.assoc, d.fac])]
  infer_instance

/-- Pullbacks along Kan fibrations over Kan complexes are invariant under weak homotopy equivalence:
a map from the cospan `E ⟶ X ⟵ Y` to the cospan `E' ⟶ X' ⟵ Y'`, where `X` and `X'` are Kan
complexes and `E ⟶ X` and `E' ⟶ X'` are Kan fibrations, whose three components are weak homotopy
equivalences induces a weak homotopy equivalence of the pullbacks. -/
theorem isWeakHomotopyEquivalence_of_isPullback_of_isPullback
    {E' X' Y' P' : SSet.{u}} {fst' : P' ⟶ E'} {snd' : P' ⟶ Y'} {p' : E' ⟶ X'} {w' : Y' ⟶ X'}
    [KanComplex X] [KanComplex X'] [Fibration p] [Fibration p']
    (sq : IsPullback fst snd p w) (sq' : IsPullback fst' snd' p' w')
    {e : E ⟶ E'} {x : X ⟶ X'} {y : Y ⟶ Y'} {f : P ⟶ P'}
    [IsWeakHomotopyEquivalence e] [IsWeakHomotopyEquivalence x] [IsWeakHomotopyEquivalence y]
    (hp : e ≫ p' = p ≫ x) (hw : y ≫ w' = w ≫ x)
    (hfst : f ≫ fst' = fst ≫ e) (hsnd : f ≫ snd' = snd ≫ y) : IsWeakHomotopyEquivalence f := by
  -- First replace `E` by the base change `E' ×_{X'} X`, a Kan fibration over the same base `X`.
  have sqX := IsPullback.of_hasPullback p' x
  have : KanComplex E := isFibrant_of_fibration p
  have : KanComplex (pullback p' x) := isFibrant_of_fibration (pullback.snd p' x)
  have := isWeakHomotopyEquivalence_fst_of_isPullback sqX
  have : IsWeakHomotopyEquivalence (pullback.lift e p hp ≫ pullback.fst p' x) := by
    rwa [pullback.lift_fst]
  have := IsWeakHomotopyEquivalence.of_postcomp (pullback.lift e p hp) (pullback.fst p' x)
  -- The base change of this comparison along `w` is a homotopy equivalence over `Y`.
  have sqY := IsPullback.of_hasPullback (pullback.snd p' x) w
  let g₁ : P ⟶ pullback (pullback.snd p' x) w :=
    pullback.lift (fst ≫ pullback.lift e p hp) snd (by simp [sq.w])
  have : IsWeakHomotopyEquivalence g₁ :=
    ((isHomotopyEquivalenceOver_of_isWeakHomotopyEquivalence
      (pullback.lift_snd e p hp)).of_isPullback sq sqY
        (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)).isWeakHomotopyEquivalence
  -- Replace `Y'` by a Kan complex `d.Z` fibred over `X'`. The base change `j` of `d.i` is anodyne.
  let d := factorizationData anodyneExtensions (fibrations SSet.{u}) w'
  have : Fibration d.p := (fibration_iff _).2 d.hp
  have : KanComplex d.Z := isFibrant_of_fibration d.p
  have := d.hi.isWeakHomotopyEquivalence
  have sqZ := IsPullback.of_hasPullback p' d.p
  let j : P' ⟶ pullback p' d.p := pullback.lift fst' (snd' ≫ d.i) (by simp [sq'.w])
  have sqj : IsPullback j snd' (pullback.snd p' d.p) d.i :=
    .of_right (by simpa [j] using sq') (pullback.lift_snd _ _ _) sqZ
  have := (anodyneExtensions.of_isPullback sqj.flip d.hi).isWeakHomotopyEquivalence
  -- What remains is the base change of `y ≫ d.i` along the Kan fibration to `d.Z`.
  let g₂ : pullback (pullback.snd p' x) w ⟶ pullback p' d.p :=
    pullback.lift (pullback.fst _ _ ≫ pullback.fst _ _) (pullback.snd _ _ ≫ y ≫ d.i)
      (by simp [hw, pullback.condition, pullback.condition_assoc])
  have sqP : IsPullback g₂ (pullback.snd _ _) (pullback.snd p' d.p) (y ≫ d.i) :=
    .of_right (by simpa [g₂, hw] using sqY.paste_horiz sqX) (pullback.lift_snd _ _ _) sqZ
  have := isWeakHomotopyEquivalence_fst_of_isPullback sqP
  have hf : g₁ ≫ g₂ = f ≫ j := by
    apply pullback.hom_ext <;> simp [g₁, g₂, j, hfst, reassoc_of% hsnd]
  have : IsWeakHomotopyEquivalence (f ≫ j) := by rw [← hf]; infer_instance
  exact .of_postcomp f j

end SSet
