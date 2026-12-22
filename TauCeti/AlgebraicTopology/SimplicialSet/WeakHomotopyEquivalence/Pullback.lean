/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.TrivialFibration
import Mathlib.AlgebraicTopology.ModelCategory.Instances
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Cylinder
import TauCeti.AlgebraicTopology.SimplicialSet.Fiber.HomotopyEquivalence

/-!
# Weak homotopy equivalences and pullbacks along Kan fibrations

Pullbacks of Kan complexes along Kan fibrations are invariant under weak homotopy equivalence.

* An anodyne extension `j : Y ⟶ X` between Kan complexes is the inclusion of a strong deformation
  retract. Lifting the deformation along a Kan fibration `p : E ⟶ X` shows that the base change
  `Y ×_X E ⟶ E` of `j` is again anodyne (`SSet.anodyneExtensions_of_isPullback`).
* Hence the base change of any weak homotopy equivalence between Kan complexes along a Kan
  fibration is a weak homotopy equivalence (`SSet.isWeakHomotopyEquivalence_fst_of_isPullback`):
  this is right properness, for Kan complexes.
* A map between two cospans of Kan complexes, in each of which one leg is a Kan fibration, whose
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

/-- The base change of an anodyne extension between Kan complexes along a Kan fibration is an
anodyne extension. -/
theorem anodyneExtensions_of_isPullback (sq : IsPullback fst snd p w) [Fibration p]
    [KanComplex X] [KanComplex Y] (hw : anodyneExtensions w) : anodyneExtensions fst := by
  have : Mono w := anodyneExtensions_le_monomorphisms _ hw
  have : Mono fst := (monomorphisms SSet.{u}).of_isPullback sq.flip (monomorphisms.infer_property w)
  -- `Y` is a strong deformation retract of `X`, by a retraction `r` and a homotopy `H`.
  have := isFibrant_iff_of_isTerminal (terminal.from Y) terminalIsTerminal
  have : HasLiftingProperty w (terminal.from Y) := hw _ (mem_fibrations _)
  have sq₀ : CommSq (𝟙 Y) w (terminal.from Y) (terminal.from X) := ⟨terminal.hom_ext _ _⟩
  obtain ⟨H, hH⟩ := hw.exists_homotopy (f := 𝟙 X) (g := sq₀.lift ≫ w)
    (by rw [Category.comp_id, sq₀.fac_left_assoc, Category.id_comp])
  -- Lift the homotopy along `p`, starting at the identity of `E`.
  have : HasLiftingProperty (ι₀ : E ⟶ E ⊗ Δ[1]) p := anodyneExtensions_ι₀ E _ (mem_fibrations p)
  have sq₁ : CommSq (𝟙 E) ι₀ p (p ▷ Δ[1] ≫ H.h) :=
    ⟨by rw [ι₀_comp_assoc, H.h₀, Category.id_comp, Category.comp_id]⟩
  -- Its end takes values in `P`, and so does its restriction to `P`.
  refine rightAnodyneExtensions_le_anodyneExtensions _ (.of_homotopy sq₁.lift sq₁.fac_left
    (sq.lift (ι₁ ≫ sq₁.lift) (p ≫ sq₀.lift) ?_) (sq.lift_fst _ _ _).symm
    (sq.lift (fst ▷ Δ[1] ≫ sq₁.lift) (CartesianMonoidalCategory.fst P Δ[1] ≫ snd) ?_)
    (sq.lift_fst _ _ _).symm)
  · rw [Category.assoc, sq₁.fac_right, ι₁_comp_assoc, H.h₁, Category.assoc]
  · rw [Category.assoc, sq₁.fac_right, ← comp_whiskerRight_assoc, sq.w, comp_whiskerRight_assoc,
      hH, whiskerRight_fst_assoc, Category.comp_id, Category.assoc]

/-- **Right properness** for Kan complexes: the base change of a weak homotopy equivalence between
Kan complexes along a Kan fibration is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_fst_of_isPullback (sq : IsPullback fst snd p w) [Fibration p]
    [KanComplex X] [KanComplex Y] [IsWeakHomotopyEquivalence w] :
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
  have := (anodyneExtensions_of_isPullback sq₂ d.hi).isWeakHomotopyEquivalence
  have := isWeakHomotopyEquivalence_of_rlp_monomorphisms
    ((monomorphisms SSet.{u}).rlp.of_isPullback sq₁.flip hd)
  rw [← sq₁.lift_fst fst (snd ≫ d.i) (by rw [sq.w, Category.assoc, d.fac])]
  infer_instance

/-- Pullbacks of Kan complexes along Kan fibrations are invariant under weak homotopy equivalence:
a map from the cospan `E ⟶ X ⟵ Y` to the cospan `E' ⟶ X' ⟵ Y'` of Kan complexes, where
`E ⟶ X` and `E' ⟶ X'` are Kan fibrations, whose three components are weak homotopy equivalences
induces a weak homotopy equivalence of the pullbacks. -/
theorem isWeakHomotopyEquivalence_of_isPullback_of_isPullback
    {E' X' Y' P' : SSet.{u}} {fst' : P' ⟶ E'} {snd' : P' ⟶ Y'} {p' : E' ⟶ X'} {w' : Y' ⟶ X'}
    [KanComplex X] [KanComplex Y] [KanComplex X'] [KanComplex Y'] [Fibration p] [Fibration p']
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
  let Q := pullback (pullback.snd p' x) w
  have sqY : IsPullback (pullback.fst _ _ : Q ⟶ _) (pullback.snd _ _) (pullback.snd p' x) w :=
    .of_hasPullback _ _
  let g₁ : P ⟶ Q := pullback.lift (fst ≫ pullback.lift e p hp) snd (by simp [sq.w])
  have : IsWeakHomotopyEquivalence g₁ :=
    ((isHomotopyEquivalenceOver_of_isWeakHomotopyEquivalence
      (pullback.lift_snd e p hp)).of_isPullback sq sqY
        (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)).isWeakHomotopyEquivalence
  -- What remains is the base change of `y` along the Kan fibration `snd'`.
  have : Fibration snd' :=
    (fibration_iff _).2 ((fibrations SSet.{u}).of_isPullback sq' (mem_fibrations p'))
  let g₂ : Q ⟶ P' := sq'.lift (pullback.fst _ _ ≫ pullback.fst _ _) (pullback.snd _ _ ≫ y)
    (by simp only [Category.assoc, hw, pullback.condition, pullback.condition_assoc])
  have sqP : IsPullback g₂ (pullback.snd _ _) snd' y :=
    .of_right (by simpa only [g₂, IsPullback.lift_fst, hw] using sqY.paste_horiz sqX)
      (sq'.lift_snd _ _ _) sq'
  have := isWeakHomotopyEquivalence_fst_of_isPullback sqP
  have hf : g₁ ≫ g₂ = f := sq'.hom_ext (by simp [g₁, g₂, hfst]) (by simp [g₁, g₂, hsnd])
  rw [← hf]
  infer_instance

end SSet
