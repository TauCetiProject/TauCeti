/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.GammaSpace.Localization
public import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.MappingSpace

/-!
# Detecting level equivalences at the pointed singleton

The Segal equivalences reduce the comparison to a finite power of the
singleton component. The result requires specialness alone.
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory HomotopicalAlgebra SSet.modelCategoryQuillen

namespace SSet

/-- Apply a simplicial map in each coordinate of a finite power. -/
def finitePowerMap {K L : SSet.{u}} (f : K ⟶ L) (n : ℕ) :
    K.finitePower n ⟶ L.finitePower n where
  app d := ↾fun x i ↦ f.app d (x i)
  naturality d e g := by
    ext x
    funext i
    exact f.naturality_apply g (x i)

/-- Split off the first coordinate of a nonempty power. -/
def finitePowerSucc (K : SSet.{u}) (n : ℕ) :
    K.finitePower (n + 1) ≅ K ⊗ K.finitePower n :=
  NatIso.ofComponents (fun d ↦
    (Fin.consEquiv (n := n) (fun _ ↦ K.obj d)).symm.toIso) (fun _ ↦ by
      ext x
      rfl)

/-- Weak equivalences are preserved by all finite powers. -/
instance weakEquivalence_finitePowerMap {K L : SSet.{u}} (f : K ⟶ L)
    [WeakEquivalence f] (n : ℕ) : WeakEquivalence (finitePowerMap f n) := by
  induction n with
  | zero =>
    have (d : SimplexCategoryᵒᵖ) : IsIso ((finitePowerMap f 0).app d) := by
      apply (ConcreteCategory.isIso_iff_bijective _).mpr
      change Function.Bijective (fun x : Fin 0 → K.obj d ↦ fun i ↦ f.app d (x i))
      exact Function.bijective_of_subsingleton' _
    have := NatIso.isIso_of_isIso_app (finitePowerMap f 0)
    infer_instance
  | succ n ih =>
    have he : finitePowerMap f (n + 1) ≫ (L.finitePowerSucc n).hom =
        (K.finitePowerSucc n).hom ≫ (f ▷ K.finitePower n) ≫ L ◁ finitePowerMap f n := by
      ext d x <;> rfl
    have : WeakEquivalence (finitePowerMap f (n + 1) ≫ (L.finitePowerSucc n).hom) := by
      rw [he]
      infer_instance
    exact weakEquivalence_of_postcomp _ (L.finitePowerSucc n).hom

end SSet

namespace TauCeti.GammaSpace

/-- The projections defining the Segal maps commute with all maps of diagrams. -/
theorem segalMap_naturality {X Y : Diagram.{u}} (f : X ⟶ Y) (b : FinPointed.{0}) :
    f.app b ≫ segalMap Y b =
      segalMap X b ≫ SSet.finitePowerMap (f.app (.mk 1)) b.len := by
  ext d x
  funext i
  exact ConcreteCategory.congr_hom (NatTrans.congr_app
    (f.naturality (FinPointed.ρ i)).symm d) x

/-- For special diagrams a weak equivalence at the pointed singleton is
a weak equivalence in every arity. -/
theorem weakEquivalence_app_of_one {X Y : Diagram.{u}} (f : X ⟶ Y)
    (hX : IsSpecial X) (hY : IsSpecial Y) (hf : WeakEquivalence (f.app (.mk 1)))
    (b : FinPointed.{0}) : WeakEquivalence (f.app b) := by
  have := hX b
  have := hY b
  have : WeakEquivalence (f.app b ≫ segalMap Y b) := by
    rw [segalMap_naturality]
    infer_instance
  exact weakEquivalence_of_postcomp _ (segalMap Y b)

end TauCeti.GammaSpace
end
