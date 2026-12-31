/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Monoidal.Action.Balanced.Product
public import TauCeti.CategoryTheory.Monoidal.Center.Action

/-!
# Central middle multiplication for a given coherent balance

The comparison moves a central actor from the right-module input to the left-module
input. Both induced balances use the inverse half-braiding. The calculation follows
ENO, Fusion categories and homotopy theory, §5.1, p. 233, after (14), with the
balance conventions of Definition 3.1, pp. 220–221, and DSPS Definitions 3.1–3.2,
author manuscript p. 15. No construction of a representing balanced product is assumed.

Integration aided by Muse Spark and Codex.
-/

public section
noncomputable section

namespace TauCeti.BifunctorBalance

open CategoryTheory MonoidalCategory
open scoped MonoidalLeftAction MonoidalRightAction

variable {C : Type*} [Category C] [MonoidalCategory C]
  {M N P : Type*} [Category M] [Category N] [Category P]
  [MonoidalRightAction C M] [MonoidalLeftAction C N]
  {B : M ⥤ N ⥤ P} (b : BifunctorBalance C B)

/-- The induced balance after central multiplication in the left-module variable. -/
@[expose] def leftBalance {z : C} (β : HalfBraiding z) :
    BifunctorBalance C ((middleLeft (C := C) (B := B)).obj z) := by
  letI := β.actionLeftLeftLinear N
  exact b.precomposeLeft (MonoidalLeftAction.actionLeft N z)

/-- The induced right-variable balance, transported from the left-variable balance. -/
@[expose] def rightBalance {z : C} (β : HalfBraiding z) :
    BifunctorBalance C ((middleRight (C := C) (B := B)).obj z) :=
  (b.leftBalance β).transport (b.middleIso.app z)

/-- A central actor moves through the given bifunctor by its prescribed balance. -/
@[expose] def balancedMultiplicationIso {z : C} (β : HalfBraiding z) :
    BalancedIso C (b.rightBalance β) (b.leftBalance β) :=
  (b.leftBalance β).transportIso (b.middleIso.app z)

/-- The right middle multiplication as a balanced bifunctor. -/
@[expose] def rightBifunctor {z : C} (β : HalfBraiding z) : BalancedBifunctor C M N P :=
  ⟨middleRight (C := C) (B := B) |>.obj z, b.rightBalance β⟩

/-- The left middle multiplication as a balanced bifunctor. -/
@[expose] def leftBifunctor {z : C} (β : HalfBraiding z) : BalancedBifunctor C M N P :=
  ⟨middleLeft (C := C) (B := B) |>.obj z, b.leftBalance β⟩

/-- The prescribed comparison in the category of balanced bifunctors. -/
@[expose] def multiplicationIso {z : C} (β : HalfBraiding z) :
    b.rightBifunctor β ≅ b.leftBifunctor β :=
  BalancedBifunctor.isoMk (b.balancedMultiplicationIso β)

/-- A morphism preserving half-braidings induces a balanced map of left middle multiplications. -/
@[expose] def leftMap {z z' : C} (β : HalfBraiding z) (β' : HalfBraiding z')
    (f : z ⟶ z') (hf : ∀ c, f ▷ c ≫ (β'.β c).hom = (β.β c).hom ≫ c ◁ f) :
    b.leftBifunctor β ⟶ b.leftBifunctor β' := by
  letI := β.actionLeftLeftLinear N
  letI := β'.actionLeftLeftLinear N
  letI := β.isLeftLinear_curriedAction_map β' f hf (M := N)
  exact BalancedBifunctor.precomposeLeftMap ⟨B, b⟩
    ((MonoidalLeftAction.curriedAction C N).map f)

/-- Left middle multiplication is functorial in morphisms of the Drinfeld centre. -/
@[expose] def centerLeftFunctor : Center C ⥤ BalancedBifunctor C M N P where
  obj z := b.leftBifunctor z.2
  map f := b.leftMap _ _ f.f f.comm
  map_id z := by
    apply BalancedBifunctor.Hom.ext
    exact (middleLeft (C := C) (B := B)).map_id z.1
  map_comp f g := by
    apply BalancedBifunctor.Hom.ext
    exact (middleLeft (C := C) (B := B)).map_comp f.f g.f

/-- The native right middle map preserves the transported balance. -/
@[expose] def rightMap {z z' : C} (β : HalfBraiding z) (β' : HalfBraiding z')
    (f : z ⟶ z') (hf : ∀ c, f ▷ c ≫ (β'.β c).hom = (β.β c).hom ≫ c ◁ f) :
    b.rightBifunctor β ⟶ b.rightBifunctor β' := by
  let g := (b.multiplicationIso β).hom ≫ b.leftMap β β' f hf ≫ (b.multiplicationIso β').inv
  have h : g.hom = (middleRight (C := C) (B := B)).map f := by
    change ((b.middleIso.app z).hom ≫ (middleLeft (C := C) (B := B)).map f ≫
      (b.middleIso.app z').inv) = (middleRight (C := C) (B := B)).map f
    rw [← Category.assoc, Iso.comp_inv_eq]
    exact (b.middleIso.hom.naturality f).symm
  exact ⟨(middleRight (C := C) (B := B)).map f, by
    intro m c n
    rw [← h]
    exact g.balance m c n⟩

/-- Right middle multiplication is functorial in morphisms of the Drinfeld centre. -/
@[expose] def centerRightFunctor : Center C ⥤ BalancedBifunctor C M N P where
  obj z := b.rightBifunctor z.2
  map f := b.rightMap _ _ f.f f.comm
  map_id z := by
    apply BalancedBifunctor.Hom.ext
    exact (middleRight (C := C) (B := B)).map_id z.1
  map_comp f g := by
    apply BalancedBifunctor.Hom.ext
    exact (middleRight (C := C) (B := B)).map_comp f.f g.f

/-- The middle comparison is a balanced natural isomorphism in the central actor. -/
@[expose] def centerComparison : b.centerRightFunctor ≅ b.centerLeftFunctor :=
  NatIso.ofComponents (fun z => b.multiplicationIso z.2) (fun f => by
    apply BalancedBifunctor.Hom.ext
    exact b.middleIso.hom.naturality f.f)

/-- The centre map has exactly the native right-action underlying transformation. -/
@[simp] theorem centerRightFunctor_map {z z' : Center C} (f : z ⟶ z') :
    (b.centerRightFunctor.map f).hom = (middleRight (C := C) (B := B)).map f.f := rfl

/-- The transported right balance is exactly the inverse-right-lineator formula. -/
theorem rightBalance_formula {z : C} (β : HalfBraiding z) (m : M) (c : C) (n : N) :
    ((b.rightBalance β).iso m c n).hom =
      (B.map (αᵣ m c z).inv).app n ≫ (B.map (m ⊴ᵣ (β.β c).inv)).app n ≫
        (B.map (αᵣ m z c).hom).app n ≫ (b.iso (m ⊙ᵣ z) c n).hom := by
  apply (cancel_mono (b.iso m z (c ⊙ₗ n)).hom).mp
  have h : ((b.rightBalance β).iso m c n).hom ≫ (b.iso m z (c ⊙ₗ n)).hom =
      (b.iso (m ⊙ᵣ c) z n).hom ≫ ((b.leftBalance β).iso m c n).hom :=
    (b.balancedMultiplicationIso β).balance m c n
  calc
    _ = (b.iso (m ⊙ᵣ c) z n).hom ≫ ((b.leftBalance β).iso m c n).hom := h
    _ = _ := by
      symm
      let := β.actionLeftLeftLinear N
      change ((B.map (αᵣ m c z).inv).app n ≫
        (B.map (m ⊴ᵣ (β.β c).inv)).app n ≫ (B.map (αᵣ m z c).hom).app n ≫
        (b.iso (m ⊙ᵣ z) c n).hom) ≫ (b.iso m z (c ⊙ₗ n)).hom =
        (b.iso (m ⊙ᵣ c) z n).hom ≫ (b.iso m c (z ⊙ₗ n)).hom ≫
          (B.obj m).map (Functor.LaxLeftLinear.μₗ
            (MonoidalLeftAction.actionLeft N z) c n)
      rw [HalfBraiding.actionLeftLeftLinear_μₗ]
      change ((B.map (αᵣ m c z).inv).app n ≫
        (B.map (m ⊴ᵣ (β.β c).inv)).app n ≫ (B.map (αᵣ m z c).hom).app n ≫
        (b.iso (m ⊙ᵣ z) c n).hom) ≫ (b.iso m z (c ⊙ₗ n)).hom =
        (b.iso (m ⊙ᵣ c) z n).hom ≫ (b.iso m c (z ⊙ₗ n)).hom ≫
          (B.obj m).map ((αₗ c z n).inv ≫ (β.β c).inv ⊵ₗ n ≫ (αₗ z c n).hom)
      rw [(B.obj m).map_comp, (B.obj m).map_comp]
      simpa only [Category.assoc] using b.crossing_square m c z n (β.β c)

section Linear

variable (R : Type*) [Semiring R] [Preadditive M] [Preadditive N] [Preadditive P]
  [Linear R M] [Linear R N] [Linear R P] [SeparatelyRexLinear R B]

/-- Right middle multiplication retains the separate DSPS properties under its hypotheses. -/
instance {z : C} (β : HalfBraiding z)
    [(MonoidalRightAction.actionRight M z).Additive]
    [(MonoidalRightAction.actionRight M z).Linear R]
    [Limits.PreservesFiniteColimits (MonoidalRightAction.actionRight M z)] :
    SeparatelyRexLinear R (b.rightBifunctor β).toFunctor := by
  change SeparatelyRexLinear R (MonoidalRightAction.actionRight M z ⋙ B)
  infer_instance

/-- Left middle multiplication retains the separate DSPS properties under its hypotheses. -/
instance {z : C} (β : HalfBraiding z)
    [(MonoidalLeftAction.actionLeft N z).Additive]
    [(MonoidalLeftAction.actionLeft N z).Linear R]
    [Limits.PreservesFiniteColimits (MonoidalLeftAction.actionLeft N z)] :
    SeparatelyRexLinear R (b.leftBifunctor β).toFunctor := by
  change SeparatelyRexLinear R (B ⋙ (Functor.whiskeringLeft N N P).obj
    (MonoidalLeftAction.actionLeft N z))
  infer_instance

variable {U : Type*} [Category U] [Preadditive U] [Linear R U]

/-- Descend the actual central comparison through the supplied DSPS representation,
with its balanced factorization and its value on every product representative. -/
@[expose] def descendMultiplication (E : BalancedProductRepresentation R C M N U P)
    {z : C} (β : HalfBraiding z)
    [(MonoidalRightAction.actionRight M z).Additive]
    [(MonoidalRightAction.actionRight M z).Linear R]
    [Limits.PreservesFiniteColimits (MonoidalRightAction.actionRight M z)]
    [(MonoidalLeftAction.actionLeft N z).Additive]
    [(MonoidalLeftAction.actionLeft N z).Linear R]
    [Limits.PreservesFiniteColimits (MonoidalLeftAction.actionLeft N z)] :
    let F : (rexLinearBalanced R (C := C) (M := M) (N := N) (P := P)).FullSubcategory :=
      ⟨b.rightBifunctor β, by
        change SeparatelyRexLinear R (b.rightBifunctor β).toFunctor
        infer_instance⟩
    let G : (rexLinearBalanced R (C := C) (M := M) (N := N) (P := P)).FullSubcategory :=
      ⟨b.leftBifunctor β, by
        change SeparatelyRexLinear R (b.leftBifunctor β).toFunctor
        infer_instance⟩
    E.DescendedIso ((rexLinearBalanced R (C := C) (M := M) (N := N) (P := P)).isoMk
      (X := F) (Y := G) (b.multiplicationIso β)) := E.descend _

end Linear

end TauCeti.BifunctorBalance
