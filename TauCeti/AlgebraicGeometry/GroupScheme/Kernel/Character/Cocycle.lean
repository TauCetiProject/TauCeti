/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Kernel.Basic
public import TauCeti.AlgebraicGeometry.GroupScheme.MultiplicativeGroup
public import TauCeti.AlgebraicGeometry.LineBundle.Cocycle

/-!
# The unit cocycle of a kernel character

For a group-scheme homomorphism over any base, a character of the kernel evaluates on the
difference of two lifts of the same point. These values form the cocycle used for line bundle
descent in `GroupScheme.Kernel.Character.Descent`. The construction applies to the full kernel
in the dual isogeny theorem of Milne, *Abelian Varieties*, I, Theorem 9.1.
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory MonObj
  TauCeti.GroupScheme

namespace TauCeti.GroupScheme

open TauCeti.AlgebraicGeometry

universe u

noncomputable section

variable {S : Scheme.{u}} {G H : Grp (Over S)} (f : G ⟶ H)
  (χ : Limits.kernel f ⟶ Gm S)

private abbrev overTest {Y : Scheme.{u}} (p : Y ⟶ H.X.left) : Over S := Over.mk (p ≫ H.X.hom)

private def leg {Y : Scheme.{u}} (p : Y ⟶ H.X.left) (a : Y ⟶ G.X.left)
    (ha : a ≫ f.hom.hom.left = p) : overTest p ⟶ G.X :=
  Over.homMk a (by rw [← f.hom.hom.w, ← Category.assoc, ha]; rfl)

private theorem leg_comp_eq {Y : Scheme.{u}} (p : Y ⟶ H.X.left) (a b : Y ⟶ G.X.left)
    (ha : a ≫ f.hom.hom.left = p) (hb : b ≫ f.hom.hom.left = p) :
    leg f p a ha ≫ f.hom.hom = leg f p b hb ≫ f.hom.hom :=
  Over.OverMorphism.ext (ha.trans hb.symm)

private def kernelCharacterValue {Y : Scheme.{u}} (p : Y ⟶ H.X.left) (a b : Y ⟶ G.X.left)
    (ha : a ≫ f.hom.hom.left = p) (hb : b ≫ f.hom.hom.left = p) : Γ(Y, ⊤) :=
  (Gm.pointsMulEquiv (overTest p)
    (kernelDifference f (leg f p a ha) (leg f p b hb)
      (leg_comp_eq f p a b ha hb) ≫ χ.hom.hom)).val

private theorem kernelCharacterValue_eq {Y : Scheme.{u}} (p : Y ⟶ H.X.left)
    (a b : Y ⟶ G.X.left) (ha : a ≫ f.hom.hom.left = p) (hb : b ≫ f.hom.hom.left = p) :
    kernelCharacterValue f χ p a b ha hb =
      kernelCharacterValue f χ _ a b rfl (hb.trans ha.symm) := by
  subst p
  rfl

private theorem kernelCharacterValue_naturality {Y Z : Scheme.{u}} (g : Z ⟶ Y)
    (p : Y ⟶ H.X.left) (a b : Y ⟶ G.X.left)
    (ha : a ≫ f.hom.hom.left = p) (hb : b ≫ f.hom.hom.left = p) :
    g.appTop (kernelCharacterValue f χ p a b ha hb) =
      kernelCharacterValue f χ (g ≫ p) (g ≫ a) (g ≫ b) (by simp [ha]) (by simp [hb]) := by
  let g' : overTest (g ≫ p) ⟶ overTest p := Over.homMk g (by simp)
  have h : g' ≫ kernelDifference f (leg f p a ha) (leg f p b hb) (leg_comp_eq f p a b ha hb) =
      kernelDifference f (leg f (g ≫ p) (g ≫ a) (by simp [ha]))
        (leg f (g ≫ p) (g ≫ b) (by simp [hb]))
        (leg_comp_eq f _ _ _ (by simp [ha]) (by simp [hb])) := by
    apply kernel_hom_ext
    rw [Category.assoc, kernelDifference_ι, kernelDifference_ι, MonObj.comp_mul, GrpObj.comp_inv]
    -- Composition in the slice gives the two legs with underlying maps `g ≫ a` and `g ≫ b`.
    rfl
  unfold kernelCharacterValue
  rw [← h, Category.assoc, Gm.pointsMulEquiv_naturality g']
  -- The underlying map of `g'` is `g`, and the unit map acts on values by `g.appTop`.
  rfl

/-- The character of the difference of two lifts defines a unit cocycle on the homomorphism.
Its values and cocycle identities apply to nonreduced test schemes as well. -/
def kernelCharacterCocycle : UnitCocycle (fun _ : Unit ↦ f.hom.hom.left) where
  val _ _ _ a b h := kernelCharacterValue f χ _ a b rfl h.symm
  appTop_val _ _ g _ _ a b h := by
    rw [kernelCharacterValue_naturality, kernelCharacterValue_eq]
  val_self Y _ a := by
    let p := a ≫ f.hom.hom.left
    have h : kernelDifference f (leg f p a rfl) (leg f p a rfl) rfl = 1 := by
      apply kernel_hom_ext
      rw [kernelDifference_ι, inv_mul_cancel, MonObj.one_comp]
    -- The diagonal cocycle is evaluation on the identity difference point.
    change (Gm.pointsMulEquiv (overTest p)
      (kernelDifference f (leg f p a rfl) (leg f p a rfl) rfl ≫ χ.hom.hom)).val = 1
    rw [h, MonObj.one_comp, map_one]
    exact Units.val_one
  val_mul Y _ _ _ a b c hab hbc := by
    let p := a ≫ f.hom.hom.left
    have hb : b ≫ f.hom.hom.left = p := hab.symm
    have hc : c ≫ f.hom.hom.left = p := (hab.trans hbc).symm
    -- Put the three pairs over their common image before multiplying their differences.
    change kernelCharacterValue f χ p a b rfl hb * kernelCharacterValue f χ _ b c rfl _ =
      kernelCharacterValue f χ p a c rfl hc
    rw [← kernelCharacterValue_eq f χ p b c hb hc]
    let a' := leg f p a rfl
    let b' := leg f p b hb
    let c' := leg f p c hc
    have hab' : a' ≫ f.hom.hom = b' ≫ f.hom.hom := leg_comp_eq f p a b rfl hb
    have hbc' : b' ≫ f.hom.hom = c' ≫ f.hom.hom := leg_comp_eq f p b c hb hc
    have hac' := hab'.trans hbc'
    have h : kernelDifference f a' b' hab' * kernelDifference f b' c' hbc' =
        kernelDifference f a' c' hac' := by
      apply kernel_hom_ext
      rw [MonObj.mul_comp, kernelDifference_ι, kernelDifference_ι, kernelDifference_ι]
      group
    -- The cocycle product is the product of character values on two kernel points.
    change (Gm.pointsMulEquiv (overTest p) (kernelDifference f a' b' hab' ≫ χ.hom.hom)).val *
      (Gm.pointsMulEquiv (overTest p) (kernelDifference f b' c' hbc' ≫ χ.hom.hom)).val =
      (Gm.pointsMulEquiv (overTest p) (kernelDifference f a' c' hac' ≫ χ.hom.hom)).val
    rw [← h, MonObj.mul_comp, map_mul]
    exact (Units.val_mul _ _).symm

/-- On a pair of lifts over the base, the cocycle evaluates the character on their difference. -/
theorem kernelCharacterCocycle_val {T : Over S} (a b : T ⟶ G.X)
    (h : a ≫ f.hom.hom = b ≫ f.hom.hom) :
    (kernelCharacterCocycle f χ).val (i₁ := ()) (i₂ := ()) a.left b.left
      (congrArg Over.Hom.left h) =
      (Gm.pointsMulEquiv T (kernelDifference f a b h ≫ χ.hom.hom)).val := by
  let p := a.left ≫ f.hom.hom.left
  have hp : b.left ≫ f.hom.hom.left = p := congrArg Over.Hom.left h.symm
  let j : T ⟶ overTest p := Over.homMk (𝟙 _) (by
    -- The common image determines the new structure morphism of the test scheme.
    change 𝟙 T.left ≫ (a.left ≫ f.hom.hom.left) ≫ H.X.hom = T.hom
    rw [Category.id_comp, Category.assoc, f.hom.hom.w, a.w])
  have ha' : j ≫ leg f p a.left rfl = a := Over.OverMorphism.ext (Category.id_comp _)
  have hb' : j ≫ leg f p b.left hp = b := Over.OverMorphism.ext (Category.id_comp _)
  let z := kernelDifference f (leg f p a.left rfl) (leg f p b.left hp)
    (leg_comp_eq f p a.left b.left rfl hp)
  have hz : j ≫ z = kernelDifference f a b h := by
    apply kernel_hom_ext
    dsimp only [z]
    rw [Category.assoc, kernelDifference_ι, kernelDifference_ι, MonObj.comp_mul,
      GrpObj.comp_inv, ha', hb']
  have he := congrArg Units.val (Gm.pointsMulEquiv_naturality j (z ≫ χ.hom.hom))
  rw [← Category.assoc, hz] at he
  -- This change of structure morphism is the identity on the underlying test scheme.
  change _ = Scheme.Hom.appTop (𝟙 T.left) _ at he
  -- Expose the cocycle value so naturality under that identity gives the equation.
  change (Gm.pointsMulEquiv (overTest p) (z ≫ χ.hom.hom)).val = _
  simpa using he.symm

/-- A character whose associated cocycle has constant value one is the trivial character. -/
theorem kernelCharacter_eq_zero_of_cocycle_val_eq_one
    (hc : ∀ ⦃Y : Scheme.{u}⦄ (a b : Y ⟶ G.X.left)
      (h : a ≫ f.hom.hom.left = b ≫ f.hom.hom.left),
      (kernelCharacterCocycle f χ).val (i₁ := ()) (i₂ := ()) a b h = 1) : χ = 0 := by
  let a : (Limits.kernel f).X ⟶ G.X := 1
  let b := (Limits.kernel.ι f).hom.hom
  have hab : a ≫ f.hom.hom = b ≫ f.hom.hom := by
    dsimp only [a, b]
    rw [MonObj.one_comp, kernel_ι_comp_hom]
  have hz : kernelDifference f a b hab = 𝟙 _ := by
    apply kernel_hom_ext
    rw [kernelDifference_ι, Category.id_comp]
    -- The second point is the kernel inclusion, so the difference with the unit is itself.
    change a⁻¹ * b = b
    simp [a]
  have h := hc a.left b.left (congrArg Over.Hom.left hab)
  rw [kernelCharacterCocycle_val f χ a b hab, hz, Category.id_comp] at h
  apply Grp.hom_ext _ _
  apply (Gm.pointsMulEquiv (Limits.kernel f).X).injective
  apply Units.ext
  rw [Grp.zero_hom, Mon.zero_hom, ← Hom.one_def, map_one]
  exact h

end

end TauCeti.GroupScheme
