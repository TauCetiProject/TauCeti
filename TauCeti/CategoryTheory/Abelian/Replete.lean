/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Refinements
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import TauCeti.CategoryTheory.Limits.Replete
public import TauCeti.CategoryTheory.Preadditive.TowerDifference
import TauCeti.CategoryTheory.Functor.InverseSystem

/-!
# Replete abelian categories and `lim¹` of epimorphic towers

For a tower `F₀ ← F₁ ← ⋯` in a preadditive category with countable products, the cokernel of the
product–difference map `1 - s` of `∏ₙ Fₙ` (`CategoryTheory.Functor.towerDifference`) is `lim¹` of
the tower, and its kernel is the limit. This file shows that repleteness is exactly the vanishing
of `lim¹` for towers with epimorphic transitions, together with the exactness of countable
products: an abelian category with countable products is replete if and only if it satisfies
`CountableAB4Star` and the product–difference map of every tower with epimorphic transitions is
an epimorphism (`TauCeti.isReplete_iff_countableAB4Star_and_epi_towerDifference`). Together with
`CategoryTheory.Functor.isLimitKernelForkOfIsLimit`, this says that in a replete abelian category
the limit of a tower `F` with epimorphic transitions sits in a short exact sequence
`0 ⟶ lim F ⟶ ∏ₙ Fₙ ⟶ ∏ₙ Fₙ ⟶ 0`, as for modules.

## Main results

* `TauCeti.IsReplete.epi_towerDifference`: in a replete preadditive category with binary
  biproducts, the product–difference map of a tower with epimorphic transitions is an
  epimorphism.
* `TauCeti.isReplete_of_epi_towerDifference`: conversely, an abelian category with exact countable
  products in which these product–difference maps are epimorphisms is replete.
* `TauCeti.isReplete_iff_countableAB4Star_and_epi_towerDifference`: the characterisation.

## Implementation notes

For `TauCeti.IsReplete.epi_towerDifference`, let `T = ∏ₖ Fₖ` and consider the tower
`Pₙ = Fₙ ⊞ T` with transitions `(a, t) ↦ (fₙ a + πₙ t, t)`, which are epimorphisms: each is
`fₙ ⊞ 1` followed by a unipotent automorphism. The maps `T ⟶ Pₙ`, `x ↦ (πₙ x, (1 - s) x)`, form a
limit cone, since a compatible family `(xₙ, t)` satisfies `xₙ - fₙ xₙ₊₁ = πₙ t`, that is
`(1 - s) x = t`. Repleteness makes the projection `(π₀, 1 - s)` of this limit cone to `P₀` an
epimorphism, and hence also `1 - s`.

For the converse, the kernels `Kₙ` of the composites `Fₙ ⟶ F₀` form a tower with epimorphic
transitions. A diagram chase up to refinements
(`CategoryTheory.epi_iff_surjective_up_to_refinements`) lifts a map to `F₀` first to `∏ₙ Fₙ`, by
the exactness of countable products, and then corrects the lift by an element of `∏ₙ Kₙ` into the
kernel of `1 - s`, which is the limit of the tower, using that the product–difference map of `K` is
an epimorphism.

## References

* B. Bhatt and P. Scholze, *The pro-étale topology for schemes*, Astérisque 369 (2015),
  Propositions 3.1.9 and 3.1.10, for the implication from repleteness in a replete topos.
* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994, §3.5,
  for `lim¹` of a tower as the cokernel of `1 - s`.
-/

public section

noncomputable section

universe v u

open CategoryTheory Limits Opposite

namespace TauCeti

variable {C : Type u} [Category.{v} C]

namespace IsReplete

section Preadditive

variable [Preadditive C] [HasBinaryBiproducts C] (F : ℕᵒᵖ ⥤ C)
  [HasProduct fun n : ℕ ↦ F.obj (op n)]

/-- The transition `Fₙ₊₁ ⊞ T ⟶ Fₙ ⊞ T`, `(a, t) ↦ (fₙ a + πₙ t, t)`, of the auxiliary tower used
in the proof of `TauCeti.IsReplete.epi_towerDifference`, where `T = ∏ₖ Fₖ`. -/
private def auxTransition (n : ℕ) :
    F.obj (op (n + 1)) ⊞ ∏ᶜ (fun k : ℕ ↦ F.obj (op k)) ⟶
      F.obj (op n) ⊞ ∏ᶜ (fun k : ℕ ↦ F.obj (op k)) :=
  biprod.map (F.map (homOfLE (Nat.le_add_right n 1)).op) (𝟙 _) ≫
    (Biprod.unipotentLower (Pi.π (fun k : ℕ ↦ F.obj (op k)) n)).hom

@[reassoc (attr := simp)]
private lemma auxTransition_fst (n : ℕ) :
    auxTransition F n ≫ biprod.fst =
      biprod.fst ≫ F.map (homOfLE (Nat.le_add_right n 1)).op +
        biprod.snd ≫ Pi.π (fun k : ℕ ↦ F.obj (op k)) n := by
  simp [auxTransition, Biprod.ofComponents]

@[reassoc (attr := simp)]
private lemma auxTransition_snd (n : ℕ) : auxTransition F n ≫ biprod.snd = biprod.snd := by
  simp [auxTransition, Biprod.ofComponents]

private lemma epi_auxTransition (n : ℕ) [Epi (F.map (homOfLE (Nat.le_add_right n 1)).op)] :
    Epi (auxTransition F n) := by
  rw [auxTransition]
  infer_instance

/-- The auxiliary tower `Pₙ = Fₙ ⊞ ∏ₖ Fₖ`. -/
private abbrev auxTower : ℕᵒᵖ ⥤ C :=
  Functor.ofOpSequence (X := fun n ↦ F.obj (op n) ⊞ ∏ᶜ fun k : ℕ ↦ F.obj (op k)) (auxTransition F)

/-! The terms of `auxTower F` are biproducts only up to unfolding `Functor.ofOpSequence`, so the
projections and the constructor are restated with the terms of the tower as their types. -/

/-- The projection `Pₙ ⟶ Fₙ`. -/
private def auxFst (n : ℕ) : (auxTower F).obj (op n) ⟶ F.obj (op n) := biprod.fst

/-- The projection `Pₙ ⟶ ∏ₖ Fₖ`. -/
private def auxSnd (n : ℕ) : (auxTower F).obj (op n) ⟶ ∏ᶜ fun k : ℕ ↦ F.obj (op k) :=
  biprod.snd

/-- The map into `Pₙ` with components `a` and `t`. -/
private def auxLift {Z : C} (n : ℕ) (a : Z ⟶ F.obj (op n))
    (t : Z ⟶ ∏ᶜ fun k : ℕ ↦ F.obj (op k)) : Z ⟶ (auxTower F).obj (op n) :=
  biprod.lift a t

@[reassoc (attr := simp)]
private lemma auxLift_fst {Z : C} (n : ℕ) (a : Z ⟶ F.obj (op n))
    (t : Z ⟶ ∏ᶜ fun k : ℕ ↦ F.obj (op k)) : auxLift F n a t ≫ auxFst F n = a :=
  biprod.lift_fst a t

@[reassoc (attr := simp)]
private lemma auxLift_snd {Z : C} (n : ℕ) (a : Z ⟶ F.obj (op n))
    (t : Z ⟶ ∏ᶜ fun k : ℕ ↦ F.obj (op k)) : auxLift F n a t ≫ auxSnd F n = t :=
  biprod.lift_snd a t

private lemma auxTower_hom_ext {Z : C} {n : ℕ} {f g : Z ⟶ (auxTower F).obj (op n)}
    (h₁ : f ≫ auxFst F n = g ≫ auxFst F n) (h₂ : f ≫ auxSnd F n = g ≫ auxSnd F n) : f = g :=
  biprod.hom_ext _ _ h₁ h₂

@[reassoc]
private lemma auxTower_map_fst (n : ℕ) :
    (auxTower F).map (homOfLE (Nat.le_add_right n 1)).op ≫ auxFst F n =
      auxFst F (n + 1) ≫ F.map (homOfLE (Nat.le_add_right n 1)).op +
        auxSnd F (n + 1) ≫ Pi.π (fun k : ℕ ↦ F.obj (op k)) n := by
  rw [Functor.ofOpSequence_map_homOfLE_succ]
  exact auxTransition_fst F n

@[reassoc]
private lemma auxTower_map_snd (n : ℕ) :
    (auxTower F).map (homOfLE (Nat.le_add_right n 1)).op ≫ auxSnd F n = auxSnd F (n + 1) := by
  rw [Functor.ofOpSequence_map_homOfLE_succ]
  exact auxTransition_snd F n

/-- The cone over `auxTower F` with vertex `∏ₖ Fₖ` and projections `x ↦ (πₙ x, (1 - s) x)`. -/
private abbrev auxCone : Cone (auxTower F) where
  pt := ∏ᶜ fun k : ℕ ↦ F.obj (op k)
  π := NatTrans.ofOpSequence
    (fun n ↦ auxLift F n (Pi.π (fun k : ℕ ↦ F.obj (op k)) n) F.towerDifference) fun n ↦
      auxTower_hom_ext F (by simp [auxTower_map_fst, -Functor.ofOpSequence_map_homOfLE_succ])
        (by simp [auxTower_map_snd, -Functor.ofOpSequence_map_homOfLE_succ])

@[simp]
private lemma auxCone_π_app (n : ℕ) :
    (auxCone F).π.app (op n) =
      auxLift F n (Pi.π (fun k : ℕ ↦ F.obj (op k)) n) F.towerDifference :=
  rfl

/-- The second components of the legs of a cone over `auxTower F` all agree. -/
@[reassoc]
private lemma π_app_auxSnd (s : Cone (auxTower F)) (n : ℕ) :
    s.π.app (op n) ≫ auxSnd F n = s.π.app (op 0) ≫ auxSnd F 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← ih, ← s.w (homOfLE (Nat.le_add_right n 1)).op, Category.assoc, auxTower_map_snd]

/-- `auxCone F` is a limit cone: a compatible family `(xₙ, t)` has `(1 - s) x = t`. -/
private def isLimitAuxCone : IsLimit (auxCone F) where
  lift s := Pi.lift fun n ↦ s.π.app (op n) ≫ auxFst F n
  fac s := by
    rintro ⟨n⟩
    -- The cone condition on first components reads `xₘ = fₘ xₘ₊₁ + πₘ t`.
    have hw (m : ℕ) := s.w (homOfLE (Nat.le_add_right m 1)).op =≫ auxFst F m
    simp only [Category.assoc, auxTower_map_fst, Preadditive.comp_add] at hw
    refine auxTower_hom_ext F (by simp) (Pi.hom_ext _ _ fun m ↦ ?_)
    simp only [NatTrans.ofOpSequence_app, Category.assoc, auxLift_snd, Functor.towerDifference_π,
      Preadditive.comp_sub, Pi.lift_comp_π_assoc, Pi.lift_comp_π]
    rw [π_app_auxSnd_assoc F s n, ← π_app_auxSnd_assoc F s (m + 1), ← hw m]
    abel
  uniq s f hf := Pi.hom_ext _ _ fun n ↦ by
    rw [Pi.lift_comp_π, ← hf (op n), auxCone_π_app, Category.assoc, auxLift_fst]

/-- **`lim¹` of epimorphic towers vanishes in a replete category.** In a replete preadditive
category with binary biproducts, the product–difference map `1 - s` of `∏ₙ Fₙ` is an epimorphism
for every tower `F` with epimorphic transitions. -/
theorem epi_towerDifference [IsReplete C]
    (hF : ∀ n, Epi (F.map (homOfLE (Nat.le_succ n)).op)) : Epi F.towerDifference := by
  have hP (n : ℕ) : Epi ((auxTower F).map (homOfLE (Nat.le_succ n)).op) := by
    have : Epi (F.map (homOfLE (Nat.le_add_right n 1)).op) := hF n
    rw [Functor.ofOpSequence_map_homOfLE_succ]
    exact epi_auxTransition F n
  have := epi_π_app_zero hP (isLimitAuxCone F)
  have : Epi (auxSnd F 0) := inferInstanceAs (Epi biprod.snd)
  have h : (auxCone F).π.app (op 0) ≫ auxSnd F 0 = F.towerDifference := by simp
  rw [← h]
  infer_instance

end Preadditive

end IsReplete

section Abelian

variable (F : ℕᵒᵖ ⥤ C)

/-- The composite transition `Fₙ ⟶ F₀`. -/
private abbrev toZero (n : ℕ) : F.obj (op n) ⟶ F.obj (op 0) :=
  F.map (homOfLE (Nat.zero_le n)).op

@[reassoc (attr := simp)]
private lemma map_toZero {m n : ℕᵒᵖ} (f : m ⟶ n) :
    F.map f ≫ toZero F n.unop = toZero F m.unop := by
  rw [← F.map_comp]
  exact congrArg F.map (Quiver.Hom.unop_inj (Subsingleton.elim _ _))

private lemma toZero_zero : toZero F 0 = 𝟙 _ := by
  simp [toZero]

variable [Abelian C]

/-- The tower of the kernels of the composite transitions `Fₙ ⟶ F₀`, with the maps induced by the
transitions of `F`. -/
private abbrev kernelTower : ℕᵒᵖ ⥤ C where
  obj n := kernel (toZero F n.unop)
  map {m n} f := kernel.lift (toZero F n.unop) (kernel.ι (toZero F m.unop) ≫ F.map f) (by simp)
  map_id _ := by
    ext
    simp
  map_comp _ _ := by
    ext
    simp

/-- The inclusion of the tower of kernels of the maps `Fₙ ⟶ F₀` into `F`. -/
private abbrev kernelTowerι : kernelTower F ⟶ F where
  app n := kernel.ι (toZero F n.unop)
  naturality _ _ _ := kernel.lift_ι _ _ _

/-- The tower of kernels of the maps `Fₙ ⟶ F₀` has epimorphic transitions when `F` has: this is
the snake lemma for the map from `Fₙ₊₁ ⟶ F₀` to `Fₙ ⟶ F₀`. -/
private lemma epi_kernelTower_map (hF : ∀ n, Epi (F.map (homOfLE (Nat.le_succ n)).op)) (n : ℕ) :
    Epi ((kernelTower F).map (homOfLE (Nat.le_succ n)).op) := by
  refine (epi_iff_surjective_up_to_refinements _).2 fun A a ↦ ?_
  have : Epi (F.map (homOfLE (Nat.le_add_right n 1)).op) := hF n
  obtain ⟨A', π, _, b, hb⟩ := surjective_up_to_refinements_of_epi
    (F.map (homOfLE (Nat.le_add_right n 1)).op) (a ≫ kernel.ι (toZero F n))
  have hb' : b ≫ toZero F (n + 1) = 0 := by
    rw [← map_toZero F (homOfLE (Nat.le_add_right n 1)).op, ← Category.assoc, ← hb]
    simp
  refine ⟨A', π, inferInstance, kernel.lift _ b hb', ?_⟩
  rw [← cancel_mono (kernel.ι (toZero F n))]
  simpa using hb

omit [Abelian C] in
/-- The composite transitions `Fₙ ⟶ F₀` of a tower with epimorphic transitions are
epimorphisms. -/
private lemma epi_toZero (hF : ∀ n, Epi (F.map (homOfLE (Nat.le_succ n)).op)) (n : ℕ) :
    Epi (toZero F n) := by
  induction n with
  | zero =>
    rw [toZero_zero]
    infer_instance
  | succ n ih =>
    rw [← map_toZero F (homOfLE (Nat.le_add_right n 1)).op]
    have := hF n
    exact epi_comp _ _

variable [HasCountableProducts C]

/-- With exact countable products, a map `a` to `F₀` lifts, up to refinement, to a map to `∏ₙ Fₙ`
whose components all map to `a`. -/
private lemma exists_lift_toZero [CountableAB4Star C]
    (hF : ∀ n, Epi (F.map (homOfLE (Nat.le_succ n)).op)) {A : C} (a : A ⟶ F.obj (op 0)) :
    ∃ (A' : C) (π : A' ⟶ A) (_ : Epi π) (z : A' ⟶ ∏ᶜ fun n : ℕ ↦ F.obj (op n)),
      ∀ n, z ≫ Pi.π _ n ≫ toZero F n = π ≫ a := by
  let φ : Discrete.functor (fun n : ℕ ↦ F.obj (op n)) ⟶ Discrete.functor fun _ ↦ F.obj (op 0) :=
    Discrete.natTrans fun n ↦ toZero F n.as
  have : ∀ j, Epi (φ.app j) := fun j ↦ epi_toZero F hF j.as
  have : Epi φ := NatTrans.epi_of_epi_app _
  -- `lim` over `Discrete ℕ` preserves epimorphisms, and `Limits.Pi.map` is by definition `limMap`
  -- of the induced natural transformation of discrete diagrams, that is, `lim.map φ`.
  have : Epi (Limits.Pi.map (toZero F)) := (lim.map_epi φ :)
  obtain ⟨A', π, _, z, hz⟩ :=
    surjective_up_to_refinements_of_epi (Limits.Pi.map (toZero F)) (Pi.lift fun _ ↦ a)
  exact ⟨A', π, inferInstance, z, fun n ↦ by simpa using (hz =≫ Pi.π _ n).symm⟩

/-- **Converse to `TauCeti.IsReplete.epi_towerDifference`.** An abelian category with exact
countable products, in which the product–difference map of every tower with epimorphic
transitions is an epimorphism, is replete. -/
theorem isReplete_of_epi_towerDifference [CountableAB4Star C]
    (h : ∀ F : ℕᵒᵖ ⥤ C, (∀ n, Epi (F.map (homOfLE (Nat.le_succ n)).op)) →
      Epi F.towerDifference) : IsReplete C where
  epi_π_app_zero {F} hF {c} hc := by
    rw [epi_iff_surjective_up_to_refinements]
    intro A a
    -- Lift `a` to `z : A' ⟶ ∏ₙ Fₙ` whose components all map to `a` in `F₀`.
    obtain ⟨A', π, _, z, hz'⟩ := exists_lift_toZero F hF a
    -- The image of `z` under `1 - s` lies in `∏ₙ Kₙ`; lift it along `1 - s` for `K`.
    let u : A' ⟶ ∏ᶜ fun n : ℕ ↦ (kernelTower F).obj (op n) :=
      Pi.lift fun n ↦ kernel.lift (toZero F n) (z ≫ F.towerDifference ≫ Pi.π _ n) (by
        simp [Preadditive.sub_comp, hz'])
    have hu : u ≫ Limits.Pi.map (fun n ↦ (kernelTowerι F).app (op n)) =
        z ≫ F.towerDifference :=
      Pi.hom_ext _ _ fun n ↦ by
        simp [u]
    have := h _ (epi_kernelTower_map F hF)
    obtain ⟨A'', π', _, w, hw⟩ :=
      surjective_up_to_refinements_of_epi (kernelTower F).towerDifference u
    -- The corrected lift `x` is killed by `1 - s`, so it factors through the limit.
    have hx : (π' ≫ z - w ≫ Limits.Pi.map (fun n ↦ (kernelTowerι F).app (op n))) ≫
        F.towerDifference = 0 := by
      rw [Preadditive.sub_comp, Category.assoc, Category.assoc,
        ← Functor.towerDifference_naturality, ← reassoc_of% hw, hu, sub_self]
    obtain ⟨l, hl⟩ :=
      KernelFork.IsLimit.lift' (Functor.isLimitKernelForkOfIsLimit hc) _ hx
    refine ⟨A'', π' ≫ π, inferInstance, l, ?_⟩
    have hl0 : l ≫ c.π.app (op 0) =
        (π' ≫ z - w ≫ Limits.Pi.map (fun n ↦ (kernelTowerι F).app (op n))) ≫ Pi.π _ 0 := by
      rw [← hl]
      simp
    have hι : kernel.ι (toZero F 0) = 0 := by
      simpa [toZero_zero] using kernel.condition (toZero F 0)
    have hz0 : z ≫ Pi.π _ 0 = π ≫ a := by
      simpa [toZero_zero] using hz' 0
    simp [hl0, Preadditive.sub_comp, hι, hz0]

/-- **Characterisation of replete abelian categories.** An abelian category with countable
products is replete if and only if its countable products are exact and every tower with
epimorphic transitions has vanishing `lim¹`, that is, its product–difference map is an
epimorphism. -/
theorem isReplete_iff_countableAB4Star_and_epi_towerDifference :
    IsReplete C ↔ CountableAB4Star C ∧ ∀ F : ℕᵒᵖ ⥤ C,
      (∀ n, Epi (F.map (homOfLE (Nat.le_succ n)).op)) → Epi F.towerDifference :=
  ⟨fun _ ↦ ⟨inferInstance, fun F hF ↦ IsReplete.epi_towerDifference F hF⟩,
    fun ⟨_, h⟩ ↦ isReplete_of_epi_towerDifference h⟩

end Abelian

end TauCeti
