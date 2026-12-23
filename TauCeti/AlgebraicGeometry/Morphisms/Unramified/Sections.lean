/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.Unramified.Basic
import Mathlib.AlgebraicGeometry.Morphisms.IsIso

/-!
# Splitting unramified morphisms by sections

For an unramified morphism, sections are open immersions. To exhibit a decomposition
into copies of the base it therefore suffices to label the points in each fibre by
sections, with every point occurring exactly once. This works over a nonreduced base
and with an arbitrary small family of sections.
-/

public section

open CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry

universe u v
namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} {ι : Type v} [Small.{u} ι]

/-- A section which is an open immersion is determined among sections by its image.
The competing section only has to land in that image. -/
theorem eq_of_comp_eq_id_of_range_subset {f : X ⟶ S} {s t : S ⟶ X}
    [IsOpenImmersion t] (hs : s ≫ f = 𝟙 _) (ht : t ≫ f = 𝟙 _)
    (h : Set.range s ⊆ Set.range t) : s = t := by
  let l := IsOpenImmersion.lift t s h
  have hl : l ≫ t = s := IsOpenImmersion.lift_fac _ _ _
  have he : l = 𝟙 S := by
    rw [← Category.comp_id l, ← ht, ← Category.assoc, hl, hs, ht]
  simpa [he] using hl.symm

/-- A family of sections of an unramified morphism exhibits its source as a disjoint
union of copies of the base exactly when each point lies on a unique section. -/
theorem isIso_sigmaDesc_iff_existsUnique_section (f : X ⟶ S) [Unramified f]
    (s : ι → (S ⟶ X)) (hs : ∀ i, s i ≫ f = 𝟙 _) :
    IsIso (Sigma.desc s) ↔ ∀ x : X, ∃! i, s i (f x) = x := by
  have hf (i : ι) (t : S) : f (s i t) = t := by rw [← comp_apply, hs]; rfl
  have hi (i : ι) (t : S) : Sigma.desc s (Sigma.ι (fun _ ↦ S) i t) = s i t := by
    rw [← comp_apply, Sigma.ι_comp_desc]
  constructor
  · intro h x
    obtain ⟨y, rfl⟩ := (Sigma.desc s).surjective x
    obtain ⟨i, t, rfl⟩ : ∃ (i : ι) (t : S), Sigma.ι (fun _ : ι ↦ S) i t = y :=
      (sigmaOpenCover (fun _ : ι ↦ S)).exists_eq y
    rw [hi, hf]
    refine ⟨i, rfl, fun j hj ↦ ?_⟩
    change s j t = s i t at hj
    rw [← hi j, ← hi i, (Sigma.desc s).isOpenEmbedding.injective.eq_iff,
      sigmaι_eq_iff] at hj
    exact congrArg Sigma.fst hj
  · intro h
    have : ∀ i, IsOpenImmersion (s i) := fun i ↦ (s i).isOpenImmersion_of_comp_eq_id (hs i)
    refine (isIso_iff_isOpenImmersion_and_surjective _).mpr
      ⟨isOpenImmersion_sigmaDesc _ _ ?_, ⟨fun x ↦ ?_⟩⟩
    · intro i j hij
      apply Set.disjoint_left.mpr
      rintro x ⟨t, ht⟩ ⟨u, hu⟩
      exact hij ((h x).unique (by rw [← ht, hf]) (by rw [← hu, hf]))
    · obtain ⟨i, hx⟩ := (h x).exists
      exact ⟨Sigma.ι (fun _ ↦ S) i (f x), (hi i _).trans hx⟩

/-- Over a one-point base, a family of sections splits an unramified morphism exactly
when the corresponding points label the source bijectively. -/
theorem isIso_sigmaDesc_iff_bijective_of_subsingleton [Subsingleton S]
    (f : X ⟶ S) [Unramified f] (s : ι → (S ⟶ X)) (hs : ∀ i, s i ≫ f = 𝟙 _) (t : S) :
    IsIso (Sigma.desc s) ↔ Function.Bijective (fun i ↦ s i t) := by
  rw [f.isIso_sigmaDesc_iff_existsUnique_section s hs, Function.bijective_iff_existsUnique]
  exact forall_congr' fun x ↦ by rw [Subsingleton.elim (f x) t]

end AlgebraicGeometry.Scheme.Hom
