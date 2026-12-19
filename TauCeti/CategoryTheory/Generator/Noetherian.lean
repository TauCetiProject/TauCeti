/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Subobject.NoetherianObject
public import TauCeti.CategoryTheory.Generator.Abelian
public import TauCeti.CategoryTheory.ObjectProperty.Presented
import TauCeti.CategoryTheory.Subobject.Image
import TauCeti.CategoryTheory.Subobject.Limits

/-!
# Finite presentations over a separator

For any separator, the ascending chain condition on subobjects of a target lets us stop
after finitely many summands. In a length category this is induction on the remaining
length of the quotient. Applying the result also to the kernel gives a presentation by
finite sums, suitable for comparison with modules over the endomorphism ring.

See Etingof, Gelaki, Nikshych and Ostrik, *Tensor Categories*, §1.8, and Douglas,
Schommer-Pries and Snyder, *The balanced tensor product of module categories*, Prop. 1.4.
-/

public section

open CategoryTheory Limits

universe v u

attribute [local instance] Abelian.hasFiniteBiproducts

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [Abelian C] {G : C}

/-- A Noetherian object is a quotient of a finite biproduct of copies of any separator. -/
theorem IsSeparator.exists_epi_biproduct (hG : IsSeparator G) (X : C) [IsNoetherianObject X] :
    ∃ (n : ℕ) (p : (⨁ fun _ : Fin n ↦ G) ⟶ X), Epi p := by
  let B (n : ℕ) := ⨁ fun _ : Fin n ↦ G
  suffices ∀ (S : Subobject X) (n : ℕ) (p : B n ⟶ X), S = imageSubobject p →
      ∃ (m : ℕ) (q : B m ⟶ X), Epi q from this _ 0 0 rfl
  intro S
  induction S using WellFounded.induction (wellFounded_gt (α := Subobject X)) with
  | h S ih =>
    rintro n p rfl
    by_cases hp : imageSubobject p = ⊤
    · exact ⟨n, p, (imageSubobject_eq_top_iff_epi p).1 hp⟩
    -- Adjoin one map outside the current image.
    obtain ⟨f, hf⟩ := hG.exists_not_factors_comp (𝟙 X) hp
    rw [Category.comp_id, ← imageSubobject_le_iff_factors] at hf
    let q : B (n + 1) ⟶ X := biproduct.desc
      (Fin.cons (α := fun _ ↦ G ⟶ X) f (fun i ↦ biproduct.ι (fun _ : Fin n ↦ G) i ≫ p))
    let i : B n ⟶ B (n + 1) :=
      biproduct.desc fun j ↦ biproduct.ι (fun _ : Fin (n + 1) ↦ G) j.succ
    have hi : i ≫ q = p := by ext j; simp [i, q]
    have h₀ : biproduct.ι (fun _ : Fin (n + 1) ↦ G) 0 ≫ q = f := by simp [q]
    refine ih (imageSubobject q) (lt_of_le_not_ge ?_ ?_) (n + 1) q rfl
    · exact hi ▸ imageSubobject_comp_le i q
    · exact fun h ↦ hf (h₀ ▸ (imageSubobject_comp_le (biproduct.ι _ 0) q).trans h)

variable [∀ X : C, IsNoetherianObject X]

/-- Over a separator of a Noetherian abelian category, every object has a presentation
by two finite biproducts of copies of the separator. -/
theorem IsSeparator.presented_biproduct_eq_top (hG : IsSeparator G) :
    (ObjectProperty.ofObj fun n : ℕ ↦ ⨁ fun _ : Fin n ↦ G).presented = ⊤ := by
  apply ObjectProperty.presented_eq_top
  intro X
  obtain ⟨n, p, hp⟩ := hG.exists_epi_biproduct X
  exact ⟨_, p, ⟨n⟩, hp⟩

/-- A Noetherian abelian category with a separator is essentially small in its morphism
universe. It suffices to take cokernels of matrices of endomorphisms of the separator. -/
theorem IsSeparator.essentiallySmall (hG : IsSeparator G) : EssentiallySmall.{v} C := by
  let B (n : ℕ) := ⨁ fun _ : Fin n ↦ G
  let Q := ObjectProperty.ofObj fun t : Σ m n : ℕ, B m ⟶ B n ↦ cokernel t.2.2
  rw [essentiallySmall_iff_objectPropertyEssentiallySmall_top]
  refine ⟨Q, inferInstance, ?_⟩
  intro X hX
  obtain ⟨f, c, hc, ⟨m⟩, ⟨n⟩⟩ := hG.presented_biproduct_eq_top.ge X hX
  refine ⟨cokernel f, ?_, ⟨hc.coconePointUniqueUpToIso (colimit.isColimit _)⟩⟩
  exact (ObjectProperty.ofObj_iff _ _).2 ⟨⟨m, n, f⟩, rfl⟩

end CategoryTheory
