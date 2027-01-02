/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Ext.Realization

/-!
# A filtered object with no extensions between its graded pieces is their direct sum

Let `0 = Y₀, Y₁, …, Yₙ` be objects of an abelian category with short exact sequences
`0 → Yᵢ → Yᵢ₊₁ → Zᵢ → 0`. If `Ext¹(Zᵢ, Zⱼ) = 0` for all `j < i`, then `Yₙ` is isomorphic to the
direct sum of the `Zᵢ`.

## Main results

* `CategoryTheory.ShortComplex.ShortExact.nonempty_iso_biproduct_of_subsingleton_ext`: this
  isomorphism.
-/

public section

open CategoryTheory Limits Abelian

universe w v u

namespace CategoryTheory.ShortComplex.ShortExact

-- An abelian category has finite biproducts, but Mathlib does not make this an instance.
attribute [local instance] Abelian.hasFiniteBiproducts

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The direct sum of `n + 1` objects is that of the first `n` and of the last one. -/
private noncomputable def biprodIsoLast {n : ℕ} (Z : Fin (n + 1) → C) :
    (⨁ fun i : Fin n ↦ Z i.castSucc) ⊞ Z (Fin.last n) ≅ ⨁ Z where
  hom := biprod.desc (biproduct.desc fun i ↦ biproduct.ι Z i.castSucc) (biproduct.ι Z (Fin.last n))
  inv := biproduct.desc (Fin.lastCases biprod.inr fun i ↦
    biproduct.ι (fun i : Fin n ↦ Z i.castSucc) i ≫ biprod.inl)
  hom_inv_id := by ext <;> simp
  inv_hom_id := by
    refine biproduct.hom_ext' _ _ fun j ↦ ?_
    induction j using Fin.lastCases <;> simp

/-- **A chain of extensions splits if the graded pieces have no extensions.** Suppose that
`0 → Yᵢ → Yᵢ₊₁ → Zᵢ → 0` is exact for `i < n`, that `Y₀ = 0`, and that `Ext¹(Zᵢ, Zⱼ) = 0` for all
`j < i`. Then `Yₙ` is isomorphic to the direct sum of the `Zᵢ`. -/
theorem nonempty_iso_biproduct_of_subsingleton_ext [HasExt.{w} C] {n : ℕ} {Y : Fin (n + 1) → C}
    {Z : Fin n → C} {f : ∀ i : Fin n, Y i.castSucc ⟶ Y i.succ} {g : ∀ i : Fin n, Y i.succ ⟶ Z i}
    {hfg : ∀ i, f i ≫ g i = 0} (h : ∀ i, (ShortComplex.mk (f i) (g i) (hfg i)).ShortExact)
    (h₀ : IsZero (Y 0)) (hZ : ∀ i j, j < i → Subsingleton (Ext.{w} (Z i) (Z j) 1)) :
    Nonempty (Y (Fin.last n) ≅ ⨁ Z) := by
  induction n with
  | zero => exact ⟨h₀.iso <| (IsZero.iff_id_eq_zero _).2 <| biproduct.hom_ext _ _ fun j ↦ j.elim0⟩
  | succ n ih =>
    obtain ⟨e⟩ := ih (Y := fun i ↦ Y i.castSucc) (Z := fun i ↦ Z i.castSucc)
      (f := fun i ↦ f i.castSucc) (g := fun i ↦ g i.castSucc) (fun i ↦ h i.castSucc) h₀
      fun i j hij ↦ hZ _ _ hij
    have hE : Subsingleton (Ext.{w} (Z (Fin.last n)) (Y (Fin.last n).castSucc) 1) := by
      have (i : Fin n) : Subsingleton (Ext.{w} (Z (Fin.last n)) (Z i.castSucc) 1) :=
        hZ _ _ i.castSucc_lt_last
      have := (Ext.addEquivBiproduct (Z (Fin.last n))
        (biproduct.isBilimit fun i : Fin n ↦ Z i.castSucc) 1).injective.subsingleton
      refine subsingleton_of_forall_eq 0 fun x ↦ ?_
      have hx : x.comp (Ext.mk₀ e.hom) (add_zero 1) = 0 := Subsingleton.elim _ _
      simpa using congrArg (fun y ↦ y.comp (Ext.mk₀ e.inv) (add_zero 1)) hx
    obtain ⟨σ⟩ := (h (Fin.last n)).extClass_eq_zero_iff_nonempty_splitting.1 (Subsingleton.elim _ _)
    exact ⟨σ.isoBinaryBiproduct ≪≫ biprod.mapIso e (Iso.refl _) ≪≫ biprodIsoLast Z⟩

end CategoryTheory.ShortComplex.ShortExact
