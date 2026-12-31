/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Linear.Biproduct
public import TauCeti.CategoryTheory.Semisimple.Multiplicity

/-!
# Hom dimensions in a split finite semisimple category

Over an algebraically closed field, Schur's lemma identifies the multiplicity of a simple object
in a finite semisimple category with the dimension of the corresponding Hom space. Both
orientations are recorded: morphisms from the simple object and morphisms to it have the same
dimension, equal to its decomposition multiplicity.

The algebraic-closedness and finite-dimensionality assumptions are essential. Over a nonsplit
field, the endomorphism division algebra of a simple object can have dimension greater than one,
so the dimension of its Hom space need not equal its decomposition multiplicity.

For semisimple objects `X` and `Y` of a linear category with kernels, over an arbitrary semiring,
the modules `X ⟶ Y` and `Y ⟶ X` are isomorphic (`TauCeti.nonempty_linearEquiv_hom_comm`), so they
have the same dimension (`TauCeti.finrank_hom_comm`).
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti

universe v u w

variable (k : Type w) [Field k] [IsAlgClosed k]
variable {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]

attribute [local instance] Abelian.hasFiniteBiproducts

/-- The dimension of the morphisms from a simple object to an object is the multiplicity of that
simple object in the target. -/
@[simp]
theorem finrank_hom_simple_eq_simpleMultiplicities (S X : C) [Simple S] :
    Module.finrank k (S ⟶ X) = simpleMultiplicities X (SimpleClasses.classOf S) := by
  classical
  obtain ⟨ι, hι, f, hf, hbf, ⟨e⟩⟩ := IsSemisimpleObject.iff_exists_biproduct_simples.mp
    (IsFiniteSemisimpleCategory.isSemisimpleObject X)
  let := hι
  let := hf
  let := hbf
  rw [simpleMultiplicities_apply_classOf_eq_sum f e S,
    (CategoryTheory.Linear.homCongr k (Iso.refl S) e).finrank_eq,
    finrank_homTo_biproduct]
  simp_rw [CategoryTheory.finrank_hom_simple_simple]

/-- The dimension of the morphisms from an object to a simple object is the multiplicity of that
simple object in the source. -/
@[simp]
theorem finrank_homTo_simple_eq_simpleMultiplicities (X S : C) [Simple S] :
    Module.finrank k (X ⟶ S) = simpleMultiplicities X (SimpleClasses.classOf S) := by
  classical
  obtain ⟨ι, hι, f, hf, hbf, ⟨e⟩⟩ := IsSemisimpleObject.iff_exists_biproduct_simples.mp
    (IsFiniteSemisimpleCategory.isSemisimpleObject X)
  let := hι
  let := hf
  let := hbf
  rw [simpleMultiplicities_apply_classOf_eq_sum f e S,
    (CategoryTheory.Linear.homCongr k e (Iso.refl S)).finrank_eq,
    finrank_hom_biproduct]
  simp_rw [CategoryTheory.finrank_hom_simple_simple]
  simp only [Iso.nonempty_iso_symm]

section HomComm

variable (R : Type*) [Semiring R] {D : Type*} [Category* D] [Preadditive D] [HasKernels D]
  [Linear R D] {X Y : D}

/-- For semisimple objects `X` and `Y` of an `R`-linear category with kernels, the modules `X ⟶ Y`
and `Y ⟶ X` are isomorphic. The isomorphism is not canonical: it depends on decompositions of `X`
and `Y` into simple objects. -/
theorem nonempty_linearEquiv_hom_comm (hX : IsSemisimpleObject X) (hY : IsSemisimpleObject Y) :
    Nonempty ((X ⟶ Y) ≃ₗ[R] (Y ⟶ X)) := by
  have hs (A B : D) [Simple A] [Simple B] : Nonempty ((A ⟶ B) ≃ₗ[R] (B ⟶ A)) := by
    by_cases h : Nonempty (A ≅ B)
    · obtain ⟨e⟩ := h
      exact ⟨CategoryTheory.Linear.homCongr R e e.symm⟩
    · have h₁ (f : A ⟶ B) : f = 0 := by
        by_contra hf
        have := isIso_of_hom_simple hf
        exact h ⟨asIso f⟩
      have h₂ (f : B ⟶ A) : f = 0 := by
        by_contra hf
        have := isIso_of_hom_simple hf
        exact h ⟨(asIso f).symm⟩
      have : Subsingleton (A ⟶ B) := ⟨fun f g ↦ by rw [h₁ f, h₁ g]⟩
      have : Subsingleton (B ⟶ A) := ⟨fun f g ↦ by rw [h₂ f, h₂ g]⟩
      exact ⟨0⟩
  obtain ⟨ι, _, f, hf, hbf, ⟨e⟩⟩ := IsSemisimpleObject.iff_exists_biproduct_simples.mp hX
  obtain ⟨κ, _, g, hg, hbg, ⟨d⟩⟩ := IsSemisimpleObject.iff_exists_biproduct_simples.mp hY
  -- Both spaces are the product over `i` and `j` of the morphisms between `f i` and `g j`.
  exact ⟨(CategoryTheory.Linear.homCongr R e d).trans <|
    (homBiproductLinearEquiv R f (⨁ g)).trans <|
      (LinearEquiv.piCongrRight fun i ↦ (homToBiproductLinearEquiv R g (f i)).trans <|
        (LinearEquiv.piCongrRight fun j ↦ (hs (f i) (g j)).some).trans
          (homBiproductLinearEquiv R g (f i)).symm).trans <|
        (homToBiproductLinearEquiv R f (⨁ g)).symm.trans
          (CategoryTheory.Linear.homCongr R d e).symm⟩

/-- For semisimple objects `X` and `Y` of an `R`-linear category with kernels, the spaces of
morphisms `X ⟶ Y` and `Y ⟶ X` have the same dimension. -/
theorem finrank_hom_comm (hX : IsSemisimpleObject X) (hY : IsSemisimpleObject Y) :
    Module.finrank R (X ⟶ Y) = Module.finrank R (Y ⟶ X) :=
  (nonempty_linearEquiv_hom_comm R hX hY).elim fun e ↦ e.finrank_eq

end HomComm

end TauCeti
