/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Decalage.Monoidal

/-!
# Tensor products of complexes with divisible differentials

If both differentials take values in multiples of `f`, the product on principal décalage
is an isomorphism of complexes. This handles the case of two cyclic resolutions over a
valuation ring in which `f` divides both presentation elements in the monoidality argument
of Bhatt, Morrow and Scholze, *Integral p-adic Hodge theory*, Proposition 6.8.

In each degree the product followed by the inclusion into the ambient tensor product is
the graded tensor of the two inclusions. When these are isomorphisms, the target inclusion
is automatically an isomorphism as well.
-/

public section

open CategoryTheory MonoidalCategory HomologicalComplex

universe u v

namespace CochainComplex

variable {R : Type u} [CommRing R] {f : R}

/-- The degreewise inclusion of principal décalage is invertible exactly when every
value of the differential out of this degree is divisible by `f`. -/
lemma isIso_principalDecalageι_iff {C : CochainComplex (ModuleCat.{v} R) ℤ}
    (hC : ∀ n, IsSMulRegular (C.X n) f) (n : ℤ) :
    IsIso (C.principalDecalageι f hC n) ↔ C.decalageSubmodule f n = ⊤ := by
  rw [ConcreteCategory.isIso_iff_bijective]
  constructor
  · intro h
    refine eq_top_iff.mpr fun x _ ↦ ?_
    obtain ⟨y, rfl⟩ := h.2 x
    rw [principalDecalageι_apply]
    exact y.property
  · intro h
    exact ⟨(ModuleCat.mono_iff_injective _).mp inferInstance,
      fun x ↦ ⟨⟨x, by simp [h]⟩, principalDecalageι_apply ..⟩⟩

/-- If all differential values in both complexes are divisible by `f`, the lax product
on their principal décalages is an isomorphism. -/
theorem isIso_principalDecalageμ_of_decalageSubmodule_eq_top
    {C D : CochainComplex (ModuleCat.{u} R) ℤ}
    (hC : ∀ n, IsSMulRegular (C.X n) f) (hD : ∀ n, IsSMulRegular (D.X n) f)
    (hCD : ∀ n, IsSMulRegular ((C ⊗ D).X n) f)
    (h : ∀ n, C.decalageSubmodule f n = ⊤) (h' : ∀ n, D.decalageSubmodule f n = ⊤) :
    IsIso (principalDecalageμ hC hD hCD) := by
  suffices ∀ n, IsIso ((principalDecalageμ hC hD hCD).f n) from
    HomologicalComplex.Hom.isIso_of_components _
  intro n
  have : ∀ i, IsIso (C.principalDecalageι f hC i) :=
    fun i ↦ (isIso_principalDecalageι_iff hC i).mpr (h i)
  have : ∀ i, IsIso (D.principalDecalageι f hD i) :=
    fun i ↦ (isIso_principalDecalageι_iff hD i).mpr (h' i)
  let e := GradedObject.isoMk (C.principalDecalage f hC).X C.X fun i ↦
    asIso (C.principalDecalageι f hC i)
  let e' := GradedObject.isoMk (D.principalDecalage f hD).X D.X fun i ↦
    asIso (D.principalDecalageι f hD i)
  let E := (GradedObject.eval n).mapIso (GradedObject.Monoidal.tensorIso e e')
  let ι := (C ⊗ D).principalDecalageι f hCD n
  have he : (principalDecalageμ hC hD hCD).f n ≫ ι = E.hom := by
    refine tensorObj_X_hom_ext fun p q hp x y ↦ ?_
    exact ConcreteCategory.congr_hom
      ((ι_principalDecalageμ_f_comp_principalDecalageι hC hD hCD p q n hp).trans
        (GradedObject.Monoidal.ι_tensorHom e.hom e'.hom p q n hp).symm) (x ⊗ₜ[R] y)
  have : IsIso ((principalDecalageμ hC hD hCD).f n ≫ ι) := by
    rw [he]
    infer_instance
  have : Epi ι := epi_of_epi ((principalDecalageμ hC hD hCD).f n) ι
  have : IsIso ι := isIso_of_mono_of_epi ι
  exact IsIso.of_isIso_comp_right _ ι

end CochainComplex
