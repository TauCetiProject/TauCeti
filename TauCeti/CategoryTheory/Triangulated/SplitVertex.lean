/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import TauCeti.CategoryTheory.Preadditive.IsIso
public import TauCeti.CategoryTheory.Triangulated.Biproduct

/-!
# Cancelling a split summand of a vertex in a morphism of triangles

In a pretriangulated category, consider a morphism `φ` from a distinguished triangle
`A₁ ⟶ A₂ ⟶ A₃ ⟶ A₁⟦1⟧` to a distinguished triangle `B₁ ⟶ B₂ ⟶ B₃ ⟶ B₁⟦1⟧`. In the square formed by
`A₁`, `A₂`, `B₁` and `B₂`, the corners `A₂` and `B₁` each have one morphism entering them, from
`A₁`, and one leaving them, to `B₂`. Suppose that one of these corners is the middle term of a split
short complex `S.X₁ ⟶ S.X₂ ⟶ S.X₃`, that the morphism leaving it is invertible on `S.X₁`, and that
the morphism entering it is invertible onto `S.X₃`. Then `S.X₁` cancels against `B₂` and `S.X₃`
against `A₁`, and the cone of `φ₃ : A₃ ⟶ B₃` is the shift of the remaining corner:

* when `B₁` is split, the cone of `φ₃` is `A₂⟦1⟧`;
* when `A₂` is split, the cone of `φ₃` is `B₁⟦1⟧`.

This is Gaussian elimination in a square of complexes, up to homotopy.

## Main results

* `CategoryTheory.Pretriangulated.isIso_comp_g_of_splitting`,
  `CategoryTheory.Pretriangulated.isIso_f_comp_of_splitting`: in a distinguished triangle whose
  middle vertex is split, one morphism is invertible on a summand exactly when the other is
  invertible on the complementary summand.
* `CategoryTheory.Pretriangulated.nonempty_iso_of_splitting_obj₁`,
  `CategoryTheory.Pretriangulated.nonempty_iso_of_splitting_obj₂`: the two cancellations.

## References

* D. Bar-Natan, *Fast Khovanov homology computations*, J. Knot Theory Ramifications 16 (2007),
  243--255, Lemma 4.2 (Gaussian elimination).
-/

public section

namespace CategoryTheory.Pretriangulated

open Limits

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive] [Pretriangulated C]
  {S : ShortComplex C} (σ : S.Splitting)

include σ

/-- **A distinguished triangle whose second morphism is invertible on a split summand**: in a
distinguished triangle `K ⟶ S.X₂ ⟶ Y ⟶ K⟦1⟧` whose middle vertex is the middle term of a split
short complex `S`, if the second morphism is invertible on `S.X₁`, then the first morphism followed
by the projection to `S.X₃` is an isomorphism `K ≅ S.X₃`. -/
theorem isIso_comp_g_of_splitting {K Y : C} {k : K ⟶ S.X₂} {Φ : S.X₂ ⟶ Y} {δ : Y ⟶ K⟦(1 : ℤ)⟧}
    (hT : Triangle.mk k Φ δ ∈ distTriang C) [IsIso (S.f ≫ Φ)] : IsIso (k ≫ S.g) := by
  obtain ⟨e, he₁, he₂⟩ : ∃ e : S.X₂ ≅ S.X₁ ⊞ S.X₃, biprod.inl ≫ e.inv = S.f ∧
      e.hom ≫ biprod.snd = S.g := ⟨σ.isoBinaryBiproduct, by simp, by simp⟩
  have hT' : Triangle.mk (k ≫ e.hom) (e.inv ≫ Φ) δ ∈ distTriang C :=
    isomorphic_distinguished _ hT _ (Triangle.isoMk _ _ (Iso.refl _) e.symm (Iso.refl _)
      (by simp) (by simp) (by simp))
  have : IsIso (biprod.inl ≫ e.inv ≫ Φ) := by rwa [reassoc_of% he₁]
  simpa [he₂] using isIso_comp_biprod_snd hT'

/-- **A distinguished triangle whose first morphism is invertible onto a split summand**: in a
distinguished triangle `A ⟶ S.X₂ ⟶ Z ⟶ A⟦1⟧` whose middle vertex is the middle term of a split
short complex `S`, if the first morphism followed by the projection to `S.X₃` is invertible, then
the second morphism restricts to an isomorphism `S.X₁ ≅ Z`. -/
theorem isIso_f_comp_of_splitting {A Z : C} {k : A ⟶ S.X₂} {Φ : S.X₂ ⟶ Z} {δ : Z ⟶ A⟦(1 : ℤ)⟧}
    (hT : Triangle.mk k Φ δ ∈ distTriang C) [IsIso (k ≫ S.g)] : IsIso (S.f ≫ Φ) := by
  have hk : k ≫ S.g ≫ inv (k ≫ S.g) = 𝟙 A := by rw [← Category.assoc, IsIso.hom_inv_id]
  have hkΦ : k ≫ Φ = 0 := comp_distTriang_mor_zero₁₂ _ hT
  have : Mono k := mono_of_mono_fac hk
  have : Epi Φ := Triangle.epi₂ _ hT (Triangle.mor₃_eq_zero_of_mono₁ _ hT ‹_›)
  -- The inverse is the retraction onto `S.X₁`, corrected to vanish on `A`.
  obtain ⟨w, hw⟩ := Triangle.yoneda_exact₂ _ hT (σ.r - S.g ≫ inv (k ≫ S.g) ≫ k ≫ σ.r) (by
    dsimp
    rw [Preadditive.comp_sub, reassoc_of% hk, sub_self])
  dsimp at w hw
  have hr : σ.r ≫ S.f = 𝟙 _ - S.g ≫ σ.s := σ.r_f
  refine ⟨w, by simp [← hw], ?_⟩
  rw [← cancel_epi Φ, ← reassoc_of% hw, Category.comp_id]
  have hinv : inv (k ≫ S.g) ≫ k ≫ S.g = 𝟙 _ := by rw [IsIso.inv_hom_id]
  simp [Preadditive.sub_comp, Preadditive.comp_sub, reassoc_of% hr, hkΦ, reassoc_of% hinv]

/-- **Cancelling a split first vertex of the target.** Let `φ` be a morphism from a distinguished
triangle `A₁ ⟶ A₂ ⟶ A₃ ⟶ A₁⟦1⟧` to a distinguished triangle `S.X₂ ⟶ B₂ ⟶ B₃ ⟶ S.X₂⟦1⟧` whose first
vertex is the middle term of a split short complex `S`. If `S.X₂ ⟶ B₂` is invertible on the summand
`S.X₁` and `φ₁ : A₁ ⟶ S.X₂` is invertible onto the summand `S.X₃`, then the cone of `φ₃ : A₃ ⟶ B₃`
is isomorphic to `A₂⟦1⟧`. Only the compatibility of `φ₁` and `φ₃` with the connecting morphisms is
needed. -/
theorem nonempty_iso_of_splitting_obj₁ {A₁ A₂ A₃ B₂ B₃ Z : C} {a : A₁ ⟶ A₂} {a' : A₂ ⟶ A₃}
    {a'' : A₃ ⟶ A₁⟦(1 : ℤ)⟧} {b : S.X₂ ⟶ B₂} {b' : B₂ ⟶ B₃} {b'' : B₃ ⟶ S.X₂⟦(1 : ℤ)⟧}
    (hA : Triangle.mk a a' a'' ∈ distTriang C) (hB : Triangle.mk b b' b'' ∈ distTriang C)
    {φ₁ : A₁ ⟶ S.X₂} {φ₃ : A₃ ⟶ B₃} (hφ : a'' ≫ φ₁⟦(1 : ℤ)⟧' = φ₃ ≫ b'')
    {v : B₃ ⟶ Z} {w : Z ⟶ A₃⟦(1 : ℤ)⟧} (hZ : Triangle.mk φ₃ v w ∈ distTriang C)
    (h₁ : IsIso (S.f ≫ b)) (h₃ : IsIso (φ₁ ≫ S.g)) : Nonempty (Z ≅ A₂⟦(1 : ℤ)⟧) := by
  -- The connecting morphism of the target is invertible onto `S.X₃⟦1⟧`.
  have hb : IsIso ((S.map (shiftFunctor C (1 : ℤ))).f ≫ (Triangle.mk b b' b'').rotate.mor₃) := by
    have h : IsIso (-(S.f ≫ b)⟦(1 : ℤ)⟧') := inferInstance
    simpa using h
  have hb'' : IsIso (b'' ≫ S.g⟦(1 : ℤ)⟧') :=
    isIso_comp_g_of_splitting (σ.map (shiftFunctor C (1 : ℤ)))
      (rot_of_distTriang _ (rot_of_distTriang _ hB))
  let e : B₃ ≅ A₁⟦(1 : ℤ)⟧ :=
    asIso (b'' ≫ S.g⟦(1 : ℤ)⟧') ≪≫ ((shiftFunctor C (1 : ℤ)).mapIso (asIso (φ₁ ≫ S.g))).symm
  -- So `φ₃` is the connecting morphism of the source, up to isomorphism.
  exact ⟨Triangle.π₃.mapIso (isoTriangleOfIso₁₂ _ _ hZ
    (rot_of_distTriang _ (rot_of_distTriang _ hA)) (Iso.refl _) e (by
      simp [e, ← reassoc_of% hφ, ← Functor.map_comp_assoc]))⟩

/-- **Cancelling a split second vertex of the source.** Let `φ` be a morphism from a distinguished
triangle `A₁ ⟶ S.X₂ ⟶ A₃ ⟶ A₁⟦1⟧` whose second vertex is the middle term of a split short complex
`S` to a distinguished triangle `B₁ ⟶ B₂ ⟶ B₃ ⟶ B₁⟦1⟧`. If `A₁ ⟶ S.X₂` is invertible onto the
summand `S.X₃` and `φ₂ : S.X₂ ⟶ B₂` is invertible on the summand `S.X₁`, then the cone of
`φ₃ : A₃ ⟶ B₃` is isomorphic to `B₁⟦1⟧`. Only the compatibility of `φ₂` and `φ₃` with the second
morphisms of the triangles is needed. -/
theorem nonempty_iso_of_splitting_obj₂ {A₁ A₃ B₁ B₂ B₃ Z : C} {a : A₁ ⟶ S.X₂} {a' : S.X₂ ⟶ A₃}
    {a'' : A₃ ⟶ A₁⟦(1 : ℤ)⟧} {b : B₁ ⟶ B₂} {b' : B₂ ⟶ B₃} {b'' : B₃ ⟶ B₁⟦(1 : ℤ)⟧}
    (hA : Triangle.mk a a' a'' ∈ distTriang C) (hB : Triangle.mk b b' b'' ∈ distTriang C)
    {φ₂ : S.X₂ ⟶ B₂} {φ₃ : A₃ ⟶ B₃} (hφ : a' ≫ φ₃ = φ₂ ≫ b')
    {v : B₃ ⟶ Z} {w : Z ⟶ A₃⟦(1 : ℤ)⟧} (hZ : Triangle.mk φ₃ v w ∈ distTriang C)
    (h₁ : IsIso (S.f ≫ φ₂)) (h₃ : IsIso (a ≫ S.g)) : Nonempty (Z ≅ B₁⟦(1 : ℤ)⟧) := by
  -- The second morphism of the source is invertible on `S.X₁`.
  have ha' : IsIso (S.f ≫ a') := isIso_f_comp_of_splitting σ hA
  -- So `φ₃` is the second morphism of the target, up to isomorphism.
  exact ⟨Triangle.π₃.mapIso (isoTriangleOfIso₁₂ _ _ hZ (rot_of_distTriang _ hB)
    ((asIso (S.f ≫ a')).symm ≪≫ asIso (S.f ≫ φ₂)) (Iso.refl _) (by simp [← hφ]))⟩

end CategoryTheory.Pretriangulated
