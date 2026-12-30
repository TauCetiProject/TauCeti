/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Limits.Shapes.KernelPair
public import TauCeti.CategoryTheory.Monoidal.Grp.Translation.Basic

/-!
# Kernel pairs of homomorphisms of group objects

For a homomorphism `f : G ⟶ H` from a group object to a monoid object, with kernel
`i : K ⟶ G`, the square with upper map `(k, g) ↦ i(k) * g` and left map `(k, g) ↦ g`
is cartesian. Thus the kernel pair of `f` is `K × G`, even when `f` is not an epimorphism.
This is the geometric identity used to transfer properties of a kernel to a faithfully flat
homomorphism of group schemes. More generally, the fibre of `f` over the image of a point `T ⟶ G` is
`K × T` (`TauCeti.isPullback_mul_comp_of_isPullback_one`).

The kernel is specified by its pullback square over the identity, so the result also applies
to an unbundled group object and a chosen model of its kernel. Neither commutativity nor a
group structure on the chosen kernel or on the target is needed.

For a morphism `i : K ⟶ G` to a group object and any `q : G ⟶ X`, the first projection and
translation along `i`, `(g, k) ↦ g * i(k)`, form the kernel pair of `q` exactly when
`(k, g) ↦ g * i(k)⁻¹` and `(k, g) ↦ g` do
(`TauCeti.isPullback_mul_inv_iff_isKernelPair_rightTranslationAlong`). This converts a right
translation action to a left action. When they do, `i` is a monomorphism
(`TauCeti.mono_of_isKernelPair_rightTranslationAlong`) and the fibre of `q` over the image of the
unit (`TauCeti.isPullback_one_of_isKernelPair_rightTranslationAlong`), and `q` identifies two points
exactly when they differ by a point of `K`
(`TauCeti.comp_eq_iff_exists_mul_comp_of_isKernelPair_rightTranslationAlong`). These facts need
only a monoid object `G`. Conversely, the kernel pair of a monoid homomorphism from a group object
is right translation along the fibre over the unit
(`TauCeti.isKernelPair_rightTranslationAlong_of_isPullback_one`).

A monoidal functor between cartesian monoidal categories that preserves the kernel pair of `q`
carries such a kernel pair to the corresponding one for `F.map q` and `F.map i`
(`CategoryTheory.Functor.map_isKernelPair_rightTranslationAlong`). Applied to the pullback functor
of over categories, this says that having right translation along `i` as kernel pair is stable
under base change; that the base change of a quotient map is again one must be checked separately.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj

namespace TauCeti

universe u v

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  {K G H : C} [GrpObj G] [MonObj H]

/-- The fibre of a monoid homomorphism `f : G ⟶ H` from a group object over the image `x ≫ f` of a
point `x : T ⟶ G` is trivial: it is the product of the kernel with `T`, through
`(k, t) ↦ k * x(t)`. -/
theorem isPullback_mul_comp_of_isPullback_one (f : G ⟶ H) [IsMonHom f] (i : K ⟶ G)
    (h : IsPullback i (toUnit K) f η[H]) {T : C} (x : T ⟶ G) :
    IsPullback ((fst K T ≫ i) * (snd K T ≫ x)) (snd K T) f (x ≫ f) := by
  refine IsPullback.of_isLimit' ⟨by simp [MonObj.mul_comp, h.w, ← Hom.one_def]⟩ ?_
  let k (s : PullbackCone f (x ≫ f)) : s.pt ⟶ K :=
    h.lift (s.fst * (s.snd ≫ x)⁻¹) (toUnit s.pt) (by
      rw [MonObj.mul_comp, s.condition, ← Category.assoc, ← MonObj.mul_comp]
      simp [Hom.one_def])
  have hk (s : PullbackCone f (x ≫ f)) : k s ≫ i = s.fst * (s.snd ≫ x)⁻¹ := h.lift_fst ..
  refine PullbackCone.IsLimit.mk _ (fun s ↦ lift (k s) s.snd) (by simp [MonObj.comp_mul, hk])
    (by simp) fun s m hm₁ hm₂ ↦ hom_ext _ _ (h.hom_ext ?_ (by simp)) (by simpa using hm₂)
  simpa [hk, eq_mul_inv_iff_mul_eq, ← hm₂, MonObj.comp_mul] using hm₁

/-- The kernel pair of a monoid homomorphism from a group object is the product of its kernel
with its source, with the two projections given by multiplication and the second projection. -/
theorem isPullback_mul_of_isPullback_one (f : G ⟶ H) [IsMonHom f] (i : K ⟶ G)
    (h : IsPullback i (toUnit K) f η[H]) :
    IsPullback ((fst K G ≫ i) * snd K G) (snd K G) f f := by
  simpa using isPullback_mul_comp_of_isPullback_one f i h (𝟙 G)

/-- **The kernel pair of a homomorphism is translation along its kernel.** If `i : K ⟶ G` is the
fibre over the unit of a monoid homomorphism `f : G ⟶ H` from a group object, then the first
projection and right translation along `i`, `(g, k) ↦ g * i(k)`, form the kernel pair of `f`. -/
theorem isKernelPair_rightTranslationAlong_of_isPullback_one (f : G ⟶ H) [IsMonHom f] (i : K ⟶ G)
    (h : IsPullback i (toUnit K) f η[H]) : IsKernelPair f (fst G K) (rightTranslationAlong i) := by
  have hi : i ≫ f = 1 := by rw [h.w, Hom.one_def]
  refine IsPullback.mk' ?_ (fun T a b h₁ h₂ ↦ ?_) fun T a b hab ↦ ?_
  · simp [rightTranslationAlong_def, MonObj.mul_comp, hi]
  · refine hom_ext _ _ h₁ (h.hom_ext ?_ (toUnit_unique _ _))
    simpa [rightTranslationAlong_def, MonObj.comp_mul, h₁] using h₂
  · have hk : (a⁻¹ * b) ≫ f = toUnit T ≫ η[H] := by
      rw [MonObj.mul_comp, ← hab, ← MonObj.mul_comp, inv_mul_cancel, MonObj.one_comp, Hom.one_def]
    exact ⟨lift a (h.lift _ _ hk), by simp, by simp [rightTranslationAlong_def, MonObj.comp_mul]⟩

/-- A morphism `i : K ⟶ M` into a monoid object is a monomorphism if the first projection and
translation along `i` form the kernel pair of some morphism `q : M ⟶ X`. -/
theorem mono_of_isKernelPair_rightTranslationAlong {M X : C} [MonObj M] (i : K ⟶ M) (q : M ⟶ X)
    (h : IsKernelPair q (fst M K) (rightTranslationAlong i)) : Mono i :=
  -- if `a ≫ i = b ≫ i`, then `(1, a)` and `(1, b)` agree on both legs
  ⟨fun {T} a b hab ↦ by
    have he : lift (1 : T ⟶ M) a = lift (1 : T ⟶ M) b := h.hom_ext (by simp) (by simpa using hab)
    simpa using congrArg (· ≫ snd M K) he⟩

/-- Two generalized points of a monoid object `M` have the same image under a morphism whose kernel
pair is right translation along `i : K ⟶ M` precisely when one is a translate of the other by a
point of `K`. -/
theorem comp_eq_iff_exists_mul_comp_of_isKernelPair_rightTranslationAlong {M X : C} [MonObj M]
    (i : K ⟶ M) (q : M ⟶ X) (h : IsKernelPair q (fst M K) (rightTranslationAlong i)) {T : C}
    (a b : T ⟶ M) :
    a ≫ q = b ≫ q ↔ ∃ c : T ⟶ K, a * (c ≫ i) = b := by
  constructor
  · intro e
    refine ⟨h.lift a b e ≫ snd M K, ?_⟩
    simpa [h.lift_fst] using h.lift_snd a b e
  · rintro ⟨c, rfl⟩
    rw [← lift_comp_rightTranslationAlong, Category.assoc, ← h.w, lift_fst_assoc]

/-- If the kernel pair of `q` is right translation along `i`, then `i` is the fibre of `q` over the
image of the unit. The target of `q` needs no group law. -/
theorem isPullback_one_of_isKernelPair_rightTranslationAlong {M X : C} [MonObj M] (i : K ⟶ M)
    (q : M ⟶ X) (h : IsKernelPair q (fst M K) (rightTranslationAlong i)) :
    IsPullback i (toUnit K) q (η[M] ≫ q) := by
  have : Mono i := mono_of_isKernelPair_rightTranslationAlong i q h
  refine IsPullback.mk' (comp_eq_toUnit_comp_one_of_rightTranslationAlong_comp_eq i q h.w.symm)
    (fun _ _ _ hφ _ ↦ (cancel_mono i).mp hφ) fun T a b hab ↦ ?_
  obtain ⟨c, hc⟩ := (comp_eq_iff_exists_mul_comp_of_isKernelPair_rightTranslationAlong i q h 1 a).1
    (by simpa [Hom.one_def, Subsingleton.elim b (toUnit T)] using hab.symm)
  exact ⟨c, by simpa using hc, Subsingleton.elim _ _⟩

/-- The square with maps `(k, g) ↦ g * i(k)⁻¹` and `(k, g) ↦ g` is a kernel pair of `q : G ⟶ X` if
and only if the first projection and translation along `i` form one. -/
theorem isPullback_mul_inv_iff_isKernelPair_rightTranslationAlong {X : C} (i : K ⟶ G) (q : G ⟶ X) :
    IsPullback (snd K G * (fst K G ≫ i)⁻¹) (snd K G) q q ↔
      IsKernelPair q (fst G K) (rightTranslationAlong i) := by
  let _ : BraidedCategory C := .ofCartesianMonoidalCategory
  let e : K ⊗ G ≅ G ⊗ K := β_ K G ≪≫ (rightTranslationProd i).symm
  have hfst : e.hom ≫ fst G K = snd K G * (fst K G ≫ i)⁻¹ := by
    simp [e, rightTranslationAlong_def, MonObj.comp_mul, GrpObj.comp_inv]
  have hsnd : e.hom ≫ rightTranslationAlong i = snd K G := by
    simp [e, ← rightTranslationProd_hom_fst, -rightTranslationProd_inv]
  constructor <;> intro h
  · exact h.of_iso e (.refl _) (.refl _) (.refl _) (by simp [hfst]) (by simp [hsnd])
      (by simp) (by simp)
  · exact h.of_iso e.symm (.refl _) (.refl _) (.refl _) (by simp [Iso.eq_inv_comp, hfst])
      (by simpa [Iso.eq_inv_comp] using hsnd)
      (by simp) (by simp)

end TauCeti

namespace CategoryTheory.Functor

open TauCeti

open scoped Obj in
/-- A monoidal functor between cartesian monoidal categories that preserves the kernel pair of
`q : M ⟶ X` carries a kernel pair given by the first projection and right translation along
`i : K ⟶ M` to the kernel pair of `F.map q` given by the first projection and right translation
along `F.map i`, where `F.obj M` carries the image monoid structure. -/
theorem map_isKernelPair_rightTranslationAlong {C D : Type*} [Category C]
    [CartesianMonoidalCategory C] [Category D] [CartesianMonoidalCategory D] (F : C ⥤ D)
    [F.Monoidal] {K M X : C} [MonObj M] {i : K ⟶ M} {q : M ⟶ X} [PreservesLimit (cospan q q) F]
    (h : IsKernelPair q (fst M K) (rightTranslationAlong i)) :
    IsKernelPair (F.map q) (fst (F.obj M) (F.obj K)) (rightTranslationAlong (F.map i)) :=
  (F.map_isPullback h).of_iso (asIso (prodComparison F M K)) (.refl _) (.refl _) (.refl _)
    (by simp) (by simp [map_rightTranslationAlong]) (by simp) (by simp)

end CategoryTheory.Functor
