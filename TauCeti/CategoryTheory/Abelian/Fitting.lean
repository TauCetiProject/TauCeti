/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.Length
public import TauCeti.CategoryTheory.Preadditive.KrullSchmidt.Semiperfect
import Mathlib.RingTheory.LocalRing.Basic
import TauCeti.CategoryTheory.Preadditive.Indecomposable

/-!
# Fitting's lemma for objects of finite length

Let `X` be an object of finite length (`CategoryTheory.length X ≠ ⊤`) in an abelian category. This
file proves **Fitting's lemma** for `X`: if `X` is indecomposable, every endomorphism of `X` is
nilpotent or invertible, so that `End X` is a local ring. It then proves **Atiyah's theorem**: `X`
is a finite biproduct of objects with local endomorphism rings, each of length at most that of `X`.
Consequently the endomorphism ring of `X` is semiperfect. For modules, these are the classical
facts on modules of finite length (`TauCeti.IsIndecomposableModule.isNilpotent_or_isUnit` and
`TauCeti.exists_indecomposable_decomposition`), now available in any abelian category.

## Main results

* `CategoryTheory.Indecomposable.isNilpotent_or_isUnit`: **Fitting's lemma**, every endomorphism
  of an indecomposable object of finite length is nilpotent or a unit.
* `CategoryTheory.Indecomposable.isLocalRing_end`: an indecomposable object of finite length has a
  local endomorphism ring.
* `TauCeti.exists_iso_biproduct_of_length_ne_top`: **Atiyah's theorem**, an object of finite
  length is a finite biproduct of objects with local endomorphism rings and no greater length.
* `TauCeti.isSemiperfectRing_end_of_length_ne_top`: the endomorphism ring of an object of finite
  length is semiperfect.

## Implementation notes

For an endomorphism `f`, the lengths of the images of the powers `fⁿ` decrease, so one of them,
`g = fⁿ⁺¹`, has image `I` as long as the image of `g ≫ g`. Writing `g = p ≫ i` with `p : X ⟶ I`
epic and `i : I ⟶ X` monic, the endomorphism `i ≫ p` of `I` has image as long as `I`, so it is an
isomorphism `θ`, and `p ≫ θ⁻¹ ≫ i` is an idempotent of `X`. For indecomposable `X` it is `0`,
making `g` zero, or the identity, making `g` invertible. Comparing lengths of images avoids the
lattices of subobjects, and reaches the stabilisation of Krause's bi-chain argument directly.

Atiyah's theorem is proved by induction on the length: an object that is neither zero nor
indecomposable is a biproduct `Y ⊞ Z` of two nonzero summands, of smaller length by `length_biprod`.
The decompositions are carried as families of morphisms `a j : X ⟶ W j` and `b j : W j ⟶ X` with
`b j ≫ a j = 𝟙`, `b j ≫ a k = 0` for `j ≠ k` and `∑ j, a j ≫ b j = 𝟙 X`, which combine along a
splitting by reindexing over a sum type; the biproduct is formed once at the end.

## References

* H. Krause, *Krull-Schmidt categories and projective covers*, Expo. Math. 33 (2015), 535–549,
  arXiv:1410.2822, Section 5: Lemma (Fitting), the Proposition following it, and Theorem
  (Atiyah).
* M. F. Atiyah, *On the Krull-Schmidt theorem with application to sheaves*, Bull. Soc. Math.
  France 84 (1956), 307–317.
* F. W. Anderson and K. R. Fuller, *Rings and Categories of Modules*, 2nd ed., GTM 13, Springer
  (1992), Lemma 11.7 (Fitting's lemma for modules).
-/

public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace TauCeti

section HasImages

variable {C : Type u} [Category.{v} C] {X : C}

/-- The image of `f ≫ g` is at most as long as the image of `g`. -/
theorem length_image_comp_le {Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) [HasImage g] [HasImage (f ≫ g)] :
    length (image (f ≫ g)) ≤ length (image g) :=
  length_le_of_mono (image.preComp f g)

variable [HasImages C]

/-- The lengths of the images of the powers of an endomorphism decrease. -/
theorem length_image_pow_asHom_antitone (f : End X) :
    Antitone fun n : ℕ ↦ length (image (f ^ n).asHom) :=
  antitone_nat_of_succ_le fun n ↦ by
    rw [pow_succ, End.mul_asHom]
    exact length_image_comp_le _ _

/-- The lengths of the images of the powers of an endomorphism stabilise: some positive power `g`
of it has image as long as the image of `g ≫ g`. -/
theorem exists_length_image_pow_comp_eq (f : End X) :
    ∃ n : ℕ, length (image ((f ^ (n + 1)).asHom ≫ (f ^ (n + 1)).asHom)) =
      length (image (f ^ (n + 1)).asHom) := by
  let n := Function.argmin fun m : ℕ ↦ length (image (f ^ (m + 1)).asHom)
  refine ⟨n, le_antisymm ?_ ?_⟩
  · rw [← End.mul_asHom, ← pow_add]
    exact length_image_pow_asHom_antitone f (by omega)
  · rw [← End.mul_asHom, ← pow_add, show n + 1 + (n + 1) = (2 * n + 1) + 1 by omega]
    exact Function.argmin_le (fun m : ℕ ↦ length (image (f ^ (m + 1)).asHom)) _

end HasImages

variable {C : Type u} [Category.{v} C] [Abelian C] {X : C}

/-- **The stable image of an endomorphism.** If the image of `g ≫ g` is as long as the image of
`g`, and the image of `g` has finite length, then `g` restricts to an automorphism of its image:
the endomorphism `image.ι g ≫ factorThruImage g` of `image g` is an isomorphism. -/
theorem isIso_image_ι_comp_factorThruImage {g : X ⟶ X} (hI : length (image g) ≠ ⊤)
    (hg : length (image (g ≫ g)) = length (image g)) :
    IsIso (image.ι g ≫ factorThruImage g) := by
  set θ := image.ι g ≫ factorThruImage g
  -- `g ≫ g` factors as `factorThruImage g ≫ θ ≫ image.ι g`, so its image is that of `θ`.
  have hV : length (image (g ≫ g)) = length (image θ) :=
    length_image_eq_of_fac (e := factorThruImage g ≫ factorThruImage θ)
      (m := image.ι θ ≫ image.ι g) (by simp [θ])
  have hlen : length (image θ) = length (image g) := hV.symm.trans hg
  have := mono_of_length_image_eq θ hlen hI
  have := epi_of_length_image_eq θ hlen hI
  exact isIso_of_mono_of_epi θ

end TauCeti

namespace CategoryTheory.Indecomposable

open TauCeti

variable {C : Type u} [Category.{v} C] [Abelian C] {X : C}

/-- **Fitting's lemma.** Every endomorphism of an indecomposable object of finite length in an
abelian category is nilpotent or invertible. -/
theorem isNilpotent_or_isUnit (hX : Indecomposable X) (hfin : length X ≠ ⊤) (f : End X) :
    IsNilpotent f ∨ IsUnit f := by
  obtain ⟨n, hn⟩ := exists_length_image_pow_comp_eq f
  set g := f ^ (n + 1) with hg
  have := isIso_image_ι_comp_factorThruImage
    (ne_top_of_le_ne_top hfin (length_image_le_right g.asHom)) hn
  set p := factorThruImage g.asHom
  set i := image.ι g.asHom
  have hθ : i ≫ p ≫ inv (i ≫ p) = 𝟙 _ := by rw [← Category.assoc, IsIso.hom_inv_id]
  -- The idempotent `p ≫ θ⁻¹ ≫ i` of `X` projecting onto the image of `g`, where `θ = i ≫ p`.
  have hee : (p ≫ inv (i ≫ p) ≫ i) ≫ p ≫ inv (i ≫ p) ≫ i = p ≫ inv (i ≫ p) ≫ i := by
    simp only [Category.assoc, reassoc_of% hθ]
  rcases idempotent_eq_zero_or_id_of_indecomposable hX hee with h0 | h1
  · -- `e = 0` forces `i = 0`, hence `g = 0`.
    refine Or.inl ⟨n + 1, End.ext ?_⟩
    have hi : i = 0 := by
      rw [← cancel_epi (inv (i ≫ p)), comp_zero, ← cancel_epi p, comp_zero, h0]
    rw [← hg, End.zero_asHom, ← image.fac g.asHom]
    exact (congrArg (p ≫ ·) hi).trans comp_zero
  · -- `e = 𝟙` splits both `p` and `i`, hence `g = p ≫ i` is invertible.
    refine Or.inr ((isUnit_pow_iff n.succ_ne_zero).mp ((isUnit_iff_isIso g).mpr ?_))
    have : IsSplitMono p := .mk' ⟨inv (i ≫ p) ≫ i, h1⟩
    have : IsSplitEpi i := .mk' ⟨p ≫ inv (i ≫ p), by rw [Category.assoc, h1]⟩
    have := isIso_of_mono_of_epi p
    have := isIso_of_mono_of_epi i
    rw [← image.fac g.asHom]
    infer_instance

/-- **An indecomposable object of finite length has a local endomorphism ring**, by Fitting's
lemma. -/
theorem isLocalRing_end (hX : Indecomposable X) (hfin : length X ≠ ⊤) : IsLocalRing (End X) := by
  have : Nontrivial (End X) := nontrivial_of_ne 1 0 fun h ↦
    hX.1 ((IsZero.iff_id_eq_zero X).mpr (congrArg End.asHom h))
  exact IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun f ↦
    (hX.isNilpotent_or_isUnit hfin f).symm.imp_right IsNilpotent.isUnit_one_sub

end CategoryTheory.Indecomposable

namespace TauCeti

variable {C : Type u} [Category.{v} C] [Abelian C]

attribute [local instance] Abelian.hasFiniteBiproducts

/-- Families of orthogonal retractions of `Y` and of `Z` whose idempotents sum to the identity
combine, through the retractions of `Y ⊞ Z`, into such a family of `X ≅ Y ⊞ Z` indexed by the sum
type. -/
private theorem exists_orthogonal_retractions_of_iso_biprod {X Y Z : C} (φ : X ≅ Y ⊞ Z)
    {ι κ : Type} [Fintype ι] [Fintype κ] {W : ι → C} {W' : κ → C} {a : ∀ j, Y ⟶ W j}
    {b : ∀ j, W j ⟶ Y} {a' : ∀ k, Z ⟶ W' k} {b' : ∀ k, W' k ⟶ Z}
    (hba : ∀ j, b j ≫ a j = 𝟙 _) (hba0 : ∀ j k, j ≠ k → b j ≫ a k = 0)
    (hab : ∑ j, a j ≫ b j = 𝟙 Y) (hba' : ∀ k, b' k ≫ a' k = 𝟙 _)
    (hba0' : ∀ j k, j ≠ k → b' j ≫ a' k = 0) (hab' : ∑ k, a' k ≫ b' k = 𝟙 Z) :
    ∃ (a'' : ∀ j, X ⟶ Sum.elim W W' j) (b'' : ∀ j, Sum.elim W W' j ⟶ X),
      (∀ j, b'' j ≫ a'' j = 𝟙 _) ∧ (∀ j k, j ≠ k → b'' j ≫ a'' k = 0) ∧
        ∑ j, a'' j ≫ b'' j = 𝟙 X := by
  let r : X ⟶ Y := φ.hom ≫ biprod.fst
  let i : Y ⟶ X := biprod.inl ≫ φ.inv
  let r' : X ⟶ Z := φ.hom ≫ biprod.snd
  let i' : Z ⟶ X := biprod.inr ≫ φ.inv
  have hir : i ≫ r = 𝟙 Y := by simp [i, r]
  have hir' : i' ≫ r' = 𝟙 Z := by simp [i', r']
  have hir'0 : i ≫ r' = 0 := by simp [i, r']
  have hi'r0 : i' ≫ r = 0 := by simp [i', r]
  have hri : r ≫ i + r' ≫ i' = 𝟙 X := calc
    r ≫ i + r' ≫ i' = φ.hom ≫ (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) ≫ φ.inv := by
      simp only [r, i, r', i', Preadditive.comp_add, Preadditive.add_comp, Category.assoc]
    _ = 𝟙 X := by rw [biprod.total, Category.id_comp, Iso.hom_inv_id]
  refine ⟨Sum.rec (fun j ↦ r ≫ a j) (fun k ↦ r' ≫ a' k),
    Sum.rec (fun j ↦ b j ≫ i) (fun k ↦ b' k ≫ i'),
    Sum.rec (fun j ↦ by simp [reassoc_of% hir, hba]) (fun k ↦ by simp [reassoc_of% hir', hba']),
    ?_, ?_⟩
  · -- The zero morphisms produced by `simp` live between `Sum.elim W W'` at `inl` or `inr` and
    -- the corresponding `W` or `W'`, equal only up to unfolding `Sum.elim`, hence the `rfl`.
    rintro (j | k) (j' | k') hne
    · simp [reassoc_of% hir, hba0 j j' (fun h ↦ hne (congrArg _ h))]; rfl
    · simp [reassoc_of% hir'0]; rfl
    · simp [reassoc_of% hi'r0]; rfl
    · simp [reassoc_of% hir', hba0' k k' (fun h ↦ hne (congrArg _ h))]; rfl
  · rw [Fintype.sum_sum_type]
    have h1 : ∑ j, r ≫ a j ≫ b j ≫ i = r ≫ (∑ j, a j ≫ b j) ≫ i := by
      simp [Preadditive.sum_comp, Preadditive.comp_sum]
    have h2 : ∑ k, r' ≫ a' k ≫ b' k ≫ i' = r' ≫ (∑ k, a' k ≫ b' k) ≫ i' := by
      simp [Preadditive.sum_comp, Preadditive.comp_sum]
    simpa only [Sum.elim_inl, Sum.elim_inr, Category.assoc, h1, h2, hab, hab', Category.id_comp]
      using hri

/-- Atiyah's decomposition, by induction on the length, as a family of orthogonal retractions
`b j ≫ a j = 𝟙` onto objects with local endomorphism rings whose idempotents sum to `𝟙 X`. -/
private theorem exists_orthogonal_retractions (n : ℕ) :
    ∀ X : C, length X = n →
      ∃ (ι : Type) (_ : Fintype ι) (W : ι → C) (a : ∀ j, X ⟶ W j) (b : ∀ j, W j ⟶ X),
        (∀ j, IsLocalRing (End (W j))) ∧ (∀ j, length (W j) ≤ n) ∧ (∀ j, b j ≫ a j = 𝟙 _) ∧
          (∀ j k, j ≠ k → b j ≫ a k = 0) ∧ ∑ j, a j ≫ b j = 𝟙 X := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro X hn
  by_cases hX0 : IsZero X
  · exact ⟨PEmpty, inferInstance, PEmpty.elim, fun j ↦ j.elim, fun j ↦ j.elim, fun j ↦ j.elim,
      fun j ↦ j.elim, fun j ↦ j.elim, fun j ↦ j.elim, by simp [hX0.eq_of_src (𝟙 X) 0]⟩
  by_cases hXi : Indecomposable X
  · exact ⟨PUnit, inferInstance, fun _ ↦ X, fun _ ↦ 𝟙 X, fun _ ↦ 𝟙 X,
      fun _ ↦ hXi.isLocalRing_end (by simp [hn]), fun _ ↦ hn.le, fun _ ↦ Category.id_comp _,
      fun j k hjk ↦ absurd (Subsingleton.elim j k) hjk, by simp⟩
  -- Split `X` as `Y ⊞ Z` with both summands nonzero, so of smaller lengths adding up to `n`.
  obtain ⟨Y, Z, φ, hY, hZ⟩ : ∃ (Y Z : C) (_ : X ≅ Y ⊞ Z), ¬ IsZero Y ∧ ¬ IsZero Z := by
    by_contra! h
    exact hXi ⟨hX0, fun Y Z φ ↦ or_iff_not_imp_left.mpr (h Y Z φ)⟩
  have hlen : length X = length Y + length Z := by rw [φ.length_eq, length_biprod]
  have hfin : length X ≠ ⊤ := by simp [hn]
  obtain ⟨p, hp⟩ := ENat.ne_top_iff_exists.mp
    (show length Y ≠ ⊤ from fun h ↦ hfin (by simp [hlen, h]))
  obtain ⟨q, hq⟩ := ENat.ne_top_iff_exists.mp
    (show length Z ≠ ⊤ from fun h ↦ hfin (by simp [hlen, h]))
  have hp0 : p ≠ 0 := fun h ↦ hY (length_eq_zero_iff.mp (by simp [← hp, h]))
  have hq0 : q ≠ 0 := fun h ↦ hZ (length_eq_zero_iff.mp (by simp [← hq, h]))
  have hpq : p + q = n := by
    rw [hn, ← hp, ← hq] at hlen
    exact_mod_cast hlen.symm
  obtain ⟨ι, _, W, a, b, hW, hWlen, hba, hba0, hab⟩ := ih p (by omega) Y hp.symm
  obtain ⟨κ, _, W', a', b', hW', hWlen', hba', hba0', hab'⟩ := ih q (by omega) Z hq.symm
  obtain ⟨a'', b'', hba'', hba0'', hab''⟩ :=
    exists_orthogonal_retractions_of_iso_biprod φ hba hba0 hab hba' hba0' hab'
  exact ⟨ι ⊕ κ, inferInstance, Sum.elim W W', a'', b'', Sum.rec hW hW',
    Sum.rec (fun j ↦ (hWlen j).trans (Nat.cast_le.mpr (by omega)))
      (fun k ↦ (hWlen' k).trans (Nat.cast_le.mpr (by omega))), hba'', hba0'', hab''⟩

/-- **Atiyah's theorem.** An object of finite length in an abelian category is a finite
biproduct of objects with local endomorphism rings, each of length at most that of the object. -/
theorem exists_iso_biproduct_of_length_ne_top {X : C} (hX : length X ≠ ⊤) :
    ∃ (n : ℕ) (P : Fin n → C), (∀ i, IsLocalRing (End (P i))) ∧
      (∀ i, length (P i) ≤ length X) ∧ Nonempty (X ≅ ⨁ P) := by
  classical
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hX
  obtain ⟨ι, _, W, a, b, hW, hWlen, hba, hba0, hab⟩ := exists_orthogonal_retractions m X hm.symm
  let σ := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι, fun j ↦ W (σ j), fun j ↦ hW (σ j), fun j ↦ hm ▸ hWlen (σ j),
    ⟨biproduct.lift fun j ↦ a (σ j), biproduct.desc fun j ↦ b (σ j), ?_, ?_⟩⟩
  · rw [biproduct.lift_desc]
    exact (σ.sum_comp fun j ↦ a j ≫ b j).trans hab
  · ext j k
    simp only [Category.assoc, biproduct.ι_desc_assoc, biproduct.lift_π, Category.id_comp,
      biproduct.ι_π]
    split_ifs with h
    · subst h
      simp [hba]
    · exact hba0 _ _ (σ.injective.ne h)

/-- **The endomorphism ring of an object of finite length is semiperfect**, by Atiyah's theorem
(`TauCeti.exists_iso_biproduct_of_length_ne_top`). -/
theorem isSemiperfectRing_end_of_length_ne_top {X : C} (hX : length X ≠ ⊤) :
    IsSemiperfectRing (End X) :=
  have ⟨_, P, hP, _, ⟨φ⟩⟩ := exists_iso_biproduct_of_length_ne_top hX
  isSemiperfectRing_end_of_iso_biproduct P hP φ

end TauCeti
