/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.Length
public import TauCeti.CategoryTheory.Preadditive.KrullSchmidt.Semiperfect
import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Basic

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

For an endomorphism `f`, the lengths of the images of the powers `fⁿ` decrease, so they stabilise
(`CategoryTheory.End.exists_length_image_pow_eq`), and some power `g = fⁿ⁺¹` has image `I` as long
as the image of `g ≫ g`. Writing `g = p ≫ i` with `p : X ⟶ I` epic and `i : I ⟶ X` monic, the
endomorphism `i ≫ p` of `I` is then an isomorphism
(`CategoryTheory.isIso_image_ι_comp_comp_factorThruImage`). If `I` is zero, so is `g`. Otherwise
`i` is an isomorphism, as `X` is indecomposable (`TauCeti.isIso_of_isIso_comp`), hence so are `p`
and `g`. Comparing lengths of images avoids the lattices of subobjects, and reaches the
stabilisation of Krause's bi-chain argument directly.

Atiyah's theorem is proved by induction on the length: an object that is neither zero nor
indecomposable is a biproduct `Y ⊞ Z` of two nonzero summands, of smaller length by `length_biprod`.
Decompositions `Y ≅ ⨁ W` and `Z ≅ ⨁ W'` combine into `Y ⊞ Z ≅ ⨁ Sum.elim W W'`
(`TauCeti.biproductSumIso`), reindexed along `finSumFinEquiv`.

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

namespace CategoryTheory.Indecomposable

open TauCeti

variable {C : Type u} [Category.{v} C] [Abelian C] {X : C}

/-- **Fitting's lemma.** Every endomorphism of an indecomposable object of finite length in an
abelian category is nilpotent or invertible. -/
theorem isNilpotent_or_isUnit (hX : Indecomposable X) (hfin : length X ≠ ⊤) (f : End X) :
    IsNilpotent f ∨ IsUnit f := by
  obtain ⟨n, hn⟩ := f.exists_length_image_pow_eq
  set g := f ^ (n + 1) with hg
  by_cases hI : IsZero (image g.asHom)
  · exact Or.inl ⟨n + 1, End.ext (eq_zero_of_length_image_eq_zero _ (length_eq_zero_iff.mpr hI))⟩
  -- The image of `g ≫ g = f ^ (2 * n + 2)` is as long as the image of `g`.
  have hgg : length (image (g.asHom ≫ 𝟙 X ≫ g.asHom)) = length (image g.asHom) := by
    rw [Category.id_comp, ← End.mul_asHom, hg, ← pow_add, hn (n + 1 + (n + 1)) (by omega),
      hn (n + 1) le_self_add]
  -- So `g` restricts to an automorphism `θ = i ≫ p` of its image, where `g = p ≫ i`.
  have hθ := isIso_image_ι_comp_comp_factorThruImage
    (hgg ▸ ne_top_of_le_ne_top hfin (length_image_le_right _)) hgg.ge hgg.ge
  rw [Category.id_comp] at hθ
  -- As `X` is indecomposable and the image nonzero, `i` is invertible, hence so are `p` and `g`.
  have := isIso_of_isIso_comp (fun h0 ↦ hI ((IsZero.iff_id_eq_zero _).mpr h0))
    (fun _ he ↦ idempotent_eq_zero_or_id_of_indecomposable hX he) _ _ hθ
  have := IsIso.of_isIso_comp_left (image.ι g.asHom) (factorThruImage g.asHom)
  have : IsIso g.asHom := by
    rw [← image.fac g.asHom]
    infer_instance
  exact Or.inr ((isUnit_pow_iff n.succ_ne_zero).mp ((isUnit_iff_isIso g).mpr this))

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

/-- Atiyah's theorem for an object of length `n`, by strong induction on `n`. -/
private theorem exists_iso_biproduct_of_length_eq (n : ℕ) :
    ∀ X : C, length X = n → ∃ (r : ℕ) (P : Fin r → C), (∀ i, IsLocalRing (End (P i))) ∧
      (∀ i, length (P i) ≤ n) ∧ Nonempty (X ≅ ⨁ P) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro X hn
  by_cases hX0 : IsZero X
  · exact ⟨0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0,
      ⟨hX0.iso (isZero_biproduct_of_isEmpty _)⟩⟩
  by_cases hXi : Indecomposable X
  · exact ⟨1, fun _ ↦ X, fun _ ↦ hXi.isLocalRing_end (by simp [hn]), fun _ ↦ hn.le,
      ⟨(biproductUniqueIso fun _ : Fin 1 ↦ X).symm⟩⟩
  -- Split `X` as `Y ⊞ Z` with both summands nonzero, so of smaller lengths adding up to `n`.
  obtain ⟨Y, Z, φ, hY, hZ⟩ : ∃ (Y Z : C) (_ : X ≅ Y ⊞ Z), ¬ IsZero Y ∧ ¬ IsZero Z := by
    by_contra! h
    exact hXi ⟨hX0, fun Y Z φ ↦ or_iff_not_imp_left.mpr (h Y Z φ)⟩
  have hlen : length X = length Y + length Z := by rw [φ.length_eq, length_biprod]
  have hfin : length Y + length Z ≠ ⊤ := hlen ▸ hn ▸ ENat.natCast_ne_top n
  rw [Ne, ENat.add_eq_top, not_or] at hfin
  obtain ⟨p, hp⟩ := ENat.ne_top_iff_exists.mp hfin.1
  obtain ⟨q, hq⟩ := ENat.ne_top_iff_exists.mp hfin.2
  have hp0 : p ≠ 0 := fun h ↦ hY (length_eq_zero_iff.mp (by simp [← hp, h]))
  have hq0 : q ≠ 0 := fun h ↦ hZ (length_eq_zero_iff.mp (by simp [← hq, h]))
  have hpq : p + q = n := by
    rw [hn, ← hp, ← hq] at hlen
    exact_mod_cast hlen.symm
  obtain ⟨r, W, hW, hWlen, ⟨eY⟩⟩ := ih p (by omega) Y hp.symm
  obtain ⟨s, W', hW', hWlen', ⟨eZ⟩⟩ := ih q (by omega) Z hq.symm
  have hloc : ∀ j, IsLocalRing (End (Sum.elim W W' j)) := Sum.rec hW hW'
  have hle : ∀ j, length (Sum.elim W W' j) ≤ n := Sum.rec
    (fun j ↦ (hWlen j).trans (Nat.cast_le.mpr (by omega)))
    (fun k ↦ (hWlen' k).trans (Nat.cast_le.mpr (by omega)))
  exact ⟨r + s, fun i ↦ Sum.elim W W' (finSumFinEquiv.symm i), fun i ↦ hloc _, fun i ↦ hle _,
    ⟨φ ≪≫ biprod.mapIso eY eZ ≪≫ (biproductSumIso W W').symm ≪≫
      biproduct.whiskerEquiv finSumFinEquiv fun j ↦ eqToIso (by simp)⟩⟩

/-- **Atiyah's theorem.** An object of finite length in an abelian category is a finite
biproduct of objects with local endomorphism rings, each of length at most that of the object. -/
theorem exists_iso_biproduct_of_length_ne_top {X : C} (hX : length X ≠ ⊤) :
    ∃ (n : ℕ) (P : Fin n → C), (∀ i, IsLocalRing (End (P i))) ∧
      (∀ i, length (P i) ≤ length X) ∧ Nonempty (X ≅ ⨁ P) := by
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hX
  obtain ⟨r, P, hP, hPlen, hφ⟩ := exists_iso_biproduct_of_length_eq m X hm.symm
  exact ⟨r, P, hP, fun i ↦ hm ▸ hPlen i, hφ⟩

/-- **The endomorphism ring of an object of finite length is semiperfect**, by Atiyah's theorem
(`TauCeti.exists_iso_biproduct_of_length_ne_top`). -/
theorem isSemiperfectRing_end_of_length_ne_top {X : C} (hX : length X ≠ ⊤) :
    IsSemiperfectRing (End X) :=
  have ⟨_, P, hP, _, ⟨φ⟩⟩ := exists_iso_biproduct_of_length_ne_top hX
  isSemiperfectRing_end_of_iso_biproduct P hP φ

end TauCeti
