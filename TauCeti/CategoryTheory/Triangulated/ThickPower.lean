/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Triangulated.Subcategory
public import Mathlib.RingTheory.Nilpotent.Defs
public import TauCeti.CategoryTheory.ObjectProperty.FactorsThrough

/-!
# Membership in a thick subcategory up to a power of an endomorphism

Let `P` be a class of objects of a pretriangulated category that is closed under fibres and
retracts. For example, `P` is a thick subcategory. Let `f` be an
endomorphism of `X` with cone in `P`. This file proves that `X` is in `P` if and only if some power
of `f` factors through an object of `P`.

The main case is the multiplication by an integer `ℓ`. Suppose that the cone of `ℓ • 𝟙 X` is in `P`,
and that `X` is a retract of an object of `P` up to a power of `ℓ`. Then `X` is in `P`. This reduces
the generation of a category of perfect complexes over `ℤ_ℓ` to a statement after inversion of `ℓ`
and a statement modulo `ℓ`.

## Main results

* `CategoryTheory.ObjectProperty.FactorsThrough.of_comp_of_trW`: for `P` closed under fibres,
  if `f` has cone in `P` and `g ≫ f` factors through an object of `P`, then so
  does `g`.
* `CategoryTheory.ObjectProperty.factorsThrough_iff_of_trW`: a morphism with cone in a thick
  subcategory `P` factors through an object of `P` if and only if its source is in `P`.
* `CategoryTheory.ObjectProperty.prop_iff_exists_factorsThrough_pow`: the statement for the powers
  of an endomorphism.
* `CategoryTheory.ObjectProperty.prop_iff_exists_factorsThrough_pow_zsmul_id`: the statement for the
  powers of an integer.
* `CategoryTheory.ObjectProperty.prop_of_trW_of_isNilpotent`: an object with a nilpotent
  endomorphism whose cone is in `P` is in `P`.
* `CategoryTheory.ObjectProperty.prop_of_trW_of_isNilpotent_mul`: the same for a nilpotent product
  of two endomorphisms whose cones are in `P`.

## References

* P. Balmer, *Spectra, spectra, spectra – tensor triangular spectra versus Zariski spectra of
  endomorphism rings*, Algebr. Geom. Topol. 10 (2010), proof of Theorem 2.15.
* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Theorem VIII.5.1, reduction at the start of the proof](https://arxiv.org/abs/2102.13459)
-/

public section

namespace CategoryTheory

namespace ObjectProperty

open Limits Pretriangulated

variable {C : Type*} [Category* C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (P : ObjectProperty C)
  [P.IsTriangulatedClosed₁]

variable {P} in
/-- Let `P` be closed under fibres, and let `f : X ⟶ Y` be a
morphism with cone in `P`. If `g ≫ f` factors through an object of `P`, then so does `g`. The
octahedral axiom is not necessary. -/
theorem FactorsThrough.of_comp_of_trW {W X Y : C} {g : W ⟶ X} {f : X ⟶ Y}
    (h : P.FactorsThrough (g ≫ f)) (hf : P.trW f) :
    P.FactorsThrough g := by
  -- The lift and correction follow the surjectivity proof of
  -- `CategoryTheory.Pretriangulated.isIso₂_of_isIso₁₃`.
  obtain ⟨A, hA, u, v, huv⟩ := (P.factorsThrough_iff _).1 h
  obtain ⟨K, a, b, hT, hK⟩ := hf
  -- Complete the square on the inverse rotations so that both boundary maps commute.
  obtain ⟨B, hPB, i, c, hB⟩ := P.distinguished_cocone_triangle₁ (v ≫ a) hA hK
  have hfa : f ≫ a = 0 := comp_distTriang_mor_zero₁₂ _ hT
  obtain ⟨u', hu'⟩ := Triangle.coyoneda_exact₂ _ hB u (by
    rw [Triangle.mk_mor₂, ← Category.assoc, ← huv, Category.assoc, hfa, comp_zero])
  obtain ⟨w, hw₁, hw⟩ := complete_distinguished_triangle_morphism₂ _ _
    (inv_rot_of_distTriang _ hB) (inv_rot_of_distTriang _ hT) (𝟙 _) v (by
      simp [Triangle.invRotate])
  dsimp only [Triangle.invRotate, Triangle.mk] at u' hu' w hw hw₁
  -- The inverse rotation writes its middle vertex as `(𝟭 C).obj X`.
  let w' : B ⟶ X := w
  have hw' : i ≫ v = w' ≫ f := hw
  rw [Category.id_comp] at hw₁
  obtain ⟨s, hs⟩ := Triangle.coyoneda_exact₂ _ (inv_rot_of_distTriang _ hT) (g - u' ≫ w') (by
    dsimp only [Triangle.invRotate, Triangle.mk]
    rw [Preadditive.sub_comp, Category.assoc, ← hw', ← reassoc_of% hu', huv, sub_self])
  let δ : K⟦(-1 : ℤ)⟧ ⟶ B := (Triangle.mk i (v ≫ a) c).invRotate.mor₁
  have hδ : (s ≫ δ) ≫ w' = g - u' ≫ w' := by
    rw [Category.assoc]
    exact (congrArg (s ≫ ·) hw₁).trans hs.symm
  refine (P.factorsThrough_iff g).2 ⟨B, hPB, u' + s ≫ δ, w', ?_⟩
  rw [Preadditive.add_comp, hδ, add_sub_cancel]


/-- Let `P` be closed under fibres and retracts, for example a
thick subcategory. Let `f : X ⟶ Y` be a morphism with cone in `P`. Then `f` factors through an
object of `P` if and only if `X` is in `P`. -/
theorem factorsThrough_iff_of_trW [P.IsStableUnderRetracts] {X Y : C} {f : X ⟶ Y}
    (hf : P.trW f) : P.FactorsThrough f ↔ P X := by
  refine ⟨fun h ↦ (P.factorsThrough_id_iff X).1 (.of_comp_of_trW (g := 𝟙 X) (f := f) ?_ hf),
    fun h ↦ (P.factorsThrough_iff f).mpr ⟨X, h, 𝟙 X, f, (Category.id_comp f).symm⟩⟩
  rwa [Category.id_comp]

variable [P.IsStableUnderRetracts]

/-- **Membership up to a power of an endomorphism.** Let `f` be an endomorphism of `X` with cone in
`P`, where `P` is closed under fibres and retracts. Then `X` is in `P` if and
only if some power of `f` factors through an object of `P`. -/
theorem prop_iff_exists_factorsThrough_pow {X : C} {f : End X} (hf : P.trW f.asHom) :
    P X ↔ ∃ n : ℕ, P.FactorsThrough (f ^ n).asHom := by
  refine ⟨fun h ↦ ⟨0, ?_⟩, fun ⟨n, h⟩ ↦ ?_⟩
  · rw [pow_zero, End.one_asHom]
    exact (P.factorsThrough_id_iff X).2 h
  induction n with
  | zero =>
    rw [pow_zero, End.one_asHom] at h
    exact (P.factorsThrough_id_iff X).1 h
  | succ n ih =>
    rw [pow_succ', End.mul_asHom] at h
    exact ih (h.of_comp_of_trW hf)

/-- Let `P` be closed under fibres and retracts, for example a thick subcategory. If two
endomorphisms `f` and `g` of `X` have their cones in `P` and their product is nilpotent, then `X`
is in `P`. -/
theorem prop_of_trW_of_isNilpotent_mul {X : C} {f g : End X} (hf : P.trW f.asHom)
    (hg : P.trW g.asHom) (hn : IsNilpotent (f * g)) : P X := by
  obtain ⟨n, hn⟩ := hn
  have : P.Nonempty := by
    obtain ⟨Z, _, _, _, hZ⟩ := hf
    exact ⟨Z, hZ⟩
  have h : P.FactorsThrough ((f * g) ^ n).asHom := by
    rw [hn, End.zero_asHom]
    exact FactorsThrough.zero P X X
  clear hn
  induction n with
  | zero => exact (P.factorsThrough_id_iff X).1 (by simpa using h)
  | succ n ih =>
    rw [pow_succ', mul_assoc, End.mul_asHom, End.mul_asHom] at h
    exact ih ((h.of_comp_of_trW hf).of_comp_of_trW hg)

/-- **Objects are built from the cone of a nilpotent endomorphism** (Balmer 2010, proof of
Theorem 2.15). Let `P` be closed under fibres and retracts, for example a thick subcategory. If a
nilpotent endomorphism `f` of `X` has its cone in `P`, then `X` is in `P`. -/
theorem prop_of_trW_of_isNilpotent {X : C} {f : End X} (hf : P.trW f.asHom)
    (hn : IsNilpotent f) : P X :=
  P.prop_of_trW_of_isNilpotent_mul hf hf ((Commute.refl f).isNilpotent_mul_left hn)

/-- **Membership up to a power of an integer.** Let `X` be an object such that the cone of an
integer `ℓ` on `X` is in `P`, where `P` is closed under fibres and retracts.
Then `X` is in `P` if and only if some power of `ℓ` on `X` factors through an object of `P`. -/
theorem prop_iff_exists_factorsThrough_pow_zsmul_id {X : C} {ℓ : ℤ} (hℓ : P.trW (ℓ • 𝟙 X)) :
    P X ↔ ∃ n : ℕ, P.FactorsThrough (ℓ ^ n • 𝟙 X) := by
  have h (n : ℕ) : ((ℓ • 1 : End X) ^ n).asHom = ℓ ^ n • 𝟙 X := by
    rw [smul_pow, one_pow, End.smul_asHom, End.one_asHom]
  simpa only [h] using P.prop_iff_exists_factorsThrough_pow (f := (ℓ • 1 : End X))
    (by rwa [End.smul_asHom, End.one_asHom])

end ObjectProperty

end CategoryTheory
