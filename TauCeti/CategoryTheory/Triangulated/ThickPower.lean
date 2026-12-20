/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Triangulated.Subcategory
public import TauCeti.CategoryTheory.ObjectProperty.FactorsThrough
public import TauCeti.CategoryTheory.ObjectProperty.Retract
import TauCeti.CategoryTheory.Triangulated.ExtensionClosed

/-!
# Membership in a thick subcategory up to a power of an endomorphism

Let `P` be a class of objects of a pretriangulated category that is closed under extensions, under
retracts and under the shift by `-1`. For example, `P` is a thick subcategory. Let `f` be an
endomorphism of `X` with cone in `P`. This file proves that `X` is in `P` if and only if some power
of `f` factors through an object of `P`.

The main case is the multiplication by an integer `ℓ`. Suppose that the cone of `ℓ • 𝟙 X` is in `P`,
and that `X` is a retract of an object of `P` up to a power of `ℓ`. Then `X` is in `P`. This reduces
the generation of a category of perfect complexes over `ℤ_ℓ` to a statement after inversion of `ℓ`
and a statement modulo `ℓ`.

## Main results

* `CategoryTheory.ObjectProperty.FactorsThrough.of_comp_of_trW`: for `P` closed under extensions and
  the shift by `-1`, if `f` has cone in `P` and `g ≫ f` factors through an object of `P`, then so
  does `g`.
* `CategoryTheory.ObjectProperty.factorsThrough_iff_of_trW`: a morphism with cone in a thick
  subcategory `P` factors through an object of `P` if and only if its source is in `P`.
* `CategoryTheory.ObjectProperty.prop_iff_exists_factorsThrough_pow`: the statement for the powers
  of an endomorphism.
* `CategoryTheory.ObjectProperty.prop_iff_exists_factorsThrough_pow_zsmul_id`: the statement for the
  powers of an integer.

## References

* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Theorem VIII.5.1, reduction at the start of the proof](https://arxiv.org/abs/2102.13459)
-/

public section

namespace CategoryTheory

namespace ObjectProperty

open Limits Pretriangulated

variable {C : Type*} [Category* C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (P : ObjectProperty C)
  [P.IsTriangulatedClosed₂] [P.IsStableUnderShiftBy (-1 : ℤ)]

variable {P} in
/-- Let `P` be closed under extensions and under the shift by `-1`, and let `f : X ⟶ Y` be a
morphism with cone in `P`. If `g ≫ f` factors through an object of `P`, then so does `g`. The
octahedral axiom is not necessary. -/
theorem FactorsThrough.of_comp_of_trW {W X Y : C} {g : W ⟶ X} {f : X ⟶ Y}
    (h : P.FactorsThrough (g ≫ f)) (hf : P.trW f) :
    P.FactorsThrough g := by
  obtain ⟨A, hA, u, v, huv⟩ := (P.factorsThrough_iff _).1 h
  obtain ⟨K, a, b, hT, hK⟩ := hf
  -- The fibre `B` of `v ≫ a : A ⟶ K` is in `P`. The morphisms `u` and `B ⟶ A ⟶ Y` lift to it and
  -- from it, and the difference of `g` and the composite `W ⟶ B ⟶ X` factors through `K⟦-1⟧`.
  obtain ⟨B, hPB, i, c, hB⟩ := P.distinguished_cocone_triangle₁ (v ≫ a) hA hK
  have hfa : f ≫ a = 0 := comp_distTriang_mor_zero₁₂ _ hT
  obtain ⟨u', hu'⟩ := Triangle.coyoneda_exact₂ _ hB u (by
    rw [Triangle.mk_mor₂, ← Category.assoc, ← huv, Category.assoc, hfa, comp_zero])
  obtain ⟨w, hw⟩ := Triangle.coyoneda_exact₂ _ hT (i ≫ v) (by
    rw [Triangle.mk_mor₂, Category.assoc]
    exact comp_distTriang_mor_zero₁₂ _ hB)
  dsimp only [Triangle.mk] at u' hu' w hw
  obtain ⟨s, hs⟩ := Triangle.coyoneda_exact₂ _ (inv_rot_of_distTriang _ hT) (g - u' ≫ w) (by
    dsimp only [Triangle.invRotate, Triangle.mk]
    rw [Preadditive.sub_comp, Category.assoc, ← hw, ← reassoc_of% hu', huv, sub_self])
  have hgw : g = u' ≫ w + (g - u' ≫ w) := (add_sub_cancel _ _).symm
  have hg : P.isoClosure.FactorsThrough g := by
    rw [hgw, hs]
    exact ((P.factorsThrough_comp hPB _ _).mono P.le_isoClosure).add
      ((P.factorsThrough_comp (P.le_shift (-1) _ hK) _ _).mono P.le_isoClosure)
  obtain ⟨Z, ⟨Z', hZ', ⟨e⟩⟩, p, q, rfl⟩ := (P.isoClosure.factorsThrough_iff g).1 hg
  rw [← e.hom_inv_id_assoc q, ← Category.assoc]
  exact P.factorsThrough_comp hZ' _ _

/-- Let `P` be closed under extensions, under retracts and under the shift by `-1`, for example a
thick subcategory. Let `f : X ⟶ Y` be a morphism with cone in `P`. Then `f` factors through an
object of `P` if and only if `X` is in `P`. -/
theorem factorsThrough_iff_of_trW [P.IsStableUnderRetracts] {X Y : C} {f : X ⟶ Y}
    (hf : P.trW f) : P.FactorsThrough f ↔ P X := by
  refine ⟨fun h ↦ (P.factorsThrough_id_iff X).1 (.of_comp_of_trW (g := 𝟙 X) (f := f) ?_ hf),
    fun h ↦ (P.factorsThrough_iff f).mpr ⟨X, h, 𝟙 X, f, (Category.id_comp f).symm⟩⟩
  rwa [Category.id_comp]

variable [P.IsStableUnderRetracts]

/-- **Membership up to a power of an endomorphism.** Let `f` be an endomorphism of `X` with cone in
`P`, where `P` is closed under extensions, retracts and the shift by `-1`. Then `X` is in `P` if and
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

/-- **Membership up to a power of an integer.** Let `X` be an object such that the cone of an
integer `ℓ` on `X` is in `P`, where `P` is closed under extensions, retracts and the shift by `-1`.
Then `X` is in `P` if and only if some power of `ℓ` on `X` factors through an object of `P`. -/
theorem prop_iff_exists_factorsThrough_pow_zsmul_id {X : C} {ℓ : ℤ} (hℓ : P.trW (ℓ • 𝟙 X)) :
    P X ↔ ∃ n : ℕ, P.FactorsThrough (ℓ ^ n • 𝟙 X) := by
  have h (n : ℕ) : ((ℓ • 1 : End X) ^ n).asHom = ℓ ^ n • 𝟙 X := by
    rw [smul_pow, one_pow, End.smul_asHom, End.one_asHom]
  simpa only [h] using P.prop_iff_exists_factorsThrough_pow (f := (ℓ • 1 : End X))
    (by rwa [End.smul_asHom, End.one_asHom])

end ObjectProperty

end CategoryTheory
