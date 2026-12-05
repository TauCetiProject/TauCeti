/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop

/-!
# Scheme-theoretic images need flat base change

The inclusion `h : 𝔾_m = Spec K[t, t⁻¹] → 𝔸¹_K = Spec K[t]` has scheme-theoretic image all of
`𝔸¹_K`: its kernel is the zero ideal sheaf, because `K[t] → K[t, t⁻¹]` is injective. Base change
along the origin `z : Spec K → 𝔸¹_K`, which is not flat, makes the source empty, since `t` is a
unit of `K[t, t⁻¹]` and maps to `0` in `K`. So the base-changed morphism has kernel the unit ideal
sheaf and empty image, while the inverse image of the image of `h` is the whole point `Spec K`.
Extensions of the ground field are flat, so this failure does not occur when the base is changed
along a field extension.
-/

public section

open CategoryTheory Limits Polynomial LaurentPolynomial

namespace TauCeti.AlgebraicGeometry.FlatBaseChangeExamples

open _root_.AlgebraicGeometry

universe u

variable (K : Type u) [CommRing K]

/-- The inclusion `𝔾_m = Spec K[t, t⁻¹] → 𝔸¹_K = Spec K[t]`. -/
noncomputable abbrev gmToAffineLine :
    Spec (.of (LaurentPolynomial K)) ⟶ Spec (.of K[X]) :=
  Spec.map (CommRingCat.ofHom (algebraMap K[X] (LaurentPolynomial K)))

/-- The origin `Spec K → 𝔸¹_K = Spec K[t]`, given by evaluation at `0`. -/
noncomputable abbrev origin : Spec (.of K) ⟶ Spec (.of K[X]) :=
  Spec.map (CommRingCat.ofHom (evalRingHom (0 : K)))

/-- The scheme-theoretic image of `𝔾_m → 𝔸¹_K` is `𝔸¹_K`: the kernel is the zero ideal sheaf. -/
theorem ker_gmToAffineLine : (gmToAffineLine K).ker = ⊥ := by
  have hker : RingHom.ker (algebraMap K[X] (LaurentPolynomial K)) = ⊥ :=
    (RingHom.injective_iff_ker_eq_bot _).mp (toLaurent_injective (R := K))
  rw [Scheme.Hom.ker_Spec_map, CommRingCat.hom_ofHom, hker, Ideal.map_bot]
  exact (Scheme.IdealSheafData.ofIdealTop_eq_bot_iff _).mpr rfl

/-- `K[t, t⁻¹] ⊗_{K[t]} K`, with `t ↦ 0` on the second factor, is the zero ring. -/
theorem subsingleton_tensorProduct_origin :
    letI := (evalRingHom (0 : K)).toAlgebra
    Subsingleton (TensorProduct K[X] (LaurentPolynomial K) K) := by
  let := (evalRingHom (0 : K)).toAlgebra
  refine subsingleton_of_zero_eq_one ?_
  have hX : (algebraMap K[X] (TensorProduct K[X] (LaurentPolynomial K) K)) X = 0 := by
    rw [Algebra.TensorProduct.algebraMap_apply', RingHom.algebraMap_toAlgebra, coe_evalRingHom,
      eval_X, TensorProduct.tmul_zero]
  have hu : IsUnit ((algebraMap K[X] (TensorProduct K[X] (LaurentPolynomial K) K)) X) := by
    rw [IsScalarTower.algebraMap_apply K[X] (LaurentPolynomial K), algebraMap_eq_toLaurent,
      toLaurent_X]
    exact (isUnit_T 1).map _
  rw [hX] at hu
  exact isUnit_zero_iff.mp hu

/-- **The base change of `𝔾_m → 𝔸¹_K` along the origin has empty source.** -/
theorem isEmpty_pullback_gmToAffineLine_origin :
    IsEmpty (pullback (C := Scheme.{u}) (gmToAffineLine K) (origin K)) := by
  let := (evalRingHom (0 : K)).toAlgebra
  have := subsingleton_tensorProduct_origin K
  exact ⟨fun x ↦ IsEmpty.false (α := PrimeSpectrum (TensorProduct K[X] (LaurentPolynomial K) K))
    ((pullbackSpecIso K[X] (LaurentPolynomial K) K).hom.base x)⟩

/-- **Scheme-theoretic images do not commute with non-flat base change.** The scheme-theoretic
image of `𝔾_m → 𝔸¹_K` is all of `𝔸¹_K` (`ker_gmToAffineLine`), whose inverse image under the
origin is the nonempty `Spec K`; the base change along the origin has kernel the unit ideal sheaf,
so its scheme-theoretic image is empty. -/
theorem ker_pullbackSnd_gmToAffineLine_origin :
    (pullback.snd (C := Scheme.{u}) (gmToAffineLine K) (origin K)).ker = ⊤ := by
  have := isEmpty_pullback_gmToAffineLine_origin K
  exact Scheme.ker_eq_top_of_isEmpty _

end TauCeti.AlgebraicGeometry.FlatBaseChangeExamples
