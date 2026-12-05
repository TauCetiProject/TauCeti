/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

/-!
# Scheme-theoretic images need flat base change

The inclusion `h : 𝔾_m = Spec K[t, t⁻¹] → 𝔸¹_K = Spec K[t]` has scheme-theoretic image all of
`𝔸¹_K`: its kernel is the zero ideal sheaf, because `K[t] → K[t, t⁻¹]` is injective. Base change
along the origin `z : Spec K → 𝔸¹_K`, which is not flat, makes the source empty, since `t` is a
unit of `K[t, t⁻¹]` and maps to `0` in `K`. So the base-changed morphism has kernel the unit ideal
sheaf and empty image, while the inverse image of the image of `h` is all of `Spec K`, which is
nonempty when `K` is nontrivial (for instance a field). When `K` is a field, field extensions of
`K` are flat, so this failure does not occur when the base is changed along a field extension.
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
theorem ker_gmToAffineLine : (gmToAffineLine K).ker = ⊥ :=
  have := (isSchemeTheoreticallyDominant_SpecMap_iff
    (CommRingCat.ofHom (algebraMap K[X] (LaurentPolynomial K)))).2 (toLaurent_injective (R := K))
  Scheme.Hom.ker_eq_bot _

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

/-- The base change of `𝔾_m → 𝔸¹_K` along the origin has kernel the unit ideal sheaf, so its
scheme-theoretic image is empty. -/
theorem ker_pullbackSnd_gmToAffineLine_origin :
    (pullback.snd (C := Scheme.{u}) (gmToAffineLine K) (origin K)).ker = ⊤ := by
  have := isEmpty_pullback_gmToAffineLine_origin K
  exact Scheme.ker_eq_top_of_isEmpty _

/-- **Scheme-theoretic images do not commute with non-flat base change.** For nontrivial `K`,
the kernel of the base change of `𝔾_m → 𝔸¹_K` along the origin is not the inverse image of the
kernel of `𝔾_m → 𝔸¹_K`. The latter kernel is the zero ideal sheaf (`ker_gmToAffineLine`), so its
inverse image is the zero ideal sheaf, cutting out all of the nonempty `Spec K`; the former is the
unit ideal sheaf (`ker_pullbackSnd_gmToAffineLine_origin`), cutting out the empty subscheme. -/
theorem ker_pullbackSnd_gmToAffineLine_origin_ne_comap [Nontrivial K] :
    (pullback.snd (C := Scheme.{u}) (gmToAffineLine K) (origin K)).ker ≠
      (gmToAffineLine K).ker.comap (origin K) := by
  rw [ker_pullbackSnd_gmToAffineLine_origin K, ker_gmToAffineLine K,
    Scheme.IdealSheafData.comap_bot]
  intro h
  obtain ⟨x⟩ : Nonempty (PrimeSpectrum K) := inferInstance
  -- `x` lies in the support of `⊥`, which is all of `Spec K`, but not in that of `⊤`
  exact (h ▸ trivial : x ∈ (⊤ : (Spec (.of K)).IdealSheafData).support)

end TauCeti.AlgebraicGeometry.FlatBaseChangeExamples
