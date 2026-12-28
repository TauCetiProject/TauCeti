/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Conj
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PlaceProduct
import TauCeti.Algebra.Group.Conj
import TauCeti.LinearAlgebra.Matrix.Charpoly.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map

/-!
# Characteristic polynomials of the rational points of a framed hermitian space

Let `V` be a framed hermitian space over a CM field `E`, with Gram matrix `J` and frame `x`. The
rational points `γ ∈ U(J)(E⁺)` embed in the adelic unitary group by `γ ↦ x⁻¹ γ x`, which does not
change the characteristic polynomial at any place.

## Main definitions

* `TauCeti.FramedHermitianSpace.charpolyPreimage`: the rational points whose characteristic
  polynomial lies in a given set.

## Main results

* `TauCeti.FramedHermitianSpace.charpoly_proj_finiteRationalEmbedding`: at a finite place `w` the
  component of the embedded point `γ` has the characteristic polynomial of `γ`, read over `E_w`.
* `TauCeti.FramedHermitianSpace.charpoly_proj_infiniteRationalEmbedding`: the same at an infinite
  place `w`, with `γ` read over `ℂ` by the embedding of `w`.
* `TauCeti.FramedHermitianSpace.charpoly_proj_finitePart_inv_mul_mul`: at a finite place, the same
  for `g⁻¹ γ g` with `g` in the adelic unitary group, where `γ` is embedded by the frame.
* `TauCeti.FramedHermitianSpace.preimage_image_conjClassesMk_charpolyPreimage`: `charpolyPreimage S`
  is a union of conjugacy classes of `U(J)(E⁺)`.
* `TauCeti.FramedHermitianSpace.charpolyPreimage_smul`: moving the space does not change
  `charpolyPreimage S`.

## Attribution

Adapted from `New.Space.charpoly_atPlace_conj_ratEmbed` in
`src/Lib/Adelic/TraceFormula/ReduciblePolynomials.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit bc0e48a9c6 (Apache 2.0).
-/

public section

open IsDedekindDomain Matrix NumberField Polynomial

namespace TauCeti.FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ι → ℤˣ} (V : FramedHermitianSpace E s)

/-- The rational points of `U(J)` whose characteristic polynomial lies in the set `S`. -/
noncomputable def charpolyPreimage (S : Set E[X]) : Set (unitaryGroupOf V.gram) :=
  (fun γ : unitaryGroupOf V.gram ↦ ((γ : GL ι E) : Matrix ι ι E).charpoly) ⁻¹' S

/-- `charpolyPreimage S` is the preimage of `S` under the characteristic polynomial. -/
theorem charpolyPreimage_def (S : Set E[X]) :
    V.charpolyPreimage S =
      (fun γ : unitaryGroupOf V.gram ↦ ((γ : GL ι E) : Matrix ι ι E).charpoly) ⁻¹' S :=
  (rfl)

/-- Moving a space does not change its rational points or their characteristic polynomials. -/
@[simp]
theorem charpolyPreimage_smul (g : (adelicUnitaryGroup E s)ᵐᵒᵖ) (S : Set E[X]) :
    (g • V).charpolyPreimage S = V.charpolyPreimage S := by
  simp only [charpolyPreimage_def]
  -- `g • V` has the Gram matrix of `V`, hence the same rational points.
  rfl

/-- A rational point lies in `charpolyPreimage S` exactly when its characteristic polynomial lies
in `S`. -/
@[simp]
theorem mem_charpolyPreimage_iff {S : Set E[X]} {γ : unitaryGroupOf V.gram} :
    γ ∈ V.charpolyPreimage S ↔ ((γ : GL ι E) : Matrix ι ι E).charpoly ∈ S :=
  Iff.rfl

/-- Conjugate rational points have the same characteristic polynomial. -/
theorem charpoly_eq_of_isConj {γ δ : unitaryGroupOf V.gram} (h : IsConj γ δ) :
    ((δ : GL ι E) : Matrix ι ι E).charpoly = ((γ : GL ι E) : Matrix ι ι E).charpoly :=
  Matrix.charpoly_eq_of_isConj
    (((Units.coeHom _).comp (unitaryGroupOf V.gram).subtype).map_isConj h)

/-- Conjugate rational points lie in `charpolyPreimage S` together. -/
theorem mem_charpolyPreimage_iff_of_isConj {S : Set E[X]} {γ δ : unitaryGroupOf V.gram}
    (h : IsConj γ δ) : γ ∈ V.charpolyPreimage S ↔ δ ∈ V.charpolyPreimage S := by
  rw [mem_charpolyPreimage_iff, mem_charpolyPreimage_iff, V.charpoly_eq_of_isConj h]

/-- `charpolyPreimage S` is a union of conjugacy classes of `U(J)(E⁺)`. -/
theorem preimage_image_conjClassesMk_charpolyPreimage (S : Set E[X]) :
    ConjClasses.mk ⁻¹' (ConjClasses.mk '' V.charpolyPreimage S) = V.charpolyPreimage S := by
  refine (Set.subset_preimage_image _ _).antisymm' ?_
  rintro δ ⟨γ, hγ, h⟩
  exact (V.mem_charpolyPreimage_iff_of_isConj (ConjClasses.mk_eq_mk_iff_isConj.1 h)).1 hγ

/-- A representative of a conjugacy class of points of `charpolyPreimage S` lies in
`charpolyPreimage S`. -/
theorem out_mem_charpolyPreimage {S : Set E[X]} {c : ConjClasses (unitaryGroupOf V.gram)}
    (hc : c ∈ ConjClasses.mk '' V.charpolyPreimage S) : Quotient.out c ∈ V.charpolyPreimage S := by
  rw [← V.preimage_image_conjClassesMk_charpolyPreimage, Set.mem_preimage, ConjClasses.mk_out]
  exact hc

/-- The component at a finite place `w` of a rational point `γ`, embedded in `G_f`, has the
characteristic polynomial of `γ`, read over `E_w`. -/
@[simp]
theorem charpoly_proj_finiteRationalEmbedding (w : HeightOneSpectrum (𝓞 E))
    (γ : unitaryGroupOf V.gram) :
    (finiteAdelicUnitaryGroup.proj E ι w (V.finiteRationalEmbedding γ) :
        Matrix ι ι (w.adicCompletion E)).charpoly =
      ((γ : GL ι E) : Matrix ι ι E).charpoly.map (algebraMap E (w.adicCompletion E)) := by
  rw [V.proj_finiteRationalEmbedding, Units.val_mul, Units.val_mul, coe_units_inv,
    charpoly_units_conj', GeneralLinearGroup.val_map_apply, charpoly_map]

/-- The component at an infinite place `w` of a rational point `γ`, embedded in `G_∞(s)`, has the
characteristic polynomial of `γ`, read over `ℂ` by the embedding of `w`. -/
theorem charpoly_proj_infiniteRationalEmbedding (w : InfinitePlace E)
    (γ : unitaryGroupOf V.gram) :
    ((infiniteAdelicUnitaryGroup.proj s w (V.infiniteRationalEmbedding γ) : GL ι ℂ) :
        Matrix ι ι ℂ).charpoly = ((γ : GL ι E) : Matrix ι ι E).charpoly.map w.embedding := by
  rw [infiniteAdelicUnitaryGroup.coe_proj, coe_infiniteRationalEmbedding, charpoly_map,
    Units.val_mul, Units.val_mul, coe_units_inv, charpoly_units_conj',
    GeneralLinearGroup.val_map_apply, charpoly_map, Polynomial.map_map,
    infiniteAdeleToComplex_comp_algebraMap]

/-- At a finite place `w`, the component of `g⁻¹ γ g` for `g ∈ G(s)`, where the rational point `γ`
is embedded by the frame, has the characteristic polynomial of `γ`, read over `E_w`. -/
theorem charpoly_proj_finitePart_inv_mul_mul (w : HeightOneSpectrum (𝓞 E))
    (γ : unitaryGroupOf V.gram) (g : adelicUnitaryGroup E s) :
    (finiteAdelicUnitaryGroup.proj E ι w
        (adelicUnitaryGroup.finitePart E s (g⁻¹ * V.rationalEmbedding γ * g)) :
          Matrix ι ι (w.adicCompletion E)).charpoly =
      ((γ : GL ι E) : Matrix ι ι E).charpoly.map (algebraMap E (w.adicCompletion E)) := by
  rw [← V.charpoly_proj_finiteRationalEmbedding w γ, ← finitePart_rationalEmbedding]
  simp only [map_mul, map_inv, Units.val_mul, coe_units_inv, charpoly_units_conj']

end TauCeti.FramedHermitianSpace
