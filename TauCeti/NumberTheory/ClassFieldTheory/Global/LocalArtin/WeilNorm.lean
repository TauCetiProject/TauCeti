/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Archimedean.Norm
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Norm
public import TauCeti.NumberTheory.NumberField.Global.Places.Basic
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

/-!
# The Weil norms of the arithmetic local Artin symbols of a global element

Let `K` be a number field and `x ∈ Kˣ`. At every place `v` of `K` the arithmetic local Artin map
sends the image of `x` in the completion `K_v` to an element of the Weil group (or of its
abelianization) whose Weil norm is `‖x‖_v⁻¹`, the inverse of the normalized absolute value
`TauCeti.GlobalNumberFields.normalizedAbsValue`:

* at a finite place, through `weilArtinMap` of `v.adicCompletion K`
  (`coe_weilAbsNormAbelianization_weilArtinMap_adicCompletion`);
* at a real place, through `WeilGroupReal.localWeilArtinEquiv` applied to the real embedding
  (`coe_absNormAbelianization_localWeilArtinEquiv_embedding_of_isReal`);
* at a complex place, through `WeilGroupComplex.localWeilArtinEquiv` applied to a complex
  embedding defining the place (`coe_absNorm_localWeilArtinEquiv_embedding_of_isComplex`).

The archimedean ones are the inverses of the Weil norms under the geometric identifications
`W_ℝ^ab ≅ ℝˣ` and `W_ℂ = ℂˣ`, which are `‖x‖_w`
(`coe_absNormAbelianization_topologicalAbelianizationEquiv_symm_embedding_of_isReal`,
`coe_absNorm_embedding_of_isComplex`); the latter multiply to `|N_{K/ℚ}(x)|` over the infinite
places (`prod_mul_prod_weilNorm_geometric_infinitePlace`), so the arithmetic ones multiply to
`|N_{K/ℚ}(x)|⁻¹` (`prod_mul_prod_weilNorm_localWeilArtin_infinitePlace`).

By the product formula the finite-place factors multiply to `|N_{K/ℚ}(x)|`
(`finprod_coe_weilAbsNormAbelianization_weilArtinMap_adicCompletion`) and all the factors
multiply to `1` (`finprod_mul_prod_mul_prod_weilNorm_localWeilArtin_eq_one`). This is what the
local components of a global reciprocity map, which is trivial on principal ideles, must satisfy.
Pairing the arithmetic Artin maps at the finite places with the geometric identifications
`W_ℝ^ab ≅ ℝˣ` and `W_ℂ = ℂˣ` at the infinite places fails it: the product is then
`N_{K/ℚ}(x)²` (`finprod_mul_prod_mul_prod_weilNorm_geometric_infinitePlace_eq_sq_norm`), which
is `4` for `x = 2 ∈ ℚˣ`.

## References

* T. J. Haines, *The stable Bernstein center and test functions for Shimura varieties*, §4.
* J. Neukirch, *Algebraic Number Theory*, Chapter III, §1 (the product formula).
-/

public section

noncomputable section

namespace TauCeti.ClassFieldTheory

open IsDedekindDomain NumberField TauCeti.GlobalNumberFields

variable {K : Type} [Field K] [NumberField K]

/-- At a finite place `v`, the Weil norm of the arithmetic Artin symbol of `x ∈ Kˣ` is
`‖x‖_v⁻¹`. -/
theorem coe_weilAbsNormAbelianization_weilArtinMap_adicCompletion
    (v : HeightOneSpectrum (𝓞 K)) (x : Kˣ) :
    ((weilAbsNormAbelianization (v.adicCompletion K) (weilArtinMap (v.adicCompletion K)
        (Units.map (algebraMap K (v.adicCompletion K) : K →* v.adicCompletion K) x)) : ℝˣ) : ℝ) =
      (normalizedAbsValue (.inl v) (x : K))⁻¹ := by
  rw [coe_weilAbsNormAbelianization_weilArtinMap, normalizedAbsValue_inl_eq_norm_coe, ← coe_nnNorm,
    ← v.normalizedAbsoluteValue_adicCompletion_eq_nnnorm]
  norm_cast

/-- At a real place `w`, the Weil norm of the class in `W_ℝ^ab` that the geometric identification
`WeilGroupReal.topologicalAbelianizationEquiv` attaches to the real embedding of `x ∈ Kˣ` is
`‖x‖_w = |x|_w`. -/
theorem coe_absNormAbelianization_topologicalAbelianizationEquiv_symm_embedding_of_isReal
    {w : InfinitePlace K} (hw : w.IsReal) (x : Kˣ) :
    ((WeilGroupReal.absNormAbelianization (WeilGroupReal.topologicalAbelianizationEquiv.symm
        (Units.map (w.embedding_of_isReal hw : K →* ℝ) x)) : ℝˣ) : ℝ) =
      normalizedAbsValue (.inr w) (x : K) := by
  rw [WeilGroupReal.coe_absNormAbelianization, ContinuousMulEquiv.apply_symm_apply,
    normalizedAbsValue_inr_of_isReal hw, ← InfinitePlace.norm_embedding_of_isReal hw,
    Real.norm_eq_abs, Units.coe_map, MonoidHom.coe_ofClass]

/-- At a complex place `w`, the Weil norm of the image of `x ∈ Kˣ` under a complex embedding
defining `w`, viewed in `W_ℂ = ℂˣ`, is `‖x‖_w = |x|_w²`. -/
theorem coe_absNorm_embedding_of_isComplex {w : InfinitePlace K} (hw : w.IsComplex) (x : Kˣ) :
    ((WeilGroupComplex.absNorm (Units.map (w.embedding : K →* ℂ) x) : ℝˣ) : ℝ) =
      normalizedAbsValue (.inr w) (x : K) := by
  rw [WeilGroupComplex.coe_absNorm, normalizedAbsValue_inr_of_isComplex hw,
    ← InfinitePlace.norm_embedding_eq, Units.coe_map, MonoidHom.coe_ofClass]

/-- At a real place `w`, the Weil norm of the arithmetic Artin symbol of the real embedding of
`x ∈ Kˣ` is `‖x‖_w⁻¹ = |x|_w⁻¹`. -/
theorem coe_absNormAbelianization_localWeilArtinEquiv_embedding_of_isReal
    {w : InfinitePlace K} (hw : w.IsReal) (x : Kˣ) :
    ((WeilGroupReal.absNormAbelianization (WeilGroupReal.localWeilArtinEquiv
        (Units.map (w.embedding_of_isReal hw : K →* ℝ) x)) : ℝˣ) : ℝ) =
      (normalizedAbsValue (.inr w) (x : K))⁻¹ := by
  rw [← coe_absNormAbelianization_topologicalAbelianizationEquiv_symm_embedding_of_isReal hw,
    WeilGroupReal.localWeilArtinEquiv_apply]
  simp

/-- At a complex place `w`, the Weil norm of the arithmetic Artin symbol of `x ∈ Kˣ` under a
complex embedding defining `w` is `‖x‖_w⁻¹ = (|x|_w²)⁻¹`. -/
theorem coe_absNorm_localWeilArtinEquiv_embedding_of_isComplex
    {w : InfinitePlace K} (hw : w.IsComplex) (x : Kˣ) :
    ((WeilGroupComplex.absNorm (WeilGroupComplex.localWeilArtinEquiv
        (Units.map (w.embedding : K →* ℂ) x)) : ℝˣ) : ℝ) =
      (normalizedAbsValue (.inr w) (x : K))⁻¹ := by
  rw [← coe_absNorm_embedding_of_isComplex hw, WeilGroupComplex.localWeilArtinEquiv_apply]
  simp

/-- At the finite places, the Weil norms of the arithmetic Artin symbols of `x ∈ Kˣ` multiply to
`|N_{K/ℚ}(x)|`, by the finite part of the product formula. -/
theorem finprod_coe_weilAbsNormAbelianization_weilArtinMap_adicCompletion (x : Kˣ) :
    ∏ᶠ v : HeightOneSpectrum (𝓞 K),
        ((weilAbsNormAbelianization (v.adicCompletion K) (weilArtinMap (v.adicCompletion K)
          (Units.map (algebraMap K (v.adicCompletion K) : K →* v.adicCompletion K) x)) : ℝˣ) :
            ℝ) =
      |Algebra.norm ℚ (x : K)| := by
  rw [finprod_congr (coe_weilAbsNormAbelianization_weilArtinMap_adicCompletion · x),
    finprod_inv_distrib, finprod_normalizedAbsValue_inl x.ne_zero, Rat.cast_inv, inv_inv,
    Rat.cast_abs]

open scoped Classical in
/-- The normalized absolute values of `x ∈ Kˣ` at the real and at the complex places multiply to
`|N_{K/ℚ}(x)|`. -/
private theorem prod_mul_prod_normalizedAbsValue_inr (x : Kˣ) :
    (∏ w : {w : InfinitePlace K // w.IsReal}, normalizedAbsValue (.inr w.val) (x : K)) *
      (∏ w : {w : InfinitePlace K // w.IsComplex}, normalizedAbsValue (.inr w.val) (x : K)) =
      |Algebra.norm ℚ (x : K)| := by
  rw [← InfinitePlace.prod_eq_prod_mul_prod (fun w ↦ normalizedAbsValue (.inr w) (x : K))]
  simp only [normalizedAbsValue_inr]
  rw [InfinitePlace.prod_eq_abs_norm, Rat.cast_abs]

open scoped Classical in
/-- At the infinite places, the Weil norms of the images of `x ∈ Kˣ` under the geometric
identifications `W_ℝ^ab ≅ ℝˣ` (`WeilGroupReal.topologicalAbelianizationEquiv`) and `W_ℂ = ℂˣ`
multiply to `|N_{K/ℚ}(x)|`. -/
theorem prod_mul_prod_weilNorm_geometric_infinitePlace (x : Kˣ) :
    (∏ w : {w : InfinitePlace K // w.IsReal},
        ((WeilGroupReal.absNormAbelianization (WeilGroupReal.topologicalAbelianizationEquiv.symm
          (Units.map (w.val.embedding_of_isReal w.property : K →* ℝ) x)) : ℝˣ) : ℝ)) *
      (∏ w : {w : InfinitePlace K // w.IsComplex},
        ((WeilGroupComplex.absNorm (Units.map (w.val.embedding : K →* ℂ) x) : ℝˣ) : ℝ)) =
      |Algebra.norm ℚ (x : K)| := by
  rw [Fintype.prod_congr _ _ fun w ↦
      coe_absNormAbelianization_topologicalAbelianizationEquiv_symm_embedding_of_isReal
        w.property x,
    Fintype.prod_congr _ _ fun w ↦ coe_absNorm_embedding_of_isComplex w.property x,
    prod_mul_prod_normalizedAbsValue_inr]

open scoped Classical in
/-- At the infinite places, the Weil norms of the arithmetic Artin symbols of `x ∈ Kˣ`, through
`WeilGroupReal.localWeilArtinEquiv` and `WeilGroupComplex.localWeilArtinEquiv`, multiply to
`|N_{K/ℚ}(x)|⁻¹`. -/
theorem prod_mul_prod_weilNorm_localWeilArtin_infinitePlace (x : Kˣ) :
    (∏ w : {w : InfinitePlace K // w.IsReal},
        ((WeilGroupReal.absNormAbelianization (WeilGroupReal.localWeilArtinEquiv
          (Units.map (w.val.embedding_of_isReal w.property : K →* ℝ) x)) : ℝˣ) : ℝ)) *
      (∏ w : {w : InfinitePlace K // w.IsComplex},
        ((WeilGroupComplex.absNorm (WeilGroupComplex.localWeilArtinEquiv
          (Units.map (w.val.embedding : K →* ℂ) x)) : ℝˣ) : ℝ)) =
      (|Algebra.norm ℚ (x : K)| : ℝ)⁻¹ := by
  rw [Fintype.prod_congr _ _ fun w ↦
      coe_absNormAbelianization_localWeilArtinEquiv_embedding_of_isReal w.property x,
    Fintype.prod_congr _ _ fun w ↦
      coe_absNorm_localWeilArtinEquiv_embedding_of_isComplex w.property x,
    Finset.prod_inv_distrib, Finset.prod_inv_distrib, ← mul_inv,
    prod_mul_prod_normalizedAbsValue_inr, Rat.cast_abs]

open scoped Classical in
/-- **The Weil norms of the arithmetic local Artin symbols of a global element multiply to `1`.**
For `x ∈ Kˣ`, the product over the finite places of the Weil norms of its arithmetic Artin
symbols, times the products over the real and the complex places of those of its archimedean
arithmetic Artin symbols, is `1`. -/
theorem finprod_mul_prod_mul_prod_weilNorm_localWeilArtin_eq_one (x : Kˣ) :
    (∏ᶠ v : HeightOneSpectrum (𝓞 K),
        ((weilAbsNormAbelianization (v.adicCompletion K) (weilArtinMap (v.adicCompletion K)
          (Units.map (algebraMap K (v.adicCompletion K) : K →* v.adicCompletion K) x)) : ℝˣ) :
            ℝ)) *
      (∏ w : {w : InfinitePlace K // w.IsReal},
        ((WeilGroupReal.absNormAbelianization (WeilGroupReal.localWeilArtinEquiv
          (Units.map (w.val.embedding_of_isReal w.property : K →* ℝ) x)) : ℝˣ) : ℝ)) *
      (∏ w : {w : InfinitePlace K // w.IsComplex},
        ((WeilGroupComplex.absNorm (WeilGroupComplex.localWeilArtinEquiv
          (Units.map (w.val.embedding : K →* ℂ) x)) : ℝˣ) : ℝ)) = 1 := by
  rw [finprod_coe_weilAbsNormAbelianization_weilArtinMap_adicCompletion, mul_assoc,
    prod_mul_prod_weilNorm_localWeilArtin_infinitePlace, Rat.cast_abs,
    mul_inv_cancel₀ (by simp [Algebra.norm_eq_zero_iff])]

open scoped Classical in
/-- **The geometric archimedean identifications do not match the arithmetic Artin maps.** For
`x ∈ Kˣ`, the arithmetic Artin symbols at the finite places, paired with the identifications
`W_ℝ^ab ≅ ℝˣ` (`WeilGroupReal.topologicalAbelianizationEquiv`) and `W_ℂ = ℂˣ` at the infinite
places, have Weil norms multiplying to `N_{K/ℚ}(x)²` rather than `1`; for `x = 2 ∈ ℚˣ` this is
`4`. -/
theorem finprod_mul_prod_mul_prod_weilNorm_geometric_infinitePlace_eq_sq_norm (x : Kˣ) :
    (∏ᶠ v : HeightOneSpectrum (𝓞 K),
        ((weilAbsNormAbelianization (v.adicCompletion K) (weilArtinMap (v.adicCompletion K)
          (Units.map (algebraMap K (v.adicCompletion K) : K →* v.adicCompletion K) x)) : ℝˣ) :
            ℝ)) *
      (∏ w : {w : InfinitePlace K // w.IsReal},
        ((WeilGroupReal.absNormAbelianization (WeilGroupReal.topologicalAbelianizationEquiv.symm
          (Units.map (w.val.embedding_of_isReal w.property : K →* ℝ) x)) : ℝˣ) : ℝ)) *
      (∏ w : {w : InfinitePlace K // w.IsComplex},
        ((WeilGroupComplex.absNorm (Units.map (w.val.embedding : K →* ℂ) x) : ℝˣ) : ℝ)) =
      (Algebra.norm ℚ (x : K) : ℝ) ^ 2 := by
  rw [finprod_coe_weilAbsNormAbelianization_weilArtinMap_adicCompletion, mul_assoc,
    prod_mul_prod_weilNorm_geometric_infinitePlace, Rat.cast_abs, ← sq, sq_abs]

end TauCeti.ClassFieldTheory
