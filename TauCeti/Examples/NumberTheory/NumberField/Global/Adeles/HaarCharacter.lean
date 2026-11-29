/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.NormalizedHaar

/-!
# Checks for the idele norm as the Haar character of the adeles

Checks of `TauCeti.GlobalNumberFields.distribHaarChar_adeleRing` (the Haar character of an idele
on the additive group of the adeles is its idele norm) at the three kinds of idele the roadmap
names.

* **A finite uniformizer.** The idele concentrated at a finite place `v` with a uniformizer there
  has Haar character `q_v⁻¹`, where `q_v = N(v)` is the size of the residue field
  (`distribHaarChar_ofAdicCompletion_of_valued_eq_exp_neg_one`).
* **A complex place.** The idele concentrated at a complex place `w` with value `z` has Haar
  character `|z|²` (`distribHaarChar_ofCompletion_of_isComplex`); for `z = 2` it is `4`, not `2`
  (`distribHaarChar_ofCompletion_two_of_isComplex`).
* **The principal idele `2` over `ℚ`.** Its Haar character on `𝔸_ℚ` is `1`
  (`distribHaarChar_twoIdele`). Its real part has Haar character `2` on `ℝ = ℚ_∞`
  (`distribHaarChar_twoIdeleInfinite`), so its finite part has Haar character `1/2` on `𝔸_{ℚ,f}`
  (`distribHaarChar_twoIdeleFinite`) and pushes the normalized finite-adele Haar measure forward
  to twice itself (`map_finiteAdeleHaar_mul_twoIdeleFinite`).
-/

public section

noncomputable section

open IsDedekindDomain MeasureTheory Measure NumberField TauCeti.GlobalNumberFields
open scoped NNReal

namespace TauCeti.Examples.AdeleHaarCharacter

/-! ### Ideles concentrated at one place -/

section Place

variable {K : Type*} [Field K] [NumberField K]

/-- **The Check at a finite uniformizer.** The idele concentrated at a finite place `v` with a
uniformizer `u` there has Haar character `q_v⁻¹ = N(v)⁻¹` on the adeles. -/
theorem distribHaarChar_ofAdicCompletion_of_valued_eq_exp_neg_one (v : HeightOneSpectrum (𝓞 K))
    {u : (v.adicCompletion K)ˣ} (hu : Valued.v (u : v.adicCompletion K) = WithZero.exp (-1)) :
    (distribHaarChar (AdeleRing (𝓞 K) K) (IdeleGroup.ofAdicCompletion (𝓞 K) K v u) : ℝ) =
      (v.asIdeal.absNorm : ℝ)⁻¹ := by
  rw [distribHaarChar_adeleRing]
  exact coe_ideleNorm_ofAdicCompletion_of_valued_eq_exp_neg_one v hu

/-- **The Check at a complex place.** The idele concentrated at a complex place `w` with value `z`
has Haar character `|z|²` on the adeles. -/
theorem distribHaarChar_ofCompletion_of_isComplex {w : InfinitePlace K} (hw : w.IsComplex)
    (z : w.Completionˣ) :
    (distribHaarChar (AdeleRing (𝓞 K) K) (IdeleGroup.ofCompletion (𝓞 K) K w z) : ℝ) =
      ‖(z : w.Completion)‖ ^ 2 := by
  rw [distribHaarChar_adeleRing, coe_ideleNorm_ofCompletion,
    InfinitePlace.completionNormalizedAbsValue_of_isComplex w hw]

/-- **Multiplication by `2` at a complex place has Haar character `4`.** -/
theorem distribHaarChar_ofCompletion_two_of_isComplex {w : InfinitePlace K} (hw : w.IsComplex) :
    (distribHaarChar (AdeleRing (𝓞 K) K)
      (IdeleGroup.ofCompletion (𝓞 K) K w (Units.mk0 2 two_ne_zero)) : ℝ) = 4 := by
  have h2 : algebraMap K w.Completion 2 = 2 := map_ofNat _ 2
  rw [distribHaarChar_ofCompletion_of_isComplex hw, Units.val_mk0, ← h2,
    InfinitePlace.Completion.norm_algebraMap, show (2 : K) = ((2 : ℕ) : K) by norm_num,
    w.map_natCast]
  norm_num

omit [NumberField K] in
/-- `‖2‖ = 2` in the completion at an infinite place. -/
theorem norm_two_completion (w : InfinitePlace K) : ‖(2 : w.Completion)‖ = 2 := by
  have h2 : algebraMap K w.Completion 2 = 2 := map_ofNat _ 2
  rw [← h2, InfinitePlace.Completion.norm_algebraMap, show (2 : K) = ((2 : ℕ) : K) by norm_num,
    w.map_natCast]
  norm_num

/-- The archimedean component of the principal idele of `x ∈ Kˣ` at `w` is `x ∈ K_w`. -/
theorem coe_map_fst_unitEmbedding_apply (x : Kˣ) (w : InfinitePlace K) :
    (Units.map (RingHom.fst _ _).toMonoidHom (IdeleGroup.unitEmbedding (𝓞 K) K x) :
      InfiniteAdeleRing K) w = algebraMap K w.Completion x := by
  have h := congrArg Units.val (w.ideleInfiniteCoord_unitEmbedding (R := 𝓞 K) x)
  rw [Units.coe_map, InfinitePlace.coe_ideleInfiniteCoord] at h
  exact h

end Place

/-! ### The principal idele `2` over `ℚ` -/

/-- The principal idele `2` of `ℚ`. -/
noncomputable abbrev twoIdele : IdeleGroup (𝓞 ℚ) ℚ :=
  IdeleGroup.unitEmbedding (𝓞 ℚ) ℚ (Units.mk0 2 two_ne_zero)

/-- The real part of the principal idele `2`, a unit of `ℚ_∞`. -/
noncomputable abbrev twoIdeleInfinite : (InfiniteAdeleRing ℚ)ˣ :=
  Units.map (RingHom.fst _ _).toMonoidHom twoIdele

/-- The finite part of the principal idele `2`, a finite idele of `ℚ`. -/
noncomputable abbrev twoIdeleFinite : (FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ :=
  Units.map (RingHom.snd _ _).toMonoidHom twoIdele

/-- **The principal idele `2` has Haar character `1`** on `𝔸_ℚ`, by the product formula. -/
theorem distribHaarChar_twoIdele : distribHaarChar (AdeleRing (𝓞 ℚ) ℚ) twoIdele = 1 := by
  rw [distribHaarChar_adeleRing, ideleNorm_unitEmbedding, Units.val_one]

/-- **The real part of the principal idele `2` has Haar character `2`** on `ℚ_∞ = ℝ`. -/
theorem distribHaarChar_twoIdeleInfinite :
    distribHaarChar (InfiniteAdeleRing ℚ) twoIdeleInfinite = 2 := by
  rw [distribHaarChar_infiniteAdeleRing, Fintype.prod_subsingleton _ Rat.infinitePlace,
    Rat.isReal_infinitePlace.mult_eq_one, pow_one]
  have h := coe_map_fst_unitEmbedding_apply (K := ℚ) (Units.mk0 2 two_ne_zero) Rat.infinitePlace
  rw [Units.val_mk0, map_ofNat] at h
  ext
  rw [coe_nnNorm]
  exact (congrArg norm h).trans (norm_two_completion _)

/-- **The finite part of the principal idele `2` has Haar character `1/2`** on `𝔸_{ℚ,f}`: the
idele norm of `2` is `1`, and its real factor is `2`. -/
theorem distribHaarChar_twoIdeleFinite :
    distribHaarChar (FiniteAdeleRing (𝓞 ℚ) ℚ) twoIdeleFinite = 2⁻¹ := by
  have h := congrArg (fun u : ℝ≥0ˣ ↦ ((u : ℝ≥0) : ℝ))
    (ideleNorm_unitEmbedding (Units.mk0 (2 : ℚ) two_ne_zero))
  simp only [coe_ideleNorm, Units.val_one, NNReal.coe_one, InfinitePlace.coe_ideleInfiniteCoord,
    HeightOneSpectrum.coe_ideleFiniteCoord] at h
  rw [Fintype.prod_subsingleton _ Rat.infinitePlace,
    InfinitePlace.completionNormalizedAbsValue_of_isReal _ Rat.isReal_infinitePlace] at h
  have hinf := coe_map_fst_unitEmbedding_apply (K := ℚ) (Units.mk0 2 two_ne_zero)
    Rat.infinitePlace
  rw [Units.val_mk0, map_ofNat] at hinf
  -- The idele norm of `2` is its real factor `2` times the finite product.
  have h2 : 2 * ∏ᶠ v : HeightOneSpectrum (𝓞 ℚ),
      ‖(twoIdele : AdeleRing (𝓞 ℚ) ℚ).2 v‖ = 1 := by
    rw [← norm_two_completion Rat.infinitePlace, ← hinf]
    exact h
  have hP : ((∏ᶠ v : HeightOneSpectrum (𝓞 ℚ),
      ‖(twoIdeleFinite : FiniteAdeleRing (𝓞 ℚ) ℚ) v‖₊ : ℝ≥0) : ℝ) =
      ∏ᶠ v : HeightOneSpectrum (𝓞 ℚ), ‖(twoIdele : AdeleRing (𝓞 ℚ) ℚ).2 v‖ :=
    ((NNReal.toRealHom : ℝ≥0 →* ℝ).map_finprod_of_injective NNReal.coe_injective _).trans
      (finprod_congr fun v ↦ rfl)
  apply NNReal.eq
  rw [distribHaarChar_finiteAdeleRing, hP, NNReal.coe_inv, NNReal.coe_ofNat]
  linarith [h2]

/-- **The finite part of the principal idele `2` pushes `μ_f` forward to `2 μ_f`.** -/
theorem map_finiteAdeleHaar_mul_twoIdeleFinite :
    (finiteAdeleHaar ℚ).map ((twoIdeleFinite : FiniteAdeleRing (𝓞 ℚ) ℚ) * ·) =
      (2 : ℝ≥0) • finiteAdeleHaar ℚ := by
  simp_rw [← smul_eq_mul, ← Units.smul_def]
  rw [map_smul_eq_inv_distribHaarChar_smul, distribHaarChar_twoIdeleFinite, inv_inv]

end TauCeti.Examples.AdeleHaarCharacter
