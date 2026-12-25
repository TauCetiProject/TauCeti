/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Similitude.Hecke.Tau
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Basic
import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.QuadraticNorm
import TauCeti.NumberTheory.NumberField.Global.Ideles.FiniteIdeal
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Compatibility
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.PrincipalFinite

/-!
# The multiplier of the Hecke elements at a split place

Let `E` be a CM field, `𝔸_f` its finite adeles and `K₀ ⊆ E` an imaginary quadratic field. A
similitude `g ∈ GU ⊆ GL_n(𝔸_f)` satisfies `c g* g = ε` for a rational `c > 0` and a unit `ε` of
`Ô_ℚ`. This file determines `c` for the elements that define the Hecke correspondences.

* For the scalar matrix `conj(y)·1` of a finite idele `y` of `K₀`, `c` is the idele norm of `y`:
  the idele norm of `N_{K₀/ℚ}(y) = y conj(y)` is that of `y`.
* For the Hecke element `c_w^{-j} j_w(γᵀ)` at a place `w` with `conj w ≠ w`, `c` is `q ^ j`, where
  `q` is the norm of `w`: the factor `j_w(γᵀ)` is unitary, and `c_w` is the scalar matrix
  `conj(y)·1` of `y = N_{E/K₀}(x_w)`, where `x_w` is the finite idele with component `π` at `w` and
  `1` elsewhere; the idele norm of `y` is `q⁻¹`.

## Main results

* `TauCeti.exists_smul_star_conjScalar_mul_self_eq`: the multiplier of `conj(y)·1`.
* `TauCeti.exists_smul_star_heckeElement_mul_self_eq`: the multiplier of the Hecke element at `w`.

## Attribution

Adapted from `New.Variety.isScalarFrame_invHeckeIsogeny` in
`src/Lib/Shimura/CongruenceRelation/HeckeNeighbours.lean`, of the Riemann Hypothesis project of the
Lean community (https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, at commit
`bc0e48a9c6`), which descends from grh-lean (https://github.com/lsernau/grh-lean).
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IsDedekindDomain.FiniteAdeleRing Matrix
  NumberField NumberField.IsCMField TauCeti.finiteAdelicUnitaryGroup TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing NNReal

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {K₀ : Type*} [Field K₀] [NumberField K₀] [Algebra K₀ E]

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {w : HeightOneSpectrum (𝓞 E)}

/-- For an imaginary quadratic field `K₀ ⊆ E` and a finite idele `y` of `K₀` whose idele norm is a
rational number `c`, the scalar matrix `Y = conj(y)·1` satisfies `c Y* Y = ε` for a unit `ε` of
`Ô_ℚ`. -/
theorem exists_smul_star_conjScalar_mul_self_eq [IsCMField K₀] [Algebra.IsQuadraticExtension ℚ K₀]
    {y : (𝔸ᶠ[K₀])ˣ} {c : ℚ}
    (hc : (c : ℝ) = ((ideleNorm (IdeleGroup.ofFiniteIdele (𝓞 K₀) K₀ y) : ℝ≥0) : ℝ)) :
    ∃ ε : (integralAdeles ℤ ℚ)ˣ, algebraMap E 𝔸ᶠ[E] c •
      (star (conjScalar E K₀ ι y : Matrix ι ι 𝔸ᶠ[E]) * conjScalar E K₀ ι y) =
        (zhatUnitsMap E ε : 𝔸ᶠ[E]) • 1 := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i⟩⟩
  · exact ⟨1, Subsingleton.elim _ _⟩
  obtain ⟨c', hc', ε, h⟩ := mem_unitarySimilitudes_iff.1
    (conjScalar_mem_unitarySimilitudes (E := E) (n := ι) y)
  -- the positive rational multiplier of `Y` is the idele norm of `N_{K₀/ℚ}(y)`
  have h₁ : algebraMap E 𝔸ᶠ[E] c' * finiteAdeleExtension (𝓞 ℚ) ℚ (𝓞 E) E
      (Units.map (finiteAdeleNorm ℚ K₀) y) = zhatUnitsMap E ε := by
    have hi := congrFun₂ h i i
    rw [coe_conjScalar, scalar_apply, star_eq_conjTranspose, diagonal_conjTranspose,
      diagonal_mul_diagonal] at hi
    rw [Units.coe_map, ← finiteAdeleExtension_mul_star]
    simpa [mul_comm] using hi
  have h₂ := cast_eq_coe_ideleNorm_ofFiniteIdele hc' h₁
  rw [← Units.ideleNormMap_ofFiniteIdele, ideleNorm_ideleNormMap, ← hc] at h₂
  exact ⟨ε, by rwa [← Rat.cast_injective h₂]⟩

omit [IsCMField E] in
/-- The idele norm of `N_{E/K₀}(x_w)`, for the finite idele `x_w` of `E` with component `π` at `w`
and `1` elsewhere, is that of `x_w`. -/
private theorem ideleNorm_normUnitsOfAdicCompletion (w : HeightOneSpectrum (𝓞 E))
    (π : (w.adicCompletion E)ˣ) :
    ideleNorm (IdeleGroup.ofFiniteIdele (𝓞 K₀) K₀ (normUnitsOfAdicCompletion K₀ w π)) =
      ideleNorm (IdeleGroup.ofAdicCompletion (𝓞 E) E w π) := by
  have h : normUnitsOfAdicCompletion K₀ w π =
      Units.map (finiteAdeleNorm K₀ E) (unitsOfAdicCompletion E w π) := Units.ext (by
    rw [coe_normUnitsOfAdicCompletion, Units.coe_map, coe_unitsOfAdicCompletion_apply])
  rw [h, ← Units.ideleNormMap_ofFiniteIdele, ideleNorm_ideleNormMap,
    HeightOneSpectrum.ofAdicCompletion_eq_ofFiniteIdele]

/-- **The multiplier of the Hecke element at `w`.** Let `K₀ ⊆ E` be an imaginary quadratic field and
let `π ∈ E_w` have valuation `exp (-1)`. The Hecke element `g = c_w^{-j} j_w(γᵀ)` satisfies
`q ^ j g* g = ε` for a unit `ε` of `Ô_ℚ`, where `q` is the norm of `w`. -/
theorem exists_smul_star_heckeElement_mul_self_eq [IsCMField K₀] [Algebra.IsQuadraticExtension ℚ K₀]
    (hw : w.conjPlace ≠ w) {π : (w.adicCompletion E)ˣ}
    (hπ : Valued.v (π : w.adicCompletion E) = WithZero.exp (-1)) (j : ℕ)
    (γ : GL ι (w.adicCompletion E)) :
    ∃ ε : (integralAdeles ℤ ℚ)ˣ, algebraMap E 𝔸ᶠ[E] ((w.asIdeal.absNorm ^ j : ℕ) : ℚ) •
      (star (heckeElement K₀ hw π j γ : Matrix ι ι 𝔸ᶠ[E]) * heckeElement K₀ hw π j γ) =
        (zhatUnitsMap E ε : 𝔸ᶠ[E]) • 1 := by
  -- `c_w^{-j}` is the scalar matrix of an idele of norm `q ^ j`
  set y : (𝔸ᶠ[K₀])ˣ := (normUnitsOfAdicCompletion K₀ w π ^ j)⁻¹
  have hy : (((w.asIdeal.absNorm ^ j : ℕ) : ℚ) : ℝ) =
      ((ideleNorm (IdeleGroup.ofFiniteIdele (𝓞 K₀) K₀ y) : ℝ≥0) : ℝ) := by
    rw [map_inv, map_inv, map_pow, map_pow, ideleNorm_normUnitsOfAdicCompletion,
      Units.val_inv_eq_inv_val, NNReal.coe_inv, Units.val_pow_eq_pow_val, NNReal.coe_pow,
      coe_ideleNorm_ofAdicCompletion_of_valued_eq_exp_neg_one w hπ, inv_pow, inv_inv]
    simp
  obtain ⟨ε, hε⟩ := exists_smul_star_conjScalar_mul_self_eq (E := E) (ι := ι) hy
  refine ⟨ε, ?_⟩
  set u : GL ι 𝔸ᶠ[E] :=
    (dualOfSplitPlace E ι w hw (GeneralLinearGroup.transposeMulEquiv ι γ).unop).val
  have hg : heckeElement K₀ hw π j γ = conjScalar E K₀ ι y * u := by
    rw [heckeElement_def, centralScalar_def, map_inv, map_pow]
  -- the other factor is unitary
  have hu : star (u : Matrix ι ι 𝔸ᶠ[E]) * u = 1 :=
    mem_unitaryGroup_iff'.1 (mem_unitarySubgroup_GL_iff_mem_unitaryGroup.1 (SetLike.coe_mem _))
  rw [hg, Units.val_mul, star_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (u : Matrix ι ι 𝔸ᶠ[E]),
    ← Matrix.mul_smul, ← Matrix.smul_mul, hε, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, hu]

end TauCeti
