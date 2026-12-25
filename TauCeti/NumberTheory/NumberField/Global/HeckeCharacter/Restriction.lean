/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.CutDeterminant
public import TauCeti.NumberTheory.NumberField.Global.Adeles.GeneralizedIndex
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.FiniteComponent
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.InfinityType
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.IdealCharacter
import TauCeti.NumberTheory.NumberField.Global.Ideles.FiniteIdeal
import TauCeti.NumberTheory.NumberField.Global.Ideles.WeakApproximation

/-!
# The finite restriction of a Hecke character

A continuous idele-class character is determined by its values on the finite ideles, by weak
approximation at infinity. In particular a character with a nonzero complex angular frequency
has infinite order even after restriction to the finite ideles. This detects nontriviality of
powers of the character in finite Euler products. At the finite idele concentrated at a finite
place `v`, the finite restriction of `χ` is its component `χ_v` at `v`
(`TauCeti.GlobalNumberFields.HeckeCharacter.finitePart_unitsOfAdicCompletion`).

On finite ideles the norm character is read through the generalised index `[x] = |x|⁻¹`
(`NumberField.FiniteAdeleRing.genIndex`): at the idele with finite part `x` and infinite part
`1`, `|x|^s = [x]^{−s}`
(`TauCeti.GlobalNumberFields.HeckeCharacter.finitePart_normPow_apply`), `|χ(x)| = [x]^{−σ}` for
a Hecke character `χ` of shift `σ`
(`TauCeti.GlobalNumberFields.HeckeCharacter.norm_finitePart_apply`), `χ |·|^s = χ` on `Ô^×`
(`TauCeti.GlobalNumberFields.HeckeCharacter.finitePart_mul_normPow_of_mem_integralUnits`), and
`(χ |·|^{−1/2})(x) = χ(x) [x]^{1/2}`
(`TauCeti.GlobalNumberFields.HeckeCharacter.finitePart_mul_normPow_neg_half_apply`).
At the determinant of a matrix cut at a set `S` of finite places, `|·|^s` is the `s`-th power
of the product of the local absolute values over `S`
(`TauCeti.GlobalNumberFields.HeckeCharacter.finitePart_normPow_det_cutGL`).
A character unramified at every finite place outside a set `T` is trivial at the integral finite
ideles with components `1` at the places of `T`
(`TauCeti.GlobalNumberFields.HeckeCharacter.finitePart_eq_one_of_conductorExponent_eq_zero`).

The angular nontriviality application is that of `New.IsHeckeOfType.ne_one` and
`New.IsHeckeOfType.pow` in `Lib/ClassField/HeckeL/ContinuationAtOne.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) (revision `72fead1`); here it follows
from density and the infinity-type classification for idele-class characters.
-/

public section
noncomputable section

open IsDedekindDomain NumberField
open scoped NumberField NumberField.AdeleRing

namespace TauCeti.GlobalNumberFields.HeckeCharacter

variable {K : Type*} [Field K] [NumberField K]

/-- Restrict a Hecke character to the finite ideles, adjoining infinite component `1` before
passing to the idele class. -/
def finitePart : HeckeCharacter K →* ((FiniteAdeleRing (𝓞 K) K)ˣ →ₜ* ℂˣ) where
  toFun χ := χ.comp (IdeleClassGroup.ofFiniteIdele (𝓞 K) K)
  map_one' := ContinuousMonoidHom.ext fun _ ↦ rfl
  map_mul' _ _ := ContinuousMonoidHom.ext fun _ ↦ rfl

/-- The finite restriction evaluates at the idele with trivial infinite component. -/
@[simp] theorem finitePart_apply (χ : HeckeCharacter K) (a : (FiniteAdeleRing (𝓞 K) K)ˣ) :
    χ.finitePart a = χ (QuotientGroup.mk (IdeleGroup.ofFiniteIdele (𝓞 K) K a)) := by
  simp [finitePart]

/-- At the finite idele concentrated at a finite place `v`, the finite restriction of `χ` is the
component `χ_v` of `χ` at `v`. -/
theorem finitePart_unitsOfAdicCompletion (χ : HeckeCharacter K) (v : HeightOneSpectrum (𝓞 K))
    (u : (v.adicCompletion K)ˣ) :
    χ.finitePart (FiniteAdeleRing.unitsOfAdicCompletion K v u) = χ.finiteComponent v u := by
  rw [finitePart_apply, ← v.ofAdicCompletion_eq_ofFiniteIdele, finiteComponent_apply,
    IdeleClassGroup.ofAdicCompletion_apply]

/-- The Euler coefficients of the finite restriction of a Hecke character `χ` are the values of its
finite components at the chosen uniformizers. -/
theorem heckeCoeff_finitePart (χ : HeckeCharacter K)
    (ϖ : ∀ v : HeightOneSpectrum (𝓞 K), (v.adicCompletion K)ˣ) (v : HeightOneSpectrum (𝓞 K)) :
    (χ.finitePart : (FiniteAdeleRing (𝓞 K) K)ˣ →* ℂˣ).heckeCoeff ϖ v =
      (χ.finiteComponent v (ϖ v) : ℂ) := by
  rw [MonoidHom.heckeCoeff_def]
  exact congrArg Units.val (finitePart_unitsOfAdicCompletion χ v (ϖ v))

/-- A Hecke character is determined by its finite restriction. -/
theorem finitePart_injective : Function.Injective (finitePart (K := K)) := by
  intro χ ψ h
  apply ContinuousMonoidHom.ext
  have he := (IdeleClassGroup.denseRange_ofFiniteIdele K).equalizer χ.continuous ψ.continuous
    (funext fun a ↦ DFunLike.congr_fun h a)
  exact congrFun he

/-- Two Hecke characters agree on the finite ideles exactly when they are equal. -/
@[simp] theorem finitePart_inj {χ ψ : HeckeCharacter K} : χ.finitePart = ψ.finitePart ↔ χ = ψ :=
  finitePart_injective.eq_iff

/-- A Hecke character is trivial if and only if its finite restriction is trivial. -/
@[simp] theorem finitePart_eq_one_iff {χ : HeckeCharacter K} : χ.finitePart = 1 ↔ χ = 1 := by
  simpa only [map_one] using (finitePart_inj (χ := χ) (ψ := 1))

/-- A Hecke character with a nonzero complex angular frequency has infinite order even after
restriction to the finite ideles. -/
theorem not_isOfFinOrder_finitePart_of_complexAngularFrequency_ne_zero (χ : HeckeCharacter K)
    {w : {v : InfinitePlace K // v.IsComplex}} (hw : χ.infinityType.complexAngularFrequency w ≠ 0) :
    ¬ IsOfFinOrder χ.finitePart := by
  intro h
  have hχ : χ.IsFiniteOrder := (finitePart_injective.isOfFinOrder_iff).mp h
  exact hw (by
    rw [infinityType_eq_toContinuous_realParity hχ,
      FiniteOrderInfinityType.toContinuous_complexAngularFrequency])

/-- Every positive power of the finite restriction is nontrivial if the Hecke character has a
nonzero complex angular frequency. -/
theorem finitePart_pow_ne_one_of_complexAngularFrequency_ne_zero (χ : HeckeCharacter K)
    {w : {v : InfinitePlace K // v.IsComplex}} (hw : χ.infinityType.complexAngularFrequency w ≠ 0)
    {n : ℕ} (hn : n ≠ 0) : χ.finitePart ^ n ≠ 1 := fun h ↦
  χ.not_isOfFinOrder_finitePart_of_complexAngularFrequency_ne_zero hw
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, Nat.pos_of_ne_zero hn, h⟩)

/-- **An unramified character on integral units.** A Hecke character unramified at every finite
place outside a set `T` is trivial at the ideles with infinite part `1` and finite part an
everywhere-integral finite idele whose components at the places of `T` are `1`. -/
theorem finitePart_eq_one_of_conductorExponent_eq_zero (χ : HeckeCharacter K)
    {T : Set (HeightOneSpectrum (𝓞 K))} (hχ : ∀ v ∉ T, χ.conductorExponent v = 0)
    {x : (FiniteAdeleRing (𝓞 K) K)ˣ} (hx : x ∈ FiniteAdeleRing.integralUnits (𝓞 K) K)
    (hT : ∀ v ∈ T, FiniteAdeleRing.unitsProj K v x = 1) : χ.finitePart x = 1 := by
  have h := χ.finitePart_eq_one_of_forall_mem_unitFiltration
    (IdeleGroup.ofFiniteIdele (𝓞 K) K x) fun v ↦ ?_
  · rwa [IdeleGroup.toFiniteIdele_ofFiniteIdele, ← finitePart_apply] at h
  rw [HeightOneSpectrum.ideleFiniteCoord_ofFiniteIdele]
  by_cases hv : v ∈ T
  · rw [hT v hv]
    exact one_mem _
  · rw [hχ v hv, HeightOneSpectrum.mem_unitFiltration_zero_adicCompletion_iff,
      FiniteAdeleRing.coe_unitsProj_apply]
    exact FiniteAdeleRing.mem_integralUnits_iff.1 hx v

/-! ### The norm twists `χ |·|^s` on finite ideles -/

section NormPow

open NumberField.FiniteAdeleRing

/-- **`|·|^s` on finite ideles.** At the idele with finite part `x` and infinite part `1`,
`|x|^s = [x]^{−s}`, where `[x] = |x|⁻¹` is the generalised index of `x`. -/
theorem finitePart_normPow_apply (s : ℂ) (x : 𝔸ᶠ[K]ˣ) :
    ((normPow K s).finitePart x : ℂ) = ((genIndex K (x : 𝔸ᶠ[K]) : ℝ) : ℂ) ^ (-s) := by
  have h_arg : ((genIndex K (x : 𝔸ᶠ[K]) : ℝ) : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg (by exact_mod_cast genIndex_nonneg _)]
    exact Real.pi_pos.ne
  rw [finitePart_apply, normPow_apply, coe_ideleClassNorm_ofFiniteIdele, Complex.ofReal_inv,
    Complex.inv_cpow _ _ h_arg, Complex.cpow_neg]

/-- **`|·|^s` at the determinant of a cut matrix.** For an invertible matrix `g` over the finite
adeles and a set `S` of finite places, `|det g_S|^s = (∏_{v ∈ S} |det g_v|)^s`, where `g_S` has
the components of `g` at the places of `S` and `1` elsewhere; the product has finitely many factors
different from `1`. -/
theorem finitePart_normPow_det_cutGL {n : Type*} [Fintype n] [DecidableEq n]
    {S : Set (HeightOneSpectrum (𝓞 K))} (s : ℂ) (g : GL n 𝔸ᶠ[K]) :
    ((normPow K s).finitePart (Matrix.GeneralLinearGroup.det
      ((FiniteAdeleRing.isIdempotentElem_indicatorOne S).cutGL g)) : ℂ) =
      ((∏ᶠ w : S, ‖(Matrix.GeneralLinearGroup.det g : 𝔸ᶠ[K]) w‖ : ℝ) : ℂ) ^ s := by
  rw [finitePart_apply, normPow_apply, ideleClassNorm_mk, coe_ideleNorm_ofFiniteIdele,
    norm_det_cutGL_indicatorOne]

/-- **The modulus of a Hecke character on finite ideles.** At the idele with finite part `x` and
infinite part `1`, `|χ(x)| = [x]^{−σ}`, where `σ` is the shift of `χ` and `[x] = |x|⁻¹` is the
generalised index of `x`. -/
theorem norm_finitePart_apply (χ : HeckeCharacter K) (x : 𝔸ᶠ[K]ˣ) :
    ‖(χ.finitePart x : ℂ)‖ = (genIndex K (x : 𝔸ᶠ[K]) : ℝ) ^ (-χ.shift) := by
  have h_nonneg : (0 : ℝ) ≤ genIndex K (x : 𝔸ᶠ[K]) := by exact_mod_cast genIndex_nonneg _
  rw [finitePart_apply, norm_apply_eq_rpow_shift, coe_ideleClassNorm_ofFiniteIdele,
    Real.inv_rpow h_nonneg, Real.rpow_neg h_nonneg]

/-- **A norm twist on integral units.** For every Hecke character `χ` and every `s`, `χ |·|^s`
agrees with `χ` at the ideles with finite part a unit of `Ô` and infinite part `1`. -/
theorem finitePart_mul_normPow_of_mem_integralUnits (χ : HeckeCharacter K) (s : ℂ)
    {u : 𝔸ᶠ[K]ˣ} (hu : u ∈ FiniteAdeleRing.integralUnits (𝓞 K) K) :
    (χ * normPow K s).finitePart u = χ.finitePart u := by
  ext
  simp [finitePart_apply, ideleClassNorm_mk, ideleNorm_ofFiniteIdele_eq_one_of_mem_integralUnits hu]

/-- **`υ |·|^{−1/2}` on finite ideles.** At the idele with finite part `x` and infinite part `1`,
`(υ |·|^{−1/2})(x) = υ(x) [x]^{1/2}`, where `[x] = |x|⁻¹` is the generalised index of `x`. -/
theorem finitePart_mul_normPow_neg_half_apply (υ : HeckeCharacter K) (x : 𝔸ᶠ[K]ˣ) :
    ((υ * normPow K (-(2⁻¹ : ℂ))).finitePart x : ℂ) =
      υ.finitePart x * ((genIndex K (x : 𝔸ᶠ[K]) : ℝ) ^ (2⁻¹ : ℝ) : ℝ) := by
  rw [map_mul, mul_apply, Units.val_mul, finitePart_normPow_apply, neg_neg,
    Complex.ofReal_cpow (by exact_mod_cast genIndex_nonneg _)]
  norm_num

end NormPow

end TauCeti.GlobalNumberFields.HeckeCharacter
