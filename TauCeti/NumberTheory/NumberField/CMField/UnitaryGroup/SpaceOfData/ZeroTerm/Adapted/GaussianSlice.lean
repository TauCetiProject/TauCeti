/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Adapted.Slice
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.SchwartzBruhat.Basic
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdaptedPoint.WeilData

/-!
# Data with Gaussian slices

Let `D` be an isotropic splitting of a framed hermitian space `V` over `V₀` along `p`, `θ ≠ 0` a
bounded form on `𝒮(V)` invariant under the rational vectors of `V`, and `θ₀` a theta functional of
`V₀`. For every Schwartz–Bruhat function `Φ₀` on `𝔸_f^p` there is a datum `f` whose slices are the
Gaussian at the infinite places times `Φ₀` at the finite places:

`f[x] = exp (-∑_{i,w} ‖x_{i,w}‖²) Φ₀(x_f) · vac₀`.

Indeed the slices of `ω(g) vac`, for `g` adapted to `t`, are `c |vac(t* x)|² vac₀` with `c ≠ 0`
(`TauCeti.IsotropicSplitting.IsAdapted.exists_ne_zero_slice_dataWeilRep_dataVacuum`), and
`|vac(t* x)|²` is the Gaussian times the indicator of `t'Ô^p` for a suitable scalar `t`. A
translate along `l` moves the slices, which gives the indicators of all cosets `z + t'Ô^p`, and
these span the Schwartz–Bruhat functions
(`IsSchwartzBruhatAbove.mem_of_indicator_scaledIntegralBox_sub_mem`).

## Main results

* `TauCeti.IsotropicSplitting.exists_slice_eq_smul_dataVacuum`: a datum whose slices are a
  Gaussian times a given Schwartz–Bruhat function, times the vacuum of the core.

## References

Adapted from `New.SiegelWeil.exists_mixedValue_eq_gaussian_mul` in
`src/Lib/SiegelWeil/OneVector/SiegelClassSum.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). There the splitting is that of the hyperbolic
plane, the core is the zero space and the form is the theta functional; here the splitting, the
core and the form are arbitrary, and the slices are those of the zero term.
-/

public section
noncomputable section

open Matrix MeasureTheory NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped NumberField.AdeleRing

namespace TauCeti

open ReproducingModel WeilData

namespace IsotropicSplitting

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n₀ p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p]
  {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
  (D : IsotropicSplitting V.gram V₀.gram p) {Φ : CMType E} (W : WeilData Φ)
  (μ : Measure (((p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E p).rationalVectors.range))
  [IsProbabilityMeasure μ] [μ.IsAddRightInvariant]
  {θ : W.spaceOfData s →L[ℂ] ℂ} {θ₀ : W.spaceOfData s₀ →L[ℂ] ℂ}
  (hθ : IsLatticeInvariant V.rationalVectors θ)
  {ν₀ : Measure (((n₀ → InfiniteAdeleRing E) × (n₀ → 𝔸ᶠ[E])) ⧸ V₀.rationalVectors.range)}
  [IsProbabilityMeasure ν₀] [ν₀.IsAddRightInvariant] {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7)
  (hθ₀ : IsThetaFunctional V₀.rationalVectors ν₀ θ₀)

/-- The Gaussian `exp (-∑_{i,w} ‖x_{i,w}‖²)` of an archimedean adelic vector. -/
private abbrev gaussian (x : p → InfiniteAdeleRing E) : ℂ :=
  (Real.exp (-∑ i, ∑ w, ‖x i w‖ ^ 2) : ℂ)

/-- The archimedean scaling `κ` with `‖κ_w y‖ = κ_w ‖y‖` at each place `w`, as a unit of the
infinite adeles: the real scale `κ_w` of the Weil data, read in `E_w` through `Φ_w`. -/
private def realScaleUnit : (InfiniteAdeleRing E)ˣ :=
  (Pi.isUnit_iff.2 fun w ↦ isUnit_iff_ne_zero.2 <|
    (map_ne_zero (Φ.completionRingEquiv w).symm).2 (W.ofReal_realScale_ne_zero w)).unit

private theorem norm_realScaleUnit_mul (w : InfinitePlace E) (y : w.Completion) :
    ‖((realScaleUnit W : (InfiniteAdeleRing E)ˣ) : InfiniteAdeleRing E) w * y‖ =
      W.realScale w * ‖y‖ := by
  rw [norm_mul, realScaleUnit, IsUnit.unit_spec, ← Φ.norm_completionEmbedding,
    ← CMType.completionRingEquiv_apply, RingEquiv.apply_symm_apply, Complex.norm_real,
    Real.norm_of_nonneg (W.realScale_pos w).le]

omit [DecidableEq p] in
/-- The squared norm of the adelic vacuum at `(κ a, α t⁻¹ b)` is the Gaussian of `a` times the
indicator of `t Ô^p` at `b`. -/
private theorem norm_adelicVacuum_sq (t : 𝔸ᶠ[E]ˣ) (a : p → InfiniteAdeleRing E)
    (b : p → 𝔸ᶠ[E]) :
    ‖W.adelicVacuum p (((realScaleUnit W : (InfiniteAdeleRing E)ˣ) : InfiniteAdeleRing E) • a,
        ((W.α * t⁻¹ : 𝔸ᶠ[E]ˣ) : 𝔸ᶠ[E]) • b)‖ ^ 2 =
      gaussian a * (scaledIntegralBox (R := 𝓞 E) (K := E) (ι := p) Set.univ t :
        Set (p → 𝔸ᶠ[E])).indicator (fun _ ↦ (1 : ℂ)) b := by
  set x := (((realScaleUnit W : (InfiniteAdeleRing E)ˣ) : InfiniteAdeleRing E) • a,
    ((W.α * t⁻¹ : 𝔸ᶠ[E]ˣ) : 𝔸ᶠ[E]) • b)
  have hx : x = W.coordEquiv (W.realCoord.symm x.1, (t⁻¹ : 𝔸ᶠ[E]ˣ) • b) := by
    refine Prod.ext (by simp) ?_
    simp only [x, coordEquiv_apply, finCoord_apply, Units.smul_def, smul_smul, Units.val_mul]
  have h_term (i : p) (w : InfinitePlace E) : (W.realScale w)⁻¹ ^ 2 *
      ‖(((realScaleUnit W : (InfiniteAdeleRing E)ˣ) : InfiniteAdeleRing E) * a i) w‖ ^ 2 =
        ‖a i w‖ ^ 2 := by
    rw [Pi.mul_apply, norm_realScaleUnit_mul, mul_pow, ← mul_assoc, ← mul_pow,
      inv_mul_cancel₀ (W.realScale_pos w).ne', one_pow, one_mul]
  have h_gauss : ‖Fock.gaussian (InfinitePlace E × p) (W.realCoord.symm x.1)‖ ^ 2 =
      Real.exp (-∑ i, ∑ w, ‖a i w‖ ^ 2) := by
    rw [Fock.gaussian_apply, show -(∑ q, (‖W.realCoord.symm x.1 q‖ : ℂ) ^ 2) / 2 =
        ((-(∑ q, ‖W.realCoord.symm x.1 q‖ ^ 2) / 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp_ofReal, ← Real.exp_natCast_mul]
    congr 1
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp only [x, norm_realCoord_symm_apply, Pi.smul_apply, smul_eq_mul, mul_pow, h_term]
    push_cast
    ring
  rw [hx, adelicVacuum_coordEquiv, norm_mul, Complex.ofReal_mul, mul_pow, ← Complex.ofReal_pow,
    h_gauss]
  congr 1
  by_cases hb : b ∈ scaledIntegralBox (R := 𝓞 E) (K := E) (ι := p) Set.univ t
  · rw [Set.indicator_of_mem hb, W.finiteVacuum_of_mem, Circle.norm_coe, Complex.ofReal_one,
      one_pow]
    simpa [mem_scaledIntegralBox, mem_integralBox_univ] using hb
  · rw [Set.indicator_of_notMem hb, W.finiteVacuum_of_notMem, norm_zero,
      Complex.ofReal_zero, zero_pow two_ne_zero]
    simpa [mem_scaledIntegralBox, mem_integralBox_univ] using hb

include hθ h₄ h₇ hθ₀ in
/-- **Data with Gaussian slices.** Let `θ ≠ 0`. For every Schwartz–Bruhat function `Φ₀` on
`𝔸_f^p` there is a datum `f` whose slices are the Gaussian at the infinite places times `Φ₀` at the
finite places, times the vacuum of the core:
`f[x] = exp (-∑_{i,w} ‖x_{i,w}‖²) Φ₀(x_f) · vac₀`. Here `E` contains primitive fourth and seventh
roots of unity, `θ` is invariant under the rational vectors of `V`, `θ₀` is a theta functional of
`V₀` for a right-invariant probability measure on the core quotient, and the slices are taken
against a right-invariant probability measure `μ` on `𝔸^p / E^p`. -/
theorem exists_slice_eq_smul_dataVacuum (h_ne : θ ≠ 0) {Φ₀ : (p → 𝔸ᶠ[E]) → ℂ}
    (hΦ₀ : IsSchwartzBruhatAbove Set.univ Φ₀) :
    ∃ f : W.spaceOfData s, ∀ x : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E]),
      D.slice W μ θ θ₀ x f =
        ((Real.exp (-∑ i, ∑ w, ‖x.1 i w‖ ^ 2) : ℂ) * Φ₀ x.2) • W.dataVacuum s₀ := by
  -- The functions `φ` of the finite part such that some datum has the slices `γ φ`.
  let S : Submodule ℂ ((p → 𝔸ᶠ[E]) → ℂ) :=
    { carrier := {φ | ∃ f : W.spaceOfData s, ∀ x,
        D.slice W μ θ θ₀ x f = (gaussian x.1 * φ x.2) • W.dataVacuum s₀}
      add_mem' := by
        rintro φ ψ ⟨f, hf⟩ ⟨g, hg⟩
        exact ⟨f + g, fun x ↦ by simp [hf, hg, mul_add, add_smul]⟩
      zero_mem' := ⟨0, fun x ↦ by simp⟩
      smul_mem' := by
        rintro c φ ⟨f, hf⟩
        exact ⟨c • f, fun x ↦ by simp [hf, smul_smul, mul_left_comm c]⟩ }
  refine hΦ₀.mem_of_indicator_scaledIntegralBox_sub_mem S fun _ _ ↦
    ⟨Set.univ, Filter.univ_mem, fun t z _ _ ↦ ?_⟩
  -- A point adapted to the scalars `(κ⁻¹)*` and `(α t⁻¹)*`.
  let T : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E] :=
    (Units.map (scalar p).toMonoidHom (star (realScaleUnit W)),
      Units.map (scalar p).toMonoidHom (star (W.α * t⁻¹)))
  obtain ⟨-, -, -, -, -, -, g, hg, -⟩ := D.exists_isAdapted_of_isPrimitiveRoot W h₄ h₇ T
  obtain ⟨c, hc, h_slice⟩ :=
    IsAdapted.exists_ne_zero_slice_dataWeilRep_dataVacuum D W μ hθ h₄ h₇ hθ₀ hg h_ne
  -- Translating along `l` by `-z` moves the slices by `-z`.
  refine ⟨c⁻¹ • W.dataHeisenbergRep s (D.lVec (0, -z)) (W.dataWeilRep s h₄ h₇ g (W.dataVacuum s)),
    fun x ↦ ?_⟩
  have h_add := (D.isMixedLaw_slice W μ hθ hθ₀).apply_add x (0, -z)
    (W.dataWeilRep s h₄ h₇ g (W.dataVacuum s))
  rw [map_smul, ← h_add, h_slice, smul_smul]
  congr 1
  have hT : ((↑T.1 : Matrix p p (InfiniteAdeleRing E))ᴴ, (↑T.2 : Matrix p p 𝔸ᶠ[E])ᴴ).adelicMulVec
      (x + (0, -z)) = (((realScaleUnit W : (InfiniteAdeleRing E)ˣ) : InfiniteAdeleRing E) • x.1,
        ((W.α * t⁻¹ : 𝔸ᶠ[E]ˣ) : 𝔸ᶠ[E]) • (x.2 - z)) := by
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
    · simp [T, mulVec_diagonal, Units.coe_star]
    · simp [T, mulVec_diagonal, Units.coe_star, star_mul']
      ring
  rw [hT, norm_adelicVacuum_sq, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]

end IsotropicSplitting

end TauCeti
