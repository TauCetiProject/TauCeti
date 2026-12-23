/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.FiniteIndex
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Semisimple
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.ConjGL
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Cusp.Width
public import TauCeti.NumberTheory.ModularForms.Cusps.LevelRaise
public import TauCeti.NumberTheory.ModularForms.WeakForm.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Asymptotics
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Scaling and inducing vector-valued modular forms

This module constructs the representation carried by `τ ↦ F (M τ)` on `Γ₀(M)` and its
concrete coinduced finite-coset model. `Forms` assembles the actual induced functions: their
`g`-coordinate is the weight-`k` slash translate of the scaled form by `g`. For a finite-index
subgroup the coinduced model is canonically isomorphic to Mathlib's induced representation.

The slash convention here is a **right** action.  In particular, the representation is not
inserted into the definition of slash: subgroup covariance says `f ∣ h = ρ(h) f`, and this is
exactly the relation `x(hg) = ρ(h) x(g)` in `Representation.coindV`.
-/

public noncomputable section

open Asymptotics Complex Filter Matrix Matrix.SpecialLinearGroup Polynomial UpperHalfPlane
open scoped Manifold MatrixGroups

namespace TauCeti.ScaledRepresentationInduction

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The weight-`k` right slash translate of a vector-valued function.  The representation is
deliberately absent: its action appears in the covariance equation. -/
@[expose] def vslash (k : ℤ) (f : ℍ → V) (γ : SL(2, ℤ)) : ℍ → V :=
  fun τ ↦ (UpperHalfPlane.denom γ τ ^ (-k)) • f (γ • τ)

local notation:100 f " ∣ᵥ[" k "] " γ:100 => vslash k f γ

/-- The same unnormalised vector slash for a real invertible matrix.  This auxiliary action is
needed only for the upper-triangular factor in the rational-cusp decomposition
`diag(M,1) g = δ β`; the full-group representation continues to use integral determinant-one
matrices through `vslash`. -/
@[expose] def vslashGL (k : ℤ) (f : ℍ → V) (g : GL (Fin 2) ℝ) : ℍ → V :=
  fun τ ↦ (UpperHalfPlane.denom g τ ^ (-k)) • f (g • τ)

/-- The auxiliary real-matrix slash is a right action when the second matrix has positive
determinant.  Positivity removes the conjugation branch in the extended `GL₂(ℝ)` action; every
matrix in the scaled-cusp factorization has positive determinant. -/
theorem vslashGL_mul_of_det_pos (k : ℤ) (f : ℍ → V) (A B : GL (Fin 2) ℝ)
    (hB : 0 < B.det.val) :
    vslashGL k f (A * B) = vslashGL k (vslashGL k f A) B := by
  ext τ
  have hden : UpperHalfPlane.denom (A * B) τ =
      UpperHalfPlane.denom A (↑(B • τ) : ℂ) * UpperHalfPlane.denom B τ := by
    rw [UpperHalfPlane.denom_cocycle_σ]
    have hB' : 0 < (B : Matrix (Fin 2) (Fin 2) ℝ).det := by simpa using hB
    simp [UpperHalfPlane.σ, hB']
  rw [vslashGL, vslashGL, vslashGL, hden, mul_zpow]
  simp only [mul_smul, mul_smul]
  exact smul_comm _ _ _

/-- A coefficient linear map commutes with the auxiliary real-matrix slash. -/
@[simp]
theorem linearMap_vslashGL {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (k : ℤ) (L : V →ₗ[ℂ] W) (f : ℍ → V) (g : GL (Fin 2) ℝ) :
    vslashGL k (fun τ ↦ L (f τ)) g = fun τ ↦ L (vslashGL k f g τ) := by
  ext τ
  simp [vslashGL]

@[simp]
theorem vslash_apply (k : ℤ) (f : ℍ → V) (γ : SL(2, ℤ)) (τ : ℍ) :
    (f ∣ᵥ[k] γ) τ = (UpperHalfPlane.denom γ τ ^ (-k)) • f (γ • τ) := rfl

@[simp]
theorem zero_vslash (k : ℤ) (γ : SL(2, ℤ)) :
    ((0 : ℍ → V) ∣ᵥ[k] γ) = 0 := by
  ext τ
  simp [vslash]

@[simp]
theorem add_vslash (k : ℤ) (f₁ f₂ : ℍ → V) (γ : SL(2, ℤ)) :
    ((f₁ + f₂) ∣ᵥ[k] γ) = f₁ ∣ᵥ[k] γ + f₂ ∣ᵥ[k] γ := by
  ext τ
  simp [vslash, smul_add]

@[simp]
theorem smul_vslash (k : ℤ) (c : ℂ) (f : ℍ → V) (γ : SL(2, ℤ)) :
    ((c • f) ∣ᵥ[k] γ) = c • (f ∣ᵥ[k] γ) := by
  ext τ
  simp only [vslash_apply, Pi.smul_apply]
  exact smul_comm _ _ _

@[simp]
theorem linearMap_vslash {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (k : ℤ) (L : V →ₗ[ℂ] W) (f : ℍ → V) (γ : SL(2, ℤ)) :
    (fun τ ↦ L (f τ)) ∣ᵥ[k] γ = fun τ ↦ L ((f ∣ᵥ[k] γ) τ) := by
  ext τ
  simp [vslash]

@[simp]
theorem vslash_one (k : ℤ) (f : ℍ → V) : f ∣ᵥ[k] (1 : SL(2, ℤ)) = f := by
  ext τ
  simp [vslash, UpperHalfPlane.denom]

/-- Associativity of the vector-valued slash, with the order appropriate for a right action. -/
theorem vslash_mul (k : ℤ) (f : ℍ → V) (γ δ : SL(2, ℤ)) :
    f ∣ᵥ[k] (γ * δ) = (f ∣ᵥ[k] γ) ∣ᵥ[k] δ := by
  ext τ
  simp only [vslash_apply]
  have hden : UpperHalfPlane.denom (γ * δ) τ =
      UpperHalfPlane.denom γ (↑(δ • τ) : ℂ) * UpperHalfPlane.denom δ τ := by
    simpa [UpperHalfPlane.σ] using UpperHalfPlane.denom_cocycle_σ
      (γ : GL (Fin 2) ℝ) (δ : GL (Fin 2) ℝ) τ
  rw [← map_mul, ← map_mul] at hden
  rw [hden, mul_zpow]
  simp only [mul_smul, mul_smul]
  exact smul_comm _ _ _

/-- Vector-valued slash translation preserves holomorphy. -/
theorem mdifferentiable_vslash (k : ℤ) (f : ℍ → V) (γ : SL(2, ℤ))
    (hf : MDiff f) : MDiff (f ∣ᵥ[k] γ) := by
  have hγ : 0 < (((γ : SL(2, ℤ)) : GL (Fin 2) ℝ).det : ℝ) := by simp
  let L : ℂ →L[ℂ] V →L[ℂ] V := ContinuousLinearMap.lsmul ℂ ℂ
  have hs : MDiff fun τ : ℍ ↦ L (UpperHalfPlane.denom γ τ ^ (-k)) :=
    Differentiable.comp_mdifferentiable L.differentiable
      (UpperHalfPlane.mdifferentiable_denom_zpow (γ : GL (Fin 2) ℝ) (-k))
  unfold vslash
  simpa only [L, ContinuousLinearMap.lsmul_apply, Function.comp_apply,
    Matrix.SpecialLinearGroup.toGL_smul,
    Matrix.SpecialLinearGroup.map_intCastRingHom_smul] using
    MDifferentiable.clm_apply hs (hf.comp (UpperHalfPlane.mdifferentiable_smul hγ))

/-- Approach to a rational cusp within a fixed closed vertical strip. -/
@[expose] def atImInftyOnStrip (a b : ℝ) : Filter ℍ :=
  atImInfty ⊓ Filter.principal {τ : ℍ | τ.re ∈ Set.Icc a b}

/-- A strip eventual statement has a height threshold on that strip. -/
theorem eventually_atImInftyOnStrip {a b : ℝ} {P : ℍ → Prop}
    (h : ∀ᶠ τ in atImInftyOnStrip a b, P τ) :
    ∃ Y : ℝ, ∀ τ : ℍ, Y ≤ τ.im → τ.re ∈ Set.Icc a b → P τ := by
  rw [atImInftyOnStrip, eventually_inf_principal] at h
  exact (UpperHalfPlane.atImInfty_mem _).mp h

/-- Exponential growth on every bounded vertical strip; no uniform bound in the real part is
required. The exponent and bound may depend on the strip. -/
@[expose] def HasStripExponentialGrowth (f : ℍ → V) : Prop :=
  ∀ a b : ℝ, ∃ C : ℝ, f =O[atImInftyOnStrip a b] fun τ ↦ Real.exp (C * τ.im)

/-- The affine real-part action of an upper-triangular matrix sends a bounded strip into
an explicitly bounded strip. -/
private theorem mapsTo_strip_of_upperTriangular (g : GL (Fin 2) ℝ) (hg : g 1 0 = 0)
    (a b : ℝ) :
    let B := |g 0 0 / g 1 1| * max |a| |b| + |g 0 1 / g 1 1|
    Set.MapsTo (g • ·) {τ : ℍ | τ.re ∈ Set.Icc a b}
      {τ : ℍ | τ.re ∈ Set.Icc (-B) B} := by
  let B := |g 0 0 / g 1 1| * max |a| |b| + |g 0 1 / g 1 1|
  have hre (τ : ℍ) : (g • τ).re = (g 0 0 / g 1 1) * τ.re + g 0 1 / g 1 1 := by
    have hd : g 1 1 ≠ 0 := by
      intro h
      have hden := UpperHalfPlane.denom_ne_zero g τ
      apply hden
      simp [UpperHalfPlane.denom, hg, h]
    rw [UpperHalfPlane.re_smul]
    simp only [UpperHalfPlane.num, UpperHalfPlane.denom, hg, Complex.ofReal_zero,
      zero_mul, zero_add, Complex.div_re, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.normSq_ofReal]
    field_simp
    change (g 0 0 * τ.re + g 0 1) * g 1 1 + 0 =
      g 1 1 * (g 0 0 * τ.re + g 0 1)
    ring
  have hmap (τ : ℍ) (hτ : τ.re ∈ Set.Icc a b) :
      (g • τ).re ∈ Set.Icc (-B) B := by
    have hx : |τ.re| ≤ max |a| |b| := by
      apply abs_le.mpr
      constructor
      · have := neg_abs_le a; linarith [le_max_left |a| |b|, hτ.1]
      · have := le_abs_self b; linarith [le_max_right |a| |b|, hτ.2]
    have hbound : |(g • τ).re| ≤ B := by
      rw [hre]
      calc
        _ ≤ |(g 0 0 / g 1 1) * τ.re| + |g 0 1 / g 1 1| := abs_add_le _ _
        _ ≤ B := by
          rw [abs_mul]
          change |g 0 0 / g 1 1| * |τ.re| + |g 0 1 / g 1 1| ≤
            |g 0 0 / g 1 1| * max |a| |b| + |g 0 1 / g 1 1|
          exact add_le_add (mul_le_mul_of_nonneg_left hx (abs_nonneg _)) le_rfl
    exact abs_le.mp hbound
  exact hmap

/-- An upper-triangular real slash transports strip growth with height scale `|a / d|`.
The affine real-part action maps every bounded strip into a bounded strip. -/
theorem vslashGL_hasStripExponentialGrowth_of_upperTriangular (k : ℤ) (f : ℍ → V)
    (g : GL (Fin 2) ℝ) (hg : g 1 0 = 0) (hC : HasStripExponentialGrowth f) :
    HasStripExponentialGrowth (vslashGL k f g) := by
  intro a b
  let B := |g 0 0 / g 1 1| * max |a| |b| + |g 0 1 / g 1 1|
  have hmap := mapsTo_strip_of_upperTriangular g hg a b
  obtain ⟨C, hc⟩ := hC (-B) B
  have ht : Tendsto (g • ·) (atImInftyOnStrip a b) (atImInftyOnStrip (-B) B) := by
    unfold atImInftyOnStrip
    apply tendsto_inf.mpr
    constructor
    · exact (UpperHalfPlane.tendsto_smul_atImInfty hg).mono_left inf_le_left
    · apply tendsto_principal.mpr
      rw [eventually_inf_principal]
      exact Filter.Eventually.of_forall hmap
  have hcomp := hc.comp_tendsto ht
  have him (τ : ℍ) : (g • τ).im = |g 0 0 / g 1 1| * τ.im := by
    simp [UpperHalfPlane.im_smul, UpperHalfPlane.num, UpperHalfPlane.denom, hg, abs_div,
      abs_mul, abs_of_pos (UpperHalfPlane.im_pos τ), mul_div_right_comm]
  have hcomp' : (fun τ ↦ f (g • τ)) =O[atImInftyOnStrip a b]
      fun τ ↦ Real.exp ((C * |g 0 0 / g 1 1|) * τ.im) := by
    simpa only [Function.comp_def, him, mul_assoc] using hcomp
  refine ⟨C * |g 0 0 / g 1 1|, ?_⟩
  rw [show vslashGL k f g = (g 1 1 : ℂ) ^ (-k) • (fun τ ↦ f (g • τ)) by
    funext τ
    simp [vslashGL, UpperHalfPlane.denom, hg]]
  exact hcomp'.const_smul_left _

/-- Covariance of a vector-valued function under a subgroup representation. -/
@[expose] def Covariant (k : ℤ) (Γ : Subgroup SL(2, ℤ))
    (ρ : Representation ℂ Γ V) (f : ℍ → V) : Prop :=
  ∀ γ : Γ, f ∣ᵥ[k] (γ : SL(2, ℤ)) = fun τ ↦ ρ γ (f τ)

/-- Exponential growth at every rational cusp, expressed using the same right slash convention as
the coefficient covariance.  This is the vector-valued analogue of the growth field in
`IsWeakForm` at each rational cusp, but retains a separate bound on every bounded vertical strip.
Its index is an integral matrix and hence a genuine rational cusp. Translation multipliers need
not have modulus one. -/
@[expose] def HasCuspExponentialGrowth (k : ℤ) (f : ℍ → V) : Prop :=
  ∀ g : SL(2, ℤ), HasStripExponentialGrowth (f ∣ᵥ[k] g)

/-- Rational-cusp exponential growth is closed under addition. -/
theorem HasCuspExponentialGrowth.add (k : ℤ) {f g : ℍ → V}
    (hf : HasCuspExponentialGrowth k f) (hg : HasCuspExponentialGrowth k g) :
    HasCuspExponentialGrowth k (f + g) := by
  intro γ a b
  obtain ⟨C, hC⟩ := hf γ a b
  obtain ⟨C', hC'⟩ := hg γ a b
  refine ⟨max C C', ?_⟩
  rw [add_vslash]
  exact (TauCeti.UpperHalfPlane.isBigO_exp_mul_im_of_le (le_max_left C C') hC).add
    (TauCeti.UpperHalfPlane.isBigO_exp_mul_im_of_le (le_max_right C C') hC')

/-- Rational-cusp exponential growth is closed under complex scalar multiplication. -/
theorem HasCuspExponentialGrowth.smul (k : ℤ) {f : ℍ → V}
    (hf : HasCuspExponentialGrowth k f) (c : ℂ) :
    HasCuspExponentialGrowth k (c • f) := by
  intro γ a b
  obtain ⟨C, hC⟩ := hf γ a b
  refine ⟨C, ?_⟩
  rw [smul_vslash]
  exact hC.const_smul_left c

/-- Covariant functions of fixed weight and coefficient representation are closed under addition. -/
theorem covariant_add (k : ℤ) (Γ : Subgroup SL(2, ℤ))
    (ρ : Representation ℂ Γ V) (f g : ℍ → V)
    (hf : Covariant k Γ ρ f) (hg : Covariant k Γ ρ g) :
    Covariant k Γ ρ (f + g) := by
  intro γ
  rw [add_vslash, hf γ, hg γ]
  funext τ
  exact ((ρ γ).map_add _ _).symm

/-- Covariant functions of fixed weight and coefficient representation are closed under complex
scalar multiplication. -/
theorem covariant_smul (k : ℤ) (Γ : Subgroup SL(2, ℤ))
    (ρ : Representation ℂ Γ V) (c : ℂ) (f : ℍ → V)
    (hf : Covariant k Γ ρ f) : Covariant k Γ ρ (c • f) := by
  intro γ
  rw [smul_vslash, hf γ]
  funext τ
  exact ((ρ γ).map_smul c (f τ)).symm

/-- The representation of `Γ₀(M)` obtained by conjugation by `diag(M,1)` and applying `ρ`. -/
@[expose] def scaledRepresentation (M : ℕ)
    (ρ : Representation ℂ SL(2, ℤ) V) :
    Representation ℂ (CongruenceSubgroup.Gamma0 M) V :=
  ρ.comp (conjScaleGamma0 (dvd_refl M))

/-- A conjugate of a semisimple translation power is semisimple. -/
theorem representation_conj_T_pow_isSemisimple [FiniteDimensional ℂ V]
    (ρ : Representation ℂ SL(2, ℤ) V)
    (hT : Module.End.IsSemisimple (ρ ModularGroup.T)) (δ : SL(2, ℤ)) (n : ℕ) :
    Module.End.IsSemisimple (ρ (δ * ModularGroup.T ^ n * δ⁻¹)) := by
  let e := LinearMap.GeneralLinearGroup.toLinearEquiv (ρ.asGroupHom δ)
  have hpow : Module.End.IsSemisimple ((ρ ModularGroup.T) ^ n) := hT.pow n
  have hintertwine :
      e.toLinearMap ∘ₗ (ρ ModularGroup.T) ^ n =
        ρ (δ * ModularGroup.T ^ n * δ⁻¹) ∘ₗ e.toLinearMap := by
    ext v
    simp [e, LinearMap.GeneralLinearGroup.toLinearEquiv, Representation.asGroupHom_apply,
      ← map_pow, mul_assoc]
  exact (e.isSemisimple_iff ((ρ ModularGroup.T) ^ n)
    (ρ (δ * ModularGroup.T ^ n * δ⁻¹)) hintertwine).mp hpow

/-- Over `ℂ`, substituting `Xⁿ` into a separable polynomial with nonzero constant coefficient
preserves separability when `n > 0`.  At a hypothetical common root, the chain rule leaves the
two factors `n xⁿ⁻¹` and `p'(xⁿ)`; the first is nonzero because `p(0) ≠ 0`, and the second by
separability of `p`. -/
private theorem separable_comp_X_pow_of_coeff_zero_ne
    {p : ℂ[X]} (hp : p.Separable) (hp0 : p.coeff 0 ≠ 0) {n : ℕ} (hn : 0 < n) :
    (p.comp (X ^ n)).Separable := by
  rw [Polynomial.separable_def,
    Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k := ℂ) ℂ
      (p.comp (X ^ n)) (p.comp (X ^ n)).derivative]
  intro x
  by_cases hroot : aeval x (p.comp (X ^ n)) = 0
  · right
    have hx : x ≠ 0 := by
      rintro rfl
      apply hp0
      simpa [aeval_comp, hn.ne', Polynomial.coeff_zero_eq_aeval_zero] using hroot
    have hproot : aeval (x ^ n) p = 0 := by
      simpa [aeval_comp] using hroot
    rw [derivative_comp, map_mul]
    exact mul_ne_zero (by simp [Polynomial.derivative_X_pow, hn.ne', hx])
      (by simpa [aeval_comp] using hp.aeval_derivative_ne_zero hproot)
  · exact Or.inl hroot

/-- **Invertible semisimple-power implication in characteristic zero.**  An injective
endomorphism of a finite-dimensional complex vector space is semisimple as soon as one positive
power is semisimple.  The annihilating polynomial is
`minpoly(fⁿ)(Xⁿ)`, whose separability is the preceding lemma. -/
theorem isSemisimple_of_pow_of_injective [FiniteDimensional ℂ V]
    {f : Module.End ℂ V} {n : ℕ} (hn : 0 < n) (hf : Function.Injective f)
    (hpow : (f ^ n).IsSemisimple) : f.IsSemisimple := by
  let p := minpoly ℂ (f ^ n)
  have hpsep : p.Separable :=
    PerfectField.separable_iff_squarefree.mpr hpow.minpoly_squarefree
  have hfinj : Function.Injective (f ^ n) := Module.End.iterate_injective hf n
  have hp0 : p.coeff 0 ≠ 0 := LinearMap.minpoly_coeff_zero_of_injective hfinj
  apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    (separable_comp_X_pow_of_coeff_zero_ne hpsep hp0 hn).squarefree
  rw [aeval_comp, aeval_X_pow, minpoly.aeval]

@[simp]
theorem scaledRepresentation_apply (M : ℕ)
    (ρ : Representation ℂ SL(2, ℤ) V) (γ : CongruenceSubgroup.Gamma0 M) :
    scaledRepresentation M ρ γ = ρ (conjScaleGamma0 (dvd_refl M) γ) := rfl

/-- Scaling the argument of a vector-valued function. -/
@[expose] def scale (M : ℕ) [NeZero M] (f : ℍ → V) : ℍ → V :=
  fun τ ↦ f (TauCeti.scaleGL M • τ)

omit [NormedAddCommGroup V] [NormedSpace ℂ V] in
@[simp]
theorem scale_apply (M : ℕ) [NeZero M] (f : ℍ → V) (τ : ℍ) :
    scale M f τ = f (TauCeti.scaleGL M • τ) := rfl

omit [NormedSpace ℂ V] in
@[simp]
theorem scale_zero (M : ℕ) [NeZero M] : scale M (0 : ℍ → V) = 0 := by
  ext τ
  rfl

omit [NormedSpace ℂ V] in
@[simp]
theorem scale_add (M : ℕ) [NeZero M] (f g : ℍ → V) :
    scale M (f + g) = scale M f + scale M g := by
  ext τ
  rfl

@[simp]
theorem scale_smul (M : ℕ) [NeZero M] (c : ℂ) (f : ℍ → V) :
    scale M (c • f) = c • scale M f := by
  ext τ
  rfl

/-- Scaling the argument by `diag(M,1)` preserves vector-valued holomorphy. -/
theorem mdifferentiable_scale (M : ℕ) [NeZero M] (f : ℍ → V) (hf : MDiff f) :
    MDiff (scale M f) := by
  exact hf.comp (UpperHalfPlane.mdifferentiable_smul TauCeti.val_det_scaleGL_pos)

omit [NormedAddCommGroup V] [NormedSpace ℂ V] in
/-- Scaling by a positive integer is injective, since `diag(M,1)` acts bijectively on `ℍ`. -/
theorem scale_injective (M : ℕ) [NeZero M] :
    Function.Injective (scale M : (ℍ → V) → ℍ → V) := by
  intro f g h
  funext τ
  have hτ := congrFun h ((TauCeti.scaleGL M)⁻¹ • τ)
  simpa [scale, ← mul_smul] using hτ

/-- The integral conjugate attached to an element of `Γ₀(M)` transports the scaled point in the
expected way. -/
theorem conjScaleGamma0_smul_scale (M : ℕ) [NeZero M]
    (γ : CongruenceSubgroup.Gamma0 M) (τ : ℍ) :
    conjScaleGamma0 (dvd_refl M) γ • (TauCeti.scaleGL M • τ) =
      TauCeti.scaleGL M • ((γ : SL(2, ℤ)) • τ) := by
  rw [conjScaleGamma0_apply]
  exact conjScale_smul_scaleGL_smul _ _ _ _

/-- The same conjugation preserves the weight automorphy factor after scaling. -/
theorem denom_conjScaleGamma0_scale (M : ℕ) [NeZero M]
    (γ : CongruenceSubgroup.Gamma0 M) (τ : ℍ) :
    UpperHalfPlane.denom (conjScaleGamma0 (dvd_refl M) γ)
        (TauCeti.scaleGL M • τ : ℍ) =
      UpperHalfPlane.denom (γ : SL(2, ℤ)) τ := by
  rw [conjScaleGamma0_apply]
  exact denom_conjScale_scaleGL_smul _ _ _ _

/-- Actual covariance of `τ ↦ F(Mτ)` under `Γ₀(M)`, with the nontrivial conjugated coefficient
representation.  No permutation representation is substituted here. -/
theorem scale_covariant (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (F : ℍ → V)
    (hF : Covariant k (⊤ : Subgroup SL(2, ℤ))
      (ρ.comp (⊤ : Subgroup SL(2, ℤ)).subtype) F) :
    Covariant k (CongruenceSubgroup.Gamma0 M) (scaledRepresentation M ρ) (scale M F) := by
  intro γ
  funext τ
  have h := congrFun (hF
    (⟨conjScaleGamma0 (dvd_refl M) γ, Subgroup.mem_top _⟩ : (⊤ : Subgroup SL(2, ℤ))))
    (TauCeti.scaleGL M • τ)
  change UpperHalfPlane.denom (γ : SL(2, ℤ)) τ ^ (-k) •
      F (TauCeti.scaleGL M • ((γ : SL(2, ℤ)) • τ)) =
    ρ (conjScaleGamma0 (dvd_refl M) γ) (F (TauCeti.scaleGL M • τ))
  rw [← conjScaleGamma0_smul_scale M γ τ,
    ← denom_conjScaleGamma0_scale M γ τ]
  simpa [vslash, scaledRepresentation] using h

/-- The slash of the scaled function at a rational cusp, factored through its reduced integral
cusp `δ` and the positive upper-triangular remainder `β`.  This is the algebraic identity used
to transport the original growth bound; no growth statement for an arbitrary real Möbius
transform is assumed. -/
theorem scale_vslash_factorization (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (F : ℍ → V)
    (hF : Covariant k (⊤ : Subgroup SL(2, ℤ))
      (ρ.comp (⊤ : Subgroup SL(2, ℤ)).subtype) F)
    (g δ : SL(2, ℤ)) (β : GL (Fin 2) ℝ)
    (hβ : TauCeti.scaleGL M * mapGL ℝ g = mapGL ℝ δ * β)
    (hβpos : 0 < β.det.val) :
    scale M F ∣ᵥ[k] g = fun τ ↦ ρ δ (vslashGL k F β τ) := by
  have hscale : scale M F ∣ᵥ[k] g =
      vslashGL k F (TauCeti.scaleGL M * mapGL ℝ g) := by
    ext τ
    have hden : UpperHalfPlane.denom (TauCeti.scaleGL M * mapGL ℝ g) τ =
        UpperHalfPlane.denom g τ := by
      rw [UpperHalfPlane.denom_cocycle_σ, TauCeti.denom_scaleGL]
      simp [Matrix.SpecialLinearGroup.coe_GL_eq_mapGL]
    change UpperHalfPlane.denom g τ ^ (-k) •
        F (TauCeti.scaleGL M • (g • τ)) =
      UpperHalfPlane.denom (TauCeti.scaleGL M * mapGL ℝ g) τ ^ (-k) •
        F ((TauCeti.scaleGL M * mapGL ℝ g) • τ)
    rw [hden, mul_smul]
    rfl
  have hδ : vslashGL k F (mapGL ℝ δ) = fun τ ↦ ρ δ (F τ) := by
    ext τ
    simpa [vslashGL, vslash, Matrix.SpecialLinearGroup.coe_GL_eq_mapGL] using
      congrFun (hF (⟨δ, Subgroup.mem_top δ⟩ : (⊤ : Subgroup SL(2, ℤ)))) τ
  rw [hscale, hβ, vslashGL_mul_of_det_pos k F (mapGL ℝ δ) β hβpos, hδ,
    linearMap_vslashGL]

/-- Scaling preserves the actual rational-cusp exponential-growth condition.  For every integral
cusp `g`, the proof explicitly reduces `diag(M,1) g` to `δ β`, uses the original bound at infinity,
and transports it only through the positive upper-triangular `β`. -/
theorem HasCuspExponentialGrowth.scale (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (F : ℍ → V) [FiniteDimensional ℂ V]
    (hF : Covariant k (⊤ : Subgroup SL(2, ℤ))
      (ρ.comp (⊤ : Subgroup SL(2, ℤ)).subtype) F)
    (hgrowth : HasCuspExponentialGrowth k F) :
    HasCuspExponentialGrowth k (scale M F) := by
  intro g
  obtain ⟨δ, ha, hc⟩ := g.exists_scaled_cusp_reduction (t := M)
  let β := (mapGL ℝ δ)⁻¹ * (TauCeti.scaleGL M * mapGL ℝ g)
  obtain ⟨-, hβtri, -⟩ := g.scaled_cusp_upperTriangular δ ha hc
  have hβfactor : TauCeti.scaleGL M * mapGL ℝ g = mapGL ℝ δ * β := by
    simp [β]
  have hβdet : (β.det : ℝ) = M := by simp [β]
  have hβpos : 0 < β.det.val := by
    rw [hβdet]
    exact_mod_cast NeZero.pos M
  have hC : HasStripExponentialGrowth F := by
    simpa only [vslash_one] using hgrowth (1 : SL(2, ℤ))
  have hβgrowth := vslashGL_hasStripExponentialGrowth_of_upperTriangular k F β hβtri hC
  let L : V →L[ℂ] V := ⟨ρ δ, (ρ δ).continuous_of_finiteDimensional⟩
  intro a b
  obtain ⟨C, hc⟩ := hβgrowth a b
  refine ⟨C, ?_⟩
  rw [scale_vslash_factorization M k ρ F hF g δ β hβfactor hβpos]
  exact (L.isBigO_comp (vslashGL k F β) (atImInftyOnStrip a b)).trans hc

/-- The scaled coefficient representation still has central identity. -/
theorem scaledRepresentation_negOne (M : ℕ)
    (ρ : Representation ℂ SL(2, ℤ) V) (hρ : ρ (-1) = 1) :
    scaledRepresentation M ρ (CongruenceSubgroup.Gamma0.negOne M) = 1 := by
  simp [scaledRepresentation, hρ]

/-- The native coinduced carrier for the scaled coefficient representation.  For the finite-index
subgroup `Γ₀(M)`, Mathlib's `Rep.indCoindIso` identifies this carrier with native induction. -/
abbrev CoinducedCarrier (M : ℕ)
    (ρ : Representation ℂ SL(2, ℤ) V) :=
  Representation.coindV (CongruenceSubgroup.Gamma0 M).subtype
    (scaledRepresentation M ρ)

/-- The native full-group coinduced representation. -/
@[expose] def coinducedRepresentation (M : ℕ)
    (ρ : Representation ℂ SL(2, ℤ) V) :
    Representation ℂ SL(2, ℤ) (CoinducedCarrier M ρ) :=
  Representation.coind (CongruenceSubgroup.Gamma0 M).subtype
    (scaledRepresentation M ρ)

/-- The native induced carrier.  It is retained separately from the concrete coinduced function
model so that downstream representation-theoretic APIs receive Mathlib's actual `IndV`. -/
abbrev InducedCarrier (M : ℕ)
    (ρ : Representation ℂ SL(2, ℤ) V) :=
  Representation.IndV (CongruenceSubgroup.Gamma0 M).subtype
    (scaledRepresentation M ρ)

/-- The finite index set of right cosets used for actual finite coordinates. -/
abbrev RightCosetIndex (M : ℕ) :=
  Quotient (QuotientGroup.rightRel (CongruenceSubgroup.Gamma0 M))

noncomputable instance rightCosetIndexFintype (M : ℕ) [NeZero M] :
    Fintype (RightCosetIndex M) := by
  letI : Fintype (SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma0 M) := Fintype.ofFinite _
  exact QuotientGroup.fintypeQuotientRightRel

noncomputable instance rightCosetRelDecidable (M : ℕ) :
    DecidableRel (QuotientGroup.rightRel (CongruenceSubgroup.Gamma0 M)).r :=
  Classical.decRel _

/-- The canonical representative selected by `Quotient.out` for the right coset of `g`. -/
noncomputable def rightCosetRepresentative (M : ℕ) (g : SL(2, ℤ)) : SL(2, ℤ) :=
  Quotient.out (Quotient.mk (QuotientGroup.rightRel (CongruenceSubgroup.Gamma0 M)) g)

private theorem rightCosetRepresentative_rel (M : ℕ) (g : SL(2, ℤ)) :
    (QuotientGroup.rightRel (CongruenceSubgroup.Gamma0 M)).r
      (rightCosetRepresentative M g) g := by
  apply Quotient.exact
  exact Quotient.out_eq _

/-- The unique subgroup factor satisfying `out(Γ₀(M)g) = η(g)g`. -/
noncomputable def rightCosetFactor (M : ℕ) (g : SL(2, ℤ)) :
    CongruenceSubgroup.Gamma0 M :=
  ⟨rightCosetRepresentative M g * g⁻¹, by
    have hmem : g * (rightCosetRepresentative M g)⁻¹ ∈
        CongruenceSubgroup.Gamma0 M :=
      (QuotientGroup.rightRel_apply).mp (rightCosetRepresentative_rel M g)
    simpa only [_root_.mul_inv_rev, inv_inv] using
      (CongruenceSubgroup.Gamma0 M).inv_mem hmem⟩

theorem rightCosetRepresentative_eq_factor_mul (M : ℕ) (g : SL(2, ℤ)) :
    rightCosetRepresentative M g = (rightCosetFactor M g : SL(2, ℤ)) * g := by
  simp [rightCosetFactor]

/-- Left multiplication by a subgroup element leaves the right coset representative fixed. -/
theorem rightCosetRepresentative_subgroup (M : ℕ)
    (γ : CongruenceSubgroup.Gamma0 M) (g : SL(2, ℤ)) :
    rightCosetRepresentative M ((γ : SL(2, ℤ)) * g) =
      rightCosetRepresentative M g := by
  apply congrArg Quotient.out
  apply Quotient.sound
  exact ⟨γ, rfl⟩

/-- The subgroup factor changes by right multiplication with `γ⁻¹`; this is the cocycle
identity needed to reconstruct a coinduced function from one value on each finite right coset. -/
theorem rightCosetFactor_subgroup (M : ℕ)
    (γ : CongruenceSubgroup.Gamma0 M) (g : SL(2, ℤ)) :
    rightCosetFactor M ((γ : SL(2, ℤ)) * g) = rightCosetFactor M g * γ⁻¹ := by
  apply Subtype.ext
  simp only [rightCosetFactor, Subgroup.coe_mk, Subgroup.coe_mul, Subgroup.coe_inv]
  rw [rightCosetRepresentative_subgroup]
  group

@[simp]
theorem rightCosetRepresentative_idempotent (M : ℕ) (g : SL(2, ℤ)) :
    rightCosetRepresentative M (rightCosetRepresentative M g) =
      rightCosetRepresentative M g := by
  apply congrArg Quotient.out
  exact Quotient.out_eq _

@[simp]
theorem rightCosetFactor_representative (M : ℕ) (g : SL(2, ℤ)) :
    rightCosetFactor M (rightCosetRepresentative M g) = 1 := by
  apply Subtype.ext
  simp [rightCosetFactor]

/-- The native representation induced from the genuinely conjugated coefficient representation. -/
@[expose] noncomputable def inducedRepresentation (M : ℕ)
    (ρ : Representation ℂ SL(2, ℤ) V) :
    Representation ℂ SL(2, ℤ) (InducedCarrier M ρ) :=
  Representation.ind (CongruenceSubgroup.Gamma0 M).subtype
    (scaledRepresentation M ρ)

/-- Mathlib's finite-index equivalence from native induction to the concrete coinduced carrier. -/
@[expose] noncomputable def inducedCoinducedEquiv (M : ℕ) [NeZero M]
    (ρ : Representation ℂ SL(2, ℤ) V) :
    InducedCarrier M ρ ≃ₗ[ℂ] CoinducedCarrier M ρ :=
  (Representation.equivOfIso
    (Rep.indCoindIso (Rep.of (scaledRepresentation M ρ)))).toLinearEquiv

/-- Central identity on the scaled coefficient representation induces central identity on the
concrete coinduced representation. -/
theorem coinducedRepresentation_negOne (M : ℕ)
    (ρ : Representation ℂ SL(2, ℤ) V) (hρ : ρ (-1) = 1) :
    coinducedRepresentation M ρ (-1) = 1 := by
  ext x g
  change x (g * (-1)) = x g
  have hx := x.property (CongruenceSubgroup.Gamma0.negOne M) g
  rw [show g * (-1) = (-1) * g by simp]
  simpa [scaledRepresentation_negOne M ρ hρ] using hx

/-- Central identity also holds on Mathlib's native induced representation. -/
theorem inducedRepresentation_negOne (M : ℕ) [NeZero M]
    (ρ : Representation ℂ SL(2, ℤ) V) (hρ : ρ (-1) = 1) :
    inducedRepresentation M ρ (-1) = 1 := by
  apply LinearMap.ext
  intro x
  have h := Rep.hom_comm_apply
    (Rep.indCoindIso (Rep.of (scaledRepresentation M ρ))).hom (-1) x
  have hneg : (Representation.coind (CongruenceSubgroup.Gamma0 M).subtype
      (scaledRepresentation M ρ)) (-1) = 1 :=
    coinducedRepresentation_negOne M ρ hρ
  rw [hneg] at h
  apply (inducedCoinducedEquiv M ρ).injective
  change (Rep.indCoindIso (Rep.of (scaledRepresentation M ρ))).hom.hom
      (inducedRepresentation M ρ (-1) x) =
    (Rep.indCoindIso (Rep.of (scaledRepresentation M ρ))).hom.hom x
  exact h.trans (one_apply_eq_self _)

/-- Evaluation at a group element is a linear coordinate on the concrete coinduced carrier. -/
@[expose] def coinducedCoordinate (M : ℕ)
    (ρ : Representation ℂ SL(2, ℤ) V) (g : SL(2, ℤ)) :
    CoinducedCarrier M ρ →ₗ[ℂ] V :=
  LinearMap.proj g ∘ₗ (Representation.coindV
    (CongruenceSubgroup.Gamma0 M).subtype (scaledRepresentation M ρ)).subtype

@[simp]
theorem coinducedCoordinate_apply (M : ℕ)
    (ρ : Representation ℂ SL(2, ℤ) V) (g : SL(2, ℤ))
    (x : CoinducedCarrier M ρ) : coinducedCoordinate M ρ g x = x g := rfl

/-- All group coordinates jointly determine an element of the coinduced carrier. -/
theorem coinducedCoordinate_ext (M : ℕ)
    (ρ : Representation ℂ SL(2, ℤ) V) {x y : CoinducedCarrier M ρ}
    (h : ∀ g, coinducedCoordinate M ρ g x = coinducedCoordinate M ρ g y) : x = y := by
  apply Subtype.ext
  funext g
  exact h g

/-- Evaluation at the canonical representative of each finite right coset. -/
@[expose] noncomputable def coinducedFiniteCoordinates (M : ℕ)
    (ρ : Representation ℂ SL(2, ℤ) V) :
    CoinducedCarrier M ρ →ₗ[ℂ] (RightCosetIndex M → V) :=
  LinearMap.pi fun q ↦ coinducedCoordinate M ρ (Quotient.out q)

/-- Reconstruct a coinduced vector from its finite right-coset coordinates.  The inverse
subgroup factor is forced by `out(Γ₀(M)g) = η(g)g`. -/
noncomputable def coinducedOfFiniteCoordinates (M : ℕ)
    (ρ : Representation ℂ SL(2, ℤ) V) :
    (RightCosetIndex M → V) →ₗ[ℂ] CoinducedCarrier M ρ where
  toFun y :=
    ⟨fun g ↦ scaledRepresentation M ρ (rightCosetFactor M g)⁻¹
        (y (Quotient.mk (QuotientGroup.rightRel (CongruenceSubgroup.Gamma0 M)) g)), by
      intro γ g
      change scaledRepresentation M ρ (rightCosetFactor M ((γ : SL(2, ℤ)) * g))⁻¹
          (y (Quotient.mk _ ((γ : SL(2, ℤ)) * g))) = _
      rw [rightCosetFactor_subgroup]
      have hq : Quotient.mk (QuotientGroup.rightRel (CongruenceSubgroup.Gamma0 M))
          ((γ : SL(2, ℤ)) * g) = Quotient.mk _ g := Quotient.sound ⟨γ, rfl⟩
      rw [hq]
      rw [show (rightCosetFactor M g * γ⁻¹)⁻¹ =
        γ * (rightCosetFactor M g)⁻¹ by group, map_mul]
      rfl⟩
  map_add' y z := by
    apply Subtype.ext
    funext g
    simp
  map_smul' c y := by
    apply Subtype.ext
    funext g
    simp

/-- Native coinduction is exactly a finite product of coefficient spaces, indexed by right
cosets.  Unlike a permutation model, the inverse retains the genuine scaled coefficient
transition `ρ_M(η(g)⁻¹)`. -/
@[expose] noncomputable def coinducedFiniteCoordinateEquiv (M : ℕ)
    (ρ : Representation ℂ SL(2, ℤ) V) :
    CoinducedCarrier M ρ ≃ₗ[ℂ] (RightCosetIndex M → V) where
  toLinearMap := coinducedFiniteCoordinates M ρ
  invFun := coinducedOfFiniteCoordinates M ρ
  left_inv x := by
    apply coinducedCoordinate_ext M ρ
    intro g
    change scaledRepresentation M ρ (rightCosetFactor M g)⁻¹
        (x (rightCosetRepresentative M g)) = x g
    rw [rightCosetRepresentative_eq_factor_mul]
    have hx := x.property (rightCosetFactor M g) g
    change x ((rightCosetFactor M g : SL(2, ℤ)) * g) =
      scaledRepresentation M ρ (rightCosetFactor M g) (x g) at hx
    rw [hx]
    simp
  right_inv y := by
    funext q
    induction q using Quotient.inductionOn with
    | h g =>
        change scaledRepresentation M ρ
            (rightCosetFactor M (rightCosetRepresentative M g))⁻¹
            (y (Quotient.mk _ (rightCosetRepresentative M g))) =
          y (Quotient.mk _ g)
        rw [rightCosetFactor_representative]
        simp only [inv_one, map_one]
        exact congrArg y (Quotient.out_eq _)

/-- A choice of one representative for every right coset. -/
@[expose] def IsRightCosetSection (M : ℕ) (s : RightCosetIndex M → SL(2, ℤ)) : Prop :=
  ∀ q, Quotient.mk (QuotientGroup.rightRel (CongruenceSubgroup.Gamma0 M)) (s q) = q

/-- The unique subgroup factor relating two chosen representatives of the same right coset. -/
noncomputable def sectionChangeFactor (M : ℕ) {s t : RightCosetIndex M → SL(2, ℤ)}
    (hs : IsRightCosetSection M s) (ht : IsRightCosetSection M t) (q : RightCosetIndex M) :
    CongruenceSubgroup.Gamma0 M :=
  Classical.choose (Quotient.exact ((hs q).trans (ht q).symm))

theorem sectionChangeFactor_spec (M : ℕ) {s t : RightCosetIndex M → SL(2, ℤ)}
    (hs : IsRightCosetSection M s) (ht : IsRightCosetSection M t) (q : RightCosetIndex M) :
    s q = (sectionChangeFactor M hs ht q : SL(2, ℤ)) * t q :=
  (Classical.choose_spec (Quotient.exact ((hs q).trans (ht q).symm))).symm

theorem sectionChangeFactor_coe (M : ℕ) {s t : RightCosetIndex M → SL(2, ℤ)}
    (hs : IsRightCosetSection M s) (ht : IsRightCosetSection M t) (q : RightCosetIndex M) :
    (sectionChangeFactor M hs ht q : SL(2, ℤ)) = s q * (t q)⁻¹ := by
  rw [sectionChangeFactor_spec M hs ht]
  group

/-- The explicit block-diagonal coordinate change between two right-coset sections. -/
noncomputable def sectionCoordinateIntertwiner (M : ℕ)
    (ρ : Representation ℂ SL(2, ℤ) V) {s t : RightCosetIndex M → SL(2, ℤ)}
    (hs : IsRightCosetSection M s) (ht : IsRightCosetSection M t) :
    (RightCosetIndex M → V) ≃ₗ[ℂ] (RightCosetIndex M → V) where
  toFun y q := scaledRepresentation M ρ (sectionChangeFactor M hs ht q) (y q)
  invFun y q := scaledRepresentation M ρ (sectionChangeFactor M ht hs q) (y q)
  map_add' y z := by
    funext q
    exact (scaledRepresentation M ρ (sectionChangeFactor M hs ht q)).map_add _ _
  map_smul' c y := by
    funext q
    exact (scaledRepresentation M ρ (sectionChangeFactor M hs ht q)).map_smul c _
  left_inv y := by
    funext q
    have hfac : sectionChangeFactor M ht hs q * sectionChangeFactor M hs ht q = 1 := by
      apply Subtype.ext
      simp only [Subgroup.coe_mul, Subgroup.coe_one, sectionChangeFactor_coe]
      group
    have hmul := congrArg (fun L : Module.End ℂ V ↦ L (y q))
      (map_mul (scaledRepresentation M ρ) (sectionChangeFactor M ht hs q)
        (sectionChangeFactor M hs ht q))
    simpa [hfac] using hmul.symm
  right_inv y := by
    funext q
    have hfac : sectionChangeFactor M hs ht q * sectionChangeFactor M ht hs q = 1 := by
      apply Subtype.ext
      simp only [Subgroup.coe_mul, Subgroup.coe_one, sectionChangeFactor_coe]
      group
    have hmul := congrArg (fun L : Module.End ℂ V ↦ L (y q))
      (map_mul (scaledRepresentation M ρ) (sectionChangeFactor M hs ht q)
        (sectionChangeFactor M ht hs q))
    simpa [hfac] using hmul.symm

/-- Evaluation of a coinduced vector on an arbitrary right-coset section. -/
def coinducedSectionCoordinates (M : ℕ)
    (ρ : Representation ℂ SL(2, ℤ) V) (s : RightCosetIndex M → SL(2, ℤ)) :
    CoinducedCarrier M ρ →ₗ[ℂ] (RightCosetIndex M → V) :=
  LinearMap.pi fun q ↦ coinducedCoordinate M ρ (s q)

/-- Changing coset representatives changes finite coordinates by exactly the displayed scaled
coefficient blocks; hence the construction is independent up to this explicit intertwiner. -/
theorem sectionCoordinateIntertwiner_coinduced (M : ℕ)
    (ρ : Representation ℂ SL(2, ℤ) V) {s t : RightCosetIndex M → SL(2, ℤ)}
    (hs : IsRightCosetSection M s) (ht : IsRightCosetSection M t)
    (x : CoinducedCarrier M ρ) :
    sectionCoordinateIntertwiner M ρ hs ht (coinducedSectionCoordinates M ρ t x) =
      coinducedSectionCoordinates M ρ s x := by
  funext q
  change scaledRepresentation M ρ (sectionChangeFactor M hs ht q) (x (t q)) = x (s q)
  rw [sectionChangeFactor_spec M hs ht q]
  exact (x.property (sectionChangeFactor M hs ht q) (t q)).symm

/-- The coefficient block at `γg` is obtained from the block at `g` by the genuinely scaled
coefficient representation.  This is the transition law, rather than a permutation action. -/
theorem coinducedCoordinate_subgroup (M : ℕ)
    (ρ : Representation ℂ SL(2, ℤ) V) (γ : CongruenceSubgroup.Gamma0 M)
    (g : SL(2, ℤ)) (x : CoinducedCarrier M ρ) :
    coinducedCoordinate M ρ ((γ : SL(2, ℤ)) * g) x =
      scaledRepresentation M ρ γ (coinducedCoordinate M ρ g x) :=
  x.property γ g

/-- Changing a family of right-coset representatives acts fibrewise by the explicit scaled
coefficient block.  This is the section-change intertwiner for finite coordinate models. -/
theorem coinducedCoordinates_change_representatives {I : Type*}
    (M : ℕ) (ρ : Representation ℂ SL(2, ℤ) V)
    (s t : I → SL(2, ℤ)) (η : I → CongruenceSubgroup.Gamma0 M)
    (hst : ∀ i, t i = (η i : SL(2, ℤ)) * s i) (x : CoinducedCarrier M ρ) (i : I) :
    coinducedCoordinate M ρ (t i) x =
      scaledRepresentation M ρ (η i) (coinducedCoordinate M ρ (s i) x) := by
  rw [hst i]
  exact coinducedCoordinate_subgroup M ρ (η i) (s i) x

/-- Section-change blocks compose according to the subgroup representation. -/
theorem scaledTransition_mul (M : ℕ)
    (ρ : Representation ℂ SL(2, ℤ) V) (γ δ : CongruenceSubgroup.Gamma0 M) (v : V) :
    scaledRepresentation M ρ (γ * δ) v =
      scaledRepresentation M ρ γ (scaledRepresentation M ρ δ v) := by
  rw [map_mul]
  rfl

/-- Every section-change block is invertible, with inverse given by the inverse subgroup element. -/
theorem scaledTransition_inv (M : ℕ)
    (ρ : Representation ℂ SL(2, ℤ) V) (γ : CongruenceSubgroup.Gamma0 M) (v : V) :
    scaledRepresentation M ρ γ⁻¹ (scaledRepresentation M ρ γ v) = v := by
  simp

/-- The full-group action moves a coordinate by right multiplication. -/
theorem coinducedCoordinate_action (M : ℕ)
    (ρ : Representation ℂ SL(2, ℤ) V) (g δ : SL(2, ℤ))
    (x : CoinducedCarrier M ρ) :
    coinducedCoordinate M ρ g (coinducedRepresentation M ρ δ x) =
      coinducedCoordinate M ρ (g * δ) x := by
  rfl

/-- The coordinate transition satisfies the right-action group law. -/
theorem coinducedCoordinate_action_mul (M : ℕ)
    (ρ : Representation ℂ SL(2, ℤ) V) (g δ ε : SL(2, ℤ))
    (x : CoinducedCarrier M ρ) :
    coinducedCoordinate M ρ g
        (coinducedRepresentation M ρ δ (coinducedRepresentation M ρ ε x)) =
      coinducedCoordinate M ρ (g * (δ * ε)) x := by
  rw [coinducedCoordinate_action, coinducedCoordinate_action]
  rw [mul_assoc]

/-- A linear coordinate on the native induced carrier, obtained through the finite-index
induction/coinduction equivalence. -/
@[expose] noncomputable def inducedCoordinate (M : ℕ) [NeZero M]
    (ρ : Representation ℂ SL(2, ℤ) V) (g : SL(2, ℤ)) :
    InducedCarrier M ρ →ₗ[ℂ] V :=
  coinducedCoordinate M ρ g ∘ₗ
    (Rep.indCoindIso (Rep.of (scaledRepresentation M ρ))).hom.hom.toLinearMap

@[simp]
theorem inducedCoordinate_apply (M : ℕ) [NeZero M]
    (ρ : Representation ℂ SL(2, ℤ) V) (g : SL(2, ℤ)) (x : InducedCarrier M ρ) :
    inducedCoordinate M ρ g x =
      inducedCoinducedEquiv M ρ x g := rfl

/-- All induced coordinates jointly determine an element of the native induced carrier. -/
theorem inducedCoordinate_ext (M : ℕ) [NeZero M]
    (ρ : Representation ℂ SL(2, ℤ) V) {x y : InducedCarrier M ρ}
    (h : ∀ g, inducedCoordinate M ρ g x = inducedCoordinate M ρ g y) : x = y := by
  apply (inducedCoinducedEquiv M ρ).injective
  apply coinducedCoordinate_ext M ρ
  intro g
  change inducedCoordinate M ρ g x = inducedCoordinate M ρ g y
  exact h g

/-- Native induction has exactly the same right-multiplication transition blocks as the concrete
coinduced coordinates. -/
theorem inducedCoordinate_action (M : ℕ) [NeZero M]
    (ρ : Representation ℂ SL(2, ℤ) V) (g δ : SL(2, ℤ))
    (x : InducedCarrier M ρ) :
    inducedCoordinate M ρ g (inducedRepresentation M ρ δ x) =
      inducedCoordinate M ρ (g * δ) x := by
  change ((Rep.indCoindIso (Rep.of (scaledRepresentation M ρ))).hom.hom
      (inducedRepresentation M ρ δ x)) g =
    ((Rep.indCoindIso (Rep.of (scaledRepresentation M ρ))).hom.hom x) (g * δ)
  have h := Rep.hom_comm_apply
    (Rep.indCoindIso (Rep.of (scaledRepresentation M ρ))).hom δ x
  exact congrArg (fun y : CoinducedCarrier M ρ ↦ y g) h

/-- The subgroup relation on native induced coordinates.  This is the same genuinely
coefficient-valued transition law as for the concrete coinduced model, transported through
Mathlib's finite-index induction/coinduction equivalence. -/
theorem inducedCoordinate_subgroup (M : ℕ) [NeZero M]
    (ρ : Representation ℂ SL(2, ℤ) V) (γ : CongruenceSubgroup.Gamma0 M)
    (g : SL(2, ℤ)) (x : InducedCarrier M ρ) :
    inducedCoordinate M ρ ((γ : SL(2, ℤ)) * g) x =
      scaledRepresentation M ρ γ (inducedCoordinate M ρ g x) := by
  rw [inducedCoordinate_apply, inducedCoordinate_apply]
  exact coinducedCoordinate_subgroup M ρ γ g _

end TauCeti.ScaledRepresentationInduction
