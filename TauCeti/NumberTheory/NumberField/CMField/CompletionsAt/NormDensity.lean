/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.HermitianPlace.Fourier.Inversion
public import TauCeti.MeasureTheory.Measure.HermitianPlace.NormFiber
public import TauCeti.NumberTheory.NumberField.CMField.AdelicGaussSum
public import TauCeti.NumberTheory.NumberField.CMField.CompletionsAt.HermitianPlace
public import TauCeti.NumberTheory.NumberField.CMField.Norm.Density
import TauCeti.MeasureTheory.Group.Integral
import TauCeti.NumberTheory.NumberField.CMField.AddChar
import TauCeti.NumberTheory.NumberField.Countable
import TauCeti.NumberTheory.NumberField.Global.Adeles.IdealZeta
import TauCeti.Topology.Algebra.Star.SkewAdjoint

/-!
# The density at a norm splits at a finite set of places

Let `E` be a CM field, `S` a finite set of finite places of `E`, `T = S ∪ conj S` and
`E_T = ∏_{w ∈ T} E_w` (`NumberField.IsCMField.CompletionsAt E S`), with integers `O_T`. Let `ϖ ∈ E`
be purely imaginary and nonzero, and let `P` be a finite place structure on `E_T` with integers
`O_T` and character `ψ_T(x) = ψ_f(-x/ϖ)`, where `x` is extended by zero and `ψ_f` is the standard
character of the finite adeles;
`NumberField.IsCMField.CompletionsAt.exists_isFinitePlace_of_weilData` gives one when `ϖ` generates
the different.

Let `Φ₀` on `𝔸_f^κ` be `Ψ(x_T)` when `x` is integral off `T` and `0` otherwise, for a function `Ψ`
on `E_T^κ`. The density `δ(Φ₀, β)` of `Φ₀` at a self-adjoint norm `β` (`TauCeti.normDensity`) is
the product of two factors (`NumberField.IsCMField.CompletionsAt.normDensity_indicator_eq_mul`):

* the integral of the Gauss sums `G(z)` of the lattice `Ô^κ` (`TauCeti.adelicGaussSum`) at the norm
  `β` with its part at `T` removed, over the self-adjoint finite adeles `z` whose part `(-ϖz)_T` at
  `T` is integral;
* the density of `Ψ` at the norm `β_T` at the place `E_T`,
  `∫_b ∫_y Ψ(y) ψ_T(τ b (y*y - β_T)) dy dν(b)`, over the skew `b ∈ E_T` with the Haar measure `ν`
  of the place and its element `τ` of trace one.

The proof splits the frequency `z` and then the vector `x` into their parts at `T` and off `T`, with
`TauCeti.integral_eq_mul_of_section`: a skew `b ∈ E_T` gives the self-adjoint finite adele `-b/ϖ`
extended by zero, a section of `z ↦ (-ϖz)_T`, and extension by zero is a section of restriction to
`T`. The phase `ψ_f(z (x*x - β)/2)` then splits into a phase off `T` and a phase at `T`
(`NumberField.IsCMField.CompletionsAt.finiteAdeleAddChar_quadric_eq_mul`).

Bounding the two factors gives `|δ(Φ₀, β)| ≤ ζ_Ô(k) · μ(Ô)^|κ| · ∫ Ψ dμ_t` for continuous
compactly supported `Ψ ≥ 0` and `2 (k + 1) ≤ |κ|`
(`NumberField.IsCMField.CompletionsAt.enorm_normDensity_indicator_le`): off `T` by the ideal zeta
bound for Gauss sums (`TauCeti.lintegral_enorm_adelicGaussSum_le_submoduleZeta`), and at `T` by the
integral of `Ψ` against the norm fibre measure `μ_t` of `E_T^κ`
(`TauCeti.HermitianPlace.IsDisintegration.enorm_integral_integral_mul_ψ_le`), at the skew `t` with
`δ⁻¹ t = β_T` for the skew unit `δ` of the place.

## Main results

* `NumberField.IsCMField.CompletionsAt.extendByZero_mul_restrict`: `ext(y · a_T) = ext(y) · a`.
* `NumberField.IsCMField.CompletionsAt.finiteAdeleAddChar_inv_two_smul_mul_eq`: for skew `b ∈ E_T`
  and self-adjoint `y ∈ 𝔸_f`, `ψ_f((-b/ϖ) y / 2) = ψ_T(τ b y_T)`.
* `NumberField.IsCMField.CompletionsAt.finiteAdeleAddChar_quadric_eq_mul`: the phase that detects
  the quadric `x*x = β` is a product of a phase off `T` and a phase at `T`.
* `NumberField.IsCMField.CompletionsAt.integral_indicator_mul_finiteAdeleAddChar_eq_mul`: for a
  fixed frequency, the integral over `x` is a Gauss sum of `Ô^κ` times an integral over `E_T^κ`.
* `NumberField.IsCMField.CompletionsAt.normDensity_indicator_eq_mul`: the density splits.
* `NumberField.IsCMField.CompletionsAt.ψ_add_star_eq_one`: `ψ_T` is trivial on traces.
* `NumberField.IsCMField.CompletionsAt.enorm_normDensity_indicator_le`: the bound.
* `NumberField.IsCMField.CompletionsAt.enorm_normDensity_indicator_le_one_add`: the bound with
  `1 + 2^(-u)` in place of `ζ_Ô(u + v + 4)` when `[E : ℚ] ≤ 2^v`.

## Attribution

Adapted from `New.Filling.ψf_adelicFrequency_mul`, `New.Filling.ψf_quadric_eq_mul`,
`New.Filling.normDensity_indicator_eq_mul` and
`New.Filling.IsFillingData.enorm_normDensity_le_mul_lintegral_normFiberMeasure` in
`src/New/Spanning/MainTerm/SiegelTopBound.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0),
which descends from https://github.com/lsernau/grh-lean.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum MeasureTheory NumberField TauCeti
  TauCeti.GlobalNumberFields Matrix
open scoped NumberField.AdeleRing NNReal ENNReal CompactlySupported

namespace NumberField.IsCMField.CompletionsAt

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {S : Finset (HeightOneSpectrum (𝓞 E))}

/-- Extension by zero is linear over the finite adeles: `ext(y · a_T) = ext(y) · a`. -/
theorem extendByZero_mul_restrict (y : CompletionsAt E S) (a : 𝔸ᶠ[E]) :
    extendByZero S (y * restrict S a) = extendByZero S y * a := by
  have h : FiniteAdeleRing.indicatorOne (conjClosure S) * extendByZero S y = extendByZero S y := by
    rw [← extendByZero_restrict, restrict_extendByZero]
  rw [← restrict_extendByZero y, ← map_mul, extendByZero_restrict, restrict_extendByZero,
    ← mul_assoc, h]

/-- Extension by zero is linear over the finite adeles: `ext(a_T · y) = a · ext(y)`. -/
theorem extendByZero_restrict_mul (a : 𝔸ᶠ[E]) (y : CompletionsAt E S) :
    extendByZero S (restrict S a * y) = a * extendByZero S y := by
  rw [mul_comm, extendByZero_mul_restrict, mul_comm]

/-- The standard character `ψ_f` of the finite adeles of a CM field only sees the self-adjoint part:
`ψ_f((x + conj x) / 2) = ψ_f(x)`. -/
private theorem finiteAdeleAddChar_inv_two_smul_add_star (x : 𝔸ᶠ[E]) :
    finiteAdeleAddChar E ((2 : E)⁻¹ • (x + star x)) = finiteAdeleAddChar E x := by
  have hskew : (2 : E)⁻¹ • (x - star x) ∈ skewAdjoint 𝔸ᶠ[E] := by
    rw [skewAdjoint.mem_iff, star_smul, star_sub, star_star, star_inv₀, star_ofNat, ← smul_neg,
      neg_sub]
  have hx : x = (2 : E)⁻¹ • (x + star x) + (2 : E)⁻¹ • (x - star x) := by
    rw [← smul_add, add_add_sub_cancel, ← two_smul E x, smul_smul,
      inv_mul_cancel₀ (two_ne_zero' E), one_smul]
  conv_rhs => rw [hx]
  rw [AddChar.map_add_eq_mul, finiteAdeleAddChar_eq_one_of_mem_skewAdjoint hskew, mul_one]

/-- For a purely imaginary `ϖ ∈ E` and a self-adjoint `z ∈ 𝔸_f`, the part `(-ϖz)_T` of `-ϖz` at `T`
is skew. -/
theorem star_restrict_neg_mul {ϖ : E} (hϖ : star ϖ = -ϖ) {z : 𝔸ᶠ[E]} (hz : star z = z) :
    star (restrict S (-algebraMap E 𝔸ᶠ[E] ϖ * z)) = -restrict S (-algebraMap E 𝔸ᶠ[E] ϖ * z) := by
  rw [← restrict_star, ← map_neg (restrict S), star_mul', star_neg, ← algebraMap_star_comm, hϖ, hz,
    map_neg, neg_mul]

section Place

variable [MeasureSpace (CompletionsAt E S)] {P : HermitianPlace (CompletionsAt E S)} {ϖ : E}

/-- **The adelic frequency of a skew element.** Let `P` be a place structure on `E_T` whose
character is `ψ_T(x) = ψ_f(-x/ϖ)` for a purely imaginary `ϖ ∈ E`, `x` extended by zero. For a skew
`b ∈ E_T` and a self-adjoint `y ∈ 𝔸_f`, `ψ_f((-b/ϖ) y / 2) = ψ_T(τ b y_T)`, where `-b/ϖ` is
extended by zero and `τ = P.τ` has trace one. -/
theorem finiteAdeleAddChar_inv_two_smul_mul_eq (hϖ : star ϖ = -ϖ)
    (hψ : ∀ x, P.ψ x = finiteAdeleAddChar E (-extendByZero S x * algebraMap E _ ϖ⁻¹))
    {b : CompletionsAt E S} (hb : star b = -b) {y : 𝔸ᶠ[E]} (hy : star y = y) :
    finiteAdeleAddChar E ((2 : E)⁻¹ • (-extendByZero S b * algebraMap E _ ϖ⁻¹ * y)) =
      P.ψ (P.τ * b * restrict S y) := by
  have hc : star (algebraMap E 𝔸ᶠ[E] ϖ⁻¹) = -algebraMap E 𝔸ᶠ[E] ϖ⁻¹ := by
    rw [← algebraMap_star_comm, star_inv₀, hϖ, inv_neg, map_neg]
  have key : extendByZero S (P.τ * b * restrict S y) +
      extendByZero S (star P.τ * b * restrict S y) = extendByZero S b * y := by
    rw [← map_add, ← add_mul, ← add_mul, P.τ_add_star, one_mul, extendByZero_mul_restrict]
  have hs : star (-extendByZero S (P.τ * b * restrict S y) * algebraMap E _ ϖ⁻¹) =
      -extendByZero S (star P.τ * b * restrict S y) * algebraMap E _ ϖ⁻¹ := by
    rw [star_mul', star_neg, ← extendByZero_star, star_mul', star_mul', hb, ← restrict_star, hy, hc]
    simp only [mul_neg, neg_mul, map_neg, neg_neg]
  have hsum : -extendByZero S b * algebraMap E _ ϖ⁻¹ * y =
      -extendByZero S (P.τ * b * restrict S y) * algebraMap E _ ϖ⁻¹ +
        star (-extendByZero S (P.τ * b * restrict S y) * algebraMap E _ ϖ⁻¹) := by
    rw [hs]
    linear_combination algebraMap E 𝔸ᶠ[E] ϖ⁻¹ * key
  rw [hsum, finiteAdeleAddChar_inv_two_smul_add_star, hψ]

/-- **The phase of the quadric splits at `T`.** Let `P` be a finite place structure on `E_T` with
integers `O_T` whose character is `ψ_T(x) = ψ_f(-x/ϖ)` for a purely imaginary `ϖ ≠ 0` in `E`, `x`
extended by zero. Let `β ∈ 𝔸_f` be self-adjoint, `b ∈ E_T` skew, and `z ∈ 𝔸_f` self-adjoint with
`(-ϖz)_T` integral. Let `x = ext(y) + w` for `y ∈ E_T^κ` extended by zero and `w ∈ 𝔸_f^κ` integral
at `T`, and `y' = y + w_T`. Then the phase `ψ_f(ζ (x*x - β) / 2)` at the frequency
`ζ = -b/ϖ + z` is `ψ_f(z (w*w - β^T) / 2) · ψ_T(τ (b + (-ϖz)_T) (y'*y' - β_T))`, where
`β^T = β - ext(β_T)` is `β` with its part at `T` removed. -/
theorem finiteAdeleAddChar_quadric_eq_mul (hP : P.IsFinitePlace (integers S)) (hϖ : star ϖ = -ϖ)
    (hϖ₀ : ϖ ≠ 0)
    (hψ : ∀ x, P.ψ x = finiteAdeleAddChar E (-extendByZero S x * algebraMap E _ ϖ⁻¹))
    {κ : Type*} [Fintype κ] {β : 𝔸ᶠ[E]} (hβ : star β = β) {b : CompletionsAt E S}
    (hb : star b = -b) {z : 𝔸ᶠ[E]} (hz : star z = z)
    (hzT : restrict S (-algebraMap E _ ϖ * z) ∈ integers S) (y : κ → CompletionsAt E S)
    {w : κ → 𝔸ᶠ[E]} (hw : ∀ i, restrict S (w i) ∈ integers S) :
    (finiteAdeleAddChar E ((2 : E)⁻¹ • ((-extendByZero S b * algebraMap E _ ϖ⁻¹ + z) *
        (star (extendByZero S ∘ y + w) ⬝ᵥ (extendByZero S ∘ y + w) - β))) : ℂ) =
      finiteAdeleAddChar E ((2 : E)⁻¹ • (z * (star w ⬝ᵥ w - (β - extendByZero S (restrict S β))))) *
        P.ψ (P.τ * (b + restrict S (-algebraMap E _ ϖ * z)) *
          (star (y + restrict S ∘ w) ⬝ᵥ (y + restrict S ∘ w) - restrict S β)) := by
  set c := algebraMap E 𝔸ᶠ[E] ϖ⁻¹
  set b' := restrict S (-algebraMap E _ ϖ * z)
  set x := extendByZero S ∘ y + w
  set y' := y + restrict S ∘ w
  set β' := β - extendByZero S (restrict S β)
  set Q := star x ⬝ᵥ x - β
  set Q' := star w ⬝ᵥ w - β'
  have hb' : star b' = -b' := star_restrict_neg_mul hϖ hz
  -- `-b'/ϖ`, extended by zero, is the part of `z` at `T`
  have h_part : -extendByZero S b' * c = FiniteAdeleRing.indicatorOne (conjClosure S) * z := by
    have hc : algebraMap E 𝔸ᶠ[E] ϖ * c = 1 := by rw [← map_mul, mul_inv_cancel₀ hϖ₀, map_one]
    rw [extendByZero_restrict]
    linear_combination (FiniteAdeleRing.indicatorOne (conjClosure S) * z) * hc
  -- the values of the form at `x` and at `w` differ only at `T`
  have h_diff : Q - Q' = extendByZero S
      (star y ⬝ᵥ y' + star (restrict S ∘ w) ⬝ᵥ y - restrict S β) := by
    simp only [Q, Q', β', x, y', dotProduct, map_sub, map_add, map_sum, Pi.add_apply,
      Pi.star_apply, Function.comp_apply, star_add, ← extendByZero_star, ← restrict_star,
      mul_add, add_mul, Finset.sum_add_distrib, extendByZero_mul_restrict,
      extendByZero_restrict_mul]
    simp only [map_mul]
    ring
  have h_ind : FiniteAdeleRing.indicatorOne (conjClosure S) * (Q - Q') = Q - Q' := by
    rw [h_diff, ← extendByZero_restrict, restrict_extendByZero]
  have h_arg : (-extendByZero S b * c + z) * Q =
      z * Q' + -extendByZero S (b + b') * c * Q - -extendByZero S b' * c * Q' := by
    rw [map_add]
    linear_combination z * h_ind.symm + (Q - Q') * h_part.symm
  -- the last phase is one, as `O_T` is self-dual and `τ`, `b'` and `Q'_T` are integral
  have h_int : P.ψ (P.τ * b' * restrict S Q') = 1 := by
    have hQ' : restrict S Q' ∈ integers S := by
      have : restrict S Q' = star (restrict S ∘ w) ⬝ᵥ (restrict S ∘ w) := by
        simp [Q', β', map_sub, dotProduct, map_sum, restrict_star]
      rw [this]
      exact Subring.sum_mem _ fun i _ ↦ Subring.mul_mem _ (star_mem_integers (hw i)) (hw i)
    exact (hP.forall_ψ_mul_eq_one_iff _).2 hQ' _ (Subring.mul_mem _ hP.τ_mem hzT)
  have norm_star (v : κ → 𝔸ᶠ[E]) : star (star v ⬝ᵥ v) = star v ⬝ᵥ v := (star_dotProduct v v).symm
  have hQ : star Q = Q := by
    simp only [Q]
    rw [star_sub, hβ, norm_star]
  have hQ'' : star Q' = Q' := by
    simp only [Q', β']
    rw [star_sub, star_sub, norm_star, ← extendByZero_star, ← restrict_star, hβ]
  have hrQ : restrict S Q = star y' ⬝ᵥ y' - restrict S β := by
    simp [Q, x, y', dotProduct, map_sum, restrict_star]
  rw [h_arg, smul_sub, smul_add, AddChar.map_sub_eq_div, AddChar.map_add_eq_mul,
    Circle.coe_div, Circle.coe_mul, finiteAdeleAddChar_inv_two_smul_mul_eq hϖ hψ
      (by rw [star_add, hb, hb', neg_add]) hQ,
    finiteAdeleAddChar_inv_two_smul_mul_eq hϖ hψ hb' hQ'', h_int, Circle.coe_one, div_one, hrQ]

/-- If the character of the place `P` on `E_T` is `ψ_T(x) = ψ_f(-x/ϖ)` for a purely imaginary
`ϖ ∈ E`, `x` extended by zero, then `ψ_T` is trivial on the traces `x + conj x`. -/
theorem ψ_add_star_eq_one (hϖ : star ϖ = -ϖ)
    (hψ : ∀ x, P.ψ x = finiteAdeleAddChar E (-extendByZero S x * algebraMap E _ ϖ⁻¹))
    (x : CompletionsAt E S) : P.ψ (x + star x) = 1 := by
  rw [hψ]
  refine finiteAdeleAddChar_eq_one_of_mem_skewAdjoint (skewAdjoint.mem_iff.2 ?_)
  rw [map_add, extendByZero_star, star_mul', star_neg, star_add, star_star, ← algebraMap_star_comm,
    star_inv₀, hϖ, inv_neg, map_neg, add_comm (star _)]
  ring

variable [BorelSpace (CompletionsAt E S)] [(volume : Measure (CompletionsAt E S)).IsAddHaarMeasure]

/-- **The vector integral splits at `T`.** Let `P` be a finite place structure on `E_T` with
integers `O_T` whose character is `ψ_T(x) = ψ_f(-x/ϖ)` for a purely imaginary `ϖ ≠ 0` in `E`, `x`
extended by zero. Let `μ` be a Haar measure on `𝔸_f`, `β ∈ 𝔸_f` self-adjoint, `Ψ` a function on
`E_T^κ` and `Φ₀(x) = Ψ(x_T)` when `x ∈ 𝔸_f^κ` is integral off `T`, that is when `x - ext(x_T)` is
integral, and `Φ₀(x) = 0` otherwise. For a skew `b ∈ E_T` and a self-adjoint `z ∈ 𝔸_f` with
`(-ϖz)_T` integral, the integral of `Φ₀(x) ψ_f(ζ (x*x - β) / 2)` at the frequency `ζ = -b/ϖ + z`
is the Gauss sum `∫_{w ∈ Ô^κ} ψ_f(z (w*w - β^T) / 2) dw`, with `β^T = β - ext(β_T)`, times
`∫_y Ψ(y) ψ_T(τ (b + (-ϖz)_T) (y*y - β_T)) dy`. -/
theorem integral_indicator_mul_finiteAdeleAddChar_eq_mul (hP : P.IsFinitePlace (integers S))
    (hϖ : star ϖ = -ϖ) (hϖ₀ : ϖ ≠ 0)
    (hψ : ∀ x, P.ψ x = finiteAdeleAddChar E (-extendByZero S x * algebraMap E _ ϖ⁻¹))
    (μ : Measure 𝔸ᶠ[E]) [μ.IsAddHaarMeasure] {κ : Type*} [Fintype κ]
    (Ψ : (κ → CompletionsAt E S) → ℂ) {β : 𝔸ᶠ[E]} (hβ : star β = β) {b : CompletionsAt E S}
    (hb : star b = -b) {z : selfAdjoint 𝔸ᶠ[E]}
    (hzT : restrict S (-algebraMap E _ ϖ * z) ∈ integers S) :
    ∫ x, {x : κ → 𝔸ᶠ[E] | ∀ i, x i - extendByZero S (restrict S (x i)) ∈
        FiniteAdeleRing.integralAdeles (𝓞 E) E}.indicator (fun x ↦ Ψ (restrict S ∘ x)) x *
        (finiteAdeleAddChar E ((2 : E)⁻¹ •
          ((-extendByZero S b * algebraMap E _ ϖ⁻¹ + z) * (star x ⬝ᵥ x - β))) : ℂ)
        ∂(Measure.pi fun _ ↦ μ) =
      adelicGaussSum E κ μ z (β - extendByZero S (restrict S β)) *
      ∫ y, Ψ y * P.ψ (P.τ * (b + restrict S (-algebraMap E _ ϖ * z)) *
        (star y ⬝ᵥ y - restrict S β)) := by
  set Ô := FiniteAdeleRing.integralAdeles (𝓞 E) E
  set L := {x : κ → 𝔸ᶠ[E] | ∀ i, x i - extendByZero S (restrict S (x i)) ∈ Ô}
  have L_meas : MeasurableSet L := by
    simp only [L, Set.ofPred_forall]
    exact MeasurableSet.iInter fun i ↦
      ((FiniteAdeleRing.isOpen_integralAdeles (𝓞 E) E).preimage (by fun_prop)).measurableSet
  have mem_Ô (a : 𝔸ᶠ[E]) :
      a ∈ Ô ↔ restrict S a ∈ integers S ∧ a - extendByZero S (restrict S a) ∈ Ô := by
    refine ⟨fun ha ↦ ⟨restrict_mem_integers ha,
      sub_mem ha (extendByZero_mem_integralAdeles_iff.2 (restrict_mem_integers ha))⟩,
      fun ⟨h₁, h₂⟩ ↦ ?_⟩
    simpa using add_mem h₂ (extendByZero_mem_integralAdeles_iff.2 h₁)
  -- `Ô^κ` is the set of vectors integral at `T` and off `T`
  have lattice_eq : Set.univ.pi (fun _ : κ ↦ (Ô : Set 𝔸ᶠ[E])) =
      (restrict S ∘ ·) ⁻¹' Set.univ.pi (fun _ ↦ (integers S : Set (CompletionsAt E S))) ∩ L := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_univ_pi,
      Function.comp_apply, SetLike.mem_coe, L]
    exact ⟨fun h ↦ ⟨fun i ↦ ((mem_Ô _).1 (h i)).1, fun i ↦ ((mem_Ô _).1 (h i)).2⟩,
      fun h i ↦ (mem_Ô _).2 ⟨h.1 i, h.2 i⟩⟩
  -- extension by zero is a section of restriction to `T`
  have h_section (y : κ → CompletionsAt E S) (x : κ → 𝔸ᶠ[E]) :
      restrict S ∘ (extendByZero S ∘ y + x) = y + restrict S ∘ x := by
    ext1 i
    simp
  have mem_L (y : κ → CompletionsAt E S) (w : κ → 𝔸ᶠ[E]) : extendByZero S ∘ y + w ∈ L ↔ w ∈ L := by
    refine forall_congr' fun i ↦ ?_
    simp only [Pi.add_apply, Function.comp_apply, map_add, restrict_extendByZero,
      add_sub_add_left_eq_sub]
  have hvol : (volume : Measure (κ → CompletionsAt E S))
      (Set.univ.pi fun _ ↦ (integers S : Set (CompletionsAt E S))) = 1 := by
    rw [volume_pi, Measure.pi_pi]
    simp [hP.volume_eq_one]
  rw [adelicGaussSum_def, lattice_eq, ← setIntegral_indicator L_meas]
  refine integral_eq_mul_of_section (ν := volume) (ι := (extendByZero S ∘ ·))
    (p := (restrict S ∘ ·)) (by fun_prop) (by fun_prop) h_section
    (MeasurableSet.univ_pi fun _ ↦ (isOpen_integers S).measurableSet) hvol fun y w hw ↦ ?_
  by_cases hw' : w ∈ L
  · rw [Set.indicator_of_mem ((mem_L y w).2 hw'), Set.indicator_of_mem hw', h_section,
      finiteAdeleAddChar_quadric_eq_mul hP hϖ hϖ₀ hψ hβ hb z.property.star_eq hzT y
        fun i ↦ hw i (Set.mem_univ i)]
    ring
  · rw [Set.indicator_of_notMem ((mem_L y w).not.2 hw'), Set.indicator_of_notMem hw', zero_mul,
      zero_mul]

/-- **The density splits at `T`.** Let `P` be a finite place structure on `E_T` with integers `O_T`
whose character is `ψ_T(x) = ψ_f(-x/ϖ)` for a purely imaginary `ϖ ≠ 0` in `E`, `x` extended by
zero. Let `μ` be a Haar measure on `𝔸_f`, `β ∈ 𝔸_f` self-adjoint and `Ψ` a function on `E_T^κ`. Let
`Φ₀(x) = Ψ(x_T)` when `x ∈ 𝔸_f^κ` is integral off `T`, that is when `x - ext(x_T)` is integral,
and `Φ₀(x) = 0` otherwise. Then the density `δ(Φ₀, β)` (`TauCeti.normDensity`) is the product
of the integral, over the self-adjoint `z` with `(-ϖz)_T` integral, of the Gauss sum
`∫_{w ∈ Ô^κ} ψ_f(z (w*w - β^T) / 2) dw` with `β^T = β - ext(β_T)`, and of the density
`∫_b ∫_y Ψ(y) ψ_T(τ b (y*y - β_T)) dy dν(b)` of `Ψ` at `β_T` at the place `P`. -/
theorem normDensity_indicator_eq_mul (hP : P.IsFinitePlace (integers S)) (hϖ : star ϖ = -ϖ)
    (hϖ₀ : ϖ ≠ 0)
    (hψ : ∀ x, P.ψ x = finiteAdeleAddChar E (-extendByZero S x * algebraMap E _ ϖ⁻¹))
    (μ : Measure 𝔸ᶠ[E]) [μ.IsAddHaarMeasure] {κ : Type*} [Fintype κ]
    (Ψ : (κ → CompletionsAt E S) → ℂ) {β : 𝔸ᶠ[E]} (hβ : star β = β) :
    normDensity E μ ({x : κ → 𝔸ᶠ[E] | ∀ i, x i - extendByZero S (restrict S (x i)) ∈
        FiniteAdeleRing.integralAdeles (𝓞 E) E}.indicator fun x ↦ Ψ (restrict S ∘ x)) β =
      (∫ z in {z : selfAdjoint 𝔸ᶠ[E] | restrict S (-algebraMap E _ ϖ * z) ∈ integers S},
        adelicGaussSum E κ μ z (β - extendByZero S (restrict S β)) ∂selfAdjointFiniteAdeleHaar E) *
      ∫ b : skewAdjoint (CompletionsAt E S), ∫ y : κ → CompletionsAt E S,
        Ψ y * P.ψ (P.τ * b * (star y ⬝ᵥ y - restrict S β)) ∂volume ∂P.ν := by
  -- the frequency: `b ↦ -b/ϖ`, extended by zero, is a section of `z ↦ (-ϖz)_T`
  have hc : star (algebraMap E 𝔸ᶠ[E] ϖ⁻¹) = -algebraMap E 𝔸ᶠ[E] ϖ⁻¹ := by
    rw [← algebraMap_star_comm, star_inv₀, hϖ, inv_neg, map_neg]
  let ι : skewAdjoint (CompletionsAt E S) → selfAdjoint 𝔸ᶠ[E] := fun b ↦
    ⟨-extendByZero S b * algebraMap E _ ϖ⁻¹, by
      rw [selfAdjoint.mem_iff, star_mul', star_neg, ← extendByZero_star,
        skewAdjoint.star_val_eq, hc, map_neg]
      ring⟩
  let p : selfAdjoint 𝔸ᶠ[E] → skewAdjoint (CompletionsAt E S) := fun z ↦
    ⟨restrict S (-algebraMap E _ ϖ * z), star_restrict_neg_mul hϖ z.property.star_eq⟩
  have h_sec (b : skewAdjoint (CompletionsAt E S)) (z : selfAdjoint 𝔸ᶠ[E]) :
      p (ι b + z) = b + p z := by
    have hc' : algebraMap E 𝔸ᶠ[E] ϖ * algebraMap E 𝔸ᶠ[E] ϖ⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hϖ₀, map_one]
    ext1
    simp only [p, ι, AddSubgroup.coe_add, mul_add, map_add]
    rw [show -algebraMap E 𝔸ᶠ[E] ϖ * (-extendByZero S b * algebraMap E _ ϖ⁻¹) =
      extendByZero S b by linear_combination extendByZero S (b : CompletionsAt E S) * hc',
      restrict_extendByZero]
  have hι : Continuous ι := .subtype_mk (by fun_prop) _
  have hp : Continuous p := .subtype_mk (by fun_prop) _
  rw [Measure.normDensity_def]
  refine integral_eq_mul_of_section (ν := P.ν) hι.measurable hp.measurable h_sec
    ((isOpen_integers S).preimage continuous_subtypeVal).measurableSet hP.ν_setOf_mem
    fun b z hz ↦ ?_
  -- the vector integral splits for each frequency
  exact integral_indicator_mul_finiteAdeleAddChar_eq_mul hP hϖ hϖ₀ hψ μ Ψ hβ
    (skewAdjoint.star_val_eq (x := b)) hz

/-- **The density at a norm is bounded by the fibre integral at `T`.** Let `P` be a finite place
structure on `E_T` with integers `O_T` whose character is `ψ_T(x) = ψ_f(-x/ϖ)` for a purely
imaginary `ϖ ≠ 0` in `E`, `x` extended by zero. Let `μ` be a Haar measure on `𝔸_f`, `|κ| ≥ 2` with
`2 (k + 1) ≤ |κ|`, `Ψ ≥ 0` continuous with compact support on `E_T^κ`, `β ∈ 𝔸_f` self-adjoint and
`t ∈ E_T` skew with `δ⁻¹ t = β_T`. Let `Φ₀(x) = Ψ(x_T)` when `x ∈ 𝔸_f^κ` is integral off `T`, that
is when `x - ext(x_T)` is integral, and `Φ₀(x) = 0` otherwise. Then
`|δ(Φ₀, β)| ≤ ζ_Ô(k) · μ(Ô)^|κ| · ∫ Ψ dμ_t`, with the norm fibre measure `μ_t` of `E_T^κ`. -/
theorem enorm_normDensity_indicator_le (hP : P.IsFinitePlace (integers S)) (hϖ : star ϖ = -ϖ)
    (hϖ₀ : ϖ ≠ 0)
    (hψ : ∀ x, P.ψ x = finiteAdeleAddChar E (-extendByZero S x * algebraMap E _ ϖ⁻¹))
    (μ : Measure 𝔸ᶠ[E]) [μ.IsAddHaarMeasure] {κ : Type*} [Fintype κ] [DecidableEq κ]
    (hκ : 2 ≤ Fintype.card κ) {k : ℕ} (hk : 2 * (k + 1) ≤ Fintype.card κ)
    (Ψ : C_c(κ → CompletionsAt E S, ℝ≥0)) {β : 𝔸ᶠ[E]} (hβ : star β = β)
    {t : skewAdjoint (CompletionsAt E S)} (ht : ↑P.δ⁻¹ * t = restrict S β) :
    ‖normDensity E μ ({x : κ → 𝔸ᶠ[E] | ∀ i, x i - extendByZero S (restrict S (x i)) ∈
        FiniteAdeleRing.integralAdeles (𝓞 E) E}.indicator
          fun x ↦ ((Ψ (restrict S ∘ x) : ℝ) : ℂ)) β‖ₑ ≤
      Module.submoduleZeta (FiniteAdeleRing.integralAdeles (𝓞 E) E)
          (FiniteAdeleRing.integralAdeles (𝓞 E) E) k *
        μ (FiniteAdeleRing.integralAdeles (𝓞 E) E) ^ Fintype.card κ *
        ∫⁻ y, Ψ y ∂P.normFiberMeasure κ t := by
  rw [normDensity_indicator_eq_mul hP hϖ hϖ₀ hψ μ (fun y ↦ ((Ψ y : ℝ) : ℂ)) hβ, eNorm_mul]
  gcongr
  · -- off `T`: the integral of the Gauss sums of `Ô^κ`
    grw [eNorm_integral_le_lintegral_eNorm, setLIntegral_le_lintegral]
    exact lintegral_enorm_adelicGaussSum_le_submoduleZeta μ _ hk
  · -- at `T`: the density of `Ψ` at the place
    obtain ⟨c, -, hc⟩ := hP.exists_star_mul_self_eq_neg_one
    simpa only [one_mulVec, ht] using
      (P.isDisintegration_normFiberMeasure (κ := κ) hκ hc).enorm_integral_integral_mul_ψ_le hP
        (ψ_add_star_eq_one hϖ hψ) isHermitian_one Ψ t

/-- **The density at a norm is at most `1 + 2^(-u)` times the fibre integral at `T`.** In the
situation of `enorm_normDensity_indicator_le`, if `[E : ℚ] ≤ 2^v` and `2 (u + v + 5) ≤ |κ|`, then
`|δ(Φ₀, β)| ≤ (1 + 2^(-u)) · μ(Ô)^|κ| · ∫ Ψ dμ_t`, as `ζ_Ô(u + v + 4) ≤ 1 + 2^(-u)`
(`TauCeti.submoduleZeta_integralAdeles_pow_le`). -/
theorem enorm_normDensity_indicator_le_one_add (hP : P.IsFinitePlace (integers S))
    (hϖ : star ϖ = -ϖ) (hϖ₀ : ϖ ≠ 0)
    (hψ : ∀ x, P.ψ x = finiteAdeleAddChar E (-extendByZero S x * algebraMap E _ ϖ⁻¹))
    (μ : Measure 𝔸ᶠ[E]) [μ.IsAddHaarMeasure] {κ : Type*} [Fintype κ] [DecidableEq κ]
    {u v : ℕ} (hE : Module.finrank ℚ E ≤ 2 ^ v) (hκ : 2 * (u + v + 5) ≤ Fintype.card κ)
    (Ψ : C_c(κ → CompletionsAt E S, ℝ≥0)) {β : 𝔸ᶠ[E]} (hβ : star β = β)
    {t : skewAdjoint (CompletionsAt E S)} (ht : ↑P.δ⁻¹ * t = restrict S β) :
    ‖normDensity E μ ({x : κ → 𝔸ᶠ[E] | ∀ i, x i - extendByZero S (restrict S (x i)) ∈
        FiniteAdeleRing.integralAdeles (𝓞 E) E}.indicator
          fun x ↦ ((Ψ (restrict S ∘ x) : ℝ) : ℂ)) β‖ₑ ≤
      (1 + 2⁻¹ ^ u) * μ (FiniteAdeleRing.integralAdeles (𝓞 E) E) ^ Fintype.card κ *
        ∫⁻ y, Ψ y ∂P.normFiberMeasure κ t := by
  grw [enorm_normDensity_indicator_le hP hϖ hϖ₀ hψ μ (by omega) (k := u + v + 4) hκ Ψ hβ ht]
  gcongr
  simpa using submoduleZeta_integralAdeles_pow_le (E := E) (n := 1) (u := u) (by simpa using hE)

end Place

end NumberField.IsCMField.CompletionsAt
