/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Intertwining
public import TauCeti.NumberTheory.AlgebraicWeight.Sigma0
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.DeterminantTwist

/-!
# The algebraic coefficient modules inside the unit Tate algebra

Let `R` be a complete ultrametric normed commutative ring with `‖1‖ = 1` and `n : Fin k → ℕ`. The
algebraic coefficient module `L_n(R)` (`TauCeti.algWeightModule`), the polynomials of degree at
most `n i` in each `z_i`, lies in the unit Tate algebra `R⟨z₁, …, z_k⟩`, and the inclusion
`TauCeti.algWeightToRestricted` is injective.

A tuple of matrices `γ_i = !![a_i, b_i; c_i, d_i]` with `‖a_i‖, ‖b_i‖ ≤ 1`, `‖c_i‖ < 1` and `d_i` a
multiplicative unit of norm one (`TauCeti.MvPowerSeries.moebiusSubmonoid`) acts on `R⟨z⟩` by the
weight-`n` Möbius slash `f ↦ ∏_i (c_i z_i + d_i)^{n_i} · f((a z + b) / (c z + d))` of
`TauCeti.MvPowerSeries.moebiusAutomorphyFactor`, and on `L_n(R)` by the untwisted algebraic slash
`TauCeti.algWeightMatrixRep`. The inclusion intertwines the two
(`TauCeti.algWeightToRestricted_algWeightMatrixRep`): on a monomial `z^m` with `m ≤ n` both give
`∏_i (a_i z_i + b_i)^{m_i} (c_i z_i + d_i)^{n_i - m_i}`, because the Möbius series times its
denominator is its numerator. So the algebraic slash is the restriction of the analytic one to the
polynomials of bounded degree, and the inclusion is an intertwining map of representations of the
monoid (`TauCeti.algWeightToRestrictedIntertwiningMap`). The determinant twist is a scalar on both
sides, so for invertible matrices the weight-`(n, s)` slash `TauCeti.algWeightSlash` is the Möbius
slash multiplied by `∏_i det(γ_i)^{s_i}` (`TauCeti.algWeightToRestricted_algWeightSlash`).

For the monoid `Σ₀(I)` acting through ring homomorphisms `σ_i` (the embeddings of a local field),
the analytic weight `u ↦ ∏_i σ_i(u)^{n_i}` (`TauCeti.MvPowerSeries.AnalyticWeight.algebraic`) has
the weight-`n` Möbius factor, so its analytic slash restricts on `L_n(R)` to the algebraic slash
of the matrices `σ_i(γ)` (`TauCeti.algWeightToRestricted_algWeightMatrixRep_mapMatrix`). Twisting
both sides by `ψ(det γ)`, for a character `ψ` of the multiplicative monoid of `O`, the integral
action `TauCeti.algWeightSigma0Action` of `Σ₀(I)` on `L_n(R)` is the restriction of the slash of
the twisted analytic weight, multiplied by the nebentypus `ε(d mod I)`
(`TauCeti.algWeightToRestricted_algWeightSigma0Action`); for `ψ` the normalized determinant
character this is the analytic weight `(∏_i σ_i^{n_i}, ∏_i σ_i^{s_i})`.
This is how classical coefficient modules, and through them classical forms, sit inside the
analytic ones of `p`-adic families.

## Main definitions

* `TauCeti.algWeightToRestricted`: the inclusion `L_n(R) → R⟨z⟩`.
* `TauCeti.algWeightToRestrictedIntertwiningMap`: the same map, intertwining the untwisted algebraic
  slash with the weight-`n` Möbius slash.

## Main results

* `TauCeti.algWeightToRestricted_injective`: the inclusion is injective.
* `TauCeti.algWeightToRestricted_algWeightMatrixRep`: the inclusion intertwines the untwisted
  algebraic slash with the weight-`n` Möbius slash.
* `TauCeti.algWeightToRestricted_algWeightSlash`: the weight-`(n, s)` slash of invertible matrices
  is the Möbius slash scaled by `∏_i det(γ_i)^{s_i}`.
* `TauCeti.algWeightToRestricted_algWeightMatrixRep_mapMatrix`: the analytic slash of the
  algebraic weight restricts to the algebraic slash.
* `TauCeti.algWeightToRestricted_algWeightSigma0Action`: the twisted analytic slash of the
  algebraic weight, multiplied by the nebentypus `ε(d mod I)`, restricts to the integral action
  of `Σ₀(I)`.

## References

* K. Buzzard, *Eigenvarieties*, in *L-functions and Galois representations*, LMS Lecture Note
  Ser. 320, Cambridge University Press (2007), §§9–10.
* D. Jacobs, *Slopes of compact Hecke operators*, PhD thesis, Imperial College London (2003),
  §1.5.
-/

public section

open MvPolynomial MulOpposite TauCeti.MvPowerSeries TauCeti.Matrix
open _root_.MvPowerSeries (IsRestricted isRestricted_monomial)

namespace TauCeti

variable {R : Type*} [NormedCommRing R] [IsUltrametricDist R] {k : ℕ}

section Inclusion

variable (R) in
/-- The inclusion of the algebraic coefficient module `L_n(R)` into the unit Tate algebra
`R⟨z₁, …, z_k⟩`: a polynomial is a restricted power series. -/
noncomputable def algWeightToRestricted (n : Fin k → ℕ) :
    algWeightModule R n →ₗ[R] IsRestricted.subring (R := R) fun _ : Fin k ↦ (1 : ℝ) :=
  (polynomialToRestricted _).toLinearMap ∘ₗ (algWeightModule R n).subtype

@[simp]
theorem algWeightToRestricted_apply {n : Fin k → ℕ} (P : algWeightModule R n) :
    algWeightToRestricted R n P = polynomialToRestricted _ (P : MvPolynomial (Fin k) R) :=
  (rfl)

/-- The underlying power series of the inclusion of `P ∈ L_n(R)` is `P` itself. -/
theorem coe_algWeightToRestricted_apply {n : Fin k → ℕ} (P : algWeightModule R n) :
    (algWeightToRestricted R n P : _root_.MvPowerSeries (Fin k) R) = P := by
  rw [algWeightToRestricted_apply, coe_polynomialToRestricted]

/-- The inclusion of `L_n(R)` into the unit Tate algebra is injective. -/
theorem algWeightToRestricted_injective (n : Fin k → ℕ) :
    Function.Injective (algWeightToRestricted R n) := fun P Q h ↦
  Subtype.ext <| MvPolynomial.coe_injective _ _ <| by
    simpa only [coe_algWeightToRestricted_apply] using congrArg Subtype.val h

end Inclusion

section Moebius

variable [CompleteSpace R] [NormOneClass R] {n : Fin k → ℕ}

/-- **The algebraic slash is the restriction of the Möbius slash.** For matrices
`γ_i ∈ moebiusSubmonoid R`, the inclusion of `L_n(R)` into `R⟨z⟩` carries the untwisted algebraic
slash `P ↦ ∏_i (c_i z_i + d_i)^{n_i} P((a z + b) / (c z + d))` to the weight-`n` Möbius slash. -/
theorem algWeightToRestricted_algWeightMatrixRep (γ : Fin k → moebiusSubmonoid R)
    (P : algWeightModule R n) :
    algWeightToRestricted R n
        (algWeightMatrixRep R n (op fun i ↦ (γ i : Matrix (Fin 2) (Fin 2) R)) P) =
      (moebiusAutomorphyFactor R n).slash (op γ) (algWeightToRestricted R n P) := by
  suffices h : algWeightToRestricted R n ∘ₗ
      algWeightMatrixRep R n (op fun i ↦ (γ i : Matrix (Fin 2) (Fin 2) R)) =
      ((moebiusAutomorphyFactor R n).slash (op γ)).toLinearMap ∘ₗ algWeightToRestricted R n from
    LinearMap.congr_fun h P
  refine (basisRestrictSupport R _).ext fun m ↦ ?_
  have hm : ∀ i, (m : Fin k →₀ ℕ) i ≤ n i := m.property
  -- both sides of the monomial `z^m` are products over the variables
  simp only [LinearMap.comp_apply, basisRestrictSupport_apply, algWeightToRestricted_apply,
    coe_algWeightMatrixRep_monomial _ hm, ContinuousLinearMap.coe_coe,
    RestrictedAutomorphyFactor.slash_apply, restrictedAnalyticSubst_polynomialToRestricted,
    aeval_monomial, map_one, one_mul, Finsupp.prod_pow, moebiusAutomorphyFactor_factor,
    ← Finset.prod_mul_distrib, map_prod, map_mul, map_pow, unop_op,
    polynomialToRestricted_C_mul_X_add_C_eq_moebiusNum,
    polynomialToRestricted_C_mul_X_add_C_eq_moebiusDenom, moebiusAutomorphyFactor_subst]
  -- `d^n w^m = (w d)^m d^(n - m)`, and `w d` is the numerator `a z + b`
  exact Finset.prod_congr rfl fun i _ ↦
    (moebiusDenom_pow_mul_moebius_pow (γ i).property (hm i)).symm

variable (R n) in
/-- The inclusion of `L_n(R)` into `R⟨z⟩` as an intertwining map from the untwisted algebraic slash
of `k`-tuples of matrices in `moebiusSubmonoid R` to their weight-`n` Möbius slash. -/
noncomputable def algWeightToRestrictedIntertwiningMap :
    Representation.IntertwiningMap
      ((algWeightMatrixRep R n).comp
        (MonoidHom.op (MonoidHom.compLeft (moebiusSubmonoid R).subtype (Fin k))))
      (moebiusAutomorphyFactor R n).slashRep.toRepresentation :=
  (algWeightToRestricted R n).intertwiningMap_of_isIntertwiningMap _ _ fun γ P ↦ by
    have hγ : MonoidHom.compLeft (moebiusSubmonoid R).subtype (Fin k) γ.unop =
        fun i ↦ (γ.unop i : Matrix (Fin 2) (Fin 2) R) :=
      funext (MonoidHom.compLeft_apply _ _ γ.unop)
    simpa [hγ, ContRepresentation.toMonoidHom_apply] using
      algWeightToRestricted_algWeightMatrixRep γ.unop P

@[simp]
theorem coe_algWeightToRestrictedIntertwiningMap :
    ⇑(algWeightToRestrictedIntertwiningMap R n) = algWeightToRestricted R n :=
  (rfl)

/-- **The weight-`(n, s)` slash is the restriction of the twisted Möbius slash.** For invertible
matrices `γ_i` lying in `moebiusSubmonoid R`, the inclusion of `L_n(R)` into `R⟨z⟩` carries the
weight-`(n, s)` slash
`P ↦ ∏_i det(γ_i)^{s_i} (c_i z_i + d_i)^{n_i} P((a z + b) / (c z + d))` to the weight-`n` Möbius
slash multiplied by `∏_i det(γ_i)^{s_i}`. -/
theorem algWeightToRestricted_algWeightSlash (s : Fin k → ℤ) (γ : Fin k → GL (Fin 2) R)
    (hγ : ∀ i, (γ i : Matrix (Fin 2) (Fin 2) R) ∈ moebiusSubmonoid R) (P : algWeightModule R n) :
    algWeightToRestricted R n (algWeightSlash n s γ P) =
      ((∏ i, Matrix.GeneralLinearGroup.det (γ i) ^ s i : Rˣ) : R) •
        (moebiusAutomorphyFactor R n).slash (op fun i ↦ ⟨γ i, hγ i⟩)
          (algWeightToRestricted R n P) := by
  rw [algWeightSlash_eq_smul, LinearMap.smul_apply, map_smul]
  exact congrArg _ (algWeightToRestricted_algWeightMatrixRep (fun i ↦ ⟨γ i, hγ i⟩) P)

end Moebius

section AnalyticWeight

variable [CompleteSpace R] [NormOneClass R] {O : Type*} [CommRing O] {I : Ideal O}
  {hI : I ≤ Ring.jacobson O} {σ : Fin k → O →+* R} {r : Fin k → ℝ} [∀ i, Fact (0 < r i)]

/-- **The analytic slash of an algebraic weight restricts to the algebraic slash.** For
`γ ∈ Σ₀(I)` acting through ring homomorphisms `σ_i` into the closed unit ball, the inclusion of
`L_n(R)` into `R⟨z⟩` carries the untwisted algebraic slash of the matrices `σ_i(γ)` to the slash
of `γ` for the analytic weight `u ↦ ∏_i σ_i(u)^{n_i}`. -/
theorem algWeightToRestricted_algWeightMatrixRep_mapMatrix (n : Fin k → ℕ)
    (hσ : ∀ i x, ‖σ i x‖ ≤ 1) (hσI : ∀ i, ∀ y ∈ I, ‖σ i y‖ ≤ r i) (hr : ∀ i, r i < 1)
    (γ : sigma0Submonoid I hI) (P : algWeightModule R n) :
    algWeightToRestricted R n
        (algWeightMatrixRep R n (op fun i ↦ (σ i).mapMatrix (γ : Matrix (Fin 2) (Fin 2) O)) P) =
      ((AnalyticWeight.algebraic σ r n).automorphyFactor hσ hσI hr).slash (op γ)
        (algWeightToRestricted R n P) := by
  rw [AnalyticWeight.automorphyFactor_algebraic, RestrictedAutomorphyFactor.comp_slash,
    ← algWeightToRestricted_algWeightMatrixRep]
  simp only [coe_sigma0ToMoebius_apply]

/-- **The integral action is the restriction of the twisted analytic slash.** For `γ ∈ Σ₀(I)` and
a character `ψ` of the multiplicative monoid of `O`, the inclusion of `L_n(R)` into `R⟨z⟩` carries
the integral action of `γ` with determinant character `ψ` and nebentypus `ε` to the slash of `γ`
for the analytic weight `u ↦ ∏_i σ_i(u)^{n_i}` twisted by `ψ(det γ)`, multiplied by
`ε(d mod I)`. For `ψ` the normalized determinant character `TauCeti.algWeightNormalizedChar`,
this is the slash of the analytic weight `(∏_i σ_i^{n_i}, ∏_i σ_i^{s_i})`. -/
theorem algWeightToRestricted_algWeightSigma0Action (n : Fin k → ℕ) (ψ : O →* R)
    (ε : (O ⧸ I)ˣ →* Rˣ) (hσ : ∀ i x, ‖σ i x‖ ≤ 1) (hσI : ∀ i, ∀ y ∈ I, ‖σ i y‖ ≤ r i)
    (hr : ∀ i, r i < 1) (γ : sigma0Submonoid I hI) (P : algWeightModule R n) :
    algWeightToRestricted R n (algWeightSigma0Action n σ ψ ε (op γ) P) =
      (ε (sigma0LowerRightChar I hI γ) : R) •
        ((AnalyticWeight.algebraic σ r n).twistedAutomorphyFactor hσ hσI hr ψ).slash (op γ)
          (algWeightToRestricted R n P) := by
  rw [algWeightSigma0Action_op, LinearMap.smul_apply, map_smul,
    algWeightToRestricted_algWeightMatrixRep_mapMatrix n hσ hσI hr,
    AnalyticWeight.twistedAutomorphyFactor_slash_apply, smul_smul, mul_comm]

end AnalyticWeight

end TauCeti
