/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Sigma0.Basic
public import TauCeti.NumberTheory.AlgebraicWeight.CoefficientModule
public import TauCeti.RingTheory.DiscreteValuationRing.NormalizedChar

/-!
# The integral action of `Σ₀(I)` on the algebraic coefficient modules

Let `O` be a commutative ring (the integers `𝒪_v` of a local field), `I` an ideal of `O` inside
its Jacobson radical, `R` a commutative semiring and `σ_i : O →+* R`, `i : ι`, ring homomorphisms
(the embeddings of `𝒪_v` into the integers of a coefficient field, followed by the structure map
of an algebra over them). The matrices of the monoid `Σ₀(I)` (`TauCeti.Matrix.sigma0Submonoid`)
have integral entries but in general not unit determinants, so they do not act on the algebraic
coefficient module `L_n(R)` (`TauCeti.algWeightModule`) by the weight-`(n, s)` slash
`TauCeti.algWeightSlash`: the factor `∏_i σ_i(det γ)^{s_i}` need not exist in `R` when some
`s_i` is negative. Instead, for a character `ψ` of the multiplicative monoid of `O` and a
nebentypus `ε : (O ⧸ I)ˣ →* Rˣ`, the formula

`P ∣ γ = ψ(det γ) ε(d mod I) ∏_i (σ_i(c) z_i + σ_i(d))^{n_i} · P(w)`,
`w_i = (σ_i(a) z_i + σ_i(b)) / (σ_i(c) z_i + σ_i(d))`,

is a right action of `Σ₀(I)` on `L_n(R)` (`TauCeti.algWeightSigma0Action`). It is a right action
because the untwisted slash `TauCeti.algWeightMatrixRep` is one, `ψ ∘ det` is multiplicative, and
the lower right entry is multiplicative modulo `I` on `Σ₀(I)`
(`TauCeti.Matrix.sigma0LowerRightChar`).

The determinant character used for integral coefficients is the **normalized** one. For a discrete
valuation ring `O` with uniformizer `ϖ` and integers `s_i`, the algebraic determinant character
`ν_alg(x) = ∏_i σ_i(x)^{s_i}` is in general only defined on the units of `O`
(`TauCeti.algWeightUnitsChar`), and its normalized extension `ν(u ϖ^e) = ν_alg(u)`
(`TauCeti.algWeightNormDetChar`, an instance of `IsDiscreteValuationRing.normalizedChar`) is
defined on all of `O`, with values in `R` for every sign of the `s_i`. The two conventions are
compared as follows:

* on `γ ∈ Σ₀(I)` with unit determinant (the level `K₀(I)`), the normalized action is the
  weight-`(n, s)` slash of the matrices `σ_i(γ)`, times the nebentypus
  (`TauCeti.algWeightSigma0Action_algWeightNormDetChar_eq_smul_algWeightSlash`);
* on `γ` with `ord(det γ) = e`, whenever the matrices `σ_i(γ)` are invertible over `R` and the
  `σ_i(ϖ)` are units, the weight-`(n, s)` slash is `ν_alg(ϖ)^e` times the normalized action
  (`TauCeti.smul_algWeightSlash_eq_pow_smul_algWeightSigma0Action`), a scalar depending only on
  the valuation of the determinant;
* replacing `ϖ` by `v ϖ`, for a unit `v`, multiplies the normalized action of such a `γ` by
  `ν_alg(v)^e` (`TauCeti.algWeightSigma0Action_algWeightNormDetChar_eq_pow_smul`);
* an element of determinant `ϖ^e`, such as the coset representatives `!![ϖ, 0; c, 1]` of the
  operator `U_v`, acts by the untwisted slash times the nebentypus
  (`TauCeti.algWeightSigma0Action_algWeightNormDetChar_of_det_eq_pow`).

Over a complete ultrametric normed ring, the inclusion of `L_n(R)` into the unit Tate algebra
carries this action to the slash of the corresponding analytic weight, twisted by `ψ(det γ)`; see
`TauCeti.algWeightToRestricted_algWeightSigma0Action`.

For instance, with one embedding, `n = 0` and `s = -1`, the matrix `diag(ϖ, 1)` would act by
`σ(ϖ)⁻¹` in the algebraic convention, which is not integral, while it acts by `1` in the normalized
one.

## Main definitions

* `TauCeti.algWeightSigma0Action n σ ψ ε`: the right action of `Σ₀(I)` on `L_n(R)` twisted by
  `ψ(det γ) ε(d mod I)`.
* `TauCeti.algWeightUnitsChar σ s`: the character `u ↦ ∏_i σ_i(u)^{s_i}` of `Oˣ`.
* `TauCeti.algWeightNormDetChar hϖ σ s`: its normalized extension to `O`, sending `ϖ` to `1`.

## Main results

* `TauCeti.algWeightSigma0Action_op_mul`: the action is a right action.
* `TauCeti.coe_algWeightSigma0Action_monomial`: the action on a monomial.
* `TauCeti.algWeightSigma0Action_of_mem_sigma1Submonoid`: the nebentypus is invisible on `Σ₁(I)`.
* `TauCeti.algWeightSigma0Action_scalar`,
  `TauCeti.algWeightSigma0Action_algWeightNormDetChar_scalar`: a scalar `u I` acts by
  `ψ(u)² ε(u) ∏_i σ_i(u)^{n_i}`, that is by `ε(u) ∏_i σ_i(u)^{n_i + 2 s_i}` in the normalized
  convention.
* `TauCeti.mapRestrictSupport_algWeightSigma0Action`: compatibility with change of coefficients.
* The comparisons with the weight-`(n, s)` slash listed above.

## References

* K. Buzzard, *Eigenvarieties*, in *L-functions and Galois representations*, LMS Lecture Note
  Ser. 320, Cambridge University Press (2007), §§9–10.
* D. Jacobs, *Slopes of compact Hecke operators*, PhD thesis, Imperial College London (2003),
  §1.5.
-/

public section

open MvPolynomial MulOpposite TauCeti.Matrix IsDiscreteValuationRing

namespace TauCeti

variable {ι O R : Type*} [CommRing O] {I : Ideal O} {hI : I ≤ Ring.jacobson O}

section Action

variable [CommSemiring R] [Fintype ι] [DecidableEq ι]

variable (n : ι → ℕ) (σ : ι → O →+* R) (ψ : O →* R) (ε : (O ⧸ I)ˣ →* Rˣ)

/-- **The integral action of `Σ₀(I)` on `L_n(R)`.** For ring homomorphisms `σ_i : O →+* R`, a
character `ψ` of the multiplicative monoid of `O` and a nebentypus `ε : (O ⧸ I)ˣ →* Rˣ`, the right
action of `γ = !![a, b; c, d] ∈ Σ₀(I)` by
`P ↦ ψ(det γ) ε(d mod I) ∏_i (σ_i(c) z_i + σ_i(d))^{n_i} P(w)` with
`w_i = (σ_i(a) z_i + σ_i(b)) / (σ_i(c) z_i + σ_i(d))`, the untwisted slash of the matrices
`σ_i(γ)` scaled by `ψ(det γ) ε(d mod I)`. For integral coefficients `ψ` is the normalized
determinant character `TauCeti.algWeightNormDetChar`. -/
noncomputable def algWeightSigma0Action :
    Representation R (sigma0Submonoid I hI)ᵐᵒᵖ (algWeightModule R n) where
  toFun γ := (ψ (γ.unop : Matrix (Fin 2) (Fin 2) O).det * ε (sigma0LowerRightChar I hI γ.unop)) •
    algWeightMatrixRep R n (op fun i ↦ (σ i).mapMatrix (γ.unop : Matrix (Fin 2) (Fin 2) O))
  map_one' := by simp [← Pi.one_def]
  map_mul' γ δ := by
    have h : algWeightMatrixRep R n
        (op fun i ↦ (σ i).mapMatrix ((γ * δ).unop : Matrix (Fin 2) (Fin 2) O)) =
          algWeightMatrixRep R n (op fun i ↦ (σ i).mapMatrix (γ.unop : Matrix (Fin 2) (Fin 2) O)) ∘ₗ
            algWeightMatrixRep R n
              (op fun i ↦ (σ i).mapMatrix (δ.unop : Matrix (Fin 2) (Fin 2) O)) := by
      rw [← Module.End.mul_eq_comp, ← map_mul, ← op_mul]
      congr 2
      funext i
      simp
    simp only [Module.End.mul_eq_comp, LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, h]
    congr 1
    simp only [unop_mul, Submonoid.coe_mul, Matrix.det_mul, map_mul, Units.val_mul]
    ring

/-- The action of `γ` is the untwisted slash of the matrices `σ_i(γ)`, scaled by
`ψ(det γ) ε(d mod I)`. -/
theorem algWeightSigma0Action_op (γ : sigma0Submonoid I hI) :
    algWeightSigma0Action n σ ψ ε (op γ) =
      (ψ (γ : Matrix (Fin 2) (Fin 2) O).det * ε (sigma0LowerRightChar I hI γ)) •
        algWeightMatrixRep R n (op fun i ↦ (σ i).mapMatrix (γ : Matrix (Fin 2) (Fin 2) O)) :=
  (rfl)

/-- **The integral action is a right action**: `γ δ` acts by the action of `γ` followed by that of
`δ`. -/
theorem algWeightSigma0Action_op_mul (γ δ : sigma0Submonoid I hI) :
    algWeightSigma0Action n σ ψ ε (op (γ * δ)) =
      algWeightSigma0Action n σ ψ ε (op δ) ∘ₗ algWeightSigma0Action n σ ψ ε (op γ) := by
  rw [op_mul, map_mul, Module.End.mul_eq_comp]

/-- **The integral action of a monomial.** For `m ≤ n` and `γ = !![a, b; c, d] ∈ Σ₀(I)`,
`z^m ∣ γ = ψ(det γ) ε(d mod I) ∏_i (σ_i(a) z_i + σ_i(b))^{m_i} (σ_i(c) z_i + σ_i(d))^{n_i - m_i}`.
-/
theorem coe_algWeightSigma0Action_monomial (γ : sigma0Submonoid I hI) {m : ι →₀ ℕ}
    (hm : ∀ i, m i ≤ n i) :
    (algWeightSigma0Action n σ ψ ε (op γ) ⟨monomial m 1, by simp [hm]⟩ : MvPolynomial ι R) =
      (ψ (γ : Matrix (Fin 2) (Fin 2) O).det * ε (sigma0LowerRightChar I hI γ)) •
        ∏ i, (C (σ i ((γ : Matrix (Fin 2) (Fin 2) O) 0 0)) * X i +
            C (σ i ((γ : Matrix (Fin 2) (Fin 2) O) 0 1))) ^ m i *
          (C (σ i ((γ : Matrix (Fin 2) (Fin 2) O) 1 0)) * X i +
            C (σ i ((γ : Matrix (Fin 2) (Fin 2) O) 1 1))) ^ (n i - m i) := by
  rw [algWeightSigma0Action_op, LinearMap.smul_apply, Submodule.coe_smul,
    coe_algWeightMatrixRep_monomial _ hm]
  simp

/-- **The nebentypus is invisible on `Σ₁(I)`**: on matrices with `d ≡ 1 mod I`, the action twisted
by `ε` is the action with trivial nebentypus. -/
theorem algWeightSigma0Action_of_mem_sigma1Submonoid {γ : sigma0Submonoid I hI}
    (hγ : (γ : Matrix (Fin 2) (Fin 2) O) ∈ sigma1Submonoid I) :
    algWeightSigma0Action n σ ψ ε (op γ) = algWeightSigma0Action n σ ψ 1 (op γ) := by
  rw [algWeightSigma0Action_op, algWeightSigma0Action_op, sigma0LowerRightChar_eq_one_iff.mpr hγ,
    map_one, one_apply]

/-- **Scalars.** A scalar matrix `u I` of `Σ₀(I)`, for a unit `u`, acts on `L_n(R)` by
`ψ(u)² ε(u mod I) ∏_i σ_i(u)^{n_i}`. -/
theorem algWeightSigma0Action_scalar {γ : sigma0Submonoid I hI} {u : Oˣ}
    (hγ : (γ : Matrix (Fin 2) (Fin 2) O) = Matrix.scalar (Fin 2) (u : O)) :
    algWeightSigma0Action n σ ψ ε (op γ) =
      (ψ u ^ 2 * ε (Units.map (Ideal.Quotient.mk I : O →* O ⧸ I) u) * ∏ i, σ i u ^ n i) •
        LinearMap.id := by
  have hε : sigma0LowerRightChar I hI γ = Units.map (Ideal.Quotient.mk I : O →* O ⧸ I) u :=
    Units.ext <| by simp [hγ]
  have hσ : (fun i ↦ (σ i).mapMatrix (γ : Matrix (Fin 2) (Fin 2) O)) =
      fun i ↦ Matrix.scalar (Fin 2) (σ i u) := by
    simp [hγ]
  rw [algWeightSigma0Action_op, hσ, algWeightMatrixRep_scalar, smul_smul, hε, hγ,
    Matrix.det_fin_two]
  simp [sq]

/-- **Change of coefficients.** For a ring map `f : R →+* R'`, changing the coefficients of the
action of `γ` along `f` gives the action of `γ` through the composites `f ∘ σ_i`, `f ∘ ψ` and
`f ∘ ε`. -/
theorem mapRestrictSupport_algWeightSigma0Action {R' : Type*} [CommSemiring R'] (f : R →+* R')
    (γ : sigma0Submonoid I hI) (P : algWeightModule R n) :
    mapRestrictSupport _ f (algWeightSigma0Action n σ ψ ε (op γ) P) =
      algWeightSigma0Action n (fun i ↦ f.comp (σ i)) ((f : R →* R').comp ψ)
        ((Units.map (f : R →* R')).comp ε) (op γ) (mapRestrictSupport _ f P) := by
  rw [algWeightSigma0Action_op, algWeightSigma0Action_op, LinearMap.smul_apply, map_smulₛₗ,
    mapRestrictSupport_algWeightMatrixRep]
  simp [Matrix.map_map]

end Action

section NormalizedChar

/-- The **algebraic determinant character** `u ↦ ∏_i σ_i(u)^{s_i}` of the units of `O`, for ring
homomorphisms `σ_i : O →+* R` and integers `s_i` of either sign. -/
noncomputable def algWeightUnitsChar [CommSemiring R] [Fintype ι] (σ : ι → O →+* R) (s : ι → ℤ) :
    Oˣ →* Rˣ :=
  ∏ i, Units.map (σ i : O →* R) ^ s i

@[simp]
theorem algWeightUnitsChar_apply [CommSemiring R] [Fintype ι] (σ : ι → O →+* R) (s : ι → ℤ)
    (u : Oˣ) : algWeightUnitsChar σ s u = ∏ i, Units.map (σ i : O →* R) u ^ s i := by
  simp [algWeightUnitsChar]

variable [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O} (hϖ : Irreducible ϖ)

/-- The **normalized determinant character** of an algebraic weight: the extension
`ν(u ϖ^e) = ∏_i σ_i(u)^{s_i}` of `TauCeti.algWeightUnitsChar σ s` to `O` that sends the
uniformizer `ϖ` to `1` (`IsDiscreteValuationRing.normalizedChar`). Unlike `∏_i σ_i(x)^{s_i}`, it
takes values in `R` for every sign of the `s_i`, and its values away from `0` are units. -/
noncomputable def algWeightNormDetChar [CommSemiring R] [Fintype ι] (σ : ι → O →+* R) (s : ι → ℤ) :
    O →*₀ R :=
  normalizedChar hϖ ((Units.coeHom R).comp (algWeightUnitsChar σ s))

variable [CommSemiring R] [Fintype ι] (σ : ι → O →+* R) (s : ι → ℤ)

/-- The normalized determinant character at `u ϖ^e` is `∏_i σ_i(u)^{s_i}`. -/
theorem algWeightNormDetChar_unit_mul_pow (u : Oˣ) (e : ℕ) :
    algWeightNormDetChar hϖ σ s (u * ϖ ^ e) = (algWeightUnitsChar σ s u : R) :=
  normalizedChar_unit_mul_pow hϖ _ u e

/-- The normalized determinant character extends `TauCeti.algWeightUnitsChar σ s`. -/
@[simp]
theorem algWeightNormDetChar_units (u : Oˣ) :
    algWeightNormDetChar hϖ σ s u = (algWeightUnitsChar σ s u : R) :=
  normalizedChar_units hϖ _ u

/-- The normalized determinant character sends the uniformizer to `1`. -/
@[simp]
theorem algWeightNormDetChar_uniformizer : algWeightNormDetChar hϖ σ s ϖ = 1 :=
  normalizedChar_uniformizer hϖ _

variable [DecidableEq ι] (n : ι → ℕ) (ε : (O ⧸ I)ˣ →* Rˣ)

/-- **Normalized scalars.** A scalar matrix `u I` of `Σ₀(I)`, for a unit `u`, acts in the
normalized convention by `ε(u mod I) ∏_i σ_i(u)^{n_i + 2 s_i}`. -/
theorem algWeightSigma0Action_algWeightNormDetChar_scalar {γ : sigma0Submonoid I hI} {u : Oˣ}
    (hγ : (γ : Matrix (Fin 2) (Fin 2) O) = Matrix.scalar (Fin 2) (u : O)) :
    algWeightSigma0Action n σ (algWeightNormDetChar hϖ σ s) ε (op γ) =
      ((ε (Units.map (Ideal.Quotient.mk I : O →* O ⧸ I) u) *
          ∏ i, Units.map (σ i : O →* R) u ^ ((n i : ℤ) + 2 * s i) : Rˣ) : R) •
        LinearMap.id := by
  rw [algWeightSigma0Action_scalar _ _ _ _ hγ]
  congr 1
  have key (i : ι) : (Units.map (σ i : O →* R) u ^ s i) ^ 2 * Units.map (σ i : O →* R) u ^ n i =
      Units.map (σ i : O →* R) u ^ ((n i : ℤ) + 2 * s i) := by
    rw [← zpow_natCast (_ ^ s i), ← zpow_mul, ← zpow_natCast, ← zpow_add]
    congr 1
    push_cast
    ring
  simp only [MonoidHom.coe_ofClass, algWeightNormDetChar_units, algWeightUnitsChar_apply,
    Units.val_mul, Units.coe_prod, ← key, Finset.prod_mul_distrib, Finset.prod_pow,
    Units.val_pow_eq_pow_val, Units.coe_map]
  ring

/-- **Change of uniformizer.** Replacing the uniformizer `ϖ` by `v ϖ`, for a unit `v`, multiplies
the normalized action of an element `γ` with `ord(det γ) = e` by `∏_i σ_i(v)^{e s_i}`. -/
theorem algWeightSigma0Action_algWeightNormDetChar_eq_pow_smul (v : Oˣ) (γ : sigma0Submonoid I hI)
    {e : ℕ} (he : addVal O (γ : Matrix (Fin 2) (Fin 2) O).det = e) :
    algWeightSigma0Action n σ (algWeightNormDetChar hϖ σ s) ε (op γ) =
      (algWeightUnitsChar σ s v : R) ^ e • algWeightSigma0Action n σ
        (algWeightNormDetChar ((irreducible_units_mul v).mpr hϖ) σ s) ε (op γ) := by
  rw [algWeightSigma0Action_op, algWeightSigma0Action_op, smul_smul, MonoidHom.coe_ofClass,
    MonoidHom.coe_ofClass, algWeightNormDetChar, algWeightNormDetChar,
    normalizedChar_eq_pow_mul_normalizedChar hϖ _ v he, mul_assoc, MonoidHom.comp_apply,
    Units.coeHom_apply]

/-- **Elements of determinant `ϖ^e`** act in the normalized convention by the untwisted slash of
the matrices `σ_i(γ)`, multiplied by the nebentypus. This applies to the coset representatives
`!![ϖ, 0; c, 1]` of the operator `U_v` and to the charts `!![ϖ, x; 0, 1]`. -/
theorem algWeightSigma0Action_algWeightNormDetChar_of_det_eq_pow {γ : sigma0Submonoid I hI} {e : ℕ}
    (hγ : (γ : Matrix (Fin 2) (Fin 2) O).det = ϖ ^ e) :
    algWeightSigma0Action n σ (algWeightNormDetChar hϖ σ s) ε (op γ) =
      (ε (sigma0LowerRightChar I hI γ) : R) •
        algWeightMatrixRep R n (op fun i ↦ (σ i).mapMatrix (γ : Matrix (Fin 2) (Fin 2) O)) := by
  have h := algWeightNormDetChar_unit_mul_pow hϖ σ s 1 e
  rw [Units.val_one, one_mul, map_one, Units.val_one] at h
  rw [algWeightSigma0Action_op, MonoidHom.coe_ofClass, hγ, h, one_mul]

end NormalizedChar

section Slash

/-! ### Comparison with the weight-`(n, s)` slash -/

variable [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O} (hϖ : Irreducible ϖ) [CommRing R]
  [Fintype ι] [DecidableEq ι] (σ : ι → O →+* R) (s : ι → ℤ) (n : ι → ℕ) (ε : (O ⧸ I)ˣ →* Rˣ)

/-- **The normalized action on level units is the weight-`(n, s)` slash.** For an invertible
matrix `g` in `Σ₀(I)` (an element of the level `K₀(I)`), the normalized action of `g` is the
weight-`(n, s)` slash of the matrices `σ_i(g)`, multiplied by the nebentypus of its lower right
entry. -/
theorem algWeightSigma0Action_algWeightNormDetChar_eq_smul_algWeightSlash (g : GL (Fin 2) O)
    (hg : (g : Matrix (Fin 2) (Fin 2) O) ∈ sigma0Submonoid I hI) :
    algWeightSigma0Action n σ (algWeightNormDetChar hϖ σ s) ε (op ⟨g, hg⟩) =
      (ε (sigma0LowerRightChar I hI ⟨g, hg⟩) : R) •
        algWeightSlash n s (fun i ↦ Matrix.GeneralLinearGroup.map (σ i) g) := by
  rw [algWeightSigma0Action_op, algWeightSlash_eq_smul, smul_smul, mul_comm]
  congr 2
  rw [MonoidHom.coe_ofClass, ← Matrix.GeneralLinearGroup.val_det_apply,
    algWeightNormDetChar_units, algWeightUnitsChar_apply]
  simp [Matrix.GeneralLinearGroup.map_det]

/-- **Comparison of the algebraic and normalized conventions.** Let `γ ∈ Σ₀(I)` have
`ord(det γ) = e`, let the matrices `σ_i(γ)` be invertible over `R` (as `g_i`), and let the
`σ_i(ϖ)` be units `π_i` of `R`. Then the weight-`(n, s)` slash of `g`, twisted by the nebentypus,
is `(∏_i π_i^{s_i})^e` times the normalized action of `γ`. -/
theorem smul_algWeightSlash_eq_pow_smul_algWeightSigma0Action (π : ι → Rˣ)
    (hπ : ∀ i, (π i : R) = σ i ϖ) (γ : sigma0Submonoid I hI) {e : ℕ}
    (he : addVal O (γ : Matrix (Fin 2) (Fin 2) O).det = e) (g : ι → GL (Fin 2) R)
    (hg : ∀ i, (g i : Matrix (Fin 2) (Fin 2) R) = (σ i).mapMatrix γ) :
    (ε (sigma0LowerRightChar I hI γ) : R) • algWeightSlash n s g =
      ((∏ i, π i ^ s i : Rˣ) : R) ^ e •
        algWeightSigma0Action n σ (algWeightNormDetChar hϖ σ s) ε (op γ) := by
  -- write `det γ = u ϖ^e`
  have h0 : (γ : Matrix (Fin 2) (Fin 2) O).det ≠ 0 := by
    rintro h
    simp [h] at he
  obtain ⟨e', u, hu⟩ := eq_unit_mul_pow_irreducible h0 hϖ
  obtain rfl : e' = e := by
    rw [hu, addVal_def' u hϖ] at he
    exact_mod_cast he
  -- then `det g_i = σ_i(u) π_i^e`
  have hdet (i : ι) : Matrix.GeneralLinearGroup.det (g i) =
      Units.map (σ i : O →* R) u * π i ^ e' := Units.ext <| by
    rw [Matrix.GeneralLinearGroup.val_det_apply, hg i, ← RingHom.map_det, hu]
    simp [hπ]
  rw [algWeightSlash_eq_smul, algWeightSigma0Action_op, smul_smul, smul_smul,
    show (fun i ↦ (g i : Matrix (Fin 2) (Fin 2) R)) = fun i ↦ (σ i).mapMatrix γ from funext hg]
  congr 1
  rw [MonoidHom.coe_ofClass, hu, algWeightNormDetChar_unit_mul_pow, algWeightUnitsChar_apply]
  simp only [hdet, mul_zpow, Finset.prod_mul_distrib, Units.val_mul, Units.coe_prod]
  rw [← Finset.prod_pow]
  simp only [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, mul_comm (e' : ℤ)]
  ring

end Slash

/-! ### Integrality of the normalized convention

With one embedding, `n = 0` and `s = -1`, the algebraic convention would multiply the constant `1`
by `σ(det diag(ϖ, 1))⁻¹ = σ(ϖ)⁻¹`, which need not lie in `R`; the normalized action fixes it. -/

example [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O} (hϖ : Irreducible ϖ) [CommRing R]
    (σ : Fin 1 → O →+* R) :
    (algWeightSigma0Action (fun _ ↦ 0) σ (algWeightNormDetChar hϖ σ fun _ ↦ -1) 1
        (op ⟨!![ϖ, 0; 0, 1], by simp⟩ : (sigma0Submonoid I hI)ᵐᵒᵖ)
        ⟨monomial 0 1, monomial_mem_algWeightModule.mpr (.inl fun _ ↦ le_rfl)⟩ :
          MvPolynomial (Fin 1) R) = 1 := by
  rw [coe_algWeightSigma0Action_monomial _ _ _ _ _ (by simp)]
  simp [Matrix.det_fin_two_of]

end TauCeti
