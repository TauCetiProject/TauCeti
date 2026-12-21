/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Hom.Line
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Scalar
import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.GaloisAction
import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Splitting.Twist
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Galois.Invariance

/-!
# Theta values along a line, and Poisson's formula in an idele variable

Let `A` split a framed hermitian space `S′` over `S` along `p` and `X` split `T′` over `T` along
`q`, and let `λ₊(α)` and `λ₋(α)` be the terms along the line at the adelic `q × p` matrices `α`
(`TauCeti.IsotropicSplitting.lineTerm`, `TauCeti.IsotropicSplitting.dualLineTerm`), maps from the
data of `Hom(S′, T′)` to those of `Hom(S, T)`. Poisson's formula says that their theta values have
the same sum over the rational matrices. Applied to the translates of a datum `f` by Levi elements
`m_A(u, g)` and `m_X(v, h)`, it becomes a formula with parameters: with
`ϑ±(α) = θ₀(ω_{a,b}(g, h) λ±(α) f)`,

  `|det u|^{|q|} ∑_ξ ϑ₊(v⁻¹ ξ u) = |det v|^{|p|} ∑_ξ ϑ₋(v* ξ (u⁻¹)*)`,

for all characters `a`, `b` of `U(1)`. For one hyperbolic plane on each side, `p = q = Unit`, the
points of the line are adeles, and the formula in the idele `x` is

  `|x| ∑_{ξ ∈ E} ϑ₊(ξ x) = ∑_{ξ ∈ E} ϑ₋(ξ (conj x)⁻¹)`.

If `ϑ₊` and `ϑ₋` vanish at `0`, both sums run over `Eˣ`. The integrand
`ν_E(x) |x|^r ∑_{ξ ∈ Eˣ} ϑ₊(ξ x)` of Tate's integral, for the base change `ν_E` of a character of
`U(1)`, is then at `1 - r` the sum over `Eˣ` of `ν_E(y) |y|^r ϑ₋(y)` at `y = ξ (conj x)⁻¹`.

## Main definitions

* `TauCeti.IsotropicSplitting.lineValue`, `TauCeti.IsotropicSplitting.dualLineValue`: the theta
  values `ϑ₊` and `ϑ₋` as functions of an adele, for `p = q = Unit`.

## Main results

* `TauCeti.IsotropicSplitting.ideleNorm_det_pow_mul_tsum_pairTheta_lineTerm`: Poisson's formula on
  Levi translates.
* `TauCeti.IsotropicSplitting.ideleNorm_mul_tsum_lineValue`,
  `TauCeti.IsotropicSplitting.ideleNorm_mul_tsum_units_lineValue`: the formula in an idele, over `E`
  and over `Eˣ`.
* `TauCeti.IsotropicSplitting.ofNormOneHom_mul_ideleNorm_rpow_mul_tsum_units_lineValue`: Tate's
  integrand on the two sides of the formula.
* `TauCeti.IsotropicSplitting.ideleNorm_pow_mul_apply_lineTerm_adelicLevi`,
  `TauCeti.IsotropicSplitting.ideleNorm_pow_mul_apply_dualLineTerm_adelicLevi`: on translates by
  Levi elements `m_A(u, g)` and `m_X(x⁻¹, h)` the theta values at `α` are those at `α x u`,
  respectively at `α` times the inverse of the conjugate of `x u`, times `ν_E(x u)` and a power of
  `|x u|`.

## References

The setting is the tower property of theta lifts: S. Rallis, *On the Howe duality conjecture*,
Compositio Math. 51 (1984), Theorem I.1.1, and, for unitary groups, C. Wu, *Irreducibility of theta
lifting for unitary groups*, J. Number Theory 133 (2013), Proposition 3.1.

Adapted from `New.Exchange.lineValue`, `New.Exchange.theta_lineTerm_levi`,
`New.Exchange.tsum_lineValue_poisson` and `New.Exchange.zetaIntegrand_eq_tsum` in
`src/Lib/SiegelWeil/Tower/LargeSideConstantTerm.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean). There the two sides are indexed by a boolean,
the two characters are equal and the rank of `S` is even throughout, and the datum is moved by a
point `k` of the maximal compact subgroup of `U(T′)`, which here is part of the datum `f`. Here
Poisson's formula holds for frames of any rank, for all characters and without a condition on the
ranks.
-/

public section
noncomputable section

open Matrix MeasureTheory NumberField NumberField.IsCMField
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open scoped AdeleGaloisAction NNReal NumberField.AdeleRing

namespace TauCeti

namespace IsotropicSplitting

open ReproducingModel WeilData FramedHermitianSpace

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n' m m' p q : Type*} [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype m] [DecidableEq m] [Fintype m']
  [DecidableEq m'] [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
  {s : n → ℤˣ} {s' : n' → ℤˣ} {t : m → ℤˣ} {t' : m' → ℤˣ} {S : FramedHermitianSpace E s}
  {S' : FramedHermitianSpace E s'} {T : FramedHermitianSpace E t}
  {T' : FramedHermitianSpace E t'}

/-! ### Poisson's formula on Levi translates -/

section Levi

variable (A : IsotropicSplitting S'.gram S.gram p) (X : IsotropicSplitting T'.gram T.gram q)
  {Φ : CMType E} (W : WeilData Φ)
  (μ : Measure (((m' × p → InfiniteAdeleRing E) × (m' × p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (m' × p)).rationalVectors.range))
  (μ' : Measure (((q × n → InfiniteAdeleRing E) × (q × n → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (q × n)).rationalVectors.range))
  (μ₂ : Measure (((q × n' → InfiniteAdeleRing E) × (q × n' → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (q × n')).rationalVectors.range))
  (μ₂' : Measure (((m × p → InfiniteAdeleRing E) × (m × p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (m × p)).rationalVectors.range))
  [IsProbabilityMeasure μ] [μ.IsAddRightInvariant] [IsProbabilityMeasure μ']
  [μ'.IsAddRightInvariant] [IsProbabilityMeasure μ₂] [μ₂.IsAddRightInvariant]
  [IsProbabilityMeasure μ₂'] [μ₂'.IsAddRightInvariant]
  {θ : W.spaceOfData (pairSigns t' s') →L[ℂ] ℂ} {θ₁ : W.spaceOfData (pairSigns t' s) →L[ℂ] ℂ}
  {θ₂ : W.spaceOfData (pairSigns t s') →L[ℂ] ℂ} {θ₀ : W.spaceOfData (pairSigns t s) →L[ℂ] ℂ}
  (hθ : IsLatticeInvariant (S'.hom T').rationalVectors θ)
  {ν₁ : Measure (((m' × n → InfiniteAdeleRing E) × (m' × n → 𝔸ᶠ[E])) ⧸
    (S.hom T').rationalVectors.range)} [IsProbabilityMeasure ν₁] [ν₁.IsAddRightInvariant]
  (hθ₁ : IsThetaFunctional (S.hom T').rationalVectors ν₁ θ₁)
  {ν₂ : Measure (((m × n' → InfiniteAdeleRing E) × (m × n' → 𝔸ᶠ[E])) ⧸
    (S'.hom T).rationalVectors.range)} [IsProbabilityMeasure ν₂] [ν₂.IsAddRightInvariant]
  (hθ₂ : IsThetaFunctional (S'.hom T).rationalVectors ν₂ θ₂)
  {ν₀ : Measure (((m × n → InfiniteAdeleRing E) × (m × n → 𝔸ᶠ[E])) ⧸
    (S.hom T).rationalVectors.range)} [IsProbabilityMeasure ν₀] [ν₀.IsAddRightInvariant]
  (hθ₀ : IsThetaFunctional (S.hom T).rationalVectors ν₀ θ₀)
  {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  (a b : normOneAutomorphicCharacters E)

/-- Cancelling the common scalars of the two sides of Poisson's formula. -/
private theorem mul_eq_mul_of_levi_scalars {B C U V P Q S₁ S₂ : ℂ} (hB : B ≠ 0) (hC : C ≠ 0)
    (hU : U ≠ 0) (hV : V ≠ 0)
    (h : B⁻¹ * (U * Q) * (C * V) * S₁ = C * (V * P) * (B⁻¹ * U) * S₂) : Q * S₁ = P * S₂ := by
  refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (inv_ne_zero hB) hU) (mul_ne_zero hC hV)) ?_
  linear_combination h

include hθ hθ₁ hθ₂ hθ₀ in
/-- **Poisson's formula along the line, on Levi translates**: for `u ∈ GL_p(𝔸)`, `v ∈ GL_q(𝔸)` and
adelic points `g` of `U(S)` and `h` of `U(T)`,
`|det u|^{|q|} ∑_ξ θ₀(ω_{a,b}(g, h) λ₊(v⁻¹ ξ u) f)
  = |det v|^{|p|} ∑_ξ θ₀(ω_{a,b}(g, h) λ₋(v* ξ (u⁻¹)*) f)`,
the sums running over the rational `q × p` matrices `ξ`. Here `E` contains primitive fourth and
seventh roots of unity, `θ` is invariant under the rational vectors of `Hom(S′, T′)`, `θ₁`, `θ₂` and
`θ₀` are theta functionals of `Hom(S, T′)`, `Hom(S′, T)` and `Hom(S, T)` for right-invariant
probability measures, and all zero terms are taken against right-invariant probability measures. -/
theorem ideleNorm_det_pow_mul_tsum_pairTheta_lineTerm
    (u : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) (v : GL q (InfiniteAdeleRing E) × GL q 𝔸ᶠ[E])
    (g : adelicUnitaryGroup E s) (h : adelicUnitaryGroup E t)
    (f : W.spaceOfData (pairSigns t' s')) :
    (((ideleNorm (IdeleGroup.ofInfiniteIdele (𝓞 E) E (GeneralLinearGroup.det u.1) *
        IdeleGroup.ofFiniteIdele (𝓞 E) E (GeneralLinearGroup.det u.2)) : ℝ≥0) : ℝ) : ℂ) ^
          Fintype.card q *
        ∑' ξ : Matrix q p E, W.pairTheta a b h₄ h₇ θ₀ (A.lineTerm X W μ μ' θ θ₁ θ₀
          (((v.1⁻¹ : GL q _) : Matrix q q _) * ξ.map (algebraMap E _) * (u.1 : Matrix p p _),
            ((v.2⁻¹ : GL q _) : Matrix q q _) * ξ.map (algebraMap E _) *
              (u.2 : Matrix p p _)) f) (g, h) =
      (((ideleNorm (IdeleGroup.ofInfiniteIdele (𝓞 E) E (GeneralLinearGroup.det v.1) *
        IdeleGroup.ofFiniteIdele (𝓞 E) E (GeneralLinearGroup.det v.2)) : ℝ≥0) : ℝ) : ℂ) ^
          Fintype.card p *
        ∑' ξ : Matrix q p E, W.pairTheta a b h₄ h₇ θ₀ (A.dualLineTerm X W μ₂ μ₂' θ θ₂ θ₀
          ((v.1 : Matrix q q _)ᴴ * ξ.map (algebraMap E _) * ((u.1⁻¹ : GL p _) : Matrix p p _)ᴴ,
            (v.2 : Matrix q q _)ᴴ * ξ.map (algebraMap E _) *
              ((u.2⁻¹ : GL p _) : Matrix p p _)ᴴ) f) (g, h) := by
  -- Poisson's formula for the translate of `f` by the Levi elements.
  have hP := A.tsum_apply_lineTerm_eq_tsum_apply_dualLineTerm X W μ μ' μ₂ μ₂' hθ hθ₁ hθ₂ hθ₀ h₄ h₇
    (W.pairWeilRep s' t' (a * normOneAutomorphicRestriction W.υ ^ Fintype.card p)
      (b * normOneAutomorphicRestriction W.υ ^ Fintype.card q) h₄ h₇
      (A.adelicLevi (u, g), X.adelicLevi (v, h)) f)
  simp only [A.lineTerm_pairWeilRep_adelicLevi X W h₄ h₇ a b μ μ' hθ hθ₁ hθ₀ u g v h,
    A.dualLineTerm_pairWeilRep_adelicLevi X W h₄ h₇ a b μ₂ μ₂' hθ hθ₂ hθ₀ u g v h, map_smul,
    smul_eq_mul, ← pairTheta_apply, tsum_mul_left] at hP
  set U := ideleNorm (IdeleGroup.ofInfiniteIdele (𝓞 E) E (GeneralLinearGroup.det u.1) *
    IdeleGroup.ofFiniteIdele (𝓞 E) E (GeneralLinearGroup.det u.2))
  set V := ideleNorm (IdeleGroup.ofInfiniteIdele (𝓞 E) E (GeneralLinearGroup.det v.1) *
    IdeleGroup.ofFiniteIdele (𝓞 E) E (GeneralLinearGroup.det v.2))
  -- `|m′| = |m| + 2 |q|` and `|n′| = |n| + 2 |p|` leave the factors `|det u|^{|q|}` and
  -- `|det v|^{|p|}` after the common scalars are cancelled.
  have hsq (y : ℝ≥0ˣ) : ((√((y : ℝ≥0) : ℝ) : ℝ) : ℂ) ^ 2 = (((y : ℝ≥0) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (y : ℝ≥0).coe_nonneg]
  have hne (y : ℝ≥0ˣ) : ((√((y : ℝ≥0) : ℝ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (NNReal.coe_pos.2 (pos_iff_ne_zero.2 y.ne_zero)))
  rw [X.card_eq, A.card_eq, pow_add, pow_add, pow_mul, pow_mul, hsq, hsq] at hP
  exact mul_eq_mul_of_levi_scalars (Units.ne_zero _) (Units.ne_zero _) (pow_ne_zero _ (hne U))
    (pow_ne_zero _ (hne V)) hP

end Levi

/-! ### The theta values along one hyperbolic plane -/

section Unit

variable (A : IsotropicSplitting S'.gram S.gram Unit) (X : IsotropicSplitting T'.gram T.gram Unit)
  {Φ : CMType E} (W : WeilData Φ)
  (μ : Measure (((m' × Unit → InfiniteAdeleRing E) × (m' × Unit → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (m' × Unit)).rationalVectors.range))
  (μ' : Measure (((Unit × n → InfiniteAdeleRing E) × (Unit × n → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (Unit × n)).rationalVectors.range))
  (μ₂ : Measure (((Unit × n' → InfiniteAdeleRing E) × (Unit × n' → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (Unit × n')).rationalVectors.range))
  (μ₂' : Measure (((m × Unit → InfiniteAdeleRing E) × (m × Unit → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (m × Unit)).rationalVectors.range))
  (θ : W.spaceOfData (pairSigns t' s') →L[ℂ] ℂ) (θ₁ : W.spaceOfData (pairSigns t' s) →L[ℂ] ℂ)
  (θ₂ : W.spaceOfData (pairSigns t s') →L[ℂ] ℂ) (θ₀ : W.spaceOfData (pairSigns t s) →L[ℂ] ℂ)
  {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  (a b : normOneAutomorphicCharacters E)

/-- The **theta value along the line** at an adele `α`, for splittings `A` and `X` of one hyperbolic
plane each: the theta kernel `θ₀(ω_{a,b}(g, h) λ₊(α) f)` of the term `λ₊(α) f` along the line. -/
def lineValue (f : W.spaceOfData (pairSigns t' s')) (g : adelicUnitaryGroup E s)
    (h : adelicUnitaryGroup E t) (α : AdeleRing (𝓞 E) E) : ℂ :=
  W.pairTheta a b h₄ h₇ θ₀
    (A.lineTerm X W μ μ' θ θ₁ θ₀ (scalar Unit α.1, scalar Unit α.2) f) (g, h)

/-- The theta value along the line at `α` is `θ₀(ω_{a,b}(g, h) λ₊(α) f)`. -/
theorem lineValue_def (f : W.spaceOfData (pairSigns t' s')) (g : adelicUnitaryGroup E s)
    (h : adelicUnitaryGroup E t) (α : AdeleRing (𝓞 E) E) :
    A.lineValue X W μ μ' θ θ₁ θ₀ h₄ h₇ a b f g h α = W.pairTheta a b h₄ h₇ θ₀
      (A.lineTerm X W μ μ' θ θ₁ θ₀ (scalar Unit α.1, scalar Unit α.2) f) (g, h) :=
  (rfl)

/-- The **dual theta value along the line** at an adele `α`, for splittings `A` and `X` of one
hyperbolic plane each: the theta kernel `θ₀(ω_{a,b}(g, h) λ₋(α) f)` of the dual term `λ₋(α) f` along
the line. -/
def dualLineValue (f : W.spaceOfData (pairSigns t' s')) (g : adelicUnitaryGroup E s)
    (h : adelicUnitaryGroup E t) (α : AdeleRing (𝓞 E) E) : ℂ :=
  W.pairTheta a b h₄ h₇ θ₀
    (A.dualLineTerm X W μ₂ μ₂' θ θ₂ θ₀ (scalar Unit α.1, scalar Unit α.2) f) (g, h)

/-- The dual theta value along the line at `α` is `θ₀(ω_{a,b}(g, h) λ₋(α) f)`. -/
theorem dualLineValue_def (f : W.spaceOfData (pairSigns t' s')) (g : adelicUnitaryGroup E s)
    (h : adelicUnitaryGroup E t) (α : AdeleRing (𝓞 E) E) :
    A.dualLineValue X W μ₂ μ₂' θ θ₂ θ₀ h₄ h₇ a b f g h α = W.pairTheta a b h₄ h₇ θ₀
      (A.dualLineTerm X W μ₂ μ₂' θ θ₂ θ₀ (scalar Unit α.1, scalar Unit α.2) f) (g, h) :=
  (rfl)

/-! #### The points of the line moved by scalars -/

omit [IsCMField E] in
/-- Multiplying a point of the line by the scalars of `y` and `x`. -/
private theorem ideleScalar_mul_scalar_mul (x y : IdeleGroup (𝓞 E) E) (α : AdeleRing (𝓞 E) E) :
    ((((ideleScalar E Unit x).1 : GL Unit _) : Matrix Unit Unit _) * scalar Unit α.1 *
        ((ideleScalar E Unit y).1 : Matrix Unit Unit _),
      (((ideleScalar E Unit x).2 : GL Unit _) : Matrix Unit Unit _) * scalar Unit α.2 *
        ((ideleScalar E Unit y).2 : Matrix Unit Unit _)) =
      (scalar Unit (α * (x * y : IdeleGroup (𝓞 E) E)).1,
        scalar Unit (α * (x * y : IdeleGroup (𝓞 E) E)).2) := by
  simp only [coe_ideleScalar_fst, coe_ideleScalar_snd, ← map_mul]
  -- The components of a product of adeles are the products of the components, by definition.
  refine Prod.ext (congrArg (scalar Unit) ?_) (congrArg (scalar Unit) ?_)
  · change _ = α.1 * ((x : AdeleRing (𝓞 E) E).1 * (y : AdeleRing (𝓞 E) E).1)
    ring
  · change _ = α.2 * ((x : AdeleRing (𝓞 E) E).2 * (y : AdeleRing (𝓞 E) E).2)
    ring

/-- The conjugate transpose of the scalar matrix of `x` is the scalar matrix of `conj x`. -/
private theorem conjTranspose_ideleScalar (x : IdeleGroup (𝓞 E) E) :
    ((ideleScalar E Unit x).1 : Matrix Unit Unit (InfiniteAdeleRing E))ᴴ =
        ((ideleScalar E Unit (complexConj E • x)).1 : Matrix Unit Unit (InfiniteAdeleRing E)) ∧
      ((ideleScalar E Unit x).2 : Matrix Unit Unit 𝔸ᶠ[E])ᴴ =
        ((ideleScalar E Unit (complexConj E • x)).2 : Matrix Unit Unit 𝔸ᶠ[E]) := by
  simp only [coe_ideleScalar_fst, coe_ideleScalar_snd, coe_idele_smul, adeleGaloisAction_fst,
    adeleGaloisAction_snd, infiniteAdeleGaloisAction_complexConj_apply,
    finiteAdeleGaloisAction_complexConj_apply, scalar_apply, diagonal_conjTranspose]
  exact ⟨rfl, rfl⟩

/-- Multiplying a point of the line by the conjugate transposes of the scalars of `x` and `y`. -/
private theorem conjTranspose_ideleScalar_mul_scalar_mul (x y : IdeleGroup (𝓞 E) E)
    (α : AdeleRing (𝓞 E) E) :
    ((((ideleScalar E Unit x).1 : GL Unit _) : Matrix Unit Unit _)ᴴ * scalar Unit α.1 *
        ((ideleScalar E Unit y).1 : Matrix Unit Unit _)ᴴ,
      (((ideleScalar E Unit x).2 : GL Unit _) : Matrix Unit Unit _)ᴴ * scalar Unit α.2 *
        ((ideleScalar E Unit y).2 : Matrix Unit Unit _)ᴴ) =
      (scalar Unit (α * (complexConj E • (x * y) : IdeleGroup (𝓞 E) E)).1,
        scalar Unit (α * (complexConj E • (x * y) : IdeleGroup (𝓞 E) E)).2) := by
  rw [(conjTranspose_ideleScalar x).1, (conjTranspose_ideleScalar x).2,
    (conjTranspose_ideleScalar y).1, (conjTranspose_ideleScalar y).2,
    ideleScalar_mul_scalar_mul, smul_mul']

/-! #### Levi elements -/

/-- For `n` even, the rank twist `(ν⁻¹ υ_1^{n/2})_n` is the inverse of the base change of `ν`. -/
private theorem rankTwist_eq_inv_ofNormOneHom (ν : normOneAutomorphicCharacters E) {k : ℕ}
    (hk : Even k) : ofNormOneHom (ν⁻¹ * normOneAutomorphicRestriction W.υ ^ (k / 2)) * W.υ⁻¹ ^ k =
      (ofNormOneHom ν)⁻¹ := by
  rw [ofNormOneHom_mul_normOneAutomorphicRestriction_pow_div_two_mul_inv_pow_eq_ite
    W.isSplitting.apply_conj, ite_eq_left hk, map_inv]

/-- Powers of square roots as real powers. -/
private theorem sqrt_pow_eq_rpow {y : ℝ} (hy : 0 ≤ y) (k : ℕ) : √y ^ k = y ^ ((k : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hy, one_div_mul_eq_div]

/-- The powers of the norms in the Levi equivariance on both sides of Poisson's formula, for
`e = 1` and `e = 0`. -/
private theorem pow_mul_sqrt_pow_mul_sqrt_inv_pow {x u : ℝ} (hx : 0 < x) (hu : 0 < u) {k r i j : ℕ}
    {e : ℝ} (hi : (i : ℝ) = r + 2 * e) (hj : (j : ℝ) = k + 2 * (1 - e)) (h : u = 1 ∨ r = k) :
    x ^ (r + 1) * (√u ^ i * √x⁻¹ ^ j) = (x * u) ^ ((r : ℝ) - k / 2 + e) := by
  rw [sqrt_pow_eq_rpow hu.le, sqrt_pow_eq_rpow (inv_pos.2 hx).le, Real.inv_rpow hx.le,
    ← Real.rpow_neg hx.le, ← Real.rpow_natCast x (r + 1), mul_left_comm, ← Real.rpow_add hx,
    Real.mul_rpow hx.le hu.le, mul_comm, hi, hj]
  congr 1
  · congr 1
    push_cast
    ring
  · rcases h with rfl | rfl
    · simp only [Real.one_rpow]
    · congr 1
      ring

/-- The scalars of the Levi equivariance on both sides of Poisson's formula, for `e = 1` and
`e = 0`: with `c = ν⁻¹ υ_1^{k/2}` for `k` even, and `u = 1` or `r = k`, the product of
`|x|^{r + 1}`, `c_r(u)⁻¹ |u|^{i/2}` and `c_k(x⁻¹) |x⁻¹|^{j/2}` is `ν_E(x u) |x u|^{r - k/2 + e}`. -/
private theorem ideleNorm_pow_mul_levi_scalars (ν : normOneAutomorphicCharacters E)
    {x u : IdeleGroup (𝓞 E) E} {k r i j : ℕ} (hk : Even k) (hu : u = 1 ∨ r = k) {e : ℝ}
    (hi : (i : ℝ) = r + 2 * e) (hj : (j : ℝ) = k + 2 * (1 - e)) :
    (((ideleNorm x : ℝ≥0) : ℝ) : ℂ) ^ (r + 1) *
        ((((ofNormOneHom (ν⁻¹ * normOneAutomorphicRestriction W.υ ^ (k / 2)) * W.υ⁻¹ ^ r)
            (QuotientGroup.mk u) : ℂ)⁻¹ * (√((ideleNorm u : ℝ≥0) : ℝ) : ℂ) ^ i) *
          (((ofNormOneHom (ν⁻¹ * normOneAutomorphicRestriction W.υ ^ (k / 2)) * W.υ⁻¹ ^ k)
            (QuotientGroup.mk x⁻¹) : ℂ) * (√((ideleNorm x⁻¹ : ℝ≥0) : ℝ) : ℂ) ^ j)) =
      (ofNormOneHom ν (QuotientGroup.mk (x * u)) : ℂ) *
        ((((ideleNorm (x * u) : ℝ≥0) : ℝ) ^ ((r : ℝ) - k / 2 + e) : ℝ) : ℂ) := by
  -- For the character of `u`: either `u = 1` or `r = k`.
  have h_char : (ofNormOneHom (ν⁻¹ * normOneAutomorphicRestriction W.υ ^ (k / 2)) * W.υ⁻¹ ^ r)
      (QuotientGroup.mk u) = (ofNormOneHom ν (QuotientGroup.mk u))⁻¹ := by
    rcases hu with rfl | rfl
    · rw [QuotientGroup.mk_one, map_one, map_one, inv_one]
    · rw [rankTwist_eq_inv_ofNormOneHom W ν hk, _root_.inv_apply]
  have h_norm := pow_mul_sqrt_pow_mul_sqrt_inv_pow (x := ((ideleNorm x : ℝ≥0) : ℝ))
    (u := ((ideleNorm u : ℝ≥0) : ℝ)) (NNReal.coe_pos.2 (pos_iff_ne_zero.2 (Units.ne_zero _)))
    (NNReal.coe_pos.2 (pos_iff_ne_zero.2 (Units.ne_zero _))) hi hj
    (hu.imp_left fun h ↦ by rw [h, map_one, Units.val_one, NNReal.coe_one])
  rw [h_char, rankTwist_eq_inv_ofNormOneHom W ν hk, map_mul ideleNorm,
    Units.val_mul (ideleNorm x), NNReal.coe_mul, ← h_norm]
  simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, map_mul, map_inv, _root_.inv_apply,
    inv_inv, Units.val_mul, Units.val_inv_eq_inv_val, NNReal.coe_inv]
  push_cast
  ring

section LeviValues

variable [μ.IsAddRightInvariant] [μ'.IsAddRightInvariant] [μ₂.IsAddRightInvariant]
  [μ₂'.IsAddRightInvariant] {θ θ₁ θ₂ θ₀}
  (hθ : IsLatticeInvariant (S'.hom T').rationalVectors θ)
  {ν₁ : Measure (((m' × n → InfiniteAdeleRing E) × (m' × n → 𝔸ᶠ[E])) ⧸
    (S.hom T').rationalVectors.range)} [IsFiniteMeasure ν₁] [ν₁.IsAddRightInvariant]
  (hθ₁ : IsThetaFunctional (S.hom T').rationalVectors ν₁ θ₁)
  {ν₂ : Measure (((m × n' → InfiniteAdeleRing E) × (m × n' → 𝔸ᶠ[E])) ⧸
    (S'.hom T).rationalVectors.range)} [IsFiniteMeasure ν₂] [ν₂.IsAddRightInvariant]
  (hθ₂ : IsThetaFunctional (S'.hom T).rationalVectors ν₂ θ₂)
  {ν₀ : Measure (((m × n → InfiniteAdeleRing E) × (m × n → 𝔸ᶠ[E])) ⧸
    (S.hom T).rationalVectors.range)} [IsFiniteMeasure ν₀] [ν₀.IsAddRightInvariant]
  (hθ₀ : IsThetaFunctional (S.hom T).rationalVectors ν₀ θ₀)
  (ν : normOneAutomorphicCharacters E)

include hθ hθ₁ hθ₀ in
/-- **Levi elements move the theta values along the line.** Let the rank `|n|` of `S` be even, let
`c = ν⁻¹ υ_1^{|n|/2}` for an automorphic character `ν` of `U(1)`, and let `x` and `u` be ideles with
`u = 1` or `|m| = |n|`. For the Levi elements `m_A(u, g)` and `m_X(x⁻¹, h)`,
`|x|^{|m| + 1} θ₀(λ₊(α)(ω_{c υ_1, c υ_1}(m_A(u, g), m_X(x⁻¹, h)) f))` is
`ν_E(x u) |x u|^{|m| - |n|/2 + 1}` times the theta value of `f` along the line at `α x u`, for the
characters `c`, `c`. Here `ν_E` is the base change of `ν` and `|x|` the idele norm. The conditions
on `E`, on the forms and on the measures are those of `lineTerm_pairWeilRep_adelicLevi`. -/
theorem ideleNorm_pow_mul_apply_lineTerm_adelicLevi (hn : Even (Fintype.card n))
    {x u : IdeleGroup (𝓞 E) E} (hu : u = 1 ∨ Fintype.card m = Fintype.card n)
    (f : W.spaceOfData (pairSigns t' s')) (g : adelicUnitaryGroup E s) (h : adelicUnitaryGroup E t)
    (α : AdeleRing (𝓞 E) E) :
    (((ideleNorm x : ℝ≥0) : ℝ) : ℂ) ^ (Fintype.card m + 1) *
        θ₀ (A.lineTerm X W μ μ' θ θ₁ θ₀ (scalar Unit α.1, scalar Unit α.2) (W.pairWeilRep s' t'
          (ν⁻¹ * normOneAutomorphicRestriction W.υ ^ (Fintype.card n / 2) *
            normOneAutomorphicRestriction W.υ)
          (ν⁻¹ * normOneAutomorphicRestriction W.υ ^ (Fintype.card n / 2) *
            normOneAutomorphicRestriction W.υ) h₄ h₇
          (A.adelicLevi (ideleScalar E Unit u, g), X.adelicLevi (ideleScalar E Unit x⁻¹, h)) f)) =
      (ofNormOneHom ν (QuotientGroup.mk (x * u)) : ℂ) *
        ((((ideleNorm (x * u) : ℝ≥0) : ℝ) ^
          ((Fintype.card m : ℝ) - Fintype.card n / 2 + 1) : ℝ) : ℂ) *
        A.lineValue X W μ μ' θ θ₁ θ₀ h₄ h₇
          (ν⁻¹ * normOneAutomorphicRestriction W.υ ^ (Fintype.card n / 2))
          (ν⁻¹ * normOneAutomorphicRestriction W.υ ^ (Fintype.card n / 2)) f g h
          (α * (x * u : IdeleGroup (𝓞 E) E)) := by
  set c := ν⁻¹ * normOneAutomorphicRestriction W.υ ^ (Fintype.card n / 2)
  have h_levi := A.lineTerm_pairWeilRep_adelicLevi X W h₄ h₇ c c μ μ' hθ hθ₁ hθ₀
    (ideleScalar E Unit u) g (ideleScalar E Unit x⁻¹) h (scalar Unit α.1, scalar Unit α.2) f
  have h_inv : ((ideleScalar E Unit x⁻¹).1⁻¹, (ideleScalar E Unit x⁻¹).2⁻¹) =
      ideleScalar E Unit x := by rw [← Prod.inv_mk, Prod.mk.eta, map_inv, inv_inv]
  obtain ⟨h_inv₁, h_inv₂⟩ := Prod.ext_iff.1 h_inv
  dsimp only at h_inv₁ h_inv₂
  simp only [Fintype.card_unit, pow_one, ← QuotientGroup.mk_mul,
    ofInfiniteIdele_det_mul_ofFiniteIdele_det_ideleScalar, h_inv₁, h_inv₂,
    ideleScalar_mul_scalar_mul] at h_levi
  rw [h_levi, map_smul, smul_eq_mul, ← pairTheta_apply, ← lineValue_def, ← mul_assoc,
    ideleNorm_pow_mul_levi_scalars W ν hn hu (e := 1)
      (by rw [X.card_eq]; push_cast [Fintype.card_unit]; ring) (by ring)]

include hθ hθ₂ hθ₀ in
/-- **Levi elements move the dual theta values along the line.** Let the rank `|n|` of `S` be even,
let `c = ν⁻¹ υ_1^{|n|/2}` for an automorphic character `ν` of `U(1)`, and let `x` and `u` be ideles
with `u = 1` or `|m| = |n|`. For the Levi elements `m_A(u, g)` and `m_X(x⁻¹, h)`,
`|x|^{|m| + 1} θ₀(λ₋(α)(ω_{c υ_1, c υ_1}(m_A(u, g), m_X(x⁻¹, h)) f))` is
`ν_E(x u) |x u|^{|m| - |n|/2}` times the dual theta value of `f` along the line at `α conj(x u)⁻¹`,
for the characters `c`, `c`. Here `ν_E` is the base change of `ν` and `|x|` the idele norm. The
conditions on `E`, on the forms and on the measures are those of
`dualLineTerm_pairWeilRep_adelicLevi`. -/
theorem ideleNorm_pow_mul_apply_dualLineTerm_adelicLevi (hn : Even (Fintype.card n))
    {x u : IdeleGroup (𝓞 E) E} (hu : u = 1 ∨ Fintype.card m = Fintype.card n)
    (f : W.spaceOfData (pairSigns t' s')) (g : adelicUnitaryGroup E s) (h : adelicUnitaryGroup E t)
    (α : AdeleRing (𝓞 E) E) :
    (((ideleNorm x : ℝ≥0) : ℝ) : ℂ) ^ (Fintype.card m + 1) *
        θ₀ (A.dualLineTerm X W μ₂ μ₂' θ θ₂ θ₀ (scalar Unit α.1, scalar Unit α.2)
          (W.pairWeilRep s' t'
            (ν⁻¹ * normOneAutomorphicRestriction W.υ ^ (Fintype.card n / 2) *
              normOneAutomorphicRestriction W.υ)
            (ν⁻¹ * normOneAutomorphicRestriction W.υ ^ (Fintype.card n / 2) *
              normOneAutomorphicRestriction W.υ) h₄ h₇
            (A.adelicLevi (ideleScalar E Unit u, g), X.adelicLevi (ideleScalar E Unit x⁻¹, h))
            f)) =
      (ofNormOneHom ν (QuotientGroup.mk (x * u)) : ℂ) *
        ((((ideleNorm (x * u) : ℝ≥0) : ℝ) ^
          ((Fintype.card m : ℝ) - Fintype.card n / 2) : ℝ) : ℂ) *
        A.dualLineValue X W μ₂ μ₂' θ θ₂ θ₀ h₄ h₇
          (ν⁻¹ * normOneAutomorphicRestriction W.υ ^ (Fintype.card n / 2))
          (ν⁻¹ * normOneAutomorphicRestriction W.υ ^ (Fintype.card n / 2)) f g h
          (α * ((complexConj E • (x * u))⁻¹ : IdeleGroup (𝓞 E) E)) := by
  set c := ν⁻¹ * normOneAutomorphicRestriction W.υ ^ (Fintype.card n / 2)
  have h_levi := A.dualLineTerm_pairWeilRep_adelicLevi X W h₄ h₇ c c μ₂ μ₂' hθ hθ₂ hθ₀
    (ideleScalar E Unit u) g (ideleScalar E Unit x⁻¹) h (scalar Unit α.1, scalar Unit α.2) f
  rw [← Prod.fst_inv, ← Prod.snd_inv, ← map_inv] at h_levi
  simp only [Fintype.card_unit, pow_one, ← QuotientGroup.mk_mul,
    ofInfiniteIdele_det_mul_ofFiniteIdele_det_ideleScalar,
    conjTranspose_ideleScalar_mul_scalar_mul, ← mul_inv, smul_inv'] at h_levi
  have h_scalars := ideleNorm_pow_mul_levi_scalars W ν (x := x) (i := Fintype.card m)
    (j := Fintype.card n') hn hu (e := 0) (by ring)
    (by rw [A.card_eq]; push_cast [Fintype.card_unit]; ring)
  rw [add_zero, mul_comm (_⁻¹ * _)] at h_scalars
  rw [h_levi, map_smul, smul_eq_mul, ← pairTheta_apply, ← dualLineValue_def, ← mul_assoc,
    h_scalars]

end LeviValues

/-! #### Poisson's formula -/

section Poisson

variable [IsProbabilityMeasure μ] [μ.IsAddRightInvariant] [IsProbabilityMeasure μ']
  [μ'.IsAddRightInvariant] [IsProbabilityMeasure μ₂] [μ₂.IsAddRightInvariant]
  [IsProbabilityMeasure μ₂'] [μ₂'.IsAddRightInvariant] {θ θ₁ θ₂ θ₀}
  (hθ : IsLatticeInvariant (S'.hom T').rationalVectors θ)
  {ν₁ : Measure (((m' × n → InfiniteAdeleRing E) × (m' × n → 𝔸ᶠ[E])) ⧸
    (S.hom T').rationalVectors.range)} [IsProbabilityMeasure ν₁] [ν₁.IsAddRightInvariant]
  (hθ₁ : IsThetaFunctional (S.hom T').rationalVectors ν₁ θ₁)
  {ν₂ : Measure (((m × n' → InfiniteAdeleRing E) × (m × n' → 𝔸ᶠ[E])) ⧸
    (S'.hom T).rationalVectors.range)} [IsProbabilityMeasure ν₂] [ν₂.IsAddRightInvariant]
  (hθ₂ : IsThetaFunctional (S'.hom T).rationalVectors ν₂ θ₂)
  {ν₀ : Measure (((m × n → InfiniteAdeleRing E) × (m × n → 𝔸ᶠ[E])) ⧸
    (S.hom T).rationalVectors.range)} [IsProbabilityMeasure ν₀] [ν₀.IsAddRightInvariant]
  (hθ₀ : IsThetaFunctional (S.hom T).rationalVectors ν₀ θ₀)
  (f : W.spaceOfData (pairSigns t' s')) (g : adelicUnitaryGroup E s) (h : adelicUnitaryGroup E t)

include hθ hθ₁ hθ₂ hθ₀ in
/-- **Poisson's formula for the theta values along the line**: for every idele `x`,
`|x| ∑_{ξ ∈ E} ϑ₊(ξ x) = ∑_{ξ ∈ E} ϑ₋(ξ (conj x)⁻¹)`, where `ϑ₊` and `ϑ₋` are the theta value and
the dual theta value of `f` along the line at the points `g`, `h`. Here `E` contains primitive
fourth and seventh roots of unity, `θ` is invariant under the rational vectors of `Hom(S′, T′)`,
`θ₁`, `θ₂` and `θ₀` are theta functionals of `Hom(S, T′)`, `Hom(S′, T)` and `Hom(S, T)` for
right-invariant probability measures, and all zero terms are taken against right-invariant
probability measures. -/
theorem ideleNorm_mul_tsum_lineValue (x : IdeleGroup (𝓞 E) E) :
    (((ideleNorm x : ℝ≥0) : ℝ) : ℂ) *
        ∑' ξ : E, A.lineValue X W μ μ' θ θ₁ θ₀ h₄ h₇ a b f g h (algebraMap E _ ξ * x) =
      ∑' ξ : E, A.dualLineValue X W μ₂ μ₂' θ θ₂ θ₀ h₄ h₇ a b f g h
        (algebraMap E _ ξ * ((complexConj E • x)⁻¹ : IdeleGroup (𝓞 E) E)) := by
  have hP := A.ideleNorm_det_pow_mul_tsum_pairTheta_lineTerm X W μ μ' μ₂ μ₂' hθ hθ₁ hθ₂ hθ₀ h₄ h₇
    a b (ideleScalar E Unit x) 1 g h f
  -- Rational `1 × 1` matrices are elements of `E`.
  let e : E ≃ Matrix Unit Unit E := (Matrix.uniqueEquiv (m := Unit) (n := Unit)).symm
  have he₁ (ξ : E) : (e ξ).map (algebraMap E (InfiniteAdeleRing E)) =
      scalar Unit (algebraMap E (AdeleRing (𝓞 E) E) ξ).1 := by
    ext
    simp [e]
  have he₂ (ξ : E) : (e ξ).map (algebraMap E 𝔸ᶠ[E]) =
      scalar Unit (algebraMap E (AdeleRing (𝓞 E) E) ξ).2 := by
    ext
    simp [e]
  have h_one : (1 : GL Unit (InfiniteAdeleRing E) × GL Unit 𝔸ᶠ[E]) = ideleScalar E Unit 1 :=
    (map_one _).symm
  rw [← e.tsum_eq, ← e.tsum_eq, h_one] at hP
  simp only [← Prod.fst_inv, ← Prod.snd_inv, ← map_inv, he₁, he₂, inv_one] at hP
  simp only [ofInfiniteIdele_det_mul_ofFiniteIdele_det_ideleScalar, ideleScalar_mul_scalar_mul,
    conjTranspose_ideleScalar_mul_scalar_mul, one_mul, smul_inv', Fintype.card_unit, pow_one,
    map_one ideleNorm, Units.val_one, NNReal.coe_one, Complex.ofReal_one, ← lineValue_def,
    ← dualLineValue_def] at hP
  exact hP

variable {f g h}

include hθ hθ₁ hθ₂ hθ₀ in
/-- **Poisson's formula for the theta values along the line without the terms at `0`**: if the theta
value `ϑ₊` and the dual theta value `ϑ₋` of `f` along the line at the points `g`, `h` vanish at `0`,
then `|x| ∑_{ξ ∈ Eˣ} ϑ₊(ξ x) = ∑_{ξ ∈ Eˣ} ϑ₋(ξ (conj x)⁻¹)` for every idele `x`. The conditions on
`E`, on the forms and on the measures are those of `ideleNorm_mul_tsum_lineValue`. -/
theorem ideleNorm_mul_tsum_units_lineValue
    (h_zero : A.lineValue X W μ μ' θ θ₁ θ₀ h₄ h₇ a b f g h 0 = 0)
    (h_zero' : A.dualLineValue X W μ₂ μ₂' θ θ₂ θ₀ h₄ h₇ a b f g h 0 = 0)
    (x : IdeleGroup (𝓞 E) E) :
    (((ideleNorm x : ℝ≥0) : ℝ) : ℂ) * ∑' ξ : Eˣ, A.lineValue X W μ μ' θ θ₁ θ₀ h₄ h₇ a b f g h
        (IdeleGroup.unitEmbedding (𝓞 E) E ξ * x : IdeleGroup (𝓞 E) E) =
      ∑' ξ : Eˣ, A.dualLineValue X W μ₂ μ₂' θ θ₂ θ₀ h₄ h₇ a b f g h
        (IdeleGroup.unitEmbedding (𝓞 E) E ξ * (complexConj E • x)⁻¹ : IdeleGroup (𝓞 E) E) := by
  -- A sum over `E` of a function vanishing at `0` is a sum over `Eˣ`.
  have h_units {F : AdeleRing (𝓞 E) E → ℂ} (hF : F 0 = 0) (y : IdeleGroup (𝓞 E) E) :
      ∑' ξ : Eˣ, F (IdeleGroup.unitEmbedding (𝓞 E) E ξ * y : IdeleGroup (𝓞 E) E) =
        ∑' ξ : E, F (algebraMap E _ ξ * y) :=
    Units.val_injective.tsum_eq (f := fun ξ : E ↦ F (algebraMap E _ ξ * y)) fun ξ hξ ↦
      Ne.isUnit fun hξ_zero ↦ hξ (by simp only [hξ_zero, map_zero, zero_mul, hF])
  rw [h_units h_zero, h_units h_zero']
  exact A.ideleNorm_mul_tsum_lineValue X W μ μ' μ₂ μ₂' h₄ h₇ a b hθ hθ₁ hθ₂ hθ₀ f g h x

include hθ hθ₁ hθ₂ hθ₀ in
/-- **Tate's integrand on the two sides of Poisson's formula.** Let `ϑ₊` and `ϑ₋` be the theta value
and the dual theta value of `f` along the line at the points `g`, `h`, let both vanish at `0`, and
let `ν_E` be the base change of an automorphic character `ν` of `U(1)`. For an idele `x`, with
`y = (conj x)⁻¹`, and every real `r`,
`ν_E(x) |x|^{1 - r} ∑_{ξ ∈ Eˣ} ϑ₊(ξ x) = ∑_{ξ ∈ Eˣ} ν_E(ξ y) |ξ y|^r ϑ₋(ξ y)`. The conditions on
`E`, on the forms and on the measures are those of `ideleNorm_mul_tsum_lineValue`. -/
theorem ofNormOneHom_mul_ideleNorm_rpow_mul_tsum_units_lineValue
    (h_zero : A.lineValue X W μ μ' θ θ₁ θ₀ h₄ h₇ a b f g h 0 = 0)
    (h_zero' : A.dualLineValue X W μ₂ μ₂' θ θ₂ θ₀ h₄ h₇ a b f g h 0 = 0)
    (ν : normOneAutomorphicCharacters E) (r : ℝ) (x : IdeleGroup (𝓞 E) E) :
    (ofNormOneHom ν (QuotientGroup.mk x) : ℂ) *
        ((((ideleNorm x : ℝ≥0) : ℝ) ^ (1 - r) : ℝ) : ℂ) *
        ∑' ξ : Eˣ, A.lineValue X W μ μ' θ θ₁ θ₀ h₄ h₇ a b f g h
          (IdeleGroup.unitEmbedding (𝓞 E) E ξ * x : IdeleGroup (𝓞 E) E) =
      ∑' ξ : Eˣ, (ofNormOneHom ν (QuotientGroup.mk
            (IdeleGroup.unitEmbedding (𝓞 E) E ξ * (complexConj E • x)⁻¹)) : ℂ) *
          ((((ideleNorm (IdeleGroup.unitEmbedding (𝓞 E) E ξ * (complexConj E • x)⁻¹) : ℝ≥0) :
            ℝ) ^ r : ℝ) : ℂ) *
        A.dualLineValue X W μ₂ μ₂' θ θ₂ θ₀ h₄ h₇ a b f g h
          (IdeleGroup.unitEmbedding (𝓞 E) E ξ * (complexConj E • x)⁻¹ : IdeleGroup (𝓞 E) E) := by
  have h_pos : 0 < ((ideleNorm x : ℝ≥0) : ℝ) :=
    NNReal.coe_pos.2 (pos_iff_ne_zero.2 (Units.ne_zero _))
  -- The base change and the norm at `(conj x)⁻¹` are those at `x` and its inverse.
  have h_char : ofNormOneHom ν (QuotientGroup.mk (complexConj E • x)⁻¹) =
      ofNormOneHom ν (QuotientGroup.mk x) := by
    rw [ofNormOneHom_apply_mk, ofNormOneHom_apply_mk, map_inv,
      IdeleGroup.ideleDivConj_complexConj_smul, inv_inv]
  -- The base change and the norm are trivial on principal ideles.
  have h_mk (ξ : Eˣ) (y : IdeleGroup (𝓞 E) E) :
      (QuotientGroup.mk (IdeleGroup.unitEmbedding (𝓞 E) E ξ * y) : IdeleClassGroup (𝓞 E) E) =
        QuotientGroup.mk y :=
    QuotientGroup.eq.2 ⟨ξ⁻¹, by rw [map_inv, _root_.mul_inv_rev, inv_mul_cancel_comm]⟩
  simp only [h_mk, map_mul ideleNorm, ideleNorm_unitEmbedding, one_mul, tsum_mul_left]
  rw [← A.ideleNorm_mul_tsum_units_lineValue X W μ μ' μ₂ μ₂' h₄ h₇ a b hθ hθ₁ hθ₂ hθ₀ h_zero
      h_zero' x,
    h_char, map_inv, ideleNorm_smul, Units.val_inv_eq_inv_val, NNReal.coe_inv,
    Real.inv_rpow h_pos.le, Real.rpow_sub h_pos, Real.rpow_one]
  push_cast
  ring

end Poisson

end Unit

end IsotropicSplitting

end TauCeti
