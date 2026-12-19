/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Hom

/-!
# Terms along a line of a hyperbolic plane of a space of maps

Let `U` (signs `s` on `n`) and `V` (signs `t` on `r`) be framed hermitian spaces, and let `A` split
a framed hermitian space `U'` (signs `s'` on `n'`) over `U` and `X` split `V'` (signs `t'` on
`r'`) over `V`, both along one isotropic line, so that `U' = U ⊥ H` and `V' = V ⊥ H` for a
hyperbolic plane `H`. The lines of `A` and `X` span a hyperbolic plane in `Hom(U', V')`. For an
adele `α`, the two **line terms** `λ_±(α) : 𝒮(Hom(U', V')) → 𝒮(Hom(U, V))` are:

* `λ_+(α)`: the matrix slice of the splitting of `Hom(U', V')` induced by `A` at `α k_X`, followed
  by the zero term along the line of `X`
  (`TauCeti.IsotropicSplitting.lineTermPlus`);
* `λ_-(α)`: the Heisenberg translation by `α l_X ⊗ l_A*`, followed by the zero terms along the
  lines of `X` and of `A` (`TauCeti.IsotropicSplitting.lineTermMinus`).

Each zero term is taken against a form on its source, a form on its target and a measure on the
quotient of the isotropic coordinates, as for `TauCeti.IsotropicSplitting.zeroTerm`; these are
parameters here.

## Main definitions

* `TauCeti.IsotropicSplitting.lineTermPlus`: the line term `λ_+(α)`.
* `TauCeti.IsotropicSplitting.lineTermMinus`: the line term `λ_-(α)`.

## Main results

* `TauCeti.IsotropicSplitting.lineTermPlus_apply`: `λ_+(α) f` is the zero term along the line of
  `X` of the zero term along the line of `A` of `ϱ(α x_{V'}⁻¹ k_X kCoord_A x_{U'}) f`.
* `TauCeti.IsotropicSplitting.lineTermMinus_apply`: `λ_-(α) f` is the zero term along the line of
  `A` of the zero term along the line of `X` of `ϱ(α x_{V'}⁻¹ l_X lCoord_A x_{U'}) f`.
* `TauCeti.IsotropicSplitting.lineTermPlus_add`, `TauCeti.IsotropicSplitting.lineTermMinus_add`:
  the line terms move along the line, `λ_±(α + a) f = λ_±(α)(ϱ(v_±(a)) f)` with `v_±(a)` the
  translation vector of the previous two results, for invariant forms and right-invariant
  measures.

## Provenance

Adapted from `New.Exchange.lineTerm` in `grh/src/Lib/SiegelWeil/Tower/LineTerms.lean` of
https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`
(Apache 2.0, Copyright 2026 Anthropic, PBC). The source indexes the two terms by a Boolean and fixes
the forms to be theta functionals and the measures to be Haar probability measures; here the two
terms are separate definitions and the forms and measures are parameters.
-/

public section
noncomputable section

open Matrix MeasureTheory NumberField
open scoped NumberField.AdeleRing

namespace TauCeti

namespace IsotropicSplitting

open ReproducingModel WeilData FramedHermitianSpace

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n' r r' : Type*} [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype r] [DecidableEq r] [Fintype r']
  [DecidableEq r'] {s : n → ℤˣ} {s' : n' → ℤˣ} {t : r → ℤˣ} {t' : r' → ℤˣ}
  {U : FramedHermitianSpace E s} {U' : FramedHermitianSpace E s'}
  {V : FramedHermitianSpace E t} {V' : FramedHermitianSpace E t'}
  (A : IsotropicSplitting U'.gram U.gram Unit) (X : IsotropicSplitting V'.gram V.gram Unit)
  {Φ : CMType E} (W : WeilData Φ)

/-! ### The term `λ_+` -/

section Plus

variable
  (μ : Measure (((r' × Unit → InfiniteAdeleRing E) × (r' × Unit → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (r' × Unit)).rationalVectors.range))
  (μ₀ : Measure (((Unit × n → InfiniteAdeleRing E) × (Unit × n → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (Unit × n)).rationalVectors.range))
  (θ : W.spaceOfData (pairSigns t' s') →L[ℂ] ℂ) (θ₁ : W.spaceOfData (pairSigns t' s) →L[ℂ] ℂ)
  (θ₀ : W.spaceOfData (pairSigns t s) →L[ℂ] ℂ)

/-- The **line term** `λ_+(α) : 𝒮(Hom(U', V')) → 𝒮(Hom(U, V))` at an adele `α`: the matrix slice
(`TauCeti.IsotropicSplitting.homSlice`) of the splitting of `Hom(U', V')` induced by `A` at the
adelic vector `α x_{V'}⁻¹ k_X`, followed by the zero term along the line of `X`
(`TauCeti.IsotropicSplitting.homTarget`). The slice is taken against `μ`, `θ` and `θ₁`, the zero
term against `μ₀`, `θ₁` and `θ₀`. -/
def lineTermPlus (α : InfiniteAdeleRing E × 𝔸ᶠ[E]) :
    W.spaceOfData (pairSigns t' s') →L[ℂ] W.spaceOfData (pairSigns t s) :=
  (X.homTarget U).zeroTerm W μ₀ θ₁ θ₀ ∘L
    A.homSlice V' W μ θ θ₁ (α.1 • X.infiniteSplitting.k, α.2 • X.finiteSplitting.k)

theorem lineTermPlus_def (α : InfiniteAdeleRing E × 𝔸ᶠ[E]) :
    lineTermPlus A X W μ μ₀ θ θ₁ θ₀ α = (X.homTarget U).zeroTerm W μ₀ θ₁ θ₀ ∘L
      A.homSlice V' W μ θ θ₁ (α.1 • X.infiniteSplitting.k, α.2 • X.finiteSplitting.k) :=
  (rfl)

/-- `λ_+(α) f` is the zero term along the line of `X` of the zero term along the line of `A` of
the translate of `f` by the map `α x_{V'}⁻¹ k_X kCoord_A x_{U'}`. -/
theorem lineTermPlus_apply (α : InfiniteAdeleRing E × 𝔸ᶠ[E])
    (f : W.spaceOfData (pairSigns t' s')) :
    lineTermPlus A X W μ μ₀ θ θ₁ θ₀ α f = (X.homTarget U).zeroTerm W μ₀ θ₁ θ₀
      ((A.homSource V').zeroTerm W μ θ θ₁ (W.dataHeisenbergRep (pairSigns t' s')
        (adelicUncurry E r' n'
          (α.1 • X.infiniteSplitting.k *
              (A.kCoord.map (algebraMap E _) * (U'.frame.1 : Matrix _ _ _)),
            α.2 • X.finiteSplitting.k *
              (A.kCoord.map (algebraMap E _) * (U'.frame.2 : Matrix _ _ _)))) f)) := by
  rw [lineTermPlus_def, ContinuousLinearMap.comp_apply, homSlice_apply]

variable {μ θ θ₁} [μ.IsAddRightInvariant]
  (hθ : IsLatticeInvariant (U'.hom V').rationalVectors θ)
  {ν₁ : Measure (((r' × n → InfiniteAdeleRing E) × (r' × n → 𝔸ᶠ[E])) ⧸
    (U.hom V').rationalVectors.range)} [IsFiniteMeasure ν₁] [ν₁.IsAddRightInvariant]
  (hθ₁ : IsThetaFunctional (U.hom V').rationalVectors ν₁ θ₁)

include hθ hθ₁ in
/-- **`λ_+` moves along the line**: `λ_+(α + a) f` is `λ_+(α)` of the translate of `f` by the map
`a x_{V'}⁻¹ k_X kCoord_A x_{U'}`. Here `θ` is invariant under the rational vectors of
`Hom(U', V')`, `θ₁` is a theta functional of `Hom(U, V')` for a finite right-invariant measure on
its core quotient, and `μ` is right-invariant. -/
theorem lineTermPlus_add (α a : InfiniteAdeleRing E × 𝔸ᶠ[E])
    (f : W.spaceOfData (pairSigns t' s')) :
    lineTermPlus A X W μ μ₀ θ θ₁ θ₀ (α + a) f = lineTermPlus A X W μ μ₀ θ θ₁ θ₀ α
      (W.dataHeisenbergRep (pairSigns t' s') (adelicUncurry E r' n'
        (a.1 • X.infiniteSplitting.k *
            (A.kCoord.map (algebraMap E _) * (U'.frame.1 : Matrix _ _ _)),
          a.2 • X.finiteSplitting.k *
            (A.kCoord.map (algebraMap E _) * (U'.frame.2 : Matrix _ _ _)))) f) := by
  simp only [lineTermPlus_def, ContinuousLinearMap.comp_apply, homSlice_def, Prod.fst_add,
    Prod.snd_add, add_smul, Matrix.mul_add]
  rw [← Prod.mk_add_mk, map_add, ((A.homSource V').isMixedLaw_slice W μ hθ hθ₁).apply_add,
    homSource_lVec A V' (a.1 • X.infiniteSplitting.k, a.2 • X.finiteSplitting.k)]

end Plus

/-! ### The term `λ_-` -/

section Minus

variable
  (μ : Measure (((Unit × n' → InfiniteAdeleRing E) × (Unit × n' → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (Unit × n')).rationalVectors.range))
  (μ₀ : Measure (((r × Unit → InfiniteAdeleRing E) × (r × Unit → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (r × Unit)).rationalVectors.range))
  (θ : W.spaceOfData (pairSigns t' s') →L[ℂ] ℂ) (θ₂ : W.spaceOfData (pairSigns t s') →L[ℂ] ℂ)
  (θ₀ : W.spaceOfData (pairSigns t s) →L[ℂ] ℂ)

/-- The **line term** `λ_-(α) : 𝒮(Hom(U', V')) → 𝒮(Hom(U, V))` at an adele `α`: the Heisenberg
translation by `α l_X ⊗ l_A*`, followed by the zero term along the line of `X` and then the one
along the line of `A`. The translation and the first zero term together are the slice of the
splitting of `Hom(U', V')` induced by `X` (`TauCeti.IsotropicSplitting.homTarget`) at
`α lCoord_A`, taken against `μ`, `θ` and `θ₂`; the second zero term is that of the splitting of
`Hom(U, V)` induced by `A` (`TauCeti.IsotropicSplitting.homSource`), against `μ₀`, `θ₂`
and `θ₀`. -/
def lineTermMinus (α : InfiniteAdeleRing E × 𝔸ᶠ[E]) :
    W.spaceOfData (pairSigns t' s') →L[ℂ] W.spaceOfData (pairSigns t s) :=
  (A.homSource V).zeroTerm W μ₀ θ₂ θ₀ ∘L (X.homTarget U').slice W μ θ θ₂
    (adelicUncurry E Unit n' (α.1 • A.lCoord.map (algebraMap E _),
      α.2 • A.lCoord.map (algebraMap E _)))

theorem lineTermMinus_def (α : InfiniteAdeleRing E × 𝔸ᶠ[E]) :
    lineTermMinus A X W μ μ₀ θ θ₂ θ₀ α = (A.homSource V).zeroTerm W μ₀ θ₂ θ₀ ∘L
      (X.homTarget U').slice W μ θ θ₂ (adelicUncurry E Unit n'
        (α.1 • A.lCoord.map (algebraMap E _), α.2 • A.lCoord.map (algebraMap E _))) :=
  (rfl)

/-- `λ_-(α) f` is the zero term along the line of `A` of the zero term along the line of `X` of
the translate of `f` by the map `α x_{V'}⁻¹ l_X lCoord_A x_{U'}`. -/
theorem lineTermMinus_apply (α : InfiniteAdeleRing E × 𝔸ᶠ[E])
    (f : W.spaceOfData (pairSigns t' s')) :
    lineTermMinus A X W μ μ₀ θ θ₂ θ₀ α f = (A.homSource V).zeroTerm W μ₀ θ₂ θ₀
      ((X.homTarget U').zeroTerm W μ θ θ₂ (W.dataHeisenbergRep (pairSigns t' s')
        (adelicUncurry E r' n'
          (α.1 • X.infiniteSplitting.l *
              (A.lCoord.map (algebraMap E _) * (U'.frame.1 : Matrix _ _ _)),
            α.2 • X.finiteSplitting.l *
              (A.lCoord.map (algebraMap E _) * (U'.frame.2 : Matrix _ _ _)))) f)) := by
  rw [lineTermMinus_def, ContinuousLinearMap.comp_apply, slice_apply, homTarget_lVec]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]

variable {μ θ θ₂} [μ.IsAddRightInvariant]
  (hθ : IsLatticeInvariant (U'.hom V').rationalVectors θ)
  {ν₂ : Measure (((r × n' → InfiniteAdeleRing E) × (r × n' → 𝔸ᶠ[E])) ⧸
    (U'.hom V).rationalVectors.range)} [IsFiniteMeasure ν₂] [ν₂.IsAddRightInvariant]
  (hθ₂ : IsThetaFunctional (U'.hom V).rationalVectors ν₂ θ₂)

include hθ hθ₂ in
/-- **`λ_-` moves along the line**: `λ_-(α + a) f` is `λ_-(α)` of the translate of `f` by the map
`a x_{V'}⁻¹ l_X lCoord_A x_{U'}`. Here `θ` is invariant under the rational vectors of
`Hom(U', V')`, `θ₂` is a theta functional of `Hom(U', V)` for a finite right-invariant measure on
its core quotient, and `μ` is right-invariant. -/
theorem lineTermMinus_add (α a : InfiniteAdeleRing E × 𝔸ᶠ[E])
    (f : W.spaceOfData (pairSigns t' s')) :
    lineTermMinus A X W μ μ₀ θ θ₂ θ₀ (α + a) f = lineTermMinus A X W μ μ₀ θ θ₂ θ₀ α
      (W.dataHeisenbergRep (pairSigns t' s') (adelicUncurry E r' n'
        (a.1 • X.infiniteSplitting.l *
            (A.lCoord.map (algebraMap E _) * (U'.frame.1 : Matrix _ _ _)),
          a.2 • X.finiteSplitting.l *
            (A.lCoord.map (algebraMap E _) * (U'.frame.2 : Matrix _ _ _)))) f) := by
  simp only [lineTermMinus_def, ContinuousLinearMap.comp_apply, Prod.fst_add, Prod.snd_add,
    add_smul]
  rw [← Prod.mk_add_mk, map_add, ((X.homTarget U').isMixedLaw_slice W μ hθ hθ₂).apply_add,
    homTarget_lVec]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]

end Minus

end IsotropicSplitting

end TauCeti
