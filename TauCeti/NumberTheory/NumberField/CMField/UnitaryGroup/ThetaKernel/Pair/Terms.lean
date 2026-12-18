/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Hom
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Pair.Basic
public import TauCeti.Data.Matrix.Countable
public import TauCeti.NumberTheory.NumberField.Countable

/-!
# Terms of the theta kernel of a pair at rational matrices

Let `D` be an isotropic splitting of a framed hermitian space `V` (signs `s` on `n`) over `V₀`
(signs `s₀` on `n₀`) along `p`, and `T = (J_T, x_T)` a framed hermitian space of signs `s′` on
`n′`. For automorphic characters `a`, `b` of `U(1)`, the Weil representation `ω_{a,b}` of the pair
acts on the space of data of `Hom(V, T)` (`TauCeti.WeilData.pairWeilRep`). The **term** of the
theta kernel at a rational `n′ × p` matrix `ξ` is

  `θ_ξ(f; g, h) = θ₀((ω_{a,b}(g, h) f)[x_T⁻¹ ξ])`,

the theta value of the matrix slice (`TauCeti.IsotropicSplitting.homSlice`) at `x_T⁻¹ ξ`. When
`θ` is invariant under the rational vectors of `Hom(V, T)` and `θ₀` is a theta functional of
`Hom(V₀, T)`, the theta kernel `θ(ω_{a,b}(g, h) f)` is the sum of its terms. A datum has
**integrable terms** at `g` against a weight `y` on `G(s′)` when
`∫ ∑_ξ |θ_ξ(f; g, h) y(h)| dν(h) < ∞`; then the integral of the kernel against `y` is the sum of
the integrals of the terms.

## Main definitions

* `TauCeti.IsotropicSplitting.thetaTerm`: the term `θ_ξ(f; g, h)`.
* `TauCeti.IsotropicSplitting.HasIntegrableTerms`: integrability of `h ↦ ∑_ξ |θ_ξ(f; g, h) y(h)|`.

## Main results

* `TauCeti.IsotropicSplitting.hasSum_thetaTerm`: `θ(ω_{a,b}(g, h) f) = ∑_ξ θ_ξ(f; g, h)`.
* `TauCeti.IsotropicSplitting.HasIntegrableTerms.integral_mul_eq_tsum`:
  `∫ θ(ω_{a,b}(g, h) f) y(h) dν(h) = ∑_ξ ∫ θ_ξ(f; g, h) y(h) dν(h)` for data with integrable terms.

## Attribution

Ported from `New.Space.Splitting.thetaTerm` and `New.Space.Splitting.HasIntegrableTerms` in
`src/Lib/Weil/DualPair/ThetaIntegrals.lean` of leanprover-community/riemann-hypothesis at
`bc0e48a9c6` (https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, descended
from https://github.com/lsernau/grh-lean). There `θ` and `θ₀` are the theta functionals and the
measure on `[T]` is the quotient measure; here they are parameters. The source applies the
expansion of the kernel over the terms inside the proofs that use it; here it is stated
(`hasSum_thetaTerm`, `HasIntegrableTerms.integral_mul_eq_tsum`).
-/

public section
noncomputable section

open Matrix MeasureTheory NumberField TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NumberField.AdeleRing ENNReal

namespace TauCeti

namespace IsotropicSplitting

open ReproducingModel WeilData FramedHermitianSpace

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n₀ n' p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype n'] [DecidableEq n'] [Fintype p]
  [DecidableEq p] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {s' : n' → ℤˣ} {V : FramedHermitianSpace E s}
  {V₀ : FramedHermitianSpace E s₀} (D : IsotropicSplitting V.gram V₀.gram p)
  (T : FramedHermitianSpace E s') {Φ : CMType E} (W : WeilData Φ)
  (μ : Measure (((n' × p → InfiniteAdeleRing E) × (n' × p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (n' × p)).rationalVectors.range))
  (θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ) (θ₀ : W.spaceOfData (pairSigns s' s₀) →L[ℂ] ℂ)
  (a b : normOneAutomorphicCharacters E) {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7)

/-- The **term** `θ_ξ(f; g, h) = θ₀((ω_{a,b}(g, h) f)[x_T⁻¹ ξ])` of the theta kernel of the pair
at a rational `n′ × p` matrix `ξ`: the value of `θ₀` at the matrix slice
(`TauCeti.IsotropicSplitting.homSlice`) at `x_T⁻¹ ξ` of `ω_{a,b}(g, h) f`. -/
def thetaTerm (f : W.spaceOfData (pairSigns s' s)) (g : adelicUnitaryGroup E s) (ξ : Matrix n' p E)
    (h : adelicUnitaryGroup E s') : ℂ :=
  θ₀ (D.homSlice T W μ θ θ₀
    (((T.frame.1⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _),
      ((T.frame.2⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _))
    (W.pairWeilRep s s' a b h₄ h₇ (g, h) f))

theorem thetaTerm_def (f : W.spaceOfData (pairSigns s' s)) (g : adelicUnitaryGroup E s)
    (ξ : Matrix n' p E) (h : adelicUnitaryGroup E s') :
    D.thetaTerm T W μ θ θ₀ a b h₄ h₇ f g ξ h = θ₀ (D.homSlice T W μ θ θ₀
      (((T.frame.1⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _),
        ((T.frame.2⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _))
      (W.pairWeilRep s s' a b h₄ h₇ (g, h) f)) :=
  (rfl)

/-- Each term is continuous in the second variable. -/
@[fun_prop]
theorem continuous_thetaTerm (f : W.spaceOfData (pairSigns s' s)) (g : adelicUnitaryGroup E s)
    (ξ : Matrix n' p E) : Continuous fun h ↦ D.thetaTerm T W μ θ θ₀ a b h₄ h₇ f g ξ h := by
  simp only [thetaTerm_def]
  fun_prop

section Integrable

variable [MeasurableSpace (adelicUnitaryGroup E s')]

/-- A datum `f` has **integrable terms** at `g` against a weight `y` on `G(s′)`, for a measure `ν`
on `G(s′)`, if `∫ ∑_ξ |θ_ξ(f; g, h) y(h)| dν(h) < ∞`, the sum running over the rational `n′ × p`
matrices `ξ`. For the quotient measure of `Γ_T \ G(s′)` this is integrability of the sum of the
terms over `[T]`. -/
def HasIntegrableTerms (ν : Measure (adelicUnitaryGroup E s')) (f : W.spaceOfData (pairSigns s' s))
    (g : adelicUnitaryGroup E s) (y : adelicUnitaryGroup E s' → ℂ) : Prop :=
  ∫⁻ h, ∑' ξ : Matrix n' p E, ‖D.thetaTerm T W μ θ θ₀ a b h₄ h₇ f g ξ h * y h‖ₑ ∂ν < ∞

theorem hasIntegrableTerms_iff (ν : Measure (adelicUnitaryGroup E s'))
    (f : W.spaceOfData (pairSigns s' s)) (g : adelicUnitaryGroup E s)
    (y : adelicUnitaryGroup E s' → ℂ) :
    D.HasIntegrableTerms T W μ θ θ₀ a b h₄ h₇ ν f g y ↔
      ∫⁻ h, ∑' ξ : Matrix n' p E, ‖D.thetaTerm T W μ θ θ₀ a b h₄ h₇ f g ξ h * y h‖ₑ ∂ν < ∞ :=
  Iff.rfl

end Integrable

section Expansion

variable {θ θ₀} [IsProbabilityMeasure μ] [μ.IsAddRightInvariant]
  (hθ : IsLatticeInvariant (V.hom T).rationalVectors θ)
  {ν₀ : Measure (((n' × n₀ → InfiniteAdeleRing E) × (n' × n₀ → 𝔸ᶠ[E])) ⧸
    (V₀.hom T).rationalVectors.range)}
  [IsProbabilityMeasure ν₀] [ν₀.IsAddRightInvariant]
  (hθ₀ : IsThetaFunctional (V₀.hom T).rationalVectors ν₀ θ₀)

include hθ hθ₀ in
/-- **The theta kernel is the sum of its terms**: `θ(ω_{a,b}(g, h) f) = ∑_ξ θ_ξ(f; g, h)` over the
rational `n′ × p` matrices `ξ`. Here `E` contains primitive fourth and seventh roots of unity, `θ`
is invariant under the rational vectors of `Hom(V, T)`, `θ₀` is a theta functional of `Hom(V₀, T)`
for a right-invariant probability measure on its core quotient, and the slices are taken against a
right-invariant probability measure `μ` on `𝔸^{n′ × p} / E^{n′ × p}`. -/
theorem hasSum_thetaTerm (f : W.spaceOfData (pairSigns s' s)) (g : adelicUnitaryGroup E s)
    (h : adelicUnitaryGroup E s') :
    HasSum (fun ξ ↦ D.thetaTerm T W μ θ θ₀ a b h₄ h₇ f g ξ h)
      (θ (W.pairWeilRep s s' a b h₄ h₇ (g, h) f)) :=
  D.hasSum_apply_homSlice T W μ hθ h₄ h₇ hθ₀ _

include hθ hθ₀ in
/-- **Integrating the kernel term by term.** If `f` has integrable terms at `g` against a weight
`y`, then `∫ θ(ω_{a,b}(g, h) f) y(h) dν(h) = ∑_ξ ∫ θ_ξ(f; g, h) y(h) dν(h)`. The hypotheses on `E`,
`θ`, `θ₀` and `μ` are those of `TauCeti.IsotropicSplitting.hasSum_thetaTerm`. -/
theorem HasIntegrableTerms.integral_mul_eq_tsum [MeasurableSpace (adelicUnitaryGroup E s')]
    [OpensMeasurableSpace (adelicUnitaryGroup E s')]
    {ν : Measure (adelicUnitaryGroup E s')} {f : W.spaceOfData (pairSigns s' s)}
    {g : adelicUnitaryGroup E s} {y : adelicUnitaryGroup E s' → ℂ}
    (hf : D.HasIntegrableTerms T W μ θ θ₀ a b h₄ h₇ ν f g y) (hy : AEStronglyMeasurable y ν) :
    ∫ h, θ (W.pairWeilRep s s' a b h₄ h₇ (g, h) f) * y h ∂ν =
      ∑' ξ : Matrix n' p E, ∫ h, D.thetaTerm T W μ θ θ₀ a b h₄ h₇ f g ξ h * y h ∂ν := by
  have h_meas (ξ : Matrix n' p E) :
      AEStronglyMeasurable (fun h ↦ D.thetaTerm T W μ θ θ₀ a b h₄ h₇ f g ξ h * y h) ν :=
    (D.continuous_thetaTerm T W μ θ θ₀ a b h₄ h₇ f g ξ).aestronglyMeasurable.mul hy
  -- The kernel times `y` is the sum of the terms times `y`.
  have h_sum (h : adelicUnitaryGroup E s') : θ (W.pairWeilRep s s' a b h₄ h₇ (g, h) f) * y h =
      ∑' ξ : Matrix n' p E, D.thetaTerm T W μ θ θ₀ a b h₄ h₇ f g ξ h * y h :=
    ((D.hasSum_thetaTerm T W μ a b h₄ h₇ hθ hθ₀ f g h).mul_right (y h)).tsum_eq.symm
  simp only [h_sum]
  refine integral_tsum h_meas ?_
  rw [← lintegral_tsum fun ξ ↦ (h_meas ξ).eNorm]
  exact hf.ne

end Expansion

end IsotropicSplitting

end TauCeti
