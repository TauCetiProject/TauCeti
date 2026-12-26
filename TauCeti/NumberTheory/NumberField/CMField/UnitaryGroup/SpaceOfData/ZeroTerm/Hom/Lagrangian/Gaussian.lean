/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Hom.Lagrangian
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Adapted.GaussianSlice

/-!
# Data with Gaussian values in the model of a complete splitting

Let `E` be a CM field with Weil data, containing a primitive fourth and a primitive seventh root of
unity, `P` a complete splitting of a framed hermitian space `V` into `p` hyperbolic planes, and
`T` a framed hermitian space of rank `n′` with adelic frame `x_T`. For a nonzero form `θ` on the
data of `Hom(V, T)` invariant under the rational vectors and a Schwartz–Bruhat function `Φ₀` on
`𝔸_f^{n′ × p}`, some datum `f` has the values `f[x_T⁻¹ x] = exp (-∑ ‖x_∞‖²) Φ₀(x_f)` in the model
of `P`.

## Main results

* `Matrix.CompleteSplitting.exists_mixedValue_eq_gaussian`: a datum with Gaussian values.

## Attribution

A step of `New.SiegelWeil.siegel_weil_one_vector` in
`src/Lib/SiegelWeil/OneVector/SiegelClassSum.lean` of
[leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis)
(commit `bc0e48a9c6`, Apache 2.0, descended from
[lsernau/grh-lean](https://github.com/lsernau/grh-lean), Copyright 2026 Anthropic, PBC). There the
datum is written for one vector in a product of copies of `ℂ`; here it is stated for any complete
splitting, with adelic matrices.
-/

public section
noncomputable section

open Matrix MeasureTheory NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped NumberField.AdeleRing
open TauCeti.GlobalNumberFields

namespace Matrix.CompleteSplitting

open TauCeti TauCeti.ReproducingModel TauCeti.WeilData TauCeti.FramedHermitianSpace

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n' p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype p] [DecidableEq p]
  {s : n → ℤˣ} {s' : n' → ℤˣ} {V : FramedHermitianSpace E s} (P : CompleteSplitting V.gram p)
  (T : FramedHermitianSpace E s') {Φ : CMType E} (W : WeilData Φ)
  (μ : Measure (((n' × p → InfiniteAdeleRing E) × (n' × p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (n' × p)).rationalVectors.range)) [μ.IsAddRightInvariant]
  {θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ}
  (hθ : IsLatticeInvariant (V.hom T).rationalVectors θ)
  {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)

include hθ h₄ h₇ in
/-- **A datum with Gaussian values**: for `θ ≠ 0` and a Schwartz–Bruhat function `Φ₀` on
`𝔸_f^{n′ × p}`, some datum has the values `f[x_T⁻¹ x] = exp (-∑ ‖x_∞‖²) Φ₀(x_f)` in the model of
`P`, with `x_T` the adelic frame of `T`. For the standard definite space `x_T = 1`. -/
theorem exists_mixedValue_eq_gaussian [IsProbabilityMeasure μ] (h_ne : θ ≠ 0)
    {Φ₀ : (n' × p → 𝔸ᶠ[E]) → ℂ} (hΦ₀ : IsSchwartzBruhatAbove Set.univ Φ₀) :
    ∃ f : W.spaceOfData (pairSigns s' s), ∀ x,
      P.mixedValue T W μ θ
          (((T.frame.1⁻¹ : GL n' _) : Matrix n' n' _) * ((adelicUncurry E n' p).symm x).1,
            ((T.frame.2⁻¹ : GL n' _) : Matrix n' n' _) * ((adelicUncurry E n' p).symm x).2) f =
        Real.exp (-∑ i, ∑ v, ‖x.1 i v‖ ^ 2) * Φ₀ x.2 := by
  let ν₀ : Measure (((n' × Empty → InfiniteAdeleRing E) × (n' × Empty → 𝔸ᶠ[E])) ⧸
    ((FramedHermitianSpace.standard E Empty).hom T).rationalVectors.range) :=
      Measure.addHaarMeasure ⊤
  have : IsProbabilityMeasure ν₀ := Measure.isProbabilityMeasure_addHaarMeasure_top
  obtain ⟨f, hf⟩ := IsotropicSplitting.exists_slice_eq_smul_dataVacuum
    ((P.copy rfl gram_standard).homSource T) W μ hθ h₄ h₇
    (isThetaFunctional_evalCLM_zero ν₀) h_ne hΦ₀
  refine ⟨f, fun x ↦ ?_⟩
  rw [mixedValue_def, ContinuousLinearMap.comp_apply, IsotropicSplitting.homSlice_def]
  simp only [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul, Prod.mk.eta]
  rw [(adelicUncurry E n' p).apply_symm_apply, hf, map_smul, smul_eq_mul, evalCLM_apply,
    WeilData.dataVacuum_apply_zero, mul_one]

end Matrix.CompleteSplitting
