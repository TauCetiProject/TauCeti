/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Haar.Quotient
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting
public import TauCeti.NumberTheory.NumberField.Global.Adeles.CompactQuotient.Matrix

/-!
# The constant term along an isotropic splitting

Let `E` be a CM field, `D` a rational isotropic splitting of a framed hermitian space `V` over `V₀`
along `p`, with adelic frame `k`, and `G(s)` the adelic unitary group of `V`. The stabiliser of the
line (for `p = Unit`) or of the `p`-dimensional isotropic subspace of `k` is the parabolic subgroup
whose Levi points are `m(a, g₀)` (`TauCeti.IsotropicSplitting.adelicLevi`), for `a ∈ GL_p(𝔸)` and
`g₀ ∈ G(s₀)`, and whose unipotent radical consists of the elements `n(c, b)`
(`TauCeti.IsotropicSplitting.adelicUnipotent`), for adelic matrices `c ∈ M_{n₀ × p}(𝔸)` and
`b ∈ M_p(𝔸)`.

The **constant term** of a function `f` on `G(s)` along `D`, at the Levi point `m(a, g₀)`, is the
mean of `f(n(c, b) m(a, g₀))` over `c ∈ M_{n₀ × p}(𝔸) / M_{n₀ × p}(E)` and
`b ∈ M_p(𝔸) / M_p(E)`, each for the Haar probability measure of the compact quotient
(`AddSubgroup.quotientMean`): the mean of `f` over the radical modulo its rational points, at the
Levi point.

## Main definitions

* `TauCeti.IsotropicSplitting.constantTerm`: the constant term along `D` at a Levi point.

## Main results

* `TauCeti.IsotropicSplitting.constantTerm_const`, `TauCeti.IsotropicSplitting.constantTerm_smul`,
  `TauCeti.IsotropicSplitting.constantTerm_neg`, `TauCeti.IsotropicSplitting.constantTerm_zero`:
  the constant term of a constant is that constant, and the constant term commutes with scalars
  and negation.

## References

Adapted from `New.Exchange.lineRadical` and `New.Exchange.radicalMeasure` in
`src/Lib/SiegelWeil/Tower/LineTerms.lean` and `src/Lib/SiegelWeil/Tower/ConstantTerm.lean`, and
from the integral defining `New.Exchange.planeConstantTerm` in
`src/Lib/SiegelWeil/Tower/LargeSideConstantTerm.lean`, of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). There the splitting is along a line, the
radical is parametrised by `(x⁻¹ q₁, 2 q₂)` and the mean is the integral against the product of
the quotient probability measures; here `p` is any finite type and the means are the iterated
means over the two compact quotients.
-/

public section

noncomputable section

open Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti

namespace IsotropicSplitting

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {n n₀ p : Type*} [Fintype n] [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p]
  [DecidableEq p] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s}
  {V₀ : FramedHermitianSpace E s₀} (D : IsotropicSplitting V.gram V₀.gram p)
  {j : Eˣ} (hj : star (j : E) = -j)

/-- The **constant term** of `f` along `D` at the Levi point `m(a, g₀)`: the mean of
`f(n(c, b) m(a, g₀))` over `c ∈ M_{n₀ × p}(𝔸) / M_{n₀ × p}(E)` and `b ∈ M_p(𝔸) / M_p(E)`, that is
the mean of `f` over the unipotent radical of the stabiliser of the isotropic frame of `D`, modulo
its rational points, at `m(a, g₀)`. -/
def constantTerm (f : adelicUnitaryGroup E s → ℂ)
    (x : (GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) × adelicUnitaryGroup E s₀) : ℂ :=
  (GlobalNumberFields.principalMatrixProdSubgroup E n₀ p).quotientMean fun c ↦
    (GlobalNumberFields.principalMatrixProdSubgroup E p p).quotientMean fun b ↦
      f (D.adelicUnipotent hj c b * D.adelicLevi x)

/-- The definition of the constant term along `D`. -/
theorem constantTerm_def (f : adelicUnitaryGroup E s → ℂ)
    (x : (GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) × adelicUnitaryGroup E s₀) :
    D.constantTerm hj f x =
      (GlobalNumberFields.principalMatrixProdSubgroup E n₀ p).quotientMean fun c ↦
        (GlobalNumberFields.principalMatrixProdSubgroup E p p).quotientMean fun b ↦
          f (D.adelicUnipotent hj c b * D.adelicLevi x) :=
  (rfl)

/-- The constant term of a constant function is its value. -/
@[simp]
theorem constantTerm_const (c : ℂ)
    (x : (GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) × adelicUnitaryGroup E s₀) :
    D.constantTerm hj (fun _ ↦ c) x = c := by
  simp [constantTerm_def]

/-- The constant term commutes with scalar multiplication. -/
theorem constantTerm_smul (c : ℂ) (f : adelicUnitaryGroup E s → ℂ)
    (x : (GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) × adelicUnitaryGroup E s₀) :
    D.constantTerm hj (c • f) x = c • D.constantTerm hj f x := by
  simp only [constantTerm_def]
  rw [← AddSubgroup.quotientMean_smul]
  congr 1
  ext c'
  rw [Pi.smul_apply, ← AddSubgroup.quotientMean_smul]
  congr 1

/-- The constant term commutes with negation. -/
theorem constantTerm_neg (f : adelicUnitaryGroup E s → ℂ)
    (x : (GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) × adelicUnitaryGroup E s₀) :
    D.constantTerm hj (-f) x = -D.constantTerm hj f x := by
  simpa only [neg_one_smul] using D.constantTerm_smul hj (-1 : ℂ) f x

/-- The constant term of the function `0` is `0`. -/
@[simp]
theorem constantTerm_zero
    (x : (GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) × adelicUnitaryGroup E s₀) :
    D.constantTerm hj 0 x = 0 :=
  D.constantTerm_const hj 0 x

end IsotropicSplitting

end TauCeti
