/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.MultiplicativeLevel.ConstantTerm
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.ArithmeticForm.Basic
public import TauCeti.NumberTheory.ModularForms.Cusps.ConstantTerm

/-!
# Arithmetic modular forms over `ℂ` and holomorphic modular forms

Let `f` be a weak arithmetic modular form of weight `k` on `Γ₁(N)` over `ℂ`. Its analytic avatar
`z ↦ (2 π i)⁻ᵏ f(E_z, α_z)` (`TauCeti.analyticAvatar`) is a weak form on `Γ₁(N)`, and the
expansions of the avatar at the cusps are Tate expansions of `f`
(`TauCeti.IsWeakArithmeticForm.laurentQExpansion_slash_analyticAvatar_eq_cuspTateMarkedCurve`).
Since every Tate expansion of `f` is obtained from one of these by extending the coefficients, the
conditions on `f` at the Tate curves and the conditions on the avatar at the cusps agree:

* `f` is an arithmetic modular form exactly when its avatar is a modular form
  (`TauCeti.IsWeakArithmeticForm.isArithmeticForm_iff_exists_modularForm`);
* `f` is an arithmetic cusp form exactly when its avatar is a cusp form
  (`TauCeti.IsWeakArithmeticForm.isArithmeticCuspForm_iff_exists_cuspForm`).

The constant terms of `f` and of its avatar at the cusps agree as well
(`TauCeti.arithmeticConstantTermAt_eq_constantTermAt`).

At the cusp `i∞`, where no root of `q` is needed, the `q`-expansion of the avatar is the value of
`f` at the Tate curve with parameter `q` and the canonical embedding `μ_N ⊆ 𝔾_m`
(`TauCeti.IsWeakArithmeticForm.laurentQExpansion_analyticAvatar`).

## References

* N. M. Katz, *p-adic properties of modular schemes and modular forms*, in *Modular functions of
  one variable III*, Lecture Notes in Math. 350, Springer, 1973, §1 and Appendix 1.
* P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7
  (1974), §2.
-/

public section

open UpperHalfPlane CongruenceSubgroup CategoryTheory AlgebraicGeometry
open TauCeti.UpperHalfPlane TauCeti.LaurentSeries
open scoped MatrixGroups LaurentSeries ModularForm

namespace TauCeti

namespace IsWeakArithmeticForm

variable {N : ℕ} [NeZero N] {k : ℤ} {f : ∀ A : CommAlgCat.{0} ℂ, MuMarkedWeierstrassCurve A N → A}

/-- **The `q`-expansion of the avatar is the canonical Tate expansion.** The Laurent expansion of
the avatar in `q = exp (2 π i z)` is the value of `f` at the Tate curve over `ℂ⸨q⸩` with parameter
`q`, marked by the canonical embedding `μ_N ⊆ 𝔾_m`, which carries `exp (2 π i / N)` to its own
class. -/
theorem laurentQExpansion_analyticAvatar (hf : IsWeakArithmeticForm k f) :
    laurentQExpansion 1 (analyticAvatar k f) =
      f (.of ℂ ℂ⸨X⸩)
        (canonicalTateMarkedCurveOfRoot (Complex.isPrimitiveRoot_exp N (NeZero.ne N))) := by
  rw [canonicalTateMarkedCurveOfRoot_def]
  simpa only [Nat.cast_one, SlashAction.slash_one, Matrix.SpecialLinearGroup.coe_one,
    Matrix.one_apply_eq] using hf.laurentQExpansion_slash_analyticAvatar 1 1 (b := 0) (by simp)

/-- **The expansions of the avatar at the cusps.** The Laurent expansion in `exp (2 π i z / N)` of
the translate of the avatar by `γ ∈ SL₂(ℤ)` is the value of `f` at the marked Tate curve over
`ℂ⸨X⸩` at the cusp of `γ`, which carries `exp (2 π i / N)` to `exp (2 π i d / N) X ^ c` for the
bottom row `(c, d)` of `γ`. -/
theorem laurentQExpansion_slash_analyticAvatar_eq_cuspTateMarkedCurve
    (hf : IsWeakArithmeticForm k f) (γ : SL(2, ℤ)) :
    laurentQExpansion N (analyticAvatar k f ∣[k] γ) =
      f (.of ℂ ℂ⸨X⸩) (cuspTateMarkedCurve (Complex.isPrimitiveRoot_exp N (NeZero.ne N)) γ) := by
  rw [cuspTateMarkedCurve_def]
  exact hf.laurentQExpansion_slash_analyticAvatar N γ rfl

/-- **Arithmetic modular forms over `ℂ` are holomorphic modular forms.** A weak arithmetic modular
form of weight `k` on `Γ₁(N)` over `ℂ` is an arithmetic modular form exactly when its avatar is a
modular form of weight `k` on `Γ₁(N)`. -/
theorem isArithmeticForm_iff_exists_modularForm (hf : IsWeakArithmeticForm k f) :
    IsArithmeticForm k f ↔ ∃ F : ModularForm (Gamma1 N) k, ⇑F = analyticAvatar k f := by
  rw [exists_modularForm_coe_eq_iff, and_iff_right hf.isWeakForm_analyticAvatar,
    hf.isArithmeticForm_iff (Complex.isPrimitiveRoot_exp N (NeZero.ne N))]
  refine forall_congr' fun γ ↦ ?_
  rw [hf.isWeakForm_analyticAvatar.isBoundedAtImInfty_slash_iff, strictLevel_Gamma1,
    hf.laurentQExpansion_slash_analyticAvatar_eq_cuspTateMarkedCurve]

/-- **Arithmetic cusp forms over `ℂ` are holomorphic cusp forms.** A weak arithmetic modular form of
weight `k` on `Γ₁(N)` over `ℂ` is an arithmetic cusp form exactly when its avatar is a cusp form of
weight `k` on `Γ₁(N)`. -/
theorem isArithmeticCuspForm_iff_exists_cuspForm (hf : IsWeakArithmeticForm k f) :
    IsArithmeticCuspForm k f ↔ ∃ F : CuspForm (Gamma1 N) k, ⇑F = analyticAvatar k f := by
  rw [exists_cuspForm_coe_eq_iff, and_iff_right hf.isWeakForm_analyticAvatar,
    hf.isArithmeticCuspForm_iff (Complex.isPrimitiveRoot_exp N (NeZero.ne N))]
  refine forall_congr' fun γ ↦ ?_
  rw [hf.isWeakForm_analyticAvatar.isZeroAtImInfty_slash_iff, strictLevel_Gamma1,
    hf.laurentQExpansion_slash_analyticAvatar_eq_cuspTateMarkedCurve]

end IsWeakArithmeticForm

/-- **Arithmetic and analytic constant terms agree.** Let `f` be an arithmetic modular form over `ℂ`
and `F` the modular form given by its avatar. The constant term of `f` at `γ`, for the root of unity
`exp (2 π i / N)`, is that of `F` at `γ`. -/
theorem arithmeticConstantTermAt_eq_constantTermAt {N : ℕ} [NeZero N] {k : ℤ}
    (f : arithmeticForms ℂ N k) {F : ModularForm (Gamma1 N) k} (hF : ⇑F = analyticAvatar k f.val)
    (γ : SL(2, ℤ)) :
    arithmeticConstantTermAt (Complex.isPrimitiveRoot_exp N (NeZero.ne N)) γ f =
      ModularForm.constantTermAt γ F := by
  have hf := mem_arithmeticForms.mp f.property
  have hw := hf.isWeakForm_analyticAvatar
  have he := hf.laurentQExpansion_slash_analyticAvatar_eq_cuspTateMarkedCurve γ
  have hper := periodic_slash_comp_ofComplex hw.slash_eq γ
  have hmer := hw.meromorphicAt_cuspFunction_slash γ
  rw [strictLevel_Gamma1] at hper hmer
  have h0 := (hf.isArithmeticForm_iff (Complex.isPrimitiveRoot_exp N (NeZero.ne N))).mp hf γ
  rw [arithmeticConstantTermAt_apply]
  rw [← he] at h0 ⊢
  refine tendsto_nhds_unique (tendsto_laurentQExpansion_coeff_zero
    (Nat.cast_pos.mpr (NeZero.pos N)) hper hmer h0) ?_
  have h := ModularForm.tendsto_translate_constantTermAt γ F
  rwa [ModularForm.coe_translate, hF] at h

end TauCeti
