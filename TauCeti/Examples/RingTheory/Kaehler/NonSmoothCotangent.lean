/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Polynomial.Derivation
public import Mathlib.RingTheory.Kaehler.Basic

/-!
# Non-smooth cotangent map for `k[t] → k[x], t ↦ x²`

For `k[t] → k[t, x]/(x² - t) ≃ k[x]` (`t ↦ x²`) over a commutative ring `k`, the base-changed
cotangent map `k[x] ⊗_{k[t]} Ω¹_{k[t]/k} → Ω¹_{k[x]/k}` sends `1 ⊗ dt ↦ 2x dx`. Over any
nontrivial `k` it admits no `k[x]`-linear retraction, and when `(2 : k) = 0` it is not injective.

## Main results

* `cotangentBaseChange_tmul_dt`: `cotangentBaseChange` sends `1 ⊗ dt` to `2x dx`.
* `not_exists_retraction`: `cotangentBaseChange` admits no `k[x]`-linear retraction.
* `not_injective_of_two_eq_zero`: when `2 = 0` in `k`, `cotangentBaseChange` is not injective.
-/

public section
open TensorProduct
open scoped KaehlerDifferential

namespace TauCeti.Examples.NonSmoothCotangent
variable (k : Type*) [CommRing k]

/-- The `k`-algebra map `k[t] → k[x]` sending `t ↦ x²`. -/
noncomputable def sqAlgHom : MvPolynomial Unit k →ₐ[k] Polynomial k :=
  MvPolynomial.aeval fun _ ↦ (Polynomial.X : Polynomial k) ^ 2
/-- The `k[t]`-algebra structure on `k[x]` given by `t ↦ x²`. -/
noncomputable scoped instance instAlgebra : Algebra (MvPolynomial Unit k) (Polynomial k) :=
  (sqAlgHom k).toAlgebra

scoped instance instIsScalarTower : IsScalarTower k (MvPolynomial Unit k) (Polynomial k) :=
  IsScalarTower.of_algebraMap_eq fun r ↦ by
    -- `algebraMap` of `instAlgebra` is `sqAlgHom k` by definition of `AlgHom.toAlgebra`.
    change Polynomial.C r = sqAlgHom k (MvPolynomial.C r)
    simp [sqAlgHom]

/-- The base-changed cotangent map `k[x] ⊗_{k[t]} Ω¹_{k[t]/k} →ₗ[k[x]] Ω¹_{k[x]/k}`. -/
noncomputable def cotangentBaseChange :
    Polynomial k ⊗[MvPolynomial Unit k] Ω[MvPolynomial Unit k⁄k] →ₗ[Polynomial k]
      Ω[Polynomial k⁄k] :=
  (KaehlerDifferential.map k k (MvPolynomial Unit k) (Polynomial k)).liftBaseChange (Polynomial k)

/-- The base-changed cotangent map sends `1 ⊗ dt` to `2x dx`. -/
theorem cotangentBaseChange_tmul_dt :
    cotangentBaseChange k (1 ⊗ₜ KaehlerDifferential.D k (MvPolynomial Unit k) (MvPolynomial.X ())) =
      (2 * Polynomial.X : Polynomial k) • KaehlerDifferential.D k (Polynomial k) Polynomial.X := by
  rw [cotangentBaseChange, LinearMap.liftBaseChange_tmul, one_smul, KaehlerDifferential.map_D]
  have halg : algebraMap (MvPolynomial Unit k) (Polynomial k) (MvPolynomial.X ()) =
      Polynomial.X ^ 2 := by
    -- `algebraMap` of `instAlgebra` is `sqAlgHom k` by definition of `AlgHom.toAlgebra`.
    change sqAlgHom k (MvPolynomial.X ()) = Polynomial.X ^ 2
    simp [sqAlgHom]
  rw [halg, Derivation.leibniz_pow, pow_one, mul_smul, ← Nat.cast_smul_eq_nsmul (Polynomial k),
    Nat.cast_ofNat]

private noncomputable def evalDt :
    Polynomial k ⊗[MvPolynomial Unit k] Ω[MvPolynomial Unit k⁄k] →ₗ[Polynomial k] Polynomial k :=
  ((Algebra.linearMap (MvPolynomial Unit k) (Polynomial k)).comp
    (MvPolynomial.pderiv (R := k) ()).liftKaehlerDifferential).liftBaseChange (Polynomial k)

private theorem evalDt_tmul_dt :
    evalDt k (1 ⊗ₜ KaehlerDifferential.D k (MvPolynomial Unit k) (MvPolynomial.X ())) = 1 := by
  simp [evalDt]
/-- The base-changed cotangent map admits no `k[x]`-linear retraction over any nontrivial `k`. -/
theorem not_exists_retraction [Nontrivial k] :
    ¬∃ r : Ω[Polynomial k⁄k] →ₗ[Polynomial k]
        Polynomial k ⊗[MvPolynomial Unit k] Ω[MvPolynomial Unit k⁄k],
      r.comp (cotangentBaseChange k) = LinearMap.id := by
  rintro ⟨r, hr⟩
  have h1 := congrArg (evalDt k) (LinearMap.congr_fun hr
    (1 ⊗ₜ KaehlerDifferential.D k (MvPolynomial Unit k) (MvPolynomial.X ())))
  rw [LinearMap.comp_apply, cotangentBaseChange_tmul_dt, map_smul, map_smul, LinearMap.id_apply,
    evalDt_tmul_dt] at h1
  have h0 := congrArg (Polynomial.eval 0) h1
  simp at h0
/-- When `2 = 0` in `k`, the base-changed cotangent map is not injective. -/
theorem not_injective_of_two_eq_zero [Nontrivial k] (h2 : (2 : k) = 0) :
    ¬Function.Injective (cotangentBaseChange k) := by
  intro hinj
  have h2' : (2 : Polynomial k) = 0 := by rw [← map_ofNat Polynomial.C 2, h2, map_zero]
  have h0 : cotangentBaseChange k
      (1 ⊗ₜ KaehlerDifferential.D k (MvPolynomial Unit k) (MvPolynomial.X ())) =
      cotangentBaseChange k 0 := by
    rw [cotangentBaseChange_tmul_dt, h2', zero_mul, zero_smul, map_zero]
  have heq := congrArg (evalDt k) (hinj h0)
  rw [evalDt_tmul_dt, map_zero] at heq
  exact one_ne_zero heq
end TauCeti.Examples.NonSmoothCotangent
