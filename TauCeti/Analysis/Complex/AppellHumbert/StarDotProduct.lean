/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.AppellHumbert.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The standard Hermitian form on `ℂ^X`

For a finite type `X`, the form `B (u, z) = u* z = ∑ conj (u x) z x` on `ℂ^X`
(`TauCeti.Fock.starDotProductForm`) is real linear in `u` and complex linear in `z`, so it is a
form of the kind underlying an Appell–Humbert datum on `ℂ^X`. Its real part is symmetric
(`TauCeti.Fock.re_starDotProductForm_comm`), its Riemann form is `E (u, v) = -Im (u* v) / π`
(`TauCeti.Fock.riemannForm_starDotProductForm_apply`), and `E (i u, u) = |u|² / π`
(`TauCeti.Fock.riemannForm_starDotProductForm_smul_I_self`), which is positive for `u ≠ 0`.

## Attribution

Adapted from `New.fockForm` in `src/Lib/Weil/Construction/ThetaDictionary.lean` of
https://github.com/leanprover-community/riemann-hypothesis at revision `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean).
-/

public section
noncomputable section

open Complex Matrix
open scoped Real ComplexConjugate

namespace TauCeti.Fock

variable (X : Type*) [Fintype X]

/-- The form `B (u, z) = u* z = ∑ conj (u x) z x` on `ℂ^X`, real linear in `u` and complex linear
in `z`. -/
def starDotProductForm : (X → ℂ) →L[ℝ] (X → ℂ) →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun u := LinearMap.toContinuousLinearMap
        { toFun z := star u ⬝ᵥ z
          map_add' := dotProduct_add (star u)
          map_smul' c z := dotProduct_smul c (star u) z }
      map_add' u v := ContinuousLinearMap.ext fun z ↦ by simp [add_dotProduct]
      map_smul' r u := ContinuousLinearMap.ext fun z ↦ by simp [smul_dotProduct] }

variable {X}

/-- The defining formula `B (u, z) = u* z`. -/
@[simp]
theorem starDotProductForm_apply (u z : X → ℂ) : starDotProductForm X u z = star u ⬝ᵥ z :=
  (rfl)

/-- Swapping the arguments of `u* z` conjugates it. -/
theorem starDotProductForm_swap (u z : X → ℂ) :
    starDotProductForm X z u = conj (starDotProductForm X u z) := by
  simp only [starDotProductForm_apply, dotProduct, Pi.star_apply, RCLike.star_def, map_sum,
    map_mul, conj_conj, mul_comm]

/-- The real part of `u* z` is symmetric. -/
theorem re_starDotProductForm_comm (u z : X → ℂ) :
    (starDotProductForm X u z).re = (starDotProductForm X z u).re := by
  rw [starDotProductForm_swap, conj_re]

/-- The Riemann form of `B (u, z) = u* z` is `E (u, v) = -Im (u* v) / π`. -/
theorem riemannForm_starDotProductForm_apply (u v : X → ℂ) :
    (starDotProductForm X).riemannForm u v = -(star u ⬝ᵥ v).im / π := by
  rw [ContinuousLinearMap.riemannForm_apply, starDotProductForm_swap, sub_im, conj_im,
    starDotProductForm_apply]
  field_simp
  ring

/-- The Riemann form of `B (u, z) = u* z` is positive: `E (i u, u) = |u|² / π`. -/
theorem riemannForm_starDotProductForm_smul_I_self (u : X → ℂ) :
    (starDotProductForm X).riemannForm (I • u) u = (∑ x, normSq (u x)) / π := by
  have h_term (z : ℂ) : (star (I * z) * z).im = -normSq z := by
    rw [RCLike.star_def, map_mul, conj_I, neg_mul, neg_mul, mul_assoc, ← normSq_eq_conj_mul_self]
    simp
  rw [riemannForm_starDotProductForm_apply]
  simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, im_sum, h_term,
    Finset.sum_neg_distrib, neg_neg]

end TauCeti.Fock
