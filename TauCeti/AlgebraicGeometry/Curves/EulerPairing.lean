/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Prod
public import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Tactic.Ring

/-!
# Numerical Euler pairing on a curve

`TauCeti.AlgebraicGeometry.eulerPairing` is the genus-dependent Euler form on integer
rank–degree classes. It uses the product `ℤ`-module structure on `ℤ × ℤ` and is
bundled as a `LinearMap.BilinForm`.
-/

public section

namespace TauCeti.AlgebraicGeometry

/-- The numerical Euler pairing at genus `g` on two rank–degree classes,
with rank in the first coordinate and degree in the second. See Schiffmann,
*Indecomposable vector bundles and stable Higgs bundles over smooth projective curves*, §2.1. -/
def eulerPairing (g : ℕ) : LinearMap.BilinForm ℤ (ℤ × ℤ) :=
  LinearMap.mk₂ ℤ (fun x y ↦ (1 - (g : ℤ)) * x.1 * y.1 + x.1 * y.2 - y.1 * x.2)
    (fun x x' y ↦ by
      simp only [Prod.fst_add, Prod.snd_add]
      ring)
    (fun c x y ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring)
    (fun x y y' ↦ by
      simp only [Prod.fst_add, Prod.snd_add]
      ring)
    (fun c x y ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring)

/-- Evaluate `eulerPairing` on explicit rank–degree pairs. -/
@[simp]
theorem eulerPairing_apply (g : ℕ) (r d r' d' : ℤ) :
    eulerPairing g (r, d) (r', d') = (1 - (g : ℤ)) * r * r' + r * d' - r' * d :=
  LinearMap.mk₂_apply ℤ _ _ _

end TauCeti.AlgebraicGeometry
