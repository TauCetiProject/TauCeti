/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic.Twist
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
public import TauCeti.AlgebraicGeometry.LineBundle.Power
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
import TauCeti.AlgebraicGeometry.Cohomology.Ample
import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic

/-!
# Euler characteristics of twists by large powers of an ample line bundle

Let `M` be a coherent sheaf and `L` an ample line bundle on a proper scheme `X` over a field `k`. By
Serre vanishing, the higher cohomology of `M ⊗ Lⁿ` vanishes for all large `n`, so the Euler
characteristic `χ(X, M ⊗ Lⁿ)` is the dimension of the space of global sections of `M ⊗ Lⁿ`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.eventually_twistedEulerChar_eq_finrank`: for a coherent sheaf
  `M` and an ample line bundle `L` on a proper scheme over `k`, `χ(X, M ⊗ Lⁿ) = dim_k Γ(X, M ⊗ Lⁿ)`
  for all large `n`.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Theorem III.5.2 (Serre vanishing).
-/

public section

open CategoryTheory MonoidalCategory TopologicalSpace Filter
open AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [IsProper (X ↘ Spec (.of k))]

/-- **Euler characteristics of large ample twists count sections.** Let `M` be a coherent sheaf and
`L` an ample line bundle on a proper scheme `X` over a field `k`. For all large `n`, the global
sections of `M ⊗ Lⁿ` form a finite-dimensional `k`-vector space whose dimension is the Euler
characteristic `χ(X, M ⊗ Lⁿ)`, since the higher cohomology of `M ⊗ Lⁿ` vanishes. -/
theorem eventually_twistedEulerChar_eq_finrank (M : X.Modules) [M.IsFinitePresentation]
    (L : InvertibleSheaf X) (hL : (LineBundleClass.mk L).IsAmple) :
    ∀ᶠ n : ℕ in atTop, Module.Finite k Γ(M ⊗ TauCeti.tensorPow L.obj n, ⊤) ∧
      twistedEulerChar k M (LineBundleClass.mk L ^ n) =
        Module.finrank k Γ(M ⊗ TauCeti.tensorPow L.obj n, ⊤) := by
  filter_upwards [InvertibleSheaf.eventually_subsingleton_cohomology_tensor_tensorPow_of_isAmple
    L hL (X ↘ Spec (.of k)) M] with n hn
  have := finite_cohomology_of_isProper k (M ⊗ TauCeti.tensorPow L.obj n) 0
  refine ⟨Module.Finite.equiv (cohomologyZeroBaseLinearEquiv k X _), ?_⟩
  rw [← LineBundleClass.mk_objTensorPow, twistedEulerChar_mk,
    lengthEulerChar_eq_eulerCharBelow k _ (n := 1) fun i hi ↦ hn i hi, eulerCharBelow_succ,
    eulerCharBelow_zero, zero_add, pow_zero, one_mul]
  rw [finrank_cohomology_zero_eq_finrank_globalSections]

end AlgebraicGeometry.Scheme.Modules
