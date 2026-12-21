/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# Smoothness of iterates

The iterate of a map which is `Cⁿ` along an orbit is `Cⁿ` at its starting point
(`TauCeti.contDiffAt_iterate`), as in the differentiable case `TauCeti.differentiableAt_iterate`.
The starting point need not be fixed. The same holds jointly in a parameter: the iterates
`(s, x) ↦ (φ s)^[k] x` of a family `φ s` of maps which is jointly `Cⁿ` along an orbit of `φ t`
are jointly `Cⁿ` at its starting point (`TauCeti.contDiffAt_uncurry_iterate`). This is how the
return maps of the periodic orbits of nearby maps of a family are seen to depend continuously on
the map and the point.

## Main results

* `TauCeti.contDiffAt_iterate`: iterates are `Cⁿ` along `Cⁿ` orbits.
* `TauCeti.contDiffAt_uncurry_iterate`: iterates of a family are jointly `Cⁿ` along jointly `Cⁿ`
  orbits.
-/

public section

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

namespace TauCeti

/-- **Iterates are `Cⁿ` along `Cⁿ` orbits.** If `f` is `Cⁿ` at the first `k` points `f^[j] x`,
`j < k`, of the orbit of `x`, then `f^[k]` is `Cⁿ` at `x`. The point `x` need not be fixed. -/
theorem contDiffAt_iterate {n : WithTop ℕ∞} {f : E → E} {x : E} :
    ∀ {k : ℕ}, (∀ j < k, ContDiffAt 𝕜 n f (f^[j] x)) → ContDiffAt 𝕜 n f^[k] x
  | 0, _ => contDiffAt_id
  | k + 1, h => by
    rw [Function.iterate_succ']
    exact (h k (by omega)).comp x (contDiffAt_iterate fun j hj ↦ h j (by omega))

/-- **Iterates of a family are jointly `Cⁿ` along jointly `Cⁿ` orbits.** If a family `φ s` of maps
is jointly `Cⁿ` in the parameter and the point at `(t, (φ t)^[j] x)` for the first `k` points
`(φ t)^[j] x`, `j < k`, of the orbit of `x` under `φ t`, then `(s, y) ↦ (φ s)^[k] y` is `Cⁿ` at
`(t, x)`. The point `x` need not be fixed. -/
theorem contDiffAt_uncurry_iterate {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {n : WithTop ℕ∞} {φ : F → E → E} {t : F} {x : E} :
    ∀ {k : ℕ}, (∀ j < k, ContDiffAt 𝕜 n (Function.uncurry φ) (t, (φ t)^[j] x)) →
      ContDiffAt 𝕜 n (Function.uncurry fun s ↦ (φ s)^[k]) (t, x)
  | 0, _ => contDiffAt_snd
  | k + 1, h => by
    have hk : ContDiffAt 𝕜 n (Function.uncurry fun s ↦ (φ s)^[k]) (t, x) :=
      contDiffAt_uncurry_iterate fun j hj ↦ h j (by omega)
    have hcomp : (Function.uncurry fun s ↦ (φ s)^[k + 1]) =
        fun y : F × E ↦ Function.uncurry φ (y.1, Function.uncurry (fun s ↦ (φ s)^[k]) y) := by
      funext y
      exact Function.iterate_succ_apply' (φ y.1) k y.2
    rw [hcomp]
    exact (h k (by omega)).comp (t, x) (contDiffAt_fst.prodMk hk)

end TauCeti
