/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Tensor.Sequence
import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Basic
import TauCeti.AlgebraicGeometry.Cohomology.Flasque
import TauCeti.Topology.Sheaves.Flasque.Discrete

/-!
# Vanishing of cohomology and twists by an ideal sheaf

Let `I` be an ideal sheaf on a scheme `X`, with closed subscheme `ι : V(I) ⟶ X`, and `E` a vector
bundle on `X`. By the projection formula `E ⊗ ι_* 𝒪_{V(I)}` is the direct image of `ι^* E`, so its
cohomology vanishes exactly when that of `ι^* E` does. If the underlying space of `V(I)` is
discrete, every sheaf of modules on `V(I)` is flasque, and the exact sequence
`0 ⟶ E ⊗ I ⟶ E ⟶ E ⊗ ι_* 𝒪_{V(I)} ⟶ 0` compares the cohomology of `E ⊗ I` and of `E` in positive
degrees.

## Main results

In the namespace `AlgebraicGeometry.Scheme.IdealSheafData`, the last three under the hypothesis that
the underlying space of `V(I)` is discrete:

* `subsingleton_cohomology_tensor_pushforwardSubscheme_iff`: `H^i(X, E ⊗ ι_* 𝒪_{V(I)})` vanishes
  exactly when `H^i(V(I), ι^* E)` does.
* `subsingleton_cohomology_succ_tensor_pushforwardSubscheme_of_discreteTopology`:
  `Hⁿ(X, E ⊗ ι_* 𝒪_{V(I)}) = 0` for `n ≥ 1`.
* `subsingleton_cohomology_succ_of_tensor_sheaf`: `Hⁿ(X, E) = 0` if `Hⁿ(X, E ⊗ I) = 0`, for `n ≥ 1`.
* `subsingleton_cohomology_tensor_sheaf_iff`: `Hⁿ(X, E ⊗ I) = 0 ↔ Hⁿ(X, E) = 0`, for `n ≥ 2`.

## References

* R. Hartshorne, *Algebraic Geometry*, III, Proposition 2.5 (flasque sheaves are acyclic).
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}} (I : X.IdealSheafData)

/-- `H^i(X, E ⊗ ι_* 𝒪_{V(I)})` vanishes exactly when `H^i(V(I), ι^* E)` does, for a vector bundle
`E` on `X`: by the projection formula `E ⊗ ι_* 𝒪_{V(I)}` is the direct image of `ι^* E` along the
closed immersion `ι`. -/
theorem subsingleton_cohomology_tensor_pushforwardSubscheme_iff (E : FiniteLocallyFreeSheaf X)
    (i : ℕ) : Subsingleton (Cohomology (E.obj ⊗ I.pushforwardSubscheme) i) ↔
      Subsingleton (Cohomology ((FiniteLocallyFreeSheaf.pullback I.subschemeι).obj E).obj i) :=
  (subsingleton_cohomology_congr (I.tensorPushforwardSubschemeIso E) i).trans
    (cohomologyPushforwardIso I.subschemeι _ i).addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr

section Discrete

variable [DiscreteTopology I.subscheme] (E : FiniteLocallyFreeSheaf X) (n : ℕ)

/-- If the underlying space of `V(I)` is discrete, then `H^(n + 1)(X, E ⊗ ι_* 𝒪_{V(I)})` vanishes
for every vector bundle `E` on `X`, as every sheaf of modules on `V(I)` is flasque. -/
theorem subsingleton_cohomology_succ_tensor_pushforwardSubscheme_of_discreteTopology :
    Subsingleton (Cohomology (E.obj ⊗ I.pushforwardSubscheme) (n + 1)) := by
  have hflasque (M : I.subscheme.Modules) : M.presheaf.IsFlasque :=
    M.isSheaf.isFlasque_of_discreteTopology
  exact (I.subsingleton_cohomology_tensor_pushforwardSubscheme_iff E (n + 1)).mpr
    (subsingleton_cohomology_succ_of_isFlasque _ n)

variable {n} in
/-- If the underlying space of `V(I)` is discrete and `E` is a vector bundle on `X` with
`H^(n + 1)(X, E ⊗ I) = 0`, then `H^(n + 1)(X, E) = 0`. -/
theorem subsingleton_cohomology_succ_of_tensor_sheaf
    (h : Subsingleton (Cohomology (E.obj ⊗ I.sheaf) (n + 1))) :
    Subsingleton (Cohomology E.obj (n + 1)) :=
  -- The middle term of the sequence is `E ⊗ 𝒪_X`, with `𝒪_X` the monoidal unit by
  -- `TauCeti.SheafOfModules.tensorUnit_eq`, which is `rfl`.
  (subsingleton_cohomology_congr (ρ_ E.obj) (n + 1)).mp
    (subsingleton_cohomology_X₂ (I.shortExact_tensor_toPushforwardSubscheme E.obj) (n + 1) h
      (I.subsingleton_cohomology_succ_tensor_pushforwardSubscheme_of_discreteTopology E n))

variable {E n} in
/-- **Twisting by an ideal sheaf preserves vanishing of higher cohomology.** If the underlying space
of `V(I)` is discrete, for example if `V(I)` is finite over a field, and `E` is a vector bundle on
`X`, then for `n ≥ 2` the cohomology `Hⁿ(E ⊗ I)` vanishes exactly when `Hⁿ(E)` does. -/
theorem subsingleton_cohomology_tensor_sheaf_iff (hn : 2 ≤ n) :
    Subsingleton (Cohomology (E.obj ⊗ I.sheaf) n) ↔ Subsingleton (Cohomology E.obj n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  -- As above, the middle term `E ⊗ 𝒪_X` of the sequence is `E ⊗ 𝟙_` by `rfl`.
  exact ⟨I.subsingleton_cohomology_succ_of_tensor_sheaf E, fun h ↦
    subsingleton_cohomology_X₁ (I.shortExact_tensor_toPushforwardSubscheme E.obj) (m + 1) (m + 2)
      rfl (I.subsingleton_cohomology_succ_tensor_pushforwardSubscheme_of_discreteTopology E m)
      ((subsingleton_cohomology_congr (ρ_ E.obj) (m + 2)).mpr h)⟩

end Discrete

end AlgebraicGeometry.Scheme.IdealSheafData
