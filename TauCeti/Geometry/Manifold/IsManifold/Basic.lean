/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.Geometry.Manifold.VectorField.Pullback
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Basic facts about manifolds, tangent spaces, and smoothness exponents

A smoothness exponent `n : ℕ∞ω` with `[ENat.LEInfty n]` is not `ω`, so it is the image of an
exponent in `ℕ∞`. Over a field satisfying `IsRCLikeNormedField`, `minSmoothness 𝕜 n = n`, so any
`Cⁿ` manifold is also a `C^(minSmoothness 𝕜 n)` manifold
(`IsManifold.minSmoothness_of_isRCLikeNormedField`). The tangent space `TangentSpace I x` of a
manifold modelled on `I : ModelWithCorners 𝕜 E H` is linearly equivalent to the model vector space
`E`, so its dimension is that of `E`. Tangent spaces at propositionally equal points are identified
by `tangentSpaceCast`.

## Main results

* `ENat.LEInfty.ne_top`: an exponent at most `∞` is not `ω`.
* `ENat.LEInfty.add`: a sum of exponents at most `∞` is at most `∞`.
* `IsManifold.minSmoothness_of_isRCLikeNormedField`: a `Cⁿ` manifold over an `IsRCLikeNormedField`
  is a `C^(minSmoothness 𝕜 n)` manifold (opt-in local instance).
* `IsManifold.one_of_two`, `IsManifold.two_of_three`, `IsManifold.three_of_infty`: shortcut
  instances that lower the order of a manifold from `2`, `3` and `∞` to `1`, `2` and `3`.
* `TauCeti.isManifold_natCast_zero`: every charted space is a `C⁰` manifold for the order `0`
  written as the cast of the natural number `0`.
* `TauCeti.finrank_tangentSpace`, `TauCeti.fact_finrank_tangentSpace`: the tangent space at any
  point has the dimension of the model vector space.
* `TauCeti.norm_sum_fin_finrank_tangentSpace_le`: a sum indexed by the dimension of a tangent
  space of terms of norm at most `A` has norm at most `dim E · A`.
* `TauCeti.heq_tangentSpaceCast`: over equal base points, `tangentSpaceCast` is heterogeneously
  the identity.
* `TauCeti.tangentSpaceCast_self`: identifying a tangent space with itself is the identity.
* `TauCeti.apply_eq_of_tangentSpaceCast`: evaluating a basepoint-dependent expression at equal
  base points and `tangentSpaceCast`-related tangent vectors gives equal values.
* `TauCeti.tangentSpaceCast_trans`: composing two `tangentSpaceCast` identifications across equal
  base points gives the direct identification.
* `TauCeti.eq_tangentSpaceCast_iff_tangentSpaceCast_eq`: tangent vectors over base points equal to
  a common point agree under direct transport if and only if they agree after transport to that
  common point.
-/

public section

open scoped ContDiff

/-- A smoothness exponent which is at most `∞` is not `ω`, the top element of `ℕ∞ω`. This is the
hypothesis needed to `lift` such an exponent to `ℕ∞`. -/
theorem ENat.LEInfty.ne_top (n : ℕ∞ω) [ENat.LEInfty n] : n ≠ ⊤ :=
  ne_top_of_le_ne_top WithTop.coe_ne_top ENat.LEInfty.out

/-- A sum of smoothness exponents which are at most `∞` is at most `∞`. For instance, Mathlib's
instances then give a `C^(∞ + 1)` or `C^(1 + 1)` manifold structure from a `C^∞` one. -/
instance ENat.LEInfty.add (m n : ℕ∞ω) [ENat.LEInfty m] [ENat.LEInfty n] :
    ENat.LEInfty (m + n) := by
  lift m to ℕ∞ using ENat.LEInfty.ne_top m
  lift n to ℕ∞ using ENat.LEInfty.ne_top n
  exact ⟨mod_cast le_top⟩

section Regularity

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Over a field satisfying `IsRCLikeNormedField`, `minSmoothness 𝕜 n = n`, so a `Cⁿ` manifold is a
`C^(minSmoothness 𝕜 n)` manifold. This theorem is deliberately not a global instance, so the
downgrade applies only in files that opt in with
`attribute [local instance] IsManifold.minSmoothness_of_isRCLikeNormedField`. -/
protected theorem IsManifold.minSmoothness_of_isRCLikeNormedField [IsRCLikeNormedField 𝕜] {n : ℕ∞ω}
    [IsManifold I n M] : IsManifold I (minSmoothness 𝕜 n) M := by
  rwa [_root_.minSmoothness_of_isRCLikeNormedField]

/-! ### Shortcut instances for the orders `1`, `2` and `3`

`IsManifold.one_of_two` and `IsManifold.two_of_three` restate Mathlib's
`IsManifold.instOfNatWithTopENat_1` and `IsManifold.instOfNatWithTopENat_2`, and
`IsManifold.three_of_infty` is the case `3` of `IsManifold.instOfSomeENatTopOfLEInfty`. They are
declared again only for the order in which instances are tried: among instances with the same
priority and the same pattern, the one declared last is tried first. Mathlib's instances
`instIsManifoldOfNatWithTopENatOfMinSmoothness_1` and
`instIsManifoldOfNatWithTopENatOfMinSmoothness` (`Mathlib.Geometry.Manifold.VectorField.Pullback`),
which give the order `n` from the order `minSmoothness 𝕜 n`, are declared later than those above
and so are tried first. A search for `IsManifold I 1 M` then climbs to the order
`minSmoothness 𝕜 3`, trying every class that extends `IsManifold` on the way, before it finds a
hypothesis of order `∞`. The three instances below are declared after both and go from `1` to `2`,
`3` and `∞` directly.

This file imports `Mathlib.Geometry.Manifold.VectorField.Pullback` only so that these instances
come after Mathlib's in every file, whatever the order of that file's imports. -/

/-- A `C^2` manifold is a `C^1` manifold. -/
instance IsManifold.one_of_two [IsManifold I 2 M] : IsManifold I 1 M :=
  .of_le (n := 2) one_le_two

/-- A `C^3` manifold is a `C^2` manifold. -/
instance IsManifold.two_of_three [IsManifold I 3 M] : IsManifold I 2 M :=
  .of_le (n := 3) (by norm_cast)

/-- A smooth manifold is a `C^3` manifold. -/
instance IsManifold.three_of_infty [IsManifold I ∞ M] : IsManifold I 3 M :=
  .of_le (n := ∞) ENat.LEInfty.out

end Regularity

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A charted space is a `C⁰` manifold for the order `0` written as the cast of the natural number
`0`, the form in which `TauCeti.CompactChartAtlas.CkHolderSpace 0` asks for it. -/
instance isManifold_natCast_zero (I : ModelWithCorners 𝕜 E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] : IsManifold I ((0 : ℕ) : WithTop ℕ∞) M := by
  rw [Nat.cast_zero]
  infer_instance

/-- The tangent space at any point of a manifold has the dimension of the model vector space. -/
@[simp]
theorem finrank_tangentSpace (x : M) : Module.finrank 𝕜 (TangentSpace I x) = Module.finrank 𝕜 E :=
  (tangentSpaceCastModel I x).toLinearEquiv.finrank_eq

/-- A finite basis of a tangent space has as many indices as the dimension of the model space. -/
theorem _root_.Module.Basis.card_tangentSpace_eq_finrank_model {x : M} {ι : Type*} [Fintype ι]
    (b : Module.Basis ι 𝕜 (TangentSpace I x)) :
    Fintype.card ι = Module.finrank 𝕜 E :=
  (Module.finrank_eq_card_basis b).symm.trans (TauCeti.finrank_tangentSpace x)

/-- A sum indexed by `Fin (finrank 𝕜 (T_x M))`, such as a sum over the standard orthonormal basis
of a tangent space, of terms of norm at most `A` has norm at most `n A`, with `n` the dimension of
the model space. -/
theorem norm_sum_fin_finrank_tangentSpace_le (x : M) {W : Type*} [SeminormedAddCommGroup W]
    {f : Fin (Module.finrank 𝕜 (TangentSpace I x)) → W} {A : ℝ} (hf : ∀ i, ‖f i‖ ≤ A) :
    ‖∑ i, f i‖ ≤ Module.finrank 𝕜 E * A :=
  (norm_sum_le_of_le _ fun i _ ↦ hf i).trans_eq (by simp)

/-- The dimension `m` of the model space, as a `Fact`, is the dimension of every tangent space. -/
theorem fact_finrank_tangentSpace {m : ℕ} [Fact (Module.finrank 𝕜 E = m)] (x : M) :
    Fact (Module.finrank 𝕜 (TangentSpace I x) = m) :=
  ⟨(finrank_tangentSpace x).trans Fact.out⟩

/-- Over equal base points, `tangentSpaceCast` is heterogeneously the identity. This identifies
tangent vectors over base points that agree only propositionally, for instance when comparing
points of tangent bundles with `Bundle.TotalSpace.ext`. -/
theorem heq_tangentSpaceCast {x y : M} (hxy : x = y) (w : TangentSpace I x) :
    HEq (tangentSpaceCast I x y w) w := by
  subst hxy
  rfl

/-- Identifying a tangent space with itself via `tangentSpaceCast` is the identity. -/
@[simp]
theorem tangentSpaceCast_self {x : M} (w : TangentSpace I x) :
    tangentSpaceCast I x x w = w :=
  (rfl)

/-- Evaluating a basepoint-dependent expression at equal base points and `tangentSpaceCast`-related
tangent vectors gives equal values. -/
theorem apply_eq_of_tangentSpaceCast {β : Sort*} (P : ∀ y : M, TangentSpace I y → β)
    {y₁ y₂ : M} (hy : y₁ = y₂) {v₁ : TangentSpace I y₁} {v₂ : TangentSpace I y₂}
    (hv : tangentSpaceCast I y₁ y₂ v₁ = v₂) : P y₁ v₁ = P y₂ v₂ := by
  subst hy
  rw [tangentSpaceCast_self] at hv
  subst hv
  rfl

/-- Composing two `tangentSpaceCast` identifications across equal base points gives the direct
identification. -/
theorem tangentSpaceCast_trans {x y z : M} (hxy : x = y) (hyz : y = z) (w : TangentSpace I x) :
    tangentSpaceCast I y z (tangentSpaceCast I x y w) = tangentSpaceCast I x z w := by
  subst hxy; subst hyz
  rfl

/-- Two tangent vectors over base points equal to a common point `z` agree under direct transport
between their base points if and only if they agree after transport to `z`. -/
theorem eq_tangentSpaceCast_iff_tangentSpaceCast_eq {x y z : M} (hxz : x = z) (hyz : y = z)
    {u : TangentSpace I x} {v : TangentSpace I y} :
    u = tangentSpaceCast I y x v ↔ tangentSpaceCast I x z u = tangentSpaceCast I y z v := by
  subst hxz; subst hyz
  simp only [tangentSpaceCast_self]

end TauCeti
