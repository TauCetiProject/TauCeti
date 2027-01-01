/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Geometry.Manifold.ChartedSpace
public import TauCeti.AlgebraicTopology.Cohomology.Cap.RestrictScalars
public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Field
import TauCeti.AlgebraicTopology.Cohomology.IntegralCup.ULift
import TauCeti.AlgebraicTopology.Singular.LocalHomology.IsFundamentalClass
import TauCeti.Geometry.Manifold.ModelTransport.Finrank

/-!
# The top cohomology of a closed connected manifold

Let `M` be a closed connected topological manifold of dimension `n`, not assumed orientable. Over a
field `k` the top cohomology `Hⁿ(M; k)` is the dual of `Hₙ(M; k)`, by universal coefficients, and
the latter has dimension at most one (`TauCeti.rank_singularHomology_le_one`). So `Hⁿ(M; k)` has
dimension at most one (`TauCeti.rank_singularCohomology_le_one`). In particular `Hⁿ(M; ℤ/2)` has at
most one nonzero class; this is stated for cochains over `ℤ` with values in `ZMod 2`
(`TauCeti.singularCohomology_modTwo_eq_of_ne_zero`).

## Main results

* `TauCeti.rank_singularCohomology_le_one`: `dim Hⁿ(M; k) ≤ 1` over a field `k`.
* `TauCeti.singularCohomology_modTwo_eq_of_ne_zero`: `Hⁿ(M; ℤ/2)` has at most one nonzero class.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Theorem 3.26 and Theorem 3.2
  (top homology of a closed manifold, universal coefficients).
-/

public section

noncomputable section

open CategoryTheory Module MonoidalCategory

universe w

namespace TauCeti

/-- **The top cohomology of a closed connected manifold over a field is at most a line**:
`dim Hⁿ(M; k) ≤ 1` for a compact connected `n`-manifold `M`, orientable or not. -/
theorem rank_singularCohomology_le_one (k : Type w) [Field k] {M : Type w} {E : Type*}
    [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M] {n : ℕ} (hn : finrank ℝ E = n) :
    Module.rank k ((TopCat.of M).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n) ≤
      1 := by
  have : FiniteDimensional ℝ E := .of_locallyCompact_manifold M (modelWithCornersSelf ℝ E)
  -- Rechart `M` on a model space in its own universe.
  let _ : ChartedSpace (EuclideanSpace ℝ (ULift.{w} (Fin n))) M :=
    ChartedSpace.ofFinrankEq (𝕜 := ℝ) (E := E) M (by simp [hn])
  have h := rank_singularHomology_le_one (M := M) (E := EuclideanSpace ℝ (ULift.{w} (Fin n)))
    (n := n) (by simp) k
  have := Module.rank_lt_aleph0_iff.1 (h.trans_lt Cardinal.one_lt_aleph0)
  rw [((TopCat.of M).singularCohomologyDualEquiv (k := k) n).rank_eq, ← finrank_eq_rank,
    Subspace.dual_finrank_eq, finrank_eq_rank]
  exact h

/-- Two nonzero vectors of a space of dimension at most one over `ZMod 2` are equal. -/
private theorem eq_of_ne_zero_of_rank_le_one {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (h : Module.rank (ZMod 2) V ≤ 1) {x y : V} (hx : x ≠ 0) (hy : y ≠ 0) : x = y := by
  obtain ⟨v, hv⟩ := rank_le_one_iff.1 h
  have hone (r : ZMod 2) (hr : r ≠ 0) : r = 1 := by revert r; decide
  have key {z : V} (hz : z ≠ 0) : z = v := by
    obtain ⟨r, rfl⟩ := hv z
    rw [hone r (left_ne_zero_of_smul hz), one_smul]
  exact (key hx).trans (key hy).symm

variable {M : Type} {E : Type*} [TopologicalSpace M] [T2Space M]
  [CompactSpace M] [ConnectedSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M]

/-- **The top cohomology modulo two has at most one nonzero class.** Let `M` be a closed connected
`n`-manifold. Two nonzero classes in the singular cohomology `Hⁿ(M; ℤ/2)` are equal. -/
theorem singularCohomology_modTwo_eq_of_ne_zero {n : ℕ} (hn : finrank ℝ E = n)
    {a b : (TopCat.of M).singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ (ZMod 2)) n}
    (ha : a ≠ 0) (hb : b ≠ 0) : a = b := by
  let X := TopCat.of M
  let f := Int.castRingHom (ZMod 2)
  -- The `ℤ`-linear structure found by instance search is equal to that of a category of modules.
  suffices ∀ (L : Linear ℤ (ModuleCat.{0} ℤ)) (a b : @TopCat.singularCohomology _ _ _ _
      (ModuleCat.of ℤ ℤ) ℤ _ L (ModuleCat.of ℤ (ZMod 2)) X n), a ≠ 0 → b ≠ 0 → a = b from
    this _ a b ha hb
  clear! a b
  intro L a b ha hb
  obtain rfl := Subsingleton.elim L ModuleCat.instLinear
  let _ : Linear ℤ (ModuleCat.{0} ℤ) := ModuleCat.instLinear
  -- Change the chain coefficients to `ULift ℤ`, read `ZMod 2` as the restriction of scalars of
  -- the unit module, and then read the cochains over `ℤ` as cochains over `ZMod 2`.
  let v : ModuleCat.of ℤ (ZMod 2) ≅
      (ModuleCat.restrictScalars f).obj (𝟙_ (ModuleCat.{0} (ZMod 2))) :=
    (AddEquiv.toIntLinearEquiv (M := ModuleCat.of ℤ (ZMod 2))
      (M₂ := (ModuleCat.restrictScalars f).obj (𝟙_ (ModuleCat.{0} (ZMod 2))))
      (AddEquiv.refl (ZMod 2))).toModuleIso
  let e := X.singularCohomologyChainCoefficientIso ℤ (ModuleCat.of ℤ (ZMod 2)) integralCoeffIso n ≪≫
    X.singularCohomologyValueIso ℤ v n ≪≫
      (asIso (X.restrictScalarsCohomologyMap f (ModuleCat.uliftUnitToRestrictScalars f) n)).symm
  -- A space of dimension at most one over `ZMod 2` has at most one nonzero vector.
  have key {x y : X.singularCohomology (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2)
      (ModuleCat.of (ZMod 2) (ZMod 2)) n} (hx : x ≠ 0) (hy : y ≠ 0) : x = y :=
    eq_of_ne_zero_of_rank_le_one (rank_singularCohomology_le_one (ZMod 2) hn) hx hy
  exact e.toLinearEquiv.injective (key (e.toLinearEquiv.map_ne_zero_iff.2 ha)
    (e.toLinearEquiv.map_ne_zero_iff.2 hb))

end TauCeti
