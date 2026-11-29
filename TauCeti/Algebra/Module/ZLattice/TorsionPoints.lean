/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Separation.Basic
import TauCeti.Analysis.SpecialFunctions.Complex.Circle.Basic

/-!
# Torsion points modulo a lattice and density of torsion points

For a `ℤ`-submodule `L` of an additive commutative group `V`, the submodule of **torsion points
modulo `L`** (`Submodule.torsionPoints L`) is `{a : V | ∃ n ≠ 0, n • a ∈ L}`, the preimage in `V`
of the torsion subgroup of `V ⧸ L`.

When `L` is finitely generated over `ℤ` and `V` is a complex normed space, the `n`-torsion points
modulo `L` have finitely many classes in `V ⧸ L`, so any function on `L.torsionPoints` factoring
through `V ⧸ L` takes finitely many values on `{x | n • x ∈ L}`
(`Submodule.finite_range_nsmul_torsionPoints`). When `L` is a full lattice in a
finite-dimensional complex normed space `V`, any continuous function vanishing on `L.torsionPoints`
is identically zero (`Continuous.eq_zero_of_torsionPoints`).

## Main definitions

* `Submodule.torsionPoints`: the `ℤ`-submodule of vectors with a positive natural multiple in `L`.

## Main results

* `Submodule.mem_torsionPoints_iff`, `Submodule.le_torsionPoints`,
  `Submodule.mem_torsionPoints_of_mem`: membership and inclusion API for `Submodule.torsionPoints`.
* `Submodule.finite_range_nsmul_torsionPoints`: finiteness of the image of a `V ⧸ L`-periodic
  function on `n`-torsion points.
* `Continuous.eq_zero_of_small_mesh`: a continuous function vanishing on lattices of arbitrarily
  small mesh is zero.
* `Continuous.eq_zero_of_torsionPoints`: a continuous function vanishing on all torsion points
  modulo a full lattice is zero.

## Provenance

Adapted from `New.ThetaTori.torsionPoints`, `New.ThetaTori.eq_zero_of_small_mesh`, and
`New.ThetaTori.eq_zero_of_torsionPoints` (file `src/Lib/Shimura/GoodReduction/TorsionSizes.lean`)
in grh-lean (https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026
Anthropic, PBC). `Continuous.eq_zero_of_torsionPoints` is stated for continuous functions.
-/

public section

noncomputable section

open Filter Function Module Set Submodule

namespace Submodule

section Basic

variable {V : Type*} [AddCommGroup V]

/-- The `ℤ`-submodule of vectors `a ∈ V` with `n • a ∈ L` for some `n ≠ 0`: the preimage in `V` of
the torsion subgroup of `V ⧸ L`. -/
def torsionPoints (L : Submodule ℤ V) : Submodule ℤ V :=
  ((Submodule.torsion' ℤ (V ⧸ L) (nonZeroDivisors ℕ)).comap L.mkQ).copy
    {a : V | ∃ n ≠ (0 : ℕ), n • a ∈ L}
    (by
      ext a
      simp [mem_nonZeroDivisors_iff_ne_zero, ← Submodule.Quotient.mk_smul])

/-- A vector lies in `L.torsionPoints` if and only if some positive natural multiple lies in `L`. -/
@[simp]
theorem mem_torsionPoints_iff {L : Submodule ℤ V} {a : V} :
    a ∈ L.torsionPoints ↔ ∃ n ≠ (0 : ℕ), n • a ∈ L := Iff.rfl

/-- Every element of `L` is a torsion point modulo `L`. -/
theorem le_torsionPoints (L : Submodule ℤ V) : L ≤ L.torsionPoints :=
  fun _ ha ↦ ⟨1, one_ne_zero, by simpa using ha⟩

/-- An element of `L` lies in `L.torsionPoints`. -/
theorem mem_torsionPoints_of_mem {L : Submodule ℤ V} {a : V} (ha : a ∈ L) :
    a ∈ L.torsionPoints :=
  L.le_torsionPoints ha

end Basic

/-- A function on `L.torsionPoints` that factors through `V ⧸ L` takes finitely many values on the
points `x` with `n • x ∈ L`, for `n ≠ 0`, whenever `L` is finitely generated over `ℤ`. -/
theorem finite_range_nsmul_torsionPoints {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {L : Submodule ℤ V} [Module.Finite ℤ L] {α : Type*} {p : L.torsionPoints → α}
    {n : ℕ} (hn : n ≠ 0) (hp : p.FactorsThrough fun x : L.torsionPoints ↦ L.mkQ x) :
    (range fun x : L.comap (n • L.torsionPoints.subtype) ↦ p x).Finite := by
  let f : V →ₗ[ℤ] V ⧸ L := L.mkQ ∘ₗ (((n : ℂ)⁻¹ • (LinearMap.id : V →ₗ[ℂ] V)).restrictScalars ℤ)
  let M : Submodule ℤ (V ⧸ L) := L.map f
  have hM : (M : Set (V ⧸ L)).Finite := by
    have hLfg : L.FG := by
      simpa only [Submodule.map_top, Submodule.range_subtype] using
        (Module.Finite.fg_top (R := ℤ) (M := L)).map L.subtype
    have hfin : Module.Finite ℤ M := Module.Finite.iff_fg.mpr (hLfg.map f)
    have htor : Module.IsTorsion ℤ M := fun ⟨y, hy⟩ ↦ by
      refine ⟨⟨(n : ℤ), mem_nonZeroDivisors_iff_ne_zero.mpr (Int.natCast_ne_zero.mpr hn)⟩, ?_⟩
      obtain ⟨l, hl, rfl⟩ := hy
      ext
      simp only [Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero, f, LinearMap.comp_apply,
        LinearMap.restrictScalars_apply, LinearMap.smul_apply, LinearMap.id_apply, mkQ_apply,
        ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Submonoid.smul_def,
        natCast_zsmul]
      rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn),
        one_smul]
      exact hl
    have _ : Finite M := Module.finite_of_fg_torsion M htor
    exact Set.toFinite _
  refine (hM.image (extend (fun x : L.torsionPoints ↦ L.mkQ x) p (p ∘ 0))).subset
    (range_subset_iff.mpr fun x ↦ ⟨L.mkQ x, ⟨n • (x : V), x.property, ?_⟩, hp.extend_apply ..⟩)
  simp only [f, LinearMap.comp_apply, LinearMap.restrictScalars_apply, LinearMap.smul_apply,
    LinearMap.id_apply, mkQ_apply]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn), one_smul]

end Submodule

namespace Continuous

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {L : Submodule ℤ V} [DiscreteTopology L] [IsZLattice ℝ L]

/-- A continuous function on `V` that vanishes on lattices of arbitrarily small mesh is zero: if
for continuous `ℂ`-linear maps `d` arbitrarily close to `0` there is a left inverse `c` of `d`
such that `f` vanishes on `c ⁻¹' L`, then `f = 0`. -/
theorem eq_zero_of_small_mesh {f : V → ℂ} (hf : Continuous f)
    (h_small : ∃ᶠ d : V →L[ℂ] V in nhds 0, ∃ c : V →L[ℂ] V,
      (∀ y : V, c (d y) = y) ∧ ∀ y : V, c y ∈ L → f y = 0) :
    f = 0 := by
  let b := (Module.finBasis ℤ L).ofZLatticeBasis ℝ
  let K : Set V := Metric.closedBall 0 (∑ i, ‖b i‖)
  have hK : IsCompact K := isCompact_closedBall _ _
  have h_cover (x : V) : ∃ l ∈ L, x + l ∈ K := by
    refine ⟨-ZSpan.floor b x, ((Module.finBasis ℤ L).ofZLatticeBasis_span ℝ).le
      (-ZSpan.floor b x).property, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, ← sub_eq_add_neg]
    simpa only [ZSpan.fract_apply] using ZSpan.norm_fract_le b x
  funext z
  by_contra hz
  have h_open : IsOpen {p : (V →L[ℂ] V) × V | f (z - p.1 p.2) ≠ 0} := by
    have hcont : Continuous fun p : (V →L[ℂ] V) × V ↦ f (z - p.1 p.2) :=
      hf.comp (continuous_const.sub (isBoundedBilinearMap_apply.continuous))
    exact isOpen_compl_singleton.preimage hcont
  obtain ⟨U, W, hU, _, h0U, hKW, hUW⟩ :=
    generalized_tube_lemma (s := {(0 : V →L[ℂ] V)}) (t := K) isCompact_singleton hK h_open
      (by
        rintro ⟨d, u⟩ ⟨hd, _⟩
        simp only [Set.mem_singleton_iff] at hd
        subst hd
        simpa using hz)
  have h_ne : ∀ᶠ d : V →L[ℂ] V in nhds 0, ∀ u ∈ K, f (z - d u) ≠ 0 :=
    Filter.mem_of_superset (hU.mem_nhds (h0U rfl)) fun d hd u hu ↦
      hUW (Set.mk_mem_prod hd (hKW hu))
  refine h_small (h_ne.mono fun d hd ⟨c, hcd, h_zero⟩ ↦ ?_)
  obtain ⟨l, hl, hu⟩ := h_cover (c z)
  have hcz : c (z - d (c z + l)) ∈ L := by
    rw [map_sub, hcd, sub_add_cancel_left]
    exact neg_mem hl
  exact hd _ hu (h_zero _ hcz)

/-- A continuous function on `V` that vanishes at all torsion points of `V ⧸ L` is zero. -/
theorem eq_zero_of_torsionPoints {f : V → ℂ} (hf : Continuous f)
    (h_zero : ∀ x : L.torsionPoints, f x = 0) : f = 0 := by
  have h_mesh : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • (1 : V →L[ℂ] V)) atTop (nhds 0) :=
    tendsto_inv_atTop_nhds_zero_nat.zero_smul_const 1
  have h_small : ∃ᶠ d : V →L[ℂ] V in nhds 0, ∃ c : V →L[ℂ] V,
      (∀ y : V, c (d y) = y) ∧ ∀ y : V, c y ∈ L → f y = 0 := by
    refine h_mesh.frequently ((eventually_ne_atTop 0).frequently.mono fun n hn ↦ ?_)
    refine ⟨n • (1 : V →L[ℂ] V), fun y ↦ ?_, fun y hy ↦ h_zero ⟨y, n, hn, hy⟩⟩
    simp only [_root_.smul_apply, one_apply_eq_self, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      mul_inv_cancel₀ (Nat.cast_ne_zero (R := ℝ).mpr hn), one_smul]
  exact hf.eq_zero_of_small_mesh (L := L) h_small

end Continuous

end
