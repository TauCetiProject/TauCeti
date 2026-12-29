/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.LaurentPolynomial
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Algebra.Group.Pointwise
import TauCeti.Algebra.Group.Pi.Lemmas
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.DieudonneDeterminant
import TauCeti.RingTheory.Huber.LaurentSeries
import TauCeti.RingTheory.LaurentSeries.Basic
import TauCeti.RingTheory.PowerSeries.ValuationTopology
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Basic
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Elementary

/-!
# Polynomial representatives of general linear loop cosets

Over a field, every invertible Laurent-series matrix is a Laurent-polynomial
invertible matrix times a power-series invertible matrix. Transvections and
approximation put the elementary factor in the closure of the polynomial loop group.
The elementary-diagonal decomposition
`TauCeti.exists_mem_elementarySubgroup_eq_mul_diagGL_mulSingle` reduces the remaining factor
to the splitting of a Laurent-series unit by `TauCeti.LaurentSeries.exists_eq_unitX_zpow_mul`.
Openness of the positive loop subgroup then gives an actual factorization.
-/

public section

open scoped LaurentPolynomial LaurentSeries PowerSeries Pointwise

namespace TauCeti.Matrix.GeneralLinearGroup

open _root_.Matrix.GeneralLinearGroup (map)
open scoped TauCeti.PowerSeries.WithValuationTopology

/-- The image of the power-series general linear group in Laurent-series matrices is open. -/
theorem isOpen_range_map_ofPowerSeries {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] :
    IsOpen (Set.range
      (map (HahnSeries.ofPowerSeries ℤ K) : GL ι K⟦X⟧ →* GL ι K⸨X⸩)) := by
  have h : Topology.IsOpenEmbedding (HahnSeries.ofPowerSeries ℤ K) := by
    refine ⟨TauCeti.PowerSeries.WithValuationTopology.isEmbedding_coe, ?_⟩
    rw [← RingHom.coe_range, RingHom.range_eq_map]
    exact TauCeti.Huber.LaurentSeries.isOpen_powerSeries_as_subring K
  exact h.generalLinearGroup_map.isOpen_range

end TauCeti.Matrix.GeneralLinearGroup

namespace Matrix.GeneralLinearGroup

open TauCeti

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

/-- A Laurent-series invertible matrix over a field is a Laurent-polynomial invertible matrix
times a power-series invertible matrix. -/
theorem exists_map_toLaurentSeries_mul_map_ofPowerSeries (g : GL ι K⸨X⸩) :
    ∃ (p : GL ι K[T;T⁻¹]) (q : GL ι K⟦X⟧),
      map LaurentPolynomial.toLaurentSeries p * map (HahnSeries.ofPowerSeries ℤ K) q = g := by
  classical
  let f := LaurentPolynomial.toLaurentSeries (R := K)
  let j := HahnSeries.ofPowerSeries ℤ K
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨1, 1, Subsingleton.elim _ _⟩
  obtain ⟨i⟩ := hι
  obtain ⟨s, hs, t, hg⟩ := exists_mem_elementarySubgroup_eq_mul_diagGL_mulSingle i g
  let d := (t : K⸨X⸩).order
  let m := LaurentPolynomial.genericUnit K ^ d
  have hm : Units.map (f : K[T;T⁻¹] →* K⸨X⸩) m = TauCeti.LaurentSeries.unitX ^ d := by
    apply Units.ext
    simp only [m, f, Units.coe_map, MonoidHom.coe_ofClass,
      LaurentPolynomial.genericUnit_zpow_val, LaurentPolynomial.toLaurentSeries_T,
      TauCeti.LaurentSeries.val_unitX_zpow]
  let p : GL ι K[T;T⁻¹] := GeneralLinearGroup.diagonal (Pi.mulSingle i m)
  have hs' : s ∈ (map f : GL ι K[T;T⁻¹] →* GL ι K⸨X⸩).range.topologicalClosure := by
    have hf := LaurentPolynomial.denseRange_toLaurentSeries (K := K)
    simpa only [map] using hf.elementarySubgroup_le_topologicalClosure_range_map hs
  obtain ⟨u, hu⟩ := TauCeti.LaurentSeries.exists_eq_unitX_zpow_mul t
  let q : GL ι K⟦X⟧ := GeneralLinearGroup.diagonal (Pi.mulSingle i u)
  have hd : map f p * map j q = GeneralLinearGroup.diagonal (Pi.mulSingle i t) := by
    dsimp only [p, q]
    rw [map_diagGL, map_diagGL]
    have hp := map_comp_mulSingle (Units.map (f : K[T;T⁻¹] →* K⸨X⸩)) i m
    have hq := map_comp_mulSingle (Units.map (j : K⟦X⟧ →* K⸨X⸩)) i u
    dsimp only [Function.comp_def] at hp hq
    rw [hp, hq, hm, ← map_mul, ← Pi.mulSingle_mul]
    exact congrArg (fun v ↦ GeneralLinearGroup.diagonal (Pi.mulSingle i v)) hu.symm
  have hg' : g ∈ closure (Set.range (map f : GL ι K[T;T⁻¹] →* GL ι K⸨X⸩)) *
      Set.range (map j : GL ι K⟦X⟧ →* GL ι K⸨X⸩) := by
    rw [hg, ← hd, ← mul_assoc]
    have hp := (map f).range.le_topologicalClosure ⟨p, rfl⟩
    exact Set.mul_mem_mul (mul_mem hs' hp) ⟨q, rfl⟩
  rw [TauCeti.Matrix.GeneralLinearGroup.isOpen_range_map_ofPowerSeries.closure_mul] at hg'
  obtain ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, hab⟩ := hg'
  exact ⟨a, b, hab⟩

end Matrix.GeneralLinearGroup
