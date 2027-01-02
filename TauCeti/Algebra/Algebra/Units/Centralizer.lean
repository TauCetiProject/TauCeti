/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.LinearAlgebra.Dimension.Free
public import TauCeti.Algebra.Algebra.Units.Hom
import Mathlib.RingTheory.Norm.Defs
import TauCeti.GroupTheory.Index.Quotient

/-!
# Centralizers of units modulo scalars

Let `D` be an algebra over an integral domain `K` that is free of finite rank `n > 0` as a module.
If a unit `g` of `D` commutes with a unit `x` up to a scalar, `x g x⁻¹ = c g`, then taking norms
gives `c ^ n = 1`, so there are only finitely many possibilities for `c`. Hence the image of the
centralizer of `g` in `Dˣ ⧸ Kˣ` has finite index in the centralizer of the image of `g`. The two
can differ: in the quaternions over `ℝ`, the units `i` and `j` commute modulo scalars.
-/

public section

open Module Subgroup

/-- **Centralizers modulo scalars.** Let `D` be an algebra over an integral domain `K`, free
of finite rank as a module. The image in `Dˣ ⧸ Kˣ` of the centralizer of a unit `g` has finite index
in the centralizer of the image of `g`. -/
instance Subgroup.isFiniteRelIndex_map_centralizer_range_unitsMap_algebraMap
    {K D : Type*} [CommRing K] [IsDomain K] [Ring D] [Algebra K D] [Module.Free K D]
    [Module.Finite K D] (g : Dˣ) :
    ((centralizer {g}).map
      (QuotientGroup.mk' (Units.map (algebraMap K D : K →* D)).range)).IsFiniteRelIndex
      (centralizer {(g : Dˣ ⧸ (Units.map (algebraMap K D : K →* D)).range)}) := by
  refine isFiniteRelIndex_map_centralizer ?_
  cases subsingleton_or_nontrivial D
  · exact Set.toFinite _
  have : NeZero (finrank K D) := ⟨finrank_pos.ne'⟩
  have : Finite (rootsOfUnity (finrank K D) K) := inferInstance
  refine ((Set.finite_coe_iff.1 this).image (Units.map (algebraMap K D : K →* D))).subset ?_
  rintro _ ⟨⟨x, rfl⟩, h⟩
  obtain ⟨y, hy⟩ := isConj_iff.1 h
  refine ⟨x, (mem_rootsOfUnity _ _).2 (Units.ext ?_), rfl⟩
  have h_norm := congrArg (Units.map (Algebra.norm K : D →* K)) hy
  rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm, map_mul, right_eq_mul] at h_norm
  simpa [Algebra.norm_algebraMap] using congrArg Units.val h_norm
