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
import TauCeti.Algebra.Group.Units.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Elementary
import TauCeti.RingTheory.LaurentSeries.Basic

/-!
# Polynomial representatives of general linear loop cosets

Over a field, every invertible Laurent-series matrix is a Laurent-polynomial
invertible matrix times a power-series invertible matrix. Transvections and
approximation put the determinant-one part in the closure of the polynomial
loop group, using `Matrix.SpecialLinearGroup.elementary_eq_top_of_field` and
`LaurentPolynomial.denseRange_toLaurentSeries`. The determinant contributes a Laurent monomial
and a power-series unit by `TauCeti.LaurentSeries.exists_eq_unitX_zpow_mul`. Openness of the
positive loop subgroup then gives an actual factorization.
-/

public section

open scoped LaurentPolynomial LaurentSeries PowerSeries Pointwise

namespace Matrix.GeneralLinearGroup

open TauCeti

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

/-- Every determinant-one Laurent-series matrix is in the closure of the polynomial loop
group for the topology on matrix units. -/
theorem ker_det_le_topologicalClosure_range_map_toLaurentSeries :
    (det : GL ι K⸨X⸩ →* K⸨X⸩ˣ).ker ≤
      (map (LaurentPolynomial.toLaurentSeries (R := K)) : GL ι K[T;T⁻¹] →*
        GL ι K⸨X⸩).range.topologicalClosure := by
  rw [← SpecialLinearGroup.elementary_eq_top_iff.mp
    (SpecialLinearGroup.elementary_eq_top_of_field ι K⸨X⸩), elementarySubgroup_def]
  rw [Subgroup.closure_le]
  rintro _ ⟨i, j, hij, c, rfl⟩
  have hcontinuous : Continuous (transvectionUnit hij : K⸨X⸩ → GL ι K⸨X⸩) := by
    apply Units.continuous_iff.mpr
    simp only [Function.comp_def, transvectionUnit_inv, coe_transvectionUnit_eq_one_add_single]
    constructor <;> refine continuous_matrix fun i j ↦ ?_ <;>
      simp only [Matrix.add_apply, Matrix.single_apply] <;> split_ifs <;> fun_prop
  have hc : c ∈ closure (Set.range (LaurentPolynomial.toLaurentSeries (R := K))) :=
    LaurentPolynomial.denseRange_toLaurentSeries c
  refine closure_mono ?_ (mem_closure_image hcontinuous.continuousAt hc)
  rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
  exact ⟨transvectionUnit hij p, map_transvectionUnit _ _ _⟩

/-- The image of the power-series general linear group in Laurent-series matrices is open. -/
theorem isOpen_range_map_ofPowerSeries :
    IsOpen (Set.range
      (map (HahnSeries.ofPowerSeries ℤ K) : GL ι K⟦X⟧ →* GL ι K⸨X⸩)) := by
  let O : Set (Matrix ι ι K⸨X⸩) := (Set.range (HahnSeries.ofPowerSeries ℤ K)).matrix
  have hO : IsOpen (O : Set (Matrix ι ι K⸨X⸩)) := by
    apply IsOpen.matrix
    convert Valued.isOpen_valuationSubring K⸨X⸩ using 1
    ext x
    exact TauCeti.LaurentSeries.mem_range_ofPowerSeries_iff.trans
      (_root_.LaurentSeries.valuation_le_one_iff (K := K)).symm
  convert (hO.preimage Units.continuous_val).inter
    (hO.preimage Units.continuous_coe_inv) using 1
  ext g
  constructor
  · rintro ⟨a, rfl⟩
    rw [Set.mem_inter_iff, Set.mem_preimage, Set.mem_preimage, ← map_inv]
    exact ⟨fun i j ↦ ⟨a i j, rfl⟩, fun i j ↦ ⟨a⁻¹ i j, rfl⟩⟩
  · rintro ⟨ha, hb⟩
    apply exists_units_map_eq_of_mem_range (f := (HahnSeries.ofPowerSeries ℤ K).mapMatrix)
      (Matrix.map_injective HahnSeries.ofPowerSeries_injective)
    · exact ⟨Matrix.of fun i j ↦ (ha i j).choose,
        Matrix.ext fun i j ↦ (ha i j).choose_spec⟩
    · exact ⟨Matrix.of fun i j ↦ (hb i j).choose,
        Matrix.ext fun i j ↦ (hb i j).choose_spec⟩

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
  let d := (det g : K⸨X⸩).order
  let m := LaurentPolynomial.genericUnit K ^ d
  have hm : Units.map (f : K[T;T⁻¹] →* K⸨X⸩) m = TauCeti.LaurentSeries.unitX ^ d := by
    apply Units.ext
    simp only [m, f, Units.coe_map, MonoidHom.coe_ofClass,
      LaurentPolynomial.genericUnit_zpow_val, LaurentPolynomial.toLaurentSeries_T,
      TauCeti.LaurentSeries.val_unitX_zpow]
  let p : GL ι K[T;T⁻¹] := GeneralLinearGroup.diagonal (Pi.mulSingle i m)
  let s := g * GeneralLinearGroup.diagonal (Pi.mulSingle i (det g)⁻¹)
  have hs : s ∈ (map f : GL ι K[T;T⁻¹] →* GL ι K⸨X⸩).range.topologicalClosure :=
    ker_det_le_topologicalClosure_range_map_toLaurentSeries
      (MonoidHom.mem_ker.mpr (by simp [s]))
  obtain ⟨u, hu⟩ := TauCeti.LaurentSeries.exists_eq_unitX_zpow_mul (det g)
  let q : GL ι K⟦X⟧ := GeneralLinearGroup.diagonal (Pi.mulSingle i u)
  have hd : map f p * map j q = GeneralLinearGroup.diagonal (Pi.mulSingle i (det g)) := by
    dsimp only [p, q]
    rw [map_diagGL, map_diagGL]
    have hp := map_comp_mulSingle (Units.map (f : K[T;T⁻¹] →* K⸨X⸩)) i m
    have hq := map_comp_mulSingle (Units.map (j : K⟦X⟧ →* K⸨X⸩)) i u
    dsimp only [Function.comp_def] at hp hq
    rw [hp, hq, hm, ← map_mul, ← Pi.mulSingle_mul]
    exact congrArg (fun v ↦ GeneralLinearGroup.diagonal (Pi.mulSingle i v)) hu.symm
  have hg : g = (s * map f p) * map j q := by
    rw [mul_assoc, hd]
    dsimp only [s]
    rw [mul_assoc, ← map_mul, ← Pi.mulSingle_mul]
    simp
  have hg' : g ∈ closure (Set.range (map f : GL ι K[T;T⁻¹] →* GL ι K⸨X⸩)) *
      Set.range (map j : GL ι K⟦X⟧ →* GL ι K⸨X⸩) := by
    rw [hg]
    have hp := (map f).range.le_topologicalClosure ⟨p, rfl⟩
    exact Set.mul_mem_mul (mul_mem hs hp) ⟨q, rfl⟩
  rw [isOpen_range_map_ofPowerSeries.closure_mul] at hg'
  obtain ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, hab⟩ := hg'
  exact ⟨a, b, hab⟩

end Matrix.GeneralLinearGroup
