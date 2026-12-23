/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.PlaceData
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Congruence
public import TauCeti.MeasureTheory.Measure.HermitianPlace.Finite
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.PlaceData.Lattice.TopFloor
import TauCeti.MeasureTheory.Measure.Haar.ClosedSubgroup
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Bessel
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.SecondCountable

/-!
# The place datum of a lattice at a finite place

At a finite place `A` with ring of integers `O`, the vectors with coordinates in `O` form a lattice,
and the isometries of the split form that preserve it form a compact open group `K`. This file
defines when a place datum (`TauCeti.PlaceData`) is the one given by this lattice
(`TauCeti.PlaceData.IsLatticeDatum`), and constructs such data. The box is `K`; the close pairs are
the pairs of integral vectors congruent modulo the level `M`; the positions are the `y⁻¹ u y k` with
`u` in the unipotent Bessel group `U` and `k` in the principal congruence subgroup `K(M)`; the
measure `μ_H` of the Bessel subgroup `H` gives `K` mass `1`, and the measure of the top floor gives
`K` at least the volume of the units of `O`.

For the measure `μ_H`, the condition of a place datum that `{h | h y ∈ U K}` has mass at most `1`
for every `y` holds because the part of this set in `H` is empty or a right coset of `H ∩ K`.

## Main definitions

* `TauCeti.congruentPairs O g n`: the pairs of vectors `(ω₁, ω₂)` with `ω₁` and `g⁻¹ (ω₁ - ω₂)`
  integral.
* `TauCeti.PlaceData.IsLatticeDatum`: the place datum is the one of the integral vectors.

## Main results

* `TauCeti.isOpen_congruentPairs`, `TauCeti.isCompact_congruentPairs`: the set of congruent pairs is
  open when `O` is, and compact when `O` is.
* `TauCeti.measure_setOf_mul_mem_besselU_mul_le`: for a measure carried by `H` and invariant under
  right translation by `H`, the `h` with `h y ∈ U K(g)` have at most the mass of `K(g)`.
* `TauCeti.HyperbolicBasis.exists_isLatticeDatum`: if the Gram matrix is integral and
  `det T` has modulus `1`, an integral hyperbolic basis for which the coordinate at the last frame
  vector is the coefficient at the second vector of the first pair, and an integral unit fixed by
  the involution, are the basis and the level of a lattice datum.

## Attribution

Adapted from `New.Floors.IntegralPlace.congruentPairs`, `New.Floors.IntegralPlace.IsLatticeData`,
`New.Floors.IntegralPlace.exists_right_invariant_measure_besselH` and
`New.Floors.IntegralPlace.exists_isLatticeData` in `src/New/Spanning/Frames/StandardLevel.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0), which
descends from https://github.com/lsernau/grh-lean (Apache 2.0, Copyright 2026 Anthropic, PBC).
The source constructs the data for one family of Gram matrices, whose integral basis it writes down;
here the Gram matrix and the basis are arbitrary.
-/

public section

open MeasureTheory Matrix Measure
open scoped ENNReal Pointwise

namespace TauCeti

/-- The pairs `(ω₁, ω₂)` of vectors with `ω₁` and `g⁻¹ (ω₁ - ω₂)` integral: pairs of integral
vectors congruent modulo `g`, when the unit `g` is integral. -/
def congruentPairs {A : Type*} [Ring A] (O : Subring A) (g : Aˣ) (n : Type*) :
    Set ((n → A) × (n → A)) :=
  {ω | (∀ i, ω.1 i ∈ O) ∧ ∀ i, ↑g⁻¹ * (ω.1 i - ω.2 i) ∈ O}

section congruentPairs

variable {A : Type*} [Ring A] {O : Subring A} {g : Aˣ} {n : Type*}

/-- Membership in the set of congruent pairs. -/
@[simp]
theorem mem_congruentPairs {ω : (n → A) × (n → A)} : ω ∈ congruentPairs O g n ↔
    (∀ i, ω.1 i ∈ O) ∧ ∀ i, ↑g⁻¹ * (ω.1 i - ω.2 i) ∈ O := .rfl

variable (O g n) in
/-- The pair `(0, 0)` is congruent. -/
theorem zero_mem_congruentPairs : 0 ∈ congruentPairs O g n := by
  simp [O.zero_mem]

variable [TopologicalSpace A] [IsTopologicalRing A] [Finite n]

/-- The set of congruent pairs is open when the ring of integers is. -/
theorem isOpen_congruentPairs (hO : IsOpen (O : Set A)) : IsOpen (congruentPairs O g n) := by
  have h (f : (n → A) × (n → A) → n → A) (hf : Continuous f) : IsOpen {ω | ∀ i, f ω i ∈ O} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i ↦ hO.preimage ((continuous_apply i).comp hf)
  exact (h (fun ω ↦ ω.1) continuous_fst).inter
    (h (fun ω i ↦ ↑g⁻¹ * (ω.1 i - ω.2 i)) (by fun_prop))

omit [Finite n] in
/-- The set of congruent pairs is compact when the ring of integers is. -/
theorem isCompact_congruentPairs (hO : IsCompact (O : Set A)) :
    IsCompact (congruentPairs O g n) := by
  have h_box : IsCompact {x : n → A | ∀ i, x i ∈ O} := by
    simpa [Set.pi] using isCompact_univ_pi fun _ : n ↦ hO
  -- The set is the image of the pairs of integral vectors under `(ω, δ) ↦ (ω, ω - g δ)`.
  convert (h_box.prod h_box).image
    (f := fun ω : (n → A) × (n → A) ↦ (ω.1, fun i ↦ ω.1 i - g * ω.2 i)) (by fun_prop) using 1
  ext ⟨x, y⟩
  simp only [mem_congruentPairs, Set.mem_image, Set.mem_prod, Set.mem_ofPred_eq, Prod.exists,
    Prod.mk.injEq]
  refine ⟨fun h ↦ ⟨x, fun i ↦ ↑g⁻¹ * (x i - y i), h, rfl, by simp⟩, ?_⟩
  rintro ⟨x', δ, ⟨hx, hδ⟩, rfl, rfl⟩
  exact ⟨hx, by simpa using hδ⟩

end congruentPairs

namespace PlaceData

variable {A : Type*} [CommRing A] [StarRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [LocallyCompactSpace A] [MeasureSpace A] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) A} {P : HermitianPlace A} {hT : T.IsHermitian} {ι : Type*}
  [Fintype ι] [DecidableEq ι] {m : ℕ}

/-- A place datum `F` is the **lattice datum** of the integral vectors for a subring `O` of `A`:
the Gram matrix is invertible over `O`, the hyperbolic basis and the level are integral, the box is
the group `K` of integral isometries, `θ_top K` is at least the volume of the units of `O`,
`μ_H K = 1`, the close pairs are the pairs of integral vectors congruent modulo the level `M`, the
positions are the `y⁻¹ u y k` with `u ∈ U` and `k ∈ K(M)`, and the coordinate at the last frame
vector `z` is the pairing with a vector whose own coordinate at `z` is `0`. -/
structure IsLatticeDatum (F : PlaceData P ϱ hT ι m) (O : Subring A) : Prop where
  /-- The Gram matrix is integral. -/
  gram_mem : splitGram ϱ T ∈ O.matrix
  /-- The Gram matrix has an integral inverse. -/
  exists_mul_eq_one : ∃ V ∈ O.matrix, splitGram ϱ T * V = 1
  /-- The hyperbolic basis is integral. -/
  basisMatrix_mem : ∀ i j, F.basisMatrix i j ∈ O
  /-- The level is integral. -/
  level_mem : (F.level : A) ∈ O
  /-- The box is the group of integral isometries. -/
  box_eq : F.box = besselCongruenceSubgroup ϱ T O 1
  /-- `θ_top K` is at least the volume of the units of `O`. -/
  volume_units_le : volume {a : A | ∃ u : Oˣ, ((u : O) : A) = a} ≤ F.topFloorMeasure F.box
  /-- `μ_H K = 1`. -/
  measureH_box : F.measureH F.box = 1
  /-- The close pairs are the pairs of integral vectors congruent modulo the level. -/
  closePairs_eq : F.closePairs = congruentPairs O F.level (BesselIndex ϱ κ)
  /-- The positions are the products of a conjugate of an element of `U` and an element of
  `K(M)`. -/
  positions_eq : F.positions = {x | ∃ y, ∃ u ∈ besselU ϱ T, y⁻¹ * u * y = x} *
    (besselCongruenceSubgroup ϱ T O F.level : Set (unitaryGroupOf (splitGram ϱ T)))
  /-- Some vector `u` with `u_z = 0` satisfies `h(u, x) = x_z` for all `x`. -/
  exists_isotropic : ∃ u : BesselIndex ϱ κ → A,
    star u ᵥ* splitGram ϱ T = Pi.single (besselFrame (Fin.last ϱ)) 1 ∧
      u (besselFrame (Fin.last ϱ)) = 0

end PlaceData

section BesselH

variable {A : Type*} [CommRing A] [StarRing A] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) A} {O : Subring A} {g : Aˣ}
  [MeasurableSpace (unitaryGroupOf (splitGram ϱ T))]
  [MeasurableMul (unitaryGroupOf (splitGram ϱ T))]

/-- Let `η` be a measure on the unitary group, carried by `H` and invariant under right translation
by `H`. For every `y`, the `h` with `h y ∈ U K(g)` have at most the mass of `K(g)`. -/
theorem measure_setOf_mul_mem_besselU_mul_le {η : Measure (unitaryGroupOf (splitGram ϱ T))}
    (hη : ∀ᵐ h ∂η, h ∈ besselH ϱ T) (hη_right : ∀ s ∈ besselH ϱ T, η.map (· * s) = η)
    (y : unitaryGroupOf (splitGram ϱ T)) :
    η {h | h * y ∈ (besselU ϱ T : Set (unitaryGroupOf (splitGram ϱ T))) *
      besselCongruenceSubgroup ϱ T O g} ≤ η (besselCongruenceSubgroup ϱ T O g) := by
  set S : Set (unitaryGroupOf (splitGram ϱ T)) :=
    {h | h ∈ besselH ϱ T ∧ ∃ u ∈ besselU ϱ T, u * h * y ∈ besselCongruenceSubgroup ϱ T O g}
  -- almost every `h` of the set lies in `S`
  have h_le : η {h | h * y ∈ (besselU ϱ T : Set (unitaryGroupOf (splitGram ϱ T))) *
      besselCongruenceSubgroup ϱ T O g} ≤ η S := by
    refine measure_mono_ae (hη.mono fun h hh ⟨u, hu, k, hk, huk⟩ ↦ ⟨hh, u⁻¹, inv_mem hu, ?_⟩)
    have h_eq : u⁻¹ * h * y = k := by
      rw [mul_assoc, ← huk]
      simp
    exact h_eq ▸ hk
  refine h_le.trans ?_
  rcases S.eq_empty_or_nonempty with hS | ⟨h₀, hh₀, u₀, hu₀, hy⟩
  · simp [hS]
  -- `S` is the right coset of `h₀`, and right translation by `h₀` preserves `η`
  calc η S = η.map (MeasurableEquiv.mulRight h₀) S := by
        rw [MeasurableEquiv.coe_mulRight, hη_right h₀ hh₀]
    _ = η ((besselH ϱ T ⊓ besselCongruenceSubgroup ϱ T O g :
          Subgroup (unitaryGroupOf (splitGram ϱ T))) : Set (unitaryGroupOf (splitGram ϱ T))) := by
        rw [MeasurableEquiv.map_apply, show S = _ from
          setOf_exists_mul_mem_besselCongruenceSubgroup_eq hh₀ hu₀ hy]
        congr 1
        ext h
        simp [mem_rightCoset_iff]
    _ ≤ η (besselCongruenceSubgroup ϱ T O g) := measure_mono inf_le_right

end BesselH

section Existence

variable {A : Type*} [CommRing A] [StarRing A] {ϱ : ℕ} {κ ι : Type*} [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) A} {m : ℕ}
  [TopologicalSpace A] [IsTopologicalRing A] [LocallyCompactSpace A] [MeasureSpace A]
  [ContinuousStar A] [PolishSpace A] [BorelSpace A] {P : HermitianPlace A} {O : Subring A}

omit [TopologicalSpace A] [IsTopologicalRing A] [LocallyCompactSpace A] [MeasureSpace A]
  [ContinuousStar A] [PolishSpace A] [BorelSpace A] in
/-- If the middle block has a hyperbolic basis with entries in a star-stable subring `O`, the Gram
matrix of the split form has an inverse with entries in `O`. -/
theorem HyperbolicBasis.exists_splitGram_mul_eq_one (hO : ∀ x ∈ O, star x ∈ O)
    (B : HyperbolicBasis T ι m) (hB : ∀ i j, B.basisMatrix i j ∈ O) :
    ∃ V ∈ O.matrix, splitGram ϱ T * V = 1 := by
  have hG : splitGram 1 (splitGram m (1 : Matrix ι ι A)) ∈ O.matrix :=
    hyperbolicGram_mem_matrix (hyperbolicGram_mem_matrix (one_mem _))
  have hN : T * (B.basisMatrix * (splitGram 1 (splitGram m (1 : Matrix ι ι A)) *
      B.basisMatrixᴴ)) = 1 :=
    mul_eq_one_comm.1 (by
      simpa only [Matrix.mul_assoc] using B.basisMatrix_mul_splitGram_mul_conjTranspose_mul)
  refine ⟨splitGram ϱ (B.basisMatrix * (splitGram 1 (splitGram m (1 : Matrix ι ι A)) *
    B.basisMatrixᴴ)), hyperbolicGram_mem_matrix (Subring.mem_matrix.2 fun i j ↦ ?_), ?_⟩
  · simp only [Matrix.mul_apply, conjTranspose_apply]
    exact O.sum_mem fun k _ ↦ O.mul_mem (hB i k)
      (O.sum_mem fun l _ ↦ O.mul_mem (Subring.mem_matrix.1 hG k l) (hO _ (hB j l)))
  · rw [splitGram_mul_splitGram, hN]
    simp [fromBlocks_one]

/-- **Existence of lattice data.** At a finite place with ring of integers `O`, let the Gram matrix
of the split form be integral, with `det T` of modulus `1`, let `B` be an integral
hyperbolic basis of the middle block for which the coordinate at `z` is the coefficient at the
second vector of the first pair, and let `g` be an integral unit of `A` fixed by the involution.
Then some place datum with basis `B` and level `g` is the lattice datum of the integral vectors. -/
theorem HyperbolicBasis.exists_isLatticeDatum (hP : P.IsFinitePlace O) (hT : T.IsHermitian)
    (B : HyperbolicBasis T ι m) (hB : ∀ i j, B.basisMatrix i j ∈ O)
    (hz : B.basisMatrix (.inr ()) = Pi.single (.inr (.inr 0)) 1)
    (hdet : ∃ u : Aˣ, T.det = u ∧ distribHaarChar A u = 1)
    (hJ : splitGram ϱ T ∈ O.matrix) {g : Aˣ}
    (hg : (g : A) ∈ O) (hg_star : star (g : A) = g) :
    ∃ F : PlaceData P ϱ hT ι m, F.toHyperbolicBasis = B ∧ F.level = g ∧ F.IsLatticeDatum O := by
  have hK := isOpen_besselCongruenceSubgroup (ϱ := ϱ) (T := T) (g := 1) hP.isOpen
  have hKc := isCompact_besselCongruenceSubgroup (ϱ := ϱ) (T := T) (g := 1) hP.isCompact
  obtain ⟨θ, hθ_fin, hθ_mem, hθ_map, hθ_box⟩ :=
    B.exists_measure_floorFixingSubgroup hP hT hB hz hJ
  obtain ⟨η, hη_fin, hη_box, hη_mem, hη_right⟩ :=
    exists_measure_map_mul_right_eq_of_isCompact (isClosed_floorFixingSubgroup T (ϱ + 1)) hK hKc
  let F : PlaceData P ϱ hT ι m :=
    { B with
      exists_det_eq := hdet
      topFloorMeasure := θ
      sFinite_topFloorMeasure := hθ_fin
      ae_topFloorMeasure_mem_floorFixingSubgroup := hθ_mem
      map_topFloorMeasure := hθ_map
      measureH := η
      sFinite_measureH := hη_fin
      neZero_measureH := ⟨fun h ↦ by simp [h] at hη_box⟩
      ae_measureH_mem_besselH := hη_mem
      map_mul_right_measureH := hη_right
      level := g
      star_level := hg_star
      closePairs := congruentPairs O g (BesselIndex ϱ κ)
      isOpen_closePairs := isOpen_congruentPairs hP.isOpen
      zero_mem_closePairs := zero_mem_congruentPairs O g _
      isCompact_closure_closePairs := (isCompact_congruentPairs hP.isCompact).closure
      box := besselCongruenceSubgroup ϱ T O 1
      isCompact_box := hKc
      measureH_setOf_mul_mem_le_one := fun y ↦
        (measure_setOf_mul_mem_besselU_mul_le hη_mem hη_right y).trans_eq hη_box
      positions := {x | ∃ y, ∃ u ∈ besselU ϱ T, y⁻¹ * u * y = x} *
        (besselCongruenceSubgroup ϱ T O g : Set (unitaryGroupOf (splitGram ϱ T)))
      measurableSet_positions :=
        (isOpen_besselCongruenceSubgroup hP.isOpen).mul_left.measurableSet }
  refine ⟨F, rfl, rfl, ?_⟩
  exact
    { gram_mem := hJ
      exists_mul_eq_one := B.exists_splitGram_mul_eq_one hP.star_mem hB
      basisMatrix_mem := hB
      level_mem := hg
      box_eq := rfl
      volume_units_le := hθ_box
      measureH_box := hη_box
      closePairs_eq := rfl
      positions_eq := rfl
      exists_isotropic := ⟨B.middleVector (.inl 0), B.star_middleVector_vecMul_splitGram hz,
        B.middleVector_besselFrame_last hz⟩ }

end Existence

end TauCeti
