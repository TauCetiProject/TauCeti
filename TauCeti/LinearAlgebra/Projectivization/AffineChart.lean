/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Logic.Equiv.PartialEquiv
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import TauCeti.Algebra.GroupWithZero.Fin.Tuple
public import TauCeti.Data.Fin.Tuple.Basic

/-!
# Standard affine charts of projective space

For a division ring `K` and an index type `ι`, the projective space `ℙ K (ι → K)` is covered by
the standard affine opens `U_i = {[v] | v i ≠ 0}`, one for each `i : ι`. For a field `K` and
`ι = Fin (n + 1)`, the homogeneous ratios `[v] ↦ (v (i.succAbove j) / v i)_(j : Fin n)`
identify `U_i` with the affine space `Fin n → K`; the inverse inserts the coordinate `1` in
position `i`, sending `z` to `[Fin.insertNth i 1 z]`. The remaining coordinates are enumerated by
`Fin.succAbove i`.

This file records these charts as partial equivalences `Projectivization.affineChart i`, together
with their transition maps: on the overlap of `U_i` and `U_j`, the transition from the chart of `i`
to the chart of `j` divides the homogeneous coordinates `Fin.insertNth i 1 z` by their `j`-th
entry. These are the algebraic data of the standard atlas of projective space, over an arbitrary
field: once projective space carries its quotient topology, they are the charts and rational
transition maps from which the smooth structure of real projective space and the complex structure
of complex projective space are built.

## Main declarations

* `Projectivization.affineOpen i`: the points whose `i`-th homogeneous coordinate is nonzero;
  `Projectivization.iUnion_affineOpen` says that these sets cover projective space.
* `Projectivization.instNontrivial`: projective space over at least two coordinates has at least
  two points.
* `Projectivization.affineChart i`: the affine chart `U_i ≃ Fin n → K` by homogeneous ratios.
* `Projectivization.affineChart_mk` and `Projectivization.affineChart_symm_apply`: the chart and
  its inverse in homogeneous coordinates.
* `Projectivization.mk_insertNth_affineChart` and
  `Projectivization.insertNth_affineChart_affineChart_symm_removeNth`: normalized homogeneous
  coordinates `Fin.insertNth i 1 (affineChart i x)` on the chart of `i`.
* `Projectivization.rep_div_rep_eq_insertNth_affineChart`: homogeneous ratios on the chart of `j`
  as coordinates of `[Fin.insertNth j 1 z]`.
* `Projectivization.affineChart_symm_zero`: the centre of the chart of `i` is the coordinate point
  `[eᵢ]`, which lies in no other standard affine open
  (`Projectivization.mk_single_mem_affineOpen_iff`); a point is `[eᵢ]` exactly when its other
  homogeneous coordinates vanish (`Projectivization.mk_eq_mk_single_iff`).
* `Projectivization.affineChart_symm_trans_source` and
  `Projectivization.affineChart_symm_trans_apply`: the domain and formula of the transition maps.
* `Projectivization.affineChart_symm_trans_eq_inv_of_ne`: on the projective line, the change
  between the two affine charts is `z ↦ 1 / z`.
* `Projectivization.affineChart_apply_affineChart_symm`: a map of projective spaces given in
  homogeneous coordinates, read in standard affine charts.

## References

* P. Griffiths and J. Harris, *Principles of Algebraic Geometry*, Chapter 0, §1.
-/

public section

open Set

open scoped LinearAlgebra.Projectivization

namespace Projectivization

section AffineOpen

variable {K : Type*} [DivisionRing K] {ι : Type*}

/-- The standard affine open of projective space where the `i`-th homogeneous coordinate is
nonzero. -/
def affineOpen (i : ι) : Set (ℙ K (ι → K)) :=
  {x | x.rep i ≠ 0}

/-- A point lies in the standard affine open of `i` when the `i`-th entry of its chosen
representative is nonzero; see `Projectivization.mk_mem_affineOpen_iff` for arbitrary homogeneous
coordinates. -/
theorem mem_affineOpen_iff (i : ι) (x : ℙ K (ι → K)) : x ∈ affineOpen i ↔ x.rep i ≠ 0 :=
  Iff.rfl

/-- Membership in a standard affine open does not depend on the chosen homogeneous coordinates. -/
@[simp]
theorem mk_mem_affineOpen_iff (i : ι) (v : ι → K) (hv : v ≠ 0) :
    mk K v hv ∈ affineOpen i ↔ v i ≠ 0 := by
  obtain ⟨a, ha⟩ := exists_smul_eq_mk_rep K v hv
  simp [mem_affineOpen_iff, ← ha, Units.smul_def]

/-- Every point of projective space lies in some standard affine open. -/
theorem exists_mem_affineOpen (x : ℙ K (ι → K)) : ∃ i, x ∈ affineOpen i :=
  Function.ne_iff.1 x.rep_ne_zero

/-- The standard affine opens cover projective space. -/
theorem iUnion_affineOpen : ⋃ i, affineOpen (K := K) (ι := ι) i = univ :=
  eq_univ_of_forall fun x ↦ mem_iUnion.2 (exists_mem_affineOpen x)

/-- With a single homogeneous coordinate, as for the projective space of dimension zero, the
standard affine open is the whole space. -/
@[simp]
theorem affineOpen_eq_univ [Subsingleton ι] (i : ι) : affineOpen (K := K) i = univ := by
  refine eq_univ_of_forall fun x ↦ ?_
  obtain ⟨j, hj⟩ := exists_mem_affineOpen x
  rwa [Subsingleton.elim j i] at hj

variable [DecidableEq ι]

/-- The coordinate point `[eₖ]`, the line spanned by the `k`-th standard basis vector, lies in the
standard affine open of `i` exactly when `i = k`. -/
theorem mk_single_mem_affineOpen_iff (k i : ι) :
    mk K (Pi.single k 1) (by simp) ∈ affineOpen i ↔ i = k := by
  rw [mk_mem_affineOpen_iff]
  by_cases h : i = k <;> simp [h]

/-- A point of projective space is the coordinate point `[eₖ]` exactly when all of its homogeneous
coordinates other than the `k`-th vanish. -/
theorem mk_eq_mk_single_iff (k : ι) (v : ι → K) (hv : v ≠ 0) :
    mk K v hv = mk K (Pi.single k 1) (by simp) ↔ ∀ i ≠ k, v i = 0 := by
  rw [mk_eq_mk_iff']
  constructor
  · rintro ⟨a, rfl⟩ i hi
    simp [Pi.single_eq_of_ne hi]
  · intro h
    refine ⟨v k, funext fun i ↦ ?_⟩
    by_cases hi : i = k
    · subst hi
      simp
    · simp [Pi.single_eq_of_ne hi, h i hi]

/-- Distinct standard basis vectors span distinct coordinate points of projective space. -/
theorem mk_single_injective :
    Function.Injective fun k : ι ↦ mk K (Pi.single k 1 : ι → K) (by simp) := by
  intro k k' h
  have h' : mk K (Pi.single k 1 : ι → K) (by simp) = mk K (Pi.single k' 1 : ι → K) (by simp) := h
  exact (mk_single_mem_affineOpen_iff k' k).mp (h' ▸ (mk_single_mem_affineOpen_iff k k).mpr rfl)

end AffineOpen

/-- Projective space over a coordinate space with at least two coordinates has at least two points:
the coordinate points of two distinct indices differ. -/
instance instNontrivial {K : Type*} [DivisionRing K] {ι : Type*} [Nontrivial ι] :
    Nontrivial (ℙ K (ι → K)) := by
  classical
  exact mk_single_injective.nontrivial

variable {K : Type*} [Field K] {n : ℕ}

/-- The standard affine chart of projective space at the coordinate `i`: on the affine open where
the `i`-th homogeneous coordinate is nonzero, it is given by the ratios of the other coordinates to
that one, enumerated by `Fin.succAbove i`. Its inverse sends `z` to `[Fin.insertNth i 1 z]`. -/
noncomputable def affineChart (i : Fin (n + 1)) : PartialEquiv (ℙ K (Fin (n + 1) → K)) (Fin n → K)
    where
  toFun := Projectivization.lift (fun v j ↦ v.val (i.succAbove j) / v.val i) fun a b t h ↦ by
    have ht : t ≠ 0 := by
      rintro rfl
      exact a.property (by simpa using h)
    ext j
    simp [h, mul_div_mul_left _ _ ht]
  invFun z := mk K (Fin.insertNth (α := fun _ ↦ K) i 1 z)
    (Fin.insertNth_ne_zero_of_ne_zero one_ne_zero)
  source := affineOpen i
  target := univ
  map_source' _ _ := mem_univ _
  map_target' z _ := by simp
  left_inv' x hx := by
    induction x using ind with | h v hv =>
    rw [mk_mem_affineOpen_iff] at hx
    exact (mk_eq_mk_iff' K _ _ _ hv).2 ⟨(v i)⁻¹, (Fin.insertNth_one_div_eq_inv_smul i v hx).symm⟩
  right_inv' z _ := by
    ext j
    simp

@[simp]
theorem affineChart_source (i : Fin (n + 1)) : (affineChart (K := K) i).source = affineOpen i :=
  (rfl)

@[simp]
theorem affineChart_target (i : Fin (n + 1)) : (affineChart (K := K) i).target = univ :=
  (rfl)

/-- The standard affine chart in homogeneous coordinates: the ratios of the other coordinates to
the `i`-th one. Outside the chart domain both sides are `0`. -/
@[simp]
theorem affineChart_mk (i : Fin (n + 1)) (v : Fin (n + 1) → K) (hv : v ≠ 0) :
    affineChart i (mk K v hv) = fun j ↦ v (i.succAbove j) / v i :=
  (rfl)

/-- On the chart `j`, the ratio `x.rep i / x.rep j` is the `i`-th homogeneous coordinate of
`[1 : z]` in the coordinate positions of the chart `j`, for `z` the affine coordinates of `x`. -/
theorem rep_div_rep_eq_insertNth_affineChart (i : Fin (n + 1)) {j : Fin (n + 1)}
    {x : ℙ K (Fin (n + 1) → K)} (hj : x ∈ affineOpen j) :
    x.rep i / x.rep j = Fin.insertNth (α := fun _ ↦ K) j 1 (affineChart j x) i := by
  have hx : x = mk K x.rep x.rep_ne_zero := (mk_rep x).symm
  conv_rhs => rw [hx, affineChart_mk,
    Fin.insertNth_one_div_eq_inv_smul j _ ((mem_affineOpen_iff j x).1 hj)]
  simp [div_eq_inv_mul]

/-- The inverse of the standard affine chart sends `z` to `[Fin.insertNth i 1 z]`. -/
@[simp]
theorem affineChart_symm_apply (i : Fin (n + 1)) (z : Fin n → K) :
    (affineChart i).symm z = mk K (Fin.insertNth (α := fun _ ↦ K) i 1 z)
      (Fin.insertNth_ne_zero_of_ne_zero one_ne_zero) :=
  (rfl)

/-- A point of the standard affine open of `i` is spanned by its homogeneous coordinates normalized
to have `i`-th entry `1`, namely `Fin.insertNth i 1 (affineChart i x)`. -/
theorem mk_insertNth_affineChart {i : Fin (n + 1)} {x : ℙ K (Fin (n + 1) → K)}
    (hx : x ∈ affineOpen i) :
    mk K (Fin.insertNth (α := fun _ ↦ K) i 1 (affineChart i x))
      (Fin.insertNth_ne_zero_of_ne_zero one_ne_zero) = x :=
  (affineChart_symm_apply i _).symm.trans ((affineChart i).left_inv (by rwa [affineChart_source]))

/-- Normalized homogeneous coordinates are recovered from the chart: reading a vector with `i`-th
entry `1` in the chart of `i` and inserting the entry `1` again returns it. -/
theorem insertNth_affineChart_affineChart_symm_removeNth {i : Fin (n + 1)} {a : Fin (n + 1) → K}
    (ha : a i = 1) :
    Fin.insertNth (α := fun _ ↦ K) i 1 (affineChart i ((affineChart i).symm (Fin.removeNth i a))) =
      a := by
  rw [(affineChart i).right_inv (by simp), ← ha, Fin.insertNth_self_removeNth]

/-- The centre of the standard affine chart of `i` is the coordinate point `[eᵢ]`, the line spanned
by the `i`-th standard basis vector. -/
theorem affineChart_symm_zero (i : Fin (n + 1)) :
    (affineChart (K := K) i).symm 0 = mk K (Pi.single i 1) (by simp) := by
  rw [affineChart_symm_apply]
  congr 1
  funext j
  rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨j, rfl⟩ <;> simp

/-- The standard affine chart of `i` sends the coordinate point `[eᵢ]` to its centre `0`. -/
theorem affineChart_mk_single (i : Fin (n + 1)) :
    affineChart i (mk K (Pi.single i 1) (by simp)) = 0 := by
  rw [← affineChart_symm_zero]
  exact (affineChart i).right_inv (by simp)

/-- The domain of the transition map from the standard affine chart of `i` to that of `j`
consists of the points whose homogeneous coordinates `Fin.insertNth i 1 z` have nonzero `j`-th
entry. -/
theorem affineChart_symm_trans_source (i j : Fin (n + 1)) :
    ((affineChart (K := K) i).symm.trans (affineChart j)).source =
      {z | Fin.insertNth (α := fun _ ↦ K) i 1 z j ≠ 0} := by
  ext z
  simp

/-- The transition map from the standard affine chart of `i` to that of `j` divides the
homogeneous coordinates `Fin.insertNth i 1 z` by their `j`-th entry. -/
theorem affineChart_symm_trans_apply (i j : Fin (n + 1)) (z : Fin n → K) :
    (affineChart i).symm.trans (affineChart j) z =
      fun k ↦ Fin.insertNth (α := fun _ ↦ K) i 1 z (j.succAbove k) /
        Fin.insertNth (α := fun _ ↦ K) i 1 z j :=
  (rfl)

/-- The change between the two affine charts of the projective line is `z ↦ 1 / z`. -/
theorem affineChart_symm_trans_eq_inv_of_ne {i j : Fin 2} (h : i ≠ j) :
    ⇑((affineChart (K := K) i).symm.trans (affineChart j)) = fun z _ ↦ (z 0)⁻¹ := by
  funext z k
  obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq h
  rw [affineChart_symm_trans_apply, Subsingleton.elim k l]
  dsimp only
  rw [hl, Fin.insertNth_apply_same, Fin.insertNth_apply_of_ne_fin_two h, one_div]


/-- A map `f` of projective spaces sending `[w]` to `[F w]` for `w = Fin.insertNth i 1 z`, read in
the standard affine charts at `i` and `j`: it sends `z` to the homogeneous ratios of `F w` with
respect to its `j`-th coordinate. Outside the domain of the chart at `j` both sides are `0`. -/
theorem affineChart_apply_affineChart_symm {m : ℕ}
    {f : ℙ K (Fin (m + 1) → K) → ℙ K (Fin (n + 1) → K)} {F : (Fin (m + 1) → K) → Fin (n + 1) → K}
    (i : Fin (m + 1)) (j : Fin (n + 1)) (z : Fin m → K)
    (hF : F (Fin.insertNth (α := fun _ ↦ K) i 1 z) ≠ 0)
    (hf : f (mk K (Fin.insertNth (α := fun _ ↦ K) i 1 z)
        (Fin.insertNth_ne_zero_of_ne_zero one_ne_zero)) =
      mk K (F (Fin.insertNth (α := fun _ ↦ K) i 1 z)) hF) :
    affineChart j (f ((affineChart i).symm z)) = fun k ↦
      F (Fin.insertNth (α := fun _ ↦ K) i 1 z) (j.succAbove k) /
        F (Fin.insertNth (α := fun _ ↦ K) i 1 z) j := by
  rw [affineChart_symm_apply, hf, affineChart_mk]

/-- The image of the point `[w]`, for `w = Fin.insertNth i 1 z`, under a map `f` of projective
spaces sending it to `[F w]` lies in the standard affine open at `j` exactly when the `j`-th
coordinate of `F w` is nonzero. -/
theorem apply_affineChart_symm_mem_affineOpen_iff {m : ℕ}
    {f : ℙ K (Fin (m + 1) → K) → ℙ K (Fin (n + 1) → K)} {F : (Fin (m + 1) → K) → Fin (n + 1) → K}
    (i : Fin (m + 1)) (j : Fin (n + 1)) (z : Fin m → K)
    (hF : F (Fin.insertNth (α := fun _ ↦ K) i 1 z) ≠ 0)
    (hf : f (mk K (Fin.insertNth (α := fun _ ↦ K) i 1 z)
        (Fin.insertNth_ne_zero_of_ne_zero one_ne_zero)) =
      mk K (F (Fin.insertNth (α := fun _ ↦ K) i 1 z)) hF) :
    f ((affineChart i).symm z) ∈ affineOpen j ↔ F (Fin.insertNth (α := fun _ ↦ K) i 1 z) j ≠ 0 := by
  rw [affineChart_symm_apply, hf, mk_mem_affineOpen_iff]

end Projectivization
