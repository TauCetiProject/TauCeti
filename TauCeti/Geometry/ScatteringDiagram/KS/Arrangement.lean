/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.PositiveDegrees.Basic
public import TauCeti.Geometry.Convex.PolyhedralComplex.AmbientSubdivision
import TauCeti.Analysis.Convex.Polyhedron.SignCell.Interior
import TauCeti.Geometry.Convex.PolyhedralComplex.LocalSigns

/-!
# Bounded-degree hyperplane arrangements

In a real space with integral dual lattice, evaluation on the nonzero degrees up to a cutoff
defines a finite conical subdivision. Signs are constant on the relative interior of each
cell. Its walls cover precisely the retained degree hyperplanes, and increasing the cutoff
subdivides the complex. These are the supports for assigning scattering labels by sign
factorization. The cells may have lineality, and the degree monoid may be nonsaturated.

## References

* T. Bridgeland, *Scattering diagrams, Hall algebras and stability conditions*, §§2–3,
  [arXiv:1603.00416v4](https://arxiv.org/abs/1603.00416v4).
* Adapted from `Mei/Geometry/ScatteringDiagram/KS/{Arrangement,LocalSigns}.lean` in
  [yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
  `b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
  Original copyright (c) 2026 Mei contributors. Original author: Codex.
-/

public section

namespace TauCeti.PositiveDegrees

open Set TauCeti.Convex TauCeti.FinitePolyhedralComplex

variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : (N →+ ℤ) →+ V} (d : PositiveDegrees N) (h : Toric.IsIntegralLattice i)

private noncomputable def arrangementRows (k : ℕ) (n : ↥(d.cutoff k \ {0})) :
    V →L[ℝ] ℝ :=
  let := h.finiteDimensional
  (h.realCharacter (AddMonoidHom.eval (n : N))).toContinuousLinearMap

private theorem arrangementRows_apply (k : ℕ) (n : ↥(d.cutoff k \ {0})) (x : V) :
    d.arrangementRows h k n x = h.realCharacter (AddMonoidHom.eval (n : N)) x :=
  rfl

private theorem arrangementRows_toContinuousAffineMap_apply (k : ℕ) (n : ↥(d.cutoff k \ {0}))
    (x : V) :
    (d.arrangementRows h k n).toContinuousAffineMap x =
      h.realCharacter (AddMonoidHom.eval (n : N)) x := by
  rw [ContinuousLinearMap.coe_toContinuousAffineMap, arrangementRows_apply]

private theorem arrangementRows_rational (k : ℕ) (n : ↥(d.cutoff k \ {0})) :
    Toric.IsRationalFunctional h (d.arrangementRows h k n).toLinearMap := by
  have heq : (d.arrangementRows h k n).toLinearMap =
      h.realCharacter (AddMonoidHom.eval (n : N)) :=
    LinearMap.ext (d.arrangementRows_apply h k n)
  rw [heq]
  exact Toric.IsRationalFunctional.realCharacter h (AddMonoidHom.eval (n : N)).toIntLinearMap

private theorem arrangementRows_toLinearMap_ne_zero (k : ℕ) (n : ↥(d.cutoff k \ {0})) :
    (d.arrangementRows h k n).toLinearMap ≠ 0 := by
  intro heq
  have hpos := d.degree_pos (d.mem_cutoff.mp n.property.1).1 (by simpa using n.property.2)
  have hzero := DFunLike.congr_fun heq (i d.degree)
  simp only [ContinuousLinearMap.coe_coe, arrangementRows_apply,
    h.realCharacter_apply, AddMonoidHom.eval_apply_apply, LinearMap.zero_apply] at hzero
  exact (Int.cast_pos.mpr hpos : (0 : ℝ) < d.degree n).ne' hzero

/-- The finite conical complex cut out by evaluation at the nonzero degrees through order `k`. -/
noncomputable def arrangementComplex (k : ℕ) : FinitePolyhedralComplex h :=
  ofArrangement (fun n => (d.arrangementRows h k n).toContinuousAffineMap)
    (fun n => by
      rw [← ContinuousAffineMap.coe_contLinear_eq_linear]
      exact d.arrangementRows_rational h k n)

/-- A closed cell is the closure of the locus with the same retained signs as some point. -/
theorem mem_cells_arrangementComplex {k : ℕ} {P : Set V} :
    P ∈ (d.arrangementComplex h k).cells ↔ ∃ x : V, P = closure
      {y | ∀ n ∈ d.cutoff k \ {0},
        SignType.sign (h.realCharacter (AddMonoidHom.eval n) y) =
          SignType.sign (h.realCharacter (AddMonoidHom.eval n) x)} := by
  rw [arrangementComplex, mem_cells_ofArrangement]
  constructor
  · rintro ⟨σ, ⟨x, hx⟩, rfl⟩
    refine ⟨x, congrArg closure (Set.ext fun y => ?_)⟩
    simp only [mem_signCell, ContinuousLinearMap.coe_toContinuousAffineMap, arrangementRows_apply,
      mem_ofPred_eq] at hx ⊢
    exact ⟨fun hy n hn => (hy ⟨n, hn⟩).trans (hx ⟨n, hn⟩).symm,
      fun hy n => (hy n n.property).trans (hx n)⟩
  · rintro ⟨x, rfl⟩
    refine ⟨fun n => SignType.sign (d.arrangementRows h k n x),
      ⟨x, mem_signCell_sign _ _⟩, congrArg closure (Set.ext fun y => ?_)⟩
    simp only [mem_signCell, ContinuousLinearMap.coe_toContinuousAffineMap, arrangementRows_apply,
      mem_ofPred_eq]
    exact ⟨fun hy n => hy n n.property, fun hy n hn => hy ⟨n, hn⟩⟩

/-- The cutoff arrangement covers the whole real space. -/
@[simp]
theorem support_arrangementComplex (k : ℕ) : (d.arrangementComplex h k).support = univ :=
  support_ofArrangement _ _

/-- At order zero the arrangement consists of the whole space as its only cell. -/
@[simp]
theorem arrangementComplex_zero :
    d.arrangementComplex h 0 = FinitePolyhedralComplex.univ h := by
  ext P
  simp [d.mem_cells_arrangementComplex h]

/-- The closed sign cells of the cutoff arrangement are cones, with lineality allowed. -/
theorem isConical_arrangementComplex (k : ℕ) : (d.arrangementComplex h k).IsConical :=
  isConical_ofArrangement _ _

/-- Increasing the cutoff subdivides the arrangement without changing its support. -/
theorem arrangementComplex_isSubdivision {k l : ℕ} (hkl : k ≤ l) :
    (d.arrangementComplex h l).IsSubdivision (d.arrangementComplex h k) :=
  ofArrangement_isSubdivision_comp _ _
    (fun n : ↥(d.cutoff k \ {0}) => (⟨n, d.cutoff_mono hkl n.property.1, n.property.2⟩ :
      ↥(d.cutoff l \ {0})))

/-- Relative interior points of a cell all have the same retained signs. -/
theorem sign_eq_of_mem_intrinsicInterior_arrangementComplex {k : ℕ} {P : Set V}
    (hP : P ∈ (d.arrangementComplex h k).cells) {x y : V}
    (hx : x ∈ intrinsicInterior ℝ P) (hy : y ∈ intrinsicInterior ℝ P)
    {n : N} (hn : n ∈ d.cutoff k \ {0}) :
    SignType.sign (h.realCharacter (AddMonoidHom.eval n) x) =
      SignType.sign (h.realCharacter (AddMonoidHom.eval n) y) := by
  obtain ⟨σ, _, rfl⟩ := mem_cells_ofArrangement.mp hP
  rw [intrinsicInterior_closure_signCell] at hx hy
  simpa only [ContinuousLinearMap.coe_toContinuousAffineMap, arrangementRows_apply] using
    (mem_signCell.mp hx ⟨n, hn⟩).trans (mem_signCell.mp hy ⟨n, hn⟩).symm

/-- On the relative interior of a cell, vanishing of a retained degree character means
that the entire cell is contained in its hyperplane. -/
theorem realCharacter_eq_zero_iff_subset_ker_of_mem_intrinsicInterior_arrangementComplex
    {k : ℕ} {P : Set V} (hP : P ∈ (d.arrangementComplex h k).cells)
    {x : V} (hx : x ∈ intrinsicInterior ℝ P) {n : N} (hn : n ∈ d.cutoff k \ {0}) :
    h.realCharacter (AddMonoidHom.eval n) x = 0 ↔
      P ⊆ (h.realCharacter (AddMonoidHom.eval n)).ker := by
  obtain ⟨σ, _, rfl⟩ := mem_cells_ofArrangement.mp hP
  simpa only [subset_def, SetLike.mem_coe, LinearMap.mem_ker,
    ContinuousLinearMap.coe_toContinuousAffineMap, arrangementRows_apply] using
    row_eq_zero_iff_forall_of_mem_intrinsicInterior hx ⟨n, hn⟩

/-- Each arrangement wall lies in the hyperplane of a nonzero retained degree. -/
theorem exists_subset_ker_of_mem_arrangementComplex_walls {k : ℕ} {P : Set V}
    (hP : P ∈ (d.arrangementComplex h k).walls) :
    ∃ n ∈ d.cutoff k \ {0}, P ⊆ (h.realCharacter (AddMonoidHom.eval n)).ker := by
  obtain ⟨n, hn⟩ := exists_subset_zeroLocus_of_mem_ofArrangement_walls _ _ hP
  refine ⟨n, n.property, ?_⟩
  simpa only [subset_def, SetLike.mem_coe, mem_ofPred_eq, LinearMap.mem_ker,
    ContinuousLinearMap.coe_toContinuousAffineMap, arrangementRows_apply] using hn

/-- Every retained hyperplane is covered by the arrangement walls that lie in it. -/
theorem exists_mem_arrangementComplex_walls_subset_ker {k : ℕ} {n : N}
    (hn : n ∈ d.cutoff k \ {0}) {x : V} (hx : x ∈ (h.realCharacter (AddMonoidHom.eval n)).ker) :
    ∃ P ∈ (d.arrangementComplex h k).walls, x ∈ P ∧
      P ⊆ (h.realCharacter (AddMonoidHom.eval n)).ker := by
  let j : ↥(d.cutoff k \ {0}) := ⟨n, hn⟩
  have hzero : (d.arrangementRows h k j).toContinuousAffineMap x = 0 := by
    simpa only [arrangementRows_toContinuousAffineMap_apply, j] using LinearMap.mem_ker.mp hx
  obtain ⟨P, hP, hxP, hsub⟩ := exists_mem_ofArrangement_walls_subset_zeroLocus
    (fun m => (d.arrangementRows h k m).toContinuousAffineMap) (d.arrangementRows_rational h k)
    (j := j) (d.arrangementRows_toLinearMap_ne_zero h k j) hzero
  exact ⟨P, hP, hxP, fun y hy => by
    apply LinearMap.mem_ker.mpr
    simpa only [mem_ofPred_eq, arrangementRows_toContinuousAffineMap_apply, j] using hsub hy⟩

/-- A point is on an arrangement wall exactly when some retained degree vanishes there. -/
theorem mem_iUnion_arrangementComplex_walls_iff (k : ℕ) (x : V) :
    x ∈ ⋃ P ∈ (d.arrangementComplex h k).walls, P ↔
      ∃ n ∈ d.cutoff k \ {0}, h.realCharacter (AddMonoidHom.eval n) x = 0 := by
  simp only [mem_iUnion]
  constructor
  · rintro ⟨P, hP, hxP⟩
    obtain ⟨n, hn, hsub⟩ := d.exists_subset_ker_of_mem_arrangementComplex_walls h hP
    exact ⟨n, hn, hsub hxP⟩
  · rintro ⟨n, hn, hx⟩
    obtain ⟨P, hP, hxP, _⟩ := d.exists_mem_arrangementComplex_walls_subset_ker h hn hx
    exact ⟨P, hP, hxP⟩

open Filter Topology in
/-- Near a wall-interior point, the signs of the vanishing retained degrees are given
by the sign of a positive wall normal. All other retained signs are locally constant. -/
theorem eventually_sign_eq_of_mem_intrinsicInterior_arrangementComplex_wall
    {k : ℕ} {P : Set V} (hP : P ∈ (d.arrangementComplex h k).walls)
    {x : V} (hx : x ∈ intrinsicInterior ℝ P) {m : N}
    (hm : m ∈ d.monoid) (hm0 : m ≠ 0)
    (hPm : ∀ y ∈ P, h.realCharacter (AddMonoidHom.eval m) y = 0) :
    ∀ᶠ y in 𝓝 x, ∀ n ∈ d.cutoff k \ {0},
      SignType.sign (h.realCharacter (AddMonoidHom.eval n) y) =
        if h.realCharacter (AddMonoidHom.eval n) x = 0 then
          SignType.sign (h.realCharacter (AddMonoidHom.eval m) y)
        else SignType.sign (h.realCharacter (AddMonoidHom.eval n) x) := by
  let := h.finiteDimensional
  let f (n : N) :=
    (h.realCharacter (AddMonoidHom.eval n)).toContinuousLinearMap.toContinuousAffineMap
  have hpos {n : N} (hn : n ∈ d.monoid) (hn0 : n ≠ 0) :
      0 < (f n).toAffineMap.linear (i d.degree) := by
    simpa only [f, ← ContinuousAffineMap.coe_contLinear_eq_linear,
      ContinuousLinearMap.toContinuousAffineMap_contLinear, LinearMap.coe_toContinuousLinearMap,
      h.realCharacter_apply, AddMonoidHom.eval_apply_apply, Int.cast_pos] using d.degree_pos hn hn0
  have hnear := eventually_sign_eq_of_mem_intrinsicInterior_ofArrangement_wall
    (g := fun n => (d.arrangementRows h k n).toContinuousAffineMap)
    (hg := d.arrangementRows_rational h k) (v := i d.degree) (f := f m)
    (by simpa only [arrangementComplex] using hP) hx
    (by simpa [f] using hPm)
    (hpos hm hm0) (fun n _ => hpos (d.mem_cutoff.mp n.property.1).1 n.property.2)
  filter_upwards [hnear] with y hy n hn
  simpa only [arrangementRows_toContinuousAffineMap_apply, f,
    ContinuousLinearMap.coe_toContinuousAffineMap, LinearMap.coe_toContinuousLinearMap'] using
    hy ⟨n, hn⟩

/-- In a one-dimensional dual space, the origin is the unique wall as soon as a
nonzero degree is retained. Before then the arrangement has no walls. -/
theorem mem_arrangementComplex_walls_iff_of_finrank_eq_one (hdim : Module.finrank ℝ V = 1)
    {k : ℕ} {P : Set V} :
    P ∈ (d.arrangementComplex h k).walls ↔ P = {0} ∧ (d.cutoff k \ {0}).Nonempty := by
  let := h.finiteDimensional
  have hsingleton {Q : Set V} (hQ : Q ∈ (d.arrangementComplex h k).walls) : Q = {0} := by
    obtain ⟨hQcell, hQdim⟩ := mem_cellsOfCodimension.mp hQ
    obtain ⟨σ, rfl⟩ := isConical_iff.mp (d.isConical_arrangementComplex h k) _ hQcell
    have hdir : (affineSpan ℝ (σ : Set V)).direction = ⊥ :=
      Submodule.finrank_eq_zero.mp (by omega)
    refine le_antisymm (fun y hy => Set.mem_singleton_iff.mpr ?_)
      (singleton_subset_iff.mpr σ.zero_mem)
    have hmem := AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ hy)
      (subset_affineSpan ℝ (σ : Set V) σ.zero_mem)
    simpa [hdir] using hmem
  constructor
  · intro hP
    obtain ⟨n, hn, _⟩ := d.exists_subset_ker_of_mem_arrangementComplex_walls h hP
    exact ⟨hsingleton hP, ⟨n, hn⟩⟩
  · rintro ⟨rfl, n, hn⟩
    obtain ⟨Q, hQ, _, _⟩ := d.exists_mem_arrangementComplex_walls_subset_ker h hn
      (x := 0) (by simp)
    rwa [hsingleton hQ] at hQ

section Walls

variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : (N →+ ℤ) →+ V} (d : PositiveDegrees N) (h : Toric.IsIntegralLattice i)

/-- The cutoff arrangement has a wall precisely when a nonzero allowed degree survives the
cutoff, characterizing the first cutoff with a wall even when the monoid is nonsaturated. -/
theorem nonempty_arrangementComplex_walls_iff {k : ℕ} :
    Nonempty (d.arrangementComplex h k).walls ↔ ∃ n ∈ d.monoid, n ≠ 0 ∧ d.degree n ≤ k := by
  constructor
  · rintro ⟨⟨P, hP⟩⟩
    obtain ⟨n, hn, _⟩ := d.exists_subset_ker_of_mem_arrangementComplex_walls h hP
    exact ⟨n, (d.mem_cutoff.mp hn.1).1, hn.2, (d.mem_cutoff.mp hn.1).2⟩
  · rintro ⟨n, hn, hn0, hdeg⟩
    have hn' : n ∈ d.cutoff k \ {0} := ⟨d.mem_cutoff.mpr ⟨hn, hdeg⟩, hn0⟩
    obtain ⟨P, hP, _, _⟩ :=
      d.exists_mem_arrangementComplex_walls_subset_ker h hn' (x := 0) (by simp)
    exact ⟨⟨P, hP⟩⟩

/-- At order zero the arrangement has no walls. -/
theorem arrangementComplex_walls_zero : (d.arrangementComplex h 0).walls = ∅ := by
  ext P
  simp only [Finset.notMem_empty, iff_false]
  intro hP
  obtain ⟨n, hn, _⟩ := d.exists_subset_ker_of_mem_arrangementComplex_walls h hP
  simp at hn

/-- The type of order-zero arrangement walls is empty. -/
theorem isEmpty_arrangementComplex_walls_zero : IsEmpty (d.arrangementComplex h 0).walls :=
  ⟨fun P => Finset.notMem_empty P.val (d.arrangementComplex_walls_zero h ▸ P.property)⟩

/-- In a one-dimensional ambient space, every arrangement wall is the origin `{0}`. -/
theorem eq_singleton_zero_of_mem_arrangementComplex_walls_of_finrank_eq_one
    (hdim : Module.finrank ℝ V = 1) {k : ℕ} {P : Set V}
    (hP : P ∈ (d.arrangementComplex h k).walls) : P = {0} :=
  ((d.mem_arrangementComplex_walls_iff_of_finrank_eq_one h hdim).mp hP).1

/-- In a one-dimensional ambient space, `{0}` is a wall precisely when a nonzero degree survives
the cutoff. -/
theorem singleton_zero_mem_arrangementComplex_walls_iff_of_finrank_eq_one
    (hdim : Module.finrank ℝ V = 1) {k : ℕ} :
    ({0} : Set V) ∈ (d.arrangementComplex h k).walls ↔ (d.cutoff k \ {0}).Nonempty := by
  simp [d.mem_arrangementComplex_walls_iff_of_finrank_eq_one h hdim]

/-- In a one-dimensional ambient space, once a nonzero degree survives the cutoff, `{0}` is the
unique wall. -/
theorem arrangementComplex_walls_eq_singleton_of_finrank_eq_one
    (hdim : Module.finrank ℝ V = 1) {k : ℕ} (hne : (d.cutoff k \ {0}).Nonempty) :
    (d.arrangementComplex h k).walls = {{0}} := by
  ext P; simp [d.mem_arrangementComplex_walls_iff_of_finrank_eq_one h hdim, hne]

/-- In a one-dimensional ambient space, a cutoff arrangement has at most one wall. -/
theorem subsingleton_arrangementComplex_walls_of_finrank_eq_one
    (hdim : Module.finrank ℝ V = 1) (k : ℕ) :
    Subsingleton (d.arrangementComplex h k).walls :=
  ⟨fun P Q => Subtype.ext <|
    (d.eq_singleton_zero_of_mem_arrangementComplex_walls_of_finrank_eq_one h hdim P.property).trans
      (d.eq_singleton_zero_of_mem_arrangementComplex_walls_of_finrank_eq_one h hdim
        Q.property).symm⟩

end Walls

section RankOneInt

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : (ℤ →+ ℤ) →+ V} (d : PositiveDegrees ℤ) (h : Toric.IsIntegralLattice i)

/-- For the standard nonnegative integer grading, `{0}` is the unique wall at every positive
cutoff and there are no walls at order zero. -/
@[simp]
theorem arrangementComplex_walls_nonnegIntegers (k : ℕ) :
    (nonnegIntegers.arrangementComplex h k).walls = if k = 0 then ∅ else {{0}} := by
  rcases k with _ | k
  · simpa only [↓reduceIte] using nonnegIntegers.arrangementComplex_walls_zero h
  · simp only [Nat.succ_ne_zero, ↓reduceIte]
    refine nonnegIntegers.arrangementComplex_walls_eq_singleton_of_finrank_eq_one h
      (h.finrank_eq_one_intDual) ⟨1, ?_, by decide⟩
    simp only [mem_cutoff, mem_nonnegIntegers_monoid, nonnegIntegers_degree]; omega

/-- For the standard nonnegative integer grading, `{0}` is a wall if and only if `1 ≤ k`. -/
theorem singleton_zero_mem_arrangementComplex_walls_nonnegIntegers {k : ℕ} :
    ({0} : Set V) ∈ (nonnegIntegers.arrangementComplex h k).walls ↔ 1 ≤ k := by
  rw [arrangementComplex_walls_nonnegIntegers h k]
  rcases k with _ | k <;> simp

end RankOneInt

end TauCeti.PositiveDegrees
