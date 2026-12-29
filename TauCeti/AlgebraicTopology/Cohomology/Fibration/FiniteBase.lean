/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Fibration.CellFiber
public import TauCeti.AlgebraicTopology.Cohomology.Fibration.StageRestriction
public import Mathlib.Topology.CWComplex.Classical.Finite
import TauCeti.Algebra.BigOperators.NatAntidiagonal
import TauCeti.AlgebraicTopology.Cohomology.Point
import TauCeti.LinearAlgebra.Dimension.Exact

/-!
# The cohomology of a fibration over a finite CW complex is bounded by that of its fibres

Let `p : E ⟶ B` be a Serre fibration over a finite CW complex, and for a cell `j` of `B` let
`Fⱼ = p⁻¹(χⱼ(0))` be the fibre over its centre. Over a division ring `k`, if the cohomology of the
fibres is finite-dimensional, then so is that of `E`, and

`dim Hᵐ(E) ≤ ∑_{n + q = m} ∑_{j an n-cell} dim Hq(Fⱼ)`

(`TauCeti.TopCat.finrank_singularCohomology_le_sum_of_mem_serreFibrations`). In the language of the
cohomological Serre spectral sequence, the right-hand side is the dimension of the first page in
total degree `m`. The proof only uses the exact sequences of the pairs `(p⁻¹(Xⁿ), p⁻¹(Xⁿ⁻¹))` of
consecutive stages of the filtration of `E` by the preimages of the skeleta, whose cohomology is
`∏ⱼ Hq(Fⱼ)` in degree `q + n` (`TauCeti.TopCat.preimageSkeletonPairSingularCohomologyIsoPi`).

The inequality can be strict: for the Hopf fibration `S³ → S²`, whose base has one cell in each of
the dimensions `0` and `2`, the right-hand side is `1` for `m = 0, 1, 2, 3`. If it is an equality,
all these exact sequences are short exact, so restriction between the stages is surjective. When
`B` has one zero-cell, the first stage is the fibre over it, and every class of degree `m` of this
fibre extends to `E` (`TauCeti.TopCat.epi_singularCohomologyMap_fiberι_of_sum_le_finrank`).

## Main results

* `TauCeti.TopCat.finite_singularCohomology_of_mem_serreFibrations`: finiteness of the cohomology of
  the total space.
* `TauCeti.TopCat.finrank_singularCohomology_le_sum_of_mem_serreFibrations`: the bound.
* `TauCeti.TopCat.epi_singularCohomologyMap_fiberι_of_sum_le_finrank`: over a base with one
  zero-cell, if the bound is attained in degree `m`, then every class of degree `m` of the fibre
  over the zero-cell is the restriction of a class of `E`.

## References

* A. Hatcher,
  [*Spectral Sequences in Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/SSAT/SSch1.pdf),
  Chapter 1, Section 1.2.
-/

public section

noncomputable section

universe u

open CategoryTheory Limits Module Set Topology Topology.RelCWComplex

namespace TauCeti.TopCat

variable {E B : _root_.TopCat.{u}} {p : E ⟶ B} [T2Space B]
  (hp : serreFibrations p) (R : Type u) [Ring R] (k : Type*) [DivisionRing k]
  [Linear k (ModuleCat.{u} R)] (M : ModuleCat.{u} R)

section Stage

variable {C D : Set B} [RelCWComplex C D]

include hp in
/-- The cohomology of the pair of the stages `Xⁿ⁻¹ ⊆ Xⁿ` in degree `m`: zero for `m < n`, and the
product over the `n`-cells of the cohomology of the fibres in degree `m - n` otherwise. -/
private theorem finite_and_finrank_preimageSkeletonPair (n m : ℕ) [_root_.Finite (cell C n)]
    (hfin : n ≤ m → ∀ j : cell C n, Module.Finite k
      ((p.fiber (map n j 0)).singularCohomology (ModuleCat.of R R) k M (m - n))) :
    Module.Finite k ((preimageSkeletonPair p C n).singularCohomology (ModuleCat.of R R) k M m) ∧
      finrank k ((preimageSkeletonPair p C n).singularCohomology (ModuleCat.of R R) k M m) =
        if n ≤ m then ∑ᶠ j : cell C n, finrank k
          ((p.fiber (map n j 0)).singularCohomology (ModuleCat.of R R) k M (m - n)) else 0 := by
  split_ifs with hnm
  · obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hnm
    have := hfin hnm
    generalize hr : q + n - n = r at this ⊢
    obtain rfl : q = r := by omega
    have := Fintype.ofFinite (cell C n)
    let e := (preimageSkeletonPairSingularCohomologyIsoPi C hp R k M n q ≪≫
      ModuleCat.piIsoPi _).toLinearEquiv
    refine ⟨Module.Finite.equiv e.symm, ?_⟩
    rw [e.finrank_eq, finsum_eq_sum_of_fintype]
    exact Module.finrank_pi_fintype k
  · have := ModuleCat.subsingleton_of_isZero
      (isZero_singularCohomology_preimageSkeletonPair_of_lt C R k M hp n (not_le.1 hnm))
    exact ⟨inferInstance, finrank_zero_of_subsingleton⟩

end Stage

variable [CWComplex (univ : Set B)] [RelCWComplex.Finite (univ : Set B)]

include hp in
/-- One step of the filtration of `E` by the preimages of the skeleta. If the cohomology of the
stage `p⁻¹(Xⁿ⁻¹)` is finite-dimensional in degree `m`, then so is that of `p⁻¹(Xⁿ)`, and passing to
`p⁻¹(Xⁿ)` adds at most the cohomology of the fibres over the `n`-cells in degree `m - n`. If it adds
all of it, then restriction from `p⁻¹(Xⁿ)` to `p⁻¹(Xⁿ⁻¹)` is surjective in degree `m`. -/
private theorem finite_and_finrank_stage_succ {m : ℕ}
    (hfin : ∀ n q, n + q = m → ∀ j : cell (univ : Set B) n, Module.Finite k
      ((p.fiber (map n j 0)).singularCohomology (ModuleCat.of R R) k M q)) (n : ℕ)
    (hprev : Module.Finite k ((_root_.TopCat.of
      (p ⁻¹' (skeletonLT (univ : Set B) (n : ℕ∞) : Set B) : Set E)).singularCohomology
        (ModuleCat.of R R) k M m)) :
    Module.Finite k ((_root_.TopCat.of
      (p ⁻¹' (skeletonLT (univ : Set B) ((n + 1 : ℕ) : ℕ∞) : Set B) : Set E)).singularCohomology
        (ModuleCat.of R R) k M m) ∧
    finrank k ((_root_.TopCat.of (p ⁻¹' (skeletonLT (univ : Set B) ((n + 1 : ℕ) : ℕ∞) : Set B) :
      Set E)).singularCohomology (ModuleCat.of R R) k M m) ≤
      finrank k ((_root_.TopCat.of (p ⁻¹' (skeletonLT (univ : Set B) (n : ℕ∞) : Set B) :
      Set E)).singularCohomology (ModuleCat.of R R) k M m) +
      (if n ≤ m then ∑ᶠ j : cell (univ : Set B) n, finrank k
        ((p.fiber (map n j 0)).singularCohomology (ModuleCat.of R R) k M (m - n)) else 0) ∧
    (finrank k ((_root_.TopCat.of (p ⁻¹' (skeletonLT (univ : Set B) (n : ℕ∞) : Set B) :
      Set E)).singularCohomology (ModuleCat.of R R) k M m) +
      (if n ≤ m then ∑ᶠ j : cell (univ : Set B) n, finrank k
        ((p.fiber (map n j 0)).singularCohomology (ModuleCat.of R R) k M (m - n)) else 0) ≤
      finrank k ((_root_.TopCat.of (p ⁻¹' (skeletonLT (univ : Set B) ((n + 1 : ℕ) : ℕ∞) : Set B) :
      Set E)).singularCohomology (ModuleCat.of R R) k M m) →
    Epi (_root_.TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := k) (M := M)
      (preimageSkeletonPair p (univ : Set B) n).map m)) := by
  -- The exact sequence `Hᵐ(p⁻¹(Xⁿ), p⁻¹(Xⁿ⁻¹)) ⟶ Hᵐ(p⁻¹(Xⁿ)) ⟶ Hᵐ(p⁻¹(Xⁿ⁻¹))`.
  have : _root_.Finite (cell (univ : Set B) n) :=
    RelCWComplex.FiniteType.finite_cell (D := ∅) n
  obtain ⟨hpair, hpair'⟩ := finite_and_finrank_preimageSkeletonPair hp R k M
    (C := (univ : Set B)) n m fun hnm ↦ hfin n (m - n) (by omega)
  -- The second space of the pair is the previous stage.
  have : Module.Finite k ((preimageSkeletonPair p (univ : Set B) n).snd.singularCohomology
    (ModuleCat.of R R) k M m) := hprev
  have hS := (preimageSkeletonPair p (univ : Set B) n).singularCohomology_exact_space
    (ModuleCat.of R R) k M m
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at hS
  rw [← hpair']
  -- The middle term is Noetherian, as both ends are.
  exact ⟨@Module.IsNoetherian.finite k _ _ _ _
    (isNoetherian_of_range_eq_ker _ _ hS.linearMap_ker_eq.symm),
    hS.finrank_le_finrank_add_finrank.trans_eq (add_comm _ _),
    fun h ↦ (ModuleCat.epi_iff_surjective _).2 (hS.surjective_of_finrank_add_finrank_le
      ((add_comm _ _).trans_le h))⟩

include hp in
private theorem finite_and_finrank_stage {m : ℕ}
    (hfin : ∀ n q, n + q = m → ∀ j : cell (univ : Set B) n, Module.Finite k
      ((p.fiber (map n j 0)).singularCohomology (ModuleCat.of R R) k M q)) (N : ℕ) :
    Module.Finite k ((_root_.TopCat.of (p ⁻¹' (skeletonLT (univ : Set B) (N : ℕ∞) : Set B) :
      Set E)).singularCohomology (ModuleCat.of R R) k M m) ∧
    finrank k ((_root_.TopCat.of (p ⁻¹' (skeletonLT (univ : Set B) (N : ℕ∞) : Set B) :
      Set E)).singularCohomology (ModuleCat.of R R) k M m) ≤
      ∑ n ∈ Finset.range N, if n ≤ m then ∑ᶠ j : cell (univ : Set B) n, finrank k
        ((p.fiber (map n j 0)).singularCohomology (ModuleCat.of R R) k M (m - n)) else 0 := by
  induction N with
  | zero =>
    rw [Nat.cast_zero, skeletonLT_zero_eq_base]
    have := ModuleCat.subsingleton_of_isZero
      (isZero_singularCohomology_preimage_empty (ModuleCat.of R R) k M p m)
    exact ⟨inferInstance, finrank_zero_of_subsingleton.trans_le (Nat.zero_le _)⟩
  | succ n ih =>
    obtain ⟨hstage, hle, -⟩ := finite_and_finrank_stage_succ hp R k M hfin n ih.1
    rw [Finset.sum_range_succ]
    exact ⟨hstage, hle.trans (Nat.add_le_add_right ih.2 _)⟩

include hp in
/-- If the bound on the dimension of the cohomology of a stage is attained in degree `m`, then
restriction between the consecutive previous stages is surjective in degree `m`. -/
private theorem epi_preimageSkeletonPair_map_of_sum_le_finrank_stage {m : ℕ}
    (hfin : ∀ n q, n + q = m → ∀ j : cell (univ : Set B) n, Module.Finite k
      ((p.fiber (map n j 0)).singularCohomology (ModuleCat.of R R) k M q)) (N : ℕ)
    (h : ∑ n ∈ Finset.range N, (if n ≤ m then ∑ᶠ j : cell (univ : Set B) n, finrank k
        ((p.fiber (map n j 0)).singularCohomology (ModuleCat.of R R) k M (m - n)) else 0) ≤
      finrank k ((_root_.TopCat.of (p ⁻¹' (skeletonLT (univ : Set B) (N : ℕ∞) : Set B) :
        Set E)).singularCohomology (ModuleCat.of R R) k M m)) {i : ℕ} (hi : i < N) :
    Epi (_root_.TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := k) (M := M)
      (preimageSkeletonPair p (univ : Set B) i).map m) := by
  induction N with
  | zero => exact absurd hi i.not_lt_zero
  | succ n ih =>
    obtain ⟨hprev, hprev'⟩ := finite_and_finrank_stage hp R k M hfin n
    obtain ⟨-, hle, hepi⟩ := finite_and_finrank_stage_succ hp R k M hfin n hprev
    rw [Finset.sum_range_succ] at h
    -- Both the bound for the previous stage and that of the last step are attained.
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact ih (Nat.le_of_add_le_add_right (h.trans hle)) hi
    · exact hepi ((Nat.add_le_add_right hprev' _).trans h)

include hp in
/-- The total space is the last stage of the filtration by the preimages of the skeleta. -/
private theorem finite_and_finrank_singularCohomology {m : ℕ}
    (hfin : ∀ n q, n + q = m → ∀ j : cell (univ : Set B) n, Module.Finite k
      ((p.fiber (map n j 0)).singularCohomology (ModuleCat.of R R) k M q)) :
    Module.Finite k (E.singularCohomology (ModuleCat.of R R) k M m) ∧
      finrank k (E.singularCohomology (ModuleCat.of R R) k M m) ≤
        ∑ x ∈ Finset.antidiagonal m, ∑ᶠ j : cell (univ : Set B) x.1, finrank k
          ((p.fiber (map x.1 j 0)).singularCohomology (ModuleCat.of R R) k M x.2) := by
  obtain ⟨N, hN⟩ := exists_skeletonLT_eq_complex (univ : Set B)
  have hE : p ⁻¹' (skeletonLT (univ : Set B) ((max N (m + 1) : ℕ) : ℕ∞) : Set B) = univ := by
    rw [hN _ (le_max_left _ _), preimage_univ]
  obtain ⟨h, h'⟩ := finite_and_finrank_stage hp R k M hfin (max N (m + 1))
  let e := (asIso (_root_.TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := k) (M := M)
    (p.preimageIsoOfEqUniv hE).hom m)).toLinearEquiv
  refine ⟨Module.Finite.equiv e.symm, e.finrank_eq.trans_le (h'.trans_eq ?_)⟩
  exact (Finset.Nat.sum_antidiagonal_eq_sum_range_ite (fun n q ↦ ∑ᶠ j : cell (univ : Set B) n,
    finrank k ((p.fiber (map n j 0)).singularCohomology (ModuleCat.of R R) k M q)) (by omega)).symm

include hp in
/-- **The cohomology of a fibration over a finite complex is finite-dimensional if that of its
fibres is.** Let `p : E ⟶ B` be a Serre fibration over a finite CW complex, and suppose that
`Hq(p⁻¹(χⱼ(0)))` is finite-dimensional for every cell `j` of dimension `n` with `n + q = m`. Then
`Hᵐ(E)` is finite-dimensional. -/
theorem finite_singularCohomology_of_mem_serreFibrations {m : ℕ}
    (hfin : ∀ n q, n + q = m → ∀ j : cell (univ : Set B) n, Module.Finite k
      ((p.fiber (map n j 0)).singularCohomology (ModuleCat.of R R) k M q)) :
    Module.Finite k (E.singularCohomology (ModuleCat.of R R) k M m) :=
  (finite_and_finrank_singularCohomology hp R k M hfin).1

include hp in
/-- **The dimension of the cohomology of a fibration over a finite complex.** Let `p : E ⟶ B` be a
Serre fibration over a finite CW complex, and suppose that `Hq(p⁻¹(χⱼ(0)))` is finite-dimensional
for every cell `j` of dimension `n` with `n + q = m`. Then `dim Hᵐ(E)` is at most the sum of the
dimensions of these spaces. -/
theorem finrank_singularCohomology_le_sum_of_mem_serreFibrations {m : ℕ}
    (hfin : ∀ n q, n + q = m → ∀ j : cell (univ : Set B) n, Module.Finite k
      ((p.fiber (map n j 0)).singularCohomology (ModuleCat.of R R) k M q)) :
    finrank k (E.singularCohomology (ModuleCat.of R R) k M m) ≤
      ∑ x ∈ Finset.antidiagonal m, ∑ᶠ j : cell (univ : Set B) x.1, finrank k
        ((p.fiber (map x.1 j 0)).singularCohomology (ModuleCat.of R R) k M x.2) :=
  (finite_and_finrank_singularCohomology hp R k M hfin).2

include hp in
/-- **Fibre classes extend when the dimension bound is attained.** Let `p : E ⟶ B` be a Serre
fibration over a finite CW complex with one zero-cell `j`, and suppose that `Hq(p⁻¹(χᵢ(0)))` is
finite-dimensional for every cell `i` of dimension `n` with `n + q = m`. If `dim Hᵐ(E)` is at least
the sum of the dimensions of these spaces, so that
`TauCeti.TopCat.finrank_singularCohomology_le_sum_of_mem_serreFibrations` is an equality, then the
restriction `Hᵐ(E) ⟶ Hᵐ(p⁻¹(χⱼ(0)))` to the fibre over the zero-cell is surjective. -/
theorem epi_singularCohomologyMap_fiberι_of_sum_le_finrank {m : ℕ}
    [Subsingleton (cell (univ : Set B) 0)]
    (hfin : ∀ n q, n + q = m → ∀ j : cell (univ : Set B) n, Module.Finite k
      ((p.fiber (map n j 0)).singularCohomology (ModuleCat.of R R) k M q))
    (h : ∑ x ∈ Finset.antidiagonal m, ∑ᶠ j : cell (univ : Set B) x.1, finrank k
        ((p.fiber (map x.1 j 0)).singularCohomology (ModuleCat.of R R) k M x.2) ≤
      finrank k (E.singularCohomology (ModuleCat.of R R) k M m))
    (j : cell (univ : Set B) 0) :
    Epi (_root_.TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := k) (M := M)
      (p.fiberι (map 0 j 0)) m) := by
  refine epi_singularCohomologyMap_fiberι_of_forall_epi (fun n _ ↦ ?_) j
  obtain ⟨N, hN⟩ := exists_skeletonLT_eq_complex (univ : Set B)
  have hE : p ⁻¹' (skeletonLT (univ : Set B) ((max N (max m n + 1) : ℕ) : ℕ∞) : Set B) = univ := by
    rw [hN _ (le_max_left _ _), preimage_univ]
  let e := (asIso (_root_.TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := k) (M := M)
    (p.preimageIsoOfEqUniv hE).hom m)).toLinearEquiv
  refine epi_preimageSkeletonPair_map_of_sum_le_finrank_stage hp R k M hfin
    (max N (max m n + 1)) ?_ (by omega)
  exact (Finset.Nat.sum_antidiagonal_eq_sum_range_ite (fun n q ↦ ∑ᶠ j : cell (univ : Set B) n,
    finrank k ((p.fiber (map n j 0)).singularCohomology (ModuleCat.of R R) k M q))
    (by omega)).symm.trans_le (h.trans_eq e.finrank_eq)

end TauCeti.TopCat
