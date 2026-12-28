/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Fibration.CellFiber
public import Mathlib.Topology.CWComplex.Classical.Finite
import TauCeti.AlgebraicTopology.Cohomology.Point

/-!
# The cohomology of a fibration over a finite CW complex is bounded by that of its fibres

Let `p : E ⟶ B` be a Serre fibration over a finite CW complex, and for a cell `j` of `B` let
`Fⱼ = p⁻¹(χⱼ(0))` be the fibre over its centre. Over a division ring `k`, if the cohomology of the
fibres is finite-dimensional, then so is that of `E`, and

`dim Hᵐ(E) ≤ ∑_{n + q = m} ∑_{j an n-cell} dim Hq(Fⱼ)`

(`TauCeti.TopCat.finrank_singularCohomology_le_sum_of_serreFibrations`). In the language of the
cohomological Serre spectral sequence, the right-hand side is the dimension of the first page in
total degree `m`. The proof only uses the exact sequences of the pairs `(p⁻¹(Xⁿ), p⁻¹(Xⁿ⁻¹))` of
consecutive stages of the filtration of `E` by the preimages of the skeleta, whose cohomology is
`∏ⱼ Hq(Fⱼ)` in degree `q + n` (`TauCeti.TopCat.preimageSkeletonPairSingularCohomologyIsoPi`).

The inequality can be strict: for the Hopf fibration `S³ → S²`, whose base has one cell in each of
the dimensions `0` and `2`, the right-hand side is `1` for `m = 0, 1, 2, 3`.

## Main results

* `TauCeti.TopCat.finite_singularCohomology_of_serreFibrations`: finiteness of the cohomology of
  the total space.
* `TauCeti.TopCat.finrank_singularCohomology_le_sum_of_serreFibrations`: the bound.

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

/-- The middle term of an exact sequence of vector spaces with finite-dimensional ends is
finite-dimensional, of dimension at most the sum of the dimensions of the ends. -/
private theorem finite_and_finrank_le_of_exact {S : ShortComplex (ModuleCat k)} (hS : S.Exact)
    (_ : Module.Finite k S.X₁) (_ : Module.Finite k S.X₃) :
    Module.Finite k S.X₂ ∧ finrank k S.X₂ ≤ finrank k S.X₁ + finrank k S.X₃ := by
  have hrange := (ShortComplex.moduleCat_exact_iff_range_eq_ker S).1 hS
  have hker : Module.Finite k (LinearMap.ker S.g.hom) := hrange ▸ inferInstance
  have hquot : Module.Finite k (S.X₂ ⧸ LinearMap.ker S.g.hom) :=
    Module.Finite.equiv S.g.hom.quotKerEquivRange.symm
  have hfin := Module.Finite.of_submodule_quotient (LinearMap.ker S.g.hom)
  refine ⟨hfin, ?_⟩
  rw [← S.g.hom.finrank_range_add_finrank_ker, add_comm, ← hrange]
  exact add_le_add S.f.hom.finrank_range_le (Submodule.finrank_le _)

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
  · have h := isZero_singularCohomology_preimageSkeleton hp R k M C (n : ℤ) m (by lia)
    rw [TopPair.ofInclusion_congr _
      (preimage_mono (f := p) (skeletonLT_subset_skeletonLT_succ C n))
      (preimageSkeleton_eq_preimage_skeletonLT p n _ rfl)
      (preimageSkeleton_eq_preimage_skeletonLT p (n + 1) _ (by lia))] at h
    have := ModuleCat.subsingleton_of_isZero h
    exact ⟨inferInstance, finrank_zero_of_subsingleton⟩

end Stage

variable [CWComplex (univ : Set B)] [RelCWComplex.Finite (univ : Set B)]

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
    have : IsEmpty (_root_.TopCat.of (p ⁻¹' (∅ : Set B) : Set E)) := by
      simp only [preimage_empty]
      infer_instance
    have := ModuleCat.subsingleton_of_isZero (isZero_singularCohomology_of_isEmpty
      (ModuleCat.of R R) k M (_root_.TopCat.of (p ⁻¹' (∅ : Set B) : Set E)) m)
    exact ⟨inferInstance, finrank_zero_of_subsingleton.trans_le (Nat.zero_le _)⟩
  | succ n ih =>
    -- The exact sequence `Hᵐ(p⁻¹(Xⁿ), p⁻¹(Xⁿ⁻¹)) ⟶ Hᵐ(p⁻¹(Xⁿ)) ⟶ Hᵐ(p⁻¹(Xⁿ⁻¹))`.
    have : _root_.Finite (cell (univ : Set B) n) :=
      RelCWComplex.FiniteType.finite_cell (D := ∅) n
    obtain ⟨hpair, hpair'⟩ := finite_and_finrank_preimageSkeletonPair hp R k M
      (C := (univ : Set B)) n m fun hnm ↦ hfin n (m - n) (by omega)
    obtain ⟨hprev, hprev'⟩ := ih
    have hS := (preimageSkeletonPair p (univ : Set B) n).singularCohomology_exact_space
      (ModuleCat.of R R) k M m
    obtain ⟨h, h'⟩ := finite_and_finrank_le_of_exact k hS hpair hprev
    refine ⟨h, h'.trans ?_⟩
    rw [Finset.sum_range_succ, add_comm]
    exact add_le_add hprev' hpair'.le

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
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun n q ↦ ∑ᶠ j : cell (univ : Set B) n,
    finrank k ((p.fiber (map n j 0)).singularCohomology (ModuleCat.of R R) k M q)),
    ← Finset.sum_filter]
  refine Finset.sum_congr (Finset.ext fun n ↦ ?_) fun _ _ ↦ rfl
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

include hp in
/-- **The cohomology of a fibration over a finite complex is finite-dimensional if that of its
fibres is.** Let `p : E ⟶ B` be a Serre fibration over a finite CW complex, and suppose that
`Hq(p⁻¹(χⱼ(0)))` is finite-dimensional for every cell `j` of dimension `n` with `n + q = m`. Then
`Hᵐ(E)` is finite-dimensional. -/
theorem finite_singularCohomology_of_serreFibrations {m : ℕ}
    (hfin : ∀ n q, n + q = m → ∀ j : cell (univ : Set B) n, Module.Finite k
      ((p.fiber (map n j 0)).singularCohomology (ModuleCat.of R R) k M q)) :
    Module.Finite k (E.singularCohomology (ModuleCat.of R R) k M m) :=
  (finite_and_finrank_singularCohomology hp R k M hfin).1

include hp in
/-- **The dimension of the cohomology of a fibration over a finite complex.** Let `p : E ⟶ B` be a
Serre fibration over a finite CW complex, and suppose that `Hq(p⁻¹(χⱼ(0)))` is finite-dimensional
for every cell `j` of dimension `n` with `n + q = m`. Then `dim Hᵐ(E)` is at most the sum of the
dimensions of these spaces. -/
theorem finrank_singularCohomology_le_sum_of_serreFibrations {m : ℕ}
    (hfin : ∀ n q, n + q = m → ∀ j : cell (univ : Set B) n, Module.Finite k
      ((p.fiber (map n j 0)).singularCohomology (ModuleCat.of R R) k M q)) :
    finrank k (E.singularCohomology (ModuleCat.of R R) k M m) ≤
      ∑ x ∈ Finset.antidiagonal m, ∑ᶠ j : cell (univ : Set B) x.1, finrank k
        ((p.fiber (map x.1 j 0)).singularCohomology (ModuleCat.of R R) k M x.2) :=
  (finite_and_finrank_singularCohomology hp R k M hfin).2

end TauCeti.TopCat
