/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Fibration.CellFiber
public import Mathlib.Topology.CWComplex.Classical.Finite
import TauCeti.AlgebraicTopology.Cohomology.Point
import TauCeti.LinearAlgebra.Dimension.Exact
import TauCeti.Topology.CWComplex.Classical.Zero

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
the dimensions `0` and `2`, the right-hand side is `1` for `m = 0, 1, 2, 3`.

If the base has a single zero-cell and the bound is attained in degree `m`, then restriction
`Hᵐ(E) ⟶ Hᵐ(F)` to the fibre over it is surjective
(`TauCeti.TopCat.epi_singularCohomologyMap_fiberι_of_sum_le_finrank`): the image of `Hᵐ(E)` in the
cohomology of a stage of the filtration gains at most the dimension of the cohomology of the pair
at each step, so the image in the first stage, which is the fibre, must have full dimension. In
the language of the spectral sequence, every differential into or out of total degree `m` is zero,
so the edge homomorphism is surjective.

## Main results

* `TauCeti.TopCat.finite_singularCohomology_of_mem_serreFibrations`: finiteness of the cohomology of
  the total space.
* `TauCeti.TopCat.finrank_singularCohomology_le_sum_of_mem_serreFibrations`: the bound.
* `TauCeti.TopCat.epi_singularCohomologyMap_fiberι_of_sum_le_finrank`: when the bound is attained,
  every class of the fibre extends.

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
    -- The exact sequence `Hᵐ(p⁻¹(Xⁿ), p⁻¹(Xⁿ⁻¹)) ⟶ Hᵐ(p⁻¹(Xⁿ)) ⟶ Hᵐ(p⁻¹(Xⁿ⁻¹))`.
    have : _root_.Finite (cell (univ : Set B) n) :=
      RelCWComplex.FiniteType.finite_cell (D := ∅) n
    obtain ⟨hpair, hpair'⟩ := finite_and_finrank_preimageSkeletonPair hp R k M
      (C := (univ : Set B)) n m fun hnm ↦ hfin n (m - n) (by omega)
    obtain ⟨hprev, hprev'⟩ := ih
    -- The second space of the pair is the previous stage.
    have : Module.Finite k ((preimageSkeletonPair p (univ : Set B) n).snd.singularCohomology
      (ModuleCat.of R R) k M m) := hprev
    have hS := (preimageSkeletonPair p (univ : Set B) n).singularCohomology_exact_space
      (ModuleCat.of R R) k M m
    rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at hS
    -- The middle term is Noetherian, as both ends are.
    refine ⟨@Module.IsNoetherian.finite k _ _ _ _
      (isNoetherian_of_range_eq_ker _ _ hS.linearMap_ker_eq.symm),
      hS.finrank_le_finrank_add_finrank.trans ?_⟩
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

/-! ### The equality case -/

/-- The inclusion of the stage `p⁻¹(skeletonLT univ N)` of the skeletal filtration in the total
space. -/
private def stageι (p : E ⟶ B) (N : ℕ) :
    _root_.TopCat.of (p ⁻¹' (skeletonLT (univ : Set B) (N : ℕ∞) : Set B) : Set E) ⟶ E :=
  _root_.TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩

omit [RelCWComplex.Finite (univ : Set B)] in
/-- The inclusion of the stage `p⁻¹(skeletonLT univ (N + 1))` is the map of the pair of consecutive
stages followed by the inclusion of the next stage: both are the inclusion of a subspace of `E`. -/
private theorem preimageSkeletonPair_map_comp_stageι (N : ℕ) :
    (preimageSkeletonPair p (univ : Set B) (N + 1)).map ≫ stageι p (N + 1 + 1) =
      stageι p (N + 1) :=
  _root_.TopCat.ext fun _ ↦ rfl

include hp in
/-- The classes of `E` restrict to a space of classes on each stage whose dimension grows by at most
the cohomology of the pair of consecutive stages. -/
private theorem finrank_range_stageι_le {m : ℕ}
    (hfin : ∀ n q, n + q = m → ∀ j : cell (univ : Set B) n, Module.Finite k
      ((p.fiber (map n j 0)).singularCohomology (ModuleCat.of R R) k M q)) (N : ℕ) :
    finrank k (LinearMap.range (_root_.TopCat.singularCohomologyMap (R := ModuleCat.of R R)
        (k := k) (M := M) (stageι p (N + 1)) m).hom) ≤
      finrank k (LinearMap.range (_root_.TopCat.singularCohomologyMap (R := ModuleCat.of R R)
        (k := k) (M := M) (stageι p 1) m).hom) +
      ∑ n ∈ Finset.range N, if n + 1 ≤ m then ∑ᶠ j : cell (univ : Set B) (n + 1), finrank k
        ((p.fiber (map (n + 1) j 0)).singularCohomology (ModuleCat.of R R) k M (m - (n + 1)))
        else 0 := by
  induction N with
  | zero => simp
  | succ n ih =>
    have : _root_.Finite (cell (univ : Set B) (n + 1)) :=
      RelCWComplex.FiniteType.finite_cell (D := ∅) (n + 1)
    obtain ⟨hpair, hpair'⟩ := finite_and_finrank_preimageSkeletonPair hp R k M
      (C := (univ : Set B)) (n + 1) m fun hnm ↦ hfin (n + 1) (m - (n + 1)) (by omega)
    have := finite_singularCohomology_of_mem_serreFibrations hp R k M hfin
    have hS := (preimageSkeletonPair p (univ : Set B) (n + 1)).singularCohomology_exact_space
      (ModuleCat.of R R) k M m
    rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at hS
    -- Restriction to stage `n + 1` is restriction to stage `n + 2` and then to stage `n + 1`.
    have hfac : (_root_.TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := k) (M := M)
        (stageι p (n + 1)) m).hom = (_root_.TopCat.singularCohomologyMap (R := ModuleCat.of R R)
          (k := k) (M := M) (preimageSkeletonPair p (univ : Set B) (n + 1)).map m).hom ∘ₗ
        (_root_.TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := k) (M := M)
          (stageι p (n + 1 + 1)) m).hom := by
      rw [← ModuleCat.hom_comp, ← _root_.TopCat.singularCohomologyMap_comp,
        preimageSkeletonPair_map_comp_stageι]
    rw [Finset.sum_range_succ, ← add_assoc, ← hpair']
    refine (hS.finrank_range_le _).trans (Nat.add_le_add_right ?_ _)
    exact (congrArg (fun f ↦ finrank k (LinearMap.range f)) hfac).symm.trans_le ih

include hp in
/-- **The equality case of the bound on the cohomology of a fibration.** Let `p : E ⟶ B` be a Serre
fibration over a finite CW complex with a single zero-cell `j`, satisfying the hypotheses of
`TauCeti.TopCat.finrank_singularCohomology_le_sum_of_mem_serreFibrations` in degree `m`. If
`dim Hᵐ(E)` attains the upper bound of that theorem, then restriction `Hᵐ(E) ⟶ Hᵐ(p⁻¹(b))` to the
fibre over the point `b = χⱼ(0)` of the zero-cell is surjective. -/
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
  obtain ⟨N, hN⟩ := exists_skeletonLT_eq_complex (univ : Set B)
  have hE : p ⁻¹' (skeletonLT (univ : Set B) ((max N m + 1 : ℕ) : ℕ∞) : Set B) = univ := by
    rw [hN _ (by omega), preimage_univ]
  have h₁ : p ⁻¹' {map 0 j 0} = p ⁻¹' (skeletonLT (univ : Set B) ((1 : ℕ) : ℕ∞) : Set B) := by
    rw [Nat.cast_one, skeletonLT_one_eq_singleton j]
  have := hfin 0 m (zero_add m) j
  have hlast : (p.preimageIsoOfEqUniv hE).hom = stageι p (max N m + 1) :=
    _root_.TopCat.ext fun x ↦ TopCat.Hom.preimageIsoOfEqUniv_hom_apply _ _ x
  have : IsIso (stageι p (max N m + 1)) := hlast ▸ inferInstance
  let i : p.fiber (map 0 j 0) ≅
      _root_.TopCat.of (p ⁻¹' (skeletonLT (univ : Set B) ((1 : ℕ) : ℕ∞) : Set B) : Set E) :=
    _root_.TopCat.isoOfHomeo (Homeomorph.setCongr h₁)
  have hfirst : p.fiberι (map 0 j 0) = i.hom ≫ stageι p 1 :=
    _root_.TopCat.ext fun x ↦ TopCat.Hom.fiberι_apply _ _ x
  -- The first stage is the fibre, so it suffices to show that restriction to it is surjective.
  let e := (asIso (_root_.TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := k) (M := M)
    i.hom m)).toLinearEquiv
  have := Module.Finite.equiv e.symm
  suffices Epi (_root_.TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := k) (M := M)
      (stageι p 1) m) by
    rw [hfirst, _root_.TopCat.singularCohomologyMap_comp]
    infer_instance
  -- Restriction to the last stage is bijective, so the range of restriction to the first stage has
  -- at least the dimension of the cohomology of the fibre.
  have hle := finrank_range_stageι_le hp R k M hfin (max N m)
  rw [LinearMap.range_eq_top.2 ((ModuleCat.epi_iff_surjective _).1 inferInstance), finrank_top,
    ← (asIso (_root_.TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := k) (M := M)
      (stageι p (max N m + 1)) m)).toLinearEquiv.finrank_eq, ← Finset.sum_filter] at hle
  have hfilter : (Finset.range (max N m)).filter (· + 1 ≤ m) = Finset.range m := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hfilter] at hle
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun n q ↦ ∑ᶠ j : cell (univ : Set B) n,
    finrank k ((p.fiber (map n j 0)).singularCohomology (ModuleCat.of R R) k M q)),
    Finset.sum_range_succ', finsum_eq_single _ j fun l hl ↦ (hl (Subsingleton.elim l j)).elim] at h
  rw [Nat.sub_zero, ← e.finrank_eq] at h
  have hge := Nat.le_of_add_le_add_right ((Nat.add_comm _ _).trans_le (h.trans hle))
  exact (ModuleCat.epi_iff_surjective _).2 <| LinearMap.range_eq_top.1 <|
    Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) hge)

end TauCeti.TopCat
