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
`Fⱼ = p⁻¹(χⱼ(0))` be the fibre over its centre. Over a Noetherian commutative ring `k`, if the
cohomology of the fibres is finitely generated, then so is that of `E`
(`TauCeti.TopCat.finite_singularCohomology_of_mem_serreFibrations`). If `k` is a field, then
moreover

`dim Hᵐ(E) ≤ ∑_{n + q = m} ∑_{j an n-cell} dim Hq(Fⱼ)`

(`TauCeti.TopCat.finrank_singularCohomology_le_sum_of_mem_serreFibrations`). In the language of the
cohomological Serre spectral sequence, the right-hand side is the dimension of the first page in
total degree `m`. The proof only uses the exact sequences of the pairs `(p⁻¹(Xⁿ), p⁻¹(Xⁿ⁻¹))` of
consecutive stages of the filtration of `E` by the preimages of the skeleta, whose cohomology is
`∏ⱼ Hq(Fⱼ)` in degree `q + n` (`TauCeti.TopCat.preimageSkeletonPairSingularCohomologyIsoPi`).

The inequality can be strict: for the Hopf fibration `S³ → S²`, whose base has one cell in each of
the dimensions `0` and `2`, the right-hand side is `1` for `m = 0, 1, 2, 3`.

If the bound is attained in degree `m`, then restriction `Hᵐ(E) ⟶ Hᵐ(Fⱼ)` to the fibre over each
zero-cell `j` is surjective
(`TauCeti.TopCat.epi_singularCohomologyMap_fiberι_of_sum_le_finrank`): the image of `Hᵐ(E)` in the
cohomology of a stage of the filtration gains at most the dimension of the cohomology of the pair
at each step, so the image in the first stage, the disjoint union of the fibres over the zero-cells,
must have full dimension, and the cohomology of that stage restricts onto that of each fibre. In
the language of the spectral sequence, every differential into or out of total degree `m` is zero,
so the edge homomorphism is surjective.

## Main results

* `TauCeti.TopCat.finite_singularCohomology_of_mem_serreFibrations`: finiteness of the cohomology of
  the total space, over a Noetherian commutative ring.
* `TauCeti.TopCat.finrank_singularCohomology_le_sum_of_mem_serreFibrations`: the bound, over a
  field.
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
  (hp : serreFibrations p) (R : Type u) [Ring R]

/-! ### Finiteness -/

section Finite

variable (k : Type*) [CommRing k] [Linear k (ModuleCat.{u} R)] (M : ModuleCat.{u} R)

include hp in
/-- The cohomology of the pair of the stages `Xⁿ⁻¹ ⊆ Xⁿ` in degree `m` is finitely generated if
that of the fibres over the centres of the `n`-cells is in degree `m - n`. -/
private theorem finite_preimageSkeletonPair {C D : Set B} [RelCWComplex C D] (n m : ℕ)
    [_root_.Finite (cell C n)]
    (hfin : n ≤ m → ∀ j : cell C n, Module.Finite k
      ((p.fiber (map n j 0)).singularCohomology (ModuleCat.of R R) k M (m - n))) :
    Module.Finite k ((preimageSkeletonPair p C n).singularCohomology (ModuleCat.of R R) k M m) := by
  by_cases hnm : n ≤ m
  · obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hnm
    have := hfin hnm
    rw [Nat.add_sub_cancel] at this
    exact Module.Finite.equiv (preimageSkeletonPairSingularCohomologyIsoPi C hp R k M n q ≪≫
      ModuleCat.piIsoPi _).toLinearEquiv.symm
  · have := ModuleCat.subsingleton_of_isZero
      (isZero_singularCohomology_preimageSkeletonPair_of_lt C R k M hp n (not_le.1 hnm))
    infer_instance

variable [IsNoetherianRing k] [CWComplex (univ : Set B)] [RelCWComplex.Finite (univ : Set B)]

include hp in
/-- The cohomology of each stage of the filtration by the preimages of the skeleta is finitely
generated if that of the fibres is. -/
private theorem finite_stage {m : ℕ}
    (hfin : ∀ n q, n + q = m → ∀ j : cell (univ : Set B) n, Module.Finite k
      ((p.fiber (map n j 0)).singularCohomology (ModuleCat.of R R) k M q)) (N : ℕ) :
    Module.Finite k ((_root_.TopCat.of (p ⁻¹' (skeletonLT (univ : Set B) (N : ℕ∞) : Set B) :
      Set E)).singularCohomology (ModuleCat.of R R) k M m) := by
  induction N with
  | zero =>
    rw [Nat.cast_zero, skeletonLT_zero_eq_base]
    have := ModuleCat.subsingleton_of_isZero
      (isZero_singularCohomology_preimage_empty (ModuleCat.of R R) k M p m)
    infer_instance
  | succ n ih =>
    -- The exact sequence `Hᵐ(p⁻¹(Xⁿ), p⁻¹(Xⁿ⁻¹)) ⟶ Hᵐ(p⁻¹(Xⁿ)) ⟶ Hᵐ(p⁻¹(Xⁿ⁻¹))`.
    have : _root_.Finite (cell (univ : Set B) n) :=
      RelCWComplex.FiniteType.finite_cell (D := ∅) n
    have := finite_preimageSkeletonPair hp R k M (C := (univ : Set B)) n m
      fun hnm ↦ hfin n (m - n) (by omega)
    -- The second space of the pair is the previous stage.
    have : Module.Finite k ((preimageSkeletonPair p (univ : Set B) n).snd.singularCohomology
      (ModuleCat.of R R) k M m) := ih
    have hS := (preimageSkeletonPair p (univ : Set B) n).singularCohomology_exact_space
      (ModuleCat.of R R) k M m
    rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at hS
    -- The middle term is Noetherian, as both ends are.
    exact @Module.IsNoetherian.finite k _ _ _ _
      (isNoetherian_of_range_eq_ker _ _ hS.linearMap_ker_eq.symm)

include hp in
/-- **The cohomology of a fibration over a finite complex is finitely generated if that of its
fibres is.** Let `p : E ⟶ B` be a Serre fibration over a finite CW complex, let `k` be a Noetherian
commutative ring, and suppose that `Hq(p⁻¹(χⱼ(0)))` is a finitely generated `k`-module for every
cell `j` of dimension `n` with `n + q = m`. Then `Hᵐ(E)` is a finitely generated `k`-module. -/
theorem finite_singularCohomology_of_mem_serreFibrations {m : ℕ}
    (hfin : ∀ n q, n + q = m → ∀ j : cell (univ : Set B) n, Module.Finite k
      ((p.fiber (map n j 0)).singularCohomology (ModuleCat.of R R) k M q)) :
    Module.Finite k (E.singularCohomology (ModuleCat.of R R) k M m) := by
  -- The total space is the last stage of the filtration by the preimages of the skeleta.
  obtain ⟨N, hN⟩ := exists_skeletonLT_eq_complex (univ : Set B)
  have hE : p ⁻¹' (skeletonLT (univ : Set B) (N : ℕ∞) : Set B) = univ := by
    rw [hN _ le_rfl, preimage_univ]
  have := finite_stage hp R k M hfin N
  exact Module.Finite.equiv (asIso (_root_.TopCat.singularCohomologyMap (R := ModuleCat.of R R)
    (k := k) (M := M) (p.preimageIsoOfEqUniv hE).hom m)).toLinearEquiv.symm

end Finite

/-! ### The bound on the dimension -/

variable (k : Type*) [Field k] [Linear k (ModuleCat.{u} R)] (M : ModuleCat.{u} R)

include hp in
/-- The dimension of the cohomology of the pair of the stages `Xⁿ⁻¹ ⊆ Xⁿ` in degree `m`: zero for
`m < n`, and the sum over the `n`-cells of the dimensions of the cohomology of the fibres in degree
`m - n` otherwise. -/
private theorem finrank_preimageSkeletonPair {C D : Set B} [RelCWComplex C D] (n m : ℕ)
    [_root_.Finite (cell C n)]
    (hfin : n ≤ m → ∀ j : cell C n, Module.Finite k
      ((p.fiber (map n j 0)).singularCohomology (ModuleCat.of R R) k M (m - n))) :
    finrank k ((preimageSkeletonPair p C n).singularCohomology (ModuleCat.of R R) k M m) =
      if n ≤ m then ∑ᶠ j : cell C n, finrank k
        ((p.fiber (map n j 0)).singularCohomology (ModuleCat.of R R) k M (m - n)) else 0 := by
  split_ifs with hnm
  · obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hnm
    have := hfin hnm
    rw [Nat.add_sub_cancel] at this ⊢
    have := Fintype.ofFinite (cell C n)
    rw [(preimageSkeletonPairSingularCohomologyIsoPi C hp R k M n q ≪≫
      ModuleCat.piIsoPi _).toLinearEquiv.finrank_eq, finsum_eq_sum_of_fintype]
    exact Module.finrank_pi_fintype k
  · have := ModuleCat.subsingleton_of_isZero
      (isZero_singularCohomology_preimageSkeletonPair_of_lt C R k M hp n (not_le.1 hnm))
    exact finrank_zero_of_subsingleton

variable [CWComplex (univ : Set B)] [RelCWComplex.Finite (univ : Set B)]

include hp in
/-- The dimension of the cohomology of a stage of the filtration is at most the sum of those of the
pairs of consecutive stages up to it. -/
private theorem finrank_stage_le {m : ℕ}
    (hfin : ∀ n q, n + q = m → ∀ j : cell (univ : Set B) n, Module.Finite k
      ((p.fiber (map n j 0)).singularCohomology (ModuleCat.of R R) k M q)) (N : ℕ) :
    finrank k ((_root_.TopCat.of (p ⁻¹' (skeletonLT (univ : Set B) (N : ℕ∞) : Set B) :
      Set E)).singularCohomology (ModuleCat.of R R) k M m) ≤
      ∑ n ∈ Finset.range N, if n ≤ m then ∑ᶠ j : cell (univ : Set B) n, finrank k
        ((p.fiber (map n j 0)).singularCohomology (ModuleCat.of R R) k M (m - n)) else 0 := by
  induction N with
  | zero =>
    rw [Nat.cast_zero, skeletonLT_zero_eq_base]
    have := ModuleCat.subsingleton_of_isZero
      (isZero_singularCohomology_preimage_empty (ModuleCat.of R R) k M p m)
    exact finrank_zero_of_subsingleton.trans_le (Nat.zero_le _)
  | succ n ih =>
    -- The exact sequence `Hᵐ(p⁻¹(Xⁿ), p⁻¹(Xⁿ⁻¹)) ⟶ Hᵐ(p⁻¹(Xⁿ)) ⟶ Hᵐ(p⁻¹(Xⁿ⁻¹))`.
    have : _root_.Finite (cell (univ : Set B) n) :=
      RelCWComplex.FiniteType.finite_cell (D := ∅) n
    have hpair := fun hnm : n ≤ m ↦ hfin n (m - n) (Nat.add_sub_cancel' hnm)
    have := finite_preimageSkeletonPair hp R k M (C := (univ : Set B)) n m hpair
    -- The second space of the pair is the previous stage.
    have : Module.Finite k ((preimageSkeletonPair p (univ : Set B) n).snd.singularCohomology
      (ModuleCat.of R R) k M m) := finite_stage hp R k M hfin n
    have hS := (preimageSkeletonPair p (univ : Set B) n).singularCohomology_exact_space
      (ModuleCat.of R R) k M m
    rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at hS
    refine hS.finrank_le_finrank_add_finrank.trans ?_
    rw [Finset.sum_range_succ, add_comm]
    exact add_le_add ih (finrank_preimageSkeletonPair hp R k M n m hpair).le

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
        ((p.fiber (map x.1 j 0)).singularCohomology (ModuleCat.of R R) k M x.2) := by
  -- The total space is the last stage of the filtration by the preimages of the skeleta.
  obtain ⟨N, hN⟩ := exists_skeletonLT_eq_complex (univ : Set B)
  have hE : p ⁻¹' (skeletonLT (univ : Set B) ((max N (m + 1) : ℕ) : ℕ∞) : Set B) = univ := by
    rw [hN _ (le_max_left _ _), preimage_univ]
  refine (asIso (_root_.TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := k) (M := M)
    (p.preimageIsoOfEqUniv hE).hom m)).toLinearEquiv.finrank_eq.trans_le
    ((finrank_stage_le hp R k M hfin (max N (m + 1))).trans_eq ?_)
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun n q ↦ ∑ᶠ j : cell (univ : Set B) n,
    finrank k ((p.fiber (map n j 0)).singularCohomology (ModuleCat.of R R) k M q)),
    ← Finset.sum_filter]
  refine Finset.sum_congr (Finset.ext fun n ↦ ?_) fun _ _ ↦ rfl
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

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
    have hpair := fun hnm : n + 1 ≤ m ↦ hfin (n + 1) (m - (n + 1)) (Nat.add_sub_cancel' hnm)
    have := finite_preimageSkeletonPair hp R k M (C := (univ : Set B)) (n + 1) m hpair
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
    rw [Finset.sum_range_succ, ← add_assoc,
      ← finrank_preimageSkeletonPair hp R k M (n + 1) m hpair]
    refine (hS.finrank_range_le _).trans (Nat.add_le_add_right ?_ _)
    exact (congrArg (fun f ↦ finrank k (LinearMap.range f)) hfac).symm.trans_le ih

omit [RelCWComplex.Finite (univ : Set B)] in
/-- Restriction from the first stage of the skeletal filtration to the fibre over a zero-cell is
surjective in cohomology: the zero-skeleton is discrete, so a nonempty fibre over one of its points
is a retract of the first stage. -/
private theorem epi_singularCohomologyMap_fiber_stage_one (m : ℕ) {j : cell (univ : Set B) 0}
    {i : p.fiber (map 0 j 0) ⟶
      _root_.TopCat.of (p ⁻¹' (skeletonLT (univ : Set B) ((1 : ℕ) : ℕ∞) : Set B) : Set E)}
    (hi : i ≫ stageι p 1 = p.fiberι (map 0 j 0)) :
    Epi (_root_.TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := k) (M := M) i m) := by
  classical
  have hi' (x : p.fiber (map 0 j 0)) : (i x).val = x.val :=
    (congrArg (fun f ↦ f x) hi).trans (TopCat.Hom.fiberι_apply _ _ x)
  rcases isEmpty_or_nonempty (p.fiber (map 0 j 0)) with hF | ⟨⟨x₀⟩⟩
  · exact (isZero_singularCohomology_of_isEmpty (ModuleCat.of R R) k M _ m).epi _
  -- The map that is the identity on the fibre and `x₀` elsewhere is continuous, as the fibre is
  -- open and closed in the first stage.
  let S := (p ⁻¹' (skeletonLT (univ : Set B) ((1 : ℕ) : ℕ∞) : Set B) : Set E)
  let q (x : S) : skeletonLT (univ : Set B) ((1 : ℕ) : ℕ∞) := ⟨p x.val, x.property⟩
  have hq : Continuous q := (p.hom.continuous.comp continuous_subtypeVal).subtype_mk _
  have hclopen : IsClopen {x : S | p x.val = map 0 j 0} :=
    (isClopen_discrete {y : skeletonLT (univ : Set B) ((1 : ℕ) : ℕ∞) | y.val = map 0 j 0}).preimage
      hq
  have hmem (x : S) : p (if p x.val = map 0 j 0 then x.val else x₀.val) = map 0 j 0 := by
    split_ifs with h
    exacts [h, x₀.property]
  let r : C(S, p ⁻¹' {map 0 j 0}) :=
    ⟨fun x ↦ ⟨_, hmem x⟩, (continuous_subtypeVal.if
      (fun x hx ↦ by simp only [hclopen.frontier_eq, mem_empty_iff_false] at hx)
      continuous_const).subtype_mk hmem⟩
  have hr : i ≫ _root_.TopCat.ofHom r = 𝟙 (p.fiber (map 0 j 0)) :=
    _root_.TopCat.ext fun x ↦ Subtype.ext <|
      (ite_eq_left ((congrArg p (hi' x)).trans x.property)).trans (hi' x)
  refine epi_of_epi_fac (f := _root_.TopCat.singularCohomologyMap (_root_.TopCat.ofHom r) m)
    (h := 𝟙 _) ?_
  rw [← _root_.TopCat.singularCohomologyMap_comp, hr, _root_.TopCat.singularCohomologyMap_id]

include hp in
/-- **The equality case of the bound on the cohomology of a fibration.** Let `p : E ⟶ B` be a Serre
fibration over a finite CW complex, satisfying the hypotheses of
`TauCeti.TopCat.finrank_singularCohomology_le_sum_of_mem_serreFibrations` in degree `m`. If
`dim Hᵐ(E)` attains the upper bound of that theorem, then for every zero-cell `j` restriction
`Hᵐ(E) ⟶ Hᵐ(p⁻¹(b))` to the fibre over its point `b = χⱼ(0)` is surjective. -/
theorem epi_singularCohomologyMap_fiberι_of_sum_le_finrank {m : ℕ}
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
  have hlast : (p.preimageIsoOfEqUniv hE).hom = stageι p (max N m + 1) :=
    _root_.TopCat.ext fun x ↦ TopCat.Hom.preimageIsoOfEqUniv_hom_apply _ _ x
  have : IsIso (stageι p (max N m + 1)) := hlast ▸ inferInstance
  -- It suffices to show that restriction to the first stage is surjective.
  let i : p.fiber (map 0 j 0) ⟶
      _root_.TopCat.of (p ⁻¹' (skeletonLT (univ : Set B) ((1 : ℕ) : ℕ∞) : Set B) : Set E) :=
    _root_.TopCat.ofHom ⟨Set.inclusion (preimage_mono (singleton_subset_iff.2
      (by exact_mod_cast CWComplex.mem_skeletonLT_one_iff.2 ⟨j, rfl⟩))),
      continuous_inclusion _⟩
  have hi : i ≫ stageι p 1 = p.fiberι (map 0 j 0) :=
    _root_.TopCat.ext fun x ↦ (TopCat.Hom.fiberι_apply _ _ x).symm
  have := epi_singularCohomologyMap_fiber_stage_one R k M m hi
  suffices Epi (_root_.TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := k) (M := M)
      (stageι p 1) m) by
    rw [← hi, _root_.TopCat.singularCohomologyMap_comp]
    infer_instance
  -- The cohomology of the first stage has at most the dimension of that of the fibres together.
  have := finite_stage hp R k M hfin 1
  have hone := finrank_stage_le hp R k M hfin 1
  rw [Finset.sum_range_one, ite_eq_left (Nat.zero_le m)] at hone
  -- Restriction to the last stage is bijective, so the range of restriction to the first stage has
  -- at least the dimension of the cohomology of the fibres over the zero-cells together.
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
    Finset.sum_range_succ'] at h
  have hge := hone.trans (Nat.le_of_add_le_add_right ((Nat.add_comm _ _).trans_le (h.trans hle)))
  exact (ModuleCat.epi_iff_surjective _).2 <| LinearMap.range_eq_top.1 <|
    Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) hge)

end TauCeti.TopCat
