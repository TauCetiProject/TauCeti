/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Fibration.CellFiber
public import Mathlib.Topology.CWComplex.Classical.Finite
import Mathlib.LinearAlgebra.Dimension.Localization
import TauCeti.AlgebraicTopology.Cohomology.Fibration.SerreLocalSystem
import TauCeti.AlgebraicTopology.Cohomology.Fibration.SkeletalTower
import TauCeti.AlgebraicTopology.Cohomology.Point
import TauCeti.LinearAlgebra.Dimension.Exact
import TauCeti.LinearAlgebra.Dimension.Pi
import TauCeti.Topology.CWComplex.Classical.PathComponent
import TauCeti.Topology.CWComplex.Classical.Zero

/-!
# The cohomology of a fibration over a CW complex is bounded by that of its fibres

Let `p : E ⟶ B` be a Serre fibration over a CW complex, and for a cell `j` of `B` let
`Fⱼ = p⁻¹(χⱼ(0))` be the fibre over its centre. Fix a degree `m` such that `B` has finitely many
cells in each dimension up to `m`. Over a commutative ring `k`, if the modules `Hq(Fⱼ)` for the
`n`-cells `j` with `n + q = m` are Noetherian, then `Hᵐ(E)` is finitely generated
(`TauCeti.TopCat.finite_singularCohomology_of_mem_serreFibrations`). If `k` is a domain and these
modules are finitely generated, then

`rank Hᵐ(E) ≤ ∑_{n + q = m} ∑_{j an n-cell} rank Hq(Fⱼ)`

(`TauCeti.TopCat.finrank_singularCohomology_le_sum_of_mem_serreFibrations`). In the language of the
cohomological Serre spectral sequence, the right-hand side is the rank of the first page in total
degree `m`. The proof only uses the exact sequences of the pairs `(p⁻¹(Xⁿ), p⁻¹(Xⁿ⁻¹))` of
consecutive stages of the filtration of `E` by the preimages of the skeleta, whose cohomology is
`∏ⱼ Hq(Fⱼ)` in degree `q + n` (`TauCeti.TopCat.preimageSkeletonPairSingularCohomologyIsoPi`), and
the injectivity of the restriction `Hᵐ(E) ⟶ Hᵐ(p⁻¹(Xᵐ))`
(`TauCeti.TopCat.mono_singularCohomologyMap_subtypeVal_preimageSkeleton`), so `B` may have
infinite dimension, and there is no condition on its cells of dimension greater than `m`.

The inequality can be strict: for the Hopf fibration `S³ → S²`, whose base has one cell in each of
the dimensions `0` and `2`, the right-hand side is `1` for `m = 0, 1, 2, 3`.

If `k` is a field and the bound is attained in degree `m`, then restriction `Hᵐ(E) ⟶ Hᵐ(p⁻¹(b))` to
the fibre over every point `b` of `B` is surjective
(`TauCeti.TopCat.epi_singularCohomologyMap_fiberι_of_sum_le_finrank`). For the fibre over a
zero-cell, the image of `Hᵐ(E)` in the cohomology of a stage of the filtration gains at most the
dimension of the cohomology of the pair at each step, so the image in the first stage, the disjoint
union of the fibres over the zero-cells, must have full dimension, and the cohomology of that stage
restricts onto that of each fibre. Every point of `B` is joined to a zero-cell by a path, and
transport along it identifies the cohomologies of the two fibres
(`TauCeti.TopCat.fiberCohomologyTransport`). In the language of the spectral sequence, every
differential into or out of total degree `m` is zero, so the edge homomorphism is surjective.

## Main results

* `TauCeti.TopCat.finite_singularCohomology_of_mem_serreFibrations`: finiteness of the cohomology of
  the total space, over a commutative ring.
* `TauCeti.TopCat.finrank_singularCohomology_le_sum_of_mem_serreFibrations`: the bound, over a
  domain.
* `TauCeti.TopCat.epi_singularCohomologyMap_fiberι_of_sum_le_finrank`: when the bound is attained
  over a field, every class of every fibre extends.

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
/-- The cohomology of the pair of the stages `Xⁿ⁻¹ ⊆ Xⁿ` in degree `m` is Noetherian if that of the
fibres over the centres of the `n`-cells is in degree `m - n`. There is no condition for `n > m`. -/
private theorem isNoetherian_preimageSkeletonPair {C D : Set B} [RelCWComplex C D] (n m : ℕ)
    (hcell : n ≤ m → _root_.Finite (cell C n))
    (hfin : n ≤ m → ∀ j : cell C n, IsNoetherian k
      ((p.fiber (map n j 0)).singularCohomology (ModuleCat.of R R) k M (m - n))) :
    IsNoetherian k ((preimageSkeletonPair p C n).singularCohomology (ModuleCat.of R R) k M m) := by
  by_cases hnm : n ≤ m
  · obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hnm
    have := hcell hnm
    have := hfin hnm
    rw [Nat.add_sub_cancel] at this
    exact isNoetherian_of_linearEquiv (preimageSkeletonPairSingularCohomologyIsoPi C hp R k M n q ≪≫
      ModuleCat.piIsoPi _).toLinearEquiv.symm
  · have := ModuleCat.subsingleton_of_isZero
      (isZero_singularCohomology_preimageSkeletonPair_of_lt C R k M hp n (not_le.1 hnm))
    infer_instance

variable [CWComplex (univ : Set B)]

/-- The inclusion of the stage `p⁻¹(skeletonLT univ N)` of the skeletal filtration in the total
space. -/
private def stageι (p : E ⟶ B) (N : ℕ) :
    _root_.TopCat.of (p ⁻¹' (skeletonLT (univ : Set B) (N : ℕ∞) : Set B) : Set E) ⟶ E :=
  _root_.TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩

include hp in
/-- Restriction from the total space to the stage `p⁻¹(skeletonLT univ (m + 1))`, the preimage of
the `m`-skeleton, is injective in cohomology in degree `m`. -/
private theorem injective_singularCohomologyMap_stageι (m : ℕ) :
    Function.Injective (_root_.TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := k)
      (M := M) (stageι p (m + 1)) m).hom := by
  have h := mono_singularCohomologyMap_subtypeVal_preimageSkeleton (s := m) (n := m) hp R k M
    (univ : Set B) (subset_univ _) le_rfl
  rw [preimageSkeleton_def, Int.toNat_natCast_add_one, ModuleCat.mono_iff_injective] at h
  exact h

include hp in
/-- The cohomology of each stage of the filtration by the preimages of the skeleta is Noetherian if
that of the fibres is. -/
private theorem isNoetherian_stage {m : ℕ}
    (hcell : ∀ n ≤ m, _root_.Finite (cell (univ : Set B) n))
    (hfin : ∀ n q, n + q = m → ∀ j : cell (univ : Set B) n, IsNoetherian k
      ((p.fiber (map n j 0)).singularCohomology (ModuleCat.of R R) k M q)) (N : ℕ) :
    IsNoetherian k ((_root_.TopCat.of (p ⁻¹' (skeletonLT (univ : Set B) (N : ℕ∞) : Set B) :
      Set E)).singularCohomology (ModuleCat.of R R) k M m) := by
  induction N with
  | zero =>
    rw [Nat.cast_zero, skeletonLT_zero_eq_base]
    have := ModuleCat.subsingleton_of_isZero
      (isZero_singularCohomology_preimage_empty (ModuleCat.of R R) k M p m)
    infer_instance
  | succ n ih =>
    -- The exact sequence `Hᵐ(p⁻¹(Xⁿ), p⁻¹(Xⁿ⁻¹)) ⟶ Hᵐ(p⁻¹(Xⁿ)) ⟶ Hᵐ(p⁻¹(Xⁿ⁻¹))`.
    have := isNoetherian_preimageSkeletonPair hp R k M (C := (univ : Set B)) n m (hcell n)
      fun hnm ↦ hfin n (m - n) (Nat.add_sub_cancel' hnm)
    -- The second space of the pair is the previous stage.
    have : IsNoetherian k ((preimageSkeletonPair p (univ : Set B) n).snd.singularCohomology
      (ModuleCat.of R R) k M m) := ih
    have hS := (preimageSkeletonPair p (univ : Set B) n).singularCohomology_exact_space
      (ModuleCat.of R R) k M m
    rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at hS
    exact isNoetherian_of_range_eq_ker _ _ hS.linearMap_ker_eq.symm

include hp in
/-- **The cohomology of a fibration over a CW complex is finitely generated if that of its fibres is
Noetherian.** Let `p : E ⟶ B` be a Serre fibration over a CW complex with finitely many cells in
each dimension up to `m`, let `k` be a commutative ring, and suppose that `Hq(p⁻¹(χⱼ(0)))` is a
Noetherian `k`-module for every cell `j` of dimension `n` with `n + q = m`. Then `Hᵐ(E)` is a
finitely generated `k`-module. Over a Noetherian ring `k` it is enough that the modules
`Hq(p⁻¹(χⱼ(0)))` are finitely generated. -/
theorem finite_singularCohomology_of_mem_serreFibrations {m : ℕ}
    (hcell : ∀ n ≤ m, _root_.Finite (cell (univ : Set B) n))
    (hfin : ∀ n q, n + q = m → ∀ j : cell (univ : Set B) n, IsNoetherian k
      ((p.fiber (map n j 0)).singularCohomology (ModuleCat.of R R) k M q)) :
    Module.Finite k (E.singularCohomology (ModuleCat.of R R) k M m) := by
  -- The cohomology of the total space embeds in that of the preimage of the `m`-skeleton.
  have := isNoetherian_stage hp R k M hcell hfin (m + 1)
  have := isNoetherian_of_injective _ (injective_singularCohomologyMap_stageι hp R k M m)
  exact Module.IsNoetherian.finite k _

end Finite

/-! ### The bound on the rank -/

section Bound

variable (k : Type*) [CommRing k] [IsDomain k] [Linear k (ModuleCat.{u} R)] (M : ModuleCat.{u} R)

include hp in
/-- The cohomology of the pair of the stages `Xⁿ⁻¹ ⊆ Xⁿ` in degree `m` is finitely generated. Its
rank is zero for `m < n`, and the sum over the `n`-cells of the ranks of the cohomology of the
fibres in degree `m - n` otherwise. -/
private theorem finite_and_finrank_preimageSkeletonPair {C D : Set B} [RelCWComplex C D] (n m : ℕ)
    (hcell : n ≤ m → _root_.Finite (cell C n))
    (hfin : n ≤ m → ∀ j : cell C n, Module.Finite k
      ((p.fiber (map n j 0)).singularCohomology (ModuleCat.of R R) k M (m - n))) :
    Module.Finite k ((preimageSkeletonPair p C n).singularCohomology (ModuleCat.of R R) k M m) ∧
      finrank k ((preimageSkeletonPair p C n).singularCohomology (ModuleCat.of R R) k M m) =
      if n ≤ m then ∑ᶠ j : cell C n, finrank k
        ((p.fiber (map n j 0)).singularCohomology (ModuleCat.of R R) k M (m - n)) else 0 := by
  split_ifs with hnm
  · obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hnm
    have := hcell hnm
    have := hfin hnm
    rw [Nat.add_sub_cancel] at this ⊢
    have := Fintype.ofFinite (cell C n)
    let e := (preimageSkeletonPairSingularCohomologyIsoPi C hp R k M n q ≪≫
      ModuleCat.piIsoPi _).toLinearEquiv
    rw [e.finrank_eq, finsum_eq_sum_of_fintype]
    exact ⟨Module.Finite.equiv e.symm, Module.finrank_pi_of_hasRankNullity⟩
  · have := ModuleCat.subsingleton_of_isZero
      (isZero_singularCohomology_preimageSkeletonPair_of_lt C R k M hp n (not_le.1 hnm))
    exact ⟨inferInstance, finrank_zero_of_subsingleton⟩

variable [CWComplex (univ : Set B)]

include hp in
/-- The rank of the cohomology of a stage of the filtration is at most the sum of those of the pairs
of consecutive stages up to it. The cohomology of a stage need not be finitely generated, so this is
stated for the cardinal `Module.rank`, which it bounds by a natural number. -/
private theorem rank_stage_le {m : ℕ}
    (hcell : ∀ n ≤ m, _root_.Finite (cell (univ : Set B) n))
    (hfin : ∀ n q, n + q = m → ∀ j : cell (univ : Set B) n, Module.Finite k
      ((p.fiber (map n j 0)).singularCohomology (ModuleCat.of R R) k M q)) (N : ℕ) :
    Module.rank k ((_root_.TopCat.of (p ⁻¹' (skeletonLT (univ : Set B) (N : ℕ∞) : Set B) :
      Set E)).singularCohomology (ModuleCat.of R R) k M m) ≤
      (∑ n ∈ Finset.range N, if n ≤ m then ∑ᶠ j : cell (univ : Set B) n, finrank k
        ((p.fiber (map n j 0)).singularCohomology (ModuleCat.of R R) k M (m - n)) else 0 : ℕ) := by
  induction N with
  | zero =>
    rw [Nat.cast_zero, skeletonLT_zero_eq_base]
    have := ModuleCat.subsingleton_of_isZero
      (isZero_singularCohomology_preimage_empty (ModuleCat.of R R) k M p m)
    exact (rank_subsingleton' k _).trans_le zero_le
  | succ n ih =>
    -- The exact sequence `Hᵐ(p⁻¹(Xⁿ), p⁻¹(Xⁿ⁻¹)) ⟶ Hᵐ(p⁻¹(Xⁿ)) ⟶ Hᵐ(p⁻¹(Xⁿ⁻¹))`.
    obtain ⟨_, hpair⟩ := finite_and_finrank_preimageSkeletonPair hp R k M (C := (univ : Set B)) n m
      (hcell n) fun hnm ↦ hfin n (m - n) (Nat.add_sub_cancel' hnm)
    have hS := (preimageSkeletonPair p (univ : Set B) n).singularCohomology_exact_space
      (ModuleCat.of R R) k M m
    rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at hS
    rw [Finset.sum_range_succ, ← hpair, Nat.cast_add (R := Cardinal), finrank_eq_rank]
    -- The second space of the pair is the previous stage.
    exact hS.rank_le_rank_add_rank.trans ((add_le_add_right ih _).trans_eq (add_comm _ _))

include hp in
/-- **The rank of the cohomology of a fibration over a CW complex.** Let `p : E ⟶ B` be a Serre
fibration over a CW complex with finitely many cells in each dimension up to `m`, let `k` be a
domain, and suppose that `Hq(p⁻¹(χⱼ(0)))` is a finitely generated `k`-module for every cell `j` of
dimension `n` with `n + q = m`. Then the rank of `Hᵐ(E)` is at most the sum of the ranks of these
modules. -/
theorem finrank_singularCohomology_le_sum_of_mem_serreFibrations {m : ℕ}
    (hcell : ∀ n ≤ m, _root_.Finite (cell (univ : Set B) n))
    (hfin : ∀ n q, n + q = m → ∀ j : cell (univ : Set B) n, Module.Finite k
      ((p.fiber (map n j 0)).singularCohomology (ModuleCat.of R R) k M q)) :
    finrank k (E.singularCohomology (ModuleCat.of R R) k M m) ≤
      ∑ x ∈ Finset.antidiagonal m, ∑ᶠ j : cell (univ : Set B) x.1, finrank k
        ((p.fiber (map x.1 j 0)).singularCohomology (ModuleCat.of R R) k M x.2) := by
  -- The cohomology of the total space embeds in that of the preimage of the `m`-skeleton.
  refine (finrank_le_of_rank_le ((LinearMap.rank_le_of_injective _
    (injective_singularCohomologyMap_stageι hp R k M m)).trans
      (rank_stage_le hp R k M hcell hfin (m + 1)))).trans_eq ?_
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun n q ↦ ∑ᶠ j : cell (univ : Set B) n,
    finrank k ((p.fiber (map n j 0)).singularCohomology (ModuleCat.of R R) k M q))]
  exact Finset.sum_congr rfl fun n hn ↦ ite_eq_left (Finset.mem_range_succ_iff.1 hn)

end Bound

/-! ### The equality case -/

variable (k : Type*) [Field k] [Linear k (ModuleCat.{u} R)] (M : ModuleCat.{u} R)
  [CWComplex (univ : Set B)]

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
    (hcell : ∀ n ≤ m, _root_.Finite (cell (univ : Set B) n))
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
    obtain ⟨_, hpair⟩ := finite_and_finrank_preimageSkeletonPair hp R k M (C := (univ : Set B))
      (n + 1) m (hcell (n + 1)) fun hnm ↦ hfin (n + 1) (m - (n + 1)) (Nat.add_sub_cancel' hnm)
    have := finite_singularCohomology_of_mem_serreFibrations hp R k M hcell
      fun n q h j ↦ have := hfin n q h j; inferInstance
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
    rw [Finset.sum_range_succ, ← add_assoc, ← hpair]
    refine (hS.finrank_range_le _).trans (Nat.add_le_add_right ?_ _)
    exact (congrArg (fun f ↦ finrank k (LinearMap.range f)) hfac).symm.trans_le ih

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
/-- The equality case of the bound, for the fibre over the point of a zero-cell. -/
private theorem epi_singularCohomologyMap_fiberι_map_zero_of_sum_le_finrank {m : ℕ}
    (hcell : ∀ n ≤ m, _root_.Finite (cell (univ : Set B) n))
    (hfin : ∀ n q, n + q = m → ∀ j : cell (univ : Set B) n, Module.Finite k
      ((p.fiber (map n j 0)).singularCohomology (ModuleCat.of R R) k M q))
    (h : ∑ x ∈ Finset.antidiagonal m, ∑ᶠ j : cell (univ : Set B) x.1, finrank k
        ((p.fiber (map x.1 j 0)).singularCohomology (ModuleCat.of R R) k M x.2) ≤
      finrank k (E.singularCohomology (ModuleCat.of R R) k M m))
    (j : cell (univ : Set B) 0) :
    Epi (_root_.TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := k) (M := M)
      (p.fiberι (map 0 j 0)) m) := by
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
  have := isNoetherian_stage hp R k M hcell
    (fun n q h j ↦ have := hfin n q h j; inferInstance) 1
  have hone := finrank_le_of_rank_le (rank_stage_le hp R k M hcell hfin 1)
  rw [Finset.sum_range_one, ite_eq_left (Nat.zero_le m)] at hone
  -- Restriction to the preimage of the `m`-skeleton is injective, so the range of restriction to
  -- the first stage has at least the dimension of the cohomology of the fibres over the zero-cells
  -- together.
  have hle := finrank_range_stageι_le hp R k M hcell hfin m
  rw [LinearMap.finrank_range_of_inj (injective_singularCohomologyMap_stageι hp R k M m),
    Finset.sum_congr rfl fun n hn ↦
      ite_eq_left (Nat.add_one_le_iff.2 (Finset.mem_range.1 hn))] at hle
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun n q ↦ ∑ᶠ j : cell (univ : Set B) n,
    finrank k ((p.fiber (map n j 0)).singularCohomology (ModuleCat.of R R) k M q)),
    Finset.sum_range_succ'] at h
  have hge := hone.trans (Nat.le_of_add_le_add_right ((Nat.add_comm _ _).trans_le (h.trans hle)))
  exact (ModuleCat.epi_iff_surjective _).2 <| LinearMap.range_eq_top.1 <|
    Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) hge)

include hp in
/-- **The equality case of the bound on the cohomology of a fibration.** Let `p : E ⟶ B` be a Serre
fibration over a CW complex satisfying the hypotheses of
`TauCeti.TopCat.finrank_singularCohomology_le_sum_of_mem_serreFibrations` in degree `m`, over a
field `k`. If `dim Hᵐ(E)` attains the upper bound of that theorem, then restriction
`Hᵐ(E) ⟶ Hᵐ(p⁻¹(b))` to the fibre over every point `b` of `B` is surjective. -/
theorem epi_singularCohomologyMap_fiberι_of_sum_le_finrank {m : ℕ}
    (hcell : ∀ n ≤ m, _root_.Finite (cell (univ : Set B) n))
    (hfin : ∀ n q, n + q = m → ∀ j : cell (univ : Set B) n, Module.Finite k
      ((p.fiber (map n j 0)).singularCohomology (ModuleCat.of R R) k M q))
    (h : ∑ x ∈ Finset.antidiagonal m, ∑ᶠ j : cell (univ : Set B) x.1, finrank k
        ((p.fiber (map x.1 j 0)).singularCohomology (ModuleCat.of R R) k M x.2) ≤
      finrank k (E.singularCohomology (ModuleCat.of R R) k M m))
    (b : B) :
    Epi (_root_.TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := k) (M := M)
      (p.fiberι b) m) := by
  -- Transport along a path from a zero-cell to `b` is an isomorphism between the cohomologies of
  -- the two fibres, and is compatible with the restrictions from `E`.
  obtain ⟨j, hj⟩ := exists_joinedIn_map_zero (mem_univ b)
  obtain ⟨γ⟩ := hj.joined
  have := epi_singularCohomologyMap_fiberι_map_zero_of_sum_le_finrank hp R k M hcell hfin h j
  have hγ : _root_.TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := k) (M := M)
      (p.fiberι b) m = _root_.TopCat.singularCohomologyMap (p.fiberι (map 0 j 0)) m ≫
        fiberCohomologyTransport hp (ModuleCat.of R R) k M m γ := by
    rw [← TopCat.Hom.pullbackFiberι_comp_pullbackSnd p _ (TopCat.pathEquiv.symm γ).hom₀,
      ← TopCat.Hom.pullbackFiberι_comp_pullbackSnd p _ (TopCat.pathEquiv.symm γ).hom₁,
      _root_.TopCat.singularCohomologyMap_comp, _root_.TopCat.singularCohomologyMap_comp,
      Category.assoc, singularCohomologyMap_pullbackFiberι_comp_fiberCohomologyTransport]
  rw [hγ]
  infer_instance

end TauCeti.TopCat
