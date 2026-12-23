/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.CWComplex.Classical.Basic
public import TauCeti.AlgebraicTopology.Cohomology.LerayHirsch.Restriction
public import TauCeti.Topology.Category.TopCat.Trivialization
public import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence
public import TauCeti.Topology.Homotopy.SerreFibration.FiberBundle
import TauCeti.AlgebraicTopology.Cellular.SkeletonNeighborhood
import TauCeti.AlgebraicTopology.Cohomology.ConnectedMap
import TauCeti.AlgebraicTopology.Cohomology.LerayHirsch.DisjointUnion
import TauCeti.AlgebraicTopology.Cohomology.LerayHirsch.FiniteCover
import TauCeti.AlgebraicTopology.Cohomology.WeakHomotopyEquivalence
import TauCeti.AlgebraicTopology.Homotopy.CWApproximation.Sigma
import TauCeti.AlgebraicTopology.Homotopy.Relative.Skeleton
import TauCeti.LinearAlgebra.LinearIndependent.LinearEquiv
import TauCeti.Topology.CWComplex.Classical.OpenCells
import TauCeti.Topology.Homotopy.SerreFibration.Connected
import TauCeti.Topology.Homotopy.SerreFibration.WeakHomotopyEquivalence

/-!
# The Leray–Hirsch theorem for Serre fibrations

Let `k` be a commutative ring, `p : E ⟶ B` a Serre fibration over an arbitrary space and
`e d : ι d → Hᵈ(E; k)` families of global classes, finite in each degree, with Leray–Hirsch map
`⨁_{d + q = n} ⨁_{i : ι d} H^q(B; k) ⟶ Hⁿ(E; k)`, `(a_{d,i}) ↦ ∑ p^* a_{d,i} ⌣ e_{d,i}`
(`TopCat.lerayHirsch`).

If the classes restrict to a basis of the cohomology of every fibre in degrees `≤ n`, this map is
bijective in degree `n`: up to degree `n`, every class of `E` is a combination of the `e_{d,i}` with
unique coefficients in the cohomology of `B`
(`TopCat.lerayHirsch_bijective_of_mem_serreFibrations`). In particular the theorem holds for every
fibre bundle (`TopCat.lerayHirsch_bijective_of_exists_trivialization`), where the hypothesis can
also be read in the charts (`TopCat.lerayHirsch_bijective_of_exists_fiberInclusion`). Nothing is
assumed about `B`, which need not be paracompact, connected or of finite type, or about the homology
of the fibres.

The proof compares restrictions of `p`, and has four steps.

* **Contractible bases.** The source reduces to the summands `H⁰(B; k) = k` of the classes of degree
  `n`, so bijectivity in degree `n` says that these form a basis of `Hⁿ(E; k)`
  (`TopCat.lerayHirsch_bijective_of_contractibleSpace`). Over a contractible subset of `B` the
  inclusion of a fibre is a weak homotopy equivalence, so the hypothesis on that fibre suffices
  (`TopCat.lerayHirschRestrict_bijective_of_contractibleSpace`).
* **Skeleta of a CW complex.** The skeleton `Xⁿ` is the union of a relatively open neighbourhood of
  `Xⁿ⁻¹`, weakly equivalent to it, and of the open `n`-cells. The open cells are disjoint and
  contractible. They meet the neighbourhood in the cells without their closed inner halves, where
  some coordinate has absolute value more than `1/2`: a finite union of open subsets whose finite
  intersections correspond to convex sets, hence are empty or contractible. The Mayer–Vietoris step
  (`TopCat.lerayHirschRestrict_union_bijective`,
  `TopCat.lerayHirschRestrict_inter_biUnion_bijective`) and additivity
  (`TopCat.lerayHirschRestrict_iUnion_bijective`) pass from `Xⁿ⁻¹` to `Xⁿ`.
* **CW complexes.** The inclusions of `Xⁿ⁺¹` and of its preimage are `(n + 1)`-connected, so they
  induce isomorphisms on cohomology in degrees `≤ n`.
* **Arbitrary bases.** The pullback of `p` along a CW approximation of `B` has the same fibres, and
  its total space is weakly equivalent to `E`.

## Main results

* `TopCat.lerayHirsch_bijective_of_mem_serreFibrations`: **the Leray–Hirsch theorem** for a Serre
  fibration over an arbitrary base.
* `TopCat.lerayHirsch_bijective_of_exists_trivialization`: the case of a locally trivial map.
* `TopCat.lerayHirsch_bijective_of_exists_fiberInclusion`: the same, with the classes restricting
  to a basis of the cohomology of the model fibre along the fibre inclusions of trivializations.
* `TopCat.lerayHirsch_bijective_of_contractibleSpace`,
  `TopCat.lerayHirschRestrict_bijective_of_contractibleSpace`: the case of a contractible base, and
  of a contractible subset of the base of a Serre fibration.
* `TopCat.lerayHirschRestrict_bijective_iff_of_isWeakHomotopyEquivalence`: invariance under a
  weakly equivalent enlargement of a subset of the base.
* `TopCat.span_singularCohomologyMap_fiberInclusion_eq_top`: a class whose restriction to a fibre
  `p⁻¹(x)` spans its cohomology also spans along the fibre inclusion of a trivialization.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Theorem 4D.1 (Leray–Hirsch) and its proof.
* T. tom Dieck, *Algebraic Topology*, EMS Textbooks in Mathematics, 2008, Section 17.8.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Metric Set TauCeti Topology RelCWComplex
open scoped DirectSum Function

universe w u

namespace TauCeti

section Cells

variable {X : Type*} [TopologicalSpace X] [T2Space X] {C D : Set X} [RelCWComplex C D]

/-- The trace on an open cell of the open neighbourhood of the lower skeleton consists of the points
of coordinates of absolute value more than `2⁻¹` in some direction. -/
private lemma openCell_inter_skeletonOpenNeighborhood_eq {n : ℕ} (i : cell C n) :
    openCell n i ∩ skeletonOpenNeighborhood C n = openCell n i ∩
      ⋃ j ∈ (Finset.univ : Finset (Fin n × Bool)), (map n i).symm ⁻¹'
        {y | 2⁻¹ < bif j.2 then y j.1 else -y j.1} := by
  ext x
  refine and_congr_right fun hx ↦ ?_
  rw [← map_map_symm n hx, map_mem_skeletonOpenNeighborhood_iff i
    (mem_ball_zero_iff.1 (map_symm_mem_ball n hx)).le, map_map_symm n hx, ← not_le,
    pi_norm_le_iff_of_nonneg (by norm_num)]
  simp [Real.norm_eq_abs, lt_abs, or_comm]

end Cells

end TauCeti

namespace TopCat

variable {k : Type w} [CommRing k] {E B : TopCat.{w}} {p : E ⟶ B} {ι : ℕ → Type u}
  [∀ d, DecidableEq (ι d)]
  {e : ∀ d, ι d → E.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) d}

section Contractible

/-- If a map `f` induces an isomorphism on `Hᵈ`, a family of classes of degree `d` is a basis if and
only if its pullback along `f` is. -/
private lemma linearIndependent_and_top_le_span_singularCohomologyMap_iff {κ : Type*} {X Y : TopCat}
    (f : X ⟶ Y) (d : ℕ) [IsIso (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{w} k)) (k := k)
      (M := 𝟙_ (ModuleCat.{w} k)) f d)]
    (v : κ → Y.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) d) :
    (LinearIndependent k (fun i ↦ TopCat.singularCohomologyMap f d (v i)) ∧
        ⊤ ≤ Submodule.span k (Set.range fun i ↦ TopCat.singularCohomologyMap f d (v i))) ↔
      LinearIndependent k v ∧ ⊤ ≤ Submodule.span k (Set.range v) :=
  (asIso (TopCat.singularCohomologyMap f d)
    ).toLinearEquiv.linearIndependent_and_top_le_span_range_comp_iff v

/-- **The Leray–Hirsch map over a contractible base** is bijective in degree `n` as soon as the
classes `e n i` form a basis of `Hⁿ(E; k)`: its source reduces to the summands `H⁰(B; k) = k` of the
classes of degree `n`. -/
theorem lerayHirsch_bijective_of_contractibleSpace [ContractibleSpace B] (p : E ⟶ B) (n : ℕ)
    (hli : LinearIndependent k (e n)) (hspan : ⊤ ≤ Submodule.span k (Set.range (e n))) :
    Function.Bijective (lerayHirsch p n e) := by
  let x : B := Classical.arbitrary B
  let φ := Finsupp.lsum (R := k) k fun i : ι n ↦ (DirectSum.lof k _
    (fun j : Σ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = n}, ι pq.val.1 ↦
      B.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) j.1.val.2)
    ⟨⟨(n, 0), add_zero n⟩, i⟩) ∘ₗ (LinearMap.toSpanSingleton k _ B.singularCohomologyZeroOne)
  -- On the combinations of the units of `H⁰(B; k)`, the map takes combinations of the classes.
  have hcomp : lerayHirsch p n e ∘ₗ φ = Finsupp.linearCombination k (e n) := by
    ext i
    simp only [φ, LinearMap.comp_apply, Finsupp.lsingle_apply, Finsupp.lsum_single,
      LinearMap.toSpanSingleton_apply, one_smul, Finsupp.linearCombination_single]
    exact (lerayHirsch_lof p n e n 0 (add_zero n) i _).trans (by
      rw [singularCohomologyMap_singularCohomologyZeroOne,
        singularCup_singularCohomologyZeroOne_left])
  have hφ : Function.Surjective φ := fun g ↦ by
    induction g using DirectSum.induction_on with
    | zero => exact ⟨0, map_zero φ⟩
    | add g g' hg hg' =>
      obtain ⟨⟨c, rfl⟩, ⟨c', rfl⟩⟩ := And.intro hg hg'
      exact ⟨c + c', map_add φ c c'⟩
    | of j a =>
      obtain ⟨⟨⟨d, q⟩, h⟩, i⟩ := j
      by_cases hq : q = 0
      · subst hq
        obtain rfl : d = n := h
        refine ⟨Finsupp.single i (singularCohomologyZeroEval x a), ?_⟩
        simp only [φ, Finsupp.lsum_single, LinearMap.comp_apply,
          LinearMap.toSpanSingleton_apply]
        rw [← eq_singularCohomologyZeroEval_smul_singularCohomologyZeroOne x a]
        exact DirectSum.lof_eq_of k _ _ _ _
      · have := ModuleCat.subsingleton_of_isZero (isZero_singularCohomology_of_contractibleSpace
          (R := 𝟙_ (ModuleCat.{w} k)) (k := k) (M := 𝟙_ (ModuleCat.{w} k)) B hq)
        exact ⟨0, by rw [Subsingleton.elim a 0, map_zero, map_zero]⟩
  refine ⟨(injective_iff_map_eq_zero _).2 fun g hg ↦ ?_, ?_⟩
  · obtain ⟨c, rfl⟩ := hφ g
    rw [linearIndependent_iff.1 hli c ((LinearMap.congr_fun hcomp c).symm.trans hg), map_zero]
  · refine Function.Surjective.of_comp (g := φ) ?_
    rw [← LinearMap.coe_comp, hcomp, ← LinearMap.range_eq_top, Finsupp.range_linearCombination]
    exact top_le_iff.1 hspan

end Contractible

section Subsets

variable (hp : TauCeti.TopCat.serreFibrations p)
include hp

/-- The Leray–Hirsch map of a Serre fibration does not change, as far as bijectivity is concerned,
when a subset of the base is replaced by a weakly equivalent larger subset. -/
theorem lerayHirschRestrict_bijective_iff_of_isWeakHomotopyEquivalence {S T : Set B} (hST : S ⊆ T)
    (h : (ContinuousMap.inclusion hST).IsWeakHomotopyEquivalence) (n : ℕ) :
    Function.Bijective (lerayHirschRestrict p e S n) ↔
      Function.Bijective (lerayHirschRestrict p e T n) := by
  have hE := TauCeti.TopCat.isWeakHomotopyEquivalence_inclusion_preimage hp hST h
  refine lerayHirschRestrict_bijective_iff_of_bijective p e hST n ?_ fun q _ ↦ ?_
  · have := hE.isIso_singularCohomologyMap (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n
    exact ConcreteCategory.bijective_of_isIso _
  · have := h.isIso_singularCohomologyMap (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) q
    exact ConcreteCategory.bijective_of_isIso _

/-- The Leray–Hirsch map of a Serre fibration over a contractible subset `S` of the base is
bijective in degree `n` when the classes `e n i` restrict to a basis of the cohomology in degree `n`
of the fibre over a point of `S`. -/
theorem lerayHirschRestrict_bijective_of_contractibleSpace {S : Set B} [ContractibleSpace S]
    {x : B} (hx : x ∈ S) (n : ℕ)
    (hli : LinearIndependent k fun i ↦ TopCat.singularCohomologyMap (p.fiberι x) n (e n i))
    (hspan : ⊤ ≤ Submodule.span k
      (Set.range fun i ↦ TopCat.singularCohomologyMap (p.fiberι x) n (e n i))) :
    Function.Bijective (lerayHirschRestrict p e S n) := by
  have hxS : {x} ⊆ S := Set.singleton_subset_iff.2 hx
  -- The inclusion of the fibre into `p⁻¹ S` is a weak homotopy equivalence.
  let f : p.fiber x ⟶ TopCat.of (p ⁻¹' S) :=
    ofHom (ContinuousMap.inclusion (Set.preimage_mono hxS))
  have hf : f ≫ ofHom (ContinuousMap.subtypeVal (p ⁻¹' S)) = p.fiberι x := by
    ext y
    exact (p.fiberι_apply x y).symm
  have := (TauCeti.TopCat.isWeakHomotopyEquivalence_inclusion_preimage hp hxS
    (ContinuousMap.isWeakHomotopyEquivalence_of_contractibleSpace _)).isIso_singularCohomologyMap
      (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n
  obtain ⟨h₁, h₂⟩ := (linearIndependent_and_top_le_span_singularCohomologyMap_iff f n fun i ↦
    TopCat.singularCohomologyMap (ofHom (ContinuousMap.subtypeVal (p ⁻¹' S))) n (e n i)).1 (by
      simpa only [← hf, TopCat.singularCohomologyMap_comp, ConcreteCategory.comp_apply] using
        And.intro hli hspan)
  exact lerayHirsch_bijective_of_contractibleSpace _ n h₁ h₂

end Subsets

section CWComplex

variable (hp : TauCeti.TopCat.serreFibrations p) [T2Space B] {C : Set B} [Topology.CWComplex C]
  {N : ℕ} (hfin : ∀ d ≤ N, Finite (ι d))
  (hb : ∀ b, ∀ d ≤ N,
    LinearIndependent k (fun i ↦ TopCat.singularCohomologyMap (p.fiberι b) d (e d i)) ∧
      ⊤ ≤ Submodule.span k
        (Set.range fun i ↦ TopCat.singularCohomologyMap (p.fiberι b) d (e d i)))
include hp hfin hb

omit [T2Space B] hfin in
/-- The Leray–Hirsch map over the part of an open cell corresponding to a convex set. -/
private lemma lerayHirschRestrict_openCell_inter_bijective {n : ℕ} (i : cell C n)
    {A : Set (Fin n → ℝ)} (hA : Convex ℝ A) {m : ℕ} (hm : m ≤ N) :
    Function.Bijective (lerayHirschRestrict p e (openCell n i ∩ (map n i).symm ⁻¹' A) m) := by
  obtain hS | hS := (openCell n i ∩ (map n i).symm ⁻¹' A).eq_empty_or_nonempty
  · rw [hS]
    exact lerayHirschRestrict_empty_bijective p e m
  · have := contractibleSpace_openCell_inter i hA hS
    obtain ⟨b, hbS⟩ := hS
    exact lerayHirschRestrict_bijective_of_contractibleSpace hp hbS m (hb b m hm).1 (hb b m hm).2

omit hfin in
/-- The Leray–Hirsch map over an open cell without its closed inner half, a finite union of
subsets corresponding to convex sets. -/
private lemma lerayHirschRestrict_openCell_inter_skeletonOpenNeighborhood_bijective {n : ℕ}
    (i : cell C n) : ∀ m ≤ N, Function.Bijective
      (lerayHirschRestrict p e (openCell n i ∩ skeletonOpenNeighborhood C n) m) := by
  have hlin (j : Fin n × Bool) :
      IsLinearMap ℝ fun y : Fin n → ℝ ↦ bif j.2 then y j.1 else -y j.1 := by
    obtain ⟨j, _ | _⟩ := j
    · exact (-LinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).isLinear
    · exact (LinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).isLinear
  rw [openCell_inter_skeletonOpenNeighborhood_eq]
  -- The inverse of the characteristic map is continuous on the open cell.
  have hcont : Continuous fun x : openCell n i ↦ (map n i).symm (x : B) := by
    simpa only [Function.comp_def, openCellHomeomorph_symm_apply] using
      continuous_subtypeVal.comp (openCellHomeomorph n i).symm.continuous
  refine lerayHirschRestrict_inter_biUnion_bijective p e _ N _ (fun j _ ↦ ?_) fun t _ _ m hm ↦ ?_
  · have hj : IsOpen {y : Fin n → ℝ | 2⁻¹ < bif j.2 then y j.1 else -y j.1} :=
      isOpen_lt continuous_const (hlin j).mk'.continuous_of_finiteDimensional
    exact hj.preimage hcont
  · rw [← preimage_iInter₂]
    exact lerayHirschRestrict_openCell_inter_bijective hp hb i
      (convex_iInter₂ fun j _ ↦ convex_halfSpace_gt (hlin j) _) hm

/-- The induction step over the skeleta: attaching the `n`-cells. -/
private lemma lerayHirschRestrict_skeletonLT_succ_bijective (n : ℕ)
    (h : ∀ m ≤ N, Function.Bijective (lerayHirschRestrict p e (skeletonLT C n : Set B) m)) :
    ∀ m ≤ N, Function.Bijective
      (lerayHirschRestrict p e (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set B) m) := by
  have hcell (i : cell C n) : openCell n i ⊆ (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set B) :=
    openCell_subset_skeletonLT n i
  have hdisj : Pairwise (Disjoint on fun i : cell C n ↦ openCell (C := C) n i) := fun i j hij ↦
    disjoint_openCell_of_ne fun h ↦ hij (eq_of_heq (Sigma.mk.inj_iff.1 h).2)
  -- The skeleton is the union of the neighbourhood of the lower skeleton and the open cells.
  have hunion : skeletonOpenNeighborhood C n ∪ ⋃ i : cell C n, openCell n i =
      (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set B) := by
    refine Subset.antisymm (union_subset (skeletonOpenNeighborhood_subset_skeletonLT_succ C n)
      (iUnion_subset hcell)) fun x hx ↦ ?_
    by_cases hxi : ∃ i : cell C n, x ∈ openCell n i
    · exact Or.inr (mem_iUnion.2 hxi)
    · exact Or.inl (skeletonLT_subset_skeletonOpenNeighborhood n
        (mem_skeletonLT_of_forall_notMem_openCell n hx fun i hi ↦ hxi ⟨i, hi⟩))
  have hinter : skeletonOpenNeighborhood C n ∩ ⋃ i : cell C n, openCell n i =
      ⋃ i : cell C n, openCell n i ∩ skeletonOpenNeighborhood C n := by
    rw [inter_comm, iUnion_inter]
  rw [← hunion]
  refine lerayHirschRestrict_union_bijective p e ?_ ?_ N (fun m hm ↦ ?_) (fun m hm ↦ ?_)
    fun m hm ↦ ?_
  · exact (isOpen_preimage_val_skeletonOpenNeighborhood C n).preimage
      (continuous_inclusion hunion.le)
  · rw [preimage_iUnion]
    exact isOpen_iUnion fun i ↦ isOpen_preimage_val_openCell n hunion.le i
  · -- The neighbourhood deformation retracts onto the lower skeleton.
    refine (lerayHirschRestrict_bijective_iff_of_isWeakHomotopyEquivalence hp
      (skeletonLT_subset_skeletonOpenNeighborhood n) ?_ m).1 (h m hm)
    have hw := (TopPair.homotopyEquivSnd _ _ ⟨skeletonPairToOpenNeighborhoodHomotopy C n⟩
      ⟨skeletonOpenNeighborhoodToPairHomotopy C n⟩).isWeakHomotopyEquivalence
    refine (congrArg ContinuousMap.IsWeakHomotopyEquivalence ?_).mp hw
    refine (TopPair.homotopyEquivSnd_toFun _ _ _ _).trans (ContinuousMap.ext fun x ↦ ?_)
    exact Subtype.ext (skeletonPairToOpenNeighborhood_snd_apply C n x)
  · refine lerayHirschRestrict_iUnion_bijective p e hdisj
      (fun i ↦ isOpen_preimage_val_openCell n (iUnion_subset hcell) i) m
      (fun d hd ↦ hfin d (hd.trans hm)) fun i ↦ ?_
    have := lerayHirschRestrict_openCell_inter_bijective hp hb i convex_univ hm
    rwa [preimage_univ, inter_univ] at this
  · rw [hinter]
    refine lerayHirschRestrict_iUnion_bijective p e
      (fun i j hij ↦ (hdisj hij).mono inter_subset_left inter_subset_left) (fun i ↦ ?_) m
      (fun d hd ↦ hfin d (hd.trans hm)) fun i ↦
        lerayHirschRestrict_openCell_inter_skeletonOpenNeighborhood_bijective hp hb i m hm
    have hsub : ⋃ i : cell C n, openCell n i ∩ skeletonOpenNeighborhood C n ⊆
        (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set B) :=
      iUnion_subset fun i ↦ inter_subset_left.trans (hcell i)
    exact (isOpen_preimage_val_openCell n hsub i).inter
      ((isOpen_preimage_val_skeletonOpenNeighborhood C n).preimage (continuous_inclusion hsub))

omit [T2Space B] [Topology.CWComplex C] in
/-- The Leray–Hirsch map of a Serre fibration over a CW complex. -/
private lemma lerayHirsch_bijective_of_cwComplex [T2Space B]
    [Topology.CWComplex (Set.univ : Set B)] : Function.Bijective (lerayHirsch p N e) := by
  have hskel (s : ℕ) : ∀ m ≤ N, Function.Bijective
      (lerayHirschRestrict p e (skeletonLT (Set.univ : Set B) s : Set B) m) := by
    induction s with
    | zero =>
      intro m _
      rw [Nat.cast_zero, Topology.CWComplex.skeletonLT_zero_eq_empty]
      exact lerayHirschRestrict_empty_bijective p e m
    | succ s ih => exact lerayHirschRestrict_skeletonLT_succ_bijective hp hfin hb s ih
  -- The `(N + 1)`-skeleton carries the cohomology in degrees `≤ N`, in the base and in `E`.
  let S : Set B := skeletonLT (Set.univ : Set B) ((N + 1 : ℕ) + 1)
  have hS : (ContinuousMap.inclusion (Set.subset_univ S)).IsNConnected (N + 1) :=
    isNConnected_inclusion_skeletonLT rfl _
  have hE := TauCeti.TopCat.isNConnected_inclusion_preimage hp (Set.subset_univ S) hS
  refine (lerayHirschRestrict_univ_bijective_iff p e N).1 <|
    (lerayHirschRestrict_bijective_iff_of_bijective p e (Set.subset_univ S) N ?_ fun q hq ↦ ?_).1
      (hskel (N + 1 + 1) N le_rfl)
  · have := hE.isIso_singularCohomologyMap k k (ModuleCat.of k k) (Nat.lt_succ_self N)
    exact ConcreteCategory.bijective_of_isIso _
  · have := hS.isIso_singularCohomologyMap k k (ModuleCat.of k k) (Nat.lt_succ_of_le hq)
    exact ConcreteCategory.bijective_of_isIso _

end CWComplex

/-- **The Leray–Hirsch theorem for Serre fibrations.** Let `p : E ⟶ B` be a Serre fibration over an
arbitrary space, `k` a commutative ring and `n` a natural number. Let `e d i ∈ Hᵈ(E; k)` be global
classes, finitely many in each degree `d ≤ n`, whose restrictions to every fibre `p⁻¹(b)` form a
basis of `Hᵈ(p⁻¹(b); k)` for all `d ≤ n`. Then the Leray–Hirsch map
`⨁_{d + q = n} ⨁_{i : ι d} H^q(B; k) ⟶ Hⁿ(E; k)`, `(a_{d,i}) ↦ ∑ p^* a_{d,i} ⌣ e_{d,i}`,
is bijective. -/
theorem lerayHirsch_bijective_of_mem_serreFibrations (hp : TauCeti.TopCat.serreFibrations p) (n : ℕ)
    (hfin : ∀ d ≤ n, Finite (ι d))
    (hb : ∀ b, ∀ d ≤ n,
      LinearIndependent k (fun i ↦ TopCat.singularCohomologyMap (p.fiberι b) d (e d i)) ∧
        ⊤ ≤ Submodule.span k
          (Set.range fun i ↦ TopCat.singularCohomologyMap (p.fiberι b) d (e d i))) :
    Function.Bijective (lerayHirsch p n e) := by
  -- Pull `p` back along a CW approximation of `B`.
  let g := sigmaCWApproximationMap B
  have hg : g.hom.IsWeakHomotopyEquivalence := isWeakHomotopyEquivalence_sigmaCWApproximationMap B
  have hE := TauCeti.TopCat.isWeakHomotopyEquivalence_pullbackSnd hp hg
  refine (lerayHirsch_bijective_iff_of_bijective (pullbackSnd g p) g
    (isPullback_pullbackSnd_pullbackFst g p).w (e' := fun d i ↦
      TopCat.singularCohomologyMap (pullbackSnd g p) d (e d i)) (fun _ _ _ ↦ rfl) ?_
      fun q _ ↦ ?_).1 <| lerayHirsch_bijective_of_cwComplex
        (TauCeti.TopCat.mem_serreFibrations_pullbackFst hp g) hfin fun b d hd ↦ ?_
  · have := hE.isIso_singularCohomologyMap (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n
    exact ConcreteCategory.bijective_of_isIso _
  · have := hg.isIso_singularCohomologyMap (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) q
    exact ConcreteCategory.bijective_of_isIso _
  · -- The fibres of the pullback are fibres of `p`.
    have h := (linearIndependent_and_top_le_span_singularCohomologyMap_iff
      (p.fiberPullbackFstIso g b).hom d _).2 (hb (g b) d hd)
    simpa only [← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp,
      ← Hom.fiberPullbackFstIso_hom_comp_fiberι] using h

/-- **The Leray–Hirsch theorem for fibre bundles**, over an arbitrary base. Let `p : E ⟶ B` be
locally trivial with fibre `F`: every point of `B` lies in the base set of a trivialization of `p`.
Let `e d i ∈ Hᵈ(E; k)` be global classes, finitely many in each degree `d ≤ n`, whose restrictions
to every fibre `p⁻¹(b)` form a basis of `Hᵈ(p⁻¹(b); k)` for all `d ≤ n`. Then the Leray–Hirsch map
is bijective in degree `n`. The trivializing cover of `B` may be infinite, without any assumption on
`B`. -/
theorem lerayHirsch_bijective_of_exists_trivialization {F : Type*} [TopologicalSpace F]
    (hp : ∀ b, ∃ t : Bundle.Trivialization F p, b ∈ t.baseSet) (n : ℕ)
    (hfin : ∀ d ≤ n, Finite (ι d))
    (hb : ∀ b, ∀ d ≤ n,
      LinearIndependent k (fun i ↦ TopCat.singularCohomologyMap (p.fiberι b) d (e d i)) ∧
        ⊤ ≤ Submodule.span k
          (Set.range fun i ↦ TopCat.singularCohomologyMap (p.fiberι b) d (e d i))) :
    Function.Bijective (lerayHirsch p n e) :=
  lerayHirsch_bijective_of_mem_serreFibrations
    (TauCeti.TopCat.mem_serreFibrations_of_exists_trivialization hp) n hfin hb

/-- **The Leray–Hirsch theorem for fibre bundles, with the classes read in the charts.** Let
`p : E ⟶ B` be a map and `e d i ∈ Hᵈ(E; k)` global classes, finitely many in each degree `d ≤ n`.
Suppose that every point `b` of `B` lies in the base set of a trivialization `t` of `p` with model
fibre `F` such that, for all `d ≤ n`, the classes `e d i` restrict along the fibre inclusion
`f ↦ t⁻¹(b, f)` to a basis of `Hᵈ(F; k)`. Then the Leray–Hirsch map is bijective in degree `n`. -/
theorem lerayHirsch_bijective_of_exists_fiberInclusion {F : TopCat.{w}} (n : ℕ)
    (hfin : ∀ d ≤ n, Finite (ι d))
    (h : ∀ b, ∃ (t : Bundle.Trivialization F p) (hb : b ∈ t.baseSet), ∀ d ≤ n,
      LinearIndependent k (fun i ↦ TopCat.singularCohomologyMap (t.fiberInclusion hb) d (e d i)) ∧
        ⊤ ≤ Submodule.span k (Set.range fun i ↦
          TopCat.singularCohomologyMap (t.fiberInclusion hb) d (e d i))) :
    Function.Bijective (lerayHirsch p n e) := by
  refine lerayHirsch_bijective_of_exists_trivialization
    (fun b ↦ let ⟨t, hb, _⟩ := h b; ⟨t, hb⟩) n hfin fun b d hd ↦ ?_
  obtain ⟨t, hb, ht⟩ := h b
  -- The fibre inclusion of `t` is the inclusion of `p⁻¹(b)` after a homeomorphism `F ≅ p⁻¹(b)`.
  refine (linearIndependent_and_top_le_span_singularCohomologyMap_iff (t.fiberIso hb).inv d _).1 ?_
  simpa only [Bundle.Trivialization.fiberInclusion_eq, TopCat.singularCohomologyMap_comp,
    ConcreteCategory.comp_apply] using ht d hd

/-- **A class spanning on the fibres spans along the fibre inclusions.** If the restriction of
`c ∈ Hᵈ(E; k)` to the fibre `p⁻¹(x)` spans `Hᵈ(p⁻¹(x); k)`, then its restriction along the fibre
inclusion `f ↦ t⁻¹(x, f)` of a trivialization `t` spans `Hᵈ(F; k)`: that inclusion is the inclusion
of `p⁻¹(x)` after a homeomorphism `F ≅ p⁻¹(x)`. -/
theorem span_singularCohomologyMap_fiberInclusion_eq_top {F : TopCat.{w}}
    (t : Bundle.Trivialization F p) {x : B} (hx : x ∈ t.baseSet) {d : ℕ}
    {c : E.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) d}
    (hc : Submodule.span k {TopCat.singularCohomologyMap (p.fiberι x) d c} = ⊤) :
    Submodule.span k {TopCat.singularCohomologyMap (t.fiberInclusion hx) d c} = ⊤ := by
  rw [Bundle.Trivialization.fiberInclusion_eq, TopCat.singularCohomologyMap_comp,
    ConcreteCategory.comp_apply, ← Set.image_singleton, Submodule.span_image, hc,
    Submodule.map_top, LinearMap.range_eq_top]
  exact (ConcreteCategory.bijective_of_isIso _).2

end TopCat
