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
import TauCeti.Topology.CWComplex.Classical.OpenCells.Basic
import TauCeti.Topology.CWComplex.Classical.Skeleton.Neighborhood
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

## Main results

* `TopCat.lerayHirsch_bijective_of_mem_serreFibrations`: **the Leray–Hirsch theorem** for a Serre
  fibration over an arbitrary base.
* `TopCat.lerayHirsch_bijective_of_exists_trivialization`: the case of a locally trivial map.
* `TopCat.lerayHirsch_bijective_of_exists_fiberInclusion`: the same, with the classes restricting
  to a basis of the cohomology of the model fibre along the fibre inclusions of trivializations.
* `TopCat.lerayHirschRestrict_bijective_of_contractibleSpace`: the case of a contractible
  subset of the base of a Serre fibration.
* `TopCat.lerayHirschRestrict_bijective_iff_of_isWeakHomotopyEquivalence`: invariance under a
  weakly equivalent enlargement of a subset of the base.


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

namespace TopCat

variable {k : Type w} [CommRing k] {E B : TopCat.{w}} {p : E ⟶ B} {ι : ℕ → Type u}
  [∀ d, DecidableEq (ι d)]
  {e : ∀ d, ι d → E.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) d}

private lemma basis_comp_iff {X Y Z : TopCat.{w}} {I : Type u} (f : X ⟶ Y) (g : Y ⟶ Z)
    (d : ℕ) (c : I → Z.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) d)
    [IsIso (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{w} k)) (k := k)
      (M := 𝟙_ (ModuleCat.{w} k)) f d)] :
    (LinearIndependent k (fun i ↦ TopCat.singularCohomologyMap (f ≫ g) d (c i)) ∧
      ⊤ ≤ Submodule.span k (Set.range fun i ↦ TopCat.singularCohomologyMap (f ≫ g) d (c i))) ↔
    (LinearIndependent k (fun i ↦ TopCat.singularCohomologyMap g d (c i)) ∧
      ⊤ ≤ Submodule.span k (Set.range fun i ↦ TopCat.singularCohomologyMap g d (c i))) := by
  simpa only [Function.comp_def, Iso.toLinearEquiv_apply, asIso_hom,
    TopCat.singularCohomologyMap_comp, ConcreteCategory.comp_apply] using
    (asIso (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{w} k)) (k := k)
      (M := 𝟙_ (ModuleCat.{w} k)) f d)).toLinearEquiv
      |>.linearIndependent_and_top_le_span_range_comp_iff
        (fun i ↦ TopCat.singularCohomologyMap g d (c i))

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
  obtain ⟨h₁, h₂⟩ := (basis_comp_iff f (ofHom (ContinuousMap.subtypeVal (p ⁻¹' S))) n
    (e n)).1 (by rw [hf]; exact ⟨hli, hspan⟩)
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
    by simpa only [Nat.cast_succ] using openCell_subset_skeletonLT (C := C) n i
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
  let S : Set B := skeletonLT (Set.univ : Set B) ((N + 1 + 1 : ℕ) : ℕ∞)
  have hS : (ContinuousMap.inclusion (Set.subset_univ S)).IsNConnected (N + 1) :=
    isNConnected_inclusion_skeletonLT (by unfold S; rw [Nat.cast_succ (N + 1)]) _
  have hE := TauCeti.TopCat.isNConnected_inclusion_preimage hp (Set.subset_univ S) hS
  refine (lerayHirschRestrict_univ_bijective_iff p e N).1 <|
    (lerayHirschRestrict_bijective_iff_of_bijective p e (Set.subset_univ S) N ?_ fun q hq ↦ ?_).1
      (hskel (N + 1 + 1) N le_rfl)
  · -- The tensor unit of ModuleCat is ModuleCat.of k k by definition.
    have : IsIso (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{w} k)) (k := k)
        (M := 𝟙_ (ModuleCat.{w} k))
        (TopCat.ofHom (ContinuousMap.inclusion
          (Set.preimage_mono (f := p) (Set.subset_univ S)))) N) :=
      hE.isIso_singularCohomologyMap k k (𝟙_ (ModuleCat.{w} k)) (Nat.lt_succ_self N)
    exact ConcreteCategory.bijective_of_isIso _
  · -- The tensor unit of ModuleCat is ModuleCat.of k k by definition.
    have : IsIso (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{w} k)) (k := k)
        (M := 𝟙_ (ModuleCat.{w} k))
        (TopCat.ofHom (ContinuousMap.inclusion (Set.subset_univ S))) q) :=
      hS.isIso_singularCohomologyMap k k (𝟙_ (ModuleCat.{w} k)) (Nat.lt_succ_of_le hq)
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
    have h := (basis_comp_iff (p.fiberPullbackFstIso g b).hom (p.fiberι (g b)) d (e d)).2
      (hb (g b) d hd)
    simpa only [Hom.fiberPullbackFstIso_hom_comp_fiberι, TopCat.singularCohomologyMap_comp,
      ConcreteCategory.comp_apply] using h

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
  apply (basis_comp_iff (t.fiberIso hb).inv (p.fiberι b) d (e d)).1
  rw [← Bundle.Trivialization.fiberInclusion_eq]
  exact ht d hd

end TopCat
