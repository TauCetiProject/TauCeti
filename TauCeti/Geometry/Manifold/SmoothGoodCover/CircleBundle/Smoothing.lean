/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Continuous
public import TauCeti.Geometry.Manifold.SmoothGoodCover.CircleBundle
public import TauCeti.Topology.FiberBundle.Principal.Trivialization.Basic
import Mathlib.Topology.Homotopy.Lifting
import TauCeti.Geometry.Manifold.Instances.Sphere.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.Topology

/-!
# Topological and smooth principal circle bundles agree

Over a Hausdorff, second countable, finite-dimensional manifold without boundary, every topological
principal circle bundle is equivalent to a smooth one, and two smooth principal circle bundles which
are equivalent as topological principal bundles are smoothly isomorphic. So the transition class
`TauCeti.circleBundleTransitionClass`, defined through smooth transition functions, classifies
topological principal circle bundles by `H²(M; ℤ)` as well.

**The argument.** Let `C` be a smooth good cover, with members `U i`, and let `ρ` be a smooth
partition of unity subordinate to it. The members and their pairwise intersections are contractible,
so continuous circle-valued functions on them have continuous logarithms. A real function with
smooth exponential is smooth.

* Let `c` be a continuous circle-valued cocycle on `C`, and write `c i j = exp (f i j)`. The
  functions `f i j + f j l - f i l` have exponential `1`, so they are smooth, and so is
  `g i j = ∑ l, ρ l • (f i j + f j l - f i l)` on `U i ∩ U j`. As
  `g i j = f i j + ∑ l, ρ l • f j l - ∑ l, ρ l • f i l`, the smooth cocycle `exp (g i j)` is
  continuously cohomologous to `c`.
* Let `c' i j = (h j)⁻¹ * c i j * h i` for smooth cocycles `c`, `c'` and a continuous `0`-cochain
  `h i = exp (H i)`. The differences `H i - H j` are smooth, and so is
  `S i = ∑ l, ρ l • (H i - H l)` on `U i`. As `S i - S j = H i - H j`, the smooth cochain
  `exp (S i)` relates `c` and `c'` as well.

## Main results

* `TauCeti.SmoothGoodCover.exists_isContMDiffGroupCocycle_isContMDiffCohomologous_zero`: every
  continuous circle-valued cocycle on a smooth good cover is continuously cohomologous to a smooth
  one.
* `TauCeti.SmoothGoodCover.isContMDiffCohomologous_of_zero`: smooth circle-valued cocycles which are
  continuously cohomologous are smoothly cohomologous.
* `TauCeti.SmoothGoodCover.ofLe_circle_bijective`: the smooth and the continuous nonabelian Čech
  `H¹` of a smooth good cover with coefficients in `Circle` agree.
* `TauCeti.exists_contMDiffFiberBundle_equiv`: every topological principal circle bundle is
  equivalent to a smooth one.
* `TauCeti.exists_circleBundleTransitionClass_eq`: every class of `H²(M; ℤ)` is the transition class
  of a smooth principal circle bundle.
* `TauCeti.circleBundleTransitionClass_eq_iff_nonempty_equiv`: smooth principal circle bundles have
  the same transition class exactly when they are equivalent as topological principal bundles.
* `TauCeti.circleBundleTransitionClass_eq_zero_iff_nonempty_globalTrivialization`: a smooth
  principal circle bundle has transition class zero exactly when it is topologically trivial.
-/

public section

open Bundle Module Set TopologicalSpace
open TauCeti.ManifoldTotalSpace
open scoped ContDiff Manifold

namespace TauCeti

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*}
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}

section Logarithm

variable {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

/-- A continuous real function with `C^n` exponential is `C^n`. -/
private theorem contMDiffOn_of_circleExp {n : ℕ∞ω} {f : M → ℝ} {s : Set M} (hf : ContinuousOn f s)
    (h : ContMDiffOn IM (𝓡 1) n (fun x ↦ Circle.exp (f x)) s) : ContMDiffOn IM 𝓘(ℝ) n f s :=
  (IsLocalDiffeomorph.comp_contMDiffOn_iff (fun t ↦ isLocalDiffeomorphAt_circleExp t) hf).1 h

variable (IM) in
include IM in
/-- A continuous circle-valued function on an open set which is empty or simply connected has a
continuous logarithm. -/
private theorem exists_continuousOn_circleExp_eq {W : Opens M}
    (hW : (W : Set M).Nonempty → SimplyConnectedSpace W) {g : M → Circle} (hg : ContinuousOn g W) :
    ∃ f : M → ℝ, ContinuousOn f W ∧ ∀ x ∈ W, Circle.exp (f x) = g x := by
  obtain hW' | ⟨x₀, hx₀⟩ := (W : Set M).eq_empty_or_nonempty
  · exact ⟨0, continuousOn_const, fun x hx ↦ ((hW' ▸ hx : x ∈ (∅ : Set M))).elim⟩
  have := hW ⟨x₀, hx₀⟩
  have := IM.locallyPathConnectedSpace_of_chartedSpace W
  obtain ⟨t₀, ht₀⟩ := Circle.exp_surjective (g x₀)
  obtain ⟨F, ⟨-, hF⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    ⟨fun x : W ↦ g x, hg.comp_continuous continuous_subtypeVal fun x ↦ x.property⟩ ⟨x₀, hx₀⟩ t₀ ht₀
  have hext (x : W) : Function.extend Subtype.val F 0 (x : M) = F x :=
    Subtype.val_injective.extend_apply _ _ x
  refine ⟨Function.extend Subtype.val F 0, ?_, fun x hx ↦ ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact F.continuous.congr fun x ↦ (hext x).symm
  · rw [hext ⟨x, hx⟩]
    exact congrFun hF ⟨x, hx⟩

end Logarithm

section Averaging

variable {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {ι : Type*} {U : ι → Set M}

/-- For a partition of unity `ρ` subordinate to an open cover `U`, the average `∑ l, ρ l • F l` is
`C^n` on an open set `W` when each `F l` is `C^n` on `W ∩ U l`. -/
private theorem contMDiffOn_finsum_smul (ρ : SmoothPartitionOfUnity ι IM M univ)
    (hρ : ρ.IsSubordinate U) (hU : ∀ i, IsOpen (U i)) {W : Set M} (hW : IsOpen W) {n : ℕ∞}
    {F : ι → M → ℝ} (hF : ∀ l, ContMDiffOn IM 𝓘(ℝ) n (F l) (W ∩ U l)) :
    ContMDiffOn IM 𝓘(ℝ) n (fun x ↦ ∑ᶠ l, ρ l x • F l x) W := fun _ hx ↦
  (ρ.contMDiffAt_finsum fun l hl ↦ (hF l).contMDiffAt
    ((hW.inter (hU l)).mem_nhds ⟨hx, hρ l hl⟩)).contMDiffWithinAt

/-- A partition of unity averages `r - a l` to `r` minus the average of `a l`. -/
private theorem finsum_smul_sub (ρ : SmoothPartitionOfUnity ι IM M univ) (x : M) (r : ℝ)
    (a : ι → ℝ) : ∑ᶠ l, ρ l x • (r - a l) = r - ∑ᶠ l, ρ l x • a l := by
  have hfin (b : ι → ℝ) : (fun l ↦ ρ l x • b l).HasFiniteSupport :=
    (ρ.locallyFinite.point_finite x).subset fun _ h ↦ left_ne_zero_of_smul h
  simp_rw [smul_sub]
  rw [finsum_sub_distrib (hfin fun _ ↦ r) (hfin a), ← finsum_smul, ρ.sum_eq_one (mem_univ x),
    one_smul]

end Averaging

namespace SmoothGoodCover

variable {M : Type} [TopologicalSpace M] [ChartedSpace HM M] (C : SmoothGoodCover IM (M := M))

/-- A continuous circle-valued function on the intersection of two members of a smooth good cover
has a continuous logarithm. -/
private theorem exists_continuousOn_inter_circleExp_eq (i j : C.Index) {g : M → Circle}
    (hg : ContinuousOn g (C.openSet i ∩ C.openSet j : Set M)) :
    ∃ f : M → ℝ, ContinuousOn f (C.openSet i ∩ C.openSet j : Set M) ∧
      ∀ x ∈ (C.openSet i ∩ C.openSet j : Set M), Circle.exp (f x) = g x := by
  classical
  have h : ((({i, j} : Finset C.Index).inf C.openSet : Opens M) : Set M) =
      (C.openSet i ∩ C.openSet j : Set M) := by simp
  rw [← h] at hg ⊢
  refine exists_continuousOn_circleExp_eq IM (fun hne ↦ ?_) hg
  have := C.contractibleSpace_inf {i, j} (Finset.insert_nonempty i {j}) hne
  exact SimplyConnectedSpace.ofContractible _

variable [FiniteDimensional ℝ EM] [IsManifold IM ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- A smooth good cover has a subordinate smooth partition of unity. -/
private theorem exists_smoothPartitionOfUnity_isSubordinate :
    ∃ ρ : SmoothPartitionOfUnity C.Index IM M univ,
      ρ.IsSubordinate fun i ↦ (C.openSet i : Set M) :=
  SmoothPartitionOfUnity.exists_isSubordinate IM isClosed_univ _ (fun i ↦ (C.openSet i).isOpen)
    C.iUnion_openSet.ge

/-- **Continuous circle-valued cocycles can be smoothed.** Every continuous circle-valued cocycle on
a smooth good cover is cohomologous, through a continuous `0`-cochain, to a smooth one. -/
theorem exists_isContMDiffGroupCocycle_isContMDiffCohomologous_zero
    {c : C.Index → C.Index → M → Circle}
    (hc : IsContMDiffGroupCocycle IM (𝓡 1) 0 (fun i ↦ (C.openSet i : Set M)) c) :
    ∃ c', IsContMDiffGroupCocycle IM (𝓡 1) ∞ (fun i ↦ (C.openSet i : Set M)) c' ∧
      IsContMDiffCohomologous IM (𝓡 1) 0 (fun i ↦ (C.openSet i : Set M)) c c' := by
  obtain ⟨ρ, hρ⟩ := C.exists_smoothPartitionOfUnity_isSubordinate
  have hU (i : C.Index) : IsOpen (C.openSet i : Set M) := (C.openSet i).isOpen
  choose f hf hexp using
    fun i j ↦ C.exists_continuousOn_inter_circleExp_eq i j (hc.continuousOn i j)
  -- The defects of the logarithms are smooth, since their exponential is `1`.
  have hdefect (i j l : C.Index) : ContMDiffOn IM 𝓘(ℝ) ∞ (fun x ↦ f i j x - (f i l x - f j l x))
      (C.openSet i ∩ C.openSet j ∩ C.openSet l) := by
    refine contMDiffOn_of_circleExp (((hf i j).mono inter_subset_left).sub
      (((hf i l).mono (inter_subset_inter_left _ inter_subset_left)).sub
        ((hf j l).mono (inter_subset_inter_left _ inter_subset_right))))
      ((contMDiffOn_const (c := 1)).congr fun x hx ↦ ?_)
    rw [Circle.exp_sub, Circle.exp_sub, hexp i j x hx.1, hexp i l x ⟨hx.1.1, hx.2⟩,
      hexp j l x ⟨hx.1.2, hx.2⟩, ← hc.mul_eq i j l x hx]
    simp
  -- The average of the logarithms `f i l` over `l`.
  let H (i : C.Index) (x : M) : ℝ := ∑ᶠ l, ρ l x • f i l x
  have hH (i : C.Index) : ContinuousOn (H i) (C.openSet i) := by
    refine (contMDiffOn_finsum_smul (n := 0) ρ hρ hU (hU i) fun l ↦ ?_).continuousOn
    exact contMDiffOn_zero_iff.2 (hf i l)
  have hg (i j : C.Index) (x : M) :
      ∑ᶠ l, ρ l x • (f i j x - (f i l x - f j l x)) = f i j x - (H i x - H j x) := by
    have hfin (b : C.Index → ℝ) : (fun l ↦ ρ l x • b l).HasFiniteSupport :=
      (ρ.locallyFinite.point_finite x).subset fun _ h ↦ left_ne_zero_of_smul h
    rw [finsum_smul_sub ρ x (f i j x) fun l ↦ f i l x - f j l x]
    simp_rw [smul_sub]
    rw [finsum_sub_distrib (hfin fun l ↦ f i l x) (hfin fun l ↦ f j l x)]
  have hcoh (i j : C.Index) (x : M) (hx : x ∈ (C.openSet i ∩ C.openSet j : Set M)) :
      Circle.exp (f i j x - (H i x - H j x)) =
        (Circle.exp (-H j x))⁻¹ * c i j x * Circle.exp (-H i x) := by
    rw [← hexp i j x hx, ← Circle.exp_neg, ← Circle.exp_add, ← Circle.exp_add]
    congr 1
    ring
  refine ⟨fun i j x ↦ Circle.exp (f i j x - (H i x - H j x)), ⟨fun i j k x hx ↦ ?_, fun i j ↦ ?_⟩,
    isContMDiffCohomologous_iff.2 ⟨fun i x ↦ Circle.exp (-H i x), fun i ↦ ?_, hcoh⟩⟩
  · rw [hcoh i j x hx.1, hcoh j k x ⟨hx.1.2, hx.2⟩, hcoh i k x ⟨hx.1.1, hx.2⟩,
      ← hc.mul_eq i j k x hx]
    group
  · exact contMDiff_circleExp.comp_contMDiffOn (((contMDiffOn_finsum_smul (n := ⊤) ρ hρ hU
      ((hU i).inter (hU j)) (hdefect i j)).congr fun x _ ↦ (hg i j x).symm))
  · exact contMDiffOn_zero_iff.2 (Circle.exp.continuous.comp_continuousOn (hH i).neg)

/-- **Continuously cohomologous smooth circle-valued cocycles are smoothly cohomologous.** -/
theorem isContMDiffCohomologous_of_zero {c c' : C.Index → C.Index → M → Circle}
    (hc : IsContMDiffGroupCocycle IM (𝓡 1) ∞ (fun i ↦ (C.openSet i : Set M)) c)
    (hc' : IsContMDiffGroupCocycle IM (𝓡 1) ∞ (fun i ↦ (C.openSet i : Set M)) c')
    (h : IsContMDiffCohomologous IM (𝓡 1) 0 (fun i ↦ (C.openSet i : Set M)) c c') :
    IsContMDiffCohomologous IM (𝓡 1) ∞ (fun i ↦ (C.openSet i : Set M)) c c' := by
  obtain ⟨ρ, hρ⟩ := C.exists_smoothPartitionOfUnity_isSubordinate
  have hU (i : C.Index) : IsOpen (C.openSet i : Set M) := (C.openSet i).isOpen
  obtain ⟨h, hh, hcc'⟩ := isContMDiffCohomologous_iff.1 h
  choose H hH hexp using fun i ↦ C.exists_continuousOn_inter_circleExp_eq i i
    ((hh i).continuousOn.mono inter_subset_left)
  simp only [inter_self] at hH hexp
  have hquot (i l : C.Index) (x : M) (hx : x ∈ (C.openSet i ∩ C.openSet l : Set M)) :
      Circle.exp (H i x - H l x) = c' i l x * (c i l x)⁻¹ := by
    rw [Circle.exp_sub, hexp i x hx.1, hexp l x hx.2, hcc' i l x hx, div_eq_mul_inv,
      mul_right_comm, mul_inv_cancel_right, mul_comm]
  have hdiff (i l : C.Index) : ContMDiffOn IM 𝓘(ℝ) ∞ (fun x ↦ H i x - H l x)
      (C.openSet i ∩ C.openSet l) :=
    contMDiffOn_of_circleExp (((hH i).mono inter_subset_left).sub ((hH l).mono inter_subset_right))
      (((hc'.contMDiffOn i l).mul (hc.contMDiffOn i l).inv).congr (hquot i l))
  refine isContMDiffCohomologous_iff.2 ⟨fun i x ↦ Circle.exp (∑ᶠ l, ρ l x • (H i x - H l x)),
    fun i ↦ contMDiff_circleExp.comp_contMDiffOn
      (contMDiffOn_finsum_smul (n := ⊤) ρ hρ hU (hU i) (hdiff i)), fun i j x hx ↦ ?_⟩
  beta_reduce
  rw [finsum_smul_sub ρ x (H i x) fun l ↦ H l x, finsum_smul_sub ρ x (H j x) fun l ↦ H l x,
    Circle.exp_sub, Circle.exp_sub, hexp i x hx.1, hexp j x hx.2, hcc' i j x hx]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  rw [show (h j x)⁻¹ * Circle.exp (∑ᶠ l, ρ l x • H l x) * c i j x *
      (h i x * (Circle.exp (∑ᶠ l, ρ l x • H l x))⁻¹) = (h j x)⁻¹ * c i j x * h i x *
        (Circle.exp (∑ᶠ l, ρ l x • H l x) * (Circle.exp (∑ᶠ l, ρ l x • H l x))⁻¹) by ac_rfl,
    mul_inv_cancel, mul_one]

/-- **Smooth and continuous circle-valued cocycles have the same classes.** On a smooth good cover
of a Hausdorff, `σ`-compact, finite-dimensional manifold, the map from the nonabelian Čech `H¹` of
smooth circle-valued cocycles to that of continuous ones is a bijection. -/
theorem ofLe_circle_bijective :
    Function.Bijective (NonabelianCechH1.ofLe (IB := IM) (IG := 𝓡 1) (G := Circle)
      (U := fun i ↦ (C.openSet i : Set M)) (zero_le : 0 ≤ (∞ : ℕ∞ω))) := by
  refine ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩
  · induction x using NonabelianCechH1.ind with
    | mk c hc =>
      induction y using NonabelianCechH1.ind with
      | mk c' hc' =>
        rw [NonabelianCechH1.ofLe_mk, NonabelianCechH1.ofLe_mk,
          NonabelianCechH1.mk_eq_mk_iff] at hxy
        exact NonabelianCechH1.mk_eq_mk_iff.2 (C.isContMDiffCohomologous_of_zero hc hc' hxy)
  · induction y using NonabelianCechH1.ind with
    | mk c hc =>
      obtain ⟨c', hc', h⟩ := C.exists_isContMDiffGroupCocycle_isContMDiffCohomologous_zero hc
      refine ⟨NonabelianCechH1.mk c' hc', ?_⟩
      rw [NonabelianCechH1.ofLe_mk]
      exact (NonabelianCechH1.mk_eq_mk_iff.2 h).symm

end SmoothGoodCover

/-! ### Principal circle bundles -/

section CircleBundle

variable {M : Type} [TopologicalSpace M] [ChartedSpace HM M]
  (IM) [FiniteDimensional ℝ EM] [IsManifold IM ∞ M] [T2Space M] [SecondCountableTopology M]
  [IM.Boundaryless]
  (P : M → Type*) [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P]

/-- **Every topological principal circle bundle is equivalent to a smooth one.** Over a Hausdorff,
second countable, finite-dimensional manifold without boundary, a topological principal circle
bundle is equivalent to a principal circle bundle with smooth transition functions. -/
theorem exists_contMDiffFiberBundle_equiv :
    ∃ (Q : M → Type) (_ : TopologicalSpace (TotalSpace Circle Q)) (_ : ∀ x, TopologicalSpace (Q x))
      (_ : FiberBundle Circle Q) (_ : ∀ x, MulAction Circleᵐᵒᵖ (Q x)) (_ : PrincipalBundle Circle Q)
      (_ : ContMDiffFiberBundle ∞ Circle Q IM (𝓡 1)),
      Nonempty (PrincipalBundle.Equiv Circle P Q) := by
  have := Manifold.locallyCompact_of_finiteDimensional IM (M := M)
  have := contMDiffFiberBundle_zero IM (𝓡 1) Circle P
  obtain ⟨C, hC⟩ := exists_smoothGoodCover_refining (I := IM)
    (fun x : M ↦ (⟨(trivializationAt Circle P x).baseSet,
      (trivializationAt Circle P x).open_baseSet⟩ : Opens M))
    fun x ↦ ⟨x, mem_baseSet_trivializationAt Circle P x⟩
  choose u hu using hC
  choose indexAt hindex using C.covers
  have hU (i : C.Index) : IsOpen (C.openSet i : Set M) := (C.openSet i).isOpen
  have hc := isContMDiffGroupCocycle_coordChange IM (𝓡 1) 0
    (fun i ↦ trivializationAt Circle P (u i)) (U := fun i ↦ (C.openSet i : Set M)) hu
  obtain ⟨c', hc', h⟩ := C.exists_isContMDiffGroupCocycle_isContMDiffCohomologous_zero hc
  have hc₀ := hc'.of_le (zero_le : 0 ≤ (∞ : ℕ∞ω))
  -- `P` is glued from its transition cocycle, which is continuously cohomologous to `c'`.
  obtain ⟨ψ, hψ, hψc⟩ := exists_equivariant_fiberBundleCoreOfGroupCocycle_coordChange
    (IB := IM) (IG := 𝓡 1) (n := 0) (fun i ↦ trivializationAt Circle P (u i)) hu hU indexAt hindex
  obtain ⟨e, he, hec⟩ := h.exists_equivariant hU indexAt hindex hc hc₀
  refine ⟨(fiberBundleCoreOfGroupCocycle _ c' hc'.mul_eq Circle hU indexAt hindex
    hc'.continuousOn).Fiber, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, contMDiffFiberBundle_fiberBundleCoreOfGroupCocycle ∞ IM (𝓡 1) Circle _ c'
      hc'.mul_eq hU indexAt hindex hc'.continuousOn hc'.contMDiffOn, ?_⟩
  have h₁ := (PrincipalBundle.nonempty_equiv_iff_exists_contMDiff_zero IM (𝓡 1)
    (P := (fiberBundleCoreOfGroupCocycle _ _ hc.mul_eq Circle hU indexAt hindex
      hc.continuousOn).Fiber) (Q := P)).2 ⟨ψ, fun b g v ↦ hψ b v g, hψc⟩
  have h₂ := (PrincipalBundle.nonempty_equiv_iff_exists_contMDiff_zero IM (𝓡 1)
    (P := (fiberBundleCoreOfGroupCocycle _ _ hc.mul_eq Circle hU indexAt hindex
      hc.continuousOn).Fiber) (Q := (fiberBundleCoreOfGroupCocycle _ c' hc'.mul_eq Circle hU indexAt
        hindex hc'.continuousOn).Fiber)).2 ⟨e, fun b g v ↦ he b v g, hec⟩
  exact ⟨h₁.some.symm.trans h₂.some⟩

omit [∀ x, TopologicalSpace (P x)] [TopologicalSpace (TotalSpace Circle P)] [FiberBundle Circle P]
  [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P] in
/-- Every class of `H²(M; ℤ)` is the transition class of a smooth principal circle bundle. -/
theorem exists_circleBundleTransitionClass_eq
    (a : (CategoryTheory.forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).obj
      (TopCat.singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) (TopCat.of M) 2)) :
    ∃ (Q : M → Type) (_ : TopologicalSpace (TotalSpace Circle Q)) (_ : ∀ x, TopologicalSpace (Q x))
      (_ : FiberBundle Circle Q) (_ : ∀ x, MulAction Circleᵐᵒᵖ (Q x)) (_ : PrincipalBundle Circle Q)
      (_ : ContMDiffFiberBundle ∞ Circle Q IM (𝓡 1)), circleBundleTransitionClass Q IM = a := by
  obtain ⟨C, -⟩ := exists_smoothGoodCover_refining (I := IM) (fun _ : Unit ↦ (⊤ : Opens M))
    fun _ ↦ ⟨(), trivial⟩
  choose indexAt hindex using C.covers
  obtain ⟨c, hc, h⟩ :=
    exists_circleBundleTransitionClass_fiberBundleCoreOfGroupCocycle_eq C indexAt hindex a
  exact ⟨_, _, _, _, _, _, contMDiffFiberBundle_fiberBundleCoreOfGroupCocycle ∞ IM (𝓡 1) Circle _ c
    hc.mul_eq (fun i ↦ (C.openSet i).isOpen) indexAt hindex hc.continuousOn hc.contMDiffOn, h⟩

variable [ContMDiffFiberBundle ∞ Circle P IM (𝓡 1)]
  (Q : M → Type*) [TopologicalSpace (TotalSpace Circle Q)] [∀ x, TopologicalSpace (Q x)]
  [FiberBundle Circle Q] [∀ x, MulAction Circleᵐᵒᵖ (Q x)] [PrincipalBundle Circle Q]
  [ContMDiffFiberBundle ∞ Circle Q IM (𝓡 1)]

/-- **The transition class classifies topological principal circle bundles.** Two smooth principal
circle bundles over a Hausdorff, second countable, finite-dimensional manifold without boundary have
the same transition class in `H²(M; ℤ)` exactly when they are equivalent as topological principal
bundles. -/
theorem circleBundleTransitionClass_eq_iff_nonempty_equiv :
    circleBundleTransitionClass P IM = circleBundleTransitionClass Q IM ↔
      Nonempty (PrincipalBundle.Equiv Circle P Q) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨φ, hφ, hφc⟩ := (circleBundleTransitionClass_eq_iff_exists_equivariant P IM Q).1 h
    exact ⟨.ofContMDiff φ hφ hφc⟩
  have := Manifold.locallyCompact_of_finiteDimensional IM (M := M)
  have := ContMDiffFiberBundle.of_le (F := Circle) (E := P) (IB := IM) (IF := 𝓡 1)
    (zero_le : 0 ≤ (∞ : ℕ∞ω))
  have := ContMDiffFiberBundle.of_le (F := Circle) (E := Q) (IB := IM) (IF := 𝓡 1)
    (zero_le : 0 ≤ (∞ : ℕ∞ω))
  obtain ⟨C, u, hP, hQ, _⟩ :=
    SmoothGoodCover.exists_transitionClass_mk_coordChange_eq_iff_exists_equivariant (IM := IM) P Q
  rw [circleBundleTransitionClass_eq C _ hP, circleBundleTransitionClass_eq C _ hQ]
  refine congrArg (fun x ↦ (C.cechHomologyLocallyConstantIsoSingularCohomology ℤ 2).hom
    (C.transitionClass x)) (C.ofLe_circle_bijective.injective ?_)
  rw [NonabelianCechH1.ofLe_mk, NonabelianCechH1.ofLe_mk]
  exact (NonabelianCechH1.mk_coordChange_eq_mk_coordChange_iff_exists_equivariant _ hP
    (fun i ↦ (C.openSet i).isOpen) _ hQ C.covers).2
      ((PrincipalBundle.nonempty_equiv_iff_exists_contMDiff_zero IM (𝓡 1)).1 h)

/-- **The transition class detects topological triviality.** A smooth principal circle bundle has
transition class zero exactly when it has a global trivialization as a topological principal
bundle. -/
theorem circleBundleTransitionClass_eq_zero_iff_nonempty_globalTrivialization :
    circleBundleTransitionClass P IM = 0 ↔
      Nonempty (PrincipalBundle.GlobalTrivialization Circle P) := by
  refine ⟨fun h ↦ ?_, fun ⟨τ⟩ ↦ ?_⟩
  · obtain ⟨s, hs⟩ := (circleBundleTransitionClass_eq_zero_iff_exists_section P IM).1 h
    refine ⟨.ofSection s (((homeomorph Circle P).symm.continuous.comp hs.continuous).congr
      fun x ↦ (homeomorph Circle P).symm_apply_apply _)⟩
  have := Manifold.locallyCompact_of_finiteDimensional IM (M := M)
  have := ContMDiffFiberBundle.of_le (F := Circle) (E := P) (IB := IM) (IF := 𝓡 1)
    (zero_le : 0 ≤ (∞ : ℕ∞ω))
  obtain ⟨C, u, hP, -, -⟩ :=
    SmoothGoodCover.exists_transitionClass_mk_coordChange_eq_iff_exists_equivariant (IM := IM) P P
  rw [circleBundleTransitionClass_eq C _ hP]
  refine (congrArg (fun x ↦ (C.cechHomologyLocallyConstantIsoSingularCohomology ℤ 2).hom
    (C.transitionClass x)) (C.ofLe_circle_bijective.injective (a₂ := 1) ?_)).trans (by simp)
  rw [NonabelianCechH1.ofLe_mk, NonabelianCechH1.ofLe_one]
  exact (NonabelianCechH1.mk_coordChange_eq_one_iff_exists_section _ hP
    (fun i ↦ (C.openSet i).isOpen) C.covers).2 ⟨τ.sectionValue, contMDiff_zero_iff.2
      ((homeomorph Circle P).continuous.comp τ.continuous_sectionValue)⟩

end CircleBundle

end TauCeti
