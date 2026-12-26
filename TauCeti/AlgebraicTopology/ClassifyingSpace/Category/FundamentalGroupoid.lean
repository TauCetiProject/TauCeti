/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Homotopy.Lifting
public import TauCeti.AlgebraicTopology.ClassifyingSpace.Category.HomotopyGroup
public import TauCeti.AlgebraicTopology.FundamentalGroup.BasepointChange
public import TauCeti.AlgebraicTopology.SimplicialSet.Realization.Edge.Loop
public import TauCeti.Geometry.Convex.ConvexSpace.PrefixSum
public import TauCeti.Order.Fin.Basic
import TauCeti.CategoryTheory.Groupoid.ConnectedComponents

/-!
# The fundamental groupoid of the classifying space of a category

Let `C` be a category with classifying space `BC`, and let `T : C ⥤ Π₁(BC)` be the functor sending
an object to its vertex and an arrow to the class of its edge
(`TauCeti.CategoryTheory.classifyingSpace.toFundamentalGroupoid`). This file proves two facts with
which `π₁(BC)` can be computed.

* Every functor `F` from `C` to a group `G`, viewed as a category with one object, factors as `T`
  followed by a functor `Π₁(BC) ⥤ SingleObj G`
  (`TauCeti.CategoryTheory.classifyingSpace.groupoidLift`). So `F` induces a homomorphism from the
  fundamental group of `BC` at the vertex of any object to `G`
  (`TauCeti.CategoryTheory.classifyingSpace.fundamentalGroupLift`).
* The arrows of `C` generate `π₁(BC)`
  (`TauCeti.CategoryTheory.classifyingSpace.subgroup_eq_top_of_map_mem`). If `C` is a connected
  groupoid, then `T` is full: every path between vertices is homotopic to the edge path of an arrow
  (`TauCeti.CategoryTheory.classifyingSpace.full_toFundamentalGroupoid`).

The file also computes the effect of the map `BF` of a functor, and of a change of base point along
an edge, on the loop which runs along the edge of an arrow `a : X ⟶ Y` and back along the edge of a
parallel arrow `b`. Together these compute the homomorphism of first homotopy groups induced by a
functor on such loops (`pi1MulEquivFundamentalGroup_classifyingSpaceHomotopyGroupHom`).

## The covering space behind the lift

The functor `F` is the monodromy of a covering space with group `G`. Its total space is the space of
functions `(0, 1] → G`, with the distance of two functions given by the Lebesgue measure of the set
on which they differ. This is the construction with which Hartman and Mycielski embed a topological
group in a connected one, for a discrete group `G`. Left multiplication by `g ≠ 1` moves every
function by distance `1`, so the quotient map to the space of orbits is a covering map. A point of
the `n`-simplex with weights `w₀, …, wₙ` cuts `(0, 1]` into consecutive intervals of lengths
`w₀, …, wₙ`, and so sends a sequence `a₀, …, aₙ` in `G` to a step function. For a string of arrows
`c₀ ⟶ ⋯ ⟶ cₙ` take for `aᵢ` the inverse of the value of `F` on `c₀ ⟶ cᵢ`. Passing to a face or a
degeneracy multiplies the sequence on the left by an element of `G`, so these maps glue to a map
from `BC` to the space of orbits.

## References

* D. Quillen, *Higher algebraic K-theory: I*, Lecture Notes in Math. 341 (1973), §1,
  Proposition 1.
* C. A. Weibel, *The K-book*, Grad. Stud. Math. 145 (2013), Chapter IV, Section 3.
* S. Hartman and J. Mycielski, *On the imbedding of topological groups into connected topological
  groups*, Colloq. Math. 5 (1958), 167--169, for the space of step functions.
-/

public section

open CategoryTheory Convexity MeasureTheory Set Simplicial Opposite
open scoped ENNReal Topology

universe w v u

namespace TauCeti

/-! ### Cutting the interval by a point of a simplex -/

/-- For a point `w` of the `n`-simplex and `x ∈ (0, 1]`, there is an index `j` such that `j < k`
exactly when `x` is at most the sum of the first `k` weights of `w`. -/
private theorem exists_stepIndex {n : ℕ} (w : StdSimplex ℝ (Fin (n + 1))) (x : Ioc (0 : ℝ) 1) :
    ∃ j : Fin (n + 1), ∀ k : Fin (n + 2), j.castSucc < k ↔ (x : ℝ) ≤ w.prefixSum k := by
  obtain ⟨k, hk⟩ := Fin.exists_forall_iff_val_lt (Q := fun j : Fin (n + 2) ↦
    ¬ (x : ℝ) ≤ w.prefixSum j)
    fun i j hij h h' ↦ h (h'.trans (w.monotone_prefixSum hij))
  have h0 : 0 < k.val := (hk 0).1 (by simpa using x.property.1)
  have h1 : k.val ≤ n + 1 := by
    by_contra hlt
    exact (hk (Fin.last _)).2 (by simp; omega) (by simpa using x.property.2)
  refine ⟨⟨k.val - 1, by omega⟩, fun j ↦ ?_⟩
  have := hk j
  simp only [Fin.lt_def, Fin.val_castSucc]
  by_cases hx : (x : ℝ) ≤ w.prefixSum j
  · have : ¬ j.val < k.val := fun h ↦ this.2 h hx
    exact ⟨fun _ ↦ hx, fun _ ↦ by omega⟩
  · have := this.1 hx
    exact ⟨fun h ↦ by omega, fun h ↦ (hx h).elim⟩

/-- The index of the interval containing `x` when `(0, 1]` is cut into consecutive intervals whose
lengths are the weights of `w`. -/
private noncomputable def stepIndex {n : ℕ} (w : StdSimplex ℝ (Fin (n + 1)))
    (x : Ioc (0 : ℝ) 1) : Fin (n + 1) :=
  (exists_stepIndex w x).choose

private theorem stepIndex_lt_iff {n : ℕ} (w : StdSimplex ℝ (Fin (n + 1)))
    (x : Ioc (0 : ℝ) 1) (k : Fin (n + 2)) :
    (stepIndex w x).castSucc < k ↔ (x : ℝ) ≤ w.prefixSum k :=
  (exists_stepIndex w x).choose_spec k

/-- A monotone map of vertices relabels the intervals. -/
private theorem stepIndex_map {m n : ℕ} {g : Fin (m + 1) → Fin (n + 1)} (hg : Monotone g)
    (w : StdSimplex ℝ (Fin (m + 1))) (x : Ioc (0 : ℝ) 1) :
    stepIndex (w.map g) x = g (stepIndex w x) := by
  refine Fin.castSucc_injective _ (eq_of_forall_gt_iff fun k ↦ ?_)
  obtain ⟨k', hk'⟩ := Fin.exists_forall_iff_val_lt (Q := fun j ↦ (g j).val < k.val)
    fun i j hij h ↦ lt_of_le_of_lt (hg hij) h
  rw [stepIndex_lt_iff, StdSimplex.prefixSum_map_of_lt_iff w k k' hk', ← stepIndex_lt_iff,
    Fin.lt_def, Fin.lt_def, Fin.val_castSucc, Fin.val_castSucc, hk']

private theorem stepIndex_single {n : ℕ} (i : Fin (n + 1)) (x : Ioc (0 : ℝ) 1) :
    stepIndex (StdSimplex.single i) x = i := by
  refine Fin.castSucc_injective _ (eq_of_forall_gt_iff fun k ↦ ?_)
  rw [stepIndex_lt_iff, StdSimplex.prefixSum_single]
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ x.property.2⟩
  · exact ⟨fun h' ↦ absurd h' x.property.1.not_ge, fun h' ↦ (h h').elim⟩

/-- The functions `(0, 1] → G`, as a type to carry the distance measuring where two functions
differ. -/
private def StepFunction (G : Type*) : Type _ := Ioc (0 : ℝ) 1 → G

namespace StepFunction

variable {G : Type*}

private theorem ne_subset (f g h : StepFunction G) :
    {x | f x ≠ h x} ⊆ {x | f x ≠ g x} ∪ {x | g x ≠ h x} := fun x hx ↦ by
  by_contra hn
  simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hn
  exact hx (hn.1.trans hn.2)

/-- The distance of two functions is the measure of the set on which they differ. This is an outer
measure, and no measurability is needed. -/
private noncomputable instance : PseudoEMetricSpace (StepFunction G) where
  edist f g := volume (Subtype.val '' {x | f x ≠ g x} : Set ℝ)
  edist_self f := by simp
  edist_comm f g := by simp only [ne_comm]
  edist_triangle f g h := by
    refine (measure_mono (image_mono (ne_subset f g h))).trans ?_
    rw [image_union]
    exact measure_union_le _ _

private theorem edist_def (f g : StepFunction G) :
    edist f g = volume (Subtype.val '' {x | f x ≠ g x} : Set ℝ) := rfl

private theorem edist_eq_one {f g : StepFunction G} (h : ∀ x, f x ≠ g x) : edist f g = 1 := by
  have : {x | f x ≠ g x} = univ := eq_univ_of_forall h
  rw [edist_def, this, image_univ, Subtype.range_coe, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one]

/-- The step function with value `a i` on the `i`-th interval cut out by the point `w`. -/
private noncomputable def ofSimplex {n : ℕ} (a : Fin (n + 1) → G)
    (w : StdSimplex ℝ (Fin (n + 1))) : StepFunction G := fun x ↦ a (stepIndex w x)

/-- Step functions with the same values and different cuts differ at most between corresponding
cuts. -/
private theorem edist_ofSimplex_le {n : ℕ} (a : Fin (n + 1) → G)
    (w w' : StdSimplex ℝ (Fin (n + 1))) :
    edist (ofSimplex a w) (ofSimplex a w') ≤
      ∑ k : Fin (n + 2), ENNReal.ofReal |w'.prefixSum k - w.prefixSum k| := by
  have hsub : (Subtype.val '' {x | ofSimplex a w x ≠ ofSimplex a w' x} : Set ℝ) ⊆
      ⋃ k ∈ (Finset.univ : Finset (Fin (n + 2))), uIoc (w.prefixSum k) (w'.prefixSum k) := by
    rintro _ ⟨x, hx, rfl⟩
    have hne : stepIndex w x ≠ stepIndex w' x := fun h ↦ hx (congrArg a h)
    obtain ⟨k, hk⟩ : ∃ k : Fin (n + 2),
        ¬ ((stepIndex w x).castSucc < k ↔ (stepIndex w' x).castSucc < k) := by
      by_contra hall
      exact hne (Fin.castSucc_injective _ (eq_of_forall_gt_iff (by simpa using hall)))
    rw [stepIndex_lt_iff, stepIndex_lt_iff] at hk
    simp only [Finset.mem_univ, iUnion_true, mem_iUnion]
    refine ⟨k, mem_uIoc.2 ?_⟩
    by_cases h : (x : ℝ) ≤ w.prefixSum k
    · exact .inr ⟨not_le.1 fun h' ↦ hk ⟨fun _ ↦ h', fun _ ↦ h⟩, h⟩
    · exact .inl ⟨not_le.1 h, by_contra fun h' ↦
        hk ⟨fun h'' ↦ (h h'').elim, fun h'' ↦ (h' h'').elim⟩⟩
  rw [edist_def]
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  simp only [Real.volume_uIoc, le_refl]

private theorem continuous_ofSimplex {n : ℕ} (a : Fin (n + 1) → G) :
    Continuous (ofSimplex a) := by
  refine continuous_iff_continuousAt.2 fun w ↦ ?_
  rw [ContinuousAt, tendsto_iff_edist_tendsto_0]
  have hc (k : Fin (n + 2)) : Continuous fun w : StdSimplex ℝ (Fin (n + 1)) ↦ w.prefixSum k := by
    simp only [StdSimplex.prefixSum_def, TauCeti.prefixSum_def]
    exact continuous_finsetSum _ fun i _ ↦ StdSimplex.continuous_weights_apply ℝ i
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h := fun w' ↦
    ∑ k : Fin (n + 2), ENNReal.ofReal |w.prefixSum k - w'.prefixSum k|) ?_ (fun _ ↦ zero_le)
    fun w' ↦ edist_ofSimplex_le a w' w
  have : Continuous fun w' : StdSimplex ℝ (Fin (n + 1)) ↦ ∑ k : Fin (n + 2),
      ENNReal.ofReal |w.prefixSum k - w'.prefixSum k| :=
    continuous_finsetSum _ fun k _ ↦
      ENNReal.continuous_ofReal.comp (continuous_const.sub (hc k)).abs
  simpa using this.tendsto w

variable [Group G]

/-- `G` acts on functions by left multiplication of the values. -/
private instance : MulAction G (StepFunction G) := inferInstanceAs (MulAction G (_ → G))

private theorem smul_apply (g : G) (f : StepFunction G) (x) : (g • f) x = g * f x := rfl

/-- The quotient map to the space of orbits. -/
private def proj : StepFunction G → MulAction.orbitRel.Quotient G (StepFunction G) := Quotient.mk _

/-- An element `g ≠ 1` moves every function by distance `1`, so the ball of radius `1 / 2` about a
function is disjoint from its translates. -/
private theorem isQuotientCoveringMap_proj : IsQuotientCoveringMap (proj (G := G)) G where
  toIsQuotientMap := isQuotientMap_quotient_mk'
  continuous_const_smul g := by
    have : Isometry (g • · : StepFunction G → StepFunction G) := fun f h ↦ by
      simp only [edist_def, smul_apply, ne_eq, mul_right_inj]
    exact this.continuous
  apply_eq_iff_mem_orbit := Quotient.eq''
  disjoint f := by
    refine ⟨Metric.eball f (1 / 2), Metric.eball_mem_nhds _ (by simp),
      fun g ⟨_, ⟨h, hh, rfl⟩, hg⟩ ↦ ?_⟩
    by_contra hne
    have h1 : edist (g • h) h = 1 := edist_eq_one fun x ↦ by
      rw [smul_apply]; simpa using hne
    have h2 := (edist_triangle_right (g • h) h f).trans_lt (ENNReal.add_lt_add hg hh)
    rw [h1, ENNReal.add_halves] at h2
    exact lt_irrefl _ h2

private theorem smul_ofSimplex {n : ℕ} (g : G) (a : Fin (n + 1) → G)
    (w : StdSimplex ℝ (Fin (n + 1))) : g • ofSimplex a w = ofSimplex (fun i ↦ g * a i) w := rfl

omit [Group G] in
private theorem ofSimplex_map {m n : ℕ} {θ : Fin (m + 1) → Fin (n + 1)} (hθ : Monotone θ)
    (a : Fin (n + 1) → G) (w : StdSimplex ℝ (Fin (m + 1))) :
    ofSimplex a (w.map θ) = ofSimplex (a ∘ θ) w :=
  funext fun x ↦ congrArg a (stepIndex_map hθ w x)

/-- The constant step function `1`. -/
private def one : StepFunction G := fun _ ↦ 1

private theorem ofSimplex_single {n : ℕ} (a : Fin (n + 1) → G) (i : Fin (n + 1)) :
    ofSimplex a (.single i) = a i • one :=
  funext fun x ↦ (congrArg a (stepIndex_single i x)).trans (mul_one _).symm

end StepFunction

namespace CategoryTheory.classifyingSpace

variable {C : Type u} [Category.{v} C] {G : Type w} [Group G] (F : C ⥤ SingleObj G)

/-! ### The covering of a functor to a group -/

/-- The label of the `i`-th object of a string of arrows `c₀ ⟶ ⋯ ⟶ cₙ`: the inverse of the value of
`F` on the composite `c₀ ⟶ cᵢ`. -/
private def label {n : ℕ} (σ : (nerve C) _⦋n⦌) (i : Fin (n + 1)) : G :=
  (show G from F.map ((nerve.objEquiv σ).map (homOfLE (Fin.zero_le i))))⁻¹

/-- A simplicial operator changes the labels by left multiplication by an element of `G`. -/
private theorem label_map {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (σ : (nerve C) _⦋n⦌) (i : Fin (m + 1)) :
    label F ((nerve C).map θ.op σ) i = (label F σ (θ 0))⁻¹ * label F σ (θ i) := by
  have h : (nerve.objEquiv σ).map (homOfLE (Fin.zero_le (θ i))) =
      (nerve.objEquiv σ).map (homOfLE (Fin.zero_le (θ 0))) ≫
      (nerve.objEquiv σ).map (homOfLE (θ.toOrderHom.monotone (Fin.zero_le i))) := by
    rw [← Functor.map_comp, homOfLE_comp]
  have h' := (congrArg F.map h).trans (F.map_comp _ _)
  rw [SingleObj.comp_as_mul] at h'
  have hθ : label F ((nerve C).map θ.op σ) i = (show G from F.map ((nerve.objEquiv σ).map
      (homOfLE (θ.toOrderHom.monotone (Fin.zero_le i)))))⁻¹ := by
    rw [label, nerve.objEquiv_map]
    -- An arrow of a string restricted along `θ` is by definition the arrow between the images.
    rfl
  rw [hθ, label, label, inv_inv, h', mul_inv_rev, mul_inv_cancel_left]

/-- The map from `BC` to the space of orbits of step functions which sends a point of the simplex
of a string of arrows to the orbit of the step function of its labels. -/
private noncomputable def toOrbits :
    C(classifyingSpace C, MulAction.orbitRel.Quotient G (StepFunction G)) :=
  SSet.toTopDesc
    (fun _ σ ↦ ⟨fun w ↦ StepFunction.proj (StepFunction.ofSimplex (label F σ) w),
      StepFunction.isQuotientCoveringMap_proj.continuous.comp
        (StepFunction.continuous_ofSimplex _)⟩)
    fun m n θ σ w ↦ by
      refine (StepFunction.isQuotientCoveringMap_proj.apply_eq_iff_mem_orbit).2
        ⟨(label F σ (θ 0))⁻¹, ?_⟩
      -- Membership in the orbit is an equation `g • f = f'`; evaluate the two continuous maps.
      change (label F σ (θ 0))⁻¹ • StepFunction.ofSimplex (label F σ) (w.map θ) = _
      refine (congrArg _ (StepFunction.ofSimplex_map θ.toOrderHom.monotone _ w)).trans ?_
      rw [StepFunction.smul_ofSimplex]
      exact congrArg (StepFunction.ofSimplex · w) (funext fun i ↦ (label_map F θ σ i).symm)

private theorem toOrbits_toTopObjMk {n : ℕ} (σ : (nerve C) _⦋n⦌)
    (w : StdSimplex ℝ (Fin (n + 1))) : toOrbits F (SSet.toTopObjMk σ w) =
      StepFunction.proj (StepFunction.ofSimplex (label F σ) w) :=
  SSet.toTopDesc_toTopObjMk _ _ σ w

private theorem label_zero {n : ℕ} (σ : (nerve C) _⦋n⦌) : label F σ 0 = 1 := by
  rw [label, inv_eq_one]
  exact (congrArg F.map ((nerve.objEquiv σ).map_id 0)).trans (F.map_id _)

private theorem toOrbits_vertex (X : C) :
    toOrbits F (vertex X) = StepFunction.proj StepFunction.one := by
  refine (congrArg (toOrbits F) (SSet.toTopPoint_eq_toTopObjMk _ (.single 0))).trans <|
    (toOrbits_toTopObjMk F _ _).trans ?_
  exact congrArg StepFunction.proj ((StepFunction.ofSimplex_single _ _).trans
    ((congrArg (· • StepFunction.one) (label_zero F _)).trans (one_smul G _)))

/-- Monodromy along the edge of `f` multiplies the constant function `1` by the inverse of the value
of `F` on `f`. -/
private theorem monodromy_edge {X Y : C} (f : X ⟶ Y) :
    (StepFunction.isQuotientCoveringMap_proj.isCoveringMap.monodromy
      (.mk ((edge f).map (toOrbits F).continuous))
      ⟨StepFunction.one, (toOrbits_vertex F X).symm⟩ : StepFunction G) =
      (show G from F.map f)⁻¹ • StepFunction.one := by
  let σ : (nerve C) _⦋1⦌ := (nerve.edgeMk f).edge
  refine (IsCoveringMap.monodromy_eq_apply_one _
    (Γ := (⟨StepFunction.ofSimplex (label F σ), StepFunction.continuous_ofSimplex _⟩ :
      C(StdSimplex ℝ (Fin 2), StepFunction G)).comp ⟨StdSimplex.homeomorphI.symm,
        StdSimplex.homeomorphI.symm.continuous⟩) (funext fun t ↦ ?_) ?_).trans ?_
  · refine Eq.symm ((congrArg (toOrbits F) ?_).trans (toOrbits_toTopObjMk F σ _))
    rw [edge_eq_toTopPath]
    exact (nerve.edgeMk f).toTopPath_apply t
  · rw [ContinuousMap.comp_apply, ContinuousMap.coe_mk, ContinuousMap.coe_mk,
      StdSimplex.homeomorphI_symm_zero, StepFunction.ofSimplex_single, label_zero, one_smul]
  · rw [ContinuousMap.comp_apply, ContinuousMap.coe_mk, ContinuousMap.coe_mk,
      StdSimplex.homeomorphI_symm_one, StepFunction.ofSimplex_single, label, nerve.objEquiv_eq]
    -- The arrow from vertex `0` to vertex `1` of the edge of `f` is `f` by definition.
    rfl

open Classical in
/-- A choice of a step function over the image of each point of `BC`, the constant function `1` over
each vertex. -/
private noncomputable def lift (p : classifyingSpace C) :
    StepFunction.proj (G := G) ⁻¹' {toOrbits F p} :=
  if h : ∃ X : C, p = vertex X then
    ⟨StepFunction.one, (toOrbits_vertex F h.choose).symm.trans
      (congrArg (toOrbits F) h.choose_spec).symm⟩
  else ⟨Function.surjInv StepFunction.isQuotientCoveringMap_proj.surjective (toOrbits F p),
    Function.surjInv_eq _ _⟩

private theorem lift_vertex (X : C) : (lift F (vertex X) : StepFunction G) = StepFunction.one := by
  rw [lift, dite_eq_left ⟨X, rfl⟩]

/-- The element of `G` by which monodromy along a path class moves the chosen step functions. -/
private noncomputable def deck {p q : classifyingSpace C} (γ : Path.Homotopic.Quotient p q) : G :=
  StepFunction.isQuotientCoveringMap_proj.fiberEquivGroup (lift F q)
    (StepFunction.isQuotientCoveringMap_proj.isCoveringMap.monodromy (γ.map (toOrbits F))
      (lift F p))

private theorem deck_eq_iff {p q : classifyingSpace C} (γ : Path.Homotopic.Quotient p q) (g : G) :
    deck F γ = g ↔ (StepFunction.isQuotientCoveringMap_proj.isCoveringMap.monodromy
      (γ.map (toOrbits F)) (lift F p) : StepFunction G) = g • (lift F q : StepFunction G) :=
  StepFunction.isQuotientCoveringMap_proj.fiberEquivGroup_eq_iff ..

private theorem deck_refl (p : classifyingSpace C) : deck F (.refl p) = 1 := by
  rw [deck_eq_iff, one_smul]
  exact congrArg Subtype.val (congrFun (IsCoveringMap.monodromy_refl _) _)

private theorem deck_trans {p q r : classifyingSpace C} (γ : Path.Homotopic.Quotient p q)
    (δ : Path.Homotopic.Quotient q r) : deck F (γ.trans δ) = deck F γ * deck F δ := by
  rw [deck_eq_iff, mul_smul, ← (deck_eq_iff F δ _).1 rfl]
  have hp := StepFunction.isQuotientCoveringMap_proj (G := G)
  have h := hp.monodromy_toPermFiber (g := deck F γ) (γ := δ.map (toOrbits F)) (e := lift F q)
  have hγ : hp.isCoveringMap.monodromy (γ.map (toOrbits F)) (lift F p) =
      hp.toPermFiber _ (deck F γ) (lift F q) := Subtype.ext ((deck_eq_iff F γ _).1 rfl)
  have hmap : (γ.trans δ).map (toOrbits F) = (γ.map (toOrbits F)).trans (δ.map (toOrbits F)) :=
    (FundamentalGroupoid.map (toOrbits F)).map_comp (X := ⟨p⟩) (Y := ⟨q⟩) (Z := ⟨r⟩) γ δ
  rw [hmap, IsCoveringMap.monodromy_trans_apply, hγ, h, hp.toPermFiber_apply_apply_coe]

/-! ### The functor on the fundamental groupoid -/

/-- **A functor to a group extends to the fundamental groupoid of the classifying space.** For a
functor `F` from `C` to a group `G`, this functor from the fundamental groupoid of `BC` to `G` has
the value `F f` on the edge of an arrow `f` (`groupoidLift_map_edge`), so it extends `F` along
`toFundamentalGroupoid C` (`toFundamentalGroupoid_comp_groupoidLift`). Its values on paths which do
not run between vertices depend on choices. -/
noncomputable def groupoidLift : FundamentalGroupoid (classifyingSpace C) ⥤ SingleObj G where
  obj _ := SingleObj.star G
  map γ := (deck F γ)⁻¹
  map_id p := inv_eq_one.2 (deck_refl F p.as)
  map_comp γ δ := by
    rw [SingleObj.comp_as_mul, ← mul_inv_rev]
    exact congrArg _ (deck_trans F γ δ)

/-- The value of `groupoidLift F` on the edge of an arrow `f` is `F f`. -/
@[simp]
theorem groupoidLift_map_edge {X Y : C} (f : X ⟶ Y) :
    (groupoidLift F).map (FundamentalGroupoid.fromPath (.mk (edge f))) = F.map f := by
  have hl (Z : C) : lift F (vertex Z) = ⟨StepFunction.one, (toOrbits_vertex F Z).symm⟩ :=
    Subtype.ext (lift_vertex F Z)
  have h : deck F (.mk (edge f)) = (show G from F.map f)⁻¹ := by
    rw [deck_eq_iff, lift_vertex, hl, ← Path.Homotopic.Quotient.mk_map]
    exact monodromy_edge F f
  exact (congrArg _ h).trans (inv_inv _)

/-- Every functor from `C` to a group factors through the fundamental groupoid of `BC`. -/
@[simp]
theorem toFundamentalGroupoid_comp_groupoidLift : toFundamentalGroupoid C ⋙ groupoidLift F = F :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ f ↦
    (groupoidLift_map_edge F f).trans (by simp)

/-- The homomorphism `π₁(BC, X) →* G` induced by a functor `F` from `C` to a group `G`: the action
of `groupoidLift F` on the loops at the vertex of `X`. -/
noncomputable def fundamentalGroupLift (X : C) :
    FundamentalGroup (classifyingSpace C) (vertex X) →* G :=
  (SingleObj.toEnd G).symm.toMonoidHom.comp ((groupoidLift F).mapEnd _)

/-- The homomorphism `fundamentalGroupLift F X` is `groupoidLift F` on loops. -/
theorem fundamentalGroupLift_apply {X : C}
    (γ : FundamentalGroup (classifyingSpace C) (vertex X)) :
    fundamentalGroupLift F X γ = (groupoidLift F).map γ.asHom :=
  (rfl)

/-- The value of `fundamentalGroupLift F X` on the loop along the edge of `a` and back along the
edge of `b`. Products in `G` compose arrows from right to left. -/
theorem fundamentalGroupLift_map_comp_inv {X Y : C} (a b : X ⟶ Y) :
    fundamentalGroupLift F X (End.of ((toFundamentalGroupoid C).map a ≫
      Groupoid.inv ((toFundamentalGroupoid C).map b))) =
        (show G from F.map b)⁻¹ * (show G from F.map a) := by
  let T := toFundamentalGroupoid C
  have ha : (groupoidLift F).map (T.map a) = F.map a := groupoidLift_map_edge F a
  have hb : (groupoidLift F).map (T.map b) = F.map b := groupoidLift_map_edge F b
  have h : (groupoidLift F).map (T.map b) ≫ (groupoidLift F).map (Groupoid.inv (T.map b)) =
      𝟙 _ := by
    rw [← Functor.map_comp, Groupoid.comp_inv, (groupoidLift F).map_id]
  rw [hb, SingleObj.comp_as_mul, SingleObj.id_as_one] at h
  refine (fundamentalGroupLift_apply F _).trans (((groupoidLift F).map_comp _ _).trans ?_)
  rw [SingleObj.comp_as_mul]
  exact congrArg₂ (· * ·) (eq_inv_of_mul_eq_one_left h) ha

/-! ### Generation by arrows -/

variable {X₀ : C}

/-- **The arrows of a category generate the fundamental group of its classifying space.** Choose a
path class `γ X` from the vertex of `X₀` to the vertex of every object `X`. A subgroup of
`π₁(BC, X₀)` which contains, for every arrow `f : X ⟶ Y`, the loop along `γ X`, along the edge of
`f` and back along `γ Y`, is the whole group. -/
theorem subgroup_eq_top_of_map_mem
    (γ : ∀ X : C, (toFundamentalGroupoid C).obj X₀ ⟶ (toFundamentalGroupoid C).obj X)
    (H : Subgroup (FundamentalGroup (classifyingSpace C) (vertex X₀)))
    (hH : ∀ ⦃X Y : C⦄ (f : X ⟶ Y),
      End.of (γ X ≫ (toFundamentalGroupoid C).map f ≫ Groupoid.inv (γ Y)) ∈ H) : H = ⊤ := by
  choose p hp using fun X ↦ Path.Homotopic.Quotient.mk_surjective (γ X)
  refine SSet.subgroup_eq_top_of_edge_mem (X := nerve C) (x₀ := nerveEquiv.symm X₀)
    (fun x ↦ (p (nerveEquiv x)).cast rfl
      (congrArg SSet.toTopPoint (nerveEquiv.symm_apply_apply x).symm)) H fun x y e ↦ ?_
  obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨Y, rfl⟩ := nerveEquiv.symm.surjective y
  obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective e
  have h := hH f
  rw [← hp X, ← hp Y] at h
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm, ← edge_eq_toTopPath]
  exact h

/-- **Paths between vertices of a connected groupoid are edge paths.** Every path of `BC` between
two vertices is homotopic, relative to its ends, to the edge path of an arrow. -/
instance full_toFundamentalGroupoid [IsGroupoid C] [IsPreconnected C] :
    (toFundamentalGroupoid C).Full where
  map_surjective {X Y} p := by
    let T := toFundamentalGroupoid C
    let g (Z : C) : X ⟶ Z := (zigzag_iff_nonempty_iso.1 (isPreconnected_zigzag X Z)).some.hom
    -- The loops at `X` which come from arrows form a subgroup.
    let _ : Groupoid C := .ofIsGroupoid
    have hH : (T.mapEnd X).range = ⊤ := subgroup_eq_top_of_map_mem (fun Z ↦ T.map (g Z)) _
      fun Z Z' f ↦ ⟨.of (g Z ≫ f ≫ inv (g Z')), End.ext <| by
        rw [Functor.mapEnd_apply_asHom, T.map_comp, T.map_comp, T.map_inv, Groupoid.inv_eq_inv]⟩
    obtain ⟨f, hf⟩ : End.of (p ≫ inv (T.map (g Y))) ∈ (T.mapEnd X).range :=
      hH ▸ Subgroup.mem_top _
    have hf' : T.map f.asHom = p ≫ inv (T.map (g Y)) := congrArg End.asHom hf
    exact ⟨f.asHom ≫ g Y, by rw [T.map_comp, hf', Category.assoc, IsIso.inv_hom_id,
      Category.comp_id]⟩

/-! ### Base points and functoriality -/

/-- Changing the base point along the edge of `f : X ⟶ Y` takes the loop along `f ≫ a` and back
along `f ≫ b` to the loop along `a` and back along `b`. -/
theorem fundamentalGroupMulEquivOfPath_edge {X Y Z : C} (f : X ⟶ Y) (a b : Y ⟶ Z) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath (edge f)
        (.of ((toFundamentalGroupoid C).map (f ≫ a) ≫
          Groupoid.inv ((toFundamentalGroupoid C).map (f ≫ b)))) =
      .of ((toFundamentalGroupoid C).map a ≫ Groupoid.inv ((toFundamentalGroupoid C).map b)) := by
  let T := toFundamentalGroupoid C
  rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_apply]
  refine End.ext ?_
  -- Concatenation and reversal of path classes are composition and inversion in the groupoid.
  change Groupoid.inv (T.map f) ≫ (T.map (f ≫ a) ≫ Groupoid.inv (T.map (f ≫ b))) ≫ T.map f =
    T.map a ≫ Groupoid.inv (T.map b)
  simp only [T.map_comp, Groupoid.inv_eq_inv, IsIso.inv_comp, Category.assoc,
    IsIso.inv_hom_id_assoc, IsIso.inv_hom_id, Category.comp_id]

/-- The map `BF` of a functor `F` takes the loop along `a` and back along `b` to the loop along
`F a` and back along `F b`. -/
theorem mapOfEq_map_comp_inv {D : Type u} [Category.{v} D] (F : C ⥤ D) {X Y : C} (a b : X ⟶ Y) :
    FundamentalGroup.mapOfEq F.classifyingSpaceMap.hom (F.classifyingSpaceMap_vertex X)
        (.of ((toFundamentalGroupoid C).map a ≫ Groupoid.inv ((toFundamentalGroupoid C).map b))) =
      .of ((toFundamentalGroupoid D).map (F.map a) ≫
        Groupoid.inv ((toFundamentalGroupoid D).map (F.map b))) := by
  have key : (((edge a).trans (edge b).symm).map F.classifyingSpaceMap.hom.continuous).cast
      (F.classifyingSpaceMap_vertex X).symm (F.classifyingSpaceMap_vertex X).symm =
        (edge (F.map a)).trans (edge (F.map b)).symm := by
    rw [Path.map_trans, ← Path.map_symm, map_edge, map_edge, ← Path.cast_symm, ← Path.cast_trans]
    exact Path.ext (by rw [Path.cast_coe, Path.cast_coe])
  exact (FundamentalGroup.mapOfEq_apply _ _ _).trans
    (congrArg (fun γ ↦ FundamentalGroup.fromPath (.mk γ)) key)

/-- The homomorphism of first homotopy groups of a functor `F` and an arrow `f : F X ⟶ d` takes the
loop along `a : X ⟶ Y` and back along `b : X ⟶ Y` to the loop along `a'` and back along `b'`, where
`a'` and `b'` are arrows from `d` with `f ≫ a' = F a` and `f ≫ b' = F b`. -/
theorem pi1MulEquivFundamentalGroup_classifyingSpaceHomotopyGroupHom {D : Type u}
    [Category.{v} D] (F : C ⥤ D) {X Y : C} {d : D} (f : F.obj X ⟶ d) {a b : X ⟶ Y}
    {a' b' : d ⟶ F.obj Y} (ha : f ≫ a' = F.map a) (hb : f ≫ b' = F.map b)
    {z : HomotopyGroup (Fin 1) (classifyingSpace C) (vertex X)}
    (hz : HomotopyGroup.pi1MulEquivFundamentalGroup z =
      .of ((toFundamentalGroupoid C).map a ≫ Groupoid.inv ((toFundamentalGroupoid C).map b))) :
    HomotopyGroup.pi1MulEquivFundamentalGroup (F.classifyingSpaceHomotopyGroupHom f z) =
      .of ((toFundamentalGroupoid D).map a' ≫
        Groupoid.inv ((toFundamentalGroupoid D).map b')) := by
  rw [Functor.classifyingSpaceHomotopyGroupHom_apply,
    pi1MulEquivFundamentalGroup_homotopyGroupTransport,
    HomotopyGroup.pi1MulEquivFundamentalGroup_map, hz]
  refine (congrArg _ (mapOfEq_map_comp_inv _ _ _)).trans ?_
  rw [← ha, ← hb]
  exact fundamentalGroupMulEquivOfPath_edge f a' b'

end CategoryTheory.classifyingSpace

end TauCeti
