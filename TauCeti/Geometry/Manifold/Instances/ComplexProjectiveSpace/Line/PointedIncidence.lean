/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.ContractedMarks
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Line.SphereModuli
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Line.ThreePointed
import TauCeti.Topology.Perfect

/-!
# The compact space of pointed lines of `CPⁿ⁺¹`

A line of `CPⁿ⁺¹` is the projectivization `ℙ(W)` of a plane `W` of `ℂⁿ⁺²`. For a type of labels
`L`, the **pointed line incidence correspondence**
`TauCeti.ComplexProjectiveSpace.pointedLineIncidence n L` consists of the pairs `(W, x)` of a plane
`W` and a family `x : L → CPⁿ⁺¹` of points on its line. It is closed in the compact space
`Gr(2, n + 2) × (CPⁿ⁺¹)ᴸ`, hence compact
(`TauCeti.ComplexProjectiveSpace.isCompact_pointedLineIncidence`). For three labels it contains
the space of three-pointed lines as a dense subset, and every three-pointed genus-zero stable map in
the line class gives a point of it: the plane of its line, with the images of its marks.

* **Stable maps.** Let `u` be a holomorphic map in the line class from a connected nodal curve
  whose components are Riemann spheres, taking the same value at the two points of every node.
  Exactly one component of `u` is not constant, and on it `u` is the line `[x] ↦ [A x]` of an
  injective linear map `A : ℂ² → ℂⁿ⁺²`; every value of `u` lies on that line, since the
  contracted components sit at nodes of the line
  (`TauCeti.ComplexProjectiveSpace.exists_forall_submodule_le_range_of_normalizationClass_eq`). So
  the plane `range A` and the images of the marks are a point of the incidence correspondence
  (`TauCeti.ComplexProjectiveSpace.exists_mem_pointedLineIncidence_of_normalizationClass_eq`).
  When two marks have distinct images the plane is the one they span
  (`TauCeti.ComplexProjectiveSpace.coe_eq_sup_of_mem_pointedLineIncidence`), so this point is then
  determined by the evaluation at the marks.
* **The stratum of three-pointed lines.** A point `[A]` of the space of three-pointed lines
  `TauCeti.markedLineSpace ℂ (n + 1)` gives the point
  `TauCeti.ComplexProjectiveSpace.markedLinePoint` of the incidence correspondence: the plane
  `range A` (`TauCeti.ComplexProjectiveSpace.markedLinePlane`) and the evaluation at the marked
  points `[0 : 1]`, `[1 : 1]` and `[1 : 0]`. This map is continuous and injective
  (`TauCeti.ComplexProjectiveSpace.continuous_markedLinePoint`,
  `TauCeti.ComplexProjectiveSpace.markedLinePoint_injective`), and its image is the stratum of
  pointed lines whose three points are pairwise distinct
  (`TauCeti.ComplexProjectiveSpace.range_markedLinePoint`): three distinct points of a line are
  the marked points of a marked line (`TauCeti.exists_injective_map_eq_of_submodule_le_sup`).
  This stratum is dense: the incidence correspondence is the closure of the space of
  three-pointed lines (`TauCeti.ComplexProjectiveSpace.closure_range_markedLinePoint`), since
  three points of a line can be moved apart along it.
* **The evaluation fibre.** Let `H = ℙ(ker φ)` be a hyperplane and `p ≠ q` two points off `H`.
  The points of the incidence correspondence whose three points lie in `H`, at `p` and at `q` are
  the images of the three-pointed lines which the evaluation sends into `H × {p} × {q}`
  (`TauCeti.ComplexProjectiveSpace.pointedLineIncidence_inter_eq_image`), so there is exactly one,
  the point of the line through `p` and `q` marked at its point on `H`
  (`TauCeti.ComplexProjectiveSpace.existsUnique_mem_pointedLineIncidence`). So the evaluation of
  the compact space meets `H × {p} × {q}` only at the marked line, a three-pointed line, where it is
  transverse with sign `+1` (`TauCeti.range_mfderiv_markedLineEval_sup_eq_top`,
  `TauCeti.map_orientationAt_complexManifoldOrientation_markedLineEvalNormalEquiv`).

The smooth structure of the whole incidence correspondence, a bundle of products of projective
lines over the Grassmannian, its orientation and the identification of the isomorphism classes of
stable maps with its points are not treated here.

## Main definitions

* `TauCeti.ComplexProjectiveSpace.pointedLineIncidence`: the pairs of a plane of `ℂⁿ⁺²` and a family
  of points of `CPⁿ⁺¹` on its line.
* `TauCeti.ComplexProjectiveSpace.markedLinePlane`: the plane of a three-pointed line.
* `TauCeti.ComplexProjectiveSpace.markedLinePoint`: the point of the incidence correspondence of a
  three-pointed line.

## Main results

* `TauCeti.ComplexProjectiveSpace.isCompact_pointedLineIncidence`: the incidence correspondence is
  compact.
* `TauCeti.ComplexProjectiveSpace.exists_mem_pointedLineIncidence_of_normalizationClass_eq`: a
  genus-zero map in the line class gives a point of it.
* `TauCeti.ComplexProjectiveSpace.range_markedLinePoint`: the three-pointed lines are the points
  with three distinct points.
* `TauCeti.ComplexProjectiveSpace.continuous_markedLinePoint`,
  `TauCeti.ComplexProjectiveSpace.markedLinePoint_injective`: the map from the space of
  three-pointed lines is a continuous injection.
* `TauCeti.ComplexProjectiveSpace.closure_range_markedLinePoint`: its image is dense.
* `TauCeti.ComplexProjectiveSpace.existsUnique_mem_pointedLineIncidence`: the evaluation meets
  `H × {p} × {q}` in one point.

## References

* W. Fulton and R. Pandharipande, *Notes on stable maps and quantum cohomology*, in *Algebraic
  geometry, Santa Cruz 1995*, Proc. Sympos. Pure Math. 62, Part 2 (1997), 45–96, §10 (the
  three-pointed stable maps of degree one to projective space and the count of lines through two
  points meeting a hyperplane).
-/

public section

open Function Set Topology Projectivization
open scoped Manifold ContDiff LinearAlgebra.Projectivization TauCeti.ComplexManifold

namespace TauCeti.ComplexProjectiveSpace

variable {n : ℕ}

/-! ### The incidence correspondence -/

section Incidence

variable {L : Type*}

variable (n L) in
/-- **The pointed line incidence correspondence of `CPⁿ⁺¹`**: the pairs `(W, x)` of a plane `W` of
`ℂⁿ⁺²` and a family `x` of points of `CPⁿ⁺¹` labelled by `L`, all on the line `ℙ(W)`. -/
def pointedLineIncidence :
    Set (finiteGrassmannian ℂ 2 (n + 2) × (L → ComplexProjectiveSpace (n + 1))) :=
  {x | ∀ l, (homeomorphProjectivization (n + 1) (x.2 l)).submodule ≤ x.1.val}

/-- A pair `(W, x)` lies in the incidence correspondence exactly when every line `x l` lies in
`W`. -/
@[simp]
theorem mem_pointedLineIncidence_iff
    {x : finiteGrassmannian ℂ 2 (n + 2) × (L → ComplexProjectiveSpace (n + 1))} :
    x ∈ pointedLineIncidence n L ↔
      ∀ l, (homeomorphProjectivization (n + 1) (x.2 l)).submodule ≤ x.1.val :=
  Iff.rfl

variable (n L) in
/-- The incidence correspondence is closed. -/
theorem isClosed_pointedLineIncidence : IsClosed (pointedLineIncidence n L) := by
  simp_rw [pointedLineIncidence, ofPred_forall]
  refine isClosed_iInter fun l ↦ ?_
  have := (isClosed_lineIncidence n).preimage
    (f := fun x : finiteGrassmannian ℂ 2 (n + 2) × (L → ComplexProjectiveSpace (n + 1)) ↦
      (x.2 l, x.1)) (((continuous_apply l).comp continuous_snd).prodMk continuous_fst)
  simpa only [preimage, mem_lineIncidence_iff] using this

variable (n L) in
/-- **The pointed line incidence correspondence is compact.** -/
theorem isCompact_pointedLineIncidence : IsCompact (pointedLineIncidence n L) :=
  (isClosed_pointedLineIncidence n L).isCompact

/-- **Two distinct points determine the plane.** If the points labelled `l` and `l'` of a point
`(W, x)` of the incidence correspondence are distinct, `W` is the plane they span. -/
theorem coe_eq_sup_of_mem_pointedLineIncidence
    {x : finiteGrassmannian ℂ 2 (n + 2) × (L → ComplexProjectiveSpace (n + 1))}
    (hx : x ∈ pointedLineIncidence n L) {l l' : L} (hll' : x.2 l ≠ x.2 l') :
    (x.1 : Submodule ℂ (Fin (n + 2) → ℂ)) =
      (homeomorphProjectivization (n + 1) (x.2 l)).submodule ⊔
        (homeomorphProjectivization (n + 1) (x.2 l')).submodule :=
  coe_eq_sup_of_mem_lineIncidence hll' ((mem_lineIncidence_iff (x := (x.2 l, x.1))).2 (hx l))
    ((mem_lineIncidence_iff (x := (x.2 l', x.1))).2 (hx l'))

end Incidence

/-! ### Genus-zero maps in the line class -/

section StableMap

open NodalGluing

attribute [local instance] Complex.finrank_real_complex_fact

variable {ι : Type} {Flag : Type*} {C : ι → Type} [∀ i, TopologicalSpace (C i)]
  [∀ i, ChartedSpace ℂ (C i)] [∀ i, T2Space (C i)] [∀ i, IsManifold 𝓘(ℂ, ℂ) 1 (C i)]
  [∀ i, CompactSpace (C i)] [Finite ι] {k : ℕ∞ω} [NeZero k]
  (e : ∀ i, OnePoint ℂ ≃ₘ^k⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ C i) {d : FlagPairData ι Flag C}
  {u : C((Σ i, C i), ComplexProjectiveSpace (n + 1))}
  {v : C(OnePoint ℂ, ComplexProjectiveSpace (n + 1))}
  (hu : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) fun z : C i ↦ u ⟨i, z⟩)
  (hv : sphereIntegral (fubiniStudyForm (n + 1)).val (v OnePoint.infty)
    (HomotopyGroup.map v rfl ⟦riemannSphereSquare⟧) = 1)
  (h : normalizationClass u = (complexHomologicalOrientation (OnePoint ℂ)).mapFundamentalClass
    Complex.finrank_real_complex v)

include e hu hv h in
/-- **A genus-zero map in the line class lies on its line.** Let `u` be a map from the
normalization of a nodal curve whose components are Riemann spheres, through biholomorphisms
`e i`, to `CPⁿ⁺¹`, holomorphic on every component, of the class `v_*[S²]` of a sphere `v` of
Fubini–Study area `1`. Suppose that the Serre graph of the curve is preconnected and that `u`
takes the same value at the two points of every node. Then on some component `i₀` the map
`u ∘ e i₀` is the line `[x] ↦ [A x]` of an injective linear map `A : ℂ² → ℂⁿ⁺²`, and every value of
`u` lies on that line. -/
theorem exists_forall_submodule_le_range_of_normalizationClass_eq
    (hΓ : (serreGraph d).Preconnected) (hnode : ∀ f, u (fstPoint d f) = u (sndPoint d f)) :
    ∃ (i₀ : ι) (A : (Fin 2 → ℂ) →ₗ[ℂ] Fin (n + 2) → ℂ) (hA : Injective A),
      (∀ x, homeomorphProjectivization (n + 1) (u ⟨i₀, e i₀ x⟩) =
        Projectivization.map A hA (OnePoint.equivProjectivization ℂ x)) ∧
      ∀ σ, (homeomorphProjectivization (n + 1) (u σ)).submodule ≤ LinearMap.range A := by
  obtain ⟨i₀, hi₀, huniq⟩ := existsUnique_not_forall_eq_of_normalizationClass_eq e hu hv h
  obtain ⟨A, hA, hline⟩ := exists_eq_map_of_normalizationClass_eq e hu hv h hi₀
  -- The values of `u` on the component `i₀` lie on the line of `A`.
  have hon (z : C i₀) :
      (homeomorphProjectivization (n + 1) (u ⟨i₀, z⟩)).submodule ≤ LinearMap.range A := by
    obtain ⟨x, rfl⟩ := (e i₀).surjective z
    rw [Diffeomorph.coe_toEquiv, hline]
    generalize OnePoint.equivProjectivization ℂ x = y
    induction y using Projectivization.ind with | h w hw =>
    rw [map_mk, submodule_mk, Submodule.span_singleton_le_iff_mem]
    exact LinearMap.mem_range_self A w
  refine ⟨i₀, A, hA, hline, fun ⟨i, z⟩ ↦ ?_⟩
  by_cases hi : i = i₀
  · subst hi
    exact hon z
  -- A point of another component has the value of a flag point of `i₀`.
  obtain ⟨p, hp, hσ⟩ := exists_flagPoint_fst_eq_and_apply_eq (u := u) hΓ hnode
    (fun j hj ↦ not_not.1 fun hc ↦ hj (huniq j hc)) (σ := ⟨i, z⟩) hi
  rw [hσ]
  generalize flagPoint d p = τ at hp ⊢
  obtain ⟨j, w⟩ := τ
  obtain rfl : j = i₀ := hp
  exact hon w

include e hu hv h in
/-- **A genus-zero map in the line class is a point of the incidence correspondence.** Let `u` be
a map from the normalization of a nodal curve whose components are Riemann spheres, through
biholomorphisms `e i`, to `CPⁿ⁺¹`, holomorphic on every component, of the class `v_*[S²]` of a
sphere `v` of Fubini–Study area `1`, with preconnected Serre graph and the same value at the two
points of every node, and with marks labelled by `L`. If on a component `i₀` the map `u ∘ e i₀` is
the line `[x] ↦ [A x]`, as it is on its one nonconstant component, then the plane `range A`
together with the images of the marks is a point of the pointed line incidence correspondence. -/
theorem exists_mem_pointedLineIncidence_of_normalizationClass_eq
    (hΓ : (serreGraph d).Preconnected) (hnode : ∀ f, u (fstPoint d f) = u (sndPoint d f))
    {L : Type*} (m : Marking d L) :
    ∃ (i₀ : ι) (A : (Fin 2 → ℂ) →ₗ[ℂ] Fin (n + 2) → ℂ) (hA : Injective A),
      (∀ x, homeomorphProjectivization (n + 1) (u ⟨i₀, e i₀ x⟩) =
        Projectivization.map A hA (OnePoint.equivProjectivization ℂ x)) ∧
      (finiteGrassmannian.frameSpan (finiteFullRankFrame.ofInjective A hA), u ∘ m.point) ∈
        pointedLineIncidence n L := by
  obtain ⟨i₀, A, hA, hline, hle⟩ :=
    exists_forall_submodule_le_range_of_normalizationClass_eq e hu hv h hΓ hnode
  refine ⟨i₀, A, hA, hline, fun l ↦ ?_⟩
  rw [finiteGrassmannian.coe_frameSpan_eq_range_linearCombination,
    finiteFullRankFrame.linearCombination_ofInjective]
  exact hle _

end StableMap

/-! ### The stratum of three-pointed lines -/

section MarkedLine

/-- **The plane of a three-pointed line**: for a point `[A]` of the space of three-pointed lines,
the plane `range A` of `ℂⁿ⁺²` (`TauCeti.ComplexProjectiveSpace.coe_markedLinePlane`). -/
noncomputable def markedLinePlane (x : markedLineSpace ℂ (n + 1)) :
    finiteGrassmannian ℂ 2 (n + 2) :=
  finiteGrassmannian.frameSpan
    (finiteFullRankFrame.ofInjective _ ((mem_markedLineSpace_iff x.val).1 x.property))

/-- The plane of a three-pointed line `[A]` is the range of `A`. -/
theorem coe_markedLinePlane (x : markedLineSpace ℂ (n + 1)) :
    (markedLinePlane x : Submodule ℂ (Fin (n + 2) → ℂ)) =
      LinearMap.range (markedLineCoords ℂ (n + 1) x.val.rep) := by
  rw [markedLinePlane, finiteGrassmannian.coe_frameSpan_eq_range_linearCombination,
    finiteFullRankFrame.linearCombination_ofInjective]

/-- **The point of a three-pointed line in the incidence correspondence**: the plane of the line,
with its three marked points, the images of `[0 : 1]`, `[1 : 1]` and `[1 : 0]`. -/
noncomputable def markedLinePoint (x : markedLineSpace ℂ (n + 1)) :
    finiteGrassmannian ℂ 2 (n + 2) × (Fin 3 → ComplexProjectiveSpace (n + 1)) :=
  (markedLinePlane x,
    ![(homeomorphProjectivization (n + 1)).symm (markedLineEval ℂ (n + 1) x).1,
      (homeomorphProjectivization (n + 1)).symm (markedLineEval ℂ (n + 1) x).2.1,
      (homeomorphProjectivization (n + 1)).symm (markedLineEval ℂ (n + 1) x).2.2])

/-- The plane of the point of a three-pointed line is the plane of the line. -/
@[simp]
theorem markedLinePoint_fst (x : markedLineSpace ℂ (n + 1)) :
    (markedLinePoint x).1 = markedLinePlane x :=
  (rfl)

/-- The three points of a three-pointed line are its evaluation at the marked points. -/
theorem homeomorphProjectivization_comp_markedLinePoint_snd (x : markedLineSpace ℂ (n + 1)) :
    homeomorphProjectivization (n + 1) ∘ (markedLinePoint x).2 =
      ![(markedLineEval ℂ (n + 1) x).1, (markedLineEval ℂ (n + 1) x).2.1,
        (markedLineEval ℂ (n + 1) x).2.2] := by
  ext i : 1
  fin_cases i <;> simp [markedLinePoint]

/-- The marked points `[0 : 1]`, `[1 : 1]` and `[1 : 0]` of `ℙ¹` are pairwise distinct. -/
private theorem injective_markedPoints :
    Injective ![Projectivization.mk ℂ (Pi.single 1 1 : Fin 2 → ℂ) (by simp),
      Projectivization.mk ℂ (1 : Fin 2 → ℂ) one_ne_zero,
      Projectivization.mk ℂ (Pi.single 0 1 : Fin 2 → ℂ) (by simp)] := by
  -- Two of them are proportional only if their coordinates are, which they are not.
  intro l l' h
  fin_cases l <;> fin_cases l' <;>
    first
    | rfl
    | (obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' _ _ _ _ _).1 h
       have h₀ := congrFun ha 0
       have h₁ := congrFun ha 1
       simp_all)

/-- On a three-pointed line `[v]` with homogeneous coordinates `A`, the three points of
`TauCeti.ComplexProjectiveSpace.markedLinePoint` are the images of `[0 : 1]`, `[1 : 1]` and
`[1 : 0]` under `[t] ↦ [A t]`. -/
private theorem homeomorphProjectivization_comp_markedLinePoint_snd_mk
    {v : Fin (2 * (n + 1) + 1 + 1) → ℂ} (hv : v ≠ 0)
    (hx : Projectivization.mk ℂ v hv ∈ markedLineSpace ℂ (n + 1)) :
    homeomorphProjectivization (n + 1) ∘ (markedLinePoint ⟨_, hx⟩).2 =
      Projectivization.map _ ((mk_mem_markedLineSpace_iff hv).1 hx) ∘
        ![Projectivization.mk ℂ (Pi.single 1 1 : Fin 2 → ℂ) (by simp),
          Projectivization.mk ℂ (1 : Fin 2 → ℂ) one_ne_zero,
          Projectivization.mk ℂ (Pi.single 0 1 : Fin 2 → ℂ) (by simp)] := by
  rw [homeomorphProjectivization_comp_markedLinePoint_snd,
    markedLineEval_mk hv ((mk_mem_markedLineSpace_iff hv).1 hx)]
  ext i : 1
  fin_cases i <;> rfl

/-- The plane of a three-pointed line `[v]` is the range of the linear map with homogeneous
coordinates `v`. -/
private theorem coe_markedLinePlane_mk {v : Fin (2 * (n + 1) + 1 + 1) → ℂ} (hv : v ≠ 0)
    (hx : Projectivization.mk ℂ v hv ∈ markedLineSpace ℂ (n + 1)) :
    (markedLinePlane ⟨_, hx⟩ : Submodule ℂ (Fin (n + 2) → ℂ)) =
      LinearMap.range (markedLineCoords ℂ (n + 1) v) := by
  obtain ⟨a, ha⟩ := exists_smul_eq_mk_rep ℂ v hv
  rw [coe_markedLinePlane, ← ha, Units.smul_def, map_smul, LinearMap.range_smul _ _ a.ne_zero]

/-- The plane of a three-pointed line depends continuously on the line. -/
theorem continuous_markedLinePlane : Continuous (markedLinePlane (n := n)) := by
  -- Read through the open quotient map from nonzero vectors, the plane is the span of the frame of
  -- columns of the homogeneous coordinates, which depend continuously on the vector.
  have hq := (isOpenQuotientMap_mk' (K := ℂ) (V := Fin (2 * (n + 1) + 1 + 1) → ℂ)).restrictPreimage
    (markedLineSpace ℂ (n + 1))
  rw [hq.isQuotientMap.continuous_iff]
  have hinj (v : (mk' ℂ) ⁻¹' markedLineSpace ℂ (n + 1)) :
      Injective (markedLineCoords ℂ (n + 1) v.val.val) :=
    (mk_mem_markedLineSpace_iff v.val.property).1 v.property
  set F : (mk' ℂ) ⁻¹' markedLineSpace ℂ (n + 1) → finiteFullRankFrame ℂ 2 (n + 2) :=
    fun v ↦ finiteFullRankFrame.ofInjective _ (hinj v)
  have hF : Continuous F := by
    refine continuous_induced_rng.2 (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_)
    simp only [F, comp_apply, finiteFullRankFrame.coe_ofInjective_apply, markedLineCoords_single]
    exact (continuous_apply _).comp (continuous_subtypeVal.comp continuous_subtypeVal)
  convert finiteGrassmannian.continuous_frameSpan.comp hF using 1
  funext v
  refine Subtype.ext ?_
  have hv : Projectivization.mk ℂ v.val.val v.val.property ∈ markedLineSpace ℂ (n + 1) :=
    v.property
  simp only [comp_apply, Set.restrictPreimage, MapsTo.restrict, Subtype.map, mk'_eq_mk]
  rw [coe_markedLinePlane_mk v.val.property hv,
    finiteGrassmannian.coe_frameSpan_eq_range_linearCombination,
    finiteFullRankFrame.linearCombination_ofInjective]

/-- **The point of a three-pointed line depends continuously on the line.** -/
theorem continuous_markedLinePoint : Continuous (markedLinePoint (n := n)) := by
  have hev := (contMDiffOn_markedLineEval (𝕜 := ℂ) (n := n + 1) 0).continuousOn.domRestrict
  have he := (homeomorphProjectivization (n + 1)).symm.continuous
  refine continuous_markedLinePlane.prodMk (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact he.comp (continuous_fst.comp hev)
  · exact he.comp (continuous_fst.comp (continuous_snd.comp hev))
  · exact he.comp (continuous_snd.comp (continuous_snd.comp hev))

/-- **A three-pointed line is a point of the incidence correspondence**: its marked points lie on
its line. -/
theorem markedLinePoint_mem (x : markedLineSpace ℂ (n + 1)) :
    markedLinePoint x ∈ pointedLineIncidence n (Fin 3) := by
  obtain ⟨x, hx⟩ := x
  induction x using Projectivization.ind with | h v hv =>
  intro l
  have h := congrFun (homeomorphProjectivization_comp_markedLinePoint_snd_mk hv hx) l
  simp only [comp_apply] at h
  rw [h, markedLinePoint_fst, coe_markedLinePlane_mk hv hx]
  generalize (![_, _, _] : Fin 3 → ℙ ℂ (Fin 2 → ℂ)) l = t
  induction t using Projectivization.ind with | h w hw =>
  rw [map_mk, submodule_mk, Submodule.span_singleton_le_iff_mem]
  exact LinearMap.mem_range_self _ w

/-- **A three-pointed line is determined by its point in the incidence correspondence**, indeed
by its three marked points (`TauCeti.injOn_markedLineEval`). -/
theorem markedLinePoint_injective : Injective (markedLinePoint (n := n)) := by
  intro x y h
  have h' := congrArg (homeomorphProjectivization (n + 1) ∘ ·) (congrArg Prod.snd h)
  simp only [homeomorphProjectivization_comp_markedLinePoint_snd] at h'
  refine Subtype.ext (injOn_markedLineEval x.property y.property ?_)
  have h₀ := congrFun h' 0
  have h₁ := congrFun h' 1
  have h₂ := congrFun h' 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at h₀ h₁ h₂
  exact Prod.ext h₀ (Prod.ext h₁ h₂)

/-- **The three-pointed lines are the points with three distinct points.** The image of the space
of three-pointed lines in the incidence correspondence consists of the pairs of a plane and three
pairwise distinct points on its line. -/
theorem range_markedLinePoint :
    range (markedLinePoint (n := n)) =
      {y | y ∈ pointedLineIncidence n (Fin 3) ∧ Injective y.2} := by
  ext y
  refine ⟨?_, fun ⟨hy, hinj⟩ ↦ ?_⟩
  · rintro ⟨⟨x, hx⟩, rfl⟩
    refine ⟨markedLinePoint_mem _, ?_⟩
    induction x using Projectivization.ind with | h v hv =>
    have h := homeomorphProjectivization_comp_markedLinePoint_snd_mk hv hx
    exact (homeomorphProjectivization (n + 1)).injective.of_comp_iff _ |>.1
      (h ▸ (Projectivization.map_injective _ _).comp injective_markedPoints)
  · obtain ⟨W, x⟩ := y
    set e := homeomorphProjectivization (n + 1)
    have hne {l l' : Fin 3} (h : l ≠ l') : e (x l) ≠ e (x l') :=
      e.injective.ne (hinj.ne h)
    -- The middle point lies on the line through the outer two, which is the line of `W`.
    have hW := coe_eq_sup_of_mem_pointedLineIncidence hy (l := 0) (l' := 2) (hinj.ne (by decide))
    obtain ⟨A, hA, h₀, h₁, h₂, hrange⟩ := exists_injective_map_eq_of_submodule_le_sup
      (hne (l := 0) (l' := 1) (by decide)) (hne (by decide)) (hW ▸ hy 1)
    set v := (markedLineCoords ℂ (n + 1)).symm A
    have hvA : markedLineCoords ℂ (n + 1) v = A := LinearEquiv.apply_symm_apply _ _
    have hv : v ≠ 0 := (LinearEquiv.map_ne_zero_iff _).2 (LinearMap.ne_zero_of_injective hA)
    have hx : Projectivization.mk ℂ v hv ∈ markedLineSpace ℂ (n + 1) :=
      (mk_mem_markedLineSpace_iff hv).2 (hvA ▸ hA)
    refine ⟨⟨_, hx⟩, Prod.ext (Subtype.ext ?_) (funext fun l ↦ e.injective ?_)⟩
    · rw [markedLinePoint_fst, coe_markedLinePlane_mk hv hx, hvA, hrange, hW]
    · have h := congrFun (homeomorphProjectivization_comp_markedLinePoint_snd_mk hv hx) l
      simp only [comp_apply] at h
      rw [h]
      clear_value v
      subst hvA
      fin_cases l
      · exact h₀
      · exact h₁
      · exact h₂

/-- **The three-pointed lines are dense in the incidence correspondence**, which is therefore the
closure of their image: on the line of a plane, three points can be moved apart. -/
theorem closure_range_markedLinePoint :
    closure (range (markedLinePoint (n := n))) = pointedLineIncidence n (Fin 3) := by
  refine (closure_minimal (range_subset_iff.2 markedLinePoint_mem)
    (isClosed_pointedLineIncidence n _)).antisymm fun ⟨W, x⟩ hy ↦ ?_
  -- Parametrize the line of `W` by the Riemann sphere, and move the three points apart along it.
  obtain ⟨f, rfl⟩ := finiteGrassmannian.frameSpan_surjective W
  have hf := f.property.fintypeLinearCombination_injective
  have hmem (y : ComplexProjectiveSpace (n + 1)) :
      y ∈ range (line _ hf) ↔ (homeomorphProjectivization (n + 1) y).submodule ≤
        (finiteGrassmannian.frameSpan f : Submodule ℂ (Fin (n + 2) → ℂ)) := by
    rw [mem_range_line_iff, finiteGrassmannian.coe_frameSpan_eq_range_linearCombination]
  choose z hz using fun l ↦ (hmem (x l)).2 (hy l)
  have hx : (finiteGrassmannian.frameSpan f, x) = (finiteGrassmannian.frameSpan f, line _ hf ∘ z) :=
    Prod.ext rfl (funext fun l ↦ (hz l).symm)
  rw [hx]
  refine map_mem_closure
    (f := fun z' : Fin 3 → OnePoint ℂ ↦ (finiteGrassmannian.frameSpan f, line _ hf ∘ z'))
    (continuous_const.prodMk (continuous_pi fun l ↦ (line _ hf).continuous.comp
      (continuous_apply l))) (dense_setOf_injective z) fun z' hz' ↦ ?_
  rw [range_markedLinePoint]
  exact ⟨fun l ↦ (hmem _).1 (mem_range_self _), (line_injective hf).comp hz'⟩

/-- **The evaluation of the three-pointed lines over `H × {p} × {q}`.** Let `H = ℙ(ker φ)` be a
hyperplane and `p ≠ q` two points off `H`. The points of the incidence correspondence whose first
point lies on `H`, whose second is `p` and whose third is `q` are the points of the three-pointed
lines which the evaluation sends into `H × {p} × {q}`: their three points are pairwise distinct. -/
theorem pointedLineIncidence_inter_eq_image {φ : Module.Dual ℂ (Fin (n + 2) → ℂ)}
    {p q : ℙ ℂ (Fin (n + 2) → ℂ)} (hpq : p ≠ q) (hp : p ∉ (LinearMap.ker φ).projectivization)
    (hq : q ∉ (LinearMap.ker φ).projectivization) :
    {y | y ∈ pointedLineIncidence n (Fin 3) ∧
        homeomorphProjectivization (n + 1) (y.2 0) ∈ (LinearMap.ker φ).projectivization ∧
        homeomorphProjectivization (n + 1) (y.2 1) = p ∧
        homeomorphProjectivization (n + 1) (y.2 2) = q} =
      markedLinePoint '' {x | markedLineEval ℂ (n + 1) x ∈
        ((LinearMap.ker φ).projectivization : Set _) ×ˢ {p} ×ˢ {q}} := by
  -- The three points of a three-pointed line are its evaluation at the marked points.
  have hc (x : markedLineSpace ℂ (n + 1)) :
      homeomorphProjectivization (n + 1) ((markedLinePoint x).2 0) =
          (markedLineEval ℂ (n + 1) x).1 ∧
        homeomorphProjectivization (n + 1) ((markedLinePoint x).2 1) =
          (markedLineEval ℂ (n + 1) x).2.1 ∧
        homeomorphProjectivization (n + 1) ((markedLinePoint x).2 2) =
          (markedLineEval ℂ (n + 1) x).2.2 := by
    have h := homeomorphProjectivization_comp_markedLinePoint_snd x
    exact ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩
  ext y
  refine ⟨fun ⟨hy, h₀, h₁, h₂⟩ ↦ ?_, ?_⟩
  · -- The three points are pairwise distinct, so `y` comes from a three-pointed line.
    have hinj : Injective y.2 := Injective.of_comp (f := homeomorphProjectivization (n + 1))
      (injective_of_mem_ker_of_ne hpq hp hq (P := homeomorphProjectivization (n + 1) ∘ y.2) h₀ h₁
        h₂)
    obtain ⟨x, rfl⟩ : y ∈ range markedLinePoint := by
      rw [range_markedLinePoint]
      exact ⟨hy, hinj⟩
    obtain ⟨hc₀, hc₁, hc₂⟩ := hc x
    refine ⟨x, ?_, rfl⟩
    rw [mem_ofPred_eq, Set.mem_prod, Set.mem_prod, mem_singleton_iff, mem_singleton_iff, ← hc₀,
      ← hc₁, ← hc₂]
    exact ⟨h₀, h₁, h₂⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨hc₀, hc₁, hc₂⟩ := hc x
    rw [mem_ofPred_eq, Set.mem_prod, Set.mem_prod, mem_singleton_iff, mem_singleton_iff, ← hc₀,
      ← hc₁, ← hc₂] at hx
    exact ⟨markedLinePoint_mem x, hx⟩

/-- **The evaluation of the incidence correspondence meets `H × {p} × {q}` in one point.** Let
`H = ℙ(ker φ)` be a hyperplane and `p ≠ q` two points off `H`. Exactly one point of the compact
incidence correspondence has its first point on `H`, its second at `p` and its third at `q`. By
`TauCeti.ComplexProjectiveSpace.pointedLineIncidence_inter_eq_image` and
`TauCeti.markedLineSpace_inter_preimage_markedLineEval`, it is the point of the line through `p`
and `q` marked at its point on `H`, a three-pointed line. -/
theorem existsUnique_mem_pointedLineIncidence {φ : Module.Dual ℂ (Fin (n + 2) → ℂ)}
    {p q : ℙ ℂ (Fin (n + 2) → ℂ)} (hpq : p ≠ q) (hp : p ∉ (LinearMap.ker φ).projectivization)
    (hq : q ∉ (LinearMap.ker φ).projectivization) :
    ∃! y, y ∈ pointedLineIncidence n (Fin 3) ∧
      homeomorphProjectivization (n + 1) (y.2 0) ∈ (LinearMap.ker φ).projectivization ∧
      homeomorphProjectivization (n + 1) (y.2 1) = p ∧
      homeomorphProjectivization (n + 1) (y.2 2) = q := by
  have hv₀ : (markedLineCoords ℂ (n + 1)).symm (markedLine φ p.rep q.rep) ≠ 0 :=
    (LinearEquiv.map_ne_zero_iff _).2
      (LinearMap.ne_zero_of_injective (markedLine_rep_injective hpq hp hq))
  have hS := markedLineSpace_inter_preimage_markedLineEval hpq hp hq hv₀
    (LinearEquiv.apply_symm_apply _ _)
  have hset := pointedLineIncidence_inter_eq_image (n := n) hpq hp hq
  obtain ⟨hx₀, hev₀⟩ := hS.ge rfl
  refine ⟨markedLinePoint ⟨_, hx₀⟩, ?_, fun y hy ↦ ?_⟩
  · exact (hset.ge (mem_image_of_mem markedLinePoint (x := ⟨_, hx₀⟩) hev₀) :)
  · obtain ⟨x, hx, rfl⟩ := hset.le hy
    exact congrArg markedLinePoint (Subtype.ext (hS.le ⟨x.property, hx⟩))

end MarkedLine

end TauCeti.ComplexProjectiveSpace
