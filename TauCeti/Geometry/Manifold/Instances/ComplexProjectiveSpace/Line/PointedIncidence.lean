/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.ContractedMarks
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Line.SphereModuli
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Line.ThreePointed
import TauCeti.Geometry.Manifold.Projectivization.MarkedLine.Embedding
import TauCeti.Topology.Constructions.Pi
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
* **The stratum is an open subspace.** The map from the space of three-pointed lines is a
  topological embedding (`TauCeti.ComplexProjectiveSpace.isEmbedding_markedLinePoint`), because
  a marked line depends continuously on its marked points
  (`TauCeti.isEmbedding_domRestrict_markedLineEval`), and its image, cut out by the open condition
  that the three points are distinct, is open. So it is an open embedding into the incidence
  correspondence (`TauCeti.ComplexProjectiveSpace.isOpenEmbedding_codRestrict_markedLinePoint`):
  on the stratum the topology of the compact incidence correspondence is that of the open subset
  `TauCeti.markedLineSpace ℂ (n + 1)` of `ℂℙ²ⁿ⁺³`, a complex manifold of dimension `2n + 3`.
* **The evaluation fibre.** Let `H = ℙ(ker φ)` be a hyperplane and `p ≠ q` two points off `H`.
  The points of the incidence correspondence whose three points lie in `H`, at `p` and at `q` are
  the images of the three-pointed lines which the evaluation sends into `H × {p} × {q}`
  (`TauCeti.ComplexProjectiveSpace.pointedLineIncidence_inter_eq_image`), so there is exactly one,
  the point of the line through `p` and `q` marked at its point on `H`
  (`TauCeti.ComplexProjectiveSpace.existsUnique_mem_pointedLineIncidence`). So the evaluation of
  the compact space meets `H × {p} × {q}` only at the marked line, a three-pointed line, where it is
  transverse with sign `+1` (`TauCeti.range_mfderiv_markedLineEval_sup_eq_top`,
  `TauCeti.map_orientationAt_complexManifoldOrientation_markedLineEvalNormalEquiv`). Since the
  stratum is open, these are statements about a neighbourhood of that point in the compact space.

The incidence correspondence is a compactification of the space of three-pointed lines, but a
different one from the moduli space of three-pointed stable maps of degree one. Sending a stable
map to its plane and the images of its marks is onto, but not one-to-one over the points whose
three points coincide: the stable maps whose three marks lie on one contracted component at `x`
form a family parametrized by the moduli space of stable four-pointed genus-zero curves, a
projective line, all sent to the point `(W, (x, x, x))`. The stable map space is the blow-up of
the incidence correspondence along the locus of these points. The smooth structure of the whole
incidence correspondence, a bundle of products of projective lines over the Grassmannian, and its
orientation are not treated here; only that of its open stratum of three-pointed lines is.

## Main definitions

* `TauCeti.ComplexProjectiveSpace.pointedLineIncidence`: the pairs of a plane of `ℂⁿ⁺²` and a family
  of points of `CPⁿ⁺¹` on its line.
* `TauCeti.ComplexProjectiveSpace.markedLinePlane`: the plane of a three-pointed line.
* `TauCeti.ComplexProjectiveSpace.markedLinePoint`: the point of the incidence correspondence of a
  three-pointed line.
* `TauCeti.ComplexProjectiveSpace.pointedLineIncidenceEvalAt`: the evaluation of the pointed line
  incidence correspondence at one of its points, for any set of labels.
* `TauCeti.ComplexProjectiveSpace.pointedLineIncidenceEval`: the evaluation of the pointed line
  incidence correspondence at its three points.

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
* `TauCeti.ComplexProjectiveSpace.isEmbedding_markedLinePoint`,
  `TauCeti.ComplexProjectiveSpace.isOpenEmbedding_codRestrict_markedLinePoint`: it is a topological
  embedding, and an open embedding into the incidence correspondence.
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
    rw [Diffeomorph.coe_toEquiv, hline, submodule_map]
    exact LinearMap.map_le_range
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
points of every node, and with marks labelled by `L`. Then on some component `i₀` the map
`u ∘ e i₀` is the line `[x] ↦ [A x]` of an injective `A`, and the plane `range A` together with the
images of the marks is a point of the pointed line incidence correspondence. -/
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
  rw [finiteGrassmannian.coe_frameSpan_ofInjective]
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
@[simp]
theorem coe_markedLinePlane (x : markedLineSpace ℂ (n + 1)) :
    (markedLinePlane x : Submodule ℂ (Fin (n + 2) → ℂ)) =
      LinearMap.range (markedLineCoords ℂ (n + 1) x.val.rep) := by
  rw [markedLinePlane, finiteGrassmannian.coe_frameSpan_ofInjective]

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

/-- The first point of a three-pointed line is its evaluation at `[0 : 1]`. -/
@[simp]
theorem homeomorphProjectivization_markedLinePoint_snd_zero (x : markedLineSpace ℂ (n + 1)) :
    homeomorphProjectivization (n + 1) ((markedLinePoint x).2 0) =
      (markedLineEval ℂ (n + 1) x).1 := by
  simp [markedLinePoint]

/-- The second point of a three-pointed line is its evaluation at `[1 : 1]`. -/
@[simp]
theorem homeomorphProjectivization_markedLinePoint_snd_one (x : markedLineSpace ℂ (n + 1)) :
    homeomorphProjectivization (n + 1) ((markedLinePoint x).2 1) =
      (markedLineEval ℂ (n + 1) x).2.1 := by
  simp [markedLinePoint]

/-- The third point of a three-pointed line is its evaluation at `[1 : 0]`. -/
@[simp]
theorem homeomorphProjectivization_markedLinePoint_snd_two (x : markedLineSpace ℂ (n + 1)) :
    homeomorphProjectivization (n + 1) ((markedLinePoint x).2 2) =
      (markedLineEval ℂ (n + 1) x).2.2 := by
  simp [markedLinePoint]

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
  fin_cases i <;> simp

/-- The plane of a three-pointed line `[v]` is the range of the linear map with homogeneous
coordinates `v`. -/
theorem coe_markedLinePlane_mk {v : Fin (2 * (n + 1) + 1 + 1) → ℂ} (hv : v ≠ 0)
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
  have hv : Projectivization.mk ℂ v.val.val v.val.property ∈ markedLineSpace ℂ (n + 1) :=
    v.property
  have hv' : (markedLineSpace ℂ (n + 1)).restrictPreimage (mk' ℂ) v = ⟨_, hv⟩ :=
    Subtype.ext (by rw [Set.restrictPreimage_coe, mk'_eq_mk])
  refine Subtype.ext ?_
  rw [comp_apply, hv', coe_markedLinePlane_mk v.val.property hv, comp_apply,
    finiteGrassmannian.coe_frameSpan_ofInjective]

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
theorem markedLinePoint_mem_pointedLineIncidence (x : markedLineSpace ℂ (n + 1)) :
    markedLinePoint x ∈ pointedLineIncidence n (Fin 3) := by
  obtain ⟨x, hx⟩ := x
  induction x using Projectivization.ind with | h v hv =>
  intro l
  have h := congrFun (homeomorphProjectivization_comp_markedLinePoint_snd_mk hv hx) l
  simp only [comp_apply] at h
  rw [h, markedLinePoint_fst, coe_markedLinePlane_mk hv hx, submodule_map]
  exact LinearMap.map_le_range

/-- **A three-pointed line is determined by its point in the incidence correspondence**, indeed
by its three marked points (`TauCeti.injOn_markedLineEval`). -/
theorem markedLinePoint_injective : Injective (markedLinePoint (n := n)) := by
  intro x y h
  refine Subtype.ext (injOn_markedLineEval x.property y.property ?_)
  have h' (i : Fin 3) := congrArg (fun y ↦ homeomorphProjectivization (n + 1) (y.2 i)) h
  have h₀ := h' 0
  have h₁ := h' 1
  have h₂ := h' 2
  simp only [homeomorphProjectivization_markedLinePoint_snd_zero,
    homeomorphProjectivization_markedLinePoint_snd_one,
    homeomorphProjectivization_markedLinePoint_snd_two] at h₀ h₁ h₂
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
    refine ⟨markedLinePoint_mem_pointedLineIncidence _, ?_⟩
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
  refine (closure_minimal (range_subset_iff.2 markedLinePoint_mem_pointedLineIncidence)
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
  ext y
  refine ⟨fun ⟨hy, h₀, h₁, h₂⟩ ↦ ?_, ?_⟩
  · -- The three points are pairwise distinct, so `y` comes from a three-pointed line.
    have hinj : Injective y.2 := Injective.of_comp (f := homeomorphProjectivization (n + 1))
      (injective_of_mem_ker_of_ne hpq hp hq (P := homeomorphProjectivization (n + 1) ∘ y.2) h₀ h₁
        h₂)
    obtain ⟨x, rfl⟩ : y ∈ range markedLinePoint := by
      rw [range_markedLinePoint]
      exact ⟨hy, hinj⟩
    simp only [homeomorphProjectivization_markedLinePoint_snd_zero,
      homeomorphProjectivization_markedLinePoint_snd_one,
      homeomorphProjectivization_markedLinePoint_snd_two] at h₀ h₁ h₂
    exact ⟨x, ⟨h₀, h₁, h₂⟩, rfl⟩
  · rintro ⟨x, ⟨h₀, h₁, h₂⟩, rfl⟩
    simp only [mem_ofPred_eq, homeomorphProjectivization_markedLinePoint_snd_zero,
      homeomorphProjectivization_markedLinePoint_snd_one,
      homeomorphProjectivization_markedLinePoint_snd_two]
    exact ⟨markedLinePoint_mem_pointedLineIncidence x, h₀, h₁, h₂⟩

/-- **The point of the incidence correspondence over `H × {p} × {q}`.** Let `H = ℙ(ker φ)` be a
hyperplane and `p ≠ q` two points off `H`. A point of the incidence correspondence whose first
point lies on `H`, whose second is `p` and whose third is `q` is the point of the line through `p`
and `q` marked at its point on `H`: the three-pointed line with homogeneous coordinates `v₀`, where
`TauCeti.markedLineCoords` sends `v₀` to `TauCeti.markedLine φ p.rep q.rep`. -/
theorem exists_eq_markedLinePoint_of_mem_pointedLineIncidence
    {φ : Module.Dual ℂ (Fin (n + 2) → ℂ)} {p q : ℙ ℂ (Fin (n + 2) → ℂ)} (hpq : p ≠ q)
    (hp : p ∉ (LinearMap.ker φ).projectivization) (hq : q ∉ (LinearMap.ker φ).projectivization)
    {y : finiteGrassmannian ℂ 2 (n + 2) × (Fin 3 → ComplexProjectiveSpace (n + 1))}
    (hy : y ∈ pointedLineIncidence n (Fin 3))
    (h₀ : homeomorphProjectivization (n + 1) (y.2 0) ∈ (LinearMap.ker φ).projectivization)
    (h₁ : homeomorphProjectivization (n + 1) (y.2 1) = p)
    (h₂ : homeomorphProjectivization (n + 1) (y.2 2) = q) :
    ∃ (v₀ : Fin (2 * (n + 1) + 1 + 1) → ℂ) (hv₀ : v₀ ≠ 0)
      (_ : markedLineCoords ℂ (n + 1) v₀ = markedLine φ p.rep q.rep)
      (hx₀ : Projectivization.mk ℂ v₀ hv₀ ∈ markedLineSpace ℂ (n + 1)),
      y = markedLinePoint ⟨_, hx₀⟩ := by
  have hv₀ : (markedLineCoords ℂ (n + 1)).symm (markedLine φ p.rep q.rep) ≠ 0 :=
    (LinearEquiv.map_ne_zero_iff _).2
      (LinearMap.ne_zero_of_injective (markedLine_rep_injective hpq hp hq))
  have hS := markedLineSpace_inter_preimage_markedLineEval hpq hp hq hv₀
    (LinearEquiv.apply_symm_apply _ _)
  obtain ⟨x, hx, rfl⟩ := (pointedLineIncidence_inter_eq_image (n := n) hpq hp hq).le
    ⟨hy, h₀, h₁, h₂⟩
  have hx₀ : x.val = _ := mem_singleton_iff.1 (hS.le ⟨x.property, hx⟩)
  exact ⟨_, hv₀, LinearEquiv.apply_symm_apply _ _, hx₀ ▸ x.property,
    congrArg markedLinePoint (Subtype.ext hx₀)⟩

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
  obtain ⟨hx₀, hev₀⟩ := hS.ge (mem_singleton _)
  refine ⟨markedLinePoint ⟨_, hx₀⟩, ?_, fun y ⟨hy, h₀, h₁, h₂⟩ ↦ ?_⟩
  · simpa only [mem_ofPred_eq] using
      hset.ge (mem_image_of_mem markedLinePoint (x := ⟨_, hx₀⟩) hev₀)
  · obtain ⟨v₀, -, hv₀', -, rfl⟩ :=
      exists_eq_markedLinePoint_of_mem_pointedLineIncidence hpq hp hq hy h₀ h₁ h₂
    obtain rfl := (markedLineCoords ℂ (n + 1)).eq_symm_apply.2 hv₀'
    rfl

/-- **A three-pointed line depends continuously on its point of the incidence correspondence**:
the map `TauCeti.ComplexProjectiveSpace.markedLinePoint` from the space of three-pointed lines is
a topological embedding. Its three points, read in `ℙ ℂ (Fin (n + 2) → ℂ)`, are the evaluation at
the marked points, which is an embedding (`TauCeti.isEmbedding_domRestrict_markedLineEval`). -/
theorem isEmbedding_markedLinePoint : IsEmbedding (markedLinePoint (n := n)) := by
  set e := homeomorphProjectivization (n + 1)
  set g : finiteGrassmannian ℂ 2 (n + 2) × (Fin 3 → ComplexProjectiveSpace (n + 1)) →
      ℙ ℂ (Fin (n + 2) → ℂ) × ℙ ℂ (Fin (n + 2) → ℂ) × ℙ ℂ (Fin (n + 2) → ℂ) :=
    fun y ↦ (e (y.2 0), e (y.2 1), e (y.2 2))
  have hg : Continuous g := by
    have h (i : Fin 3) : Continuous fun y : finiteGrassmannian ℂ 2 (n + 2) ×
        (Fin 3 → ComplexProjectiveSpace (n + 1)) ↦ e (y.2 i) :=
      e.continuous.comp ((continuous_apply i).comp continuous_snd)
    exact (h 0).prodMk ((h 1).prodMk (h 2))
  have hgf : g ∘ markedLinePoint =
      (markedLineSpace ℂ (n + 1)).domRestrict (markedLineEval ℂ (n + 1)) := by
    funext x
    simp [g, e]
  refine ⟨IsInducing.of_comp continuous_markedLinePoint hg ?_, markedLinePoint_injective⟩
  rw [hgf]
  exact isEmbedding_domRestrict_markedLineEval.isInducing

/-- **The three-pointed lines are an open subspace of the incidence correspondence.** The map from
the space of three-pointed lines into the incidence correspondence is an open embedding: it is a
homeomorphism onto the open subset of points whose three points are pairwise distinct
(`TauCeti.ComplexProjectiveSpace.range_markedLinePoint`). So near such a point, in particular near
the one point that the evaluation sends to `H × {p} × {q}`
(`TauCeti.ComplexProjectiveSpace.existsUnique_mem_pointedLineIncidence`), the compact incidence
correspondence is the open subset `TauCeti.markedLineSpace ℂ (n + 1)` of a complex projective
space, on which the evaluation is `TauCeti.markedLineEval`. -/
theorem isOpenEmbedding_codRestrict_markedLinePoint :
    IsOpenEmbedding (codRestrict markedLinePoint (pointedLineIncidence n (Fin 3))
      markedLinePoint_mem_pointedLineIncidence) := by
  refine ⟨isEmbedding_markedLinePoint.codRestrict _ _, ?_⟩
  -- In the incidence correspondence, the condition is that the three points are distinct.
  have h : Subtype.val ⁻¹' {y | y ∈ pointedLineIncidence n (Fin 3) ∧ Injective y.2} =
      (fun y : pointedLineIncidence n (Fin 3) ↦ y.val.2) ⁻¹' {t | Injective t} := by
    ext y
    exact and_iff_right y.property
  rw [range_codRestrict, range_markedLinePoint, h]
  exact TauCeti.isOpen_setOf_injective.preimage (continuous_snd.comp continuous_subtypeVal)

/-! ### The evaluation of the incidence correspondence -/

/-- **The evaluation at the point labelled `l`** of the pointed line incidence correspondence of
`CPⁿ⁺¹`, read in `ℙⁿ⁺¹ = ℙ ℂ (Fin (n + 2) → ℂ)` through
`TauCeti.ComplexProjectiveSpace.homeomorphProjectivization`. -/
noncomputable def pointedLineIncidenceEvalAt {L : Type*} (l : L) :
    C(pointedLineIncidence n L, ℙ ℂ (Fin (n + 2) → ℂ)) where
  toFun y := homeomorphProjectivization (n + 1) (y.val.2 l)
  continuous_toFun := (homeomorphProjectivization (n + 1)).continuous.comp
    ((continuous_apply l).comp (continuous_snd.comp continuous_subtypeVal))

/-- The evaluation at `l` sends `(W, x)` to the point `x l`. -/
@[simp]
theorem pointedLineIncidenceEvalAt_apply {L : Type*} (l : L) (y : pointedLineIncidence n L) :
    pointedLineIncidenceEvalAt l y = homeomorphProjectivization (n + 1) (y.val.2 l) :=
  (rfl)

variable (n) in
/-- **The evaluation of the pointed line incidence correspondence** at its three points: a point
`(W, x)` goes to `(x 0, x 1, x 2)`, read in `ℙ ℂ (Fin (n + 2) → ℂ)` through the biholomorphism
`TauCeti.ComplexProjectiveSpace.homeomorphProjectivization`
(`TauCeti.ComplexProjectiveSpace.diffeomorphProjectivization`). On the three-pointed lines it is
the evaluation `TauCeti.markedLineEval` at their marked points
(`TauCeti.ComplexProjectiveSpace.pointedLineIncidenceEval_markedLinePoint`). -/
noncomputable def pointedLineIncidenceEval (y : pointedLineIncidence n (Fin 3)) :
    ℙ ℂ (Fin (n + 2) → ℂ) × ℙ ℂ (Fin (n + 2) → ℂ) × ℙ ℂ (Fin (n + 2) → ℂ) :=
  (pointedLineIncidenceEvalAt 0 y, pointedLineIncidenceEvalAt 1 y, pointedLineIncidenceEvalAt 2 y)

/-- The evaluation at the three points is the family of the evaluations at each of them. -/
theorem pointedLineIncidenceEval_apply (y : pointedLineIncidence n (Fin 3)) :
    pointedLineIncidenceEval n y =
      (pointedLineIncidenceEvalAt 0 y, pointedLineIncidenceEvalAt 1 y,
        pointedLineIncidenceEvalAt 2 y) :=
  (rfl)

/-- On a three-pointed line, the evaluation of the incidence correspondence is the evaluation at
its marked points. -/
@[simp]
theorem pointedLineIncidenceEval_markedLinePoint (x : markedLineSpace ℂ (n + 1)) :
    pointedLineIncidenceEval n ⟨markedLinePoint x, markedLinePoint_mem_pointedLineIncidence x⟩ =
      markedLineEval ℂ (n + 1) x := by
  simp [pointedLineIncidenceEval_apply]

end MarkedLine

end TauCeti.ComplexProjectiveSpace
