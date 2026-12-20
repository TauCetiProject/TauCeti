/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Line.Embedding
public import TauCeti.Geometry.Symplectic.JHolomorphic.PointConfigurationCount
public import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Genus
import TauCeti.AlgebraicTopology.Cellular.ComplexProjective.Orientation
import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Line.Homotopic
import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Line.Normal
import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Coincidence
import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Positivity

/-!
# Lines of complex projective space as embedded pseudoholomorphic curves

The line `[x] ↦ [A x]` of an injective linear map `A : ℂ² → ℂⁿ⁺²` is a pseudoholomorphic embedding
of the Riemann sphere into `CPⁿ⁺¹` (`TauCeti.ComplexProjectiveSpace.lineEmbedding`). This file makes
it an embedded pseudoholomorphic curve (`TauCeti.ComplexProjectiveSpace.lineCurve`), the form in
which curves enter Taubes's count of configurations of embedded curves
(`TauCeti.embeddedCurveConfigurations`). All lines have the same class, the line class
(`TauCeti.ComplexProjectiveSpace.homologyClass_lineCurve`).

On `CP²` this identifies the configurations counted in the line class through two points. A line
of `CP²` has normal Chern number `1`
(`TauCeti.ComplexProjectiveSpace.normalChernNumber_lineCurve`), so the line class has
self-intersection `±1` for every orientation of `CP²`
(`TauCeti.ComplexProjectiveSpace.intersectionForm_homologyClass_lineCurve_self_eq_or_eq_neg`). By
positivity of intersections, the intersection numbers of a line `L` with the embedded curves other
than `L` have one sign, and bound the number of points they share with `L`
(`TauCeti.EmbeddedPseudoholomorphicCurve.`
`exists_forall_ncard_range_inter_range_le_mul_intersectionForm_homologyClass`). For a
configuration in the line class whose components all differ from `L`, these intersection numbers
add up to the self-intersection of the line class, so the components meet `L` in at most one point
altogether. Hence, if the components of a configuration in the line class pass through two
distinct points `p` and `q`:

* the line `L` through `p` and `q` is a component;
* no other component `S` occurs: a line through a point of `S` and a point of `L` would meet two
  components without being one;
* the multiplicity of `L` is one, since the self-intersection of the line class is nonzero.

So the only configuration in the line class through two distinct points is the line through them,
with multiplicity one
(`TauCeti.ComplexProjectiveSpace.pointConfigurations_homologyClass_lineCurve`), and an embedded
curve in the line class through two points of a line is that line
(`TauCeti.ComplexProjectiveSpace.range_eq_range_line_of_homologyClass_eq`). With the sign `1` of the
line (`TauCeti.ComplexProjectiveSpace.normalIncidenceSign_lineEmbedding_eq_one`), this is the
classical count of one line through two points of the plane.

## Main definitions

* `TauCeti.ComplexProjectiveSpace.lineCurve`: the line of an injective linear map, as an embedded
  pseudoholomorphic curve of `CPⁿ⁺¹`.

## Main results

* `TauCeti.ComplexProjectiveSpace.homologyClass_lineCurve`: all lines have the same class.
* `TauCeti.ComplexProjectiveSpace.intersectionForm_homologyClass_lineCurve_self_eq_or_eq_neg`: the
  line class of `CP²` has self-intersection `±1`.
* `TauCeti.ComplexProjectiveSpace.pointConfigurations_homologyClass_lineCurve`: the configurations
  in the line class of `CP²` through two distinct points of a line are that line, with
  multiplicity one.
* `TauCeti.ComplexProjectiveSpace.range_eq_range_line_of_homologyClass_eq`: an embedded curve in
  the line class of `CP²` through two points of a line is that line.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  44 (1996), 818–893 (the count of configurations through points).
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition, AMS
  Colloquium Publications 52, 2012, Section 2.6 (positivity of intersections) and Example 1.3.4
  (the lines of projective space).
-/

public section

noncomputable section

open Function Module Set TauCeti.SmoothAlmostComplexStructure
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti.ComplexProjectiveSpace

section ProjectiveSpace

variable {n : ℕ} {A B : (Fin 2 → ℂ) →ₗ[ℂ] Fin (n + 2) → ℂ}

-- The body is exposed so that the parametrizing surface of the curve is, by definition, the
-- Riemann sphere `OnePoint ℂ`: statements comparing it with the line need this to typecheck.
variable (A) in
/-- **The line of an injective linear map** `A : ℂ² → ℂⁿ⁺²`, `[x] ↦ [A x]`, as an embedded
pseudoholomorphic curve of `CPⁿ⁺¹`, parametrized by the Riemann sphere. -/
@[expose] def lineCurve (hA : Injective A) :
    EmbeddedPseudoholomorphicCurve
      (ofComplexManifold (Fin (n + 1) → ℂ) (ComplexProjectiveSpace (n + 1))) where
  carrier := OnePoint ℂ
  toFun := line A hA
  isImmersion := (isSmoothEmbedding_line_real hA le_rfl).isImmersion
  injective := line_injective hA
  isPseudoholomorphic := isPseudoholomorphic_ofComplexManifold_iff.2 (mdifferentiable_line hA)

/-- The parametrization of the curve of a line is the line. -/
@[simp]
theorem lineCurve_toFun (hA : Injective A) :
    (lineCurve A hA).toFun = (line A hA : OnePoint ℂ → ComplexProjectiveSpace (n + 1)) :=
  (rfl)

/-- The parametrization of the curve of a line, as a continuous map, is the line. -/
theorem lineCurve_toContinuousMap (hA : Injective A) :
    ((lineCurve A hA).toContinuousMap : C(OnePoint ℂ, ComplexProjectiveSpace (n + 1))) =
      line A hA :=
  ContinuousMap.ext fun x ↦ congrFun (EmbeddedPseudoholomorphicCurve.coe_toContinuousMap _) x

/-- The smooth embedding of the curve of a line is the line embedding. -/
theorem lineCurve_toSmoothEmbedding (hA : Injective A) :
    ((lineCurve A hA).toSmoothEmbedding : SmoothEmbedding 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (n + 1) → ℂ) ∞
      (OnePoint ℂ) (ComplexProjectiveSpace (n + 1))) = lineEmbedding A hA ∞ (by simp) :=
  SmoothEmbedding.ext fun x ↦
    (congrFun (EmbeddedPseudoholomorphicCurve.coe_toSmoothEmbedding _) x).trans
      (congrFun (coe_lineEmbedding hA ∞ _) x).symm

/-- **All lines have the same class**: the curves of any two lines of `CPⁿ⁺¹` have the same class
in `H₂(CPⁿ⁺¹; ℤ)`, the line class. -/
theorem homologyClass_lineCurve (hA : Injective A) (hB : Injective B) :
    (lineCurve A hA).homologyClass = (lineCurve B hB).homologyClass := by
  rw [EmbeddedPseudoholomorphicCurve.homologyClass_def,
    EmbeddedPseudoholomorphicCurve.homologyClass_def, lineCurve_toContinuousMap,
    lineCurve_toContinuousMap]
  exact mapFundamentalClass_eq_of_eq_map hA hB (u := line A hA) (w := line B hB)
    (homeomorphProjectivization_line hA) (homeomorphProjectivization_line hB)

/-- The points of a line of `CPⁿ⁺¹` form an embedded pseudoholomorphic image. -/
theorem isEmbeddedPseudoholomorphicImage_range_line (hA : Injective A) :
    IsEmbeddedPseudoholomorphicImage
      (ofComplexManifold (Fin (n + 1) → ℂ) (ComplexProjectiveSpace (n + 1))) (range (line A hA)) :=
  (lineCurve A hA).isEmbeddedPseudoholomorphicImage

/-- **The image of every line is in the line class**: the class of the image of a line of
`CPⁿ⁺¹`, as an embedded pseudoholomorphic image, is the class of the curve of any line. -/
theorem embeddedCurveClass_range_line (hA : Injective A) (hB : Injective B) :
    embeddedCurveClass (ofComplexManifold (Fin (n + 1) → ℂ) (ComplexProjectiveSpace (n + 1)))
      (range (line B hB)) = (lineCurve A hA).homologyClass :=
  (embeddedCurveClass_range (lineCurve B hB)).trans (homologyClass_lineCurve hB hA)

end ProjectiveSpace

section ProjectivePlane

variable {A B : (Fin 2 → ℂ) →ₗ[ℂ] Fin 3 → ℂ}

/-- The almost complex structure of `CP²`. -/
local notation "J₂" => ofComplexManifold (Fin 2 → ℂ) (ComplexProjectiveSpace 2)

/-- **The normal Chern number of a line of `CP²` is `1`**: the complex normal bundle of the curve
of a line has first Chern number `1`
(`TauCeti.ComplexProjectiveSpace.`
`evalFundamentalClass_firstChernClass_normalComplexStructure_lineEmbedding`). -/
theorem normalChernNumber_lineCurve (hA : Injective A) (hE : finrank ℝ (Fin 2 → ℂ) = 4) :
    (lineCurve A hA).normalChernNumber hE = 1 := by
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hdim : finrank ℝ ℂ = finrank ℝ (Fin 2 → ℂ) - finrank ℝ ℂ := by simp [hE]
  have : Fact (finrank ℝ ℂ = 2 * finrank ℂ ℂ) := ⟨by simp⟩
  rw [EmbeddedPseudoholomorphicCurve.normalChernNumber_def]
  -- The smooth embedding of the curve is the line embedding only propositionally, so the normal
  -- Chern number of the line embedding is transported along that equality.
  have key : ∀ f : SmoothEmbedding 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin 2 → ℂ) ∞ (OnePoint ℂ)
      (ComplexProjectiveSpace 2), f = lineEmbedding A hA ∞ hn →
      ∀ hJ : ∀ x, MapsTo (J₂ (f x)) (f.isImmersion.tangentRange x hn)
        (f.isImmersion.tangentRange x hn),
      letI := f.normalSpaceFiberBundle (P := ℂ) hn hdim
      letI := f.normalSpaceVectorBundle (P := ℂ) hn hdim
      ((complexHomologicalOrientation (OnePoint ℂ)).evalFundamentalClass
        Complex.finrank_real_complex (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id _)
        (firstChernClass ℂ (f.normalComplexStructure hn J₂ hdim hJ).Fiber)).down = 1 := by
    rintro f rfl _
    exact evalFundamentalClass_firstChernClass_normalComplexStructure_lineEmbedding hA hdim
  exact key _ (lineCurve_toSmoothEmbedding hA) _

/-- **The line class of `CP²` has self-intersection `±1`**, for every homological orientation of
`CP²`: the self-intersection of an embedded curve is its normal Chern number up to sign
(`TauCeti.EmbeddedPseudoholomorphicCurve.intersectionForm_homologyClass_self_eq_or_eq_neg`), and
that of a line is `1`. -/
theorem intersectionForm_homologyClass_lineCurve_self_eq_or_eq_neg
    (o : HomologicalOrientation (ComplexProjectiveSpace 2) (Fin 2 → ℂ) 4)
    (hE : finrank ℝ (Fin 2 → ℂ) = 4) (hA : Injective A) :
    o.intersectionForm hE rfl (lineCurve A hA).homologyClass (lineCurve A hA).homologyClass = 1 ∨
      o.intersectionForm hE rfl (lineCurve A hA).homologyClass
        (lineCurve A hA).homologyClass = -1 := by
  rcases (lineCurve A hA).intersectionForm_homologyClass_self_eq_or_eq_neg o hE with h | h <;>
    simp [h, normalChernNumber_lineCurve hA hE]

/-- The weighted number of points that a line `L` of `CP²` shares with the components of a
configuration in the line class, none of which is `L`, is at most one: by positivity of
intersections these numbers are bounded by the intersection numbers with `L`, which add up to the
self-intersection `±1` of the line class. -/
private theorem sum_mul_ncard_inter_le_one (hA : Injective A) (hB : Injective B)
    {l : Set (ComplexProjectiveSpace 2) →₀ ℕ}
    (hl : l ∈ embeddedCurveConfigurations J₂ (lineCurve A hA).homologyClass)
    (hBl : range (line B hB) ∉ l.support) :
    ∑ T ∈ l.support, (l T : ℤ) * (range (line B hB) ∩ T).ncard ≤ 1 := by
  obtain ⟨o⟩ := nonempty_homologicalOrientation 2
  have hE : finrank ℝ (Fin 2 → ℂ) = 4 := by rw [finrank_real_of_complex, Module.finrank_fin_fun]
  obtain ⟨ε, hε, hD⟩ :=
    (lineCurve B hB).exists_forall_ncard_range_inter_range_le_mul_intersectionForm_homologyClass
      o hE
  rw [embeddedCurveConfigurations_def, mem_compatibleConfigurations] at hl
  obtain ⟨hsupp, -, hcls⟩ := hl
  set Q := o.intersectionForm hE rfl (lineCurve B hB).homologyClass
  -- Each component meets the line in at most `ε` times its intersection number with the line.
  have hle (T) (hT : T ∈ l.support) :
      ((range (line B hB) ∩ T).ncard : ℤ) ≤ ε * Q (embeddedCurveClass J₂ T) := by
    obtain ⟨D, rfl⟩ := isEmbeddedPseudoholomorphicImage_iff.1 (hsupp hT)
    rw [embeddedCurveClass_range]
    exact hD D fun h ↦ hBl (h ▸ hT)
  -- These intersection numbers add up to the self-intersection of the line class.
  have hsum : ∑ T ∈ l.support, (l T : ℤ) * Q (embeddedCurveClass J₂ T) =
      Q (lineCurve B hB).homologyClass := by
    rw [homologyClass_lineCurve hB hA, ← hcls, Finsupp.linearCombination_apply, Finsupp.sum,
      map_sum]
    simp
  calc ∑ T ∈ l.support, (l T : ℤ) * (range (line B hB) ∩ T).ncard
      ≤ ∑ T ∈ l.support, (l T : ℤ) * (ε * Q (embeddedCurveClass J₂ T)) :=
        Finset.sum_le_sum fun T hT ↦ mul_le_mul_of_nonneg_left (hle T hT) (by positivity)
    _ = ε * Q (lineCurve B hB).homologyClass := by
        rw [← hsum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun T _ ↦ mul_left_comm _ _ _
    _ ≤ 1 := by
        rcases intersectionForm_homologyClass_lineCurve_self_eq_or_eq_neg o hE hB with h | h <;>
          rcases hε with rfl | rfl <;> simp [Q, h]

/-- A line `L` of `CP²` that is not a component of a configuration in the line class shares at
most one point with the union of its components. -/
private theorem eq_of_mem_range_line_of_mem (hA : Injective A) (hB : Injective B)
    {l : Set (ComplexProjectiveSpace 2) →₀ ℕ}
    (hl : l ∈ embeddedCurveConfigurations J₂ (lineCurve A hA).homologyClass)
    (hBl : range (line B hB) ∉ l.support) {a b : ComplexProjectiveSpace 2}
    (ha : a ∈ range (line B hB)) (hb : b ∈ range (line B hB))
    {Ta Tb : Set (ComplexProjectiveSpace 2)}
    (hTa : Ta ∈ l.support) (hTb : Tb ∈ l.support) (haT : a ∈ Ta) (hbT : b ∈ Tb) : a = b := by
  by_contra hab
  have hsum := sum_mul_ncard_inter_le_one hA hB hl hBl
  rw [embeddedCurveConfigurations_def, mem_compatibleConfigurations] at hl
  -- The line meets each component in finitely many points.
  have hfin (T) (hT : T ∈ l.support) : (range (line B hB) ∩ T).Finite := by
    obtain ⟨D, rfl⟩ := isEmbeddedPseudoholomorphicImage_iff.1 (hl.1 hT)
    exact ((lineCurve B hB).finite_inter_range_or_range_eq D).resolve_right fun h ↦ hBl (h ▸ hT)
  have hw (T) (hT : T ∈ l.support) : (1 : ℤ) ≤ l T := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hT)
  have hnn (T) (_ : T ∈ l.support) : (0 : ℤ) ≤ l T * (range (line B hB) ∩ T).ncard := by
    positivity
  have hpos (T) (hT : T ∈ l.support) (x) (hx : x ∈ range (line B hB) ∩ T) :
      (1 : ℤ) ≤ l T * (range (line B hB) ∩ T).ncard := by
    have : (1 : ℤ) ≤ (range (line B hB) ∩ T).ncard := by
      exact_mod_cast (ncard_pos (hfin T hT)).2 ⟨x, hx⟩
    nlinarith [hw T hT]
  by_cases hT : Ta = Tb
  · subst hT
    -- Both points lie on one component, which therefore meets the line twice.
    have h2 : (2 : ℤ) ≤ (range (line B hB) ∩ Ta).ncard := by
      exact_mod_cast (ncard_pair hab).symm.le.trans
        (ncard_le_ncard (insert_subset (mem_inter ha haT)
          (singleton_subset_iff.2 (mem_inter hb hbT))) (hfin Ta hTa))
    have := Finset.single_le_sum hnn hTa
    nlinarith [hw Ta hTa]
  · -- The two points lie on two distinct components, each meeting the line.
    have := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.insert_subset hTa (Finset.singleton_subset_iff.2 hTb)) fun T hT _ ↦ hnn T hT
    rw [Finset.sum_pair hT] at this
    linarith [hpos Ta hTa a (mem_inter ha haT), hpos Tb hTb b (mem_inter hb hbT)]

/-- A configuration in the line class of `CP²` with a line `L` as a component has no other
component: a line through a point of another component and a point of `L` would meet two
components without being one. -/
private theorem eq_range_line_of_mem_support (hA : Injective A)
    {l : Set (ComplexProjectiveSpace 2) →₀ ℕ}
    (hl : l ∈ embeddedCurveConfigurations J₂ (lineCurve A hA).homologyClass)
    (hL : range (line A hA) ∈ l.support) {z : ComplexProjectiveSpace 2}
    (hz : z ∈ range (line A hA)) {S : Set (ComplexProjectiveSpace 2)} (hS : S ∈ l.support) :
    S = range (line A hA) := by
  have hl' := hl
  rw [embeddedCurveConfigurations_def, mem_compatibleConfigurations] at hl'
  by_contra hSL
  obtain ⟨D, rfl⟩ := isEmbeddedPseudoholomorphicImage_iff.1 (hl'.1 hS)
  obtain ⟨y⟩ := D.connectedSpace.toNonempty
  have hdisj : Disjoint (range D.toFun) (range (line A hA)) := hl'.2.1 hS hL hSL
  have hyz : D.toFun y ≠ z := fun h ↦ hdisj.ne_of_mem (mem_range_self y) hz h
  -- The line through `D y` and `z` is not a component, since it meets `L` without being `L`.
  obtain ⟨B, hB, hyB, hzB⟩ := exists_mem_range_line hyz
  have hBl : range (line B hB) ∉ l.support := by
    intro hBl
    have hBL : range (line B hB) ≠ range (line A hA) := fun h ↦
      hdisj.ne_of_mem (mem_range_self y) (h ▸ hyB) rfl
    exact (hl'.2.1 hBl hL hBL).ne_of_mem hzB hz rfl
  exact hyz (eq_of_mem_range_line_of_mem hA hB hl hBl hyB hzB hS hL (mem_range_self y) hz)

open Classical in
/-- **The configurations in the line class of `CP²` through two points.** Let `x` be points of
`CP²`, at least two of them distinct, lying on the line of an injective linear map
`A : ℂ² → ℂ³`. The configurations of embedded pseudoholomorphic curves in the line class whose
components pass through all the points consist of that line alone, with multiplicity one. So the
count of curves in the line class through two distinct points has a single configuration: the line
through them, which is counted with sign `1`
(`TauCeti.ComplexProjectiveSpace.normalIncidenceSign_lineEmbedding_eq_one`). -/
theorem pointConfigurations_homologyClass_lineCurve (hA : Injective A) {P : Type*} [Fintype P]
    {x : P → ComplexProjectiveSpace 2} (hx : ∃ i j, x i ≠ x j)
    (hxA : ∀ i, x i ∈ range (line A hA)) :
    pointConfigurations Disjoint (embeddedCurveClass J₂)
        (fun S ↦ Finset.univ.filter (x · ∈ S)) {S | IsEmbeddedPseudoholomorphicImage J₂ S}
        (lineCurve A hA).homologyClass =
      {Finsupp.single (range (line A hA)) 1} := by
  ext l
  simp only [mem_singleton_iff, mem_pointConfigurations, Finset.mem_filter, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨hl, hcov⟩
    have hl' : l ∈ embeddedCurveConfigurations J₂ (lineCurve A hA).homologyClass := by
      rwa [embeddedCurveConfigurations_def]
    rw [mem_compatibleConfigurations] at hl
    obtain ⟨i, j, hij⟩ := hx
    -- The line through the points is a component.
    have hL : range (line A hA) ∈ l.support := by
      by_contra hL
      obtain ⟨Ti, hTi, hxi⟩ := hcov i
      obtain ⟨Tj, hTj, hxj⟩ := hcov j
      exact hij (eq_of_mem_range_line_of_mem hA hA hl' hL (hxA i) (hxA j) hTi hTj hxi hxj)
    -- Every component is that line.
    have hsub : l.support ⊆ {range (line A hA)} := fun S hS ↦
      Finset.mem_singleton.2 (eq_range_line_of_mem_support hA hl' hL (hxA i) hS)
    refine Finsupp.eq_single_iff.2 ⟨hsub, ?_⟩
    -- The multiplicity is one, since the line class has self-intersection `±1`.
    obtain ⟨o⟩ := nonempty_homologicalOrientation 2
    have hE : finrank ℝ (Fin 2 → ℂ) = 4 := by rw [finrank_real_of_complex, Module.finrank_fin_fun]
    have hcls := hl.2.2
    rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset l hsub _ (by simp),
      Finset.sum_singleton, embeddedCurveClass_range_line hA hA] at hcls
    have h := congrArg (o.intersectionForm hE rfl (lineCurve A hA).homologyClass) hcls
    rw [map_nsmul, nsmul_eq_mul] at h
    rcases intersectionForm_homologyClass_lineCurve_self_eq_or_eq_neg o hE hA with h' | h' <;>
      rw [h'] at h <;> omega
  · rintro rfl
    refine ⟨mem_compatibleConfigurations.2 ⟨?_, ?_, ?_⟩,
      fun i ↦ ⟨range (line A hA), by simp, hxA i⟩⟩
    · rw [Finsupp.support_single _ one_ne_zero, Finset.coe_singleton,
        singleton_subset_iff]
      exact isEmbeddedPseudoholomorphicImage_range_line hA
    · rw [Finsupp.support_single _ one_ne_zero, Finset.coe_singleton]
      exact pairwise_singleton _ _
    · rw [Finsupp.linearCombination_single, one_smul, embeddedCurveClass_range_line hA hA]

open Classical in
/-- **An embedded curve in the line class through two points of a line is that line.** Let `C`
be an embedded pseudoholomorphic curve of `CP²` in the line class, passing through two distinct
points `p` and `q` of the line of an injective linear map `A : ℂ² → ℂ³`. Then the image of `C` is
that line. -/
theorem range_eq_range_line_of_homologyClass_eq (C : EmbeddedPseudoholomorphicCurve J₂)
    (hA : Injective A) (hC : C.homologyClass = (lineCurve A hA).homologyClass)
    {p q : ComplexProjectiveSpace 2} (hpq : p ≠ q) (hp : p ∈ range C.toFun)
    (hq : q ∈ range C.toFun) (hpA : p ∈ range (line A hA)) (hqA : q ∈ range (line A hA)) :
    range C.toFun = range (line A hA) := by
  -- The image of `C` with multiplicity one is a configuration through `p` and `q`.
  have h := pointConfigurations_homologyClass_lineCurve hA (x := ![p, q]) ⟨0, 1, hpq⟩
    (Fin.forall_fin_two.2 ⟨hpA, hqA⟩)
  have hmem : Finsupp.single (range C.toFun) 1 ∈ pointConfigurations Disjoint
      (embeddedCurveClass J₂) (fun S ↦ Finset.univ.filter (![p, q] · ∈ S))
      {S | IsEmbeddedPseudoholomorphicImage J₂ S} (lineCurve A hA).homologyClass := by
    rw [mem_pointConfigurations, mem_compatibleConfigurations,
      Finsupp.support_single _ one_ne_zero, Finset.coe_singleton,
      Finsupp.linearCombination_single, one_smul, embeddedCurveClass_range]
    refine ⟨⟨singleton_subset_iff.2 C.isEmbeddedPseudoholomorphicImage, pairwise_singleton _ _,
      hC⟩, fun i ↦ ⟨range C.toFun, Finset.mem_singleton_self _, ?_⟩⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ i, ?_⟩
    fin_cases i
    · simpa using hp
    · simpa using hq
  rw [h, mem_singleton_iff] at hmem
  exact (Finsupp.single_left_inj one_ne_zero).1 hmem

end ProjectivePlane

end TauCeti.ComplexProjectiveSpace
