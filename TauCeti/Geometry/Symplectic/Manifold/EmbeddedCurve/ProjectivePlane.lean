/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Clutching
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Line.Embedding
public import TauCeti.Geometry.Symplectic.JHolomorphic.PointConfigurationCount
public import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Genus
import TauCeti.AlgebraicTopology.Cellular.ComplexProjective.Orientation
import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Line.Homotopic
import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Line.Normal
import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Symplectic
import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Positivity

/-!
# Embedded curves of `CP²` in the class of a line

Taubes's count `Gr_J(A)` of embedded pseudoholomorphic curves of a closed symplectic four-manifold
sums, over the configurations of disjoint embedded curves in the class `A` passing through
`d(A) / 2` generic points (`TauCeti.pointConfigurations`), the products of the weights of their
components (`TauCeti.pointConfigurationCount`). On `CP²` with its complex structure, the class `L`
of a line has `d(L) = L · L - κ · L = 1 + 3 = 4`, and the count through two distinct points `p` and
`q` sees exactly one curve: the line through `p` and `q`. This file proves that statement about the
configuration space of `CP²`, for the actual embedded curves.

* **Lines are embedded curves.** The line `[x] ↦ [A x]` of an injective linear map `A : ℂ² → ℂⁿ⁺²`
  is an embedded pseudoholomorphic curve of `CPⁿ⁺¹`
  (`TauCeti.ComplexProjectiveSpace.lineCurve`), and any two lines are homotopic, so every line has
  the line class `L` (`TauCeti.ComplexProjectiveSpace.lineHomologyClass`), the class of the
  coordinate line (`TauCeti.ComplexProjectiveSpace.homologyClass_lineCurve`). On `CP²` the normal
  bundle of a line has first Chern number
  `1` (`TauCeti.ComplexProjectiveSpace.normalChernNumber_lineCurve`), so `L · L = ±1` for every
  homological orientation of `CP²`
  (`TauCeti.ComplexProjectiveSpace.intersectionForm_lineHomologyClass_self_eq_one_or_eq_neg_one`).
* **The class of a line generates `H₂(CP²; ℤ)`.** The group `H₂(CP²; ℤ)` is cyclic
  (`TauCeti.ComplexProjectiveSpace.singularHomologyIso`), and a class of self-intersection `±1`
  generates it, so every class is a multiple of `L`
  (`TauCeti.ComplexProjectiveSpace.exists_eq_zsmul_lineHomologyClass`). The Fubini–Study
  form tames the complex structure, so the classes of embedded curves have positive area, and the
  class of every embedded curve is a positive multiple `d • L`
  (`TauCeti.ComplexProjectiveSpace.exists_pos_embeddedCurveClass_eq_nsmul`).
* **Configurations in the class of a line.** Hence a configuration in the class `L` is a single
  embedded curve of class `L`, with multiplicity one
  (`TauCeti.ComplexProjectiveSpace.mem_embeddedCurveConfigurations_lineHomologyClass_iff`).
* **Through two points.** An embedded curve of class `L` meeting a line in two distinct points is
  that line (`TauCeti.ComplexProjectiveSpace.eq_range_line_of_embeddedCurveClass_eq`): otherwise,
  by positivity of intersections, the two curves would meet in at most `|L · L| = 1` points
  (`TauCeti.EmbeddedPseudoholomorphicCurve.`
  `range_eq_of_abs_intersectionForm_homologyClass_le_one`).
  So the only configuration in the class `L` through points of a line, two of them distinct, is
  that line with multiplicity one
  (`TauCeti.ComplexProjectiveSpace.pointConfigurations_lineHomologyClass`), and the weighted
  count through the points is the weight of the line, whatever the weights
  (`TauCeti.ComplexProjectiveSpace.pointConfigurationCount_lineHomologyClass`,
  `TauCeti.ComplexProjectiveSpace.exists_pointConfigurationCount_lineHomologyClass_eq`).

This file does not define Taubes's count itself. Taubes weights an ordinary curve by its incidence
sign through the points, and for a line of `CP²` through two distinct points that sign is `1`
(`TauCeti.ComplexProjectiveSpace.normalIncidenceSign_lineEmbedding_eq_one`). So once the weight of
the line is its incidence sign, the weighted count above is `1`, not divided by the `2!` orderings
of the points.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  44 (1996), 818–893.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition, AMS
  Colloquium Publications 52, 2012, Section 2.6 (positivity of intersections) and Example 1.3.4
  (the lines of projective space).
-/

public section

noncomputable section

open Function Set Module TauCeti.SmoothAlmostComplexStructure
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti.ComplexProjectiveSpace

section Line

variable {n : ℕ} {A : (Fin 2 → ℂ) →ₗ[ℂ] Fin (n + 2) → ℂ}

/-- **A line of `CPⁿ⁺¹` as an embedded pseudoholomorphic curve.** The line `[x] ↦ [A x]` of an
injective linear map `A : ℂ² → ℂⁿ⁺²`, parametrized by the Riemann sphere, is an embedded
pseudoholomorphic curve for the complex structure of `CPⁿ⁺¹`. Its body is exposed so that its
parametrizing surface is seen to be the Riemann sphere. -/
@[expose] def lineCurve (hA : Injective A) :
    EmbeddedPseudoholomorphicCurve
      (ofComplexManifold (Fin (n + 1) → ℂ) (ComplexProjectiveSpace (n + 1))) where
  carrier := OnePoint ℂ
  toFun := ⇑(line A hA)
  isImmersion := (isSmoothEmbedding_line_real hA le_rfl).isImmersion
  injective := line_injective hA
  isPseudoholomorphic := by
    simpa using isPseudoholomorphic_lineEmbedding hA ∞ (by simp)

@[simp]
theorem lineCurve_toFun (hA : Injective A) : (lineCurve hA).toFun = ⇑(line A hA) :=
  (rfl)

/-- The image of a line is an embedded pseudoholomorphic image of `CPⁿ⁺¹`. -/
theorem isEmbeddedPseudoholomorphicImage_range_line (hA : Injective A) :
    IsEmbeddedPseudoholomorphicImage
      (ofComplexManifold (Fin (n + 1) → ℂ) (ComplexProjectiveSpace (n + 1))) (range (line A hA)) :=
  (lineCurve hA).isEmbeddedPseudoholomorphicImage

/-- The continuous map underlying a line, as an embedded curve, is the line. -/
@[simp]
theorem lineCurve_toContinuousMap (hA : Injective A) :
    (lineCurve hA).toContinuousMap = line A hA :=
  -- The parametrizing surface of `lineCurve hA` is the Riemann sphere by definition.
  ContinuousMap.ext fun _ ↦ by
    simp only [EmbeddedPseudoholomorphicCurve.coe_toContinuousMap, lineCurve_toFun]
    rfl

variable (n) in
/-- **The line class** `L ∈ H₂(CPⁿ⁺¹; ℤ)`: the image of the fundamental class of the Riemann
sphere, with its complex orientation, under the coordinate line
`TauCeti.ComplexProjectiveSpace.coordinateLine`. Every line has this class
(`TauCeti.ComplexProjectiveSpace.homologyClass_lineCurve`). -/
def lineHomologyClass : secondHomology (ComplexProjectiveSpace (n + 1)) :=
  (complexHomologicalOrientation (OnePoint ℂ)).mapFundamentalClass Complex.finrank_real_complex
    (coordinateLine n)

variable (n) in
/-- Unfolding `TauCeti.ComplexProjectiveSpace.lineHomologyClass`. -/
theorem lineHomologyClass_def :
    lineHomologyClass n = (complexHomologicalOrientation (OnePoint ℂ)).mapFundamentalClass
      Complex.finrank_real_complex (coordinateLine n) :=
  (rfl)

/-- **Every line of `CPⁿ⁺¹` has the line class**: it is homotopic to the coordinate line. -/
@[simp]
theorem homologyClass_lineCurve (hA : Injective A) :
    (lineCurve hA).homologyClass = lineHomologyClass n := by
  obtain ⟨B, hB, hcoord⟩ := exists_eq_map_coordinateLine (n := n)
  rw [EmbeddedPseudoholomorphicCurve.homologyClass_def, lineCurve_toContinuousMap,
    lineHomologyClass_def]
  exact mapFundamentalClass_eq_of_eq_map hA hB (homeomorphProjectivization_line hA) hcoord

/-- The class of the image of a line is the line class. -/
@[simp]
theorem embeddedCurveClass_range_line (hA : Injective A) :
    embeddedCurveClass (ofComplexManifold (Fin (n + 1) → ℂ) (ComplexProjectiveSpace (n + 1)))
      (range (line A hA)) = lineHomologyClass n :=
  (embeddedCurveClass_range (lineCurve hA)).trans (homologyClass_lineCurve hA)

end Line

section Plane

variable {A : (Fin 2 → ℂ) →ₗ[ℂ] Fin 3 → ℂ}

/-- The complex structure of `CP²`. -/
local notation "J₂" => ofComplexManifold (Fin 2 → ℂ) (ComplexProjectiveSpace 2)

/-- The complex line `ℂ` is the model fibre of the normal bundle of a curve. -/
local instance : Fact (finrank ℝ ℂ = 2 * finrank ℂ ℂ) := ⟨by simp⟩

/-- The first Chern number of the normal bundle of a smooth embedding of the Riemann sphere into
`CP²` which is a line is `1`, for any choice of the proofs entering the complex normal bundle. -/
private theorem evalFundamentalClass_firstChernClass_normalComplexStructure_of_coe_eq
    (hA : Injective A)
    (f : SmoothEmbedding 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin 2 → ℂ) ∞ (OnePoint ℂ) (ComplexProjectiveSpace 2))
    (hf : ⇑f = ⇑(line A hA)) (hn : (∞ : ℕ∞ω) ≠ 0)
    (hdim : finrank ℝ ℂ = finrank ℝ (Fin 2 → ℂ) - finrank ℝ ℂ)
    (hJ : ∀ x, MapsTo (J₂ (f x)) (f.isImmersion.tangentRange x hn)
      (f.isImmersion.tangentRange x hn)) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    ((complexHomologicalOrientation (OnePoint ℂ)).evalFundamentalClass Complex.finrank_real_complex
      (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id _)
      (firstChernClass ℂ (f.normalComplexStructure hn J₂ hdim hJ).Fiber)).down = 1 := by
  obtain rfl : f = lineEmbedding A hA ∞ (by simp) := SmoothEmbedding.ext fun x ↦ by simp [hf]
  exact evalFundamentalClass_firstChernClass_normalComplexStructure_lineEmbedding hA hdim

/-- **The normal bundle of a line of `CP²` has first Chern number `1`**, as an embedded
pseudoholomorphic curve. -/
theorem normalChernNumber_lineCurve (hA : Injective A) (hE : finrank ℝ (Fin 2 → ℂ) = 4) :
    (lineCurve hA).normalChernNumber hE = 1 := by
  rw [EmbeddedPseudoholomorphicCurve.normalChernNumber_def]
  exact evalFundamentalClass_firstChernClass_normalComplexStructure_of_coe_eq hA _
    (EmbeddedPseudoholomorphicCurve.coe_toSmoothEmbedding _) _ _ _

/-- **The self-intersection of the line class of `CP²` is `±1`**, for every homological
orientation of `CP²`: it is the normal Chern number `1` of a line up to the sign of the tube. -/
theorem intersectionForm_lineHomologyClass_self_eq_one_or_eq_neg_one
    (o : HomologicalOrientation (ComplexProjectiveSpace 2) (Fin 2 → ℂ) 4)
    (hE : finrank ℝ (Fin 2 → ℂ) = 4) :
    o.intersectionForm hE rfl (lineHomologyClass 1) (lineHomologyClass 1) = 1 ∨
      o.intersectionForm hE rfl (lineHomologyClass 1) (lineHomologyClass 1) = -1 := by
  obtain ⟨A, hA, -⟩ := exists_eq_map_coordinateLine (n := 1)
  simpa [normalChernNumber_lineCurve hA hE] using
    (lineCurve hA).intersectionForm_homologyClass_self_eq_or_eq_neg o hE

/-- **The line class generates `H₂(CP²; ℤ)`.** Every class of `H₂(CP²; ℤ)` is an integral
multiple of the line class: the group is cyclic, and the line class has self-intersection `±1`, so
it is a generator. -/
theorem exists_eq_zsmul_lineHomologyClass (x : secondHomology (ComplexProjectiveSpace 2)) :
    ∃ k : ℤ, x = k • lineHomologyClass 1 := by
  obtain ⟨o⟩ := nonempty_homologicalOrientation 2
  have hE : finrank ℝ (Fin 2 → ℂ) = 4 := by
    rw [finrank_real_of_complex, Module.finrank_fin_fun]
  let e : secondHomology (ComplexProjectiveSpace 2) ≃ₗ[ℤ] ℤ :=
    (singularHomologyIso (ModuleCat.of ℤ (ULift.{0} ℤ)) (n := 2) (i := 1)
      (by norm_num)).toLinearEquiv.trans ULift.moduleEquiv
  -- Every class is a multiple of the generator `e⁻¹ 1`.
  have hgen (y : secondHomology (ComplexProjectiveSpace 2)) : y = e y • e.symm 1 :=
    e.injective <| by
      rw [map_zsmul, LinearEquiv.apply_symm_apply, zsmul_eq_mul, Int.cast_id, mul_one]
  obtain ⟨k, hL⟩ : ∃ k : ℤ, lineHomologyClass 1 = k • e.symm 1 := ⟨_, hgen _⟩
  -- The self-intersection `k² (g · g)` of the line class is a unit, so `k = ±1`.
  have hunit : IsUnit (k * (k * o.intersectionForm hE rfl (e.symm 1) (e.symm 1))) := by
    have h := intersectionForm_lineHomologyClass_self_eq_one_or_eq_neg_one o hE
    simp only [hL, map_zsmul, LinearMap.smul_apply, zsmul_eq_mul, Int.cast_id] at h
    rcases h with h | h <;> rw [h] <;> simp
  have hk : k * k = 1 := by
    rcases Int.isUnit_iff.1 (isUnit_of_mul_isUnit_left hunit) with h | h <;> rw [h] <;> norm_num
  refine ⟨e x * k, ?_⟩
  conv_lhs => rw [hgen x]
  rw [hL, smul_smul, mul_assoc, hk, mul_one]

/-- The Fubini–Study form of `CP²`, as a closed two-form. -/
private def fubiniStudyClosedForm : closedForms 𝓘(ℝ, Fin 2 → ℂ) (ComplexProjectiveSpace 2) 2 :=
  ⟨fubiniStudyForm 2, (mem_closedForms _ _).2 (mextDeriv_fubiniStudyForm 2)⟩

/-- An additive area on `H₂(CP²; ℤ)` positive on the classes of all embedded curves, and so on
the line class. -/
private theorem exists_area :
    ∃ area : secondHomology (ComplexProjectiveSpace 2) →+ ℝ,
      (∀ S : Set (ComplexProjectiveSpace 2), IsEmbeddedPseudoholomorphicImage J₂ S →
        0 < area (embeddedCurveClass J₂ S)) ∧ 0 < area (lineHomologyClass 1) := by
  obtain ⟨area, -, h⟩ := exists_addMonoidHom_forall_pos_embeddedCurveClass
    (σ := fubiniStudyClosedForm) compatible_fubiniStudyForm.tames
  obtain ⟨A, hA, -⟩ := exists_eq_map_coordinateLine (n := 1)
  refine ⟨area, h, ?_⟩
  simpa using h _ (isEmbeddedPseudoholomorphicImage_range_line hA)

/-- **Embedded curves of `CP²` have positive degree.** The class of every embedded
pseudoholomorphic image of `CP²` is a positive multiple `d • L` of the line class. -/
theorem exists_pos_embeddedCurveClass_eq_nsmul {S : Set (ComplexProjectiveSpace 2)}
    (hS : IsEmbeddedPseudoholomorphicImage J₂ S) :
    ∃ d : ℕ, 0 < d ∧ embeddedCurveClass J₂ S = d • lineHomologyClass 1 := by
  obtain ⟨area, harea, hL⟩ := exists_area
  obtain ⟨k, hk⟩ := exists_eq_zsmul_lineHomologyClass (embeddedCurveClass J₂ S)
  have hS' := harea S hS
  rw [hk, map_zsmul, zsmul_eq_mul] at hS'
  have hk0 : 0 < k := by exact_mod_cast pos_of_mul_pos_left hS' hL.le
  refine ⟨k.toNat, by omega, ?_⟩
  rw [hk, ← natCast_zsmul, Int.toNat_of_nonneg hk0.le]

/-- A natural multiple `m • L` of the line class equals `L` only for `m = 1`. -/
private theorem eq_one_of_nsmul_lineHomologyClass {m : ℕ}
    (h : m • lineHomologyClass 1 = lineHomologyClass 1) : m = 1 := by
  obtain ⟨area, -, hL⟩ := exists_area
  have h' := congrArg area h
  rw [map_nsmul, nsmul_eq_mul] at h'
  exact_mod_cast (mul_eq_right₀ hL.ne').1 h'

/-- **The configurations of `CP²` in the line class.** A configuration of embedded
pseudoholomorphic curves of `CP²` in the line class is a single embedded image in that class,
with multiplicity one. -/
theorem mem_embeddedCurveConfigurations_lineHomologyClass_iff
    {l : Set (ComplexProjectiveSpace 2) →₀ ℕ} :
    l ∈ embeddedCurveConfigurations J₂ (lineHomologyClass 1) ↔
      ∃ S, IsEmbeddedPseudoholomorphicImage J₂ S ∧
        embeddedCurveClass J₂ S = lineHomologyClass 1 ∧ l = Finsupp.single S 1 := by
  refine ⟨fun hl ↦ ?_, ?_⟩
  · rw [mem_embeddedCurveConfigurations] at hl
    obtain ⟨himg, -, hsum⟩ := hl
    -- Each component is a positive multiple `d S • L` of the line class `L`.
    have hex (S : Set (ComplexProjectiveSpace 2)) : ∃ d : ℕ, S ∈ l.support →
        0 < d ∧ embeddedCurveClass J₂ S = d • lineHomologyClass 1 := by
      by_cases hS : S ∈ l.support
      · obtain ⟨d, hd⟩ := exists_pos_embeddedCurveClass_eq_nsmul (himg S hS)
        exact ⟨d, fun _ ↦ hd⟩
      · exact ⟨0, fun h ↦ absurd h hS⟩
    choose d hd using hex
    have hm : (∑ S ∈ l.support, l S * d S) • lineHomologyClass 1 = lineHomologyClass 1 := by
      conv_rhs => rw [← hsum]
      rw [Finset.sum_smul]
      exact Finset.sum_congr rfl fun S hS ↦ by rw [(hd S hS).2, mul_smul]
    have hone := eq_one_of_nsmul_lineHomologyClass hm
    -- A sum of positive integers over the support is `1`, so the support is a singleton.
    have hcard : l.support.card ≤ 1 := by
      have := Finset.card_nsmul_le_sum l.support (fun S ↦ l S * d S) (1 : ℕ)
        fun S hS ↦ Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (Finsupp.mem_support_iff.1 hS)
          (hd S hS).1.ne')
      simpa [hone] using this
    obtain ⟨S, hS⟩ : ∃ S, l.support = {S} := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hcard with h | h
      · rw [Finset.card_eq_zero.1 h, Finset.sum_empty] at hone
        exact absurd hone zero_ne_one
      · exact Finset.card_eq_one.1 h
    have hS₀ : S ∈ l.support := by simp [hS]
    have hlS : l S * d S = 1 := by simpa [hS] using hone
    refine ⟨S, himg S hS₀, ?_, ?_⟩
    · rw [(hd S hS₀).2, Nat.eq_one_of_mul_eq_one_left hlS, one_smul]
    · rw [(Finsupp.support_eq_singleton.1 hS).2, Nat.eq_one_of_mul_eq_one_right hlS]
  · rintro ⟨S, hS, hcls, rfl⟩
    exact (single_mem_embeddedCurveConfigurations_iff one_ne_zero).2 ⟨hS, by rw [one_smul, hcls]⟩

/-- **An embedded curve of `CP²` in the line class through two distinct points of a line is
that line.** By positivity of intersections, two embedded curves with distinct images would meet
in at most `|[C] · [L]| = |L · L| = 1` points. -/
theorem eq_range_line_of_embeddedCurveClass_eq (hA : Injective A)
    {S : Set (ComplexProjectiveSpace 2)} (hS : IsEmbeddedPseudoholomorphicImage J₂ S)
    (hcls : embeddedCurveClass J₂ S = lineHomologyClass 1)
    {p q : ComplexProjectiveSpace 2} (hpq : p ≠ q) (hpS : p ∈ S) (hqS : q ∈ S)
    (hpL : p ∈ range (line A hA)) (hqL : q ∈ range (line A hA)) :
    S = range (line A hA) := by
  obtain ⟨o⟩ := nonempty_homologicalOrientation 2
  have hE : finrank ℝ (Fin 2 → ℂ) = 4 := by
    rw [finrank_real_of_complex, Module.finrank_fin_fun]
  obtain ⟨C, rfl⟩ := isEmbeddedPseudoholomorphicImage_iff.1 hS
  rw [embeddedCurveClass_range] at hcls
  refine C.range_eq_of_abs_intersectionForm_homologyClass_le_one o hE (lineCurve hA) ?_ hpq
    ⟨hpS, hpL⟩ ⟨hqS, hqL⟩
  rw [hcls, homologyClass_lineCurve]
  rcases intersectionForm_lineHomologyClass_self_eq_one_or_eq_neg_one o hE with h | h <;>
    simp [h]

section Points

variable {P : Type*} {y : P → ComplexProjectiveSpace 2}
  {pts : Set (ComplexProjectiveSpace 2) → Finset P}

/-- **The configurations of `CP²` in the line class through two points.** Let the points `y i` of
`CP²` lie on the line of `A`, at least two of them distinct, and let `pts S` be the set of points
on `S`. The only configuration of embedded pseudoholomorphic curves in the line class whose images
pass through all the points is the line of `A`, with multiplicity one. -/
theorem pointConfigurations_lineHomologyClass (hA : Injective A)
    (hpts : ∀ S i, i ∈ pts S ↔ y i ∈ S) (hy : ∀ i, y i ∈ range (line A hA)) {i j : P}
    (hij : y i ≠ y j) :
    pointConfigurations Disjoint (embeddedCurveClass J₂) pts
        {S | IsEmbeddedPseudoholomorphicImage J₂ S} (lineHomologyClass 1) =
      {Finsupp.single (range (line A hA)) 1} := by
  ext l
  simp only [mem_pointConfigurations, ← embeddedCurveConfigurations_def,
    mem_embeddedCurveConfigurations_lineHomologyClass_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨⟨S, hS, hcls, hl⟩, hcov⟩ ↦ ?_, fun hl ↦ ⟨⟨_, ?_, ?_, hl⟩, fun k ↦ ?_⟩⟩
  · subst hl
    -- Every point lies on the single image `S`.
    have hmem (k : P) : y k ∈ S := by
      obtain ⟨c, hc, hk⟩ := hcov k
      rw [Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at hc
      exact (hpts _ _).1 (hc ▸ hk)
    rw [eq_range_line_of_embeddedCurveClass_eq hA hS hcls hij (hmem i) (hmem j) (hy i) (hy j)]
  · exact isEmbeddedPseudoholomorphicImage_range_line hA
  · exact embeddedCurveClass_range_line hA
  · refine ⟨range (line A hA), ?_, (hpts _ _).2 (hy k)⟩
    simp [hl]

/-- **The weighted count of `CP²` in the line class through two points.** With the points and
the incidence sets `pts` as in
`TauCeti.ComplexProjectiveSpace.pointConfigurations_lineHomologyClass`, the weighted count
through the points in the line class is the weight of the line of `A` with multiplicity one,
whatever the weights. -/
theorem pointConfigurationCount_lineHomologyClass {R : Type*} [CommSemiring R]
    (w : Set (ComplexProjectiveSpace 2) → ℕ → R) (hA : Injective A)
    (hpts : ∀ S i, i ∈ pts S ↔ y i ∈ S) (hy : ∀ i, y i ∈ range (line A hA)) {i j : P}
    (hij : y i ≠ y j) :
    pointConfigurationCount Disjoint (embeddedCurveClass J₂) pts w
        {S | IsEmbeddedPseudoholomorphicImage J₂ S} (lineHomologyClass 1) =
      w (range (line A hA)) 1 := by
  rw [pointConfigurationCount_def, pointConfigurations_lineHomologyClass hA hpts hy hij,
    finsum_mem_singleton]
  simp [Finsupp.prod]

/-- **The weighted count of `CP²` in the line class through two distinct points.** Through two
distinct points `y 0 ≠ y 1` of `CP²` there is a line, and the weighted count through the two points
in the line class is the weight of that line with multiplicity one, whatever the weights. If the
weight of the line is its incidence sign, which
`TauCeti.ComplexProjectiveSpace.normalIncidenceSign_lineEmbedding_eq_one` shows is `1`, then the
count is `1`; this theorem does not itself choose those weights. -/
theorem exists_pointConfigurationCount_lineHomologyClass_eq {R : Type*} [CommSemiring R]
    (w : Set (ComplexProjectiveSpace 2) → ℕ → R)
    {y : Fin 2 → ComplexProjectiveSpace 2} {pts : Set (ComplexProjectiveSpace 2) → Finset (Fin 2)}
    (hpts : ∀ S i, i ∈ pts S ↔ y i ∈ S) (hy : y 0 ≠ y 1) :
    ∃ (A : (Fin 2 → ℂ) →ₗ[ℂ] Fin 3 → ℂ) (hA : Injective A),
      y 0 ∈ range (line A hA) ∧ y 1 ∈ range (line A hA) ∧
        pointConfigurationCount Disjoint (embeddedCurveClass J₂) pts w
            {S | IsEmbeddedPseudoholomorphicImage J₂ S} (lineHomologyClass 1) =
          w (range (line A hA)) 1 := by
  obtain ⟨A, hA, h0, h1⟩ := exists_injective_mem_range_line hy
  refine ⟨A, hA, h0, h1, pointConfigurationCount_lineHomologyClass w hA hpts (fun i ↦ ?_) hy⟩
  fin_cases i
  exacts [h0, h1]

end Points

end Plane

end TauCeti.ComplexProjectiveSpace
