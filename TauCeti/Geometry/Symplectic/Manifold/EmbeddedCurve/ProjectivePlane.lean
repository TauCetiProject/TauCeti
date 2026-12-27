/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Line.Homotopic
public import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.IncidenceSign
public import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.ProjectiveLine
public import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.TaubesCount
public import TauCeti.Geometry.Symplectic.Manifold.ExceptionalImage
import Mathlib.Topology.Compactification.OnePoint.Sphere
import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Line.Generator
import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Symplectic
import TauCeti.Geometry.Symplectic.Manifold.Orientation
import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Adjunction
import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.SphereCount

/-!
# Embedded curves of `CP²`: the class of a line and the exceptional spheres

Taubes's count `Gr_J(A)` of embedded pseudoholomorphic curves of a closed symplectic four-manifold
sums, over the configurations of disjoint embedded curves in the class `A` passing through
`d(A) / 2` generic points (`TauCeti.pointConfigurations`), the products of the weights of their
components (`TauCeti.pointConfigurationCount`). On `CP²` with its complex structure, the class `L`
of a line has `d(L) = L · L - κ · L = 1 + 3 = 4`, and the count through two distinct points `p` and
`q` sees exactly one curve: the line through `p` and `q`. This file proves that statement about the
configuration space of `CP²`, for the actual embedded curves.

* **The line class.** Every line of `CPⁿ⁺¹`, as an embedded pseudoholomorphic curve
  (`TauCeti.ComplexProjectiveSpace.lineCurve`), has the line class `L`
  (`TauCeti.ComplexProjectiveSpace.lineHomologyClass`), the class of the coordinate line
  (`TauCeti.ComplexProjectiveSpace.homologyClass_lineCurve_eq_lineHomologyClass`). On `CP²` a line
  has normal Chern number `1`, so `L · L = ±1` for every homological orientation of `CP²`
  (`TauCeti.ComplexProjectiveSpace.intersectionForm_lineHomologyClass_self_eq_one_or_eq_neg_one`).
* **The marked intersection form.** The complex structure gives `CP²` its canonical homological
  orientation (`TauCeti.ComplexProjectiveSpace.projectivePlaneHomologicalOrientation`), in which
  `L · L = 1`. Sending `1 : ℤ` to `L` gives the marked homology equivalence
  `TauCeti.ComplexProjectiveSpace.lineHomologyEquiv`. In these coordinates the intersection form
  is multiplication on `ℤ`; reversing orientation negates it
  (`TauCeti.ComplexProjectiveSpace.intersectionForm_lineHomologyEquiv_complexOrientation`,
  `TauCeti.ComplexProjectiveSpace.intersectionForm_lineHomologyEquiv_oppositeOrientation`).
* **Degree.** Every class of `H₂(CP²; ℤ)` is a multiple of `L`
  (`TauCeti.ComplexProjectiveSpace.exists_eq_zsmul_lineHomologyClass`). The Fubini–Study
  form tames the complex structure, so the classes of embedded curves have positive area, and the
  class of every embedded curve is a positive multiple `d • L`
  (`TauCeti.ComplexProjectiveSpace.exists_pos_embeddedCurveClass_eq_nsmul`).
* **Configurations in the class of a line.** Hence a configuration in the class `L` is a single
  embedded curve of class `L`, with multiplicity one
  (`TauCeti.ComplexProjectiveSpace.mem_embeddedCurveConfigurations_lineHomologyClass_iff`).
* **Through two points.** An embedded curve of class `L` meeting a line in two distinct points is
  that line (`TauCeti.ComplexProjectiveSpace.range_eq_range_line_of_homologyClass_eq`). The
  only configuration in the class `L` through points of a line, two of them distinct, is that line
  with multiplicity one (`TauCeti.ComplexProjectiveSpace.pointConfigurations_lineHomologyClass`).
  This is the case of a curve of square `1` in
  `TauCeti.SmoothAlmostComplexStructure.pointConfigurations_embeddedCurveClass_eq_singleton`.
  So the weighted count through the points is the weight of the line, whatever the weights
  (`TauCeti.ComplexProjectiveSpace.pointConfigurationCount_lineHomologyClass`,
  `TauCeti.ComplexProjectiveSpace.exists_pointConfigurationCount_lineHomologyClass_eq`).
* **The count is `1`.** Taubes weights a curve of multiplicity one by its incidence sign through
  the points on it (`TauCeti.embeddedCurveIncidenceSign`). For a line of `CP²` through two distinct
  points that sign is `1`
  (`TauCeti.ComplexProjectiveSpace.embeddedCurveIncidenceSign_range_line_eq_one`), so with these
  weights the count in the class `L` through two distinct points is `1`, not divided by the `2!`
  orderings of the points
  (`TauCeti.ComplexProjectiveSpace.pointConfigurationCount_lineHomologyClass_eq_one`). This is the
  value of Taubes's count `TauCeti.SmoothAlmostComplexStructure.taubesCount`
  (`TauCeti.ComplexProjectiveSpace.taubesCount_lineHomologyClass_eq_one`), the case of a sphere of
  square `1` in
  `TauCeti.SmoothAlmostComplexStructure.taubesCount_homologyClass_eq_one_of_genus_eq_zero`.
* **Exceptional spheres and good classes.** Taubes's count treats the embedded spheres of square
  `-1`, the exceptional images `Exc_J` (`TauCeti.exceptionalImages`), separately, and calls a class
  `A` good when `A · [S] ≥ -1` for each of them (`TauCeti.IsGoodClass`). Both depend on the
  orientation through the intersection form. If `L · L = 1`, as for the complex orientation, an
  embedded curve of class `d • L` has square `d² ≥ 1`, so `CP²` has no exceptional spheres and
  every class is good
  (`TauCeti.ComplexProjectiveSpace.`
  `exceptionalImages_eq_empty_of_intersectionForm_lineHomologyClass_self_eq_one`,
  `TauCeti.ComplexProjectiveSpace.isGoodClass_of_intersectionForm_lineHomologyClass_self_eq_one`).
  If `L · L = -1`, as for the opposite orientation, the exceptional images are exactly the lines
  (`TauCeti.ComplexProjectiveSpace.`
  `exceptionalImages_eq_of_intersectionForm_lineHomologyClass_self_eq_neg_one`), and a class
  `k • L` is good exactly when `k ≤ 1`, so that the class `2 • L` of a conic is not good
  (`TauCeti.ComplexProjectiveSpace.`
  `isGoodClass_iff_of_intersectionForm_lineHomologyClass_self_eq_neg_one`). Hence `CP²` has no
  exceptional spheres exactly when `L · L = 1`
  (`TauCeti.ComplexProjectiveSpace.exceptionalImages_eq_empty_iff`).

## References

* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Clarendon Press, 1990,
  Section 1.1.2(ii) (the line generator and the positive intersection form of `CP²`).
* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  44 (1996), 818–893.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition, AMS
  Colloquium Publications 52, 2012, Section 2.6 (positivity of intersections) and Example 1.3.4
  (the lines of projective space).
-/

public section

noncomputable section

open Bundle Function Set Module TauCeti.SmoothAlmostComplexStructure
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti.ComplexProjectiveSpace

section Line

variable {n : ℕ} {A : (Fin 2 → ℂ) →ₗ[ℂ] Fin (n + 2) → ℂ}

/-- **The curve of every line of `CPⁿ⁺¹` has the line class**: it is homotopic to the coordinate
line. -/
@[simp]
theorem homologyClass_lineCurve_eq_lineHomologyClass (hA : Injective A) :
    (lineCurve A hA).homologyClass = lineHomologyClass n := by
  rw [EmbeddedPseudoholomorphicCurve.homologyClass_def, lineCurve_toContinuousMap]
  exact mapFundamentalClass_line hA

/-- The class of the image of a line is the line class. -/
@[simp]
theorem embeddedCurveClass_range_line_eq_lineHomologyClass (hA : Injective A) :
    embeddedCurveClass (ofComplexManifold (Fin (n + 1) → ℂ) (ComplexProjectiveSpace (n + 1)))
      (range (line A hA)) = lineHomologyClass n :=
  (embeddedCurveClass_range (lineCurve A hA)).trans
    (homologyClass_lineCurve_eq_lineHomologyClass hA)

end Line

section Plane

variable {A : (Fin 2 → ℂ) →ₗ[ℂ] Fin 3 → ℂ}

/-- The complex structure of `CP²`. -/
local notation "J₂" => ofComplexManifold (Fin 2 → ℂ) (ComplexProjectiveSpace 2)

/-- The homological orientation of `CP²` induced by its complex structure. -/
noncomputable def projectivePlaneHomologicalOrientation :
    HomologicalOrientation (ComplexProjectiveSpace 2) (Fin 2 → ℂ) 4 :=
  (SmoothAlmostComplexStructure.orientation J₂
    (by simp [Module.finrank_pi_fintype])).toHomologicalOrientation
      (by simp [Module.finrank_pi_fintype])

/-- **A projective line has square `1` in the complex orientation of `CP²`.** -/
@[simp]
theorem intersectionForm_lineHomologyClass_self_complexOrientation
    (hE : finrank ℝ (Fin 2 → ℂ) = 4) :
    projectivePlaneHomologicalOrientation.intersectionForm hE rfl
      (lineHomologyClass 1) (lineHomologyClass 1) = 1 := by
  obtain ⟨A, hA, -⟩ := exists_eq_map_coordinateLine (n := 1)
  rw [projectivePlaneHomologicalOrientation, ← homologyClass_lineCurve_eq_lineHomologyClass hA,
    EmbeddedPseudoholomorphicCurve.intersectionForm_homologyClass_self_eq_normalChernNumber,
    normalChernNumber_lineCurve]

private theorem toSpanSingleton_lineHomologyClass_apply (k : ℤ) :
    LinearMap.toSpanSingleton ℤ (secondHomology (ComplexProjectiveSpace 2))
      (lineHomologyClass 1) k = k • lineHomologyClass 1 :=
  (LinearMap.toSpanSingleton_apply ℤ _ (lineHomologyClass 1) k).trans
    (int_smul_eq_zsmul _ k (lineHomologyClass 1))

private theorem bijective_toSpanSingleton_lineHomologyClass :
    Function.Bijective ⇑(LinearMap.toSpanSingleton ℤ
      (secondHomology (ComplexProjectiveSpace 2)) (lineHomologyClass 1)) := by
  refine ⟨fun k l hkl ↦ ?_, fun x ↦ ?_⟩
  · rw [toSpanSingleton_lineHomologyClass_apply,
      toSpanSingleton_lineHomologyClass_apply] at hkl
    have h := congrArg (fun x ↦
      projectivePlaneHomologicalOrientation.intersectionForm
        (by simp [Module.finrank_pi_fintype]) rfl x
        (lineHomologyClass 1)) hkl
    simpa only [map_zsmul, LinearMap.smul_apply, zsmul_eq_mul, Int.cast_id,
      intersectionForm_lineHomologyClass_self_complexOrientation, mul_one] using h
  · obtain ⟨k, hk⟩ := exists_eq_zsmul_lineHomologyClass x
    exact ⟨k, (toSpanSingleton_lineHomologyClass_apply k).trans hk.symm⟩

/-- The marked integral homology of `CP²`: `1` corresponds to the class of a projective line. -/
noncomputable def lineHomologyEquiv :
    ℤ ≃ₗ[ℤ] secondHomology (ComplexProjectiveSpace 2) :=
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℤ _ (lineHomologyClass 1))
    bijective_toSpanSingleton_lineHomologyClass

/-- The marked homology equivalence sends `k` to `k` times the line class. -/
@[simp]
theorem lineHomologyEquiv_apply (k : ℤ) :
    lineHomologyEquiv k = k • lineHomologyClass 1 := by
  rw [lineHomologyEquiv, LinearEquiv.ofBijective_apply]
  exact toSpanSingleton_lineHomologyClass_apply k

/-- The marked homology equivalence sends `1` to the line class. -/
@[simp]
theorem lineHomologyEquiv_one : lineHomologyEquiv 1 = lineHomologyClass 1 := by
  rw [lineHomologyEquiv_apply, one_zsmul]

/-- The inverse marked homology equivalence sends the line class to `1`. -/
@[simp]
theorem lineHomologyEquiv_symm_lineHomologyClass :
    lineHomologyEquiv.symm (lineHomologyClass 1) = 1 := by
  apply lineHomologyEquiv.injective
  rw [LinearEquiv.apply_symm_apply, lineHomologyEquiv_one]

/-- In line-class coordinates, the complex-oriented intersection form of `CP²` is
multiplication on `ℤ`. -/
@[simp]
theorem intersectionForm_lineHomologyEquiv_complexOrientation
    (hE : finrank ℝ (Fin 2 → ℂ) = 4) (k l : ℤ) :
    projectivePlaneHomologicalOrientation.intersectionForm hE rfl
      (lineHomologyEquiv k) (lineHomologyEquiv l) = k * l := by
  simp only [lineHomologyEquiv_apply, map_zsmul, LinearMap.smul_apply, zsmul_eq_mul, Int.cast_id,
    intersectionForm_lineHomologyClass_self_complexOrientation, mul_one]
  rw [mul_comm]

/-- In the same line-class coordinates, reversing the complex orientation negates the
intersection form of `CP²`. -/
@[simp]
theorem intersectionForm_lineHomologyEquiv_oppositeOrientation
    (hE : finrank ℝ (Fin 2 → ℂ) = 4) (k l : ℤ) :
    (-projectivePlaneHomologicalOrientation).intersectionForm hE rfl
      (lineHomologyEquiv k) (lineHomologyEquiv l) = -(k * l) := by
  rw [HomologicalOrientation.intersectionForm_neg,
    intersectionForm_lineHomologyEquiv_complexOrientation]

/-- **The self-intersection of the line class of `CP²` is `±1`**, for every homological
orientation of `CP²`: it is the self-intersection of the class of the curve of a line. -/
theorem intersectionForm_lineHomologyClass_self_eq_one_or_eq_neg_one
    (o : HomologicalOrientation (ComplexProjectiveSpace 2) (Fin 2 → ℂ) 4)
    (hE : finrank ℝ (Fin 2 → ℂ) = 4) :
    o.intersectionForm hE rfl (lineHomologyClass 1) (lineHomologyClass 1) = 1 ∨
      o.intersectionForm hE rfl (lineHomologyClass 1) (lineHomologyClass 1) = -1 := by
  obtain ⟨A, hA, -⟩ := exists_eq_map_coordinateLine (n := 1)
  simpa using intersectionForm_homologyClass_lineCurve_self_eq_one_or_eq_neg_one o hE hA

/-- An additive area on `H₂(CP²; ℤ)` positive on the classes of all embedded curves, and so on
the line class. -/
private theorem exists_area :
    ∃ area : secondHomology (ComplexProjectiveSpace 2) →+ ℝ,
      (∀ S : Set (ComplexProjectiveSpace 2), IsEmbeddedPseudoholomorphicImage J₂ S →
        0 < area (embeddedCurveClass J₂ S)) ∧ 0 < area (lineHomologyClass 1) := by
  obtain ⟨area, -, h⟩ := exists_addMonoidHom_forall_pos_embeddedCurveClass
    tames_fubiniStudyClosedForm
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
  have hE : finrank ℝ (Fin 2 → ℂ) = 4 := by simp [Module.finrank_pi_fintype]
  -- All the points lie on the line, so there are finitely many of them.
  have : Finite P := .of_injective (fun k ↦ (⟨k, (hpts _ k).2 (hy k)⟩ : pts (range (line A hA))))
    fun _ _ h ↦ congrArg Subtype.val h
  obtain rfl : pts = fun S ↦ (toFinite {k | y k ∈ S}).toFinset :=
    funext fun S ↦ Finset.ext fun k ↦ by simp [hpts]
  rw [← embeddedCurveClass_range_line_eq_lineHomologyClass hA]
  refine pointConfigurations_embeddedCurveClass_eq_singleton (hE := hE) tames_fubiniStudyClosedForm
    (isEmbeddedPseudoholomorphicImage_range_line hA) hy ?_
  -- The line has square `1`, and at least two of the points are distinct.
  rw [embeddedCurveClass_range_line_eq_lineHomologyClass,
    ← homologyClass_lineCurve_eq_lineHomologyClass hA,
    EmbeddedPseudoholomorphicCurve.intersectionForm_homologyClass_self_eq_normalChernNumber,
    normalChernNumber_lineCurve]
  exact_mod_cast (one_lt_ncard (toFinite _)).2 ⟨_, mem_range_self i, _, mem_range_self j, hij⟩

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
      w (range (line A hA)) 1 :=
  pointConfigurationCount_eq_of_pointConfigurations_eq_singleton
    (pointConfigurations_lineHomologyClass hA hpts hy hij) one_ne_zero

/-- **The weighted count of `CP²` in the line class through two distinct points.** Through two
distinct points `y 0 ≠ y 1` of `CP²` there is a line, and the weighted count through the two points
in the line class is the weight of that line with multiplicity one, whatever the weights. With the
incidence signs as weights the count is `1`
(`TauCeti.ComplexProjectiveSpace.pointConfigurationCount_lineHomologyClass_eq_one`). -/
theorem exists_pointConfigurationCount_lineHomologyClass_eq {R : Type*} [CommSemiring R]
    (w : Set (ComplexProjectiveSpace 2) → ℕ → R)
    {y : Fin 2 → ComplexProjectiveSpace 2} {pts : Set (ComplexProjectiveSpace 2) → Finset (Fin 2)}
    (hpts : ∀ S i, i ∈ pts S ↔ y i ∈ S) (hy : y 0 ≠ y 1) :
    ∃ (A : (Fin 2 → ℂ) →ₗ[ℂ] Fin 3 → ℂ) (hA : Injective A),
      y 0 ∈ range (line A hA) ∧ y 1 ∈ range (line A hA) ∧
        pointConfigurationCount Disjoint (embeddedCurveClass J₂) pts w
            {S | IsEmbeddedPseudoholomorphicImage J₂ S} (lineHomologyClass 1) =
          w (range (line A hA)) 1 := by
  obtain ⟨A, hA, h0, h1⟩ := exists_mem_range_line hy
  refine ⟨A, hA, h0, h1, pointConfigurationCount_lineHomologyClass w hA hpts (fun i ↦ ?_) hy⟩
  fin_cases i
  exacts [h0, h1]

/-- **The incidence sign of the line of `CP²` through two points is `1`**, for the embedded curve
of the line and two distinct points of the Riemann sphere, and for every smooth metric on `CP²`. The
metric `g` is an explicit argument since `CP²` carries no preferred metric instance. -/
theorem incidenceSign_lineCurve_eq_one
    (g : RiemannianBundle (fun y : ComplexProjectiveSpace 2 ↦ TangentSpace 𝓘(ℝ, Fin 2 → ℂ) y))
    (hg : IsContMDiffRiemannianBundle 𝓘(ℝ, Fin 2 → ℂ) ∞ (Fin 2 → ℂ)
      (fun y : ComplexProjectiveSpace 2 ↦ TangentSpace 𝓘(ℝ, Fin 2 → ℂ) y))
    (hE : finrank ℝ (Fin 2 → ℂ) = 4) (hA : Injective A) {ι : Type*} [Finite ι]
    {x : ι → (lineCurve A hA).carrier} (hx : Injective x) (hcard : Nat.card ι = 2) :
    (lineCurve A hA).incidenceSign hE x = 1 :=
  (lineCurve A hA).incidenceSign_eq_one_of_genus_eq_zero hE RiemannSurface.genus_onePoint_complex
    hx (by rw [hcard, normalChernNumber_lineCurve hA hE]; norm_num)

/-- **A line of `CP²` has incidence sign `1` through two distinct points of it**, as an embedded
pseudoholomorphic image, for every smooth metric on `CP²`. -/
theorem embeddedCurveIncidenceSign_range_line_eq_one
    (g : RiemannianBundle (fun y : ComplexProjectiveSpace 2 ↦ TangentSpace 𝓘(ℝ, Fin 2 → ℂ) y))
    (hg : IsContMDiffRiemannianBundle 𝓘(ℝ, Fin 2 → ℂ) ∞ (Fin 2 → ℂ)
      (fun y : ComplexProjectiveSpace 2 ↦ TangentSpace 𝓘(ℝ, Fin 2 → ℂ) y))
    (hE : finrank ℝ (Fin 2 → ℂ) = 4) (hA : Injective A) [Finite P] (hinj : Injective y)
    (hcard : Nat.card P = 2) (hy : ∀ i, y i ∈ range (line A hA)) :
    embeddedCurveIncidenceSign J₂ hE (range (line A hA)) y = 1 := by
  choose x hx using hy
  obtain rfl : line A hA ∘ x = y := funext hx
  exact (embeddedCurveIncidenceSign_range hE (lineCurve A hA) x).trans
    (incidenceSign_lineCurve_eq_one g hg hE hA hinj.of_comp hcard)

/-- **Taubes's count of `CP²` in the line class through two points is `1`.** Let `y` be two distinct
points of `CP²`, let `pts S` be the set of points on `S`, and let the weight `w S 1` of an image `S`
in the line class with multiplicity one be its incidence sign through the points on it, for any
smooth metric on `CP²`. Then the weighted count of the configurations of embedded pseudoholomorphic
curves in the line class through the two points is `1`: the only configuration is the line through
the points, and its sign is `1`. The count is not divided by the `2!` orderings of the points. The
weights at higher multiplicities and of images in other classes do not enter. -/
theorem pointConfigurationCount_lineHomologyClass_eq_one {R : Type*} [CommRing R]
    (g : RiemannianBundle (fun y : ComplexProjectiveSpace 2 ↦ TangentSpace 𝓘(ℝ, Fin 2 → ℂ) y))
    (hg : IsContMDiffRiemannianBundle 𝓘(ℝ, Fin 2 → ℂ) ∞ (Fin 2 → ℂ)
      (fun y : ComplexProjectiveSpace 2 ↦ TangentSpace 𝓘(ℝ, Fin 2 → ℂ) y))
    (hE : finrank ℝ (Fin 2 → ℂ) = 4) (hinj : Injective y) (hcard : Nat.card P = 2)
    (hpts : ∀ S i, i ∈ pts S ↔ y i ∈ S) {w : Set (ComplexProjectiveSpace 2) → ℕ → R}
    (hw : ∀ S, embeddedCurveClass J₂ S = lineHomologyClass 1 →
      w S 1 = (embeddedCurveIncidenceSign J₂ hE S fun i : pts S ↦ y i : SignType)) :
    pointConfigurationCount Disjoint (embeddedCurveClass J₂) pts w
        {S | IsEmbeddedPseudoholomorphicImage J₂ S} (lineHomologyClass 1) = 1 := by
  obtain ⟨i, j, hij, huniv⟩ := Nat.card_eq_two_iff.1 hcard
  obtain ⟨A, hA, hi, hj⟩ := exists_mem_range_line (hinj.ne hij)
  have hy (k : P) : y k ∈ range (line A hA) := by
    rcases huniv.symm ▸ mem_univ k with rfl | rfl
    exacts [hi, hj]
  -- Both points lie on the line, so the points on it are all the points.
  have hcard' : Nat.card (pts (range (line A hA))) = 2 :=
    (Nat.card_congr (Equiv.subtypeUnivEquiv fun k ↦ (hpts _ k).2 (hy k))).trans hcard
  have hsign : embeddedCurveIncidenceSign J₂ hE (range (line A hA))
      (fun i : pts (range (line A hA)) ↦ y i) = 1 :=
    embeddedCurveIncidenceSign_range_line_eq_one g hg hE hA
      (hinj.comp Subtype.val_injective) hcard' fun k ↦ hy k
  rw [pointConfigurationCount_lineHomologyClass w hA hpts hy (hinj.ne hij),
    hw _ (embeddedCurveClass_range_line_eq_lineHomologyClass hA), hsign, SignType.coe_one]

/-- **Taubes's count `Gr_J(L)` of the line class of `CP²` through two distinct points is `1`**, for
the count `TauCeti.SmoothAlmostComplexStructure.taubesCount` with the weights computed from the
curves, and every smooth metric on `CP²`: the only curve that contributes is the line through the
two points, a sphere of square `1`, with sign `1`. -/
theorem taubesCount_lineHomologyClass_eq_one [Finite P]
    (g : RiemannianBundle (fun y : ComplexProjectiveSpace 2 ↦ TangentSpace 𝓘(ℝ, Fin 2 → ℂ) y))
    (hg : IsContMDiffRiemannianBundle 𝓘(ℝ, Fin 2 → ℂ) ∞ (Fin 2 → ℂ)
      (fun y : ComplexProjectiveSpace 2 ↦ TangentSpace 𝓘(ℝ, Fin 2 → ℂ) y))
    (hE : finrank ℝ (Fin 2 → ℂ) = 4) (hinj : Injective y) (hcard : Nat.card P = 2) :
    (J₂).taubesCount hE y (lineHomologyClass 1) = 1 := by
  obtain ⟨i, j, hij, huniv⟩ := Nat.card_eq_two_iff.1 hcard
  obtain ⟨A, hA, hi, hj⟩ := exists_mem_range_line (hinj.ne hij)
  rw [← homologyClass_lineCurve_eq_lineHomologyClass hA]
  refine taubesCount_homologyClass_eq_one_of_genus_eq_zero tames_fubiniStudyClosedForm
    (lineCurve A hA) RiemannSurface.genus_onePoint_complex hinj (fun k ↦ ?_) ?_
  · rcases huniv.symm ▸ mem_univ k with rfl | rfl
    exacts [hi, hj]
  · rw [EmbeddedPseudoholomorphicCurve.intersectionForm_homologyClass_self_eq_normalChernNumber,
      normalChernNumber_lineCurve, hcard]
    norm_num

end Points

/-! ### Exceptional spheres and good classes -/

section Exceptional

variable (o : HomologicalOrientation (ComplexProjectiveSpace 2) (Fin 2 → ℂ) 4)
  (hE : finrank ℝ (Fin 2 → ℂ) = 4)

/-- The self-intersection of an embedded curve of `CP²` of class `d • L` is `d² (L · L)`. -/
private theorem intersectionForm_embeddedCurveClass_self {S : Set (ComplexProjectiveSpace 2)}
    {d : ℕ} (hS : embeddedCurveClass J₂ S = d • lineHomologyClass 1) :
    o.intersectionForm hE rfl (embeddedCurveClass J₂ S) (embeddedCurveClass J₂ S) =
      d * d * o.intersectionForm hE rfl (lineHomologyClass 1) (lineHomologyClass 1) := by
  rw [hS, ← natCast_zsmul]
  simp only [map_zsmul, LinearMap.smul_apply, zsmul_eq_mul, Int.cast_id, mul_assoc]

/-- **`CP²` has no exceptional spheres when a line has square `1`.** If the line class has
self-intersection `1`, as for the complex orientation, every embedded curve of `CP²` has a class
`d • L` with `d > 0` (`TauCeti.ComplexProjectiveSpace.exists_pos_embeddedCurveClass_eq_nsmul`), of
square `d² ≥ 1`, so no embedded sphere has square `-1`. -/
theorem exceptionalImages_eq_empty_of_intersectionForm_lineHomologyClass_self_eq_one
    (hL : o.intersectionForm hE rfl (lineHomologyClass 1) (lineHomologyClass 1) = 1) :
    exceptionalImages J₂ (o.intersectionForm hE rfl) = ∅ :=
  eq_empty_of_forall_notMem fun S hS ↦ by
    obtain ⟨d, -, hd⟩ := exists_pos_embeddedCurveClass_eq_nsmul
      (isEmbeddedPseudoholomorphicImage_of_mem_exceptionalImages hS)
    have h := apply_self_eq_neg_one_of_mem_exceptionalImages hS
    rw [intersectionForm_embeddedCurveClass_self o hE hd, hL, mul_one] at h
    nlinarith

/-- **Every class of `CP²` is good when a line has square `1`**, since there are no exceptional
spheres (`TauCeti.ComplexProjectiveSpace.`
`exceptionalImages_eq_empty_of_intersectionForm_lineHomologyClass_self_eq_one`). -/
theorem isGoodClass_of_intersectionForm_lineHomologyClass_self_eq_one
    (hL : o.intersectionForm hE rfl (lineHomologyClass 1) (lineHomologyClass 1) = 1)
    (B : secondHomology (ComplexProjectiveSpace 2)) :
    IsGoodClass J₂ (o.intersectionForm hE rfl) B := isGoodClass_iff.2 fun S hS ↦ by
  simp [exceptionalImages_eq_empty_of_intersectionForm_lineHomologyClass_self_eq_one o hE hL] at hS

/-- **The exceptional spheres of `CP²` are its lines when a line has square `-1`.** If the line
class has self-intersection `-1`, as for the orientation opposite to the complex one, the
exceptional images of `CP²` are exactly the lines. A line is an embedded sphere in the line class.
Conversely an embedded curve of class `d • L` has square `-d²`, which is `-1` only for `d = 1`, and
an embedded curve in the line class is the line through any two of its points
(`TauCeti.ComplexProjectiveSpace.range_eq_range_line_of_homologyClass_eq`). -/
theorem exceptionalImages_eq_of_intersectionForm_lineHomologyClass_self_eq_neg_one
    (hL : o.intersectionForm hE rfl (lineHomologyClass 1) (lineHomologyClass 1) = -1) :
    exceptionalImages J₂ (o.intersectionForm hE rfl) =
      {S | ∃ (A : (Fin 2 → ℂ) →ₗ[ℂ] Fin 3 → ℂ) (hA : Injective A), S = range (line A hA)} := by
  ext S
  refine ⟨fun hS ↦ ?_, ?_⟩
  · obtain ⟨⟨C, rfl, -⟩, hsq⟩ := mem_exceptionalImages.1 hS
    obtain ⟨d, -, hd⟩ := exists_pos_embeddedCurveClass_eq_nsmul C.isEmbeddedPseudoholomorphicImage
    rw [intersectionForm_embeddedCurveClass_self o hE hd, hL] at hsq
    have hd1 : d = 1 := by nlinarith
    -- The curve has the line class, so it is the line through two of its points.
    obtain ⟨p, hp, q, hq, hpq⟩ := C.isEmbeddedPseudoholomorphicImage.infinite.nontrivial
    obtain ⟨A, hA, hpA, hqA⟩ := exists_mem_range_line hpq
    refine ⟨A, hA, range_eq_range_line_of_homologyClass_eq C hA ?_ hpq hp hq hpA hqA⟩
    rw [← embeddedCurveClass_range, hd, hd1, one_smul,
      homologyClass_lineCurve_eq_lineHomologyClass]
  · rintro ⟨A, hA, rfl⟩
    refine (lineCurve A hA).range_mem_exceptionalImages_iff.2
      ⟨⟨onePointEquivSphereOfFinrankEq (by simp)⟩, ?_⟩
    rw [homologyClass_lineCurve_eq_lineHomologyClass]
    exact hL

/-- **The good classes of `CP²` when a line has square `-1`.** If the line class `L` has
self-intersection `-1`, a class `k • L` is good exactly when `k ≤ 1`: the exceptional images are
the lines (`TauCeti.ComplexProjectiveSpace.`
`exceptionalImages_eq_of_intersectionForm_lineHomologyClass_self_eq_neg_one`), and
`(k • L) · L = -k`. In particular the class `2 • L` of a conic is not good. -/
theorem isGoodClass_iff_of_intersectionForm_lineHomologyClass_self_eq_neg_one
    (hL : o.intersectionForm hE rfl (lineHomologyClass 1) (lineHomologyClass 1) = -1)
    {B : secondHomology (ComplexProjectiveSpace 2)} :
    IsGoodClass J₂ (o.intersectionForm hE rfl) B ↔
      ∃ k : ℤ, k ≤ 1 ∧ B = k • lineHomologyClass 1 := by
  have hpair (k : ℤ) :
      o.intersectionForm hE rfl (k • lineHomologyClass 1) (lineHomologyClass 1) = -k := by
    simp only [map_zsmul, LinearMap.smul_apply, hL, zsmul_eq_mul, Int.cast_id, mul_neg, mul_one]
  rw [isGoodClass_iff, exceptionalImages_eq_of_intersectionForm_lineHomologyClass_self_eq_neg_one
    o hE hL]
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨k, rfl⟩ := exists_eq_zsmul_lineHomologyClass B
    obtain ⟨A, hA, -⟩ := exists_eq_map_coordinateLine (n := 1)
    have hk := h _ ⟨A, hA, rfl⟩
    rw [embeddedCurveClass_range_line_eq_lineHomologyClass, hpair] at hk
    exact ⟨k, by omega, rfl⟩
  · rintro ⟨k, hk, rfl⟩ S ⟨A, hA, rfl⟩
    rw [embeddedCurveClass_range_line_eq_lineHomologyClass, hpair]
    omega

/-- **`CP²` has no exceptional spheres exactly when a line has square `1`.** For each of the two
homological orientations of `CP²` the line class has square `±1`; with square `1` there are no
exceptional spheres, with square `-1` every line is one. -/
theorem exceptionalImages_eq_empty_iff :
    exceptionalImages J₂ (o.intersectionForm hE rfl) = ∅ ↔
      o.intersectionForm hE rfl (lineHomologyClass 1) (lineHomologyClass 1) = 1 := by
  refine ⟨fun h ↦ ?_,
    exceptionalImages_eq_empty_of_intersectionForm_lineHomologyClass_self_eq_one o hE⟩
  refine (intersectionForm_lineHomologyClass_self_eq_one_or_eq_neg_one o hE).resolve_right
    fun hL ↦ ?_
  obtain ⟨A, hA, -⟩ := exists_eq_map_coordinateLine (n := 1)
  rw [exceptionalImages_eq_of_intersectionForm_lineHomologyClass_self_eq_neg_one o hE hL] at h
  exact (Set.eq_empty_iff_forall_notMem.1 h) _ ⟨A, hA, rfl⟩

end Exceptional

end Plane

end TauCeti.ComplexProjectiveSpace
