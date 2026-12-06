/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Duality.Support
public import TauCeti.Geometry.Symplectic.Manifold.ExceptionalImage

/-!
# Disjoint embedded pseudoholomorphic curves have intersection number zero

Let `X` be a closed oriented four-manifold with an almost complex structure `J`. The components of
a configuration of embedded `J`-holomorphic curves (`TauCeti.embeddedCurveConfigurations`) are
pairwise disjoint images, and Taubes's count over these configurations uses that distinct
components do not meet in homology either: their intersection number vanishes. The abstract counts
and cycles take this as a hypothesis on the relation of compatibility `r` (for instance
`TauCeti.configurationCount_eq_zero_of_apply_self_sub_apply_canonical_neg`,
`TauCeti.two_mul_card_le_of_mem_pointConfigurations` and
`TauCeti.isGoodCycle_of_mem_pointConfigurations_of_isGoodClass`). This file proves it for the
actual intersection form `TauCeti.HomologicalOrientation.intersectionForm` and disjointness, and
removes the hypothesis from those statements.

* **The class of an image is carried by it.** The class `u_*[Σ]` of an embedded
  pseudoholomorphic curve `u : Σ → X` is the image of a class of `H₂(u(Σ); ℤ)`, since `u` factors
  through its image (`TauCeti.EmbeddedPseudoholomorphicCurve.homologyClass_mem_range`). Hence
  the class `TauCeti.embeddedCurveClass J S` of every subset `S` is carried by `S`
  (`TauCeti.embeddedCurveClass_mem_range`): for a subset which is not an embedded image the class
  is `0`.
* **Disjoint images have intersection number zero.** An embedded image is compact, hence closed,
  so two classes carried by disjoint sets, one of them closed, have intersection number zero
  (`TauCeti.HomologicalOrientation.intersectionForm_eq_zero_of_isClosed`). Thus
  `[S] · [T] = 0` whenever `S` and `T` are disjoint
  (`TauCeti.HomologicalOrientation.intersectionForm_embeddedCurveClass_eq_zero_of_disjoint`).

Consequently, for the intersection form of `X`:

* a component `c` of a configuration in class `A` meets `A` only through itself,
  `A · [c] = l c ([c] · [c])`
  (`TauCeti.HomologicalOrientation.intersectionForm_eq_mul_of_mem_embeddedCurveConfigurations`);
* if every candidate image has nonnegative virtual dimension `d(c) = c · c - κ · c` and only images
  of nonnegative square are counted with multiplicity at least two, the weighted count vanishes in
  every class of negative virtual dimension
  (`TauCeti.HomologicalOrientation.`
  `configurationCount_eq_zero_of_apply_self_sub_apply_canonical_neg`);
* if the points on each candidate image `c` cut its virtual dimension down to a nonnegative
  dimension, `2 |pts c| ≤ d(c)`, and `A` is at least `-1` on every candidate of negative square,
  then the count through more than `d(A) / 2` points vanishes
  (`TauCeti.HomologicalOrientation.pointConfigurationCount_eq_zero_of_lt`), and if moreover the
  number of points is `d(A) / 2`, every candidate of negative square is exceptional and `A` is
  good, the components of a point configuration form a good cycle
  (`TauCeti.HomologicalOrientation.isGoodCycle_of_mem_pointConfigurations_of_isGoodClass`).

The bounds on virtual dimensions and the exceptional images are the regularity and genericity
inputs of the count; they remain hypotheses here.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  44 (1996), 818–893, §1.
* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.3.
-/

public section

open Set CategoryTheory MonoidalCategory AlgebraicTopology
open scoped Manifold ContDiff

namespace TauCeti

section Carried

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X] {J : SmoothAlmostComplexStructure I X}

/-! ### Classes carried by the images -/

/-- **The class of an embedded pseudoholomorphic curve is carried by its image**: `u_*[Σ]` is the
image of a class of `H₂(u(Σ); ℤ)` under the inclusion, since `u` factors through its image. -/
theorem EmbeddedPseudoholomorphicCurve.homologyClass_mem_range
    (C : EmbeddedPseudoholomorphicCurve J) :
    C.homologyClass ∈ range
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩ :
          TopCat.of (range C.toFun) ⟶ TopCat.of X)).hom := by
  let g : C(C.carrier, range C.toFun) := ⟨rangeFactorization C.toFun,
    C.continuous.subtype_mk _⟩
  have hg : (⟨Subtype.val, continuous_subtypeVal⟩ : C(range C.toFun, X)).comp g =
      C.toContinuousMap :=
    ContinuousMap.ext fun x ↦ (congrFun C.coe_toContinuousMap x).symm
  refine ⟨(complexHomologicalOrientation C.carrier).mapFundamentalClass
    Complex.finrank_real_complex g, ?_⟩
  rw [← HomologicalOrientation.mapFundamentalClass_comp, hg, homologyClass_def]

/-- **The class of a subset is carried by it**: `TauCeti.embeddedCurveClass J S` is the image of a
class of `H₂(S; ℤ)` under the inclusion. For an embedded pseudoholomorphic image this is
`TauCeti.EmbeddedPseudoholomorphicCurve.homologyClass_mem_range`; otherwise the class is `0`. -/
theorem embeddedCurveClass_mem_range [T2Space X] (S : Set X) :
    embeddedCurveClass J S ∈ range
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩ : TopCat.of S ⟶ TopCat.of X)).hom := by
  by_cases hS : IsEmbeddedPseudoholomorphicImage J S
  · obtain ⟨C, rfl⟩ := isEmbeddedPseudoholomorphicImage_iff.1 hS
    rw [embeddedCurveClass_range]
    exact C.homologyClass_mem_range
  · rw [embeddedCurveClass_of_not hS]
    exact ⟨0, map_zero _⟩

end Carried

/-! ### The intersection form of a closed oriented four-manifold -/

namespace HomologicalOrientation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace E X] [IsManifold I ∞ X] {J : SmoothAlmostComplexStructure I X} {n : ℕ}
  (o : HomologicalOrientation X E n) (hn : Module.finrank ℝ E = n) (h : 2 + 2 = n)

/-- **Disjoint embedded pseudoholomorphic images have intersection number zero**: on a closed
oriented four-manifold, `[S] · [T] = 0` for disjoint subsets `S` and `T`. When one of them is not
an embedded pseudoholomorphic image its class is `0`, so the statement needs no other
hypothesis. -/
theorem intersectionForm_embeddedCurveClass_eq_zero_of_disjoint {S T : Set X}
    (hST : Disjoint S T) :
    o.intersectionForm hn h (embeddedCurveClass J S) (embeddedCurveClass J T) = 0 := by
  by_cases hS : IsEmbeddedPseudoholomorphicImage J S
  · exact o.intersectionForm_eq_zero_of_isClosed hn h hS.isClosed hST
      (embeddedCurveClass_mem_range S) (embeddedCurveClass_mem_range T)
  · let := AddCommGroup.toIntModule (secondHomology X)
    rw [embeddedCurveClass_of_not hS]
    exact LinearMap.map_zero₂ _ _

variable {A κ : secondHomology X} {l : Set X →₀ ℕ}

/-- **A component meets its configuration only through itself.** If `l` is a configuration of
embedded pseudoholomorphic curves in class `A` and `c` is one of its components, then
`A · [c] = l c ([c] · [c])` for the intersection form of the closed oriented four-manifold. -/
theorem intersectionForm_eq_mul_of_mem_embeddedCurveConfigurations
    (hl : l ∈ embeddedCurveConfigurations J A) {c : Set X} (hc : c ∈ l.support) :
    o.intersectionForm hn h A (embeddedCurveClass J c) =
      l c * o.intersectionForm hn h (embeddedCurveClass J c) (embeddedCurveClass J c) := by
  rw [embeddedCurveConfigurations_def] at hl
  exact apply_eq_mul_apply_self_of_mem_compatibleConfigurations
    (fun _ _ _ hbc ↦ o.intersectionForm_embeddedCurveClass_eq_zero_of_disjoint hn h hbc) hl hc

/-- **The count vanishes in negative virtual dimension.** On a closed oriented four-manifold with
a class `κ`, suppose every candidate image `c` has nonnegative virtual dimension
`d(c) = c · c - κ · c` for the intersection form, and only candidates of nonnegative square are
counted with multiplicity at least two. If `d(A) < 0`, the weighted count of configurations of
pairwise disjoint candidates in class `A` vanishes. -/
theorem configurationCount_eq_zero_of_apply_self_sub_apply_canonical_neg {R : Type*}
    [CommSemiring R] {w : Set X → ℕ → R} {s : Set (Set X)}
    (hind : ∀ c ∈ s, 0 ≤ o.intersectionForm hn h (embeddedCurveClass J c) (embeddedCurveClass J c) -
      o.intersectionForm hn h κ (embeddedCurveClass J c))
    (hmult : ∀ c ∈ s, ∀ k, 2 ≤ k → w c k ≠ 0 →
      0 ≤ o.intersectionForm hn h (embeddedCurveClass J c) (embeddedCurveClass J c))
    (hA : o.intersectionForm hn h A A - o.intersectionForm hn h κ A < 0) :
    configurationCount Disjoint (embeddedCurveClass J) w s A = 0 :=
  TauCeti.configurationCount_eq_zero_of_apply_self_sub_apply_canonical_neg (r := Disjoint)
    (fun _ _ _ _ _ hab ↦ o.intersectionForm_embeddedCurveClass_eq_zero_of_disjoint hn h hab)
    hind hmult hA

section Points

variable {P : Type*} [Fintype P] {pts : Set X → Finset P} {s : Set (Set X)}

/-- **The count through too many points vanishes.** On a closed oriented four-manifold with a
class `κ`, suppose the points on each candidate image `c` cut its virtual dimension
`d(c) = c · c - κ · c` down to a nonnegative dimension, `2 |pts c| ≤ d(c)`, and `A` is at least
`-1` on every candidate of negative square. If there are more than `d(A) / 2` points, the weighted
count of configurations of pairwise disjoint candidates in class `A` through them vanishes. -/
theorem pointConfigurationCount_eq_zero_of_lt {R : Type*} [CommSemiring R]
    {w : Set X → ℕ → R}
    (hind : ∀ c ∈ s, 2 * ((pts c).card : ℤ) ≤
      o.intersectionForm hn h (embeddedCurveClass J c) (embeddedCurveClass J c) -
        o.intersectionForm hn h κ (embeddedCurveClass J c))
    (hgood : ∀ c ∈ s,
      o.intersectionForm hn h (embeddedCurveClass J c) (embeddedCurveClass J c) < 0 →
        -1 ≤ o.intersectionForm hn h A (embeddedCurveClass J c))
    (hA : o.intersectionForm hn h A A - o.intersectionForm hn h κ A < 2 * Fintype.card P) :
    pointConfigurationCount Disjoint (embeddedCurveClass J) pts w s A = 0 :=
  TauCeti.pointConfigurationCount_eq_zero_of_lt (r := Disjoint) (cls := embeddedCurveClass J)
    (fun _ _ _ _ hcd ↦ (o.intersectionForm_embeddedCurveClass_eq_zero_of_disjoint hn h hcd).ge)
    hind hgood hA

/-- **Point configurations in a good class are good cycles.** On a closed oriented four-manifold
with a class `κ`, suppose the points on each candidate image `c` cut its virtual dimension
`d(c) = c · c - κ · c` down to a nonnegative dimension, `2 |pts c| ≤ d(c)`, and every candidate of
negative square is exceptional. If `A` is good and the number of points is `d(A) / 2`, the
components of a configuration of pairwise disjoint candidates in class `A` through the points form
a good cycle. -/
theorem isGoodCycle_of_mem_pointConfigurations_of_isGoodClass
    (hind : ∀ c ∈ s, 2 * ((pts c).card : ℤ) ≤
      o.intersectionForm hn h (embeddedCurveClass J c) (embeddedCurveClass J c) -
        o.intersectionForm hn h κ (embeddedCurveClass J c))
    (hexc : ∀ c ∈ s,
      o.intersectionForm hn h (embeddedCurveClass J c) (embeddedCurveClass J c) < 0 →
        c ∈ exceptionalImages J (o.intersectionForm hn h))
    (hA : IsGoodClass J (o.intersectionForm hn h) A)
    (hl : l ∈ pointConfigurations Disjoint (embeddedCurveClass J) pts s A)
    (hdim : o.intersectionForm hn h A A - o.intersectionForm hn h κ A = 2 * Fintype.card P) :
    IsGoodCycle (o.intersectionForm hn h) κ A (fun c : l.support ↦ embeddedCurveClass J c)
      (fun c ↦ l c) 0 (fun c ↦ pts c) :=
  TauCeti.isGoodCycle_of_mem_pointConfigurations_of_isGoodClass (r := Disjoint)
    (fun _ _ _ _ hcd ↦ (o.intersectionForm_embeddedCurveClass_eq_zero_of_disjoint hn h hcd).ge)
    hind hexc hA hl hdim

end Points

end HomologicalOrientation

end TauCeti
