/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Duality.IntersectionForm
public import TauCeti.Geometry.Symplectic.JHolomorphic.CanonicalCycle
public import TauCeti.Geometry.Symplectic.JHolomorphic.PointConfigurationCount
public import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Basic

/-!
# Exceptional spheres and good classes of an almost complex structure

Let `X` be a closed symplectic four-manifold with canonical class `κ`, intersection form `B` on
`H₂(X; ℤ)` and a compatible almost complex structure `J`. Taubes's count of embedded
`J`-holomorphic curves treats the embedded `J`-holomorphic spheres of square `-1` separately: as
ordinary components of configurations they are counted with multiplicity one only, so the count
in a class `A` with `A · [S] < -1` for such a sphere `S` vanishes. Taubes calls `A` *good* for `J`
when `A · [S] ≥ -1` for every such sphere; for `A` Poincaré dual to a class `e ∈ H²(X; ℤ)`, this
is `⟨e, [S]⟩ ≥ -1`. Both notions refer to the same `J` as the count.

This file defines them on the embedded pseudoholomorphic images of
`TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Basic`, for an intersection form
`B : TauCeti.IntersectionForm X`, a `ℤ`-bilinear form on `H₂(X; ℤ)` for the `ℤ`-module structure
`AddCommGroup.toIntModule`, as in the abstract counts and cycles over an additive group which
this file specializes.

* `TauCeti.exceptionalImages J B`, the set `Exc_J`: the images `S` of embedded `J`-holomorphic
  spheres, that is of embedded pseudoholomorphic curves whose parametrizing surface is
  homeomorphic to the `2`-sphere, with `[S] · [S] = -1`. Whether the image of a curve `C` is
  exceptional is read off `C` itself
  (`TauCeti.EmbeddedPseudoholomorphicCurve.range_mem_exceptionalImages_iff`). An embedded sphere
  of negative square satisfying the numerical bounds of a regular simple curve is exceptional
  (`TauCeti.mem_exceptionalImages_of_apply_self_neg`). The adjunction formula for a sphere,
  `[S] · [S] + κ · [S] = -2`, then gives `κ · [S] = -1`
  (`TauCeti.apply_canonical_eq_neg_one_of_mem_exceptionalImages`).
* `TauCeti.IsGoodClass J B A`, the predicate `good_J(A)`: `A · [S] ≥ -1` for every
  `S ∈ exceptionalImages J B`. By the adjunction formula the canonical class is good
  (`TauCeti.isGoodClass_canonical`).
* If the intersection form is even, no class has square `-1`, so there are no exceptional images
  (`TauCeti.exceptionalImages_eq_empty_of_even`) and every class is good
  (`TauCeti.isGoodClass_of_even`).

Three consequences follow from the intersection algebra of the configuration counts and of
canonical cycles.

* **Bad classes have zero count.** If `A` is not good, the weighted count of configurations in
  class `A`, with or without point constraints, vanishes, provided the other candidates meet
  every exceptional image nonnegatively (positivity of intersections) and exceptional images are
  weighted with multiplicity one only (`TauCeti.configurationCount_eq_zero_of_not_isGoodClass`,
  `TauCeti.pointConfigurationCount_eq_zero_of_not_isGoodClass`).
* **Canonical cycles contain every exceptional image.** Let `D = ∑ m_i C_i` be a canonical cycle
  of images (`TauCeti.IsCanonicalCycle`), such as the cycle Taubes assembles from the
  Seiberg–Witten solutions of a class `e` and of its conjugate `κ - e`, and suppose its
  components meet every exceptional image other than themselves nonnegatively. Since adjunction
  gives `κ · [S] = -1 < 0`, every exceptional image is a component of `D`
  (`TauCeti.IsCanonicalCycle.exists_eq_of_mem_exceptionalImages`), occurring with multiplicity
  one (`TauCeti.IsCanonicalCycle.mult_eq_one_of_mem_exceptionalImages`). Hence `Exc_J` is finite
  (`TauCeti.IsCanonicalCycle.finite_exceptionalImages`), and every subcycle of `D`, in particular
  the cycle of `e`, is a good class (`TauCeti.IsCanonicalCycle.isGoodClass_sum`).
* **Good classes satisfy the exceptional-sphere condition of good cycles.** If `A` is good and
  every candidate image of negative square is exceptional, the components of a point
  configuration in class `A` through `d(A) / 2` generic points form a good cycle
  (`TauCeti.isGoodCycle_of_mem_pointConfigurations_of_isGoodClass`), so the structure theorem
  for `TauCeti.IsGoodCycle` applies to them. For points off the exceptional candidates, and
  `κ · c = -1` on these, the bound on the number of points on each candidate is only needed for
  the candidates of nonnegative square
  (`TauCeti.isGoodCycle_of_mem_pointConfigurations_of_forall_notMem`).

On a closed oriented four-manifold `X` the intersection form can be taken to be the actual one,
`TauCeti.HomologicalOrientation.intersectionForm`. A class Poincaré dual to `e ∈ H²(X; ℤ)` is then
good exactly when `⟨e, [S]⟩ ≥ -1` for every exceptional image `S`
(`TauCeti.isGoodClass_secondPoincareDualEquiv_iff`), which is Taubes's condition on the label `e`.

As in the abstract counts, the canonical class, adjunction, regularity and positivity of
intersections are inputs here. For a closed four-manifold oriented by `J`, all but regularity are
supplied in `TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Positivity` (positivity of
intersections) and `TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.CanonicalClass` (the
canonical class and adjunction).

## Main definitions

* `TauCeti.exceptionalImages`: the embedded spheres of square `-1`.
* `TauCeti.IsGoodClass`: the classes at least `-1` on every exceptional image.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  44 (1996), 818–893.
* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918.
* D. McDuff, *Lectures on Gromov invariants for symplectic 4-manifolds*, arXiv:dg-ga/9606005.
-/

public section

open Set
open scoped Manifold ContDiff

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X]

section Defs

variable (J : SmoothAlmostComplexStructure I X) (B : IntersectionForm X)

/-- The **exceptional images** `Exc_J` of an almost complex structure `J`, for the intersection
form `B`: the embedded `J`-holomorphic spheres of square `-1`. These are the images `S` of the
embedded pseudoholomorphic curves whose parametrizing surface is homeomorphic to the `2`-sphere,
with `[S] · [S] = -1`. -/
def exceptionalImages : Set (Set X) :=
  {S | (∃ C : EmbeddedPseudoholomorphicCurve J, range C.toFun = S ∧
      Nonempty (C.carrier ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ∧
    B (embeddedCurveClass J S) (embeddedCurveClass J S) = -1}

/-- A class `A ∈ H₂(X; ℤ)` is **good** for `J` when it is at least `-1` on every exceptional
image: `A · [S] ≥ -1` for every `S ∈ exceptionalImages J B`. -/
def IsGoodClass (A : secondHomology X) : Prop :=
  ∀ S ∈ exceptionalImages J B, -1 ≤ B A (embeddedCurveClass J S)

end Defs

variable {J : SmoothAlmostComplexStructure I X} {B : IntersectionForm X}
  {κ A : secondHomology X} {S : Set X}

@[simp]
theorem mem_exceptionalImages :
    S ∈ exceptionalImages J B ↔ (∃ C : EmbeddedPseudoholomorphicCurve J, range C.toFun = S ∧
      Nonempty (C.carrier ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ∧
        B (embeddedCurveClass J S) (embeddedCurveClass J S) = -1 :=
  Iff.rfl

/-- An exceptional image is an embedded pseudoholomorphic image. -/
theorem isEmbeddedPseudoholomorphicImage_of_mem_exceptionalImages
    (hS : S ∈ exceptionalImages J B) : IsEmbeddedPseudoholomorphicImage J S :=
  let ⟨C, hC, _⟩ := hS.1
  isEmbeddedPseudoholomorphicImage_iff.2 ⟨C, hC⟩

/-- An exceptional image has square `-1`. -/
theorem apply_self_eq_neg_one_of_mem_exceptionalImages (hS : S ∈ exceptionalImages J B) :
    B (embeddedCurveClass J S) (embeddedCurveClass J S) = -1 :=
  hS.2

/-- An exceptional image satisfying the adjunction formula for a sphere,
`[S] · [S] + κ · [S] = -2`, pairs with the canonical class `κ` to `-1`. -/
theorem apply_canonical_eq_neg_one_of_mem_exceptionalImages (hS : S ∈ exceptionalImages J B)
    (hadj : B (embeddedCurveClass J S) (embeddedCurveClass J S) + B κ (embeddedCurveClass J S) =
      -2) :
    B κ (embeddedCurveClass J S) = -1 := by
  rw [apply_self_eq_neg_one_of_mem_exceptionalImages hS] at hadj
  omega

theorem isGoodClass_iff :
    IsGoodClass J B A ↔ ∀ S ∈ exceptionalImages J B, -1 ≤ B A (embeddedCurveClass J S) :=
  Iff.rfl

/-- A class is bad exactly when it pairs below `-1` with some exceptional image. -/
theorem not_isGoodClass_iff :
    ¬IsGoodClass J B A ↔ ∃ S ∈ exceptionalImages J B, B A (embeddedCurveClass J S) < -1 := by
  simp only [isGoodClass_iff, not_forall, not_le, exists_prop]

/-- The class of the empty configuration is good. -/
@[simp]
theorem isGoodClass_zero : IsGoodClass J B 0 := fun _ _ ↦ by simp

/-- **The canonical class is good.** If every exceptional image satisfies the adjunction formula
for a sphere, `[S] · [S] + κ · [S] = -2`, then `κ · [S] = -1` for each of them, so `κ` is good.
Under this hypothesis `κ` is negative on every exceptional image, so it would not be good for the
stronger condition `0 ≤ κ · [S]` whenever one exists. -/
theorem isGoodClass_canonical
    (hadj : ∀ S ∈ exceptionalImages J B,
      B (embeddedCurveClass J S) (embeddedCurveClass J S) + B κ (embeddedCurveClass J S) = -2) :
    IsGoodClass J B κ := fun S hS ↦
  (apply_canonical_eq_neg_one_of_mem_exceptionalImages hS (hadj S hS)).ge

/-- **An even intersection form has no exceptional images.** If every class has even square in
`B`, no class has square `-1`, so `J` has no embedded spheres of square `-1`. -/
theorem exceptionalImages_eq_empty_of_even (hB : ∀ x, Even (B x x)) :
    exceptionalImages J B = ∅ :=
  eq_empty_of_forall_notMem fun S hS ↦ by
    obtain ⟨r, hr⟩ := hB (embeddedCurveClass J S)
    rw [apply_self_eq_neg_one_of_mem_exceptionalImages hS] at hr
    omega

/-- **Every class is good for an even intersection form**, since there are no exceptional images
(`TauCeti.exceptionalImages_eq_empty_of_even`). -/
theorem isGoodClass_of_even (hB : ∀ x, Even (B x x)) (A : secondHomology X) :
    IsGoodClass J B A := fun S hS ↦ by
  simp [exceptionalImages_eq_empty_of_even hB] at hS

/-! ### Exceptional images of curves -/

/-- **The image of a curve is exceptional when the curve is a sphere of square `-1`.** Since all
parametrizations of an embedded image are biholomorphic, the image of an embedded
pseudoholomorphic curve `C` is exceptional exactly when the parametrizing surface of `C` is
homeomorphic to the `2`-sphere and `[C] · [C] = -1`. -/
theorem EmbeddedPseudoholomorphicCurve.range_mem_exceptionalImages_iff [T2Space X]
    (C : EmbeddedPseudoholomorphicCurve J) :
    range C.toFun ∈ exceptionalImages J B ↔
      Nonempty (C.carrier ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
        B C.homologyClass C.homologyClass = -1 := by
  rw [mem_exceptionalImages, embeddedCurveClass_range]
  refine and_congr_left' ⟨fun ⟨C', h, ⟨e⟩⟩ ↦ ⟨(C.reparam C' h.symm).toHomeomorph.trans e⟩,
    fun he ↦ ⟨C, rfl, he⟩⟩

/-- **Embedded spheres of negative square are exceptional.** An embedded `J`-holomorphic sphere
whose class has negative square and satisfies the numerical bounds of a regular simple curve
(`TauCeti.IsRegularSimpleCurve`) is exceptional. -/
theorem mem_exceptionalImages_of_apply_self_neg
    (hS : ∃ C : EmbeddedPseudoholomorphicCurve J, range C.toFun = S ∧
      Nonempty (C.carrier ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    {g δ : ℕ} (hreg : IsRegularSimpleCurve B κ (embeddedCurveClass J S) g δ)
    (hneg : B (embeddedCurveClass J S) (embeddedCurveClass J S) < 0) :
    S ∈ exceptionalImages J B :=
  ⟨hS, hreg.apply_self_eq_neg_one_of_apply_self_neg hneg⟩

/-! ### Vanishing of the count in a bad class -/

section BadClass

variable {R : Type*} [CommSemiring R] {r : Set X → Set X → Prop} {w : Set X → ℕ → R}
  {s : Set (Set X)}

/-- **The count vanishes in a bad class.** Suppose that the candidate images meet every
exceptional image other than themselves nonnegatively, as positivity of intersections gives, and
that an exceptional image is counted with multiplicity one only, `w S k = 0` for `k ≥ 2`. If `A`
is not good, the weighted count of configurations in class `A` vanishes. For the intersection form
of a closed oriented four-manifold the positivity hypothesis follows from the adjunction formula on
the exceptional images
(`TauCeti.HomologicalOrientation.configurationCount_eq_zero_of_not_isGoodClass`). -/
theorem configurationCount_eq_zero_of_not_isGoodClass
    (hpos : ∀ S ∈ exceptionalImages J B, ∀ c ∈ s, c ≠ S →
      0 ≤ B (embeddedCurveClass J c) (embeddedCurveClass J S))
    (hw : ∀ S ∈ exceptionalImages J B, ∀ k, 2 ≤ k → w S k = 0)
    (hA : ¬IsGoodClass J B A) :
    configurationCount r (embeddedCurveClass J) w s A = 0 := by
  obtain ⟨S, hS, hlt⟩ := not_isGoodClass_iff.1 hA
  exact configurationCount_eq_zero_of_apply_lt_neg_one (hpos S hS)
    (apply_self_eq_neg_one_of_mem_exceptionalImages hS).ge (hw S hS) hlt

/-- **The count through points vanishes in a bad class**, under the hypotheses of
`TauCeti.configurationCount_eq_zero_of_not_isGoodClass`. -/
theorem pointConfigurationCount_eq_zero_of_not_isGoodClass {P : Type*} {pts : Set X → Finset P}
    (hpos : ∀ S ∈ exceptionalImages J B, ∀ c ∈ s, c ≠ S →
      0 ≤ B (embeddedCurveClass J c) (embeddedCurveClass J S))
    (hw : ∀ S ∈ exceptionalImages J B, ∀ k, 2 ≤ k → w S k = 0)
    (hA : ¬IsGoodClass J B A) :
    pointConfigurationCount r (embeddedCurveClass J) pts w s A = 0 := by
  obtain ⟨S, hS, hlt⟩ := not_isGoodClass_iff.1 hA
  exact pointConfigurationCount_eq_zero_of_apply_lt_neg_one (hpos S hS)
    (apply_self_eq_neg_one_of_mem_exceptionalImages hS).ge (hw S hS) hlt

end BadClass

/-! ### Good classes and good cycles -/

/-- **Point configurations in a good class are good cycles.** Let `s` be a set of candidate
images such that compatible images meet nonnegatively, the generic points on each image `c` cut
its virtual dimension down to a nonnegative dimension, `2 |pts c| ≤ d(c)`, and every image of
negative square is exceptional; `TauCeti.mem_exceptionalImages_of_apply_self_neg` gives this for
candidates already known to be embedded spheres satisfying the regular-simple-curve bounds. If
`A` is good and the number of points is `d(A) / 2`, the components of a point configuration in
class `A` form a good cycle. The structure theorem for good cycles then makes them homologically
disjoint and assigns each point to exactly one of them. -/
theorem isGoodCycle_of_mem_pointConfigurations_of_isGoodClass {P : Type*} [Fintype P]
    {pts : Set X → Finset P} {r : Set X → Set X → Prop} {s : Set (Set X)} {l : Set X →₀ ℕ}
    (hint : ∀ c ∈ s, ∀ d ∈ s, r c d →
      0 ≤ B (embeddedCurveClass J c) (embeddedCurveClass J d))
    (hind : ∀ c ∈ s, 2 * ((pts c).card : ℤ) ≤
      B (embeddedCurveClass J c) (embeddedCurveClass J c) - B κ (embeddedCurveClass J c))
    (hexc : ∀ c ∈ s, B (embeddedCurveClass J c) (embeddedCurveClass J c) < 0 →
      c ∈ exceptionalImages J B)
    (hA : IsGoodClass J B A) (hl : l ∈ pointConfigurations r (embeddedCurveClass J) pts s A)
    (hdim : B A A - B κ A = 2 * Fintype.card P) :
    IsGoodCycle B κ A (fun c : l.support ↦ embeddedCurveClass J c) (fun c ↦ l c) 0
      (fun c ↦ pts c) :=
  isGoodCycle_of_mem_pointConfigurations hint hind (fun c hc hneg ↦ hA c (hexc c hc hneg)) hl
    hdim

/-- **Point configurations through points off the exceptional images are good cycles.** Let `s` be
a set of candidate images such that compatible images meet nonnegatively and every image of
negative square is exceptional, and let `x` be a finite family of points missing the exceptional
candidates, on which `κ · [c] = -1`. Suppose every candidate `c` of nonnegative square contains at
most `d(c) / 2` of the points, where `d(c) = c · c - κ · c`. If `A` is good and the number of
points is `d(A) / 2`, the components of a point configuration in class `A` form a good cycle. This
is `TauCeti.isGoodCycle_of_mem_pointConfigurations_of_isGoodClass` with its bound on the number of
points discharged for the candidates of negative square. -/
theorem isGoodCycle_of_mem_pointConfigurations_of_forall_notMem {P : Type*} [Fintype P]
    {pts : Set X → Finset P} {r : Set X → Set X → Prop} {s : Set (Set X)} {l : Set X →₀ ℕ}
    {x : P → X}
    (hint : ∀ c ∈ s, ∀ d ∈ s, r c d →
      0 ≤ B (embeddedCurveClass J c) (embeddedCurveClass J d))
    (hx : ∀ c ∈ s, c ∈ exceptionalImages J B → ∀ p, x p ∉ c)
    (hpts : ∀ c p, p ∈ pts c → x p ∈ c)
    (hκ : ∀ c ∈ s, c ∈ exceptionalImages J B → B κ (embeddedCurveClass J c) = -1)
    (hind : ∀ c ∈ s, 0 ≤ B (embeddedCurveClass J c) (embeddedCurveClass J c) →
      2 * ((pts c).card : ℤ) ≤
        B (embeddedCurveClass J c) (embeddedCurveClass J c) - B κ (embeddedCurveClass J c))
    (hexc : ∀ c ∈ s, B (embeddedCurveClass J c) (embeddedCurveClass J c) < 0 →
      c ∈ exceptionalImages J B)
    (hA : IsGoodClass J B A) (hl : l ∈ pointConfigurations r (embeddedCurveClass J) pts s A)
    (hdim : B A A - B κ A = 2 * Fintype.card P) :
    IsGoodCycle B κ A (fun c : l.support ↦ embeddedCurveClass J c) (fun c ↦ l c) 0
      (fun c ↦ pts c) := by
  refine isGoodCycle_of_mem_pointConfigurations_of_isGoodClass hint (fun c hc ↦ ?_) hexc hA hl
    hdim
  rcases le_or_gt 0 (B (embeddedCurveClass J c) (embeddedCurveClass J c)) with hsq | hsq
  · exact hind c hc hsq
  · -- An exceptional image has index zero and contains none of the points.
    have hce := hexc c hc hsq
    have : pts c = ∅ := Finset.eq_empty_of_forall_notMem fun p hp ↦ hx c hc hce p (hpts c p hp)
    rw [this, hκ c hc hce, apply_self_eq_neg_one_of_mem_exceptionalImages hce]
    simp

/-! ### Canonical cycles -/

section CanonicalCycle

variable {ι : Type*} [Fintype ι] {C : ι → Set X} {m : ι → ℕ}

/-- **Every exceptional image is a component of a canonical cycle.** Let `∑ m i • [C i]` be a
canonical cycle of images whose components other than the exceptional image `S` meet it
nonnegatively. If `S` satisfies the adjunction formula for a sphere, it pairs negatively with the
canonical class, so it is one of the components. -/
theorem IsCanonicalCycle.exists_eq_of_mem_exceptionalImages
    (h : IsCanonicalCycle B κ (embeddedCurveClass J ∘ C) m)
    (hpos : ∀ i, C i ≠ S → 0 ≤ B (embeddedCurveClass J (C i)) (embeddedCurveClass J S))
    (hS : S ∈ exceptionalImages J B)
    (hadj : B (embeddedCurveClass J S) (embeddedCurveClass J S) + B κ (embeddedCurveClass J S) =
      -2) : ∃ i, C i = S := by
  by_contra hne
  push Not at hne
  have hκ : B κ (embeddedCurveClass J S) < 0 := by
    rw [apply_canonical_eq_neg_one_of_mem_exceptionalImages hS hadj]
    norm_num
  -- The canonical cycle has a component of the same class as `S`, which is not `S` itself.
  obtain ⟨i, hi⟩ := h.exists_eq_of_apply_canonical_neg hκ fun i ↦ .inr (hpos i (hne i))
  have := hpos i (hne i)
  rw [Function.comp_apply] at hi
  rw [hi, apply_self_eq_neg_one_of_mem_exceptionalImages hS] at this
  omega

/-- An exceptional image occurs with multiplicity one in a canonical cycle. -/
theorem IsCanonicalCycle.mult_eq_one_of_mem_exceptionalImages (hB : B.IsSymm)
    (h : IsCanonicalCycle B κ (embeddedCurveClass J ∘ C) m) {i : ι}
    (hi : C i ∈ exceptionalImages J B) : m i = 1 :=
  h.mult_eq_one_of_apply_self_neg hB <| by
    rw [Function.comp_apply, apply_self_eq_neg_one_of_mem_exceptionalImages hi]
    norm_num

/-- **Finiteness of the exceptional images.** If the images of a canonical cycle meet every
exceptional image other than themselves nonnegatively, and every exceptional image satisfies the
adjunction formula for a sphere, there are finitely many exceptional images. -/
theorem IsCanonicalCycle.finite_exceptionalImages
    (h : IsCanonicalCycle B κ (embeddedCurveClass J ∘ C) m)
    (hpos : ∀ S ∈ exceptionalImages J B, ∀ i, C i ≠ S →
      0 ≤ B (embeddedCurveClass J (C i)) (embeddedCurveClass J S))
    (hadj : ∀ S ∈ exceptionalImages J B,
      B (embeddedCurveClass J S) (embeddedCurveClass J S) + B κ (embeddedCurveClass J S) = -2) :
    (exceptionalImages J B).Finite :=
  (finite_range C).subset fun _ hS ↦
    h.exists_eq_of_mem_exceptionalImages (hpos _ hS) hS (hadj _ hS)

/-- **Subcycles of a canonical cycle are good.** If the images of a canonical cycle
`∑ m i • [C i]` meet every exceptional image other than themselves nonnegatively, and every
exceptional image satisfies the adjunction formula for a sphere, then every subcycle
`∑ a i • [C i]` with `a ≤ m` is a good class: it pairs with each exceptional image to at least
`-1`. -/
theorem IsCanonicalCycle.isGoodClass_sum (hB : B.IsSymm)
    (h : IsCanonicalCycle B κ (embeddedCurveClass J ∘ C) m)
    (hpos : ∀ S ∈ exceptionalImages J B, ∀ i, C i ≠ S →
      0 ≤ B (embeddedCurveClass J (C i)) (embeddedCurveClass J S))
    (hadj : ∀ S ∈ exceptionalImages J B,
      B (embeddedCurveClass J S) (embeddedCurveClass J S) + B κ (embeddedCurveClass J S) = -2)
    {a : ι → ℕ} (ha : ∀ i, a i ≤ m i) :
    IsGoodClass J B (∑ i, a i • embeddedCurveClass J (C i)) := by
  intro S hS
  have hκ : B κ (embeddedCurveClass J S) < 0 := by
    rw [apply_canonical_eq_neg_one_of_mem_exceptionalImages hS (hadj S hS)]
    norm_num
  rcases h.apply_sum_eq_zero_or_eq_neg_one hB ha hκ
    (fun i ↦ (eq_or_ne (C i) S).imp (congrArg (embeddedCurveClass J)) (hpos S hS i)) with
    h0 | h1
  · simp only [Function.comp_apply] at h0
    omega
  · simp only [Function.comp_apply] at h1
    omega

end CanonicalCycle

/-! ### Good labels on a closed oriented four-manifold -/

section PoincareDual

open CategoryTheory MonoidalCategory

-- The cohomology of `ModuleCat ℤ` carries two `ℤ`-linear structures, that of a category of modules
-- and that of a preadditive category; Poincaré duality uses the first.
attribute [local instance 1100] ModuleCat.instLinear

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace E X] [IsManifold I ∞ X] {J : SmoothAlmostComplexStructure I X} {n : ℕ}
  (o : HomologicalOrientation X E n) (hn : Module.finrank ℝ E = n) (h : 2 + 2 = n)

/-- **Good labels.** On a closed oriented four-manifold `X` with its intersection form, the class
`PD_X(e)` Poincaré dual to `e ∈ H²(X; ℤ)` is good for `J` exactly when `⟨e, [S]⟩ ≥ -1` for every
embedded `J`-holomorphic sphere `S` of square `-1`. -/
theorem isGoodClass_secondPoincareDualEquiv_iff
    (e : (TopCat.of X).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) 2) :
    IsGoodClass J (o.intersectionForm hn h) (o.secondPoincareDualEquiv hn h e) ↔
      ∀ S ∈ exceptionalImages J (o.intersectionForm hn h),
        (-1 : ℤ) ≤ ((TopCat.of X).singularKronecker ℤ 2 e).hom
          ((uliftIntHomologyIso (TopCat.of X) 2).hom.hom (embeddedCurveClass J S)) :=
  isGoodClass_iff.trans <| forall₂_congr fun S _ ↦ by
    rw [o.intersectionForm_secondPoincareDualEquiv_left]

end PoincareDual

end TauCeti
