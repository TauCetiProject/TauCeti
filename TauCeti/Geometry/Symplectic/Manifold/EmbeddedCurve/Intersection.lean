/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Duality.Support
public import TauCeti.Geometry.Symplectic.Manifold.ExceptionalImage
public import TauCeti.Topology.VectorBundle.Thom.IntersectionPairing

/-!
# Disjoint embedded pseudoholomorphic curves have intersection number zero

Let `X` be a closed oriented four-manifold with an almost complex structure `J`. The components of
a configuration of embedded `J`-holomorphic curves (`TauCeti.embeddedCurveConfigurations`) are
pairwise disjoint images, and Taubes's count over these configurations uses that distinct
components do not meet in homology either: their intersection number vanishes. The abstract counts
and cycles take this as a hypothesis on the relation of compatibility `r` (for instance
`TauCeti.configurationCount_eq_zero_of_apply_self_sub_apply_canonical_neg`,
`TauCeti.pointConfigurationCount_eq_zero_of_lt` and
`TauCeti.isGoodCycle_of_mem_pointConfigurations_of_isGoodClass`). This file proves it for the
actual intersection form `TauCeti.HomologicalOrientation.intersectionForm` and disjointness, and
restates those statements without that hypothesis.

* **The class of an image is carried by it.** By the basic API of embedded curves, the class
  `u_*[Σ]` of an embedded pseudoholomorphic curve `u : Σ → X` is the image of a class of
  `H₂(u(Σ); ℤ)`, since `u` factors through its image
  (`TauCeti.EmbeddedPseudoholomorphicCurve.homologyClass_mem_range`). Hence the class
  `TauCeti.embeddedCurveClass J S` of every subset `S` is carried by `S`
  (`TauCeti.embeddedCurveClass_mem_range`): for a subset which is not an embedded image the class
  is `0`.
* **Disjoint images have intersection number zero.** An embedded image is compact, hence closed,
  so two classes carried by disjoint sets, one of them closed, have intersection number zero
  (`TauCeti.HomologicalOrientation.intersectionForm_eq_zero_of_isClosed`). Thus
  `[S] · [T] = 0` whenever `S` and `T` are disjoint
  (`TauCeti.HomologicalOrientation.intersectionForm_embeddedCurveClass_eq_zero_of_disjoint`).

Consequently, for the intersection form of `X`:

* the class of finitely many images disjoint from `S` has intersection number zero with `S`
  (`TauCeti.HomologicalOrientation.intersectionForm_sum_embeddedCurveClass_eq_zero`), and the class
  of finitely many pairwise disjoint images meets one of them, `S`, only through `S`
  (`TauCeti.HomologicalOrientation.intersectionForm_sum_embeddedCurveClass_eq_of_mem`);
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
  (`TauCeti.HomologicalOrientation.isGoodCycle_of_mem_pointConfigurations_of_isGoodClass`). For
  points off the exceptional candidates, and `κ · c = -1` on these, the bound `2 |pts c| ≤ d(c)` is
  only needed for the candidates of nonnegative square
  (`TauCeti.HomologicalOrientation.isGoodCycle_of_mem_pointConfigurations_of_forall_notMem`).

The bounds on virtual dimensions and the exceptional images are the regularity and genericity
inputs of the count; they remain hypotheses here. When `X` is oriented by `J` and `κ` is its
canonical class, the bounds imply that the candidates of negative square are exceptional
(`TauCeti.EmbeddedPseudoholomorphicCurve.range_mem_exceptionalImages_of_apply_self_neg`).

**The converse, from positive local evaluations.** Read through a tube `Φ : V → X` around an
embedded curve `C` with an integral Thom class `u`, the intersection number of `C` with an
embedded curve `D` meeting it in finitely many points is, up to sign, the sum of the local
evaluations of `u` along `D` at the points of `D⁻¹(C)`
(`TauCeti.abs_intersectionPairing_map_intFundamentalClass_eq_abs_sum_localEval`). So if these
local evaluations are all positive and `[C] · [D] = 0`, then `D` misses `C`
(`TauCeti.EmbeddedPseudoholomorphicCurve.disjoint_range_of_intersectionForm_homologyClass_eq_zero`).
The local evaluations of `u` are the local intersection numbers of `D` with `C` only up to one
global sign fixed by `u`; they are the local intersection numbers themselves for the Thom class
compatible with the orientations, either `u` or `-u`
(`TauCeti.exists_isThomClass_tubeShriek_intFundamentalClass_eq`). This is how distinct embedded
tori on a square-zero homology ray are shown to be disjoint. The positivity of the local
evaluations is a hypothesis here. For the normal tube of `C` and the Thom class of the complex
orientation of its normal bundle it is proved in
`TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Positivity`, which removes the hypothesis
(`TauCeti.EmbeddedPseudoholomorphicCurve.`
`disjoint_range_of_intersectionForm_homologyClass_eq_zero_of_range_ne`).

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  44 (1996), 818–893, §1.
* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.3.
* G. E. Bredon, *Topology and Geometry*, Graduate Texts in Mathematics 139, Springer (1993),
  Chapter VI, §11 (intersection numbers as sums of local intersection numbers).
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  AMS Colloquium Publications 52, 2012, Section 2.6 (positivity of intersections: positive local
  intersection numbers and intersection number zero force disjointness).
-/

public section

open Set CategoryTheory MonoidalCategory AlgebraicTopology
open scoped Manifold ContDiff

namespace TauCeti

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
  · rw [embeddedCurveClass_of_not hS]
    exact o.intersectionForm_eq_zero_of_isOfFinAddOrder_left hn h IsOfFinAddOrder.zero

/-- The class of finitely many subsets disjoint from `S` has intersection number zero with `S`. -/
theorem intersectionForm_sum_embeddedCurveClass_eq_zero {S : Set X} {F : Finset (Set X)}
    (hd : ∀ T ∈ F, Disjoint T S) :
    o.intersectionForm hn h (∑ T ∈ F, embeddedCurveClass J T) (embeddedCurveClass J S) = 0 := by
  simp only [map_sum, LinearMap.sum_apply]
  exact Finset.sum_eq_zero fun T hT ↦
    o.intersectionForm_embeddedCurveClass_eq_zero_of_disjoint hn h (hd T hT)

/-- The class of finitely many pairwise disjoint subsets meets one of them, `S`, only through
`S`. -/
theorem intersectionForm_sum_embeddedCurveClass_eq_of_mem {S : Set X} {F : Finset (Set X)}
    (hd : (F : Set (Set X)).Pairwise Disjoint) (hS : S ∈ F) :
    o.intersectionForm hn h (∑ T ∈ F, embeddedCurveClass J T) (embeddedCurveClass J S) =
      o.intersectionForm hn h (embeddedCurveClass J S) (embeddedCurveClass J S) := by
  classical
  rw [← Finset.add_sum_erase _ _ hS]
  simp only [map_add, LinearMap.add_apply]
  rw [o.intersectionForm_sum_embeddedCurveClass_eq_zero hn h fun T hT ↦
      hd (Finset.mem_of_mem_erase hT) hS (Finset.ne_of_mem_erase hT), add_zero]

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

/-- **Configurations in a good class through points off the exceptional images are good cycles.** On
a closed oriented four-manifold with a class `κ`, let `x` be a finite family of points missing the
exceptional candidates, on which `κ · [c] = -1`. Suppose that every candidate `c` of nonnegative
square contains at most `d(c) / 2` of the points, where `d(c) = c · c - κ · c`, and that every
candidate of negative square is exceptional. If `A` is good and the number of points is `d(A) / 2`,
the components of a configuration of pairwise disjoint candidates in class `A` through the points
form a good cycle. -/
theorem isGoodCycle_of_mem_pointConfigurations_of_forall_notMem {x : P → X}
    (hx : ∀ c ∈ s, c ∈ exceptionalImages J (o.intersectionForm hn h) → ∀ p, x p ∉ c)
    (hpts : ∀ c p, p ∈ pts c → x p ∈ c)
    (hκ : ∀ c ∈ s, c ∈ exceptionalImages J (o.intersectionForm hn h) →
      o.intersectionForm hn h κ (embeddedCurveClass J c) = -1)
    (hind : ∀ c ∈ s,
      0 ≤ o.intersectionForm hn h (embeddedCurveClass J c) (embeddedCurveClass J c) →
        2 * ((pts c).card : ℤ) ≤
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
  TauCeti.isGoodCycle_of_mem_pointConfigurations_of_forall_notMem (r := Disjoint)
    (fun _ _ _ _ hcd ↦ (o.intersectionForm_embeddedCurveClass_eq_zero_of_disjoint hn h hcd).ge)
    hx hpts hκ hind hexc hA hl hdim

end Points

end HomologicalOrientation

/-! ### Intersection number zero forces disjointness -/

namespace EmbeddedPseudoholomorphicCurve

open Bundle Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace E X] [IsManifold I ∞ X] {J : SmoothAlmostComplexStructure I X} {n : ℕ}
  (C D : EmbeddedPseudoholomorphicCurve J)

/-- **Embedded curves with intersection number zero and positive local evaluations are
disjoint.** Let `X` be a closed oriented four-manifold and `C`, `D` embedded pseudoholomorphic
curves meeting in finitely many points. Let `Φ : V → X` be a tube around `C` on a real vector
bundle `V` of rank two over its surface, with an integral Thom class `u`, and suppose the local
evaluations of `u` along `D` are positive at every point of `D⁻¹(C)`. If `[C] · [D] = 0`, then
`D` misses `C`. These local evaluations are the local intersection numbers of `D` with `C` up to
one global sign fixed by `u`, and equal them when `u` is the Thom class compatible with the
orientations (`TauCeti.exists_isThomClass_tubeShriek_intFundamentalClass_eq`). -/
theorem disjoint_range_of_intersectionForm_homologyClass_eq_zero
    (o : HomologicalOrientation X E n) (hE : Module.finrank ℝ E = n) (h : 2 + 2 = n)
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : C.carrier → Type}
    [TopologicalSpace (TotalSpace F V)] [∀ b, AddCommMonoid (V b)] [∀ b, Module ℝ (V b)]
    [∀ b, TopologicalSpace (V b)] [FiberBundle F V] [VectorBundle ℝ F V]
    {Φ : C(TotalSpace F V, X)} (hΦ : IsOpenEmbedding Φ)
    (hΦf : ∀ b, Φ (zeroSection F V b) = C.toContinuousMap b) (hF : Module.finrank ℝ F = 2)
    {u : (thomPair F V).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 2}
    (hu : IsThomClass F V (hF ▸ u))
    (hZ : (D.toContinuousMap ⁻¹' range C.toContinuousMap).Finite)
    (hpos : ∀ z ∈ D.toContinuousMap ⁻¹' range C.toContinuousMap,
      0 < ((complexHomologicalOrientation D.carrier).localEval (ModuleCat.of ℤ (ULift.{0} ℤ))
        ((tubeCohomologyIso (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) F V hΦ
          hΦf (isCompact_range C.toContinuousMap.continuous).isClosed 2).inv u)
        D.toContinuousMap z).down)
    (hCD : o.intersectionForm hE h C.homologyClass D.homologyClass = 0) :
    Disjoint (range D.toContinuousMap) (range C.toContinuousMap) :=
  -- `C.uliftIntHomologyIso_homologyClass` fills `hx` by unfolding: `C_*` is by definition the map
  -- of the singular homology functor on `C`
  -- (`ContinuousMap.singularHomologyMap_eq_singularHomologyFunctor_map`, proved by `rfl`), and
  -- the monoidal unit `𝟙_ (ModuleCat ℤ)` is by definition `ModuleCat.of ℤ ℤ`.
  disjoint_range_of_intersectionForm_mapFundamentalClass_eq_zero o hE hΦ hΦf
    (isCompact_range C.toContinuousMap.continuous).isClosed D.toContinuousMap
    (complexHomologicalOrientation C.carrier) Complex.finrank_real_complex
    (complexHomologicalOrientation D.carrier) Complex.finrank_real_complex hF h
    C.uliftIntHomologyIso_homologyClass hZ hu hpos (D.homologyClass_def ▸ hCD)

end EmbeddedPseudoholomorphicCurve

end TauCeti
