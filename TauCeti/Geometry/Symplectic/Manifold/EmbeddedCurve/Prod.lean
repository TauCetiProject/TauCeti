/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Euclidean.Finrank
public import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Genus
public import TauCeti.Geometry.Manifold.Instances.AddCircle.RectangularLattice.Basic
public import TauCeti.Geometry.Manifold.IsManifold.Prod
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Slice
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.LatticeQuotient
import TauCeti.Geometry.Manifold.ModelWithCorners.Perfect
import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Intersection

/-!
# The fibres of a product of two Riemann surfaces

Let `S` and `N` be compact connected Riemann surfaces and give `X = S × N` its product complex
structure `J`, a complex manifold modelled on `ℂ × ℂ` through the product charts
(`TauCeti.chartedSpaceProd`, used here as a local instance). For every `p ∈ N` the fibre
`S × {p}` is the image of the embedded `J`-holomorphic curve `z ↦ (z, p)`
(`TauCeti.prodMkLeftCurve`). Its smooth embedding is the horizontal slice
`TauCeti.SmoothEmbedding.prodMkLeft`, up to the equality `modelWithCornersSelf_prod` of models
(`TauCeti.prodMkLeftCurve_toSmoothEmbedding`), so the slice API describes its tangent and normal
directions. This file computes the numerical data of these curves that Taubes's count of embedded
curves uses.

* **All fibres have the same class.** The maps `z ↦ (z, p)` and `z ↦ (z, q)` are homotopic, since
  `N` is path connected, so the fibres have the same class `A ∈ H₂(X; ℤ)`
  (`TauCeti.homologyClass_prodMkLeftCurve`), which is also the class of the image `S × {p}`
  (`TauCeti.embeddedCurveClass_univ_prod_singleton`).
* **The fibres have square zero.** Two distinct fibres are disjoint and have the same class, so
  `A · A = 0` for every orientation of `X`
  (`TauCeti.intersectionForm_homologyClass_prodMkLeftCurve_eq_zero`).
* **The canonical class on a fibre.** For a curve of square zero, the adjunction identity reads
  `⟨c₁(TX, J), A⟩ = 2 - 2g`, where `g` is the genus of `S`
  (`TauCeti.singularKronecker_firstChernClass_homologyClass_prodMkLeftCurve`). In particular,
  when `S` is a complex torus `ℂ ⧸ (aℤ + biℤ)`, as for `T² × S²` with `N` the Riemann sphere, the
  fibres are square-zero tori orthogonal to the canonical class `κ = -c₁(TX, J)`
  (`TauCeti.`
  `singularKronecker_firstChernClass_homologyClass_prodMkLeftCurve_rectangularLattice_eq_zero`),
  so the index `A · A - κ · A` of their class vanishes.
* **Configurations of fibres.** Since distinct fibres are disjoint, every finitely supported
  family of fibres with positive multiplicities is a configuration of embedded curves, in the
  class `(∑ m_a) • A`
  (`TauCeti.mem_embeddedCurveConfigurations_sum_smul_homologyClass_prodMkLeftCurve`).
  Square-zero tori orthogonal to `κ` are the curves which Taubes's count admits with
  multiplicities above one, and the fibre tori of `T² × S²` are the standard example.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  44 (1996), 818–893.
* D. McDuff, *Lectures on Gromov invariants for symplectic 4-manifolds*, arXiv:dg-ga/9606005,
  §5 (the tori of `S² × T²`).
-/

public section

noncomputable section

open Set Function Module
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

attribute [local instance] chartedSpaceProd isManifold_chartedSpaceProd

variable {S N : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [IsManifold 𝓘(ℂ) ∞ S] [TopologicalSpace N] [ChartedSpace ℂ N] [IsManifold 𝓘(ℂ) ∞ N]

-- The body is exposed so that the parametrizing surface of the curve is, by definition, `S`:
-- statements about the genus of the curve need this to typecheck.
variable (S) [CompactSpace S] [ConnectedSpace S] in
/-- **The fibre `S × {p}` of a product of Riemann surfaces**, as an embedded pseudoholomorphic
curve of `S × N` for its product complex structure, parametrized by `z ↦ (z, p)`. -/
@[expose] def prodMkLeftCurve (p : N) :
    EmbeddedPseudoholomorphicCurve (ofComplexManifold (ℂ × ℂ) (S × N)) where
  carrier := S
  toFun z := (z, p)
  isImmersion := by
    have h := (isSmoothEmbedding_prodMkLeft (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ)) (n := 1) (B := S)
      p).isImmersion
    rw [← modelWithCornersSelf_prod] at h
    exact h
  injective _ _ h := congrArg Prod.fst h
  isPseudoholomorphic := isPseudoholomorphic_ofComplexManifold_iff.2 <| by
    rw [modelWithCornersSelf_prod]
    exact mdifferentiable_id.prodMk mdifferentiable_const

variable [CompactSpace S] [ConnectedSpace S]

/-- The fibre curve through `p` is parametrized by `z ↦ (z, p)`. -/
@[simp]
theorem prodMkLeftCurve_toFun (p : N) (z : S) : (prodMkLeftCurve S p).toFun z = (z, p) :=
  (rfl)

/-- The fibre curve through `p`, as a continuous map, is `z ↦ (z, p)`. -/
theorem prodMkLeftCurve_toContinuousMap (p : N) :
    (prodMkLeftCurve S p).toContinuousMap = (ContinuousMap.id S).prodMk (ContinuousMap.const S p) :=
  ContinuousMap.ext fun z ↦ congrFun (EmbeddedPseudoholomorphicCurve.coe_toContinuousMap _) z

/-- The image of the fibre curve through `p` is the fibre `S × {p}`. -/
@[simp]
theorem range_prodMkLeftCurve_toFun (p : N) :
    range (prodMkLeftCurve S p).toFun = univ ×ˢ {p} := by
  rw [univ_prod, preimage_snd_singleton_eq_range]
  -- The parametrization is `(·, p)` by definition (`TauCeti.prodMkLeftCurve_toFun`).
  rfl

/-- The fibre `S × {p}` is an embedded pseudoholomorphic image. -/
theorem isEmbeddedPseudoholomorphicImage_univ_prod_singleton (p : N) :
    IsEmbeddedPseudoholomorphicImage (ofComplexManifold (ℂ × ℂ) (S × N)) (univ ×ˢ {p}) :=
  isEmbeddedPseudoholomorphicImage_iff.2 ⟨prodMkLeftCurve S p, range_prodMkLeftCurve_toFun p⟩

/-- **All fibres have the same class.** For a connected surface `N`, the fibre curves through any
two points `p` and `q` have the same class in `H₂(S × N; ℤ)`. -/
theorem homologyClass_prodMkLeftCurve [ConnectedSpace N] (p q : N) :
    (prodMkLeftCurve S p).homologyClass = (prodMkLeftCurve S q).homologyClass := by
  have := ChartedSpace.locallyPathConnectedSpace ℂ N
  have : PathConnectedSpace N := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  rw [EmbeddedPseudoholomorphicCurve.homologyClass_def,
    EmbeddedPseudoholomorphicCurve.homologyClass_def, prodMkLeftCurve_toContinuousMap,
    prodMkLeftCurve_toContinuousMap]
  exact HomologicalOrientation.mapFundamentalClass_eq_of_homotopic _ _
    ⟨(ContinuousMap.Homotopy.refl (ContinuousMap.id S)).prod
      (ContinuousMap.homotopic_const_iff.2 (PathConnectedSpace.joined p q)).some⟩

variable [T2Space N]

/-- The smooth embedding of the fibre curve through `p` is the horizontal slice
`TauCeti.SmoothEmbedding.prodMkLeft` through `p`. The two are only heterogeneously equal: the
curve is modelled on `𝓘(ℝ, ℂ × ℂ)` and the slice on `𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)`, and these models are
equal (`modelWithCornersSelf_prod`) but not definitionally. -/
theorem prodMkLeftCurve_toSmoothEmbedding (p : N) :
    HEq (prodMkLeftCurve S p).toSmoothEmbedding
      (SmoothEmbedding.prodMkLeft 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (B := S) p) := by
  have key : ∀ I : ModelWithCorners ℝ (ℂ × ℂ) (ℂ × ℂ), I = 𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ) →
      ∀ f : SmoothEmbedding 𝓘(ℝ, ℂ) I ∞ (prodMkLeftCurve S p).carrier (S × N),
        (∀ z, f z = (z, p)) → HEq f (SmoothEmbedding.prodMkLeft 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (B := S) p) := by
    rintro _ rfl f h
    exact heq_of_eq <| SmoothEmbedding.ext fun z ↦
      (h z).trans (SmoothEmbedding.prodMkLeft_apply (B := S) p z).symm
  exact key _ modelWithCornersSelf_prod _ fun z ↦
    congrFun (EmbeddedPseudoholomorphicCurve.coe_toSmoothEmbedding _) z

/-- The class of the fibre `S × {p}` is the class of the fibre curve through any point `q`. -/
theorem embeddedCurveClass_univ_prod_singleton [ConnectedSpace N] (p q : N) :
    embeddedCurveClass (ofComplexManifold (ℂ × ℂ) (S × N)) (univ ×ˢ {p}) =
      (prodMkLeftCurve S q).homologyClass := by
  rw [← range_prodMkLeftCurve_toFun, embeddedCurveClass_range, homologyClass_prodMkLeftCurve]

/-- **Configurations of fibres.** A finitely supported family `l` of fibres `S × {p}` with
positive multiplicities is a configuration of embedded pseudoholomorphic curves of `S × N`, in the
class `(∑_a l a) • A`, where `A` is the class of a fibre: distinct fibres are disjoint. -/
theorem mem_embeddedCurveConfigurations_sum_smul_homologyClass_prodMkLeftCurve
    [ConnectedSpace N] {l : Set (S × N) →₀ ℕ} (hl : ∀ T ∈ l.support, ∃ p : N, T = univ ×ˢ {p})
    (q : N) :
    l ∈ embeddedCurveConfigurations (ofComplexManifold (ℂ × ℂ) (S × N))
      ((∑ T ∈ l.support, l T) • (prodMkLeftCurve S q).homologyClass) := by
  refine mem_embeddedCurveConfigurations.2
    ⟨fun T hT ↦ ?_, fun T hT T' hT' hTT' ↦ ?_, ?_⟩
  · obtain ⟨p, rfl⟩ := hl T hT
    exact isEmbeddedPseudoholomorphicImage_univ_prod_singleton p
  · obtain ⟨p, rfl⟩ := hl T hT
    obtain ⟨p', rfl⟩ := hl T' hT'
    exact disjoint_prod.2 (Or.inr (disjoint_singleton.2 fun h ↦ hTT' (h ▸ rfl)))
  · rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    obtain ⟨p, rfl⟩ := hl T hT
    rw [embeddedCurveClass_univ_prod_singleton p q]

variable [CompactSpace N] [ConnectedSpace N]

/-- **The fibres have square zero.** For every orientation of the closed four-manifold `S × N`,
the classes of any two fibres pair to zero; in particular `A · A = 0` for the class `A` of a fibre.
Distinct fibres are disjoint and have the same class. -/
theorem intersectionForm_homologyClass_prodMkLeftCurve_eq_zero
    (o : HomologicalOrientation (S × N) (ℂ × ℂ) 4) (p q : N) :
    o.intersectionForm finrank_real_complex_prod rfl (prodMkLeftCurve S p).homologyClass
      (prodMkLeftCurve S q).homologyClass = 0 := by
  have : Infinite N := 𝓘(ℝ, ℂ).infinite_of_nontrivial (M := N)
  obtain ⟨r, hr⟩ := exists_ne p
  rw [homologyClass_prodMkLeftCurve q r, ← embeddedCurveClass_range, ← embeddedCurveClass_range]
  refine o.intersectionForm_embeddedCurveClass_eq_zero_of_disjoint finrank_real_complex_prod rfl ?_
  rw [range_prodMkLeftCurve_toFun, range_prodMkLeftCurve_toFun]
  exact disjoint_prod.2 (Or.inr (disjoint_singleton.2 hr.symm))

variable (G' : Type) [NormedAddCommGroup G'] [NormedSpace ℂ G'] [FiniteDimensional ℂ G']
  [Fact (finrank ℝ (ℂ × ℂ) = 2 * finrank ℂ G')]

open EmbeddedPseudoholomorphicCurve in
/-- **The first Chern class on a fibre.** The first Chern class of the tangent bundle of `S × N`,
with its product complex structure, evaluates on the class of a fibre to the Euler characteristic
`2 - 2g` of `S`, where `g` is the genus of `S`: this is the adjunction identity of a curve of
square zero. -/
theorem singularKronecker_firstChernClass_homologyClass_prodMkLeftCurve (p : N) :
    (((TopCat.of (S × N)).singularKronecker ℤ 2
        (firstChernClass G' ((ofComplexManifold (ℂ × ℂ) (S × N)).toContMDiff ⊤
          ).toContinuousComplexStructure.Fiber)).hom
          (prodMkLeftCurve S p).homologyClass).down =
      2 - 2 * (RiemannSurface.genus S : ℤ) := by
  have hE' : 2 * finrank ℂ (ℂ × ℂ) = 3 + 1 := by
    rw [finrank_prod, finrank_self]
  -- Any orientation of `S × N` will do; the complex orientation is one.
  let o : HomologicalOrientation (S × N) (ℂ × ℂ) 4 :=
    ((complexManifoldOrientation (ℂ × ℂ) (S × N)).reindex (finCongr hE')).toHomologicalOrientation
      (n := 3) finrank_real_complex_prod
  exact singularKronecker_firstChernClass_homologyClass_eq_of_intersectionForm_self_eq_zero _ G' o
    finrank_real_complex_prod (intersectionForm_homologyClass_prodMkLeftCurve_eq_zero o p p)

omit [T2Space S] [CompactSpace S] [ConnectedSpace S] in
/-- **The fibre tori of `T² × N` are orthogonal to the canonical class.** When `S` is the complex
torus `ℂ ⧸ (aℤ + biℤ)`, for instance in `T² × S²` with `N` the Riemann sphere, the first Chern
class of `T² × N` vanishes on the class of every fibre torus `T² × {p}`. -/
theorem singularKronecker_firstChernClass_homologyClass_prodMkLeftCurve_rectangularLattice_eq_zero
    {a b : ℝ} [Fact (0 < a)] [Fact (0 < b)] (p : N) :
    (((TopCat.of ((ℂ ⧸ rectangularLattice a b) × N)).singularKronecker ℤ 2
        (firstChernClass G' ((ofComplexManifold (ℂ × ℂ) ((ℂ ⧸ rectangularLattice a b) × N)
          ).toContMDiff ⊤).toContinuousComplexStructure.Fiber)).hom
          (prodMkLeftCurve (ℂ ⧸ rectangularLattice a b) p).homologyClass).down = 0 := by
  rw [singularKronecker_firstChernClass_homologyClass_prodMkLeftCurve,
    AddSubgroup.genus_quotient]
  norm_num

end TauCeti
