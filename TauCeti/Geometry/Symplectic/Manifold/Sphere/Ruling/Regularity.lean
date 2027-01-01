/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Euclidean.Finrank
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Basic
public import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.MarkedEvaluation
public import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.SelfIntersection
public import TauCeti.Geometry.Symplectic.Manifold.Sphere.Ruling.Moduli
import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Duality.Support
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.Instances.OnePoint.Degree
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Regularity

/-!
# Automatic regularity of the ruling spheres of `S² × S²`

Let `S² = OnePoint ℂ` be the Riemann sphere and let `J` be any almost complex structure on
`S² × S²`. This file proves that an embedded `J`-holomorphic sphere `f : S² → S² × S²` of bidegree
`(m, n)` with `m n = 0`, for instance in one of the ruling classes `A = [S² × pt]` and
`B = [pt × S²]`, is regular.

**Square zero.** If `m n = 0`, one component of `f` has degree zero, so it is null-homotopic by
Hopf's theorem (`ContMDiff.degree_onePoint_eq_zero_iff_nullhomotopic`). Moving that
component to two different constants makes `f` disjoint from itself, so the class of `f` has square
zero. This only uses that `f` is `C¹`
(`ContMDiff.intersectionForm_mapFundamentalClass_self_eq_zero_of_degree_mul_eq_zero`), and in the
same way two spheres whose first (or second) components both have degree zero have intersection
number zero (`ContMDiff.intersectionForm_mapFundamentalClass_eq_zero_of_degree_fst_eq_zero`,
`ContMDiff.intersectionForm_mapFundamentalClass_eq_zero_of_degree_snd_eq_zero`). For an embedded
curve
(`TauCeti.SmoothEmbedding.intersectionForm_homologyClass_self_eq_zero_of_degree_mul_eq_zero`)
the complex normal line bundle of `f` therefore has degree zero
(`TauCeti.SmoothEmbedding.normalChernNumber_eq_zero_of_degree_mul_eq_zero`).

**Regularity.** By automatic regularity of embedded spheres in four-manifolds
(`TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Regularity`), the linearized operator `D_f` is
then onto, with a kernel of real dimension `8`, for every `J`: no genericity is needed. Six of these
dimensions are the infinitesimal automorphisms of `S²`. The remaining two are transverse to the
sphere: the linearization `(ξ, v) ↦ ξ y + df_y v` of the one-marked evaluation map is onto, and its
kernel is the space of infinitesimal reparametrizations. This is the linear statement behind the
evaluation map of the one-marked moduli space
`TauCeti.bidegreeMarkedSphereModuli J 1 0` being a local diffeomorphism. That moduli space is not
given a smooth structure here; the openness of its evaluation map at embedded spheres is proved in
`TauCeti.Geometry.Symplectic.Manifold.Sphere.Ruling.Evaluation`. If `J` is tamed by an equal-area
split form of positive area, then both ruling classes contain `J`-holomorphic spheres, all such
spheres are embedded (`TauCeti.Geometry.Symplectic.Manifold.Sphere.Ruling.Existence`), and they are
the leaves of two smooth transverse rulings
(`TauCeti.Geometry.Symplectic.Manifold.Sphere.Ruling.Smooth`).

## Main results

* `ContMDiff.intersectionForm_mapFundamentalClass_eq_zero_of_degree_fst_eq_zero` and
  `ContMDiff.intersectionForm_mapFundamentalClass_eq_zero_of_degree_snd_eq_zero`: two `C¹` spheres
  whose first (or second) components both have degree zero have intersection number zero.
* `ContMDiff.intersectionForm_mapFundamentalClass_self_eq_zero_of_degree_mul_eq_zero`: a `C¹` sphere
  of bidegree `(m, n)`, `m n = 0`, has square zero.
* `TauCeti.SmoothEmbedding.normalChernNumber_eq_zero_of_degree_mul_eq_zero`: the normal bundle has
  degree zero.
* `TauCeti.SmoothEmbedding.linearizedCauchyRiemannSmoothL_surjective_of_degree_mul_eq_zero` and
  `TauCeti.SmoothEmbedding.`
  `sobolevL_linearizedCauchyRiemannOperator_surjective_of_degree_mul_eq_zero`: regularity on smooth
  sections and in Sobolev spaces.
* `TauCeti.SmoothEmbedding.`
  `finrank_ker_linearizedCauchyRiemannSmoothL_eq_eight_of_degree_mul_eq_zero`: the kernel of `D_f`
  has dimension `8`.
* `TauCeti.SmoothEmbedding.markedEvaluationLinearization_surjective_of_degree_mul_eq_zero` and
  `TauCeti.SmoothEmbedding.`
  `exact_markedInfinitesimalReparametrization_markedEvaluationLinearization_of_degree_mul_eq_zero`:
  the linearized one-marked evaluation map.
* `TauCeti.exists_smoothEmbedding_regular_of_mem_bidegreeMarkedSphereModuli`: for a point `[u, z]`
  of the moduli space of bidegree `(m, n)`, `m n = 0`, with `u` an injective immersion, `u` is a
  smooth embedding, `D_u` is onto on smooth sections, and the linearized one-marked evaluation map
  at `z` is onto with kernel the infinitesimal reparametrizations.

## References

* M. Gromov, *Pseudo holomorphic curves in symplectic manifolds*, Inventiones Mathematicae 82
  (1985), 307–347, §2.4 (the rulings of `S² × S²`).
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Lemma 3.3.3 and Section 9.4.
-/

public section

noncomputable section

open Bundle Function Module MeasureTheory TauCeti.SmoothAlmostComplexStructure
open scoped Manifold ContDiff ENNReal MatrixGroups TauCeti.ComplexManifold

namespace TauCeti

attribute [local instance] Complex.finrank_real_complex_fact

attribute [local instance low] chartedSpaceProd

/-- `S² × S²` with its product charts, read with values in the normed space `ℂ × ℂ` as embedded
pseudoholomorphic curves require. -/
local instance instIsManifoldProdRulingRegularity :
    IsManifold (H := ℂ × ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ (OnePoint ℂ × OnePoint ℂ) :=
  IsManifold.prod (OnePoint ℂ) (OnePoint ℂ)

/-- The product model of `ℂ × ℂ`, read with values in the normed space `ℂ × ℂ`, has no boundary. -/
local instance instBoundarylessProdRulingRegularity :
    ModelWithCorners.Boundaryless (H := ℂ × ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) :=
  ModelWithCorners.range_eq_univ_prod _ _

/-- The orientation of the Riemann sphere as a complex manifold. -/
local notation "oS" => (Manifold.Orientation.reindex
  (finCongr (Eq.trans (Eq.symm (finrank_real_of_complex ℂ)) Complex.finrank_real_complex))
  (complexManifoldOrientation ℂ (OnePoint ℂ)))

/-! ### Spheres of bidegree `(m, n)` with `m n = 0` have square zero -/

/-- **Two spheres whose first components have degree zero have intersection number zero** in
`S² × S²`: if the first components of the `C¹` maps `u, v : S² → S² × S²` have degree `0`, then
`u_*[S²] · v_*[S²] = 0`, for every orientation of `S² × S²`. -/
theorem _root_.ContMDiff.intersectionForm_mapFundamentalClass_eq_zero_of_degree_fst_eq_zero
    {u v : C(OnePoint ℂ, OnePoint ℂ × OnePoint ℂ)}
    (hu : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 1 u)
    (hv : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 1 v)
    (hu0 : degree oS oS (Prod.fst ∘ u) = 0) (hv0 : degree oS oS (Prod.fst ∘ v) = 0)
    (o : HomologicalOrientation (OnePoint ℂ × OnePoint ℂ) (ℂ × ℂ) 4) :
    o.intersectionForm finrank_real_complex_prod rfl
      ((complexHomologicalOrientation (OnePoint ℂ)).mapFundamentalClass
        Complex.finrank_real_complex u)
      ((complexHomologicalOrientation (OnePoint ℂ)).mapFundamentalClass
        Complex.finrank_real_complex v) = 0 :=
  o.intersectionForm_mapFundamentalClass_eq_zero_of_nullhomotopic_fst _ _ _ _ _ rfl
    ((ContMDiff.degree_onePoint_eq_zero_iff_nullhomotopic (u := ContinuousMap.fst.comp u)
      (contMDiff_fst.comp hu)).1 hu0)
    ((ContMDiff.degree_onePoint_eq_zero_iff_nullhomotopic (u := ContinuousMap.fst.comp v)
      (contMDiff_fst.comp hv)).1 hv0)

/-- **Two spheres whose second components have degree zero have intersection number zero** in
`S² × S²`: if the second components of the `C¹` maps `u, v : S² → S² × S²` have degree `0`, then
`u_*[S²] · v_*[S²] = 0`, for every orientation of `S² × S²`. -/
theorem _root_.ContMDiff.intersectionForm_mapFundamentalClass_eq_zero_of_degree_snd_eq_zero
    {u v : C(OnePoint ℂ, OnePoint ℂ × OnePoint ℂ)}
    (hu : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 1 u)
    (hv : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 1 v)
    (hu0 : degree oS oS (Prod.snd ∘ u) = 0) (hv0 : degree oS oS (Prod.snd ∘ v) = 0)
    (o : HomologicalOrientation (OnePoint ℂ × OnePoint ℂ) (ℂ × ℂ) 4) :
    o.intersectionForm finrank_real_complex_prod rfl
      ((complexHomologicalOrientation (OnePoint ℂ)).mapFundamentalClass
        Complex.finrank_real_complex u)
      ((complexHomologicalOrientation (OnePoint ℂ)).mapFundamentalClass
        Complex.finrank_real_complex v) = 0 :=
  o.intersectionForm_mapFundamentalClass_eq_zero_of_nullhomotopic_snd _ _ _ _ _ rfl
    ((ContMDiff.degree_onePoint_eq_zero_iff_nullhomotopic (u := ContinuousMap.snd.comp u)
      (contMDiff_snd.comp hu)).1 hu0)
    ((ContMDiff.degree_onePoint_eq_zero_iff_nullhomotopic (u := ContinuousMap.snd.comp v)
      (contMDiff_snd.comp hv)).1 hv0)

/-- **Spheres of bidegree `(m, n)` with `m n = 0` have square zero** in `S² × S²`: if the components
of a `C¹` map `u : S² → S² × S²` have degrees `m` and `n` with `m n = 0`, then the class `u_*[S²]`
has square zero, for every orientation of `S² × S²`. -/
theorem _root_.ContMDiff.intersectionForm_mapFundamentalClass_self_eq_zero_of_degree_mul_eq_zero
    {u : C(OnePoint ℂ, OnePoint ℂ × OnePoint ℂ)}
    (hu : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 1 u)
    (hdeg : degree oS oS (Prod.fst ∘ u) * degree oS oS (Prod.snd ∘ u) = 0)
    (o : HomologicalOrientation (OnePoint ℂ × OnePoint ℂ) (ℂ × ℂ) 4) :
    o.intersectionForm finrank_real_complex_prod rfl
      ((complexHomologicalOrientation (OnePoint ℂ)).mapFundamentalClass
        Complex.finrank_real_complex u)
      ((complexHomologicalOrientation (OnePoint ℂ)).mapFundamentalClass
        Complex.finrank_real_complex u) = 0 :=
  (mul_eq_zero.1 hdeg).elim
    (fun h ↦ hu.intersectionForm_mapFundamentalClass_eq_zero_of_degree_fst_eq_zero hu h h o)
    (fun h ↦ hu.intersectionForm_mapFundamentalClass_eq_zero_of_degree_snd_eq_zero hu h h o)

variable {J : SmoothAlmostComplexStructure (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ)}
  (f : SmoothEmbedding 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ (OnePoint ℂ) (OnePoint ℂ × OnePoint ℂ))
  (hf : IsPseudoholomorphic (ofComplexManifold ℂ (OnePoint ℂ)) J f)
  (hdeg : degree oS oS (Prod.fst ∘ f) * degree oS oS (Prod.snd ∘ f) = 0)

include hdeg in
/-- **Embedded spheres of bidegree `(m, n)` with `m n = 0` have square zero** in `S² × S²`, for
every almost complex structure `J` and every orientation of `S² × S²`: the case of embedded curves
of `ContMDiff.intersectionForm_mapFundamentalClass_self_eq_zero_of_degree_mul_eq_zero`. -/
theorem SmoothEmbedding.intersectionForm_homologyClass_self_eq_zero_of_degree_mul_eq_zero
    (o : HomologicalOrientation (OnePoint ℂ × OnePoint ℂ) (ℂ × ℂ) 4) :
    o.intersectionForm finrank_real_complex_prod rfl
      (EmbeddedPseudoholomorphicCurve.ofSmoothEmbedding f hf).homologyClass
      (EmbeddedPseudoholomorphicCurve.ofSmoothEmbedding f hf).homologyClass = 0 := by
  let u : C(OnePoint ℂ, OnePoint ℂ × OnePoint ℂ) := ⟨f, f.contMDiff.continuous⟩
  have hu : (EmbeddedPseudoholomorphicCurve.ofSmoothEmbedding f hf).toContinuousMap = u :=
    ContinuousMap.ext fun x ↦
      congrFun (EmbeddedPseudoholomorphicCurve.coe_toContinuousMap _) x
  rw [EmbeddedPseudoholomorphicCurve.homologyClass_def, hu]
  exact ContMDiff.intersectionForm_mapFundamentalClass_self_eq_zero_of_degree_mul_eq_zero
    (f.contMDiff.of_le (by simp)) hdeg o

include hdeg in
/-- **Embedded spheres of bidegree `(m, n)` with `m n = 0` have normal Chern number zero** in
`S² × S²`, for every almost complex structure. -/
theorem SmoothEmbedding.normalChernNumber_eq_zero_of_degree_mul_eq_zero :
    (EmbeddedPseudoholomorphicCurve.ofSmoothEmbedding f hf).normalChernNumber
      finrank_real_complex_prod = 0 :=
  (EmbeddedPseudoholomorphicCurve.intersectionForm_homologyClass_self_eq_zero_iff _
    ((J.orientation finrank_real_complex_prod).toHomologicalOrientation finrank_real_complex_prod)
      finrank_real_complex_prod).1
    (f.intersectionForm_homologyClass_self_eq_zero_of_degree_mul_eq_zero hf hdeg _)

/-! ### Regularity -/

variable (G' : Type*) [NormedAddCommGroup G'] [NormedSpace ℂ G'] [FiniteDimensional ℂ G']
  [Fact (finrank ℝ (ℂ × ℂ) = 2 * finrank ℂ G')]

/-- The complex structure `x ↦ J (f x)` on the pullback of the tangent bundle along `f`. -/
local notation "Jf" => (SmoothAlmostComplexStructure.pullbackComplexStructure J f.toContMDiffMap)

/-- `f^*(T(S² × S²), J)` as a real vector bundle, by restriction of scalars. -/
local instance instVectorBundleRealPullbackRulingRegularity : VectorBundle ℝ G' (Jf).Fiber :=
  VectorBundle.restrictScalars ℝ ℂ G' (Jf).Fiber

include hdeg in
/-- **The ruling spheres are regular for every `J`.** The linearized operator of an embedded
`J`-holomorphic sphere of bidegree `(m, n)` with `m n = 0` in `S² × S²` is onto on smooth
sections. -/
theorem SmoothEmbedding.linearizedCauchyRiemannSmoothL_surjective_of_degree_mul_eq_zero :
    Surjective (linearizedCauchyRiemannSmoothL G' (f := f.toContMDiffMap) hf) := by
  have h := f.intersectionForm_homologyClass_self_eq_zero_of_degree_mul_eq_zero hf hdeg
    ((J.orientation finrank_real_complex_prod).toHomologicalOrientation finrank_real_complex_prod)
  exact f.linearizedCauchyRiemannSmoothL_surjective_of_neg_one_le_intersectionForm G' hf
    finrank_real_complex_prod RiemannSurface.genus_onePoint_complex (by rw [h]; norm_num)

include hdeg in
/-- **The ruling spheres are regular in Sobolev spaces for every `J`.** The realization
`W^{1,p} → Lᵖ`, `1 < p < ∞`, of the linearized operator of an embedded `J`-holomorphic sphere of
bidegree `(m, n)` with `m n = 0` in `S² × S²` is onto. -/
theorem SmoothEmbedding.sobolevL_linearizedCauchyRiemannOperator_surjective_of_degree_mul_eq_zero
    (A : FiniteBundleAtlas ℂ (OnePoint ℂ) G' (Jf).Fiber) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hp_top : p ≠ ⊤) :
    Surjective ((isRealCauchyRiemannOperator_linearizedCauchyRiemannOperator f.toContMDiffMap J G'
        hf).sobolevL A
      (contMDiffCovariantDerivativeOn_linearizedCauchyRiemannOperator f.toContMDiffMap J G' hf)
      volume p) := by
  have h := f.intersectionForm_homologyClass_self_eq_zero_of_degree_mul_eq_zero hf hdeg
    ((J.orientation finrank_real_complex_prod).toHomologicalOrientation finrank_real_complex_prod)
  exact f.sobolevL_linearizedCauchyRiemannOperator_surjective_of_neg_one_le_intersectionForm G' hf
    finrank_real_complex_prod RiemannSurface.genus_onePoint_complex (by rw [h]; norm_num) A hp
    hp_top

include hdeg in
/-- **The ruling spheres have an eight-dimensional space of deformations** for every `J`: the kernel
of the linearized operator of an embedded `J`-holomorphic sphere of bidegree `(m, n)` with `m n = 0`
in `S² × S²` has real dimension `8`, six for the infinitesimal automorphisms of the domain and two
for the normal deformations. -/
theorem SmoothEmbedding.finrank_ker_linearizedCauchyRiemannSmoothL_eq_eight_of_degree_mul_eq_zero :
    finrank ℝ (LinearMap.ker (linearizedCauchyRiemannSmoothL G' (f := f.toContMDiffMap) hf)) =
      8 := by
  have h := f.intersectionForm_homologyClass_self_eq_zero_of_degree_mul_eq_zero hf hdeg
    ((J.orientation finrank_real_complex_prod).toHomologicalOrientation finrank_real_complex_prod)
  have hk := f.finrank_ker_linearizedCauchyRiemannSmoothL_eq_of_neg_one_le_intersectionForm G' hf
    finrank_real_complex_prod RiemannSurface.genus_onePoint_complex (by rw [h]; norm_num)
  rw [h] at hk
  exact_mod_cast hk

include hdeg in
/-- **The ruling spheres sweep out `S² × S²` to first order**: for an embedded `J`-holomorphic
sphere of bidegree `(m, n)` with `m n = 0` in `S² × S²`, the linearized one-marked evaluation map
is onto. -/
theorem SmoothEmbedding.markedEvaluationLinearization_surjective_of_degree_mul_eq_zero
    (y : OnePoint ℂ) :
    Surjective (markedEvaluationLinearization G' (f := f.toContMDiffMap) hf y) := by
  have h := f.intersectionForm_homologyClass_self_eq_zero_of_degree_mul_eq_zero hf hdeg
    ((J.orientation finrank_real_complex_prod).toHomologicalOrientation finrank_real_complex_prod)
  exact f.markedEvaluationLinearization_surjective_of_intersectionForm_nonneg G' hf
    finrank_real_complex_prod RiemannSurface.genus_onePoint_complex h.ge y

namespace SmoothEmbedding

include hdeg in
/-- **The one-marked evaluation of the ruling spheres is injective to first order, modulo
reparametrization**: for an embedded `J`-holomorphic sphere of bidegree `(m, n)` with `m n = 0` in
`S² × S²`, the kernel of the linearized one-marked evaluation map is the space of infinitesimal
reparametrizations. -/
theorem
    exact_markedInfinitesimalReparametrization_markedEvaluationLinearization_of_degree_mul_eq_zero
    (y : OnePoint ℂ) :
    Exact (markedInfinitesimalReparametrization G' (f := f.toContMDiffMap) hf y)
      (markedEvaluationLinearization G' (f := f.toContMDiffMap) hf y) := by
  have h := f.intersectionForm_homologyClass_self_eq_zero_of_degree_mul_eq_zero hf hdeg
    ((J.orientation finrank_real_complex_prod).toHomologicalOrientation finrank_real_complex_prod)
  exact
exact_markedInfinitesimalReparametrization_markedEvaluationLinearization_of_intersectionForm_nonpos
      G' f hf finrank_real_complex_prod h.le y

end SmoothEmbedding

open SmoothEmbedding in
/-- **Regularity at the embedded points of the one-marked moduli space.** Let `[u, z]` be a point of
the moduli space of `J`-holomorphic spheres of bidegree `(m, n)` in `S² × S²` with `m n = 0`, for
instance in a ruling class, and let `u` be an injective immersion. Then `u` is a smooth embedding,
its linearized operator is onto, and the linearized one-marked evaluation map at `z` is onto with
kernel the infinitesimal reparametrizations. -/
theorem exists_smoothEmbedding_regular_of_mem_bidegreeMarkedSphereModuli {m n : ℤ} (hmn : m * n = 0)
    {u : NonconstantMap (OnePoint ℂ) (OnePoint ℂ × OnePoint ℂ)} {z : OnePoint ℂ}
    (hu : Quotient.mk _ (u, z) ∈ bidegreeMarkedSphereModuli J m n) (hinj : Injective u)
    (himm : ∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) u x)) :
    ∃ (f : SmoothEmbedding 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ (OnePoint ℂ)
        (OnePoint ℂ × OnePoint ℂ))
      (hf : IsPseudoholomorphic (ofComplexManifold ℂ (OnePoint ℂ)) J f), ⇑f = u ∧
        Surjective (linearizedCauchyRiemannSmoothL G' (f := f.toContMDiffMap) hf) ∧
        Surjective (markedEvaluationLinearization G' (f := f.toContMDiffMap) hf z) ∧
        Exact (markedInfinitesimalReparametrization G' (f := f.toContMDiffMap) hf z)
          (markedEvaluationLinearization G' (f := f.toContMDiffMap) hf z) := by
  obtain ⟨hsm, hhol, hm, hn⟩ := mk_mem_bidegreeMarkedSphereModuli_iff.1 hu
  let f : SmoothEmbedding 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ (OnePoint ℂ)
      (OnePoint ℂ × OnePoint ℂ) :=
    { toContMDiffMap := ⟨u, hsm⟩
      isSmoothEmbedding_toFun := (hsm.isImmersion_of_injective_mfderiv (by simp)
        himm).isSmoothEmbedding_of_isProperMap hinj hsm.continuous.isProperMap }
  have hdeg : degree oS oS (Prod.fst ∘ f) * degree oS oS (Prod.snd ∘ f) = 0 :=
    (congrArg₂ _ hm hn).trans hmn
  exact ⟨f, hhol, rfl,
    f.linearizedCauchyRiemannSmoothL_surjective_of_degree_mul_eq_zero hhol hdeg G',
    f.markedEvaluationLinearization_surjective_of_degree_mul_eq_zero hhol hdeg G' z,
    exact_markedInfinitesimalReparametrization_markedEvaluationLinearization_of_degree_mul_eq_zero
      f hhol hdeg G' z⟩

end TauCeti
