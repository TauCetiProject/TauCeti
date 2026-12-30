/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.Constraint
public import TauCeti.Analysis.Fredholm.Pi
public import TauCeti.Analysis.Normed.Operator.Compact.Pi
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Evaluation
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Orientation
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Morrey
public import TauCeti.Geometry.Symplectic.AlmostComplex.Pi
public import TauCeti.LinearAlgebra.Determinant.Complex.Augmentation
public import TauCeti.LinearAlgebra.Determinant.Complex.Orientation
import TauCeti.Analysis.Fredholm.DeterminantLine.Augmentation
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BundleMap.ContinuousRepresentative
import TauCeti.LinearAlgebra.Complex.Finrank
import TauCeti.LinearAlgebra.Pi
import TauCeti.Topology.VectorBundle.FiniteDimensional

/-!
# Point constraints on a real Cauchy–Riemann operator

Let `D` be a smooth real Cauchy–Riemann operator on a complex vector bundle `V` of complex rank `n`
over a closed Riemann surface `M`, realized as `D_p : W^{1,p}(M, V) → Lᵖ(M, Λ^{0,1} ⊗ V)`. For
`p > 2` the elements of `W^{1,p}(M, V)` are continuous sections, so they can be evaluated at
points. Asking that a section take prescribed values at finitely many points `x : ι → M` is the
linearization of asking that a pseudoholomorphic curve pass through these points, when `V` is its
normal bundle. The linearized problem with these point constraints is the **incidence operator**

`D_p^x = (D_p, ev_x) : W^{1,p}(M, V) → Lᵖ(M, Λ^{0,1} ⊗ V) × Π i, V (x i)`,
`w ↦ (D_p w, (w (x i))ᵢ)`

(`TauCeti.IsRealCauchyRiemannOperator.sobolevLIncidence`). This file develops it from the general
theory of operators extended by finitely many constraints
(`TauCeti.Analysis.Fredholm.Constraint`):

* **Fredholm theory.** `D_p^x` is Fredholm for `2 < p < ∞`
  (`TauCeti.IsRealCauchyRiemannOperator.isFredholm_sobolevLIncidence`), and each point lowers the
  index by `2 n`, the real dimension of a fibre
  (`TauCeti.IsRealCauchyRiemannOperator.index_sobolevLIncidence`).
* **Regularity.** On the kernel of `D_p` the evaluation `ev_x` is the evaluation of smooth
  sections `TauCeti.IsRealCauchyRiemannOperator.kerSobolevLEval`
  (`TauCeti.IsRealCauchyRiemannOperator.kerSobolevLEval_eq_domRestrict`). So `D_p^x` is onto
  exactly when `D_p` is onto and every family of values at the points is taken by a smooth
  solution of `D ξ = 0` (`TauCeti.IsRealCauchyRiemannOperator.sobolevLIncidence_surjective_iff`),
  and it is injective exactly when no nonzero smooth solution vanishes at all the points
  (`TauCeti.IsRealCauchyRiemannOperator.sobolevLIncidence_injective_iff`). Surjectivity of `D_p^x`
  is the linearized transversality of the point constraints, which these criteria reduce to the
  values of the smooth solutions of `D ξ = 0` at the points. The dimension of the kernel depends
  neither on the exponent nor on the atlas
  (`TauCeti.IsRealCauchyRiemannOperator.finrank_ker_sobolevLIncidence_eq`).
* **Line bundles.** For a line bundle `L` of degree `d = c₁(L)[M]` with
  `2 (d + 1) ≤ ind D_p`, the index given by the Riemann–Roch theorem on the sphere, the incidence
  operator at `k ≤ d + 1` distinct points is onto
  (`TauCeti.IsRealCauchyRiemannOperator.sobolevLIncidence_surjective_of_le_index`), and its kernel
  has real dimension `2 (d + 1 - k)`
  (`TauCeti.IsRealCauchyRiemannOperator.finrank_ker_sobolevLIncidence_eq_of_le_index`): each point
  constraint removes two real dimensions. At exactly `d + 1` distinct points it is bijective
  (`TauCeti.IsRealCauchyRiemannOperator.sobolevLIncidence_bijective_of_le_index`).
* **The incidence orientation map.** When `D_p^x` is bijective, the determinant line of `D_p` is
  identified with the determinant line of `Π i, V (x i)`
  (`TauCeti.IsRealCauchyRiemannOperator.sobolevLDetLineEquivPi`), by sending an exterior product
  of kernel elements to the exterior product of their values at the points
  (`TauCeti.IsRealCauchyRiemannOperator.coe_sobolevLDetLineEquivPi_tmul`). Comparing an
  orientation of `det D_p` with the complex orientation of the fibres through it is the sign with
  which a curve through the points is counted. Relabelling the points by a bijection transports
  the map along the reindexing of the fibres
  (`TauCeti.IsRealCauchyRiemannOperator.sobolevLDetLineEquivPi_comp_equiv`), which is complex
  linear, so this sign does not depend on the labelling of the points
  (`TauCeti.IsRealCauchyRiemannOperator.isComplexPositive_sobolevLDetLineEquivPi_comp_equiv_iff`).
* **The incidence sign.** The determinant line of `D_p` carries its canonical orientation, the
  complex orientation of the complex-linear part of `D` transported along the segment to `D`
  (`TauCeti.IsRealCauchyRiemannOperator.canonicalDetLineOrientation`). The **incidence sign**
  (`TauCeti.IsRealCauchyRiemannOperator.incidenceSign`), the complex sign of an orientation
  relative to finitely many conditions (`Module.Ray.complexAugmentationSign`) for the evaluation
  at the points, compares its image under the incidence orientation map with the complex
  orientation of the fibres at the points: it is `1` when they agree, `-1` when they do not, and
  `0` when the incidence operator is not bijective
  (`TauCeti.IsRealCauchyRiemannOperator.incidenceSign_eq_zero_iff`). It can be read off any vector
  of the canonical orientation (`TauCeti.IsRealCauchyRiemannOperator.incidenceSign_eq_one_iff`,
  `TauCeti.IsRealCauchyRiemannOperator.incidenceSign_eq_neg_one_iff`), and it does not depend on
  the labelling of the points (`TauCeti.IsRealCauchyRiemannOperator.incidenceSign_comp_equiv`).
  Nor does it depend on the choices made to realize `D`: the exponent `p`
  (`TauCeti.IsRealCauchyRiemannOperator.incidenceSign_eq_of_exponent`) and the bundle atlas
  (`TauCeti.IsRealCauchyRiemannOperator.incidenceSign_eq_of_atlas`). Changing either identifies the
  kernels and the cokernels of the two realizations, carries one canonical orientation to the
  other, and keeps the continuous representatives, hence the evaluation at the points; and the
  complex sign is invariant under such identifications
  (`Module.Ray.complexAugmentationSign_map_detLineCongrKerCoker`). So the incidence sign is an
  invariant of the smooth operator `D` and the points. It does not depend on the bundle on which
  `D` is read either: the transport of `D` along a smooth complex bundle isomorphism `Φ : V ≃ W`
  has the same incidence sign
  (`TauCeti.IsRealCauchyRiemannOperator.incidenceSign_sectionTransport`), since `Φ` carries
  the canonical orientations to each other and turns the evaluation at the points into the
  evaluation followed by the complex-linear isomorphism `Π i, Φ (x i)` of the fibres. The same
  argument applies to operators over two different surfaces, whose realizations are conjugate
  through isomorphisms of Sobolev spaces compatible with the evaluations
  (`TauCeti.IsRealCauchyRiemannOperator.incidenceSign_eq_of_comp_eq`). It only
  sees `D` on `C¹` sections: operators agreeing there have the same incidence sign
  (`TauCeti.IsRealCauchyRiemannOperator.incidenceSign_congr`).
  When `D` commutes with multiplication by `i`, the incidence orientation map, built from the
  evaluation of sections, which commutes with `i`, respects complex orientations
  (`TauCeti.IsRealCauchyRiemannOperator.`
  `isComplexPositive_sobolevLDetLineEquivPi_of_isComplexLinearOperator`), and the canonical
  orientation is the complex one, so the incidence sign is `1`
  (`TauCeti.IsRealCauchyRiemannOperator.incidenceSign_of_isComplexLinearOperator`). On a line
  bundle of degree `d`, with index at least `2 (d + 1)`, the incidence sign at every `d + 1`
  distinct points is `1` for every `D`, complex linear or not
  (`TauCeti.IsRealCauchyRiemannOperator.incidenceSign_eq_one_of_le_index`): the incidence
  operators stay bijective along the segment to `D` from its complex-linear part. For a line of
  the complex projective plane through two points, whose normal bundle has degree `1`, this is the
  sign `1` with which the line is counted
  (`TauCeti.ComplexProjectiveSpace.normalIncidenceSign_lineEmbedding_eq_one`).
* **Families.** Along a path of operators whose realizations depend continuously on the parameter
  and whose incidence operators at the points stay bijective, the incidence sign is constant
  (`TauCeti.IsRealCauchyRiemannOperator.incidenceSign_eq_of_forall_bijective`): orientation
  transport carries the canonical orientation of one end to that of the other, and keeps the sign
  relative to the evaluation at the points
  (`TauCeti.complexAugmentationSign_detLineOrientationTransport`).
  In particular, by
  `TauCeti.IsRealCauchyRiemannOperator.incidenceSign_of_isComplexLinearOperator_of_forall_bijective`
  it is `1` along such a path starting at a complex-linear operator.
  Where the incidence operators degenerate at a single parameter and cross regularly there, the
  incidence sign changes by `(-1) ^ k`, with `k` the dimension of the kernel at the crossing
  (`TauCeti.IsRealCauchyRiemannOperator.incidenceSign_eq_neg_one_pow_mul_of_crossing`), from the
  same law for complex signs along augmented Fredholm paths
  (`TauCeti.complexAugmentationSign_detLineOrientationTransport_eq_neg_one_pow_mul`).
  Once the normal operators of a curve along a path of almost complex structures are realized as
  such a differentiable family on a fixed bundle, the sign of the curve through the points can
  only change where its incidence operator degenerates, and changes at a regular crossing with a
  one-dimensional kernel. Continuity of the realizations follows when the zeroth-order terms in
  the charts depend continuously on the parameter, uniformly over the chart images
  (`TauCeti.IsRealCauchyRiemannOperator.continuousOn_sobolevL`).
* **Local constancy.** A nonzero incidence sign does not change under small perturbations of the
  operator: if the incidence operator of `D` is bijective, every smooth real Cauchy–Riemann
  operator whose zeroth-order terms in the charts are close enough to those of `D` has the same
  incidence sign (`TauCeti.IsRealCauchyRiemannOperator.exists_pos_forall_incidenceSign_eq`). The
  incidence operator is `D_p` extended by the fixed evaluation at the points, and bijectivity of
  such an extension is an open condition on `D_p`
  (`ContinuousLinearMap.eventually_nhds_bijective_prod`); `D_p` depends Lipschitz continuously on
  the zeroth-order terms (`TauCeti.IsRealCauchyRiemannOperator.exists_forall_norm_sobolevL_sub_le`),
  so the whole segment from `D` to the perturbed operator has bijective incidence operators, and
  the sign is constant along it.
* **Configurations of two components.** For operators `D` on `V → M` and `D₂` on `V₂ → M₂` with
  points `x` and `x₂`, the direct sum of the realizations, augmented by the evaluation at all the
  points, has as complex sign of its canonical orientation the product of the incidence signs of
  `D` at `x` and of `D₂` at `x₂`
  (`TauCeti.IsRealCauchyRiemannOperator.`
  `complexAugmentationSign_canonicalDetLineOrientation_prodMap`).
  For the direct sum of the normal operators of two disjoint curves through points, it says that
  the sign of the configuration is the product of the signs of the components.
* **Configurations of finitely many components.** The same holds for a finite family of operators
  `D j` on `V j → M j` with points `x j`: the complex sign of the canonical orientation of the
  direct sum of the realizations, relative to the evaluation at all the points, is the product of
  the incidence signs of the `D j` at the `x j`, and `1` for the empty family
  (`TauCeti.IsRealCauchyRiemannOperator.complexAugmentationSign_canonicalDetLineOrientation_piMap`).
  Here the points are grouped by components. The sign of a configuration at points of the disjoint
  union given in any order, and its invariance under permutations of the points and of the
  components, are in
  `TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Incidence.Configuration`.

## Main definitions

* `TauCeti.IsRealCauchyRiemannOperator.sobolevLIncidence`: the incidence operator `(D_p, ev_x)`.
* `TauCeti.IsRealCauchyRiemannOperator.sobolevLDetLineEquivPi`: for a bijective incidence
  operator, the isomorphism `det D_p ≃ det (Π i, V (x i))`.
* `TauCeti.IsRealCauchyRiemannOperator.incidenceSign`: the sign comparing the canonical
  orientation of `D_p` with the complex orientation of the fibres at the points.

## Main results

* `TauCeti.IsRealCauchyRiemannOperator.index_sobolevLIncidence`:
  `ind D_p^x = ind D_p - 2 n · #ι`.
* `TauCeti.IsRealCauchyRiemannOperator.sobolevLIncidence_surjective_iff`: regularity of the
  constrained problem through the evaluation of smooth kernel elements.
* `TauCeti.IsRealCauchyRiemannOperator.finrank_ker_sobolevLIncidence_eq`: the nullity of the
  incidence operator depends neither on the exponent nor on the bundle atlas.
* `IsRealCauchyRiemannOperator.sobolevLIncidence_bijective_of_injective_or_surjective_of_index_eq`:
  at index zero, an incidence operator of maximal rank is bijective.
* `TauCeti.IsRealCauchyRiemannOperator.sobolevLIncidence_injective_iff_forall_contMDiff`: the
  incidence operator is injective when no nonzero smooth solution vanishes at the points.
* `TauCeti.IsRealCauchyRiemannOperator.sobolevLIncidence_bijective_of_le_index`: on a line bundle
  of degree `d` with `2 (d + 1) ≤ ind D_p`, the incidence operator at `d + 1` distinct points is
  bijective.
* `TauCeti.IsRealCauchyRiemannOperator.eq_zero_of_incidenceSign_ne_zero`: at points of nonzero
  incidence sign, a `C¹` solution of `D ξ = 0` vanishing at the points is zero.
* `TauCeti.IsRealCauchyRiemannOperator.index_sobolevL_eq_of_incidenceSign_ne_zero`: at points of
  nonzero incidence sign, the index of the operator is the real rank times the number of points.
* `TauCeti.IsRealCauchyRiemannOperator.incidenceSign_comp_equiv`: the incidence sign does not
  depend on the labelling of the points.
* `TauCeti.IsRealCauchyRiemannOperator.complexAugmentationSign_canonicalDetLineOrientation_prodMap`:
  the complex sign of the canonical orientation of a direct sum of two realizations, relative to
  the evaluation at all the points, is the product of the incidence signs.
* `TauCeti.IsRealCauchyRiemannOperator.complexAugmentationSign_canonicalDetLineOrientation_piMap`:
  the same for the direct sum of a finite family of realizations.
* `TauCeti.IsRealCauchyRiemannOperator.incidenceSign_eq_of_exponent`,
  `TauCeti.IsRealCauchyRiemannOperator.incidenceSign_eq_of_atlas`: the incidence sign depends
  neither on the exponent nor on the bundle atlas.
* `TauCeti.IsRealCauchyRiemannOperator.incidenceSign_sectionTransport`: the incidence sign is
  invariant under transport along smooth complex bundle isomorphisms.
* `TauCeti.IsRealCauchyRiemannOperator.incidenceSign_congr`: operators agreeing on `C¹` sections
  have the same incidence sign.
* `TauCeti.IsRealCauchyRiemannOperator.incidenceSign_of_isComplexLinearOperator`: a
  complex-linear operator has incidence sign `1` wherever its incidence operator is bijective.
* `TauCeti.IsRealCauchyRiemannOperator.incidenceSign_eq_of_forall_bijective`: the incidence sign
  is constant along continuous families whose incidence operators stay bijective.
* `TauCeti.IsRealCauchyRiemannOperator.incidenceSign_eq_neg_one_pow_mul_of_crossing`: across a
  regular crossing of the incidence operators with a kernel of dimension `k`, the incidence sign
  changes by `(-1) ^ k`.
* `TauCeti.IsRealCauchyRiemannOperator.exists_pos_forall_incidenceSign_eq`: a nonzero incidence
  sign is locally constant in the zeroth-order terms of the operator.

## References

* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition, AMS
  Colloquium Publications 52 (2012), Section 3.4 (evaluation maps) and Appendix A.2
  (determinant lines).
* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  44 (1996), 818–893 (curves through fixed points and their signs).
-/

public section

noncomputable section

open Bundle MeasureTheory Module Set Function
open scoped Manifold ENNReal ContDiff TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

namespace IsRealCauchyRiemannOperator

section Incidence

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℂ F V]

local instance instVectorBundleRealCauchyRiemannIncidence : VectorBundle ℝ F V :=
  VectorBundle.restrictScalars ℝ ℂ F V

variable [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, ℂ)] (A : FiniteBundleAtlas ℂ M F V)
  {D : (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}
  (hD : IsRealCauchyRiemannOperator F (ofComplexManifold ℂ M) D)
  (hDs : ContMDiffCovariantDerivativeOn F ∞ D univ)
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The incidence operator.** When the elements of `W^{1,p}(M, V)` have continuous
representatives, as they do for `p > 2`
(`TauCeti.SobolevSection.HasContinuousRepresentatives.of_two_lt_mul`), this is the realization
`W^{1,p}(M, V) → Lᵖ(M, Λ^{0,1} ⊗ V)` of `D` extended by the evaluation of the continuous
representative at points `x : ι → M`: `w ↦ (D_p w, (w (x i))ᵢ)`. It is the linearization of the
Cauchy–Riemann equation with the constraint of passing through the points. -/
def sobolevLIncidence (hc : SobolevSection.HasContinuousRepresentatives A volume p 1) {ι : Type*}
    (x : ι → M) :
    SobolevSection A volume p 1 →L[ℝ] zeroOneSobolevSections A volume p 0 × Π i, V (x i) :=
  (hD.sobolevL A hDs volume p).prod (ContinuousLinearMap.pi fun i ↦ SobolevSection.evalL hc (x i))

/-- The incidence operator is `D_p` augmented by the point evaluation, as an instance of the
general constraint theory of `ContinuousLinearMap.prod`. -/
theorem sobolevLIncidence_def (hc : SobolevSection.HasContinuousRepresentatives A volume p 1)
    {ι : Type*} (x : ι → M) :
    sobolevLIncidence A hD hDs hc x =
      (hD.sobolevL A hDs volume p).prod
        (ContinuousLinearMap.pi fun i ↦ SobolevSection.evalL hc (x i)) :=
  (rfl)

@[simp]
theorem sobolevLIncidence_apply (hc : SobolevSection.HasContinuousRepresentatives A volume p 1)
    {ι : Type*} (x : ι → M) (w : SobolevSection A volume p 1) :
    sobolevLIncidence A hD hDs hc x w =
      (hD.sobolevL A hDs volume p w, fun i ↦ SobolevSection.toSection w (x i)) := by
  simp [sobolevLIncidence_def]

/-- As a linear map, the incidence operator is the `LinearMap.prod` of `D_p` and the point
evaluation, the form taken by the determinant line API (`LinearMap.detLineEquivOfBijectiveProd`). -/
theorem coe_sobolevLIncidence (hc : SobolevSection.HasContinuousRepresentatives A volume p 1)
    {ι : Type*} (x : ι → M) :
    (sobolevLIncidence A hD hDs hc x :
        SobolevSection A volume p 1 →ₗ[ℝ] zeroOneSobolevSections A volume p 0 × Π i, V (x i)) =
      (hD.sobolevL A hDs volume p :
          SobolevSection A volume p 1 →ₗ[ℝ] zeroOneSobolevSections A volume p 0).prod
        (ContinuousLinearMap.pi fun i ↦ SobolevSection.evalL hc (x i) :
          SobolevSection A volume p 1 →ₗ[ℝ] Π i, V (x i)) := by
  rw [sobolevLIncidence_def, ContinuousLinearMap.coe_prod]

/-- The kernel of the incidence operator consists of the solutions of `D_p w = 0` vanishing at all
the points. -/
theorem mem_ker_sobolevLIncidence_iff
    (hc : SobolevSection.HasContinuousRepresentatives A volume p 1) {ι : Type*} (x : ι → M)
    {w : SobolevSection A volume p 1} :
    w ∈ (sobolevLIncidence A hD hDs hc x).ker ↔
      hD.sobolevL A hDs volume p w = 0 ∧ ∀ i, SobolevSection.toSection w (x i) = 0 := by
  simp [Prod.ext_iff, funext_iff]

/-- The evaluation of a kernel element at the points is the evaluation of its continuous
representative. -/
theorem kerSobolevLEval_apply_eq_toSection (hp : 1 < p) {ι : Type*} (x : ι → M)
    (w : (hD.sobolevL A hDs volume p).ker) (i : ι) :
    kerSobolevLEval A hD hDs hp x w i =
      SobolevSection.toSection (w : SobolevSection A volume p 1) (x i) := by
  set t := (kerSobolevLEquivComap A hD hDs hp).symm w
  have hw : (w : SobolevSection A volume p 1) =
      SobolevSection.ofContMDiffSection A volume p 1
        (t : Cₛ^((1 : ℕ) : WithTop ℕ∞)⟮𝓘(ℝ, ℂ); F, V⟯) := by
    rw [← coe_kerSobolevLEquivComap_apply A hD hDs hp, LinearEquiv.apply_symm_apply]
  rw [kerSobolevLEval_apply_eq_kerSobolevLEquivComap_symm, hw,
    SobolevSection.toSection_ofContMDiffSection]

/-- **The constraint map on the kernel is the evaluation of smooth kernel elements.** The
restriction of the point evaluation of `W^{1,p}(M, V)` to the kernel of `D_p` is
`TauCeti.IsRealCauchyRiemannOperator.kerSobolevLEval`. -/
theorem kerSobolevLEval_eq_domRestrict (hp : 1 < p)
    (hc : SobolevSection.HasContinuousRepresentatives A volume p 1) {ι : Type*} (x : ι → M) :
    kerSobolevLEval A hD hDs hp x =
      ((ContinuousLinearMap.pi fun i ↦ SobolevSection.evalL hc (x i)) :
          SobolevSection A volume p 1 →ₗ[ℝ] Π i, V (x i)).domRestrict
        (hD.sobolevL A hDs volume p).ker := by
  ext w i
  simp [kerSobolevLEval_apply_eq_toSection]

/-- As a function, `TauCeti.IsRealCauchyRiemannOperator.kerSobolevLEval` is the restriction to the
kernel of `D_p` of the continuous point evaluation, the form taken by the constraint criteria
`ContinuousLinearMap.surjective_prod_iff` and `ContinuousLinearMap.injective_prod_iff`. -/
theorem coe_kerSobolevLEval_eq_domRestrict (hp : 1 < p)
    (hc : SobolevSection.HasContinuousRepresentatives A volume p 1) {ι : Type*} (x : ι → M) :
    ⇑(kerSobolevLEval A hD hDs hp x) =
      ⇑((ContinuousLinearMap.pi fun i ↦ SobolevSection.evalL hc (x i)).domRestrict
        (hD.sobolevL A hDs volume p).ker) := by
  rw [kerSobolevLEval_eq_domRestrict A hD hDs hp hc,
    ← ContinuousLinearMap.toLinearMap_domRestrict, ContinuousLinearMap.coe_coe]

/-- **Regularity of the constrained problem.** The incidence operator is onto exactly when `D_p` is
onto and every family of values at the points is the family of values of a smooth solution of
`D ξ = 0`. -/
theorem sobolevLIncidence_surjective_iff (hp : 1 < p)
    (hc : SobolevSection.HasContinuousRepresentatives A volume p 1) {ι : Type*} (x : ι → M) :
    Surjective (sobolevLIncidence A hD hDs hc x) ↔
      Surjective (hD.sobolevL A hDs volume p) ∧ Surjective (kerSobolevLEval A hD hDs hp x) := by
  rw [sobolevLIncidence_def, ContinuousLinearMap.surjective_prod_iff,
    coe_kerSobolevLEval_eq_domRestrict A hD hDs hp hc]

/-- The incidence operator is injective exactly when no nonzero element of the kernel of `D_p`, a
smooth solution of `D ξ = 0`, vanishes at all the points. -/
theorem sobolevLIncidence_injective_iff (hp : 1 < p)
    (hc : SobolevSection.HasContinuousRepresentatives A volume p 1) {ι : Type*} (x : ι → M) :
    Injective (sobolevLIncidence A hD hDs hc x) ↔ Injective (kerSobolevLEval A hD hDs hp x) := by
  rw [sobolevLIncidence_def, ContinuousLinearMap.injective_prod_iff,
    coe_kerSobolevLEval_eq_domRestrict A hD hDs hp hc]

/-- **Solutions vanishing at the points, for an injective incidence operator.** If the incidence
operator is injective, a `C¹` section `s` with `D s = 0` vanishing at all the points is zero: its
Sobolev section lies in the kernel of the incidence operator. -/
theorem eq_zero_of_sobolevLIncidence_injective
    (hc : SobolevSection.HasContinuousRepresentatives A volume p 1) {ι : Type*} {x : ι → M}
    (h : Injective (sobolevLIncidence A hD hDs hc x)) {s : Π y, V y}
    (hs : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, F)) 1 fun y ↦ TotalSpace.mk' F y (s y))
    (hs0 : D s = 0) (hx : ∀ i, s (x i) = 0) : s = 0 := by
  let σ : Cₛ^((1 : ℕ) : WithTop ℕ∞)⟮𝓘(ℝ, ℂ); F, V⟯ := ⟨s, by simpa using hs⟩
  have hσ : SobolevSection.ofContMDiffSection A volume p 1 σ = 0 := by
    refine (injective_iff_map_eq_zero _).1 h _ ?_
    refine (mem_ker_sobolevLIncidence_iff A hD hDs hc x).2
      ⟨sobolevL_ofContMDiffSection_eq_zero A hD hDs (s := σ) (congrFun hs0), fun i ↦ ?_⟩
    rw [SobolevSection.toSection_ofContMDiffSection]
    exact hx i
  have h0 : σ = 0 :=
    SobolevSection.ofContMDiffSection_injective A volume p 1 (hσ.trans (map_zero _).symm)
  exact congrArg (⇑) h0

/-- **Smooth solutions behind a non-injective incidence operator.** If the incidence operator of `D`
at points `x i` is not injective, there is a smooth solution of `D s = 0`, not identically zero,
vanishing at all the points. -/
theorem exists_contMDiffSection_of_not_injective_sobolevLIncidence
    (hp : 1 < p) (hc : SobolevSection.HasContinuousRepresentatives A volume p 1) {ι : Type*}
    {x : ι → M} (hinj : ¬Injective (sobolevLIncidence A hD hDs hc x)) :
    ∃ s : Cₛ^∞⟮𝓘(ℝ, ℂ); F, V⟯, D s = 0 ∧ (∀ i, s (x i) = 0) ∧ ∃ y, s y ≠ 0 := by
  obtain ⟨w, hw, hw0⟩ : ∃ w, sobolevLIncidence A hD hDs hc x w = 0 ∧ w ≠ 0 := by
    by_contra! h
    exact hinj ((injective_iff_map_eq_zero _).2 h)
  obtain ⟨hDw, hwx⟩ := (mem_ker_sobolevLIncidence_iff A hD hDs hc x).1 hw
  obtain ⟨s, hs, rfl, hDs0⟩ := exists_contMDiff_of_sobolevL_eq_zero A hD hDs hp hDw
  refine ⟨⟨s, hs⟩, funext hDs0, fun i ↦ ?_, ?_⟩
  · simpa [SobolevSection.toSection_ofContMDiffSection] using hwx i
  · by_contra! h
    refine hw0 ((congrArg _ ?_).trans (map_zero _))
    exact ContMDiffSection.ext h

/-- **The nullity of an incidence operator does not depend on its realization.** The kernel of the
incidence operator of `D` at points `x i` consists of the smooth solutions of `D s = 0` vanishing at
the points. So its dimension is the same for any two finite bundle atlases and exponents above `1`
for which the elements of `W^{1,p}(M, V)` have continuous representatives. -/
theorem finrank_ker_sobolevLIncidence_eq (hp : 1 < p)
    (hc : SobolevSection.HasContinuousRepresentatives A volume p 1)
    (A' : FiniteBundleAtlas ℂ M F V) {p' : ℝ≥0∞} [Fact (1 ≤ p')] (hp' : 1 < p')
    (hc' : SobolevSection.HasContinuousRepresentatives A' volume p' 1) {ι : Type*} (x : ι → M) :
    finrank ℝ (sobolevLIncidence A hD hDs hc x).ker =
      finrank ℝ (sobolevLIncidence A' hD hDs hc' x).ker := by
  -- Both kernels are kernels of the point evaluation on the kernel of `D`
  -- (`ContinuousLinearMap.kerProdEquiv`), and the equivalence of the kernels of `D` for the two
  -- realizations keeps the smooth solutions, hence their values at the points.
  have he : kerSobolevLEval A' hD hDs hp' x ∘ₗ (kerSobolevLEquiv A hD hDs A' hp hp').toLinearMap =
      kerSobolevLEval A hD hDs hp x := by
    refine LinearMap.ext fun ⟨w, hw⟩ ↦ funext fun i ↦ ?_
    obtain ⟨s, hs, rfl, -⟩ := exists_contMDiff_of_sobolevL_eq_zero A hD hDs hp hw
    simp [kerSobolevLEval_apply_eq_toSection, SobolevSection.toSection_ofContMDiffSection]
  rw [sobolevLIncidence_def, sobolevLIncidence_def,
    ← (ContinuousLinearMap.kerProdEquiv _ _).finrank_eq,
    ← (ContinuousLinearMap.kerProdEquiv _ _).finrank_eq,
    ContinuousLinearMap.toLinearMap_domRestrict, ContinuousLinearMap.toLinearMap_domRestrict,
    ← kerSobolevLEval_eq_domRestrict A hD hDs hp hc,
    ← kerSobolevLEval_eq_domRestrict A' hD hDs hp' hc', ← he, LinearMap.ker_comp,
    Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq]

/-- **Injectivity through smooth solutions.** Let `1 < p ≤ ∞` be such that the `W^{1,p}` sections
have continuous representatives. The incidence operator is injective exactly when every smooth
section `s` with `D s = 0` vanishing at all the points is zero. The condition involves neither the
exponent nor the bundle atlas. -/
theorem sobolevLIncidence_injective_iff_forall_contMDiff (hp : 1 < p)
    (hc : SobolevSection.HasContinuousRepresentatives A volume p 1) {ι : Type*} (x : ι → M) :
    Injective (sobolevLIncidence A hD hDs hc x) ↔
      ∀ s : Π y, V y,
        ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, F)) ∞ (fun y ↦ TotalSpace.mk' F y (s y)) →
        D s = 0 → (∀ i, s (x i) = 0) → s = 0 := by
  refine ⟨fun h s hs hs0 hx ↦ eq_zero_of_sobolevLIncidence_injective A hD hDs hc h
    (hs.of_le (by simp)) hs0 hx, fun h ↦ (injective_iff_map_eq_zero _).2 fun w hw ↦ ?_⟩
  obtain ⟨hw0, hwx⟩ := (mem_ker_sobolevLIncidence_iff A hD hDs hc x).1 hw
  obtain ⟨s, hs, rfl, hDs0⟩ := exists_contMDiff_of_sobolevL_eq_zero A hD hDs hp hw0
  obtain rfl : s = 0 := h s hs (funext hDs0) fun i ↦ by
    have hi := hwx i
    rw [SobolevSection.toSection_ofContMDiffSection] at hi
    exact hi
  exact map_zero (SobolevSection.ofContMDiffSection A volume p 1)

/-- **The incidence operator is Fredholm.** For `1 < p < ∞` and finitely many points, the
incidence operator differs from `D_p` by the finite-rank evaluation, so it is Fredholm. -/
theorem isFredholm_sobolevLIncidence (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hc : SobolevSection.HasContinuousRepresentatives A volume p 1) {ι : Type*} [Finite ι]
    (x : ι → M) :
    (sobolevLIncidence A hD hDs hc x).IsFredholm := by
  have := VectorBundle.finiteDimensional_pi ℝ F V x
  have (i : ι) : T2Space (V (x i)) := FiberBundle.t2Space F V (x i)
  exact ContinuousLinearMap.isFredholm_prod_iff.2 (isFredholm_sobolevL A hD hDs hp hp_top)

/-- **Each point constraint lowers the index by the real rank.** For `1 < p < ∞` and finitely many
points, the index of the incidence operator is `ind D_p - 2 n · #ι`, where `n` is the complex rank
of `V`. -/
theorem index_sobolevLIncidence (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hc : SobolevSection.HasContinuousRepresentatives A volume p 1) {ι : Type*} [Finite ι]
    (x : ι → M) :
    (sobolevLIncidence A hD hDs hc x).index =
      (hD.sobolevL A hDs volume p).index - 2 * finrank ℂ F * Nat.card ι := by
  have := VectorBundle.finiteDimensional_pi ℝ F V x
  have := finiteDimensional_ker_sobolevL A hD hDs hp hp_top
  have := finiteDimensional_quotient_range_sobolevL A hD hDs hp hp_top
  have hfin : ((Nat.card ι * finrank ℝ F : ℕ) : ℤ) = 2 * finrank ℂ F * Nat.card ι := by
    rw [finrank_real_eq_two_mul_finrank_complex]
    push_cast
    ring
  rw [sobolevLIncidence_def, ContinuousLinearMap.index_prod, VectorBundle.finrank_pi ℝ F V, hfin]

/-- **Maximal rank and index zero give bijectivity.** If the index of `D_p` is the real dimension
`2 n · #ι` of the space of values at the points, where `n` is the complex rank of `V`, an incidence
operator that is injective or onto is bijective. -/
theorem sobolevLIncidence_bijective_of_injective_or_surjective_of_index_eq
    (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hc : SobolevSection.HasContinuousRepresentatives A volume p 1) {ι : Type*} [Finite ι]
    {x : ι → M}
    (h : Injective (sobolevLIncidence A hD hDs hc x) ∨
      Surjective (sobolevLIncidence A hD hDs hc x))
    (hind : (hD.sobolevL A hDs volume p).index = 2 * finrank ℂ F * Nat.card ι) :
    Bijective (sobolevLIncidence A hD hDs hc x) := by
  have hF := isFredholm_sobolevLIncidence A hD hDs hp hp_top hc x
  have h0 : (sobolevLIncidence A hD hDs hc x).index = 0 := by
    rw [index_sobolevLIncidence A hD hDs hp hp_top hc x, hind, sub_self]
  have := hF.finite_coker
  exact h.elim (ContinuousLinearMap.bijective_of_injective_of_index_eq_zero _ · h0)
    (ContinuousLinearMap.bijective_of_surjective_of_index_eq_zero _ hF.finite_ker · h0)

/-- **Relabelling the points does not change bijectivity of the incidence operator.** -/
theorem sobolevLIncidence_comp_equiv_bijective_iff
    (hc : SobolevSection.HasContinuousRepresentatives A volume p 1) {ι ι' : Type*} (x : ι → M)
    (σ : ι' ≃ ι) :
    Bijective (sobolevLIncidence A hD hDs hc (x ∘ σ)) ↔
      Bijective (sobolevLIncidence A hD hDs hc x) := by
  -- The incidence operator at `x ∘ σ` is that at `x` followed by the reindexing of the values.
  let e := (Equiv.refl (zeroOneSobolevSections A volume p 0)).prodCongr
    (Equiv.piCongrLeft (fun i ↦ V (x i)) σ).symm
  have hcomp : ⇑(sobolevLIncidence A hD hDs hc (x ∘ σ)) =
      e ∘ ⇑(sobolevLIncidence A hD hDs hc x) :=
    funext fun w ↦ Prod.ext (by simp [e])
      (funext fun i' ↦ by simp [e, Equiv.piCongrLeft_symm_apply])
  rw [hcomp, e.comp_bijective]

end Incidence

section DetLine

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℂ F V]

local instance instVectorBundleRealCauchyRiemannIncidenceDetLine : VectorBundle ℝ F V :=
  VectorBundle.restrictScalars ℝ ℂ F V

variable [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, ℂ)] (A : FiniteBundleAtlas ℂ M F V)
  {D : (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}
  (hD : IsRealCauchyRiemannOperator F (ofComplexManifold ℂ M) D)
  (hDs : ContMDiffCovariantDerivativeOn F ∞ D univ)
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The incidence operator, as a real-linear map, is `D_p` augmented by the evaluation at the
points, so it is bijective exactly when that augmented map is. -/
private theorem prod_evalL_bijective_iff
    (hc : SobolevSection.HasContinuousRepresentatives A volume p 1) {ι : Type*} (x : ι → M) :
    Bijective ((hD.sobolevL A hDs volume p :
        SobolevSection A volume p 1 →ₗ[ℝ] zeroOneSobolevSections A volume p 0).prod
      (ContinuousLinearMap.pi fun i ↦ SobolevSection.evalL hc (x i) :
        SobolevSection A volume p 1 →ₗ[ℝ] Π i, V (x i))) ↔
      Bijective (sobolevLIncidence A hD hDs hc x) := by
  rw [← coe_sobolevLIncidence, ContinuousLinearMap.coe_coe]

/-- **The incidence orientation map.** For finitely many points at which the incidence
operator is bijective, the isomorphism `det D_p ≃ det (Π i, V (x i))` between the determinant line
of the realization of `D` and the determinant line of the fibres at the points
(`LinearMap.detLineEquivOfBijectiveProd`). It sends an exterior product of kernel elements to the
exterior product of their values at the points
(`TauCeti.IsRealCauchyRiemannOperator.coe_sobolevLDetLineEquivPi_tmul`). -/
def sobolevLDetLineEquivPi (hc : SobolevSection.HasContinuousRepresentatives A volume p 1)
    {ι : Type*} [Finite ι] (x : ι → M) (h : Bijective (sobolevLIncidence A hD hDs hc x)) :
    (hD.sobolevL A hDs volume p :
        SobolevSection A volume p 1 →ₗ[ℝ] zeroOneSobolevSections A volume p 0).detLine ≃ₗ[ℝ]
      TauCeti.detLine ℝ (Π i, V (x i)) :=
  have := VectorBundle.finiteDimensional_pi ℝ F V x
  LinearMap.detLineEquivOfBijectiveProd _
    (ContinuousLinearMap.pi fun i ↦ SobolevSection.evalL hc (x i) :
      SobolevSection A volume p 1 →ₗ[ℝ] Π i, V (x i))
    (by rwa [← coe_sobolevLIncidence, ContinuousLinearMap.coe_coe])

/-- The incidence orientation map, unfolded: it is the identification of determinant lines of
`D_p` augmented by the evaluation at the points (`LinearMap.detLineEquivOfBijectiveProd`), for
any proof that this augmented map is bijective. -/
theorem sobolevLDetLineEquivPi_eq (hc : SobolevSection.HasContinuousRepresentatives A volume p 1)
    {ι : Type*} [Finite ι] (x : ι → M) (h : Bijective (sobolevLIncidence A hD hDs hc x))
    [FiniteDimensional ℝ (Π i, V (x i))]
    (h' : Bijective ((hD.sobolevL A hDs volume p :
        SobolevSection A volume p 1 →ₗ[ℝ] zeroOneSobolevSections A volume p 0).prod
      (ContinuousLinearMap.pi fun i ↦ SobolevSection.evalL hc (x i) :
        SobolevSection A volume p 1 →ₗ[ℝ] Π i, V (x i)))) :
    sobolevLDetLineEquivPi A hD hDs hc x h =
      LinearMap.detLineEquivOfBijectiveProd _
        (ContinuousLinearMap.pi fun i ↦ SobolevSection.evalL hc (x i) :
          SobolevSection A volume p 1 →ₗ[ℝ] Π i, V (x i)) h' := by
  rw [sobolevLDetLineEquivPi]

/-- **The value of the incidence orientation map.** For a family `u` of `dim (ker D_p)` kernel
elements, the exterior product of `u` tensored with `φ` goes to the exterior product of the values
`kerSobolevLEval x ∘ u` of the smooth kernel sections at the points, multiplied by the value of `φ`
on the empty exterior product `e` of the zero cokernel. So an orientation of `det D_p` agrees with
an orientation of `Π i, V (x i)` exactly when, for a basis `u` of the kernel positive for the
first, the values of `u` at the points are positive for the second. -/
theorem coe_sobolevLDetLineEquivPi_tmul (hp : 1 < p)
    (hc : SobolevSection.HasContinuousRepresentatives A volume p 1) {ι : Type*} [Finite ι]
    (x : ι → M) (h : Bijective (sobolevLIncidence A hD hDs hc x))
    (u : Fin (finrank ℝ (hD.sobolevL A hDs volume p).ker) → (hD.sobolevL A hDs volume p).ker)
    (φ : Dual ℝ (TauCeti.detLine ℝ (zeroOneSobolevSections A volume p 0 ⧸
      LinearMap.range (hD.sobolevL A hDs volume p :
        SobolevSection A volume p 1 →ₗ[ℝ] zeroOneSobolevSections A volume p 0))))
    (e : Fin (finrank ℝ (zeroOneSobolevSections A volume p 0 ⧸
      LinearMap.range (hD.sobolevL A hDs volume p :
        SobolevSection A volume p 1 →ₗ[ℝ] zeroOneSobolevSections A volume p 0))) →
      zeroOneSobolevSections A volume p 0 ⧸
        LinearMap.range (hD.sobolevL A hDs volume p :
          SobolevSection A volume p 1 →ₗ[ℝ] zeroOneSobolevSections A volume p 0)) :
    (sobolevLDetLineEquivPi A hD hDs hc x h (exteriorPower.ιMulti ℝ _ u ⊗ₜ φ) :
        ExteriorAlgebra ℝ (Π i, V (x i))) =
      φ (exteriorPower.ιMulti ℝ _ e) •
        ExteriorAlgebra.ιMulti ℝ _ (kerSobolevLEval A hD hDs hp x ∘ u) := by
  have := VectorBundle.finiteDimensional_pi ℝ F V x
  rw [sobolevLDetLineEquivPi, kerSobolevLEval_eq_domRestrict A hD hDs hp hc]
  exact LinearMap.coe_detLineEquivOfBijectiveProd_tmul _ _ _ u φ e

/-- **Relabelling the points.** For a bijection `σ : ι' ≃ ι`, the incidence orientation map at the
relabelled points `x ∘ σ` is the incidence orientation map at `x` followed by the isomorphism of
determinant lines induced by the reindexing `Π i, V (x i) ≃ Π i', V (x (σ i'))`. -/
theorem sobolevLDetLineEquivPi_comp_equiv
    (hc : SobolevSection.HasContinuousRepresentatives A volume p 1) {ι ι' : Type*} [Finite ι]
    [Finite ι'] (x : ι → M) (σ : ι' ≃ ι) (h : Bijective (sobolevLIncidence A hD hDs hc x))
    (h' : Bijective (sobolevLIncidence A hD hDs hc (x ∘ σ))) :
    sobolevLDetLineEquivPi A hD hDs hc (x ∘ σ) h' =
      sobolevLDetLineEquivPi A hD hDs hc x h ≪≫ₗ
        (LinearEquiv.piCongrLeft ℝ (fun i ↦ V (x i)) σ).symm.detLineCongr := by
  have := VectorBundle.finiteDimensional_pi ℝ F V x
  have := VectorBundle.finiteDimensional_pi ℝ F V (x ∘ σ)
  -- Unfold both sides to `detLineEquivOfBijectiveProd`; the `FiniteDimensional` instances built
  -- inside the definition are the two introduced above.
  rw [sobolevLDetLineEquivPi, sobolevLDetLineEquivPi]
  exact LinearMap.detLineEquivOfBijectiveProd_eq_trans_detLineCongr _ _ _
    (fun w ↦ by ext i'; simp [LinearEquiv.piCongrLeft_symm_apply]) _ _

/-- **The incidence sign does not depend on the order of the points.** For a bijection
`σ : ι' ≃ ι`, the incidence orientation map at the relabelled points `x ∘ σ` sends an element of
`det D_p` to a complex positive element of `det (Π i', V (x (σ i')))` exactly when the incidence
orientation map at `x` sends it to a complex positive element of `det (Π i, V (x i))`. So the sign
with which a curve through the points is counted, read against the complex orientation of the
fibres at the points, does not depend on how the points are labelled. -/
theorem isComplexPositive_sobolevLDetLineEquivPi_comp_equiv_iff
    (hc : SobolevSection.HasContinuousRepresentatives A volume p 1) {ι ι' : Type*} [Finite ι]
    [Finite ι'] (x : ι → M) (σ : ι' ≃ ι) (h : Bijective (sobolevLIncidence A hD hDs hc x))
    (h' : Bijective (sobolevLIncidence A hD hDs hc (x ∘ σ)))
    (z : (hD.sobolevL A hDs volume p :
        SobolevSection A volume p 1 →ₗ[ℝ] zeroOneSobolevSections A volume p 0).detLine) :
    IsComplexPositive (sobolevLDetLineEquivPi A hD hDs hc (x ∘ σ) h' z) ↔
      IsComplexPositive (sobolevLDetLineEquivPi A hD hDs hc x h z) := by
  -- The reindexing is complex linear: it is the realification of the complex reindexing.
  have he : (LinearEquiv.piCongrLeft ℂ (fun i ↦ V (x i)) σ).symm.restrictScalars ℝ =
      (LinearEquiv.piCongrLeft ℝ (fun i ↦ V (x i)) σ).symm :=
    LinearEquiv.ext fun _ ↦ funext fun _ ↦ by simp [LinearEquiv.piCongrLeft_symm_apply]
  rw [sobolevLDetLineEquivPi_comp_equiv A hD hDs hc x σ h h', LinearEquiv.trans_apply, ← he]
  exact isComplexPositive_detLineCongr_iff _

end DetLine

/-! ### The incidence sign -/

section Sign

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, ContinuousSMul ℂ (V x)] [FiberBundle F V] [VectorBundle ℂ F V]

local instance instVectorBundleRealCauchyRiemannIncidenceSign : VectorBundle ℝ F V :=
  VectorBundle.restrictScalars ℝ ℂ F V

variable [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, ℂ)] (A : FiniteBundleAtlas ℂ M F V)
  {D : (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}
  (hD : IsRealCauchyRiemannOperator F (ofComplexManifold ℂ M) D)
  (hDs : ContMDiffCovariantDerivativeOn F ∞ D univ)
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The incidence orientation map of a complex-linear operator respects complex orientations.**
If `D` commutes with multiplication by `i`, its realization is complex linear
(`TauCeti.IsRealCauchyRiemannOperator.isComplexLinearMap_sobolevL`), and so is the evaluation at
the points. Then the incidence orientation map sends complex positive elements of `det D_p` to
complex positive elements of `det (Π i, V (x i))`. -/
theorem isComplexPositive_sobolevLDetLineEquivPi_of_isComplexLinearOperator
    (hDc : IsComplexLinearOperator F D)
    (hc : SobolevSection.HasContinuousRepresentatives A volume p 1) {ι : Type*} [Finite ι]
    (x : ι → M) (h : Bijective (sobolevLIncidence A hD hDs hc x))
    {z : (hD.sobolevL A hDs volume p :
        SobolevSection A volume p 1 →ₗ[ℝ] zeroOneSobolevSections A volume p 0).detLine}
    (hz : (isComplexLinearMap_sobolevL A volume p hD hDs hDc).IsComplexPositiveDetLine z) :
    IsComplexPositive (sobolevLDetLineEquivPi A hD hDs hc x h z) := by
  have := VectorBundle.finiteDimensional_pi ℝ F V x
  have hb := (prod_evalL_bijective_iff A hD hDs hc x).2 h
  rw [sobolevLDetLineEquivPi_eq A hD hDs hc x h hb]
  refine hz.isComplexPositive_detLineEquivOfBijectiveProd (fun w ↦ funext fun i ↦ ?_) hb
  simp [SobolevSection.toSection_complexStructureL hc]

/-- The **incidence sign** of a smooth real Cauchy–Riemann operator `D` at finitely many points
`x`, `1 < p < ∞`: the complex sign (`Module.Ray.complexAugmentationSign`) of the canonical
orientation of `D_p` (`TauCeti.IsRealCauchyRiemannOperator.canonicalDetLineOrientation`) relative
to the evaluation at the points. When the incidence operator `D_p^x` is bijective, the incidence
orientation map `det D_p ≃ det (Π i, V (x i))`
(`TauCeti.IsRealCauchyRiemannOperator.sobolevLDetLineEquivPi`) carries the canonical orientation
to an orientation of the sum of the fibres at the points, and the incidence sign is `1` if this is
the complex orientation of the fibres and `-1` otherwise. When `D_p^x` is not bijective it is `0`.
This is the sign with which a regular embedded curve through the points is counted, when `D` is
its normal operator. -/
def incidenceSign (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hc : SobolevSection.HasContinuousRepresentatives A volume p 1) {ι : Type*} [Finite ι]
    (x : ι → M) : SignType :=
  have := VectorBundle.finiteDimensional_pi ℝ F V x
  (hD.canonicalDetLineOrientation A hDs hp hp_top).complexAugmentationSign
    (ContinuousLinearMap.pi fun i ↦ SobolevSection.evalL hc (x i) :
      SobolevSection A volume p 1 →ₗ[ℝ] Π i, V (x i))

/-- The incidence sign, unfolded. -/
theorem incidenceSign_def (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hc : SobolevSection.HasContinuousRepresentatives A volume p 1) {ι : Type*} [Finite ι]
    (x : ι → M) [FiniteDimensional ℝ (Π i, V (x i))] :
    hD.incidenceSign A hDs hp hp_top hc x =
      (hD.canonicalDetLineOrientation A hDs hp hp_top).complexAugmentationSign
        (ContinuousLinearMap.pi fun i ↦ SobolevSection.evalL hc (x i) :
          SobolevSection A volume p 1 →ₗ[ℝ] Π i, V (x i)) :=
  (rfl)

/-- The incidence sign at points where the incidence operator is not bijective is `0`. -/
theorem incidenceSign_of_not_bijective (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hc : SobolevSection.HasContinuousRepresentatives A volume p 1) {ι : Type*} [Finite ι]
    {x : ι → M} (h : ¬ Bijective (sobolevLIncidence A hD hDs hc x)) :
    hD.incidenceSign A hDs hp hp_top hc x = 0 := by
  have := VectorBundle.finiteDimensional_pi ℝ F V x
  rw [incidenceSign_def]
  exact Module.Ray.complexAugmentationSign_of_not_bijective
    (by rwa [prod_evalL_bijective_iff A hD hDs hc x]) _

/-- At points where the incidence operator is bijective, the incidence sign is `1` or `-1`
according to whether the chosen vector of the canonical orientation is sent to a complex positive
element. -/
theorem incidenceSign_of_bijective (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hc : SobolevSection.HasContinuousRepresentatives A volume p 1) {ι : Type*} [Finite ι]
    {x : ι → M} (h : Bijective (sobolevLIncidence A hD hDs hc x)) :
    hD.incidenceSign A hDs hp hp_top hc x =
      open Classical in
      if IsComplexPositive (sobolevLDetLineEquivPi A hD hDs hc x h
        (hD.canonicalDetLineOrientation A hDs hp hp_top).someVector) then 1 else -1 := by
  have := VectorBundle.finiteDimensional_pi ℝ F V x
  have hb := (prod_evalL_bijective_iff A hD hDs hc x).2 h
  rw [incidenceSign_def, sobolevLDetLineEquivPi_eq A hD hDs hc x h hb]
  exact Module.Ray.complexAugmentationSign_of_bijective hb _

/-- At points where the incidence operator is bijective, the incidence sign is `1` or `-1`. -/
theorem incidenceSign_eq_one_or_eq_neg_one (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hc : SobolevSection.HasContinuousRepresentatives A volume p 1) {ι : Type*} [Finite ι]
    {x : ι → M} (h : Bijective (sobolevLIncidence A hD hDs hc x)) :
    hD.incidenceSign A hDs hp hp_top hc x = 1 ∨ hD.incidenceSign A hDs hp hp_top hc x = -1 := by
  have := VectorBundle.finiteDimensional_pi ℝ F V x
  rw [incidenceSign_def]
  exact Module.Ray.complexAugmentationSign_eq_one_or_eq_neg_one
    ((prod_evalL_bijective_iff A hD hDs hc x).2 h) _

/-- **The incidence sign is read off any vector of the canonical orientation.** Let the incidence
operator be bijective and let `z` be a nonzero element of `det D_p` in the canonical orientation.
Then the incidence sign is `1` exactly when the incidence orientation map sends `z` to a complex
positive element of `det (Π i, V (x i))`. -/
theorem incidenceSign_eq_one_iff (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hc : SobolevSection.HasContinuousRepresentatives A volume p 1) {ι : Type*} [Finite ι]
    {x : ι → M} (h : Bijective (sobolevLIncidence A hD hDs hc x))
    {z : (hD.sobolevL A hDs volume p :
        SobolevSection A volume p 1 →ₗ[ℝ] zeroOneSobolevSections A volume p 0).detLine}
    (hz : z ≠ 0) (hzo : rayOfNeZero ℝ z hz = hD.canonicalDetLineOrientation A hDs hp hp_top) :
    hD.incidenceSign A hDs hp hp_top hc x = 1 ↔
      IsComplexPositive (sobolevLDetLineEquivPi A hD hDs hc x h z) := by
  have := VectorBundle.finiteDimensional_pi ℝ F V x
  have hb := (prod_evalL_bijective_iff A hD hDs hc x).2 h
  rw [incidenceSign_def, ← hzo, sobolevLDetLineEquivPi_eq A hD hDs hc x h hb]
  exact Module.Ray.complexAugmentationSign_rayOfNeZero_eq_one_iff hb hz

/-- At a bijective incidence operator, the incidence sign is `-1` exactly when the incidence
orientation map sends a nonzero element `z` of the canonical orientation of `det D_p` to the
negative of a complex positive element of `det (Π i, V (x i))`. -/
theorem incidenceSign_eq_neg_one_iff (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hc : SobolevSection.HasContinuousRepresentatives A volume p 1) {ι : Type*} [Finite ι]
    {x : ι → M} (h : Bijective (sobolevLIncidence A hD hDs hc x))
    {z : (hD.sobolevL A hDs volume p :
        SobolevSection A volume p 1 →ₗ[ℝ] zeroOneSobolevSections A volume p 0).detLine}
    (hz : z ≠ 0) (hzo : rayOfNeZero ℝ z hz = hD.canonicalDetLineOrientation A hDs hp hp_top) :
    hD.incidenceSign A hDs hp hp_top hc x = -1 ↔
      IsComplexPositive (-sobolevLDetLineEquivPi A hD hDs hc x h z) := by
  have := VectorBundle.finiteDimensional_pi ℝ F V x
  have hb := (prod_evalL_bijective_iff A hD hDs hc x).2 h
  rw [incidenceSign_def, ← hzo, sobolevLDetLineEquivPi_eq A hD hDs hc x h hb]
  exact Module.Ray.complexAugmentationSign_rayOfNeZero_eq_neg_one_iff hb hz

/-- **The incidence sign vanishes exactly at degenerate points**: it is `0` if and only if the
incidence operator is not bijective. -/
theorem incidenceSign_eq_zero_iff (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hc : SobolevSection.HasContinuousRepresentatives A volume p 1) {ι : Type*} [Finite ι]
    {x : ι → M} :
    hD.incidenceSign A hDs hp hp_top hc x = 0 ↔ ¬ Bijective (sobolevLIncidence A hD hDs hc x) := by
  have := VectorBundle.finiteDimensional_pi ℝ F V x
  rw [incidenceSign_def, Module.Ray.complexAugmentationSign_eq_zero_iff,
    prod_evalL_bijective_iff A hD hDs hc x]

/-- **Solutions vanishing at the points of a nonzero incidence sign.** If the incidence sign at
the points is nonzero, a `C¹` section `s` with `D s = 0` vanishing at all the points is zero. -/
theorem eq_zero_of_incidenceSign_ne_zero (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hc : SobolevSection.HasContinuousRepresentatives A volume p 1) {ι : Type*} [Finite ι]
    {x : ι → M} (h : hD.incidenceSign A hDs hp hp_top hc x ≠ 0) {s : Π y, V y}
    (hs : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, F)) 1 fun y ↦ TotalSpace.mk' F y (s y))
    (hs0 : D s = 0) (hx : ∀ i, s (x i) = 0) : s = 0 :=
  eq_zero_of_sobolevLIncidence_injective A hD hDs hc
    (not_not.1 ((incidenceSign_eq_zero_iff A hD hDs hp hp_top hc).not.1 h)).injective hs hs0 hx

/-- **A nonzero incidence sign fixes the index.** If the incidence sign at finitely many points
`x i` is nonzero, the index of `D_p` is `2 n · #ι`, where `n` is the complex rank of `V`: the
incidence operator is then bijective, so its index `ind D_p - 2 n · #ι` is zero. -/
theorem index_sobolevL_eq_of_incidenceSign_ne_zero (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hc : SobolevSection.HasContinuousRepresentatives A volume p 1) {ι : Type*} [Finite ι]
    {x : ι → M} (h : hD.incidenceSign A hDs hp hp_top hc x ≠ 0) :
    (hD.sobolevL A hDs volume p).index = 2 * finrank ℂ F * Nat.card ι := by
  rw [← sub_eq_zero, ← index_sobolevLIncidence A hD hDs hp hp_top hc x]
  exact ContinuousLinearMap.index_eq_zero_of_bijective _
    (not_not.1 ((incidenceSign_eq_zero_iff A hD hDs hp hp_top hc).not.1 h))

/-- **The incidence sign does not depend on the labelling of the points.** -/
@[simp]
theorem incidenceSign_comp_equiv (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hc : SobolevSection.HasContinuousRepresentatives A volume p 1) {ι ι' : Type*} [Finite ι]
    [Finite ι'] (x : ι → M) (σ : ι' ≃ ι) :
    hD.incidenceSign A hDs hp hp_top hc (x ∘ σ) = hD.incidenceSign A hDs hp hp_top hc x := by
  by_cases h : Bijective (sobolevLIncidence A hD hDs hc x)
  · have h' := (hD.sobolevLIncidence_comp_equiv_bijective_iff A hDs hc x σ).2 h
    rw [hD.incidenceSign_of_bijective A hDs hp hp_top hc h,
      hD.incidenceSign_of_bijective A hDs hp hp_top hc h',
      isComplexPositive_sobolevLDetLineEquivPi_comp_equiv_iff A hD hDs hc x σ h h']
  · rw [hD.incidenceSign_of_not_bijective A hDs hp hp_top hc h,
      hD.incidenceSign_of_not_bijective A hDs hp hp_top hc
        (mt (hD.sobolevLIncidence_comp_equiv_bijective_iff A hDs hc x σ).1 h)]

/-- **The incidence sign does not depend on the exponent.** Let `1 < p, p' < ∞` be exponents at
which the elements of `W^{1,p}(M, V)` and of `W^{1,p'}(M, V)` have continuous representatives.
Then the incidence signs of `D` at the points, read from the realizations `D_p` and `D_{p'}`,
agree. Lowering the exponent identifies the kernels and the cokernels of the two realizations and
carries the canonical orientation at the larger exponent to that at the smaller one
(`TauCeti.IsRealCauchyRiemannOperator.map_detLineEquivOfRegularity_canonicalDetLineOrientation`),
and it keeps the continuous representatives, so it commutes with the evaluation at the points. -/
theorem incidenceSign_eq_of_exponent {p' : ℝ≥0∞} [Fact (1 ≤ p')] (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hp' : 1 < p') (hp'_top : p' ≠ ⊤)
    (hc : SobolevSection.HasContinuousRepresentatives A volume p 1)
    (hc' : SobolevSection.HasContinuousRepresentatives A volume p' 1) {ι : Type*} [Finite ι]
    (x : ι → M) :
    hD.incidenceSign A hDs hp hp_top hc x = hD.incidenceSign A hDs hp' hp'_top hc' x := by
  wlog hpp' : p ≤ p' generalizing p p'
  · exact (this hp' hp'_top hp hp_top hc' hc (le_of_not_ge hpp')).symm
  have := VectorBundle.finiteDimensional_pi ℝ F V x
  -- The bounds on the exponents enter the statement only through their proofs.
  rw [Subsingleton.elim hp_top (ne_top_of_le_ne_top hp'_top hpp'),
    Subsingleton.elim hp' (hp.trans_le hpp'), incidenceSign_def, incidenceSign_def,
    ← hD.map_detLineEquivOfRegularity_canonicalDetLineOrientation A hDs hp hp'_top hpp',
    ContinuousLinearMap.IsFredholm.detLineEquivOfRegularity_def]
  refine Module.Ray.complexAugmentationSign_map_detLineCongrKerCoker _ _ (fun w ↦ ?_) _
  ext i
  simp [SobolevSection.toSection_ofExponentLEL hpp' hc']

/-- **The incidence sign does not depend on the atlas.** For two finite bundle atlases `A` and `A'`
of `V`, for which the elements of `W^{1,p}(M, V)` have continuous representatives, the incidence
signs of `D` at the points, read from the realizations of `D` on the two atlases, agree. The
change of atlas conjugates the realizations and carries one canonical orientation to the other
(`TauCeti.IsRealCauchyRiemannOperator.map_detLineCongr_canonicalDetLineOrientation_atlasEquiv`),
and it keeps the continuous representatives, so it commutes with the evaluation at the points. -/
theorem incidenceSign_eq_of_atlas (A' : FiniteBundleAtlas ℂ M F V) (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hc : SobolevSection.HasContinuousRepresentatives A volume p 1)
    (hc' : SobolevSection.HasContinuousRepresentatives A' volume p 1) {ι : Type*} [Finite ι]
    (x : ι → M) :
    hD.incidenceSign A' hDs hp hp_top hc' x = hD.incidenceSign A hDs hp hp_top hc x := by
  have := VectorBundle.finiteDimensional_pi ℝ F V x
  rw [incidenceSign_def, incidenceSign_def,
    ← hD.map_detLineCongr_canonicalDetLineOrientation_atlasEquiv A hDs (A' := A')
      SobolevSection.transfersTo_of_contMDiffVectorBundle
      SobolevSection.transfersTo_of_contMDiffVectorBundle
      SobolevSection.transfersTo_of_contMDiffVectorBundle
      SobolevSection.transfersTo_of_contMDiffVectorBundle hp hp_top]
  refine Module.Ray.complexAugmentationSign_map_detLineCongr _ _ _ (fun w ↦ ?_) _
  ext i
  simp [SobolevSection.toSection_changeAtlas hc]

/-- **The incidence sign only sees `C^1` sections.** If two smooth real Cauchy–Riemann operators
`D'` and `D` on `V` agree on every `C^1` section, their incidence signs at any points agree,
`1 < p < ∞`. Their realizations are equal, and the identification of their determinant lines
carries one canonical orientation to the other
(`TauCeti.IsRealCauchyRiemannOperator.map_detLineCongrOfEq_canonicalDetLineOrientation_of_eq`)
while keeping the evaluation at the points. -/
theorem incidenceSign_congr
    {D' : (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}
    (hD' : IsRealCauchyRiemannOperator F (ofComplexManifold ℂ M) D')
    (hD's : ContMDiffCovariantDerivativeOn F ∞ D' univ)
    (hDD' : ∀ s : Cₛ^1⟮𝓘(ℝ, ℂ); F, V⟯, D' s = D s) (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hc : SobolevSection.HasContinuousRepresentatives A volume p 1) {ι : Type*} [Finite ι]
    (x : ι → M) :
    hD'.incidenceSign A hD's hp hp_top hc x = hD.incidenceSign A hDs hp hp_top hc x := by
  have := VectorBundle.finiteDimensional_pi ℝ F V x
  rw [incidenceSign_def, incidenceSign_def,
    ← hD.map_detLineCongrOfEq_canonicalDetLineOrientation_of_eq A hDs hD' hD's hDD' hp hp_top,
    LinearMap.detLineCongrOfEq_eq_detLineCongr]
  exact Module.Ray.complexAugmentationSign_map_detLineCongr _ _ _ (fun _ ↦ rfl) _

/-- **A complex-linear operator has incidence sign `1`.** If `D` commutes with multiplication by
`i` and the incidence operator at the points is bijective, the incidence sign is `1`: the
canonical orientation of `D_p` is its complex orientation
(`TauCeti.IsRealCauchyRiemannOperator.canonicalDetLineOrientation_of_isComplexLinearOperator`),
which the incidence orientation map carries to the complex orientation of the fibres. -/
theorem incidenceSign_of_isComplexLinearOperator (hDc : IsComplexLinearOperator F D)
    (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hc : SobolevSection.HasContinuousRepresentatives A volume p 1) {ι : Type*} [Finite ι]
    {x : ι → M} (h : Bijective (sobolevLIncidence A hD hDs hc x)) :
    hD.incidenceSign A hDs hp hp_top hc x = 1 := by
  have hF := isFredholm_sobolevL A hD hDs hp hp_top
  have := hF.finite_ker
  have := hF.finite_coker
  obtain ⟨z, hz, hz0⟩ :=
    (isComplexLinearMap_sobolevL A volume p hD hDs hDc).exists_isComplexPositiveDetLine
  refine (hD.incidenceSign_eq_one_iff A hDs hp hp_top hc h hz0 ?_).2
    (isComplexPositive_sobolevLDetLineEquivPi_of_isComplexLinearOperator A hD hDs hDc hc x h hz)
  rw [hD.canonicalDetLineOrientation_of_isComplexLinearOperator A hDs hDc hp hp_top,
    IsComplexLinearMap.complexDetLineOrientation_eq _ hz hz0]

section Family

variable {L : ℝ → (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}
  (hL : ∀ t, IsRealCauchyRiemannOperator F (ofComplexManifold ℂ M) (L t))
  (hLs : ∀ t, ContMDiffCovariantDerivativeOn F ∞ (L t) univ) {a b : ℝ}

/-- **The incidence sign is constant along nondegenerate families.** Let `L t` be smooth real
Cauchy–Riemann operators on `V` whose realizations `W^{1,p} → Lᵖ`, `1 < p < ∞`, depend
continuously on `t` between `a` and `b`, and whose incidence operators at the points `x` are
bijective for every such `t`. Then `L a` and `L b` have the same incidence sign at `x`. -/
theorem incidenceSign_eq_of_forall_bijective
    (hcont : ContinuousOn (fun t ↦ (hL t).sobolevL A (hLs t) volume p) (uIcc a b))
    (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hc : SobolevSection.HasContinuousRepresentatives A volume p 1) {ι : Type*} [Finite ι]
    (x : ι → M) (hb : ∀ t ∈ uIcc a b, Bijective (sobolevLIncidence A (hL t) (hLs t) hc x)) :
    (hL a).incidenceSign A (hLs a) hp hp_top hc x =
      (hL b).incidenceSign A (hLs b) hp hp_top hc x := by
  -- Transport the canonical orientation along the path, then compare the complex signs at the
  -- two ends relative to the evaluation at `x`.
  have := VectorBundle.finiteDimensional_pi ℝ F V x
  have : ∀ y, T2Space (V y) := fun y ↦ FiberBundle.t2Space F V y
  rw [incidenceSign_def, incidenceSign_def,
    ← detLineOrientationTransport_canonicalDetLineOrientation A hL hLs hcont hp hp_top]
  exact (complexAugmentationSign_detLineOrientationTransport hcont _
    (fun t ht ↦ (prod_evalL_bijective_iff A (hL t) (hLs t) hc x).2 (hb t ht)) _).symm

/-- **The incidence sign along a nondegenerate family from a complex-linear operator is `1`.**
Under the hypotheses of `TauCeti.IsRealCauchyRiemannOperator.incidenceSign_eq_of_forall_bijective`,
if `L a` commutes with multiplication by `i`, the incidence sign of `L b` is `1`. The case `a = b`
is `TauCeti.IsRealCauchyRiemannOperator.incidenceSign_of_isComplexLinearOperator`. -/
theorem incidenceSign_of_isComplexLinearOperator_of_forall_bijective
    (hLc : IsComplexLinearOperator F (L a))
    (hcont : ContinuousOn (fun t ↦ (hL t).sobolevL A (hLs t) volume p) (uIcc a b))
    (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hc : SobolevSection.HasContinuousRepresentatives A volume p 1) {ι : Type*} [Finite ι]
    (x : ι → M) (hb : ∀ t ∈ uIcc a b, Bijective (sobolevLIncidence A (hL t) (hLs t) hc x)) :
    (hL b).incidenceSign A (hLs b) hp hp_top hc x = 1 := by
  rw [← incidenceSign_eq_of_forall_bijective A hL hLs hcont hp hp_top hc x hb]
  exact (hL a).incidenceSign_of_isComplexLinearOperator A (hLs a) hLc hp hp_top hc
    (hb a left_mem_uIcc)

/-- **The incidence sign across a regular crossing.** Let `L t` be smooth real Cauchy–Riemann
operators on `V` whose realizations `D_t : W^{1,p} → Lᵖ`, `1 < p < ∞`, depend continuously on `t`
between `a < t₀ < b` and have derivative `D'` at `t₀`. Suppose that the incidence operators at the
points `x` are bijective for every `t ≠ t₀` between `a` and `b`, and that they cross regularly at
`t₀`: the map `v ↦ [(D' v, 0)]` from the kernel of the incidence operator of `L t₀` to its cokernel
is bijective. Then the incidence signs of `L b` and `L a` differ by `(-1) ^ k`, where `k` is the
dimension of that kernel. In particular a crossing with a one-dimensional kernel reverses the
incidence sign. -/
theorem incidenceSign_eq_neg_one_pow_mul_of_crossing {t₀ : ℝ} (hat : a < t₀) (htb : t₀ < b)
    (hcont : ContinuousOn (fun t ↦ (hL t).sobolevL A (hLs t) volume p) (uIcc a b))
    {D' : SobolevSection A volume p 1 →L[ℝ] zeroOneSobolevSections A volume p 0}
    (hd : HasDerivAt (fun t ↦ (hL t).sobolevL A (hLs t) volume p) D' t₀)
    (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hc : SobolevSection.HasContinuousRepresentatives A volume p 1) {ι : Type*} [Finite ι]
    (x : ι → M)
    (hb : ∀ t ∈ uIcc a b, t ≠ t₀ → Bijective (sobolevLIncidence A (hL t) (hLs t) hc x))
    (hΓ : Bijective (ContinuousLinearMap.parameterToCoker
      (Λ := LinearMap.ker (sobolevLIncidence A (hL t₀) (hLs t₀) hc x :
        SobolevSection A volume p 1 →ₗ[ℝ] zeroOneSobolevSections A volume p 0 × Π i, V (x i)))
      (sobolevLIncidence A (hL t₀) (hLs t₀) hc x)
      ((D'.prod 0) ∘L (LinearMap.ker (sobolevLIncidence A (hL t₀) (hLs t₀) hc x :
        SobolevSection A volume p 1 →ₗ[ℝ]
          zeroOneSobolevSections A volume p 0 × Π i, V (x i))).subtypeL))) :
    (hL b).incidenceSign A (hLs b) hp hp_top hc x =
      (-1) ^ finrank ℝ (LinearMap.ker (sobolevLIncidence A (hL t₀) (hLs t₀) hc x :
          SobolevSection A volume p 1 →ₗ[ℝ] zeroOneSobolevSections A volume p 0 × Π i, V (x i))) *
        (hL a).incidenceSign A (hLs a) hp hp_top hc x := by
  -- Transport the canonical orientation along the path, then compare the complex signs at the
  -- two ends relative to the evaluation at `x`.
  have := VectorBundle.finiteDimensional_pi ℝ F V x
  have : ∀ y, T2Space (V y) := fun y ↦ FiberBundle.t2Space F V y
  rw [incidenceSign_def, incidenceSign_def,
    ← detLineOrientationTransport_canonicalDetLineOrientation A hL hLs hcont hp hp_top]
  exact complexAugmentationSign_detLineOrientationTransport_eq_neg_one_pow_mul hat htb hcont _
    (fun t ht hne ↦ (prod_evalL_bijective_iff A (hL t) (hLs t) hc x).2 (hb t ht hne)) hd hΓ _

end Family

/-- **The incidence sign along a segment of operators.** If the incidence operators of every
operator `D_p + t (D'_p - D_p)`, `0 ≤ t ≤ 1`, of the segment between the realizations of two smooth
real Cauchy–Riemann operators `D` and `D'` are bijective, then `D` and `D'` have the same incidence
sign at `x`, `1 < p < ∞`. The segment is the realization of the operators `(1 - t) D + t D'`
(`TauCeti.IsRealCauchyRiemannOperator.sobolevL_eq_add_smul_sub`), to which
`TauCeti.IsRealCauchyRiemannOperator.incidenceSign_eq_of_forall_bijective` applies. -/
theorem incidenceSign_eq_of_forall_bijective_add_smul_sub
    {D' : (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}
    (hD' : IsRealCauchyRiemannOperator F (ofComplexManifold ℂ M) D')
    (hD's : ContMDiffCovariantDerivativeOn F ∞ D' univ) (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hc : SobolevSection.HasContinuousRepresentatives A volume p 1) {ι : Type*} [Finite ι]
    (x : ι → M)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, Bijective ((hD.sobolevL A hDs volume p +
      t • (hD'.sobolevL A hD's volume p - hD.sobolevL A hDs volume p)).prod
        (ContinuousLinearMap.pi fun i ↦ SobolevSection.evalL hc (x i)))) :
    hD'.incidenceSign A hD's hp hp_top hc x = hD.incidenceSign A hDs hp hp_top hc x := by
  -- The operators `(1 - t) D + t D'`, as affine combinations with constant weight `1 - t`.
  let L : ℝ → (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x :=
    fun t σ ↦ (fun _ : M ↦ (1 - t : ℝ)) • D σ + (1 - fun _ : M ↦ (1 - t : ℝ)) • D' σ
  have hL (t : ℝ) : IsRealCauchyRiemannOperator F (ofComplexManifold ℂ M) (L t) :=
    hD.affineCombination hD' fun _ ↦ 1 - t
  have hLs (t : ℝ) : ContMDiffCovariantDerivativeOn F ∞ (L t) univ :=
    hDs.affine_combination (f := fun _ ↦ 1 - t) contMDiffOn_const hD's
  have hLeq (t : ℝ) : (hL t).sobolevL A (hLs t) volume p =
      hD.sobolevL A hDs volume p +
        t • (hD'.sobolevL A hD's volume p - hD.sobolevL A hDs volume p) :=
    hD.sobolevL_eq_add_smul_sub A hDs volume p hD' hD's (hL t) (hLs t) t fun σ ↦ funext fun y ↦ by
      simp only [L, Pi.add_apply, Pi.smul_apply, Pi.smul_apply', Pi.sub_apply, Pi.one_apply]
      module
  have hcont : ContinuousOn (fun t ↦ (hL t).sobolevL A (hLs t) volume p) (uIcc 0 1) := by
    have hl : Continuous (AffineMap.lineMap (k := ℝ) (hD.sobolevL A hDs volume p)
        (hD'.sobolevL A hD's volume p)) := AffineMap.lineMap_continuous
    refine hl.continuousOn.congr fun t _ ↦ ?_
    rw [hLeq, AffineMap.lineMap_apply_module', add_comm]
  have hbt (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) :
      Bijective (sobolevLIncidence A (hL t) (hLs t) hc x) := by
    rw [sobolevLIncidence_def, hLeq]
    exact hb t (uIcc_of_le (zero_le_one (α := ℝ)) ▸ ht)
  -- The ends of the segment are `D` and `D'`.
  have h₀ := (hL 0).incidenceSign_congr A (hLs 0) hD hDs (fun s ↦ funext fun y ↦ by simp [L])
    hp hp_top hc x
  have h₁ := (hL 1).incidenceSign_congr A (hLs 1) hD' hD's (fun s ↦ funext fun y ↦ by simp [L])
    hp hp_top hc x
  exact h₁.trans
    ((incidenceSign_eq_of_forall_bijective A hL hLs hcont hp hp_top hc x hbt).symm.trans h₀.symm)

/-- **A nonzero incidence sign is locally constant in the operator.** If the incidence operator of
`D` at the points `x` is bijective, there is `ε > 0` such that every smooth real Cauchy–Riemann
operator `D'` on `V` whose zeroth-order terms in the charts of the atlas
(`TauCeti.FiniteBundleAtlas.chartZeroOrder`) are within `ε` of those of `D` has the same incidence
sign at `x`, `1 < p < ∞`. So the operators along which a curve through the points is counted with a
nonzero sign form an open set, on which the sign is locally constant. -/
theorem exists_pos_forall_incidenceSign_eq (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hc : SobolevSection.HasContinuousRepresentatives A volume p 1) {ι : Type*} [Finite ι]
    (x : ι → M) (h : hD.incidenceSign A hDs hp hp_top hc x ≠ 0) :
    ∃ ε > 0, ∀ {D' : (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}
      (hD' : IsRealCauchyRiemannOperator F (ofComplexManifold ℂ M) D')
      (hD's : ContMDiffCovariantDerivativeOn F ∞ D' univ),
      (∀ i, ∀ y ∈ A.image i, ‖A.chartZeroOrder D' i y - A.chartZeroOrder D i y‖ < ε) →
        hD'.incidenceSign A hD's hp hp_top hc x = hD.incidenceSign A hDs hp hp_top hc x := by
  -- Bijectivity of the incidence operator, `D_p` extended by the fixed evaluation at the points,
  -- is an open condition on `D_p`.
  have := VectorBundle.finiteDimensional_pi ℝ F V x
  have (i : ι) : T2Space (V (x i)) := FiberBundle.t2Space F V (x i)
  have hb : Bijective ((hD.sobolevL A hDs volume p).prod
      (ContinuousLinearMap.pi fun i ↦ SobolevSection.evalL hc (x i))) := by
    by_contra hb
    exact h ((hD.incidenceSign_eq_zero_iff A hDs hp hp_top hc).2 hb)
  obtain ⟨η, hη, hηD⟩ := Metric.eventually_nhds_iff.1
    (ContinuousLinearMap.eventually_nhds_bijective_prod _ hb)
  obtain ⟨C, hC, hCD⟩ := exists_forall_norm_sobolevL_sub_le A volume hp_top
  refine ⟨η / (C + 1), by positivity, fun {D'} hD' hD's hDD' ↦ ?_⟩
  have hδ : ‖hD'.sobolevL A hD's volume p - hD.sobolevL A hDs volume p‖ < η :=
    (hCD hD hDs hD' hD's (by positivity) fun i y hy ↦ (hDD' i y hy).le).trans_lt (by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith)
  -- Every operator of the segment from `D_p` to `D'_p` is within `η` of `D_p`.
  refine hD.incidenceSign_eq_of_forall_bijective_add_smul_sub A hDs hD' hD's hp hp_top hc x
    fun t ht ↦ hηD ?_
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hδ

/-! ### Naturality -/

section Naturality

variable {M' : Type*} [TopologicalSpace M'] [ChartedSpace ℂ M'] [IsManifold 𝓘(ℂ) ∞ M'] [T2Space M']
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G]
  [IsScalarTower ℝ ℂ G] [FiniteDimensional ℝ G]
  {W : M' → Type*} [TopologicalSpace (TotalSpace G W)] [∀ x, AddCommGroup (W x)]
  [∀ x, Module ℝ (W x)] [∀ x, Module ℂ (W x)] [∀ x, IsScalarTower ℝ ℂ (W x)]
  [∀ x, TopologicalSpace (W x)] [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)]
  [∀ x, ContinuousSMul ℂ (W x)] [FiberBundle G W] [VectorBundle ℂ G W]

local instance instVectorBundleRealCauchyRiemannIncidenceSignNaturality : VectorBundle ℝ G W :=
  VectorBundle.restrictScalars ℝ ℂ G W

variable [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, ℂ)]
  {D' : (Π x : M', W x) → Π x : M', TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] W x}

/-- **Naturality of the incidence sign.** Let `D` and `D'` be smooth real Cauchy–Riemann operators
on complex vector bundles `V` over `M` and `W` over `M'`, and let `e₁` and `e₂` be isomorphisms of
the spaces of `W^{1,p}` sections and of `Lᵖ` `(0,1)`-forms, commuting with multiplication by `i`,
which conjugate the realization of `D` to that of `D'` and the realization of the complex-linear
part of `D` to that of `D'`. If `e₁` turns the values of a section at the points `x i` of `M` into
the values of its image at the points `x' i` of `M'`, through complex linear isomorphisms `ψ i` of
the fibres, then the incidence sign of `D'` at `x'` is that of `D` at `x`. -/
theorem incidenceSign_eq_of_comp_eq
    (hD' : IsRealCauchyRiemannOperator G (ofComplexManifold ℂ M') D')
    (hD's : ContMDiffCovariantDerivativeOn G ∞ D' univ) (B : FiniteBundleAtlas ℂ M' G W)
    (e₁ : SobolevSection A volume p 1 ≃L[ℝ] SobolevSection B volume p 1)
    (e₂ : zeroOneSobolevSections A volume p 0 ≃L[ℝ] zeroOneSobolevSections B volume p 0)
    (he₁ : ∀ w, e₁ (SobolevSection.almostComplexStructure A volume p 1 w) =
      SobolevSection.almostComplexStructure B volume p 1 (e₁ w))
    (he₂ : ∀ w, e₂ (zeroOneSobolevSections.almostComplexStructure A volume p 0 w) =
      zeroOneSobolevSections.almostComplexStructure B volume p 0 (e₂ w))
    (hDc : hD'.complexLinearPartSobolevL B hD's p ∘L (e₁ : SobolevSection A volume p 1 →L[ℝ] _) =
      (e₂ : zeroOneSobolevSections A volume p 0 →L[ℝ] _) ∘L hD.complexLinearPartSobolevL A hDs p)
    (hDe : hD'.sobolevL B hD's volume p ∘L (e₁ : SobolevSection A volume p 1 →L[ℝ] _) =
      (e₂ : zeroOneSobolevSections A volume p 0 →L[ℝ] _) ∘L hD.sobolevL A hDs volume p)
    (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hc : SobolevSection.HasContinuousRepresentatives A volume p 1)
    (hc' : SobolevSection.HasContinuousRepresentatives B volume p 1) {ι : Type*} [Finite ι]
    {x : ι → M} {x' : ι → M'} (ψ : ∀ i, V (x i) ≃ₗ[ℂ] W (x' i))
    (hψ : ∀ w i, SobolevSection.toSection (e₁ w) (x' i) =
      ψ i (SobolevSection.toSection w (x i))) :
    hD'.incidenceSign B hD's hp hp_top hc' x' = hD.incidenceSign A hDs hp hp_top hc x := by
  have := VectorBundle.finiteDimensional_pi ℝ F V x
  have := VectorBundle.finiteDimensional_pi ℝ G W x'
  rw [incidenceSign_def, incidenceSign_def,
    ← hD.map_detLineCongr_canonicalDetLineOrientation_of_comp_eq A hDs hD' hD's B e₁ e₂ he₁ he₂
      hDc hDe hp hp_top]
  -- `e₁` turns the evaluation at `x` into the evaluation at `x'` through the complex-linear
  -- isomorphism `Π i, ψ i` of the fibres, which does not change the complex sign.
  refine Module.Ray.complexAugmentationSign_map_detLineCongr_of_equiv _ _ _
    (LinearEquiv.piCongrRight ψ) (fun w ↦ ?_) _
  ext i
  simp [hψ]

end Naturality

/-! ### Bundle isomorphisms -/

section Transport

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G]
  [IsScalarTower ℝ ℂ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)] [∀ x, AddCommGroup (W x)]
  [∀ x, Module ℝ (W x)] [∀ x, Module ℂ (W x)] [∀ x, IsScalarTower ℝ ℂ (W x)]
  [∀ x, TopologicalSpace (W x)] [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)]
  [∀ x, ContinuousSMul ℂ (W x)] [FiberBundle G W] [VectorBundle ℂ G W]

local instance instVectorBundleRealCauchyRiemannIncidenceSignTransport : VectorBundle ℝ G W :=
  VectorBundle.restrictScalars ℝ ℂ G W

variable [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, ℂ)] {Φ : ∀ x, V x ≃L[ℂ] W x}
  (hΦ : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, F →L[ℝ] G)) ∞ fun x ↦
    TotalSpace.mk' (F →L[ℝ] G) (E := fun x ↦ V x →L[ℝ] W x) x
      ((Φ x).restrictScalars' ℝ : V x →L[ℝ] W x))

include hΦ in
/-- **The incidence sign is invariant under bundle isomorphisms.** Let `Φ : V ≃ W` be a smooth
complex bundle isomorphism and `σ ↦ Φ ∘ D (Φ⁻¹ σ)` the transport of `D` along it
(`TauCeti.sectionTransport`), realized on any finite bundle atlas `B` of `W`, `1 < p < ∞`. Then
the incidence signs of `D` and of its transport at any points agree. So the sign with which a
curve through the points is counted does not depend on the bundle on which its normal operator is
read: a trivialization, or another model of the normal bundle, gives the same sign. -/
theorem incidenceSign_sectionTransport (B : FiniteBundleAtlas ℂ M G W) (hp : 1 < p)
    (hp_top : p ≠ ⊤) (hc : SobolevSection.HasContinuousRepresentatives A volume p 1)
    (hcB : SobolevSection.HasContinuousRepresentatives B volume p 1) {ι : Type*} [Finite ι]
    (x : ι → M) :
    (hD.transport_of_contMDiff hΦ).incidenceSign B (hDs.sectionTransport_of_contMDiff hΦ) hp
        hp_top hcB x =
      hD.incidenceSign A hDs hp hp_top hc x := by
  have := A.compactSpace
  have := VectorBundle.finiteDimensional_pi ℝ F V x
  have := VectorBundle.finiteDimensional_pi ℝ G W x
  -- Read both signs on a joint atlas: `A₀` for `V`, with the same charts for `W`.
  obtain ⟨A₀, h₀⟩ := FiniteBundleAtlas.exists_closure_dom_subset_baseSet G W (E := ℂ) (F := F)
    (V := V)
  have hc₀ : SobolevSection.HasContinuousRepresentatives A₀ volume p 1 :=
    hc.of_transfersTo SobolevSection.transfersTo_of_contMDiffVectorBundle
  have hc₀' : SobolevSection.HasContinuousRepresentatives (A₀.ofBaseSet h₀) volume p 1 :=
    hcB.of_transfersTo SobolevSection.transfersTo_of_contMDiffVectorBundle
  rw [(hD.transport_of_contMDiff hΦ).incidenceSign_eq_of_atlas (A₀.ofBaseSet h₀)
      (hDs.sectionTransport_of_contMDiff hΦ) B hp hp_top hc₀' hcB x,
    hD.incidenceSign_eq_of_atlas A₀ hDs A hp hp_top hc₀ hc x, incidenceSign_def,
    incidenceSign_def,
    ← hD.map_detLineCongr_canonicalDetLineOrientation_sectionTransport A₀ hDs hΦ h₀ hp hp_top]
  -- The isomorphisms induced by `Φ` carry the canonical orientation of `D` to that of its
  -- transport. They turn the evaluation at the points into the evaluation followed by the
  -- complex-linear isomorphism `Π i, Φ (x i)` of the fibres (`toSection_bundleMapL`), which
  -- does not change the complex sign.
  refine Module.Ray.complexAugmentationSign_map_detLineCongr_of_equiv _ _ _
    (LinearEquiv.piCongrRight fun i ↦ (Φ (x i)).toLinearEquiv) (fun w ↦ ?_) _
  ext i
  simp [SobolevSection.toSection_bundleMapL _ hc₀]

end Transport

/-! ### Configurations of two components -/

section DirectSum

variable {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace ℂ M₂] [IsManifold 𝓘(ℂ) ∞ M₂]
  [T2Space M₂] {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedSpace ℂ F₂]
  [IsScalarTower ℝ ℂ F₂] [FiniteDimensional ℝ F₂]
  {V₂ : M₂ → Type*} [TopologicalSpace (TotalSpace F₂ V₂)] [∀ x, AddCommGroup (V₂ x)]
  [∀ x, Module ℝ (V₂ x)] [∀ x, Module ℂ (V₂ x)] [∀ x, IsScalarTower ℝ ℂ (V₂ x)]
  [∀ x, TopologicalSpace (V₂ x)] [∀ x, IsTopologicalAddGroup (V₂ x)]
  [∀ x, ContinuousSMul ℝ (V₂ x)] [∀ x, ContinuousSMul ℂ (V₂ x)] [FiberBundle F₂ V₂]
  [VectorBundle ℂ F₂ V₂]

local instance instVectorBundleRealCauchyRiemannIncidenceSignSnd : VectorBundle ℝ F₂ V₂ :=
  VectorBundle.restrictScalars ℝ ℂ F₂ V₂

variable [ContMDiffVectorBundle ∞ F₂ V₂ 𝓘(ℝ, ℂ)] (A₂ : FiniteBundleAtlas ℂ M₂ F₂ V₂)
  {D₂ : (Π x : M₂, V₂ x) → Π x : M₂, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V₂ x}
  (hD₂ : IsRealCauchyRiemannOperator F₂ (ofComplexManifold ℂ M₂) D₂)
  (hD₂s : ContMDiffCovariantDerivativeOn F₂ ∞ D₂ univ)

/-- **Incidence signs multiply over direct sums.** Let `D` and `D₂` be smooth real
Cauchy–Riemann operators on complex vector bundles over closed Riemann surfaces `M` and `M₂`, with
points `x` on `M` and `x₂` on `M₂`, `1 < p < ∞`. Consider the direct sum of their realizations
`D_p ⊕ D₂_p : W^{1,p}(M, V) × W^{1,p}(M₂, V₂) → Lᵖ × Lᵖ`, which stands in for the operator of the
disjoint union of the two pieces of data, augmented by the direct sum of the evaluations at `x`
and at `x₂`. The complex sign of its canonical orientation, built from the direct sum of the
realizations of the complex-linear parts, relative to that evaluation, is the product of the
incidence signs of `D` at `x` and of `D₂` at `x₂`. For the normal operators of two disjoint embedded
pseudoholomorphic curves through points, this splits the sign of the configuration as the product
of the signs of the two curves. -/
theorem complexAugmentationSign_canonicalDetLineOrientation_prodMap (hp : 1 < p)
    (hp_top : p ≠ ⊤) (hc : SobolevSection.HasContinuousRepresentatives A volume p 1)
    (hc₂ : SobolevSection.HasContinuousRepresentatives A₂ volume p 1) {ι ι₂ : Type*} [Finite ι]
    [Finite ι₂] (x : ι → M) (x₂ : ι₂ → M₂) [FiniteDimensional ℝ (Π i, V (x i))]
    [FiniteDimensional ℝ (Π i, V₂ (x₂ i))] :
    Module.Ray.complexAugmentationSign
        (((hD.isComplexLinearMap_complexLinearPartSobolevL A hDs p).prodMap
          (hD₂.isComplexLinearMap_complexLinearPartSobolevL A₂ hD₂s p)).canonicalDetLineOrientation
          ((hD.isFredholm_complexLinearPartSobolevL A hDs hp hp_top).prodMap
            (hD₂.isFredholm_complexLinearPartSobolevL A₂ hD₂s hp hp_top))
          (IsCompactOperator.prodMap_sub_prodMap
            (hD.isCompactOperator_sobolevL_sub_complexLinearPartSobolevL A hDs hp_top)
            (hD₂.isCompactOperator_sobolevL_sub_complexLinearPartSobolevL A₂ hD₂s hp_top)))
        ((ContinuousLinearMap.pi fun i ↦ SobolevSection.evalL hc (x i) :
            SobolevSection A volume p 1 →ₗ[ℝ] Π i, V (x i)).prodMap
          (ContinuousLinearMap.pi fun i ↦ SobolevSection.evalL hc₂ (x₂ i) :
            SobolevSection A₂ volume p 1 →ₗ[ℝ] Π i, V₂ (x₂ i))) =
      hD.incidenceSign A hDs hp hp_top hc x * hD₂.incidenceSign A₂ hD₂s hp hp_top hc₂ x₂ := by
  rw [incidenceSign_def, incidenceSign_def, canonicalDetLineOrientation_def,
    canonicalDetLineOrientation_def]
  exact IsComplexLinearMap.complexAugmentationSign_canonicalDetLineOrientation_prodMap _ _ _ _ _ _
    _ _

end DirectSum

end Sign

/-! ### Configurations of finitely many components -/

section Pi

variable {κ : Type*} {M : κ → Type*} [∀ j, TopologicalSpace (M j)] [∀ j, ChartedSpace ℂ (M j)]
  [∀ j, IsManifold 𝓘(ℂ) ∞ (M j)] [∀ j, T2Space (M j)] {F : κ → Type*}
  [∀ j, NormedAddCommGroup (F j)] [∀ j, NormedSpace ℝ (F j)] [∀ j, NormedSpace ℂ (F j)]
  [∀ j, IsScalarTower ℝ ℂ (F j)] [∀ j, FiniteDimensional ℝ (F j)] {V : ∀ j, M j → Type*}
  [∀ j, TopologicalSpace (TotalSpace (F j) (V j))] [∀ j x, AddCommGroup (V j x)]
  [∀ j x, Module ℝ (V j x)] [∀ j x, Module ℂ (V j x)] [∀ j x, IsScalarTower ℝ ℂ (V j x)]
  [∀ j x, TopologicalSpace (V j x)] [∀ j x, IsTopologicalAddGroup (V j x)]
  [∀ j x, ContinuousSMul ℝ (V j x)] [∀ j x, ContinuousSMul ℂ (V j x)]
  [∀ j, FiberBundle (F j) (V j)] [∀ j, VectorBundle ℂ (F j) (V j)]

local instance instVectorBundleRealCauchyRiemannIncidenceSignPi (j : κ) :
    VectorBundle ℝ (F j) (V j) :=
  VectorBundle.restrictScalars ℝ ℂ (F j) (V j)

variable [∀ j, ContMDiffVectorBundle ∞ (F j) (V j) 𝓘(ℝ, ℂ)]
  (A : ∀ j, FiniteBundleAtlas ℂ (M j) (F j) (V j))
  {D : ∀ j, (Π x : M j, V j x) → Π x : M j, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V j x}
  (hD : ∀ j, IsRealCauchyRiemannOperator (F j) (ofComplexManifold ℂ (M j)) (D j))
  (hDs : ∀ j, ContMDiffCovariantDerivativeOn (F j) ∞ (D j) univ) {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The additive group of `Lᵖ(M j, Λ^{0,1} ⊗ V j)`, the instance `Submodule.addCommGroup`,
declared for each `j` so that the direct sums below find the family
`∀ j, AddCommGroup (zeroOneSobolevSections (A j) volume p 0)` directly: searched for through
`Submodule.addCommGroup` under the binder `j`, that family exceeds the default instance budget. -/
local instance instAddCommGroupZeroOneSobolevSectionsPi (j : κ) :
    AddCommGroup (zeroOneSobolevSections (A j) volume p 0) :=
  inferInstance

/-- **Incidence signs multiply over finite direct sums.** Let `D j` be a finite family of smooth
real Cauchy–Riemann operators on complex vector bundles `V j` over closed Riemann surfaces `M j`,
each with finitely many points `x j` on `M j`, `1 < p < ∞`. Consider the direct sum of their
realizations `⨁ⱼ D_p j : Πⱼ W^{1,p}(M j, V j) → Πⱼ Lᵖ`, which stands in for the operator of the
disjoint union of the pieces of data, augmented by the evaluation at all the points. The complex
sign of its canonical orientation, built from the direct sum of the realizations of the
complex-linear parts, relative to that evaluation, is the product of the incidence signs of the
`D j` at the `x j`. For the empty family both sides are `1`. For the normal operators of disjoint
embedded pseudoholomorphic curves through points, this splits the sign of the configuration as the
product of the signs of its components. -/
theorem complexAugmentationSign_canonicalDetLineOrientation_piMap [Fintype κ] (hp : 1 < p)
    (hp_top : p ≠ ⊤) (hc : ∀ j, SobolevSection.HasContinuousRepresentatives (A j) volume p 1)
    {ι : κ → Type*} [∀ j, Finite (ι j)] (x : ∀ j, ι j → M j)
    [∀ j, FiniteDimensional ℝ (Π i, V j (x j i))] :
    Module.Ray.complexAugmentationSign
        (IsComplexLinearMap.canonicalDetLineOrientation
          (AlmostComplexStructure.isComplexLinearMap_piMap fun j ↦
            (hD j).isComplexLinearMap_complexLinearPartSobolevL (A j) (hDs j) p)
          (A := ContinuousLinearMap.piMap fun j ↦ (hD j).complexLinearPartSobolevL (A j) (hDs j) p)
          (B := ContinuousLinearMap.piMap fun j ↦ (hD j).sobolevL (A j) (hDs j) volume p)
          (ContinuousLinearMap.IsFredholm.piMap fun j ↦
            (hD j).isFredholm_complexLinearPartSobolevL (A j) (hDs j) hp hp_top)
          (IsCompactOperator.piMap_sub_piMap fun j ↦
            (hD j).isCompactOperator_sobolevL_sub_complexLinearPartSobolevL (A j) (hDs j) hp_top))
        (LinearMap.piMap fun j ↦
          (ContinuousLinearMap.pi fun i ↦ SobolevSection.evalL (hc j) (x j i) :
            SobolevSection (A j) volume p 1 →ₗ[ℝ] Π i, V j (x j i))) =
      ∏ j, (hD j).incidenceSign (A j) (hDs j) hp hp_top (hc j) (x j) := by
  simp only [incidenceSign_def, canonicalDetLineOrientation_def]
  exact IsComplexLinearMap.complexAugmentationSign_canonicalDetLineOrientation_piMap _ _ _ _

end Pi

section LineBundle

variable {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ∞ M] [T2Space M]
  {L : M → Type} [TopologicalSpace (TotalSpace ℂ L)] [∀ x, AddCommGroup (L x)]
  [∀ x, Module ℝ (L x)] [∀ x, Module ℂ (L x)] [∀ x, IsScalarTower ℝ ℂ (L x)]
  [∀ x, TopologicalSpace (L x)] [∀ x, IsTopologicalAddGroup (L x)] [∀ x, ContinuousSMul ℝ (L x)]
  [∀ x, ContinuousSMul ℂ (L x)] [FiberBundle ℂ L] [VectorBundle ℂ ℂ L]

local instance instVectorBundleRealCauchyRiemannIncidenceLine : VectorBundle ℝ ℂ L :=
  VectorBundle.restrictScalars ℝ ℂ ℂ L

variable [ContMDiffVectorBundle ∞ ℂ L 𝓘(ℝ, ℂ)] (A : FiniteBundleAtlas ℂ M ℂ L)
  {D : (Π x : M, L x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] L x}
  (hD : IsRealCauchyRiemannOperator ℂ (ofComplexManifold ℂ M) D)
  (hDs : ContMDiffCovariantDerivativeOn ℂ ∞ D univ)
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

variable [CompactSpace M] [ConnectedSpace M] {d : ℤ}
  (hd : ((complexHomologicalOrientation M).evalFundamentalClass Complex.finrank_real_complex
    (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id M)
    (complexEulerClass ℂ L (r := 0) (finrank_self ℂ))).down = d)

include hd in
/-- On a compact connected Riemann surface, the incidence operator of a smooth real
Cauchy–Riemann operator on a complex line bundle `L` of degree `d = c₁(L)[M]`, at more than `d`
distinct points, is injective: a smooth solution of `D ξ = 0` vanishing at more than `d` points is
zero. -/
theorem sobolevLIncidence_injective (hp : 1 < p)
    (hc : SobolevSection.HasContinuousRepresentatives A volume p 1) {ι : Type*} {x : ι → M}
    (hx : Injective x) (hlt : d < Nat.card ι) :
    Injective (sobolevLIncidence A hD hDs hc x) :=
  (sobolevLIncidence_injective_iff A hD hDs hp hc x).2
    (kerSobolevLEval_injective A hD hDs hp hx (by rwa [hd]))

include hd in
/-- **Automatic regularity of point constraints.** On a compact connected Riemann surface, let `D`
be a smooth real Cauchy–Riemann operator on a complex line bundle `L` of degree
`d = c₁(L)[M]`, whose realization `W^{1,p}(M, L) → Lᵖ(M, Λ^{0,1} ⊗ L)`, `1 < p < ∞`, has
index at least `2 (d + 1)`. Then the incidence operator at at most `d + 1` distinct points is
onto. -/
theorem sobolevLIncidence_surjective_of_le_index (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hc : SobolevSection.HasContinuousRepresentatives A volume p 1)
    {ι : Type*} [Finite ι] {x : ι → M} (hx : Injective x) (hcard : Nat.card ι ≤ d + 1)
    (hind : 2 * (d + 1) ≤ (hD.sobolevL A hDs volume p).index) :
    Surjective (sobolevLIncidence A hD hDs hc x) :=
  (sobolevLIncidence_surjective_iff A hD hDs hp hc x).2
    ⟨sobolevL_surjective_of_le_index A hD hDs hd hp hp_top (by omega) hind,
      kerSobolevLEval_surjective_of_le_index A hD hDs hd hp hx hcard hind⟩

include hd in
/-- **Each point constraint removes two real dimensions.** Under the hypotheses of
`TauCeti.IsRealCauchyRiemannOperator.sobolevLIncidence_surjective_of_le_index`, the kernel of the
incidence operator at `k ≤ d + 1` distinct points, the space of smooth solutions of `D ξ = 0`
vanishing at the points, has real dimension `2 (d + 1 - k)`. -/
theorem finrank_ker_sobolevLIncidence_eq_of_le_index (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hc : SobolevSection.HasContinuousRepresentatives A volume p 1)
    {ι : Type*} [Finite ι] {x : ι → M} (hx : Injective x) (hcard : Nat.card ι ≤ d + 1)
    (hind : 2 * (d + 1) ≤ (hD.sobolevL A hDs volume p).index) :
    (finrank ℝ (sobolevLIncidence A hD hDs hc x).ker : ℤ) = 2 * (d + 1 - Nat.card ι) := by
  have hsurj :=
    sobolevLIncidence_surjective_of_le_index A hD hDs hd hp hp_top hc hx hcard hind
  have := (isFredholm_sobolevLIncidence A hD hDs hp hp_top hc x).finite_ker
  have hindex := index_sobolevLIncidence A hD hDs hp hp_top hc x
  have hle := index_sobolevL_le A hD hDs hd hp
  -- The cokernel of the onto incidence operator is zero, so its index is the kernel dimension.
  rw [ContinuousLinearMap.index_eq_finrank_sub,
    LinearMap.finrank_quotient_range_eq_zero_of_surjective hsurj, finrank_self] at hindex
  omega

include hd in
/-- **The incidence operator at `d + 1` points is an isomorphism.** Under the hypotheses of
`TauCeti.IsRealCauchyRiemannOperator.sobolevLIncidence_surjective_of_le_index`, the incidence
operator at exactly `d + 1` distinct points is bijective. -/
theorem sobolevLIncidence_bijective_of_le_index (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hc : SobolevSection.HasContinuousRepresentatives A volume p 1)
    {ι : Type*} [Finite ι] {x : ι → M} (hx : Injective x) (hcard : Nat.card ι = d + 1)
    (hind : 2 * (d + 1) ≤ (hD.sobolevL A hDs volume p).index) :
    Bijective (sobolevLIncidence A hD hDs hc x) :=
  ⟨sobolevLIncidence_injective A hD hDs hd hp hc hx (by omega),
    sobolevLIncidence_surjective_of_le_index A hD hDs hd hp hp_top hc hx hcard.le hind⟩

include hd in
/-- **On a line bundle of large index the incidence sign is `1`.** On a compact connected Riemann
surface, let `D` be a smooth real Cauchy–Riemann operator on a complex line bundle `L` of degree
`d = c₁(L)[M]`, whose realization has index at least `2 (d + 1)`. Then at `d + 1` distinct points
the incidence sign is `1`, although `D` need not commute with multiplication by `i`. On the sphere
the condition on the index holds in every degree `d ≥ -1`, so embedded pseudoholomorphic spheres
through the right number of points are counted with sign `1`
(`TauCeti.SmoothEmbedding.normalIncidenceSign_eq_one_of_eulerChar_eq_two`). -/
theorem incidenceSign_eq_one_of_le_index (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hc : SobolevSection.HasContinuousRepresentatives A volume p 1)
    {ι : Type*} [Finite ι] {x : ι → M} (hx : Injective x) (hcard : Nat.card ι = d + 1)
    (hind : 2 * (d + 1) ≤ (hD.sobolevL A hDs volume p).index) :
    hD.incidenceSign A hDs hp hp_top hc x = 1 := by
  have hDc := hD.isRealCauchyRiemannOperator_sectionComplexLinearPart
  have hDcs := contMDiffCovariantDerivativeOn_sectionComplexLinearPart (by simp) hDs
  -- Every smooth real Cauchy–Riemann operator on `L` has the index of `D`, so its incidence
  -- operator at the points is bijective.
  have hbij {D' : (Π x : M, L x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] L x}
      (hD' : IsRealCauchyRiemannOperator ℂ (ofComplexManifold ℂ M) D')
      (hD's : ContMDiffCovariantDerivativeOn ℂ ∞ D' univ) :
      Bijective (sobolevLIncidence A hD' hD's hc x) :=
    sobolevLIncidence_bijective_of_le_index A hD' hD's hd hp hp_top hc hx hcard
      (hind.trans (index_sobolevL_eq A hD' hD's hD hDs hp hp_top).le)
  -- So the sign is constant along the segment to `D` from its complex-linear part.
  refine (hDc.incidenceSign_eq_of_forall_bijective_add_smul_sub A hDcs hD hDs hp hp_top hc x
    fun t _ ↦ ?_).trans (hDc.incidenceSign_of_isComplexLinearOperator A hDcs
      hD.isComplexLinearOperator_sectionComplexLinearPart hp hp_top hc (hbij hDc hDcs))
  obtain ⟨D', hD', hD's, h⟩ := exists_sobolevL_eq_complexLinearPartSobolevL_add_smul A hD hDs t
  have hb := hbij hD' hD's
  rwa [sobolevLIncidence_def, h p] at hb

end LineBundle

end IsRealCauchyRiemannOperator

end TauCeti
