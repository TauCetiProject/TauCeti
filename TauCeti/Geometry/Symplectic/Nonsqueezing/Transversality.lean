/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.Relative
public import TauCeti.Geometry.Symplectic.Nonsqueezing.MinimalArea
import TauCeti.Geometry.Symplectic.JHolomorphic.CurveQuotient.Sphere
import TauCeti.Geometry.Symplectic.JHolomorphic.InjectivePointExhaustion
import TauCeti.Geometry.Symplectic.Nonsqueezing.ProductCurve

/-!
# The class-`A` spheres of `S²(a) × T` are transverse relative to a contractible region

Gromov's proof of the nonsqueezing theorem counts pseudoholomorphic spheres of the class
`A = [S² × pt]` in the product `S²(a) × T` of the Riemann sphere `OnePoint ℂ`, with `a` times its
Fubini–Study form `ω_FS`, and a torus `T = ∀ i : ι ⊕ ι, AddCircle (p i)` with its standard
symplectic form `ω_T`. The almost complex structure `J` is prescribed on a closed ball embedded
symplectically in `S²(a) × T`, and may only be perturbed outside it. This file proves that such
perturbations are enough for transversality.

Let `J` be tamed by the product form `σ = pr₁^*(a • ω_FS) + pr₂^*ω_T`, and let `u` be a smooth
`J`-holomorphic sphere of the class `A`, that is, one whose sphere component `pr₁ ∘ u` has mapping
degree one.

* **It is simple.** Its area is `a`, and every nonconstant `J`-sphere has area at least `a`
  (`TauCeti.le_sphereIntegral_smul_fubiniStudyForm_prod_torusSymplecticForm`), so `u` is not a
  multiple cover (`TauCeti.isSimpleSphere_of_degree_fst_eq_one`). Hence it is somewhere injective
  (`TauCeti.isSomewhereInjective_of_degree_fst_eq_one`).
* **It is felt outside the ball.** Let `K` be a closed subset of a contractible open set, such as
  the image of a closed ball inside that of a larger open ball. Then `u` has an injective point
  mapped outside `K`
  (`TauCeti.exists_isInjectivePoint_apply_notMem_of_degree_fst_eq_one`).
* **The universal linearized operator is onto.** Every `Lᵠ` `(0,1)`-form along `u`, `1 < q < ∞`, is
  the sum of a value of the linearized operator `D_u` and a linear combination of the variation
  forms of smooth variations of `J` supported outside `K`. When `J` is compatible with `σ`, the
  variations can be taken tangent to the `σ`-compatible structures.

The compact set and the contractible region attached to a symplectic embedding of a ball are those
of `TauCeti.exists_compatible_forall_eqOn_notMem_image_eval_degreeOneMarkedSphereModuli`: a tame
structure which agrees on that compact set with the one constructed there has a class-`A`
evaluation map which is not onto.

## Main results

* `TauCeti.isSimpleSphere_of_degree_fst_eq_one`,
  `TauCeti.isSomewhereInjective_of_degree_fst_eq_one`: class-`A` spheres are simple and somewhere
  injective, for every tame `J`.
* `TauCeti.exists_isInjectivePoint_apply_notMem_of_degree_fst_eq_one`: they have injective points
  outside every closed subset of a contractible open set.
* `TauCeti.range_sobolevL_sup_span_structureVariations_compl_eq_top_of_degree_fst_eq_one`,
  `range_sobolevL_sup_span_compatibleStructureVariations_compl_eq_top_of_degree_fst_eq_one`: the
  universal linearized operator at a class-`A` sphere is onto with variations of a tame, or
  compatible, `J` supported outside such a subset.

## References

* M. Gromov, *Pseudo holomorphic curves in symplectic manifolds*, Invent. Math. **82** (1985),
  307–347, §0.3.A (the nonsqueezing theorem, proved through `S² × T²ⁿ⁻²`).
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 3.2 (Proposition 3.2.1, the surjectivity of the
  universal operator) and Section 9.3 (the proof of the nonsqueezing theorem).
-/

public section

noncomputable section

open Bundle Function MeasureTheory Set TopologicalSpace
open scoped Manifold ContDiff ENNReal RealInnerProductSpace TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

attribute [local instance] Complex.finrank_real_complex_fact

variable {ι : Type*} [Fintype ι] {p : ι ⊕ ι → ℝ} [∀ i, Fact (0 < p i)] {a : ℝ}
  {J : SmoothAlmostComplexStructure (𝓘(ℝ, ℂ).prod (ModelWithCorners.pi fun _ : ι ⊕ ι ↦ 𝓘(ℝ)))
    (OnePoint ℂ × ∀ i, AddCircle (p i))}
  {K : Set (OnePoint ℂ × ∀ i, AddCircle (p i))}

/-- **The class-`A` spheres of `S²(a) × T` are simple.** Let `J` be an almost complex structure on
`S²(a) × T` tamed by the product form `pr₁^*(a • ω_FS) + pr₂^*ω_T`. A smooth `J`-holomorphic sphere
whose sphere component has degree one does not factor through a holomorphic map of the Riemann
sphere to itself of degree greater than one. -/
theorem isSimpleSphere_of_degree_fst_eq_one
    (hJ : ((a • OnePoint.fubiniStudyForm).prod (torusSymplecticForm p)).Tames J)
    {u : OnePoint ℂ → OnePoint ℂ × ∀ i, AddCircle (p i)}
    (hu : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod (ModelWithCorners.pi fun _ : ι ⊕ ι ↦ 𝓘(ℝ))) ∞ u)
    (hhol : IsPseudoholomorphic (ofComplexManifold ℂ (OnePoint ℂ)) J u)
    (hdeg : degree ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
        (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
      ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
        (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
      (Prod.fst ∘ u) = 1) : IsSimpleSphere u := by
  have hσ := isClosed_smul_fubiniStudyForm_prod_torusSymplecticForm a p
  -- A sphere all of whose values coincide has sphere component of degree zero.
  have hne : ∃ z z', u z ≠ u z' := by
    by_contra! hc
    have h0 := (degree_eq_zero_of_forall_eq (f := Prod.fst ∘ u) (by simp)
      fun z z' ↦ congrArg Prod.fst (hc z z')).symm.trans hdeg
    exact zero_ne_one h0
  -- The area is `a`, and it is positive, so it is less than twice the minimal area `a`.
  have harea :=
    integralTopForm_mpullback_smul_fubiniStudyForm_prod_torusSymplecticForm_eq_degree_mul a hu
  rw [SmoothForm.coe_mpullback, integralTopForm_mpullback_eq_sphereIntegral hσ hu, hdeg,
    Int.cast_one, one_mul] at harea
  have hpos : 0 < a := harea ▸ hJ.sphereIntegral_pos hσ hu hhol fun h ↦
    hne.elim fun z ⟨z', hz⟩ ↦ hz (h z z')
  exact SmoothTwoForm.isSimpleSphere_of_sphereIntegral_lt hJ hσ
    (fun _ ↦ le_sphereIntegral_smul_fubiniStudyForm_prod_torusSymplecticForm hJ) hu hhol hne
    (by rw [harea]; linarith)

/-- **The class-`A` spheres of `S²(a) × T` are somewhere injective**, for every almost complex
structure `J` tamed by the product form `pr₁^*(a • ω_FS) + pr₂^*ω_T`. -/
theorem isSomewhereInjective_of_degree_fst_eq_one
    (hJ : ((a • OnePoint.fubiniStudyForm).prod (torusSymplecticForm p)).Tames J)
    {u : OnePoint ℂ → OnePoint ℂ × ∀ i, AddCircle (p i)}
    (hu : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod (ModelWithCorners.pi fun _ : ι ⊕ ι ↦ 𝓘(ℝ))) ∞ u)
    (hhol : IsPseudoholomorphic (ofComplexManifold ℂ (OnePoint ℂ)) J u)
    (hdeg : degree ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
        (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
      ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
        (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
      (Prod.fst ∘ u) = 1) :
    IsSomewhereInjective 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod (ModelWithCorners.pi fun _ : ι ⊕ ι ↦ 𝓘(ℝ))) u :=
  (isSimpleSphere_iff_isSomewhereInjective (hu.of_le (by simp)) hhol).1
    (isSimpleSphere_of_degree_fst_eq_one hJ hu hhol hdeg)

/-- **The class-`A` spheres of `S²(a) × T` have injective points outside a closed subset of a
contractible region.** Let `J` be tamed by the product form `pr₁^*(a • ω_FS) + pr₂^*ω_T`, and let
`K` be a closed subset of a contractible open subset `U` of `S²(a) × T`. A smooth `J`-holomorphic
sphere whose sphere component has degree one has an injective point which it maps outside `K`. -/
theorem exists_isInjectivePoint_apply_notMem_of_degree_fst_eq_one
    (hJ : ((a • OnePoint.fubiniStudyForm).prod (torusSymplecticForm p)).Tames J)
    {u : OnePoint ℂ → OnePoint ℂ × ∀ i, AddCircle (p i)}
    (hu : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod (ModelWithCorners.pi fun _ : ι ⊕ ι ↦ 𝓘(ℝ))) ∞ u)
    (hhol : IsPseudoholomorphic (ofComplexManifold ℂ (OnePoint ℂ)) J u)
    (hdeg : degree ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
        (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
      ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
        (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
      (Prod.fst ∘ u) = 1)
    (hK : IsClosed K) (U : Opens (OnePoint ℂ × ∀ i, AddCircle (p i))) [ContractibleSpace U]
    (hKU : K ⊆ U) :
    ∃ z, IsInjectivePoint 𝓘(ℝ, ℂ)
      (𝓘(ℝ, ℂ).prod (ModelWithCorners.pi fun _ : ι ⊕ ι ↦ 𝓘(ℝ))) u z ∧ u z ∉ K :=
  (isSomewhereInjective_of_degree_fst_eq_one hJ hu hhol hdeg).exists_isInjectivePoint_apply_notMem
    hJ (isClosed_smul_fubiniStudyForm_prod_torusSymplecticForm a p) hu hhol hK U hKU

section Surjectivity

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (Module.finrank ℝ (ℂ × (ι ⊕ ι → ℝ)) = 2 * Module.finrank ℂ G)]
  {f : C^∞⟮𝓘(ℝ, ℂ), OnePoint ℂ; 𝓘(ℝ, ℂ).prod (ModelWithCorners.pi fun _ : ι ⊕ ι ↦ 𝓘(ℝ)),
    OnePoint ℂ × ∀ i, AddCircle (p i)⟯}

/-- The complex structure `z ↦ J (f z)` on the pullback of the tangent bundle along `f`. -/
local notation "Jf" => (SmoothAlmostComplexStructure.pullbackComplexStructure J f)

/-- The pullback bundle as a real vector bundle, by restriction of scalars. -/
local instance : VectorBundle ℝ G (Jf).Fiber := VectorBundle.restrictScalars ℝ ℂ G (Jf).Fiber

variable {A : FiniteBundleAtlas ℂ (OnePoint ℂ) G (J.pullbackComplexStructure f).Fiber}
  {q : ℝ≥0∞} [Fact (1 ≤ q)]
  [RiemannianBundle (fun x : OnePoint ℂ × ∀ i, AddCircle (p i) ↦
    TangentSpace (𝓘(ℝ, ℂ).prod (ModelWithCorners.pi fun _ : ι ⊕ ι ↦ 𝓘(ℝ))) x)]
  [IsContMDiffRiemannianBundle (𝓘(ℝ, ℂ).prod (ModelWithCorners.pi fun _ : ι ⊕ ι ↦ 𝓘(ℝ))) ∞
    (ℂ × (ι ⊕ ι → ℝ)) (fun x : OnePoint ℂ × ∀ i, AddCircle (p i) ↦
      TangentSpace (𝓘(ℝ, ℂ).prod (ModelWithCorners.pi fun _ : ι ⊕ ι ↦ 𝓘(ℝ))) x)]

/-- **The universal linearized operator at a class-`A` sphere is onto, relative to a contractible
region.** Let `J` be an almost complex structure on `S²(a) × T` tamed by the product form
`pr₁^*(a • ω_FS) + pr₂^*ω_T`, and let `f` be a smooth `J`-holomorphic sphere whose sphere component
has degree one. Let `K` be a closed subset of a contractible open subset `U` of `S²(a) × T`, take
smooth metrics on `S²(a) × T` and on the Riemann sphere, the latter with orthogonal complex
structure, and let `1 < q < ∞`. Then the range of `D_f : W^{1,q} → Lᵠ` and the variation forms of
the smooth variations of `J` with compact support outside `K` span all `Lᵠ` `(0,1)`-forms. -/
theorem range_sobolevL_sup_span_structureVariations_compl_eq_top_of_degree_fst_eq_one
    {_ : MeasurableSpace (OnePoint ℂ)} [BorelSpace (OnePoint ℂ)]
    {_ : RiemannianBundle (fun z : OnePoint ℂ ↦ TangentSpace 𝓘(ℝ, ℂ) z)}
    [IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) ∞ ℂ (fun z : OnePoint ℂ ↦ TangentSpace 𝓘(ℝ, ℂ) z)]
    (hj : ∀ z (v w : TangentSpace 𝓘(ℝ, ℂ) z),
      ⟪ofComplexManifold ℂ (OnePoint ℂ) z v, ofComplexManifold ℂ (OnePoint ℂ) z w⟫ = ⟪v, w⟫)
    (hq : 1 < q) (hq_top : q ≠ ⊤)
    (hJ : ((a • OnePoint.fubiniStudyForm).prod (torusSymplecticForm p)).Tames J)
    (hf : IsPseudoholomorphic (ofComplexManifold ℂ (OnePoint ℂ)) J f)
    (hdeg : degree ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
        (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
      ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
        (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
      (Prod.fst ∘ f) = 1)
    (hK : IsClosed K) (U : Opens (OnePoint ℂ × ∀ i, AddCircle (p i))) [ContractibleSpace U]
    (hKU : K ⊆ U) :
    (IsRealCauchyRiemannOperator.sobolevL (V := (Jf).Fiber) A
        (isRealCauchyRiemannOperator_linearizedCauchyRiemannOperator f J G hf)
        (contMDiffCovariantDerivativeOn_linearizedCauchyRiemannOperator f J G hf) volume q).range ⊔
      Submodule.span ℝ (structureVariations f J A q Kᶜ) = ⊤ :=
  range_sobolevL_linearizedCauchyRiemannOperator_sup_span_structureVariations_compl_eq_top
    hJ (isClosed_smul_fubiniStudyForm_prod_torusSymplecticForm a p) hq hq_top hj hf
    (isSomewhereInjective_of_degree_fst_eq_one hJ f.contMDiff hf hdeg) hK U hKU

/-- **The universal linearized operator at a class-`A` sphere is onto with compatible variations,
relative to a contractible region.** In the setting of
`TauCeti.range_sobolevL_sup_span_structureVariations_compl_eq_top_of_degree_fst_eq_one`, let `J` be
compatible with the product form. Then the range of `D_f` and the variation forms of the smooth
variations of `J` tangent to the compatible structures, with compact support outside `K`, span all
`Lᵠ` `(0,1)`-forms. -/
theorem range_sobolevL_sup_span_compatibleStructureVariations_compl_eq_top_of_degree_fst_eq_one
    {_ : MeasurableSpace (OnePoint ℂ)} [BorelSpace (OnePoint ℂ)]
    {_ : RiemannianBundle (fun z : OnePoint ℂ ↦ TangentSpace 𝓘(ℝ, ℂ) z)}
    [IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) ∞ ℂ (fun z : OnePoint ℂ ↦ TangentSpace 𝓘(ℝ, ℂ) z)]
    (hj : ∀ z (v w : TangentSpace 𝓘(ℝ, ℂ) z),
      ⟪ofComplexManifold ℂ (OnePoint ℂ) z v, ofComplexManifold ℂ (OnePoint ℂ) z w⟫ = ⟪v, w⟫)
    (hq : 1 < q) (hq_top : q ≠ ⊤)
    (hJ : ((a • OnePoint.fubiniStudyForm).prod (torusSymplecticForm p)).Compatible J)
    (hf : IsPseudoholomorphic (ofComplexManifold ℂ (OnePoint ℂ)) J f)
    (hdeg : degree ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
        (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
      ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
        (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
      (Prod.fst ∘ f) = 1)
    (hK : IsClosed K) (U : Opens (OnePoint ℂ × ∀ i, AddCircle (p i))) [ContractibleSpace U]
    (hKU : K ⊆ U) :
    (IsRealCauchyRiemannOperator.sobolevL (V := (Jf).Fiber) A
        (isRealCauchyRiemannOperator_linearizedCauchyRiemannOperator f J G hf)
        (contMDiffCovariantDerivativeOn_linearizedCauchyRiemannOperator f J G hf) volume q).range ⊔
      Submodule.span ℝ (compatibleStructureVariations f J A q hJ.isNondegenerate Kᶜ) = ⊤ :=
  range_sobolevL_linearizedCauchyRiemannOperator_sup_span_compatibleStructureVariations_compl_eq_top
    hJ (isClosed_smul_fubiniStudyForm_prod_torusSymplecticForm a p) hq hq_top hj hf
    (isSomewhereInjective_of_degree_fst_eq_one hJ.tames f.contMDiff hf hdeg) hK U hKU

end Surjectivity

end TauCeti
