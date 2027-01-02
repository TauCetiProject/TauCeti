/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import TauCeti.Geometry.Lie.RealReductive.InvariantForm
public import TauCeti.Geometry.Lie.TestFunction.Basic
public import TauCeti.Geometry.Manifold.DifferentialOperator.PrincipalSymbol.Basic
public import TauCeti.RepresentationTheory.Automorphic.DerivedAction
public import TauCeti.RepresentationTheory.GFinite.Uniform
import TauCeti.Algebra.Lie.UniversalEnveloping.InfinitesimalCharacter.CartanCasimir
import TauCeti.Geometry.Lie.InvariantVectorField.Elliptic
import TauCeti.Geometry.Lie.RealReductive.Polar
import TauCeti.Geometry.Lie.TestFunction.Convolution.Deriv
import TauCeti.Geometry.Lie.TestFunction.MeanValue
import TauCeti.LinearAlgebra.End.Aeval
import TauCeti.LinearAlgebra.Span.Range
import TauCeti.LinearAlgebra.TensorProduct.Submodule.Basic
import TauCeti.MeasureTheory.Group.Convolution.RightRegularIntegral

/-!
# Functions finite under `K` and the centre are convolutions

Let `G` be a real reductive group, given by a reductive Cartan datum
(`TauCeti.Lie.ReductiveCartanDatum`) with maximal compact subgroup `K`, and let `D` be a topological
group, for instance the finite-adelic points of a reductive group over a number field with `G` its
archimedean points. Let `f` be a smooth function of finite level on `G × D`
(`TauCeti.adelicSmoothFunctions`) that is finite under right translation by `K` and finite under the
centre `Z` of the enveloping algebra of the complexified Lie algebra of `G`. This holds for
automorphic forms; neither invariance under a discrete subgroup nor any growth condition is used.

This file proves that there is a compactly supported smooth function `α` on `G`, with
`α(k x k⁻¹) = α(x)` for `k ∈ K`, such that `f = f * α`
(`TauCeti.adelicSmoothFunctions.exists_lieTestFunction_forall_integral_mul_inv_mul_eq`). The same
`α` serves for all `t ∈ D`. This is a theorem of Harish-Chandra without its control of the support:
in the theorem, as stated by Borel (*Automorphic forms on reductive groups*, §4.2), `α` can be
chosen with support in any prescribed neighbourhood of `1`. Here the support of `α` is only known to
be compact. Every derivative of `f` is again a convolution of `f` with a
test function (`exists_lieTestFunction_forall_representation_eq_integral_of_isCenterFinite`), so
that it inherits growth estimates from `f`.

## Outline of the proof

1. The span `W` of the right translates of `f` by `K` is finite-dimensional, stable under the Lie
   algebra of `K`, and consists of functions finite under `Z`. So it lies in a finite-dimensional
   space `V` stable under the operator `Δ` of the inner product `B_θ` on the Lie algebra
   (`TauCeti.UniversalEnvelopingAlgebra.exists_finiteDimensional_forall_sum_lie_lie_mem`).
2. A monic real polynomial `q` kills `Δ` on `V`. So `q(Δ) w = 0` for `w ∈ W`, and `q(Δ)` is elliptic
   and left-invariant
   (`TauCeti.adelicSmoothFunctions.exists_elliptic_forall_complexifyLinearMap_slice_eq_zero`).
3. Solutions of an elliptic left-invariant equation have the mean value property
   (`TauCeti.LieTestFunction.exists_apply_mul_mul_inv_eq_forall_integral_mul_eq_of_elliptic`).

The group `G` need not be connected, and `K` may act nontrivially on `Z`.

One `α` serves for all functions in a space `P` that is uniformly finite under `K` and killed by a
single ideal of finite codimension in `Z`
(`TauCeti.adelicSmoothFunctions.exists_lieTestFunction_forall_mem_integral_mul_eq`). To see this,
one applies the theorem to a single function on `G × S`, for a discrete group `S`, whose slices are
the slices of all functions in `P`. If such functions have a common open level and are uniformly
bounded on compact sets, they are equicontinuous
(`TauCeti.adelicSmoothFunctions.equicontinuous_of_integral_mul_eq`).

## References

* Harish-Chandra, *Discrete series for semisimple Lie groups II*, Acta Math. 116 (1966), §8,
  Theorem 1.
* A. Borel, *Automorphic forms on reductive groups*, in *Automorphic Forms and Applications*,
  IAS/Park City Math. Ser. 12 (2007), §4.2.
* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §§1.6, 1.8, 4.2 and 4.3.
* A. Borel, *Automorphic Forms on SL₂(ℝ)*, Cambridge Tracts in Mathematics 130, 1997, §§2.13–2.14.
-/

public section

open Function MeasureTheory Module Polynomial Set

open scoped ContDiff LieGroup Manifold TensorProduct Topology

attribute [local instance] ContMDiffMul.boundarylessManifold
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace TauCeti.adelicSmoothFunctions

open TauCeti.UniversalEnvelopingAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {D : Type*} [Group D] [TopologicalSpace D] [ContinuousConstSMul (ConjAct D) D]
  (C : Lie.ReductiveCartanDatum I G)

/-- A `K`-finite function `f` finite under the centre lies, with its right translates by `K`, in a
finite-dimensional space stable under `∑ᵢ bᵢ b'ᵢ`, for a basis `b` of the Lie algebra and its dual
basis `b'` under the inner product `B_θ`. -/
private theorem exists_finiteDimensional_forall_sum_derivedAction_mem
    {κ : Type*} [Fintype κ] [DecidableEq κ] (b : Basis κ ℝ (LeftInvariantDerivation I G))
    {f : adelicSmoothFunctions I G D}
    (hfK : Representation.IsGFinite ((rightTranslate I G D).comp
      ((MonoidHom.inl G D).comp C.fixedSubgroup.subtype)) f)
    (hfZ : IsCenterFinite ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) f) :
    let e := leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
      BoundarylessManifold.isInteriorPoint
    ∃ V : Submodule ℂ (adelicSmoothFunctions I G D), FiniteDimensional ℂ V ∧
      (∀ k ∈ C.fixedSubgroup, rightTranslate I G D (k, 1) f ∈ V) ∧
      ∀ v ∈ V, ∑ i, derivedAction I G D (1 ⊗ₜ e (b i)) (derivedAction I G D
        (1 ⊗ₜ e (C.innerForm.dualBasis C.nondegenerate_innerForm b i)) v) ∈ V := by
  intro e
  have : T2Space G := I.t2Space_of_lieGroup ∞
  let j : LeftInvariantDerivation I G →ₗ[ℝ] ℂ ⊗[ℝ] GroupLieAlgebra I G :=
    TensorProduct.mk ℝ ℂ _ 1 ∘ₗ (e : LeftInvariantDerivation I G →ₗ[ℝ] _)
  have hjapp (X) : j X = 1 ⊗ₜ e X := rfl
  have hj (X Y) : j ⁅X, Y⁆ = ⁅j X, j Y⁆ := by
    rw [hjapp, hjapp, hjapp, LieEquiv.map_lie, LieAlgebra.ExtendScalars.bracket_tmul, one_mul]
  have hspan : Submodule.span ℂ (Set.range j) = ⊤ := by
    rw [funext hjapp]
    exact span_one_tmul_eq_top (by rw [EquivLike.range_eq_univ e, Submodule.span_univ])
  -- `W` is the span of the translates of `f` by the fixed subgroup.
  set ρ : Representation ℂ C.fixedSubgroup (adelicSmoothFunctions I G D) :=
    (rightTranslate I G D).comp ((MonoidHom.inl G D).comp C.fixedSubgroup.subtype)
  let W := Submodule.span ℂ (Set.range fun k ↦ ρ k f)
  have : FiniteDimensional ℂ W := (Representation.isGFinite_iff _ f).1 hfK
  have hW (k : G) (hk : k ∈ C.fixedSubgroup) : ∀ w ∈ W, rightTranslate I G D (k, 1) w ∈ W := by
    intro w hw
    have hWρ := Representation.toSubmodule_cyclicSubrepresentation (ρ := ρ) (v := f)
    exact hWρ.le <|
      (Representation.cyclicSubrepresentation ρ f).apply_mem_toSubmodule ⟨k, hk⟩ (hWρ.ge hw)
  have hWk (X : LeftInvariantDerivation I G)
      (hX : X ∈ C.differential.toLieHom.fixedSubalgebra) : ∀ w ∈ W, ⁅j X, w⁆ ∈ W := fun w hw ↦ by
    refine derivedAction_mem_of_forall_rightTranslate_mem (fun s ↦ hW _ ?_) hw
    have h := C.lieExp_mem_fixedSubgroup (X := s • X) (SMulMemClass.smul_mem s hX)
    rw [lieExp_eq_mulInvariantExp, map_smul] at h
    simpa [e] using h
  have hWc : ∀ w ∈ W, IsCenterFinite ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) w := fun w hw ↦ by
    refine mem_centerFiniteSubmodule.1 (Submodule.span_le (p := (centerFiniteSubmodule ℂ
      (ℂ ⊗[ℝ] GroupLieAlgebra I G) (adelicSmoothFunctions I G D)).toSubmodule).2 ?_ hw)
    rintro _ ⟨k, rfl⟩
    exact mem_centerFiniteSubmodule.2 (isCenterFinite_rightTranslate hfZ _)
  obtain ⟨V, hVfin, hWV, hV⟩ := exists_finiteDimensional_forall_sum_lie_lie_mem
    (𝔤 := ℂ ⊗[ℝ] GroupLieAlgebra I G) C.involutive_differential C.form_differential
    C.lieInvariant_form (C.innerForm_eq_twistedForm ▸ C.nondegenerate_innerForm) b (j := j) hj
    hspan hWk hWc
  refine ⟨V, hVfin, fun k hk ↦ hWV (Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩), fun v hv ↦ ?_⟩
  simpa only [lie_eq_derivedAction, hjapp, ← C.innerForm_eq_twistedForm] using hV v hv

/-- **A `K`-finite function finite under the centre satisfies an elliptic equation.** The equation
`P u = 0`, for a left-invariant differential operator `P` whose principal symbol vanishes at no
nonzero covector, holds on every slice of every right translate of `f` by an element of `K`. -/
theorem exists_elliptic_forall_complexifyLinearMap_slice_eq_zero [T2Space G]
    {f : adelicSmoothFunctions I G D}
    (hfK : Representation.IsGFinite ((rightTranslate I G D).comp
      ((MonoidHom.inl G D).comp C.fixedSubgroup.subtype)) f)
    (hfZ : IsCenterFinite ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) f) :
    ∃ (m : ℕ) (P : differentialOperators ℝ C^∞⟮I, G; ℝ⟯ C^∞⟮I, G; ℝ⟯ C^∞⟮I, G; ℝ⟯ m),
      (∀ (x : G) (ξ : TangentSpace I x →L[ℝ] ℝ), ξ ≠ 0 →
        smoothPrincipalSymbol I BoundarylessManifold.isInteriorPoint P ξ ≠ 0) ∧
      (∀ (g : G) (u : C^∞⟮I, G; ℝ⟯), P.val (u.comp (𝑳 I g)) = (P.val u).comp (𝑳 I g)) ∧
      ∀ k ∈ C.fixedSubgroup, ∀ t, ContMDiffMap.complexifyLinearMap P.val
        (slice I G t (rightTranslate I G D (k, 1) f)) = 0 := by
  classical
  have : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let b := Module.finBasis ℝ (LeftInvariantDerivation I G)
  obtain ⟨V, _, hfV, hV⟩ := exists_finiteDimensional_forall_sum_derivedAction_mem C b hfK hfZ
  obtain ⟨Δ, hΔ, hΔL, hΔV⟩ := exists_elliptic_leftInvariant_complexifyLinearMap_eq_sum b
    C.posDef_innerForm.anisotropic
  let T := onSlices I G D (ContMDiffMap.complexifyLinearMap Δ.val)
  have hT : ∀ v ∈ V, T v ∈ V := fun v hv ↦ by
    convert hV v hv using 1
    refine adelicSmoothFunctions.ext fun t ↦ ?_
    simp only [T, slice_onSlices, hΔV, map_sum, slice_derivedAction,
      Lie.complexLeftInvariantDerivation_one_tmul,
      ← leftInvariantDerivationLieEquivGroupLieAlgebra_symm_apply
        BoundarylessManifold.isInteriorPoint, LieEquiv.symm_apply_apply]
  obtain ⟨q, hq, hqV⟩ := Module.End.exists_monic_forall_aeval_apply_eq_zero (k := ℝ) hT
  refine ⟨_, ⟨_, aeval_mem_differentialOperators Δ.property (le_refl q.natDegree)⟩, fun x ξ hξ ↦ ?_,
    fun g u ↦ ?_, fun k hk t ↦ ?_⟩
  · rw [smoothPrincipalSymbol_aeval _ two_ne_zero _ le_rfl, hq.coeff_natDegree, one_mul]
    exact pow_ne_zero _ (hΔ x ξ hξ)
  · simpa using congr($(Module.End.aeval_comp_of_comp_eq
      (f := (ContMDiffMap.compRightAlgHom ℝ ℝ (𝑳 I g)).toLinearMap) (g := Δ.val) (g₂ := Δ.val)
      (LinearMap.ext fun u ↦ by simpa using hΔL g u) q) u)
  · rw [ContMDiffMap.complexifyLinearMap_aeval]
    have h : aeval T q = onSlices I G D (aeval (ContMDiffMap.complexifyLinearMap Δ.val) q) :=
      aeval_algHom_apply ((onSlices I G D).restrictScalars ℝ) _ q
    rw [← slice_onSlices, ← h, hqV _ (hfV k hk), map_zero]

/-- **Harish-Chandra's theorem on functions finite under `K` and the centre, without control of the
support.** For a left Haar measure `μ` on `G` there is a test function `α` on `G`, invariant under
conjugation by `K`, with `∫ α(y) f(x y, t) dμ(y) = f(x, t)`: the function `f` is fixed by the action
of `α` by right translation. Harish-Chandra's theorem also gives such an `α` with support in any
prescribed neighbourhood of `1`; this is not part of the statement. -/
theorem exists_lieTestFunction_forall_integral_mul_eq
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    {f : adelicSmoothFunctions I G D}
    (hfK : Representation.IsGFinite ((rightTranslate I G D).comp
      ((MonoidHom.inl G D).comp C.fixedSubgroup.subtype)) f)
    (hfZ : IsCenterFinite ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) f) :
    ∃ α : LieTestFunction I G, (∀ k ∈ C.fixedSubgroup, ∀ x, α (k * x * k⁻¹) = α x) ∧
      ∀ x t, ∫ y, α y * f.val (x * y, t) ∂μ = f.val (x, t) := by
  have := I.t2Space_of_lieGroup (G := G) ∞
  have := C.sigmaCompactSpace
  obtain ⟨m, P, hP, hPL, hPf⟩ := exists_elliptic_forall_complexifyLinearMap_slice_eq_zero C hfK hfZ
  obtain ⟨α, hα, h⟩ :=
    LieTestFunction.exists_apply_mul_mul_inv_eq_forall_integral_mul_eq_of_elliptic
      μ C.isCompact_fixedSubgroup P hP hPL
  refine ⟨α, hα, fun x t ↦ ?_⟩
  simp only [← slice_apply]
  refine h (slice I G t f) (fun k hk ↦ ?_) x
  convert hPf k hk t using 2
  ext x
  simp

/-- **Harish-Chandra's theorem in convolution form, without control of the support**: `f = f * α`
for some test function `α` on `G` invariant under conjugation by `K`, where
`(f * α)(x, t) = ∫ f(y, t) α(y⁻¹ x) dμ(y)` is the convolution over the archimedean component, for a
left Haar measure `μ` on `G`. Harish-Chandra's theorem also gives such an `α` with support in any
prescribed neighbourhood of `1`; this is not part of the statement. -/
theorem exists_lieTestFunction_forall_integral_mul_inv_mul_eq
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    {f : adelicSmoothFunctions I G D}
    (hfK : Representation.IsGFinite ((rightTranslate I G D).comp
      ((MonoidHom.inl G D).comp C.fixedSubgroup.subtype)) f)
    (hfZ : IsCenterFinite ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) f) :
    ∃ α : LieTestFunction I G, (∀ k ∈ C.fixedSubgroup, ∀ x, α (k * x * k⁻¹) = α x) ∧
      ∀ x t, ∫ y, f.val (y, t) * α (y⁻¹ * x) ∂μ = f.val (x, t) := by
  have := topologicalGroup_of_lieGroup (G := G) I ∞
  obtain ⟨α, hα, h⟩ := exists_lieTestFunction_forall_integral_mul_eq C μ hfK hfZ
  refine ⟨.inversion α, fun k hk x ↦ ?_, fun x t ↦ ?_⟩
  · simpa [mul_assoc] using hα k hk x⁻¹
  · rw [← integral_mul_left_eq_self _ x, ← h x t]
    simp [mul_comm]

/-! ### One test function for a whole space of functions -/

/-- The uniform theorem for the values at `t s` of functions `φ s`, for `s` in a discrete group.
These values make up a single function on `G × S`. -/
private theorem exists_lieTestFunction_forall_integral_mul_eq_of_discrete
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    {P : Submodule ℂ (adelicSmoothFunctions I G D)}
    (hK : Representation.IsUniformlyGFiniteOn ((rightTranslate I G D).comp
      ((MonoidHom.inl G D).comp C.fixedSubgroup.subtype)) P)
    {𝔞 : Ideal (Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)))}
    (h𝔞 : Module.Finite ℂ (_ ⧸ 𝔞)) (hP : ∀ f ∈ P, ∀ z ∈ 𝔞, centralAction ℂ _ _ z f = 0)
    {S : Type*} [Group S] [TopologicalSpace S] [DiscreteTopology S] (φ : S → P) (t : S → D) :
    ∃ α : LieTestFunction I G, (∀ k ∈ C.fixedSubgroup, ∀ x, α (k * x * k⁻¹) = α x) ∧
      ∀ s x, ∫ y, α y * (φ s).val.val (x * y, t s) ∂μ = (φ s).val.val (x, t s) := by
  have : ContinuousConstSMul (ConjAct S) S := ⟨fun _ ↦ continuous_of_discreteTopology⟩
  let F := ofSlices (fun s ↦ slice I G (t s) (φ s).val)
    ⟨⟨⊥, isOpen_discrete _⟩, fun s j hj ↦ by rw [Subgroup.mem_bot.1 hj, mul_one]⟩
  have hF s : slice I G s F = slice I G (t s) (φ s).val := slice_ofSlices _ s
  have hFx x s : F.val (x, s) = (φ s).val.val (x, t s) := by
    rw [← slice_apply, hF, slice_apply]
  obtain ⟨n, k, hk⟩ := Representation.isUniformlyGFiniteOn_iff_exists_fin.1 hK
  have hFK : Representation.IsGFinite ((rightTranslate I G S).comp
      ((MonoidHom.inl G S).comp C.fixedSubgroup.subtype)) F := by
    refine (Representation.isGFinite_iff _ _).2 <| Submodule.finite_span_range_iff_exists_fin.2
      ⟨n, k, fun g ↦ (hk g).imp fun c hc ↦ ?_⟩
    refine Subtype.ext (funext fun ⟨x, s⟩ ↦ ?_)
    simpa [hFx] using congr($(hc _ (φ s).property).val (x, t s))
  have hFZ : IsCenterFinite ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) F := by
    refine isCenterFinite_iff.2 ⟨𝔞, h𝔞, fun z hz ↦ adelicSmoothFunctions.ext fun s ↦ ?_⟩
    rw [centralAction_apply, slice_representation, hF, ← slice_representation,
      ← centralAction_apply, hP _ (φ s).property z hz, map_zero, map_zero]
  obtain ⟨α, hα, h⟩ := exists_lieTestFunction_forall_integral_mul_eq C μ hFK hFZ
  exact ⟨α, hα, fun s x ↦ by simpa only [hFx] using h x s⟩

/-- **Harish-Chandra's theorem, uniformly.** Let `P` be a space of smooth functions of finite level
that is uniformly finite under `K` and killed by an ideal of finite codimension in the centre of the
enveloping algebra. Then a single test function `α` on `G`, invariant under conjugation by `K`,
satisfies `∫ α(y) f(x y, t) dμ(y) = f(x, t)` for all `f ∈ P`. -/
theorem exists_lieTestFunction_forall_mem_integral_mul_eq
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    {P : Submodule ℂ (adelicSmoothFunctions I G D)}
    (hK : Representation.IsUniformlyGFiniteOn ((rightTranslate I G D).comp
      ((MonoidHom.inl G D).comp C.fixedSubgroup.subtype)) P)
    {𝔞 : Ideal (Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)))}
    (h𝔞 : Module.Finite ℂ (_ ⧸ 𝔞)) (hP : ∀ f ∈ P, ∀ z ∈ 𝔞, centralAction ℂ _ _ z f = 0) :
    ∃ α : LieTestFunction I G, (∀ k ∈ C.fixedSubgroup, ∀ x, α (k * x * k⁻¹) = α x) ∧
      ∀ f ∈ P, ∀ x t, ∫ y, α y * f.val (x * y, t) ∂μ = f.val (x, t) := by
  -- Every pair `(f, t)` occurs in the family indexed by `Multiplicative P × D`.
  let S := Multiplicative P × D
  let : TopologicalSpace S := ⊥
  have : DiscreteTopology S := ⟨rfl⟩
  obtain ⟨α, hα, h⟩ := exists_lieTestFunction_forall_integral_mul_eq_of_discrete C μ hK h𝔞 hP
    (fun s : S ↦ s.1.toAdd) Prod.snd
  exact ⟨α, hα, fun f hf x t ↦ h (.ofAdd ⟨f, hf⟩, t) x⟩

/-! ### Equicontinuity -/

omit [ContinuousConstSMul (ConjAct D) D] in
/-- **Functions reproduced by one test function are equicontinuous.** Suppose that the smooth
functions `F i` of a common open level `J` satisfy `∫ α(y) F i (x y, t) dμ(y) = F i (x, t)` for one
test function `α` on `G`, and that they are uniformly bounded on every compact set. Then they are
equicontinuous. -/
theorem equicontinuous_of_integral_mul_eq [ContinuousConstSMul D D] [MeasurableSpace G]
    [BorelSpace G] {μ : Measure G} [μ.IsMulLeftInvariant] [IsLocallyFiniteMeasure μ]
    [μ.InnerRegularCompactLTTop] {ι : Type*} {F : ι → adelicSmoothFunctions I G D}
    {J : OpenSubgroup D} (hJ : ∀ i, (F i).val ∈ level I G J.toSubgroup) {α : LieTestFunction I G}
    (hα : ∀ i x t, ∫ y, α y * (F i).val (x * y, t) ∂μ = (F i).val (x, t))
    (hF : ∀ S : Set (G × D), IsCompact S → ∃ M : ℝ, ∀ i, ∀ x ∈ S, ‖(F i).val x‖ ≤ M) :
    Equicontinuous fun i ↦ (F i).val := by
  have := topologicalGroup_of_lieGroup (G := G) I ∞
  have := Manifold.locallyCompact_of_finiteDimensional (M := G) I
  rintro ⟨a, t⟩
  -- On the slice at `t` this is equicontinuity of the convolutions with `α`.
  have h := equicontinuous_integral_smul_apply_mul (μ := μ) (F := fun i x ↦ (F i).val (x, t))
    (α.continuous.integrable_of_hasCompactSupport α.hasCompactSupport) α.hasCompactSupport
    (fun i ↦ (contMDiff_slice (F i) t).continuous.aestronglyMeasurable) (fun S hS ↦
      (hF (S ×ˢ {t}) (hS.prod isCompact_singleton)).imp fun M hM i x hx ↦
        hM i (x, t) (mk_mem_prod hx (mem_singleton t))) a
  simp only [smul_eq_mul, hα] at h
  -- The functions do not depend on the second variable in the neighbourhood `t J` of `t`.
  have hJt : ∀ᶠ t' in 𝓝 t, t⁻¹ * t' ∈ J :=
    (continuous_const_smul t⁻¹).continuousAt.eventually_mem (J.isOpen.mem_nhds (by simp))
  refine fun U hU ↦ ((h U hU).prod_nhds hJt).mono fun ⟨x, t'⟩ ⟨hx, ht'⟩ i ↦ ?_
  have ht : (F i).val (x, t') = (F i).val (x, t) := by
    simpa using mem_rightTranslationStabilizer.1 ((mem_level_iff.1 (hJ i)).2 x ht') t
  simpa only [ht] using hx i

/-! ### Derivatives -/

omit [FiniteDimensional ℝ E] [ContinuousConstSMul (ConjAct D) D] in
/-- If `g x = ∫ α(y) f(x y) dμ(y)` for a test function `α`, the integral being over the archimedean
component, then every derivative `R(u) g` is of the same form, with a test function depending only
on `u` and `α`. -/
theorem exists_lieTestFunction_forall_representation_eq_integral [CompleteSpace E]
    [MeasurableSpace G] [OpensMeasurableSpace G] [MeasurableMul G] (μ : Measure G)
    [IsLocallyFiniteMeasure μ] [μ.IsMulLeftInvariant]
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)) (α : LieTestFunction I G) :
    ∃ β : LieTestFunction I G, ∀ f g : adelicSmoothFunctions I G D,
      (∀ x t, g.val (x, t) = ∫ y, α y * f.val (x * y, t) ∂μ) → ∀ x t,
        (representation ℂ _ (adelicSmoothFunctions I G D) u g).val (x, t) =
          ∫ y, β y * f.val (x * y, t) ∂μ := by
  have := I.t2Space_of_lieGroup (G := G) ∞
  have := topologicalGroup_of_lieGroup (G := G) I ∞
  have hint (β : LieTestFunction I G) (f : adelicSmoothFunctions I G D) (x : G) (t : D) :
      Integrable (fun y ↦ β y * f.val (x * y, t)) μ :=
    (β.continuous.mul ((contMDiff_slice f t).continuous.comp (continuous_const_mul x)))
      |>.integrable_of_hasCompactSupport β.hasCompactSupport.mul_right
  -- Linear combinations of convolutions are convolutions.
  have hadd (β γ : LieTestFunction I G) (f : adelicSmoothFunctions I G D) (x : G) (t : D) :
      ∫ y, (β + γ) y * f.val (x * y, t) ∂μ =
        ∫ y, β y * f.val (x * y, t) ∂μ + ∫ y, γ y * f.val (x * y, t) ∂μ := by
    simp only [add_apply, add_mul, integral_add (hint β f x t) (hint γ f x t)]
  have hsmul (c : ℂ) (β : LieTestFunction I G) (f : adelicSmoothFunctions I G D) (x : G) (t : D) :
      ∫ y, (c • β) y * f.val (x * y, t) ∂μ = c * ∫ y, β y * f.val (x * y, t) ∂μ := by
    simp only [smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]
  induction u using UniversalEnvelopingAlgebra.induction_ι generalizing α with
  | algebraMap c =>
    exact ⟨c • α, fun f g h x t ↦ by
      rw [hsmul, ← h, AlgHom.commutes]
      simp⟩
  | add u v hu hv =>
    obtain ⟨β, hβ⟩ := hu α
    obtain ⟨γ, hγ⟩ := hv α
    exact ⟨β + γ, fun f g h x t ↦ by
      rw [hadd, ← hβ f g h, ← hγ f g h]
      simp⟩
  | mul u v hu hv =>
    obtain ⟨β, hβ⟩ := hv α
    obtain ⟨γ, hγ⟩ := hu β
    exact ⟨γ, fun f g h x t ↦ by simpa using hγ f _ (hβ f g h) x t⟩
  | ι X =>
    simp only [representation_ι, LieModule.toEnd_apply_apply, lie_eq_derivedAction]
    induction X using TensorProduct.inductionOn with
    | add X Y hX hY =>
      obtain ⟨β, hβ⟩ := hX
      obtain ⟨γ, hγ⟩ := hY
      exact ⟨β + γ, fun f g h x t ↦ by
        rw [hadd, ← hβ f g h, ← hγ f g h]
        simp⟩
    | tmul c X =>
      refine ⟨c • -LieTestFunction.leftDeriv X α, fun f g h x t ↦ ?_⟩
      rw [hsmul, TensorProduct.tmul_eq_smul_one_tmul, map_smul, LinearMap.smul_apply,
        Subalgebra.coe_smul, Pi.smul_apply, smul_eq_mul]
      refine congrArg (c * ·) ((hasDerivAt_apply_mul_mulInvariantExp_smul_zero X g x t).unique ?_)
      simpa only [h, slice_apply] using
        LieTestFunction.hasDerivAt_integral_mul_apply_mul_mulInvariantExp_smul_zero μ X α
          (contMDiff_slice f t).continuous.locallyIntegrable x

/-- **Every derivative of a function finite under `K` and the centre is a convolution of the
function itself**, with a test function on the archimedean component. -/
theorem exists_lieTestFunction_forall_representation_eq_integral_of_isCenterFinite
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    {f : adelicSmoothFunctions I G D}
    (hfK : Representation.IsGFinite ((rightTranslate I G D).comp
      ((MonoidHom.inl G D).comp C.fixedSubgroup.subtype)) f)
    (hfZ : IsCenterFinite ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) f)
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)) :
    ∃ β : LieTestFunction I G, ∀ x t,
      (representation ℂ _ (adelicSmoothFunctions I G D) u f).val (x, t) =
        ∫ y, β y * f.val (x * y, t) ∂μ := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := G) I
  have := topologicalGroup_of_lieGroup (G := G) I ∞
  obtain ⟨α, -, hα⟩ := exists_lieTestFunction_forall_integral_mul_eq C μ hfK hfZ
  obtain ⟨β, hβ⟩ := exists_lieTestFunction_forall_representation_eq_integral (D := D) μ u α
  exact ⟨β, hβ f f fun x t ↦ (hα x t).symm⟩

end TauCeti.adelicSmoothFunctions
