/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Isometry.GrassmannBundle
public import TauCeti.Geometry.MeasureTheory.Varifold.Bundle.Pushforward.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Coordinates

/-!
# Push-forward of varifolds between Riemannian manifolds

Let `f : M → M'` be a `C¹` map between Riemannian manifolds. A `k`-varifold on `M` is a measure,
finite on compact sets, on the Grassmann bundle `G_k(M) = grassmannBundle E (TangentSpace I) k` of
`k`-planes of the tangent spaces. The **push-forward** of a measure `V` on `G_k(M)` is the
measure on `G_k(M')` with

`f_# V (s) = ∫ 1_s(f x, df_x S) J_S f(x) dV(x, S)`,

where `J_S f(x)` is the Jacobian of `df_x` along the plane `S`, and the integrand is `0` where
`J_S f(x) = 0`. It is the push-forward `TauCeti.grassmannBundle.pushforward` of varifolds on the
Grassmann bundles of vector bundles, for the bundle map given by the differentials `df_x`
(`mfderiv`). This file specializes that theory: a `C¹` map has continuous differential in the
coordinates of the tangent bundles, and the chain rule for `mfderiv` gives functoriality.

The metrics need only be continuous, the manifolds may have boundary or corners, and their
dimensions are arbitrary. A varifold on an open subset `U` of `M` is a varifold on the manifold `U`.
That `f` is proper on the support of `V` is stated as: for every compact `K ⊆ M'`, the set
`f⁻¹ K ∩ spt ‖V‖` is compact. Under this hypothesis the push-forward of a varifold is a varifold;
without it `f_# V` need not be finite on compact sets. It is also used for the support of `f_# V`,
but not for the integral formulas or functoriality.

## Main declarations

* `TauCeti.grassmannBundle.mpushforward`: the push-forward `f_# V` along `f : M → M'`.
* `TauCeti.grassmannBundle.lintegral_mpushforward`,
  `TauCeti.grassmannBundle.integral_mpushforward`: integrals against `f_# V`.
* `TauCeti.grassmannBundle.mpushforward_apply`: the value of `f_# V` on a measurable set;
  `TauCeti.grassmannBundle.mpushforward_restrict`: its restriction to the planes over a set.
* `TauCeti.grassmannBundle.weight_mpushforward`,
  `TauCeti.grassmannBundle.weight_mpushforward_apply`: the mass formula, `‖f_# V‖` is the image
  under `f` of `J_S f(x) dV(x, S)`.
* `TauCeti.grassmannBundle.weight_mpushforward_apply_le`: `‖f_# V‖(s) ≤ Cᵏ ‖V‖(f⁻¹ s)` when
  `‖df_x‖ ≤ C`.
* `TauCeti.grassmannBundle.mpushforward_id`, `TauCeti.grassmannBundle.mpushforward_comp`:
  functoriality.
* `TauCeti.grassmannBundle.mpushforward_of_isometry`,
  `TauCeti.RiemannianIsometry.mpushforward_eq_map`: for an isometric immersion or a Riemannian
  isometry there is no density.
* `TauCeti.grassmannBundle.support_weight_mpushforward_subset`,
  `TauCeti.grassmannBundle.support_weight_mpushforward_eq`: the support of `f_# V`, for `f` proper
  on the support of `V`. `TauCeti.grassmannBundle.image_support_subset_support_weight_mpushforward`
  is the inclusion that needs no properness.
* `TauCeti.grassmannBundle.isFiniteMeasureOnCompacts_mpushforward`: `f_# V` is a varifold when `f`
  is proper on the support of `V`.
* `TauCeti.grassmannBundle.varifoldTendsto_mpushforward`: continuity under varifold convergence.

## References

* W. K. Allard, *On the first variation of a varifold*, Ann. of Math. 95 (1972), §3.
* L. Simon, *Lectures on Geometric Measure Theory*, §39.
-/

public section

noncomputable section

open Bundle Function Manifold MeasureTheory Module Set
open scoped ContDiff ENNReal Manifold

namespace TauCeti

namespace grassmannBundle

variable {E E' E'' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  {H H' H'' : Type*} [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H'']
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'} {I'' : ModelWithCorners ℝ E'' H''}
  {M M' M'' : Type*} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace M']
  [ChartedSpace H' M'] [TopologicalSpace M''] [ChartedSpace H'' M'']
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [RiemannianBundle (fun x : M' ↦ TangentSpace I' x)]
  [RiemannianBundle (fun x : M'' ↦ TangentSpace I'' x)]
  [IsManifold I 1 M] [IsManifold I' 1 M'] [IsManifold I'' 1 M''] {k : ℕ}
  {f : M → M'} {g : M' → M''}
  {V V₁ V₂ : Measure (grassmannBundle E (TangentSpace I : M → Type _) k)}

/-! ### The push-forward -/

variable (I I' f) in
/-- The **push-forward** `f_# V` of a measure `V` on the Grassmann bundle `G_k(M)` of a Riemannian
manifold `M`, for instance a `k`-varifold, along a map
`f : M → M'` of Riemannian manifolds: the image of `J_S f(x) dV(x, S)` under
`(x, S) ↦ (f x, df_x S)`. It is the push-forward of varifolds on Grassmann bundles for the bundle
map given by the differentials of `f`, and is intended for `C¹` maps. -/
abbrev mpushforward (V : Measure (grassmannBundle E (TangentSpace I : M → Type _) k)) :
    Measure (grassmannBundle E' (TangentSpace I' : M' → Type _) k) :=
  pushforward E' f (mfderiv I I' f) V

/-- **The identity**: `id_# V = V`. -/
@[simp]
theorem mpushforward_id (V : Measure (grassmannBundle E (TangentSpace I : M → Type _) k)) :
    mpushforward I I id V = V := by
  have h : mfderiv I I (id : M → M) = fun x ↦ ContinuousLinearMap.id ℝ (TangentSpace I x) :=
    funext fun _ ↦ mfderiv_id
  rw [mpushforward, h]
  exact pushforward_id V

variable [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E' (fun x : M' ↦ TangentSpace I' x)]
  [IsContinuousRiemannianBundle E'' (fun x : M'' ↦ TangentSpace I'' x)]

/-- **Functoriality**: `(g ∘ f)_# V = g_# (f_# V)` for `C¹` maps `f` and `g`. No properness is
needed for this identity of measures. -/
theorem mpushforward_comp (hg : ContMDiff I' I'' 1 g) (hf : ContMDiff I I' 1 f) :
    mpushforward I I'' (g ∘ f) V = mpushforward I' I'' g (mpushforward I I' f V) := by
  have h : mfderiv I I'' (g ∘ f) = fun x ↦ mfderiv I' I'' g (f x) ∘L mfderiv I I' f x :=
    funext fun x ↦ mfderiv_comp x (hg.mdifferentiable one_ne_zero _)
      (hf.mdifferentiable one_ne_zero x)
  rw [mpushforward, h]
  exact pushforward_comp hf.continuous
    (fun x ↦ (hf x).continuousAt_inCoordinates_mfderiv)
    hg.continuous fun y ↦ (hg y).continuousAt_inCoordinates_mfderiv

section

variable (hf : ContMDiff I I' 1 f)
include hf

/-- **Integrals against a push-forward** of nonnegative functions:
`∫ φ d(f_# V) = ∫ J_S f(x) φ(f x, df_x S) dV(x, S)`, the integrand being `0` where
`J_S f(x) = 0`. -/
theorem lintegral_mpushforward {φ : grassmannBundle E' (TangentSpace I' : M' → Type _) k → ℝ≥0∞}
    (hφ : AEMeasurable φ (mpushforward I I' f V)) :
    ∫⁻ q, φ q ∂mpushforward I I' f V =
      ∫⁻ p, if h : jacobian f (mfderiv I I' f) p ≠ 0 then
        ENNReal.ofReal (jacobian f (mfderiv I I' f) p) *
          φ (imagePlane E' f (mfderiv I I' f) ⟨p, h⟩) else 0 ∂V :=
  lintegral_pushforward (A := mfderiv I I' f) hf.continuous
    (fun x ↦ (hf x).continuousAt_inCoordinates_mfderiv) hφ

/-- **Integrals against a push-forward** of vector-valued functions:
`∫ φ d(f_# V) = ∫ J_S f(x) φ(f x, df_x S) dV(x, S)`, the integrand being `0` where
`J_S f(x) = 0`. -/
theorem integral_mpushforward {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {φ : grassmannBundle E' (TangentSpace I' : M' → Type _) k → G}
    (hφ : AEStronglyMeasurable φ (mpushforward I I' f V)) :
    ∫ q, φ q ∂mpushforward I I' f V =
      ∫ p, if h : jacobian f (mfderiv I I' f) p ≠ 0 then
        jacobian f (mfderiv I I' f) p •
          φ (imagePlane E' f (mfderiv I I' f) ⟨p, h⟩) else 0 ∂V :=
  integral_pushforward (A := mfderiv I I' f) hf.continuous
    (fun x ↦ (hf x).continuousAt_inCoordinates_mfderiv) hφ

/-- **The push-forward of a set** `s` of planes is the integral of `J_S f(x)` over the planes
`(x, S)` with `(f x, df_x S) ∈ s`. -/
theorem mpushforward_apply {s : Set (grassmannBundle E' (TangentSpace I' : M' → Type _) k)}
    (hs : MeasurableSet s) :
    mpushforward I I' f V s =
      ∫⁻ p in {p | ∃ h : jacobian f (mfderiv I I' f) p ≠ 0,
        imagePlane E' f (mfderiv I I' f) ⟨p, h⟩ ∈ s},
        ENNReal.ofReal (jacobian f (mfderiv I I' f) p) ∂V :=
  pushforward_apply (A := mfderiv I I' f) hf.continuous
    (fun x ↦ (hf x).continuousAt_inCoordinates_mfderiv) hs

/-- The push-forward is additive in the varifold. -/
theorem mpushforward_add :
    mpushforward I I' f (V₁ + V₂) = mpushforward I I' f V₁ + mpushforward I I' f V₂ :=
  pushforward_add (A := mfderiv I I' f) hf.continuous
    (fun x ↦ (hf x).continuousAt_inCoordinates_mfderiv)

/-- The push-forward commutes with multiplication by a constant. -/
theorem mpushforward_smul (c : ℝ≥0∞) :
    mpushforward I I' f (c • V) = c • mpushforward I I' f V :=
  pushforward_smul (A := mfderiv I I' f) hf.continuous
    (fun x ↦ (hf x).continuousAt_inCoordinates_mfderiv) c

/-- **Isometric immersions**: if every differential `df_x` is an isometry, then `f_# V` is the image
of `V` under `(x, P) ↦ (f x, df_x P df_x†)` (`TauCeti.grassmannBundle.coe_imagePlane_of_isometry`),
without any density. -/
theorem mpushforward_of_isometry (h : ∀ x, Isometry (mfderiv I I' f x)) :
    mpushforward I I' f V = V.map fun p ↦ imagePlane E' f (mfderiv I I' f)
      ⟨p, (jacobian_eq_one_of_isometry (h _)).trans_ne one_ne_zero⟩ :=
  pushforward_of_isometry (A := mfderiv I I' f) hf.continuous
    (fun x ↦ (hf x).continuousAt_inCoordinates_mfderiv) h

/-- **Continuity of the push-forward under varifold convergence.** Let `V_n → V` be varifolds on `M`
whose supports all lie in a set `C` on which `f` is proper: the points of `C` that `f` sends into a
compact set form a compact set. Then `f_# V_n → f_# V`. -/
theorem varifoldTendsto_mpushforward [T2Space M] [HereditarilyLindelofSpace M]
    [MeasurableSpace M] [BorelSpace M]
    {V : ℕ → Measure (grassmannBundle E (TangentSpace I : M → Type _) k)}
    {V₀ : Measure (grassmannBundle E (TangentSpace I : M → Type _) k)} (h : VarifoldTendsto V V₀)
    {C : Set M} (hprop : ∀ K : Set M', IsCompact K → IsCompact (f ⁻¹' K ∩ C))
    (hV : ∀ n, (weight (V n)).support ⊆ C) (hV₀ : (weight V₀).support ⊆ C) :
    VarifoldTendsto (fun n ↦ mpushforward I I' f (V n)) (mpushforward I I' f V₀) :=
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  varifoldTendsto_pushforward (A := mfderiv I I' f) hf.continuous
    (fun x ↦ (hf x).continuousAt_inCoordinates_mfderiv) h hprop hV hV₀

/-! ### Weight -/

variable [MeasurableSpace M'] [BorelSpace M']

/-- **Mass formula**: `‖f_# V‖(s)` is the integral of `J_S f(x)` over the planes `(x, S)` at the
points `x` of `f⁻¹ s`. -/
theorem weight_mpushforward_apply {s : Set M'} (hs : MeasurableSet s) :
    weight (mpushforward I I' f V) s =
      ∫⁻ p in proj ⁻¹' (f ⁻¹' s), ENNReal.ofReal (jacobian f (mfderiv I I' f) p) ∂V :=
  weight_pushforward_apply (A := mfderiv I I' f) hf.continuous
    (fun x ↦ (hf x).continuousAt_inCoordinates_mfderiv) hs

/-- **Mass formula**: the weight of `f_# V` is the image under `f` of `J_S f(x) dV(x, S)`. -/
theorem weight_mpushforward :
    weight (mpushforward I I' f V) =
      (V.withDensity fun p ↦ ENNReal.ofReal (jacobian f (mfderiv I I' f) p)).map (f ∘ proj) :=
  weight_pushforward (A := mfderiv I I' f) hf.continuous
    fun x ↦ (hf x).continuousAt_inCoordinates_mfderiv

/-- **Restriction**: `(f_# V)⌞s = f_# (V⌞f⁻¹ s)`. -/
theorem mpushforward_restrict {s : Set M'} (hs : MeasurableSet s) :
    mpushforward I I' f (V.restrict (proj ⁻¹' (f ⁻¹' s))) =
      (mpushforward I I' f V).restrict (proj ⁻¹' s) :=
  pushforward_restrict (A := mfderiv I I' f) hf.continuous
    (fun x ↦ (hf x).continuousAt_inCoordinates_mfderiv) hs

variable [MeasurableSpace M] [BorelSpace M]

/-- **Mass bound**: if `‖df_x‖ ≤ C` at the points `x` of the support of `V` with `f x ∈ s`, then
`‖f_# V‖(s) ≤ Cᵏ ‖V‖(f⁻¹ s)`. -/
theorem weight_mpushforward_apply_le [HereditarilyLindelofSpace M] {s : Set M'}
    (hs : MeasurableSet s) {C : ℝ}
    (hC : ∀ x ∈ (weight V).support, f x ∈ s → ‖mfderiv I I' f x‖ ≤ C) :
    weight (mpushforward I I' f V) s ≤ ENNReal.ofReal (C ^ k) * weight V (f ⁻¹' s) :=
  weight_pushforward_apply_le (A := mfderiv I I' f) hf.continuous
    (fun x ↦ (hf x).continuousAt_inCoordinates_mfderiv) hs hC

/-- If `f` is proper on the support of `V`, the support of `f_# V` is contained in the image of the
support of `V`. -/
theorem support_weight_mpushforward_subset [HereditarilyLindelofSpace M] [T2Space M']
    (hprop : ∀ K : Set M', IsCompact K → IsCompact (f ⁻¹' K ∩ (weight V).support)) :
    (weight (mpushforward I I' f V)).support ⊆ f '' (weight V).support :=
  have := Manifold.locallyCompact_of_finiteDimensional (M := M') I'
  support_weight_pushforward_subset (A := mfderiv I I' f) hf.continuous
    (fun x ↦ (hf x).continuousAt_inCoordinates_mfderiv) hprop

/-- If `df_x` is injective on `S` for almost every plane `(x, S)`, as it is for an immersion, then
the image of the support of `V` lies in the support of `f_# V`. No properness is needed. -/
theorem image_support_subset_support_weight_mpushforward
    (hinj : ∀ᵐ p ∂V, InjOn (mfderiv I I' f p.val.proj)
      (p.val.snd.range : Set (TangentSpace I p.val.proj))) :
    f '' (weight V).support ⊆ (weight (mpushforward I I' f V)).support :=
  image_support_subset_support_weight_pushforward (A := mfderiv I I' f) hf.continuous
    (fun x ↦ (hf x).continuousAt_inCoordinates_mfderiv) hinj

/-- If `f` is proper on the support of `V` and `df_x` is injective on `S` for almost every plane
`(x, S)`, as it is for an immersion, then the support of `f_# V` is the image of the support of
`V`. -/
theorem support_weight_mpushforward_eq [HereditarilyLindelofSpace M] [T2Space M']
    (hprop : ∀ K : Set M', IsCompact K → IsCompact (f ⁻¹' K ∩ (weight V).support))
    (hinj : ∀ᵐ p ∂V, InjOn (mfderiv I I' f p.val.proj)
      (p.val.snd.range : Set (TangentSpace I p.val.proj))) :
    (weight (mpushforward I I' f V)).support = f '' (weight V).support :=
  have := Manifold.locallyCompact_of_finiteDimensional (M := M') I'
  support_weight_pushforward_eq (A := mfderiv I I' f) hf.continuous
    (fun x ↦ (hf x).continuousAt_inCoordinates_mfderiv) hprop hinj

omit [MeasurableSpace M'] [BorelSpace M'] in
/-- **The push-forward is a varifold**: if `f` is proper on the support of `V`, that is, the points
of the support that `f` sends into a compact set form a compact set, then `f_# V` is finite on
compact sets. -/
theorem isFiniteMeasureOnCompacts_mpushforward [HereditarilyLindelofSpace M] [T2Space M']
    [IsFiniteMeasureOnCompacts V]
    (hprop : ∀ K : Set M', IsCompact K → IsCompact (f ⁻¹' K ∩ (weight V).support)) :
    IsFiniteMeasureOnCompacts (mpushforward I I' f V) :=
  isFiniteMeasureOnCompacts_pushforward (A := mfderiv I I' f) hf.continuous
    (fun x ↦ (hf x).continuousAt_inCoordinates_mfderiv) hprop

end

/-! ### Riemannian isometries -/

/-- **Riemannian isometries**: for a smooth Riemannian isometry `Φ : M → M'`, the push-forward
`Φ_# V` is the image of `V` under the homeomorphism `(x, P) ↦ (Φ x, dΦ_x P dΦ_x⁻¹)` of Grassmann
bundles, without any density. -/
theorem _root_.TauCeti.RiemannianIsometry.mpushforward_eq_map (Φ : RiemannianIsometry I I' M M')
    (V : Measure (grassmannBundle E (TangentSpace I : M → Type _) k)) :
    mpushforward I I' Φ V = V.map (Φ.grassmannBundleHomeomorph k) := by
  have h := pushforward_linearIsometryEquiv (V := V) (f := Φ)
    (U := Φ.mfderivToLinearIsometryEquiv) Φ.contMDiff.continuous
    Φ.continuousAt_inCoordinates_mfderivToLinearIsometryEquiv
  simp only [RiemannianIsometry.coe_toContinuousLinearEquiv_mfderivToLinearIsometryEquiv] at h
  rw [mpushforward, h, RiemannianIsometry.coe_grassmannBundleHomeomorph]

end grassmannBundle

end TauCeti
