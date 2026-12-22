/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Manifold.Complex.FundamentalClass
public import TauCeti.Geometry.Manifold.SmoothSingular.FundamentalClass
public import TauCeti.Geometry.Symplectic.JHolomorphic.AreaWindow
public import TauCeti.Geometry.Symplectic.Manifold.CurvePairing
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.Morse.CWModel
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.SmoothSingular.DeRham.PrescribedPeriods
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence
import TauCeti.Geometry.Symplectic.Manifold.Flat
import TauCeti.Topology.VectorBundle.Hom
import TauCeti.Topology.VectorBundle.Riemannian.Comparison

/-!
# Comass bounds for the classes of closed pseudoholomorphic curves

Let `X` be a manifold with a smooth almost complex structure `J`, tamed by a closed two-form `σ`:
`σ(v, J v) > 0` for every nonzero tangent vector `v`. This file proves, for the actual closed
`J`-holomorphic curves of `X`, the two inequalities behind Gromov's finiteness of curve classes:
their integral homology classes have positive symplectic area, and when `X` is compact the period
of every closed two-form on them is bounded by a constant, independent of the curve, times that
area. So the curve classes of a compact `X` form a comass bounded set (`TauCeti.IsComassBounded`),
the input of the finiteness statements for the bounded-window compactness in Taubes's count of
pseudoholomorphic curves.

**The comparison constant.** For every two-form `θ` there is a constant `K ≥ 0` with

`|θ(v, J v)| ≤ K σ(v, J v)` for all tangent vectors `v` of `X`

(`TauCeti.SmoothTwoForm.Tames.exists_abs_eval₂_le_mul_eval₂`). Only taming is used. In an
auxiliary continuous Riemannian metric, `θ(·, J ·)` is bounded by `C |v|²`
(`IsCompact.exists_bound_of_continuousOn_bilinear_bundle`) and `σ(·, J ·)` is coercive,
`c |v|² ≤ σ(v, J v)` (`IsCompact.exists_pos_forall_mul_norm_sq_le_bundle`), uniformly over the
compact `X`, so `K = C / c` works. When `σ` is compatible with `J` and `X` carries the metric
`σ(·, J ·)`, any bound for the comass of `θ` is such a `K`. The same argument, run over `P × X`,
gives one constant for a family `p ↦ J p` of structures tamed by `σ` over a compact parameter
space `P`, as soon as the endomorphisms `J p x` vary continuously in `(p, x)`
(`TauCeti.SmoothTwoForm.exists_abs_eval₂_le_mul_eval₂_of_continuous`); a single `J` is the family
over a point.

**Curve classes.** A class `A ∈ H₂(X; ℤ)` is a *curve class* of `J`, for surfaces modelled on
`I'` (`TauCeti.SmoothAlmostComplexStructure.IsCurveClass`), if it is the image `u_* μ` of an
integral fundamental class `μ` of a closed connected surface `C` under a nonconstant smooth
`J`-holomorphic map `u : (C, j) → (X, J)`, where `μ` is the fundamental class matching the complex
orientation of `C` under integration: the period of every closed two-form `β` of `X` on `A` is the
integral `∫_C u^* β` over `C` oriented by the frames `(e, j e)`. This `μ` is minus the fundamental
class of the homological orientation of the complex orientation
(`TauCeti.closedFormHomologyPeriod_singularHomologyMap_intFundamentalClass_eq_neg_integralTopForm`).
Every nonconstant closed connected curve has such a class: for either fundamental class `μ` of `C`,
one of `u_* μ` and `-u_* μ` is a curve class
(`TauCeti.SmoothAlmostComplexStructure.isCurveClass_or_isCurveClass_neg`), because the periods on
`u_* μ` are `±` the integrals
(`TauCeti.exists_closedFormHomologyPeriod_singularHomologyMap_eq_mul_integralTopForm`). A closed
two-form `θ` taming `J` along `u` detects the sign: if `θ` has nonnegative period on `u_* μ`, then
every period on `u_* μ` is the integral over the complex-oriented surface
(`TauCeti.closedFormHomologyPeriod_singularHomologyMap_eq_integralTopForm`), and if `u` is not
constant, the period of `θ` on `u_* μ` is nonzero
(`TauCeti.closedFormHomologyPeriod_singularHomologyMap_ne_zero`). For the fundamental class of the
complex orientation of a compact connected Riemann surface the sign does not depend on the curve:
`-u_*[C]` is a curve class for every nonconstant `J`-holomorphic map `u` from such a surface
(`TauCeti.isCurveClass_neg_mapFundamentalClass`).

**Area and periods of curve classes.** The period of `σ` on a curve class `A`, its symplectic area,
is positive (`TauCeti.SmoothAlmostComplexStructure.IsCurveClass.closedFormHomologyPeriod_pos`).
If `X` is compact, the period of any closed two-form `θ` is bounded by a constant times the area,
`|⟨[θ], A⟩| ≤ K ⟨[σ], A⟩` with `K` independent of the curve
(`TauCeti.SmoothTwoForm.Tames.exists_abs_closedFormHomologyPeriod_le_mul`): indeed
`⟨[θ], A⟩ = ∫_C u^* θ`, which `TauCeti.abs_integralTopForm_mpullback_le` bounds by `K ∫_C u^* σ`.

For finitely many closed two-forms, the curve classes are therefore comass bounded in the sense of
`TauCeti.IsComassBounded`
(`TauCeti.SmoothTwoForm.Tames.exists_isComassBounded_setOf_isCurveClass`), with the symplectic
area as area. The finiteness consequences of `TauCeti.IsComassBounded` need two further inputs:
that `H₂(X; ℤ)` is finitely generated, and that the periods of these forms have injective real
extension. Both hold on a compact boundaryless `X`. The integral homology of a compact boundaryless
manifold is finitely generated (`TauCeti.addGroup_fg_singularHomology_of_isManifold`). By de Rham's
theorem on periods every homomorphism `H₂(X; ℤ) → ℝ` is the period map of a closed two-form
(`TauCeti.exists_closedFormHomologyPeriod_eq`), so finitely many closed two-forms have periods with
injective real extension (`TauCeti.exists_finset_liftBaseChange_pi_injective`).

**Gromov's finiteness.** Hence, on a compact boundaryless `X` with `σ` taming `J`:

* only finitely many curve classes have area at most `R`, torsion parts included
  (`TauCeti.SmoothTwoForm.Tames.finite_setOf_isCurveClass_closedFormHomologyPeriod_le`);
* the areas of the curve classes are bounded below by a positive constant
  (`TauCeti.SmoothTwoForm.Tames.exists_pos_forall_le_closedFormHomologyPeriod`);
* the total multiplicity of a positive cycle of curve classes in a class `A` is bounded in terms
  of `A` (`TauCeti.SmoothTwoForm.Tames.exists_forall_sum_le`), and only finitely many such cycles
  represent `A` (`TauCeti.SmoothTwoForm.Tames.finite_setOf_sum_smul_eq`).

These are the class-level finiteness statements of the bounded-window compactness of Taubes's
count of pseudoholomorphic curves, for the actual curves of a compact manifold.

**Compact families.** The comparison constant being uniform over a compact family `p ↦ J p` as
above, the statements hold for the curve classes of all the `J p` together, and for their finite
sums, the classes of configurations of several curves:

* finite sums of curve classes have nonnegative area
  (`TauCeti.closedFormHomologyPeriod_nonneg_of_mem_closure_isCurveClass`), and the periods of a
  closed two-form on them are bounded by one constant times the area
  (`TauCeti.exists_abs_closedFormHomologyPeriod_le_mul_of_mem_closure_isCurveClass`), so the curve
  classes of the family are comass bounded
  (`TauCeti.exists_isComassBounded_setOf_exists_isCurveClass`);
* only finitely many finite sums of curve classes of the family have area at most `R`
  (`TauCeti.finite_setOf_mem_closure_isCurveClass_closedFormHomologyPeriod_le`);
* the areas of the curve classes of the family are bounded below by one positive constant
  (`TauCeti.exists_pos_forall_le_closedFormHomologyPeriod_of_continuous`).

Families of tamed structures over compact parameter spaces are those at which sphere bubbles attach
in the compactness theorems of Floer theory. The statements for a single `J` are the case of the
family over a point.

## References

* M. Gromov, *Pseudo holomorphic curves in symplectic manifolds*, Invent. Math. 82 (1985),
  307–347, §1.
* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  44 (1996), 818–893, §2.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 2.2.
-/

public section

noncomputable section

open Bundle Set Module
open scoped Manifold ContDiff

namespace TauCeti

/-! ### The comparison constant -/

section Comparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- **The comparison constant of a compact family of tamed structures.** On a compact manifold, let
`p ↦ J p` be a family of smooth almost complex structures over a compact parameter space `P`,
whose endomorphisms `J p x` vary continuously in `(p, x)`, and let the two-form `σ` tame every
`J p`. For every two-form `θ` there is one constant `K ≥ 0` with `|θ(v, J p v)| ≤ K σ(v, J p v)`
for every parameter `p` and every tangent vector `v`. -/
theorem SmoothTwoForm.exists_abs_eval₂_le_mul_eval₂_of_continuous [FiniteDimensional ℝ E]
    [T2Space M] [CompactSpace M] {P : Type*} [TopologicalSpace P] [CompactSpace P]
    {J : P → SmoothAlmostComplexStructure I M}
    (hJ : Continuous fun q : P × M ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) q.2 ((J q.1).toEndomorphism q.2))
    {σ : SmoothTwoForm I M} (hσ : ∀ p, σ.Tames (J p)) (θ : SmoothTwoForm I M) :
    ∃ K, 0 ≤ K ∧ ∀ p x (v : TangentSpace I x),
      |θ.eval₂ x v (J p x v)| ≤ K * σ.eval₂ x v (J p x v) := by
  -- Measure tangent vectors in an auxiliary continuous Riemannian metric.
  obtain ⟨g⟩ := nonempty_contMDiffRiemannianMetric (IB := I) (n := ⊤) (F := E)
    (E := fun x : M ↦ TangentSpace I x)
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x) :=
    Bundle.instIsContMDiffRiemannianBundle g
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  -- The bilinear forms `-β(J p ·, ·)` vary continuously over `P × M` and are `β(·, J p ·)` on
  -- the diagonal.
  have hdiag (β : SmoothTwoForm I M) (q : P × M) (v : TangentSpace I q.2) :
      ((-β).flat q.2).comp ((J q.1).toEndomorphism q.2) v v = β.eval₂ q.2 v (J q.1 q.2 v) := by
    rw [ContinuousLinearMap.comp_apply, SmoothTwoForm.flat_apply, SmoothBundleForm.eval₂_neg,
      SmoothBundleForm.eval₂_swap, neg_neg]
  have hφ (β : SmoothTwoForm I M) : Continuous fun q : P × M ↦
      TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) q.2
        (((-β).flat q.2).comp ((J q.1).toEndomorphism q.2)) :=
    Continuous.clm_bundle_comp (F₃ := E →L[ℝ] ℝ) (E₃ := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ)
      (ψ := fun q : P × M ↦ (-β).flat q.2) ((-β).contMDiff_flat.continuous.comp continuous_snd) hJ
  obtain ⟨c, hc, hcσ⟩ := isCompact_univ.exists_pos_forall_mul_norm_sq_le_bundle (b := Prod.snd)
    (φ := fun q ↦ ((-σ).flat q.2).comp ((J q.1).toEndomorphism q.2)) (hφ σ).continuousOn
    fun q _ v hv ↦ by
      rw [hdiag]
      exact SmoothTwoForm.tames_iff.1 (hσ q.1) q.2 v hv
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn_bilinear_bundle (b := Prod.snd)
    (φ := fun q ↦ ((-θ).flat q.2).comp ((J q.1).toEndomorphism q.2)) (hφ θ).continuousOn
  refine ⟨max C 0 / c, by positivity, fun p x v ↦ ?_⟩
  have hθ : |θ.eval₂ x v (J p x v)| ≤ max C 0 * ‖v‖ * ‖v‖ := by
    rw [← hdiag θ (p, x), ← Real.norm_eq_abs]
    refine (ContinuousLinearMap.le_opNorm₂ _ _ _).trans ?_
    gcongr
    exact (hC (p, x) (mem_univ _)).trans (le_max_left C 0)
  calc |θ.eval₂ x v (J p x v)| ≤ max C 0 / c * (c * ‖v‖ ^ 2) := by
        rw [← mul_assoc, div_mul_cancel₀ _ hc.ne', sq, ← mul_assoc]
        exact hθ
    _ ≤ max C 0 / c * σ.eval₂ x v (J p x v) := by
        gcongr
        rw [← hdiag σ (p, x)]
        exact hcσ (p, x) (mem_univ _) v

/-- **The comparison constant of a taming form.** On a compact manifold, let the two-form `σ` tame
the smooth almost complex structure `J`. For every two-form `θ` there is a constant `K ≥ 0` with
`|θ(v, J v)| ≤ K σ(v, J v)` for every tangent vector `v`. When `σ` is compatible with `J`, `K` can
be any bound for the comass of `θ` in the metric `σ(·, J ·)`. -/
theorem SmoothTwoForm.Tames.exists_abs_eval₂_le_mul_eval₂ [FiniteDimensional ℝ E] [T2Space M]
    [CompactSpace M] {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
    (hσ : σ.Tames J) (θ : SmoothTwoForm I M) :
    ∃ K, 0 ≤ K ∧ ∀ x (v : TangentSpace I x),
      |θ.eval₂ x v (J x v)| ≤ K * σ.eval₂ x v (J x v) := by
  obtain ⟨K, hK, h⟩ := SmoothTwoForm.exists_abs_eval₂_le_mul_eval₂_of_continuous (P := Unit)
    (J := fun _ ↦ J) (J.toEndomorphism.contMDiff.continuous.comp continuous_snd) (fun _ ↦ hσ) θ
  exact ⟨K, hK, h ()⟩

end Comparison

/-! ### Curve classes -/

variable {E H X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X] [T2Space X] [SigmaCompactSpace X]
  {W H' : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ W H'}

section Orientation

variable [I'.Boundaryless] {C : Type} [TopologicalSpace C] [ChartedSpace H' C]
  [IsManifold I' ∞ C] [T2Space C] [CompactSpace C] [ConnectedSpace C]
  {J : SmoothAlmostComplexStructure I X} {j : SmoothAlmostComplexStructure I' C}
  {o : Manifold.Orientation I' C (Fin 2)} {u : C → X}
  {μ : ((singularChains ℤ).obj (TopCat.of C)).homology 2} {θ : closedForms I X 2}

/-- **A taming form fixes the orientation of a closed curve.** Let `u : (C, j) → (X, J)` be a
smooth `J`-holomorphic map from a closed connected surface, oriented so that the frames `(e, j e)`
are positive, and let the closed two-form `θ` tame `J` along `u`: `θ(v, J v) > 0` for every nonzero
tangent vector `v` at a point of the image. If `μ` is an integral fundamental class of `C` on whose
image `u_* μ` the form `θ` has nonnegative period, then the period of every closed two-form `β` on
`u_* μ` is `∫_C u^* β`.

Of the two fundamental classes `±μ` of `C`, one has this property, and for nonconstant `u` exactly
one (`TauCeti.closedFormHomologyPeriod_singularHomologyMap_ne_zero`). -/
theorem closedFormHomologyPeriod_singularHomologyMap_eq_integralTopForm
    (hμ : IsFundamentalClass (M := C) (N := ModuleCat.of ℤ ℤ) μ) (hu : ContMDiff I' I ∞ u)
    (ho : ∀ c (b : Basis (Fin 2) ℝ (TangentSpace I' c)), b 1 = j c (b 0) →
      b.orientation = o.orientationAt c)
    (hhol : ∀ c, IsPseudoholomorphicAt j J u c)
    (hθ : ∀ c (v : TangentSpace I (u c)), v ≠ 0 →
      0 < SmoothBundleForm.eval₂ θ.val (u c) v (J (u c) v))
    (hpos : 0 ≤ closedFormHomologyPeriod θ
      (ContinuousMap.singularHomologyMap ℤ 2 ⟨u, hu.continuous⟩ μ))
    (β : closedForms I X 2) :
    closedFormHomologyPeriod β (ContinuousMap.singularHomologyMap ℤ 2 ⟨u, hu.continuous⟩ μ) =
      integralTopForm o (SmoothForm.mpullback u hu β.val).val := by
  obtain ⟨s, hs, hper⟩ := exists_closedFormHomologyPeriod_singularHomologyMap_eq_mul_integralTopForm
    (by rw [← o.card_eq, Fintype.card_fin]) o hμ hu
  rw [hper, SmoothForm.coe_mpullback]
  rcases hs with rfl | rfl
  · rw [Int.cast_one, one_mul]
  -- With the sign `-1`, the nonnegative `θ`-area vanishes, so `u` has zero differential.
  rw [hper, ← SmoothForm.coe_mpullback u hu, Int.cast_neg, Int.cast_one, neg_one_mul,
    neg_nonneg] at hpos
  have hnn := integralTopForm_mpullback_nonneg hu ho hhol fun c v ↦ by
    rcases eq_or_ne v 0 with rfl | hv
    · rw [SmoothBundleForm.eval₂_zero_left]
    · exact (hθ c v hv).le
  have hzero := mfderiv_eq_zero_of_integralTopForm_mpullback_eq_zero hu ho hhol hθ
    (hpos.antisymm hnn)
  -- A map with vanishing differential pulls every form back to zero.
  have h0 : SmoothForm.mpullback u hu β.val = 0 := SmoothBundleForm.ext_eval₂ fun c e e' ↦ by
    rw [SmoothForm.eval₂_mpullback, hzero c]
    simp
  rw [← SmoothForm.coe_mpullback u hu β.val, h0, ZeroMemClass.coe_zero, integralTopForm_zero,
    mul_zero]

/-- **A taming form has nonzero period on a nonconstant closed curve.** Let `u : (C, j) → (X, J)`
be a smooth `J`-holomorphic map from a closed connected surface, oriented so that the frames
`(e, j e)` are positive, and let the closed two-form `θ` tame `J` along `u`. If the differential
of `u` does not vanish identically, then `θ` has nonzero period on the image `u_* μ` of an
integral fundamental class `μ` of `C`. So exactly one of the two fundamental classes `±μ` of `C`
has image on which `θ` has positive period. -/
theorem closedFormHomologyPeriod_singularHomologyMap_ne_zero
    (hμ : IsFundamentalClass (M := C) (N := ModuleCat.of ℤ ℤ) μ) (hu : ContMDiff I' I ∞ u)
    (ho : ∀ c (b : Basis (Fin 2) ℝ (TangentSpace I' c)), b 1 = j c (b 0) →
      b.orientation = o.orientationAt c)
    (hhol : ∀ c, IsPseudoholomorphicAt j J u c)
    (hθ : ∀ c (v : TangentSpace I (u c)), v ≠ 0 →
      0 < SmoothBundleForm.eval₂ θ.val (u c) v (J (u c) v))
    {c₀ : C} (hne : mfderiv I' I u c₀ ≠ 0) :
    closedFormHomologyPeriod θ
      (ContinuousMap.singularHomologyMap ℤ 2 ⟨u, hu.continuous⟩ μ) ≠ 0 := by
  rw [Ne, closedFormHomologyPeriod_singularHomologyMap_eq_zero_iff
    (by rw [← o.card_eq, Fintype.card_fin]) o hμ hu, ← SmoothForm.coe_mpullback u hu]
  -- A curve of zero `θ`-area has vanishing differential, since `θ` tames `J` along it.
  exact fun h ↦ hne (mfderiv_eq_zero_of_integralTopForm_mpullback_eq_zero hu ho hhol hθ h c₀)

end Orientation

namespace SmoothAlmostComplexStructure

/-- A class `A ∈ H₂(X; ℤ)` is a **curve class** of the smooth almost complex structure `J`, for
surfaces modelled on `I'`, if it is the image `u_* μ` of an integral fundamental class `μ` of a
closed connected surface `C` under a nonconstant smooth `J`-holomorphic map `u : (C, j) → (X, J)`,
with `μ` the fundamental class matching the complex orientation `o` of `C`, the orientation of the
frames `(e, j e)`, under integration: the period of every closed two-form `β` of `X` on `A` is
`∫_C u^* β` for `o`. -/
def IsCurveClass (J : SmoothAlmostComplexStructure I X) (I' : ModelWithCorners ℝ W H')
    (A : ((singularChains ℤ).obj (TopCat.of X)).homology 2) : Prop :=
  ∃ (C : Type) (_ : TopologicalSpace C) (_ : ChartedSpace H' C) (_ : IsManifold I' ∞ C)
    (_ : BoundarylessManifold I' C) (_ : T2Space C) (_ : CompactSpace C) (_ : ConnectedSpace C)
    (j : SmoothAlmostComplexStructure I' C) (o : Manifold.Orientation I' C (Fin 2)) (u : C → X)
    (hu : ContMDiff I' I ∞ u) (μ : ((singularChains ℤ).obj (TopCat.of C)).homology 2),
    (∀ c (b : Basis (Fin 2) ℝ (TangentSpace I' c)), b 1 = j c (b 0) →
      b.orientation = o.orientationAt c) ∧
    (∀ c, IsPseudoholomorphicAt j J u c) ∧ (∃ c c', u c ≠ u c') ∧
    IsFundamentalClass (M := C) (N := ModuleCat.of ℤ ℤ) μ ∧
    A = ContinuousMap.singularHomologyMap ℤ 2 ⟨u, hu.continuous⟩ μ ∧
    ∀ β : closedForms I X 2,
      closedFormHomologyPeriod β A = integralTopForm o (SmoothForm.mpullback u hu β.val).val

variable {J : SmoothAlmostComplexStructure I X}

/-- The defining property of a curve class: the image `u_* μ` of a fundamental class of a closed
connected surface under a nonconstant `J`-holomorphic map, whose periods are the integrals over
the complex-oriented surface. -/
theorem isCurveClass_iff {A : ((singularChains ℤ).obj (TopCat.of X)).homology 2} :
    J.IsCurveClass I' A ↔
      ∃ (C : Type) (_ : TopologicalSpace C) (_ : ChartedSpace H' C) (_ : IsManifold I' ∞ C)
        (_ : BoundarylessManifold I' C) (_ : T2Space C) (_ : CompactSpace C)
        (_ : ConnectedSpace C) (j : SmoothAlmostComplexStructure I' C)
        (o : Manifold.Orientation I' C (Fin 2)) (u : C → X) (hu : ContMDiff I' I ∞ u)
        (μ : ((singularChains ℤ).obj (TopCat.of C)).homology 2),
        (∀ c (b : Basis (Fin 2) ℝ (TangentSpace I' c)), b 1 = j c (b 0) →
          b.orientation = o.orientationAt c) ∧
        (∀ c, IsPseudoholomorphicAt j J u c) ∧ (∃ c c', u c ≠ u c') ∧
        IsFundamentalClass (M := C) (N := ModuleCat.of ℤ ℤ) μ ∧
        A = ContinuousMap.singularHomologyMap ℤ 2 ⟨u, hu.continuous⟩ μ ∧
        ∀ β : closedForms I X 2,
          closedFormHomologyPeriod β A = integralTopForm o (SmoothForm.mpullback u hu β.val).val :=
  Iff.rfl

/-- **A signed image of a fundamental class is a curve class.** Let `u : (C, j) → (X, J)` be a
nonconstant smooth `J`-holomorphic map from a closed connected surface, oriented by the frames
`(e, j e)`, and let `μ` be an integral fundamental class of `C`. If, for a sign `ε = ±1`, the
period of every closed two-form `β` on `u_* μ` is `ε ∫_C u^* β`, then `ε • u_* μ` is a curve class
of `J`. -/
theorem isCurveClass_zsmul_singularHomologyMap [I'.Boundaryless] {C : Type}
    [TopologicalSpace C] [ChartedSpace H' C] [IsManifold I' ∞ C] [T2Space C] [CompactSpace C]
    [ConnectedSpace C] {j : SmoothAlmostComplexStructure I' C}
    {o : Manifold.Orientation I' C (Fin 2)} {u : C → X} (hu : ContMDiff I' I ∞ u)
    (ho : ∀ c (b : Basis (Fin 2) ℝ (TangentSpace I' c)), b 1 = j c (b 0) →
      b.orientation = o.orientationAt c)
    (hhol : ∀ c, IsPseudoholomorphicAt j J u c) (hnc : ∃ c c', u c ≠ u c')
    {μ : ((singularChains ℤ).obj (TopCat.of C)).homology 2}
    (hμ : IsFundamentalClass (M := C) (N := ModuleCat.of ℤ ℤ) μ) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hper : ∀ β : closedForms I X 2,
      closedFormHomologyPeriod β (ContinuousMap.singularHomologyMap ℤ 2 ⟨u, hu.continuous⟩ μ) =
        ε * integralTopForm o (mpullback I' I u β.val.val)) :
    J.IsCurveClass I' (ε • ContinuousMap.singularHomologyMap ℤ 2 ⟨u, hu.continuous⟩ μ) := by
  rcases hε with rfl | rfl
  · refine ⟨C, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, j, o, u, hu, μ, ho, hhol, hnc, hμ, one_smul ℤ _, fun β ↦ ?_⟩
    simpa using hper β
  · refine ⟨C, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, j, o, u, hu, -μ, ho, hhol, hnc,
      isFundamentalClass_neg_iff.2 hμ, by rw [neg_one_zsmul, map_neg], fun β ↦ ?_⟩
    rw [neg_one_zsmul, map_neg, hper β, SmoothForm.coe_mpullback]
    push_cast
    ring

/-- **Every closed curve has a curve class.** Let `u : (C, j) → (X, J)` be a nonconstant smooth
`J`-holomorphic map from a closed connected surface, oriented by the frames `(e, j e)`. For either
integral fundamental class `μ` of `C`, one of `u_* μ` and `-u_* μ` is a curve class of `J`. -/
theorem isCurveClass_or_isCurveClass_neg [I'.Boundaryless] (hW : finrank ℝ W = 2) {C : Type}
    [TopologicalSpace C] [ChartedSpace H' C] [IsManifold I' ∞ C] [T2Space C] [CompactSpace C]
    [ConnectedSpace C] {j : SmoothAlmostComplexStructure I' C}
    {o : Manifold.Orientation I' C (Fin 2)} {u : C → X} (hu : ContMDiff I' I ∞ u)
    (ho : ∀ c (b : Basis (Fin 2) ℝ (TangentSpace I' c)), b 1 = j c (b 0) →
      b.orientation = o.orientationAt c)
    (hhol : ∀ c, IsPseudoholomorphicAt j J u c) (hnc : ∃ c c', u c ≠ u c')
    {μ : ((singularChains ℤ).obj (TopCat.of C)).homology 2}
    (hμ : IsFundamentalClass (M := C) (N := ModuleCat.of ℤ ℤ) μ) :
    J.IsCurveClass I' (ContinuousMap.singularHomologyMap ℤ 2 ⟨u, hu.continuous⟩ μ) ∨
      J.IsCurveClass I' (-ContinuousMap.singularHomologyMap ℤ 2 ⟨u, hu.continuous⟩ μ) := by
  obtain ⟨s, hs, hper⟩ :=
    exists_closedFormHomologyPeriod_singularHomologyMap_eq_mul_integralTopForm hW o hμ hu
  have h := isCurveClass_zsmul_singularHomologyMap hu ho hhol hnc hμ hs hper
  rcases hs with rfl | rfl
  · exact .inl (by rwa [one_smul] at h)
  · exact .inr (by rwa [neg_one_zsmul] at h)

/-- **Curve classes have positive area.** If the closed two-form `σ` tames `J`, its period on
every curve class, the symplectic area of the curve, is positive. -/
theorem IsCurveClass.closedFormHomologyPeriod_pos {σ : closedForms I X 2}
    (hσ : SmoothTwoForm.Tames σ.val J) {A : ((singularChains ℤ).obj (TopCat.of X)).homology 2}
    (hA : J.IsCurveClass I' A) : 0 < closedFormHomologyPeriod σ A := by
  obtain ⟨C, _, _, _, _, _, _, _, j, o, u, hu, μ, ho, hhol, ⟨c₀, c₁, hne⟩, -, -, hper⟩ := hA
  rw [hper σ]
  have hσu (c : C) (v : TangentSpace I (u c)) (hv : v ≠ 0) :
      0 < SmoothBundleForm.eval₂ σ.val (u c) v (J (u c) v) :=
    SmoothTwoForm.tames_iff.1 hσ (u c) v hv
  refine (integralTopForm_mpullback_nonneg hu ho hhol fun c v ↦ ?_).lt_of_ne fun h ↦ hne ?_
  · rcases eq_or_ne v 0 with rfl | hv
    · simp
    · exact (hσu c v hv).le
  · exact (hu.mdifferentiable (by simp)).apply_eq_of_mfderiv_eq_zero
      (mfderiv_eq_zero_of_integralTopForm_mpullback_eq_zero hu ho hhol hσu h.symm) c₀ c₁

end SmoothAlmostComplexStructure

omit [T2Space X] [SigmaCompactSpace X] in
/-- **Curve classes with integer coefficients.** For a continuous map `u` from a compact Riemann
surface `C`, the class `u_*[C]` of the complex orientation, carried to chain coefficients `ℤ` by
`TauCeti.uliftIntHomologyIso`, is the image of the integral fundamental class of `C` under `u`. -/
theorem uliftIntHomologyIso_hom_mapFundamentalClass_eq_singularHomologyMap {C : Type}
    [TopologicalSpace C] [T2Space C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ) ∞ C] [CompactSpace C]
    (u : C(C, X)) :
    (uliftIntHomologyIso (TopCat.of X) 2).hom.hom
        ((complexHomologicalOrientation C).mapFundamentalClass Complex.finrank_real_complex u) =
      ContinuousMap.singularHomologyMap ℤ 2 u
        ((complexHomologicalOrientation C).intFundamentalClass Complex.finrank_real_complex) := by
  rw [uliftIntHomologyIso_hom]
  -- The map of the singular homology functor on `TopCat.ofHom u` is
  -- `ContinuousMap.singularHomologyMap` by definition.
  exact (complexHomologicalOrientation C).map_uliftIntIso_mapFundamentalClass _ _

open SmoothAlmostComplexStructure in
open scoped ComplexManifold in
/-- **Classes of closed curves are curve classes, after one sign.** For every nonconstant smooth
`J`-holomorphic map `u : C → X` from a compact connected Riemann surface, minus the image `u_*[C]`
of the fundamental class of the complex orientation of `C`, read with integer coefficients, is a
curve class of `J`. The sign does not depend on the curve: periods of closed two-forms on `u_*[C]`
are minus the integrals over the complex-oriented surface
(`TauCeti.closedFormHomologyPeriod_singularHomologyMap_intFundamentalClass_eq_neg_integralTopForm`).
-/
theorem isCurveClass_neg_mapFundamentalClass {C : Type} [TopologicalSpace C] [T2Space C]
    [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ) ∞ C] [CompactSpace C] [ConnectedSpace C]
    {J : SmoothAlmostComplexStructure I X} {u : C → X} (hu : ContMDiff 𝓘(ℝ, ℂ) I ∞ u)
    (hhol : IsPseudoholomorphic (ofComplexManifold ℂ C) J u) (hnc : ∃ c c', u c ≠ u c') :
    J.IsCurveClass 𝓘(ℝ, ℂ) (-(uliftIntHomologyIso (TopCat.of X) 2).hom.hom
      ((complexHomologicalOrientation C).mapFundamentalClass Complex.finrank_real_complex
        ⟨u, hu.continuous⟩)) := by
  have h : 2 * finrank ℂ ℂ = 2 := by simp
  rw [uliftIntHomologyIso_hom_mapFundamentalClass_eq_singularHomologyMap]
  -- The frames `(e, i e)` are positive for the complex orientation of `C`.
  have hc := isCurveClass_zsmul_singularHomologyMap hu
    (orientation_eq_orientationAt_of_apply_one_eq_ofComplexManifold h)
    (fun c ↦ isPseudoholomorphic_iff.1 hhol c) hnc
    ((complexHomologicalOrientation C).isFundamentalClass_intFundamentalClass
      Complex.finrank_real_complex)
    (Or.inr rfl : (-1 : ℤ) = 1 ∨ (-1 : ℤ) = -1) fun β ↦ by
      rw [complexHomologicalOrientation_def,
        closedFormHomologyPeriod_singularHomologyMap_intFundamentalClass_eq_neg_integralTopForm
          Complex.finrank_real_complex _ hu]
      push_cast
      ring
  rwa [neg_one_zsmul] at hc

variable (I') in
/-- **Sums of curve classes have nonnegative area.** If the closed two-form `σ` tames every
member `J p` of a family of smooth almost complex structures, its period is nonnegative on every
finite sum of curve classes of members of the family. -/
theorem closedFormHomologyPeriod_nonneg_of_mem_closure_isCurveClass {P : Type*}
    {J : P → SmoothAlmostComplexStructure I X} {σ : closedForms I X 2}
    (hσ : ∀ p, SmoothTwoForm.Tames σ.val (J p))
    {B : ((singularChains ℤ).obj (TopCat.of X)).homology 2}
    (hB : B ∈ AddSubmonoid.closure {A | ∃ p, (J p).IsCurveClass I' A}) :
    0 ≤ closedFormHomologyPeriod σ B := by
  induction hB using AddSubmonoid.closure_induction with
  | mem A hA =>
    obtain ⟨p, hA⟩ := hA
    exact (hA.closedFormHomologyPeriod_pos (hσ p)).le
  | zero => rw [map_zero]
  | add A B _ _ hA hB => rw [map_add]; exact add_nonneg hA hB

/-! ### Compact families of tamed structures -/

section Family

variable [CompactSpace X] {P : Type*} [TopologicalSpace P] [CompactSpace P]
  {J : P → SmoothAlmostComplexStructure I X} {σ : closedForms I X 2}

variable (I') in
/-- **Periods of sums of curve classes are bounded by their area, uniformly over a compact
family.** On a compact manifold, let `p ↦ J p` be a family of smooth almost complex structures over
a compact parameter space whose endomorphisms vary continuously, and let the closed two-form `σ`
tame every `J p`. For every closed two-form `θ` there is one constant `K ≥ 0` such that
`|⟨[θ], B⟩| ≤ K ⟨[σ], B⟩` for every finite sum `B` of curve classes of members of the family. -/
theorem exists_abs_closedFormHomologyPeriod_le_mul_of_mem_closure_isCurveClass
    (hJ : Continuous fun q : P × X ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : X ↦ TangentSpace I x →L[ℝ] TangentSpace I x) q.2 ((J q.1).toEndomorphism q.2))
    (hσ : ∀ p, SmoothTwoForm.Tames σ.val (J p)) (θ : closedForms I X 2) :
    ∃ K, 0 ≤ K ∧ ∀ B ∈ AddSubmonoid.closure {A | ∃ p, (J p).IsCurveClass I' A},
      |closedFormHomologyPeriod θ B| ≤ K * closedFormHomologyPeriod σ B := by
  obtain ⟨K, hK, hθ⟩ := SmoothTwoForm.exists_abs_eval₂_le_mul_eval₂_of_continuous hJ hσ θ.val
  refine ⟨K, hK, fun B hB ↦ ?_⟩
  induction hB using AddSubmonoid.closure_induction with
  | mem A hA =>
    obtain ⟨p, C, _, _, _, _, _, _, _, j, o, u, hu, μ, ho, hhol, -, -, -, hper⟩ := hA
    rw [hper θ, hper σ]
    exact abs_integralTopForm_mpullback_le hu ho hhol fun c v ↦ hθ p (u c) v
  | zero => simp
  | add A B _ _ hA hB =>
    rw [map_add, map_add, mul_add]
    exact (abs_add_le _ _).trans (add_le_add hA hB)

variable (I') in
/-- **Curve classes of a compact family are comass bounded.** On a compact manifold, let
`p ↦ J p` be a family of smooth almost complex structures over a compact parameter space whose
endomorphisms vary continuously, and let the closed two-form `σ` tame every `J p`. For finitely
many closed two-forms `ζ i`, the curve classes of all the `J p` together form a comass bounded set
for the period map `A ↦ (⟨[ζ i], A⟩)ᵢ` and the area `A ↦ ⟨[σ], A⟩`. -/
theorem exists_isComassBounded_setOf_exists_isCurveClass {ι : Type*} [Fintype ι]
    (hJ : Continuous fun q : P × X ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : X ↦ TangentSpace I x →L[ℝ] TangentSpace I x) q.2 ((J q.1).toEndomorphism q.2))
    (hσ : ∀ p, SmoothTwoForm.Tames σ.val (J p)) (ζ : ι → closedForms I X 2) :
    ∃ K, IsComassBounded (AddMonoidHom.pi fun i ↦ closedFormHomologyPeriod (ζ i)).toIntLinearMap
      (closedFormHomologyPeriod σ) K {A | ∃ p, (J p).IsCurveClass I' A} := by
  choose K hK hζ using fun i ↦
    exists_abs_closedFormHomologyPeriod_le_mul_of_mem_closure_isCurveClass I' hJ hσ (ζ i)
  exact ⟨∑ i, K i, IsComassBounded.pi_of_abs_le_mul
    (fun A ⟨p, hA⟩ ↦ hA.closedFormHomologyPeriod_pos (hσ p)) hK
    fun i A hA ↦ hζ i A (AddSubmonoid.subset_closure hA)⟩

variable [I.Boundaryless]

variable (I') in
/-- **Gromov's finiteness of classes over a compact family.** On a compact boundaryless manifold,
let `p ↦ J p` be a family of smooth almost complex structures over a compact parameter space whose
endomorphisms vary continuously, and let the closed two-form `σ` tame every `J p`. Only finitely
many finite sums `B` of curve classes of members of the family have symplectic area
`⟨[σ], B⟩ ≤ R`, torsion classes included. -/
theorem finite_setOf_mem_closure_isCurveClass_closedFormHomologyPeriod_le
    (hJ : Continuous fun q : P × X ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : X ↦ TangentSpace I x →L[ℝ] TangentSpace I x) q.2 ((J q.1).toEndomorphism q.2))
    (hσ : ∀ p, SmoothTwoForm.Tames σ.val (J p)) (R : ℝ) :
    {B | B ∈ AddSubmonoid.closure {A | ∃ p, (J p).IsCurveClass I' A} ∧
      closedFormHomologyPeriod σ B ≤ R}.Finite := by
  have : AddGroup.FG (((singularChains ℤ).obj (TopCat.of X)).homology 2) :=
    addGroup_fg_singularHomology_of_isManifold I 2
  -- The periods of the closed forms span, and each is bounded on such classes.
  choose K hK hθ using fun θ ↦
    exists_abs_closedFormHomologyPeriod_le_mul_of_mem_closure_isCurveClass I' hJ hσ θ
  refine (finite_setOf_forall_abs_apply_le (fun θ : closedForms I X 2 ↦ closedFormHomologyPeriod θ)
    span_range_closedFormHomologyPeriod fun θ ↦ K θ * R).subset fun B ⟨hB, hBR⟩ θ ↦ ?_
  exact (hθ θ B hB).trans (mul_le_mul_of_nonneg_left hBR (hK θ))

variable (I') in
/-- The consequences of comass boundedness for the curve classes of a compact family, for finitely
many closed two-forms whose periods have injective real extension: positive areas bounded below,
bounded component counts and finitely many cycles in each class. -/
private theorem isComassBounded_consequences
    (hJ : Continuous fun q : P × X ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : X ↦ TangentSpace I x →L[ℝ] TangentSpace I x) q.2 ((J q.1).toEndomorphism q.2))
    (hσ : ∀ p, SmoothTwoForm.Tames σ.val (J p)) :
    (∃ ε > 0, ∀ A, (∃ p, (J p).IsCurveClass I' A) → ε ≤ closedFormHomologyPeriod σ A) ∧
    (∀ A : ((singularChains ℤ).obj (TopCat.of X)).homology 2,
      ∃ N : ℕ, ∀ m : ((singularChains ℤ).obj (TopCat.of X)).homology 2 →₀ ℕ,
        ↑m.support ⊆ {A | ∃ p, (J p).IsCurveClass I' A} → (m.sum fun C k ↦ k • C) = A →
          (m.sum fun _ k ↦ k) ≤ N) ∧
    (∀ A : ((singularChains ℤ).obj (TopCat.of X)).homology 2,
      {m : ((singularChains ℤ).obj (TopCat.of X)).homology 2 →₀ ℕ |
        ↑m.support ⊆ {A | ∃ p, (J p).IsCurveClass I' A} ∧ (m.sum fun C k ↦ k • C) = A}.Finite) := by
  have : AddGroup.FG (((singularChains ℤ).obj (TopCat.of X)).homology 2) :=
    addGroup_fg_singularHomology_of_isManifold I 2
  obtain ⟨s, hs⟩ := exists_finset_liftBaseChange_pi_injective
    (fun θ : closedForms I X 2 ↦ closedFormHomologyPeriod θ) span_range_closedFormHomologyPeriod
  obtain ⟨K, hK⟩ := exists_isComassBounded_setOf_exists_isCurveClass I' hJ hσ
    fun θ : s ↦ (θ : closedForms I X 2)
  exact ⟨hK.exists_pos_forall_le_area hs, hK.exists_forall_sum_le hs,
    hK.finite_setOf_sum_smul_eq hs⟩

variable (I') in
/-- **Uniform positive area of curves over a compact family.** On a compact boundaryless manifold,
let `p ↦ J p` be a family of smooth almost complex structures over a compact parameter space whose
endomorphisms vary continuously, and let the closed two-form `σ` tame every `J p`. The symplectic
areas of the curve classes of all the `J p` are bounded below by one positive constant. -/
theorem exists_pos_forall_le_closedFormHomologyPeriod_of_continuous
    (hJ : Continuous fun q : P × X ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : X ↦ TangentSpace I x →L[ℝ] TangentSpace I x) q.2 ((J q.1).toEndomorphism q.2))
    (hσ : ∀ p, SmoothTwoForm.Tames σ.val (J p)) :
    ∃ ε > 0, ∀ p A, (J p).IsCurveClass I' A → ε ≤ closedFormHomologyPeriod σ A := by
  obtain ⟨ε, hε, hle⟩ := (isComassBounded_consequences I' hJ hσ).1
  exact ⟨ε, hε, fun p A hA ↦ hle A ⟨p, hA⟩⟩

end Family

section Single

variable {J : SmoothAlmostComplexStructure I X}

omit [FiniteDimensional ℝ E] [T2Space X] [SigmaCompactSpace X] in
/-- A single smooth almost complex structure is a continuous family over a point. -/
private theorem continuous_totalSpace_toEndomorphism_unit :
    Continuous fun q : Unit × X ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : X ↦ TangentSpace I x →L[ℝ] TangentSpace I x) q.2 (J.toEndomorphism q.2) :=
  J.toEndomorphism.contMDiff.continuous.comp continuous_snd

/-- The curve classes of the constant family over a point are those of its member. -/
private theorem setOf_exists_unit_isCurveClass :
    {A | ∃ _ : Unit, J.IsCurveClass I' A} = {A | J.IsCurveClass I' A} :=
  Set.ext fun _ ↦ ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨(), h⟩⟩

variable [CompactSpace X]

namespace SmoothTwoForm.Tames

variable (I')

/-- **Periods of curve classes are bounded by their area.** On a compact manifold, let the closed
two-form `σ` tame `J`. For every closed two-form `θ` there is a constant `K ≥ 0`, independent of
the curve, such that `|⟨[θ], A⟩| ≤ K ⟨[σ], A⟩` for every curve class `A` of `J`. -/
theorem exists_abs_closedFormHomologyPeriod_le_mul {σ : closedForms I X 2}
    (hσ : SmoothTwoForm.Tames σ.val J) (θ : closedForms I X 2) :
    ∃ K, 0 ≤ K ∧ ∀ A, J.IsCurveClass I' A →
      |closedFormHomologyPeriod θ A| ≤ K * closedFormHomologyPeriod σ A := by
  obtain ⟨K, hK, h⟩ := exists_abs_closedFormHomologyPeriod_le_mul_of_mem_closure_isCurveClass I'
    (J := fun _ : Unit ↦ J) continuous_totalSpace_toEndomorphism_unit (fun _ ↦ hσ) θ
  exact ⟨K, hK, fun A hA ↦ h A (AddSubmonoid.subset_closure ⟨(), hA⟩)⟩

/-- **Curve classes are comass bounded.** On a compact manifold, let the closed two-form `σ` tame
`J`. For finitely many closed two-forms `ζ i`, the curve classes of `J` form a comass bounded set
for the period map `A ↦ (⟨[ζ i], A⟩)ᵢ` and the area `A ↦ ⟨[σ], A⟩`. -/
theorem exists_isComassBounded_setOf_isCurveClass {ι : Type*} [Fintype ι] {σ : closedForms I X 2}
    (hσ : SmoothTwoForm.Tames σ.val J) (ζ : ι → closedForms I X 2) :
    ∃ K, IsComassBounded (AddMonoidHom.pi fun i ↦ closedFormHomologyPeriod (ζ i)).toIntLinearMap
      (closedFormHomologyPeriod σ) K {A | J.IsCurveClass I' A} := by
  rw [← setOf_exists_unit_isCurveClass]
  exact exists_isComassBounded_setOf_exists_isCurveClass I' (J := fun _ : Unit ↦ J)
    continuous_totalSpace_toEndomorphism_unit (fun _ ↦ hσ) ζ

/-! ### Finitely many curve classes below an area bound -/

variable [I.Boundaryless] {σ : closedForms I X 2}

/-- **Gromov's finiteness of curve classes.** On a compact boundaryless manifold, let the closed
two-form `σ` tame `J`. Only finitely many curve classes `A` of `J` have symplectic area
`⟨[σ], A⟩ ≤ R`, torsion classes included. -/
theorem finite_setOf_isCurveClass_closedFormHomologyPeriod_le (hσ : SmoothTwoForm.Tames σ.val J)
    (R : ℝ) : {A | J.IsCurveClass I' A ∧ closedFormHomologyPeriod σ A ≤ R}.Finite :=
  (finite_setOf_mem_closure_isCurveClass_closedFormHomologyPeriod_le I' (J := fun _ : Unit ↦ J)
    continuous_totalSpace_toEndomorphism_unit (fun _ ↦ hσ) R).subset
      fun _ ⟨hA, hAR⟩ ↦ ⟨AddSubmonoid.subset_closure ⟨(), hA⟩, hAR⟩

/-- **Uniform positive area of curves.** On a compact boundaryless manifold, let the closed
two-form `σ` tame `J`. The symplectic areas `⟨[σ], A⟩` of the curve classes of `J` are bounded
below by a positive constant. -/
theorem exists_pos_forall_le_closedFormHomologyPeriod (hσ : SmoothTwoForm.Tames σ.val J) :
    ∃ ε > 0, ∀ A, J.IsCurveClass I' A → ε ≤ closedFormHomologyPeriod σ A := by
  obtain ⟨ε, hε, h⟩ := exists_pos_forall_le_closedFormHomologyPeriod_of_continuous I'
    (J := fun _ : Unit ↦ J) continuous_totalSpace_toEndomorphism_unit (fun _ ↦ hσ)
  exact ⟨ε, hε, h ()⟩

/-- **Bounded component count.** On a compact boundaryless manifold, let the closed two-form `σ`
tame `J`. The total multiplicity of a positive cycle `∑ m C • C = A` of curve classes of `J` is
bounded in terms of the class `A`. -/
theorem exists_forall_sum_le (hσ : SmoothTwoForm.Tames σ.val J)
    (A : ((singularChains ℤ).obj (TopCat.of X)).homology 2) :
    ∃ N : ℕ, ∀ m : ((singularChains ℤ).obj (TopCat.of X)).homology 2 →₀ ℕ,
      ↑m.support ⊆ {A | J.IsCurveClass I' A} → (m.sum fun C k ↦ k • C) = A →
        (m.sum fun _ k ↦ k) ≤ N := by
  rw [← setOf_exists_unit_isCurveClass]
  exact (isComassBounded_consequences I' (J := fun _ : Unit ↦ J)
    continuous_totalSpace_toEndomorphism_unit (fun _ ↦ hσ)).2.1 A

/-- **Finitely many cycles of curve classes in a class.** On a compact boundaryless manifold, let
the closed two-form `σ` tame `J`. Only finitely many multiplicity functions supported on the curve
classes of `J` represent a given class `A`: a positive cycle `∑ m C • C = A` of curve classes has
one of finitely many lists of component classes and multiplicities. -/
theorem finite_setOf_sum_smul_eq (hσ : SmoothTwoForm.Tames σ.val J)
    (A : ((singularChains ℤ).obj (TopCat.of X)).homology 2) :
    {m : ((singularChains ℤ).obj (TopCat.of X)).homology 2 →₀ ℕ |
      ↑m.support ⊆ {A | J.IsCurveClass I' A} ∧ (m.sum fun C k ↦ k • C) = A}.Finite := by
  rw [← setOf_exists_unit_isCurveClass]
  exact (isComassBounded_consequences I' (J := fun _ : Unit ↦ J)
    continuous_totalSpace_toEndomorphism_unit (fun _ ↦ hσ)).2.2 A

end SmoothTwoForm.Tames

end Single

end TauCeti
