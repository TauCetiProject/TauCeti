/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.RegularValue
public import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Euler
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Riesz
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.InnerProductSpace.Operator.InnerComponent
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.ContMDiff.Sqrt
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Topology.VectorBundle.Hom
import TauCeti.Topology.VectorBundle.Radius
import TauCeti.Topology.VectorBundle.Riemannian.OperatorNorm

/-!
# The norm of covectors on a Riemannian manifold

A Riemannian metric `g` on a finite-dimensional manifold `M` induces a norm on each cotangent
space `T*ₓM`: the operator norm of a covector `p` for the norm of `g` on `TₓM`, which is the norm
of its Riesz dual, `‖p‖² = p(p♯)`. This file studies the function `z ↦ ‖z.2‖` on the total space
of the cotangent bundle `T*M = TauCeti.CotangentBundle I M`.

In the chart-local frame `(eᵢ)` of `TM` at a point, `‖p‖² = Σᵢⱼ gⁱʲ p(eᵢ) p(eⱼ)`, where `gⁱʲ` is
the inverse Gram matrix of the frame. The components `p(eᵢ)` are the bundle coordinates of `p`,
so this formula shows that `z ↦ ‖z.2‖²` is `C^n` on `T*M` when `g` is
(`TauCeti.CotangentBundle.contMDiff_norm_snd_sq`). Consequently the norm itself is continuous, and
`C^n` away from the zero section.

Along the fibre ray `t ↦ t • z` the norm is `t ↦ |t| ‖z.2‖`, so its differential does not vanish
off the zero section: every nonzero value is a regular value of `z ↦ ‖z.2‖`
(`TauCeti.CotangentBundle.isRegularValue_norm_snd`). Its levels are the cosphere bundles of `g`,
which are therefore smooth hypersurfaces of `T*M` when `M` has no boundary.

## Main results

* `TauCeti.CotangentBundle.contMDiff_norm_snd_sq`: the squared norm of covectors is as smooth as
  the metric.
* `TauCeti.CotangentBundle.continuous_norm_snd`: the norm of covectors is continuous on `T*M`.
* `TauCeti.CotangentBundle.exists_pos_forall_norm_snd_le_mem`: over a compact set, every
  neighbourhood of the zero section contains the covectors of norm at most some `ε > 0`.
* `TauCeti.CotangentBundle.isCompact_setOf_norm_snd_le_inter_preimage_proj`: the covectors of norm
  at most `C` over a compact set form a compact set.
* `TauCeti.CotangentBundle.norm_comp_mfderiv_of_isInvertible`: pulling a covector back along an
  invertible differential that preserves the inner products preserves its norm.
* `Continuous.norm_clm_trivial`: the operator norm of a continuous field of maps from `TM` to a
  finite-dimensional inner product space `F`, such as a complex-valued one-form, is continuous.
* `TauCeti.CotangentBundle.contMDiffAt_norm_snd`: the norm of covectors is as smooth as the
  metric off the zero section.
* `TauCeti.CotangentBundle.mfderiv_norm_snd_vectorBundleEulerField`: the differential of the norm
  sends the Euler vector field `p ∂_p` to the norm.
* `TauCeti.CotangentBundle.isRegularPoint_norm_snd` and
  `TauCeti.CotangentBundle.isRegularValue_norm_snd`: every covector other than zero is a regular
  point, and every nonzero value a regular value.

## References

* D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford, 2017,
  Section 3.2 (unit cotangent bundles).
* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018),
  Chapter 2 (the metric on covectors).
-/

public section

noncomputable section

open Bundle Set Filter Riemannian.Tensor
open scoped Manifold Topology ContDiff Matrix

namespace TauCeti

namespace CotangentBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- The components of a covector in the chart-local frame at `a` are its bundle coordinates at
`a`, evaluated on the basis of the model space. -/
private theorem inCoordinates_apply_finBasis (a : M) (z : CotangentBundle I M)
    (j : Fin (Module.finrank ℝ E)) :
    ContinuousLinearMap.inCoordinates E (TangentSpace I) ℝ (Bundle.Trivial M ℝ) a z.proj a
        z.proj z.snd (Module.finBasis ℝ E j) =
      z.snd (chartLocalFrame (I := I) a j z.proj) := by
  simp only [ContinuousLinearMap.inCoordinates, Trivial.fiberBundle_trivializationAt',
    Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_comp,
    ContinuousLinearMap.comp_apply, chartLocalFrame_eq_symmL]

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

omit [FiniteDimensional ℝ E] [IsManifold I 1 M] in
/-- **Scaling a covector scales its norm.** This is `norm_smul` for the norm of covectors;
instance search does not find `NormSMulClass` for covectors of the Riemannian fibre norm, so it is
supplied from the `NormedSpace` instance. -/
theorem norm_smul_snd (t : ℝ) (z : CotangentBundle I M) : ‖t • z.snd‖ = ‖t‖ * ‖z.snd‖ :=
  (NormedSpace.toNormSMulClass (𝕜 := ℝ) (E := TangentSpace I z.proj →L[ℝ] ℝ)).norm_smul t z.snd

omit [FiniteDimensional ℝ E] [IsManifold I 1 M] in
/-- **Isometric differentials preserve the length of covectors.** If the differential of `f` at `x`
is invertible and preserves the Riemannian inner products, then the pullback `ξ ∘ df_x` of a
covector `ξ` at `y = f x` has the length of `ξ`. -/
theorem norm_comp_mfderiv_of_isInvertible {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    [RiemannianBundle (fun y : N ↦ TangentSpace I' y)] {f : M → N} {x : M} {y : N} (hy : f x = y)
    (hinv : (mfderiv I I' f x).IsInvertible)
    (hinner : ∀ v w : TangentSpace I x,
      inner ℝ (mfderiv I I' f x v) (mfderiv I I' f x w) = inner ℝ v w)
    (ξ : TangentSpace I' y →L[ℝ] ℝ) : ‖ξ.comp (mfderiv I I' f x)‖ = ‖ξ‖ := by
  subst hy
  obtain ⟨e, he⟩ := exists_linearIsometryEquiv_eq_mfderiv_of_isInvertible hinv hinner
  rw [← ξ.opNorm_comp_linearIsometryEquiv e]
  congr 1
  ext v
  simp [he]

section Smooth

variable {n : ℕ∞ω} [IsManifold I (n + 1) M]
  [IsContMDiffRiemannianBundle I n E (fun x : M ↦ TangentSpace I x)]

/-- **The squared norm of covectors is smooth.** For a `C^n` Riemannian metric, the function
`z ↦ ‖z.2‖²` on the cotangent bundle is `C^n`. -/
theorem contMDiff_norm_snd_sq :
    ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ) n
      (fun z : CotangentBundle I M ↦ ‖z.snd‖ ^ 2) := by
  intro z₀
  set a := z₀.proj
  have hbase : (chartAt H a).source ∈ 𝓝 a :=
    (chartAt H a).open_source.mem_nhds (mem_chart_source H a)
  -- The components `z.2 (eⱼ)` in the chart-local frame at `a` are bundle coordinates of `z`.
  have hc (j : Fin (Module.finrank ℝ E)) :
      ContMDiffAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ) n
        (fun z : CotangentBundle I M ↦ z.snd (chartLocalFrame (I := I) a j z.proj)) z₀ := by
    have h := (((contMDiffAt_hom_bundle (IB := I) (n := n) (id : CotangentBundle I M → _)).1
      (contMDiffAt_id (x := z₀))).2).clm_apply (contMDiffAt_const (c := Module.finBasis ℝ E j))
    exact h.congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ (inCoordinates_apply_finBasis a z j).symm)
  -- The inverse Gram entries at the base point are smooth near `a`.
  have hG (i j : Fin (Module.finrank ℝ E)) :
      ContMDiffAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ) n
        (fun z : CotangentBundle I M ↦ chartInvGramMatrix (I := I) a z.proj i j) z₀ := by
    have h := contMDiffOn_chartInvGramMatrix_entry (I := I) (n := n) a i j
    rw [TangentBundle.trivializationAt_baseSet] at h
    exact (h.contMDiffAt hbase).comp z₀
      (Bundle.contMDiff_proj (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) z₀)
  have hsum : ContMDiffAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ) n
      (fun z : CotangentBundle I M ↦ ∑ i, (∑ j, chartInvGramMatrix (I := I) a z.proj i j *
        z.snd (chartLocalFrame (I := I) a j z.proj)) * z.snd (chartLocalFrame (I := I) a i z.proj))
      z₀ :=
    contMDiffAt_finsetSum fun i _ ↦
      (contMDiffAt_finsetSum fun j _ ↦ (hG i j).mul (hc j)).mul (hc i)
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [(FiberBundle.continuous_proj (E →L[ℝ] ℝ)
    (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ)).continuousAt.preimage_mem_nhds hbase] with z hz
  rw [norm_sq_eq_dotProduct_chartInvGramMatrix_mulVec (I := I) a hz]
  simp only [dotProduct, Matrix.mulVec, mul_comm]

/-- Off the zero section, the norm of covectors is as smooth as the metric. -/
theorem contMDiffAt_norm_snd {z : CotangentBundle I M} (hz : z.snd ≠ 0) :
    ContMDiffAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ) n (fun z : CotangentBundle I M ↦ ‖z.snd‖) z :=
  ((contMDiff_norm_snd_sq z).sqrt (pow_ne_zero 2 ((norm_ne_zero_iff (a := z.snd)).2 hz)))
    |>.congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ (Real.sqrt_sq (norm_nonneg z.snd)).symm)

end Smooth

/-- The norm of covectors is continuous on the cotangent bundle of a manifold with a continuous
Riemannian metric. -/
theorem continuous_norm_snd [IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x)] :
    Continuous fun z : CotangentBundle I M ↦ ‖z.snd‖ := by
  have : IsManifold I (0 + 1) M := by rwa [zero_add]
  exact (contMDiff_norm_snd_sq (I := I) (M := M) (n := 0)).continuous.sqrt.congr fun z ↦
    Real.sqrt_sq (norm_nonneg z.snd)

omit [FiniteDimensional ℝ E] in
/-- **Small covectors lie in a neighbourhood of the zero section.** Over a compact subset `K` of a
Riemannian manifold, an open set of covectors containing the zero covectors contains all covectors
of norm at most `ε`, for some `ε > 0`. -/
theorem exists_pos_forall_norm_snd_le_mem
    [IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x)] {K : Set M}
    (hK : IsCompact K) {U : Set (CotangentBundle I M)} (hU : IsOpen U)
    (h0 : ∀ z : CotangentBundle I M, z.proj ∈ K → z.snd = 0 → z ∈ U) :
    ∃ ε > 0, ∀ z : CotangentBundle I M, z.proj ∈ K → ‖z.snd‖ ≤ ε → z ∈ U := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := 0) (F := E)
    (V := fun x : M ↦ TangentSpace I x)
  obtain ⟨ε, hε, h⟩ : ∃ r > 0, ∀ b ∈ K, ∀ v : TangentSpace I b →L[ℝ] ℝ, ‖v‖ ≤ r →
      (⟨b, v⟩ : CotangentBundle I M) ∈ U := by
    refine hK.exists_pos_forall_le_subset_bundle_of_eventually_le (F := E →L[ℝ] ℝ)
      (V := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) (ℓ := fun _ v ↦ ‖v‖)
      (fun _ v ↦ v.opNorm_nonneg) (fun x _ ↦ ?_) hU fun x hx ↦ h0 _ hx rfl
    exact (isContinuousFiberNorm_norm E
      (fun x : M ↦ TangentSpace I x)).exists_eventually_norm_continuousLinearMapAt_hom_le
        (E₂ := Trivial M ℝ) (isContinuousFiberNorm_trivial M ℝ) x
  exact ⟨ε, hε, fun z hz ↦ h z.proj hz z.snd⟩

/-- **Bounded covectors over a compact set form a compact set.** The covectors of norm at most `C`
lying over a compact subset of a Riemannian manifold form a compact subset of `T*M`. -/
theorem isCompact_setOf_norm_snd_le_inter_preimage_proj
    [IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x)] {K : Set M}
    (hK : IsCompact K) (C : ℝ) :
    IsCompact ({z : CotangentBundle I M | ‖z.snd‖ ≤ C} ∩
      π (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) ⁻¹' K) := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := 0) (F := E)
    (V := fun x : M ↦ TangentSpace I x)
  convert hK.norm_le_bundle_of_continuous (F := E →L[ℝ] ℝ)
    (E := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) continuous_norm_snd (fun x ↦ ?_) C using 1
  · ext; simp [and_comm]
  · exact (isContinuousFiberNorm_norm E
      (fun x : M ↦ TangentSpace I x)).exists_eventually_norm_continuousLinearMapAt_hom_le
        (E₂ := Trivial M ℝ) (isContinuousFiberNorm_trivial M ℝ) x

/-- **The norm of a continuous field of vector-valued covectors is continuous.** On a manifold with
a continuous Riemannian metric, let `A x : T_{b x} M → F` be a family of linear maps into a
finite-dimensional real inner product space, continuous as a family in the bundle
`Hom(TM, M × F)`. Then `x ↦ ‖A x‖` is continuous. For `F = ℂ`, `A` is a continuous complex-valued
one-form along `b`. -/
theorem _root_.Continuous.norm_clm_trivial
    [IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x)] {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {X : Type*}
    [TopologicalSpace X] {b : X → M} {A : Π x : X, TangentSpace I (b x) →L[ℝ] Trivial M F (b x)}
    (hA : Continuous fun x ↦ TotalSpace.mk' (E →L[ℝ] F)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] Trivial M F y) (b x) (A x)) :
    Continuous fun x ↦ ‖A x‖ := by
  -- The functionals `⟪z, ·⟫` form a continuous section of `Hom(M × F, M × ℝ)` along `b`.
  have hz : Continuous fun p : X × F ↦ TotalSpace.mk' (F →L[ℝ] ℝ)
      (E := fun y : M ↦ Trivial M F y →L[ℝ] Trivial M ℝ y) (b p.1) (innerSL ℝ p.2) := by
    refine continuous_iff_continuousAt.2 fun p ↦ ?_
    rw [continuousAt_hom_bundle]
    have hb : Continuous b := (FiberBundle.continuous_proj (E →L[ℝ] F) _).comp hA
    refine ⟨(hb.comp continuous_fst).continuousAt, ?_⟩
    simp only [ContinuousLinearMap.inCoordinates, Trivial.fiberBundle_trivializationAt',
      Trivial.continuousLinearMapAt_trivialization, Trivial.symmL_trivialization,
      ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]
    exact ((innerSL ℝ (E := F)).continuous.comp continuous_snd).continuousAt
  -- So the covectors `⟪z, A x ·⟫` depend continuously on `(x, z)`, and so do their norms; `‖A x‖`
  -- is the supremum of these norms over the compact unit ball of `F`.
  have hc := Continuous.clm_bundle_comp (b := fun p : X × F ↦ b p.1)
    (ϕ := fun p : X × F ↦ A p.1) (F₂ := F) (E₂ := Trivial M F) (F₃ := ℝ) (E₃ := Trivial M ℝ) hz
    (hA.comp continuous_fst)
  have hg : Continuous (Function.uncurry fun x (z : F) ↦ ‖(innerSL ℝ z).comp (A x)‖) :=
    continuous_norm_snd.comp
      (f := fun p : X × F ↦ (⟨b p.1, (innerSL ℝ p.2).comp (A p.1)⟩ : CotangentBundle I M)) hc
  exact ((isCompact_closedBall (0 : F) 1).continuous_sSup hg).congr fun x ↦
    ((A x).norm_eq_sSup_norm_innerSL_comp).symm

section Regular

variable [IsManifold I 2 M] [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- **The norm of covectors along the Euler vector field.** At a covector `z` other than zero,
the differential of `z ↦ ‖z.2‖` sends the Euler vector field `p ∂_p` to `‖z.2‖`: along the fibre
ray `t ↦ t • z` the norm is `t ↦ |t| ‖z.2‖`. -/
theorem mfderiv_norm_snd_vectorBundleEulerField {z : CotangentBundle I M} (hz : z.snd ≠ 0) :
    mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ) (fun z : CotangentBundle I M ↦ ‖z.snd‖) z
      (vectorBundleEulerField I z) = ‖z.snd‖ := by
  set f : CotangentBundle I M → ℝ := fun z ↦ ‖z.snd‖
  have hf : MDifferentiableAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ) f z := by
    have : IsManifold I (1 + 1) M := by norm_num; infer_instance
    exact (contMDiffAt_norm_snd (n := 1) hz).mdifferentiableAt one_ne_zero
  -- Near `t = 1`, the norm along the ray is `t ↦ t * ‖z.2‖`.
  have hray : HasDerivAt (f ∘ fun t : ℝ ↦ (⟨z.proj, t • z.snd⟩ : CotangentBundle I M)) ‖z.snd‖ 1
      := by
    refine (hasDerivAt_mul_const ‖z.snd‖).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds one_pos] with t ht
    exact (norm_smul_snd t z).trans (by rw [Real.norm_of_nonneg ht.le])
  rw [mfderiv_vectorBundleEulerField hf, hray.hasFDerivAt.hasMFDerivAt.mfderiv]
  -- `toSpanSingleton ℝ v` sends `1` to `1 • v`. The lemma `toSpanSingleton_apply` cannot be used by
  -- `rw` here, since the derivative is typed as a map between tangent spaces of `ℝ`.
  exact one_smul ℝ _

/-- **Covectors other than zero are regular points of the norm.** Every covector `z` with
`z.2 ≠ 0` is a regular point of `z ↦ ‖z.2‖`. -/
theorem isRegularPoint_norm_snd {z : CotangentBundle I M} (hz : z.snd ≠ 0) :
    IsRegularPoint (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ)
      (fun z : CotangentBundle I M ↦ ‖z.snd‖) z := by
  -- The differential of the norm sends the Euler vector field to `‖z.2‖ ≠ 0`, so it is
  -- surjective; the tangent spaces of `ℝ` are `ℝ` itself, read through
  -- `NormedSpace.fromTangentSpace`.
  rw [isRegularPoint_iff]
  intro y
  refine ⟨(NormedSpace.fromTangentSpace (𝕜 := ℝ) ‖z.snd‖ y / ‖z.snd‖) • vectorBundleEulerField I z,
      ?_⟩
  rw [map_smul, mfderiv_norm_snd_vectorBundleEulerField hz]
  exact div_mul_cancel₀ _ ((norm_ne_zero_iff (a := z.snd)).2 hz)

/-- **Every nonzero value is a regular value of the norm of covectors.** Its levels are the
cosphere bundles of the metric. -/
theorem isRegularValue_norm_snd {c : ℝ} (hc : c ≠ 0) :
    IsRegularValue (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ)
      (fun z : CotangentBundle I M ↦ ‖z.snd‖) c := by
  rw [isRegularValue_iff]
  rintro z rfl
  exact isRegularPoint_norm_snd fun h ↦ hc ((ContinuousLinearMap.opNorm_zero_iff z.snd).2 h)

end Regular

end CotangentBundle

end TauCeti
