/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.Bounded
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.SpectralIntegral
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjointMaximal
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.AdjointComp
import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.SpectralIntegral.Mul
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic

/-!
# Canonical spectral measures of self-adjoint operators and real multipliers

The integral of the real coordinate against the canonical spectral PVM equals the original
self-adjoint partial operator, including its full domain. Bounded spectral cuts converge in
the graph, and maximality of self-adjoint operators identifies the two partial maps.
`IsSelfAdjoint.mem_domain_iff_lintegral_lt_top` describes the domain by second moments.
`IsSelfAdjoint.eq_spectralPVM_of_spectralIntegral_ofReal_eq` identifies any PVM representing
the whole real coordinate operator with its canonical PVM.
Conversely, `TauCeti.ProjValMeasure.spectralPVM_spectralIntegral_ofReal` says that the canonical PVM
of the coordinate integral of a PVM `P` on `ℝ` is `P`, and `TauCeti.ProjValMeasure.selfAdjointEquiv`
is the resulting bijection between PVMs on `ℝ` and self-adjoint operators.
`IsSelfAdjoint.spectralPVM_eq_map_of_spectralIntegral_ofReal_eq` identifies the canonical PVM
of a whole real multiplier with the pushforward PVM under that multiplier.
`IsSelfAdjoint.smul_eq_spectralIntegral` expresses multiplication by a nonzero complex scalar
through the canonical coordinate spectral integral, domains included.
`IsSelfAdjoint.spectralPVM_adjointComp_eq_map_sq` identifies the canonical PVM of `Q.adjointComp`
with the pushforward of the self-adjoint `Q`'s PVM under `t ↦ t²`, without positivity of `Q`.

## References

* W. Rudin, *Functional Analysis*, 2nd ed., McGraw–Hill (1991), Theorem 13.30.
* K. Schmüdgen, *Unbounded Self-adjoint Operators on Hilbert Space*, Section 5.5,
  and §5.2, pp. 89–90, for uniqueness of the coordinate representation.
-/

public section

noncomputable section

open MeasureTheory Filter Topology TauCeti

namespace LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : H →ₗ.[ℂ] H}

/-- The coordinate spectral integral of the canonical PVM takes every admitted vector
to a point in the graph of the original self-adjoint operator. -/
private theorem spectralIntegral_spectralPVM_mem_graph (hA : IsSelfAdjoint A)
    (x : ((A.spectralPVM hA).spectralIntegral (fun s : ℝ => (s : ℂ))
      Complex.continuous_ofReal.measurable).domain) :
    ((x : H), (A.spectralPVM hA).spectralIntegral (fun s : ℝ => (s : ℂ))
      Complex.continuous_ofReal.measurable x) ∈ A.graph := by
  let P : ProjValMeasure ℝ H := A.spectralPVM hA
  let j : ℝ → ℂ := fun s => (s : ℂ)
  have hj : Measurable j := Complex.continuous_ofReal.measurable
  let T : H →ₗ.[ℂ] H := P.spectralIntegral j hj
  let B_M : ℝ → Set ℝ := fun M => {s | ‖j s‖ ≤ M}
  have hB (M : ℝ) : MeasurableSet (B_M M) :=
    measurableSet_le hj.norm measurable_const
  let f_M : ℝ → BoundedBorelFunction ℝ := fun M =>
    BoundedBorelFunction.indicator (B_M M) (hB M) 1
  -- Native truncate uses max M 0 and also covers M < 0; no bound hypothesis is added.
  let g_M : ℝ → BoundedBorelFunction ℝ := fun M =>
    BoundedBorelFunction.truncate j hj M
  have hfg (M : ℝ) (s : ℝ) : (s : ℂ) * f_M M s = g_M M s := by
    simpa only [f_M, g_M, BoundedBorelFunction.indicator_apply,
      BoundedBorelFunction.truncate_apply, FunLike.coe_one, Pi.one_def, mul_one] using
      (Set.indicator_mul_right (B_M M) j (fun _ => (1 : ℂ)) (i := s)).symm
  have hpair (M : ℝ) :
      (P.proj (B_M M) (hB M) (x : H), P.integral (g_M M) (x : H)) ∈ A.graph := by
    have h := hA.mem_graph_integral_spectralPVM (f_M M) (g_M M) (hfg M) (x : H)
    simpa only [P, f_M, ProjValMeasure.integral_indicator] using h
  have hfirst :
      Tendsto (fun M : ℝ => P.proj (B_M M) (hB M) (x : H)) atTop (𝓝 (x : H)) := by
    exact P.tendsto_proj_norm_le_apply hj (x : H)
  have hsecond :
      Tendsto (fun M : ℝ => P.integral (g_M M) (x : H)) atTop (𝓝 (T x)) := by
    exact P.tendsto_integral_truncate_spectralIntegral hj x
  have hclosed : _root_.IsClosed (A.graph : Set (H × H)) := hA.isClosed
  have hlimit : ((x : H), T x) ∈ A.graph :=
    hclosed.mem_of_tendsto (hfirst.prodMk_nhds hsecond)
      (Filter.Eventually.of_forall hpair)
  exact hlimit

/-- The coordinate spectral integral of the canonical real PVM equals the original
self-adjoint partial operator, with equality of their full domains and actions. -/
@[simp]
theorem _root_.IsSelfAdjoint.spectralIntegral_ofReal_spectralPVM (hA : IsSelfAdjoint A) :
    (A.spectralPVM hA).spectralIntegral (fun s : ℝ => (s : ℂ))
      Complex.continuous_ofReal.measurable = A := by
  let P : ProjValMeasure ℝ H := A.spectralPVM hA
  let T : H →ₗ.[ℂ] H := P.spectralIntegral (fun s : ℝ => (s : ℂ))
    Complex.continuous_ofReal.measurable
  have hgraph : T.graph ≤ A.graph := by
    intro z hz
    obtain ⟨x, hx, hy⟩ := (T.mem_graph_iff).mp hz
    have hpoint := spectralIntegral_spectralPVM_mem_graph hA x
    have heq : ((x : H), T x) = z := Prod.ext hx hy
    exact heq ▸ hpoint
  have hTA : T ≤ A := LinearPMap.le_of_le_graph hgraph
  have hT : IsSelfAdjoint T := by
    exact P.isSelfAdjoint_spectralIntegral_ofReal (f := fun s : ℝ => s) measurable_id
  exact LinearPMap.eq_of_le_of_isSelfAdjoint hT hA hTA

/-- **The second-moment domain of a self-adjoint operator**: `x` lies in the domain of `A` exactly
when the coordinate is square integrable for the diagonal spectral measure of `A` at `x`. -/
theorem _root_.IsSelfAdjoint.mem_domain_iff_lintegral_lt_top (hA : IsSelfAdjoint A) (x : H) :
    x ∈ A.domain ↔ ∫⁻ s : ℝ, ‖(s : ℂ)‖ₑ ^ 2 ∂(A.spectralPVM hA).diag x < ⊤ := by
  rw [← ProjValMeasure.mem_spectralIntegral_domain_iff _ Complex.continuous_ofReal.measurable,
    hA.spectralIntegral_ofReal_spectralPVM]

/-- A nonzero scalar multiple of a self-adjoint operator is the coordinate spectral integral
with the coordinate multiplied by that scalar, with equality of domains. The scalar is any
nonzero complex number; the real-symbol form is one `Complex.ofReal_mul` away. -/
theorem _root_.IsSelfAdjoint.smul_eq_spectralIntegral (hA : IsSelfAdjoint A)
    {c : ℂ} (hc : c ≠ 0) :
    c • A = (A.spectralPVM hA).spectralIntegral
      (fun t : ℝ ↦ c * (t : ℂ)) (by fun_prop) := by
  conv_lhs => rw [← hA.spectralIntegral_ofReal_spectralPVM]
  refine ((A.spectralPVM hA).spectralIntegral_smul
    hc Complex.continuous_ofReal.measurable).symm.trans ?_
  apply (A.spectralPVM hA).spectralIntegral_congr_ae
  exact Filter.Eventually.of_forall fun t ↦ by
    simp only [Pi.smul_apply, smul_eq_mul]

/-- A PVM representing the entire coordinate operator is the canonical spectral PVM.
The whole-map premise includes the coordinate's domain. -/
theorem _root_.IsSelfAdjoint.eq_spectralPVM_of_spectralIntegral_ofReal_eq {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) (P : ProjValMeasure ℝ H)
    (hcoord : P.spectralIntegral (fun t : ℝ ↦ (t : ℂ))
      Complex.continuous_ofReal.measurable = A) : P = A.spectralPVM hA := by
  apply (hA.eq_spectralPVM_iff P).2
  intro z hz x
  let r := BoundedBorelFunction.resolventSymbol z hz.ne'
  let g : BoundedBorelFunction ℝ := z • r - 1
  have hfg (t : ℝ) : (t : ℂ) * r t = g t := by
    simp only [r, g, BoundedBorelFunction.resolventSymbol_apply,
      _root_.smul_apply, _root_.sub_apply, _root_.one_apply, smul_eq_mul]
    have hd : z - (t : ℂ) ≠ 0 :=
      sub_ne_zero.mpr (UpperHalfPlane.ne_ofReal ⟨z, hz⟩ t)
    field_simp [hd]
    ring
  have hp := P.mk_integral_mem_graph_spectralIntegral_of_ae_mul_eq
    Complex.continuous_ofReal.measurable r g x (Eventually.of_forall hfg)
  rw [hcoord] at hp
  have hm := mem_domain_of_mem_graph hp
  have hv : A ⟨P.integral r x, hm⟩ = z • P.integral r x - x := by
    have hv := ((image_iff hm).2 hp).symm
    simpa only [g, _root_.map_sub, _root_.map_smul, _root_.map_one,
      _root_.sub_apply, _root_.smul_apply,
      one_apply_eq_self] using hv
  have hr : z • P.integral r x - A ⟨P.integral r x, hm⟩ = x := by rw [hv]; abel
  have hc := isResolventAt_resolvent (hA.mem_continuousResolventSet_of_im_ne_zero hz.ne')
  have he := hc.apply_smul_sub ⟨P.integral r x, hm⟩
  rw [hr, Submodule.coe_mk] at he
  have hi := (P.integral_diag_eq_inner_integral r x).symm
  rw [← he] at hi
  simpa only [r, BoundedBorelFunction.resolventSymbol_apply] using
    hi

/-- The canonical PVM of any whole real spectral multiplier is the pushforward PVM. -/
theorem _root_.IsSelfAdjoint.spectralPVM_eq_map_of_spectralIntegral_ofReal_eq
    (hA : IsSelfAdjoint A) (P : ProjValMeasure ℝ H) {f : ℝ → ℝ} (hf : Measurable f)
    (hcoord : P.spectralIntegral (fun t ↦ (f t : ℂ))
      (Complex.continuous_ofReal.measurable.comp hf) = A) :
    A.spectralPVM hA = P.map f hf := by
  symm
  apply hA.eq_spectralPVM_of_spectralIntegral_ofReal_eq
  exact (P.spectralIntegral_map f hf
    (f := fun t : ℝ ↦ (t : ℂ)) Complex.continuous_ofReal.measurable).trans hcoord

/-- Squaring any self-adjoint operator pushes its canonical PVM forward by `t ↦ t²`.
No positivity premise is imposed on the original operator. -/
theorem _root_.IsSelfAdjoint.spectralPVM_adjointComp_eq_map_sq {Q : H →ₗ.[ℂ] H}
    (hQ : IsSelfAdjoint Q) :
    Q.adjointComp.spectralPVM
        (LinearPMap.isSelfAdjoint_adjointComp Q hQ.isClosed hQ.dense_domain) =
      (Q.spectralPVM hQ).map (fun t : ℝ ↦ t ^ 2) (measurable_id.pow_const 2) := by
  have h := LinearPMap.isSelfAdjoint_adjointComp Q hQ.isClosed hQ.dense_domain
  apply h.spectralPVM_eq_map_of_spectralIntegral_ofReal_eq
  exact ((Q.spectralPVM hQ).adjointComp_spectralIntegral_ofReal measurable_id).symm.trans
    (congrArg LinearPMap.adjointComp hQ.spectralIntegral_ofReal_spectralPVM)

end LinearPMap

namespace TauCeti.ProjValMeasure

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (P : ProjValMeasure ℝ H)

/-- **The spectral measure of the coordinate integral** `∫ s dP(s)` is `P`. -/
@[simp]
theorem spectralPVM_spectralIntegral_ofReal
    (hA : IsSelfAdjoint
      (P.spectralIntegral (fun s : ℝ ↦ (s : ℂ)) Complex.continuous_ofReal.measurable)) :
    (P.spectralIntegral (fun s : ℝ ↦ (s : ℂ))
      Complex.continuous_ofReal.measurable).spectralPVM hA = P :=
  (hA.eq_spectralPVM_of_spectralIntegral_ofReal_eq P rfl).symm

variable (H) in
/-- **Projection-valued measures on the line are self-adjoint operators.** The coordinate integral
`P ↦ ∫ s dP(s)` is a bijection from the projection-valued measures on `ℝ` acting on `H` to the
self-adjoint operators on `H`, with inverse the spectral measure. -/
def selfAdjointEquiv : ProjValMeasure ℝ H ≃ {A : H →ₗ.[ℂ] H // IsSelfAdjoint A} where
  toFun P := ⟨P.spectralIntegral (fun s : ℝ ↦ (s : ℂ)) Complex.continuous_ofReal.measurable,
    P.isSelfAdjoint_spectralIntegral_ofReal (f := fun s : ℝ ↦ s) measurable_id⟩
  invFun A := (A : H →ₗ.[ℂ] H).spectralPVM A.property
  left_inv P := P.spectralPVM_spectralIntegral_ofReal _
  right_inv A := Subtype.ext A.property.spectralIntegral_ofReal_spectralPVM

@[simp]
theorem coe_selfAdjointEquiv_apply :
    (selfAdjointEquiv H P : H →ₗ.[ℂ] H) =
      P.spectralIntegral (fun s : ℝ ↦ (s : ℂ)) Complex.continuous_ofReal.measurable :=
  (rfl)

@[simp]
theorem selfAdjointEquiv_symm_apply (A : {A : H →ₗ.[ℂ] H // IsSelfAdjoint A}) :
    (selfAdjointEquiv H).symm A = (A : H →ₗ.[ℂ] H).spectralPVM A.property :=
  (rfl)

end TauCeti.ProjValMeasure
