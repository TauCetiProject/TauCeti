/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.HeisenbergModel.StoneVonNeumann
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Topology.Metrizable.Urysohn
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Orthogonality relations for the coefficients of a representation with a vacuum vector

Let `e` be a vacuum for a Heisenberg datum `β` and a translation invariant measure `μ` on a
locally compact abelian group `W` (such a `μ` is a Haar measure), `M(β, e)` the reproducing model
with its Heisenberg operators `ϱ` and form `⟨v, w⟩ = ∫ conj (v x) * w x dμ(x)`, and `ℋ` its
Hilbert space completion with the Heisenberg representation `ϱ_ℋ`. The *orthogonality relation*
for the coefficients `z ↦ ⟨v, ϱ z a⟩` is
`∫ ⟨v, ϱ z a⟩ * conj ⟨w, ϱ z b⟩ dμ(z) = ⟨v, w⟩ * conj ⟨a, b⟩`.

* On the model it is Schur's lemma for an invariant integral of forms
  (`TauCeti.ReproducingModel.integral_form_eq_mul_innerSL`) applied to
  `B z (v, w) = ⟨v, ϱ z a⟩ * conj ⟨w, ϱ z b⟩`, whose constant `∫ B z (e, e) dμ(z)` is
  `∫ a (-z) * conj (b (-z)) dμ(z) = conj ⟨a, b⟩`. The coefficients are integrable, since
  `|⟨v, ϱ z a⟩|` is at most the convolution `∫ |v x| |a (x - z)| dμ(x)`.
* On `ℋ`, the coefficients are pointwise limits of those of the model, so they are square
  integrable with norm at most `‖f‖ ‖g‖`. The integral is then an inner product of `L²(W, μ)`,
  continuous in the four vectors, and the relation extends from the model by density.
* For a representation `ϱ` on a complex Hilbert space `H` with a vacuum vector `ξ`
  (`⟪ξ, ϱ y ξ⟫ = e y`) and scalar commutant, the unitary isomorphism `ℋ ≃ H` of the
  Stone–von Neumann theorem (`TauCeti.HeisenbergDatum.Representation.vacuumEquiv`) carries the
  relation to `H`.

## Main results

* `TauCeti.ReproducingModel.integral_innerSL_heisenbergRep_mul_conj`: the relation on the model.
* `TauCeti.ReproducingModel.integral_inner_hilbertHeisenbergRep_mul_conj`: the relation on `ℋ`.
* `TauCeti.HeisenbergDatum.Representation.integral_inner_apply_mul_conj`: the relation for a
  representation with a vacuum vector and scalar commutant.

Each comes with the integrability of its integrand (`integrable_…` in place of `integral_…`).
`TauCeti.ReproducingModel.coeffL2` is the bounded sesquilinear map `(g, f) ↦ (z ↦ ⟪ϱ_ℋ z g, f⟫)`
from `ℋ` to `L²(W, μ)`, `TauCeti.ReproducingModel.inner_coeffL2` the relation as an identity of
inner products in `L²(W, μ)`, and `TauCeti.ReproducingModel.norm_coeffL2` its consequence
`‖coeffL2 g f‖ = ‖g‖ * ‖f‖`.

## References

* The model and Schur's lemma for forms are those of `TauCeti.Analysis.HeisenbergModel.Model`,
  `ℋ` and `ϱ_ℋ` those of `TauCeti.Analysis.HeisenbergModel.CompletionRepresentation`, and the
  Stone–von Neumann theorem that of `TauCeti.Analysis.HeisenbergModel.StoneVonNeumann`.
-/

public noncomputable section

open MeasureTheory
open ContinuousLinearMap (denseRange_toHilbertCompletion inner_toHilbertCompletion)
open scoped ComplexConjugate InnerProductSpace

namespace TauCeti

variable {W : Type*} [AddCommGroup W] [TopologicalSpace W] [MeasurableSpace W]
  [IsTopologicalAddGroup W] [BorelSpace W] [SecondCountableTopology W]
  {β : HeisenbergDatum W} {μ : Measure W} {e : W → ℂ} [he : β.IsVacuum μ e]

namespace ReproducingModel

variable [μ.IsAddLeftInvariant]

/-! ### The orthogonality relation on the model -/

/-- For translation invariant `μ`, the coefficient `z ↦ ⟨v, ϱ z a⟩` of two vectors of the model is
integrable: its modulus is at most the convolution `∫ |v x| |a (x - z)| dμ(x)` of two integrable
functions. -/
theorem integrable_innerSL_heisenbergRep (v a : ReproducingModel β μ e) :
    Integrable (fun z ↦ innerSL v (heisenbergRep z a)) μ := by
  have := he.isLocallyFiniteMeasure
  have := he.isNegInvariant
  refine ((v.integrable.norm.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ)
    (Integrable.comp_neg a.integrable.norm))).mono' (by fun_prop) (.of_forall fun z ↦ ?_)
  rw [innerSL_apply, convolution_def]
  refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (.of_forall fun x ↦ ?_))
  simp [heisenbergRep_apply, neg_sub]

/-- For translation invariant `μ`, the integrand `z ↦ ⟨v, ϱ z a⟩ * conj ⟨w, ϱ z b⟩` of the
orthogonality relation on the model is integrable: the first factor is integrable and the second
is bounded. -/
theorem integrable_innerSL_heisenbergRep_mul_conj (v a w b : ReproducingModel β μ e) :
    Integrable
      (fun z ↦ innerSL v (heisenbergRep z a) * conj (innerSL w (heisenbergRep z b))) μ := by
  refine (integrable_innerSL_heisenbergRep v a).mul_bdd (by fun_prop)
    (c := ‖(innerSL : ReproducingModel β μ e →L⋆[ℂ] _)‖ * ‖w‖ * ‖b‖) (.of_forall fun z ↦ ?_)
  simpa using innerSL.le_opNorm₂ w (heisenbergRep z b)

variable [LocallyCompactSpace W]

/-- **The orthogonality relation on the model**: for a translation invariant measure `μ` on the
locally compact group `W`, `∫ ⟨v, ϱ z a⟩ * conj ⟨w, ϱ z b⟩ dμ(z) = ⟨v, w⟩ * conj ⟨a, b⟩`. -/
theorem integral_innerSL_heisenbergRep_mul_conj (v a w b : ReproducingModel β μ e) :
    ∫ z, innerSL v (heisenbergRep z a) * conj (innerSL w (heisenbergRep z b)) ∂μ =
      innerSL v w * conj (innerSL a b) := by
  -- `μ` is a Haar measure: it is locally finite, hence regular, and not `0` as `∫ |e| ^ 2 dμ = 1`.
  have hfin := he.isLocallyFiniteMeasure
  have hne : NeZero μ := ⟨by rintro rfl; simpa using he.integral_norm_sq_eq_one⟩
  have hpos := isOpenPosMeasure_of_addLeftInvariant_of_regular (μ := μ)
  have hHaar : μ.IsAddHaarMeasure := ⟨⟩
  -- The forms `B z (v, w) = ⟨v, ϱ z a⟩ * conj ⟨w, ϱ z b⟩` are integrable and their integral is
  -- invariant, so Schur's lemma applies.
  let B (z : W) : ReproducingModel β μ e →L⋆[ℂ] ReproducingModel β μ e →L[ℂ] ℂ :=
    (_root_.innerSL ℂ).bilinearComp (innerSL (heisenbergRep z a)) (innerSL (heisenbergRep z b))
  have hB (z : W) (v w : ReproducingModel β μ e) :
      B z v w = innerSL v (heisenbergRep z a) * conj (innerSL w (heisenbergRep z b)) := by
    simp [B, RCLike.inner_apply, conj_innerSL, mul_comm]
  have hB_int (v w : ReproducingModel β μ e) : Integrable (fun z ↦ B z v w) μ := by
    simpa only [hB] using integrable_innerSL_heisenbergRep_mul_conj v a w b
  have hB_inv (x : W) (f g : ReproducingModel β μ e) :
      ∫ z, B z (heisenbergRep x f) (heisenbergRep x g) ∂μ = ∫ z, B z f g ∂μ := by
    simp only [hB, innerSL_heisenbergRep_left, HeisenbergDatum.Representation.apply_apply,
      map_smul, smul_eq_mul, β.mul_mul_conj_mul]
    exact integral_add_left_eq_self
      (fun z ↦ innerSL f (heisenbergRep z a) * conj (innerSL g (heisenbergRep z b))) (-x)
  -- The constant is `∫ a (-z) * conj (b (-z)) dμ(z) = conj ⟨a, b⟩`.
  have hBe : ∫ z, B z vacuum vacuum ∂μ = conj (innerSL a b) := by
    have := he.isNegInvariant
    simp only [hB, innerSL_vacuum, heisenbergRep_apply, β.apply_zero, one_mul, zero_sub]
    rw [integral_neg_eq_self (fun z ↦ a z * conj (b z)) μ, innerSL_apply, ← integral_conj]
    simp [mul_comm]
  rw [← integral_congr_ae (.of_forall fun z ↦ hB z v w),
    integral_form_eq_mul_innerSL B hB_int hB_inv, hBe, mul_comm]

/-- A coefficient of the model is square integrable, with `L²` norm `‖j a‖ * ‖j v‖`, where `j` is
the embedding into the completion: the relation computes its squared norm. -/
private theorem memLp_innerSL_heisenbergRep (v a : ReproducingModel β μ e) :
    MemLp (fun z ↦ innerSL v (heisenbergRep z a)) 2 μ ∧
      eLpNorm (fun z ↦ innerSL v (heisenbergRep z a)) 2 μ =
        ENNReal.ofReal (‖toHilbertCompletion a‖ * ‖toHilbertCompletion v‖) := by
  have hc : MemLp (fun z ↦ innerSL v (heisenbergRep z a)) 2 μ := by
    refine (memLp_two_iff_integrable_sq_norm (by fun_prop)).2 ?_
    simpa only [RCLike.mul_conj, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
      RCLike.re_to_complex, Complex.ofReal_re] using
      (integrable_innerSL_heisenbergRep_mul_conj v a v a).re
  have h := integral_innerSL_heisenbergRep_mul_conj v a v a
  rw [← inner_toHilbertCompletion (hB := (conj_innerSL · ·)) (hpos := re_innerSL_self_pos) v v,
    ← inner_toHilbertCompletion (hB := (conj_innerSL · ·)) (hpos := re_innerSL_self_pos) a a,
    inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  simp only [RCLike.mul_conj, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
    integral_complex_ofReal, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_inj] at h
  refine ⟨hc, ?_⟩
  rw [hc.eLpNorm_two_eq_ofReal_sqrt_integral, h, ← mul_pow, Real.sqrt_sq (by positivity), mul_comm]

/-! ### The orthogonality relation on the completion -/

/-- A coefficient `z ↦ ⟪ϱ_ℋ z g, f⟫` of the completion is square integrable, with `L²` norm at
most `‖g‖ * ‖f‖`. -/
private theorem memLp_inner_hilbertHeisenbergRep (g f : HilbertCompletion β μ e) :
    MemLp (fun z ↦ ⟪hilbertHeisenbergRep β μ e z g, f⟫_ℂ) 2 μ ∧
      eLpNorm (fun z ↦ ⟪hilbertHeisenbergRep β μ e z g, f⟫_ℂ) 2 μ ≤
        ENNReal.ofReal (‖g‖ * ‖f‖) := by
  have hc : Continuous fun z ↦ ⟪hilbertHeisenbergRep β μ e z g, f⟫_ℂ := by fun_prop
  suffices h : eLpNorm (fun z ↦ ⟪hilbertHeisenbergRep β μ e z g, f⟫_ℂ) 2 μ ≤
      ENNReal.ofReal (‖g‖ * ‖f‖) from
    ⟨(memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (h.trans_lt ENNReal.ofReal_lt_top), h⟩
  -- Approximate `g` and `f` by vectors `j (a n)`, `j (v n)` of the model; the coefficients converge
  -- pointwise, so Fatou's lemma bounds the `L²` norm by the limit of theirs.
  obtain ⟨u, hu, hug⟩ := mem_closure_iff_seq_limit.1 (denseRange_toHilbertCompletion g)
  obtain ⟨w, hw, hwf⟩ := mem_closure_iff_seq_limit.1 (denseRange_toHilbertCompletion f)
  choose a ha using hu
  choose v hv using hw
  have hn (n : ℕ) : eLpNorm (fun z ↦ ⟪hilbertHeisenbergRep β μ e z (u n), w n⟫_ℂ) 2 μ =
      ENNReal.ofReal (‖u n‖ * ‖w n‖) := by
    rw [← ha n, ← hv n, ← (memLp_innerSL_heisenbergRep (v n) (a n)).2]
    refine eLpNorm_congr_norm_ae (by fun_prop) (by fun_prop) (.of_forall fun z ↦ ?_)
    rw [hilbertHeisenbergRep_toHilbertCompletion, inner_toHilbertCompletion, ← conj_innerSL,
      RCLike.norm_conj]
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun n ↦ (show Continuous fun z ↦
      ⟪hilbertHeisenbergRep β μ e z (u n), w n⟫_ℂ by fun_prop).aestronglyMeasurable) _
    hc.aestronglyMeasurable (.of_forall fun z ↦ ?_)).trans ?_
  · exact (((hilbertHeisenbergRep β μ e z).continuous.tendsto g).comp hug).inner hwf
  · simp_rw [hn]
    exact (ENNReal.tendsto_ofReal (hug.norm.mul hwf.norm)).liminf_eq.le

/-- The coefficients of the completion, as a bounded sesquilinear map into `L²(W, μ)`:
`coeffL2 g f` is the class of `z ↦ ⟪ϱ_ℋ z g, f⟫`, which is square integrable for a translation
invariant measure `μ` on the locally compact group `W`. -/
def coeffL2 : HilbertCompletion β μ e →L⋆[ℂ] HilbertCompletion β μ e →L[ℂ] Lp ℂ 2 μ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ)
      (fun g f ↦ (memLp_inner_hilbertHeisenbergRep g f).1.toLp _)
      (fun g₁ g₂ f ↦ by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (.of_forall fun z ↦ by simp [inner_add_left]))
      (fun c g f ↦ by
        rw [← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (.of_forall fun z ↦ by simp [inner_smul_left]))
      (fun g f₁ f₂ ↦ by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (.of_forall fun z ↦ by simp [inner_add_right]))
      (fun c g f ↦ by
        rw [← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (.of_forall fun z ↦ by simp [inner_smul_right])))
    1 fun g f ↦ by
      rw [one_mul, LinearMap.mk₂'ₛₗ_apply, Lp.norm_toLp]
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) (memLp_inner_hilbertHeisenbergRep g f).2

/-- `coeffL2 g f` is almost everywhere the coefficient `z ↦ ⟪ϱ_ℋ z g, f⟫`. -/
theorem coeFn_coeffL2 (g f : HilbertCompletion β μ e) :
    coeffL2 g f =ᵐ[μ] fun z ↦ ⟪hilbertHeisenbergRep β μ e z g, f⟫_ℂ := by
  simpa [coeffL2] using MemLp.coeFn_toLp _

/-- The integrand of the orthogonality relation is almost everywhere the pointwise inner product
of two coefficients in `L²(W, μ)`. -/
private theorem inner_coeFn_coeffL2_ae (f₁ f₂ f₃ f₄ : HilbertCompletion β μ e) :
    (fun z ↦ ⟪coeffL2 f₂ f₁ z, coeffL2 f₄ f₃ z⟫_ℂ) =ᵐ[μ] fun z ↦
      ⟪f₁, hilbertHeisenbergRep β μ e z f₂⟫_ℂ * conj ⟪f₃, hilbertHeisenbergRep β μ e z f₄⟫_ℂ := by
  filter_upwards [coeFn_coeffL2 f₂ f₁, coeFn_coeffL2 f₄ f₃] with z h₁ h₃
  rw [h₁, h₃, RCLike.inner_apply, inner_conj_symm, inner_conj_symm, mul_comm]

/-- **Integrability in the orthogonality relation on the completion**: for a translation invariant
measure `μ` on the locally compact group `W`, `z ↦ ⟪f₁, ϱ_ℋ z f₂⟫ * conj ⟪f₃, ϱ_ℋ z f₄⟫` is
integrable for all vectors `f₁`, `f₂`, `f₃`, `f₄` of the completion. -/
theorem integrable_inner_hilbertHeisenbergRep_mul_conj (f₁ f₂ f₃ f₄ : HilbertCompletion β μ e) :
    Integrable (fun z ↦ ⟪f₁, hilbertHeisenbergRep β μ e z f₂⟫_ℂ *
      conj ⟪f₃, hilbertHeisenbergRep β μ e z f₄⟫_ℂ) μ :=
  (L2.integrable_inner _ _).congr (inner_coeFn_coeffL2_ae f₁ f₂ f₃ f₄)

/-- The integral in the orthogonality relation is the inner product in `L²(W, μ)` of two
coefficients. -/
private theorem inner_coeffL2_eq_integral (f₁ f₂ f₃ f₄ : HilbertCompletion β μ e) :
    ⟪coeffL2 f₂ f₁, coeffL2 f₄ f₃⟫_ℂ = ∫ z, ⟪f₁, hilbertHeisenbergRep β μ e z f₂⟫_ℂ *
      conj ⟪f₃, hilbertHeisenbergRep β μ e z f₄⟫_ℂ ∂μ := by
  rw [L2.inner_def]
  exact integral_congr_ae (inner_coeFn_coeffL2_ae f₁ f₂ f₃ f₄)

/-- **The orthogonality relation on the completion**: for a translation invariant measure `μ` on
the locally compact group `W` and vectors `f₁`, `f₂`, `f₃`, `f₄` of the completion,
`∫ ⟪f₁, ϱ_ℋ z f₂⟫ * conj ⟪f₃, ϱ_ℋ z f₄⟫ dμ(z) = ⟪f₁, f₃⟫ * conj ⟪f₂, f₄⟫`. -/
theorem integral_inner_hilbertHeisenbergRep_mul_conj (f₁ f₂ f₃ f₄ : HilbertCompletion β μ e) :
    ∫ z, ⟪f₁, hilbertHeisenbergRep β μ e z f₂⟫_ℂ *
      conj ⟪f₃, hilbertHeisenbergRep β μ e z f₄⟫_ℂ ∂μ = ⟪f₁, f₃⟫_ℂ * conj ⟪f₂, f₄⟫_ℂ := by
  -- Both sides are continuous in each vector, and they agree on the model.
  rw [← inner_coeffL2_eq_integral]
  refine denseRange_toHilbertCompletion.induction_on f₁
    (isClosed_eq (by fun_prop) (by fun_prop)) fun v ↦ ?_
  refine denseRange_toHilbertCompletion.induction_on f₂
    (isClosed_eq (by fun_prop) (by fun_prop)) fun a ↦ ?_
  refine denseRange_toHilbertCompletion.induction_on f₃
    (isClosed_eq (by fun_prop) (by fun_prop)) fun w ↦ ?_
  refine denseRange_toHilbertCompletion.induction_on f₄
    (isClosed_eq (by fun_prop) (by fun_prop)) fun b ↦ ?_
  rw [inner_coeffL2_eq_integral]
  simp only [hilbertHeisenbergRep_toHilbertCompletion, inner_toHilbertCompletion]
  exact integral_innerSL_heisenbergRep_mul_conj v a w b

/-- The orthogonality relation as an identity of inner products in `L²(W, μ)`: for a translation
invariant measure `μ` on the locally compact group `W` and vectors `g₁`, `f₁`, `g₂`, `f₂` of the
completion, `⟪coeffL2 g₁ f₁, coeffL2 g₂ f₂⟫ = ⟪f₁, f₂⟫ * conj ⟪g₁, g₂⟫`. -/
theorem inner_coeffL2 (g₁ f₁ g₂ f₂ : HilbertCompletion β μ e) :
    ⟪coeffL2 g₁ f₁, coeffL2 g₂ f₂⟫_ℂ = ⟪f₁, f₂⟫_ℂ * conj ⟪g₁, g₂⟫_ℂ := by
  rw [inner_coeffL2_eq_integral, integral_inner_hilbertHeisenbergRep_mul_conj]

/-- For a translation invariant measure `μ` on the locally compact group `W`, the coefficient
`coeffL2 g f` of two vectors of the completion has `L²` norm `‖g‖ * ‖f‖`: the orthogonality
relation computes its square. -/
@[simp]
theorem norm_coeffL2 (g f : HilbertCompletion β μ e) : ‖coeffL2 g f‖ = ‖g‖ * ‖f‖ := by
  have h := inner_coeffL2 g f g f
  simp only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, Complex.conj_ofReal,
    ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_inj] at h
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), h, mul_pow, mul_comm]

end ReproducingModel

/-! ### Representations with a vacuum vector -/

namespace HeisenbergDatum.Representation

open ReproducingModel

variable [LocallyCompactSpace W] [μ.IsAddLeftInvariant]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (ϱ : β.Representation H) {ξ : H} (hξ : ∀ y, ⟪ξ, ϱ y ξ⟫_ℂ = e y)
  (hϱ : ∀ A : H →L[ℂ] H, (∀ y, Commute A (ϱ y)) → ∃ c : ℂ, A = c • 1)
include hξ hϱ

/-- **Integrability in the orthogonality relation**: for a translation invariant measure `μ` on
the locally compact group `W` and a representation `ϱ` of `β` on a complex Hilbert space with a
vacuum vector `ξ` (`⟪ξ, ϱ y ξ⟫ = e y`) whose commutant consists of scalars,
`z ↦ ⟪φ₁, ϱ z φ₂⟫ * conj ⟪φ₃, ϱ z φ₄⟫` is integrable. -/
theorem integrable_inner_apply_mul_conj (φ₁ φ₂ φ₃ φ₄ : H) :
    Integrable (fun z ↦ ⟪φ₁, ϱ z φ₂⟫_ℂ * conj ⟪φ₃, ϱ z φ₄⟫_ℂ) μ := by
  -- The coefficients of `ϱ` are those of the completion at the images under `V⁻¹`, where `V` is
  -- the vacuum equivalence.
  simpa only [hilbertHeisenbergRep_vacuumEquiv_symm, LinearIsometryEquiv.inner_map_map] using
    integrable_inner_hilbertHeisenbergRep_mul_conj ((ϱ.vacuumEquiv μ hξ hϱ).symm φ₁)
      ((ϱ.vacuumEquiv μ hξ hϱ).symm φ₂) ((ϱ.vacuumEquiv μ hξ hϱ).symm φ₃)
      ((ϱ.vacuumEquiv μ hξ hϱ).symm φ₄)

/-- **The orthogonality relation**: for a translation invariant measure `μ` on the locally compact
group `W` and a representation `ϱ` of `β` on a complex Hilbert space with a vacuum vector `ξ`
(`⟪ξ, ϱ y ξ⟫ = e y`) whose commutant consists of scalars,
`∫ ⟪φ₁, ϱ z φ₂⟫ * conj ⟪φ₃, ϱ z φ₄⟫ dμ(z) = ⟪φ₁, φ₃⟫ * conj ⟪φ₂, φ₄⟫`. -/
theorem integral_inner_apply_mul_conj (φ₁ φ₂ φ₃ φ₄ : H) :
    ∫ z, ⟪φ₁, ϱ z φ₂⟫_ℂ * conj ⟪φ₃, ϱ z φ₄⟫_ℂ ∂μ = ⟪φ₁, φ₃⟫_ℂ * conj ⟪φ₂, φ₄⟫_ℂ := by
  simpa only [hilbertHeisenbergRep_vacuumEquiv_symm, LinearIsometryEquiv.inner_map_map] using
    integral_inner_hilbertHeisenbergRep_mul_conj ((ϱ.vacuumEquiv μ hξ hϱ).symm φ₁)
      ((ϱ.vacuumEquiv μ hξ hϱ).symm φ₂) ((ϱ.vacuumEquiv μ hξ hϱ).symm φ₃)
      ((ϱ.vacuumEquiv μ hξ hϱ).symm φ₄)

end HeisenbergDatum.Representation

end TauCeti
