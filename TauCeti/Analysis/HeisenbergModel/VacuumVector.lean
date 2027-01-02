/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Integrated
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.HeisenbergModel.Unitary
import TauCeti.Analysis.InnerProductSpace.InvariantSubspace

/-!
# Vacuum vectors of a representation of a Heisenberg datum

Let `e` be a vacuum for a Heisenberg datum `β` and a measure `μ` on `W`, and `ϱ` a representation
of `β` on a complex Hilbert space. The reproducing model `M(β, e)` acts by the integrated action
`(v, f) ↦ ∫ v y • ϱ y f dμ(y)`, and `P f = ∫ e y • ϱ y f dμ(y)` is the integrated action of the
vacuum vector (`TauCeti.Analysis.HeisenbergModel.Integrated` gives `P * P = P` and
`P * ϱ y * P = e y • P` for translation invariant `μ`).

Let `ξ` be a *vacuum vector*: `⟪ξ, ϱ y ξ⟫ = e y` for every `y`. Then, for any measure `μ`, the
coefficient map `φ ↦ (x ↦ ⟪ϱ x ξ, φ⟫)` is a left inverse of the map `V v = ∫ v ϱ ξ`,
which turns the form `⟨·, ·⟩` of the model into the inner product and sends the vacuum vector to
`P ξ = ξ`. If `μ` is invariant under negation, `P` is self-adjoint. A translation invariant `μ`
that carries a vacuum is invariant under negation
(`TauCeti.HeisenbergDatum.IsVacuum.isNegInvariant`); for such `μ` the vacuum vectors are exactly
the unit vectors fixed by `P`, and, if every bounded operator commuting with all `ϱ y` is a
scalar, any two vectors fixed by `P` are linearly dependent.
In that case two vacuum vectors differ by a factor of modulus one.

## Main results

* `TauCeti.HeisenbergDatum.Representation.inner_integrated_left`: for any `μ`,
  `⟪∫ v ϱ f, g⟫ = ∫ conj (v y) * ⟪ϱ y f, g⟫ dμ(y)`.
* `TauCeti.HeisenbergDatum.Representation.inner_apply_integrated`,
  `TauCeti.HeisenbergDatum.Representation.inner_integrated_eq_innerSL`,
  `TauCeti.HeisenbergDatum.Representation.integrated_vacuum_apply_of_inner_apply`: for a vacuum
  vector `ξ` and any `μ`, `⟪ϱ x ξ, ∫ v ϱ ξ⟫ = v x`, `⟪∫ v ϱ ξ, ∫ w ϱ ξ⟫ = ⟨v, w⟩` and `P ξ = ξ`.
* `TauCeti.HeisenbergDatum.Representation.norm_eq_one_of_inner_apply`: for any `μ`, a vacuum
  vector is a unit vector.
* `TauCeti.HeisenbergDatum.Representation.isSelfAdjoint_integrated_vacuum`: for `μ` invariant
  under negation, `P` is self-adjoint, as `e` is real and even and the adjoint of `ϱ y` is
  `ϱ (-y)` (`TauCeti.HeisenbergDatum.Representation.adjoint_apply`).
* `TauCeti.HeisenbergDatum.Representation.inner_apply_eq_mul_inner`: for `μ` invariant under
  translations, vectors `a`, `b` fixed by `P` satisfy `⟪a, ϱ y b⟫ = e y * ⟪a, b⟫`.
* `TauCeti.HeisenbergDatum.Representation.inner_apply_eq_iff`: for `μ` invariant under
  translations, `⟪ξ, ϱ y ξ⟫ = e y` for every `y` if and only if `‖ξ‖ = 1` and
  `P ξ = ξ`.
* `TauCeti.HeisenbergDatum.Representation.integral_inner_apply_mul_kernel`: for `μ` invariant under
  translations, a vacuum vector `ξ` and any vector `φ`, the coefficient `y ↦ ⟪ϱ y ξ, φ⟫` is
  reproduced by the kernel `β y x * e (x - y)` at every point `x`.
* `TauCeti.HeisenbergDatum.Representation.exists_eq_smul_of_integrated_vacuum`: for `μ` invariant
  under translations, if the commutant of `ϱ` consists of scalars, every vector
  fixed by `P` is a multiple of any nonzero one.
* `TauCeti.HeisenbergDatum.Representation.exists_norm_eq_one_and_eq_smul_of_inner_apply`: for
  `μ` invariant under translations, if the commutant of `ϱ` consists of scalars, two vacuum vectors
  differ by a factor of modulus one.

## References

* The reproducing model, its Heisenberg operators, the integrated action and superposition are
  those of `TauCeti.Analysis.HeisenbergModel.Model`; the composition law of the integrated action
  is in `TauCeti.Analysis.HeisenbergModel.Integrated`.
-/

public noncomputable section

open MeasureTheory ContinuousLinearMap
open scoped ComplexConjugate InnerProductSpace

namespace TauCeti.HeisenbergDatum.Representation

open ReproducingModel (vacuum vacuum_apply)

variable {W : Type*} [AddCommGroup W] [TopologicalSpace W] {β : HeisenbergDatum W}
  [MeasurableSpace W] [IsTopologicalAddGroup W] [BorelSpace W] [SecondCountableTopology W]
  {μ : Measure W} {e : W → ℂ} [he : β.IsVacuum μ e]

/-! ### Vacuum vectors on a Hilbert space -/

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (ϱ : β.Representation H) {ξ : H}

/-- The integrated action in the left slot of the inner product, for any measure `μ`:
`⟪∫ v y • ϱ y f dμ(y), g⟫ = ∫ conj (v y) * ⟪ϱ y f, g⟫ dμ(y)`. -/
theorem inner_integrated_left (v : ReproducingModel β μ e) (f g : H) :
    ⟪ϱ.integrated μ e v f, g⟫_ℂ = ∫ y, conj (v y) * ⟪ϱ y f, g⟫_ℂ ∂μ := by
  rw [← inner_conj_symm, ← innerSL_apply_apply ℂ, map_integrated, ← integral_conj]
  simp

/-- For any element `v` of the reproducing model, the matrix coefficients of the conjugates
of its integrated action are Fourier integrals for the commutator characters. -/
theorem inner_apply_integrated_apply (v : ReproducingModel β μ e) (x : W) (f g : H) :
    ⟪ϱ x f, ϱ.integrated μ e v (ϱ x g)⟫_ℂ =
      ∫ y, v y * ⟪f, ϱ y g⟫_ℂ * β y x ^ 2 ∂μ := by
  rw [← innerSL_apply_apply ℂ, map_integrated]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  beta_reduce
  rw [innerSL_apply_apply, ϱ.apply_apply_comm y x, inner_smul_right,
    ϱ.inner_apply_apply, smul_eq_mul]
  ring

/-- For a vacuum vector `ξ` (`⟪ξ, ϱ y ξ⟫ = e y` for every `y`) and any measure `μ`, the
coefficient map `φ ↦ (x ↦ ⟪ϱ x ξ, φ⟫)` is a left inverse of the map `v ↦ ∫ v y • ϱ y ξ dμ(y)`:
`⟪ϱ x ξ, ∫ v y • ϱ y ξ dμ(y)⟫ = v x`. -/
theorem inner_apply_integrated (hξ : ∀ y, ⟪ξ, ϱ y ξ⟫_ℂ = e y) (v : ReproducingModel β μ e)
    (x : W) : ⟪ϱ x ξ, ϱ.integrated μ e v ξ⟫_ℂ = v x := by
  -- `⟪ϱ x ξ, ϱ y ξ⟫ = ⟪ξ, ϱ (-x) (ϱ y ξ)⟫ = β y x * e (x - y)`: the reproducing kernel.
  have h_point (y : W) : ⟪ϱ x ξ, ϱ y ξ⟫_ℂ = β y x * e (x - y) := by
    have h_neg : e (-x + y) = e (x - y) := by rw [neg_add_eq_sub, ← neg_sub, he.apply_neg]
    rw [← ϱ.inner_apply_apply (-x)]
    simp [apply_apply, inner_smul_right, hξ, h_neg]
  rw [← innerSL_apply_apply ℂ, map_integrated, ← v.integral_mul_kernel x]
  simp [h_point]

/-- For a vacuum vector `ξ` and any measure `μ`, the map `v ↦ ∫ v y • ϱ y ξ dμ(y)` from the model
turns the form `⟨·, ·⟩` of the model into the inner product. -/
theorem inner_integrated_eq_innerSL (hξ : ∀ y, ⟪ξ, ϱ y ξ⟫_ℂ = e y)
    (v w : ReproducingModel β μ e) :
    ⟪ϱ.integrated μ e v ξ, ϱ.integrated μ e w ξ⟫_ℂ = ReproducingModel.innerSL v w := by
  -- Pair `∫ v ϱ ξ` with `∫ w ϱ ξ` through the coefficients `⟪ϱ y ξ, ∫ w ϱ ξ⟫ = w y`.
  simp [inner_integrated_left, ReproducingModel.innerSL_apply, ϱ.inner_apply_integrated hξ]

/-- A vacuum vector `ξ` is fixed by the integrated action `P f = ∫ e y • ϱ y f dμ(y)` of the vacuum
vector. -/
theorem integrated_vacuum_apply_of_inner_apply (hξ : ∀ y, ⟪ξ, ϱ y ξ⟫_ℂ = e y) :
    ϱ.integrated μ e (vacuum : ReproducingModel β μ e) ξ = ξ := by
  -- `⟪ξ, ξ⟫`, `⟪ξ, P ξ⟫`, `⟪P ξ, ξ⟫` and `⟪P ξ, P ξ⟫ = ⟨e, e⟩` are all `1`.
  have h0 : ⟪ξ, ξ⟫_ℂ = 1 := by simpa [he.apply_zero] using hξ 0
  have hξP : ⟪ξ, ϱ.integrated μ e (vacuum : ReproducingModel β μ e) ξ⟫_ℂ = 1 := by
    simpa [he.apply_zero] using ϱ.inner_apply_integrated hξ (vacuum : ReproducingModel β μ e) 0
  have hPξ : ⟪ϱ.integrated μ e (vacuum : ReproducingModel β μ e) ξ, ξ⟫_ℂ = 1 := by
    rw [← inner_conj_symm, hξP, map_one]
  have hPP := ϱ.inner_integrated_eq_innerSL hξ (vacuum : ReproducingModel β μ e) vacuum
  rw [ReproducingModel.innerSL_self] at hPP
  simp only [vacuum_apply, he.integral_norm_sq_eq_one, Complex.ofReal_one] at hPP
  refine sub_eq_zero.1 (inner_self_eq_zero (𝕜 := ℂ).1 ?_)
  simp only [inner_sub_left, inner_sub_right, hPP, hPξ, hξP, h0]
  norm_num

omit [IsTopologicalAddGroup W] [BorelSpace W] [SecondCountableTopology W] [CompleteSpace H] in
variable (μ) in
include μ in
/-- A vacuum vector `ξ` (`⟪ξ, ϱ y ξ⟫ = e y` for every `y`) for a vacuum `e` of `β` and any measure
`μ` is a unit vector, as `‖ξ‖ ^ 2 = ⟪ξ, ϱ 0 ξ⟫ = e 0 = 1`. -/
theorem norm_eq_one_of_inner_apply (hξ : ∀ y, ⟪ξ, ϱ y ξ⟫_ℂ = e y) : ‖ξ‖ = 1 := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ)]
  simpa [he.apply_zero] using congrArg (Real.sqrt ∘ Complex.re) (hξ 0)

/-! ### Vacuum vectors for a translation invariant measure -/

/-- For a measure `μ` invariant under negation, the integrated action
`P f = ∫ e y • ϱ y f dμ(y)` of the vacuum vector on a Hilbert space is self-adjoint. -/
theorem isSelfAdjoint_integrated_vacuum [μ.IsNegInvariant] :
    IsSelfAdjoint (ϱ.integrated μ e (vacuum : ReproducingModel β μ e)) := by
  refine isSelfAdjoint_iff_isSymmetric.2 fun f g ↦ ?_
  -- Both sides are integrals against `e`; substitute `y ↦ -y` on the left, as `e` is real and
  -- even and `ϱ (-y)` is the adjoint of `ϱ y`.
  have hP : ⟪f, ϱ.integrated μ e (vacuum : ReproducingModel β μ e) g⟫_ℂ =
      ∫ y, e y * ⟪f, ϱ y g⟫_ℂ ∂μ := by
    simpa using ϱ.map_integrated (innerSL ℂ f) (vacuum : ReproducingModel β μ e) g
  simp only [coe_coe]
  rw [inner_integrated_left, hP, ← integral_neg_eq_self]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  simp [vacuum_apply, he.apply_neg, he.conj_apply, ← adjoint_apply, adjoint_inner_left]

variable [μ.IsAddLeftInvariant]

/-- For a measure `μ` invariant under translations, vectors `a`, `b` fixed by the
integrated action `P` of the vacuum vector satisfy `⟪a, ϱ y b⟫ = e y * ⟪a, b⟫`. -/
theorem inner_apply_eq_mul_inner {a b : H}
    (ha : ϱ.integrated μ e (vacuum : ReproducingModel β μ e) a = a)
    (hb : ϱ.integrated μ e (vacuum : ReproducingModel β μ e) b = b) (y : W) :
    ⟪a, ϱ y b⟫_ℂ = e y * ⟪a, b⟫_ℂ := by
  have := he.isNegInvariant
  have h := congr($(ϱ.integrated_vacuum_mul_mul_integrated_vacuum (μ := μ) (e := e) y) b)
  simp only [mul_apply_eq_comp, smul_apply, hb] at h
  have hsymm := (ϱ.isSelfAdjoint_integrated_vacuum (μ := μ) (e := e)).isSymmetric a (ϱ y b)
  rw [coe_coe, ha] at hsymm
  rw [hsymm, h, inner_smul_right]

/-- For a measure `μ` invariant under translations, a vector `ξ` is a vacuum vector
(`⟪ξ, ϱ y ξ⟫ = e y` for every `y`) exactly when it is a unit vector fixed by the integrated action
`P f = ∫ e y • ϱ y f dμ(y)` of the vacuum vector. -/
theorem inner_apply_eq_iff :
    (∀ y, ⟪ξ, ϱ y ξ⟫_ℂ = e y) ↔
      ‖ξ‖ = 1 ∧ ϱ.integrated μ e (vacuum : ReproducingModel β μ e) ξ = ξ := by
  refine ⟨fun h ↦ ⟨?_, ϱ.integrated_vacuum_apply_of_inner_apply h⟩, fun ⟨h1, hP⟩ y ↦ ?_⟩
  · exact ϱ.norm_eq_one_of_inner_apply μ h
  · rw [ϱ.inner_apply_eq_mul_inner hP hP, inner_self_eq_norm_sq_to_K, h1]
    simp

/-- **The reproducing identity for coefficients of a vacuum vector**: for a measure `μ` invariant
under translations, a vacuum vector `ξ` (`⟪ξ, ϱ y ξ⟫ = e y` for every `y`) and any vector `φ`, the
coefficient `y ↦ ⟪ϱ y ξ, φ⟫` is reproduced by the kernel of the vacuum at every point:
`∫ ⟪ϱ y ξ, φ⟫ * (β y x * e (x - y)) dμ(y) = ⟪ϱ x ξ, φ⟫`. -/
theorem integral_inner_apply_mul_kernel (hξ : ∀ y, ⟪ξ, ϱ y ξ⟫_ℂ = e y) (φ : H) (x : W) :
    ∫ y, ⟪ϱ y ξ, φ⟫_ℂ * (β y x * e (x - y)) ∂μ = ⟪ϱ x ξ, φ⟫_ℂ := by
  -- The kernel is `conj ((ϱ x e) y)`, so the integral is `⟪∫ (ϱ x e) y • ϱ y ξ dμ(y), φ⟫`, and
  -- `∫ (ϱ x e) y • ϱ y ξ dμ(y) = ϱ x (P ξ) = ϱ x ξ`.
  have h_kernel (y : W) : β y x * e (x - y) =
      conj (ReproducingModel.heisenbergRep x (vacuum : ReproducingModel β μ e) y) := by
    rw [ReproducingModel.heisenbergRep_apply, vacuum_apply, map_mul, β.conj_apply, he.conj_apply,
      ← neg_sub, he.apply_neg]
  simp_rw [h_kernel, mul_comm _ (conj _), ← inner_integrated_left, integrated_heisenbergRep,
    ϱ.integrated_vacuum_apply_of_inner_apply hξ]

/-- For a measure `μ` invariant under translations: if every bounded operator that
commutes with all `ϱ y` is a scalar, then any vector fixed by the integrated action
`P f = ∫ e y • ϱ y f dμ(y)` of the vacuum vector is a multiple of any nonzero vector fixed by `P`;
the range of `P` has dimension at most one. -/
theorem exists_eq_smul_of_integrated_vacuum
    (hϱ : ∀ A : H →L[ℂ] H, (∀ y, Commute A (ϱ y)) → ∃ c : ℂ, A = c • 1) {ξ' : H}
    (hξ : ϱ.integrated μ e (vacuum : ReproducingModel β μ e) ξ = ξ)
    (hξ' : ϱ.integrated μ e (vacuum : ReproducingModel β μ e) ξ' = ξ') (hξ'0 : ξ' ≠ 0) :
    ∃ c : ℂ, ξ = c • ξ' := by
  -- The projection onto the closed span `K` of the `ϱ y ξ'` commutes with `ϱ`, so it is `1`.
  set K := (Submodule.span ℂ (Set.range fun y ↦ ϱ y ξ')).topologicalClosure
  have hcomm (y : W) : Commute K.starProjection (ϱ y) :=
    Submodule.isReducing_coe_iff_commute_starProjection.1
      (isReducing_iff_mem_invtSubmodule_adjoint.2
        ⟨topologicalClosure_span_mem_invtSubmodule ϱ ξ' y,
          by simpa using topologicalClosure_span_mem_invtSubmodule ϱ ξ' (-y)⟩)
  obtain ⟨c, hc⟩ := hϱ _ hcomm
  have hξ'K : ξ' ∈ K :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨0, ϱ.zero_apply ξ'⟩)
  have hc1 : c = 1 := by
    have h : ξ' = c • ξ' := by
      simpa [Submodule.starProjection_eq_self_iff.2 hξ'K] using congr($hc ξ')
    exact smul_left_injective ℂ hξ'0 (h.symm.trans (one_smul ℂ ξ').symm)
  -- The residual `η = ξ - a • ξ'` of the projection onto `ℂ ∙ ξ'` lies in `K`, is fixed by `P`
  -- and is orthogonal to `ξ'`, hence to every `ϱ y ξ'` and to `K`; so `η = 0`.
  obtain ⟨_, hw, hηξ'⟩ := Submodule.HasOrthogonalProjection.exists_orthogonal (K := ℂ ∙ ξ') ξ
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hw
  refine ⟨a, sub_eq_zero.1 (inner_self_eq_zero (𝕜 := ℂ).1 ?_)⟩
  set η := ξ - a • ξ'
  have hηK : η ∈ K := by
    rw [← Submodule.starProjection_eq_self_iff, hc, hc1]
    simp
  have hη : ϱ.integrated μ e (vacuum : ReproducingModel β μ e) η = η := by
    simp [η, hξ, hξ']
  have hηperp : η ∈ Kᗮ := by
    rw [Submodule.orthogonal_closure]
    refine (Submodule.isOrtho_span.2 ?_ : Submodule.span ℂ {η} ⟂ _)
      (Submodule.mem_span_singleton_self η)
    rintro _ rfl _ ⟨y, rfl⟩
    rw [ϱ.inner_apply_eq_mul_inner hη hξ',
      Submodule.mem_orthogonal_singleton_iff_inner_left.1 hηξ', mul_zero]
  exact Submodule.inner_right_of_mem_orthogonal hηK hηperp

variable (μ) in
include μ in
/-- **Uniqueness of the vacuum vector**: for a measure `μ` invariant under translations that
carries the vacuum `e`, if every bounded operator that commutes with all `ϱ y` is a scalar, then two
vacuum vectors `ξ`, `ξ'` (`⟪ξ, ϱ y ξ⟫ = e y` and `⟪ξ', ϱ y ξ'⟫ = e y` for every `y`) satisfy
`ξ = c • ξ'` for some `c` of modulus one. -/
theorem exists_norm_eq_one_and_eq_smul_of_inner_apply
    (hϱ : ∀ A : H →L[ℂ] H, (∀ y, Commute A (ϱ y)) → ∃ c : ℂ, A = c • 1) {ξ' : H}
    (hξ : ∀ y, ⟪ξ, ϱ y ξ⟫_ℂ = e y) (hξ' : ∀ y, ⟪ξ', ϱ y ξ'⟫_ℂ = e y) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ξ = c • ξ' := by
  -- Both are fixed by `P`, so `ξ = c • ξ'`; both are unit vectors, so `‖c‖ = 1`.
  have h1 := ϱ.norm_eq_one_of_inner_apply μ hξ'
  obtain ⟨c, hc⟩ := ϱ.exists_eq_smul_of_integrated_vacuum hϱ
    (ϱ.integrated_vacuum_apply_of_inner_apply (μ := μ) hξ)
    (ϱ.integrated_vacuum_apply_of_inner_apply (μ := μ) hξ') (ne_zero_of_norm_ne_zero (by simp [h1]))
  refine ⟨c, ?_, hc⟩
  simpa [hc, norm_smul, h1] using ϱ.norm_eq_one_of_inner_apply μ hξ

end Hilbert

end TauCeti.HeisenbergDatum.Representation
