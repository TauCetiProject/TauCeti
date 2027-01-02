/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.Basic
public import TauCeti.MeasureTheory.Function.Lp.Operator.LpMultiplication
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Operator.Prod
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Normed.Operator.Restrict
import TauCeti.Analysis.Normed.Operator.Surjective
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.StronglyMeasurable.ContinuousOn

/-!
# First-order operators on `Lᵖ` jets

The jet of a section `ξ : ℝ × ℝ → V` of a trivial bundle over a domain of the plane is a map
`ℝ × ℝ → V × V × V` collecting a zeroth-order term and the two first partial derivatives of `ξ`.
A first-order operator with coefficient field `M : ℝ × ℝ → L(V × V × V, W)` acts on jets
pointwise, `f ↦ (z ↦ M z (f z))`. For a measure `μ` on the plane, an exponent `1 ≤ p ≤ ∞` and
`M` essentially bounded for `μ`, this is a bounded operator `Lᵖ(μ, V × V × V) → Lᵖ(μ, W)`
(`TauCeti.jetOperator p`), the operator-valued multiplication operator
`MeasureTheory.Lp.operatorMultiplication p`; otherwise it is `0`, so a coefficient field with a
nonzero operator is essentially bounded (`TauCeti.memLp_of_jetOperator_ne_zero`), as is one whose
operator, restricted to a Sobolev space, has a right inverse into a nontrivial `Lᵖ` space
(`TauCeti.memLp_of_jetOperator_comp_comp_eq_id`), or into any `Lᵖ` space of a `σ`-finite measure
(`TauCeti.memLp_of_jetOperator_comp_comp_eq_id_of_sigmaFinite`). The operators of one field at two
exponents agree on jets that agree almost everywhere (`TauCeti.jetOperator_ae_eq_of_ae_eq`). The
operator is additive in `M` (`TauCeti.jetOperator_add`), negating `M` negates it
(`TauCeti.jetOperator_neg`), and
multiplying `M` by an essentially bounded scalar function multiplies its values pointwise
(`TauCeti.coeFn_jetOperator_smul`). A coefficient field acting on values only and vanishing off a
set `s` gives an operator controlled by the value on `s`
(`TauCeti.norm_jetOperator_apply_le_mul_eLpNorm_restrict`). The constant identity field gives the
identity (`TauCeti.jetOperator_id`), the operators of two coefficient fields compose to that of the
pointwise composite (`TauCeti.jetOperator_comp_jetOperator`), and applying an
essentially bounded field of maps after a first-order operator is the first-order operator of the
composite field (`TauCeti.jetOperator_comp_eq_operatorMultiplication_comp`), so that a right
inverse of the operator of `N` gives one of the operator of `G ∘ N` when `G` has essentially bounded
pointwise right inverses (`TauCeti.jetOperator_comp_comp_operatorMultiplication_eq_id`), the
operators of `N` and `G ∘ N` have the same kernel when `G` is injective almost everywhere
(`TauCeti.ker_jetOperator_comp_comp`), and when `G` has essentially bounded pointwise
two-sided inverses they have the same index (`TauCeti.index_jetOperator_comp_comp`) and the second
is Fredholm when the first is (`TauCeti.isFredholm_jetOperator_comp_comp`). It depends
Lipschitz-continuously on `M` in `L^∞` (`TauCeti.norm_jetOperator_sub_le`): a measurable change
of `M` bounded by `B` almost everywhere moves the operator by at most `B`, even when `M` is not
essentially bounded (`TauCeti.norm_jetOperator_sub_le_of_ae_norm_sub_le`), and a change of `M`
bounded by `δ` on a measurable set moves the part of the image on that set by at most `δ` times
the part of the jet there (`TauCeti.norm_indicatorMultiplication_jetOperator_sub_le`). So the
operators of two fields that agree off a measurable set and are within `δ` of each other on it
differ by at most `δ` times the part of the jet on that set
(`TauCeti.norm_jetOperator_sub_le_indicatorMultiplication`). Hence the operator depends
continuously along families of coefficient fields continuous in `L^∞`
(`TauCeti.continuousOn_jetOperator`), and a bounded right inverse of the operator of `M` on a space
of jets survives every change of `M` that is small in `L^∞` compared with its norm
(`TauCeti.exists_rightInverse_jetOperator_comp_subtypeL_of_norm_sub_le`), as does a bounded right
inverse of the operator stabilized by a fixed map `ι`, `(ξ, σ) ↦ D_M ξ + ι σ`
(`TauCeti.exists_rightInverse_coprod_jetOperator_comp_subtypeL_of_norm_sub_le`). Likewise, on a
complete space of jets an invertible operator stays invertible under such changes, with the
inverse at most doubled
(`TauCeti.isInvertible_jetOperator_add_comp_subtypeL_and_norm_inverse_le`,
`TauCeti.exists_pos_forall_isInvertible_jetOperator_add_comp_subtypeL`).

The operators `∂s + A ∂t + C` with `A, C : V →L[ℝ] V`, such as the linearized Floer operators,
have the coefficient field `(a, b, c) ↦ b + A c + C a` on jets (`TauCeti.firstOrderJetCoeff`),
whose norm is at most `1 + ‖A‖ + ‖C‖` (`TauCeti.norm_firstOrderJetCoeff_le`) and at least `‖A‖`
and `‖C‖` (`TauCeti.norm_le_norm_firstOrderJetCoeff_left`,
`TauCeti.norm_le_norm_firstOrderJetCoeff_right`), which changes by at most
`‖A - A'‖ + ‖C - C'‖` when `A` and `C` are replaced by `A'` and `C'`
(`TauCeti.norm_firstOrderJetCoeff_sub_le`; for `A = A'`,
`TauCeti.norm_firstOrderJetCoeff_sub_firstOrderJetCoeff_le`; conversely `‖A - A'‖` is at most
the change of the field, `TauCeti.norm_sub_le_norm_firstOrderJetCoeff_sub`, and so is `‖C - C'‖`,
`TauCeti.norm_sub_le_norm_firstOrderJetCoeff_sub_right`; this controls
fields rotated by maps `P` built from the leading coefficient,
`TauCeti.norm_sub_le_of_comp_firstOrderJetCoeff`), and which depends
continuously on `A` and `C` (`TauCeti.continuousAt_firstOrderJetCoeff`). For an essentially
bounded `C(z)`, the field of `∂s + A ∂t + C(z)` is in `L^∞`
(`TauCeti.memLp_top_firstOrderJetCoeff`; for `C(s, t) = -λ(s)` with `λ` bounded and measurable,
`TauCeti.memLp_top_firstOrderJetCoeff_neg_smul`). The field `(J, J'(·) b + G)` of a linearized
operator is bounded by `1 + ‖J‖ + ‖J'‖ ‖b‖ + ‖G‖` (`TauCeti.norm_firstOrderJetCoeff_flip_add_le`),
and it changes little when `J`, `J'`, `b` and `G` do
(`TauCeti.norm_firstOrderJetCoeff_flip_add_sub_le`).
Composed with bounded coefficients, continuous on a set
carrying almost all of the measure, along an almost everywhere strongly measurable map, the field
`(J(z, u z), J'(z, u z)(·) b(z) + G'(z, u z))` is in `L^∞` for essentially bounded `b`
(`TauCeti.memLp_top_firstOrderJetCoeff_flip_add`).

The Sobolev spaces on the cylinder (with the strip measure) and on conformally weighted domains
of the plane (with Lebesgue measure restricted to the domain) both realize first-order operators
through this one construction. The Hilbert space theory of these operators (adjoints, Fredholm
estimates) uses `p = 2`. For `2 < p < ∞` the elements of the Sobolev space
`TauCeti.CylinderSobolev.W1p V p` of the cylinder are continuous sections
(`TauCeti.CylinderSobolev.continuousValue`), so nonlinear terms such as `J(u + ξ)` can be evaluated
on them.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Appendix B,
  on Sobolev spaces and first-order elliptic operators.
-/

public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace TauCeti

variable {V W U : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup U] [NormedSpace ℝ U]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

variable (p) in
open scoped Classical in
/-- The first-order operator `f ↦ (z ↦ M z (f z))` on `Lᵖ(μ)` jets, for a coefficient field `M`
essentially bounded for `μ`. On the jet of a section `ξ` it is the first-order operator with
coefficients `M`. If `M` is not essentially bounded for `μ`, it is `0` by convention. -/
def jetOperator (μ : Measure (ℝ × ℝ)) (M : ℝ × ℝ → V × V × V →L[ℝ] W) :
    Lp (V × V × V) p μ →L[ℝ] Lp W p μ :=
  if hM : MemLp M ∞ μ then
    Lp.operatorMultiplication p (hM.toLp M)
  else 0

/-- The first-order operator of a coefficient field that is not essentially bounded is `0`. -/
theorem jetOperator_of_not_memLp {μ : Measure (ℝ × ℝ)} {M : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hM : ¬ MemLp M ∞ μ) : jetOperator p μ M = 0 := by
  simp [jetOperator, hM]

/-- A coefficient field whose first-order operator is nonzero is essentially bounded. -/
theorem memLp_of_jetOperator_ne_zero {μ : Measure (ℝ × ℝ)} {M : ℝ × ℝ → V × V × V →L[ℝ] W}
    (h : jetOperator p μ M ≠ 0) : MemLp M ∞ μ :=
  not_not.1 (mt jetOperator_of_not_memLp h)

/-- A coefficient field is essentially bounded as soon as its first-order operator, restricted
along some `ι`, has a right inverse into a nontrivial `Lᵖ` space: otherwise the operator is `0` by
convention. This applies to every Sobolev realization `(jetOperator p μ M).comp ι` of a
first-order operator that has a right inverse. -/
theorem memLp_of_jetOperator_comp_comp_eq_id {μ : Measure (ℝ × ℝ)}
    {M : ℝ × ℝ → V × V × V →L[ℝ] W} [Nontrivial (Lp W p μ)] {X : Type*} [TopologicalSpace X]
    [AddCommMonoid X] [Module ℝ X] {ι : X →L[ℝ] Lp (V × V × V) p μ} {Q : Lp W p μ →L[ℝ] X}
    (hQ : ((jetOperator p μ M).comp ι).comp Q = ContinuousLinearMap.id ℝ _) : MemLp M ∞ μ := by
  refine memLp_of_jetOperator_ne_zero (p := p) fun h ↦ ?_
  rw [h, ContinuousLinearMap.zero_comp, ContinuousLinearMap.zero_comp] at hQ
  obtain ⟨f, hf⟩ := exists_ne (0 : Lp W p μ)
  exact hf (by simpa using (DFunLike.congr_fun hQ f).symm)

/-- For a `σ`-finite measure, a coefficient field is essentially bounded as soon as its first-order
operator, restricted along some `ι`, has a right inverse. In contrast to
`TauCeti.memLp_of_jetOperator_comp_comp_eq_id`, the `Lᵖ` space may be trivial: then the measure or
the space of values is zero, and every coefficient field is essentially bounded. -/
theorem memLp_of_jetOperator_comp_comp_eq_id_of_sigmaFinite {μ : Measure (ℝ × ℝ)} [SigmaFinite μ]
    {M : ℝ × ℝ → V × V × V →L[ℝ] W} {X : Type*} [TopologicalSpace X] [AddCommMonoid X]
    [Module ℝ X] {ι : X →L[ℝ] Lp (V × V × V) p μ} {Q : Lp W p μ →L[ℝ] X}
    (hQ : ((jetOperator p μ M).comp ι).comp Q = ContinuousLinearMap.id ℝ _) : MemLp M ∞ μ := by
  rcases subsingleton_or_nontrivial W with _ | _
  · rw [Subsingleton.elim M fun _ ↦ 0]
    exact memLp_top_const 0
  rcases eq_or_ne μ 0 with rfl | hμ
  · exact memLp_measure_zero
  obtain ⟨s, hs, -, hs₀, hs'⟩ := Measure.exists_subset_measure_lt_top (μ := μ) .univ
    (Measure.measure_univ_pos.2 hμ)
  obtain ⟨c, hc⟩ := exists_ne (0 : W)
  have : Nontrivial (Lp W p μ) := ⟨indicatorConstLp p hs hs'.ne c, 0, fun h ↦
    (indicatorConstLp_eq_zero_iff.1 h).elim hs₀.ne' hc⟩
  exact memLp_of_jetOperator_comp_comp_eq_id hQ

/-- The first-order operator of an essentially bounded coefficient field is the operator-valued
multiplication operator `MeasureTheory.Lp.operatorMultiplication p` by that field. -/
theorem jetOperator_of_memLp {μ : Measure (ℝ × ℝ)} {M : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hM : MemLp M ∞ μ) : jetOperator p μ M = Lp.operatorMultiplication p (hM.toLp M) := by
  simp [jetOperator, hM]

/-- The first-order operator of an essentially bounded coefficient field acts pointwise on
`Lᵖ` jets. -/
theorem coeFn_jetOperator {μ : Measure (ℝ × ℝ)} {M : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hM : MemLp M ∞ μ) (f : Lp (V × V × V) p μ) :
    jetOperator p μ M f =ᵐ[μ] fun z ↦ M z (f z) := by
  rw [jetOperator_of_memLp hM]
  filter_upwards [Lp.operatorMultiplication_ae (hM.toLp M) f, hM.coeFn_toLp] with z h₁ h₂
  rw [h₁, h₂]

/-- The first-order operator only depends on the class of its coefficient field almost everywhere:
coefficient fields that agree `μ`-almost everywhere have the same first-order operator. -/
theorem jetOperator_congr_ae {μ : Measure (ℝ × ℝ)} {M M' : ℝ × ℝ → V × V × V →L[ℝ] W}
    (h : M =ᵐ[μ] M') : jetOperator p μ M = jetOperator p μ M' := by
  by_cases hM : MemLp M ∞ μ
  · rw [jetOperator_of_memLp hM, jetOperator_of_memLp (hM.ae_eq h),
      MemLp.toLp_congr hM (hM.ae_eq h) h]
  · rw [jetOperator_of_not_memLp hM,
      jetOperator_of_not_memLp fun hM' ↦ hM ((memLp_congr_ae h).2 hM')]

/-- The first-order operators of one coefficient field at two exponents agree almost everywhere on
jets that agree almost everywhere. No bound on the field is needed: if it is not essentially
bounded, both operators are `0`. -/
theorem jetOperator_ae_eq_of_ae_eq {q : ℝ≥0∞} [Fact (1 ≤ q)] {μ : Measure (ℝ × ℝ)}
    (M : ℝ × ℝ → V × V × V →L[ℝ] W) {f : Lp (V × V × V) p μ} {g : Lp (V × V × V) q μ}
    (hfg : f =ᵐ[μ] g) : jetOperator p μ M f =ᵐ[μ] jetOperator q μ M g := by
  by_cases hM : MemLp M ∞ μ
  · filter_upwards [coeFn_jetOperator hM f, coeFn_jetOperator hM g, hfg] with z h₁ h₂ h₃
    rw [h₁, h₂, h₃]
  · rw [jetOperator_of_not_memLp hM, jetOperator_of_not_memLp hM]
    exact (Lp.coeFn_zero W p μ).trans (Lp.coeFn_zero W q μ).symm

/-- The first-order operator is additive in its coefficient field. -/
theorem jetOperator_add {μ : Measure (ℝ × ℝ)} {M N : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hM : MemLp M ∞ μ) (hN : MemLp N ∞ μ) :
    jetOperator p μ (M + N) = jetOperator p μ M + jetOperator p μ N := by
  ext1 f
  refine Lp.ext ?_
  filter_upwards [coeFn_jetOperator (hM.add hN) f, coeFn_jetOperator hM f,
    coeFn_jetOperator hN f, Lp.coeFn_add (jetOperator p μ M f) (jetOperator p μ N f)]
    with z h h₁ h₂ h₃
  rw [add_apply, h₃, Pi.add_apply, h, h₁, h₂, Pi.add_apply, add_apply]

/-- The first-order operator of the negated coefficient field is the negated operator. Both sides
vanish when the coefficient field is not essentially bounded. -/
@[simp]
theorem jetOperator_neg {μ : Measure (ℝ × ℝ)} (M : ℝ × ℝ → V × V × V →L[ℝ] W) :
    jetOperator p μ (-M) = -jetOperator p μ M := by
  by_cases hM : MemLp M ∞ μ
  · ext1 f
    refine Lp.ext ?_
    filter_upwards [coeFn_jetOperator hM.neg f, coeFn_jetOperator hM f,
      Lp.coeFn_neg (jetOperator p μ M f)] with z h₁ h₂ h₃
    rw [neg_apply, h₃, Pi.neg_apply, h₁, h₂, Pi.neg_apply, neg_apply]
  · have hM' : ¬ MemLp (-M) ∞ μ := fun h ↦ hM (by simpa using h.neg)
    rw [jetOperator_of_not_memLp hM, jetOperator_of_not_memLp hM', neg_zero]

/-- The first-order operator of the constant identity coefficient field is the identity of `Lᵖ`
jets. -/
@[simp]
theorem jetOperator_id {μ : Measure (ℝ × ℝ)} :
    jetOperator p μ (fun _ ↦ ContinuousLinearMap.id ℝ (V × V × V)) =
      ContinuousLinearMap.id ℝ (Lp (V × V × V) p μ) := by
  ext1 f
  refine Lp.ext ?_
  filter_upwards [coeFn_jetOperator (memLp_top_const (ContinuousLinearMap.id ℝ (V × V × V))) f]
    with z h
  rw [h, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply]

/-- The first-order operators of two essentially bounded coefficient fields compose to the
first-order operator of their pointwise composite. -/
theorem jetOperator_comp_jetOperator {μ : Measure (ℝ × ℝ)}
    {N : ℝ × ℝ → W × W × W →L[ℝ] U} {M : ℝ × ℝ → V × V × V →L[ℝ] W × W × W}
    (hN : MemLp N ∞ μ) (hM : MemLp M ∞ μ) :
    (jetOperator p μ N).comp (jetOperator p μ M) = jetOperator p μ fun z ↦ (N z).comp (M z) := by
  have hNM : MemLp (fun z ↦ (N z).comp (M z)) ∞ μ := hN.clm_comp ∞ hM
  ext1 f
  refine Lp.ext ?_
  filter_upwards [coeFn_jetOperator hN (jetOperator p μ M f), coeFn_jetOperator hM f,
    coeFn_jetOperator hNM f] with z h₁ h₂ h₃
  rw [ContinuousLinearMap.comp_apply, h₁, h₂, h₃, ContinuousLinearMap.comp_apply]

/-- Applying an essentially bounded field `G` of maps after a first-order operator is the
first-order operator of the composite coefficient field. -/
theorem jetOperator_comp_eq_operatorMultiplication_comp {μ : Measure (ℝ × ℝ)}
    {G : ℝ × ℝ → W →L[ℝ] U} {N : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hG : MemLp G ∞ μ) (hN : MemLp N ∞ μ) :
    jetOperator p μ (fun z ↦ (G z).comp (N z)) =
      (Lp.operatorMultiplication p (hG.toLp G)).comp (jetOperator p μ N) := by
  ext1 f
  refine Lp.ext ?_
  filter_upwards [coeFn_jetOperator (hG.clm_comp ∞ hN) f,
    Lp.operatorMultiplication_ae (hG.toLp G) (jetOperator p μ N f),
    hG.coeFn_toLp, coeFn_jetOperator hN f] with z h₁ h₂ h₃ h₄
  rw [h₁, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h₂, h₃, h₄]

/-- **Right inverses after a field of maps.** Let the first-order operator of an essentially
bounded coefficient field `N`, on a space of jets mapped in by `ι`, have the right inverse `Q`, and
let the essentially bounded field `G` of maps have essentially bounded pointwise right inverses
`G'`. Then the operator of the composite field `G ∘ N` has the right inverse `Q` after
multiplication by `G'`. -/
theorem jetOperator_comp_comp_operatorMultiplication_eq_id {μ : Measure (ℝ × ℝ)}
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {G : ℝ × ℝ → W →L[ℝ] U} {G' : ℝ × ℝ → U →L[ℝ] W} {N : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hG : MemLp G ∞ μ) (hG' : MemLp G' ∞ μ) (hN : MemLp N ∞ μ)
    (hGG' : ∀ᵐ z ∂μ, (G z).comp (G' z) = ContinuousLinearMap.id ℝ U)
    {ι : X →L[ℝ] Lp (V × V × V) p μ} {Q : Lp W p μ →L[ℝ] X}
    (hQ : ((jetOperator p μ N).comp ι).comp Q = ContinuousLinearMap.id ℝ _) :
    ((jetOperator p μ fun z ↦ (G z).comp (N z)).comp ι).comp
        (Q.comp (Lp.operatorMultiplication p (hG'.toLp G'))) =
      ContinuousLinearMap.id ℝ _ := by
  rw [jetOperator_comp_eq_operatorMultiplication_comp hG hN]
  calc _ = (Lp.operatorMultiplication p (hG.toLp G)).comp
        ((((jetOperator p μ N).comp ι).comp Q).comp
          (Lp.operatorMultiplication p (hG'.toLp G'))) := by
        simp only [ContinuousLinearMap.comp_assoc]
    _ = ContinuousLinearMap.id ℝ _ := by
        rw [hQ, ContinuousLinearMap.id_comp]
        exact Lp.operatorMultiplication_comp_operatorMultiplication_eq_id_of_comp_eq_id hG' hG hGG'

/-- **The index after an invertible field of maps.** If the essentially bounded field `G` of maps
has essentially bounded pointwise two-sided inverses `G'`, then on a space of jets mapped in by
`ι` the operator of the composite field `G ∘ N` has the same index as the operator of `N`. -/
theorem index_jetOperator_comp_comp {μ : Measure (ℝ × ℝ)}
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {G : ℝ × ℝ → W →L[ℝ] U} {G' : ℝ × ℝ → U →L[ℝ] W} {N : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hG : MemLp G ∞ μ) (hG' : MemLp G' ∞ μ) (hN : MemLp N ∞ μ)
    (hGG' : ∀ᵐ z ∂μ, (G z).comp (G' z) = ContinuousLinearMap.id ℝ U)
    (hG'G : ∀ᵐ z ∂μ, (G' z).comp (G z) = ContinuousLinearMap.id ℝ W)
    (ι : X →L[ℝ] Lp (V × V × V) p μ) :
    ((jetOperator p μ fun z ↦ (G z).comp (N z)).comp ι).index =
      ((jetOperator p μ N).comp ι).index := by
  obtain ⟨e, he⟩ := Lp.isInvertible_operatorMultiplication_of_comp_eq_id (p := p) hG hG' hG'G hGG'
  rw [jetOperator_comp_eq_operatorMultiplication_comp hG hN, ← he, ContinuousLinearMap.comp_assoc,
    ContinuousLinearMap.index_equiv_comp]

/-- **The kernel after a field of injective maps.** If the essentially bounded field `G` of maps is
injective almost everywhere, then on a space of jets mapped in by `ι` the operator of the composite
field `G ∘ N` has the same kernel as the operator of `N`. -/
theorem ker_jetOperator_comp_comp {μ : Measure (ℝ × ℝ)}
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {G : ℝ × ℝ → W →L[ℝ] U} {N : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hG : MemLp G ∞ μ) (hN : MemLp N ∞ μ) (hGinj : ∀ᵐ z ∂μ, Function.Injective (G z))
    (ι : X →L[ℝ] Lp (V × V × V) p μ) :
    ((jetOperator p μ fun z ↦ (G z).comp (N z)).comp ι).ker =
      ((jetOperator p μ N).comp ι).ker := by
  rw [jetOperator_comp_eq_operatorMultiplication_comp hG hN, ContinuousLinearMap.comp_assoc]
  refine LinearMap.ker_comp_of_ker_eq_bot _ (Lp.ker_operatorMultiplication_eq_bot ?_)
  filter_upwards [hG.coeFn_toLp, hGinj] with z h₁ h₂
  rwa [h₁]

/-- **Fredholm operators after an invertible field of maps.** If the essentially bounded field `G`
of maps has essentially bounded pointwise two-sided inverses `G'` and the operator of `N` on a
space of jets mapped in by `ι` is Fredholm, then so is the operator of the composite field
`G ∘ N`. -/
theorem isFredholm_jetOperator_comp_comp {μ : Measure (ℝ × ℝ)}
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {G : ℝ × ℝ → W →L[ℝ] U} {G' : ℝ × ℝ → U →L[ℝ] W} {N : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hG : MemLp G ∞ μ) (hG' : MemLp G' ∞ μ) (hN : MemLp N ∞ μ)
    (hGG' : ∀ᵐ z ∂μ, (G z).comp (G' z) = ContinuousLinearMap.id ℝ U)
    (hG'G : ∀ᵐ z ∂μ, (G' z).comp (G z) = ContinuousLinearMap.id ℝ W)
    {ι : X →L[ℝ] Lp (V × V × V) p μ} (h : ((jetOperator p μ N).comp ι).IsFredholm) :
    ((jetOperator p μ fun z ↦ (G z).comp (N z)).comp ι).IsFredholm := by
  obtain ⟨e, he⟩ := Lp.isInvertible_operatorMultiplication_of_comp_eq_id (p := p) hG hG' hG'G hGG'
  rw [jetOperator_comp_eq_operatorMultiplication_comp hG hN, ← he, ContinuousLinearMap.comp_assoc]
  exact h.equiv_comp e

/-- Multiplying the coefficient field by an essentially bounded scalar function `b` multiplies the
values of the first-order operator by `b`. -/
theorem coeFn_jetOperator_smul {μ : Measure (ℝ × ℝ)} {b : ℝ × ℝ → ℝ}
    {M : ℝ × ℝ → V × V × V →L[ℝ] W} (hb : MemLp b ∞ μ) (hM : MemLp M ∞ μ)
    (f : Lp (V × V × V) p μ) :
    jetOperator p μ (fun z ↦ b z • M z) f =ᵐ[μ] fun z ↦ b z • jetOperator p μ M f z := by
  filter_upwards [coeFn_jetOperator (M := fun z ↦ b z • M z) (hb.smul hM) f,
    coeFn_jetOperator hM f] with z h₁ h₂
  rw [h₁, h₂, smul_apply]

/-- An almost everywhere bound `‖M z‖ ≤ C` on the coefficient field gives the bound
`‖jetOperator p μ M f‖ ≤ C * ‖f‖` for every `f`. The field need not be measurable: if it fails to
be almost everywhere strongly measurable, the operator is `0`. -/
theorem norm_jetOperator_apply_le {μ : Measure (ℝ × ℝ)} {M : ℝ × ℝ → V × V × V →L[ℝ] W}
    {C : ℝ} (hC : ∀ᵐ z ∂μ, ‖M z‖ ≤ C) (f : Lp (V × V × V) p μ) :
    ‖jetOperator p μ M f‖ ≤ C * ‖f‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  by_cases hM : MemLp M ∞ μ
  · filter_upwards [coeFn_jetOperator hM f, hC] with z h₁ h₂
    rw [h₁]
    exact ((M z).le_opNorm _).trans (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _))
  · rw [jetOperator_of_not_memLp hM, zero_apply]
    filter_upwards [Lp.coeFn_zero W p μ, hC] with z h₁ h₂
    rw [h₁, Pi.zero_apply, norm_zero]
    exact mul_nonneg ((norm_nonneg _).trans h₂) (norm_nonneg _)

/-- A coefficient field bounded by `C`, acting on values only, `M z (0, a, b) = 0`, and vanishing
off a measurable set `s` gives a first-order operator controlled by `C` times the `Lᵖ` norm of the
value on `s`. -/
theorem norm_jetOperator_apply_le_mul_eLpNorm_restrict {μ : Measure (ℝ × ℝ)}
    {M : ℝ × ℝ → V × V × V →L[ℝ] W} (hM : MemLp M ∞ μ)
    (hval : ∀ᵐ z ∂μ, ∀ a b : V, M z (0, a, b) = 0) {s : Set (ℝ × ℝ)} (hs : MeasurableSet s)
    (hout : ∀ᵐ z ∂μ, z ∉ s → M z = 0) {C : ℝ} (hC₀ : 0 ≤ C) (hC : ∀ᵐ z ∂μ, ‖M z‖ ≤ C)
    (f : Lp (V × V × V) p μ) :
    ‖jetOperator p μ M f‖ ≤ C * (eLpNorm (fun z ↦ (f z).1) p (μ.restrict s)).toReal := by
  have hae : (jetOperator p μ M f : ℝ × ℝ → W) =ᵐ[μ] s.indicator fun z ↦ M z ((f z).1, 0, 0) := by
    filter_upwards [coeFn_jetOperator hM f, hval, hout] with z h₁ h₂ h₃
    rw [h₁]
    by_cases hz : z ∈ s
    · rw [Set.indicator_of_mem hz]
      calc M z (f z) = M z (((f z).1, 0, 0) + (0, (f z).2.1, (f z).2.2)) := by
            congr 1
            ext <;> simp
        _ = M z ((f z).1, 0, 0) := by rw [map_add, h₂, add_zero]
    · rw [Set.indicator_of_notMem hz, h₃ hz, zero_apply]
  have hle : eLpNorm (fun z ↦ M z ((f z).1, 0, 0)) p (μ.restrict s) ≤
      ENNReal.ofReal C * eLpNorm (fun z ↦ (f z).1) p (μ.restrict s) := by
    have hmeas : AEStronglyMeasurable (fun z ↦ M z ((f z).1, 0, 0)) μ :=
      (ContinuousLinearMap.id ℝ (V × V × V →L[ℝ] W)).aestronglyMeasurable_comp₂
        hM.aestronglyMeasurable ((continuous_fst.prodMk continuous_const).comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable f))
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul hmeas.restrict ?_ p
    filter_upwards [ae_restrict_of_ae hC] with z hz
    calc ‖M z ((f z).1, 0, 0)‖ ≤ ‖M z‖ * ‖((f z).1, (0 : V), (0 : V))‖ := (M z).le_opNorm _
      _ ≤ C * ‖(f z).1‖ := by
        rw [show ‖((f z).1, (0 : V), (0 : V))‖ = ‖(f z).1‖ by simp [Prod.norm_def]]
        exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)
  have hfin : eLpNorm (fun z ↦ (f z).1) p (μ.restrict s) ≠ ∞ :=
    (((eLpNorm_restrict_le _ _ _ _).trans (eLpNorm_mono (Lp.aestronglyMeasurable f).fst
      fun z ↦ norm_fst_le (f z))).trans_lt (Lp.eLpNorm_lt_top f)).ne
  rw [Lp.norm_def, eLpNorm_congr_ae hae,
    eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet]
  calc _ ≤ (ENNReal.ofReal C * eLpNorm (fun z ↦ (f z).1) p (μ.restrict s)).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hle
    _ = _ := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC₀]

/-- The first-order operator depends Lipschitz-continuously on its coefficient field: its operator
norm on `Lᵖ` jets is at most the essential supremum of the difference of the coefficients. -/
theorem norm_jetOperator_sub_le {μ : Measure (ℝ × ℝ)} {M M' : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hM : MemLp M ∞ μ) (hM' : MemLp M' ∞ μ) :
    ‖jetOperator p μ M - jetOperator p μ M'‖ ≤ (eLpNorm (M - M') ∞ μ).toReal := by
  rw [jetOperator_of_memLp hM, jetOperator_of_memLp hM', ← map_sub, ← MemLp.toLp_sub,
    ← Lp.norm_toLp _ (hM.sub hM')]
  exact Lp.norm_operatorMultiplication_le _

/-- If two coefficient fields differ by a measurable field bounded by `B` almost everywhere, their
first-order operators differ by at most `B` in operator norm. Neither field needs to be essentially
bounded: if one is not, neither is the other, and both operators vanish. -/
theorem norm_jetOperator_sub_le_of_ae_norm_sub_le {μ : Measure (ℝ × ℝ)}
    {M M' : ℝ × ℝ → V × V × V →L[ℝ] W} (hD : AEStronglyMeasurable (M - M') μ) {B : ℝ}
    (hB₀ : 0 ≤ B) (hB : ∀ᵐ z ∂μ, ‖M z - M' z‖ ≤ B) :
    ‖jetOperator p μ M - jetOperator p μ M'‖ ≤ B := by
  have hDm : MemLp (M - M') ∞ μ := memLp_top_of_bound hD B hB
  by_cases hM' : MemLp M' ∞ μ
  · have hM : MemLp M ∞ μ := by simpa only [add_sub_cancel] using hM'.add hDm
    refine (norm_jetOperator_sub_le hM hM').trans (ENNReal.toReal_le_of_le_ofReal hB₀ ?_)
    rw [eLpNorm_exponent_top hD]
    exact eLpNormEssSup_le_of_ae_bound hB
  · -- Otherwise neither coefficient field is essentially bounded, and both operators vanish.
    have hM : ¬ MemLp M ∞ μ := fun h ↦ hM' (by simpa only [sub_sub_cancel] using h.sub hDm)
    rw [jetOperator_of_not_memLp hM, jetOperator_of_not_memLp hM', sub_zero, norm_zero]
    exact hB₀

/-- If `M'` is within `δ` of `M` almost everywhere on a measurable set `A`, the part on `A` of
`D_{M'} f - D_M f` has norm at most `δ` times the part of `f` on `A`. -/
theorem norm_indicatorMultiplication_jetOperator_sub_le {μ : Measure (ℝ × ℝ)} {A : Set (ℝ × ℝ)}
    (hA : MeasurableSet A) {δ : ℝ} {M M' : ℝ × ℝ → V × V × V →L[ℝ] W} (hM : MemLp M ∞ μ)
    (hM' : MemLp M' ∞ μ) (hMM' : ∀ᵐ z ∂μ, z ∈ A → ‖M' z - M z‖ ≤ δ)
    (f : Lp (V × V × V) p μ) :
    ‖Lp.indicatorMultiplication ℝ p hA (jetOperator p μ M' f - jetOperator p μ M f)‖ ≤
      δ * ‖Lp.indicatorMultiplication ℝ p hA f‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [Lp.indicatorMultiplication_ae (𝕜 := ℝ) hA
      (jetOperator p μ M' f - jetOperator p μ M f),
    Lp.indicatorMultiplication_ae (𝕜 := ℝ) hA f,
    Lp.coeFn_sub (jetOperator p μ M' f) (jetOperator p μ M f),
    coeFn_jetOperator hM' f, coeFn_jetOperator hM f, hMM'] with z h₁ h₂ h₃ h₄ h₅ h₆
  rw [h₁, h₂]
  by_cases hz : z ∈ A
  · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, h₃, Pi.sub_apply, h₄, h₅,
      ← sub_apply]
    exact ((M' z - M z).le_opNorm _).trans (mul_le_mul_of_nonneg_right (h₆ hz) (norm_nonneg _))
  · simp [Set.indicator_of_notMem hz]

/-- If two essentially bounded coefficient fields agree almost everywhere off a measurable set `A`
and are within `δ` of each other almost everywhere on `A`, their operators differ on `f` by at most
`δ` times the norm of `f` on `A`. -/
theorem norm_jetOperator_sub_le_indicatorMultiplication {μ : Measure (ℝ × ℝ)}
    {G N : ℝ × ℝ → V × V × V →L[ℝ] W} (hG : MemLp G ∞ μ) (hN : MemLp N ∞ μ)
    {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) {δ : ℝ}
    (hδ : ∀ᵐ z ∂μ, z ∈ A → ‖G z - N z‖ ≤ δ) (hGN : ∀ᵐ z ∂μ, z ∉ A → G z = N z)
    (f : Lp (V × V × V) p μ) :
    ‖jetOperator p μ G f - jetOperator p μ N f‖ ≤
      δ * ‖Lp.indicatorMultiplication ℝ p hA f‖ := by
  have h₁ := norm_indicatorMultiplication_jetOperator_sub_le hA hN hG hδ f
  have h₂ := norm_indicatorMultiplication_jetOperator_sub_le hA.compl (δ := 0) hN hG
    (hGN.mono fun z h hz ↦ by rw [h hz, sub_self, norm_zero]) f
  rw [zero_mul] at h₂
  exact (Lp.norm_le_norm_indicatorMultiplication_add_compl (𝕜 := ℝ) hA _).trans
    ((add_le_add h₁ h₂).trans_eq (add_zero _))

/-- **Right inverses survive small changes of the coefficient field.** Let `S` be a subspace of the
`Lᵖ` jets, such as a Sobolev space, and suppose that the first-order operator of an essentially
bounded coefficient field `G`, restricted to `S`, has a bounded linear right inverse `Q₀`. If the
coefficient field `M` is almost everywhere within `δ` of `G`, with `δ ‖Q₀‖ ≤ 1 / 2`, then the
first-order operator of `M`, restricted to `S`, has a bounded linear right inverse of norm at most
`2 ‖Q₀‖`. -/
theorem exists_rightInverse_jetOperator_comp_subtypeL_of_norm_sub_le [CompleteSpace W]
    {μ : Measure (ℝ × ℝ)} {M G : ℝ × ℝ → V × V × V →L[ℝ] W} (hG : MemLp G ∞ μ)
    (hM : AEStronglyMeasurable M μ) {δ : ℝ} (hMG : ∀ᵐ z ∂μ, ‖M z - G z‖ ≤ δ)
    {S : Submodule ℝ (Lp (V × V × V) p μ)} {Q₀ : Lp W p μ →L[ℝ] S}
    (hQ₀ : ((jetOperator p μ G).comp S.subtypeL).comp Q₀ = ContinuousLinearMap.id ℝ _)
    (hδ : δ * ‖Q₀‖ ≤ 1 / 2) :
    ∃ Q : Lp W p μ →L[ℝ] S, ((jetOperator p μ M).comp S.subtypeL).comp Q =
      ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ 2 * ‖Q₀‖ := by
  open ContinuousLinearMap in
  -- The restricted operators of `M` and `G` differ by at most `max δ 0`.
  have hle : ‖(jetOperator p μ M).comp S.subtypeL - (jetOperator p μ G).comp S.subtypeL‖ ≤
      max δ 0 :=
    (norm_comp_subtypeL_sub_comp_subtypeL_le _ _ S).trans
      (norm_jetOperator_sub_le_of_ae_norm_sub_le (hM.sub hG.aestronglyMeasurable)
        (le_max_right _ _) (hMG.mono fun z hz ↦ le_max_of_le_left hz))
  refine exists_rightInverse_of_norm_sub_mul_le_half hQ₀ _
    ((mul_le_mul_of_nonneg_right hle (norm_nonneg _)).trans ?_)
  rcases le_total δ 0 with h | h
  · rw [max_eq_right h, zero_mul]
    norm_num
  · rwa [max_eq_left h]

/-- **Right inverses of stabilized operators survive small changes of the coefficient field.** Let
`S` be a subspace of the `Lᵖ` jets and `ι : X → Lᵖ` a bounded linear map, and suppose that the
stabilized operator `(ξ, σ) ↦ D_G ξ + ι σ` on `S × X` of an essentially bounded coefficient field
`G` has a bounded linear right inverse `Q₀`. If the coefficient field `M` is almost everywhere
within `δ` of `G`, with `δ ‖Q₀‖ ≤ 1 / 2`, then the stabilized operator `(ξ, σ) ↦ D_M ξ + ι σ` has
a bounded linear right inverse of norm at most `2 ‖Q₀‖`. -/
theorem exists_rightInverse_coprod_jetOperator_comp_subtypeL_of_norm_sub_le [CompleteSpace W]
    {μ : Measure (ℝ × ℝ)} {M G : ℝ × ℝ → V × V × V →L[ℝ] W} (hG : MemLp G ∞ μ)
    (hM : AEStronglyMeasurable M μ) {δ : ℝ} (hMG : ∀ᵐ z ∂μ, ‖M z - G z‖ ≤ δ)
    {S : Submodule ℝ (Lp (V × V × V) p μ)} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {ι : X →L[ℝ] Lp W p μ} {Q₀ : Lp W p μ →L[ℝ] S × X}
    (hQ₀ : (((jetOperator p μ G).comp S.subtypeL).coprod ι).comp Q₀ =
      ContinuousLinearMap.id ℝ _)
    (hδ : δ * ‖Q₀‖ ≤ 1 / 2) :
    ∃ Q : Lp W p μ →L[ℝ] S × X, (((jetOperator p μ M).comp S.subtypeL).coprod ι).comp Q =
      ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ 2 * ‖Q₀‖ := by
  open ContinuousLinearMap in
  -- The two stabilized operators differ by the operator of `M - G` on the first component.
  have hle : ‖jetOperator p μ M - jetOperator p μ G‖ ≤ max δ 0 :=
    norm_jetOperator_sub_le_of_ae_norm_sub_le (hM.sub hG.aestronglyMeasurable)
      (le_max_right _ _) (hMG.mono fun z hz ↦ le_max_of_le_left hz)
  have hdiff : ((jetOperator p μ M).comp S.subtypeL).coprod ι -
      ((jetOperator p μ G).comp S.subtypeL).coprod ι =
        ((jetOperator p μ M).comp S.subtypeL - (jetOperator p μ G).comp S.subtypeL).comp
          (fst ℝ S X) :=
    ContinuousLinearMap.ext fun x ↦ by simp
  refine exists_rightInverse_of_norm_sub_mul_le_half hQ₀ _ ?_
  have hn : ‖((jetOperator p μ M).comp S.subtypeL - (jetOperator p μ G).comp S.subtypeL).comp
      (fst ℝ S X)‖ ≤ max δ 0 :=
    calc _ ≤ ‖(jetOperator p μ M).comp S.subtypeL - (jetOperator p μ G).comp S.subtypeL‖ *
          ‖fst ℝ S X‖ := opNorm_comp_le _ _
      _ ≤ max δ 0 * 1 := by
          gcongr
          · exact (norm_comp_subtypeL_sub_comp_subtypeL_le _ _ S).trans hle
          · exact norm_fst_le ..
      _ = max δ 0 := mul_one _
  rw [hdiff]
  rcases le_total δ 0 with h | h
  · rw [max_eq_right h] at hn
    nlinarith [norm_nonneg Q₀, norm_nonneg (((jetOperator p μ M).comp S.subtypeL -
      (jetOperator p μ G).comp S.subtypeL).comp (fst ℝ S X))]
  · rw [max_eq_left h] at hn
    exact (mul_le_mul_of_nonneg_right hn (norm_nonneg _)).trans hδ

/-- **Small perturbations of an invertible first-order operator.** Let `S` be a complete subspace
of the `Lᵖ` jets, such as a Sobolev space. If the first-order operator `D` of an essentially
bounded coefficient field `G₀`, restricted to `S`, is an isomorphism onto `Lᵖ`, and `P` is
essentially bounded with `‖P z‖ ≤ ε` almost everywhere and `‖D⁻¹‖ ε ≤ 1 / 2`, then the operator of
`G₀ + P`, restricted to `S`, is an isomorphism whose inverse has norm at most `2 ‖D⁻¹‖`. -/
theorem isInvertible_jetOperator_add_comp_subtypeL_and_norm_inverse_le {μ : Measure (ℝ × ℝ)}
    {S : Submodule ℝ (Lp (V × V × V) p μ)} [CompleteSpace S]
    {G₀ P : ℝ × ℝ → V × V × V →L[ℝ] W} (hG₀ : MemLp G₀ ∞ μ) (hP : MemLp P ∞ μ)
    (hD : ((jetOperator p μ G₀).comp S.subtypeL).IsInvertible) {ε : ℝ} (hε : 0 ≤ ε)
    (hPb : ∀ᵐ z ∂μ, ‖P z‖ ≤ ε)
    (hsmall : ‖((jetOperator p μ G₀).comp S.subtypeL).inverse‖ * ε ≤ 1 / 2) :
    ((jetOperator p μ (G₀ + P)).comp S.subtypeL).IsInvertible ∧
      ‖((jetOperator p μ (G₀ + P)).comp S.subtypeL).inverse‖ ≤
        2 * ‖((jetOperator p μ G₀).comp S.subtypeL).inverse‖ := by
  -- The difference with the invertible operator is the operator of `P`, of norm at most `ε`.
  have hnorm : ‖(jetOperator p μ (G₀ + P)).comp S.subtypeL -
      (jetOperator p μ G₀).comp S.subtypeL‖ ≤ ε := by
    rw [jetOperator_add hG₀ hP, ContinuousLinearMap.add_comp,
      add_sub_cancel_left ((jetOperator p μ G₀).comp S.subtypeL)]
    refine ContinuousLinearMap.opNorm_le_bound _ hε fun x ↦ ?_
    rw [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, ← Submodule.norm_coe x]
    exact norm_jetOperator_apply_le hPb _
  set D := (jetOperator p μ G₀).comp S.subtypeL
  set M := ‖D.inverse‖
  have hM : 0 ≤ M := ContinuousLinearMap.opNorm_nonneg _
  have hMB : M * ‖(jetOperator p μ (G₀ + P)).comp S.subtypeL - D‖ ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left hnorm hM).trans hsmall
  refine ⟨hD.of_mul_norm_sub_lt le_rfl (by linarith),
    (hD.norm_inverse_le_of_mul_norm_sub_lt le_rfl (by linarith)).trans ?_⟩
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- **Invertibility of a first-order operator is stable under small perturbations of its
coefficient field.** Let `S` be a complete subspace of the `Lᵖ` jets. If the first-order operator
of an essentially bounded coefficient field `G₀`, restricted to `S`, is an isomorphism onto `Lᵖ`,
there is `ε > 0` such that the operator of `G₀ + P`, restricted to `S`, is an isomorphism for every
essentially bounded `P` with `‖P z‖ ≤ ε` almost everywhere. -/
theorem exists_pos_forall_isInvertible_jetOperator_add_comp_subtypeL {μ : Measure (ℝ × ℝ)}
    {S : Submodule ℝ (Lp (V × V × V) p μ)} [CompleteSpace S]
    {G₀ : ℝ × ℝ → V × V × V →L[ℝ] W} (hG₀ : MemLp G₀ ∞ μ)
    (hD : ((jetOperator p μ G₀).comp S.subtypeL).IsInvertible) :
    ∃ ε > 0, ∀ {P : ℝ × ℝ → V × V × V →L[ℝ] W}, MemLp P ∞ μ → (∀ᵐ z ∂μ, ‖P z‖ ≤ ε) →
      ((jetOperator p μ (G₀ + P)).comp S.subtypeL).IsInvertible := by
  set C := ‖((jetOperator p μ G₀).comp S.subtypeL).inverse‖
  refine ⟨1 / (2 * (C + 1)), by positivity, fun {P} hPm hPb ↦
    (isInvertible_jetOperator_add_comp_subtypeL_and_norm_inverse_le hG₀ hPm hD (by positivity) hPb
      ?_).1⟩
  rw [mul_one_div, div_le_iff₀ (by positivity)]
  linarith

/-- Coefficient fields depending continuously on a parameter in `L^∞` give first-order operators
on `Lᵖ` jets depending continuously on the parameter in the operator norm. -/
theorem continuousOn_jetOperator {μ : Measure (ℝ × ℝ)} {X : Type*} [TopologicalSpace X]
    {s : Set X} {M : X → ℝ × ℝ → V × V × V →L[ℝ] W} (hM : ∀ x ∈ s, MemLp (M x) ∞ μ)
    (hcont : ∀ x ∈ s, Tendsto (fun y ↦ eLpNorm (M y - M x) ∞ μ) (𝓝[s] x) (𝓝 0)) :
    ContinuousOn (fun x ↦ jetOperator p μ (M x)) s := by
  intro x hx
  have hlim : Tendsto (fun y ↦ (eLpNorm (M y - M x) ∞ μ).toReal) (𝓝[s] x) (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hcont x hx)
  -- `‖D_y - D_x‖ ≤ ‖M y - M x‖_{L^∞}` for `y ∈ s`.
  have hle : ∀ᶠ y in 𝓝[s] x, ‖jetOperator p μ (M y) - jetOperator p μ (M x)‖ ≤
      (eLpNorm (M y - M x) ∞ μ).toReal := by
    filter_upwards [self_mem_nhdsWithin] with y hy using norm_jetOperator_sub_le (hM y hy) (hM x hx)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hle hlim)

/-- The coefficient field `(a, b, c) ↦ b + A c + C a` on jets `(a, b, c)` of the operator
`∂s + A ∂t + C`, where `b` and `c` are the slots of the partial derivatives `∂s` and `∂t`. -/
def firstOrderJetCoeff (A C : V →L[ℝ] V) : V × V × V →L[ℝ] V :=
  (ContinuousLinearMap.fst ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V)) +
    A.comp ((ContinuousLinearMap.snd ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V))) +
      C.comp (ContinuousLinearMap.fst ℝ V (V × V))

/-- The coefficient field of `∂s + A ∂t + C`, evaluated on a jet. -/
@[simp]
theorem firstOrderJetCoeff_apply (A C : V →L[ℝ] V) (v : V × V × V) :
    firstOrderJetCoeff A C v = v.2.1 + A v.2.2 + C v.1 :=
  (rfl)

/-- The norm of the coefficient field of `∂s + A ∂t + C` on jets is at most `1 + ‖A‖ + ‖C‖`. -/
theorem norm_firstOrderJetCoeff_le (A C : V →L[ℝ] V) :
    ‖firstOrderJetCoeff A C‖ ≤ 1 + ‖A‖ + ‖C‖ := by
  open ContinuousLinearMap in
  refine norm_add₃_le.trans (add_le_add (add_le_add ?_ ?_) ?_)
  · exact (opNorm_comp_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
      (norm_fst_le ℝ V V)).trans (norm_snd_le ℝ V (V × V)))
  · refine (opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) ?_)
    exact (opNorm_comp_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
      (norm_snd_le ℝ V V)).trans (norm_snd_le ℝ V (V × V)))
  · exact (opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _)
      (norm_fst_le ℝ V (V × V)))

/-- The coefficient fields of two operators `∂s + A ∂t + C` and `∂s + A' ∂t + C'` differ by at
most `‖A - A'‖ + ‖C - C'‖`. -/
theorem norm_firstOrderJetCoeff_sub_le (A A' C C' : V →L[ℝ] V) :
    ‖firstOrderJetCoeff A C - firstOrderJetCoeff A' C'‖ ≤ ‖A - A'‖ + ‖C - C'‖ := by
  open ContinuousLinearMap in
  have h : firstOrderJetCoeff A C - firstOrderJetCoeff A' C' =
      (A - A').comp ((snd ℝ V V).comp (snd ℝ V (V × V))) + (C - C').comp (fst ℝ V (V × V)) :=
    ContinuousLinearMap.ext fun v ↦ by simp only [sub_apply, firstOrderJetCoeff_apply, add_apply,
      comp_apply, coe_snd', coe_fst']; abel
  rw [h]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) ?_)
    exact (opNorm_comp_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
      (norm_snd_le ℝ V V)).trans (norm_snd_le ℝ V (V × V)))
  · exact (opNorm_comp_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (norm_fst_le ℝ V (V × V)))

/-- The coefficient fields of two operators `∂s + A ∂t + C` and `∂s + A ∂t + C'` with the same
principal part differ by at most `‖C - C'‖`. -/
theorem norm_firstOrderJetCoeff_sub_firstOrderJetCoeff_le (A C C' : V →L[ℝ] V) :
    ‖firstOrderJetCoeff A C - firstOrderJetCoeff A C'‖ ≤ ‖C - C'‖ := by
  simpa using norm_firstOrderJetCoeff_sub_le A A C C'

/-- The leading coefficient `A` of `∂s + A ∂t + C` is a component of its coefficient field on
jets: `A v` is the value of the field on `(0, 0, v)`. -/
theorem norm_le_norm_firstOrderJetCoeff_left (A C : V →L[ℝ] V) :
    ‖A‖ ≤ ‖firstOrderJetCoeff A C‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ by
    simpa [Prod.norm_def] using (firstOrderJetCoeff A C).le_opNorm (0, 0, v)

/-- The leading coefficients of two operators `∂s + A ∂t + C` and `∂s + A' ∂t + C'` differ by at
most the difference of their coefficient fields on jets. -/
theorem norm_sub_le_norm_firstOrderJetCoeff_sub (A A' C C' : V →L[ℝ] V) :
    ‖A - A'‖ ≤ ‖firstOrderJetCoeff A C - firstOrderJetCoeff A' C'‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ by
    simpa [Prod.norm_def] using
      (firstOrderJetCoeff A C - firstOrderJetCoeff A' C').le_opNorm (0, 0, v)

/-- The zeroth-order coefficients of two operators `∂s + A ∂t + C` and `∂s + A' ∂t + C'` differ by
at most the difference of their coefficient fields on jets: `C v` is the value of the field on
`(v, 0, 0)`. -/
theorem norm_sub_le_norm_firstOrderJetCoeff_sub_right (A A' C C' : V →L[ℝ] V) :
    ‖C - C'‖ ≤ ‖firstOrderJetCoeff A C - firstOrderJetCoeff A' C'‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ by
    simpa [Prod.norm_def, firstOrderJetCoeff_apply] using
      (firstOrderJetCoeff A C - firstOrderJetCoeff A' C').le_opNorm (v, 0, 0)

/-- **Comparing two rotated first-order coefficient fields.** Let `F`, `F'` be first-order
coefficient fields with leading coefficients `J`, `J'`, within `η ≤ 1` of each other, with
`‖F'‖ ≤ B`, and let `P`, `P'` be maps, such as the rotations `a + b J` and `a + b J'` with
`|a|, |b| ≤ 1` at the end of a plane or of a pair of pants, whose composites with `F` and `F'`
differ by at most `(1 + ‖J‖) ‖F - F'‖ + ‖J - J'‖ ‖F'‖`. If `X` is within `e` of `P ∘ F` and
`P' ∘ F'` is within `e'` of `Y`, then `X` is within `e + e' + (2 B + 2) η` of `Y`. -/
theorem norm_sub_le_of_comp_firstOrderJetCoeff {J J' C C' P P' : V →L[ℝ] V}
    {X Y F F' : V × V × V →L[ℝ] V} {e e' η B : ℝ} (hF : F = firstOrderJetCoeff J C)
    (hF' : F' = firstOrderJetCoeff J' C')
    (hP : ‖P.comp F - P'.comp F'‖ ≤ (1 + ‖J‖) * ‖F - F'‖ + ‖J - J'‖ * ‖F'‖)
    (hX : ‖X - P.comp F‖ ≤ e) (hY : ‖P'.comp F' - Y‖ ≤ e') (hδ : ‖F - F'‖ ≤ η) (hη : η ≤ 1)
    (hB : ‖F'‖ ≤ B) : ‖X - Y‖ ≤ e + e' + (2 * B + 2) * η := by
  have hJJ' : ‖J - J'‖ ≤ ‖F - F'‖ := by
    subst hF hF'
    exact norm_sub_le_norm_firstOrderJetCoeff_sub _ _ C C'
  have hJ' : ‖J'‖ ≤ ‖F'‖ := by
    subst hF'
    exact norm_le_norm_firstOrderJetCoeff_left _ C'
  have hJ := norm_le_norm_add_norm_sub' J J'
  have h₀ := norm_nonneg (F - F')
  have h₁ : (1 + ‖J‖) * ‖F - F'‖ ≤ (B + 2) * η :=
    mul_le_mul (by linarith) hδ h₀ (by linarith [norm_nonneg F'])
  have h₂ : ‖J - J'‖ * ‖F'‖ ≤ η * B := mul_le_mul (hJJ'.trans hδ) hB (norm_nonneg _) (by linarith)
  have h₃ := norm_sub_le_norm_sub_add_norm_sub X (P.comp F) Y
  have h₄ := norm_sub_le_norm_sub_add_norm_sub (P.comp F) (P'.comp F') Y
  linarith

/-- The zeroth-order coefficient `C` of `∂s + A ∂t + C` is a component of its coefficient field on
jets: `C v` is the value of the field on `(v, 0, 0)`. -/
theorem norm_le_norm_firstOrderJetCoeff_right (A C : V →L[ℝ] V) :
    ‖C‖ ≤ ‖firstOrderJetCoeff A C‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ by
    simpa [Prod.norm_def] using (firstOrderJetCoeff A C).le_opNorm (v, 0, 0)

/-- The coefficient field of `∂s + A ∂t + C` on jets depends continuously on `A` and `C`. -/
theorem continuousAt_firstOrderJetCoeff {X : Type*} [TopologicalSpace X] {A C : X → V →L[ℝ] V}
    {x : X} (hA : ContinuousAt A x) (hC : ContinuousAt C x) :
    ContinuousAt (fun x ↦ firstOrderJetCoeff (A x) (C x)) x :=
  (continuousAt_const.add (hA.clm_comp continuousAt_const)).add (hC.clm_comp continuousAt_const)

/-- For essentially bounded coefficients `A` and `C`, the coefficient field of `∂s + A ∂t + C` on
jets is essentially bounded. -/
theorem memLp_top_firstOrderJetCoeff {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {A C : α → V →L[ℝ] V} (hA : MemLp A ∞ μ) (hC : MemLp C ∞ μ) :
    MemLp (fun z ↦ firstOrderJetCoeff (A z) (C z)) ∞ μ := by
  have hc : Continuous fun p : (V →L[ℝ] V) × (V →L[ℝ] V) ↦ firstOrderJetCoeff p.1 p.2 :=
    continuous_iff_continuousAt.2 fun _ ↦
      continuousAt_firstOrderJetCoeff continuousAt_fst continuousAt_snd
  have hm := hc.comp_aestronglyMeasurable
    (hA.aestronglyMeasurable.prodMk hC.aestronglyMeasurable)
  -- Reduce the projections of `(A z, C z)` before matching the goal: unifying them through the
  -- composite unfolds `firstOrderJetCoeff` and is very slow.
  dsimp only at hm
  have hB : MemLp (fun z ↦ 1 + ‖A z‖ + ‖C z‖) ∞ μ :=
    ((memLp_top_const (1 : ℝ)).add hA.norm).add hC.norm
  exact hB.of_le hm (.of_forall fun z ↦
    (norm_firstOrderJetCoeff_le (A z) (C z)).trans (Real.le_norm_self _))

/-- For a bounded measurable function `λ` of `s`, the coefficient field of `∂s + A ∂t - λ(s)` on
jets is essentially bounded. -/
theorem memLp_top_firstOrderJetCoeff_neg_smul {μ : Measure (ℝ × ℝ)} (A : V →L[ℝ] V)
    {lam : ℝ → ℝ} (hlam : Measurable lam) {M : ℝ} (hM : ∀ s, ‖lam s‖ ≤ M) :
    MemLp (fun z : ℝ × ℝ ↦ firstOrderJetCoeff A (-lam z.1 • ContinuousLinearMap.id ℝ V)) ∞ μ :=
  memLp_top_firstOrderJetCoeff (memLp_top_const A) <| memLp_top_of_bound
    ((hlam.comp measurable_fst).neg.aestronglyMeasurable.smul_const _)
    (M * ‖ContinuousLinearMap.id ℝ V‖) (.of_forall fun z ↦ by
      rw [norm_smul, norm_neg]
      gcongr
      exact hM z.1)

/-- The coefficient field `(J, J'(·) b + G)` on jets of a linearized operator is bounded by
`1 + C + (K B + L)` when `‖J‖ ≤ C`, `‖J'‖ ≤ K`, `‖G‖ ≤ L` and `‖b‖ ≤ B`. -/
theorem norm_firstOrderJetCoeff_flip_add_le {J G : V →L[ℝ] V} {J' : V →L[ℝ] V →L[ℝ] V} {b : V}
    {B C K L : ℝ} (hJ : ‖J‖ ≤ C) (hJ' : ‖J'‖ ≤ K) (hG : ‖G‖ ≤ L) (hb : ‖b‖ ≤ B) :
    ‖firstOrderJetCoeff J (J'.flip b + G)‖ ≤ 1 + C + (K * B + L) := by
  refine (norm_firstOrderJetCoeff_le _ _).trans (add_le_add (add_le_add_right hJ _) ?_)
  refine (norm_add_le _ _).trans (add_le_add ?_ hG)
  refine (J'.flip.le_opNorm _).trans ?_
  rw [ContinuousLinearMap.opNorm_flip]
  exact mul_le_mul hJ' hb (norm_nonneg _) ((norm_nonneg J').trans hJ')

/-- The coefficient fields `(A, T(·) a + S)` and `(A', T'(·) b + S')` on jets of two linearized
operators differ by at most `η + (L η + η C + η)` when `‖A - A'‖`, `‖T - T'‖`, `‖S - S'‖` and
`‖a - b‖` are at most `η`, `‖T‖ ≤ L` and `‖b‖ ≤ C`. -/
theorem norm_firstOrderJetCoeff_flip_add_sub_le {A A' S S' : V →L[ℝ] V}
    {T T' : V →L[ℝ] V →L[ℝ] V} {a b : V} {η L C : ℝ} (hA : ‖A - A'‖ ≤ η) (hT : ‖T - T'‖ ≤ η)
    (hS : ‖S - S'‖ ≤ η) (hL : ‖T‖ ≤ L) (hab : ‖a - b‖ ≤ η) (hb : ‖b‖ ≤ C) :
    ‖firstOrderJetCoeff A (T.flip a + S) - firstOrderJetCoeff A' (T'.flip b + S')‖ ≤
      η + (L * η + η * C + η) := by
  have hsplit : T.flip a + S - (T'.flip b + S') =
      T.flip (a - b) + (T - T').flip b + (S - S') := by
    ext x
    simp only [sub_apply, add_apply, ContinuousLinearMap.flip_apply, map_sub]
    abel
  have hflip (T : V →L[ℝ] V →L[ℝ] V) (c : V) : ‖T.flip c‖ ≤ ‖T‖ * ‖c‖ :=
    (T.flip.le_opNorm c).trans_eq (by rw [ContinuousLinearMap.opNorm_flip])
  have hη : 0 ≤ η := (norm_nonneg _).trans hA
  have hL₀ : 0 ≤ L := T.opNorm_nonneg.trans hL
  refine (norm_firstOrderJetCoeff_sub_le _ _ _ _).trans ?_
  rw [hsplit]
  refine add_le_add hA ((norm_add₃_le).trans (add_le_add (add_le_add ?_ ?_) hS))
  · exact (hflip _ _).trans (by gcongr)
  · exact (hflip _ _).trans (by gcongr)

/-- **Jet coefficient fields of linearized operators are essentially bounded.** Let `U` carry almost
all of `μ`, let `J`, `J'`, `G'` be continuous in `(z, y)` on `U × V`, and let `u` be an almost
everywhere strongly measurable map along which all three are essentially bounded. For an essentially
bounded, almost everywhere strongly measurable `b`, the coefficient field `z ↦ (J(z, u z), J'(z, u
z)(·) b(z) + G'(z, u z))` is in `L^∞`. -/
theorem memLp_top_firstOrderJetCoeff_flip_add {μ : Measure (ℝ × ℝ)} {U : Set (ℝ × ℝ)}
    (hU : ∀ᵐ z ∂μ, z ∈ U) {J : ℝ × ℝ → V → V →L[ℝ] V} {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V}
    {G' : ℝ × ℝ → V → V →L[ℝ] V} (hJc : ContinuousOn (Function.uncurry J) (U ×ˢ Set.univ))
    (hJ'c : ContinuousOn (Function.uncurry J') (U ×ˢ Set.univ))
    (hG'c : ContinuousOn (Function.uncurry G') (U ×ˢ Set.univ))
    {u b : ℝ × ℝ → V} (hu : AEStronglyMeasurable u μ)
    (hb : AEStronglyMeasurable b μ) {B C : ℝ} {K L : ℝ≥0}
    (hJC : ∀ᵐ z ∂μ, ‖J z (u z)‖ ≤ C) (hJ'K : ∀ᵐ z ∂μ, ‖J' z (u z)‖ ≤ K)
    (hG'K : ∀ᵐ z ∂μ, ‖G' z (u z)‖ ≤ L) (hbB : ∀ᵐ z ∂μ, ‖b z‖ ≤ B) :
    MemLp (fun z ↦ firstOrderJetCoeff (J z (u z)) ((J' z (u z)).flip (b z) + G' z (u z))) ∞ μ := by
  refine memLp_top_of_bound ?_ (1 + C + (K * B + L)) ?_
  · have hΦ : Continuous fun q : (V →L[ℝ] V) × ((V →L[ℝ] V →L[ℝ] V) × V) × (V →L[ℝ] V) ↦
        firstOrderJetCoeff q.1 (q.2.1.1.flip q.2.1.2 + q.2.2) :=
      continuous_iff_continuousAt.2 fun q ↦ continuousAt_firstOrderJetCoeff
        continuous_fst.continuousAt
        ((((ContinuousLinearMap.flipₗᵢ ℝ V V V).continuous.comp continuous_snd.fst.fst).clm_apply
          continuous_snd.fst.snd).add continuous_snd.snd).continuousAt
    have hUu : ∀ᵐ z ∂μ, (z, u z) ∈ U ×ˢ Set.univ := hU.mono fun _ hz ↦ ⟨hz, Set.mem_univ _⟩
    have hy (Φ : ℝ × ℝ → V → V →L[ℝ] V)
        (hΦc : ContinuousOn (Function.uncurry Φ) (U ×ˢ Set.univ)) :
        AEStronglyMeasurable (fun z ↦ Φ z (u z)) μ :=
      hΦc.comp_aestronglyMeasurable (aestronglyMeasurable_id.prodMk hu) hUu
    -- Elaborate the composite before matching it with the goal: unifying the goal with an
    -- unknown composition `?g ∘ ?f` times out.
    exact (hΦ.comp_aestronglyMeasurable ((hy J hJc).prodMk
      ((hJ'c.comp_aestronglyMeasurable (aestronglyMeasurable_id.prodMk hu) hUu).prodMk hb
        |>.prodMk (hy G' hG'c))) :)
  · filter_upwards [hJC, hJ'K, hG'K, hbB] with z h₁ h₂ h₃ h₄
    exact norm_firstOrderJetCoeff_flip_add_le h₁ h₂ h₃ h₄

end TauCeti
