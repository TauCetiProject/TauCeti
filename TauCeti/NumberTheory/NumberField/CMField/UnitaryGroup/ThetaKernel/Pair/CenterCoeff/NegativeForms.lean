/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.RationalFramePeriod.AdelicStabilizer
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.CenterCoeff
import TauCeti.MeasureTheory.Group.ModularCharacter
import TauCeti.MeasureTheory.Group.OrbitCutoff.Stages
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ArchimedeanCoordinates.RationalFrame
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Pair.CompactStabilizer
import TauCeti.RepresentationTheory.Compact.InvariantFunctional

/-!
# Central coefficients of theta integrals at forms that are not negative

Let `V` split off a `p`-dimensional isotropic space with core `V₀`, and let `T` be a second framed
Hermitian space. The Fourier coefficient at `j β` along the center of the unipotent radical, of the
theta integral of `(V, T)`, is a sum over the rational frames `ξ` of `T` with Gram matrix `β`. Each
rational orbit of frames contributes the integral of the term of one frame `ξ` over `G(T)` modulo
the rational stabilizer of `ξ`. If `β` is not negative semidefinite at some infinite place `w`,
these integrals are zero under conditions on the archimedean weight and on the signs at `w`. The
reason is that the term factors through a functional of the core pair, and a compact group in the
adelic stabilizer of `ξ`, concentrated at `w`, has no invariant functional there. The matrix `β`
may be singular.

## Main results

* `TauCeti.IsotropicSplitting.thetaTerm_mul_of_mem_adelicFrameStabilizer`: the term of `ξ` under
  translation by the adelic stabilizer of `ξ`.
* `TauCeti.IsotropicSplitting.integral_thetaTerm_eq_zero_of_not_posSemidef_neg`: its integral modulo
  the rational stabilizer is zero.
* `TauCeti.IsotropicSplitting.centerCoeff_integral_eq_zero_of_not_posSemidef_neg`: the coefficient
  at `j β` is zero.

## Attribution

Adapted from `New.Exchange.homSlice_pairWeil_stabilizer_mul`,
`New.Exchange.integral_theta_pairWeil_stabilizer_eq_zero` and
`New.Exchange.centreCoeff_eq_zero_of_not_representedBy` in
`src/New/Determinant/Exchange/NegativeIndices.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean). The source assumes
that `β` is not of the form `-cᴴ c` at `w`, which is the same condition, and that `β` is invertible,
which is not needed here.
-/

public noncomputable section

open Matrix MeasureTheory NumberField TauCeti.GlobalNumberFields
  TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NumberField.AdeleRing ComplexOrder

namespace TauCeti.IsotropicSplitting

open ReproducingModel WeilData FramedHermitianSpace

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n₀ n' p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype n'] [DecidableEq n'] [Fintype p]
  [DecidableEq p] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {s' : n' → ℤˣ} {V : FramedHermitianSpace E s}
  {V₀ : FramedHermitianSpace E s₀} (D : IsotropicSplitting V.gram V₀.gram p)
  (T : FramedHermitianSpace E s') {Φ : CMType E} (W : WeilData Φ)
  (μ : Measure (((n' × p → InfiniteAdeleRing E) × (n' × p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (n' × p)).rationalVectors.range))
  {θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ} {θ₀ : W.spaceOfData (pairSigns s' s₀) →L[ℂ] ℂ}
  (a b : normOneAutomorphicCharacters E) {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7)

variable [IsProbabilityMeasure μ] [μ.IsAddRightInvariant]
  (hθ : IsLatticeInvariant (V.hom T).rationalVectors θ)
  {ν₀ : Measure (((n' × n₀ → InfiniteAdeleRing E) × (n' × n₀ → 𝔸ᶠ[E])) ⧸
    (V₀.hom T).rationalVectors.range)}
  [IsProbabilityMeasure ν₀] [ν₀.IsAddRightInvariant]
  (hθ₀ : IsThetaFunctional (V₀.hom T).rationalVectors ν₀ θ₀)

omit [IsProbabilityMeasure μ] in
include hθ hθ₀ in
/-- For `k` in the adelic stabilizer of `ξ`, the term of `ξ` at `(g, k h)` is
`θ₀(ω_{a,b}(1, k) F)`, where `F` is the slice at `x_T⁻¹ ξ` of the translate of the datum by
`(g, h)`. -/
theorem thetaTerm_mul_of_mem_adelicFrameStabilizer (f : W.spaceOfData (pairSigns s' s))
    (g : adelicUnitaryGroup E s) (ξ : Matrix n' p E) {k : adelicUnitaryGroup E s'}
    (hk : k ∈ T.adelicFrameStabilizer ξ) (h : adelicUnitaryGroup E s') :
    D.thetaTerm T W μ θ θ₀ (a * normOneAutomorphicRestriction W.υ ^ Fintype.card p) b h₄ h₇ f g ξ
        (k * h) =
      θ₀ (W.pairWeilRep s₀ s' a b h₄ h₇ (1, k) (D.homSlice T W μ θ θ₀ (T.rationalFrameCoords ξ)
        (W.pairWeilRep s s' (a * normOneAutomorphicRestriction W.υ ^ Fintype.card p) b h₄ h₇ (g, h)
          f))) := by
  have hk' := T.mem_adelicFrameStabilizer_iff.1 (inv_mem hk)
  have h_coords : (((T.frame.1⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _),
      ((T.frame.2⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _)) =
        T.rationalFrameCoords ξ := by
    ext <;> simp
  -- `ω(g, k h) = ω(1, k) ∘ ω(g, h)`, and the slice of `ω(1, k)` is `ω₀(1, k)` times a scalar.
  have h_split : W.pairWeilRep s s' (a * normOneAutomorphicRestriction W.υ ^ Fintype.card p) b h₄ h₇
      (g, k * h) f = W.pairWeilRep s s' (a * normOneAutomorphicRestriction W.υ ^ Fintype.card p) b
        h₄ h₇ (1, k) (W.pairWeilRep s s' (a * normOneAutomorphicRestriction W.υ ^ Fintype.card p) b
          h₄ h₇ (g, h) f) := by
    rw [← mul_apply_eq_comp, ← map_mul, Prod.mk_mul_mk, one_mul]
  rw [thetaTerm_def, h_coords, h_split, D.homSlice_pairWeilRep_one_left T W μ hθ h₄ h₇ hθ₀,
    mul_div_cancel_right]
  exact congrArg (fun Z ↦ θ₀ (W.pairWeilRep s₀ s' a b h₄ h₇ (1, k) (D.homSlice T W μ θ θ₀ Z _)))
    (Prod.ext hk'.1 hk'.2)

omit [IsProbabilityMeasure μ] in
include hθ hθ₀ in
/-- Suppose that at some infinite place `w` the Gram matrix of the frame `ξ` is not negative
semidefinite, that the weight `γ w` of `a` is less than the number of positive signs of `V₀`, and
that `T` has at least as many negative signs as `V₀` has, plus the dimension of the isotropic
space. Then the integral of the term of `ξ` over the quotient of `G(s')` by the rational stabilizer
of `ξ` is zero. -/
theorem integral_thetaTerm_eq_zero_of_not_posSemidef_neg
    {ν : Measure (adelicUnitaryGroup E s')} [ν.IsHaarMeasure] {γ : InfinitePlace E → ℤ}
    (ha : ∀ u : normOneIdeles (maximalRealSubfield E) E,
      IdeleGroup.toFiniteIdele (𝓞 E) E u.val = 1 → (a.val u : ℂ) = Φ.normOneWeightCharacter γ u)
    (f : W.spaceOfData (pairSigns s' s)) (g : adelicUnitaryGroup E s) (ξ : Matrix n' p E)
    {w : InfinitePlace E} (hξ : ¬ (-((ξᴴ * T.gram * ξ).map (Φ.embedding w))).PosSemidef)
    (hγ : γ w < (Fintype.card {i // s₀ i = 1} : ℤ))
    (hcard : Fintype.card p + Fintype.card {i // s₀ i = -1} ≤ Fintype.card {i // s' i = -1}) :
    ∫ h, D.thetaTerm T W μ θ θ₀ (a * normOneAutomorphicRestriction W.υ ^ Fintype.card p) b h₄ h₇
      f g ξ h ∂(T.rationalFrameStabilizer ξ).cutoffMeasure ν = 0 := by
  classical
  obtain ⟨u, hu⟩ := W.exists_forall_pairWeilRep_ofFockUnitaryAt_apply_eq_imp_eq_zero (s := s₀)
    a b h₄ h₇ ha hγ ((T.rationalFrameCoords ξ).1.map (Φ.infiniteAdeleToComplex w))
    (by rwa [T.conjTranspose_mul_signMatrix_mul_map_rationalFrameCoords_fst]) hcard
  -- `K` is the compact stabilizer of `u ξ` at `w`; conjugated by `ι u` it maps to the adelic
  -- stabilizer of `ξ`.
  let K := Fock.compactFrameStabilizer s' (((u : GL n' ℂ) : Matrix n' n' ℂ) *
    (T.rationalFrameCoords ξ).1.map (Φ.infiniteAdeleToComplex w))
  let ι := adelicUnitaryGroup.ofFockUnitaryAt Φ w s'
  obtain ⟨t, ht⟩ : ∃ t : K →ₜ* T.adelicFrameStabilizer ξ,
      ∀ k, (t k : adelicUnitaryGroup E s') = (ι u)⁻¹ * ι k * ι u :=
    T.exists_compactFrameStabilizer_hom_adelicFrameStabilizer Φ w u ξ
  borelize ↥K
  have hS := T.isClosed_adelicFrameStabilizer ξ
  have : LocallyCompactSpace (adelicUnitaryGroup E s') :=
    (adelicUnitaryGroup.isClosedEmbedding_toMatrixProd (E := E) s').locallyCompactSpace
  have : LocallyCompactSpace (T.adelicFrameStabilizer ξ) := hS.locallyCompactSpace
  -- Every bounded functional has mean zero over the orbits of `K`.
  let ρ := (W.pairWeilRep s₀ s' a b h₄ h₇).res
    ⟨(MonoidHom.inr _ _).comp (ι.toMonoidHom.comp K.subtype),
      continuous_const.prodMk (ι.continuous_toFun.comp continuous_subtypeVal)⟩
  have hρ_apply (k : K) (v : W.spaceOfData (pairSigns s' s₀)) :
      ρ k v = W.pairWeilRep s₀ s' a b h₄ h₇ (1, ι k) v := by
    rw [ContinuousRep.res_apply]
    -- `ρ` restricts along `k ↦ (1, ι k)`; its underlying map is this composite by definition.
    rfl
  have hρ := ρ.integral_apply_eq_zero_of_forall_invariant_eq_zero fun ℓ hℓ ↦ hu ℓ fun k hk f ↦ by
    simpa only [hρ_apply] using hℓ ⟨k, hk⟩ f
  simp only [hρ_apply] at hρ
  refine Subgroup.integral_cutoffMeasure_eq_zero_of_mean ν (by fun_prop) (fun δ hδ h ↦ ?_) hS
    (T.rationalFrameStabilizer_le_adelicFrameStabilizer ξ) Measure.haar (haarProb K) (fun _ k ↦ t k)
    (fun _ ↦ t.continuous_toFun.measurable) 1 (fun _ k ↦ ?_) (a := 0) (by simp) fun k h ↦ ?_
  · obtain ⟨δ, hδξ, rfl⟩ := (T.mem_rationalFrameStabilizer_iff ξ δ).1 hδ
    simpa only [show ((δ : GL n' E) : Matrix n' n' E) * ξ = ξ from hδξ] using
      D.thetaTerm_mul_rationalEmbedding_mul T W μ
        (a * normOneAutomorphicRestriction W.υ ^ Fintype.card p) b h₄ h₇ hθ hθ₀ δ f g ξ h
  · -- The modular character of `S` is trivial on the compact image of `K`.
    rw [Measure.map_right_mul_eq_modularCharacter_smul_of_regular,
      modularCharacter_eq_one_of_mem_of_isCompact (K := t.toMonoidHom.range)
        (isCompact_range t.continuous_toFun) (show t k ∈ _ from ⟨k, rfl⟩)]
  · rw [zero_smul, ← hρ
      (θ₀.comp ((W.pairWeilRep s₀ s' a b h₄ h₇).toContRepresentation (1, k * (ι u)⁻¹)))
      (W.pairWeilRep s₀ s' a b h₄ h₇ (1, ι u) (D.homSlice T W μ θ θ₀ (T.rationalFrameCoords ξ)
        (W.pairWeilRep s s' (a * normOneAutomorphicRestriction W.υ ^ Fintype.card p) b h₄ h₇ (g, h)
          f)))]
    refine integral_congr_ae (.of_forall fun c ↦ ?_)
    dsimp only
    rw [D.thetaTerm_mul_of_mem_adelicFrameStabilizer T W μ a b h₄ h₇ hθ hθ₀ f g ξ (k * t c).prop]
    simp only [Subgroup.coe_mul, ht, ContinuousLinearMap.comp_apply,
      ContinuousRep.toContRepresentation_apply, ← mul_apply_eq_comp, ← map_mul, Prod.mk_mul_mk,
      mul_one, mul_assoc]

include hθ hθ₀ in
/-- **Vanishing of the central coefficients at the forms that are not negative.** Let `β` be a
matrix whose image at some infinite place `w` is not negative semidefinite. Suppose that
`a` has archimedean weight `γ` with `γ w` less than the number of positive signs of `V₀`, and that
`T` has at least as many negative signs as `V₀` has, plus the dimension of the isotropic space.
Let `f` have integrable terms at `g` against the rational-points cutoff measure of `ν`. Then the
coefficient at `j β` along the center of the unipotent radical of the theta integral of `(V, T)`,
with first character `a υ₁^p`, is zero. The case that `β` is not the Gram matrix of any
rational frame of `T` is included. -/
theorem centerCoeff_integral_eq_zero_of_not_posSemidef_neg
    {ν : Measure (adelicUnitaryGroup E s')} [ν.IsHaarMeasure] {γ : InfinitePlace E → ℤ}
    (ha : ∀ u : normOneIdeles (maximalRealSubfield E) E,
      IdeleGroup.toFiniteIdele (𝓞 E) E u.val = 1 → (a.val u : ℂ) = Φ.normOneWeightCharacter γ u)
    {f : W.spaceOfData (pairSigns s' s)} {g : adelicUnitaryGroup E s}
    (hf : D.HasIntegrableTerms T W μ θ θ₀ (a * normOneAutomorphicRestriction W.υ ^ Fintype.card p) b
      h₄ h₇ (T.rationalPoints.cutoffMeasure ν) f g 1)
    {β : Matrix p p E} {w : InfinitePlace E}
    (hβw : ¬ (-(β.map (Φ.embedding w))).PosSemidef)
    (hγ : γ w < (Fintype.card {i // s₀ i = 1} : ℤ))
    (hcard : Fintype.card p + Fintype.card {i // s₀ i = -1} ≤ Fintype.card {i // s' i = -1}) :
    D.centerCoeff (W.j • β) (fun k ↦ ∫ h, θ (W.pairWeilRep s s'
      (a * normOneAutomorphicRestriction W.υ ^ Fintype.card p) b h₄ h₇ (k, h) f)
        ∂T.rationalPoints.cutoffMeasure ν) g = 0 := by
  classical
  set a' := a * normOneAutomorphicRestriction W.υ ^ Fintype.card p
  -- The coefficient is the sum of the integrals of the terms of the frames with Gram matrix `β`.
  have h_tsum := D.centerCoeff_integral_eq_tsum T W μ a' b h₄ h₇ hθ hθ₀ hf
    aestronglyMeasurable_one β
  simp only [Pi.one_apply, mul_one] at h_tsum
  rw [h_tsum]
  have hf' := (D.hasIntegrableTerms_iff T W μ θ θ₀ a' b h₄ h₇ _ f g 1).mp hf
  simp only [Pi.one_apply, mul_one] at hf'
  -- Each orbit of frames contributes the integral of one term modulo its rational stabilizer.
  exact T.tsum_integral_gramFiber_eq_zero β (D.thetaTerm T W μ θ θ₀ a' b h₄ h₇ f g)
    (fun ξ _ ↦ (D.continuous_thetaTerm T W μ θ θ₀ a' b h₄ h₇ f g ξ).measurable)
    (fun γ ξ _ h ↦ D.thetaTerm_mul_rationalEmbedding_mul T W μ a' b h₄ h₇ hθ hθ₀ γ f g ξ h)
    ((lintegral_mono fun h ↦ tsum_comp_le_tsum_of_injective Subtype.val_injective fun ξ ↦
      ‖D.thetaTerm T W μ θ θ₀ a' b h₄ h₇ f g ξ h‖ₑ).trans_lt hf')
    fun ξ hξ ↦ D.integral_thetaTerm_eq_zero_of_not_posSemidef_neg T W μ a b h₄ h₇ hθ hθ₀ ha f g ξ
      (by rwa [hξ]) hγ hcard

end TauCeti.IsotropicSplitting
