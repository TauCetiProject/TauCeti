/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Terry.UnitaryVectorPetersson.Decay

/-!
# The all-cusp unitary vector-valued Petersson inner product

This module constructs the integrable mixed density and its positive-definite Petersson
pairing, with fundamental-domain, restriction, scalar and coefficient-transport formulas.
-/

public section

noncomputable section

open Filter MeasureTheory UpperHalfPlane Complex
open Matrix.SpecialLinearGroup

open scoped ComplexConjugate MatrixGroups ModularForm Topology Manifold Pointwise

namespace TauCeti
namespace UnitaryVectorPetersson

variable {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- The vector-valued Petersson density associated to the supplied Hermitian form. -/
def density (H : InvariantHermitianData Γ V) (k : ℤ) (F G : ℍ → V) (τ : ℍ) : ℂ :=
  H.form (F τ) (G τ) * (τ.im : ℂ) ^ k

namespace density

variable (H : InvariantHermitianData Γ V) (k : ℤ) (F G : ℍ → V)

omit [Γ.FiniteIndex] in
@[simp]
theorem zero_left : density H k 0 G = 0 := by
  funext τ
  simp [density]

omit [Γ.FiniteIndex] in
@[simp]
theorem zero_right : density H k F 0 = 0 := by
  funext τ
  simp [density]

omit [Γ.FiniteIndex] in
theorem add_left (F₁ F₂ : ℍ → V) :
    density H k (F₁ + F₂) G = density H k F₁ G + density H k F₂ G := by
  funext τ
  simp [density, add_mul]

omit [Γ.FiniteIndex] in
theorem add_right (G₁ G₂ : ℍ → V) :
    density H k F (G₁ + G₂) = density H k F G₁ + density H k F G₂ := by
  funext τ
  simp [density]
  ring

omit [Γ.FiniteIndex] in
theorem smul_left (c : ℂ) :
    density H k (c • F) G = conj c • density H k F G := by
  funext τ
  simp [density, mul_assoc]

omit [Γ.FiniteIndex] in
theorem smul_right (c : ℂ) :
    density H k F (c • G) = c • density H k F G := by
  funext τ
  simp [density, mul_assoc]

omit [Γ.FiniteIndex] in
theorem conj_symm (τ : ℍ) : conj (density H k G F τ) = density H k F G τ := by
  simp [density, map_mul, H.isSymm.eq (G τ) (F τ), mul_comm]

omit [Γ.FiniteIndex] in
theorem representation_invariant (γ : Γ) (τ : ℍ) :
    H.form (H.action γ (F τ)) (H.action γ (G τ)) =
      H.form (F τ) (G τ) :=
  H.invariant γ (F τ) (G τ)

/-- The actual Petersson density is invariant under `Γ`.  This combines the supplied
`H`-unitarity with the imaginary-part transformation law; it does not identify the ambient
norm on `V` with the norm induced by `H`. -/
theorem automorphic_invariant (F G : ActualCuspFunction H k) (γ : Γ) (τ : ℍ) :
    density H k F G (γ • τ) = density H k F G τ := by
  change density H k F G ((γ : SL(2, ℤ)) • τ) = density H k F G τ
  rw [density, density,
    show H.form (F ((γ : SL(2, ℤ)) • τ)) (G ((γ : SL(2, ℤ)) • τ)) = _ from
      F.form_transform H k G γ τ,
    ← mapGL_smul, UpperHalfPlane.im_smul_eq_div_normSq, Complex.ofReal_div,
    Complex.normSq_eq_conj_mul_self, div_zpow]
  have hd : UpperHalfPlane.denom (mapGL ℝ (γ : SL(2, ℤ))) τ ≠ 0 :=
    UpperHalfPlane.denom_ne_zero _ _
  have hnorm :
      (conj (UpperHalfPlane.denom (mapGL ℝ (γ : SL(2, ℤ))) τ) *
        UpperHalfPlane.denom (mapGL ℝ (γ : SL(2, ℤ))) τ) ^ k ≠ 0 := by
    exact zpow_ne_zero k (by simp [hd])
  field_simp
  simp [Matrix.SpecialLinearGroup.det_mapGL]

omit [Γ.FiniteIndex] in
theorem self_eq_zero_iff (τ : ℍ) : density H k F F τ = 0 ↔ F τ = 0 := by
  rw [density, mul_eq_zero]
  simp only [H.definite]
  refine or_iff_left ?_
  exact zpow_ne_zero k (Complex.ofReal_ne_zero.mpr (ne_of_gt τ.im_pos))

omit [Γ.FiniteIndex] in
/-- The self-density is the complex embedding of its nonnegative real diagonal. -/
theorem self_eq_ofReal (τ : ℍ) :
    density H k F F τ =
      (((H.form (F τ) (F τ)).re * τ.im ^ k : ℝ) : ℂ) := by
  obtain ⟨r, _hr, hform⟩ := H.diagonal_nonneg (F τ)
  rw [density, hform, Complex.ofReal_re]
  push_cast
  rfl

omit [Γ.FiniteIndex] in
/-- The real self-density is pointwise nonnegative. -/
theorem self_re_nonneg (τ : ℍ) : 0 ≤ (density H k F F τ).re := by
  rw [self_eq_ofReal, ofReal_re]
  apply mul_nonneg
  · obtain ⟨r, hr, hform⟩ := H.diagonal_nonneg (F τ)
    simpa [hform] using hr
  · exact zpow_nonneg τ.im_pos.le k

omit [Γ.FiniteIndex] in
/-- The density of two continuous vector-valued functions is continuous in finite dimension. -/
theorem continuous [FiniteDimensional ℂ V] (hF : Continuous F) (hG : Continuous G) :
    Continuous (density H k F G) := by
  unfold density
  apply (H.continuous_form_comp hF hG).mul
  apply Continuous.zpow₀
  · fun_prop
  · intro τ
    exact Or.inl (Complex.ofReal_ne_zero.mpr (ne_of_gt τ.im_pos))

/-- The actual density after transport to a cusp is continuous. -/
theorem continuous_weightSlash [FiniteDimensional ℂ V]
    (F G : ActualCuspFunction H k) (σ : SL(2, ℤ)) :
    Continuous (density H k (weightSlash k σ F) (weightSlash k σ G)) := by
  exact continuous H k _ _
    (weightSlash_continuous k σ F.holomorphic.continuous)
    (weightSlash_continuous k σ G.holomorphic.continuous)

/-- The Hermitian factor of an actual transported density has positive exponential decay.
Only one argument needs its quantitative decay estimate; cusp vanishing bounds the other. -/
theorem exists_pos_exp_decay_form_weightSlash [FiniteDimensional ℂ V]
    (F G : ActualCuspFunction H k) (σ : SL(2, ℤ)) :
    ∃ c : ℝ, 0 < c ∧
      (fun τ ↦ H.form (weightSlash k σ F τ) (weightSlash k σ G τ)) =O[atImInfty]
        fun τ ↦ Real.exp (-c * τ.im) := by
  obtain ⟨c, hc, hF⟩ := F.exists_pos_exp_decay_weightSlash H k σ
  have hG : weightSlash k σ G =O[atImInfty] fun _ ↦ (1 : ℝ) :=
    (G.tendsto_weightSlash_atImInfty H k σ).isBigO_one ℝ
  obtain ⟨A, hA, hFA⟩ := hF.exists_pos
  obtain ⟨B, _hB, hGB⟩ := hG.exists_pos
  obtain ⟨C, hC, hform⟩ := H.exists_form_norm_bound
  refine ⟨c, hc, Asymptotics.IsBigO.of_bound (C * A * B) ?_⟩
  filter_upwards [hFA.bound, hGB.bound] with τ hFτ hGτ
  calc
    ‖H.form (weightSlash k σ F τ) (weightSlash k σ G τ)‖ ≤
        C * ‖weightSlash k σ F τ‖ * ‖weightSlash k σ G τ‖ := hform _ _
    _ ≤ C * (A * ‖Real.exp (-c * τ.im)‖) * (B * ‖(1 : ℝ)‖) := by gcongr
    _ = (C * A * B) * ‖Real.exp (-c * τ.im)‖ := by
      simp only [norm_one, mul_one]
      ring

/-- The complete actual Petersson density has positive exponential decay.  The integer weight
factor is absorbed by half of the decay rate furnished by the spectral expansion. -/
theorem exists_pos_exp_decay_weightSlash [FiniteDimensional ℂ V]
    (F G : ActualCuspFunction H k) (σ : SL(2, ℤ)) :
    ∃ c : ℝ, 0 < c ∧
      density H k (weightSlash k σ F) (weightSlash k σ G) =O[atImInfty]
        fun τ ↦ Real.exp (-c * τ.im) := by
  obtain ⟨c, hc, hform⟩ := exists_pos_exp_decay_form_weightSlash H k F G σ
  let d := c / 2
  have hd : 0 < d := div_pos hc (by norm_num)
  have hpolyR : (fun τ : ℍ ↦ τ.im ^ k) =O[atImInfty]
      fun τ ↦ Real.exp (d * τ.im) := by
    rw [UpperHalfPlane.atImInfty]
    exact ((isLittleO_zpow_exp_pos_mul_atTop k hd).isBigO.comp_tendsto
      tendsto_comap).congr (fun _ ↦ rfl) (fun _ ↦ rfl)
  obtain ⟨A, _hA, hpolyA⟩ := hpolyR.exists_pos
  have hpolyC : (fun τ : ℍ ↦ (τ.im : ℂ) ^ k) =O[atImInfty]
      fun τ ↦ Real.exp (d * τ.im) := by
    refine Asymptotics.IsBigO.of_bound A ?_
    filter_upwards [hpolyA.bound] with τ hτ
    simpa only [norm_zpow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos τ.im_pos] using hτ
  refine ⟨d, hd, (hform.mul hpolyC).congr (fun _ ↦ rfl) (fun τ ↦ ?_)⟩
  rw [← Real.exp_add]
  congr 1
  dsimp only [d]
  ring

/-- The paired density of two actual cusp functions is integrable on the standard fundamental
domain after transport to every cusp.  Integrability is derived from actual exponential decay,
not included among the hypotheses of `ActualCuspFunction`. -/
theorem integrableOn_weightSlash_fd [FiniteDimensional ℂ V]
    (F G : ActualCuspFunction H k) (σ : SL(2, ℤ)) :
    IntegrableOn (density H k (weightSlash k σ F) (weightSlash k σ G))
      ModularGroup.fd (volume : Measure ℍ) := by
  let f := density H k (weightSlash k σ F) (weightSlash k σ G)
  have hfcont : Continuous f := continuous_weightSlash H k F G σ
  have hfzero : UpperHalfPlane.IsZeroAtImInfty f :=
    UpperHalfPlane.IsZeroAtImInfty.of_exp_decay
      (exists_pos_exp_decay_weightSlash H k F G σ)
  have hfpoly : f =O[atImInfty] fun τ ↦ τ.im ^ (0 : ℝ) :=
    (hfzero.isBigO_one ℝ).congr_right fun τ ↦ by simp
  obtain ⟨C, hC⟩ :=
    ModularGroup.exists_bound_fundamental_domain_of_isBigO hfcont hfpoly
  refine IntegrableOn.of_bound ModularGroup.volume_fd_lt_top
    hfcont.aestronglyMeasurable.restrict C ?_
  filter_upwards [ae_restrict_mem ModularGroup.isClosed_fd.measurableSet]
    with τ hτ
  simpa using hC τ hτ

end density

omit [Γ.FiniteIndex] in
/-- Pulling back the Gram form makes an arbitrary invertible coordinate change pointwise
isometric for the Petersson density. -/
theorem density_transport (H : InvariantHermitianData Γ V) (P : V ≃ₗ[ℂ] W) (k : ℤ)
    (F G : ℍ → V) :
    density (H.transport P) k (fun τ ↦ P (F τ)) (fun τ ↦ P (G τ)) = density H k F G := by
  funext τ
  simp [density, InvariantHermitianData.transport, InvariantHermitianData.pullbackForm]

omit [Γ.FiniteIndex] in
/-- Applying one representation element to both values preserves the density of arbitrary
functions. -/
theorem density_action (H : InvariantHermitianData Γ V) (k : ℤ) (γ : Γ) (F G : ℍ → V) :
    density H k (fun τ ↦ H.action γ (F τ)) (fun τ ↦ H.action γ (G τ)) = density H k F G := by
  funext τ
  simp only [density]
  rw [H.invariant_action]

omit [Γ.FiniteIndex] in
/-- For the standard scalar Hermitian data, the vector density is exactly Mathlib's native
Petersson integrand, with no normalising factor. -/
theorem density_standardScalar (k : ℤ) (F G : ℍ → ℂ) :
    density (InvariantHermitianData.standardScalar Γ) k F G =
      UpperHalfPlane.petersson k F G := by
  funext τ
  simp only [density, UpperHalfPlane.petersson, InvariantHermitianData.standardScalar,
    innerₛₗ_apply_apply, RCLike.inner_apply]
  ring

/-- Simultaneously slashing actual cusp functions by an element of `Γ` preserves the density. -/
theorem density_weightSlash_subgroup (H : InvariantHermitianData Γ V) (k : ℤ)
    (F G : ActualCuspFunction H k) (γ : Γ) :
    density H k (weightSlash k γ F) (weightSlash k γ G) = density H k F G := by
  rw [F.weightSlash_subgroup_eq_representation H k γ,
    G.weightSlash_subgroup_eq_representation H k γ]
  funext τ
  simp only [density]
  rw [H.invariant_action]

omit [Γ.FiniteIndex] in
/-- The density of functions valued in a subspace and its native `H`-orthogonal complement
vanishes pointwise. -/
theorem density_eq_zero_of_valuesIn_orthogonal (H : InvariantHermitianData Γ V) (k : ℤ)
    (S : Submodule ℂ V) (F G : ℍ → V) (hF : ∀ τ, F τ ∈ S)
    (hG : ∀ τ, G τ ∈ S.orthogonalBilin H.form) (τ : ℍ) :
    density H k F G τ = 0 := by
  rw [density, (Submodule.mem_orthogonalBilin.mp (hG τ)) (F τ) (hF τ), zero_mul]

/-- The vector-valued Petersson pairing over an arbitrary measurable domain. -/
def pairing (H : InvariantHermitianData Γ V) (k : ℤ) (D : Set ℍ)
    (F G : ℍ → V) : ℂ :=
  ∫ τ in D, density H k F G τ

/-- The actual vector-valued density descends to the effective image of `Γ` in
`PSL(2, ℤ)`.  This is the group that acts faithfully on the upper half-plane. -/
@[simp]
theorem density_psl_smul_of_mem (H : InvariantHermitianData Γ V) (k : ℤ)
    (F G : ActualCuspFunction H k)
    (g : Γ.map (QuotientGroup.mk' (Subgroup.center SL(2, ℤ)))) (τ : ℍ) :
    density H k F G ((g : PSL(2, ℤ)) • τ) = density H k F G τ := by
  obtain ⟨γ, hγ, hg⟩ := g.property
  rw [← hg]
  exact density.automorphic_invariant H k F G ⟨γ, hγ⟩ τ

/-- The vector-valued Petersson integral is independent of the choice of fundamental
domain for the effective image of `Γ` in `PSL(2, ℤ)`.  No integrability premise is needed:
this is the native fundamental-domain change theorem applied to the descended density. -/
theorem pairing_eq_of_isFundamentalDomain (H : InvariantHermitianData Γ V) (k : ℤ)
    (F G : ActualCuspFunction H k) {S T : Set ℍ}
    (hS : MeasureTheory.IsFundamentalDomain
      (Γ.map (QuotientGroup.mk' (Subgroup.center SL(2, ℤ)))) S volume)
    (hT : MeasureTheory.IsFundamentalDomain
      (Γ.map (QuotientGroup.mk' (Subgroup.center SL(2, ℤ)))) T volume) :
    pairing H k S F G = pairing H k T F G :=
  hS.setIntegral_eq hT fun g τ ↦ density_psl_smul_of_mem H k F G g τ

/-- The canonical effective fundamental domain tiled by the chosen representatives of
`SL(2, ℤ) / Γ.withCenter`. -/
def effectiveDomain (Γ : Subgroup SL(2, ℤ)) : Set ℍ :=
  ⋃ q : SL(2, ℤ) ⧸ Γ.withCenter, ((q.out : SL(2, ℤ)))⁻¹ • ModularGroup.fdo

/-- The finite-coset tiled domain is a fundamental domain for the effective image of `Γ`. -/
theorem isFundamentalDomain_effectiveDomain (Γ : Subgroup SL(2, ℤ)) :
    MeasureTheory.IsFundamentalDomain
      (Γ.map (QuotientGroup.mk' (Subgroup.center SL(2, ℤ))))
      (effectiveDomain Γ) volume := by
  exact ModularGroup.isFundamentalDomain_iUnion_out_inv_smul_fdo_withCenter Γ

omit [Γ.FiniteIndex] in
/-- The scalar comparison pairing over any domain is Mathlib's native Petersson integral. -/
theorem pairing_standardScalar (k : ℤ) (D : Set ℍ) (F G : ℍ → ℂ) :
    pairing (InvariantHermitianData.standardScalar Γ) k D F G =
      UpperHalfPlane.peterssonInner k D F G := by
  rw [pairing, UpperHalfPlane.peterssonInner_def, density_standardScalar]

omit [Γ.FiniteIndex] in
/-- Integrating two pointwise orthogonal functions gives zero, with no integrability premise. -/
theorem pairing_eq_zero_of_pointwise_orthogonal (H : InvariantHermitianData Γ V) (k : ℤ)
    (D : Set ℍ) (S : Submodule ℂ V) (F G : ℍ → V) (hF : ∀ τ, F τ ∈ S)
    (hG : ∀ τ, G τ ∈ S.orthogonalBilin H.form) :
    pairing H k D F G = 0 := by
  simp only [pairing]
  apply integral_eq_zero_of_ae
  exact ae_of_all _ fun τ ↦ density_eq_zero_of_valuesIn_orthogonal H k S F G hF hG τ

omit [Γ.FiniteIndex] in
/-- Isometry of the actual integral under the pulled-back Gram form. -/
theorem pairing_transport (H : InvariantHermitianData Γ V) (P : V ≃ₗ[ℂ] W) (k : ℤ)
    (D : Set ℍ) (F G : ℍ → V) :
    pairing (H.transport P) k D (fun τ ↦ P (F τ)) (fun τ ↦ P (G τ)) =
      pairing H k D F G := by
  simp only [pairing, density_transport]

omit [Γ.FiniteIndex] in
/-- Slashing both arguments pulls the density back along the corresponding action on `ℍ`. -/
theorem density_weightSlash_apply (H : InvariantHermitianData Γ V) (k : ℤ)
    (F G : ℍ → V) (γ : SL(2, ℤ)) (τ : ℍ) :
    density H k (weightSlash k γ F) (weightSlash k γ G) τ =
      density H k F G (γ • τ) := by
  unfold density weightSlash
  rw [H.form.map_smulₛₗ]
  simp only [LinearMap.smul_apply]
  rw [(H.form (F (γ • τ))).map_smul]
  simp only [starRingEnd_apply, map_zpow₀]
  rw [← mapGL_smul, UpperHalfPlane.im_smul_eq_div_normSq, Complex.ofReal_div,
    Complex.normSq_eq_conj_mul_self, div_zpow]
  have hd : UpperHalfPlane.denom (mapGL ℝ γ) τ ≠ 0 :=
    UpperHalfPlane.denom_ne_zero _ _
  simp only [Matrix.SpecialLinearGroup.det_mapGL]
  norm_num
  rw [mul_zpow]
  field_simp

omit [Γ.FiniteIndex] in
/-- Changing variables identifies a level-one slash summand with the integral over the
corresponding translate of the open fundamental domain. -/
theorem pairing_weightSlash_fd_eq_smul_fdo (H : InvariantHermitianData Γ V) (k : ℤ)
    (F G : ℍ → V) (γ : SL(2, ℤ)) :
    pairing H k ModularGroup.fd (weightSlash k γ F) (weightSlash k γ G) =
      pairing H k (γ • ModularGroup.fdo) F G := by
  rw [pairing, pairing, MeasureTheory.setIntegral_congr_set ModularGroup.fd_ae_eq_fdo]
  rw [ModularGroup.sl_smul_set, ← Set.image_smul,
    (measurePreserving_smul (γ : GL (Fin 2) ℝ) volume).setIntegral_image_emb
      (measurableEmbedding_const_smul _) _ _]
  apply integral_congr_ae
  exact ae_of_all _ fun τ ↦ density_weightSlash_apply H k F G γ τ

/-- The actual density is integrable on every tile of the effective finite-coset domain. -/
theorem density_integrableOn_smul_fdo [FiniteDimensional ℂ V]
    (H : InvariantHermitianData Γ V) (k : ℤ) (F G : ActualCuspFunction H k)
    (γ : SL(2, ℤ)) :
    IntegrableOn (density H k F G) (γ • ModularGroup.fdo) volume := by
  rw [ModularGroup.sl_smul_set, ← Set.image_smul,
    (measurePreserving_smul (γ : GL (Fin 2) ℝ) volume).integrableOn_image
      (measurableEmbedding_const_smul _)]
  refine ((density.integrableOn_weightSlash_fd H k F G γ).mono_set
    ModularGroup.fdo_subset_fd).congr_fun (fun τ _ ↦ ?_)
    ModularGroup.isOpen_fdo.measurableSet
  simpa only [Function.comp_apply, ModularGroup.sl_moeb] using
    density_weightSlash_apply H k F G γ τ

omit [Γ.FiniteIndex] in
/-- Restricting the representation data does not change the pointwise density or its integral. -/
theorem pairing_restrict_data {Γ' : Subgroup SL(2, ℤ)} (H : InvariantHermitianData Γ V)
    (hle : Γ' ≤ Γ) (k : ℤ) (D : Set ℍ) (F G : ℍ → V) :
    pairing (H.restrict hle) k D F G = pairing H k D F G := by
  rfl

/-- Simultaneously slashing actual cusp functions by an element of `Γ` preserves their pairing
over every domain. -/
theorem pairing_weightSlash_subgroup (H : InvariantHermitianData Γ V) (k : ℤ)
    (D : Set ℍ) (F G : ActualCuspFunction H k) (γ : Γ) :
    pairing H k D (weightSlash k γ F) (weightSlash k γ G) = pairing H k D F G := by
  simp only [pairing, density_weightSlash_subgroup]

omit [Γ.FiniteIndex] in
/-- A common constant representation action preserves the pairing of arbitrary functions. -/
theorem pairing_action (H : InvariantHermitianData Γ V) (k : ℤ) (D : Set ℍ) (γ : Γ)
    (F G : ℍ → V) :
    pairing H k D (fun τ ↦ H.action γ (F τ)) (fun τ ↦ H.action γ (G τ)) =
      pairing H k D F G := by
  simp only [pairing, density_action]

/-- Orthogonality of the actual pointwise-valued cusp subspaces. -/
theorem pairing_eq_zero_of_valuesIn_orthogonal (H : InvariantHermitianData Γ V) (k : ℤ)
    (D : Set ℍ) (S : Submodule ℂ V) (F G : ActualCuspFunction H k)
    (hF : F ∈ ActualCuspFunction.valuesIn H k S)
    (hG : G ∈ ActualCuspFunction.valuesIn H k (S.orthogonalBilin H.form)) :
    pairing H k D F G = 0 := by
  exact pairing_eq_zero_of_pointwise_orthogonal H k D S F G
    ((ActualCuspFunction.mem_valuesIn_iff H k S F).mp hF)
    ((ActualCuspFunction.mem_valuesIn_iff H k (S.orthogonalBilin H.form) G).mp hG)

omit [Γ.FiniteIndex] in
/-- The self-pairing is the complex embedding of the integral of the real diagonal density. -/
theorem pairing_self_eq_ofReal (H : InvariantHermitianData Γ V) (k : ℤ)
    (D : Set ℍ) (F : ℍ → V) :
    pairing H k D F F =
      ((∫ τ in D, (H.form (F τ) (F τ)).re * τ.im ^ k : ℝ) : ℂ) := by
  rw [pairing]
  simp_rw [density.self_eq_ofReal]
  exact integral_ofReal

omit [Γ.FiniteIndex] in
/-- The diagonal of the vector-valued Petersson pairing has nonnegative real part. -/
theorem pairing_self_re_nonneg (H : InvariantHermitianData Γ V) (k : ℤ)
    (D : Set ℍ) (F : ℍ → V) :
    0 ≤ (pairing H k D F F).re := by
  rw [pairing_self_eq_ofReal, ofReal_re]
  exact setIntegral_nonneg_of_ae_restrict <| ae_of_all _ fun τ ↦ by
    apply mul_nonneg
    · obtain ⟨r, hr, hform⟩ := H.diagonal_nonneg (F τ)
      simpa [hform] using hr
    · exact zpow_nonneg τ.im_pos.le k

omit [Γ.FiniteIndex] in
/-- A continuous actual cusp function with integrable self-density and zero self-pairing on the
standard fundamental domain vanishes at every point of that domain.  This is the local analytic
step in exact definiteness; global definiteness subsequently uses all effective-coset summands. -/
theorem eq_zero_on_fd_of_pairing_self_eq_zero
    (H : InvariantHermitianData Γ V) (k : ℤ) (F : ℍ → V)
    (hdensity : Continuous fun z ↦ (density H k F F z).re)
    (hint : IntegrableOn (density H k F F) ModularGroup.fd volume)
    (hpet : pairing H k ModularGroup.fd F F = 0) {τ : ℍ} (hτ : τ ∈ ModularGroup.fd) :
    F τ = 0 := by
  set g : ℍ → ℝ := fun z ↦ (density H k F F z).re
  have hg_zero : ∫ z in ModularGroup.fd, g z = 0 := by
    trans RCLike.re (∫ z in ModularGroup.fd, density H k F F z)
    · exact integral_re hint
    · simp only [pairing] at hpet
      rw [hpet]
      simp
  have hg_nonneg : ∀ z, 0 ≤ g z := fun z ↦ density.self_re_nonneg H k F z
  have hg_ae : g =ᶠ[ae ((volume : Measure ℍ).restrict ModularGroup.fd)] 0 := by
    rwa [← integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hg_nonneg) hint.re]
  have hg_cont : Continuous g := hdensity
  have hgτ : g τ = 0 :=
    Measure.eqOn_of_ae_eq hg_ae hg_cont.continuousOn continuousOn_const
      (by rw [← ModularGroup.fdo_eq_interior_fd, ← ModularGroup.fd_eq_closure_fdo]) hτ
  apply (density.self_eq_zero_iff H k F τ).mp
  have hre : (density H k F F τ).re = 0 := by simpa [g] using hgτ
  have hre' : (H.form (F τ) (F τ)).re * τ.im ^ k = 0 := by
    rw [density.self_eq_ofReal, Complex.ofReal_re] at hre
    exact hre
  rw [density.self_eq_ofReal, Complex.ofReal_eq_zero]
  exact hre'

/-- A zero self-pairing of an actual transported cusp function forces that transported function
to vanish pointwise on the standard fundamental domain.  Continuity and integrability are both
derived from the actual cusp-function hypotheses. -/
theorem ActualCuspFunction.weightSlash_eq_zero_on_fd_of_pairing_self_eq_zero
    [FiniteDimensional ℂ V] (H : InvariantHermitianData Γ V) (k : ℤ)
    (F : ActualCuspFunction H k) (σ : SL(2, ℤ))
    (hpet : pairing H k ModularGroup.fd (weightSlash k σ F) (weightSlash k σ F) = 0)
    {τ : ℍ} (hτ : τ ∈ ModularGroup.fd) :
    weightSlash k σ F τ = 0 := by
  exact eq_zero_on_fd_of_pairing_self_eq_zero H k (weightSlash k σ F)
    (continuous_re.comp (density.continuous_weightSlash H k F F σ))
    (density.integrableOn_weightSlash_fd H k F F σ) hpet hτ

namespace pairing

variable (H : InvariantHermitianData Γ V) (k : ℤ) (D : Set ℍ) (F G : ℍ → V)

omit [Γ.FiniteIndex] in
@[simp]
theorem zero_left : pairing H k D 0 G = 0 := by
  simp [pairing]

omit [Γ.FiniteIndex] in
@[simp]
theorem zero_right : pairing H k D F 0 = 0 := by
  simp [pairing]

omit [Γ.FiniteIndex] in
/-- Hermitian symmetry does not need an integrability assumption: Mathlib's integral commutes
with complex conjugation in both the integrable and the conventionally-zero cases. -/
theorem conj_symm : conj (pairing H k D G F) = pairing H k D F G := by
  rw [pairing, pairing, ← integral_conj]
  exact integral_congr_ae (ae_of_all _ fun τ ↦ density.conj_symm H k F G τ)

omit [Γ.FiniteIndex] in
theorem add_left (F₁ F₂ : ℍ → V)
    (hF₁ : IntegrableOn (density H k F₁ G) D (volume : Measure ℍ))
    (hF₂ : IntegrableOn (density H k F₂ G) D (volume : Measure ℍ)) :
    pairing H k D (F₁ + F₂) G = pairing H k D F₁ G + pairing H k D F₂ G := by
  simp only [pairing]
  rw [← integral_add hF₁ hF₂]
  exact integral_congr_ae (ae_of_all _ fun τ ↦ congrFun (density.add_left H k G F₁ F₂) τ)

omit [Γ.FiniteIndex] in
theorem add_right (G₁ G₂ : ℍ → V)
    (hG₁ : IntegrableOn (density H k F G₁) D (volume : Measure ℍ))
    (hG₂ : IntegrableOn (density H k F G₂) D (volume : Measure ℍ)) :
    pairing H k D F (G₁ + G₂) = pairing H k D F G₁ + pairing H k D F G₂ := by
  simp only [pairing]
  rw [← integral_add hG₁ hG₂]
  exact integral_congr_ae (ae_of_all _ fun τ ↦ congrFun (density.add_right H k F G₁ G₂) τ)

omit [Γ.FiniteIndex] in
@[simp]
theorem smul_left (c : ℂ) :
    pairing H k D (c • F) G = conj c * pairing H k D F G := by
  simp only [pairing]
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun τ ↦ by
    simpa [smul_eq_mul] using congrFun (density.smul_left H k F G c) τ)

omit [Γ.FiniteIndex] in
@[simp]
theorem smul_right (c : ℂ) :
    pairing H k D F (c • G) = c * pairing H k D F G := by
  simp only [pairing]
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun τ ↦ by
    simpa [smul_eq_mul] using congrFun (density.smul_right H k F G c) τ)

end pairing

/-- Simultaneously slashing actual cusp functions by an element of the effective subgroup
`Γ.withCenter` preserves their pairing over every domain.  In the negative coset the common
central weight factor is unitary and therefore cancels between the two Hermitian arguments. -/
theorem pairing_weightSlash_withCenter (H : InvariantHermitianData Γ V) (k : ℤ)
    (D : Set ℍ) (F G : ActualCuspFunction H k) {γ : SL(2, ℤ)} (hγ : γ ∈ Γ.withCenter) :
    pairing H k D (weightSlash k γ F) (weightSlash k γ G) = pairing H k D F G := by
  obtain ⟨γ', hγ', hcase⟩ := Subgroup.mem_withCenter_iff_exists_eq_or_eq_neg.mp hγ
  rcases hcase with rfl | rfl
  · exact pairing_weightSlash_subgroup H k D F G ⟨γ, hγ'⟩
  · rw [weightSlash_neg_matrix, weightSlash_neg_matrix, pairing.smul_left,
      pairing.smul_right, ← mul_assoc]
    have hreal : conj ((-1 : ℂ) ^ (-k)) = (-1 : ℂ) ^ (-k) := by simp
    rw [hreal, ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), ← two_mul, _root_.zpow_mul]
    norm_num
    exact pairing_weightSlash_subgroup H k D F G ⟨γ', hγ'⟩

/-- A subgroup slash remains invisible after a common further weight slash. -/
theorem pairing_weightSlash_subgroup_then (H : InvariantHermitianData Γ V) (k : ℤ)
    (D : Set ℍ) (F G : ActualCuspFunction H k) (γ : Γ) (β : SL(2, ℤ)) :
    pairing H k D (weightSlash k β (weightSlash k γ F))
        (weightSlash k β (weightSlash k γ G)) =
      pairing H k D (weightSlash k β F) (weightSlash k β G) := by
  rw [F.weightSlash_subgroup_eq_representation H k γ,
    G.weightSlash_subgroup_eq_representation H k γ,
    weightSlash_action, weightSlash_action]
  exact pairing_action H k D γ _ _

/-- An effective-subgroup slash remains invisible after a common further weight slash. -/
theorem pairing_weightSlash_withCenter_then (H : InvariantHermitianData Γ V) (k : ℤ)
    (D : Set ℍ) (F G : ActualCuspFunction H k) {γ : SL(2, ℤ)}
    (hγ : γ ∈ Γ.withCenter) (β : SL(2, ℤ)) :
    pairing H k D (weightSlash k β (weightSlash k γ F))
        (weightSlash k β (weightSlash k γ G)) =
      pairing H k D (weightSlash k β F) (weightSlash k β G) := by
  obtain ⟨γ', hγ', hcase⟩ := Subgroup.mem_withCenter_iff_exists_eq_or_eq_neg.mp hγ
  rcases hcase with rfl | rfl
  · exact pairing_weightSlash_subgroup_then H k D F G ⟨γ, hγ'⟩ β
  · rw [weightSlash_neg_matrix, weightSlash_neg_matrix, weightSlash_smul,
      weightSlash_smul, pairing.smul_left, pairing.smul_right, ← mul_assoc]
    have hreal : conj ((-1 : ℂ) ^ (-k)) = (-1 : ℂ) ^ (-k) := by simp
    rw [hreal, ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), ← two_mul, _root_.zpow_mul]
    norm_num
    exact pairing_weightSlash_subgroup_then H k D F G ⟨γ', hγ'⟩ β

/-- The level-one-domain summand depends only on the effective coset, not on the chosen
representative returned by `Quotient.out`. -/
theorem pairing_weightSlash_inv_out (H : InvariantHermitianData Γ V) (k : ℤ)
    (D : Set ℍ) (F G : ActualCuspFunction H k) (δ : SL(2, ℤ)) :
    pairing H k D
        (weightSlash k ((QuotientGroup.mk δ : SL(2, ℤ) ⧸ Γ.withCenter).out)⁻¹ F)
        (weightSlash k ((QuotientGroup.mk δ : SL(2, ℤ) ⧸ Γ.withCenter).out)⁻¹ G) =
      pairing H k D (weightSlash k δ⁻¹ F) (weightSlash k δ⁻¹ G) := by
  have hmem : ((QuotientGroup.mk δ : SL(2, ℤ) ⧸ Γ.withCenter).out)⁻¹ * δ ∈ Γ.withCenter :=
    QuotientGroup.eq.mp (Quotient.out_eq _)
  have h := pairing_weightSlash_withCenter_then H k D F G hmem δ⁻¹
  have hcancel : ((QuotientGroup.mk δ : SL(2, ℤ) ⧸ Γ.withCenter).out)⁻¹ * δ * δ⁻¹ =
      ((QuotientGroup.mk δ : SL(2, ℤ) ⧸ Γ.withCenter).out)⁻¹ := by group
  rwa [weightSlash_mul, weightSlash_mul, hcancel] at h

/-- The unnormalised vector-valued Petersson pairing, indexed by the effective cosets
`SL₂(ℤ) / Γ.withCenter`.  Using `Γ.withCenter` prevents double-counting when `-I ∉ Γ`. -/
@[expose] noncomputable def cosetPairing
    (H : InvariantHermitianData Γ V) (k : ℤ)
    (F G : ActualCuspFunction H k) : ℂ :=
  ∑ q : SL(2, ℤ) ⧸ Γ.withCenter,
    pairing H k ModularGroup.fd (weightSlash k (q.out)⁻¹ F) (weightSlash k (q.out)⁻¹ G)

/-- The finite coset sum is exactly the integral over the canonical effective-domain tiling. -/
theorem pairing_effectiveDomain_eq_cosetPairing [FiniteDimensional ℂ V]
    (H : InvariantHermitianData Γ V) (k : ℤ) (F G : ActualCuspFunction H k) :
    pairing H k (effectiveDomain Γ) F G = cosetPairing H k F G := by
  have htiles :
      (∫ τ in ⋃ q : SL(2, ℤ) ⧸ Γ.withCenter,
          ((q.out : SL(2, ℤ)))⁻¹ • ModularGroup.fdo, density H k F G τ) =
        ∑ q : SL(2, ℤ) ⧸ Γ.withCenter,
          ∫ τ in ((q.out : SL(2, ℤ)))⁻¹ • ModularGroup.fdo, density H k F G τ := by
    exact integral_iUnion_fintype
      (fun q : SL(2, ℤ) ⧸ Γ.withCenter ↦
        (ModularGroup.isOpen_smul_fdo (q.out)⁻¹).measurableSet)
      (ModularGroup.pairwise_disjoint_smul_fdo_out_withCenter Γ)
      (fun q : SL(2, ℤ) ⧸ Γ.withCenter ↦
        density_integrableOn_smul_fdo H k F G (q.out)⁻¹)
  rw [pairing, effectiveDomain, htiles, cosetPairing]
  apply Finset.sum_congr rfl
  intro q _
  exact (pairing_weightSlash_fd_eq_smul_fdo H k F G (q.out)⁻¹).symm

/-- Integrating over any fundamental domain for the effective image of `Γ` gives exactly the
finite-coset Petersson pairing. -/
theorem pairing_eq_cosetPairing_of_isFundamentalDomain [FiniteDimensional ℂ V]
    (H : InvariantHermitianData Γ V) (k : ℤ) (F G : ActualCuspFunction H k) {D : Set ℍ}
    (hD : MeasureTheory.IsFundamentalDomain
      (Γ.map (QuotientGroup.mk' (Subgroup.center SL(2, ℤ)))) D volume) :
    pairing H k D F G = cosetPairing H k F G :=
  (pairing_eq_of_isFundamentalDomain H k F G hD
    (isFundamentalDomain_effectiveDomain Γ)).trans
      (pairing_effectiveDomain_eq_cosetPairing H k F G)

/-- Transporting the representation, Gram form and both actual cusp functions through the same
invertible coordinate change preserves the complete effective-coset pairing. -/
theorem cosetPairing_transport [FiniteDimensional ℂ V]
    (H : InvariantHermitianData Γ V) (P : V ≃ₗ[ℂ] W) (k : ℤ)
    (F G : ActualCuspFunction H k) :
    cosetPairing (H.transport P) k (F.transport H P k) (G.transport H P k) =
      cosetPairing H k F G := by
  rw [cosetPairing, cosetPairing]
  apply Finset.sum_congr rfl
  intro q _
  rw [F.weightSlash_transport H P k, G.weightSlash_transport H P k]
  exact pairing_transport H P k ModularGroup.fd
    (weightSlash k (q.out)⁻¹ F) (weightSlash k (q.out)⁻¹ G)

namespace cosetPairing

variable (H : InvariantHermitianData Γ V) (k : ℤ)
  (F G : ActualCuspFunction H k)

/-- Every self-pairing summand is a nonnegative real, before using the cusp-derived
integrability theorem. -/
private theorem summand_nonneg (q : SL(2, ℤ) ⧸ Γ.withCenter) :
    ∃ r : ℝ, 0 ≤ r ∧
      pairing H k ModularGroup.fd (weightSlash k (q.out)⁻¹ F)
        (weightSlash k (q.out)⁻¹ F) = (r : ℂ) := by
  let f := weightSlash k (q.out)⁻¹ F
  refine ⟨∫ τ in ModularGroup.fd, (H.form (f τ) (f τ)).re * τ.im ^ k, ?_,
    pairing_self_eq_ofReal H k ModularGroup.fd f⟩
  have hnonneg := pairing_self_re_nonneg H k ModularGroup.fd f
  rwa [pairing_self_eq_ofReal, Complex.ofReal_re] at hnonneg


theorem definition :
    cosetPairing H k F G =
      ∑ q : SL(2, ℤ) ⧸ Γ.withCenter,
        pairing H k ModularGroup.fd (weightSlash k (q.out)⁻¹ F)
          (weightSlash k (q.out)⁻¹ G) :=
  rfl

@[simp]
theorem zero_left : cosetPairing H k 0 G = 0 := by
  simp [cosetPairing]

@[simp]
theorem zero_right : cosetPairing H k F 0 = 0 := by
  simp [cosetPairing]

theorem conj_symm : conj (cosetPairing H k G F) = cosetPairing H k F G := by
  simp only [cosetPairing, map_sum]
  apply Finset.sum_congr rfl
  intro q _
  exact pairing.conj_symm H k ModularGroup.fd _ _

@[simp]
theorem add_right [FiniteDimensional ℂ V] (G₁ G₂ : ActualCuspFunction H k) :
    cosetPairing H k F (G₁ + G₂) = cosetPairing H k F G₁ + cosetPairing H k F G₂ := by
  rw [cosetPairing, cosetPairing, cosetPairing, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q _
  rw [show (⇑(G₁ + G₂) : ℍ → V) = (G₁ : ℍ → V) + G₂ by rfl, weightSlash_add]
  exact pairing.add_right H k ModularGroup.fd (weightSlash k (q.out)⁻¹ F)
    (weightSlash k (q.out)⁻¹ G₁) (weightSlash k (q.out)⁻¹ G₂)
    (density.integrableOn_weightSlash_fd H k F G₁ (q.out)⁻¹)
    (density.integrableOn_weightSlash_fd H k F G₂ (q.out)⁻¹)

@[simp]
theorem add_left [FiniteDimensional ℂ V] (F₁ F₂ : ActualCuspFunction H k) :
    cosetPairing H k (F₁ + F₂) G = cosetPairing H k F₁ G + cosetPairing H k F₂ G :=
  calc
    cosetPairing H k (F₁ + F₂) G = conj (cosetPairing H k G (F₁ + F₂)) :=
      (conj_symm H k (F₁ + F₂) G).symm
    _ = conj (cosetPairing H k G F₁ + cosetPairing H k G F₂) := by rw [add_right]
    _ = conj (cosetPairing H k G F₁) + conj (cosetPairing H k G F₂) := map_add _ _ _
    _ = cosetPairing H k F₁ G + cosetPairing H k F₂ G := by
      rw [conj_symm, conj_symm]

/-- The self-pairing has nonnegative real part: it is a finite sum of nonnegative real
effective-coset summands. -/
theorem self_re_nonneg : 0 ≤ (cosetPairing H k F F).re := by
  rw [cosetPairing, Complex.re_sum]
  refine Finset.sum_nonneg fun q _ ↦ ?_
  obtain ⟨r, hr, heq⟩ := summand_nonneg H k F q
  rw [heq, Complex.ofReal_re]
  exact hr

/-- The self-pairing is real. -/
@[simp]
theorem self_im : (cosetPairing H k F F).im = 0 :=
  Complex.conj_eq_iff_im.mp (conj_symm H k F F)

/-- If the self-pairing vanishes, every nonnegative effective-coset summand vanishes. -/
private theorem summand_eq_zero_of_self_eq_zero
    (hpet : cosetPairing H k F F = 0) (q : SL(2, ℤ) ⧸ Γ.withCenter) :
    pairing H k ModularGroup.fd (weightSlash k (q.out)⁻¹ F)
      (weightSlash k (q.out)⁻¹ F) = 0 := by
  choose r hr_nonneg hr_eq using summand_nonneg H k F
  have hsum : ((∑ q, r q : ℝ) : ℂ) = 0 := by
    rw [Complex.ofReal_sum]
    simp_rw [← hr_eq]
    exact hpet
  rw [hr_eq q, (Finset.sum_eq_zero_iff_of_nonneg fun q _ ↦ hr_nonneg q).mp
    (Complex.ofReal_eq_zero.mp hsum) q (Finset.mem_univ _), Complex.ofReal_zero]

/-- Exact definiteness of the effective-coset pairing.  Vanishing of the finite nonnegative
sum kills every transported summand; moving an arbitrary point into the standard fundamental
domain then kills the original function value. -/
theorem definite [FiniteDimensional ℂ V] (hpet : cosetPairing H k F F = 0) : F = 0 := by
  apply ActualCuspFunction.ext H k
  intro τ
  obtain ⟨δ, hδτ⟩ := ModularGroup.exists_smul_mem_fd τ
  have hq := summand_eq_zero_of_self_eq_zero H k F hpet
    (QuotientGroup.mk δ : SL(2, ℤ) ⧸ Γ.withCenter)
  have hpair : pairing H k ModularGroup.fd (weightSlash k δ⁻¹ F)
      (weightSlash k δ⁻¹ F) = 0 := by
    rw [← pairing_weightSlash_inv_out H k ModularGroup.fd F F δ]
    exact hq
  have hzero : weightSlash k δ⁻¹ F (δ • τ) = 0 :=
    F.weightSlash_eq_zero_on_fd_of_pairing_self_eq_zero H k δ⁻¹ hpair hδτ
  rw [weightSlash, inv_smul_smul] at hzero
  exact (smul_eq_zero.mp hzero).resolve_left
    (zpow_ne_zero _ (UpperHalfPlane.denom_ne_zero _ _))

@[simp]
theorem self_eq_zero [FiniteDimensional ℂ V] : cosetPairing H k F F = 0 ↔ F = 0 :=
  ⟨definite H k F, fun h ↦ by rw [h, zero_left]⟩

@[simp]
theorem smul_left (c : ℂ) : cosetPairing H k (c • F) G = conj c * cosetPairing H k F G := by
  rw [cosetPairing, cosetPairing, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [show (⇑(c • F) : ℍ → V) = c • (F : ℍ → V) by rfl, weightSlash_smul,
    pairing.smul_left]

@[simp]
theorem smul_right (c : ℂ) : cosetPairing H k F (c • G) = c * cosetPairing H k F G := by
  rw [cosetPairing, cosetPairing, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [show (⇑(c • G) : ℍ → V) = c • (G : ℍ → V) by rfl, weightSlash_smul,
    pairing.smul_right]

/-- The actual all-cusp pairing bundled as Mathlib's native inner-product core.  It is named
explicitly rather than installed globally, so it cannot replace the ambient analytic norm by
typeclass inference. -/
@[instance_reducible, expose]
noncomputable def innerProductCore [FiniteDimensional ℂ V] :
    InnerProductSpace.Core ℂ (ActualCuspFunction H k) where
  inner := cosetPairing H k
  conj_inner_symm := fun F G ↦ conj_symm H k F G
  re_inner_nonneg := fun F ↦ self_re_nonneg H k F
  add_left := fun F₁ F₂ G ↦ add_left H k G F₁ F₂
  smul_left F G c := smul_left H k F G c
  definite := fun F ↦ definite H k F

@[simp]
theorem innerProductCore_inner [FiniteDimensional ℂ V] (F G : ActualCuspFunction H k) :
    (innerProductCore H k).inner F G = cosetPairing H k F G := rfl

/-- Restriction to a finite-index subgroup multiplies the actual Petersson pairing by the
effective-center relative index. -/
theorem restrict_restrict {Γ' : Subgroup SL(2, ℤ)} [Γ'.FiniteIndex]
    [FiniteDimensional ℂ V] (hle : Γ' ≤ Γ) :
    cosetPairing (H.restrict hle) k (F.restrict H k hle) (G.restrict H k hle) =
      (Γ'.withCenter.relIndex Γ.withCenter : ℂ) * cosetPairing H k F G := by
  have hwc : Γ'.withCenter ≤ Γ.withCenter :=
    Subgroup.withCenter_le_iff.mpr ⟨hle.trans Γ.le_withCenter, Γ.center_le_withCenter⟩
  let : Fintype (Γ.withCenter ⧸ Γ'.withCenter.subgroupOf Γ.withCenter) := Fintype.ofFinite _
  have key : ∀ (p : SL(2, ℤ) ⧸ Γ.withCenter)
      (i : Γ.withCenter ⧸ Γ'.withCenter.subgroupOf Γ.withCenter),
      pairing (H.restrict hle) k ModularGroup.fd
        (weightSlash k (((Subgroup.quotientEquivProdOfLE hwc).symm (p, i)).out)⁻¹
          (F.restrict H k hle))
        (weightSlash k (((Subgroup.quotientEquivProdOfLE hwc).symm (p, i)).out)⁻¹
          (G.restrict H k hle)) =
      pairing H k ModularGroup.fd (weightSlash k (p.out)⁻¹ F)
        (weightSlash k (p.out)⁻¹ G) := by
    intro p i
    induction i using QuotientGroup.induction_on with
    | H γ =>
      have hsymm : (Subgroup.quotientEquivProdOfLE hwc).symm (p, QuotientGroup.mk γ) =
          (QuotientGroup.mk (p.out * (γ : SL(2, ℤ))) : SL(2, ℤ) ⧸ Γ'.withCenter) := rfl
      rw [hsymm, pairing_weightSlash_inv_out]
      change pairing H k ModularGroup.fd
          (weightSlash k (p.out * (γ : SL(2, ℤ)))⁻¹ F)
          (weightSlash k (p.out * (γ : SL(2, ℤ)))⁻¹ G) = _
      rw [mul_inv_rev, ← weightSlash_mul, ← weightSlash_mul]
      exact pairing_weightSlash_withCenter_then H k ModularGroup.fd F G
        ((Γ.withCenter).inv_mem γ.property) (p.out)⁻¹
  rw [cosetPairing, cosetPairing,
    ← (Subgroup.quotientEquivProdOfLE hwc).symm.sum_comp, Fintype.sum_prod_type]
  simp only [key, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  rw [Subgroup.relIndex, Subgroup.index_eq_card, Nat.card_eq_fintype_card]

/-- On native scalar cusp forms, the actual all-cusp vector pairing is definitionally the same
unnormalised effective-coset Petersson product already supplied by TauCeti. -/
theorem standardScalar_eq_peterssonInnerCosets
    (f g : CuspForm (Γ.map (mapGL ℝ)) k) :
    cosetPairing (InvariantHermitianData.standardScalar Γ) k
        (ActualCuspFunction.ofCuspForm f) (ActualCuspFunction.ofCuspForm g) =
      CuspForm.peterssonInnerCosets f g := by
  rw [cosetPairing, CuspForm.peterssonInnerCosets_def]
  apply Finset.sum_congr rfl
  intro q _
  rw [ActualCuspFunction.weightSlash_ofCuspForm,
    ActualCuspFunction.weightSlash_ofCuspForm, pairing_standardScalar]

/-- The actual cusp-function subspaces valued in a subspace and its native `H`-orthogonal
complement are orthogonal for the full effective-coset pairing.  In particular this applies to
every representation-stable subspace; its orthogonal complement is stable by `orthogonal_stable`.
-/
theorem eq_zero_of_valuesIn_orthogonal (S : Submodule ℂ V)
    (hF : F ∈ ActualCuspFunction.valuesIn H k S)
    (hG : G ∈ ActualCuspFunction.valuesIn H k (S.orthogonalBilin H.form)) :
    cosetPairing H k F G = 0 := by
  simp only [cosetPairing]
  apply Finset.sum_eq_zero
  intro q _
  apply pairing_eq_zero_of_pointwise_orthogonal H k ModularGroup.fd S
  · intro τ
    exact S.smul_mem _ ((ActualCuspFunction.mem_valuesIn_iff H k S F).mp hF _)
  · intro τ
    exact (S.orthogonalBilin H.form).smul_mem _
      ((ActualCuspFunction.mem_valuesIn_iff H k (S.orthogonalBilin H.form) G).mp hG _)

end cosetPairing

end UnitaryVectorPetersson
end TauCeti
