/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.W1p
public import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization.ConformalJet
public import TauCeti.Geometry.Symplectic.Hamiltonian.Localized.Frame
import Mathlib.Analysis.InnerProductSpace.Convex
import TauCeti.Analysis.Sobolev.Conformal.UniqueContinuation
import TauCeti.Geometry.Symplectic.Floer.Perturbation.Manifold
import TauCeti.MeasureTheory.Function.Lp.Dual.SupSpan

/-!
# Hamiltonian variations of Floer maps into a manifold on `W^{1,p}`

Let `U ⊆ ℝ × ℝ` be an open set with a conformal weight `ρ`, such as the pair of pants `ℂ ∖ {0, 1}`
with its cylindrical weight, let `u` be a map from `U` to a manifold `M` with a nondegenerate
two-form `ω`, and let `Φ` be a frame along `u` modelled on a finite-dimensional complex inner
product space `F`. Write `D_u : W^{1,p}_0(U, F) → Lᵖ(U, ρ ds dt; F)` for the operator on
orthonormal jets with coefficient field `TauCeti.SmoothTwoForm.floerFrameConformalJetCoeff`. When
`Φ` is invertible, differentiable and carries `i` to `J` along `u`, this is the linearized Floer
operator along `u` read in the frame
(`TauCeti.SmoothTwoForm.apply_floerFrameConformalJetCoeff_jet`); the theorems here do not need this.

* `TauCeti.SmoothTwoForm.conformalFrameHamiltonianVariationsOn ω U ρ p Φ W` is the set of classes in
  `Lᵖ(U, ρ ds dt; F)` of the fields `-ρ^(-1/2) X_{δK}(u)`, read in the frame `Φ`, for smooth `δK`
  with compact support in `W ⊆ (ℝ × ℝ) × M`. These are the directions in which the Floer operator
  moves, in the orthonormal frame of the metric `ρ (ds² + dt²)`
  (`exists_inv_sqrt_smul_floerOperator_add_smul_eq_of_mem_conformalFrameHamiltonianVariationsOn`,
  in the namespace `TauCeti.SmoothTwoForm`).
* **Detection.** A covector field locally integrable over an open set `O` on which the frame is
  continuous and invertible, and which annihilates the variations supported near the graph of `u`
  over `O`, vanishes almost everywhere on `O`
  (`ae_eq_zero_of_forall_integral_conformalFrameHamiltonianVariationsOn_eq_zero`).
* **Cokernel detection on `W^{1,p}`.** For `1 < p < ∞`, a closed subspace of finite codimension
  containing `D_u ξ` for the test sections `ξ` supported in a connected open set of full measure,
  and the variations supported near the graph of `u` over a nonempty open set, together span
  `Lᵖ(U, ρ ds dt; F)`
  (`sup_span_conformalFrameHamiltonianVariationsOn_eq_top_of_forall_toW1p_mem`).

The last two are in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`. They are the
counterparts on `W^{1,p}` of the statements of
`TauCeti.Geometry.Symplectic.Floer.Transversality.Conformal.Manifold` on `W^{1,2}`, and in a
manifold of those of `TauCeti.Geometry.Symplectic.Floer.Transversality.Conformal.W1p` for
symplectic vector spaces. No hypothesis is placed on `u` beyond the continuity and invertibility of
the frame over the open set on which the variations are supported; in particular `u` may be
constant there. The data enter only through the essential boundedness of the coefficient field.
The evaluation at marked points is treated in
`TauCeti.Geometry.Symplectic.Floer.Transversality.Conformal.Manifold.Evaluation`.

**Proof.** A covector field `η` representing a functional on the cokernel which vanishes on `D_u ξ`
for the `ξ` supported in a connected open set `Ω` of full measure solves the adjoint equation on
`Ω`. The variations force `η = 0` on a nonempty open set, and unique continuation for a
Cauchy–Riemann operator with rough zeroth-order coefficient
(`ae_eq_zero_of_forall_integral_firstOrderJetCoeff_orthonormalJet_eq_zero`, in the namespace
`TauCeti.ConformalSobolev`) gives `η = 0` on `Ω`.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 3.4 (transversality) and Section 8.1 (perturbed
  pseudoholomorphic curves).
* A. Floer, H. Hofer and D. Salamon, *Transversality in elliptic Morse theory for the symplectic
  action*, Duke Math. J. 80 (1995), 251–292.
-/

public section

noncomputable section

open Bundle Function MeasureTheory Set Filter TauCeti.ConformalSobolev
open scoped ENNReal Manifold Topology

namespace TauCeti.SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M]

/-! ### Hamiltonian variations in a frame, for the area measure -/

section Variations

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (ω : SmoothTwoForm I M)
  (U : Set (ℝ × ℝ)) (ρ : ℝ × ℝ → ℝ) (p : ℝ≥0∞) {u : ℝ × ℝ → M}
  (Φ : ∀ z, F →L[ℝ] TangentSpace I (u z)) (W : Set ((ℝ × ℝ) × M))

/-- The **Hamiltonian variations** of the Floer operator along `u` on `U`, in the orthonormal frame
of the conformal metric `ρ (ds² + dt²)` and read in a frame `Φ` along `u`, for perturbations
supported in `W ⊆ (ℝ × ℝ) × M`: the classes `g ∈ Lᵖ(U, ρ ds dt; F)` with
`Φ g = -ρ^(-1/2) X_{δK}(u)` for a smooth family `δK` of Hamiltonians with compact support in `W`.
The field `-X_{δK}(u)` is the change of the Floer operator when `δK` is added to the `ds` component
of the perturbation. -/
def conformalFrameHamiltonianVariationsOn : Set (Lp F p (areaMeasure U ρ)) :=
  {g | ∃ δK : ℝ × ℝ → M → ℝ, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞) (uncurry δK) ∧
    HasCompactSupport (uncurry δK) ∧ tsupport (uncurry δK) ⊆ W ∧
      ∀ᵐ z ∂areaMeasure U ρ, Φ z (g z) = -((√(ρ z))⁻¹ • ω.hamiltonianVectorField (δK z) (u z))}

variable {ω U ρ p Φ W}

/-- Membership in the Hamiltonian variations in the orthonormal frame, read in a frame along the
map. -/
theorem mem_conformalFrameHamiltonianVariationsOn_iff {g : Lp F p (areaMeasure U ρ)} :
    g ∈ ω.conformalFrameHamiltonianVariationsOn U ρ p Φ W ↔ ∃ δK : ℝ × ℝ → M → ℝ,
      ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞) (uncurry δK) ∧ HasCompactSupport (uncurry δK) ∧
        tsupport (uncurry δK) ⊆ W ∧ ∀ᵐ z ∂areaMeasure U ρ,
          Φ z (g z) = -((√(ρ z))⁻¹ • ω.hamiltonianVectorField (δK z) (u z)) :=
  Iff.rfl

/-- The Hamiltonian variations grow with the set `W` in which the variations are supported. -/
theorem conformalFrameHamiltonianVariationsOn_mono {W' : Set ((ℝ × ℝ) × M)} (hW : W ⊆ W') :
    ω.conformalFrameHamiltonianVariationsOn U ρ p Φ W ⊆
      ω.conformalFrameHamiltonianVariationsOn U ρ p Φ W' :=
  fun _ ⟨δK, hδK, hc, hs, hg⟩ ↦ ⟨δK, hδK, hc, hs.trans hW, hg⟩

/-- **The Hamiltonian variations are the directions in which the Floer operator moves.** For a
Hamiltonian variation `g` in the orthonormal frame, read in the frame `Φ`, there is a smooth
compactly supported family `δK` with support in `W` such that, almost everywhere on `U` and for
every real `r`, adding `r δK` to the `ds` component `K_s` of the perturbation adds `r Φ g` to the
Floer operator `ρ^(-1/2) F(u)` in the orthonormal frame. -/
theorem exists_inv_sqrt_smul_floerOperator_add_smul_eq_of_mem_conformalFrameHamiltonianVariationsOn
    (J : ℝ × ℝ → ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x) {Ks : ℝ × ℝ → M → ℝ}
    (Kt : ℝ × ℝ → M → ℝ) (hU : MeasurableSet U)
    (hKs : ∀ z ∈ U, MDifferentiableAt I 𝓘(ℝ) (Ks z) (u z)) {g : Lp F p (areaMeasure U ρ)}
    (hg : g ∈ ω.conformalFrameHamiltonianVariationsOn U ρ p Φ W) :
    ∃ δK : ℝ × ℝ → M → ℝ, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞) (uncurry δK) ∧
      HasCompactSupport (uncurry δK) ∧ tsupport (uncurry δK) ⊆ W ∧
        ∀ᵐ z ∂areaMeasure U ρ, ∀ r : ℝ,
          (√(ρ z))⁻¹ • ω.floerOperator J (fun w ↦ Ks w + r • δK w) Kt u z =
            (√(ρ z))⁻¹ • ω.floerOperator J Ks Kt u z + r • Φ z (g z) := by
  obtain ⟨δK, hδK, hc, hs, hg⟩ := hg
  refine ⟨δK, hδK, hc, hs, ?_⟩
  filter_upwards [hg, ae_areaMeasure_mem hU] with z hz hzU r
  have hd : MDifferentiableAt I 𝓘(ℝ) (δK z) (u z) :=
    (hδK.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp)
  rw [ω.floerOperator_add_smul_left J Ks Kt u δK z (hKs z hzU) hd, hz, smul_neg, smul_sub,
    smul_comm r, sub_eq_add_neg]

namespace IsNondegenerate

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (hω : ω.IsNondegenerate)
  (hρ : IsWeight U ρ) {O : Set (ℝ × ℝ)} (hO : IsOpen O) (hOU : O ⊆ U)
  (hΦ : ∀ v, ContinuousOn (fun z ↦ (⟨u z, Φ z v⟩ : TangentBundle I M)) O)
  (hΦi : ∀ z ∈ O, (Φ z).IsInvertible) {δK : ℝ × ℝ → M → ℝ}

include hω hρ hO hOU hΦ hΦi

/-- **Localized Hamiltonian fields in the orthonormal frame are in every `Lᵖ` of the area measure**,
when read in a frame `Φ` along `u` that is continuous and invertible over an open set `O ⊆ U`
containing the projection of the compact support of the family `δK`. -/
theorem memLp_inv_sqrt_smul_inverse_apply_hamiltonianVectorField
    (hδK : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry δK))
    (hc : HasCompactSupport (uncurry δK)) (hδKO : tsupport (uncurry δK) ⊆ O ×ˢ univ) (q : ℝ≥0∞) :
    MemLp (fun z ↦ -((√(ρ z))⁻¹ • (Φ z).inverse (ω.hamiltonianVectorField (δK z) (u z)))) q
      (areaMeasure U ρ) := by
  set K : Set (ℝ × ℝ) := Prod.fst '' tsupport (uncurry δK)
  have hK : IsCompact K := hc.isCompact.image continuous_fst
  have hKO : K ⊆ O := image_subset_iff.2 fun q hq ↦ (hδKO hq).1
  have h0 (z : ℝ × ℝ) (hz : z ∉ K) :
      (Φ z).inverse (ω.hamiltonianVectorField (δK z) (u z)) = 0 := by
    rw [ω.hamiltonianVectorField_eq_zero_of_notMem_tsupport_uncurry fun h ↦ hz ⟨_, h, rfl⟩,
      map_zero]
  have hX := (hω.continuousOn_inverse_apply_hamiltonianVectorField hΦ hΦi
    hδK).continuous_of_tsupport_subset hO
      ((closure_minimal (support_subset_iff'.2 h0) hK.isClosed).trans hKO)
  exact memLp_areaMeasure_of_continuousOn hρ ((hρ.continuousOn.sqrt.inv₀ fun z hz ↦
    (Real.sqrt_pos.2 (hρ.pos z hz)).ne').smul hX.continuousOn).neg hK (hKO.trans hOU)
      (fun z hz ↦ by simp [h0 z hz]) q

/-- **Every localized variation gives a Hamiltonian variation in the orthonormal frame.** For a
smooth family `δK` of Hamiltonians with compact support in `W` and over an open set `O ⊆ U` on which
the frame `Φ` is continuous and invertible, the class in `Lᵖ(U, ρ ds dt; F)` of the field
`-ρ^(-1/2) X_{δK}(u)` read in the frame is a Hamiltonian variation. -/
theorem toLp_mem_conformalFrameHamiltonianVariationsOn
    (hδK : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞) (uncurry δK))
    (hc : HasCompactSupport (uncurry δK)) (hW : tsupport (uncurry δK) ⊆ W)
    (hδKO : tsupport (uncurry δK) ⊆ O ×ˢ univ) :
    (hω.memLp_inv_sqrt_smul_inverse_apply_hamiltonianVectorField hρ hO hOU hΦ hΦi
      (hδK.of_le (by simp)) hc hδKO p).toLp _ ∈
        ω.conformalFrameHamiltonianVariationsOn U ρ p Φ W := by
  refine ⟨δK, hδK, hc, hW, ?_⟩
  filter_upwards [(hω.memLp_inv_sqrt_smul_inverse_apply_hamiltonianVectorField hρ hO hOU hΦ hΦi
    (hδK.of_le (by simp)) hc hδKO p).coeFn_toLp] with z hz
  rw [hz, map_neg, map_smul, ω.apply_inverse_hamiltonianVectorField_of_tsupport_subset hΦi hδKO]

/-- **Hamiltonian variations detect covector fields over `O`.** Let `W` be a neighbourhood of the
graph of `u` over an open set `O ⊆ U` on which the frame is continuous and invertible. A covector
field `η` locally integrable on `O`, as when `η` is in `L^q` of the area measure for some `q ≥ 1`,
with `∫ η g ρ ds dt = 0` for every Hamiltonian variation `g` supported in `W` vanishes almost
everywhere on `O`. -/
theorem ae_eq_zero_of_forall_integral_conformalFrameHamiltonianVariationsOn_eq_zero [T2Space M]
    (hW : ∀ z ∈ O, W ∈ 𝓝 (z, u z)) {η : ℝ × ℝ → F →L[ℝ] ℝ} (hη : LocallyIntegrableOn η O volume)
    (h : ∀ g ∈ ω.conformalFrameHamiltonianVariationsOn U ρ p Φ W,
      ∫ z, η z (g z) ∂areaMeasure U ρ = 0) :
    η =ᵐ[volume.restrict O] 0 := by
  -- Against Lebesgue measure the pairing is integration against `√ρ η`.
  have hη' : LocallyIntegrableOn (fun z ↦ √(ρ z) • η z) O volume :=
    hη.continuousOn_smul hO.isLocallyClosed (hρ.continuousOn.sqrt.mono hOU)
  have h0 := hω.ae_eq_zero_of_forall_integral_apply_inverse_hamiltonianVectorField_eq_zero hΦ hΦi hO
    (W := W ∩ O ×ˢ univ)
    (fun z hz ↦ inter_mem (hW z hz) ((hO.prod isOpen_univ).mem_nhds ⟨hz, mem_univ _⟩)) hη'
    fun K hK hKc hKW ↦ ?_
  · filter_upwards [(ae_restrict_iff' hO.measurableSet).2 h0, ae_restrict_mem hO.measurableSet]
      with z hz hzO
    exact (smul_eq_zero_iff_right (Real.sqrt_pos.2 (hρ.pos z (hOU hzO))).ne').1 hz
  · have hKO := hKW.trans inter_subset_right
    have hX := hω.memLp_inv_sqrt_smul_inverse_apply_hamiltonianVectorField hρ hO hOU hΦ hΦi
      (hK.of_le (by simp)) hKc hKO p
    rw [integral_sqrt_smul_apply_eq_integral_areaMeasure hρ η fun z hz ↦ by
        rw [ω.hamiltonianVectorField_eq_zero_of_notMem_tsupport_uncurry
          fun h ↦ hz (hOU (hKO h).1), map_zero],
      ← neg_eq_zero, ← integral_neg, ← h _ (hω.toLp_mem_conformalFrameHamiltonianVariationsOn hρ hO
        hOU hΦ hΦi hK hKc (hKW.trans inter_subset_left) hKO)]
    exact integral_congr_ae (hX.coeFn_toLp.mono fun z hz ↦ by simp only [hz, map_neg])

end IsNondegenerate

end Variations

/-! ### Detection of the cokernel -/

namespace IsNondegenerate

attribute [local instance] InnerProductSpace.complexToReal

variable [FiniteDimensional ℝ E] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {ω : SmoothTwoForm I M} (hω : ω.IsNondegenerate)
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)} {U : Set (ℝ × ℝ)}
  {ρ : ℝ × ℝ → ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {J : ℝ × ℝ → ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x} {Ks Kt : ℝ × ℝ → M → ℝ}
  {u : ℝ × ℝ → M} {Φ : ∀ z, F →L[ℝ] TangentSpace I (u z)}
  (hM : MemLp (ω.floerFrameConformalJetCoeff cov ρ J Ks Kt u Φ) ∞ (areaMeasure U ρ))
  {O : Set (ℝ × ℝ)} (hO : IsOpen O) (hOne : O.Nonempty) (hOU : O ⊆ U)
  (hΦ : ∀ v, ContinuousOn (fun z ↦ (⟨u z, Φ z v⟩ : TangentBundle I M)) O)
  (hΦi : ∀ z ∈ O, (Φ z).IsInvertible) {W : Set ((ℝ × ℝ) × M)} (hW : ∀ z ∈ O, W ∈ 𝓝 (z, u z))

include hω hM hO hOne hOU hΦ hΦi hW

/-- **Hamiltonian variations span the cokernel of the linearized Floer operator in a manifold, on
test sections off a null set.** Let `1 < p < ∞`, let `ρ` be a conformal weight on an open set `U`,
and let `Ω ⊆ U` be open and connected with `U \ Ω` a null set, such as the complement of finitely
many points of a connected `U`. Let `u` be a map into a manifold with a nondegenerate two-form and
`Φ` a frame along `u`, and let `D_u` be the operator on orthonormal jets with the coefficient field
`TauCeti.SmoothTwoForm.floerFrameConformalJetCoeff`, assumed essentially bounded; it is the
linearized Floer operator along `u` read in the frame when `Φ` is invertible, differentiable and
carries `i` to `J` along `u`. Let `S` be a closed subspace of `Lᵖ(U, ρ ds dt; F)` of finite
codimension containing `D_u ξ` for every test section `ξ` supported in `Ω`. Let the frame be
continuous and invertible over a nonempty open set `O ⊆ U`, and let `W` be a neighbourhood of the
graph of `u` over `O`. Then `S` and the Hamiltonian variations supported in `W` span
`Lᵖ(U, ρ ds dt; F)`. -/
theorem sup_span_conformalFrameHamiltonianVariationsOn_eq_top_of_forall_toW1p_mem (hp : 1 < p)
    (hpt : p ≠ ∞) (hρ : IsWeight U ρ) {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω)
    (hΩU : Ω ⊆ U) (hUΩ : volume (U \ Ω) = 0) {S : Submodule ℝ (Lp F p (areaMeasure U ρ))}
    (hSc : IsClosed (S : Set (Lp F p (areaMeasure U ρ)))) (hSf : S.CoFG)
    (hS : ∀ ξ : testSection F U, tsupport (ξ : ℝ × ℝ → F) ⊆ Ω →
      ((jetOperator p (areaMeasure U ρ) (ω.floerFrameConformalJetCoeff cov ρ J Ks Kt u Φ)).comp
        (W1p F U ρ p).subtypeL) (toW1p p hρ ξ) ∈ S) :
    S ⊔ Submodule.span ℝ (ω.conformalFrameHamiltonianVariationsOn U ρ p Φ W) = ⊤ := by
  have : FiniteDimensional ℝ F := FiniteDimensional.complexToReal F
  -- In the frame the operator is `∂_s + i ∂_t` plus a bounded term of order zero.
  have hcoeff : ω.floerFrameConformalJetCoeff cov ρ J Ks Kt u Φ = fun z ↦ firstOrderJetCoeff
      (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap
      ((√(ρ z))⁻¹ • ω.floerFrameCoeff cov J Ks Kt u Φ z) :=
    funext fun z ↦ ω.floerFrameConformalJetCoeff_def cov ρ J Ks Kt u Φ z
  have hq : 1 < p.conjExponent :=
    (ENNReal.HolderConjugate.lt_top_iff_one_lt p p.conjExponent).1 hpt.lt_top
  -- The zeroth-order coefficient is locally bounded on `U`.
  have hC : MemLpLoc ∞ U fun z ↦ (√(ρ z))⁻¹ • ω.floerFrameCoeff cov J Ks Kt u Φ z :=
    ((memLpLoc_of_memLp_areaMeasure hρ (hcoeff ▸ hM)).clm_comp_continuousOn
      (E := fun _ ↦ ContinuousLinearMap.inl ℝ F (F × F)) continuousOn_const).congr
        fun z _ ↦ by ext v; simp
  -- It suffices that every covector field annihilating `S` and the variations vanishes.
  refine Lp.sup_span_eq_top_of_forall_ae_eq_zero hp hpt hSc hSf fun η hηS hηT ↦ ?_
  have hη := memLpLoc_of_memLp_areaMeasure hρ (Lp.memLp η)
  refine ae_eq_zero_of_forall_integral_firstOrderJetCoeff_orthonormalJet_eq_zero hρ hΩ hΩc hΩU hUΩ
    contDiffOn_const
    (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toContinuousLinearMap_mul_self)
    (hC.mono_set hΩU) hq (hη.mono_set hΩU) (fun ξ hξ ↦ ?_) hO hOne hOU
    (hω.ae_eq_zero_of_forall_integral_conformalFrameHamiltonianVariationsOn_eq_zero hρ hO hOU hΦ hΦi
      hW ((hη.mono_set hOU).locallyIntegrableOn hq.le hO.isLocallyClosed) hηT)
  rw [← hηS _ (hS ξ hξ)]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_jetOperator (p := p) hM (toW1p p hρ ξ), coeFn_jetLp p hρ ξ] with z h₁ h₂
  rw [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, h₁, coe_toW1p, h₂, hcoeff]

end IsNondegenerate

end TauCeti.SmoothTwoForm
