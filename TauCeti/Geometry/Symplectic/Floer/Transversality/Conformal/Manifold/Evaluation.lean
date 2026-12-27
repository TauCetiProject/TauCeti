/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.Evaluation
public import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization.ConformalJet
public import TauCeti.Geometry.Symplectic.Hamiltonian.Localized.Frame
import Mathlib.Analysis.InnerProductSpace.Convex
import TauCeti.Analysis.Sobolev.Conformal.UniqueContinuation
import TauCeti.Geometry.Symplectic.Floer.Perturbation.Manifold
import TauCeti.MeasureTheory.Function.Lp.Dual.SupSpan

/-!
# Transversality of evaluation along Floer maps into a manifold

Let `U ⊆ ℝ × ℝ` be a connected open set with a conformal weight `ρ`, such as the pair of pants
`ℂ ∖ {0, 1}` with its cylindrical weight, let `u` be a map from `U` to a manifold `M` with a
nondegenerate two-form `ω`, and let `Φ` be a frame along `u` modelled on a finite-dimensional
complex inner product space `F`. Read in the frame and on orthonormal jets, the linearized Floer
operator along `u` is the operator `D_u : W^{1,p}_0(U, F) → Lᵖ(U, ρ ds dt; F)` with coefficient
field `TauCeti.SmoothTwoForm.floerFrameConformalJetCoeff`. For `p > 2` the elements of
`W^{1,p}_0(U, F)` are continuous, and the value `ξ (z)` in the frame is the tangent vector
`Φ z (ξ z)` of `M` at `u z`: it is the variation of the point `u z`. Counting Floer maps through
given cycles, or attached at interior points to other curves, requires `D_u` to be onto together
with these values at finitely many points `z i ∈ U`. This file proves that Hamiltonian variations
achieve this.

* `TauCeti.SmoothTwoForm.conformalFrameHamiltonianVariationsOn ω U ρ p Φ W` is the set of classes in
  `Lᵖ(U, ρ ds dt; F)` of the fields `-ρ^(-1/2) X_{δK}(u)`, read in the frame `Φ`, for smooth `δK`
  with compact support in `W ⊆ (ℝ × ℝ) × M`. These are the directions in which the Floer operator
  moves, in the orthonormal frame of the metric `ρ (ds² + dt²)`
  (`exists_inv_sqrt_smul_floerOperator_add_smul_eq_of_mem_conformalFrameHamiltonianVariationsOn`,
  in the namespace `TauCeti.SmoothTwoForm`).
* **Cokernel detection on `W^{1,p}`.** For `1 < p < ∞`, a closed subspace of finite codimension
  containing `D_u ξ` for the test sections `ξ` supported in a connected open set of full measure,
  and the variations supported near the graph of `u` over a nonempty open set, together span
  `Lᵖ(U, ρ ds dt; F)`
  (`sup_span_conformalFrameHamiltonianVariationsOn_eq_top_of_forall_toW1p_mem`).
* **Evaluation, dense range.** For `2 < p < ∞`, the range of `ξ ↦ (D_u ξ, (ξ (z i))ᵢ)` and the
  variations `(y, 0)` span a dense subspace of the pairs `(g, a)` such that the tuple `a` agrees at
  coinciding points. No Fredholm property is needed
  (`topologicalClosure_range_prod_pointEval_sup_span_conformalFrameHamiltonianVariationsOn_eq`).
* **Evaluation, range of finite codimension.** If the range of `D_u` has finite codimension, they
  span all of these pairs
  (`range_prod_pointEval_sup_span_conformalFrameHamiltonianVariationsOn_prod_bot_eq`), and finitely
  many variations suffice
  (`exists_hamiltonianVariations_range_prod_pointEval_sup_span_range_prod_bot_eq`). In terms of
  tangent vectors, `D_u ξ + ∑ cᵢ yᵢ` and the vectors `Φ (z i) (ξ (z i)) ∈ T_{u (z i)} M` can be
  prescribed at the same time (`exists_hamiltonianVariations_forall_exists_continuousValue_eq`).

The last five are in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`. They are the
counterparts in a manifold of the statements of
`TauCeti.Geometry.Symplectic.Floer.Transversality.Conformal.Evaluation` for symplectic vector
spaces. No hypothesis is placed on `u` beyond the continuity of the frame over the open set on which
the variations are supported; in particular `u` may be constant there. The data enter only through
the essential boundedness of the coefficient field.

**Proof.** A covector field `η` representing a functional on the cokernel which vanishes on `D_u ξ`
only for the `ξ` vanishing at the points `z i` solves the adjoint equation on `U ∖ {z i}`. The
variations force `η = 0` on a nonempty open set, and unique continuation for a Cauchy–Riemann
operator with rough zeroth-order coefficient
(`ae_eq_zero_of_forall_integral_firstOrderJetCoeff_orthonormalJet_eq_zero`, in the namespace
`TauCeti.ConformalSobolev`) gives `η = 0` on the connected set `U ∖ {z i}`.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 3.4 (transversality of evaluation maps) and Section 8.1
  (perturbed pseudoholomorphic curves).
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
  rw [hz, map_neg, map_smul]
  by_cases hzO : z ∈ O
  · rw [(hΦi z hzO).self_apply_inverse]
  · rw [ω.hamiltonianVectorField_eq_zero_of_notMem_tsupport_uncurry fun h ↦ hzO (hδKO h).1,
      map_zero, map_zero]

/-- **Hamiltonian variations detect covector fields over `O`.** Let `W` be a neighbourhood of the
graph of `u` over an open set `O ⊆ U` on which the frame is continuous and invertible. A covector
field `η` in `L^q` of the area measure, `q ≥ 1`, with `∫ η g ρ ds dt = 0` for every Hamiltonian
variation `g` supported in `W` vanishes almost everywhere on `O`. -/
theorem ae_eq_zero_of_forall_integral_conformalFrameHamiltonianVariationsOn_eq_zero [T2Space M]
    (hW : ∀ z ∈ O, W ∈ 𝓝 (z, u z)) {q : ℝ≥0∞} (hq : 1 ≤ q) {η : ℝ × ℝ → F →L[ℝ] ℝ}
    (hη : MemLp η q (areaMeasure U ρ))
    (h : ∀ g ∈ ω.conformalFrameHamiltonianVariationsOn U ρ p Φ W,
      ∫ z, η z (g z) ∂areaMeasure U ρ = 0) :
    η =ᵐ[volume.restrict O] 0 := by
  -- Against Lebesgue measure the pairing is integration against `√ρ η`.
  have hη' : LocallyIntegrableOn (fun z ↦ √(ρ z) • η z) O volume :=
    (((memLpLoc_of_memLp_areaMeasure hρ hη).continuousOn_smul hρ.continuousOn.sqrt).mono_set
      hOU).locallyIntegrableOn hq hO.isLocallyClosed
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

/-! ### Detection of the cokernel and evaluation -/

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
many points of a connected `U`. Let `u` be a map into a manifold with a nondegenerate two-form, and
let the coefficient field of the linearized Floer operator `D_u` along `u`, read in a frame `Φ`, be
essentially bounded. Let `S` be a closed subspace of `Lᵖ(U, ρ ds dt; F)` of finite codimension
containing `D_u ξ` for every test section `ξ` supported in `Ω`. Let the frame be continuous and
invertible over a nonempty open set `O ⊆ U`, and let `W` be a neighbourhood of the graph of `u` over
`O`. Then `S` and the Hamiltonian variations supported in `W` span `Lᵖ(U, ρ ds dt; F)`. -/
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
  -- It suffices that every covector field annihilating `S` and the variations vanishes.
  refine Lp.sup_span_eq_top_of_forall_ae_eq_zero hp hpt hSc hSf fun η hηS hηT ↦ ?_
  refine ae_eq_zero_of_forall_integral_firstOrderJetCoeff_orthonormalJet_eq_zero hρ hΩ hΩc hΩU hUΩ
    contDiffOn_const
    (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toContinuousLinearMap_mul_self)
    (hcoeff ▸ hM) hq (Lp.memLp η) (fun ξ hξ ↦ ?_) hO hOne hOU
    (hω.ae_eq_zero_of_forall_integral_conformalFrameHamiltonianVariationsOn_eq_zero hρ hO hOU hΦ hΦi
      hW hq.le (Lp.memLp η) hηT)
  rw [← hηS _ (hS ξ hξ)]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_jetOperator (p := p) hM (toW1p p hρ ξ), coeFn_jetLp p hρ ξ] with z h₁ h₂
  rw [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, h₁, coe_toW1p, h₂, hcoeff]

variable {κ : Type*} [Finite κ] {z : κ → ℝ × ℝ} (hρ : HasBoundedGeometry U ρ) (hp : 2 < p)
  (hpt : p ≠ ∞) (hU : IsPreconnected U) (hz : ∀ i, z i ∈ U)

include hp hpt hU hz

/-- **The universal linearized Floer operator in a manifold, with evaluation, has dense range.** Let
`U` be a connected open set with a weight `ρ` of bounded geometry and let `2 < p < ∞`. Let `u` be a
map into a manifold with a nondegenerate two-form, and let the coefficient field of the linearized
Floer operator `D_u` along `u`, read in a frame `Φ`, be essentially bounded. Let the frame be
continuous and invertible over a nonempty open set `O ⊆ U`, let `W` be a neighbourhood of the graph
of `u` over `O`, and let `z i` be finitely many points of `U`, possibly with repetitions. Then the
pairs `(D_u ξ + d, (ξ (z i))ᵢ)`, with `d` in the span of the Hamiltonian variations supported in
`W`, are dense in the pairs `(g, a)` for which `a` agrees at coinciding points, that is,
`a.FactorsThrough z`. -/
theorem topologicalClosure_range_prod_pointEval_sup_span_conformalFrameHamiltonianVariationsOn_eq :
    ((((jetOperator p (areaMeasure U ρ) (ω.floerFrameConformalJetCoeff cov ρ J Ks Kt u Φ)).comp
        (W1p F U ρ p).subtypeL).prod (pointEval p hρ z)).range ⊔
      (Submodule.span ℝ (ω.conformalFrameHamiltonianVariationsOn U ρ p Φ W)).prod
        ⊥).topologicalClosure =
      (⊤ : Submodule ℝ (Lp F p (areaMeasure U ρ))).prod (LinearMap.funLeft ℝ F z).range :=
  have : FiniteDimensional ℝ F := FiniteDimensional.complexToReal F
  topologicalClosure_range_prod_pointEval_sup_prod_bot_eq hρ hp hpt hU hz
    fun _ hΩ hΩc hΩU hUΩ _ hSc hSf hS ↦
      hω.sup_span_conformalFrameHamiltonianVariationsOn_eq_top_of_forall_toW1p_mem hM hO hOne hOU hΦ
        hΦi hW (ENNReal.one_lt_two.trans hp) hpt hρ.isWeight hΩ hΩc hΩU hUΩ hSc hSf hS

variable (hD : ((jetOperator p (areaMeasure U ρ)
  (ω.floerFrameConformalJetCoeff cov ρ J Ks Kt u Φ)).comp (W1p F U ρ p).subtypeL).range.CoFG)

include hD

/-- **The universal linearized Floer operator in a manifold, with evaluation, has the largest
possible range.** Under the hypotheses of
`topologicalClosure_range_prod_pointEval_sup_span_conformalFrameHamiltonianVariationsOn_eq`, in the
namespace `TauCeti.SmoothTwoForm.IsNondegenerate`, let the range of
`D_u : W^{1,p}_0(U, F) → Lᵖ(U, ρ ds dt; F)` have finite codimension, as when `D_u` is Fredholm. Then
the pairs `(D_u ξ + d, (ξ (z i))ᵢ)`, with `d` in the span of the Hamiltonian variations supported in
`W`, are exactly the pairs `(g, a)` for which `a` agrees at coinciding points. For distinct points
these are all pairs. -/
theorem range_prod_pointEval_sup_span_conformalFrameHamiltonianVariationsOn_prod_bot_eq :
    (((jetOperator p (areaMeasure U ρ) (ω.floerFrameConformalJetCoeff cov ρ J Ks Kt u Φ)).comp
        (W1p F U ρ p).subtypeL).prod (pointEval p hρ z)).range ⊔
      (Submodule.span ℝ (ω.conformalFrameHamiltonianVariationsOn U ρ p Φ W)).prod ⊥ =
        (⊤ : Submodule ℝ (Lp F p (areaMeasure U ρ))).prod (LinearMap.funLeft ℝ F z).range :=
  have : FiniteDimensional ℝ F := FiniteDimensional.complexToReal F
  range_prod_pointEval_sup_prod_bot_eq hρ hp hpt hU hz hD
    fun _ hΩ hΩc hΩU hUΩ _ hSc hSf hS ↦
      hω.sup_span_conformalFrameHamiltonianVariationsOn_eq_top_of_forall_toW1p_mem hM hO hOne hOU hΦ
        hΦi hW (ENNReal.one_lt_two.trans hp) hpt hρ.isWeight hΩ hΩc hΩU hUΩ hSc hSf hS

/-- **Finitely many Hamiltonian variations suffice for the operator with evaluation in a manifold.**
Under the hypotheses of
`range_prod_pointEval_sup_span_conformalFrameHamiltonianVariationsOn_prod_bot_eq`, in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`, there are finitely many Hamiltonian variations
`d₁, …, dₙ` supported in `W` such that the pairs `(D_u ξ + ∑ cᵢ dᵢ, (ξ (z i))ᵢ)` are exactly the
pairs `(g, a)` for which `a` agrees at coinciding points. -/
theorem exists_hamiltonianVariations_range_prod_pointEval_sup_span_range_prod_bot_eq :
    ∃ (n : ℕ) (d : Fin n → Lp F p (areaMeasure U ρ)),
      (∀ i, d i ∈ ω.conformalFrameHamiltonianVariationsOn U ρ p Φ W) ∧
      (((jetOperator p (areaMeasure U ρ) (ω.floerFrameConformalJetCoeff cov ρ J Ks Kt u Φ)).comp
          (W1p F U ρ p).subtypeL).prod (pointEval p hρ z)).range ⊔
        (Submodule.span ℝ (range d)).prod ⊥ =
          (⊤ : Submodule ℝ (Lp F p (areaMeasure U ρ))).prod (LinearMap.funLeft ℝ F z).range :=
  have : FiniteDimensional ℝ F := FiniteDimensional.complexToReal F
  exists_fin_range_prod_pointEval_sup_span_range_prod_bot_eq hρ hp hpt hz hD
    (hω.range_prod_pointEval_sup_span_conformalFrameHamiltonianVariationsOn_prod_bot_eq hM hO hOne
      hOU hΦ hΦi hW hρ hp hpt hU hz hD)

/-- **The linearized equation and the values at marked points can be prescribed together.** Under
the hypotheses of
`range_prod_pointEval_sup_span_conformalFrameHamiltonianVariationsOn_prod_bot_eq`, in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`, let the frame also be invertible at the points `z i`. Then
there are finitely many Hamiltonian variations `d₁, …, dₙ` supported in `W` such that for every
`g ∈ Lᵖ(U, ρ ds dt; F)` and every vector field `v` along `u` there are `ξ ∈ W^{1,p}_0(U, F)` and
weights `c` with `D_u ξ + ∑ cᵢ dᵢ = g` and `Φ (z i) (ξ (z i)) = v (z i)` in `T_{u (z i)} M` for all
`i`. With `g = 0`, this says that evaluation at distinct points maps the solutions `(ξ, c)` of the
universal linearized equation onto `∏ᵢ T_{u (z i)} M`. -/
theorem exists_hamiltonianVariations_forall_exists_continuousValue_eq
    (hΦz : ∀ i, (Φ (z i)).IsInvertible) :
    ∃ (n : ℕ) (d : Fin n → Lp F p (areaMeasure U ρ)),
      (∀ i, d i ∈ ω.conformalFrameHamiltonianVariationsOn U ρ p Φ W) ∧
      ∀ (g : Lp F p (areaMeasure U ρ)) (v : ∀ w, TangentSpace I (u w)),
        ∃ (ξ : W1p F U ρ p) (c : Fin n → ℝ),
          jetOperator p (areaMeasure U ρ) (ω.floerFrameConformalJetCoeff cov ρ J Ks Kt u Φ) ξ +
            ∑ i, c i • d i = g ∧
          ∀ i, Φ (z i) (continuousValue p hρ ξ (z i)) = v (z i) := by
  obtain ⟨n, d, hd, hspan⟩ :=
    hω.exists_hamiltonianVariations_range_prod_pointEval_sup_span_range_prod_bot_eq hM hO hOne hOU
      hΦ hΦi hW hρ hp hpt hU hz hD
  refine ⟨n, d, hd, fun g v ↦ ?_⟩
  have hmem : (g, fun i ↦ (Φ (z i)).inverse (v (z i))) ∈
      (⊤ : Submodule ℝ (Lp F p (areaMeasure U ρ))).prod (LinearMap.funLeft ℝ F z).range :=
    ⟨trivial, fun w ↦ (Φ w).inverse (v w), rfl⟩
  rw [← hspan] at hmem
  obtain ⟨_, ⟨ξ, rfl⟩, ⟨y, b⟩, ⟨hy, hb⟩, hsum⟩ := Submodule.mem_sup.1 hmem
  obtain rfl : b = 0 := hb
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hy
  refine ⟨ξ, c, congrArg Prod.fst hsum, fun i ↦ ?_⟩
  have hi : continuousValue p hρ ξ (z i) = (Φ (z i)).inverse (v (z i)) := by
    simpa using congrFun (congrArg Prod.snd hsum) i
  rw [hi, (hΦz i).self_apply_inverse]

end IsNondegenerate

end TauCeti.SmoothTwoForm
