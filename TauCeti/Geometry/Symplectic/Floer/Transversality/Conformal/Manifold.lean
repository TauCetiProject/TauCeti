/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.Fredholm.Basic
public import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization.ConformalJet
public import TauCeti.Geometry.Symplectic.Hamiltonian.Localized.Frame
import TauCeti.Analysis.Fredholm.Stabilization
import TauCeti.Analysis.Sobolev.Conformal.UniqueContinuation
import TauCeti.Geometry.Symplectic.Floer.Perturbation.Manifold

/-!
# Hamiltonian variations and the cokernel of the linearized Floer operator in a manifold

Let `U ⊆ ℝ × ℝ` be a connected open set with a conformal weight `ρ`, let `u` be a map from `U` to a
manifold `M` with a nondegenerate two-form `ω`, and let `Φ` be a frame along `u` modelled on a
finite-dimensional complex inner product space `F`. Read in the frame, the linearized Floer operator
along `u` is the operator `D_u : W^{1,2}_0(U, F) → L²(U, F)` on conformal jets with coefficient
field `TauCeti.SmoothTwoForm.floerFrameConformalJetCoeff`. A smooth compactly supported variation
`δK` of the Hamiltonian perturbation moves the Floer operator by `-X_{δK}(u)`, the Hamiltonian
vector field of `δK` along `u`. This file proves that these directions, for variations supported
near the graph of `u` over any nonempty open subset of `U`, detect the whole cokernel of `D_u`.

* `TauCeti.SmoothTwoForm.frameHamiltonianVariationsOn ω U Φ W` is the set of `L²` classes on `U` of
  the fields `-X_{δK}(u)`, read in the frame `Φ`, for smooth `δK` with compact support in
  `W ⊆ (ℝ × ℝ) × M`. When `ω` is nondegenerate, every `δK` supported over a set on which the frame
  is continuous and invertible has its class in the set
  (`TauCeti.SmoothTwoForm.IsNondegenerate.toLp_mem_frameHamiltonianVariationsOn`), and the elements
  of the set are the directions in which the Floer operator moves
  (`TauCeti.SmoothTwoForm.exists_floerOperator_add_smul_eq_of_mem_frameHamiltonianVariationsOn`).
* **Cokernel detection.** An element of `L²(U, F)` orthogonal to the range of `D_u` and to the
  variations supported in a neighbourhood `W` of the graph of `u` over a nonempty open set `O ⊆ U`
  is zero (`eq_zero_of_mem_orthogonal_range_floerFrameConformalJetCoeff`).
* **Density.** Equivalently, the range of `D_u` and these variations span a dense subspace
  (`dense_range_sup_span_frameHamiltonianVariationsOn`).
* **Surjectivity.** When `D_u` is Fredholm, finitely many variations `y₁, …, y_N` make the operator
  `(ξ, c) ↦ D_u ξ + ∑ cᵢ yᵢ` onto (`exists_surjective_coprod_frameHamiltonianVariationsOn`). It is
  the linearization at `(u, 0)` of the Floer operator of the family of perturbations
  `K_s + ∑ cᵢ δKᵢ`.

The last three are in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`. They are the
counterparts in a manifold of the statements of
`TauCeti.Geometry.Symplectic.Floer.Transversality.Conformal` for symplectic vector spaces. No
hypothesis is placed on `u` over `O`: it may be constant there. The data enter only through the
essential boundedness of the coefficient field, and the frame only through its continuity and
invertibility over `O`.

**Proof.** Testing against the variations shows that a cokernel element vanishes almost everywhere
on `O`
(`ae_eq_zero_of_forall_integral_apply_inverse_hamiltonianVectorField_eq_zero`, in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`). In the frame `D_u` is `∂_s + i ∂_t` plus a term of order
zero with locally bounded coefficient, so unique continuation for its cokernel
(`TauCeti.ConformalSobolev.eq_zero_of_mem_orthogonal_range_jetOperator_firstOrderJetCoeff`) spreads
the vanishing over the connected set `U`.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Proposition 3.2.1 and Section 8.1, on the surjectivity of the
  universal linearized operator and on Hamiltonian perturbations.
* A. Floer, H. Hofer and D. Salamon, *Transversality in elliptic Morse theory for the symplectic
  action*, Duke Math. J. 80 (1995), 251–292.
-/

public section

noncomputable section

open Bundle Function MeasureTheory Set Filter TauCeti.ConformalSobolev
open scoped ENNReal InnerProductSpace Manifold Topology

namespace TauCeti.SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M]

/-! ### Hamiltonian variations in a frame -/

section Variations

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (ω : SmoothTwoForm I M)
  (U : Set (ℝ × ℝ)) {u : ℝ × ℝ → M} (Φ : ∀ z, F →L[ℝ] TangentSpace I (u z))
  (W : Set ((ℝ × ℝ) × M))

/-- The **Hamiltonian variations** of the Floer operator along `u` on `U`, read in a frame `Φ` along
`u`, for perturbations supported in `W ⊆ (ℝ × ℝ) × M`: the `L²` classes `g` on `U` with
`Φ g = -X_{δK}(u)` for a smooth family `δK` of Hamiltonians with compact support in `W`. The field
`-X_{δK}(u)` is the change of the Floer operator when `δK` is added to the `ds` component of the
perturbation. -/
def frameHamiltonianVariationsOn : Set (Lp F 2 (volume.restrict U)) :=
  {g | ∃ δK : ℝ × ℝ → M → ℝ, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞) (uncurry δK) ∧
    HasCompactSupport (uncurry δK) ∧ tsupport (uncurry δK) ⊆ W ∧
      ∀ᵐ z ∂volume.restrict U, Φ z (g z) = -ω.hamiltonianVectorField (δK z) (u z)}

variable {ω U Φ W}

/-- Membership in the Hamiltonian variations read in a frame. -/
theorem mem_frameHamiltonianVariationsOn_iff {g : Lp F 2 (volume.restrict U)} :
    g ∈ ω.frameHamiltonianVariationsOn U Φ W ↔ ∃ δK : ℝ × ℝ → M → ℝ,
      ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞) (uncurry δK) ∧ HasCompactSupport (uncurry δK) ∧
        tsupport (uncurry δK) ⊆ W ∧
          ∀ᵐ z ∂volume.restrict U, Φ z (g z) = -ω.hamiltonianVectorField (δK z) (u z) :=
  Iff.rfl

/-- The Hamiltonian variations grow with the set `W` in which the variations are supported. -/
theorem frameHamiltonianVariationsOn_mono {W' : Set ((ℝ × ℝ) × M)} (hW : W ⊆ W') :
    ω.frameHamiltonianVariationsOn U Φ W ⊆ ω.frameHamiltonianVariationsOn U Φ W' :=
  fun _ ⟨δK, hδK, hc, hs, hg⟩ ↦ ⟨δK, hδK, hc, hs.trans hW, hg⟩

/-- **The Hamiltonian variations are the directions in which the Floer operator moves.** For a
Hamiltonian variation `g` read in the frame `Φ` there is a smooth compactly supported family `δK`
with support in `W` such that, almost everywhere on `U` and for every real `r`, adding `r δK` to the
`ds` component `K_s` of the perturbation adds `r Φ g` to the Floer operator of `u`. -/
theorem exists_floerOperator_add_smul_eq_of_mem_frameHamiltonianVariationsOn
    (J : ℝ × ℝ → ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x) {Ks : ℝ × ℝ → M → ℝ}
    (Kt : ℝ × ℝ → M → ℝ) (hU : MeasurableSet U)
    (hKs : ∀ z ∈ U, MDifferentiableAt I 𝓘(ℝ) (Ks z) (u z)) {g : Lp F 2 (volume.restrict U)}
    (hg : g ∈ ω.frameHamiltonianVariationsOn U Φ W) :
    ∃ δK : ℝ × ℝ → M → ℝ, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞) (uncurry δK) ∧
      HasCompactSupport (uncurry δK) ∧ tsupport (uncurry δK) ⊆ W ∧
        ∀ᵐ z ∂volume.restrict U, ∀ r : ℝ,
          ω.floerOperator J (fun w ↦ Ks w + r • δK w) Kt u z =
            ω.floerOperator J Ks Kt u z + r • Φ z (g z) := by
  obtain ⟨δK, hδK, hc, hs, hg⟩ := hg
  refine ⟨δK, hδK, hc, hs, ?_⟩
  filter_upwards [hg, ae_restrict_mem hU] with z hz hzU r
  have hd : MDifferentiableAt I 𝓘(ℝ) (δK z) (u z) :=
    (hδK.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp)
  rw [ω.floerOperator_add_smul_left J Ks Kt u δK z (hKs z hzU) hd, hz, smul_neg, sub_eq_add_neg]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- **Every localized variation gives a Hamiltonian variation in the frame.** Let `Φ` be a frame
along `u`, continuous on a set `O` as a family of maps into the tangent bundle. For a smooth family
`δK` of Hamiltonians with compact support in `W` and over `O`, the field `-X_{δK}(u)` read in
the frame is in `L²`, and its class on `U` is a Hamiltonian variation. -/
theorem IsNondegenerate.toLp_mem_frameHamiltonianVariationsOn (hω : ω.IsNondegenerate)
    {O : Set (ℝ × ℝ)}
    (hΦ : ∀ v, ContinuousOn (fun z ↦ (⟨u z, Φ z v⟩ : TangentBundle I M)) O)
    (hΦi : ∀ z ∈ O, (Φ z).IsInvertible) {δK : ℝ × ℝ → M → ℝ}
    (hδK : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞) (uncurry δK))
    (hc : HasCompactSupport (uncurry δK)) (hW : tsupport (uncurry δK) ⊆ W)
    (hδKO : tsupport (uncurry δK) ⊆ O ×ˢ univ) :
    (((hω.memLp_inverse_apply_hamiltonianVectorField hΦ hΦi (hδK.of_le (by simp)) hc hδKO
      2).restrict U).neg).toLp _ ∈ ω.frameHamiltonianVariationsOn U Φ W := by
  refine ⟨δK, hδK, hc, hW, ?_⟩
  filter_upwards [MemLp.coeFn_toLp (((hω.memLp_inverse_apply_hamiltonianVectorField hΦ hΦi
    (hδK.of_le (by simp)) hc hδKO 2).restrict U).neg)] with z hz
  rw [hz, Pi.neg_apply, map_neg]
  by_cases hzO : z ∈ O
  · rw [(hΦi z hzO).self_apply_inverse]
  · rw [ω.hamiltonianVectorField_eq_zero_of_notMem_tsupport_uncurry fun h ↦ hzO (hδKO h).1,
      map_zero, map_zero]

end Variations

/-! ### Detection of the cokernel -/

section Cokernel

-- The low priority makes `L²(U, F)` a real Hilbert space through `L2.innerProductSpace`.
attribute [local instance low] InnerProductSpace.complexToReal

variable [FiniteDimensional ℝ E] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {ω : SmoothTwoForm I M} (hω : ω.IsNondegenerate)
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)} {U : Set (ℝ × ℝ)}
  {ρ : ℝ × ℝ → ℝ} (hρ : IsWeight U ρ) (hU : IsPreconnected U)
  {J : ℝ × ℝ → ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x} {Ks Kt : ℝ × ℝ → M → ℝ}
  {u : ℝ × ℝ → M} {Φ : ∀ z, F →L[ℝ] TangentSpace I (u z)}
  (hM : MemLp (ω.floerFrameConformalJetCoeff cov ρ J Ks Kt u Φ) ∞ (volume.restrict U))
  {O : Set (ℝ × ℝ)} (hO : IsOpen O) (hOne : O.Nonempty) (hOU : O ⊆ U)
  (hΦ : ∀ v, ContinuousOn (fun z ↦ (⟨u z, Φ z v⟩ : TangentBundle I M)) O)
  (hΦi : ∀ z ∈ O, (Φ z).IsInvertible) {W : Set ((ℝ × ℝ) × M)} (hW : ∀ z ∈ O, W ∈ 𝓝 (z, u z))

namespace IsNondegenerate

include hω hO hOU hΦ hΦi hW in
/-- An element of `L²(U, F)` orthogonal to the Hamiltonian variations supported in a neighbourhood
of the graph of `u` over an open set `O ⊆ U` vanishes almost everywhere on `O`. -/
theorem ae_eq_zero_of_mem_orthogonal_frameHamiltonianVariationsOn
    {h : Lp F 2 (volume.restrict U)}
    (hvar : h ∈ (Submodule.span ℝ (ω.frameHamiltonianVariationsOn U Φ W))ᗮ) :
    h =ᵐ[volume.restrict O] 0 := by
  have : FiniteDimensional ℝ F := FiniteDimensional.complexToReal F
  have hη : LocallyIntegrableOn (fun z ↦ innerSL ℝ (h z)) O volume :=
    (((Lp.memLp h).memLpLoc.mono_set hOU).clm_comp (innerSL ℝ)).locallyIntegrableOn
      one_le_two hO.isLocallyClosed
  have h0 := hω.ae_eq_zero_of_forall_integral_apply_inverse_hamiltonianVectorField_eq_zero hΦ hΦi hO
    (W := W ∩ O ×ˢ univ)
    (fun z hz ↦ inter_mem (hW z hz) ((hO.prod isOpen_univ).mem_nhds ⟨hz, mem_univ _⟩)) hη
    fun K hK hKc hKW ↦ ?_
  · filter_upwards [(ae_restrict_iff' hO.measurableSet).2 h0] with z hz
    simpa using congrArg norm hz
  · -- The integral is minus the inner product of `h` with the variation given by `K`.
    have hKO := hKW.trans inter_subset_right
    have hX := hω.memLp_inverse_apply_hamiltonianVectorField (μ := volume) hΦ hΦi
      (hK.of_le (by simp)) hKc hKO 2
    have hin := (Submodule.mem_orthogonal' _ _).1 hvar _ (Submodule.subset_span
      (hω.toLp_mem_frameHamiltonianVariationsOn hΦ hΦi hK hKc (hKW.trans inter_subset_left) hKO))
    rw [MeasureTheory.L2.inner_def] at hin
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) fun z hz ↦ ?_]
    · rw [← neg_eq_zero, ← integral_neg, ← hin]
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp ((hX.restrict U).neg)] with z hz
      rw [hz, Pi.neg_apply, inner_neg_right, innerSL_apply_apply]
    · rw [ω.hamiltonianVectorField_eq_zero_of_notMem_tsupport_uncurry fun h ↦ hz (hOU (hKO h).1),
        map_zero, map_zero]

include hω hρ hU hM hO hOne hOU hΦ hΦi hW

/-- **Hamiltonian variations detect the cokernel of the linearized Floer operator in a manifold.**
Let `U` be a connected open set with a conformal weight `ρ`, let `u` be a map into a manifold with a
nondegenerate two-form, and let the coefficient field on conformal jets of the linearized Floer
operator along `u`, read in a frame `Φ`, be essentially bounded on `U`. Let the frame be continuous
over a nonempty open set `O ⊆ U`, and let `W` be a neighbourhood of the graph of `u` over `O`. An
element of `L²(U, F)` orthogonal to the range of the operator on `W^{1,2}_0(U, F)` and to the
Hamiltonian variations supported in `W` is zero. -/
theorem eq_zero_of_mem_orthogonal_range_floerFrameConformalJetCoeff
    {h : Lp F 2 (volume.restrict U)}
    (hD : h ∈ ((jetOperator 2 (volume.restrict U)
      (ω.floerFrameConformalJetCoeff cov ρ J Ks Kt u Φ)).comp (H1 F U ρ).subtypeL).rangeᗮ)
    (hvar : h ∈ (Submodule.span ℝ (ω.frameHamiltonianVariationsOn U Φ W))ᗮ) : h = 0 := by
  have : FiniteDimensional ℝ F := FiniteDimensional.complexToReal F
  -- In the frame the operator is `∂_s + i ∂_t` plus a bounded term of order zero.
  have hcoeff : ω.floerFrameConformalJetCoeff cov ρ J Ks Kt u Φ = fun z ↦ firstOrderJetCoeff
      (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap
      ((√(ρ z))⁻¹ • ω.floerFrameCoeff cov J Ks Kt u Φ z) :=
    funext fun z ↦ ω.floerFrameConformalJetCoeff_def cov ρ J Ks Kt u Φ z
  rw [hcoeff] at hM hD
  exact eq_zero_of_mem_orthogonal_range_jetOperator_firstOrderJetCoeff hρ hU contDiffOn_const
    (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toContinuousLinearMap_mul_self) hM hD hO
    hOne hOU (hω.ae_eq_zero_of_mem_orthogonal_frameHamiltonianVariationsOn hO hOU hΦ hΦi hW hvar)

/-- **The universal linearized operator in a manifold has dense range.** Under the hypotheses of
`TauCeti.SmoothTwoForm.IsNondegenerate.eq_zero_of_mem_orthogonal_range_floerFrameConformalJetCoeff`,
the range of the linearized Floer operator on `W^{1,2}_0(U, F)`, read in the frame, and the
Hamiltonian variations supported in `W` together span a dense subspace of `L²(U, F)`. -/
theorem dense_range_sup_span_frameHamiltonianVariationsOn :
    Dense ((((jetOperator 2 (volume.restrict U)
      (ω.floerFrameConformalJetCoeff cov ρ J Ks Kt u Φ)).comp (H1 F U ρ).subtypeL).range ⊔
        Submodule.span ℝ (ω.frameHamiltonianVariationsOn U Φ W) :
          Submodule ℝ (Lp F 2 (volume.restrict U))) : Set (Lp F 2 (volume.restrict U))) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    ← Submodule.inf_orthogonal, eq_bot_iff]
  exact fun h hh ↦ hω.eq_zero_of_mem_orthogonal_range_floerFrameConformalJetCoeff hρ hU hM hO hOne
    hOU hΦ hΦi hW hh.1 hh.2

/-- **Finitely many Hamiltonian variations make the linearized operator in a manifold onto.** Under
the hypotheses of
`TauCeti.SmoothTwoForm.IsNondegenerate.eq_zero_of_mem_orthogonal_range_floerFrameConformalJetCoeff`,
if the linearized Floer operator `D_u` on `W^{1,2}_0(U, F)`, read in the frame, is Fredholm, there
are finitely many Hamiltonian variations `y₁, …, y_N` supported in `W` such that
`(ξ, c) ↦ D_u ξ + ∑ cᵢ yᵢ` maps `W^{1,2}_0(U, F) × ℝᴺ` onto `L²(U, F)`. -/
theorem exists_surjective_coprod_frameHamiltonianVariationsOn
    (hD : ((jetOperator 2 (volume.restrict U)
      (ω.floerFrameConformalJetCoeff cov ρ J Ks Kt u Φ)).comp (H1 F U ρ).subtypeL).IsFredholm) :
    ∃ (N : ℕ) (y : Fin N → Lp F 2 (volume.restrict U)),
      (∀ i, y i ∈ ω.frameHamiltonianVariationsOn U Φ W) ∧
      Surjective (((jetOperator 2 (volume.restrict U)
        (ω.floerFrameConformalJetCoeff cov ρ J Ks Kt u Φ)).comp (H1 F U ρ).subtypeL).coprod
          (Fintype.linearCombination ℝ y).toContinuousLinearMap) :=
  hD.exists_surjective_coprod_fintypeLinearCombination_of_dense
    (hω.dense_range_sup_span_frameHamiltonianVariationsOn hρ hU hM hO hOne hOU hΦ hΦi hW)

end IsNondegenerate

end Cokernel

end TauCeti.SmoothTwoForm
