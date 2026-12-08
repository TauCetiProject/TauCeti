/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.BesselFunction
public import TauCeti.GroupTheory.SemidirectProduct.Graph
public import TauCeti.RepresentationTheory.Continuous.Unitary.QuotientOrthogonality

/-!
# Orthonormality of Bessel functions on `U \ G`

Let `G` be the unitary group of the split form of `diag(1_κ, -N)` over `ℂ`, `U` its unipotent
Bessel group and `ι = TauCeti.splitInclusion ϱ N` the embedding of `U(κ)`. Let `ν` be a measure on
`U`, invariant under inversion and under conjugation by `ι(U(κ))`, for which the action of `U` on
`G` by left multiplication has an orbit cutoff, and let `μ` be a left invariant measure on `G`.
Then `ν.cutoffMeasure μ` computes integrals over `U \ G` of left `U`-invariant functions.

Let `W : G → E` be a Bessel function (`TauCeti.IsBesselFunction`) whose type `π` is irreducible,
with `E` a finite-dimensional complex inner product space. The phase `ψ(σ(n))` by which `W`
transforms under `n ∈ U` has norm one, so `y ↦ W(y) ⊗ W(y)^*` is left `U`-invariant, and its
integral over `U \ G` commutes with `π`. By Schur's lemma it is the scalar `‖W‖₂² / dim E`.
Hence:

* `TauCeti.IsBesselFunction.integral_inner_basis_mul_inner_eq_ite`: if `‖W‖₂² = dim E`, then for
  any orthonormal basis `b` of `E`, the Gram matrix `∫ ⟪b i, W⟫ ⟪W, b j⟫` over `U \ G` is the
  identity. The coordinates `⟪b i, W⟫` themselves change by the phase `ψ(σ(n))` under `n ∈ U`, so
  only their products are functions on `U \ G`;
* `TauCeti.IsBesselFunction.exists_integral_rankOne_eq_smul_id`: if `‖W‖₂² ≤ dim E`, then
  `∫ W ⊗ W^*` over `U \ G` is `c` times the identity for some `c ∈ [0, 1]`;
* `TauCeti.IsBesselFunction.integral_norm_inner_sq_le`: if `‖W‖₂² ≤ dim E`, then
  `∫ |⟪v, W⟫|² ≤ ‖v‖²` over `U \ G` for every `v ∈ E`.

These are the generic statements of
`TauCeti.RepresentationTheory.Continuous.Unitary.QuotientOrthogonality` for Bessel functions:
`U(κ)` acts on `G` by left multiplication through `ι`, and on `U` by conjugation through `ι`
(`Subgroup.semidirectGraphAction`), since `ι(U(κ))` normalises `U`
(`TauCeti.splitInclusion_mem_normalizer_besselU`).

The measure on `U` is a parameter here: no Haar measure on the full group `U` is constructed yet.

## Main definitions

* `ContRepresentation.ofLinearIsometryEquiv`: a homomorphism to the linear isometric equivalences
  of a seminormed module, as a continuous representation.
* `TauCeti.besselPhase`: the phase `ψ(σ(n))` of an element of `U`, as a point of the unit circle.

## References

* The statements and the Schur lemma argument follow the Lean project grh-lean, in the
  community repository https://github.com/leanprover-community/riemann-hypothesis (Apache 2.0,
  descended from https://github.com/lsernau/grh-lean) at revision `bc0e48a9c6`, file
  `src/New/Spanning/Bessel/Orthonormality.lean`, declarations
  `New.IsBesselFunction.integral_mul_conj_eq`, `New.IsCutPair.exists_integral_cut_mul_conj_eq`,
  `New.IsCutPair.lintegral_sq_inner_cut_le` and `New.BesselSystem.orthonormal`. There the
  statements are about the full function and the cut of a cut pair, with values in `ℂ^I`, and the
  measure on `U \ G₁` is a fixed one; here they are about any Bessel function with values in a
  finite-dimensional inner product space, for any measures with the invariance properties above.
-/

public section

open MeasureTheory InnerProductSpace
open scoped InnerProductSpace

namespace ContRepresentation

section

variable {R G V : Type*} [Ring R] [Monoid G] [SeminormedAddCommGroup V] [Module R V]

/-- A homomorphism `π` from `G` to the linear isometric equivalences of `V`, as a continuous
representation of `G` on `V`. -/
noncomputable def ofLinearIsometryEquiv (π : G →* (V ≃ₗᵢ[R] V)) : ContRepresentation R G V :=
  .ofMonoidHom
    { toFun g := ((π g).toContinuousLinearEquiv : V →L[R] V)
      map_one' := by ext; simp
      map_mul' g h := by ext; simp }

@[simp]
theorem ofLinearIsometryEquiv_apply (π : G →* (V ≃ₗᵢ[R] V)) (g : G) (v : V) :
    ofLinearIsometryEquiv π g v = π g v :=
  (rfl)

end

variable {𝕜 G V : Type*} [RCLike 𝕜] [Monoid G] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]

/-- A homomorphism to the linear isometric equivalences is a unitary representation. -/
theorem isUnitary_ofLinearIsometryEquiv (π : G →* (V ≃ₗᵢ[𝕜] V)) :
    (ofLinearIsometryEquiv π).IsUnitary :=
  (isUnitary_iff_norm_map _).2 fun g v ↦ by simp

end ContRepresentation

namespace TauCeti

variable {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] {N : ℂ}

/-- The embedding `ι` of `U(κ)` normalises the unipotent Bessel group `U`, since its image lies in
the Bessel subgroup `S`. -/
theorem splitInclusion_mem_normalizer_besselU (h : Matrix.unitaryGroup κ ℂ) :
    splitInclusion ϱ N h ∈
      Subgroup.normalizer (besselU ϱ (middleGram (κ := κ) N) :
        Set (Matrix.unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))) :=
  besselS_le_normalizer_besselU (besselH_le_besselS (splitInclusion_mem_floorFixingSubgroup N h))

/-- The phase `ψ(σ(n))` of an element `n` of the unipotent Bessel group, as a point of the unit
circle. A Bessel function transforms by it under `n`. -/
noncomputable def besselPhase (n : besselU ϱ (middleGram (κ := κ) N)) : Circle :=
  ⟨besselAddChar (besselSimpleRootSum n.val), mem_sphere_zero_iff_norm.2 (norm_besselAddChar _)⟩

@[simp]
theorem coe_besselPhase (n : besselU ϱ (middleGram (κ := κ) N)) :
    (besselPhase n : ℂ) = besselAddChar (besselSimpleRootSum n.val) :=
  (rfl)

/-- Left multiplication by `ι(h)` intertwines the action of `U` on `G` with its conjugate by
`ι(h)`: `ι(h) (n y) = (ι(h) n ι(h)⁻¹) (ι(h) y)`. -/
theorem splitInclusion_mul_smul (h : Matrix.unitaryGroup κ ℂ)
    (n : besselU ϱ (middleGram (κ := κ) N))
    (y : Matrix.unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))) :
    splitInclusion ϱ N h * (n • y) =
      (besselU ϱ (middleGram N)).semidirectGraphAction (splitInclusion ϱ N)
        splitInclusion_mem_normalizer_besselU h n • (splitInclusion ϱ N h * y) := by
  simp [Subgroup.smul_def, mul_assoc]

/-- A Bessel function transforms by the phase `TauCeti.besselPhase n` under left multiplication by
an element `n` of the unipotent Bessel group. -/
theorem IsBesselFunction.apply_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MeasurableSpace (Matrix.unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))]
    {π : Matrix.unitaryGroup κ ℂ →* (E ≃ₗᵢ[ℂ] E)}
    {W : Matrix.unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)) → E}
    (hW : IsBesselFunction ϱ N π W) (n : besselU ϱ (middleGram (κ := κ) N))
    (y : Matrix.unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))) :
    W (n • y) = (besselPhase n : ℂ) • W y :=
  hW.apply_mul_of_mem_besselU n n.property y

namespace IsBesselFunction

open ContRepresentation

variable [MeasurableSpace (Matrix.unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))]
  [MeasurableMul (Matrix.unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))]
  [MeasurableSpace (besselU ϱ (middleGram (κ := κ) N))]
  [MeasurableInv (besselU ϱ (middleGram (κ := κ) N))]
  [MeasurableSMul₂ (besselU ϱ (middleGram (κ := κ) N))
    (Matrix.unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))]
  {ν : Measure (besselU ϱ (middleGram (κ := κ) N))} [SFinite ν] [ν.IsInvInvariant]
  [HasOrbitCutoff ν (Matrix.unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))]
  {μ : Measure (Matrix.unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))} [SFinite μ]
  [μ.IsMulLeftInvariant]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {π : Matrix.unitaryGroup κ ℂ →* (E ≃ₗᵢ[ℂ] E)}
  {W : Matrix.unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)) → E}

/-- **The second moment of a Bessel function of irreducible type over `U \ G` is scalar.** Let
`W` be a Bessel function whose type `π` is irreducible, `ν` a measure on `U` invariant under
inversion and under conjugation by `ι(U(κ))` with an orbit cutoff, and `μ` a left invariant
measure on `G`. Then `∫ W ⊗ W^*` over `U \ G` is `‖W‖₂² / dim E` times the identity.

No integrability is assumed. If `‖W‖²` is not integrable, then neither is `W ⊗ W^*`, whose
operator norm is `‖W‖²`, and both Bochner integrals are `0`, so the identity holds trivially. -/
theorem integral_rankOne_eq_smul_id (hW : IsBesselFunction ϱ N π W)
    (hirr : (ofLinearIsometryEquiv π).toRepresentation.IsIrreducible)
    (hν : ∀ h, MeasurePreserving ((besselU ϱ (middleGram N)).semidirectGraphAction
      (splitInclusion ϱ N) splitInclusion_mem_normalizer_besselU h) ν ν) :
    (∫ y, rankOne ℂ (W y) (W y) ∂ν.cutoffMeasure μ) =
      ((↑(∫ y, ‖W y‖ ^ 2 ∂ν.cutoffMeasure μ) : ℂ) / Module.finrank ℂ E) •
        ContinuousLinearMap.id ℂ E :=
  IsUnitary.integral_rankOne_cutoffMeasure_eq_smul_id (isUnitary_ofLinearIsometryEquiv π)
    hirr hν (fun h ↦ measurePreserving_mul_left μ (splitInclusion ϱ N h))
    splitInclusion_mul_smul hW.apply_smul hW.apply_splitInclusion_mul hW.stronglyMeasurable

/-- **Normalised Bessel functions of irreducible type have orthonormal coordinates.** Let `W` be a
Bessel function whose type `π` is irreducible, with `‖W‖₂² = dim E` over `U \ G`, for a measure
`ν` on `U` invariant under inversion and under conjugation by `ι(U(κ))` with an orbit cutoff and a
left invariant measure `μ` on `G`. Then for every orthonormal basis `b` of `E`, the integral of
`⟪b i, W⟫ ⟪W, b j⟫` over `U \ G` is `1` if `i = j` and `0` otherwise. -/
theorem integral_inner_basis_mul_inner_eq_ite (hW : IsBesselFunction ϱ N π W)
    (hirr : (ofLinearIsometryEquiv π).toRepresentation.IsIrreducible)
    (hν : ∀ h, MeasurePreserving ((besselU ϱ (middleGram N)).semidirectGraphAction
      (splitInclusion ϱ N) splitInclusion_mem_normalizer_besselU h) ν ν)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℂ E) (i j : ι)
    (hnorm : (∫ y, ‖W y‖ ^ 2 ∂ν.cutoffMeasure μ) = Module.finrank ℂ E) :
    (∫ y, ⟪b i, W y⟫_ℂ * ⟪W y, b j⟫_ℂ ∂ν.cutoffMeasure μ) = if i = j then 1 else 0 :=
  IsUnitary.integral_inner_basis_mul_inner_eq_ite_cutoffMeasure (isUnitary_ofLinearIsometryEquiv π)
    hirr hν (fun h ↦ measurePreserving_mul_left μ (splitInclusion ϱ N h))
    splitInclusion_mul_smul hW.apply_smul hW.apply_splitInclusion_mul hW.stronglyMeasurable
    b i j hnorm

/-- **The second moment of a cut Bessel function is a contraction.** Let `W` be a Bessel function
whose type `π` is irreducible, with `‖W‖₂² ≤ dim E` over `U \ G`, for a measure `ν` on `U`
invariant under inversion and under conjugation by `ι(U(κ))` with an orbit cutoff and a left
invariant measure `μ` on `G`. Then `∫ W ⊗ W^*` over `U \ G` is `c` times the identity for some
`c ∈ [0, 1]`.

No integrability is assumed: if `‖W‖²` is not integrable, both Bochner integrals are `0`, the
bound `‖W‖₂² ≤ dim E` holds trivially and the conclusion holds with `c = 0`. -/
theorem exists_integral_rankOne_eq_smul_id (hW : IsBesselFunction ϱ N π W)
    (hirr : (ofLinearIsometryEquiv π).toRepresentation.IsIrreducible)
    (hν : ∀ h, MeasurePreserving ((besselU ϱ (middleGram N)).semidirectGraphAction
      (splitInclusion ϱ N) splitInclusion_mem_normalizer_besselU h) ν ν)
    (hle : (∫ y, ‖W y‖ ^ 2 ∂ν.cutoffMeasure μ) ≤ Module.finrank ℂ E) :
    ∃ c ∈ Set.Icc (0 : ℝ) 1,
      (∫ y, rankOne ℂ (W y) (W y) ∂ν.cutoffMeasure μ) = (c : ℂ) • ContinuousLinearMap.id ℂ E := by
  refine ⟨(∫ y, ‖W y‖ ^ 2 ∂ν.cutoffMeasure μ) / Module.finrank ℂ E,
    ⟨by positivity, div_le_one_of_le₀ hle (Nat.cast_nonneg _)⟩, ?_⟩
  rw [hW.integral_rankOne_eq_smul_id hirr hν, Complex.ofReal_div, Complex.ofReal_natCast]

/-- **Testing a cut Bessel function against a vector is an `L²` contraction.** Let `W` be a Bessel
function whose type `π` is irreducible, with `‖W‖²` integrable and `‖W‖₂² ≤ dim E` over `U \ G`,
for a measure `ν` on `U` invariant under inversion and under conjugation by `ι(U(κ))` with an orbit
cutoff and a left invariant measure `μ` on `G`. Then the integral of `|⟪v, W⟫|²` over `U \ G` is
at most `‖v‖²` for every `v ∈ E`. -/
theorem integral_norm_inner_sq_le (hW : IsBesselFunction ϱ N π W)
    (hirr : (ofLinearIsometryEquiv π).toRepresentation.IsIrreducible)
    (hν : ∀ h, MeasurePreserving ((besselU ϱ (middleGram N)).semidirectGraphAction
      (splitInclusion ϱ N) splitInclusion_mem_normalizer_besselU h) ν ν)
    (hL2 : Integrable (fun y ↦ ‖W y‖ ^ 2) (ν.cutoffMeasure μ)) (v : E)
    (hle : (∫ y, ‖W y‖ ^ 2 ∂ν.cutoffMeasure μ) ≤ Module.finrank ℂ E) :
    (∫ y, ‖⟪v, W y⟫_ℂ‖ ^ 2 ∂ν.cutoffMeasure μ) ≤ ‖v‖ ^ 2 :=
  IsUnitary.integral_norm_inner_sq_cutoffMeasure_le (isUnitary_ofLinearIsometryEquiv π)
    hirr hν (fun h ↦ measurePreserving_mul_left μ (splitInclusion ϱ N h))
    splitInclusion_mul_smul hW.apply_smul hW.apply_splitInclusion_mul hW.stronglyMeasurable
    hL2 v hle

end IsBesselFunction

end TauCeti
