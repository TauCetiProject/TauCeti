/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.LocalToGlobal
public import TauCeti.Geometry.Lie.Exponential.Basic
public import TauCeti.Geometry.Lie.FundamentalVectorField
public import TauCeti.Geometry.Manifold.Morse.CriticalPoints
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap
public import TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.Slice
import TauCeti.Analysis.Convex.LocalToGlobal.Operations
import TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.PresymplecticSlice
import TauCeti.Topology.Algebra.GroupAction.SliceChart

/-!
# Convexity charts on the orbit space of the null directions of a two-form

Let `σ` be a closed two-form on a manifold `P` whose null directions are the orbit directions of a
Lie group `K`, acting locally freely at a point `x`. Let `f : P → V*` be a smooth map to the dual of
a finite-dimensional space, invariant under `K`, so that it descends to a map `f'` on the orbit
space `P / K`. Let a compact commutative Lie group `A` with Lie algebra `𝔞` fix `x` and preserve
`σ` and `f`, and suppose that some components of `f` form a moment map of `A`: for an injective
linear map `i : 𝔞 → V`, the map `y ↦ f y ∘ i` is a moment map of `A` for `σ`. This file proves that
if the only components of `f` which are critical at `x` are those along the image of `i`, then

* the class of `x` lies in a convexity chart (`TauCeti.IsConvexChart`) of `f'` on `P / K`;
* `f` maps the neighbourhoods of `x` onto the neighbourhoods of `f x` in the cone
  `f x + {ν | ν ∘ i ∈ cone{-βₖ}}`, for the weights `βₖ` of `A` on a slice for `K` at `x`.

These are the two local statements from which the convexity theorem for a torus moment map and the
description of the vertices of its image are derived. Here `f` is the moment map of the
action of a torus with Lie algebra `V` on the orbifold `P / K`. That torus need not act on `P`: only
a compact subgroup `A` of an extension of it acting on `P` does, namely the identity component of
the stabilizer of `x` in the extension, which finitely covers the identity component of the
stabilizer in the torus. The orbit space of
an action with finite stabilizers is the example of interest, in
`TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.ToricOrbifold.Convexity`.

The proof reads `f` along the slice `s` of the weight normal form
(`TauCeti.SmoothTwoForm.IsMomentMap.exists_weightModelSlice`), where the components of
`f ∘ s - f x` along `i` are the weight model moment map, and applies the local models of
`TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.Slice`. The derivative of `f ∘ s` vanishes on
the coordinates of nonzero weight since `f ∘ s` is invariant under the rotations of `A`, and it is
onto the annihilator of the image of `i` by the assumption on the critical components. The map from
the slice to `P / K` is continuous and open, so it carries the chart to `P / K`.

## Main results

* `TauCeti.exists_isConvexChart_and_map_nhds_eq_of_slice`: the convexity chart on `P / K` and the
  local cone, from a given slice in weight coordinates.
* `TauCeti.SmoothTwoForm.IsMomentMap.exists_isConvexChart_orbitRelQuotient_and_map_nhds_eq`: the
  convexity chart on `P / K` and the local cone.

## References

* E. Lerman and S. Tolman, *Hamiltonian torus actions on symplectic orbifolds and toric
  varieties*, Trans. Amer. Math. Soc. 349 (1997), 4201–4230, arXiv:dg-ga/9511008, Sections 3
  and 5.
* J. Hilgert, K.-H. Neeb and W. Plank, *Symplectic convexity theorems and coadjoint orbits*,
  Compositio Math. 94 (1994), 129–180 (the local-to-global principle and the local cones).
-/

public section

noncomputable section

open Filter Function Module MulAction Set TopologicalSpace Topology
open scoped ContDiff Manifold Pointwise

namespace TauCeti

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-! ### The derivative along a slice -/

section Slice

variable {EK HK : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK]
  [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK}
  {K : Type*} [TopologicalSpace K] [ChartedSpace HK K] [Group K]
  {EP HP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] [MulAction K P]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {s : F → P} {z₀ : F}
  {V 𝔥 : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup 𝔥] [NormedSpace ℝ 𝔥]

/-- If the components of an invariant map `f : P → V*` critical at `s z₀` are along the image of
`i : 𝔥 → V`, then the derivative of `f` along a slice `s` is onto the annihilator of this image. -/
private theorem exists_fderiv_comp_slice_eq [FiniteDimensional ℝ V]
    (hloc : IsLocalDiffeomorphAt (IK.prod 𝓘(ℝ, F)) IP ∞ (fun p : K × F ↦ p.1 • s p.2) (1, z₀))
    {f : P → StrongDual ℝ V} (hfK : ∀ (k : K) y, f (k • y) = f y)
    (hs : DifferentiableAt ℝ (f ∘ s) z₀) {i : 𝔥 →L[ℝ] V}
    (hi : ∀ τ, s z₀ ∈ criticalPoints IP (fun y ↦ f y τ) → τ ∈ range i)
    {ν : StrongDual ℝ V} (hν : ν.comp i = 0) : ∃ v, fderiv ℝ (f ∘ s) z₀ v = ν := by
  let D : F →ₗ[ℝ] Dual ℝ V :=
    (ContinuousLinearMap.coeLM ℝ).comp (fderiv ℝ (f ∘ s) z₀).toLinearMap
  -- The range of the derivative is the annihilator of the `τ` which it does not see.
  have h : (ν : V →ₗ[ℝ] ℝ) ∈ LinearMap.range D := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := LinearMap.range D),
      Submodule.mem_dualAnnihilator]
    intro τ hτ
    have hd : HasFDerivAt ((fun y ↦ f y τ) ∘ s)
        ((ContinuousLinearMap.apply ℝ ℝ τ).comp (fderiv ℝ (f ∘ s) z₀)) z₀ :=
      (ContinuousLinearMap.apply ℝ ℝ τ).hasFDerivAt.comp z₀ hs.hasFDerivAt
    obtain ⟨η, rfl⟩ := hi τ <| mem_criticalPoints.2 <|
      mvfderiv_eq_zero_of_mvfderiv_comp_slice_eq_zero hloc (by simp) (fun k y ↦ by rw [hfK]) <| by
          rw [mvfderiv_eq_fderiv, hd.fderiv]
          ext v
          exact (Submodule.mem_dualCoannihilator _).1 hτ _ ⟨v, rfl⟩
    exact congr($hν η)
  obtain ⟨v, hv⟩ := h
  exact ⟨v, ContinuousLinearMap.coe_injective hv⟩

/-- **Convexity charts from a slice.** Let the slice map of `s : ℂⁿ → P` be a local diffeomorphism
over a ball `B`, and let `f : P → V*` be a map induced by `f'` on `P / K`, such that `f ∘ s` is
strictly differentiable at `0`. If `f ∘ s` is invariant on `B` under the rotations by the angles
`βₖ(ξ)`, the components of `f ∘ s - f (s 0)` along `i : 𝔥 → V` are the weight model moment map
there, and the components of `f` critical at `s 0` are along `i`, then the class of `s 0` lies in a
convexity chart of `f'`, and `f` maps the neighbourhoods of `s 0` onto the neighbourhoods of
`f (s 0)` in the translate by `f (s 0)` of the cone of the covectors `ν` with
`ν ∘ i ∈ cone{-βₖ}`. -/
theorem exists_isConvexChart_and_map_nhds_eq_of_slice [ContinuousConstSMul K P]
    [FiniteDimensional ℝ V] {n : ℕ} {r : ℝ} (hr : 0 < r)
    {s : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → P}
    (hloc : IsLocalDiffeomorphOn
      (IK.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) IP ∞
      (fun p : K × (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦ p.1 • s p.2)
      (univ ×ˢ {z | ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 < r ^ 2}))
    {f : P → StrongDual ℝ V}
    {D : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →L[ℝ] StrongDual ℝ V}
    (hD : HasStrictFDerivAt (f ∘ s) D 0)
    {f' : Quotient (orbitRel K P) → StrongDual ℝ V} (hf' : ∀ y, f' (Quotient.mk _ y) = f y)
    {i : 𝔥 →L[ℝ] V} (hi : Injective i) {β : Fin n → StrongDual ℝ 𝔥}
    (hinv : ∀ z, ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 < r ^ 2 →
      ∀ ξ, f (s (weightRotation (fun k ↦ β k ξ) z)) = f (s z))
    (hmodel : ∀ z, ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 < r ^ 2 →
      (f (s z) - f (s 0)).comp i = weightMomentMap β z)
    (hcrit : ∀ τ, s 0 ∈ criticalPoints IP (fun y ↦ f y τ) → τ ∈ range i) :
    (∃ U, Quotient.mk (orbitRel K P) (s 0) ∈ U ∧ IsConvexChart f' U) ∧
      map f (𝓝 (s 0)) = 𝓝[f (s 0) +ᵥ {ν | ν.comp i ∈ range (weightMomentMap β)}] (f (s 0)) := by
  have hfK (k : K) (y : P) : f (k • y) = f y := by
    rw [← hf', ← hf']
    exact congrArg f' orbitRel.Quotient.quotient_smul_eq
  let B : Opens (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
    ⟨{z | ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 < r ^ 2}, isOpen_lt (by fun_prop) continuous_const⟩
  have h0 : (0 : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ∈ B := by
    have : (0 : ℝ) < r ^ 2 := pow_pos hr 2
    simpa [B, ← SetLike.mem_coe] using this
  have hs : ContMDiffOn 𝓘(ℝ, _) IP ∞ s B := contMDiffOn_of_contMDiffOn_smul_slice hloc.contMDiffOn
  obtain rfl : fderiv ℝ (f ∘ s) 0 = D := hD.hasFDerivAt.fderiv
  -- The map `q` from the ball to `P / K` is continuous and open.
  let q : B → Quotient (orbitRel K P) := fun z ↦ Quotient.mk _ (s z)
  have hq : Continuous q := continuous_quotient_mk'.comp hs.continuousOn.domRestrict
  have hqo : IsOpenMap q :=
    TauCeti.MulAction.isOpenMap_quotientMk_slice B.isOpen hloc.isLocalHomeomorphOn
  -- In the chart `ψ`, the inclusion of the ball, `f' ∘ q` reads `f ∘ s`.
  have hfq : f' ∘ q = (f ∘ s) ∘ ((↑) : B → _) := funext fun z ↦ hf' _
  let ψ := B.openPartialHomeomorphSubtypeCoe ⟨⟨0, h0⟩⟩
  have hD' : HasStrictFDerivAt ((f' ∘ q) ∘ ψ.symm) (fderiv ℝ (f ∘ s) 0) 0 := by
    refine hD.congr_of_eventuallyEq ?_
    filter_upwards [B.isOpen.mem_nhds h0] with z hz
    have hz' : ((ψ.symm z : B) : _) = z :=
      ψ.right_inv (by rw [B.openPartialHomeomorphSubtypeCoe_target]; exact hz)
    exact ((congrFun hfq (ψ.symm z)).trans (congrArg (f ∘ s) hz')).symm
  have hfψ (y : B) (_ : y ∈ ψ.source) :
      ((f' ∘ q) y - (f' ∘ q) ⟨0, h0⟩).comp i = weightMomentMap β (ψ y) := by
    rw [hfq]
    exact hmodel y y.property
  have hrange (ν : StrongDual ℝ V) (hν : ν.comp i = 0) :=
    exists_fderiv_comp_slice_eq (hloc ⟨(1, 0), mem_univ _, h0⟩) hfK hD.differentiableAt hcrit hν
  have hvan (w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
      (hw : ∀ k, β k = 0 → w.1 k = 0 ∧ w.2 k = 0) :=
    fderiv_apply_eq_zero_of_comp_weightRotation_eventuallyEq (g := f ∘ s)
      (fun ξ ↦ by filter_upwards [B.isOpen.mem_nhds h0] with z hz using hinv z hz ξ) hw
  obtain ⟨U, hU, hUf⟩ := exists_isConvexChart_of_comp_eq_weightMomentMap (ψ := ψ) (x := ⟨0, h0⟩)
    (mem_univ _) rfl hi hfψ hD' hrange hvan
  refine ⟨⟨q '' U, ⟨_, hU, rfl⟩, IsConvexChart.image_of_isOpenMap hq hqo hUf⟩, ?_⟩
  have hnhds := map_nhds_eq_nhdsWithin_of_comp_eq_weightMomentMap (ψ := ψ) (x := ⟨0, h0⟩)
    (mem_univ _) rfl hi hfψ hD' hrange hvan
  rw [← Filter.map_map, hqo.map_nhds_eq hq.continuousAt] at hnhds
  rw [show f = f' ∘ Quotient.mk _ from funext fun y ↦ (hf' y).symm, ← Filter.map_map,
    MulAction.isOpenQuotientMap_quotientMk.isOpenMap.map_nhds_eq
      continuous_quotient_mk'.continuousAt]
  simpa only [comp_apply, hf', q] using hnhds

end Slice

/-! ### Convexity charts and local cones -/

variable {EA HA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
  [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA} [IA.Boundaryless]
  {A : Type*} [TopologicalSpace A] [T2Space A] [ChartedSpace HA A] [CommGroup A] [LieGroup IA ∞ A]
  [CompactSpace A]
  {EK HK : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
  [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK}
  {K : Type*} [TopologicalSpace K] [ChartedSpace HK K] [Group K] [LieGroup IK ∞ K]
  {EP HP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [FiniteDimensional ℝ EP]
  [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} [IP.Boundaryless]
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP ∞ P]
  [MulAction A P] [ContMDiffSMul IA IP ∞ A P] [MulAction K P] [ContMDiffSMul IK IP ∞ K P]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {σ : SmoothTwoForm IP P} {x : P}

variable (IK) in
/-- **Convexity charts and local cones on the orbit space of the null directions.** Let `σ` be a
closed two-form on `P` whose null directions are the orbit directions of a Lie group `K`, acting
locally freely at `x`. Let a compact commutative Lie group `A`, with Lie algebra `𝔞 = EA`, act on
`P`, fixing `x` and preserving `σ`, with moment map `μ`. Let `f : P → V*` be a smooth map invariant
under `A` and induced by a map `f'` on `P / K`, and let `i : 𝔞 → V` be an injective linear map with
`f y ∘ i = μ y`, whose image contains every `τ ∈ V` such that the component `y ↦ f y τ` is critical
at `x`. Then there are `n` continuous characters `χₖ` of `A`, where `2n = dim P - dim K`, with real
weights `βₖ ∈ 𝔞*` determined by `χₖ (exp ξ) = e^{i βₖ(ξ)}`, such that

* the class of `x` in `P / K` lies in a convexity chart of `f'`;
* `f` maps the neighbourhood filter of `x` onto the neighbourhood filter of `f x` within
  `f x + {ν | ν ∘ i ∈ cone{-βₖ}}`.

The proof takes for `χₖ` the characters by which `A` acts on a slice for `K` at `x`; that action is
part of the statement of `TauCeti.SmoothTwoForm.IsMomentMap.exists_weightModelSlice`. -/
theorem SmoothTwoForm.IsMomentMap.exists_isConvexChart_orbitRelQuotient_and_map_nhds_eq
    {μ : P → Dual ℝ (GroupLieAlgebra IA A)}
    (hμ : σ.IsMomentMap (InfinitesimalAction.fundamental IA A IP P) μ) (hσ : σ.IsClosed)
    (hker : ∀ y, LinearMap.ker (σ.bilinFormAt y) =
      (InfinitesimalAction.fundamental IK K IP P).orbitTangent y)
    (hK : (InfinitesimalAction.fundamental IK K IP P).isotropy x = ⊥)
    (hA : ∀ a : A, SmoothForm.mpullback (fun y : P ↦ a • y)
      (ContMDiffSMul.contMDiff_const_smul (I := IA) a) σ = σ)
    (hx : ∀ a : A, a • x = x)
    {f : P → StrongDual ℝ V} (hf : ContMDiff IP 𝓘(ℝ, StrongDual ℝ V) ∞ f)
    (hfA : ∀ (a : A) y, f (a • y) = f y)
    {f' : Quotient (orbitRel K P) → StrongDual ℝ V} (hf' : ∀ y, f' (Quotient.mk _ y) = f y)
    {i : EA →L[ℝ] V} (hi : Injective i) (hfμ : ∀ y (ξ : GroupLieAlgebra IA A), f y (i ξ) = μ y ξ)
    (hcrit : ∀ τ, x ∈ criticalPoints IP (fun y ↦ f y τ) → τ ∈ range i) :
    ∃ (n : ℕ) (χ : Fin n → A →ₜ* Circle) (β : Fin n → StrongDual ℝ EA),
      2 * n + finrank ℝ EK = finrank ℝ EP ∧
      (∀ k (ξ : GroupLieAlgebra IA A), χ k (mulInvariantExp (I := IA) ξ) = Circle.exp (β k ξ)) ∧
      (∃ U, Quotient.mk (orbitRel K P) x ∈ U ∧ IsConvexChart f' U) ∧
      map f (𝓝 x) = 𝓝[f x +ᵥ {ν | ν.comp i ∈ range (weightMomentMap β)}] (f x) := by
  obtain ⟨n, χ, β, r, s, hχ, hr, rfl, hloc, hs⟩ := hμ.exists_weightModelSlice IK hσ hker hK hA hx
  have := ContMDiffSMul.continuousSMul (I := IK) (I' := IP) (G := K) (M := P) ∞
  have hs0 := (contMDiffOn_of_contMDiffOn_smul_slice hloc.contMDiffOn).contMDiffAt
    ((isOpen_lt (by fun_prop) continuous_const).mem_nhds
      (show (0 : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ∈
        {z | ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 < r ^ 2} by simpa using pow_pos hr 2))
  have hD := (contMDiffAt_iff_contDiffAt.1
    (hf.contMDiffAt.comp 0 hs0)).hasStrictFDerivAt_fderiv (by simp)
  refine ⟨n, χ, β, ?_, hχ, exists_isConvexChart_and_map_nhds_eq_of_slice hr hloc hD hf' hi
    (fun z hz ξ ↦ ?_) (fun z hz ↦ ?_) hcrit⟩
  · -- The slice map is a local diffeomorphism from `K × ℂⁿ` to `P`.
    obtain ⟨e, -⟩ := (hloc ⟨(1, 0), mem_univ _, by simpa using pow_pos hr 2⟩).isInvertible_mfderiv
      (by simp)
    have h : finrank ℝ (EK × (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) =
      finrank ℝ EP := LinearEquiv.finrank_eq e.toLinearEquiv
    simp only [finrank_prod, finrank_euclideanSpace_fin] at h
    omega
  · -- The rotation by the angles `βₖ(ξ)` is the action of `exp ξ`, for `ξ` in the model space
    -- `EA` of the Lie algebra of `A`.
    have h := (hs z hz).1 (mulInvariantExp (I := IA) (show GroupLieAlgebra IA A from ξ))
    have harg := (congrArg weightRotation (funext fun k ↦ congrArg (fun u : Circle ↦ Complex.arg u)
      (hχ k ξ))).trans (weightRotation_arg_circleExp fun k ↦ β k ξ)
    rw [harg] at h
    exact (congrArg f h).trans (hfA _ _)
  · ext ξ
    have h := (hs z hz).2.2 (show GroupLieAlgebra IA A from ξ)
    rw [← hfμ, ← hfμ] at h
    exact sub_eq_iff_eq_add'.2 h

end TauCeti
