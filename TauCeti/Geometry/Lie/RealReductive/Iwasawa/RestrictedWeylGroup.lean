/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.RealReductive.Iwasawa.Basic
public import TauCeti.Geometry.Lie.RealReductive.RestrictedWeylGroup
public import TauCeti.Topology.Algebra.Group.Connected
import TauCeti.Geometry.Lie.RealReductive.TraceForm
import TauCeti.RepresentationTheory.ReflectingHyperplane.FundamentalDomain

/-!
# The restricted Weyl group and the closed positive chamber

Let `D` be Iwasawa data of a real Lie group `G`, with maximal compact subgroup `K` and maximal
abelian subspace `𝔞` of `𝔭`, and let `W = N_K(𝔞) / Z_K(𝔞)` be the restricted Weyl group
(`TauCeti.Lie.CartanInvolution.restrictedWeylGroup`). It contains the reflection of every restricted
root, so every orbit of `W` in `𝔞` meets the closed positive chamber, and `W` is transitive on the
open chambers. The elements of `W` which come from the identity component `K⁰` of `K` suffice for
this, since they include the reflections.

The decomposition `G = K A K`, whose middle factor is unique modulo `W`, is in
`TauCeti.Geometry.Lie.RealReductive.Iwasawa.KAK`.

## Main results

* `TauCeti.Lie.IwasawaData.finite_restrictedWeylGroup`: `W` is finite.
* `TauCeti.Lie.IwasawaData.exists_restrictedWeylGroupAction_mem_chamber`: every orbit of `W` meets
  the closed positive chamber.
* `TauCeti.Lie.IwasawaData.exists_forall_pos_restrictedWeylGroupAction`: `W` is transitive on the
  open chambers.
* `TauCeti.Lie.ReductiveCartanDatum.exists_forall_restrictedRoots_pos`: `N_{K⁰}(𝔞)` moves every
  regular element of `𝔞` into the open chamber of any other.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Chapter VI, §5.
-/

public section

open Module
open scoped ContDiff Manifold

attribute [local instance] ContMDiffMul.boundarylessManifold

namespace TauCeti.Lie

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G]
  [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]

namespace IwasawaData

variable (D : IwasawaData I G)

/-- **The restricted Weyl group of Iwasawa data is finite.** -/
instance finite_restrictedWeylGroup : Finite (D.cartan.restrictedWeylGroup D.𝔞) :=
  D.cartan.finite_restrictedWeylGroup D.isMaximalAbelianInP.le_cartanP
    fun _ hX _ hY ↦ D.lie_eq_zero hX hY

/-- **Every orbit of the restricted Weyl group in `𝔞` meets the closed positive chamber.** -/
theorem exists_restrictedWeylGroupAction_mem_chamber (X : D.𝔞) :
    ∃ w, (D.cartan.restrictedWeylGroupAction D.𝔞 w X : LeftInvariantDerivation I G) ∈
      D.chamber := by
  obtain ⟨H₀, -, hpos⟩ := D.exists_regular
  have := finiteDimensional_leftInvariantDerivation (I := I) (G := G)
    BoundarylessManifold.isInteriorPoint
  let R := D.cartan.reductiveCartanDatum
  have hR : R.toCartanInvolution = D.cartan := D.cartan.toCartanInvolution_reductiveCartanDatum
  let ρ : Representation ℝ (D.cartan.restrictedWeylGroup D.𝔞) D.𝔞 :=
    LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp
      (D.cartan.restrictedWeylGroupAction D.𝔞)
  -- the closed chamber of `H₀` for the positive roots is the closed positive chamber
  obtain ⟨w, hw⟩ := ρ.exists_apply_mem_closedChamber (B := R.form.restrict D.𝔞)
    (α := fun μ : D.positiveRestrictedRoots ↦ (μ : Dual ℝ D.𝔞))
    (fun Y hY ↦ R.posDef_form_restrict (hR ▸ D.isMaximalAbelianInP.le_cartanP) Y hY)
    (fun μ ↦ by
      have hμ := D.positiveRestrictedRoots_subset μ.property
      obtain ⟨w, hw⟩ := CartanInvolution.exists_restrictedWeylGroupAction_eq_reflection hR
        D.isMaximalAbelianInP hμ
      exact ⟨_, _, fun Y hY ↦
        LinearMap.BilinForm.apply_coroot_eq_zero_of_apply_eq_zero R.isSymm_form hY,
        w, congrArg LinearEquiv.toLinearMap hw⟩) H₀ X
  refine ⟨w, D.coe_mem_chamber.2 fun μ hμ ↦ ?_⟩
  have hμ₀ : 0 < μ H₀ := by
    rw [hpos] at hμ
    exact hμ.2
  exact nonneg_of_mul_nonneg_left (TauCeti.mem_closedChamber.1 hw ⟨μ, hμ⟩) hμ₀

/-- **The restricted Weyl group is transitive on the open chambers**: every regular element of `𝔞`
is moved by some element of `W` to a point where all positive restricted roots are positive. -/
theorem exists_forall_pos_restrictedWeylGroupAction {X : D.𝔞}
    (hX : ∀ μ ∈ D.𝔞.restrictedRoots, μ X ≠ 0) :
    ∃ w, ∀ μ ∈ D.positiveRestrictedRoots, 0 < μ (D.cartan.restrictedWeylGroupAction D.𝔞 w X) := by
  obtain ⟨w, hw⟩ := D.exists_restrictedWeylGroupAction_mem_chamber X
  refine ⟨w, fun μ hμ ↦ (D.coe_mem_chamber.1 hw μ hμ).lt_of_ne' ?_⟩
  exact hX _ ((D.cartan.comp_restrictedWeylGroupAction_mem_restrictedRoots_iff D.𝔞 w).2
    (D.positiveRestrictedRoots_subset hμ))

end IwasawaData

/-! ### Moving a regular element into a chamber by the identity component of `K` -/

namespace ReductiveCartanDatum

variable (D : ReductiveCartanDatum I G) {𝔞 : Submodule ℝ (LeftInvariantDerivation I G)}

/-- **Regular elements can be moved into any chamber by `N_{K⁰}(𝔞)`.** Let `X` be a regular element
of a maximal abelian subspace `𝔞` of `𝔭`, and `H₀` an element of `𝔞`. Some `w` in the identity
component of the fixed subgroup of the Cartan involution normalizes `𝔞` and has `μ (Ad w X) > 0` for
every restricted root `μ` with `μ H₀ > 0`. -/
theorem exists_forall_restrictedRoots_pos [IsTopologicalGroup G]
    (h𝔞 : D.differential.IsMaximalAbelianInP 𝔞) {X : 𝔞} (hX : ∀ μ ∈ 𝔞.restrictedRoots, μ X ≠ 0)
    (H₀ : 𝔞) :
    ∃ w ∈ D.fixedSubgroup.ambientConnectedComponentOfOne ⊓ adjointNormalizer 𝔞,
      ∃ X' : 𝔞, Ad (I := I) w X = X' ∧ ∀ μ ∈ 𝔞.restrictedRoots, 0 < μ H₀ → 0 < μ X' := by
  have := finiteDimensional_leftInvariantDerivation (I := I) (G := G)
    BoundarylessManifold.isInteriorPoint
  let θ := D.toCartanInvolution
  let C := D.fixedSubgroup.ambientConnectedComponentOfOne ⊓ adjointNormalizer 𝔞
  have hC : C ≤ θ.normalizerK 𝔞 := fun _ hx ↦ CartanInvolution.mem_normalizerK.2
    ⟨Subgroup.ambientConnectedComponentOfOne_le _ hx.1,
      mem_adjointNormalizer_iff_forall_mem.1 hx.2⟩
  have : Finite (θ.restrictedWeylGroup 𝔞) :=
    θ.finite_restrictedWeylGroup h𝔞.le_cartanP fun _ hX _ hY ↦ h𝔞.lie_eq_zero hX hY
  -- The image of `N_{K⁰}(𝔞)` in the restricted Weyl group contains the reflections.
  let W : Subgroup (θ.restrictedWeylGroup 𝔞) :=
    (C.subgroupOf (θ.normalizerK 𝔞)).map (QuotientGroup.mk' _)
  let ρ : Representation ℝ W 𝔞 :=
    (LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp
      (θ.restrictedWeylGroupAction 𝔞)).comp W.subtype
  have hρ (n : θ.normalizerK 𝔞) (hn : QuotientGroup.mk' _ n ∈ W) :
      ρ ⟨QuotientGroup.mk' _ n, hn⟩ = (θ.normalizerKAction 𝔞 n).toLinearMap :=
    congrArg LinearEquiv.toLinearMap (θ.restrictedWeylGroupAction_mk 𝔞 n)
  obtain ⟨⟨_, n, hn, rfl⟩, hw⟩ := ρ.exists_apply_mem_closedChamber (B := D.form.restrict 𝔞)
    (α := fun μ : 𝔞.restrictedRoots ↦ (μ : Dual ℝ 𝔞))
    (fun Y hY ↦ D.posDef_form_restrict h𝔞.le_cartanP Y hY)
    (fun μ ↦ by
      obtain ⟨k, hk, hact⟩ := D.exists_Ad_eq_reflection h𝔞 μ.property
      exact ⟨_, _, fun Y hY ↦
        LinearMap.BilinForm.apply_coroot_eq_zero_of_apply_eq_zero D.isSymm_form hY,
        ⟨QuotientGroup.mk' _ ⟨k, hC hk⟩, ⟨k, hC hk⟩, hk, rfl⟩,
        (hρ _ _).trans <| LinearMap.ext fun Y ↦ Subtype.ext <|
          (θ.coe_normalizerKAction_apply 𝔞 _ Y).trans (hact Y)⟩) H₀ X
  refine ⟨n, hn, θ.normalizerKAction 𝔞 n X, (θ.coe_normalizerKAction_apply 𝔞 n X).symm,
    fun μ hμ hμH ↦ ?_⟩
  have h : 0 ≤ μ (θ.normalizerKAction 𝔞 n X) * μ H₀ :=
    (TauCeti.mem_closedChamber.1 hw ⟨μ, hμ⟩).trans_eq
      (congrArg (fun T : 𝔞 →ₗ[ℝ] 𝔞 ↦ μ (T X) * μ H₀) (hρ n ⟨n, hn, rfl⟩))
  have hne := hX _ ((θ.comp_restrictedWeylGroupAction_mem_restrictedRoots_iff 𝔞
    (QuotientGroup.mk n)).2 hμ)
  rw [θ.restrictedWeylGroupAction_mk] at hne
  exact (nonneg_of_mul_nonneg_left h hμH).lt_of_ne' hne

end ReductiveCartanDatum

end TauCeti.Lie
