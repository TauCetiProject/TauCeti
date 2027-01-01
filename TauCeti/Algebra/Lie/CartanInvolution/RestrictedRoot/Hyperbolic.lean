/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.CartanInvolution.RealRank
public import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.WeylGroup
import TauCeti.Algebra.Lie.CartanInvolution.Hyperbolic
import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.Conjugacy
import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.Normalizer
import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.RealRank
import TauCeti.Algebra.Lie.CartanInvolution.Spectral
import TauCeti.Algebra.Lie.CompactRealForm.Commute
import TauCeti.Algebra.Lie.Killing.Basic
import TauCeti.LinearAlgebra.RootSystem.Weyl.Group
import TauCeti.RepresentationTheory.ReflectingHyperplane.FundamentalDomain

/-!
# Hyperbolic elements and the closed chamber

Let `θ` be a Cartan involution of a real Lie algebra `𝔤₀`, let `𝔞` be a maximal abelian subspace of
its `-1`-eigenspace `𝔭`, let `Σ` be the set of the restricted roots of `𝔞`, and let `Int(𝔤₀)` be the
adjoint group. An element `X` of `𝔤₀` is *hyperbolic* if `ad X` is diagonalizable over `ℝ`, written
`⨆ c : ℝ, (ad ℝ L X).eigenspace c = ⊤`, and an abelian subspace is `ℝ`-*split* if all its elements
are hyperbolic. A point `H₀ ∈ 𝔞` on which no restricted root vanishes determines a closed chamber of
`𝔞`: the points on which every restricted root positive at `H₀` is nonnegative.

This file proves that every hyperbolic element is conjugate under `Int(𝔤₀)` to exactly one element
of the closed chamber, so the closed chamber parametrizes the conjugacy classes of hyperbolic
elements. It also shows that `𝔞` is, up to conjugacy, the only maximal `ℝ`-split abelian subspace of
`𝔤₀`: every `ℝ`-split abelian subspace is conjugate into `𝔞`, and the real rank is the largest
dimension of such a subspace. This describes the real rank without mentioning Cartan involutions.

## Main results

* `LieEquiv.IsCartanInvolution.existsUnique_nonneg_exists_mem_adjointGroup_apply_eq`: a hyperbolic
  element is conjugate to exactly one element of the closed chamber of `H₀`.
* `LieEquiv.IsCartanInvolution.existsUnique_nonneg_exists_mem_closure_apply_eq`: an element of `𝔞`
  is conjugate under the Weyl group `W(Σ)` to exactly one element of the closed chamber of `H₀`.
* `LieEquiv.IsCartanInvolution.exists_mem_adjointGroup_apply_eq_iff_exists_mem_closure`: two
  elements of `𝔞` are conjugate under `Int(𝔤₀)` exactly when they are conjugate under `W(Σ)`.
* `LieEquiv.IsMaximalAbelianInP.exists_mem_adjointGroup_map_le`: every `ℝ`-split abelian subspace is
  conjugate into `𝔞`.
* `LieEquiv.IsMaximalAbelianInP.maximal_iff_exists_mem_adjointGroup_map_eq`: the maximal `ℝ`-split
  abelian subspaces are exactly the conjugates of `𝔞`.
* `LieAlgebra.finrank_le_realRank_of_iSup_eigenspace_ad_eq_top`,
  `LieAlgebra.isGreatest_realRank`: the real rank is the largest dimension of an `ℝ`-split abelian
  subspace.

## Proof outline

Conjugacy into `𝔭` (`LieEquiv.IsCartanInvolution.exists_mem_adjointGroup_apply_mem_cartanP`)
followed by conjugacy into `𝔞` gives a conjugate of a hyperbolic element in `𝔞`. If `H, H' ∈ 𝔞` are
conjugate under `Int(𝔤₀)`, they are conjugate by some `k ∈ K_θ`, the group of the elements of
`Int(𝔤₀)` commuting with `θ`. Then `𝔞` and `k 𝔞` both commute with `H'`, and some `c ∈ K_θ` fixing
`H'` carries `k 𝔞` onto `𝔞`. So `c k` preserves `𝔞` and carries `H` to `H'`, and it acts on `𝔞` by
an element of `W(Σ)`. The version of this step for a reductive Lie group is
`TauCeti.Lie.CartanInvolution.exists_mem_normalizerK_Ad_eq`. Every `W(Σ)`-orbit meets the closed
chamber exactly once.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Chapter VI, §5, and Chapter VII, §2.
* B. Kostant, *On convexity, the Weyl group and the Iwasawa decomposition*, Ann. Sci. École Norm.
  Sup. 6 (1973), §2, for hyperbolic elements.
-/

public section

open LieAlgebra Module

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] {θ : L ≃ₗ⁅ℝ⁆ L} {𝔞 𝔟 : Submodule ℝ L}

/-- **Every `ℝ`-split abelian subspace is conjugate into `𝔞`.** Let `𝔞` be a maximal abelian
subspace of the `-1`-eigenspace of a Cartan involution, and `𝔟` an abelian subspace all of whose
elements `H` have `ad H` diagonalizable over `ℝ`. Some element of the adjoint group carries `𝔟` into
`𝔞`. -/
theorem LieEquiv.IsMaximalAbelianInP.exists_mem_adjointGroup_map_le [FiniteDimensional ℝ L]
    (h𝔞 : θ.IsMaximalAbelianInP 𝔞) (hθ : θ.IsCartanInvolution) (hab : ∀ x ∈ 𝔟, ∀ y ∈ 𝔟, ⁅x, y⁆ = 0)
    (hdiag : ∀ H ∈ 𝔟, ⨆ c : ℝ, (ad ℝ L H).eigenspace c = ⊤) :
    ∃ φ ∈ adjointGroup ℝ L, 𝔟.map (φ.toLinearEquiv : L →ₗ[ℝ] L) ≤ 𝔞 := by
  obtain ⟨φ, hφ, hφ𝔟⟩ := hθ.exists_mem_adjointGroup_map_le_cartanP hab hdiag
  obtain ⟨𝔞', hle, h𝔞'⟩ := θ.exists_isMaximalAbelianInP_ge hφ𝔟 (by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have h := congrArg φ (hab x hx y hy)
    rwa [map_lie, map_zero] at h)
  obtain ⟨k, hk, hk𝔞⟩ := h𝔞'.exists_mem_adjointFixedSubgroup_map_eq hθ h𝔞
  refine ⟨k * φ, mul_mem (adjointFixedSubgroup_le hk) hφ, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact hk𝔞.le ⟨φ x, hle ⟨x, hx, rfl⟩, by simp⟩

/-- An `ℝ`-split abelian subspace, one all of whose elements `H` have `ad H` diagonalizable over
`ℝ`, has dimension at most the real rank. -/
theorem LieAlgebra.finrank_le_realRank_of_iSup_eigenspace_ad_eq_top [IsKilling ℝ L]
    (hab : ∀ x ∈ 𝔟, ∀ y ∈ 𝔟, ⁅x, y⁆ = 0)
    (hdiag : ∀ H ∈ 𝔟, ⨆ c : ℝ, (ad ℝ L H).eigenspace c = ⊤) : finrank ℝ 𝔟 ≤ realRank L := by
  have : FiniteDimensional ℝ L := TauCeti.finite_of_isKilling
  obtain ⟨θ, hθ⟩ := TauCeti.exists_isCartanInvolution L
  obtain ⟨𝔞, h𝔞⟩ := θ.exists_isMaximalAbelianInP
  obtain ⟨φ, -, hφ⟩ := h𝔞.exists_mem_adjointGroup_map_le hθ hab hdiag
  rw [← h𝔞.finrank_eq_realRank hθ, ← φ.toLinearEquiv.finrank_map_eq 𝔟]
  exact Submodule.finrank_mono hφ

/-- **The real rank is the largest dimension of an `ℝ`-split abelian subspace**: an abelian subspace
all of whose elements `H` have `ad H` diagonalizable over `ℝ`. -/
theorem LieAlgebra.isGreatest_realRank [IsKilling ℝ L] :
    IsGreatest {n | ∃ 𝔟 : Submodule ℝ L, (∀ x ∈ 𝔟, ∀ y ∈ 𝔟, ⁅x, y⁆ = 0) ∧
      (∀ H ∈ 𝔟, ⨆ c : ℝ, (ad ℝ L H).eigenspace c = ⊤) ∧ finrank ℝ 𝔟 = n} (realRank L) := by
  have : FiniteDimensional ℝ L := TauCeti.finite_of_isKilling
  obtain ⟨θ, hθ⟩ := TauCeti.exists_isCartanInvolution L
  obtain ⟨𝔞, h𝔞⟩ := θ.exists_isMaximalAbelianInP
  refine ⟨⟨𝔞, fun _ hx _ hy ↦ h𝔞.lie_eq_zero hx hy,
    fun _ hH ↦ hθ.iSup_eigenspace_ad_eq_top (h𝔞.le_cartanP hH), h𝔞.finrank_eq_realRank hθ⟩, ?_⟩
  rintro _ ⟨𝔟, hab, hdiag, rfl⟩
  exact finrank_le_realRank_of_iSup_eigenspace_ad_eq_top hab hdiag

/-- **The maximal `ℝ`-split abelian subspaces are the conjugates of `𝔞`.** Let `𝔞` be a maximal
abelian subspace of the `-1`-eigenspace of a Cartan involution. A subspace is maximal among the
abelian subspaces all of whose elements `H` have `ad H` diagonalizable over `ℝ` exactly when it is
the image of `𝔞` under an element of the adjoint group. -/
theorem LieEquiv.IsMaximalAbelianInP.maximal_iff_exists_mem_adjointGroup_map_eq
    [FiniteDimensional ℝ L] (h𝔞 : θ.IsMaximalAbelianInP 𝔞) (hθ : θ.IsCartanInvolution) :
    Maximal (fun 𝔟 : Submodule ℝ L ↦ (∀ x ∈ 𝔟, ∀ y ∈ 𝔟, ⁅x, y⁆ = 0) ∧
      ∀ H ∈ 𝔟, ⨆ c : ℝ, (ad ℝ L H).eigenspace c = ⊤) 𝔟 ↔
      ∃ φ ∈ adjointGroup ℝ L, 𝔞.map (φ.toLinearEquiv : L →ₗ[ℝ] L) = 𝔟 := by
  have := hθ.isKilling
  have hsplit (φ : L ≃ₗ⁅ℝ⁆ L) :
      (∀ x ∈ 𝔞.map (φ.toLinearEquiv : L →ₗ[ℝ] L), ∀ y ∈ 𝔞.map (φ.toLinearEquiv : L →ₗ[ℝ] L),
        ⁅x, y⁆ = 0) ∧ ∀ H ∈ 𝔞.map (φ.toLinearEquiv : L →ₗ[ℝ] L),
        ⨆ c : ℝ, (ad ℝ L H).eigenspace c = ⊤ := by
    have h := h𝔞.map φ
    exact ⟨fun _ hx _ hy ↦ h.lie_eq_zero hx hy,
      fun _ hH ↦ (hθ.conj φ).iSup_eigenspace_ad_eq_top (h.le_cartanP hH)⟩
  constructor
  · intro h𝔟
    obtain ⟨φ, hφ, hle⟩ := h𝔞.exists_mem_adjointGroup_map_le hθ h𝔟.prop.1 h𝔟.prop.2
    refine ⟨φ⁻¹, inv_mem hφ, (h𝔟.eq_of_le (hsplit φ⁻¹) fun x hx ↦ ?_).symm⟩
    exact ⟨φ x, hle ⟨x, hx, rfl⟩, φ.symm_apply_apply x⟩
  · rintro ⟨φ, -, rfl⟩
    refine ⟨hsplit φ, fun 𝔠 h𝔠 hle ↦ (Submodule.eq_of_le_of_finrank_le hle ?_).ge⟩
    rw [φ.toLinearEquiv.finrank_map_eq, h𝔞.finrank_eq_realRank hθ]
    exact finrank_le_realRank_of_iSup_eigenspace_ad_eq_top h𝔠.1 h𝔠.2

namespace LieEquiv.IsCartanInvolution

variable [FiniteDimensional ℝ L] (hθ : θ.IsCartanInvolution) (h𝔞 : θ.IsMaximalAbelianInP 𝔞)

/-- **Conjugate elements of `𝔞` are conjugate under the Weyl group.** Two elements of `𝔞` are
conjugate under the adjoint group exactly when they are conjugate under the group `W(Σ)` generated
by the coreflections of the restricted roots. -/
theorem exists_mem_adjointGroup_apply_eq_iff_exists_mem_closure {H H' : 𝔞} :
    (∃ φ ∈ adjointGroup ℝ L, φ H = H') ↔
      ∃ w ∈ Subgroup.closure (Set.range (hθ.restrictedRootPairing h𝔞).coreflection), w H = H' := by
  refine ⟨fun ⟨φ, hφ, h⟩ ↦ ?_, fun ⟨w, hw, h⟩ ↦ ?_⟩
  · obtain ⟨k, hk, hkH⟩ := hθ.exists_mem_adjointFixedSubgroup_apply_eq
      (h𝔞.le_cartanP H.property) hφ (h ▸ h𝔞.le_cartanP H'.property)
    rw [h] at hkH
    -- Correct `k` by some `c ∈ K_θ` fixing `H'` so that it preserves `𝔞`.
    obtain ⟨H₀, hH₀, hreg⟩ := hθ.isReductiveCartanInvolution.exists_ker_ad_inf_cartanP_eq h𝔞
    have hkH₀ := apply_mem_cartanP_of_mem_centralizer (adjointFixedSubgroup_le_centralizer hk)
      (h𝔞.le_cartanP hH₀)
    obtain ⟨c, hc, hcH', hcomm⟩ :=
      hθ.exists_mem_adjointFixedSubgroup_apply_eq_self_and_lie_eq_zero hkH₀
        (h𝔞.le_cartanP hH₀) (Z := H')
        (by rw [← hkH, ← map_lie, h𝔞.lie_eq_zero hH₀ H.property, map_zero])
        (h𝔞.lie_eq_zero hH₀ H'.property)
    have hck := mul_mem hc hk
    have hmem : (c * k) H₀ ∈ 𝔞 := by
      refine hreg.le ⟨?_, apply_mem_cartanP_of_mem_centralizer
        (adjointFixedSubgroup_le_centralizer hck) (h𝔞.le_cartanP hH₀)⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, ad_apply, ← lie_skew, neg_eq_zero]
      exact hcomm
    have hmap := h𝔞.map_eq_of_apply_mem hreg.le (c * k)
      (by rwa [conj_eq_of_mem_centralizer (adjointFixedSubgroup_le_centralizer hck)]) hmem
    refine ⟨(c * k).toLinearEquiv.ofSubmodules 𝔞 𝔞 hmap,
      hθ.mem_closure_of_mem_adjointFixedSubgroup h𝔞 hck fun _ ↦ by simp, Subtype.ext ?_⟩
    simp [hkH, hcH']
  · obtain ⟨k, hk, hkw⟩ := hθ.exists_mem_adjointFixedSubgroup_apply_eq_of_mem_closure h𝔞 hw
    exact ⟨k, adjointFixedSubgroup_le hk, by rw [hkw, h]⟩

/-- **The closed chamber is a strict fundamental domain for the Weyl group.** Let `H₀ ∈ 𝔞` be a
point on which no restricted root vanishes. Every `H ∈ 𝔞` is conjugate under the group `W(Σ)`
generated by the coreflections of the restricted roots to exactly one `Y ∈ 𝔞` on which every
restricted root positive at `H₀` is nonnegative. -/
theorem existsUnique_nonneg_exists_mem_closure_apply_eq {H₀ : 𝔞}
    (hH₀ : ∀ μ ∈ 𝔞.restrictedRoots, μ H₀ ≠ 0) (H : 𝔞) :
    ∃! Y : 𝔞, (∀ μ ∈ 𝔞.restrictedRoots, 0 < μ H₀ → 0 ≤ μ Y) ∧
      ∃ w ∈ Subgroup.closure (Set.range (hθ.restrictedRootPairing h𝔞).coreflection), w H = Y := by
  let P := hθ.restrictedRootPairing h𝔞
  let W := Subgroup.closure (Set.range P.coreflection)
  have : Finite 𝔞.restrictedRoots := (hθ.finite_restrictedRoots 𝔞).to_subtype
  let ρ : Representation ℝ W 𝔞 :=
    LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp W.subtype
  have : P.IsRootSystem := hθ.isRootSystem_restrictedRootPairing h𝔞
  have := P.finite_weylGroup
  have : Finite W := P.finite_closure_range_coreflection
  have hρ (w : W) (Y : 𝔞) : ρ w Y = (w : 𝔞 ≃ₗ[ℝ] 𝔞) Y := by simp [ρ]
  have h := ρ.existsUnique_mem_closedChamber_orbitRel (B := (killingForm ℝ L).restrict 𝔞)
    (α := fun μ : 𝔞.restrictedRoots ↦ (μ : Dual ℝ 𝔞)) (x₀ := H₀)
    (hθ.killingForm_restrict_pos h𝔞.le_cartanP)
    (fun μ ↦ by
      have hμ := (Submodule.mem_restrictedRoots.mp μ.property).1
      refine ⟨hθ.restrictedCoroot h𝔞.le_cartanP μ, hθ.apply_restrictedCoroot h𝔞.le_cartanP hμ,
        fun Y hY ↦ ?_, ⟨P.coreflection μ, Subgroup.subset_closure ⟨μ, rfl⟩⟩, ?_⟩
      · rw [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply,
          LieModule.traceForm_comm]
        exact (hθ.killingForm_restrictedCoroot_eq_zero_iff h𝔞.le_cartanP hμ).mpr hY
      · refine LinearMap.ext fun Y ↦ (hρ _ Y).trans ?_
        simp [P, RootPairing.coreflection_apply, reflection_apply])
    (fun w Y hY hwY ↦ by
      obtain ⟨k, hk, hkw⟩ :=
        hθ.exists_mem_adjointFixedSubgroup_apply_eq_of_mem_closure h𝔞 w.property
      refine Subtype.ext (LinearEquiv.ext fun Z ↦ Subtype.ext ?_)
      rw [← hkw, OneMemClass.coe_one, one_apply_eq_self]
      exact hθ.apply_eq_self_of_mem_adjointFixedSubgroup_of_forall_ne_zero h𝔞.le_cartanP
        (fun _ hx _ hy ↦ h𝔞.lie_eq_zero hx hy) (fun μ hμ ↦ hY ⟨μ, hμ⟩) hk
        (by rw [hkw, ← hρ, hwY]) Z)
    (fun μ ↦ hH₀ μ μ.property) H
  refine (existsUnique_congr fun Y ↦ and_congr ?_ ?_).mp h
  · rw [TauCeti.mem_closedChamber]
    refine ⟨fun h μ hμ hpos ↦ nonneg_of_mul_nonneg_left (h ⟨μ, hμ⟩) hpos, fun h μ ↦ ?_⟩
    rcases (hH₀ μ μ.property).lt_or_gt with hneg | hpos
    · have := h _ ((neg_mem_restrictedRoots_iff h𝔞.le_cartanP).mpr μ.property) (by simpa using hneg)
      exact mul_nonneg_of_nonpos_of_nonpos (by simpa using this) hneg.le
    · exact mul_nonneg (h μ μ.property hpos) hpos.le
  · rw [ρ.orbitRel_apply]
    simp only [hρ, Subtype.exists, exists_prop, W, P]

/-- **A hyperbolic element is conjugate to exactly one element of the closed chamber.** Let `θ` be a
Cartan involution, `𝔞` a maximal abelian subspace of its `-1`-eigenspace, and `H₀ ∈ 𝔞` a point on
which no restricted root vanishes. If `ad X` is diagonalizable over `ℝ`, then `X` is conjugate under
the adjoint group to exactly one `Y ∈ 𝔞` on which every restricted root positive at `H₀` is
nonnegative. -/
theorem existsUnique_nonneg_exists_mem_adjointGroup_apply_eq
    (hθ : θ.IsCartanInvolution) (h𝔞 : θ.IsMaximalAbelianInP 𝔞) {H₀ : 𝔞}
    (hH₀ : ∀ μ ∈ 𝔞.restrictedRoots, μ H₀ ≠ 0) {X : L}
    (hX : ⨆ c : ℝ, (ad ℝ L X).eigenspace c = ⊤) :
    ∃! Y : 𝔞, (∀ μ ∈ 𝔞.restrictedRoots, 0 < μ H₀ → 0 ≤ μ Y) ∧
      ∃ φ ∈ adjointGroup ℝ L, φ X = Y := by
  obtain ⟨φ, hφ, hφX⟩ := hθ.exists_mem_adjointGroup_apply_mem_cartanP hX
  obtain ⟨k, hk, hkX⟩ := h𝔞.exists_mem_adjointFixedSubgroup_apply_mem hθ hφX
  have hψ := mul_mem (adjointFixedSubgroup_le hk) hφ
  refine (existsUnique_congr fun Y ↦ and_congr_right fun _ ↦ ?_).mp
    (hθ.existsUnique_nonneg_exists_mem_closure_apply_eq h𝔞 hH₀ ⟨k (φ X), hkX⟩)
  rw [← hθ.exists_mem_adjointGroup_apply_eq_iff_exists_mem_closure h𝔞]
  exact ⟨fun ⟨ψ, h, hY⟩ ↦ ⟨ψ * (k * φ), mul_mem h hψ, by simpa using hY⟩,
    fun ⟨ψ, h, hY⟩ ↦ ⟨ψ * (k * φ)⁻¹, mul_mem h (inv_mem hψ), by simpa using hY⟩⟩

end LieEquiv.IsCartanInvolution
