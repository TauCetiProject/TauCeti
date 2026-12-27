/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.Decomposition
public import Mathlib.Algebra.Module.Submodule.Union
import TauCeti.LinearAlgebra.Dual.Chamber
import TauCeti.LinearAlgebra.Eigenspace.Separation

/-!
# Regular elements of a maximal abelian subspace of `𝔭`

Let `𝔞` be a submodule of a Lie algebra `𝔤₀`. An element `H ∈ 𝔞` is *regular* when no restricted
root vanishes on it: `λ(H) ≠ 0` for every `λ ∈ Σ`. There are finitely many restricted roots, so
over an infinite field a regular element exists: it avoids finitely many hyperplanes of `𝔞`.

If the restricted root spaces span `𝔤₀`, as they do for an abelian subspace of the `-1`-eigenspace
`𝔭` of a Cartan involution `θ`, then the centralizer `ker (ad H)` of a regular `H` is the
centralizer `𝔤_0` of all of `𝔞`. For `𝔞` maximal abelian in `𝔭` this gives `Z_𝔭(H) = 𝔞`: a regular
element determines `𝔞` as its centralizer in `𝔭`. Conversely, an abelian subspace of `𝔭`
containing some `H` with `Z_𝔭(H)` inside it is maximal abelian.

So a maximal abelian subspace `𝔞'` of `𝔭` with `Z_𝔭(H') ⊆ 𝔞'` is the only maximal abelian subspace
of `𝔭` containing `H'`. This is the Lie algebra step of the conjugacy of maximal abelian
subspaces: if an isomorphism `e` carries `H'` into a maximal abelian subspace `𝔞` of the `𝔭` of
`e ∘ θ ∘ e⁻¹`, then `e` carries `𝔞'` onto `𝔞`. Applied to an automorphism commuting with `θ`
(an element of `K_θ`) that moves `H'` into `𝔞`, it reduces the conjugacy of any two maximal
abelian subspaces of `𝔭` to the statement that every element of `𝔭` is `K_θ`-conjugate into `𝔞`.

## Main results

* `Submodule.exists_forall_restrictedRoots_apply_ne_zero`: a finite-dimensional Lie algebra over an
  infinite field has a regular element in each submodule `𝔞`.
* `Submodule.exists_forall_eigenspace_ad_eq_restrictedRootSpace`: if the restricted root spaces
  span `𝔤₀`, the nonzero eigenspaces of `ad H` for some `H ∈ 𝔞` are restricted root spaces.
* `Submodule.ker_ad_eq_restrictedRootSpace_zero`: if the restricted root spaces span `𝔤₀`, the
  centralizer of a regular `H` is `𝔤_0`.
* `LieEquiv.IsReductiveCartanInvolution.ker_ad_eq_restrictedRootSpace_zero`: the same for an abelian
  subspace of `𝔭` of a reductive Cartan involution of a finite-dimensional Lie algebra, and
  `LieEquiv.IsCartanInvolution.ker_ad_eq_restrictedRootSpace_zero` for a Cartan involution.
* `LieEquiv.IsMaximalAbelianInP.ker_ad_inf_cartanP_eq`: for `𝔞` maximal abelian in `𝔭` and `H`
  regular, `Z_𝔭(H) = 𝔞`; `LieEquiv.IsMaximalAbelianInP.exists_ker_ad_inf_cartanP_eq` gives such an
  `H`. For a reductive Cartan involution these are
  `LieEquiv.IsReductiveCartanInvolution.ker_ad_inf_cartanP_eq` and
  `LieEquiv.IsReductiveCartanInvolution.exists_ker_ad_inf_cartanP_eq`.
* `LieEquiv.IsCartanInvolution.isMaximalAbelianInP_iff_exists_ker_ad_inf_cartanP_eq`: an abelian
  subspace of `𝔭` is maximal exactly when it is the centralizer in `𝔭` of one of its elements.
* `LieEquiv.exists_eq_setOf_restrictedRoots_pos_iff`: the sets of restricted roots positive at a
  regular element are the choices of one of `λ`, `-λ` for every `λ ∈ Σ` whose closed chamber
  spans `𝔞`.

The ring-generic steps, `LieEquiv.isMaximalAbelianInP_of_ker_ad_inf_cartanP_le`,
`LieEquiv.IsMaximalAbelianInP.eq_of_ker_ad_inf_cartanP_le` and
`LieEquiv.IsMaximalAbelianInP.map_eq_of_apply_mem`, are in
`TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.Basic`.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Chapter VI, §4 and Theorem 6.51.
* J.-H. Eschenburg, *Lecture Notes on Symmetric Spaces*, §9, Theorem 9 and the Lemma after it.
-/

public section

open LieAlgebra Module

namespace Submodule

/-- **Regular elements exist.** For a submodule `𝔞` of a finite-dimensional Lie algebra over an
infinite field, some `H ∈ 𝔞` lies on none of the root hyperplanes `ker λ`, `λ ∈ Σ`. -/
theorem exists_forall_restrictedRoots_apply_ne_zero {K L : Type*} [Field K] [Infinite K]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] (𝔞 : Submodule K L) :
    ∃ H : 𝔞, ∀ μ ∈ 𝔞.restrictedRoots, μ H ≠ 0 := by
  have : Finite 𝔞.restrictedRoots := finite_restrictedRoots.to_subtype
  obtain ⟨H, hH⟩ := Dual.exists_forall_ne_zero_of_forall_exists
    (fun μ : 𝔞.restrictedRoots ↦ (μ : Dual K 𝔞)) fun μ ↦ by
      by_contra! h
      exact (mem_restrictedRoots.mp μ.property).1 (LinearMap.ext h)
  exact ⟨H, fun μ hμ ↦ hH ⟨μ, hμ⟩⟩

/-- **Some element of `𝔞` separates the restricted root spaces**: if the restricted root spaces of
`𝔞` span a finite-dimensional Lie algebra, there is `H ∈ 𝔞` such that every nonzero eigenspace of
`ad H` is a restricted root space. -/
theorem exists_forall_eigenspace_ad_eq_restrictedRootSpace {K L : Type*} [Field K]
    [Infinite K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] {𝔞 : Submodule K L}
    (hspan : ⨆ μ : Dual K 𝔞, 𝔞.restrictedRootSpace μ = ⊤) :
    ∃ H : 𝔞, ∀ c : K, (ad K L (H : L)).eigenspace c ≠ ⊥ →
      ∃ μ : Dual K 𝔞, (ad K L (H : L)).eigenspace c = 𝔞.restrictedRootSpace μ := by
  let W : Set (Dual K 𝔞) := {μ | 𝔞.restrictedRootSpace μ ≠ ⊥}
  have : Finite W := (WellFoundedGT.finite_ne_bot_of_iSupIndep
    (iSupIndep_restrictedRootSpace (𝔞 := 𝔞))).to_subtype
  -- Choose `H` outside the hyperplanes `ker (μ - ν)` for distinct weights `μ` and `ν`.
  obtain ⟨H, hH⟩ := Dual.exists_forall_ne_zero_of_forall_exists
    (fun p : {p : W × W // p.1 ≠ p.2} ↦ (p.val.1 : Dual K 𝔞) - (p.val.2 : Dual K 𝔞)) fun p ↦ by
      by_contra! h
      exact p.property (Subtype.ext (sub_eq_zero.mp (LinearMap.ext h)))
  have hinj : Function.Injective fun μ : W ↦ (μ : Dual K 𝔞) H := fun μ ν h ↦ by
    by_contra hne
    exact hH ⟨(μ, ν), hne⟩ (sub_eq_zero.mpr h)
  have hle (μ : W) : 𝔞.restrictedRootSpace μ ≤ (ad K L (H : L)).eigenspace ((μ : Dual K 𝔞) H) :=
    restrictedRootSpace_eq_iInf (𝔞 := 𝔞) ▸ iInf_le _ H
  have htop : ⨆ μ : W, 𝔞.restrictedRootSpace μ = ⊤ := by
    refine eq_top_iff.mpr (hspan.symm.le.trans (iSup_le fun μ ↦ ?_))
    by_cases hμ : 𝔞.restrictedRootSpace μ = ⊥
    · exact hμ.le.trans bot_le
    · exact le_iSup (fun μ : W ↦ 𝔞.restrictedRootSpace μ) ⟨μ, hμ⟩
  refine ⟨H, fun c hc ↦ ?_⟩
  by_cases h : ∃ μ : W, (μ : Dual K 𝔞) H = c
  · obtain ⟨μ, rfl⟩ := h
    exact ⟨μ, (ad K L (H : L)).genEigenspace_eq_of_iSup_eq_top hle htop hinj μ⟩
  · push Not at h
    refine absurd (((ad K L (H : L)).eigenspaces_iSupIndep c).mono_right ?_)
      (by rwa [disjoint_top])
    exact htop.symm.le.trans (iSup_le fun μ ↦ (hle μ).trans (le_iSup₂_of_le _ (h μ) le_rfl))

variable {R L : Type*} [CommRing R] [IsDomain R] [LieRing L] [LieAlgebra R L] [IsTorsionFree R L]
  {𝔞 : Submodule R L}

/-- **The centralizer of a regular element.** If the restricted root spaces of `𝔞` span `𝔤₀` and
no restricted root vanishes on `H ∈ 𝔞`, then the centralizer `ker (ad H)` of `H` is the
centralizer `𝔤_0` of `𝔞`. -/
theorem ker_ad_eq_restrictedRootSpace_zero
    (hspan : ⨆ μ : Dual R 𝔞, 𝔞.restrictedRootSpace μ = ⊤) {H : 𝔞}
    (hH : ∀ μ ∈ 𝔞.restrictedRoots, μ H ≠ 0) :
    LinearMap.ker (ad R L (H : L)) = 𝔞.restrictedRootSpace 0 := by
  rw [ker_ad_eq_iSup_restrictedRootSpace hspan]
  exact le_antisymm (iSup₂_restrictedRootSpace_le (fun _ ↦ le_rfl) fun μ hμ h ↦ absurd h (hH μ hμ))
    (le_iSup₂_of_le 0 (LinearMap.zero_apply H) le_rfl)

end Submodule

namespace LieEquiv

open Submodule

namespace IsReductiveCartanInvolution

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] {θ : L ≃ₗ⁅ℝ⁆ L}
  {𝔞 : Submodule ℝ L}

/-- **The centralizer of a regular element.** For a reductive Cartan involution `θ` of a
finite-dimensional real Lie algebra, an abelian subspace `𝔞` of `𝔭` and `H ∈ 𝔞` on which no
restricted root vanishes, the centralizer `ker (ad H)` of `H` is the centralizer `𝔤_0` of `𝔞`. -/
theorem ker_ad_eq_restrictedRootSpace_zero (hθ : θ.IsReductiveCartanInvolution)
    (h𝔞 : 𝔞 ≤ θ.cartanP) (hab : ∀ x ∈ 𝔞, ∀ y ∈ 𝔞, ⁅x, y⁆ = 0) {H : 𝔞}
    (hH : ∀ μ ∈ 𝔞.restrictedRoots, μ H ≠ 0) :
    LinearMap.ker (ad ℝ L (H : L)) = 𝔞.restrictedRootSpace 0 :=
  Submodule.ker_ad_eq_restrictedRootSpace_zero (hθ.iSup_restrictedRootSpace_eq_top h𝔞 hab) hH

/-- **A regular element determines `𝔞`.** For a reductive Cartan involution `θ` of a
finite-dimensional real Lie algebra, a maximal abelian subspace `𝔞` of `𝔭` and `H ∈ 𝔞` on which no
restricted root vanishes, the centralizer of `H` in `𝔭` is `𝔞`. -/
theorem ker_ad_inf_cartanP_eq (hθ : θ.IsReductiveCartanInvolution) (h𝔞 : θ.IsMaximalAbelianInP 𝔞)
    {H : 𝔞} (hH : ∀ μ ∈ 𝔞.restrictedRoots, μ H ≠ 0) :
    LinearMap.ker (ad ℝ L (H : L)) ⊓ θ.cartanP = 𝔞 := by
  rw [hθ.ker_ad_eq_restrictedRootSpace_zero h𝔞.le_cartanP
    (fun _ hx _ hy ↦ h𝔞.lie_eq_zero hx hy) hH, h𝔞.restrictedRootSpace_zero_inf_cartanP]

/-- For a reductive Cartan involution `θ` of a finite-dimensional real Lie algebra, a maximal
abelian subspace `𝔞` of `𝔭` is the centralizer in `𝔭` of one of its elements. -/
theorem exists_ker_ad_inf_cartanP_eq (hθ : θ.IsReductiveCartanInvolution)
    (h𝔞 : θ.IsMaximalAbelianInP 𝔞) : ∃ H ∈ 𝔞, LinearMap.ker (ad ℝ L H) ⊓ θ.cartanP = 𝔞 := by
  obtain ⟨H, hH⟩ := 𝔞.exists_forall_restrictedRoots_apply_ne_zero
  exact ⟨H, H.property, hθ.ker_ad_inf_cartanP_eq h𝔞 hH⟩

end IsReductiveCartanInvolution

namespace IsCartanInvolution

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] {θ : L ≃ₗ⁅ℝ⁆ L} {𝔞 : Submodule ℝ L}

/-- **The centralizer of a regular element.** For a Cartan involution `θ`, an abelian subspace `𝔞`
of `𝔭` and `H ∈ 𝔞` on which no restricted root vanishes, the centralizer `ker (ad H)` of `H` is the
centralizer `𝔤_0` of `𝔞`. -/
theorem ker_ad_eq_restrictedRootSpace_zero (hθ : θ.IsCartanInvolution) (h𝔞 : 𝔞 ≤ θ.cartanP)
    (hab : ∀ x ∈ 𝔞, ∀ y ∈ 𝔞, ⁅x, y⁆ = 0) {H : 𝔞} (hH : ∀ μ ∈ 𝔞.restrictedRoots, μ H ≠ 0) :
    LinearMap.ker (ad ℝ L (H : L)) = 𝔞.restrictedRootSpace 0 :=
  have := hθ.finiteDimensional
  hθ.isReductiveCartanInvolution.ker_ad_eq_restrictedRootSpace_zero h𝔞 hab hH

end IsCartanInvolution

namespace IsMaximalAbelianInP

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] {θ : L ≃ₗ⁅ℝ⁆ L} {𝔞 : Submodule ℝ L}

/-- **A regular element determines `𝔞`.** For a Cartan involution `θ`, a maximal abelian
subspace `𝔞` of `𝔭` and `H ∈ 𝔞` on which no restricted root vanishes, the centralizer of `H` in
`𝔭` is `𝔞`. -/
theorem ker_ad_inf_cartanP_eq (h𝔞 : θ.IsMaximalAbelianInP 𝔞) (hθ : θ.IsCartanInvolution) {H : 𝔞}
    (hH : ∀ μ ∈ 𝔞.restrictedRoots, μ H ≠ 0) :
    LinearMap.ker (ad ℝ L (H : L)) ⊓ θ.cartanP = 𝔞 :=
  have := hθ.finiteDimensional
  hθ.isReductiveCartanInvolution.ker_ad_inf_cartanP_eq h𝔞 hH

/-- For a Cartan involution `θ`, a maximal abelian subspace `𝔞` of `𝔭` is the centralizer in `𝔭`
of one of its elements, any element on which no restricted root vanishes. -/
theorem exists_ker_ad_inf_cartanP_eq (h𝔞 : θ.IsMaximalAbelianInP 𝔞) (hθ : θ.IsCartanInvolution) :
    ∃ H ∈ 𝔞, LinearMap.ker (ad ℝ L H) ⊓ θ.cartanP = 𝔞 :=
  have := hθ.finiteDimensional
  hθ.isReductiveCartanInvolution.exists_ker_ad_inf_cartanP_eq h𝔞

end IsMaximalAbelianInP

/-- **Maximal abelian subspaces of `𝔭` are centralizers.** For a Cartan involution `θ`, a
submodule `𝔞` is maximal abelian in `𝔭` exactly when it is an abelian subspace of `𝔭` equal to
the centralizer in `𝔭` of one of its elements. -/
theorem IsCartanInvolution.isMaximalAbelianInP_iff_exists_ker_ad_inf_cartanP_eq {L : Type*}
    [LieRing L] [LieAlgebra ℝ L] {θ : L ≃ₗ⁅ℝ⁆ L} (hθ : θ.IsCartanInvolution)
    {𝔞 : Submodule ℝ L} :
    θ.IsMaximalAbelianInP 𝔞 ↔ (𝔞 ≤ θ.cartanP ∧ ∀ x ∈ 𝔞, ∀ y ∈ 𝔞, ⁅x, y⁆ = 0) ∧
      ∃ H ∈ 𝔞, LinearMap.ker (ad ℝ L H) ⊓ θ.cartanP = 𝔞 :=
  ⟨fun h𝔞 ↦ ⟨⟨h𝔞.le_cartanP, fun _ hx _ hy ↦ h𝔞.lie_eq_zero hx hy⟩,
    h𝔞.exists_ker_ad_inf_cartanP_eq hθ⟩,
    fun ⟨⟨h𝔞, hab⟩, _, hH𝔞, hH⟩ ↦ isMaximalAbelianInP_of_ker_ad_inf_cartanP_le h𝔞 hab hH𝔞 hH.le⟩

/-- **Two descriptions of a positive system.** Let `𝔞` be a subspace of the `-1`-eigenspace `𝔭` of
an automorphism `θ` of a finite-dimensional Lie algebra over an ordered field. A set `P` of
restricted roots of `𝔞` is the set of the restricted roots positive at a regular element of `𝔞`
exactly when it contains `μ` or `-μ` for every restricted root `μ` and the closed chamber
`{X | ∀ μ ∈ P, 0 ≤ μ X}` spans `𝔞`. -/
theorem exists_eq_setOf_restrictedRoots_pos_iff {K L : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] {θ : L ≃ₗ⁅K⁆ L}
    {𝔞 : Submodule K L} (h𝔞 : 𝔞 ≤ θ.cartanP) {P : Set (Dual K 𝔞)} (hP : P ⊆ 𝔞.restrictedRoots) :
    (∃ H₀ : 𝔞, (∀ μ ∈ 𝔞.restrictedRoots, μ H₀ ≠ 0) ∧ P = {μ ∈ 𝔞.restrictedRoots | 0 < μ H₀}) ↔
      (∀ μ ∈ 𝔞.restrictedRoots, μ ∈ P ∨ -μ ∈ P) ∧
        Submodule.span K {X : 𝔞 | ∀ μ ∈ P, 0 ≤ μ X} = ⊤ :=
  TauCeti.exists_eq_setOf_pos_iff Submodule.finite_restrictedRoots
    (fun _ hμ ↦ (Submodule.mem_restrictedRoots.1 hμ).1)
    (fun _ hμ ↦ (neg_mem_restrictedRoots_iff h𝔞).2 hμ) hP

end LieEquiv
