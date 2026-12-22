/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.Decomposition
public import TauCeti.LinearAlgebra.Eigenspace.Nonneg
public import Mathlib.Algebra.Module.Submodule.Union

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
* `Submodule.eigenspace_ad_eq_iSup_restrictedRootSpace`: if the restricted root spaces span `𝔤₀`,
  the eigenspace of `ad H`, `H ∈ 𝔞`, of eigenvalue `c` is the sum of the `𝔤_μ` with `μ(H) = c`;
  `Submodule.ker_ad_eq_iSup_restrictedRootSpace` and
  `Submodule.nonnegEigenspaces_ad_eq_iSup_restrictedRootSpace` are the forms for the centralizer
  of `H` and for the sum of the eigenspaces with nonnegative eigenvalue.
* `Submodule.ker_ad_eq_restrictedRootSpace_zero`: if the restricted root spaces span `𝔤₀`, the
  centralizer of a regular `H` is `𝔤_0`.
* `LieEquiv.IsCartanInvolution.ker_ad_eq_restrictedRootSpace_zero`: the same for an abelian
  subspace of `𝔭` of a Cartan involution.
* `LieEquiv.IsMaximalAbelianInP.ker_ad_inf_cartanP_eq`: for `𝔞` maximal abelian in `𝔭` and `H`
  regular, `Z_𝔭(H) = 𝔞`; `LieEquiv.IsMaximalAbelianInP.exists_ker_ad_inf_cartanP_eq` gives such an
  `H`.
* `LieEquiv.IsCartanInvolution.isMaximalAbelianInP_iff_exists_ker_ad_inf_cartanP_eq`: an abelian
  subspace of `𝔭` is maximal exactly when it is the centralizer in `𝔭` of one of its elements.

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

variable {R L : Type*} [CommRing R] [IsDomain R] [LieRing L] [LieAlgebra R L] [IsTorsionFree R L]
  {𝔞 : Submodule R L}

/-- The restricted root space `𝔤_μ` lies in the eigenspace of `ad H`, `H ∈ 𝔞`, of eigenvalue
`μ(H)`. -/
theorem restrictedRootSpace_le_eigenspace_ad {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] {𝔞 : Submodule R L} (H : 𝔞) (μ : Dual R 𝔞) :
    𝔞.restrictedRootSpace μ ≤ (ad R L (H : L)).eigenspace (μ H) :=
  restrictedRootSpace_eq_iInf.trans_le (iInf_le _ H)

/-- **The eigenspaces of `ad H`, `H ∈ 𝔞`.** If the restricted root spaces of `𝔞` span `𝔤₀`, the
eigenspace of `ad H` of eigenvalue `c` is the sum of the restricted root spaces `𝔤_μ` with
`μ(H) = c`. -/
theorem eigenspace_ad_eq_iSup_restrictedRootSpace
    (hspan : ⨆ μ : Dual R 𝔞, 𝔞.restrictedRootSpace μ = ⊤) (H : 𝔞) (c : R) :
    (ad R L (H : L)).eigenspace c = ⨆ (μ : Dual R 𝔞) (_ : μ H = c), 𝔞.restrictedRootSpace μ := by
  set f : End R L := ad R L H
  set A := ⨆ (μ : Dual R 𝔞) (_ : μ H = c), 𝔞.restrictedRootSpace μ
  set E := ⨆ d ∈ ({c}ᶜ : Set R), f.eigenspace d
  have hA : A ≤ f.eigenspace c :=
    iSup₂_le fun μ hμ ↦ hμ ▸ restrictedRootSpace_le_eigenspace_ad H μ
  -- Every other restricted root space lies in an eigenspace of `ad H` of eigenvalue `≠ c`, so
  -- `𝔤₀ = A ⊔ E`, and `E` meets the `c`-eigenspace of `ad H` trivially.
  have htop : A ⊔ E = ⊤ := by
    refine eq_top_iff.mpr (hspan.symm.le.trans (iSup_le fun μ ↦ ?_))
    by_cases hμ : μ H = c
    · exact le_sup_of_le_left (le_iSup₂_of_le μ hμ le_rfl)
    · exact le_sup_of_le_right
        (le_iSup₂_of_le (μ H) hμ (restrictedRootSpace_le_eigenspace_ad H μ))
  have hdisj : Disjoint (f.eigenspace c) E :=
    (End.eigenspaces_iSupIndep f).disjoint_biSup (y := {c}ᶜ) (x := c) (by simp)
  refine le_antisymm ?_ hA
  rw [← inf_top_eq (f.eigenspace c), ← htop, inf_comm, sup_inf_assoc_of_le _ hA,
    hdisj.symm.eq_bot, sup_bot_eq]

/-- **The centralizer of an element of `𝔞`.** If the restricted root spaces of `𝔞` span `𝔤₀`, the
centralizer `ker (ad H)` of `H ∈ 𝔞` is the sum of the restricted root spaces `𝔤_μ` with
`μ(H) = 0`. -/
theorem ker_ad_eq_iSup_restrictedRootSpace
    (hspan : ⨆ μ : Dual R 𝔞, 𝔞.restrictedRootSpace μ = ⊤) (H : 𝔞) :
    LinearMap.ker (ad R L (H : L)) =
      ⨆ (μ : Dual R 𝔞) (_ : μ H = 0), 𝔞.restrictedRootSpace μ := by
  rw [← End.eigenspace_zero, eigenspace_ad_eq_iSup_restrictedRootSpace hspan]

/-- If the restricted root spaces of `𝔞` span `𝔤₀`, the sum of the eigenspaces of `ad H`, `H ∈ 𝔞`,
with nonnegative eigenvalue is the sum of the restricted root spaces `𝔤_μ` with `μ(H) ≥ 0`. -/
theorem nonnegEigenspaces_ad_eq_iSup_restrictedRootSpace [LE R]
    (hspan : ⨆ μ : Dual R 𝔞, 𝔞.restrictedRootSpace μ = ⊤) (H : 𝔞) :
    (ad R L (H : L)).nonnegEigenspaces =
      ⨆ (μ : Dual R 𝔞) (_ : 0 ≤ μ H), 𝔞.restrictedRootSpace μ := by
  refine le_antisymm (End.nonnegEigenspaces_le_iff.mpr fun c hc ↦ ?_) (iSup₂_le fun μ hμ ↦
    (restrictedRootSpace_le_eigenspace_ad H μ).trans (End.eigenspace_le_nonnegEigenspaces _ hμ))
  rw [eigenspace_ad_eq_iSup_restrictedRootSpace hspan]
  exact iSup₂_le fun μ hμ ↦ le_iSup₂_of_le μ (hμ ▸ hc) le_rfl

/-- **The centralizer of a regular element.** If the restricted root spaces of `𝔞` span `𝔤₀` and
no restricted root vanishes on `H ∈ 𝔞`, then the centralizer `ker (ad H)` of `H` is the
centralizer `𝔤_0` of `𝔞`. -/
theorem ker_ad_eq_restrictedRootSpace_zero
    (hspan : ⨆ μ : Dual R 𝔞, 𝔞.restrictedRootSpace μ = ⊤) {H : 𝔞}
    (hH : ∀ μ ∈ 𝔞.restrictedRoots, μ H ≠ 0) :
    LinearMap.ker (ad R L (H : L)) = 𝔞.restrictedRootSpace 0 := by
  rw [ker_ad_eq_iSup_restrictedRootSpace hspan]
  refine le_antisymm (iSup₂_le fun μ hμ ↦ ?_) (le_iSup₂_of_le 0 (LinearMap.zero_apply H) le_rfl)
  by_cases hμ0 : μ = 0
  · exact hμ0 ▸ le_rfl
  by_cases hbot : 𝔞.restrictedRootSpace μ = ⊥
  · exact hbot.le.trans bot_le
  exact absurd hμ (hH μ (mem_restrictedRoots.mpr ⟨hμ0, hbot⟩))

end Submodule

namespace LieEquiv

open Submodule

namespace IsCartanInvolution

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] {θ : L ≃ₗ⁅ℝ⁆ L} {𝔞 : Submodule ℝ L}

/-- **The centralizer of a regular element.** For a Cartan involution `θ`, an abelian subspace `𝔞`
of `𝔭` and `H ∈ 𝔞` on which no restricted root vanishes, the centralizer `ker (ad H)` of `H` is the
centralizer `𝔤_0` of `𝔞`. -/
theorem ker_ad_eq_restrictedRootSpace_zero (hθ : θ.IsCartanInvolution) (h𝔞 : 𝔞 ≤ θ.cartanP)
    (hab : ∀ x ∈ 𝔞, ∀ y ∈ 𝔞, ⁅x, y⁆ = 0) {H : 𝔞} (hH : ∀ μ ∈ 𝔞.restrictedRoots, μ H ≠ 0) :
    LinearMap.ker (ad ℝ L (H : L)) = 𝔞.restrictedRootSpace 0 :=
  Submodule.ker_ad_eq_restrictedRootSpace_zero (hθ.iSup_restrictedRootSpace_eq_top h𝔞 hab) hH

end IsCartanInvolution

namespace IsMaximalAbelianInP

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] {θ : L ≃ₗ⁅ℝ⁆ L} {𝔞 : Submodule ℝ L}

/-- **A regular element determines `𝔞`.** For a Cartan involution `θ`, a maximal abelian
subspace `𝔞` of `𝔭` and `H ∈ 𝔞` on which no restricted root vanishes, the centralizer of `H` in
`𝔭` is `𝔞`. -/
theorem ker_ad_inf_cartanP_eq (h𝔞 : θ.IsMaximalAbelianInP 𝔞) (hθ : θ.IsCartanInvolution) {H : 𝔞}
    (hH : ∀ μ ∈ 𝔞.restrictedRoots, μ H ≠ 0) :
    LinearMap.ker (ad ℝ L (H : L)) ⊓ θ.cartanP = 𝔞 := by
  rw [hθ.ker_ad_eq_restrictedRootSpace_zero h𝔞.le_cartanP
    (fun _ hx _ hy ↦ h𝔞.lie_eq_zero hx hy) hH, h𝔞.restrictedRootSpace_zero_inf_cartanP]

/-- For a Cartan involution `θ`, a maximal abelian subspace `𝔞` of `𝔭` is the centralizer in `𝔭`
of one of its elements, any element on which no restricted root vanishes. -/
theorem exists_ker_ad_inf_cartanP_eq (h𝔞 : θ.IsMaximalAbelianInP 𝔞) (hθ : θ.IsCartanInvolution) :
    ∃ H ∈ 𝔞, LinearMap.ker (ad ℝ L H) ⊓ θ.cartanP = 𝔞 := by
  have := hθ.finiteDimensional
  obtain ⟨H, hH⟩ := 𝔞.exists_forall_restrictedRoots_apply_ne_zero
  exact ⟨H, H.property, h𝔞.ker_ad_inf_cartanP_eq hθ hH⟩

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

end LieEquiv
