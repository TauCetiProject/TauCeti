/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.Decomposition
public import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.Sl2
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import TauCeti.Algebra.Lie.CartanInvolution.Spectral
import TauCeti.Algebra.Lie.Sl2.EigenspaceMap

/-!
# Brackets of restricted root spaces and subalgebras containing the centralizer of `𝔞`

Let `θ` be a Cartan involution of a real Lie algebra `𝔤₀`, let `𝔞` be a maximal abelian subspace of
its `-1`-eigenspace, and let `E` be a nonzero element of the restricted root space `𝔤_μ`, `μ ≠ 0`.
Completing `E` to an `𝔰𝔩₂` triple `(H'_μ, E, F)` with `F ∈ 𝔤_{-μ}` shows that
`ad E : 𝔤_ν → 𝔤_{ν + μ}` is surjective when `ν(H'_μ) ≥ -1` and injective when `ν(H'_μ) < 0`. In
particular `[𝔤_0, E] = 𝔤_μ`.

It follows that a Lie subalgebra `𝔰` of `𝔤₀` containing the centralizer `𝔤_0` of `𝔞` is the sum of
the restricted root spaces it contains, although these need not be one-dimensional, and that the set
of `μ` with `𝔤_μ ⊆ 𝔰` is closed under sums of roots.

## Main results

* `Submodule.exists_forall_eigenspace_ad_eq_restrictedRootSpace`: the nonzero eigenspaces of `ad H`
  for some `H ∈ 𝔞` are restricted root spaces.
* `LieEquiv.IsCartanInvolution.map_ad_restrictedRootSpace`: `[E, 𝔤_ν] = 𝔤_{ν + μ}` when
  `ν(H'_μ) ≥ -1`.
* `LieEquiv.IsCartanInvolution.disjoint_ker_ad_restrictedRootSpace`: `ad E` is injective on `𝔤_ν`
  when `ν(H'_μ) < 0`.
* `LieEquiv.IsCartanInvolution.map_ad_restrictedRootSpace_ne_bot`: `[E, 𝔤_ν] ≠ 0` when `𝔤_ν` and
  `𝔤_{ν + μ}` are nonzero.
* `LieEquiv.IsCartanInvolution.restrictedRootSpace_le_of_mem`: a subalgebra containing `𝔤_0` and a
  nonzero element of `𝔤_μ` contains `𝔤_μ`.
* `LieEquiv.IsCartanInvolution.toSubmodule_eq_iSup_restrictedRootSpace`: a subalgebra containing
  `𝔤_0` is the sum of the restricted root spaces it contains.
* `LieEquiv.IsCartanInvolution.restrictedRootSpace_add_le`: if it contains `𝔤_μ` and `𝔤_ν` for
  restricted roots `μ` and `ν`, then it contains `𝔤_{μ + ν}`.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Chapter VI, §4 and Chapter VII, §7.
-/

public section

open LieAlgebra LieModule Module Submodule

/-- If `f i ≤ g i` for an independent family `g`, then the sum of the `f i` meets `g j` in `f j`. -/
private theorem iSupIndep.iSup_inf_eq_of_le {ι α : Type*} [CompleteLattice α] [IsModularLattice α]
    {f g : ι → α} (hg : iSupIndep g) (hfg : ∀ i, f i ≤ g i) (j : ι) : (⨆ i, f i) ⊓ g j = f j := by
  have h : ⨆ i, f i = f j ⊔ ⨆ (i) (_ : i ≠ j), f i :=
    le_antisymm (iSup_le fun i ↦ by
      by_cases hi : i = j
      · exact hi ▸ le_sup_left
      · exact le_sup_of_le_right (le_iSup₂_of_le i hi le_rfl))
      (sup_le (le_iSup f j) (iSup₂_le fun i _ ↦ le_iSup f i))
  rw [h, sup_inf_assoc_of_le _ (hfg j), inf_comm,
    ((hg j).mono_right (iSup₂_mono fun i _ ↦ hfg i)).eq_bot, sup_bot_eq]

/-- **Some element of `𝔞` separates the restricted root spaces**: if the restricted root spaces of
`𝔞` span a finite-dimensional Lie algebra, there is `H ∈ 𝔞` such that every nonzero eigenspace of
`ad H` is a restricted root space. -/
theorem Submodule.exists_forall_eigenspace_ad_eq_restrictedRootSpace {K L : Type*} [Field K]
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
  have hind := End.eigenspaces_iSupIndep (ad K L (H : L))
  refine ⟨H, fun c hc ↦ ?_⟩
  by_cases h : ∃ μ : W, (μ : Dual K 𝔞) H = c
  · obtain ⟨μ, rfl⟩ := h
    refine ⟨μ, ?_⟩
    rw [← (hind.comp hinj).iSup_inf_eq_of_le hle μ, htop, top_inf_eq]
    rfl
  · push Not at h
    refine absurd ((hind c).mono_right ?_) (by rwa [disjoint_top])
    exact htop.symm.le.trans (iSup_le fun μ ↦ (hle μ).trans (le_iSup₂_of_le _ (h μ) le_rfl))

namespace LieEquiv.IsCartanInvolution

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] {θ : L ≃ₗ⁅ℝ⁆ L} {𝔞 : Submodule ℝ L}
  (hθ : θ.IsCartanInvolution) (h𝔞 : θ.IsMaximalAbelianInP 𝔞) {μ ν : Dual ℝ 𝔞} {E : L}

/-! ### The bracket with an element of a restricted root space -/

/-- **`ad E` maps `𝔤_ν` onto `𝔤_{ν + μ}`** for a nonzero `E ∈ 𝔤_μ`, `μ ≠ 0`, when
`ν(H'_μ) ≥ -1`. -/
theorem map_ad_restrictedRootSpace (hμ : μ ≠ 0) (hE : E ∈ 𝔞.restrictedRootSpace μ) (hE0 : E ≠ 0)
    (hν : -1 ≤ ν (hθ.restrictedCoroot h𝔞.le_cartanP μ)) :
    (𝔞.restrictedRootSpace ν).map (ad ℝ L E) = 𝔞.restrictedRootSpace (ν + μ) := by
  have := hθ.finiteDimensional
  obtain ⟨F, -, t⟩ := hθ.exists_isSl2Triple_restrictedCoroot h𝔞 hμ hE hE0
  have hle (ξ : Dual ℝ 𝔞) :
      (𝔞.restrictedRootSpace ξ).map (ad ℝ L E) ≤ 𝔞.restrictedRootSpace (ξ + μ) :=
    map_le_iff_le_comap.mpr fun x hx ↦ add_comm μ ξ ▸ lie_mem_restrictedRootSpace hE hx
  refine le_antisymm (hle ν) fun y hy ↦ ?_
  -- `y` has `H'_μ`-weight `ν(H'_μ) + 2 ≥ 1`, so `y = [E, x]` for some `x`.
  have hy' : y ∈ (⊤ : Submodule ℝ L).map (ad ℝ L E) := by
    have hw : y ∈ (toEnd ℝ L L (hθ.restrictedCoroot h𝔞.le_cartanP μ : L)).eigenspace
        (ν (hθ.restrictedCoroot h𝔞.le_cartanP μ) + 2) := by
      rw [End.mem_eigenspace_iff, toEnd_apply_apply, mem_restrictedRootSpace.mp hy,
        LinearMap.add_apply, hθ.apply_restrictedCoroot h𝔞.le_cartanP hμ]
    rw [← t.map_toEnd_e_eigenspace fun n hn ↦ by
      have : (0 : ℝ) ≤ n := n.cast_nonneg
      linarith] at hw
    exact map_mono le_top hw
  -- Only the component of `x` in `𝔤_ν` contributes to `y`.
  rw [← hθ.iSup_restrictedRootSpace_eq_top h𝔞.le_cartanP fun _ hx _ hy ↦ h𝔞.lie_eq_zero hx hy,
    Submodule.map_iSup] at hy'
  have hind : iSupIndep fun ξ : Dual ℝ 𝔞 ↦ 𝔞.restrictedRootSpace (ξ + μ) :=
    iSupIndep_restrictedRootSpace.comp (add_left_injective μ)
  exact (hind.iSup_inf_eq_of_le hle ν).le ⟨hy', hy⟩

include hθ h𝔞 in
/-- **`[𝔤_0, E] = 𝔤_μ`** for a nonzero `E ∈ 𝔤_μ`, `μ ≠ 0`. -/
theorem map_ad_restrictedRootSpace_zero (hμ : μ ≠ 0) (hE : E ∈ 𝔞.restrictedRootSpace μ)
    (hE0 : E ≠ 0) : (𝔞.restrictedRootSpace 0).map (ad ℝ L E) = 𝔞.restrictedRootSpace μ := by
  simpa using hθ.map_ad_restrictedRootSpace h𝔞 (ν := 0) hμ hE hE0 (by simp)

/-- **`ad E` is injective on `𝔤_ν`** for a nonzero `E ∈ 𝔤_μ`, `μ ≠ 0`, when `ν(H'_μ) < 0`. -/
theorem disjoint_ker_ad_restrictedRootSpace (hμ : μ ≠ 0) (hE : E ∈ 𝔞.restrictedRootSpace μ)
    (hE0 : E ≠ 0) (hν : ν (hθ.restrictedCoroot h𝔞.le_cartanP μ) < 0) :
    Disjoint (LinearMap.ker (ad ℝ L E)) (𝔞.restrictedRootSpace ν) := by
  have := hθ.finiteDimensional
  obtain ⟨F, -, t⟩ := hθ.exists_isSl2Triple_restrictedCoroot h𝔞 hμ hE hE0
  refine (t.disjoint_ker_toEnd_e_eigenspace (K := ℝ) (M := L) fun n hn ↦
    (hν.trans_le n.cast_nonneg).ne hn).mono_right fun x hx ↦ ?_
  rw [End.mem_eigenspace_iff, toEnd_apply_apply, mem_restrictedRootSpace.mp hx]

include hθ h𝔞 in
/-- **The bracket of restricted root spaces does not vanish.** For a nonzero `E ∈ 𝔤_μ`, `μ ≠ 0`, if
`𝔤_ν` and `𝔤_{ν + μ}` are nonzero then `[E, 𝔤_ν] ≠ 0`. -/
theorem map_ad_restrictedRootSpace_ne_bot (hμ : μ ≠ 0) (hE : E ∈ 𝔞.restrictedRootSpace μ)
    (hE0 : E ≠ 0) (hν : 𝔞.restrictedRootSpace ν ≠ ⊥)
    (hadd : 𝔞.restrictedRootSpace (ν + μ) ≠ ⊥) :
    (𝔞.restrictedRootSpace ν).map (ad ℝ L E) ≠ ⊥ := by
  rcases lt_or_ge (ν (hθ.restrictedCoroot h𝔞.le_cartanP μ)) 0 with h | h
  · rw [Ne, ← LinearMap.le_ker_iff_map]
    exact fun hle ↦ hν ((hθ.disjoint_ker_ad_restrictedRootSpace h𝔞 hμ hE hE0 h).eq_bot_of_ge hle)
  · rwa [hθ.map_ad_restrictedRootSpace h𝔞 hμ hE hE0 (by linarith)]

/-! ### Subalgebras containing the centralizer of `𝔞` -/

variable {𝔰 : LieSubalgebra ℝ L}

include hθ h𝔞

/-- A subalgebra containing `𝔤_0` and a nonzero element of `𝔤_μ` contains `𝔤_μ`. -/
theorem restrictedRootSpace_le_of_mem (h0 : 𝔞.restrictedRootSpace 0 ≤ 𝔰.toSubmodule)
    (hE : E ∈ 𝔞.restrictedRootSpace μ) (hE0 : E ≠ 0) (hEs : E ∈ 𝔰) :
    𝔞.restrictedRootSpace μ ≤ 𝔰.toSubmodule := by
  by_cases hμ : μ = 0
  · exact hμ ▸ h0
  rw [← hθ.map_ad_restrictedRootSpace_zero h𝔞 hμ hE hE0]
  exact map_le_iff_le_comap.mpr fun x hx ↦ 𝔰.lie_mem hEs (h0 hx)

/-- **A subalgebra containing the centralizer `𝔤_0` of `𝔞` is the sum of the restricted root spaces
it contains.** -/
theorem toSubmodule_eq_iSup_restrictedRootSpace
    (h0 : 𝔞.restrictedRootSpace 0 ≤ 𝔰.toSubmodule) :
    𝔰.toSubmodule = ⨆ (μ : Dual ℝ 𝔞) (_ : 𝔞.restrictedRootSpace μ ≤ 𝔰.toSubmodule),
      𝔞.restrictedRootSpace μ := by
  have := hθ.finiteDimensional
  have hspan := hθ.iSup_restrictedRootSpace_eq_top h𝔞.le_cartanP
    fun _ hx _ hy ↦ h𝔞.lie_eq_zero hx hy
  refine le_antisymm ?_ (iSup₂_le fun _ h ↦ h)
  obtain ⟨H, hH⟩ := exists_forall_eigenspace_ad_eq_restrictedRootSpace hspan
  have h𝔰 := Submodule.eq_iSup_inf_genEigenspace (p := 𝔰.toSubmodule) (f := ad ℝ L (H : L)) 1
    (fun x hx ↦ 𝔰.lie_mem (h0 (h𝔞.le_restrictedRootSpace_zero H.property)) hx)
    (hθ.iSup_eigenspace_ad_eq_top (h𝔞.le_cartanP H.property))
  refine h𝔰.le.trans (iSup_le fun c ↦ ?_)
  by_cases hbot : 𝔰.toSubmodule ⊓ (ad ℝ L (H : L)).eigenspace c = ⊥
  · exact hbot.le.trans bot_le
  obtain ⟨E, ⟨hEs, hE⟩, hE0⟩ := (Submodule.ne_bot_iff _).mp hbot
  obtain ⟨μ, hμ⟩ := hH c ((Submodule.ne_bot_iff _).mpr ⟨E, hE, hE0⟩)
  rw [hμ] at hE
  exact inf_le_right.trans (hμ.le.trans
    (le_iSup₂_of_le μ (hθ.restrictedRootSpace_le_of_mem h𝔞 h0 hE hE0 hEs) le_rfl))

/-- **The roots of a subalgebra containing `𝔤_0` are closed under addition.** If a subalgebra
contains `𝔤_0` and the restricted root spaces of the restricted roots `μ` and `ν`, then it contains
`𝔤_{μ + ν}`. -/
theorem restrictedRootSpace_add_le (h0 : 𝔞.restrictedRootSpace 0 ≤ 𝔰.toSubmodule)
    (hμ : μ ∈ 𝔞.restrictedRoots) (hν : ν ∈ 𝔞.restrictedRoots)
    (hμs : 𝔞.restrictedRootSpace μ ≤ 𝔰.toSubmodule)
    (hνs : 𝔞.restrictedRootSpace ν ≤ 𝔰.toSubmodule) :
    𝔞.restrictedRootSpace (μ + ν) ≤ 𝔰.toSubmodule := by
  by_cases hadd : 𝔞.restrictedRootSpace (μ + ν) = ⊥
  · exact hadd.le.trans bot_le
  replace hμ := (mem_restrictedRoots.mp hμ).2
  obtain ⟨hν0, hν⟩ := mem_restrictedRoots.mp hν
  obtain ⟨E, hE, hE0⟩ := (Submodule.ne_bot_iff _).mp hν
  obtain ⟨_, ⟨x, hx, rfl⟩, hne⟩ := (Submodule.ne_bot_iff _).mp
    (hθ.map_ad_restrictedRootSpace_ne_bot h𝔞 hν0 hE hE0 hμ hadd)
  refine hθ.restrictedRootSpace_le_of_mem h𝔞 h0 ?_ hne (𝔰.lie_mem (hνs hE) (hμs hx))
  exact add_comm ν μ ▸ lie_mem_restrictedRootSpace hE hx

end LieEquiv.IsCartanInvolution
