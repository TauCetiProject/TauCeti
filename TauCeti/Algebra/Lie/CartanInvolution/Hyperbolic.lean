/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.CartanInvolution.AdjointGroup
public import TauCeti.Algebra.Lie.CartanInvolution.Spectral
import TauCeti.Algebra.Lie.AdjointAction.Basic
import TauCeti.Algebra.Lie.AdjointAction.Eigenspace
import TauCeti.Algebra.Lie.AdjointAction.PositiveTranslation
import TauCeti.Algebra.Lie.CartanInvolution.Conjugacy
import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.Regular
import TauCeti.Algebra.Lie.Derivation.NormedExp.Diagonalizable
import TauCeti.Algebra.Lie.Weights.Eigenvector
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Basic
import TauCeti.LinearAlgebra.Eigenspace.Nonneg

/-!
# Hyperbolic elements and the `-1`-eigenspace of a Cartan involution

Let `θ` be a Cartan involution of a real Lie algebra `𝔤₀`, with `-1`-eigenspace `𝔭`. An element `X`
of `𝔤₀` is *hyperbolic* if `ad X` is diagonalizable over `ℝ`. Every element of `𝔭` is hyperbolic
(`LieEquiv.IsCartanInvolution.iSup_eigenspace_ad_eq_top`). This file proves the converse up to the
adjoint group `Int(𝔤₀)`: every hyperbolic element is carried into `𝔭` by an element of `Int(𝔤₀)`.
The same holds for a whole abelian subspace `𝔟` of hyperbolic elements, that is, for an `ℝ`-split
abelian subspace. The element of `𝔭` obtained is unique up to the group `K_θ` of the elements of
`Int(𝔤₀)` commuting with `θ` (`LieEquiv.adjointFixedSubgroup`): two elements of `𝔭` conjugate under
`Int(𝔤₀)` are conjugate under `K_θ`.

We write hyperbolicity as `⨆ c : ℝ, (ad ℝ L X).eigenspace c = ⊤`.

## Main results

* `LieEquiv.IsCartanInvolution.mem_cartanP_of_lie_apply_eq_zero`: a hyperbolic element commuting
  with its image under `θ` lies in `𝔭`.
* `LieEquiv.IsCartanInvolution.exists_mem_adjointGroup_apply_mem_cartanP`,
  `LieEquiv.IsCartanInvolution.iSup_eigenspace_ad_eq_top_iff_exists_apply_mem_cartanP`: an element
  is hyperbolic exactly when an element of `Int(𝔤₀)` carries it into `𝔭`.
* `LieEquiv.IsCartanInvolution.exists_mem_adjointGroup_map_le_cartanP`: an `ℝ`-split abelian
  subspace is carried into `𝔭` by an element of `Int(𝔤₀)`.
* `LieEquiv.IsCartanInvolution.exists_mem_adjointFixedSubgroup_apply_eq`: elements of `𝔭` conjugate
  under `Int(𝔤₀)` are conjugate under `K_θ`.

## Proof outline

Let `X` be hyperbolic and let `𝔫` be the sum of the eigenspaces of `ad X` of positive eigenvalue.
Every element of `X + 𝔫` is conjugate to `X` (`TauCeti.exists_mem_intLieAlgebra_smul_eq_add`). Take
`X' ∈ X + 𝔫` orthogonal to `𝔫` for the inner product `B_θ(x, y) = -B(x, θ y)`. Then `θ X'` is
orthogonal to `𝔫` for the Killing form `B`, so it is a sum of eigenvectors of nonnegative
eigenvalue, and `[X', θ X'] ∈ 𝔫 ∩ 𝔭`. As `B` vanishes on `𝔫` and is positive definite on `𝔭`, `X'`
commutes with `θ X'`. So `ad X'` and `ad θ X'` are simultaneously diagonalizable. The operator
`ad (X' + θ X')` is then diagonalizable, and it is skew for `B_θ`, so it is zero. As `𝔤₀` has
trivial centre, `X' + θ X' = 0`.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Chapter VI, §§2 and 5, and
  Chapter VII, §2.
* B. Kostant, *On convexity, the Weyl group and the Iwasawa decomposition*, Ann. Sci. École Norm.
  Sup. 6 (1973), §2, for hyperbolic elements.
-/

public section

open LieAlgebra Module

namespace LieEquiv.IsCartanInvolution

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] {θ : L ≃ₗ⁅ℝ⁆ L}

/-- **A hyperbolic element commuting with its image under `θ` lies in `𝔭`.** For a Cartan involution
`θ`, if `ad Y` is diagonalizable over `ℝ` and `[Y, θ Y] = 0`, then `θ Y = -Y`. -/
theorem mem_cartanP_of_lie_apply_eq_zero (hθ : θ.IsCartanInvolution) {Y : L}
    (hY : ⨆ c : ℝ, (ad ℝ L Y).eigenspace c = ⊤) (h : ⁅Y, θ Y⁆ = 0) : Y ∈ θ.cartanP := by
  have := hθ.finiteDimensional
  have := hθ.isKilling
  -- `ad Y` and `ad (θ Y)` are commuting and diagonalizable, so they are jointly diagonalizable.
  let f (b : Bool) : End ℝ L := ad ℝ L (cond b Y (θ Y))
  have htop := TauCeti.iSup_iInf_eigenspace_eq_top_of_iSup_eigenspace_eq_top f
    (fun i j hij ↦ TauCeti.LieAlgebra.commute_ad_of_lie_eq_zero <| by
      match i, j, hij with
      | true, false, _ => exact h
      | false, true, _ => exact (lie_skew _ _).symm.trans (neg_eq_zero.mpr h))
    (fun b ↦ by cases b <;> simpa [f] using hY)
  -- `Z = Y + θ Y ∈ 𝔨` acts on a joint eigenvector by a scalar, and `ad Z` is skew for `B_θ`.
  have hZ : Y + θ Y ∈ θ.toLieHom.fixedSubalgebra := θ.add_apply_mem_fixedSubalgebra hθ.involutive Y
  have hle : ⨆ χ : Bool → ℝ, ⨅ b, (f b).eigenspace (χ b) ≤ LinearMap.ker (ad ℝ L (Y + θ Y)) := by
    refine iSup_le fun χ x hx ↦ ?_
    rw [Submodule.mem_iInf] at hx
    have h₁ : ⁅Y, x⁆ = χ true • x := by simpa [f] using hx true
    have h₂ : ⁅θ Y, x⁆ = χ false • x := by simpa [f] using hx false
    have hx' : ⁅Y + θ Y, x⁆ = (χ true + χ false) • x := by rw [add_lie, h₁, h₂, add_smul]
    have hskew := (LinearMap.mem_skewAdjointSubmodule _).mp
      (ad_mem_skewAdjointSubmodule_twistedKillingForm hZ) x x
    rw [LinearMap.mem_ker, ad_apply, hx']
    simp only [Pi.neg_apply, ad_apply, hx', map_neg, map_smul, LinearMap.smul_apply,
      smul_eq_mul] at hskew
    rcases eq_or_ne x 0 with rfl | hx0
    · rw [smul_zero]
    · have hpos : 0 < θ.twistedKillingForm x x := hθ.posDef_twistedKillingForm x hx0
      rw [show χ true + χ false = 0 by nlinarith, zero_smul]
  have hZ0 : Y + θ Y ∈ center ℝ L := (LieModule.mem_maxTrivSubmodule ℝ L L _).mpr fun x ↦ by
    rw [← lie_skew, neg_eq_zero, ← ad_apply ℝ, ← LinearMap.mem_ker]
    exact hle (htop ▸ Submodule.mem_top)
  rw [center_eq_bot, LieSubmodule.mem_bot] at hZ0
  exact mem_cartanP.mpr (eq_neg_of_add_eq_zero_right hZ0)

/-- For `u` a sum of eigenvectors of `ad X` of positive eigenvalue and `z` a sum of eigenvectors of
nonnegative eigenvalue, `[X + u, z]` is a sum of eigenvectors of positive eigenvalue. -/
private theorem lie_add_mem_iSup_pos_eigenspace_ad {X u z : L}
    (hu : u ∈ ⨆ (c : ℝ) (_ : 0 < c), (ad ℝ L X).eigenspace c)
    (hz : z ∈ (ad ℝ L X).nonnegEigenspaces) :
    ⁅X + u, z⁆ ∈ ⨆ (c : ℝ) (_ : 0 < c), (ad ℝ L X).eigenspace c := by
  set 𝔫 : Submodule ℝ L := ⨆ (c : ℝ) (_ : 0 < c), (ad ℝ L X).eigenspace c
  have h𝔫 {c : ℝ} (hc : 0 < c) : (ad ℝ L X).eigenspace c ≤ 𝔫 :=
    le_iSup₂_of_le (f := fun (c : ℝ) (_ : 0 < c) ↦ (ad ℝ L X).eigenspace c) c hc le_rfl
  rw [← ad_apply ℝ, ← Submodule.mem_comap]
  refine (End.nonnegEigenspaces_le_iff.mpr fun c hc z hz ↦ ?_ : _ ≤ 𝔫.comap (ad ℝ L (X + u))) hz
  rw [Submodule.mem_comap, ad_apply, add_lie]
  refine add_mem ?_ ?_
  · rw [← ad_apply ℝ, End.mem_eigenspace_iff.mp hz]
    rcases hc.eq_or_lt with rfl | hc
    · simp
    · exact 𝔫.smul_mem _ (h𝔫 hc hz)
  · rw [← lie_skew, ← ad_apply ℝ]
    refine neg_mem ((iSup₂_le fun a ha v hv ↦ ?_ : _ ≤ 𝔫.comap (ad ℝ L z)) hu)
    rw [Submodule.mem_comap, ad_apply]
    rw [ad_eq_toEnd] at hv
    refine h𝔫 (add_pos_of_nonneg_of_pos hc ha) ?_
    rw [ad_eq_toEnd]
    exact TauCeti.lie_mem_eigenspace_toEnd_add hz hv

/-- **Every hyperbolic element is conjugate into `𝔭`.** For a Cartan involution `θ` and an element
`X` with `ad X` diagonalizable over `ℝ`, some element of the adjoint group carries `X` into the
`-1`-eigenspace `𝔭` of `θ`. -/
theorem exists_mem_adjointGroup_apply_mem_cartanP [FiniteDimensional ℝ L]
    (hθ : θ.IsCartanInvolution) {X : L} (hX : ⨆ c : ℝ, (ad ℝ L X).eigenspace c = ⊤) :
    ∃ φ ∈ adjointGroup ℝ L, φ X ∈ θ.cartanP := by
  have := hθ.isKilling
  let _ : LieAlgebra ℚ L := TauCeti.ratLieAlgebra ℝ L
  set 𝔫 : Submodule ℝ L := ⨆ (c : ℝ) (_ : 0 < c), (ad ℝ L X).eigenspace c
  have h𝔫 {c : ℝ} (hc : 0 < c) : (ad ℝ L X).eigenspace c ≤ 𝔫 :=
    le_iSup₂_of_le (f := fun (c : ℝ) (_ : 0 < c) ↦ (ad ℝ L X).eigenspace c) c hc le_rfl
  have h𝔫𝔫 {v w : L} (hv : v ∈ 𝔫) (hw : w ∈ 𝔫) : killingForm ℝ L v w = 0 := by
    refine (iSup₂_le fun d hd w hw ↦ ?_ : _ ≤ LinearMap.ker (killingForm ℝ L v)) hw
    rw [LinearMap.mem_ker, LieModule.traceForm_comm]
    exact (iSup₂_le fun c hc v hv ↦ LinearMap.mem_ker.mpr
      (killingForm_eq_zero_of_mem_eigenspace_ad (add_pos hd hc).ne' hw hv) :
        _ ≤ LinearMap.ker (killingForm ℝ L w)) hv
  -- Write `X = u + X'` with `u ∈ 𝔫` and `X'` orthogonal to `𝔫` for `B_θ`.
  obtain ⟨u, hu, X', hX', huX⟩ := Submodule.mem_sup.mp <|
    (LinearMap.BilinForm.isCompl_orthogonal_of_anisotropic (W := 𝔫)
      hθ.isSymm_twistedKillingForm.isRefl
      hθ.posDef_twistedKillingForm.anisotropic).sup_eq_top ▸ Submodule.mem_top (x := X)
  -- `X' = X - u` is conjugate to `X`, and `θ X'` is orthogonal to `𝔫` for the Killing form.
  have hX'' : X' = X + -u := by rw [← huX, add_neg_cancel_comm]
  obtain ⟨g, hg, hgX⟩ := TauCeti.exists_mem_intLieAlgebra_smul_eq_add (neg_mem hu)
  refine ⟨_, intLieAlgebraLieEquiv_mem_adjointGroup ⟨g, hg⟩,
    hθ.mem_cartanP_of_lie_apply_eq_zero ((iSup_eigenspace_ad_apply_eq_top_iff _).mpr hX) ?_⟩
  rw [TauCeti.intLieAlgebraLieEquiv_apply, hgX, ← hX'']
  have hθX' : θ X' ∈ (ad ℝ L X).nonnegEigenspaces :=
    mem_nonnegEigenspaces_ad_of_forall_killingForm_eq_zero hX fun c hc v hv ↦ by
      simpa using hX' v (h𝔫 hc hv)
  -- `[X', θ X']` lies in `𝔫`, on which the Killing form vanishes, and in `𝔭`, on which it is
  -- positive definite.
  have hmem : ⁅X', θ X'⁆ ∈ 𝔫 := by
    nth_rw 1 [hX'']
    exact lie_add_mem_iSup_pos_eigenspace_ad (neg_mem hu) hθX'
  have h𝔭 : ⁅X', θ X'⁆ ∈ θ.cartanP := by
    rw [mem_cartanP, map_lie, hθ.involutive, lie_skew]
  exact (hθ.killingForm_apply_self_eq_zero_iff_of_mem_cartanP h𝔭).mp (h𝔫𝔫 hmem hmem)

/-- **The hyperbolic elements are the conjugates of the elements of `𝔭`.** For a Cartan involution
`θ`, `ad X` is diagonalizable over `ℝ` exactly when some element of the adjoint group carries `X`
into the `-1`-eigenspace `𝔭` of `θ`. -/
theorem iSup_eigenspace_ad_eq_top_iff_exists_apply_mem_cartanP [FiniteDimensional ℝ L]
    (hθ : θ.IsCartanInvolution) {X : L} :
    ⨆ c : ℝ, (ad ℝ L X).eigenspace c = ⊤ ↔ ∃ φ ∈ adjointGroup ℝ L, φ X ∈ θ.cartanP :=
  ⟨hθ.exists_mem_adjointGroup_apply_mem_cartanP, fun ⟨φ, _, hφ⟩ ↦
    (iSup_eigenspace_ad_apply_eq_top_iff φ).mp (hθ.iSup_eigenspace_ad_eq_top hφ)⟩

/-- **An `ℝ`-split abelian subspace is conjugate into `𝔭`.** For a Cartan involution `θ` and an
abelian subspace `𝔟` all of whose elements `H` have `ad H` diagonalizable over `ℝ`, some element of
the adjoint group carries `𝔟` into the `-1`-eigenspace `𝔭` of `θ`. -/
theorem exists_mem_adjointGroup_map_le_cartanP [FiniteDimensional ℝ L]
    (hθ : θ.IsCartanInvolution) {𝔟 : Submodule ℝ L} (hab : ∀ x ∈ 𝔟, ∀ y ∈ 𝔟, ⁅x, y⁆ = 0)
    (hdiag : ∀ H ∈ 𝔟, ⨆ c : ℝ, (ad ℝ L H).eigenspace c = ⊤) :
    ∃ φ ∈ adjointGroup ℝ L, 𝔟.map (φ.toLinearEquiv : L →ₗ[ℝ] L) ≤ θ.cartanP := by
  -- Conjugate into `𝔭` a regular `H ∈ 𝔟`, whose centralizer is that of `𝔟`.
  obtain ⟨H, hH⟩ := 𝔟.exists_forall_restrictedRoots_apply_ne_zero
  have hker := Submodule.ker_ad_eq_restrictedRootSpace_zero
    (Submodule.iSup_restrictedRootSpace_eq_top_of_iSup_eigenspace_eq_top hab hdiag) hH
  obtain ⟨φ, hφ, hφH⟩ := hθ.exists_mem_adjointGroup_apply_mem_cartanP (hdiag H H.property)
  refine ⟨φ, hφ, Submodule.map_le_iff_le_comap.mpr fun Y hY ↦ ?_⟩
  refine hθ.mem_cartanP_of_lie_apply_eq_zero
    ((iSup_eigenspace_ad_apply_eq_top_iff φ).mpr (hdiag Y hY)) ?_
  -- `φ⁻¹ θ φ Y` commutes with `H`, so with `Y`.
  have hW : φ.symm (θ (φ Y)) ∈ 𝔟.restrictedRootSpace 0 := by
    rw [← hker, LinearMap.mem_ker, ad_apply]
    refine φ.injective ?_
    have h := congrArg θ (congrArg φ (hab H H.property Y hY))
    rw [map_lie, map_lie, mem_cartanP.mp hφH, neg_lie, map_zero, map_zero, neg_eq_zero] at h
    simpa using h
  have h := congrArg φ (Submodule.mem_restrictedRootSpace_zero.mp hW ⟨Y, hY⟩)
  rwa [map_lie, apply_symm_apply, map_zero] at h

/-- **Elements of `𝔭` conjugate under `Int(𝔤₀)` are conjugate under `K_θ`.** Let `θ` be a Cartan
involution, `X` an element of its `-1`-eigenspace `𝔭`, and `φ` an element of the adjoint group with
`φ X ∈ 𝔭`. Then `φ X = k X` for some `k` in the adjoint group commuting with `θ`. -/
theorem exists_mem_adjointFixedSubgroup_apply_eq [FiniteDimensional ℝ L]
    (hθ : θ.IsCartanInvolution) {X : L} (hX : X ∈ θ.cartanP) {φ : L ≃ₗ⁅ℝ⁆ L}
    (hφ : φ ∈ adjointGroup ℝ L) (hφX : φ X ∈ θ.cartanP) :
    ∃ k ∈ θ.adjointFixedSubgroup, k X = φ X := by
  -- Compare `θ` with the Cartan involution `φ⁻¹ θ φ`.
  obtain ⟨Z, hZ, hconj⟩ := hθ.exists_conj_normedExp_ad_eq (hθ.conj φ.symm)
  set e := (LieDerivation.ad ℝ L Z).normedExp
  have heZ : θ.conj e = e.symm := by simp [e, mem_cartanP.mp hZ]
  -- Both involutions negate `X`, so `e X = e⁻¹ X`, and `Z` commutes with `X`.
  have heX : e X = e.symm X := by
    have h1 : e (θ (e.symm X)) = -X := by
      simpa [mem_cartanP.mp hφX] using DFunLike.congr_fun hconj X
    have h2 : θ X = e.symm (θ (e.symm X)) := by
      simpa using DFunLike.congr_fun heZ (θ (e.symm X))
    rw [← e.apply_symm_apply (θ (e.symm X)), ← h2, mem_cartanP.mp hX, map_neg, map_neg,
      neg_inj] at h1
    exact e.injective (h1.trans (e.apply_symm_apply X).symm)
  have hZX : ⁅Z, X⁆ = 0 := by
    simpa using (LieDerivation.normedExp_apply_eq_symm_normedExp_apply_iff
      (by simpa only [LieDerivation.coe_ad_apply_eq_ad_apply]
        using hθ.iSup_eigenspace_ad_eq_top hZ)).mp heX
  have heX' : e X = X := LieDerivation.normedExp_apply_of_apply_eq_zero _ (by simpa using hZX)
  have hφe : (φ * e).conj θ = θ := by rw [mul_conj, hconj]; exact φ.symm.symm_conj_conj θ
  refine ⟨φ * e, mem_adjointFixedSubgroup.mpr
    ⟨mul_mem hφ (normedExp_ad_mem_adjointGroup Z), ?_⟩, by simp [heX']⟩
  rw [conj_eq_mul_mul_inv, mul_inv_eq_iff_eq_mul] at hφe ⊢
  exact hφe.symm

end LieEquiv.IsCartanInvolution
