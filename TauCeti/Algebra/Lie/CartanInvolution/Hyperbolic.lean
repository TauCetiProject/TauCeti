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
import TauCeti.Algebra.Lie.InvariantForm.Basic
import TauCeti.Algebra.Lie.Weights.Eigenvector
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.Eigenspace.AdjointPair
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Adjoint
import TauCeti.LinearAlgebra.SesquilinearForm.AdjointPair
import TauCeti.LinearAlgebra.Submodule.EqOn

/-!
# Hyperbolic elements and the `-1`-eigenspace of a Cartan involution

Let `θ` be a Cartan involution of a real Lie algebra `𝔤₀`, with `-1`-eigenspace `𝔭`. An element `X`
of `𝔤₀` is *hyperbolic* if `ad X` is diagonalizable over `ℝ`. Every element of `𝔭` is hyperbolic
(`LieEquiv.IsCartanInvolution.iSup_eigenspace_ad_eq_top`). This file proves the converse up to the
adjoint group `Int(𝔤₀)`: every hyperbolic element is carried into `𝔭` by an element of `Int(𝔤₀)`.
The same holds for a whole abelian subspace `𝔟` of hyperbolic elements, that is, for an `ℝ`-split
abelian subspace. The element of `𝔭` obtained is unique up to the group `K_θ` of the elements of
`Int(𝔤₀)` commuting with `θ` (`LieEquiv.adjointFixedSubgroup`): two elements of `𝔭` conjugate under
`Int(𝔤₀)` are conjugate under `K_θ`, and so are two subspaces of `𝔭`.

We write hyperbolicity as `⨆ c : ℝ, (ad ℝ L X).eigenspace c = ⊤`.

## Main results

* `LieEquiv.IsCartanInvolution.mem_cartanP_of_lie_apply_eq_zero`: a hyperbolic element commuting
  with its image under `θ` lies in `𝔭`.
* `LieEquiv.IsCartanInvolution.exists_mem_adjointGroup_apply_mem_cartanP`,
  `LieEquiv.IsCartanInvolution.iSup_eigenspace_ad_eq_top_iff_exists_apply_mem_cartanP`: an element
  is hyperbolic exactly when an element of `Int(𝔤₀)` carries it into `𝔭`.
* `LieEquiv.IsCartanInvolution.exists_mem_adjointGroup_map_le_cartanP`: an `ℝ`-split abelian
  subspace is carried into `𝔭` by an element of `Int(𝔤₀)`.
* `LieEquiv.IsCartanInvolution.exists_mem_adjointFixedSubgroup_forall_apply_eq`: for every
  `φ ∈ Int(𝔤₀)`, some `k ∈ K_θ` agrees with `φ` on all `X ∈ 𝔭` with `φ X ∈ 𝔭`. So elements of `𝔭`
  conjugate under `Int(𝔤₀)` are conjugate under `K_θ`.

## Proof outline

Let `X` be hyperbolic and let `𝔫` be the sum of the eigenspaces of `ad X` of positive eigenvalue.
Every element of `X + 𝔫` is conjugate to `X` (`TauCeti.exists_mem_intLieAlgebra_smul_eq_add`). Take
`X' ∈ X + 𝔫` orthogonal to `𝔫` for the inner product `B_θ(x, y) = -B(x, θ y)`. Then `θ X'` is
orthogonal to `𝔫` for the Killing form `B`, so it is a sum of eigenvectors of nonnegative
eigenvalue, and `[X', θ X'] ∈ 𝔫 ∩ 𝔭`. As `B` vanishes on `𝔫` and is positive definite on `𝔭`, `X'`
commutes with `θ X'`. So `ad X'` commutes with its adjoint `ad (-θ X')` for `B_θ`, and therefore
every eigenvector of `ad X'` is an eigenvector of `ad (-θ X')` with the same eigenvalue. The
eigenvectors of `ad X'` span `𝔤₀`, so the two operators are equal. As `𝔤₀` has trivial centre,
`-θ X' = X'`.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Chapter VI, §§2 and 5, and
  Chapter VII, §2.
* B. Kostant, *On convexity, the Weyl group and the Iwasawa decomposition*, Ann. Sci. École Norm.
  Sup. 6 (1973), §2, for hyperbolic elements.
-/

public section

open LieAlgebra Module

namespace LieEquiv.IsCartanInvolution

/-- **A hyperbolic element commuting with its image under `θ` lies in `𝔭`.** For a Cartan involution
`θ` of a Lie algebra over a field with a linear order, if `ad Y` is diagonalizable and
`[Y, θ Y] = 0`, then `θ Y = -Y`. -/
theorem mem_cartanP_of_lie_apply_eq_zero {K L : Type*} [Field K] [LinearOrder K]
    [LieRing L] [LieAlgebra K L] {θ : L ≃ₗ⁅K⁆ L} (hθ : θ.IsCartanInvolution) {Y : L}
    (hY : ⨆ c : K, (ad K L Y).eigenspace c = ⊤) (h : ⁅Y, θ Y⁆ = 0) : Y ∈ θ.cartanP := by
  have := hθ.finiteDimensional
  have := hθ.isKilling
  -- `B_θ` as a sesquilinear form for the trivial star structure on `K`.
  let _ : StarRing K := starRingOfComm
  let B : L →ₗ⋆[K] L →ₗ[K] K := LinearMap.mk₂'ₛₗ _ _ (fun x y ↦ θ.twistedKillingForm x y)
    (by simp [-twistedKillingForm_apply])
    (by simp [-twistedKillingForm_apply, starRingEnd_apply, star_id_of_comm])
    (by simp [-twistedKillingForm_apply]) (by simp [-twistedKillingForm_apply])
  have hB (x y : L) : B x y = θ.twistedKillingForm x y := LinearMap.mk₂'ₛₗ_apply ..
  -- `ad (-θ Y)` is the adjoint of `ad Y` and commutes with it, so it has the same eigenvectors.
  have hcomm : Commute (ad K L (-θ Y)) (ad K L Y) :=
    TauCeti.LieAlgebra.commute_ad_of_lie_eq_zero (by rw [neg_lie, lie_skew, h])
  have had : ad K L (-θ Y) = ad K L Y := Submodule.hom_ext_of_iSup_eq_top hY fun c x hx ↦ by
    rw [End.mem_eigenspace_iff.mp hx]
    simpa only [star_id_of_comm] using
      End.apply_eq_star_smul_of_mem_maxGenEigenspace_of_adjoint (B := B)
        (fun y hy ↦ hθ.posDef_twistedKillingForm.anisotropic y <| by
          rwa [LinearMap.BilinMap.toQuadraticMap_apply, ← hB])
        (fun y z ↦ by
          rw [hB, hB, ad_apply, ad_apply, θ.twistedKillingForm_lie_apply hθ.involutive, map_neg,
            hθ.involutive, neg_neg])
        hcomm (End.eigenspace_le_maxGenEigenspace hx)
  rw [ad_eq_toEnd, LieModule.toEnd_eq_iff] at had
  exact mem_cartanP.mpr (neg_eq_iff_eq_neg.mp had)

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] {θ : L ≃ₗ⁅ℝ⁆ L}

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
  have hskew : (killingForm ℝ L).IsSkewAdjoint (ad ℝ L X) :=
    (LieModule.traceForm_lieInvariant ℝ L L).isSkewAdjoint_toEnd X
  have h𝔫𝔫 {v w : L} (hv : v ∈ 𝔫) (hw : w ∈ 𝔫) : killingForm ℝ L v w = 0 := by
    refine LinearMap.mem_ker.mp
      ((iSup₂_le fun d hd w hw ↦ ?_ : _ ≤ LinearMap.ker (killingForm ℝ L v)) hw)
    rw [LinearMap.mem_ker, LieModule.traceForm_comm]
    exact LinearMap.mem_ker.mp ((iSup₂_le fun c hc v hv ↦ LinearMap.mem_ker.mpr
      (hskew.apply_eq_zero_of_mem_genEigenspace (.of_ne_zero (add_pos hd hc).ne') hw hv) :
        _ ≤ LinearMap.ker (killingForm ℝ L w)) hv)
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
    hskew.mem_nonnegEigenspaces_of_forall_apply_eq_zero
      (IsKilling.killingForm_nondegenerate ℝ L).2 hX fun c hc v hv ↦ by
      simpa using LinearMap.BilinForm.mem_orthogonal_iff.mp hX' v (h𝔫 hc hv)
  -- `[X', θ X']` lies in `𝔫`, on which the Killing form vanishes, and in `𝔭`, on which it is
  -- positive definite.
  have hmem : ⁅X', θ X'⁆ ∈ 𝔫 := by
    nth_rw 1 [hX'']
    have h := TauCeti.lie_mem_iSup_lt_eigenspace_toEnd (m := u) hθX' (by rwa [← ad_eq_toEnd])
    rw [← ad_eq_toEnd] at h
    rw [add_lie, neg_lie, lie_skew, ← ad_apply ℝ]
    exact add_mem (End.apply_mem_iSup_pos_eigenspace hθX') h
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
  rw [Submodule.mem_comap, LinearEquiv.coe_toLinearMap, coe_toLinearEquiv]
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
involution with `-1`-eigenspace `𝔭`, and `φ` an element of the adjoint group. Some `k` in the
adjoint group commuting with `θ` agrees with `φ` on every `X ∈ 𝔭` with `φ X ∈ 𝔭`. In particular, if
`φ` carries a subspace of `𝔭` into `𝔭`, then `k` and `φ` agree on it. -/
theorem exists_mem_adjointFixedSubgroup_forall_apply_eq [FiniteDimensional ℝ L]
    (hθ : θ.IsCartanInvolution) {φ : L ≃ₗ⁅ℝ⁆ L} (hφ : φ ∈ adjointGroup ℝ L) :
    ∃ k ∈ θ.adjointFixedSubgroup, ∀ X ∈ θ.cartanP, φ X ∈ θ.cartanP → k X = φ X := by
  -- Compare `θ` with the Cartan involution `φ⁻¹ θ φ`.
  obtain ⟨Z, hZ, hconj⟩ := hθ.exists_conj_normedExp_ad_eq (hθ.conj φ.symm)
  set e := (LieDerivation.ad ℝ L Z).normedExp
  have heZ : θ.conj e = e.symm := by simp [e, mem_cartanP.mp hZ]
  have hφe : (φ * e).conj θ = θ := by
    rw [mul_conj, hconj]
    simpa only [symm_symm] using φ.symm.symm_conj_conj θ
  refine ⟨φ * e, mem_adjointFixedSubgroup.mpr
    ⟨mul_mem hφ (normedExp_ad_mem_adjointGroup Z), ?_⟩, fun X hX hφX ↦ ?_⟩
  · rw [conj_eq_mul_mul_inv, mul_inv_eq_iff_eq_mul] at hφe ⊢
    exact hφe.symm
  -- Both involutions negate `X`, so `e X = e⁻¹ X`, and `Z` commutes with `X`.
  have heX : e X = e.symm X := by
    have h1 : e (θ (e.symm X)) = -X := by
      simpa [mem_cartanP.mp hφX] using DFunLike.congr_fun hconj X
    have h2 : e (θ X) = θ (e.symm X) := (e.eq_symm_apply).mp <| by
      simpa using DFunLike.congr_fun heZ (θ (e.symm X))
    exact e.eq_symm_apply.mpr (by simpa [← h2, mem_cartanP.mp hX] using h1)
  have hZX : ⁅Z, X⁆ = 0 := by
    simpa using (LieDerivation.normedExp_apply_eq_symm_normedExp_apply_iff
      (by simpa only [LieDerivation.coe_ad_apply_eq_ad_apply]
        using hθ.iSup_eigenspace_ad_eq_top hZ)).mp heX
  have heX' : e X = X := LieDerivation.normedExp_apply_of_apply_eq_zero _ (by simpa using hZX)
  simp [heX']

end LieEquiv.IsCartanInvolution
