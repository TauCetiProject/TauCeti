/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Symplectic.DiagonalTorus.Siegel.Base
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.IsotropicFlag.Basic

/-!
# Kostant's representatives for the Siegel parabolic

The standard representation of `Sp_{2m}` has the weights `e₀, …, e_{m-1}, -e_{m-1}, …, -e₀` of
the diagonal torus, in this order on its basis `v₀, …, v_{2m-1}`
(`TauCeti.Symplectic.siegelWeight`); `v_k` and `v_{2m-1-k}` have opposite weights. The Weyl group
permutes these weights, and so acts on the indices `0, …, 2m - 1`
(`TauCeti.Symplectic.siegelWeylPerm`): faithfully, and with image the permutations commuting with
`k ↦ 2m - 1 - k`. The Weyl group `W_M ≅ S_m` of the Siegel Levi `GL_m` is the stabilizer of the
indices `0, …, m - 1`.

Indices start at `0`: the index `k` here is `k + 1` in the numbering `1, …, 2m` of Boxer and
Pilloni, so that, for instance, their `w⁻¹(m + 1), …, w⁻¹(2m)` are `w⁻¹(m), …, w⁻¹(2m - 1)` here.

For the Siegel base `TauCeti.Symplectic.siegelRootBase` of Boxer and Pilloni, Kostant's
representatives of the cosets `W_M w` are the `w` with `w⁻¹` minimal in `w⁻¹ W_M`. They are
exactly the `w` for which `w⁻¹(m), …, w⁻¹(2m - 1)` increase in the cyclic order
`m ≺ m + 1 ≺ ⋯ ≺ 2m - 1 ≺ 0 ≺ 1 ≺ ⋯ ≺ m - 1` (`TauCeti.Symplectic.siegelCyclicRank`), not in the
numeric order, and there are `2^m` of them. The Weyl group has `2^m m!` elements
(`TauCeti.Symplectic.card_weylGroup_diagonalRootDatum`), and the Weyl group of the Siegel Levi
`m!`.

## Main definitions

* `TauCeti.Symplectic.siegelWeight`: the weights of the standard representation, in order; they
  are the signed basis characters `TauCeti.Symplectic.signedCharacter`, relabelled.
* `TauCeti.Symplectic.siegelWeylPerm`: the Weyl group as permutations of `0, …, 2m - 1`.
* `TauCeti.Symplectic.siegelCyclicRank`: the position of an index in the cyclic order.

## Main results

* `TauCeti.Symplectic.siegelWeight_siegelWeylPerm`: `siegelWeylPerm` is the action on weights.
* `TauCeti.Symplectic.siegelWeylPerm_diagonalNormalizerQuotientMulEquivWeylGroup_flagOrder`: read
  in the self-dual order `TauCeti.GLSymplecticFin.IsotropicFlag.flagOrder` of the coordinates,
  `siegelWeylPerm` permutes the indices as the normalizer of the diagonal torus permutes the
  coordinate lines.
* `TauCeti.Symplectic.siegelWeylPerm_injective` and
  `TauCeti.Symplectic.mem_range_siegelWeylPerm_iff`: the Weyl group is the group of permutations
  commuting with `k ↦ 2m - 1 - k`.
* `TauCeti.Symplectic.mem_parabolic_siegelLeviSet_iff`: the Weyl group of the Siegel Levi is the
  stabilizer of `0, …, m - 1`.
* `TauCeti.Symplectic.isMinimalCosetRep_inv_siegelLeviSet_iff`: the cyclic order criterion.
* `TauCeti.Symplectic.natCard_parabolic_siegelLeviSet` and
  `TauCeti.Symplectic.natCard_isMinimalCosetRep_inv_siegelLeviSet`: the counts `m!` and `2^m`.
* The genus one and genus two cases, such as
  `TauCeti.Symplectic.image_siegelWeylPerm_two_pair_isMinimalCosetRep`.

## References

* G. Boxer and V. Pilloni, *Higher Hida theory for Siegel modular forms*, §3.1, p. 34; the
  cyclic order is the one that matches their sign conventions.
-/

public section

namespace TauCeti.Symplectic

open GLSymplecticFin RootPairing

universe u

variable {m : ℕ}

noncomputable section

/-! ### The weights of the standard representation -/

/-- The labelling of the indices `0, …, 2m - 1` by `Fin m × Bool`: `(a, false)` is `a` and
`(a, true)` is `2m - 1 - a`. -/
private def siegelCoordEquiv (m : ℕ) : Fin m × Bool ≃ Fin (m + m) :=
  (Equiv.prodComm _ _).trans <| (Equiv.boolProdEquivSum _).trans <|
    (Equiv.sumCongr (Equiv.refl _) Fin.revPerm).trans finSumFinEquiv

@[simp]
private theorem siegelCoordEquiv_false (a : Fin m) :
    siegelCoordEquiv m (a, false) = Fin.castAdd m a := by
  simp [siegelCoordEquiv]

@[simp]
private theorem siegelCoordEquiv_true (a : Fin m) :
    siegelCoordEquiv m (a, true) = a.rev.addNat m := by
  simp [siegelCoordEquiv]

private theorem rev_siegelCoordEquiv (x : Fin m × Bool) :
    (siegelCoordEquiv m x).rev = siegelCoordEquiv m (x.1, !x.2) := by
  obtain ⟨a, _ | _⟩ := x <;> ext <;> simp [Fin.val_rev] <;> omega

private theorem siegelCoordEquiv_lt_iff (x : Fin m × Bool) :
    (siegelCoordEquiv m x : ℕ) < m ↔ x.2 = false := by
  obtain ⟨a, _ | _⟩ := x <;> simp

/-- The weights `e₀, …, e_{m-1}, -e_{m-1}, …, -e₀` of the standard representation, in order: the
signed basis character of the label of each index. -/
def siegelWeight (m : ℕ) (k : Fin (m + m)) : ULift.{u} (Fin m) →₀ ℤ :=
  signedCharacter ((siegelCoordEquiv m).symm k)

private theorem siegelWeight_siegelCoordEquiv (x : Fin m × Bool) :
    siegelWeight.{u} m (siegelCoordEquiv m x) = signedCharacter x := by
  rw [siegelWeight, Equiv.symm_apply_apply]

/-- The weight of the index `a < m` is `eₐ`. -/
@[simp]
theorem siegelWeight_castAdd (a : Fin m) :
    siegelWeight.{u} m (Fin.castAdd m a) = Finsupp.single (ULift.up a) 1 := by
  rw [← siegelCoordEquiv_false, siegelWeight_siegelCoordEquiv]
  ext ⟨b⟩
  simp [signedCharacter_apply, Finsupp.single_apply, eq_comm]

/-- The indices `k` and `2m - 1 - k` carry opposite weights. -/
theorem siegelWeight_rev (k : Fin (m + m)) :
    siegelWeight.{u} m k.rev = -siegelWeight.{u} m k := by
  obtain ⟨x, rfl⟩ := (siegelCoordEquiv m).surjective k
  rw [rev_siegelCoordEquiv, siegelWeight_siegelCoordEquiv, siegelWeight_siegelCoordEquiv,
    signedCharacter_not]

/-- The weight of the index `m + a` is `-e_{m-1-a}`. -/
@[simp]
theorem siegelWeight_addNat (a : Fin m) :
    siegelWeight.{u} m (a.addNat m) = -Finsupp.single (ULift.up a.rev) 1 := by
  have h : a.addNat m = (Fin.castAdd m a.rev).rev := by rw [Fin.rev_castAdd, Fin.rev_rev]
  rw [h, siegelWeight_rev, siegelWeight_castAdd]

/-- Distinct indices carry distinct weights. -/
theorem siegelWeight_injective : Function.Injective (siegelWeight.{u} m) :=
  signedCharacter_injective.comp (siegelCoordEquiv m).symm.injective

/-- The weight of a coordinate line in the self-dual order: the line labelled `(a, t)` has weight
`eₐ` for `t = false` and `-eₐ` for `t = true`. -/
theorem siegelWeight_flagOrder_signedCoordinateEquiv (a : Fin m) (t : Bool) :
    siegelWeight.{u} m (GLSymplecticFin.IsotropicFlag.flagOrder m
        (GLSymplecticFin.signedCoordinateEquiv m (a, t))) =
      Finsupp.single (ULift.up a) (if t then -1 else 1) := by
  cases t
  · simp [GLSymplecticFin.IsotropicFlag.flagOrder_castAdd, siegelWeight_castAdd]
  · simp [GLSymplecticFin.IsotropicFlag.flagOrder_addNat, siegelWeight_addNat]

/-! ### The Weyl group as permutations -/

/-- **The Weyl group as permutations of `0, …, 2m - 1`**: `w` sends the index of a weight `μ` of
the standard representation to the index of `w μ` (`siegelWeight_siegelWeylPerm`). -/
def siegelWeylPerm (m : ℕ) : (diagonalRootDatum.{u} m).weylGroup →* Equiv.Perm (Fin (m + m)) :=
  (siegelCoordEquiv m).permCongrHom.toMonoidHom.comp <|
    (WreathProduct.imprimitiveToPerm (Equiv.Perm Bool) (Fin m) Bool).comp
      (diagonalWreathProductMulEquivWeylGroup.{u} m).symm.toMonoidHom

private theorem siegelWeylPerm_siegelCoordEquiv (w : (diagonalRootDatum.{u} m).weylGroup)
    (x : Fin m × Bool) :
    siegelWeylPerm.{u} m w (siegelCoordEquiv m x) =
      siegelCoordEquiv m (WreathProduct.imprimitiveToPerm (Equiv.Perm Bool) (Fin m) Bool
        ((diagonalWreathProductMulEquivWeylGroup.{u} m).symm w) x) := by
  simp [siegelWeylPerm, Equiv.permCongrHom, Equiv.permCongr_apply]

/-- **`siegelWeylPerm` is the action on weights.** -/
theorem siegelWeight_siegelWeylPerm (w : (diagonalRootDatum.{u} m).weylGroup) (k : Fin (m + m)) :
    siegelWeight.{u} m (siegelWeylPerm.{u} m w k) = w • siegelWeight.{u} m k := by
  obtain ⟨x, rfl⟩ := (siegelCoordEquiv m).surjective k
  obtain ⟨v, rfl⟩ := (diagonalWreathProductMulEquivWeylGroup.{u} m).surjective w
  rw [siegelWeylPerm_siegelCoordEquiv, MulEquiv.symm_apply_apply, siegelWeight_siegelCoordEquiv,
    siegelWeight_siegelCoordEquiv, diagonalWreathProductMulEquivWeylGroup_smul_signedCharacter]

/-- **The permutation of a Weyl element is the permutation of the coordinate lines** by its
normalizer class, read in the self-dual order. -/
theorem siegelWeylPerm_diagonalNormalizerQuotientMulEquivWeylGroup_flagOrder {k : Type*}
    [CommRing k] [IsCancelMulZero k] (c : kˣ) (hc : c ≠ c⁻¹)
    (q : Subgroup.normalizerQuotient (GLSymplecticFin.diagonalTorus k m)) (i : Fin (m + m)) :
    siegelWeylPerm.{u} m (diagonalNormalizerQuotientMulEquivWeylGroup.{u} m c hc q)
        (GLSymplecticFin.IsotropicFlag.flagOrder m i) =
      GLSymplecticFin.IsotropicFlag.flagOrder m
        (GLSymplecticFin.diagonalNormalizerQuotientPerm c hc q i) := by
  set W := GLSymplecticFin.diagonalNormalizerQuotientMulEquivWreathProduct c hc q
  obtain ⟨⟨a, t⟩, rfl⟩ := (GLSymplecticFin.signedCoordinateEquiv m).surjective i
  -- The class moves the line `(a, t)` to the line `(W.right a, W.left (W.right a) t)`.
  have hW (t : Bool) : GLSymplecticFin.diagonalNormalizerQuotientPerm c hc q
      (GLSymplecticFin.signedCoordinateEquiv m (a, t)) =
        GLSymplecticFin.signedCoordinateEquiv m (W.right a, W.left (W.right a) t) :=
    (GLSymplecticFin.signedCoordinateEquiv_diagonalNormalizerQuotientMulEquivWreathProduct_apply
      c hc q (a, t)).symm
  have hW₀ := hW false
  rw [GLSymplecticFin.signedCoordinateEquiv_false] at hW₀
  apply siegelWeight_injective.{u}
  rw [siegelWeight_siegelWeylPerm, siegelWeight_flagOrder_signedCoordinateEquiv, hW,
    siegelWeight_flagOrder_signedCoordinateEquiv,
    diagonalNormalizerQuotientMulEquivWeylGroup_smul_single c hc q hW₀]
  -- A permutation `σ` of `Bool` satisfies `σ t = xor (σ false) t`.
  congr 1
  generalize W.left (W.right a) = σ
  revert σ t
  decide

/-- The Weyl group acts faithfully on `0, …, 2m - 1`. -/
theorem siegelWeylPerm_injective : Function.Injective (siegelWeylPerm.{u} m) :=
  (siegelCoordEquiv m).permCongrHom.injective.comp <|
    (WreathProduct.imprimitiveToPerm_injective (Equiv.Perm Bool) (Fin m) Bool).comp
      (diagonalWreathProductMulEquivWeylGroup.{u} m).symm.injective

/-- The Weyl group commutes with `k ↦ 2m - 1 - k`. -/
theorem siegelWeylPerm_rev (w : (diagonalRootDatum.{u} m).weylGroup) (k : Fin (m + m)) :
    siegelWeylPerm.{u} m w k.rev = (siegelWeylPerm.{u} m w k).rev :=
  siegelWeight_injective (by
    rw [siegelWeight_siegelWeylPerm, siegelWeight_rev, smul_neg, siegelWeight_rev,
      siegelWeight_siegelWeylPerm])

/-- **The Weyl group is the group of permutations of `0, …, 2m - 1` commuting with
`k ↦ 2m - 1 - k`.** -/
theorem mem_range_siegelWeylPerm_iff {σ : Equiv.Perm (Fin (m + m))} :
    σ ∈ (siegelWeylPerm.{u} m).range ↔ ∀ k, σ k.rev = (σ k).rev := by
  refine ⟨by rintro ⟨w, rfl⟩ k; exact siegelWeylPerm_rev w k, fun h ↦ ?_⟩
  set e := siegelCoordEquiv m
  obtain ⟨v, hv⟩ := (WreathProduct.mem_range_imprimitiveToPerm_bool_iff
    (σ := e.symm.permCongr σ)).mpr fun x ↦ e.injective (by
      simp only [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
      rw [← rev_siegelCoordEquiv, ← rev_siegelCoordEquiv, h, Equiv.apply_symm_apply])
  refine ⟨diagonalWreathProductMulEquivWeylGroup.{u} m v, Equiv.ext fun k ↦ ?_⟩
  obtain ⟨x, rfl⟩ := e.surjective k
  rw [siegelWeylPerm_siegelCoordEquiv, MulEquiv.symm_apply_apply, hv]
  simp [e, Equiv.permCongr_apply]

/-- An element of the Weyl group is determined by where it sends `m, …, 2m - 1`. -/
theorem eq_of_forall_siegelWeylPerm_addNat_eq {v w : (diagonalRootDatum.{u} m).weylGroup}
    (h : ∀ a : Fin m, siegelWeylPerm.{u} m v (a.addNat m) = siegelWeylPerm.{u} m w (a.addNat m)) :
    v = w := by
  refine siegelWeylPerm_injective (Equiv.ext fun k ↦ ?_)
  induction k using Fin.addCases with
  | left a =>
    have e : Fin.castAdd m a = (a.rev.addNat m).rev := Fin.ext (by simp [Fin.val_rev]; omega)
    rw [e, siegelWeylPerm_rev, siegelWeylPerm_rev, h]
  | right a =>
    rw [Fin.natAdd_eq_addNat]
    exact h a

/-! ### The Weyl group of the Siegel Levi -/

private theorem siegelWeylPerm_inr (τ : Equiv.Perm (Fin m)) (x : Fin m × Bool) :
    siegelWeylPerm.{u} m (diagonalWreathProductMulEquivWeylGroup.{u} m
        (SemidirectProduct.inr τ)) (siegelCoordEquiv m x) = siegelCoordEquiv m (τ x.1, x.2) := by
  rw [siegelWeylPerm_siegelCoordEquiv, MulEquiv.symm_apply_apply,
    WreathProduct.imprimitiveToPerm_apply]
  simp

private theorem mem_parabolic_of_inr (τ : Equiv.Perm (Fin m)) :
    diagonalWreathProductMulEquivWeylGroup.{u} m (SemidirectProduct.inr τ) ∈
      (weylCoxeterSystem _ (siegelRootBase.{u} m)).parabolic (siegelLeviSet m) := by
  obtain _ | n := m
  · rw [Subsingleton.elim τ 1, map_one, map_one]
    exact one_mem _
  have hτ : τ ∈ Submonoid.closure (Set.range fun i : Fin n ↦
      Equiv.swap (Fin.castSucc i) i.succ) := by
    rw [Equiv.Perm.mclosure_swap_castSucc_succ]
    trivial
  induction hτ using Submonoid.closure_induction with
  | mem τ hτ =>
    obtain ⟨i, rfl⟩ := hτ
    have hi : ((Fin.castSucc i : Fin (n + 1)) : ℕ) + 1 < n + 1 := by simp
    have hsucc : i.succ = ⟨(Fin.castSucc i : Fin (n + 1)) + 1, hi⟩ := Fin.ext (by simp)
    have hj : (⟨_, difference_mem_siegelRootBase_support _ hi⟩ :
        (siegelRootBase.{u} (n + 1)).support) ∈ siegelLeviSet (n + 1) :=
      mem_siegelLeviSet.mpr ⟨_, hi, rfl⟩
    have := (weylCoxeterSystem _ (siegelRootBase.{u} (n + 1))).simple_mem_parabolic hj
    rw [weylCoxeterSystem_simple] at this
    dsimp only
    rw [hsucc, diagonalWreathProductMulEquivWeylGroup_inr_swap (by simp [Fin.ext_iff])]
    exact this
  | one => simp
  | mul x y _ _ hx hy =>
    rw [map_mul, map_mul]
    exact mul_mem hx hy

private theorem parabolic_siegelLeviSet_eq_range :
    (weylCoxeterSystem _ (siegelRootBase.{u} m)).parabolic (siegelLeviSet m) =
      ((diagonalWreathProductMulEquivWeylGroup.{u} m).toMonoidHom.comp
        (SemidirectProduct.inr : Equiv.Perm (Fin m) →* _)).range := by
  refine le_antisymm
    ((weylCoxeterSystem _ (siegelRootBase.{u} m)).parabolic_le_iff.mpr fun j hjJ ↦ ?_) ?_
  · obtain ⟨i, hi, hji⟩ := mem_siegelLeviSet.mp hjJ
    refine ⟨Equiv.swap i ⟨i + 1, hi⟩, ?_⟩
    rw [weylCoxeterSystem_simple, hji]
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    exact diagonalWreathProductMulEquivWeylGroup_inr_swap _
  · rintro _ ⟨τ, rfl⟩
    exact mem_parabolic_of_inr τ

/-- **The Weyl group of the Siegel Levi is the stabilizer of `0, …, m - 1`.** -/
theorem mem_parabolic_siegelLeviSet_iff {w : (diagonalRootDatum.{u} m).weylGroup} :
    w ∈ (weylCoxeterSystem _ (siegelRootBase.{u} m)).parabolic (siegelLeviSet m) ↔
      ∀ k : Fin (m + m), (k : ℕ) < m → (siegelWeylPerm.{u} m w k : ℕ) < m := by
  rw [parabolic_siegelLeviSet_eq_range]
  constructor
  · rintro ⟨τ, rfl⟩ k hk
    obtain ⟨x, rfl⟩ := (siegelCoordEquiv m).surjective k
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    rw [siegelWeylPerm_inr, siegelCoordEquiv_lt_iff]
    exact (siegelCoordEquiv_lt_iff x).mp hk
  · intro hw
    obtain ⟨v, rfl⟩ := (diagonalWreathProductMulEquivWeylGroup.{u} m).surjective w
    have hleft : v.left = 1 := by
      funext c
      refine (by decide : ∀ σ : Equiv.Perm Bool, σ false = false → σ = 1) _ ?_
      have := hw _ ((siegelCoordEquiv_lt_iff (v.right.symm c, false)).mpr rfl)
      rw [siegelWeylPerm_siegelCoordEquiv, MulEquiv.symm_apply_apply,
        WreathProduct.imprimitiveToPerm_apply, siegelCoordEquiv_lt_iff] at this
      simpa using this
    refine ⟨v.right, ?_⟩
    rw [← SemidirectProduct.inl_left_mul_inr_right v, hleft]
    simp

/-- **The Weyl group of the Siegel Levi has `m!` elements.** -/
theorem natCard_parabolic_siegelLeviSet :
    Nat.card ((weylCoxeterSystem _ (siegelRootBase.{u} m)).parabolic (siegelLeviSet m)) =
      m.factorial := by
  have hφ : Function.Injective ((diagonalWreathProductMulEquivWeylGroup.{u} m).toMonoidHom.comp
      (SemidirectProduct.inr : Equiv.Perm (Fin m) →* _)) :=
    (diagonalWreathProductMulEquivWeylGroup.{u} m).injective.comp SemidirectProduct.inr_injective
  rw [parabolic_siegelLeviSet_eq_range, ← Nat.card_congr (MonoidHom.ofInjective hφ).toEquiv,
    Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]

/-! ### Kostant's representatives -/

/-- The position of an index in the cyclic order `m ≺ m + 1 ≺ ⋯ ≺ 2m - 1 ≺ 0 ≺ 1 ≺ ⋯ ≺ m - 1`:
its image under the rotation `finAddFlip` exchanging the two blocks of `m` indices. -/
def siegelCyclicRank (m : ℕ) (k : Fin (m + m)) : ℕ := (finAddFlip k).val

/-- The index `a < m` has position `a + m` in the cyclic order. -/
@[simp]
theorem siegelCyclicRank_castAdd (a : Fin m) : siegelCyclicRank m (Fin.castAdd m a) = a + m := by
  rw [siegelCyclicRank, finAddFlip_apply_castAdd, Fin.val_natAdd, add_comm]

/-- The index `m + a` has position `a` in the cyclic order. -/
@[simp]
theorem siegelCyclicRank_addNat (a : Fin m) : siegelCyclicRank m (a.addNat m) = a := by
  rw [siegelCyclicRank, ← Fin.natAdd_eq_addNat, finAddFlip_apply_natAdd, Fin.val_castAdd]

/-- Distinct indices have distinct positions in the cyclic order. -/
theorem siegelCyclicRank_injective : Function.Injective (siegelCyclicRank m) :=
  Fin.val_injective.comp finAddFlip.injective

/-- The positions in the cyclic order are `0, …, 2m - 1`. -/
theorem siegelCyclicRank_lt (k : Fin (m + m)) : siegelCyclicRank m k < m + m :=
  (finAddFlip k).isLt

/-- Pairing with the cocharacter `(-1, -2, …, -m)` decreases strictly along the cyclic order. -/
private theorem dotPairing_siegelWeight_lt_iff (k l : Fin (m + m)) :
    SplitTorus.dotPairing (siegelWeight.{u} m l) (siegelRegularCocharacter m) <
        SplitTorus.dotPairing (siegelWeight.{u} m k) (siegelRegularCocharacter m) ↔
      siegelCyclicRank m k < siegelCyclicRank m l := by
  induction k using Fin.addCases <;> induction l using Fin.addCases <;> simp <;> omega

/-- A Weyl element `v` keeps the root `eᵢ - eⱼ` positive exactly when it sends `2m - 1 - j`
before `2m - 1 - i` in the cyclic order: `eᵢ - eⱼ` is the difference of the weights of these two
indices. -/
private theorem siegelRootBase_isPos_weylGroupToPerm_difference_iff
    (v : (diagonalRootDatum.{u} m).weylGroup) {i j : Fin m} (hij : i ≠ j) :
    (siegelRootBase.{u} m).IsPos
        ((diagonalRootDatum.{u} m).weylGroupToPerm v (.difference i j hij)) ↔
      siegelCyclicRank m (siegelWeylPerm.{u} m v (j.rev.addNat m)) <
        siegelCyclicRank m (siegelWeylPerm.{u} m v (i.rev.addNat m)) := by
  have h : (diagonalRootDatum.{u} m).root (.difference i j hij) =
      siegelWeight.{u} m (j.rev.addNat m) - siegelWeight.{u} m (i.rev.addNat m) := by
    rw [diagonalRootDatum_root_difference, siegelWeight_addNat, siegelWeight_addNat, Fin.rev_rev,
      Fin.rev_rev, sub_neg_eq_add, neg_add_eq_sub]
  rw [siegelRootBase_isPos_iff, ← weylGroup_apply_root, h, smul_sub,
    ← siegelWeight_siegelWeylPerm, ← siegelWeight_siegelWeylPerm, map_sub, LinearMap.sub_apply,
    sub_pos, dotPairing_siegelWeight_lt_iff]

/-- **Kostant's representatives for the Siegel parabolic**: `w⁻¹` is minimal in `w⁻¹ W_M`
exactly when `w⁻¹(m), w⁻¹(m + 1), …, w⁻¹(2m - 1)` increase in the cyclic order
`m ≺ ⋯ ≺ 2m - 1 ≺ 0 ≺ ⋯ ≺ m - 1`. -/
theorem isMinimalCosetRep_inv_siegelLeviSet_iff {w : (diagonalRootDatum.{u} m).weylGroup} :
    (weylCoxeterSystem _ (siegelRootBase.{u} m)).IsMinimalCosetRep (siegelLeviSet m) w⁻¹ ↔
      StrictMono fun a : Fin m ↦ siegelCyclicRank m (siegelWeylPerm.{u} m w⁻¹ (a.addNat m)) := by
  rw [isMinimalCosetRep_iff_forall_isPos]
  constructor
  · intro h a b hab
    have hlt : b.rev < a.rev := Fin.rev_lt_rev.mpr hab
    have := h _ ((siegelRootBase_isPos_difference_iff hlt.ne).mpr hlt)
      (mem_leviRoots_siegelLeviSet_iff.mpr ⟨_, _, hlt.ne, rfl⟩)
    rwa [siegelRootBase_isPos_weylGroupToPerm_difference_iff, Fin.rev_rev, Fin.rev_rev] at this
  · intro h p hp hl
    obtain ⟨⟨⟨i, j⟩, hij⟩, rfl⟩ :=
      posRoots_inter_leviRoots_siegelLeviSet.subset ⟨(mem_posRoots _ _ p).mpr hp, hl⟩
    rw [siegelRootBase_isPos_weylGroupToPerm_difference_iff]
    exact h (Fin.rev_lt_rev.mpr hij)

/-- **There are `2^m` Kostant representatives for the Siegel parabolic.** -/
theorem natCard_isMinimalCosetRep_inv_siegelLeviSet :
    Nat.card {w : (diagonalRootDatum.{u} m).weylGroup //
      (weylCoxeterSystem _ (siegelRootBase.{u} m)).IsMinimalCosetRep (siegelLeviSet m) w⁻¹} =
        2 ^ m := by
  have h := Nat.card_congr
    ((weylCoxeterSystem _ (siegelRootBase.{u} m)).parabolicProdEquiv (siegelLeviSet m))
  rw [Nat.card_prod, card_weylGroup_diagonalRootDatum, natCard_parabolic_siegelLeviSet] at h
  have e : {v : (diagonalRootDatum.{u} m).weylGroup // ∀ i ∈ siegelLeviSet m,
      ¬ (weylCoxeterSystem _ (siegelRootBase.{u} m)).IsLeftDescent v i} ≃
      {w : (diagonalRootDatum.{u} m).weylGroup //
        (weylCoxeterSystem _ (siegelRootBase.{u} m)).IsMinimalCosetRep (siegelLeviSet m) w⁻¹} :=
    Equiv.subtypeEquivRight fun w ↦ by
      rw [CoxeterSystem.isMinimalCosetRep_iff]
      simp [CoxeterSystem.isRightDescent_inv_iff]
  rw [Nat.card_congr e] at h
  exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos m) (h.trans (mul_comm _ _))

/-! ### Genus one and two -/

/-- **Genus one**: both elements of the Weyl group are Kostant representatives. -/
theorem isMinimalCosetRep_inv_siegelLeviSet_one (w : (diagonalRootDatum.{u} 1).weylGroup) :
    (weylCoxeterSystem _ (siegelRootBase.{u} 1)).IsMinimalCosetRep (siegelLeviSet 1) w⁻¹ :=
  isMinimalCosetRep_inv_siegelLeviSet_iff.mpr (Subsingleton.strictMono _)

/-- **Genus one**: the nontrivial Weyl element swaps `0` and `1`. -/
theorem siegelWeylPerm_one_eq_swap {w : (diagonalRootDatum.{u} 1).weylGroup} (hw : w ≠ 1) :
    siegelWeylPerm.{u} 1 w = Equiv.swap 0 1 := by
  have h1 : siegelWeylPerm.{u} 1 w ≠ 1 := fun h ↦
    hw (siegelWeylPerm_injective.{u} (h.trans (map_one _).symm))
  generalize siegelWeylPerm.{u} 1 w = σ at h1 ⊢
  revert σ
  decide

private theorem injective_siegelWeylPerm_two_pair :
    Function.Injective fun w : (diagonalRootDatum.{u} 2).weylGroup ↦
      (siegelWeylPerm.{u} 2 w⁻¹ 2, siegelWeylPerm.{u} 2 w⁻¹ 3) := by
  intro v w h
  simp only [Prod.mk.injEq] at h
  refine inv_injective (eq_of_forall_siegelWeylPerm_addNat_eq fun a ↦ ?_)
  fin_cases a
  exacts [h.1, h.2]

/-- **Genus two**: the pairs `(w⁻¹ 2, w⁻¹ 3)` for `w` in the Weyl group are the pairs `(x, y)`
with `y ≠ x` and `y ≠ 3 - x`. -/
theorem range_siegelWeylPerm_two_pair :
    (Set.range fun w : (diagonalRootDatum.{u} 2).weylGroup ↦
      (siegelWeylPerm.{u} 2 w⁻¹ 2, siegelWeylPerm.{u} 2 w⁻¹ 3)) =
        {q | q.2 ≠ q.1 ∧ q.2 ≠ q.1.rev} := by
  have hcard : ({q | q.2 ≠ q.1 ∧ q.2 ≠ q.1.rev} : Set (Fin (2 + 2) × Fin (2 + 2))).ncard = 8 := by
    rw [Set.ncard_eq_toFinset_card']
    rfl
  refine Set.eq_of_subset_of_ncard_le ?_ ?_
  · rintro _ ⟨w, rfl⟩
    refine ⟨fun h ↦ absurd ((siegelWeylPerm.{u} 2 w⁻¹).injective h) (by decide), fun h ↦ ?_⟩
    rw [← siegelWeylPerm_rev] at h
    exact absurd ((siegelWeylPerm.{u} 2 w⁻¹).injective h) (by decide)
  · rw [Set.ncard_range_of_injective injective_siegelWeylPerm_two_pair,
      card_weylGroup_diagonalRootDatum, hcard]
    rfl

/-- **Genus two**: there are eight pairs `(w⁻¹ 2, w⁻¹ 3)`, one for each element of the Weyl
group. -/
theorem ncard_range_siegelWeylPerm_two_pair :
    (Set.range fun w : (diagonalRootDatum.{u} 2).weylGroup ↦
      (siegelWeylPerm.{u} 2 w⁻¹ 2, siegelWeylPerm.{u} 2 w⁻¹ 3)).ncard = 8 := by
  rw [Set.ncard_range_of_injective injective_siegelWeylPerm_two_pair,
    card_weylGroup_diagonalRootDatum]
  rfl

/-- **Genus two**: `w` sends `k` into the upper half `2, 3` exactly when `k` is `w⁻¹ 2` or
`w⁻¹ 3`. -/
@[simp]
theorem two_le_siegelWeylPerm_two_iff (w : (diagonalRootDatum.{u} 2).weylGroup)
    (k : Fin (2 + 2)) : 2 ≤ (siegelWeylPerm.{u} 2 w k : ℕ) ↔
      k = siegelWeylPerm.{u} 2 w⁻¹ 2 ∨ k = siegelWeylPerm.{u} 2 w⁻¹ 3 := by
  rw [map_inv, Equiv.Perm.eq_inv_iff_eq, Equiv.Perm.eq_inv_iff_eq]
  generalize siegelWeylPerm.{u} 2 w k = j
  revert j
  decide

private theorem isMinimalCosetRep_inv_siegelLeviSet_two_iff
    {w : (diagonalRootDatum.{u} 2).weylGroup} :
    (weylCoxeterSystem _ (siegelRootBase.{u} 2)).IsMinimalCosetRep (siegelLeviSet 2) w⁻¹ ↔
      siegelCyclicRank 2 (siegelWeylPerm.{u} 2 w⁻¹ 2) <
        siegelCyclicRank 2 (siegelWeylPerm.{u} 2 w⁻¹ 3) := by
  rw [isMinimalCosetRep_inv_siegelLeviSet_iff, Fin.strictMono_iff_lt_succ, Fin.forall_fin_one]
  rfl

/-- **Genus two**: the pairs `(w⁻¹ 2, w⁻¹ 3)` of Kostant's representatives `w` are `(2, 3)`,
`(2, 0)`, `(3, 1)` and `(0, 1)`, the pairs that increase in the cyclic order `2 ≺ 3 ≺ 0 ≺ 1`. -/
theorem image_siegelWeylPerm_two_pair_isMinimalCosetRep :
    (fun w : (diagonalRootDatum.{u} 2).weylGroup ↦
      (siegelWeylPerm.{u} 2 w⁻¹ 2, siegelWeylPerm.{u} 2 w⁻¹ 3)) ''
        {w | (weylCoxeterSystem _ (siegelRootBase.{u} 2)).IsMinimalCosetRep
          (siegelLeviSet 2) w⁻¹} = {(2, 3), (2, 0), (3, 1), (0, 1)} := by
  refine Set.eq_of_subset_of_ncard_le ?_ ?_
  · rintro _ ⟨w, hw, rfl⟩
    have h : (siegelWeylPerm.{u} 2 w⁻¹ 2, siegelWeylPerm.{u} 2 w⁻¹ 3) ∈
        {q : Fin (2 + 2) × Fin (2 + 2) | q.2 ≠ q.1 ∧ q.2 ≠ q.1.rev} :=
      range_siegelWeylPerm_two_pair.{u} ▸ ⟨w, rfl⟩
    rw [Set.mem_ofPred_eq, isMinimalCosetRep_inv_siegelLeviSet_two_iff] at hw
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at h ⊢
    generalize siegelWeylPerm.{u} 2 w⁻¹ 2 = x at h hw ⊢
    generalize siegelWeylPerm.{u} 2 w⁻¹ 3 = y at h hw ⊢
    revert x y
    decide
  · have h4 : {w : (diagonalRootDatum.{u} 2).weylGroup |
        (weylCoxeterSystem _ (siegelRootBase.{u} 2)).IsMinimalCosetRep
          (siegelLeviSet 2) w⁻¹}.ncard = 2 ^ 2 :=
      natCard_isMinimalCosetRep_inv_siegelLeviSet
    rw [injective_siegelWeylPerm_two_pair.injOn.ncard_image, h4]
    have : ({(2, 3), (2, 0), (3, 1), (0, 1)} : Set (Fin (2 + 2) × Fin (2 + 2))) =
        ↑({(2, 3), (2, 0), (3, 1), (0, 1)} : Finset (Fin (2 + 2) × Fin (2 + 2))) := by simp
    rw [this, Set.ncard_coe_finset]
    exact Finset.card_le_four

/-- **Genus two**: the permutation swapping `0` and `3` comes from a Kostant representative `w`,
with `(w⁻¹ 2, w⁻¹ 3) = (2, 0)`. -/
theorem exists_siegelWeylPerm_eq_swap_two :
    ∃ w : (diagonalRootDatum.{u} 2).weylGroup, siegelWeylPerm.{u} 2 w = Equiv.swap 0 3 ∧
      (weylCoxeterSystem _ (siegelRootBase.{u} 2)).IsMinimalCosetRep (siegelLeviSet 2) w⁻¹ ∧
        (siegelWeylPerm.{u} 2 w⁻¹ 2, siegelWeylPerm.{u} 2 w⁻¹ 3) = (2, 0) := by
  obtain ⟨w, hw⟩ := (mem_range_siegelWeylPerm_iff.{u} (m := 2) (σ := Equiv.swap 0 3)).mpr
    (by decide)
  refine ⟨w, hw, ?_, ?_⟩
  · rw [isMinimalCosetRep_inv_siegelLeviSet_two_iff, map_inv, hw, Equiv.swap_inv]
    decide
  · rw [map_inv, hw, Equiv.swap_inv]
    decide

/-- **Genus two**: the pairs `(w⁻¹ 2, w⁻¹ 3)` that increase in the numeric order are `(2, 3)`,
`(0, 1)`, `(0, 2)` and `(1, 3)`. -/
theorem setOf_mem_range_siegelWeylPerm_two_pair_lt :
    {q ∈ Set.range fun w : (diagonalRootDatum.{u} 2).weylGroup ↦
      (siegelWeylPerm.{u} 2 w⁻¹ 2, siegelWeylPerm.{u} 2 w⁻¹ 3) | q.1 < q.2} =
        {(2, 3), (0, 1), (0, 2), (1, 3)} := by
  rw [range_siegelWeylPerm_two_pair]
  ext ⟨x, y⟩
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  revert x y
  decide

/-- **Genus two**: the numeric order does not select Kostant's representatives. -/
theorem setOf_mem_range_siegelWeylPerm_two_pair_lt_ne :
    {q ∈ Set.range fun w : (diagonalRootDatum.{u} 2).weylGroup ↦
      (siegelWeylPerm.{u} 2 w⁻¹ 2, siegelWeylPerm.{u} 2 w⁻¹ 3) | q.1 < q.2} ≠
      (fun w : (diagonalRootDatum.{u} 2).weylGroup ↦
        (siegelWeylPerm.{u} 2 w⁻¹ 2, siegelWeylPerm.{u} 2 w⁻¹ 3)) ''
          {w | (weylCoxeterSystem _ (siegelRootBase.{u} 2)).IsMinimalCosetRep
            (siegelLeviSet 2) w⁻¹} := by
  rw [setOf_mem_range_siegelWeylPerm_two_pair_lt, image_siegelWeylPerm_two_pair_isMinimalCosetRep]
  intro h
  have : ((0 : Fin (2 + 2)), (2 : Fin (2 + 2))) ∈ ({(2, 3), (2, 0), (3, 1), (0, 1)} : Set _) :=
    h ▸ by simp
  simp at this

end

end TauCeti.Symplectic
