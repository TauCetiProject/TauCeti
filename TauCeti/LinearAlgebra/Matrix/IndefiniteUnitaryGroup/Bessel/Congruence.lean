/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.SubringCongruence
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.SplitWeyl

/-!
# Congruence subgroups of the split unitary group

For a subring `𝒪` and a unit `g`, the principal congruence subgroup
`TauCeti.besselCongruenceSubgroup ϱ T 𝒪 g` is the restriction of the matrix congruence subgroup to
the isometries of `TauCeti.splitGram ϱ T`. At level one, both the isometry and its inverse have
entries in `𝒪` (`TauCeti.mem_besselCongruenceSubgroup_one`). The Weyl element lies in this subgroup
when the parameters on the exchanged pairs, their inverses and the stars of both lie in `𝒪`
(`TauCeti.splitWeylElement_mem_besselCongruenceSubgroup_one`).

At level `g` the quotient of the simple-root sum by `g` is integral
(`TauCeti.inv_mul_besselSimpleRootSum_mem_of_mem_besselCongruenceSubgroup`), and so is the
quotient of the difference of the simple-root sums of two Bessel elements that agree modulo the
level after conjugation (`TauCeti.inv_mul_sub_besselSimpleRootSum_mem_of_conj_congruent`).

The theorem `TauCeti.setOf_exists_mul_mem_besselCongruenceSubgroup_eq` describes the interaction
with the Bessel subgroups `U` and `H`: if some `h₀ ∈ H` satisfies `h₀ y ∈ U K_𝒪(g)`, the set of
all such `h` is the right coset `(H ∩ K_𝒪(g)) h₀`.

For a star-stable subring and an invertible Gram matrix, an isometry with entries in the subring
lies in `K_𝒪(1)` (`TauCeti.mem_besselCongruenceSubgroup_one_of_mem_matrix`).

## References

The entry and coset arguments follow the Lean project grh-lean (https://github.com/lsernau/grh-lean,
Apache 2.0, Copyright 2026 Anthropic, PBC), `src/Lib/DiscreteSeries/Bruhat/FloorGroups.lean`
(`New.besselH_apply_eq_or`, `New.mem_unitaryLevel_of_besselU_mul`,
`New.div_mem_unitaryLevel_of_besselU_mul`). Weyl integrality follows
`New.Filling.weylOn_mem_intGL` in `src/Lib/DiscreteSeries/Bruhat/BigCell.lean`.

The integrality of the simple-root sum under a conjugated congruence follows
`New.Filling.unipotentChar_eq_of_mem_principalLevel` in grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, in the file
`grh/src/New/Spanning/Unfolding/BesselLevelStructure.lean`, as adapted in
[Tau Ceti PR #51784](https://github.com/TauCetiProject/TauCeti/pull/51784) by sqrt-of-2.
-/

public section

open Matrix

namespace TauCeti

variable {R : Type*} [CommRing R] [StarRing R] (ϱ : ℕ) {κ : Type*} [Fintype κ] [DecidableEq κ]
  (T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R)

/-- The **principal congruence subgroup** `K_𝒪(g)` of `G_T` of level `g` over a subring `𝒪`: the
isometries `γ` with entries in `𝒪`, whose inverse has entries in `𝒪`, and such that `g⁻¹ (γ - 1)`
has every entry in `𝒪`. -/
def besselCongruenceSubgroup (𝒪 : Subring R) (g : Rˣ) : Subgroup (unitaryGroupOf (splitGram ϱ T)) :=
  (subringCongruenceSubgroup (BesselIndex ϱ κ) 𝒪 ((g⁻¹ : Rˣ) : R)).subgroupOf _

variable {ϱ T}

/-- Membership in `K_𝒪(g)`: as an element of `GL`, the isometry lies in the congruence subgroup of
level `g` over `𝒪`. -/
@[simp]
theorem mem_besselCongruenceSubgroup {𝒪 : Subring R} {g : Rˣ}
    {γ : unitaryGroupOf (splitGram ϱ T)} :
    γ ∈ besselCongruenceSubgroup ϱ T 𝒪 g ↔
      (γ : GL (BesselIndex ϱ κ) R) ∈
        subringCongruenceSubgroup (BesselIndex ϱ κ) 𝒪 ((g⁻¹ : Rˣ) : R) := Subgroup.mem_subgroupOf

/-- `K_𝒪(1) = G_T ∩ GL(𝒪)`: an isometry lies in `K_𝒪(1)` exactly when it and its inverse have
entries in `𝒪`. -/
theorem mem_besselCongruenceSubgroup_one {𝒪 : Subring R} {γ : unitaryGroupOf (splitGram ϱ T)} :
    γ ∈ besselCongruenceSubgroup ϱ T 𝒪 1 ↔
      ((γ : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) ∈ 𝒪.matrix ∧
      (((γ⁻¹ : unitaryGroupOf (splitGram ϱ T)) : GL (BesselIndex ϱ κ) R) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) ∈ 𝒪.matrix := by
  rw [mem_besselCongruenceSubgroup, mem_subringCongruenceSubgroup, Subgroup.coe_inv, inv_one,
    Units.val_one, one_smul]
  exact ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun h ↦ ⟨h.1, h.2, sub_mem h.1 (one_mem _)⟩⟩

/-- For an element of the principal congruence subgroup of level `g` over `𝒪`, dividing its
simple-root sum by `g` gives an element of `𝒪`. -/
theorem inv_mul_besselSimpleRootSum_mem_of_mem_besselCongruenceSubgroup
    {𝒪 : Subring R} {g : Rˣ} {u : unitaryGroupOf (splitGram ϱ T)}
    (hu : u ∈ besselCongruenceSubgroup ϱ T 𝒪 g) : (↑g⁻¹ : R) * besselSimpleRootSum u ∈ 𝒪 := by
  have h := (mem_subringCongruenceSubgroup.mp (mem_besselCongruenceSubgroup.mp hu)).2.2
  rw [besselSimpleRootSum_def, Finset.mul_sum]
  refine sum_mem fun a _ ↦ ?_
  have hne := besselFrame_injective (ϱ := ϱ) (κ := κ) |>.ne (Fin.castSucc_lt_succ (i := a)).ne
  simpa only [Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, one_apply_ne hne, sub_zero] using
    Subring.mem_matrix.mp h (besselFrame a.castSucc) (besselFrame a.succ)

/-- The simple-root sum modulo the level is unchanged if two Bessel elements agree modulo the
principal congruence subgroup after conjugation by a Bessel element. The conjugating element
need not itself be integral. -/
theorem inv_mul_sub_besselSimpleRootSum_mem_of_conj_congruent
    {𝒪 : Subring R} {g : Rˣ} {u k h : unitaryGroupOf (splitGram ϱ T)}
    (hu : u ∈ besselS ϱ T) (hk : k ∈ besselS ϱ T) (hh : h ∈ besselS ϱ T)
    (hcong : k⁻¹ * (h⁻¹ * u * h) ∈ besselCongruenceSubgroup ϱ T 𝒪 g) :
    (↑g⁻¹ : R) * (besselSimpleRootSum u - besselSimpleRootSum k) ∈ 𝒪 := by
  have hσ : besselSimpleRootSum (k⁻¹ * (h⁻¹ * u * h)) =
      besselSimpleRootSum u - besselSimpleRootSum k := by
    simp only [besselSimpleRootSum_mul (inv_mem hk) (mul_mem (mul_mem (inv_mem hh) hu) hh),
      besselSimpleRootSum_mul (mul_mem (inv_mem hh) hu) hh,
      besselSimpleRootSum_mul (inv_mem hh) hu, besselSimpleRootSum_inv hk,
      besselSimpleRootSum_inv hh]
    abel
  simpa only [hσ] using inv_mul_besselSimpleRootSum_mem_of_mem_besselCongruenceSubgroup hcong

/-- The Weyl element lies in the level-one congruence subgroup if the parameters on the
exchanged pairs, their inverses and the stars of both belong to the subring. -/
theorem splitWeylElement_mem_besselCongruenceSubgroup_one {𝒪 : Subring R} {l : ℕ} {p : Fin ϱ → Rˣ}
    (hp : ∀ a : Fin ϱ, (a : ℕ) < l → (p a : R) ∈ 𝒪 ∧ (((p a)⁻¹ : Rˣ) : R) ∈ 𝒪 ∧
      star (p a : R) ∈ 𝒪 ∧ star (((p a)⁻¹ : Rˣ) : R) ∈ 𝒪) :
    splitWeylElement l p T ∈ besselCongruenceSubgroup ϱ T 𝒪 1 := by
  rw [mem_besselCongruenceSubgroup_one, splitWeylElement_inv, coe_splitWeylElement,
    coe_splitWeylElement]
  constructor
  · apply splitWeylMatrix_mem_matrix
    intro a ha
    obtain ⟨hp, _, _, hs⟩ := hp a ha
    exact ⟨hp, by simpa only [Units.coe_star_inv] using hs⟩
  · apply splitWeylMatrix_mem_matrix
    intro a ha
    obtain ⟨_, hi, hs, _⟩ := hp a ha
    exact ⟨hs, by simpa using hi⟩

/-- For `u ∈ U` and `h ∈ H`, every entry of `h` is the entry at the same place of `u h` or of
`1`. -/
theorem apply_eq_or_of_mem_besselH {u h : unitaryGroupOf (splitGram ϱ T)} (hu : u ∈ besselU ϱ T)
    (hh : h ∈ besselH ϱ T) (i j : BesselIndex ϱ κ) :
    ((h : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) i j =
        ((u * h : unitaryGroupOf (splitGram ϱ T)) : GL (BesselIndex ϱ κ) R) i j ∨
      ((h : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) i j =
        (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) i j := by
  by_cases hj : besselFloor j < ϱ + 1
  · exact .inr ((mem_floorFixingSubgroup ϱ T).1 hh i j hj)
  rcases i with a | i | a
  · exact .inr (apply_inl_row_of_mem_floorFixingSubgroup hh (by omega) j)
  · -- In a middle row, `u` agrees with `1` up to the columns `e*_b`, where `h` vanishes.
    refine .inl ?_
    rw [Subgroup.coe_mul, Units.val_mul, Matrix.mul_apply]
    conv_lhs => rw [← Matrix.one_mul (((h : GL (BesselIndex ϱ κ) R) :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R)), Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : splitLevel k ≤ ϱ
    · rw [(mem_besselU_iff_forall_le ϱ T).1 hu _ k (by simpa using hk)]
    · obtain ⟨b, rfl⟩ := exists_eq_eStar_of_lt_splitLevel (not_le.1 hk)
      have hbj : (.inr (.inr b) : BesselIndex ϱ κ) ≠ j := fun h' ↦
        hj (by rw [← h', besselFloor_eStar]; omega)
      rw [apply_eStar_of_mem_floorFixingSubgroup hh (by omega), Matrix.one_apply_ne hbj, mul_zero,
        mul_zero]
  · exact .inr (apply_eStar_of_mem_floorFixingSubgroup hh (by omega) j)

/-- If `u h ∈ K_𝒪(g)` with `u ∈ U` and `h ∈ H`, then `h ∈ K_𝒪(g)`. -/
theorem mem_besselCongruenceSubgroup_of_besselU_mul {𝒪 : Subring R} {g : Rˣ}
    {u h : unitaryGroupOf (splitGram ϱ T)} (hu : u ∈ besselU ϱ T) (hh : h ∈ besselH ϱ T)
    (huh : u * h ∈ besselCongruenceSubgroup ϱ T 𝒪 g) : h ∈ besselCongruenceSubgroup ϱ T 𝒪 g := by
  -- `(u h)⁻¹ = (h⁻¹ u⁻¹ h) h⁻¹` has the same shape, since `H` normalises `U`; so every entry of
  -- `h` and of `h⁻¹` is an entry of `u h`, of `(u h)⁻¹` or of `1`.
  have hconj : h⁻¹ * u⁻¹ * h ∈ besselU ϱ T := by
    simpa using conj_mem_besselU_of_mem_besselS (besselH_le_besselS (inv_mem hh)) (inv_mem hu)
  have hinv : h⁻¹ * u⁻¹ * h * h⁻¹ = (u * h)⁻¹ := by group
  obtain ⟨h₁, h₂, h₃⟩ := mem_subringCongruenceSubgroup.1 (mem_besselCongruenceSubgroup.1 huh)
  rw [Subring.mem_matrix] at h₁ h₂ h₃
  have h₀ : ∀ i j, (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) i j ∈ 𝒪 :=
    Subring.mem_matrix.1 (one_mem _)
  refine mem_besselCongruenceSubgroup.2 (mem_subringCongruenceSubgroup.2
    ⟨Subring.mem_matrix.2 fun i j ↦ ?_, Subring.mem_matrix.2 fun i j ↦ ?_,
      Subring.mem_matrix.2 fun i j ↦ ?_⟩)
  · rcases apply_eq_or_of_mem_besselH hu hh i j with e | e <;> rw [e]
    exacts [h₁ i j, h₀ i j]
  · have e := apply_eq_or_of_mem_besselH hconj (inv_mem hh) i j
    rw [hinv] at e
    rw [← Subgroup.coe_inv]
    rcases e with e | e <;> rw [e]
    · simpa using h₂ i j
    · exact h₀ i j
  · rw [Matrix.smul_apply, Matrix.sub_apply]
    rcases apply_eq_or_of_mem_besselH hu hh i j with e | e <;> rw [e]
    · simpa [Matrix.sub_apply] using h₃ i j
    · simp

/-- An isometry with entries in `𝒪` lies in `K_𝒪(1)` when `𝒪` is stable under the involution and the
Gram matrix is invertible: the determinant `d` of the isometry satisfies `star d * d = 1`, so the
inverse is `star d` times the adjugate matrix. -/
theorem mem_besselCongruenceSubgroup_one_of_mem_matrix {𝒪 : Subring R}
    (h𝒪 : ∀ x ∈ 𝒪, star x ∈ 𝒪) (hJ : IsUnit (splitGram ϱ T)) {γ : unitaryGroupOf (splitGram ϱ T)}
    (hγ : ((γ : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) ∈
      𝒪.matrix) : γ ∈ besselCongruenceSubgroup ϱ T 𝒪 1 := by
  refine mem_besselCongruenceSubgroup_one.2 ⟨hγ, ?_⟩
  obtain ⟨M, hM⟩ : ∃ M : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝒪, 𝒪.subtype.mapMatrix M =
      ((γ : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) :=
    ⟨of fun i j ↦ ⟨_, Subring.mem_matrix.1 hγ i j⟩, by ext; simp⟩
  have h_inv : ((γ : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) *
      (star (𝒪.subtype M.det) • 𝒪.subtype.mapMatrix M.adjugate) = 1 := by
    rw [RingHom.map_det, RingHom.map_adjugate, hM, mul_smul_comm, mul_adjugate, smul_smul,
      Unitary.star_mul_self_of_mem (det_mem_unitary_of_mem_unitaryGroupOf hJ γ.property), one_smul]
  rw [Subgroup.coe_inv, Units.inv_eq_of_mul_eq_one_right h_inv]
  exact Subring.mem_matrix.2 fun i j ↦
    𝒪.mul_mem (h𝒪 _ M.det.property) (M.adjugate i j).property

omit [StarRing R] [Fintype κ] [DecidableEq κ] in
/-- The matrix of hyperbolic planes and an integral middle block is integral. -/
theorem hyperbolicGram_mem_matrix {𝒪 : Subring R} {σ μ : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype μ] [DecidableEq μ] {M : Matrix μ μ R} (hM : M ∈ 𝒪.matrix) :
    hyperbolicGram σ M ∈ 𝒪.matrix := by
  have h_one (a b : σ) : (1 : Matrix σ σ R) a b ∈ 𝒪 := Subring.mem_matrix.1 (one_mem _) a b
  refine Subring.mem_matrix.2 ?_
  rintro (i | i | i) (j | j | j)
  all_goals simp [h_one, Subring.mem_matrix.1 hM _ _]

/-- **The `H`-part of an element of `U K_𝒪(g)` is determined up to `H ∩ K_𝒪(g)`.** If `h, h' ∈ H`,
`u, u' ∈ U` and `y ∈ G_T` satisfy `u h y ∈ K_𝒪(g)` and `u' h' y ∈ K_𝒪(g)`, then
`h' h⁻¹ ∈ K_𝒪(g)`. So the `h ∈ H` with `h y ∈ U K_𝒪(g)` lie in a single right coset of
`H ∩ K_𝒪(g)`, which they fill (`TauCeti.setOf_exists_mul_mem_besselCongruenceSubgroup_eq`). -/
theorem mul_inv_mem_besselCongruenceSubgroup {𝒪 : Subring R} {g : Rˣ}
    {h h' u u' y : unitaryGroupOf (splitGram ϱ T)} (hh : h ∈ besselH ϱ T)
    (hh' : h' ∈ besselH ϱ T) (hu : u ∈ besselU ϱ T) (hu' : u' ∈ besselU ϱ T)
    (hy : u * h * y ∈ besselCongruenceSubgroup ϱ T 𝒪 g)
    (hy' : u' * h' * y ∈ besselCongruenceSubgroup ϱ T 𝒪 g) :
    h' * h⁻¹ ∈ besselCongruenceSubgroup ϱ T 𝒪 g := by
  have hd : h' * h⁻¹ ∈ besselH ϱ T := mul_mem hh' (inv_mem hh)
  -- `(u' h' y) (u h y)⁻¹ = v (h' h⁻¹)` with `v = u' (h' h⁻¹) u⁻¹ (h' h⁻¹)⁻¹ ∈ U`.
  have hconj : h' * h⁻¹ * u⁻¹ * (h' * h⁻¹)⁻¹ ∈ besselU ϱ T :=
    conj_mem_besselU_of_mem_besselS (besselH_le_besselS hd) (inv_mem hu)
  have h_eq : u' * (h' * h⁻¹ * u⁻¹ * (h' * h⁻¹)⁻¹) * (h' * h⁻¹) = u' * h' * y * (u * h * y)⁻¹ := by
    group
  exact mem_besselCongruenceSubgroup_of_besselU_mul (mul_mem hu' hconj) hd
    (h_eq ▸ mul_mem hy' (inv_mem hy))

open scoped Pointwise in
/-- **The `H`-parts of the elements of `U K_𝒪(g)` form one right coset of `H ∩ K_𝒪(g)`.** Given
one `h₀ ∈ H` and `u₀ ∈ U` with `u₀ h₀ y ∈ K_𝒪(g)`, the `h ∈ H` with `h y ∈ U K_𝒪(g)`, that is with
`u h y ∈ K_𝒪(g)` for some `u ∈ U`, are exactly the elements of the right coset `(H ∩ K_𝒪(g)) h₀`.
Without such a witness the set of these `h` may be empty. -/
theorem setOf_exists_mul_mem_besselCongruenceSubgroup_eq {𝒪 : Subring R} {g : Rˣ}
    {h₀ u₀ y : unitaryGroupOf (splitGram ϱ T)} (hh₀ : h₀ ∈ besselH ϱ T) (hu₀ : u₀ ∈ besselU ϱ T)
    (hy : u₀ * h₀ * y ∈ besselCongruenceSubgroup ϱ T 𝒪 g) :
    {h | h ∈ besselH ϱ T ∧ ∃ u ∈ besselU ϱ T, u * h * y ∈ besselCongruenceSubgroup ϱ T 𝒪 g} =
      MulOpposite.op h₀ • ((besselH ϱ T ⊓ besselCongruenceSubgroup ϱ T 𝒪 g :
        Subgroup (unitaryGroupOf (splitGram ϱ T))) : Set (unitaryGroupOf (splitGram ϱ T))) := by
  ext h
  rw [mem_rightCoset_iff, SetLike.mem_coe, Subgroup.mem_inf, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hh, u, hu, hu'⟩
    exact ⟨mul_mem hh (inv_mem hh₀),
      mul_inv_mem_besselCongruenceSubgroup hh₀ hh hu₀ hu hy hu'⟩
  · rintro ⟨hk, hk'⟩
    -- With `k = h h₀⁻¹ ∈ H ∩ K_𝒪(g)`, the element `k u₀ k⁻¹ ∈ U` works, since
    -- `(k u₀ k⁻¹) h y = k (u₀ h₀ y)`.
    have hconj : h * h₀⁻¹ * u₀ * (h * h₀⁻¹)⁻¹ ∈ besselU ϱ T :=
      conj_mem_besselU_of_mem_besselS (besselH_le_besselS hk) hu₀
    refine ⟨by simpa using mul_mem hk hh₀, _, hconj, ?_⟩
    have h_eq : h * h₀⁻¹ * u₀ * (h * h₀⁻¹)⁻¹ * h * y = h * h₀⁻¹ * (u₀ * h₀ * y) := by group
    exact h_eq ▸ mul_mem hk' hy

end TauCeti
