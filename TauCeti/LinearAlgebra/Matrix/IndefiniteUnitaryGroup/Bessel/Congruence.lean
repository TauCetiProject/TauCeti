/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.SubringCongruence
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.Basic

/-!
# Congruence subgroups of the split unitary group

For a subring `𝒪` and a unit `g`, the principal congruence subgroup
`TauCeti.besselCongruenceSubgroup ϱ T 𝒪 g` is the restriction of the matrix congruence subgroup to
the isometries of `TauCeti.splitGram ϱ T`. At level one, both the isometry and its inverse have
entries in `𝒪` (`TauCeti.mem_besselCongruenceSubgroup_one`). For integral unit parameters on the
exchanged pairs, `TauCeti.splitWeylElement_mem_besselCongruenceSubgroup_one` gives level-one
membership of the Weyl element when the involution preserves `𝒪`.

The theorem `TauCeti.setOf_exists_mul_mem_besselCongruenceSubgroup_eq` describes the interaction
with the Bessel subgroups `U` and `H`: if some `h₀ ∈ H` satisfies `h₀ y ∈ U K_𝒪(g)`, the set of
all such `h` is the right coset `(H ∩ K_𝒪(g)) h₀`.

## References

The entry and coset arguments follow the Lean project grh-lean (https://github.com/lsernau/grh-lean,
Apache 2.0, Copyright 2026 Anthropic, PBC), `src/Lib/DiscreteSeries/Bruhat/FloorGroups.lean`
(`New.besselH_apply_eq_or`, `New.mem_unitaryLevel_of_besselU_mul`,
`New.div_mem_unitaryLevel_of_besselU_mul`). Weyl integrality follows
`New.Filling.weylOn_mem_intGL` in `src/Lib/DiscreteSeries/Bruhat/BigCell.lean`.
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

/-- The Weyl matrix has entries in the subring if the two off-diagonal coefficients on each
exchanged hyperbolic pair belong to it. -/
theorem splitWeylMatrix_mem_matrix {μ : Type*} [DecidableEq μ] [Fintype μ] (l : ℕ)
    (p : Fin ϱ → Rˣ) {𝒪 : Subring R}
    (hp : ∀ a : Fin ϱ, (a : ℕ) < l → (p a : R) ∈ 𝒪 ∧ (((star (p a))⁻¹ : Rˣ) : R) ∈ 𝒪) :
    splitWeylMatrix (μ := μ) ϱ l p ∈ 𝒪.matrix := by
  refine Subring.mem_matrix.2 fun i j ↦ ?_
  rcases i with a | i | a <;> rcases j with b | j | b <;>
    simp [diagonal_apply, Matrix.one_apply] <;> split_ifs <;> simp_all

/-- For a subring `𝒪` stable under `star`, the Weyl element of the first `l` pairs lies in
`K_𝒪(1)` when `p_a` and `p_a⁻¹` lie in `𝒪` for `a < l`. -/
theorem splitWeylElement_mem_besselCongruenceSubgroup_one {𝒪 : Subring R}
    (h𝒪 : ∀ x ∈ 𝒪, star x ∈ 𝒪) {l : ℕ} {p : Fin ϱ → Rˣ}
    (hp : ∀ a : Fin ϱ, (a : ℕ) < l → (p a : R) ∈ 𝒪 ∧ (((p a)⁻¹ : Rˣ) : R) ∈ 𝒪) :
    splitWeylElement l p T ∈ besselCongruenceSubgroup ϱ T 𝒪 1 := by
  rw [mem_besselCongruenceSubgroup_one, splitWeylElement_inv, coe_splitWeylElement,
    coe_splitWeylElement]
  constructor
  · exact splitWeylMatrix_mem_matrix l p fun a ha ↦
      ⟨(hp a ha).1, by simpa only [Units.coe_star_inv] using h𝒪 _ (hp a ha).2⟩
  · exact splitWeylMatrix_mem_matrix l (star p) fun a ha ↦
      ⟨h𝒪 _ (hp a ha).1, by simpa using (hp a ha).2⟩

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
