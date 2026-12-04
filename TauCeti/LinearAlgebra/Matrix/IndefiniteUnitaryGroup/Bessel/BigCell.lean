/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Heisenberg
import TauCeti.Data.Matrix.Mul

/-!
# The big cell of the split unitary group

Let `R` be a commutative ring with involution and `G_T` the unitary group of the split form
`J = TauCeti.splitGram ϱ T` of a hermitian middle block `T`, on the basis
`e₀, …, e_{ϱ-1}, x_i (i ∈ κ), z, e*₀, …, e*_{ϱ-1}`. Write `U = TauCeti.besselU ϱ T` for the
unipotent Bessel group, `H_l = TauCeti.floorFixingSubgroup ϱ T l` for the isometries fixing the
basis vectors of floor below `l`, `w_p = TauCeti.splitWeylElement l p T` for the Weyl element of the
first `l` hyperbolic pairs with unit parameters `p`, `δ_j(γ) = Matrix.frameMinor T γ j` for the
leading minors of the frame Gram matrix, and `K_𝒪(1) = TauCeti.besselCongruenceSubgroup ϱ T 𝒪 1`
for the isometries that, together with their inverses, have entries in a subring `𝒪`. This file
proves that the big cell of the double cosets `U \ G_T / U` is cut out by the leading minors:

* over a field, if `δ_j(γ) ≠ 0` for `j ≤ ϱ`, then `γ = u⁻¹ w_p σ u'` with `u, u' ∈ U` and
  `σ ∈ H_ϱ`;
* the factors `p`, `σ`, `u` and `u'` of such a decomposition are unique;
* integrally, if `𝒪` is a subring stable under the involution over which `J` is unimodular, `γ` lies
  in `K_𝒪(1)` and `δ_1(γ), …, δ_j(γ)` are units of `𝒪` for some `j ≤ ϱ`, then `γ = u⁻¹ w_p σ u'`
  with `u` and `u'` in `U ∩ K_𝒪(1)`, `σ ∈ H_j ∩ K_𝒪(1)`, `w_p` the Weyl element of the first `j`
  pairs and `p_a`, `p_a⁻¹ ∈ 𝒪` for `a < j`;
* if `u⁻¹ w_p σ u' ∈ K_𝒪(1)` with `u, u' ∈ U`, `σ ∈ H_ϱ`, `w_p` the Weyl element of all `ϱ` pairs
  and every `p_a⁻¹ ∈ 𝒪`, then `u`, `σ` and `u'` lie in `K_𝒪(1)`.

## Main results

* `TauCeti.exists_eq_inv_mul_splitWeylElement_mul_mul`: existence over a field.
* `TauCeti.eq_of_inv_mul_splitWeylElement_mul_mul_eq`: uniqueness of the factors.
* `TauCeti.exists_eq_inv_mul_splitWeylElement_mul_mul_of_mem_besselCongruenceSubgroup`: existence
  with integral factors.
* `TauCeti.mem_besselCongruenceSubgroup_of_inv_mul_splitWeylElement_mul_mul_mem`: the factors of an
  integral element of the big cell are integral.

## References

The statements and the plan of the proofs follow the Lean project grh-lean
(https://github.com/lsernau/grh-lean, `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0,
Copyright 2026 Anthropic, PBC), file `src/Lib/DiscreteSeries/Bruhat/BigCell.lean` (declarations
`New.Filling.exists_big_cell_decomp`, `New.Filling.big_cell_factors_unique`,
`New.Filling.exists_integral_big_cell_decomp`, `New.Filling.big_cell_factors_mem_intGL`,
`New.Filling.exists_eq_mul_floorWeyl_mul_of_mem_intGL`, `New.Filling.exists_pivot_mul_eq_one`,
`New.Filling.big_cell_column_eq`).
For the Bruhat decomposition and the Bessel data of a pair of unitary groups compare
* V. Platonov and A. Rapinchuk, *Algebraic groups and number theory* (1994), §7.1;
* W. T. Gan, B. H. Gross and D. Prasad, *Symplectic local root numbers, central critical
  L-values, and restriction problems in the representation theory of classical groups*,
  Astérisque 346 (2012).
-/

public section

open Matrix

namespace TauCeti

section BigCell

variable {R : Type*} [CommRing R] [StarRing R] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R} {𝒪 : Subring R}

/-- Let `𝒪` be a subring stable under `star` over which the split form is unimodular, and let
`s, σ ∈ H_a ∩ K_𝒪(1)` send `e_a` to the same vector. Then `σ = s σ' ν'` with
`σ' ∈ H_{a+1} ∩ K_𝒪(1)` and `ν' ∈ 𝒩_a ∩ K_𝒪(1)`. -/
private theorem exists_eq_mul_mul_of_mulVec_single_inl_eq (hT : T.IsHermitian)
    (h𝒪 : ∀ x ∈ 𝒪, star x ∈ 𝒪) (hJ : IsUnit (splitGram ϱ T)) (hJ𝒪 : splitGram ϱ T ∈ 𝒪.matrix)
    (hJ𝒪' : (splitGram ϱ T)⁻¹ ∈ 𝒪.matrix) {a : Fin ϱ} {s σ : unitaryGroupOf (splitGram ϱ T)}
    (hs : s ∈ floorFixingSubgroup ϱ T a) (hs𝒪 : s ∈ besselCongruenceSubgroup ϱ T 𝒪 1)
    (hσ : σ ∈ floorFixingSubgroup ϱ T a) (hσ𝒪 : σ ∈ besselCongruenceSubgroup ϱ T 𝒪 1)
    (h : ((s : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) *ᵥ
      Pi.single (.inl a) 1 =
      ((σ : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) *ᵥ
        Pi.single (.inl a) 1) :
    ∃ σ' ∈ floorFixingSubgroup ϱ T (a + 1) ⊓ besselCongruenceSubgroup ϱ T 𝒪 1,
    ∃ ν' ∈ floorUnipotent ϱ T a ⊓ besselCongruenceSubgroup ϱ T 𝒪 1, σ = s * σ' * ν' := by
  -- `g = s⁻¹ σ` lies in `Q_{a+1} ∩ H_a`, so it is `σ' ν'` with `σ' ∈ H_{a+1}` and `ν' ∈ 𝒩_a`
  set g := s⁻¹ * σ with hg_def
  have hg : g ∈ floorFixingSubgroup ϱ T a := mul_mem (inv_mem hs) hσ
  have hg𝒪 : g ∈ besselCongruenceSubgroup ϱ T 𝒪 1 := mul_mem (inv_mem hs𝒪) hσ𝒪
  have hga : ((g : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) *ᵥ
      Pi.single (.inl a) 1 = Pi.single (.inl a) 1 := by
    rw [hg_def, Subgroup.coe_mul, Units.val_mul, ← mulVec_mulVec, ← h, mulVec_mulVec,
      Subgroup.coe_inv, Units.inv_mul, one_mulVec]
  obtain ⟨σ', hσ', ν', hν', hgeq⟩ := exists_mem_floorFixingSubgroup_mul_mem_floorUnipotent hT
    (mem_partialUnitriangularSubgroup_succ_of_mem_floorFixingSubgroup hg
      (mulVec_single_one_eq_single_one_iff.1 hga)) hg
  -- `ν'⁻¹ e*_a = g⁻¹ e*_a`, as `σ'` fixes `e*_a`, so `ν'` is integral
  have hσ'e : ((σ' : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) *ᵥ
      Pi.single (.inr (.inr a)) 1 = Pi.single (.inr (.inr a)) 1 :=
    mulVec_single_one_eq_single_one_iff.2 fun i ↦
      (mem_floorFixingSubgroup ϱ T).1 hσ' i _ (by simp)
  have hν'inv : ν'⁻¹ = g⁻¹ * σ' := by rw [hgeq]; group
  have hσ'eq : σ' = g * ν'⁻¹ := by rw [hgeq]; group
  have hν'𝒪 : ν' ∈ besselCongruenceSubgroup ϱ T 𝒪 1 := by
    refine inv_mem_iff.1 (mem_besselCongruenceSubgroup_one_of_mem_floorUnipotent hT h𝒪 hJ hJ𝒪
      hJ𝒪' (inv_mem hν') fun i ↦ ?_)
    rw [hν'inv, Subgroup.coe_mul, Units.val_mul, ← mulVec_mulVec, hσ'e, mulVec_single_one,
      col_apply]
    exact Subring.mem_matrix.1 (mem_besselCongruenceSubgroup_one.1 (inv_mem hg𝒪)).1 i _
  have hσ'𝒪 : σ' ∈ besselCongruenceSubgroup ϱ T 𝒪 1 :=
    hσ'eq ▸ mul_mem hg𝒪 (inv_mem hν'𝒪)
  refine ⟨σ', ⟨hσ', hσ'𝒪⟩, ν', ⟨hν', hν'𝒪⟩, ?_⟩
  rw [mul_assoc, ← hgeq, hg_def, mul_inv_cancel_left]

/-- **One step of the elimination.** Let `𝒪` be a subring stable under `star` over which the split
form is unimodular, and let `σ ∈ H_a ∩ K_𝒪(1)` have the pivot `σ_{e*_a, e_a} = p_a`, where `p_b`
and `p_b⁻¹` lie in `𝒪` for `b ≤ a`. Then `w_p σ = ν w'_p σ' ν'`, where `w_p` and `w'_p` are the Weyl
elements of the first `a` and `a + 1` pairs, `ν, ν' ∈ 𝒩_a ∩ K_𝒪(1)` and `σ' ∈ H_{a+1} ∩ K_𝒪(1)`. -/
private theorem exists_splitWeylElement_mul_eq (hT : T.IsHermitian)
    (h𝒪 : ∀ x ∈ 𝒪, star x ∈ 𝒪) (hJ : IsUnit (splitGram ϱ T)) (hJ𝒪 : splitGram ϱ T ∈ 𝒪.matrix)
    (hJ𝒪' : (splitGram ϱ T)⁻¹ ∈ 𝒪.matrix) {a : Fin ϱ} {p : Fin ϱ → Rˣ}
    (hp : ∀ b : Fin ϱ, (b : ℕ) ≤ a → (p b : R) ∈ 𝒪 ∧ (((p b)⁻¹ : Rˣ) : R) ∈ 𝒪)
    {σ : unitaryGroupOf (splitGram ϱ T)} (hσ : σ ∈ floorFixingSubgroup ϱ T a)
    (hσ𝒪 : σ ∈ besselCongruenceSubgroup ϱ T 𝒪 1)
    (hpiv : ((σ : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R)
      (.inr (.inr a)) (.inl a) = p a) :
    ∃ ν ∈ floorUnipotent ϱ T a ⊓ besselCongruenceSubgroup ϱ T 𝒪 1,
    ∃ σ' ∈ floorFixingSubgroup ϱ T (a + 1) ⊓ besselCongruenceSubgroup ϱ T 𝒪 1,
    ∃ ν' ∈ floorUnipotent ϱ T a ⊓ besselCongruenceSubgroup ϱ T 𝒪 1,
      splitWeylElement a p T * σ = ν * splitWeylElement (a + 1) p T * σ' * ν' := by
  -- `ν ∈ 𝒩_a` sends `e*_a` to `p_a⁻¹ σ e_a`, and `w_a⁻¹ w_{a+1}` sends `e_a` to `p_a e*_a`
  obtain ⟨ν, hν, hνy⟩ := (bijOn_mulVec_eStar_floorUnipotent hT a).surjOn
    (smul_mulVec_single_inl_mem_of_mem_floorFixingSubgroup hσ hpiv)
  dsimp only at hνy
  have hνH := (mem_floorUnipotent.1 hν).1
  have hν𝒪 : ν ∈ besselCongruenceSubgroup ϱ T 𝒪 1 :=
    mem_besselCongruenceSubgroup_one_of_mem_floorUnipotent hT h𝒪 hJ hJ𝒪 hJ𝒪' hν fun i ↦ by
      rw [hνy, Pi.smul_apply, mulVec_single_one, col_apply, smul_eq_mul]
      exact mul_mem (hp a le_rfl).2
        (Subring.mem_matrix.1 (mem_besselCongruenceSubgroup_one.1 hσ𝒪).1 i _)
  have hX𝒪 : (splitWeylElement a p T)⁻¹ * splitWeylElement (a + 1) p T ∈
      besselCongruenceSubgroup ϱ T 𝒪 1 :=
    mul_mem (inv_mem (splitWeylElement_mem_besselCongruenceSubgroup_one h𝒪
      fun b hb ↦ hp b hb.le)) (splitWeylElement_mem_besselCongruenceSubgroup_one h𝒪
      fun b hb ↦ hp b (by omega))
  have hνX : (((ν * ((splitWeylElement a p T)⁻¹ * splitWeylElement (a + 1) p T) :
      unitaryGroupOf (splitGram ϱ T)) : GL (BesselIndex ϱ κ) R) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) *ᵥ Pi.single (.inl a) 1 =
      ((σ : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) *ᵥ
        Pi.single (.inl a) 1 := by
    rw [Subgroup.coe_mul, Units.val_mul, ← mulVec_mulVec,
      inv_splitWeylElement_mul_splitWeylElement_succ_mulVec_single_inl, mulVec_smul, hνy,
      smul_smul, Units.mul_inv, one_smul]
  obtain ⟨σ', hσ', ν', hν', hσeq⟩ := exists_eq_mul_mul_of_mulVec_single_inl_eq hT h𝒪 hJ hJ𝒪 hJ𝒪'
    (mul_mem hνH (inv_splitWeylElement_mul_splitWeylElement_succ_mem_floorFixingSubgroup p a))
    (mul_mem hν𝒪 hX𝒪) hσ hσ𝒪 hνX
  refine ⟨ν, ⟨hν, hν𝒪⟩, σ', hσ', ν', hν', ?_⟩
  -- `ν ∈ H_a` commutes with `w_a`
  calc splitWeylElement a p T * σ = splitWeylElement a p T * ν *
        ((splitWeylElement a p T)⁻¹ * splitWeylElement (a + 1) p T) * σ' * ν' := by
        rw [hσeq]; group
    _ = ν * splitWeylElement (a + 1) p T * σ' * ν' := by
        rw [(commute_splitWeylElement p hνH).eq]; group

/-- Let `u, u' ∈ U`, `σ ∈ H_a ∩ K_𝒪(1)` and `p_b ∈ 𝒪` for `b < a`. If the leading minor
`δ_{a+1}(u⁻¹ w_p σ u')`, for the Weyl element `w_p` of the first `a` pairs, is a unit of `𝒪`, then
the pivot `σ_{e*_a, e_a}` is a unit `x` of `R` with `x` and `x⁻¹` in `𝒪`. -/
private theorem exists_units_eq_pivot {a : Fin ϱ} {p : Fin ϱ → Rˣ}
    (hp : ∀ b : Fin ϱ, (b : ℕ) < a → (p b : R) ∈ 𝒪) {u u' σ : unitaryGroupOf (splitGram ϱ T)}
    (hu : u ∈ besselU ϱ T) (hu' : u' ∈ besselU ϱ T) (hσ : σ ∈ floorFixingSubgroup ϱ T a)
    (hσ𝒪 : σ ∈ besselCongruenceSubgroup ϱ T 𝒪 1)
    (hδ : ∃ d ∈ 𝒪, frameMinor T (((u⁻¹ * splitWeylElement a p T * σ * u' :
      unitaryGroupOf (splitGram ϱ T)) : GL (BesselIndex ϱ κ) R) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) ⟨a + 1, by omega⟩ * d = 1) :
    ∃ x : Rˣ, ((σ : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R)
      (.inr (.inr a)) (.inl a) = x ∧ (x : R) ∈ 𝒪 ∧ ((x⁻¹ : Rˣ) : R) ∈ 𝒪 := by
  obtain ⟨d, hd, hδd⟩ := hδ
  set x := ((σ : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R)
    (.inr (.inr a)) (.inl a) with hx
  -- `δ_{a+1}(u⁻¹ w_p σ u') = p₀ ⋯ p_{a-1} x`
  have hminor : frameMinor T (((u⁻¹ * splitWeylElement a p T * σ * u' :
      unitaryGroupOf (splitGram ϱ T)) : GL (BesselIndex ϱ κ) R) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) ⟨a + 1, by omega⟩ =
      (∏ b : Fin a, (p (Fin.castLE a.is_lt.le b) : R)) * x := by
    rw [frameMinor_inv_mul_splitWeylElement_mul_mul p hu hu' hσ _ (by simp) (by simp)]
    have hlast : Fin.castLE (by omega : (a : ℕ) + 1 ≤ ϱ) (Fin.last a) = a := Fin.ext (by simp)
    exact (Fin.prod_univ_castSucc _).trans (congrArg₂ (· * ·)
      (Finset.prod_congr rfl fun b _ ↦ by simp) (by simp only [hlast, hx]; simp))
  have hx1 : x * ((∏ b : Fin a, (p (Fin.castLE a.is_lt.le b) : R)) * d) = 1 := by
    rw [← hδd, hminor]
    ring
  obtain ⟨xu, hxu⟩ : IsUnit x := IsUnit.of_mul_eq_one _ hx1
  refine ⟨xu, hxu.symm, hxu ▸ Subring.mem_matrix.1 (mem_besselCongruenceSubgroup_one.1 hσ𝒪).1 _ _,
    ?_⟩
  rw [Units.inv_eq_of_mul_eq_one_right (hxu ▸ hx1)]
  exact mul_mem (prod_mem fun c _ ↦ hp _ (by simp)) hd

/-- **The big cell, with integral factors.** Let `T` be hermitian, let `𝒪` be a subring stable
under `star` over which the split form `J` is unimodular (`J` and `J⁻¹` have entries in `𝒪`), let
`γ ∈ K_𝒪(1)`, and let the leading minors `δ_i(γ)`, `i ≤ j ≤ ϱ`, be units of `𝒪`. Then
`γ = u⁻¹ w_p σ u'` with `u, u' ∈ U ∩ K_𝒪(1)`, `w_p` the Weyl element of the first `j` pairs,
`p_a, p_a⁻¹ ∈ 𝒪` for `a < j`, and `σ ∈ H_j ∩ K_𝒪(1)`. -/
theorem exists_eq_inv_mul_splitWeylElement_mul_mul_of_mem_besselCongruenceSubgroup
    (hT : T.IsHermitian) (h𝒪 : ∀ x ∈ 𝒪, star x ∈ 𝒪) (hJ : IsUnit (splitGram ϱ T))
    (hJ𝒪 : splitGram ϱ T ∈ 𝒪.matrix) (hJ𝒪' : (splitGram ϱ T)⁻¹ ∈ 𝒪.matrix)
    {γ : unitaryGroupOf (splitGram ϱ T)} (hγ : γ ∈ besselCongruenceSubgroup ϱ T 𝒪 1) {j : ℕ}
    (hj : j ≤ ϱ) (hδ : ∀ i : Fin (ϱ + 2), (i : ℕ) ≤ j → ∃ d ∈ 𝒪,
      frameMinor T ((γ : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R)
        i * d = 1) :
    ∃ u ∈ besselU ϱ T ⊓ besselCongruenceSubgroup ϱ T 𝒪 1,
    ∃ u' ∈ besselU ϱ T ⊓ besselCongruenceSubgroup ϱ T 𝒪 1,
    ∃ p : Fin ϱ → Rˣ, (∀ a : Fin ϱ, (a : ℕ) < j → (p a : R) ∈ 𝒪 ∧ (((p a)⁻¹ : Rˣ) : R) ∈ 𝒪) ∧
    ∃ σ ∈ floorFixingSubgroup ϱ T j ⊓ besselCongruenceSubgroup ϱ T 𝒪 1,
      γ = u⁻¹ * splitWeylElement j p T * σ * u' := by
  induction j with
  | zero =>
    have hw := splitWeylElement_mem_besselCongruenceSubgroup_one (T := T) (l := 0)
      (p := (1 : Fin ϱ → Rˣ)) h𝒪 fun a ha ↦ absurd ha (Nat.not_lt_zero _)
    exact ⟨1, one_mem _, 1, one_mem _, 1, fun a ha ↦ absurd ha (Nat.not_lt_zero _),
      (splitWeylElement 0 1 T)⁻¹ * γ, Subgroup.mem_inf.2 ⟨by simp, mul_mem (inv_mem hw) hγ⟩,
      by group⟩
  | succ j ih =>
    obtain ⟨u, hu, u', hu', p, hp, σ, hσ, rfl⟩ := ih (by omega) fun i hi ↦ hδ i (by omega)
    obtain ⟨hu, hu𝒪⟩ := Subgroup.mem_inf.1 hu
    obtain ⟨hu', hu'𝒪⟩ := Subgroup.mem_inf.1 hu'
    obtain ⟨hσ, hσ𝒪⟩ := Subgroup.mem_inf.1 hσ
    obtain ⟨a, rfl⟩ : ∃ a : Fin ϱ, (a : ℕ) = j := ⟨⟨j, by omega⟩, rfl⟩
    obtain ⟨xu, hxu, hxu𝒪, hxu𝒪'⟩ := exists_units_eq_pivot (fun b hb ↦ (hp b hb).1) hu hu' hσ hσ𝒪
      (hδ ⟨a + 1, by omega⟩ le_rfl)
    -- replace `p_a` by the pivot
    obtain ⟨p', hp'a, hp'b⟩ : ∃ p' : Fin ϱ → Rˣ, p' a = xu ∧ ∀ b, b ≠ a → p' b = p b :=
      ⟨Function.update p a xu, Function.update_self _ _ _,
        fun b hb ↦ Function.update_of_ne hb _ _⟩
    have hp' (b : Fin ϱ) (hb : (b : ℕ) ≤ a) : (p' b : R) ∈ 𝒪 ∧ (((p' b)⁻¹ : Rˣ) : R) ∈ 𝒪 := by
      obtain rfl | hba := eq_or_ne b a
      · rw [hp'a]
        exact ⟨hxu𝒪, hxu𝒪'⟩
      · rw [hp'b b hba]
        exact hp b (lt_of_le_of_ne hb fun h ↦ hba (Fin.ext h))
    have hw : splitWeylElement a p T = splitWeylElement a p' T :=
      splitWeylElement_congr fun b hb ↦ (hp'b b (fun h ↦ by simp [h] at hb)).symm
    obtain ⟨ν, ⟨hν, hν𝒪⟩, σ', ⟨hσ', hσ'𝒪⟩, ν', ⟨hν', hν'𝒪⟩, heq⟩ :=
      exists_splitWeylElement_mul_eq hT h𝒪 hJ hJ𝒪 hJ𝒪' hp' hσ hσ𝒪 (by rw [hp'a, hxu])
    have hνU := unipotentBelow_le_besselU _ (mem_floorUnipotent.1 hν).2
    have hν'U := unipotentBelow_le_besselU _ (mem_floorUnipotent.1 hν').2
    refine ⟨ν⁻¹ * u, Subgroup.mem_inf.2 ⟨mul_mem (inv_mem hνU) hu, mul_mem (inv_mem hν𝒪) hu𝒪⟩,
      ν' * u', Subgroup.mem_inf.2 ⟨mul_mem hν'U hu', mul_mem hν'𝒪 hu'𝒪⟩, p',
      fun b hb ↦ hp' b (Nat.lt_succ_iff.1 hb), σ', Subgroup.mem_inf.2 ⟨hσ', hσ'𝒪⟩, ?_⟩
    rw [hw, mul_assoc u⁻¹, heq]
    group

/-- Let `σ, σ' ∈ H_ϱ`, `y' ∈ U` and `w_p σ y' = y w_q σ'`, for the Weyl elements `w_p`, `w_q` of all
`ϱ` pairs. For `i` outside the `e*_c` with `c < b`, the entries at `(i, e_b)` of the two sides give
`y_{i, e*_b} q_b = p_b` if `i = e*_b`, and `y_{i, e*_b} q_b = 0` otherwise. -/
private theorem apply_eStar_mul_eq_of_splitWeylElement_mul_mul_eq {p q : Fin ϱ → Rˣ}
    {σ σ' y y' : unitaryGroupOf (splitGram ϱ T)} (hσ : σ ∈ floorFixingSubgroup ϱ T ϱ)
    (hσ' : σ' ∈ floorFixingSubgroup ϱ T ϱ) (hy' : y' ∈ besselU ϱ T)
    (h' : splitWeylElement ϱ p T * σ * y' = y * (splitWeylElement ϱ q T * σ')) (b : Fin ϱ)
    (i : BesselIndex ϱ κ) (hi : ∀ c : Fin ϱ, c < b → i ≠ .inr (.inr c)) :
    ((y : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) i
      (.inr (.inr b)) * q b = if i = .inr (.inr b) then (p b : R) else 0 := by
  have hR : (((y * (splitWeylElement ϱ q T * σ') : unitaryGroupOf (splitGram ϱ T)) :
      GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) i (.inl b) =
      ((y : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) i
        (.inr (.inr b)) * q b := by
    rw [Subgroup.coe_mul, Units.val_mul, Matrix.mul_apply,
      Finset.sum_eq_single (.inr (.inr b)) (fun k _ hk ↦ by
        rw [splitWeylElement_mul_apply_inl q hσ' k b.is_lt]; simp [hk]) (by simp),
      splitWeylElement_mul_apply_inl q hσ' _ b.is_lt]
    simp
  have hL : (((splitWeylElement ϱ p T * σ * y' : unitaryGroupOf (splitGram ϱ T)) :
      GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) i (.inl b) =
      if i = .inr (.inr b) then (p b : R) else 0 := by
    rw [Subgroup.coe_mul _ (splitWeylElement ϱ p T * σ), Units.val_mul, Matrix.mul_apply,
      Finset.sum_eq_single (.inl b) _ (by simp), splitWeylElement_mul_apply_inl p hσ _ b.is_lt,
      (mem_besselU_iff_forall_le ϱ T).1 hy' _ _ le_rfl, Matrix.one_apply_eq, mul_one]
    intro k _ hk
    by_cases hkb : (b : ℕ) ≤ splitLevel k
    · rw [(mem_besselU_iff_forall_le ϱ T).1 hy' _ _ (by simpa using hkb),
        Matrix.one_apply_ne hk, mul_zero]
    · obtain ⟨c, rfl⟩ := exists_eq_inl_of_splitLevel_lt (not_le.1 hkb) b.is_lt.le
      have hc : c < b := Fin.lt_def.2 (by simpa using hkb)
      rw [splitWeylElement_mul_apply_inl p hσ _ c.is_lt]
      simp [hi c hc]
  rw [← hR, ← hL, h']

/-- **The factors on the big cell are unique.** If `u⁻¹ w_p σ u' = v⁻¹ w_q σ' v'` with
`u, u', v, v' ∈ U`, `σ, σ' ∈ H_ϱ` and `w_p`, `w_q` the Weyl elements of all `ϱ` pairs, then `p = q`,
`σ = σ'`, `u = v` and `u' = v'`. -/
theorem eq_of_inv_mul_splitWeylElement_mul_mul_eq {p q : Fin ϱ → Rˣ}
    {u u' v v' σ σ' : unitaryGroupOf (splitGram ϱ T)} (hu : u ∈ besselU ϱ T)
    (hu' : u' ∈ besselU ϱ T) (hv : v ∈ besselU ϱ T) (hv' : v' ∈ besselU ϱ T)
    (hσ : σ ∈ floorFixingSubgroup ϱ T ϱ) (hσ' : σ' ∈ floorFixingSubgroup ϱ T ϱ)
    (h : u⁻¹ * splitWeylElement ϱ p T * σ * u' = v⁻¹ * splitWeylElement ϱ q T * σ' * v') :
    p = q ∧ σ = σ' ∧ u = v ∧ u' = v' := by
  have hy : u * v⁻¹ ∈ besselU ϱ T := mul_mem hu (inv_mem hv)
  have hy' : u' * v'⁻¹ ∈ besselU ϱ T := mul_mem hu' (inv_mem hv')
  have h' : splitWeylElement ϱ p T * σ * (u' * v'⁻¹) =
      u * v⁻¹ * (splitWeylElement ϱ q T * σ') :=
    calc _ = u * (u⁻¹ * splitWeylElement ϱ p T * σ * u') * v'⁻¹ := by group
      _ = u * v⁻¹ * (splitWeylElement ϱ q T * σ') := by rw [h]; group
  set y := u * v⁻¹
  set y' := u' * v'⁻¹
  have hcol := apply_eStar_mul_eq_of_splitWeylElement_mul_mul_eq hσ hσ' hy' h'
  -- so `y` fixes every `e*_b`, and `p = q`
  have hyfix (b : Fin ϱ) (i : BesselIndex ϱ κ) :
      ((y : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) i
        (.inr (.inr b)) = (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) i (.inr (.inr b)) := by
    have hzero (hi : ∀ c : Fin ϱ, c ≤ b → i ≠ .inr (.inr c)) :
        ((y : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) i
          (.inr (.inr b)) = (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) i
            (.inr (.inr b)) := by
      have h2 := hcol b i fun c hc ↦ hi c hc.le
      rw [Matrix.one_apply_ne (hi b le_rfl)]
      simpa [hi b le_rfl] using h2
    rcases i with d | m | d
    · exact hzero fun c _ ↦ by simp
    · exact hzero fun c _ ↦ by simp
    · by_cases hdb : d ≤ b
      · exact (mem_besselU_iff_forall_le ϱ T).1 hy _ _
          (by simp only [splitLevel_eStar]; have := Fin.le_def.1 hdb; omega)
      · exact hzero fun c hc h ↦ hdb (by cases h; exact hc)
  have hpq : p = q := funext fun b ↦ Units.ext <| by
    have h2 := hcol b (.inr (.inr b)) fun c hc h ↦ by cases h; exact lt_irrefl _ hc
    simpa [hyfix] using h2.symm
  subst hpq
  have hy1 : y = 1 := eq_one_of_mem_besselU_of_forall_apply_eStar hy hyfix
  have hy'σ : y' = σ⁻¹ * σ' := by
    rw [hy1, one_mul, mul_assoc] at h'
    exact eq_inv_mul_of_mul_eq (mul_left_cancel h')
  have hy'1 : y' = 1 := Subgroup.disjoint_def.1 (disjoint_floorFixingSubgroup_unipotentBelow ϱ)
    (hy'σ ▸ mul_mem (inv_mem hσ) hσ') ((unipotentBelow_eq_besselU le_rfl).ge hy')
  refine ⟨rfl, ?_, mul_inv_eq_one.1 hy1, mul_inv_eq_one.1 hy'1⟩
  rw [hy'1] at hy'σ
  exact inv_mul_eq_one.1 hy'σ.symm

/-- **The factors of an integral element of the big cell are integral.** Under the hypotheses of
`TauCeti.exists_eq_inv_mul_splitWeylElement_mul_mul_of_mem_besselCongruenceSubgroup` on `𝒪`, if
`u⁻¹ w_p σ u' ∈ K_𝒪(1)` with `u, u' ∈ U`, `σ ∈ H_ϱ`, `w_p` the Weyl element of all `ϱ` pairs and
every `p_a⁻¹ ∈ 𝒪`, then `u`, `σ` and `u'` lie in `K_𝒪(1)`. -/
theorem mem_besselCongruenceSubgroup_of_inv_mul_splitWeylElement_mul_mul_mem
    (hT : T.IsHermitian) (h𝒪 : ∀ x ∈ 𝒪, star x ∈ 𝒪) (hJ : IsUnit (splitGram ϱ T))
    (hJ𝒪 : splitGram ϱ T ∈ 𝒪.matrix) (hJ𝒪' : (splitGram ϱ T)⁻¹ ∈ 𝒪.matrix) {p : Fin ϱ → Rˣ}
    (hp : ∀ a, (((p a)⁻¹ : Rˣ) : R) ∈ 𝒪) {u u' σ : unitaryGroupOf (splitGram ϱ T)}
    (hu : u ∈ besselU ϱ T) (hu' : u' ∈ besselU ϱ T) (hσ : σ ∈ floorFixingSubgroup ϱ T ϱ)
    (h : u⁻¹ * splitWeylElement ϱ p T * σ * u' ∈ besselCongruenceSubgroup ϱ T 𝒪 1) :
    u ∈ besselCongruenceSubgroup ϱ T 𝒪 1 ∧ σ ∈ besselCongruenceSubgroup ϱ T 𝒪 1 ∧
      u' ∈ besselCongruenceSubgroup ϱ T 𝒪 1 := by
  -- for `i ≤ ϱ` the leading minors are the products `p₀ ⋯ p_{i-1}`, units of `𝒪`
  obtain ⟨v, hv, v', hv', q, -, τ, hτ, heq⟩ :=
    exists_eq_inv_mul_splitWeylElement_mul_mul_of_mem_besselCongruenceSubgroup hT h𝒪 hJ hJ𝒪
      hJ𝒪' h le_rfl fun i hi ↦ ⟨∏ a : Fin i, (((p (Fin.castLE hi a))⁻¹ : Rˣ) : R),
        prod_mem fun a _ ↦ hp _, by
          rw [frameMinor_inv_mul_splitWeylElement_mul_mul p hu hu' hσ i hi (by omega),
            ← Finset.prod_mul_distrib]
          exact Finset.prod_eq_one fun a _ ↦ by simp [(by omega : (a : ℕ) < ϱ)]⟩
  obtain ⟨hv, hv𝒪⟩ := Subgroup.mem_inf.1 hv
  obtain ⟨hv', hv'𝒪⟩ := Subgroup.mem_inf.1 hv'
  obtain ⟨hτ, hτ𝒪⟩ := Subgroup.mem_inf.1 hτ
  obtain ⟨-, rfl, rfl, rfl⟩ := eq_of_inv_mul_splitWeylElement_mul_mul_eq hu hu' hv hv' hσ hτ heq
  exact ⟨hv𝒪, hτ𝒪, hv'𝒪⟩

end BigCell

section Field

variable {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] {K : Type*} [Field K] [StarRing K]
  {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) K}

/-- **The big cell over a field.** Let `T` be hermitian over a field `K` with involution, with
invertible split form. If the leading minors `δ_j(γ)`, `j ≤ ϱ`, of `γ ∈ G_T` are nonzero, then
`γ = u⁻¹ w_p σ u'` with `u, u' ∈ U`, `w_p` the Weyl element of all `ϱ` pairs and `σ ∈ H_ϱ`. -/
theorem exists_eq_inv_mul_splitWeylElement_mul_mul (hT : T.IsHermitian)
    (hJ : IsUnit (splitGram ϱ T)) {γ : unitaryGroupOf (splitGram ϱ T)}
    (hδ : ∀ i : Fin (ϱ + 2), (i : ℕ) ≤ ϱ →
      frameMinor T ((γ : GL (BesselIndex ϱ κ) K) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K)
        i ≠ 0) :
    ∃ u ∈ besselU ϱ T, ∃ u' ∈ besselU ϱ T, ∃ p : Fin ϱ → Kˣ, ∃ σ ∈ floorFixingSubgroup ϱ T ϱ,
      γ = u⁻¹ * splitWeylElement ϱ p T * σ * u' := by
  have htop (M : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) : M ∈ (⊤ : Subring K).matrix :=
    Subring.mem_matrix.2 fun _ _ ↦ Subring.mem_top _
  obtain ⟨u, hu, u', hu', p, -, σ, hσ, h⟩ :=
    exists_eq_inv_mul_splitWeylElement_mul_mul_of_mem_besselCongruenceSubgroup hT
      (fun _ _ ↦ Subring.mem_top _) hJ (htop _) (htop _)
      (mem_besselCongruenceSubgroup_one.2 ⟨htop _, htop _⟩) le_rfl
      fun i hi ↦ ⟨_, Subring.mem_top _, mul_inv_cancel₀ (hδ i hi)⟩
  exact ⟨u, (Subgroup.mem_inf.1 hu).1, u', (Subgroup.mem_inf.1 hu').1, p, σ,
    (Subgroup.mem_inf.1 hσ).1, h⟩

end Field

end TauCeti
