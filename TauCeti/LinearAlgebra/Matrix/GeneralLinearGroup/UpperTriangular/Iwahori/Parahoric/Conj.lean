/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.ValuationSubring
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Triangular
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Normalizer

/-!
# Monomial conjugation between parahoric subgroups of `GL_m(K)`

Over a field `K` with valuation subring `A` and maximal ideal `𝔪 = IsLocalRing.maximalIdeal A`,
combining the entry formula `TauCeti.coe_permutationGL_mul_diagGL_inv_mul_mul_apply` with the
integral-lifting criterion between `GL m A` and `GL m K` yields a general valuation criterion for
monomial conjugation into the image of `TauCeti.parahoricSubgroup τ 𝔪`, a uniformizer criterion
between two parahoric subgroups, and the parahoric descent conjugation by
`diagGL (Pi.mulSingle i ϖ⁻¹)`.

## Main declarations

* `ValuationSubring.exists_map_eq_of_valuation_le_one_of_valuation_det_eq_one`: an element of
  `GL m K` with integral entries and determinant of valuation `1` lifts to `GL m A`.
* `ValuationSubring.valuation_det_map_eq_one`: the image of any element of `GL m A` in `GL m K`
  has determinant of valuation `1`.
* `ValuationSubring.permutationGL_mul_diagGL_inv_mul_mul_mem_map_parahoricSubgroup`: valuation
  criterion for conjugation by `permutationGL σ * diagGL t` into the image of
  `TauCeti.parahoricSubgroup τ 𝔪`.
* `ValuationSubring.permutationGL_mul_diagGL_inv_mul_mul_mem_map_parahoricSubgroup_of_uniformizer`:
  uniformizer criterion for conjugation by `permutationGL σ * diagGL t` between two parahoric
  subgroups.
* `ValuationSubring.conj_diagGL_mulSingle_inv_mem_map_parahoricSubgroup`: conjugation by
  `diagGL (Pi.mulSingle i ϖ⁻¹)` sends elements of the parahoric subgroup for
  `OrderDual.toDual (min · i)` with off-diagonal `i`-th column in `𝔪` into the parahoric subgroup
  obtained from it by moving index `i` to the bottom of the order (off-diagonal `i`-th row in `𝔪`,
  `i`-th column unconstrained, and remaining entries keeping the `OrderDual.toDual (min · i)`
  conditions).

## References

* Adapted from `New.conj_monomial_mem_blockParahoric_of_mem` and `New.conj_monomial_apply_self_mem`
  in `src/Lib/LocalGL/Iwahori/QuadraticRelation.lean` and
  `New.conj_diagGL_mulSingle_mem_blockParahoric` in
  `src/Lib/LocalGL/Iwahori/SphericalExponents.lean` of grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC), generalized from
  `GL_N` over a `ℤᵐ⁰`-valued field with `log` bounds to an arbitrary field `K`, valuation subring
  `A`, finite index type `m`, and linear-order labellings.
-/

public section

open Matrix

namespace ValuationSubring

open TauCeti

variable {K : Type*} [Field K] (A : ValuationSubring K)

/-- An element `c : GL m K` whose entries all have valuation at most `1` and whose determinant has
valuation `1` lifts to `GL m A`. -/
theorem exists_map_eq_of_valuation_le_one_of_valuation_det_eq_one {m : Type*} [Fintype m]
    [DecidableEq m] {c : GL m K}
    (hc : ∀ a b : m, A.valuation ((c : Matrix m m K) a b) ≤ 1)
    (hdet : A.valuation (c : Matrix m m K).det = 1) :
    ∃ k : GL m A, GeneralLinearGroup.map (algebraMap A K) k = c := by
  let M : Matrix m m A :=
    Matrix.of fun a b ↦ ⟨(c : Matrix m m K) a b, (A.valuation_le_one_iff _).mp (hc a b)⟩
  have hM_map : (algebraMap A K).mapMatrix M = (c : Matrix m m K) := by
    ext a b; simp [M]
  have hdet_eq : A.valuation (M.det : K) = 1 := by
    rw [← ValuationSubring.algebraMap_apply, RingHom.map_det, hM_map, hdet]
  have hdet_unit : IsUnit M.det := (A.valuation_eq_one_iff _).mpr hdet_eq
  exact ⟨GeneralLinearGroup.mk'' M hdet_unit, by ext a b; simpa using congr_fun₂ hM_map a b⟩

/-- The determinant of an element of `GL m A` mapped into `GL m K` has valuation `1`. -/
theorem valuation_det_map_eq_one {m : Type*} [Fintype m] [DecidableEq m] (k : GL m A) :
    A.valuation ((GeneralLinearGroup.map (algebraMap A K) k : GL m K) : Matrix m m K).det = 1 := by
  have hmap : ((GeneralLinearGroup.map (algebraMap A K) k : GL m K) : Matrix m m K).det =
      ((k : Matrix m m A).det : K) := by
    simpa using (RingHom.map_det (algebraMap A K) (k : Matrix m m A)).symm
  rw [hmap]
  exact A.valuation_unit (GeneralLinearGroup.det k)

/-- Valuation criterion for a monomial conjugate `(permutationGL σ * diagGL t)⁻¹ * g *
(permutationGL σ * diagGL t)` to lie in the image of `TauCeti.parahoricSubgroup τ (maximalIdeal A)`
in `GL m K`. -/
theorem permutationGL_mul_diagGL_inv_mul_mul_mem_map_parahoricSubgroup {m α : Type*} [Fintype m]
    [DecidableEq m] [LinearOrder α] (τ : m → α) (σ : Equiv.Perm m) (t : m → Kˣ) {g : GL m K}
    (hdet : A.valuation (g : Matrix m m K).det = 1)
    (hint : ∀ a b : m,
      A.valuation ((g : Matrix m m K) (σ a) (σ b)) * A.valuation (t b : K) ≤
        A.valuation (t a : K))
    (hlow : ∀ a b : m, τ a < τ b →
      A.valuation ((g : Matrix m m K) (σ a) (σ b)) * A.valuation (t b : K) <
        A.valuation (t a : K)) :
    (permutationGL (k := K) σ * diagGL t)⁻¹ * g * (permutationGL (k := K) σ * diagGL t) ∈
      (parahoricSubgroup τ (IsLocalRing.maximalIdeal A)).map
        (GeneralLinearGroup.map (algebraMap A K)) := by
  set c : GL m K :=
    (permutationGL (k := K) σ * diagGL t)⁻¹ * g * (permutationGL (k := K) σ * diagGL t)
  have hval (a b : m) : A.valuation ((c : Matrix m m K) a b) = (A.valuation (t a : K))⁻¹ *
      (A.valuation ((g : Matrix m m K) (σ a) (σ b)) * A.valuation (t b : K)) := by
    rw [coe_permutationGL_mul_diagGL_inv_mul_mul_apply, map_mul, map_mul,
      Units.val_inv_eq_inv_val, map_inv₀, mul_assoc]
  have hc_le (a b : m) : A.valuation ((c : Matrix m m K) a b) ≤ 1 := by
    rw [hval]
    exact (inv_mul_le_iff₀ (pos_iff_ne_zero.mpr (by simp))).mpr (by simpa using hint a b)
  have hcdet : A.valuation (c : Matrix m m K).det = 1 := by
    have hcdet' : GeneralLinearGroup.det c = GeneralLinearGroup.det g := by
      simp only [c, map_mul, map_inv, mul_right_comm _ (GeneralLinearGroup.det g), inv_mul_cancel,
        one_mul]
    have hcdet_eq : (c : Matrix m m K).det = (g : Matrix m m K).det := congrArg Units.val hcdet'
    rw [hcdet_eq, hdet]
  obtain ⟨k, hk⟩ := A.exists_map_eq_of_valuation_le_one_of_valuation_det_eq_one hc_le hcdet
  refine Subgroup.mem_map.mpr ⟨k, (mem_parahoricSubgroup ..).mpr fun a b hab ↦ ?_, hk⟩
  rw [A.valuation_lt_one_iff]
  have hlt : A.valuation ((c : Matrix m m K) a b) < 1 := by
    rw [hval, inv_mul_lt_iff₀ (pos_iff_ne_zero.mpr (by simp))]; simpa using hlow a b hab
  have hentry : (((k : Matrix m m A) a b : A) : K) = (c : Matrix m m K) a b := by
    simpa using congr_fun₂ (congrArg (fun x : GL m K ↦ (x : Matrix m m K)) hk) a b
  simpa [hentry] using hlt

/-- **Uniformizer criterion for monomial conjugation between parahoric subgroups.** Given a
uniformizer `ϖ : Kˣ` of `A` and `g` in the image of `parahoricSubgroup τ₂ (maximalIdeal A)`, the
conjugate `(permutationGL σ * diagGL t)⁻¹ * g * (permutationGL σ * diagGL t)` lies in the image of
`parahoricSubgroup τ₁ (maximalIdeal A)` whenever every nonzero entry `g (σ a) (σ b)` satisfies the
valuation-step inequality between `τ₂` and `τ₁`. -/
theorem permutationGL_mul_diagGL_inv_mul_mul_mem_map_parahoricSubgroup_of_uniformizer
    {m α β : Type*} [Fintype m] [DecidableEq m] [LinearOrder α] [LinearOrder β]
    (τ₁ : m → α) (τ₂ : m → β) (σ : Equiv.Perm m) (t : m → Kˣ) {ϖ : Kˣ}
    (hϖ : A.valuation (ϖ : K) < 1)
    (hϖ_max : ∀ x : K, A.valuation x < 1 → A.valuation x ≤ A.valuation (ϖ : K)) {g : GL m K}
    (hg : g ∈ (parahoricSubgroup τ₂ (IsLocalRing.maximalIdeal A)).map
      (GeneralLinearGroup.map (algebraMap A K)))
    (ht : ∀ a b : m, (g : Matrix m m K) (σ a) (σ b) = 0 ∨
      A.valuation (t b : K) * (if τ₂ (σ a) < τ₂ (σ b) then A.valuation (ϖ : K) else 1) ≤
        A.valuation (t a : K) * (if τ₁ a < τ₁ b then A.valuation (ϖ : K) else 1)) :
    (permutationGL (k := K) σ * diagGL t)⁻¹ * g * (permutationGL (k := K) σ * diagGL t) ∈
      (parahoricSubgroup τ₁ (IsLocalRing.maximalIdeal A)).map
        (GeneralLinearGroup.map (algebraMap A K)) := by
  obtain ⟨k, hk, rfl⟩ := Subgroup.mem_map.mp hg
  rw [mem_parahoricSubgroup] at hk
  have hstep (a b : m) (hle : A.valuation (t b : K) *
      (if τ₂ (σ a) < τ₂ (σ b) then A.valuation (ϖ : K) else 1) ≤
      A.valuation (t a : K) * (if τ₁ a < τ₁ b then A.valuation (ϖ : K) else 1)) :
      A.valuation (((k : Matrix m m A) (σ a) (σ b) : K)) * A.valuation (t b : K) ≤
        A.valuation (t a : K) * (if τ₁ a < τ₁ b then A.valuation (ϖ : K) else 1) := by
    have hentry : A.valuation (((k : Matrix m m A) (σ a) (σ b) : K)) ≤
        if τ₂ (σ a) < τ₂ (σ b) then A.valuation (ϖ : K) else 1 := by
      by_cases h : τ₂ (σ a) < τ₂ (σ b)
      · simp only [h, ↓reduceIte]
        exact hϖ_max _ ((A.valuation_lt_one_iff _).mp (hk (σ a) (σ b) h))
      · simp only [h, ↓reduceIte]
        exact (A.valuation_le_one_iff _).mpr ((k : Matrix m m A) (σ a) (σ b)).prop
    calc _ ≤ (if τ₂ (σ a) < τ₂ (σ b) then A.valuation (ϖ : K) else 1) * A.valuation (t b : K) := by
            gcongr
      _ = A.valuation (t b : K) * _ := mul_comm _ _
      _ ≤ _ := hle
  refine A.permutationGL_mul_diagGL_inv_mul_mul_mem_map_parahoricSubgroup τ₁ σ t
    (A.valuation_det_map_eq_one k) (fun a b ↦ ?_) (fun a b hab ↦ ?_)
  · rcases ht a b with h0 | hle
    · simp [h0]
    · refine (hstep a b hle).trans ?_
      by_cases h : τ₁ a < τ₁ b
      · simp only [h, ↓reduceIte]; exact mul_le_of_le_one_right' hϖ.le
      · simp only [h, ↓reduceIte, mul_one, le_rfl]
  · rcases ht a b with h0 | hle
    · simp [h0, pos_iff_ne_zero]
    · exact ((hstep a b hle).trans_eq (by simp only [hab, ↓reduceIte])).trans_lt
        (mul_lt_of_lt_one_right (pos_iff_ne_zero.mpr (by simp)) hϖ)

/-- Conjugating an element `p` of the parahoric subgroup for `OrderDual.toDual (min · i)` whose
off-diagonal entries in column `i` lie in `maximalIdeal A` by `diagGL (Pi.mulSingle i ϖ⁻¹)` (for a
uniformizer `ϖ`) lands in the parahoric subgroup obtained from it by moving index `i` to the bottom
of the order (`Function.update (fun a ↦ OrderDual.toDual (min a i : WithTop m)) i`
`(OrderDual.toDual ⊤)`): its off-diagonal entries in row `i` lie in `maximalIdeal A`, its column
`i` is unconstrained, and all other entries keep the `OrderDual.toDual (min · i)` conditions. -/
theorem conj_diagGL_mulSingle_inv_mem_map_parahoricSubgroup
    {m : Type*} [Fintype m] [LinearOrder m] (i : m) {ϖ : Kˣ}
    (hϖ : A.valuation (ϖ : K) < 1)
    (hϖ_max : ∀ x : K, A.valuation x < 1 → A.valuation x ≤ A.valuation (ϖ : K)) {p : GL m K}
    (hp : p ∈ (parahoricSubgroup (fun a : m ↦ OrderDual.toDual (min a i))
        (IsLocalRing.maximalIdeal A)).map (GeneralLinearGroup.map (algebraMap A K)))
    (hp_col : ∀ r ≠ i, A.valuation ((p : Matrix m m K) r i) < 1) :
    (diagGL (Pi.mulSingle i ϖ⁻¹))⁻¹ * p * diagGL (Pi.mulSingle i ϖ⁻¹) ∈
      (parahoricSubgroup
          (Function.update (fun a : m ↦ OrderDual.toDual ((min a i : m) : WithTop m)) i
            (OrderDual.toDual ⊤))
          (IsLocalRing.maximalIdeal A)).map (GeneralLinearGroup.map (algebraMap A K)) := by
  let τ₁ : m → (WithTop m)ᵒᵈ := Function.update
    (fun a : m ↦ OrderDual.toDual ((min a i : m) : WithTop m)) i (OrderDual.toDual ⊤)
  let τ₂ : m → (WithBot m)ᵒᵈ := Function.update
    (fun a : m ↦ OrderDual.toDual ((min a i : m) : WithBot m)) i (OrderDual.toDual ⊥)
  obtain ⟨k, hk, rfl⟩ := Subgroup.mem_map.mp hp
  rw [mem_parahoricSubgroup] at hk
  have hp₂ : GeneralLinearGroup.map (algebraMap A K) k ∈
      (parahoricSubgroup τ₂ (IsLocalRing.maximalIdeal A)).map
        (GeneralLinearGroup.map (algebraMap A K)) := by
    refine Subgroup.mem_map.mpr ⟨k, (mem_parahoricSubgroup ..).mpr fun a b hab ↦ ?_, rfl⟩
    by_cases ha : a = i
    · simp [τ₂, ha] at hab
    · by_cases hb : b = i
      · subst hb; exact (A.valuation_lt_one_iff _).mpr (by simpa using hp_col a ha)
      · exact hk a b (by simpa [τ₂, ha, hb] using hab)
  simpa only [map_one, one_mul] using
    A.permutationGL_mul_diagGL_inv_mul_mul_mem_map_parahoricSubgroup_of_uniformizer τ₁ τ₂ 1
      (Pi.mulSingle i ϖ⁻¹) hϖ hϖ_max hp₂ fun a b ↦ Or.inr <| by
        rcases eq_or_ne a i with ha | ha <;> rcases eq_or_ne b i with hb | hb
        · simp [τ₁, τ₂, ha, hb]
        · subst ha
          have hlt : τ₁ a < τ₁ b := by
            dsimp only [τ₁]; rw [Function.update_self, Function.update_of_ne hb]
            exact WithTop.coe_lt_top (min b a)
          have hnlt : ¬ τ₂ a < τ₂ b := by
            dsimp only [τ₂]; rw [Function.update_self]; exact not_lt_of_ge _root_.le_top
          simp [hb, hlt, hnlt, Units.val_inv_eq_inv_val, map_inv₀]
        · subst hb
          have hlt : τ₂ a < τ₂ b := by
            dsimp only [τ₂]; rw [Function.update_self, Function.update_of_ne ha]
            exact WithBot.bot_lt_coe (min a b)
          have hnlt : ¬ τ₁ a < τ₁ b := by
            dsimp only [τ₁]; rw [Function.update_self]; exact not_lt_of_ge _root_.bot_le
          simp [ha, hlt, hnlt, Units.val_inv_eq_inv_val, map_inv₀]
        · have hiff : τ₂ a < τ₂ b ↔ τ₁ a < τ₁ b := by simp [τ₁, τ₂, ha, hb]
          simp [ha, hb, hiff]

end ValuationSubring
