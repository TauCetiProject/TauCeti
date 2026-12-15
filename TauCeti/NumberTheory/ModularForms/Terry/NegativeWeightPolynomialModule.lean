/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import TauCeti.NumberTheory.ModularForms.LevelOne.E4Discriminant
public import TauCeti.NumberTheory.ModularForms.LevelOne.WeaklyHolomorphic
public import TauCeti.NumberTheory.ModularForms.WeakForm

/-!
# Negative-weight level-one weak forms

For a negative even integer `k`, this file chooses the unique residue representative `k₀ = 4a + 6b`
with `a < 3` and `b < 2`, and writes `k = k₀ + 12ℓ`, where `ℓ < 0`. The canonical weak form
`sₖ = E₄ ^ a * E₆ ^ b * Δ ^ ℓ` generates all level-one weak forms of weight `k` freely over `ℂ[j]`.
-/

public noncomputable section

open Filter Polynomial Topology UpperHalfPlane ModularForm ModularFormClass EisensteinSeries
open scoped Manifold MatrixGroups

namespace TauCeti.ModularForm

/-- The level-one Eisenstein series `E₄` as a weak form. -/
theorem isWeakForm_E₄ : IsWeakForm ⊤ 4 E₄ := by
  have hmap : Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ)
      (⊤ : Subgroup SL(2, ℤ)) = 𝒮ℒ := Subgroup.map_top _
  let _ : ModularFormClass (ModularForm 𝒮ℒ 4)
      (Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ) (⊤ : Subgroup SL(2, ℤ))) 4 :=
    hmap.symm ▸ (inferInstance : ModularFormClass (ModularForm 𝒮ℒ 4) 𝒮ℒ 4)
  exact ModularFormClass.isWeakForm (Γ := (⊤ : Subgroup SL(2, ℤ))) E₄

/-- The level-one Eisenstein series `E₆` as a weak form. -/
theorem isWeakForm_E₆ : IsWeakForm ⊤ 6 E₆ := by
  have hmap : Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ)
      (⊤ : Subgroup SL(2, ℤ)) = 𝒮ℒ := Subgroup.map_top _
  let _ : ModularFormClass (ModularForm 𝒮ℒ 6)
      (Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ) (⊤ : Subgroup SL(2, ℤ))) 6 :=
    hmap.symm ▸ (inferInstance : ModularFormClass (ModularForm 𝒮ℒ 6) 𝒮ℒ 6)
  exact ModularFormClass.isWeakForm (Γ := (⊤ : Subgroup SL(2, ℤ))) E₆

/-- The canonical residue data attached to a negative even weight. -/
structure NegativeEvenWeightData (k : ℤ) : Type where
  /-- Exponent of `E₄`; it is one of `0, 1, 2`. -/
  a : ℕ
  /-- Exponent of `E₆`; it is one of `0, 1`. -/
  b : ℕ
  /-- The integral exponent of the discriminant. -/
  ell : ℤ
  a_lt_three : a < 3
  b_lt_two : b < 2
  weight_eq : k = 4 * a + 6 * b + 12 * ell
  ell_neg : ell < 0

namespace NegativeEvenWeightData

/-- Two canonical residue descriptions of the same weight agree. -/
theorem ext {k : ℤ} {d e : NegativeEvenWeightData k} : d = e := by
  cases d with
  | mk a b ell ha hb hw hell =>
    cases e with
    | mk a' b' ell' ha' hb' hw' hell' =>
      congr
      · omega
      · omega
      · omega

/-- Every negative even integer has canonical residue data. -/
theorem exists_of_even_of_neg (k : ℤ) (hk : Even k) (hkneg : k < 0) :
    Nonempty (NegativeEvenWeightData k) := by
  obtain ⟨t, rfl⟩ := hk
  by_cases h0 : 0 = (t * 2) % 12
  · exact ⟨0, 0, (t * 2) / 12, by omega, by omega, by omega, by omega⟩
  by_cases h2 : 2 = (t * 2) % 12
  · exact ⟨2, 1, ((t * 2) - 14) / 12, by omega, by omega, by omega, by omega⟩
  by_cases h4 : 4 = (t * 2) % 12
  · exact ⟨1, 0, ((t * 2) - 4) / 12, by omega, by omega, by omega, by omega⟩
  by_cases h6 : 6 = (t * 2) % 12
  · exact ⟨0, 1, ((t * 2) - 6) / 12, by omega, by omega, by omega, by omega⟩
  by_cases h8 : 8 = (t * 2) % 12
  · exact ⟨2, 0, ((t * 2) - 8) / 12, by omega, by omega, by omega, by omega⟩
  have h10 : 10 = (t * 2) % 12 := by omega
  exact ⟨1, 1, ((t * 2) - 10) / 12, by omega, by omega, by omega, by omega⟩

/-- The canonical residue data for a negative even integer. -/
def ofEvenNeg (k : ℤ) (hk : Even k) (hkneg : k < 0) : NegativeEvenWeightData k :=
  Classical.choice (exists_of_even_of_neg k hk hkneg)

/-- The canonical residue representative belongs to `{0, 4, 6, 8, 10, 14}`. -/
theorem residue_eq (d : NegativeEvenWeightData k) :
    4 * d.a + 6 * d.b = 0 ∨ 4 * d.a + 6 * d.b = 4 ∨
      4 * d.a + 6 * d.b = 6 ∨ 4 * d.a + 6 * d.b = 8 ∨
        4 * d.a + 6 * d.b = 10 ∨ 4 * d.a + 6 * d.b = 14 := by
  have ha := d.a_lt_three
  have hb := d.b_lt_two
  omega

/-- The canonical generator `sₖ = E₄ᵃ E₆ᵇ Δ^ℓ`. -/
@[expose] def generator (d : NegativeEvenWeightData k) (τ : ℍ) : ℂ :=
  E₄ τ ^ d.a * E₆ τ ^ d.b * discriminant τ ^ d.ell

/-- The discriminant factor of the canonical generator is nonzero on the upper half-plane. -/
theorem generator_eq (d : NegativeEvenWeightData k) (τ : ℍ) :
    d.generator τ = E₄ τ ^ d.a * E₆ τ ^ d.b * discriminant τ ^ d.ell :=
  rfl

/-- The canonical generator is a genuine weak form of its stated weight. -/
theorem isWeakForm_generator (d : NegativeEvenWeightData k) :
    IsWeakForm ⊤ k d.generator := by
  have hE4 : IsWeakForm ⊤ (4 * (d.a : ℤ)) (fun τ : ℍ ↦ E₄ τ ^ d.a) := by
    convert isWeakForm_E₄.pow d.a using 1
    ring
  have hE6 : IsWeakForm ⊤ (6 * (d.b : ℤ)) (fun τ : ℍ ↦ E₆ τ ^ d.b) := by
    convert isWeakForm_E₆.pow d.b using 1
    ring
  convert (hE4.mul hE6).mul (isWeakForm_discriminant_zpow d.ell) using 1
  · exact d.weight_eq
  · rfl

end NegativeEvenWeightData

/-- Evaluation of a polynomial at the modular invariant, as a function on `ℍ`. -/
@[expose] def aevalJ (P : ℂ[X]) (τ : ℍ) : ℂ := P.eval (j τ)

/-- A polynomial in `j` is a level-one weak form of weight zero. -/
theorem isWeakForm_aevalJ (P : ℂ[X]) : IsWeakForm ⊤ 0 (aevalJ P) := by
  have hj : IsWeakForm ⊤ 0 j := by
    have hE4cube : IsWeakForm ⊤ 12 (fun τ : ℍ ↦ E₄ τ ^ 3) := by
      convert isWeakForm_E₄.pow 3 using 1
      norm_num
    convert hE4cube.mul (isWeakForm_discriminant_zpow (-1)) using 1
    · norm_num
    · funext τ
      rw [j_apply]
      simp [div_eq_mul_inv]
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
      convert hp.add hq using 1
      funext τ
      exact eval_add
  | monomial n a =>
      convert (hj.pow n).smul a using 1
      · ring
      · ext τ
        simp [aevalJ]

/-- Multiplying the canonical generator by a polynomial in `j` gives a weak form of weight `k`. -/
theorem isWeakForm_generator_mul_aevalJ (d : NegativeEvenWeightData k) (P : ℂ[X]) :
    IsWeakForm ⊤ k (fun τ ↦ d.generator τ * aevalJ P τ) := by
  convert d.isWeakForm_generator.mul (isWeakForm_aevalJ P) using 1
  ring

/-- Distinct polynomials give distinct multiples of the canonical generator. -/
theorem generator_mul_aevalJ_injective (d : NegativeEvenWeightData k) :
    Function.Injective fun (P : ℂ[X]) (τ : ℍ) ↦ d.generator τ * aevalJ P τ := by
  intro P Q hPQ
  apply sub_eq_zero.mp
  apply eq_zero_of_infinite_isRoot
  refine ((infinite_range_j.sdiff (by simp : ({0, 1728} : Set ℂ).Finite)).mono ?_)
  rintro x ⟨⟨τ, rfl⟩, hx⟩
  have hE4 : E₄ τ ≠ 0 := by
    intro h
    exact hx (by simp [h])
  have hE6 : E₆ τ ≠ 0 := by
    intro h
    exact hx (by simp [h])
  have hs : d.generator τ ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hE4) (pow_ne_zero _ hE6))
      (zpow_ne_zero _ (discriminant_ne_zero τ))
  have h := mul_left_cancel₀ hs (congrFun hPQ τ)
  simpa [IsRoot, aevalJ, sub_eq_zero] using h

namespace NegativeEvenWeightData

/-- A standard monomial tends to its constant term after the lowest discriminant power has been
removed. -/
private theorem tendsto_basisMonomial (a b c : ℕ) :
    Tendsto (fun τ : ℍ ↦ E₄ τ ^ a * E₆ τ ^ b * discriminant τ ^ c) atImInfty
      (𝓝 (if c = 0 then 1 else 0)) := by
  have hΔ : Tendsto discriminant atImInfty (𝓝 0) := discriminant_isZeroAtImInfty
  simpa [zero_pow_eq] using
    (((tendsto_E_atImInfty (k := 4)).pow a).mul
      ((tendsto_E_atImInfty (k := 6)).pow b)).mul (hΔ.pow c)

/-- A relation among standard monomials of one weight, with a fixed power of `E₆`, has zero
coefficients. -/
private theorem eq_zero_of_basisMonomial_relation {b : ℕ} {w : ℤ} {l : ℕ × ℕ →₀ ℂ}
    (hl : ∀ ac ∈ l.support, 4 * (ac.1 : ℤ) + 12 * ac.2 = w)
    (h : ∀ τ : ℍ, Finsupp.linearCombination ℂ
      (fun ac : ℕ × ℕ ↦ E₄ τ ^ ac.1 * E₆ τ ^ b * discriminant τ ^ ac.2) l = 0) :
    l = 0 := by
  by_contra hne
  have hs : (l.support.image Prod.snd).Nonempty :=
    (Finsupp.support_nonempty_iff.2 hne).image _
  obtain ⟨⟨a₀, c₀⟩, h₀, hc₀⟩ := Finset.mem_image.1 ((l.support.image Prod.snd).min'_mem hs)
  have hle (ac : ℕ × ℕ) (hac : ac ∈ l.support) : c₀ ≤ ac.2 :=
    hc₀.trans_le (Finset.min'_le _ _ (Finset.mem_image_of_mem _ hac))
  let T : ℍ → ℂ := fun τ ↦
    ∑ ac ∈ l.support,
      l ac * (E₄ τ ^ ac.1 * E₆ τ ^ b * discriminant τ ^ (ac.2 - c₀))
  have hT (τ : ℍ) : T τ = 0 := by
    have hτ : discriminant τ ^ c₀ * T τ = 0 := by
      rw [← h τ, Finsupp.linearCombination_apply, Finsupp.sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ac hac ↦ ?_
      rw [smul_eq_mul, ← pow_mul_pow_sub _ (hle ac hac)]
      ring
    exact (mul_eq_zero.1 hτ).resolve_left (pow_ne_zero _ (discriminant_ne_zero τ))
  have hlim : Tendsto T atImInfty
      (𝓝 (∑ ac ∈ l.support, l ac * if ac.2 - c₀ = 0 then 1 else 0)) :=
    tendsto_finsetSum _ fun ac _ ↦ (tendsto_basisMonomial _ _ _).const_mul _
  have hsum := tendsto_nhds_unique (tendsto_const_nhds.congr fun τ ↦ (hT τ).symm) hlim
  rw [Finset.sum_eq_single (a₀, c₀) (fun ac hac hne ↦ ?_)
    (fun hmem ↦ absurd h₀ hmem)] at hsum
  · exact Finsupp.mem_support_iff.1 h₀ (by simpa using hsum.symm)
  · have hc : ac.2 ≠ c₀ := fun hc ↦ hne <| Prod.ext (by
      have h₁ := hl ac hac
      have h₂ := hl _ h₀
      dsimp only at h₂ ⊢
      omega) hc
    have : ac.2 - c₀ ≠ 0 := by have := hle ac hac; omega
    simp [this]

/-- For a fixed exponent of `E₆`, the standard `E₄`–`Δ` monomials of one weight are linearly
independent. -/
theorem linearIndepOn_basisMonomial (b : ℕ) (w : ℤ) :
    LinearIndepOn ℂ
      (fun ac : ℕ × ℕ ↦ fun τ : ℍ ↦
        E₄ τ ^ ac.1 * E₆ τ ^ b * discriminant τ ^ ac.2)
      {ac | 4 * (ac.1 : ℤ) + 12 * ac.2 = w} := by
  refine linearIndepOn_iff.2 fun l hl h ↦ eq_zero_of_basisMonomial_relation (b := b)
    (fun ac hac ↦ hl hac) fun τ ↦ ?_
  have := congrFun h τ
  simpa [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply] using this

/-- The standard holomorphic basis element obtained after clearing the pole of a negative-weight
weak form.  Its pointwise expression is
`E₄ ^ (a + 3r) * E₆ ^ b * Δ ^ (D - r)`. -/
def holomorphicBasis (d : NegativeEvenWeightData k) (D : ℕ) (r : Fin (D + 1)) :
    ModularForm 𝒮ℒ ((4 * d.a + 6 * d.b + 12 * D : ℕ) : ℤ) :=
  ModularForm.mcast (by push_cast; omega)
    (((E₄.pow (d.a + 3 * r)).mul (E₆.pow d.b)).mul
      ((CuspForm.discriminant : ModularForm 𝒮ℒ 12).pow (D - r)))

/-- Pointwise description of the standard holomorphic basis element. -/
theorem holomorphicBasis_apply (d : NegativeEvenWeightData k) (D : ℕ) (r : Fin (D + 1))
    (τ : ℍ) :
    d.holomorphicBasis D r τ =
      E₄ τ ^ (d.a + 3 * r) * E₆ τ ^ d.b * discriminant τ ^ (D - r) := by
  simp only [holomorphicBasis, ModularForm.mcast_apply, ModularForm.coe_mul,
    ModularForm.coe_pow, Pi.mul_apply, Pi.pow_apply]
  rfl

/-- The holomorphic weight obtained after clearing to depth `D` has exactly `D + 1`
degrees of freedom. -/
theorem finrank_holomorphicWeight (d : NegativeEvenWeightData k) (D : ℕ) :
    Module.finrank ℂ
      (ModularForm 𝒮ℒ ((4 * d.a + 6 * d.b + 12 * D : ℕ) : ℤ)) = D + 1 := by
  have hEven : Even (4 * d.a + 6 * d.b + 12 * D) :=
    ⟨2 * d.a + 3 * d.b + 6 * D, by omega⟩
  have hM := Module.finrank_eq_of_rank_eq
    (ModularForm.dimension_level_one (4 * d.a + 6 * d.b + 12 * D) hEven)
  rcases d.residue_eq with h | h | h | h | h | h <;>
    split_ifs at hM with hmod <;> simp [Nat.ModEq] at hmod <;> omega

/-- The standard holomorphic family is linearly independent. -/
theorem linearIndependent_holomorphicBasis (d : NegativeEvenWeightData k) (D : ℕ) :
    LinearIndependent ℂ (d.holomorphicBasis D) := by
  let p : Fin (D + 1) → ℕ × ℕ := fun r ↦ (d.a + 3 * r, D - r)
  have hp_mem (r : Fin (D + 1)) :
      p r ∈ {ac : ℕ × ℕ | 4 * (ac.1 : ℤ) + 12 * ac.2 = 4 * d.a + 12 * D} := by
    simp only [Set.mem_ofPred_eq, p]
    push_cast
    omega
  have hp_inj : Function.Injective p := by
    intro r s hrs
    apply Fin.ext
    have h := congrArg Prod.snd hrs
    simp only [p] at h
    omega
  have hfun : LinearIndependent ℂ (fun r : Fin (D + 1) ↦ fun τ : ℍ ↦
      E₄ τ ^ (d.a + 3 * r) * E₆ τ ^ d.b * discriminant τ ^ (D - r)) := by
    have hbase :=
      (linearIndepOn_basisMonomial d.b (4 * d.a + 12 * D)).linearIndependent.comp
        (fun r ↦ ⟨p r, hp_mem r⟩) (fun _ _ h ↦ hp_inj (Subtype.ext_iff.mp h))
    change LinearIndependent ℂ (fun r : Fin (D + 1) ↦ fun τ : ℍ ↦
      E₄ τ ^ (d.a + 3 * r) * E₆ τ ^ d.b * discriminant τ ^ (D - r)) at hbase
    exact hbase
  let coeLinear : ModularForm 𝒮ℒ ((4 * d.a + 6 * d.b + 12 * D : ℕ) : ℤ) →ₗ[ℂ]
      (ℍ → ℂ) :=
    { toFun := fun f ↦ f
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  apply LinearIndependent.of_comp coeLinear
  change LinearIndependent ℂ (fun r ↦ fun τ ↦ d.holomorphicBasis D r τ)
  convert hfun using 1
  ext r τ
  exact d.holomorphicBasis_apply D r τ

/-- The standard holomorphic family spans the entire cleared-weight space. -/
theorem span_holomorphicBasis_eq_top (d : NegativeEvenWeightData k) (D : ℕ) :
    Submodule.span ℂ (Set.range (d.holomorphicBasis D)) = ⊤ := by
  apply (d.linearIndependent_holomorphicBasis D).span_eq_top_of_card_eq_finrank
  simpa using (d.finrank_holomorphicWeight D).symm

/-- The standard holomorphic family, packaged as a basis. -/
def holomorphicBasisBasis (d : NegativeEvenWeightData k) (D : ℕ) :
    Module.Basis (Fin (D + 1)) ℂ
      (ModularForm 𝒮ℒ ((4 * d.a + 6 * d.b + 12 * D : ℕ) : ℤ)) :=
  Module.Basis.mk (d.linearIndependent_holomorphicBasis D)
    (d.span_holomorphicBasis_eq_top D).ge
/-- Every modular form in the cleared weight has a unique finite expansion in the standard
holomorphic basis. -/
theorem _root_.TauCeti.ModularForm.NegativeEvenWeightData.exists_eq_sum_holomorphicBasis
    (d : NegativeEvenWeightData k) (D : ℕ)
    (F : ModularForm 𝒮ℒ ((4 * d.a + 6 * d.b + 12 * D : ℕ) : ℤ)) :
    ∃ c : Fin (D + 1) → ℂ, F = ∑ r, c r • d.holomorphicBasis D r := by
  let B := d.holomorphicBasisBasis D
  refine ⟨fun r ↦ B.repr F r, ?_⟩
  simpa only [B, holomorphicBasisBasis, Module.Basis.mk_apply] using (B.sum_repr F).symm

/-- After multiplying by the clearing power of `Δ`, a monomial in `j` becomes the corresponding
standard holomorphic basis element.  The proof only divides by `Δ`, which has no zeros on `ℍ`;
it never divides by `E₄` or `E₆` at an elliptic point. -/
theorem generator_mul_jpow_mul_discriminant_pow (d : NegativeEvenWeightData k)
    (m D r : ℕ) (hD : (D : ℤ) = m + d.ell) (hr : r ≤ D) (τ : ℍ) :
    d.generator τ * j τ ^ r * discriminant τ ^ m =
      E₄ τ ^ (d.a + 3 * r) * E₆ τ ^ d.b * discriminant τ ^ (D - r) := by
  have hΔ : discriminant τ ≠ 0 := discriminant_ne_zero τ
  rw [generator, j_apply]
  have hpow : discriminant τ ^ d.ell * discriminant τ ^ m = discriminant τ ^ D := by
    change discriminant τ ^ d.ell * discriminant τ ^ (m : ℤ) =
      discriminant τ ^ (D : ℤ)
    rw [← zpow_add₀ hΔ, show d.ell + (m : ℤ) = D by omega]
  calc
    _ = E₄ τ ^ d.a * E₆ τ ^ d.b *
        (discriminant τ ^ d.ell * discriminant τ ^ m) *
          (E₄ τ ^ 3 / discriminant τ) ^ r := by ring
    _ = E₄ τ ^ d.a * E₆ τ ^ d.b * discriminant τ ^ D *
          (E₄ τ ^ 3 / discriminant τ) ^ r := by
      rw [hpow]
    _ = _ := by
      rw [div_pow]
      field_simp
      rw [← pow_mul]
      rw [← pow_mul_pow_sub _ hr]
      ring

/-- A weak form has cusp pole order at most `N` when multiplication by `Δⁿ` is an actual
holomorphic modular form. -/
def HasPoleAtMost (_d : NegativeEvenWeightData k) (N : ℕ) (f : ℍ → ℂ) : Prop :=
  ∃ F : ModularForm
      (Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ) (⊤ : Subgroup SL(2, ℤ)))
      (k + 12 * (N : ℤ)),
    (F : ℍ → ℂ) = fun τ ↦ f τ * discriminant τ ^ N
private theorem _root_.TauCeti.ModularForm.NegativeEvenWeightData.exists_polynomial_of_clear
    (d : NegativeEvenWeightData k) (m D : ℕ)
    (hD : (D : ℤ) = m + d.ell) {f : ℍ → ℂ}
    (F : ModularForm
      (Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ) (⊤ : Subgroup SL(2, ℤ)))
      (k + 12 * (m : ℤ)))
    (hF : (F : ℍ → ℂ) = fun τ ↦ f τ * discriminant τ ^ m) :
    ∃ P : ℂ[X], P.natDegree ≤ D ∧ f = fun τ ↦ d.generator τ * aevalJ P τ := by
  have hweight : k + 12 * (m : ℤ) =
      ((4 * d.a + 6 * d.b + 12 * D : ℕ) : ℤ) := by
    have hw := d.weight_eq
    push_cast
    omega
  let F' : ModularForm 𝒮ℒ ((4 * d.a + 6 * d.b + 12 * D : ℕ) : ℤ) :=
    ModularForm.mcast hweight F (Subgroup.map_top _).symm
  obtain ⟨c, hc⟩ := d.exists_eq_sum_holomorphicBasis D F'
  let P : ℂ[X] := ∑ r : Fin (D + 1), Polynomial.monomial r (c r)
  have hPdeg : P.natDegree ≤ D := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro r _
    exact (Polynomial.natDegree_monomial_le _).trans (Nat.le_of_lt_succ r.isLt)
  refine ⟨P, hPdeg, funext fun τ ↦ ?_⟩
  apply mul_right_cancel₀ (pow_ne_zero m (discriminant_ne_zero τ))
  calc
    f τ * discriminant τ ^ m = F τ := (congrFun hF τ).symm
    _ = F' τ := rfl
    _ = ∑ r : Fin (D + 1), c r * d.holomorphicBasis D r τ := by
      have hcfun := congrArg DFunLike.coe hc
      rw [← show (∑ r : Fin (D + 1), c r • d.holomorphicBasis D r) τ =
        ∑ r : Fin (D + 1), c r * d.holomorphicBasis D r τ by simp]
      exact congrFun hcfun τ
    _ = ∑ r : Fin (D + 1),
        c r * (d.generator τ * j τ ^ (r : ℕ) * discriminant τ ^ m) := by
      apply Finset.sum_congr rfl
      intro r _
      rw [d.holomorphicBasis_apply,
        ← d.generator_mul_jpow_mul_discriminant_pow m D r hD (by omega)]
    _ = (d.generator τ * aevalJ P τ) * discriminant τ ^ m := by
      simp only [P, aevalJ, eval_finsetSum, eval_monomial]
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro r _
      ring

/-- Every level-one weak form of the given negative even weight is a polynomial multiple of the
canonical generator.  Clearing by a sufficiently large power of `Δ` first puts the form in the
honest holomorphic basis, so the construction includes removability at both elliptic points. -/
theorem exists_eq_generator_mul_aevalJ (d : NegativeEvenWeightData k) {f : ℍ → ℂ}
    (hf : IsWeakForm ⊤ k f) :
    ∃ P : ℂ[X], f = fun τ ↦ d.generator τ * aevalJ P τ := by
  have hlarge : ∀ᶠ m : ℕ in atTop, Int.toNat (-d.ell) ≤ m :=
    eventually_ge_atTop (Int.toNat (-d.ell))
  obtain ⟨m, ⟨F, hF⟩, hm⟩ :=
    (hf.eventually_exists_modularForm_coe_eq_mul_discriminant_pow.and hlarge).exists
  have hell : d.ell ≤ 0 := d.ell_neg.le
  have hmZ : (Int.toNat (-d.ell) : ℤ) ≤ m := by exact_mod_cast hm
  have hnonneg : 0 ≤ (m : ℤ) + d.ell := by
    rw [Int.toNat_of_nonneg (neg_nonneg.mpr hell)] at hmZ
    omega
  let D := Int.toNat ((m : ℤ) + d.ell)
  have hD : (D : ℤ) = m + d.ell := Int.toNat_of_nonneg hnonneg
  obtain ⟨P, _, hP⟩ := d.exists_polynomial_of_clear m D hD F hF
  exact ⟨P, hP⟩

/-- The quotient by the forced elliptic factors has a holomorphic extension across all of `ℍ`.
The exponents `a` and `b` record the automorphy-forced orders at `rho` and `i`; away from the
zeros of the canonical generator, the extension is the literal quotient `f / generator`. -/
theorem exists_mdifferentiable_ellipticQuotientExtension
    (d : NegativeEvenWeightData k) {f : ℍ → ℂ} (hf : IsWeakForm ⊤ k f) :
    ∃ g : ℍ → ℂ, MDiff g ∧
      f = (fun tau ↦ E₄ tau ^ d.a * E₆ tau ^ d.b * discriminant tau ^ d.ell * g tau) ∧
      ∀ tau, d.generator tau ≠ 0 → g tau = f tau / d.generator tau := by
  obtain ⟨P, hP⟩ := d.exists_eq_generator_mul_aevalJ hf
  refine ⟨aevalJ P, Polynomial.mdifferentiable_aeval_j P, ?_, ?_⟩
  · simpa only [generator] using hP
  · intro tau hgen
    rw [congrFun hP tau]
    simp [hgen]

/-- The quotient extension is holomorphic at the order-three elliptic point `rho`. -/
theorem exists_mdifferentiableAt_rho_ellipticQuotientExtension
    (d : NegativeEvenWeightData k) {f : ℍ → ℂ} (hf : IsWeakForm ⊤ k f) :
    ∃ g : ℍ → ℂ, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g UpperHalfPlane.ρ ∧
      f = (fun tau ↦ E₄ tau ^ d.a * E₆ tau ^ d.b * discriminant tau ^ d.ell * g tau) ∧
      ∀ tau, d.generator tau ≠ 0 → g tau = f tau / d.generator tau := by
  obtain ⟨g, hg, hfactor, hquot⟩ := d.exists_mdifferentiable_ellipticQuotientExtension hf
  exact ⟨g, hg UpperHalfPlane.ρ, hfactor, hquot⟩

/-- The quotient extension is holomorphic at the order-two elliptic point `i`. -/
theorem exists_mdifferentiableAt_I_ellipticQuotientExtension
    (d : NegativeEvenWeightData k) {f : ℍ → ℂ} (hf : IsWeakForm ⊤ k f) :
    ∃ g : ℍ → ℂ, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g UpperHalfPlane.I ∧
      f = (fun tau ↦ E₄ tau ^ d.a * E₆ tau ^ d.b * discriminant tau ^ d.ell * g tau) ∧
      ∀ tau, d.generator tau ≠ 0 → g tau = f tau / d.generator tau := by
  obtain ⟨g, hg, hfactor, hquot⟩ := d.exists_mdifferentiable_ellipticQuotientExtension hf
  exact ⟨g, hg UpperHalfPlane.I, hfactor, hquot⟩

/-- The complex vector space of level-one weak forms of a fixed integral weight. -/
@[expose] def weakFormSpace (k : ℤ) : Submodule ℂ (ℍ → ℂ) where
  carrier := {f | IsWeakForm ⊤ k f}
  zero_mem' := isWeakForm_zero
  add_mem' hf hg := hf.add hg
  smul_mem' c _ hf := hf.smul c

/-- Polynomials act on weak forms by multiplication with their evaluations at `j`. -/
instance : SMul ℂ[X] (weakFormSpace k) where
  smul P f := ⟨aevalJ P * (f : ℍ → ℂ),
    (show IsWeakForm ⊤ k (aevalJ P * (f : ℍ → ℂ)) from by
      convert (isWeakForm_aevalJ P).mul f.property using 1
      ring)⟩

/-- The natural `ℂ[j]`-module structure on weak forms, presented as a `ℂ[X]`-module. -/
instance : Module ℂ[X] (weakFormSpace k) where
  one_smul f := by
    ext τ
    change aevalJ 1 τ * (f : ℍ → ℂ) τ = (f : ℍ → ℂ) τ
    simp [aevalJ]
  mul_smul P Q f := by
    ext τ
    change aevalJ (P * Q) τ * (f : ℍ → ℂ) τ =
      aevalJ P τ * (aevalJ Q τ * (f : ℍ → ℂ) τ)
    simp only [aevalJ, eval_mul]
    exact mul_assoc _ _ _
  smul_zero P := by
    ext τ
    change aevalJ P τ * 0 = 0
    ring
  smul_add P f g := by
    ext τ
    change aevalJ P τ * ((f : ℍ → ℂ) τ + (g : ℍ → ℂ) τ) =
      aevalJ P τ * (f : ℍ → ℂ) τ + aevalJ P τ * (g : ℍ → ℂ) τ
    ring
  add_smul P Q f := by
    ext τ
    change aevalJ (P + Q) τ * (f : ℍ → ℂ) τ =
      aevalJ P τ * (f : ℍ → ℂ) τ + aevalJ Q τ * (f : ℍ → ℂ) τ
    simp [aevalJ]
    ring
  zero_smul f := by
    ext τ
    change aevalJ 0 τ * (f : ℍ → ℂ) τ = 0
    simp [aevalJ]

/-- Multiplication by the canonical generator, as a `ℂ[j]`-linear map. -/
def generatorModuleMap (d : NegativeEvenWeightData k) :
    ℂ[X] →ₗ[ℂ[X]] weakFormSpace k where
  toFun P := ⟨fun τ ↦ d.generator τ * aevalJ P τ,
    isWeakForm_generator_mul_aevalJ d P⟩
  map_add' P Q := by
    ext τ
    change d.generator τ * aevalJ (P + Q) τ =
      d.generator τ * aevalJ P τ + d.generator τ * aevalJ Q τ
    simp [aevalJ]
    ring
  map_smul' P Q := by
    ext τ
    change d.generator τ * aevalJ (P * Q) τ =
      aevalJ P τ * (d.generator τ * aevalJ Q τ)
    simp [aevalJ]
    ring

/-- All level-one weak forms of negative even weight form a free rank-one `ℂ[j]`-module,
canonically generated by `sₖ`. -/
def generatorModuleEquiv (d : NegativeEvenWeightData k) :
    ℂ[X] ≃ₗ[ℂ[X]] weakFormSpace k :=
  LinearEquiv.ofBijective d.generatorModuleMap ⟨by
    intro P Q h
    apply generator_mul_aevalJ_injective d
    exact congrArg Subtype.val h, by
    rintro ⟨f, hf⟩
    obtain ⟨P, hP⟩ := d.exists_eq_generator_mul_aevalJ hf
    exact ⟨P, Subtype.ext hP.symm⟩⟩

/-- The weak-form module is free over `ℂ[j]`. -/
theorem free_weakFormSpace (d : NegativeEvenWeightData k) :
    Module.Free ℂ[X] (weakFormSpace k) :=
  Module.Free.of_equiv d.generatorModuleEquiv

/-- The weak-form module has rank one over `ℂ[j]`. -/
theorem rank_weakFormSpace (d : NegativeEvenWeightData k) :
    Module.rank ℂ[X] (weakFormSpace k) = 1 := by
  rw [← d.generatorModuleEquiv.rank_eq]
  exact Module.rank_self ℂ[X]

/-- The finite-dimensional subspace of weak forms whose cusp pole has order at most `N`. -/
@[expose] def boundedWeakFormSpace (d : NegativeEvenWeightData k) (N : ℕ) :
    Submodule ℂ (weakFormSpace k) where
  carrier := {f | d.HasPoleAtMost N (f : ℍ → ℂ)}
  zero_mem' := by
    refine ⟨0, ?_⟩
    ext τ
    simp
  add_mem' {f g} hf hg := by
    obtain ⟨F, hF⟩ := hf
    obtain ⟨G, hG⟩ := hg
    refine ⟨F + G, funext fun τ ↦ ?_⟩
    change F τ + G τ = ((f : ℍ → ℂ) τ + (g : ℍ → ℂ) τ) * discriminant τ ^ N
    rw [congrFun hF τ, congrFun hG τ]
    ring
  smul_mem' c f hf := by
    obtain ⟨F, hF⟩ := hf
    refine ⟨c • F, funext fun τ ↦ ?_⟩
    change c * F τ = (c * (f : ℍ → ℂ) τ) * discriminant τ ^ N
    rw [congrFun hF τ]
    ring

/-- The holomorphic modular form obtained by clearing the prescribed cusp pole. -/
noncomputable def clearPoleForm (d : NegativeEvenWeightData k) (N D : ℕ)
    (hD : (D : ℤ) = N + d.ell) (f : d.boundedWeakFormSpace N) :
    ModularForm 𝒮ℒ ((4 * d.a + 6 * d.b + 12 * D : ℕ) : ℤ) := by
  have hweight : k + 12 * (N : ℤ) =
      ((4 * d.a + 6 * d.b + 12 * D : ℕ) : ℤ) := by
    have hw := d.weight_eq
    push_cast
    omega
  exact ModularForm.mcast hweight (Classical.choose f.property) (Subgroup.map_top _).symm

theorem clearPoleForm_apply (d : NegativeEvenWeightData k) (N D : ℕ)
    (hD : (D : ℤ) = N + d.ell) (f : d.boundedWeakFormSpace N) (tau : ℍ) :
    d.clearPoleForm N D hD f tau =
      ((f : weakFormSpace k) : ℍ → ℂ) tau * discriminant tau ^ N := by
  exact congrFun (Classical.choose_spec f.property) tau

/-- Clearing poles is complex-linear. -/
noncomputable def clearPoleLinearMap (d : NegativeEvenWeightData k) (N D : ℕ)
    (hD : (D : ℤ) = N + d.ell) :
    d.boundedWeakFormSpace N →ₗ[ℂ]
      ModularForm 𝒮ℒ ((4 * d.a + 6 * d.b + 12 * D : ℕ) : ℤ) where
  toFun := d.clearPoleForm N D hD
  map_add' f g := by
    ext tau
    change d.clearPoleForm N D hD (f + g) tau =
      d.clearPoleForm N D hD f tau + d.clearPoleForm N D hD g tau
    rw [d.clearPoleForm_apply, d.clearPoleForm_apply, d.clearPoleForm_apply]
    change ((((f : weakFormSpace k) : ℍ → ℂ) tau +
      ((g : weakFormSpace k) : ℍ → ℂ) tau) * discriminant tau ^ N) =
      ((f : weakFormSpace k) : ℍ → ℂ) tau * discriminant tau ^ N +
        ((g : weakFormSpace k) : ℍ → ℂ) tau * discriminant tau ^ N
    ring
  map_smul' c f := by
    ext tau
    change d.clearPoleForm N D hD (c • f) tau = c * d.clearPoleForm N D hD f tau
    rw [d.clearPoleForm_apply, d.clearPoleForm_apply]
    change (c * ((f : weakFormSpace k) : ℍ → ℂ) tau) * discriminant tau ^ N =
      c * (((f : weakFormSpace k) : ℍ → ℂ) tau * discriminant tau ^ N)
    ring

/-- Clearing the pole identifies the bounded weak-form space with its holomorphic weight. -/
noncomputable def clearPoleLinearEquiv (d : NegativeEvenWeightData k) (N D : ℕ)
    (hD : (D : ℤ) = N + d.ell) :
    d.boundedWeakFormSpace N ≃ₗ[ℂ]
      ModularForm 𝒮ℒ ((4 * d.a + 6 * d.b + 12 * D : ℕ) : ℤ) :=
  LinearEquiv.ofBijective (d.clearPoleLinearMap N D hD) ⟨by
    intro f g h
    apply Subtype.ext
    apply Subtype.ext
    funext tau
    apply mul_right_cancel₀ (pow_ne_zero N (discriminant_ne_zero tau))
    have h' : d.clearPoleForm N D hD f = d.clearPoleForm N D hD g := h
    simpa only [← d.clearPoleForm_apply N D hD] using congrFun (congrArg DFunLike.coe h') tau, by
    intro G
    have hweight : k + 12 * (N : ℤ) =
        ((4 * d.a + 6 * d.b + 12 * D : ℕ) : ℤ) := by
      have hw := d.weight_eq
      push_cast
      omega
    let F : ModularForm
        (Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ) (⊤ : Subgroup SL(2, ℤ)))
        (k + 12 * (N : ℤ)) :=
      ModularForm.mcast hweight.symm G (Subgroup.map_top _)
    let g : ℍ → ℂ := fun tau ↦ F tau * discriminant tau ^ (-(N : ℤ))
    have hg : IsWeakForm ⊤ k g := by
      have hFweak : IsWeakForm ⊤ (k + 12 * (N : ℤ)) (F : ℍ → ℂ) :=
        ModularFormClass.isWeakForm F
      convert hFweak.mul (isWeakForm_discriminant_zpow (-(N : ℤ))) using 1
      ring
    let gf : weakFormSpace k := ⟨g, hg⟩
    have hgbound : d.HasPoleAtMost N g := by
      refine ⟨F, funext fun tau ↦ ?_⟩
      change F tau = (F tau * discriminant tau ^ (-(N : ℤ))) * discriminant tau ^ N
      rw [← zpow_natCast, mul_assoc, ← zpow_add₀ (discriminant_ne_zero tau)]
      simp
    let gb : d.boundedWeakFormSpace N := ⟨gf, hgbound⟩
    refine ⟨gb, ?_⟩
    change d.clearPoleForm N D hD gb = G
    ext tau
    rw [d.clearPoleForm_apply]
    change (F tau * discriminant tau ^ (-(N : ℤ))) * discriminant tau ^ N = G tau
    rw [← zpow_natCast, mul_assoc, ← zpow_add₀ (discriminant_ne_zero tau)]
    simp
    rfl⟩

/-- The exact dimension of the nonzero bounded space is `N + ell + 1`. -/
theorem finrank_boundedWeakFormSpace (d : NegativeEvenWeightData k) (N D : ℕ)
    (hD : (D : ℤ) = N + d.ell) :
    Module.finrank ℂ (d.boundedWeakFormSpace N) = D + 1 :=
  (d.clearPoleLinearEquiv N D hD).finrank_eq.trans (d.finrank_holomorphicWeight D)

/-- The bounded space basis `sₖ jʳ`, for `0 ≤ r ≤ N + ell`. -/
noncomputable def boundedBasis (d : NegativeEvenWeightData k) (N D : ℕ)
    (hD : (D : ℤ) = N + d.ell) : Module.Basis (Fin (D + 1)) ℂ (d.boundedWeakFormSpace N) :=
  (d.holomorphicBasisBasis D).map (d.clearPoleLinearEquiv N D hD).symm

theorem boundedBasis_apply (d : NegativeEvenWeightData k) (N D : ℕ)
    (hD : (D : ℤ) = N + d.ell) (r : Fin (D + 1)) (tau : ℍ) :
    (((d.boundedBasis N D hD r : d.boundedWeakFormSpace N) : weakFormSpace k) : ℍ → ℂ) tau =
      d.generator tau * j tau ^ (r : ℕ) := by
  apply mul_right_cancel₀ (pow_ne_zero N (discriminant_ne_zero tau))
  have hclear : d.clearPoleLinearEquiv N D hD (d.boundedBasis N D hD r) =
      d.holomorphicBasis D r := by
    simp [boundedBasis, holomorphicBasisBasis, Module.Basis.mk_apply]
  calc
    _ = d.clearPoleForm N D hD (d.boundedBasis N D hD r) tau :=
      (d.clearPoleForm_apply N D hD _ tau).symm
    _ = d.holomorphicBasis D r tau := congrFun (congrArg DFunLike.coe hclear) tau
    _ = (d.generator tau * j tau ^ (r : ℕ)) * discriminant tau ^ N := by
      rw [d.holomorphicBasis_apply,
        ← d.generator_mul_jpow_mul_discriminant_pow N D r hD (by omega)]

private noncomputable def deltaInt : PowerSeries ℤ :=
  PowerSeries.mk fun n ↦ Classical.choose (exists_discriminant_qExpansion_coeff_eq_intCast n)

private theorem map_deltaInt :
    PowerSeries.map (Int.castRingHom ℂ) deltaInt = qExpansion 1 discriminant := by
  ext n
  rw [PowerSeries.coeff_map]
  simp only [deltaInt, PowerSeries.coeff_mk]
  exact (Classical.choose_spec (exists_discriminant_qExpansion_coeff_eq_intCast n)).symm

private noncomputable def deltaTailInt : PowerSeries ℤ :=
  PowerSeries.mk fun n ↦ deltaInt.coeff (n + 1)

private theorem deltaInt_eq_X_mul_deltaTailInt :
    deltaInt = PowerSeries.X * deltaTailInt := by
  rw [PowerSeries.eq_X_mul_shift_add_const deltaInt]
  simp only [deltaTailInt]
  have hzero : deltaInt.constantCoeff = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp only [deltaInt, PowerSeries.coeff_mk]
    exact_mod_cast (Classical.choose_spec
      (exists_discriminant_qExpansion_coeff_eq_intCast 0)).symm.trans
        discriminant_qExpansion_coeff_zero
  rw [hzero]
  simp

private theorem deltaTailInt_constantCoeff : deltaTailInt.constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp only [deltaTailInt, PowerSeries.coeff_mk]
  simp only [deltaInt, PowerSeries.coeff_mk]
  exact_mod_cast (Classical.choose_spec
    (exists_discriminant_qExpansion_coeff_eq_intCast 1)).symm.trans
      discriminant_qExpansion_coeff_one

private theorem isUnit_deltaTailInt : IsUnit deltaTailInt := by
  rw [PowerSeries.isUnit_iff_constantCoeff, deltaTailInt_constantCoeff]
  exact isUnit_one

private theorem isUnit_deltaInt_laurent :
    IsUnit ((HahnSeries.ofPowerSeries ℤ ℤ) deltaInt) := by
  rw [deltaInt_eq_X_mul_deltaTailInt, map_mul]
  apply IsUnit.mul
  · refine ⟨{
      val := (HahnSeries.ofPowerSeries ℤ ℤ) PowerSeries.X
      inv := HahnSeries.single (-1) 1
      val_inv := ?_
      inv_val := ?_ }, rfl⟩
    · ext n
      rw [HahnSeries.ofPowerSeries_X, HahnSeries.single_mul_single]
      simp
    · ext n
      rw [HahnSeries.ofPowerSeries_X, HahnSeries.single_mul_single]
      simp
  · exact isUnit_deltaTailInt.map (HahnSeries.ofPowerSeries ℤ ℤ)

private theorem laurentQExpansion_discriminant_zpow_mem_int (m : ℤ) :
    UpperHalfPlane.laurentQExpansion 1 (fun tau ↦ discriminant tau ^ m) ∈
      (HahnSeries.mapRingHom (Int.castRingHom ℂ) :
        LaurentSeries ℤ →+* LaurentSeries ℂ).rangeS := by
  let u := isUnit_deltaInt_laurent.unit
  refine ⟨↑(u ^ m), ?_⟩
  change (HahnSeries.mapRingHom (Int.castRingHom ℂ)) ↑(u ^ m) =
    UpperHalfPlane.laurentQExpansion 1 ((fun tau ↦ discriminant tau) ^ m)
  rw [UpperHalfPlane.laurentQExpansion_zpow (f := fun tau ↦ discriminant tau)
    (ModularFormClass.analyticAt_cuspFunction_zero CuspForm.discriminant one_pos
      one_mem_strictPeriods_SL).meromorphicAt m]
  rw [UpperHalfPlane.laurentQExpansion_of_analyticAt (f := fun tau ↦ discriminant tau)
    (ModularFormClass.analyticAt_cuspFunction_zero CuspForm.discriminant one_pos
      one_mem_strictPeriods_SL)]
  let F : LaurentSeries ℤ →+* LaurentSeries ℂ :=
    HahnSeries.mapRingHom (Int.castRingHom ℂ)
  calc
    F ↑(u ^ m) = ↑(Units.map F.toMonoidHom (u ^ m)) := rfl
    _ = ↑((Units.map F.toMonoidHom u) ^ m) := by rw [map_zpow]
    _ = (F ↑u) ^ m := Units.val_zpow_eq_zpow_val _ _
    _ = _ := by
      rw [isUnit_deltaInt_laurent.unit_spec]
      rw [HahnSeries.mapRingHom_apply, HahnSeries.map_ofPowerSeries, map_deltaInt]

private noncomputable def eFourInt : PowerSeries ℤ :=
  1 + 240 * TauCeti.divisorSumSeries 3

private noncomputable def eSixInt : PowerSeries ℤ :=
  1 - 504 * TauCeti.divisorSumSeries 5

private theorem eFourInt_constantCoeff : eFourInt.constantCoeff = 1 := by
  simp [eFourInt]

private theorem eSixInt_constantCoeff : eSixInt.constantCoeff = 1 := by
  simp [eSixInt]

private theorem isUnit_eFourInt : IsUnit eFourInt := by
  rw [PowerSeries.isUnit_iff_constantCoeff, eFourInt_constantCoeff]
  exact isUnit_one

private theorem isUnit_eSixInt : IsUnit eSixInt := by
  rw [PowerSeries.isUnit_iff_constantCoeff, eSixInt_constantCoeff]
  exact isUnit_one

private noncomputable def standardPowerSeriesUnitInt (A B : ℕ) (m : ℤ) :
    (PowerSeries ℤ)ˣ :=
  isUnit_eFourInt.unit ^ A * isUnit_eSixInt.unit ^ B * isUnit_deltaTailInt.unit ^ m

private theorem constantCoeff_val_zpow_deltaTailUnit (m : ℤ) :
    (↑(isUnit_deltaTailInt.unit ^ m) : PowerSeries ℤ).constantCoeff = 1 := by
  let F : (PowerSeries ℤ)ˣ →* ℤˣ :=
    Units.map PowerSeries.constantCoeff.toMonoidHom
  have hu : F isUnit_deltaTailInt.unit = 1 := by
    apply Units.ext
    change deltaTailInt.constantCoeff = 1
    exact deltaTailInt_constantCoeff
  change (↑(F (isUnit_deltaTailInt.unit ^ m)) : ℤ) = 1
  rw [map_zpow, hu, one_zpow]
  rfl

private theorem standardPowerSeriesUnitInt_constantCoeff (A B : ℕ) (m : ℤ) :
    (↑(standardPowerSeriesUnitInt A B m) : PowerSeries ℤ).constantCoeff = 1 := by
  change PowerSeries.constantCoeff
    (↑(isUnit_eFourInt.unit ^ A * isUnit_eSixInt.unit ^ B *
      isUnit_deltaTailInt.unit ^ m) : PowerSeries ℤ) = 1
  simp only [Units.val_mul, Units.val_pow_eq_pow_val,
    map_mul, map_pow, isUnit_eFourInt.unit_spec, isUnit_eSixInt.unit_spec,
    eFourInt_constantCoeff, eSixInt_constantCoeff, constantCoeff_val_zpow_deltaTailUnit,
    one_pow, one_mul]

private theorem map_unit_zpow (F : PowerSeries ℤ →+* LaurentSeries ℂ)
    (u : (PowerSeries ℤ)ˣ) (m : ℤ) :
    F ↑(u ^ m) = (F ↑u) ^ m := by
  calc
    F ↑(u ^ m) = ↑(Units.map F.toMonoidHom (u ^ m)) := rfl
    _ = ↑((Units.map F.toMonoidHom u) ^ m) := by rw [map_zpow]
    _ = (F ↑u) ^ m := Units.val_zpow_eq_zpow_val _ _

private theorem laurentQExpansion_standardMonomial (A B : ℕ) (m : ℤ) :
    UpperHalfPlane.laurentQExpansion 1 (fun tau ↦
      E₄ tau ^ A * E₆ tau ^ B * discriminant tau ^ m) =
      HahnSeries.single m 1 *
        (HahnSeries.ofPowerSeries ℤ ℂ)
          (PowerSeries.map (Int.castRingHom ℂ)
            (↑(standardPowerSeriesUnitInt A B m) : PowerSeries ℤ)) := by
  have hE4an := ModularFormClass.analyticAt_cuspFunction_zero E₄ one_pos
    one_mem_strictPeriods_SL
  have hE6an := ModularFormClass.analyticAt_cuspFunction_zero E₆ one_pos
    one_mem_strictPeriods_SL
  have hDan := ModularFormClass.analyticAt_cuspFunction_zero CuspForm.discriminant one_pos
    one_mem_strictPeriods_SL
  change UpperHalfPlane.laurentQExpansion 1
      (((fun tau ↦ E₄ tau) ^ A) * ((fun tau ↦ E₆ tau) ^ B) *
        ((fun tau ↦ discriminant tau) ^ m)) = _
  rw [UpperHalfPlane.laurentQExpansion_mul
    (f := (fun tau ↦ E₄ tau) ^ A * (fun tau ↦ E₆ tau) ^ B)
    (g := (fun tau ↦ discriminant tau) ^ m)
    (UpperHalfPlane.meromorphicAt_cuspFunction_mul
      (UpperHalfPlane.meromorphicAt_cuspFunction_pow hE4an.meromorphicAt A)
      (UpperHalfPlane.meromorphicAt_cuspFunction_pow hE6an.meromorphicAt B))
    (UpperHalfPlane.meromorphicAt_cuspFunction_zpow hDan.meromorphicAt m)]
  rw [UpperHalfPlane.laurentQExpansion_mul
    (f := (fun tau ↦ E₄ tau) ^ A) (g := (fun tau ↦ E₆ tau) ^ B)
    (UpperHalfPlane.meromorphicAt_cuspFunction_pow hE4an.meromorphicAt A)
    (UpperHalfPlane.meromorphicAt_cuspFunction_pow hE6an.meromorphicAt B)]
  rw [UpperHalfPlane.laurentQExpansion_pow (f := fun tau ↦ E₄ tau) hE4an.meromorphicAt,
    UpperHalfPlane.laurentQExpansion_pow (f := fun tau ↦ E₆ tau) hE6an.meromorphicAt,
    UpperHalfPlane.laurentQExpansion_zpow (f := fun tau ↦ discriminant tau)
      hDan.meromorphicAt]
  rw [UpperHalfPlane.laurentQExpansion_of_analyticAt hE4an,
    UpperHalfPlane.laurentQExpansion_of_analyticAt hE6an,
    UpperHalfPlane.laurentQExpansion_of_analyticAt
      (f := fun tau ↦ discriminant tau) hDan]
  rw [qExpansion_E₄_eq, qExpansion_E₆_eq, ← map_deltaInt,
    deltaInt_eq_X_mul_deltaTailInt]
  simp only [map_mul, PowerSeries.map_X, HahnSeries.ofPowerSeries_X]
  rw [mul_zpow, ← LaurentSeries.val_unitX,
    ← Units.val_zpow_eq_zpow_val, LaurentSeries.val_unitX_zpow]
  change _ = HahnSeries.single m 1 * (HahnSeries.ofPowerSeries ℤ ℂ)
    (PowerSeries.map (Int.castRingHom ℂ)
      (↑(isUnit_eFourInt.unit ^ A * isUnit_eSixInt.unit ^ B *
        isUnit_deltaTailInt.unit ^ m) : PowerSeries ℤ))
  have hE4unit : (↑isUnit_eFourInt.unit : PowerSeries ℤ) = eFourInt :=
    isUnit_eFourInt.unit_spec
  have hE6unit : (↑isUnit_eSixInt.unit : PowerSeries ℤ) = eSixInt :=
    isUnit_eSixInt.unit_spec
  have hdelta :
      (HahnSeries.ofPowerSeries ℤ ℂ) (PowerSeries.map (Int.castRingHom ℂ)
        (↑(isUnit_deltaTailInt.unit ^ m) : PowerSeries ℤ)) =
        ((HahnSeries.ofPowerSeries ℤ ℂ)
          (PowerSeries.map (Int.castRingHom ℂ) deltaTailInt)) ^ m := by
    calc
      _ = (((HahnSeries.ofPowerSeries ℤ ℂ).comp
          (PowerSeries.map (Int.castRingHom ℂ)))
          (↑isUnit_deltaTailInt.unit : PowerSeries ℤ)) ^ m :=
        map_unit_zpow
          ((HahnSeries.ofPowerSeries ℤ ℂ).comp (PowerSeries.map (Int.castRingHom ℂ)))
          isUnit_deltaTailInt.unit m
      _ = _ := by
        rw [isUnit_deltaTailInt.unit_spec]
        rfl
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow]
  rw [hE4unit, hE6unit, hdelta]
  simp only [eFourInt, eSixInt]
  ring

private theorem laurentQExpansion_standardMonomial_coeff_self (A B : ℕ) (m : ℤ) :
    (UpperHalfPlane.laurentQExpansion 1 (fun tau ↦
      E₄ tau ^ A * E₆ tau ^ B * discriminant tau ^ m)).coeff m = 1 := by
  rw [laurentQExpansion_standardMonomial, HahnSeries.coeff_single_mul]
  simp only [sub_self, one_mul]
  calc
    _ = (PowerSeries.map (Int.castRingHom ℂ)
          (↑(standardPowerSeriesUnitInt A B m) : PowerSeries ℤ)).coeff 0 :=
      HahnSeries.ofPowerSeries_apply_coeff _ 0
    _ = 1 := by
      rw [PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply,
        standardPowerSeriesUnitInt_constantCoeff]
      simp

private theorem laurentQExpansion_standardMonomial_coeff_of_lt (A B : ℕ) (m : ℤ)
    {n : ℤ} (hn : n < m) :
    (UpperHalfPlane.laurentQExpansion 1 (fun tau ↦
      E₄ tau ^ A * E₆ tau ^ B * discriminant tau ^ m)).coeff n = 0 := by
  rw [laurentQExpansion_standardMonomial, HahnSeries.coeff_single_mul]
  rw [one_mul]
  rw [HahnSeries.ofPowerSeries_apply]
  apply HahnSeries.embDomain_of_notMem_range
  rintro ⟨a, ha⟩
  simp only [Nat.castOrderEmbedding_apply] at ha
  omega

private theorem laurentQExpansion_standardMonomial_mem_int (A B : ℕ) (m : ℤ) :
    UpperHalfPlane.laurentQExpansion 1 (fun tau ↦
      E₄ tau ^ A * E₆ tau ^ B * discriminant tau ^ m) ∈
      (HahnSeries.mapRingHom (Int.castRingHom ℂ) :
        LaurentSeries ℤ →+* LaurentSeries ℂ).rangeS := by
  rw [laurentQExpansion_standardMonomial]
  refine ⟨HahnSeries.single m 1 * (HahnSeries.ofPowerSeries ℤ ℤ)
    (↑(standardPowerSeriesUnitInt A B m) : PowerSeries ℤ), ?_⟩
  simp only [map_mul, HahnSeries.mapRingHom_apply, HahnSeries.map_ofPowerSeries]
  have hsingle : (HahnSeries.single m (1 : ℤ)).map (Int.castRingHom ℂ) =
      HahnSeries.single m (1 : ℂ) := by
    ext n
    by_cases h : n = m <;> simp [h]
  rw [hsingle]

private theorem meromorphicOrderAt_cuspFunction_discriminant_pow (N : ℕ) :
    meromorphicOrderAt (cuspFunction 1 (fun tau ↦ discriminant tau ^ N)) 0 = (N : ℤ) := by
  have hDan := ModularFormClass.analyticAt_cuspFunction_zero CuspForm.discriminant one_pos
    one_mem_strictPeriods_SL
  have hpowfun : (fun tau ↦ discriminant tau ^ N) = (fun tau ↦ discriminant tau) ^ N := by
    ext tau
    rfl
  have hpowmer : MeromorphicAt (cuspFunction 1 (fun tau ↦ discriminant tau ^ N)) 0 := by
    rw [hpowfun]
    exact UpperHalfPlane.meromorphicAt_cuspFunction_pow hDan.meromorphicAt N
  have hstandard : (fun tau ↦ discriminant tau ^ N) = fun tau ↦
      E₄ tau ^ 0 * E₆ tau ^ 0 * discriminant tau ^ (N : ℤ) := by
    funext tau
    simp
  rw [← UpperHalfPlane.orderTop_laurentQExpansion hpowmer]
  apply le_antisymm
  · apply HahnSeries.orderTop_le_of_coeff_ne_zero
    rw [hstandard]
    rw [laurentQExpansion_standardMonomial_coeff_self 0 0 (N : ℤ)]
    exact one_ne_zero
  · apply HahnSeries.le_orderTop_iff_forall.mpr
    intro n hn
    rw [hstandard]
    exact laurentQExpansion_standardMonomial_coeff_of_lt 0 0 (N : ℤ)
      (WithTop.coe_lt_coe.mp hn)

/-- Clearing a pole by `Delta ^ N` implies the native cusp-order lower bound `-N`. -/
theorem meromorphicOrderAt_cuspFunction_ge_neg_of_hasPoleAtMost
    (d : NegativeEvenWeightData k) {N : ℕ} {f : ℍ → ℂ} (hf : d.HasPoleAtMost N f) :
    ((-N : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (cuspFunction 1 f) 0 := by
  obtain ⟨F, hF⟩ := hf
  have hperiod : 1 ∈
      (Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ) (⊤ : Subgroup SL(2, ℤ))).strictPeriods := by
    simpa only [Subgroup.map_top] using one_mem_strictPeriods_SL
  have hFan := ModularFormClass.analyticAt_cuspFunction_zero F one_pos hperiod
  have hDan := ModularFormClass.analyticAt_cuspFunction_zero CuspForm.discriminant one_pos
    one_mem_strictPeriods_SL
  have hf_eq : f = fun tau ↦ F tau * discriminant tau ^ (-(N : ℤ)) := by
    funext tau
    apply mul_right_cancel₀ (pow_ne_zero N (discriminant_ne_zero tau))
    rw [congrFun hF tau]
    rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ (discriminant_ne_zero tau)]
    simp
  have hfmer : MeromorphicAt (cuspFunction 1 f) 0 := by
    rw [hf_eq]
    exact UpperHalfPlane.meromorphicAt_cuspFunction_mul hFan.meromorphicAt
      (UpperHalfPlane.meromorphicAt_cuspFunction_zpow hDan.meromorphicAt (-(N : ℤ)))
  have hDmer : MeromorphicAt (cuspFunction 1 (fun tau ↦ discriminant tau ^ N)) 0 :=
    UpperHalfPlane.meromorphicAt_cuspFunction_pow hDan.meromorphicAt N
  have heq : cuspFunction 1 (fun tau ↦ f tau * discriminant tau ^ N) =ᶠ[𝓝[≠] 0]
      cuspFunction 1 f * cuspFunction 1 (fun tau ↦ discriminant tau ^ N) :=
    UpperHalfPlane.cuspFunction_map₂_eventuallyEq (· * ·) f
      (fun tau ↦ discriminant tau ^ N)
  have hsum : 0 ≤ meromorphicOrderAt (cuspFunction 1 f) 0 + (N : ℤ) := by
    rw [← meromorphicOrderAt_cuspFunction_discriminant_pow N,
      ← meromorphicOrderAt_mul hfmer hDmer, ← meromorphicOrderAt_congr heq]
    rw [← hF]
    exact hFan.meromorphicOrderAt_nonneg
  cases ho : meromorphicOrderAt (cuspFunction 1 f) 0 using WithTop.recTopCoe with
  | top => simp
  | coe z =>
      rw [ho] at hsum
      norm_cast at hsum ⊢
      omega

private theorem isBoundedAtImInfty_of_tendsto_const {g : ℍ → ℂ} {c : ℂ}
    (h : Tendsto g atImInfty (𝓝 c)) : IsBoundedAtImInfty g := by
  have hevent : ∀ᶠ tau in atImInfty, dist (g tau) c < 1 :=
    (Metric.tendsto_nhds.1 h) 1 one_pos
  obtain ⟨A, hA⟩ := (atImInfty_mem _).mp hevent
  rw [isBoundedAtImInfty_iff]
  refine ⟨‖c‖ + 1, A, fun tau htau ↦ ?_⟩
  have hnorm : ‖g tau - c‖ < 1 := by
    simpa [dist_eq_norm] using hA tau htau
  apply le_of_lt
  calc
    ‖g tau‖ ≤ ‖g tau - c‖ + ‖c‖ := by
      simpa only [sub_add_cancel] using norm_add_le (g tau - c) c
    _ < 1 + ‖c‖ := by linarith
    _ = ‖c‖ + 1 := by ring

/-- The native cusp-order lower bound clears the prescribed pole by `Delta ^ N`. -/
theorem hasPoleAtMost_of_isWeakForm_of_meromorphicOrderAt_cuspFunction_ge_neg
    (d : NegativeEvenWeightData k) {N : ℕ} {f : ℍ → ℂ} (hf : IsWeakForm ⊤ k f)
    (hN : ((-N : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (cuspFunction 1 f) 0) :
    d.HasPoleAtMost N f := by
  let g : ℍ → ℂ := fun tau ↦ f tau * discriminant tau ^ N
  have hgweak : IsWeakForm ⊤ (k + 12 * (N : ℤ)) g := by
    convert hf.mul (isWeakForm_discriminant.pow N) using 1
    ring
  have hfmer : MeromorphicAt (cuspFunction 1 f) 0 := by
    have h := hf.meromorphicAt_cuspFunction_slash 1
    norm_num [SlashAction.slash_one, Subgroup.strictLevel_top] at h ⊢
    exact h
  have hDan := ModularFormClass.analyticAt_cuspFunction_zero CuspForm.discriminant one_pos
    one_mem_strictPeriods_SL
  have hDmer : MeromorphicAt (cuspFunction 1 (fun tau ↦ discriminant tau ^ N)) 0 :=
    UpperHalfPlane.meromorphicAt_cuspFunction_pow hDan.meromorphicAt N
  have hgmer : MeromorphicAt (cuspFunction 1 g) 0 := by
    exact UpperHalfPlane.meromorphicAt_cuspFunction_mul hfmer hDmer
  have heq : cuspFunction 1 g =ᶠ[𝓝[≠] 0]
      cuspFunction 1 f * cuspFunction 1 (fun tau ↦ discriminant tau ^ N) :=
    UpperHalfPlane.cuspFunction_map₂_eventuallyEq (· * ·) f
      (fun tau ↦ discriminant tau ^ N)
  have hgorder : 0 ≤ meromorphicOrderAt (cuspFunction 1 g) 0 := by
    rw [meromorphicOrderAt_congr heq, meromorphicOrderAt_mul hfmer hDmer,
      meromorphicOrderAt_cuspFunction_discriminant_pow]
    cases ho : meromorphicOrderAt (cuspFunction 1 f) 0 using WithTop.recTopCoe with
    | top => simp
    | coe z =>
        rw [ho] at hN
        norm_cast at hN ⊢
        omega
  have hseries : 0 ≤ (UpperHalfPlane.laurentQExpansion 1 g).orderTop := by
    rwa [UpperHalfPlane.orderTop_laurentQExpansion hgmer]
  have htendsto : Tendsto g atImInfty
      (𝓝 ((UpperHalfPlane.laurentQExpansion 1 g).coeff 0)) := by
    have hseries' : 0 ≤ (UpperHalfPlane.laurentQExpansion
        (⊤ : Subgroup SL(2, ℤ)).strictLevel
          (g ∣[(k + 12 * (N : ℤ))] (1 : SL(2, ℤ)))).orderTop := by
      norm_num [SlashAction.slash_one, Subgroup.strictLevel_top] at hseries ⊢
      exact hseries
    have h := hgweak.tendsto_slash_atImInfty 1 hseries'
    norm_num [SlashAction.slash_one, Subgroup.strictLevel_top] at h ⊢
    exact h
  exact exists_modularForm_coe_eq_iff.mpr ⟨hgweak, fun gamma ↦ by
    rw [hgweak.slash_eq gamma (Subgroup.mem_top gamma)]
    exact isBoundedAtImInfty_of_tendsto_const htendsto⟩

/-- The native Laurent expansion has no coefficient below the declared pole cutoff. -/
theorem laurentQExpansion_coeff_eq_zero_of_hasPoleAtMost
    {N : ℕ} {f : ℍ → ℂ}
    (hN : ((-N : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (cuspFunction 1 f) 0)
    {n : ℤ} (hn : n < -(N : ℤ)) :
    (UpperHalfPlane.laurentQExpansion 1 f).coeff n = 0 :=
  UpperHalfPlane.laurentQExpansion_coeff_eq_zero_of_lt_neg hN hn

/-- Below the minimal pole order, a cleared bounded weak form is zero. -/
private theorem eq_zero_of_clearedPoleAtMost_of_add_ell_neg (d : NegativeEvenWeightData k)
    {N : ℕ} {f : ℍ → ℂ} (hN : (N : ℤ) + d.ell < 0)
    (hf : d.HasPoleAtMost N f) : f = 0 := by
  obtain ⟨F, hF⟩ := hf
  have hweight : k + 12 * (N : ℤ) =
      (4 * d.a + 6 * d.b : ℕ) + 12 * ((N : ℤ) + d.ell) := by
    have hw := d.weight_eq
    push_cast at hw ⊢
    omega
  have hweight_cases : k + 12 * (N : ℤ) < 0 ∨ k + 12 * (N : ℤ) = 2 := by
    rcases d.residue_eq with h | h | h | h | h | h <;> omega
  have hFzero : (F : ℍ → ℂ) = 0 := by
    rcases hweight_cases with hneg | htwo
    · let F' : ModularForm 𝒮ℒ (k + 12 * (N : ℤ)) :=
        ModularForm.mcast rfl F (Subgroup.map_top _).symm
      have hz : F' = 0 :=
        rank_zero_iff_forall_zero.mp (ModularForm.levelOne_neg_weight_rank_zero hneg) F'
      change (F' : ℍ → ℂ) = 0
      simp [hz]
    · let F' : ModularForm 𝒮ℒ 2 :=
        ModularForm.mcast htwo F (Subgroup.map_top _).symm
      have hz : F' = 0 :=
        rank_zero_iff_forall_zero.mp ModularForm.levelOne_weight_two_rank_zero F'
      change (F' : ℍ → ℂ) = 0
      simp [hz]
  funext tau
  apply mul_right_cancel₀ (pow_ne_zero N (discriminant_ne_zero tau))
  simpa using congrFun (hF.symm.trans hFzero) tau

/-- Below the minimal pole order, a native bounded weak form is zero.  The boundary calculation
includes residue `14`, where clearing gives a level-one modular form of weight two. -/
theorem eq_zero_of_hasPoleAtMost_of_add_ell_neg (d : NegativeEvenWeightData k)
    {N : ℕ} {f : ℍ → ℂ} (hN : (N : ℤ) + d.ell < 0)
    (hf : IsWeakForm ⊤ k f)
    (hbound : ((-N : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (cuspFunction 1 f) 0) : f = 0 :=
  d.eq_zero_of_clearedPoleAtMost_of_add_ell_neg hN
    (d.hasPoleAtMost_of_isWeakForm_of_meromorphicOrderAt_cuspFunction_ge_neg hf hbound)

/-- The exact polynomial cutoff obtained from a native cusp-order bound.  No separate
nonnegativity hypothesis is needed: below the minimal pole order the form is zero. -/
theorem exists_eq_generator_mul_aevalJ_of_hasPoleAtMost (d : NegativeEvenWeightData k)
    {N : ℕ} {f : ℍ → ℂ} (hf : IsWeakForm ⊤ k f)
    (hbound : ((-N : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (cuspFunction 1 f) 0) :
    ∃ P : ℂ[X], P.natDegree ≤ Int.toNat ((N : ℤ) + d.ell) ∧
      f = fun τ ↦ d.generator τ * aevalJ P τ := by
  have hclear :=
    d.hasPoleAtMost_of_isWeakForm_of_meromorphicOrderAt_cuspFunction_ge_neg hf hbound
  by_cases hN : 0 ≤ (N : ℤ) + d.ell
  · obtain ⟨F, hF⟩ := hclear
    exact d.exists_polynomial_of_clear N _ (Int.toNat_of_nonneg hN) F hF
  · have hfzero : f = 0 :=
      d.eq_zero_of_clearedPoleAtMost_of_add_ell_neg (lt_of_not_ge hN) hclear
    refine ⟨0, by simp, ?_⟩
    rw [hfzero]
    funext tau
    simp [aevalJ]

/-- A canonical generator times a power of `j` is a standard Laurent monomial. -/
theorem generator_mul_jpow_eq_standardMonomial (d : NegativeEvenWeightData k) (r : ℕ)
    (tau : ℍ) :
    d.generator tau * j tau ^ r =
      E₄ tau ^ (d.a + 3 * r) * E₆ tau ^ d.b *
        discriminant tau ^ (d.ell - r) := by
  have hDelta : discriminant tau ≠ 0 := discriminant_ne_zero tau
  rw [generator, j_apply, div_pow, div_eq_mul_inv]
  have hDeltaPow : (discriminant tau ^ r)⁻¹ =
      discriminant tau ^ (-(r : ℤ)) := by
    rw [zpow_neg, zpow_natCast]
  calc
    _ = (E₄ tau ^ d.a * (E₄ tau ^ 3) ^ r) * E₆ tau ^ d.b *
        (discriminant tau ^ d.ell * (discriminant tau ^ r)⁻¹) := by ring
    _ = E₄ tau ^ (d.a + 3 * r) * E₆ tau ^ d.b *
        discriminant tau ^ (d.ell - r) := by
      rw [← pow_mul, ← pow_add, hDeltaPow, ← zpow_add₀ hDelta]
      congr 1

/-- The `r`th bounded basis vector has leading Laurent coefficient one in degree `ell - r`. -/
theorem boundedBasis_laurentQExpansion_coeff_self (d : NegativeEvenWeightData k)
    (N D : ℕ) (hD : (D : ℤ) = N + d.ell) (r : Fin (D + 1)) :
    (UpperHalfPlane.laurentQExpansion 1
      (((d.boundedBasis N D hD r : d.boundedWeakFormSpace N) :
        weakFormSpace k) : ℍ → ℂ)).coeff (d.ell - (r : ℕ)) = 1 := by
  have hfun :
      (((d.boundedBasis N D hD r : d.boundedWeakFormSpace N) :
        weakFormSpace k) : ℍ → ℂ) = fun tau ↦
          E₄ tau ^ (d.a + 3 * (r : ℕ)) * E₆ tau ^ d.b *
            discriminant tau ^ (d.ell - (r : ℕ)) := by
    funext tau
    rw [d.boundedBasis_apply, d.generator_mul_jpow_eq_standardMonomial]
  rw [hfun]
  exact laurentQExpansion_standardMonomial_coeff_self _ _ _

/-- All Laurent coefficients below the leading degree of a bounded basis vector vanish. -/
theorem boundedBasis_laurentQExpansion_coeff_of_lt (d : NegativeEvenWeightData k)
    (N D : ℕ) (hD : (D : ℤ) = N + d.ell) (r : Fin (D + 1))
    {n : ℤ} (hn : n < d.ell - (r : ℕ)) :
    (UpperHalfPlane.laurentQExpansion 1
      (((d.boundedBasis N D hD r : d.boundedWeakFormSpace N) :
        weakFormSpace k) : ℍ → ℂ)).coeff n = 0 := by
  have hfun :
      (((d.boundedBasis N D hD r : d.boundedWeakFormSpace N) :
        weakFormSpace k) : ℍ → ℂ) = fun tau ↦
          E₄ tau ^ (d.a + 3 * (r : ℕ)) * E₆ tau ^ d.b *
            discriminant tau ^ (d.ell - (r : ℕ)) := by
    funext tau
    rw [d.boundedBasis_apply, d.generator_mul_jpow_eq_standardMonomial]
  rw [hfun]
  exact laurentQExpansion_standardMonomial_coeff_of_lt _ _ _ hn

/-- Multiplying the canonical generator by an integral polynomial in `j` preserves integral
Laurent coefficients at the cusp. -/
theorem generator_mul_integralPolynomial_laurentQExpansion_coeff_mem
    (d : NegativeEvenWeightData k) (P : ℤ[X]) (n : ℤ) :
    (UpperHalfPlane.laurentQExpansion 1 (fun tau ↦
      d.generator tau * aeval (j tau) P)).coeff n ∈ (Int.castRingHom ℂ).range := by
  have hE4an := ModularFormClass.analyticAt_cuspFunction_zero E₄ one_pos
    one_mem_strictPeriods_SL
  have hE6an := ModularFormClass.analyticAt_cuspFunction_zero E₆ one_pos
    one_mem_strictPeriods_SL
  have hDan := ModularFormClass.analyticAt_cuspFunction_zero CuspForm.discriminant one_pos
    one_mem_strictPeriods_SL
  have hg : MeromorphicAt (cuspFunction 1 (fun tau ↦
      E₄ tau ^ d.a * E₆ tau ^ d.b * discriminant tau ^ d.ell)) 0 :=
    UpperHalfPlane.meromorphicAt_cuspFunction_mul
      (UpperHalfPlane.meromorphicAt_cuspFunction_mul
        (UpperHalfPlane.meromorphicAt_cuspFunction_pow hE4an.meromorphicAt d.a)
        (UpperHalfPlane.meromorphicAt_cuspFunction_pow hE6an.meromorphicAt d.b))
      (UpperHalfPlane.meromorphicAt_cuspFunction_zpow hDan.meromorphicAt d.ell)
  have hP := Polynomial.meromorphicAt_cuspFunction_aeval_j P
  have hseries : UpperHalfPlane.laurentQExpansion 1 (fun tau ↦
      d.generator tau * aeval (j tau) P) ∈
      (HahnSeries.mapRingHom (Int.castRingHom ℂ) :
        LaurentSeries ℤ →+* LaurentSeries ℂ).rangeS := by
    simp only [generator]
    change UpperHalfPlane.laurentQExpansion 1
      ((fun tau ↦ E₄ tau ^ d.a * E₆ tau ^ d.b * discriminant tau ^ d.ell) *
        fun tau ↦ aeval (j tau) P) ∈ _
    rw [UpperHalfPlane.laurentQExpansion_mul hg hP]
    exact mul_mem (laurentQExpansion_standardMonomial_mem_int d.a d.b d.ell)
      (HahnSeries.mem_map_rangeS.mpr fun m ↦
        Polynomial.laurentQExpansion_aeval_j_coeff_mem P m)
  exact (HahnSeries.mem_map_rangeS.mp hseries) n

/-- Canonical residue data in weight `-12`. -/
def weightNegTwelveData : NegativeEvenWeightData (-12) :=
  ⟨0, 0, -1, by omega, by omega, by omega, by omega⟩

/-- Canonical residue data in weight `-2`. -/
def weightNegTwoData : NegativeEvenWeightData (-2) :=
  ⟨1, 1, -1, by omega, by omega, by omega, by omega⟩

/-- Canonical residue data in weight `-10`. -/
def weightNegTenData : NegativeEvenWeightData (-10) :=
  ⟨2, 1, -2, by omega, by omega, by omega, by omega⟩

@[simp] theorem weightNegTwelveData_generator (tau : ℍ) :
    weightNegTwelveData.generator tau = discriminant tau ^ (-1 : ℤ) := by
  simp [weightNegTwelveData, generator]

@[simp] theorem weightNegTwoData_generator (tau : ℍ) :
    weightNegTwoData.generator tau = E₄ tau * E₆ tau * discriminant tau ^ (-1 : ℤ) := by
  simp [weightNegTwoData, generator]

@[simp] theorem weightNegTenData_generator (tau : ℍ) :
    weightNegTenData.generator tau = E₄ tau ^ 2 * E₆ tau * discriminant tau ^ (-2 : ℤ) := by
  simp [weightNegTenData, generator]

/-- Every weight `-12` level-one weak form is `Δ⁻¹ P(j)`. -/
theorem exists_eq_discriminant_zpow_neg_one_mul_aevalJ {f : ℍ → ℂ}
    (hf : IsWeakForm ⊤ (-12) f) :
    ∃ P : ℂ[X], f = fun tau ↦ discriminant tau ^ (-1 : ℤ) * aevalJ P tau := by
  simpa using weightNegTwelveData.exists_eq_generator_mul_aevalJ hf

/-- Every weight `-2` level-one weak form is `(E₄ E₆ / Δ) P(j)`. -/
theorem exists_eq_E₄_mul_E₆_mul_discriminant_zpow_neg_one_mul_aevalJ {f : ℍ → ℂ}
    (hf : IsWeakForm ⊤ (-2) f) :
    ∃ P : ℂ[X], f = fun tau ↦
      E₄ tau * E₆ tau * discriminant tau ^ (-1 : ℤ) * aevalJ P tau := by
  simpa only [weightNegTwoData_generator] using
    weightNegTwoData.exists_eq_generator_mul_aevalJ hf

/-- Every weight `-10` level-one weak form is `(E₄² E₆ / Δ²) P(j)`. -/
theorem exists_eq_E₄_sq_mul_E₆_mul_discriminant_zpow_neg_two_mul_aevalJ {f : ℍ → ℂ}
    (hf : IsWeakForm ⊤ (-10) f) :
    ∃ P : ℂ[X], f = fun tau ↦
      E₄ tau ^ 2 * E₆ tau * discriminant tau ^ (-2 : ℤ) * aevalJ P tau := by
  simpa only [weightNegTenData_generator] using
    weightNegTenData.exists_eq_generator_mul_aevalJ hf

end NegativeEvenWeightData

end TauCeti.ModularForm
