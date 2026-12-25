/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import TauCeti.NumberTheory.ModularForms.DirectSum
public import TauCeti.NumberTheory.ModularForms.LevelOne.E4Discriminant
public import TauCeti.NumberTheory.ModularForms.LevelOne.WeaklyHolomorphic
public import TauCeti.NumberTheory.ModularForms.LevelOne.WeakForm.Basic
public import TauCeti.NumberTheory.ModularForms.LevelOne.WeakForm.QExpansion

/-!
# Even-weight level-one weak forms

For an even integer `k`, this file chooses the unique residue representative `k₀ = 4a + 6b`
with `a < 3` and `b < 2`, and writes `k = k₀ + 12ℓ`. The canonical weak form
`sₖ = E₄ ^ a * E₆ ^ b * Δ ^ ℓ` generates all level-one weak forms of weight `k` freely over `ℂ[j]`.

* `EvenWeightData.generatorModuleEquiv` identifies the weight-`k` part of `weakFormCarrier`
  with polynomials in `j`.
* `HasPoleAtMost` and `boundedWeakFormSpace` express the cusp bound that
  `EvenWeightData.clearPoleLinearEquiv` converts to a holomorphic weight.
* `EvenWeightData.boundedBasis` presents the bounded space by Laurent leading degree, and
  `EvenWeightData.laurentQExpansion_generator_mul_aeval_j_coeff_mem` gives integral coefficients
  for polynomials with integral coefficients.
* `exists_mdifferentiable_ellipticQuotientExtension` gives the holomorphic quotient across
  the elliptic points.

The bounded basis gives polynomial coordinates with explicit leading terms at the cusp.

The linear-independence input is the fixed-`E₆`-exponent theorem in
`LevelOne.E4Discriminant`; this file does not duplicate its cusp-limit argument.

## References

* P. Jenkins and K. Pratt, *Interlacing of Zeros of Weakly Holomorphic Modular Forms*,
  arXiv:1308.1123v1, §2, p. 2. The displayed construction
  `f_{k,m} = Δ ^ ell * E_{k'} * F(j)` is the classical basis form used here.
* J.-P. Serre, *A Course in Arithmetic*, 1973, corrected fifth printing 1996,
  Ch. VII, §3.2, Theorem 4 and Corollaries 1–2, pp. 88–89. Serre indexes weight by `2s`;
  here the weight is `k`. Rescaling his Eisenstein series and discriminant to have the
  normalized Fourier coefficients does not change the holomorphic spaces or cusp orders.

-/

public noncomputable section

open Filter Polynomial Topology UpperHalfPlane ModularForm ModularFormClass EisensteinSeries
open scoped Manifold MatrixGroups

namespace TauCeti.ModularForm

/-- The canonical residue data attached to an even weight. -/
structure EvenWeightData (k : ℤ) : Type where
  /-- Exponent of `E₄`; it is one of `0, 1, 2`. -/
  a : ℕ
  /-- Exponent of `E₆`; it is one of `0, 1`. -/
  b : ℕ
  /-- The integral exponent of the discriminant. -/
  ell : ℤ
  a_lt_three : a < 3
  b_lt_two : b < 2
  weight_eq : k = 4 * a + 6 * b + 12 * ell

namespace EvenWeightData

/-- The canonical residue description of an even weight is unique. -/
instance {k : ℤ} : Subsingleton (EvenWeightData k) where
  allEq d e := by
    cases d with
    | mk a b ell ha hb hw =>
      cases e with
      | mk a' b' ell' ha' hb' hw' =>
        congr
        · omega
        · omega
        · omega

/-- Every even integer has canonical residue data. -/
theorem nonempty_of_even (k : ℤ) (hk : Even k) :
    Nonempty (EvenWeightData k) := by
  obtain ⟨t, rfl⟩ := hk
  by_cases h0 : 0 = (t * 2) % 12
  · exact ⟨0, 0, (t * 2) / 12, by omega, by omega, by omega⟩
  by_cases h2 : 2 = (t * 2) % 12
  · exact ⟨2, 1, ((t * 2) - 14) / 12, by omega, by omega, by omega⟩
  by_cases h4 : 4 = (t * 2) % 12
  · exact ⟨1, 0, ((t * 2) - 4) / 12, by omega, by omega, by omega⟩
  by_cases h6 : 6 = (t * 2) % 12
  · exact ⟨0, 1, ((t * 2) - 6) / 12, by omega, by omega, by omega⟩
  by_cases h8 : 8 = (t * 2) % 12
  · exact ⟨2, 0, ((t * 2) - 8) / 12, by omega, by omega, by omega⟩
  have h10 : 10 = (t * 2) % 12 := by omega
  exact ⟨1, 1, ((t * 2) - 10) / 12, by omega, by omega, by omega⟩

/-- The canonical residue data for an even integer. -/
def ofEven (k : ℤ) (hk : Even k) : EvenWeightData k :=
  Classical.choice (nonempty_of_even k hk)

/-- The canonical residue representative belongs to `{0, 4, 6, 8, 10, 14}`. -/
theorem residue_eq (d : EvenWeightData k) :
    4 * d.a + 6 * d.b = 0 ∨ 4 * d.a + 6 * d.b = 4 ∨
      4 * d.a + 6 * d.b = 6 ∨ 4 * d.a + 6 * d.b = 8 ∨
        4 * d.a + 6 * d.b = 10 ∨ 4 * d.a + 6 * d.b = 14 := by
  have ha := d.a_lt_three
  have hb := d.b_lt_two
  omega

/-- The canonical generator `sₖ = E₄ᵃ E₆ᵇ Δ^ℓ`. -/
def generator (d : EvenWeightData k) (τ : ℍ) : ℂ :=
  E₄ τ ^ d.a * E₆ τ ^ d.b * discriminant τ ^ d.ell

/-- The pointwise expression of the canonical generator. -/
theorem generator_eq (d : EvenWeightData k) (τ : ℍ) :
    d.generator τ = E₄ τ ^ d.a * E₆ τ ^ d.b * discriminant τ ^ d.ell := by
  unfold generator
  rfl

/-- The canonical generator is a genuine weak form of its stated weight. -/
theorem isWeakForm_generator (d : EvenWeightData k) :
    IsWeakForm ⊤ k d.generator := by
  have hE4 : IsWeakForm ⊤ (4 * (d.a : ℤ)) (fun τ : ℍ ↦ E₄ τ ^ d.a) := by
    convert E₄.isWeakForm_top.pow d.a using 1
    ring
  have hE6 : IsWeakForm ⊤ (6 * (d.b : ℤ)) (fun τ : ℍ ↦ E₆ τ ^ d.b) := by
    convert E₆.isWeakForm_top.pow d.b using 1
    ring
  convert (hE4.mul hE6).mul (isWeakForm_discriminant_zpow d.ell) using 1
  · exact d.weight_eq
  · rfl

end EvenWeightData

/-- Multiplying the canonical generator by a polynomial in `j` gives a weak form of weight `k`. -/
theorem isWeakForm_generator_mul_aeval_j (d : EvenWeightData k) (P : ℂ[X]) :
    IsWeakForm ⊤ k (fun τ ↦ d.generator τ * aeval (j τ) P) := by
  convert d.isWeakForm_generator.mul (Polynomial.isWeakForm_aeval_j P) using 1
  ring

/-- Distinct polynomials give distinct multiples of the canonical generator. -/
theorem generator_mul_aeval_j_injective (d : EvenWeightData k) :
    Function.Injective fun (P : ℂ[X]) (τ : ℍ) ↦ d.generator τ * aeval (j τ) P := by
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
  simpa [IsRoot, sub_eq_zero, coe_aeval_eq_eval] using h

namespace EvenWeightData

private theorem cleared_weight_eq (d : EvenWeightData k) {N D : ℕ}
    (hD : (D : ℤ) = N + d.ell) :
    k + 12 * (N : ℤ) = 4 * (d.a : ℤ) + 6 * d.b + 12 * D := by
  have hw := d.weight_eq
  omega

/-- The standard holomorphic basis element obtained after clearing the pole of an even-weight
weak form.  Its pointwise expression is
`E₄ ^ (a + 3r) * E₆ ^ b * Δ ^ (D - r)`. -/
def holomorphicMonomial (d : EvenWeightData k) (D : ℕ) (r : Fin (D + 1)) :
    ModularForm 𝒮ℒ (4 * (d.a : ℤ) + 6 * d.b + 12 * D) :=
  ModularForm.mcast (by push_cast; omega)
    (((E₄.pow (d.a + 3 * r)).mul (E₆.pow d.b)).mul
      ((CuspForm.discriminant : ModularForm 𝒮ℒ 12).pow (D - r)))

/-- Pointwise description of the standard holomorphic basis element. -/
@[simp] theorem holomorphicMonomial_apply (d : EvenWeightData k) (D : ℕ) (r : Fin (D + 1))
    (τ : ℍ) :
    d.holomorphicMonomial D r τ =
      E₄ τ ^ (d.a + 3 * r) * E₆ τ ^ d.b * discriminant τ ^ (D - r) := by
  simp only [holomorphicMonomial, ModularForm.mcast_apply, ModularForm.coe_mul,
    ModularForm.coe_pow, Pi.mul_apply, Pi.pow_apply]
  rfl

/-- The holomorphic weight obtained after clearing to depth `D` has exactly `D + 1`
degrees of freedom. -/
theorem finrank_modularForm (d : EvenWeightData k) (D : ℕ) :
    Module.finrank ℂ
      (ModularForm 𝒮ℒ (4 * (d.a : ℤ) + 6 * d.b + 12 * D)) = D + 1 := by
  have hEven : Even (4 * d.a + 6 * d.b + 12 * D) :=
    ⟨2 * d.a + 3 * d.b + 6 * D, by omega⟩
  have hM := Module.finrank_eq_of_rank_eq
    (ModularForm.dimension_level_one (4 * d.a + 6 * d.b + 12 * D) hEven)
  push_cast at hM
  rcases d.residue_eq with h | h | h | h | h | h <;>
    split_ifs at hM with hmod <;> simp [Nat.ModEq] at hmod <;> omega

/-- The standard holomorphic family is linearly independent. -/
theorem linearIndependent_holomorphicMonomial (d : EvenWeightData k) (D : ℕ) :
    LinearIndependent ℂ (d.holomorphicMonomial D) := by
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
      (_root_.ModularForm.linearIndepOn_E₄_pow_mul_E₆_pow_mul_discriminant_pow d.b
        (4 * d.a + 12 * D)).linearIndependent.comp
        (fun r ↦ ⟨p r, hp_mem r⟩) (fun _ _ h ↦ hp_inj (Subtype.ext_iff.mp h))
    -- Unfold the indexed monomial family on the image of `p`.
    change LinearIndependent ℂ (fun r : Fin (D + 1) ↦ fun τ : ℍ ↦
      E₄ τ ^ (d.a + 3 * r) * E₆ τ ^ d.b * discriminant τ ^ (D - r)) at hbase
    exact hbase
  apply LinearIndependent.of_comp
    (_root_.ModularForm.coeLinearMap 𝒮ℒ (4 * (d.a : ℤ) + 6 * d.b + 12 * D))
  rw [show (⇑(_root_.ModularForm.coeLinearMap 𝒮ℒ
    (4 * (d.a : ℤ) + 6 * d.b + 12 * D)) ∘ d.holomorphicMonomial D) =
      fun r ↦ fun τ ↦ d.holomorphicMonomial D r τ by
    funext r τ
    exact congrFun (_root_.ModularForm.coeLinearMap_apply (Γ := 𝒮ℒ) _ _) τ]
  convert hfun using 1
  ext r τ
  exact d.holomorphicMonomial_apply D r τ

/-- The standard holomorphic family spans the entire cleared-weight space. -/
theorem span_holomorphicMonomial_eq_top (d : EvenWeightData k) (D : ℕ) :
    Submodule.span ℂ (Set.range (d.holomorphicMonomial D)) = ⊤ := by
  apply (d.linearIndependent_holomorphicMonomial D).span_eq_top_of_card_eq_finrank
  simpa using (d.finrank_modularForm D).symm

/-- The standard holomorphic family, packaged as a basis. -/
def holomorphicBasis (d : EvenWeightData k) (D : ℕ) :
    Module.Basis (Fin (D + 1)) ℂ
      (ModularForm 𝒮ℒ (4 * (d.a : ℤ) + 6 * d.b + 12 * D)) :=
  Module.Basis.mk (d.linearIndependent_holomorphicMonomial D)
    (d.span_holomorphicMonomial_eq_top D).ge

/-- The standard basis evaluates to the corresponding holomorphic monomial. -/
@[simp] theorem holomorphicBasis_apply (d : EvenWeightData k) (D : ℕ) (r : Fin (D + 1)) :
    d.holomorphicBasis D r = d.holomorphicMonomial D r := by
  simp [holomorphicBasis, Module.Basis.mk_apply]

/-- Every modular form in the cleared weight has a finite coordinate expansion in the standard
holomorphic basis. -/
theorem _root_.TauCeti.ModularForm.EvenWeightData.exists_eq_sum_holomorphicMonomial
    (d : EvenWeightData k) (D : ℕ)
    (F : ModularForm 𝒮ℒ (4 * (d.a : ℤ) + 6 * d.b + 12 * D)) :
    ∃ c : Fin (D + 1) → ℂ, F = ∑ r, c r • d.holomorphicMonomial D r := by
  let B := d.holomorphicBasis D
  refine ⟨fun r ↦ B.repr F r, ?_⟩
  simpa only [B, holomorphicBasis, Module.Basis.mk_apply] using (B.sum_repr F).symm

/-- A canonical generator times a power of `j` is a standard Laurent monomial. -/
theorem generator_mul_j_pow (d : EvenWeightData k) (r : ℕ)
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


end EvenWeightData

/-- A function has cusp pole order at most `N` in weight `k` when multiplying by `Δ ^ N` gives
a holomorphic modular form of weight `k + 12 * N`. -/
def HasPoleAtMost (k : ℤ) (N : ℕ) (f : ℍ → ℂ) : Prop :=
  ∃ F : ModularForm
      (Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ) (⊤ : Subgroup SL(2, ℤ)))
      (k + 12 * (N : ℤ)),
    (F : ℍ → ℂ) = fun τ ↦ f τ * discriminant τ ^ N

/-- The pole-order predicate expressed as membership in its defining modular-form image. -/
theorem hasPoleAtMost_iff {k : ℤ} {N : ℕ} {f : ℍ → ℂ} :
    HasPoleAtMost k N f ↔ ∃ F : ModularForm
      (Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ) (⊤ : Subgroup SL(2, ℤ)))
      (k + 12 * (N : ℤ)),
      (F : ℍ → ℂ) = fun τ ↦ f τ * discriminant τ ^ N := Iff.rfl

namespace EvenWeightData

private theorem _root_.TauCeti.ModularForm.EvenWeightData.exists_polynomial_of_clear
    (d : EvenWeightData k) (m D : ℕ)
    (hD : (D : ℤ) = m + d.ell) {f : ℍ → ℂ}
    (F : ModularForm
      (Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ) (⊤ : Subgroup SL(2, ℤ)))
      (k + 12 * (m : ℤ)))
    (hF : (F : ℍ → ℂ) = fun τ ↦ f τ * discriminant τ ^ m) :
    ∃ P : ℂ[X], P.natDegree ≤ D ∧ f = fun τ ↦ d.generator τ * aeval (j τ) P := by
  have hweight := d.cleared_weight_eq hD
  let F' : ModularForm 𝒮ℒ (4 * (d.a : ℤ) + 6 * d.b + 12 * D) :=
    ModularForm.mcast hweight F (Subgroup.map_top _).symm
  obtain ⟨c, hc⟩ := d.exists_eq_sum_holomorphicMonomial D F'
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
    _ = ∑ r : Fin (D + 1), c r * d.holomorphicMonomial D r τ := by
      have hcfun := congrArg DFunLike.coe hc
      rw [← show (∑ r : Fin (D + 1), c r • d.holomorphicMonomial D r) τ =
        ∑ r : Fin (D + 1), c r * d.holomorphicMonomial D r τ by simp]
      exact congrFun hcfun τ
    _ = ∑ r : Fin (D + 1),
        c r * (d.generator τ * j τ ^ (r : ℕ) * discriminant τ ^ m) := by
      apply Finset.sum_congr rfl
      intro r _
      rw [d.holomorphicMonomial_apply, d.generator_mul_j_pow]
      simp only [mul_assoc]
      rw [← zpow_natCast (discriminant τ) m,
        ← zpow_add₀ (discriminant_ne_zero τ),
        ← zpow_natCast (discriminant τ) (D - r)]
      rw [show d.ell - (r : ℤ) + (m : ℤ) = ((D - r : ℕ) : ℤ) by omega]
    _ = (d.generator τ * aeval (j τ) P) * discriminant τ ^ m := by
      simp only [P, map_sum, aeval_monomial, Algebra.algebraMap_self_apply]
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro r _
      ring

/-- Every level-one weak form of the given even weight is a polynomial multiple of the
canonical generator. -/
theorem exists_eq_generator_mul_aeval_j (d : EvenWeightData k) {f : ℍ → ℂ}
    (hf : IsWeakForm ⊤ k f) :
    ∃ P : ℂ[X], f = fun τ ↦ d.generator τ * aeval (j τ) P := by
  have hlarge : ∀ᶠ m : ℕ in atTop, Int.toNat (-d.ell) ≤ m :=
    eventually_ge_atTop (Int.toNat (-d.ell))
  obtain ⟨m, ⟨F, hF⟩, hm⟩ :=
    (hf.eventually_exists_modularForm_coe_eq_mul_discriminant_pow.and hlarge).exists
  have hmZ : (Int.toNat (-d.ell) : ℤ) ≤ m := by exact_mod_cast hm
  have hnonneg : 0 ≤ (m : ℤ) + d.ell := by
    by_cases hell : d.ell ≤ 0
    · rw [Int.toNat_of_nonneg (neg_nonneg.mpr hell)] at hmZ
      omega
    · omega
  let D := Int.toNat ((m : ℤ) + d.ell)
  have hD : (D : ℤ) = m + d.ell := Int.toNat_of_nonneg hnonneg
  obtain ⟨P, _, hP⟩ := d.exists_polynomial_of_clear m D hD F hF
  exact ⟨P, hP⟩

/-- The quotient by the forced elliptic factors has a holomorphic extension across all of `ℍ`.
The exponents `a` and `b` record the automorphy-forced orders at `rho` and `i`; away from the
zeros of the canonical generator, the extension is the literal quotient `f / generator`. -/
theorem exists_mdifferentiable_ellipticQuotientExtension
    (d : EvenWeightData k) {f : ℍ → ℂ} (hf : IsWeakForm ⊤ k f) :
    ∃ g : ℍ → ℂ, MDiff g ∧
      f = (fun tau ↦ E₄ tau ^ d.a * E₆ tau ^ d.b * discriminant tau ^ d.ell * g tau) ∧
      ∀ tau, d.generator tau ≠ 0 → g tau = f tau / d.generator tau := by
  obtain ⟨P, hP⟩ := d.exists_eq_generator_mul_aeval_j hf
  refine ⟨(fun τ ↦ aeval (j τ) P), Polynomial.mdifferentiable_aeval_j P, ?_, ?_⟩
  · simpa only [generator] using hP
  · intro tau hgen
    rw [congrFun hP tau]
    simp [hgen]

/-- Multiplication by the canonical generator, as a `ℂ[j]`-linear map. -/
@[expose] def generatorModuleMap (d : EvenWeightData k) :
    ℂ[X] →ₗ[ℂ[X]] weakFormCarrier ⊤ k where
  toFun P := ⟨fun τ ↦ d.generator τ * aeval (j τ) P,
    (mem_weakFormCarrier_iff ⊤ k _).mpr (isWeakForm_generator_mul_aeval_j d P)⟩
  map_add' P Q := by
    ext τ
    -- Evaluate the linear map's underlying subtype constructor.
    change d.generator τ * aeval (j τ) (P + Q) =
      d.generator τ * aeval (j τ) P + d.generator τ * aeval (j τ) Q
    simp
    ring
  map_smul' P Q := by
    ext τ
    rw [smul_weakFormCarrier_apply]
    -- Evaluate the underlying subtype constructor and polynomial scalar multiplication.
    change d.generator τ * aeval (j τ) (P * Q) =
      aeval (j τ) P * (d.generator τ * aeval (j τ) Q)
    simp
    ring

/-- Evaluation formula for multiplication by the canonical generator. -/
@[simp] theorem generatorModuleMap_apply (d : EvenWeightData k) (P : ℂ[X]) (τ : ℍ) :
    (d.generatorModuleMap P : ℍ → ℂ) τ = d.generator τ * aeval (j τ) P := rfl

/-- All level-one weak forms of even weight form a free rank-one `ℂ[j]`-module,
canonically generated by `sₖ`. -/
@[expose] def generatorModuleEquiv (d : EvenWeightData k) :
    ℂ[X] ≃ₗ[ℂ[X]] weakFormCarrier ⊤ k :=
  LinearEquiv.ofBijective d.generatorModuleMap ⟨by
    intro P Q h
    apply generator_mul_aeval_j_injective d
    exact congrArg Subtype.val h, by
    rintro ⟨f, hf⟩
    obtain ⟨P, hP⟩ := d.exists_eq_generator_mul_aeval_j
      ((mem_weakFormCarrier_iff ⊤ k f).mp hf)
    exact ⟨P, Subtype.ext hP.symm⟩⟩

/-- Evaluation formula for the canonical polynomial-module equivalence. -/
@[simp] theorem generatorModuleEquiv_apply (d : EvenWeightData k) (P : ℂ[X]) (τ : ℍ) :
    (d.generatorModuleEquiv P : ℍ → ℂ) τ = d.generator τ * aeval (j τ) P := rfl

/-- The weak-form module is free over `ℂ[j]`. -/
theorem free_weakFormCarrier (d : EvenWeightData k) :
    Module.Free ℂ[X] (weakFormCarrier ⊤ k) :=
  Module.Free.of_equiv d.generatorModuleEquiv

/-- The weak-form module has rank one over `ℂ[j]`. -/
theorem rank_weakFormCarrier (d : EvenWeightData k) :
    Module.rank ℂ[X] (weakFormCarrier ⊤ k) = 1 := by
  rw [← d.generatorModuleEquiv.rank_eq]
  exact Module.rank_self ℂ[X]

end EvenWeightData

/-- The finite-dimensional subspace of weak forms whose cusp pole has order at most `N`. -/
def boundedWeakFormSpace (k : ℤ) (N : ℕ) :
    Submodule ℂ (weakFormCarrier ⊤ k) where
  carrier := {f | HasPoleAtMost k N (f : ℍ → ℂ)}
  zero_mem' := by
    refine ⟨0, ?_⟩
    ext τ
    simp
  add_mem' {f g} hf hg := by
    obtain ⟨F, hF⟩ := hf
    obtain ⟨G, hG⟩ := hg
    refine ⟨F + G, funext fun τ ↦ ?_⟩
    simp only [add_apply, Submodule.coe_add, Pi.add_apply,
      congrFun hF τ, congrFun hG τ]
    ring
  smul_mem' c f hf := by
    obtain ⟨F, hF⟩ := hf
    refine ⟨c • F, funext fun τ ↦ ?_⟩
    simp only [smul_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul,
      congrFun hF τ]
    ring

/-- Membership in the bounded weak-form space is the prescribed pole bound. -/
@[simp] theorem mem_boundedWeakFormSpace {k : ℤ} {N : ℕ} {f : weakFormCarrier ⊤ k} :
    f ∈ boundedWeakFormSpace k N ↔ HasPoleAtMost k N (f : ℍ → ℂ) := Iff.rfl

private theorem mul_discriminant_zpow_neg_mul_pow (x : ℂ) (N : ℕ) (τ : ℍ) :
    x * discriminant τ ^ (-(N : ℤ)) * discriminant τ ^ N = x := by
  rw [← zpow_natCast, mul_assoc, ← zpow_add₀ (discriminant_ne_zero τ)]
  simp

namespace EvenWeightData

/-- The holomorphic modular form obtained from `f` by multiplying it pointwise by `Δ ^ N`.

The equality `D = N + d.ell` identifies its target weight with
`4 * d.a + 6 * d.b + 12 * D`.
The evaluation formula is `clearPoleForm_apply`.
-/
noncomputable def clearPoleForm (d : EvenWeightData k) (N D : ℕ)
    (hD : (D : ℤ) = N + d.ell) (f : boundedWeakFormSpace k N) :
    ModularForm 𝒮ℒ (4 * (d.a : ℤ) + 6 * d.b + 12 * D) := by
  have hweight := d.cleared_weight_eq hD
  exact ModularForm.mcast hweight (Classical.choose f.property) (Subgroup.map_top _).symm

/-- Evaluating a pole-cleared form multiplies the original value by `Δ ^ N`. -/
@[simp] theorem clearPoleForm_apply (d : EvenWeightData k) (N D : ℕ)
    (hD : (D : ℤ) = N + d.ell) (f : boundedWeakFormSpace k N) (tau : ℍ) :
    d.clearPoleForm N D hD f tau =
      ((f : weakFormCarrier ⊤ k) : ℍ → ℂ) tau * discriminant tau ^ N := by
  exact congrFun (Classical.choose_spec f.property) tau

/-- Clearing poles is complex-linear. -/
@[expose] noncomputable def clearPoleLinearMap (d : EvenWeightData k) (N D : ℕ)
    (hD : (D : ℤ) = N + d.ell) :
    boundedWeakFormSpace k N →ₗ[ℂ]
      ModularForm 𝒮ℒ (4 * (d.a : ℤ) + 6 * d.b + 12 * D) where
  toFun := d.clearPoleForm N D hD
  map_add' f g := by
    ext tau
    simp [d.clearPoleForm_apply, add_mul]
  map_smul' c f := by
    ext tau
    simp [d.clearPoleForm_apply, mul_assoc]

/-- The pole-clearing linear map returns `clearPoleForm`. -/
@[simp] theorem clearPoleLinearMap_apply (d : EvenWeightData k) (N D : ℕ)
    (hD : (D : ℤ) = N + d.ell) (f : boundedWeakFormSpace k N) :
    d.clearPoleLinearMap N D hD f = d.clearPoleForm N D hD f := rfl

/-- Clearing the pole identifies the bounded weak-form space with its holomorphic weight. -/
@[expose] noncomputable def clearPoleLinearEquiv (d : EvenWeightData k) (N D : ℕ)
    (hD : (D : ℤ) = N + d.ell) :
    boundedWeakFormSpace k N ≃ₗ[ℂ]
      ModularForm 𝒮ℒ (4 * (d.a : ℤ) + 6 * d.b + 12 * D) :=
  LinearEquiv.ofBijective (d.clearPoleLinearMap N D hD) ⟨by
    intro f g h
    apply Subtype.ext
    apply Subtype.ext
    funext tau
    apply mul_right_cancel₀ (pow_ne_zero N (discriminant_ne_zero tau))
    have h' : d.clearPoleForm N D hD f = d.clearPoleForm N D hD g := h
    simpa only [← d.clearPoleForm_apply N D hD] using congrFun (congrArg DFunLike.coe h') tau, by
    intro G
    have hweight := d.cleared_weight_eq hD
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
    let gf : weakFormCarrier ⊤ k := ⟨g, (mem_weakFormCarrier_iff ⊤ k g).mpr hg⟩
    have hgbound : HasPoleAtMost k N g := by
      exact ⟨F, funext fun τ ↦ (mul_discriminant_zpow_neg_mul_pow (F τ) N τ).symm⟩
    let gb : boundedWeakFormSpace k N := ⟨gf, hgbound⟩
    refine ⟨gb, ?_⟩
    -- The underlying map of the equivalence is the pole-clearing form.
    change d.clearPoleForm N D hD gb = G
    ext tau
    rw [d.clearPoleForm_apply]
    -- Evaluate the chosen preimage through the two subtypes.
    change (F tau * discriminant tau ^ (-(N : ℤ))) * discriminant tau ^ N = G tau
    rw [mul_discriminant_zpow_neg_mul_pow]
    exact ModularForm.mcast_apply hweight.symm G (Subgroup.map_top _) tau⟩

/-- The pole-clearing equivalence returns `clearPoleForm`. -/
@[simp] theorem clearPoleLinearEquiv_apply (d : EvenWeightData k) (N D : ℕ)
    (hD : (D : ℤ) = N + d.ell) (f : boundedWeakFormSpace k N) :
    d.clearPoleLinearEquiv N D hD f = d.clearPoleForm N D hD f := rfl

/-- The inverse pole-clearing equivalence multiplies pointwise by `Δ ^ (-N)`. -/
@[simp] theorem _root_.TauCeti.ModularForm.EvenWeightData.clearPoleLinearEquiv_symm_apply
    (d : EvenWeightData k) (N D : ℕ)
    (hD : (D : ℤ) = N + d.ell) (F : ModularForm 𝒮ℒ (4 * (d.a : ℤ) + 6 * d.b + 12 * D)) (τ : ℍ) :
    ((((d.clearPoleLinearEquiv N D hD).symm F : boundedWeakFormSpace k N) :
      weakFormCarrier ⊤ k) : ℍ → ℂ) τ = F τ * discriminant τ ^ (-(N : ℤ)) := by
  apply mul_right_cancel₀ (pow_ne_zero N (discriminant_ne_zero τ))
  rw [mul_discriminant_zpow_neg_mul_pow]
  have h := congrFun (congrArg DFunLike.coe ((d.clearPoleLinearEquiv N D hD).apply_symm_apply F)) τ
  simpa only [clearPoleLinearEquiv_apply, clearPoleForm_apply] using h

/-- The exact dimension of the nonzero bounded space is `N + ell + 1`. -/
theorem finrank_boundedWeakFormSpace (d : EvenWeightData k) (N D : ℕ)
    (hD : (D : ℤ) = N + d.ell) :
    Module.finrank ℂ (boundedWeakFormSpace k N) = D + 1 :=
  (d.clearPoleLinearEquiv N D hD).finrank_eq.trans (d.finrank_modularForm D)

/-- The bounded space basis `sₖ jʳ`, for `0 ≤ r ≤ N + ell`. -/
noncomputable def boundedBasis (d : EvenWeightData k) (N D : ℕ)
    (hD : (D : ℤ) = N + d.ell) : Module.Basis (Fin (D + 1)) ℂ (boundedWeakFormSpace k N) :=
  (d.holomorphicBasis D).map (d.clearPoleLinearEquiv N D hD).symm

/-- Evaluation formula for the bounded basis element `sₖ jʳ`. -/
@[simp] theorem boundedBasis_apply (d : EvenWeightData k) (N D : ℕ)
    (hD : (D : ℤ) = N + d.ell) (r : Fin (D + 1)) (tau : ℍ) :
    (((d.boundedBasis N D hD r : boundedWeakFormSpace k N) : weakFormCarrier ⊤ k) : ℍ → ℂ) tau =
      d.generator tau * j tau ^ (r : ℕ) := by
  apply mul_right_cancel₀ (pow_ne_zero N (discriminant_ne_zero tau))
  have hclear : d.clearPoleLinearEquiv N D hD (d.boundedBasis N D hD r) =
      d.holomorphicMonomial D r := by
    simp [boundedBasis, holomorphicBasis, Module.Basis.mk_apply]
  calc
    _ = d.clearPoleForm N D hD (d.boundedBasis N D hD r) tau :=
      (d.clearPoleForm_apply N D hD _ tau).symm
    _ = d.holomorphicMonomial D r tau := congrFun (congrArg DFunLike.coe hclear) tau
    _ = (d.generator tau * j tau ^ (r : ℕ)) * discriminant tau ^ N := by
      rw [d.holomorphicMonomial_apply, d.generator_mul_j_pow]
      simp only [mul_assoc]
      rw [← zpow_natCast (discriminant tau) N,
        ← zpow_add₀ (discriminant_ne_zero tau),
        ← zpow_natCast (discriminant tau) (D - r)]
      rw [show d.ell - (r : ℤ) + (N : ℤ) = ((D - r : ℕ) : ℤ) by omega]

end EvenWeightData

private theorem eq_mul_discriminant_zpow_neg_of_eq_mul_pow {N : ℕ} {f g : ℍ → ℂ}
    (h : g = fun τ ↦ f τ * discriminant τ ^ N) :
    f = fun τ ↦ g τ * discriminant τ ^ (-(N : ℤ)) := by
  funext τ
  apply mul_right_cancel₀ (pow_ne_zero N (discriminant_ne_zero τ))
  simpa only [mul_discriminant_zpow_neg_mul_pow] using (congrFun h τ).symm

private theorem meromorphicOrderAt_cuspFunction_mul_discriminant_pow
    {f : ℍ → ℂ} (hf : MeromorphicAt (cuspFunction 1 f) 0) (N : ℕ) :
    meromorphicOrderAt (cuspFunction 1 (fun τ ↦ f τ * discriminant τ ^ N)) 0 =
      meromorphicOrderAt (cuspFunction 1 f) 0 + (N : ℤ) := by
  have hDan := ModularFormClass.analyticAt_cuspFunction_zero CuspForm.discriminant one_pos
    one_mem_strictPeriods_SL
  have hDmer : MeromorphicAt (cuspFunction 1 (fun τ ↦ discriminant τ ^ N)) 0 :=
    UpperHalfPlane.meromorphicAt_cuspFunction_pow hDan.meromorphicAt N
  have heq : cuspFunction 1 (fun τ ↦ f τ * discriminant τ ^ N) =ᶠ[𝓝[≠] 0]
      cuspFunction 1 f * cuspFunction 1 (fun τ ↦ discriminant τ ^ N) :=
    UpperHalfPlane.cuspFunction_map₂_eventuallyEq (· * ·) f (fun τ ↦ discriminant τ ^ N)
  rw [meromorphicOrderAt_congr heq, meromorphicOrderAt_mul hf hDmer,
    ← UpperHalfPlane.orderTop_laurentQExpansion hDmer]
  rw [show (fun τ : ℍ ↦ discriminant τ ^ N) = discriminant ^ N by rfl]
  simpa using congrArg (fun z : WithTop ℤ ↦ meromorphicOrderAt (cuspFunction 1 f) 0 + z)
    (orderTop_laurentQExpansion_discriminant_pow (N := 1) N)

/-- Clearing a pole by `Δ ^ N` implies the native cusp-order lower bound `-N`. -/
theorem meromorphicOrderAt_cuspFunction_ge_neg_of_hasPoleAtMost
    {k : ℤ} {N : ℕ} {f : ℍ → ℂ} (hf : HasPoleAtMost k N f) :
    ((-N : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (cuspFunction 1 f) 0 := by
  obtain ⟨F, hF⟩ := hf
  have hperiod : 1 ∈
      (Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ) (⊤ : Subgroup SL(2, ℤ))).strictPeriods := by
    simpa only [Subgroup.map_top] using one_mem_strictPeriods_SL
  have hFan := ModularFormClass.analyticAt_cuspFunction_zero F one_pos hperiod
  have hDan := ModularFormClass.analyticAt_cuspFunction_zero CuspForm.discriminant one_pos
    one_mem_strictPeriods_SL
  have hf_eq := eq_mul_discriminant_zpow_neg_of_eq_mul_pow hF
  have hfmer : MeromorphicAt (cuspFunction 1 f) 0 := by
    rw [hf_eq]
    exact UpperHalfPlane.meromorphicAt_cuspFunction_mul hFan.meromorphicAt
      (UpperHalfPlane.meromorphicAt_cuspFunction_zpow hDan.meromorphicAt (-(N : ℤ)))
  have hsum : 0 ≤ meromorphicOrderAt (cuspFunction 1 f) 0 + (N : ℤ) := by
    rw [← meromorphicOrderAt_cuspFunction_mul_discriminant_pow hfmer N, ← hF]
    exact hFan.meromorphicOrderAt_nonneg
  cases ho : meromorphicOrderAt (cuspFunction 1 f) 0 using WithTop.recTopCoe with
  | top => simp
  | coe z =>
      rw [ho] at hsum
      norm_cast at hsum ⊢
      omega

/-- The native cusp-order lower bound clears the prescribed pole by `Δ ^ N`. -/
theorem hasPoleAtMost_of_isWeakForm_of_meromorphicOrderAt_cuspFunction_ge_neg
    {k : ℤ} {N : ℕ} {f : ℍ → ℂ} (hf : IsWeakForm ⊤ k f)
    (hN : ((-N : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (cuspFunction 1 f) 0) :
    HasPoleAtMost k N f := by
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
  have hgorder : 0 ≤ meromorphicOrderAt (cuspFunction 1 g) 0 := by
    dsimp only [g]
    rw [meromorphicOrderAt_cuspFunction_mul_discriminant_pow hfmer N]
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
    exact htendsto.isBigO_one ℝ⟩

/-- A bounded pole is equivalent to weak modularity and the native cusp-order lower bound. -/
theorem hasPoleAtMost_iff_isWeakForm_and_meromorphicOrderAt {k : ℤ} {N : ℕ} {f : ℍ → ℂ} :
    HasPoleAtMost k N f ↔
      IsWeakForm ⊤ k f ∧ ((-N : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (cuspFunction 1 f) 0 := by
  refine ⟨fun hf ↦ ⟨?_, meromorphicOrderAt_cuspFunction_ge_neg_of_hasPoleAtMost hf⟩, ?_⟩
  · obtain ⟨F, hF⟩ := hf
    rw [eq_mul_discriminant_zpow_neg_of_eq_mul_pow hF]
    have hFweak : IsWeakForm ⊤ (k + 12 * (N : ℤ)) (F : ℍ → ℂ) :=
      ModularFormClass.isWeakForm F
    convert hFweak.mul (isWeakForm_discriminant_zpow (-(N : ℤ))) using 1
    ring
  · rintro ⟨hf, hN⟩
    exact hasPoleAtMost_of_isWeakForm_of_meromorphicOrderAt_cuspFunction_ge_neg hf hN

namespace EvenWeightData

/-- Below the minimal pole order, a cleared bounded weak form is zero. -/
theorem eq_zero_of_hasPoleAtMost_of_add_ell_lt_zero (d : EvenWeightData k)
    {N : ℕ} {f : ℍ → ℂ} (hN : (N : ℤ) + d.ell < 0)
    (hf : HasPoleAtMost k N f) : f = 0 := by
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
      have hF0 : F = 0 :=
        (ModularForm.mcast_eq_zero_iff rfl (Subgroup.map_top _).symm F).mp hz
      simp [hF0]
    · let F' : ModularForm 𝒮ℒ 2 :=
        ModularForm.mcast htwo F (Subgroup.map_top _).symm
      have hz : F' = 0 :=
        rank_zero_iff_forall_zero.mp ModularForm.levelOne_weight_two_rank_zero F'
      have hF0 : F = 0 :=
        (ModularForm.mcast_eq_zero_iff htwo (Subgroup.map_top _).symm F).mp hz
      simp [hF0]
  funext tau
  apply mul_right_cancel₀ (pow_ne_zero N (discriminant_ne_zero tau))
  simpa using congrFun (hF.symm.trans hFzero) tau

/-- A weak form whose prescribed pole cutoff lies below the canonical generator's leading
exponent is zero. -/
theorem eq_zero_of_meromorphicOrderAt_cuspFunction_ge_neg_of_add_ell_lt_zero
    (d : EvenWeightData k)
    {N : ℕ} {f : ℍ → ℂ} (hN : (N : ℤ) + d.ell < 0)
    (hf : IsWeakForm ⊤ k f)
    (hbound : ((-N : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (cuspFunction 1 f) 0) : f = 0 :=
  d.eq_zero_of_hasPoleAtMost_of_add_ell_lt_zero hN
    (hasPoleAtMost_of_isWeakForm_of_meromorphicOrderAt_cuspFunction_ge_neg hf hbound)

/-- The exact polynomial cutoff obtained from a native cusp-order bound.  No separate
nonnegativity hypothesis is needed: below the minimal pole order the form is zero. -/
theorem exists_eq_generator_mul_aeval_j_of_meromorphicOrderAt_cuspFunction_ge_neg
    (d : EvenWeightData k)
    {N : ℕ} {f : ℍ → ℂ} (hf : IsWeakForm ⊤ k f)
    (hbound : ((-N : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (cuspFunction 1 f) 0) :
    ∃ P : ℂ[X], P.natDegree ≤ Int.toNat ((N : ℤ) + d.ell) ∧
      f = fun τ ↦ d.generator τ * aeval (j τ) P := by
  have hclear :=
    hasPoleAtMost_of_isWeakForm_of_meromorphicOrderAt_cuspFunction_ge_neg hf hbound
  by_cases hN : 0 ≤ (N : ℤ) + d.ell
  · obtain ⟨F, hF⟩ := hclear
    exact d.exists_polynomial_of_clear N _ (Int.toNat_of_nonneg hN) F hF
  · have hfzero : f = 0 :=
      d.eq_zero_of_hasPoleAtMost_of_add_ell_lt_zero (lt_of_not_ge hN) hclear
    refine ⟨0, by simp, ?_⟩
    rw [hfzero]
    funext tau
    simp

private theorem coe_boundedBasis_eq_standardMonomial (d : EvenWeightData k)
    (N D : ℕ) (hD : (D : ℤ) = N + d.ell) (r : Fin (D + 1)) :
    (((d.boundedBasis N D hD r : boundedWeakFormSpace k N) :
      weakFormCarrier ⊤ k) : ℍ → ℂ) = fun τ ↦
        E₄ τ ^ (d.a + 3 * (r : ℕ)) * E₆ τ ^ d.b * discriminant τ ^ (d.ell - (r : ℕ)) := by
  funext τ
  rw [d.boundedBasis_apply, d.generator_mul_j_pow]

/-- The `r`th bounded basis vector has leading Laurent coefficient one in degree `ell - r`. -/
theorem laurentQExpansion_boundedBasis_coeff_self (d : EvenWeightData k)
    (N D : ℕ) (hD : (D : ℤ) = N + d.ell) (r : Fin (D + 1)) :
    (UpperHalfPlane.laurentQExpansion 1
      (((d.boundedBasis N D hD r : boundedWeakFormSpace k N) :
        weakFormCarrier ⊤ k) : ℍ → ℂ)).coeff (d.ell - (r : ℕ)) = 1 := by
  rw [d.coe_boundedBasis_eq_standardMonomial N D hD r]
  exact laurentQExpansion_standardMonomial_coeff_self _ _ _

/-- All Laurent coefficients below the leading degree of a bounded basis vector vanish. -/
theorem laurentQExpansion_boundedBasis_coeff_of_lt (d : EvenWeightData k)
    (N D : ℕ) (hD : (D : ℤ) = N + d.ell) (r : Fin (D + 1))
    {n : ℤ} (hn : n < d.ell - (r : ℕ)) :
    (UpperHalfPlane.laurentQExpansion 1
      (((d.boundedBasis N D hD r : boundedWeakFormSpace k N) :
        weakFormCarrier ⊤ k) : ℍ → ℂ)).coeff n = 0 := by
  rw [d.coe_boundedBasis_eq_standardMonomial N D hD r]
  exact laurentQExpansion_standardMonomial_coeff_of_lt _ _ _ hn

/-- Multiplying the canonical generator by an integral polynomial in `j` preserves integral
Laurent coefficients at the cusp. -/
theorem laurentQExpansion_generator_mul_aeval_j_coeff_mem
    (d : EvenWeightData k) (P : ℤ[X]) (n : ℤ) :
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
    rw [show (fun τ ↦ d.generator τ * aeval (j τ) P) =
      (fun τ ↦ E₄ τ ^ d.a * E₆ τ ^ d.b * discriminant τ ^ d.ell) *
        (fun τ ↦ aeval (j τ) P) by
      funext τ
      rw [Pi.mul_apply, d.generator_eq]]
    rw [UpperHalfPlane.laurentQExpansion_mul hg hP]
    exact mul_mem (laurentQExpansion_standardMonomial_mem_int d.a d.b d.ell)
      (HahnSeries.mem_map_rangeS.mpr fun m ↦
        Polynomial.laurentQExpansion_aeval_j_coeff_mem P m)
  exact (HahnSeries.mem_map_rangeS.mp hseries) n

/-- Canonical residue data in weight `-12`. -/
def weightNegTwelveData : EvenWeightData (-12) :=
  ⟨0, 0, -1, by omega, by omega, by omega⟩

/-- Canonical residue data in weight `-2`. -/
def weightNegTwoData : EvenWeightData (-2) :=
  ⟨1, 1, -1, by omega, by omega, by omega⟩

/-- Canonical residue data in weight `-10`. -/
def weightNegTenData : EvenWeightData (-10) :=
  ⟨2, 1, -2, by omega, by omega, by omega⟩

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
theorem exists_eq_discriminant_zpow_neg_one_mul_aeval_j {f : ℍ → ℂ}
    (hf : IsWeakForm ⊤ (-12) f) :
    ∃ P : ℂ[X], f = fun tau ↦ discriminant tau ^ (-1 : ℤ) * aeval (j tau) P := by
  simpa using weightNegTwelveData.exists_eq_generator_mul_aeval_j hf

/-- Every weight `-2` level-one weak form is `(E₄ E₆ / Δ) P(j)`. -/
theorem exists_eq_E₄_mul_E₆_mul_discriminant_zpow_neg_one_mul_aeval_j {f : ℍ → ℂ}
    (hf : IsWeakForm ⊤ (-2) f) :
    ∃ P : ℂ[X], f = fun tau ↦
      E₄ tau * E₆ tau * discriminant tau ^ (-1 : ℤ) * aeval (j tau) P := by
  simpa only [weightNegTwoData_generator] using
    weightNegTwoData.exists_eq_generator_mul_aeval_j hf

/-- Every weight `-10` level-one weak form is `(E₄² E₆ / Δ²) P(j)`. -/
theorem exists_eq_E₄_sq_mul_E₆_mul_discriminant_zpow_neg_two_mul_aeval_j {f : ℍ → ℂ}
    (hf : IsWeakForm ⊤ (-10) f) :
    ∃ P : ℂ[X], f = fun tau ↦
      E₄ tau ^ 2 * E₆ tau * discriminant tau ^ (-2 : ℤ) * aeval (j tau) P := by
  simpa only [weightNegTenData_generator] using
    weightNegTenData.exists_eq_generator_mul_aeval_j hf

end EvenWeightData

end TauCeti.ModularForm
