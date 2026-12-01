/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ThetaLift.FrobeniusCycle.Forms
public import Mathlib.Algebra.MvPolynomial.Expand
import Mathlib.Algebra.CharP.Lemmas

/-!
# Packing forms on a Frobenius cycle

Expanding the variables to their `m`-th powers leaves a separate residue class of exponents
for each form we want to pack into one polynomial. The monomial shifts that select these
classes are chosen with nearly equal degrees in each letter. In characteristic `p`, a
`q`-power expansion commutes with the twisted action, so the translated packed polynomial
still has controlled block degrees and controlled defect along the distinguished root.

The balanced shifts and packing argument are from `New/UpperBound/ElementaryDivisors/DefectCount`
in [grh-lean](https://github.com/lsernau/grh-lean), revision `72fead1`.
-/

public section

open MvPolynomial Matrix TauCeti.GeneralLinear
open scoped BigOperators Pointwise

namespace TauCeti.FrobeniusCycle

section Packing

variable {N k m n : ℕ} [NeZero N]

/-- A representative of a residue class of exponents modulo `m`, padded at row `a` in every
letter so that each letter's degree belongs to `[m * k, m * (k + 1))`. -/
noncomputable def packingOffset (a : Fin k) (u : Fin k × ZMod N → Fin m) : Fin k × ZMod N →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun x ↦ u x +
    if x.1 = a then m * (k - (∑ b : Fin k, (u (b, x.2)).val) / m) else 0

/-- The offset changes only the designated row, by a multiple of `m`. -/
theorem packingOffset_apply (a : Fin k) (u : Fin k × ZMod N → Fin m) (b : Fin k) (s : ZMod N) :
    packingOffset a u (b, s) = u (b, s) +
      if b = a then m * (k - (∑ c : Fin k, (u (c, s)).val) / m) else 0 := by
  simp [packingOffset]

/-- Packing offsets reduce to their original residues. -/
@[simp] theorem packingOffset_mod (a : Fin k) (u : Fin k × ZMod N → Fin m)
    (b : Fin k) (s : ZMod N) : packingOffset a u (b, s) % m = u (b, s) := by
  rw [packingOffset_apply]
  split_ifs <;> simp [Nat.mod_eq_of_lt (u (b, s)).isLt]

/-- The degree of a packing offset at each letter is in a half-open interval of length `m`. -/
theorem sum_packingOffset_mem_Ico (a : Fin k) (u : Fin k × ZMod N → Fin m) (s : ZMod N) :
    ∑ b : Fin k, packingOffset a u (b, s) ∈ Set.Ico (m * k) (m * (k + 1)) := by
  let d := ∑ b : Fin k, (u (b, s)).val
  have hd : d ≤ m * k := calc
    d ≤ ∑ _ : Fin k, m := Finset.sum_le_sum fun b _ ↦ (u (b, s)).isLt.le
    _ = m * k := by simp [mul_comm]
  have hq : d / m ≤ k := Nat.div_le_of_le_mul hd
  have hsum : (∑ b : Fin k, packingOffset a u (b, s)) = d + m * (k - d / m) := by
    simp [packingOffset_apply, Finset.sum_add_distrib, d]
  have hmul : m * (k - d / m) + m * (d / m) = m * k := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hq]
  rw [hsum, Set.mem_Ico, Nat.mul_succ]
  have hmod := Nat.div_add_mod d m
  have hlt := Nat.mod_lt d (u (a, s)).pos
  omega

variable {R : Type*} [CommSemiring R]

/-- Pack one form per residue class into a polynomial. The monomial shift keeps the summands
in disjoint classes modulo `m`, even after balancing the degrees of the shifts. -/
noncomputable def powerPacking (a : Fin k) (m : ℕ) :
    ((Fin k × ZMod N → Fin m) → Exponent N k n → R) →ₗ[R]
      MvPolynomial (Fin k × ZMod N) R :=
  ∑ u, ∑ β : Exponent N k n,
    monomial (packingOffset a u + m • β.val) ∘ₗ LinearMap.proj β ∘ₗ LinearMap.proj u

/-- The packed polynomial is the sum of the expanded forms times their monomial shifts. -/
theorem powerPacking_apply (a : Fin k) (F : (Fin k × ZMod N → Fin m) → Exponent N k n → R) :
    powerPacking a m F =
      ∑ u, monomial (packingOffset a u) 1 * expand m (formToMvPolynomial (F u)) := by
  simp [powerPacking, formToMvPolynomial_apply, Finset.mul_sum, expand_monomial,
    monomial_mul_monomial]

/-- A coefficient in the class of `u` recovers the corresponding coefficient of `F u`. -/
@[simp] theorem coeff_powerPacking (a : Fin k) (F : (Fin k × ZMod N → Fin m) → Exponent N k n → R)
    (u : Fin k × ZMod N → Fin m) (β : Exponent N k n) :
    (powerPacking a m F).coeff (m • β.val + packingOffset a u) = F u β := by
  classical
  have hm : m ≠ 0 := (u (a, 0)).pos.ne'
  have hclass (v : Fin k × ZMod N → Fin m) (δ : Fin k × ZMod N →₀ ℕ)
      (h : m • δ + packingOffset a v = m • β.val + packingOffset a u) : v = u := by
    funext ⟨b, s⟩
    apply Fin.ext
    simpa [Finsupp.add_apply, Finsupp.nsmul_apply, nsmul_eq_mul, Nat.mul_add_mod] using
      congrArg (fun z : Fin k × ZMod N →₀ ℕ ↦ z (b, s) % m) h
  rw [powerPacking_apply, coeff_sum, Fintype.sum_eq_single u]
  · rw [add_comm, coeff_monomial_mul, one_mul, coeff_expand_smul _ hm, coeff_formToMvPolynomial]
  · intro v hv
    rw [coeff_monomial_mul']
    split_ifs with hle
    · by_contra h
      have hmem := mem_support_iff.mpr (right_ne_zero_of_mul h)
      obtain ⟨δ, _, hδ⟩ := Finset.mem_image.mp (support_expand_subset _ hmem)
      exact hv (hclass v δ (by rw [hδ, tsub_add_cancel_of_le hle]))
    · rfl

/-- Distinct families give distinct packed polynomials. -/
theorem powerPacking_injective (a : Fin k) (m : ℕ) :
    Function.Injective (powerPacking (N := N) (n := n) (R := R) a m) := by
  intro F G h
  funext u β
  rw [← coeff_powerPacking a F u β, h, coeff_powerPacking]

end Packing

section Action

variable {W R : Type*} [CommRing W] [IsLocalRing W] [CommRing R] {N k n : ℕ}
  (T : FrobeniusCycle W R N) [CharP R T.p]

/-- Raising to a power of `q` fixes every entry in the image of a letter map. -/
theorem ι_pow_q_pow (s : ZMod N) (y : W) (j : ℕ) : T.ι s y ^ (T.q ^ j) = T.ι s y := by
  have h := T.dvd_ι_add_natCast_sub_pow s y (N * j)
  rw [Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, CharP.cast_eq_zero R T.p,
    zero_dvd_iff, sub_eq_zero] at h
  simpa only [T.q_def, ← pow_mul] using h.symm

/-- The twisted action commutes with expansion by a power of the residue cardinality. -/
theorem twistedAction_expand_q_pow (g : GL (Fin k) W) (j : ℕ)
    (f : MvPolynomial (Fin k × ZMod N) R) :
    T.twistedAction g (expand (T.q ^ j) f) = expand (T.q ^ j) (T.twistedAction g f) := by
  have : Fact T.p.Prime := ⟨T.prime⟩
  have hm : T.q ^ j = T.p ^ (T.e * (N * j)) := by rw [T.q_def, T.P_def, ← pow_mul, ← pow_mul]
  have h (c : Fin k × ZMod N) :
      T.twistedAction g (expand (T.q ^ j) (X c)) = expand (T.q ^ j) (T.twistedAction g (X c)) := by
    rw [expand_X, map_pow, T.twistedAction_X_eq_sum_C_mul, hm, sum_pow_char_pow]
    simp only [mul_pow, ← C_pow, ← hm, T.ι_pow_q_pow, map_sum, map_mul, expand_X, expand_C]
  exact DFunLike.congr_fun (MvPolynomial.algHom_ext h :
    (T.twistedAction g).comp (expand (T.q ^ j)) = (expand (T.q ^ j)).comp (T.twistedAction g)) f

/-- Every exponent in a translated packing is a scaled exponent of one translated form plus
an exponent of the translated shift. The latter has the same block degrees as its shift. -/
theorem exists_eq_add_of_coeff_twistedAction_powerPacking (a : Fin k) (g : GL (Fin k) W)
    (j : ℕ) (F : (Fin k × ZMod N → Fin (T.q ^ j)) → Exponent N k n → R)
    {α : Fin k × ZMod N →₀ ℕ} :
    letI := T.neZero
    (T.twistedAction g (powerPacking a (T.q ^ j) F)).coeff α ≠ 0 →
    ∃ (u : Fin k × ZMod N → Fin (T.q ^ j)) (β : Exponent N k n) (ε : Fin k × ZMod N →₀ ℕ),
      α = T.q ^ j • β.val + ε ∧ (T.letterRep n g *ᵥ F u) β ≠ 0 ∧
      ε ∈ (T.twistedAction g (monomial (packingOffset a u) (1 : R))).support ∧
      ∀ s : ZMod N, (∑ b : Fin k, ε (b, s)) = ∑ b : Fin k, packingOffset a u (b, s) := by
  classical
  let := T.neZero
  intro hα
  simp only [powerPacking_apply, map_sum, map_mul, T.twistedAction_expand_q_pow,
    T.twistedAction_formToMvPolynomial] at hα
  rw [coeff_sum] at hα
  obtain ⟨u, -, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hα
  obtain ⟨ε, hε, γ, hγ, rfl⟩ := Finset.mem_add.mp (support_mul _ _ (mem_support_iff.mpr hu))
  obtain ⟨δ, hδ, rfl⟩ := Finset.mem_image.mp (support_expand_subset _ hγ)
  obtain ⟨β, rfl, hβ⟩ := exists_of_mem_support_formToMvPolynomial hδ
  refine ⟨u, β, ε, add_comm _ _, hβ, hε, fun s ↦ ?_⟩
  have heq := T.isWeightedHomogeneous_twistedAction g
    (isWeightedHomogeneous_monomial _ _ _ rfl :
      IsWeightedHomogeneous letterDegree (monomial (packingOffset a u) (1 : R))
        (Finsupp.weight letterDegree (packingOffset a u))) (mem_support_iff.mp hε)
  simpa only [weight_letterDegree] using congrFun heq s

omit [CharP R T.p] in
/-- After translation, the degree in each letter of every term in the packed polynomial lies
in the same half-open interval, raised by `m * n`, where `m = q ^ j`. -/
theorem sum_mem_Ico_of_coeff_twistedAction_powerPacking (a : Fin k) (g : GL (Fin k) W)
    (j : ℕ) (F : (Fin k × ZMod N → Fin (T.q ^ j)) → Exponent N k n → R) (s : ZMod N)
    {α : Fin k × ZMod N →₀ ℕ} :
    letI := T.neZero
    (T.twistedAction g (powerPacking a (T.q ^ j) F)).coeff α ≠ 0 →
    ∑ b : Fin k, α (b, s) ∈ Set.Ico (T.q ^ j * (n + k)) (T.q ^ j * (n + k + 1)) := by
  let := T.neZero
  intro hα
  simp only [powerPacking, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    map_sum, coeff_sum] at hα
  obtain ⟨u, -, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hα
  obtain ⟨β, -, hβ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
  have heq := T.isWeightedHomogeneous_twistedAction g
    (isWeightedHomogeneous_monomial letterDegree (packingOffset a u + T.q ^ j • β.val) (F u β)
      rfl) hβ
  have hdegree : ∑ b : Fin k, α (b, s) =
      T.q ^ j * n + ∑ b : Fin k, packingOffset a u (b, s) := by
    simpa [weight_letterDegree, Finsupp.add_apply, Finsupp.nsmul_apply, Finset.sum_add_distrib,
      ← Finset.mul_sum, β.property s, add_comm] using congrFun heq s
  rw [hdegree]
  simpa only [Set.mem_Ico, Nat.mul_add, add_assoc, Nat.add_le_add_iff_left,
    Nat.add_lt_add_iff_left] using sum_packingOffset_mem_Ico a u s

/-- When every packed form has bounded defect under the Levi, their translated packing has
scaled defect with an allowance of `2 * (k + 1)` for the balanced shift. -/
theorem defect_le_of_coeff_twistedAction_powerPacking (a a' : Fin k) {g : GL (Fin k) W}
    (j : ℕ) (F : (Fin k × ZMod N → Fin (T.q ^ j)) → Exponent N k n → R) (i : ZMod N)
    {α : Fin k × ZMod N →₀ ℕ} {h : ℝ}
    (hF : ∀ u, F u ∈ T.defectConditions k n a a' ⊥ h)
    (hg : g ∈ leviSubgroup (twoBlockLabel a') W) :
    letI := T.neZero
    (T.twistedAction g (powerPacking a (T.q ^ j) F)).coeff α ≠ 0 →
    T.defect a a' i α ≤ (T.q ^ j : ℕ) * (h + 2 * (k + 1)) := by
  let := T.neZero
  intro hα
  obtain ⟨u, β, ε, rfl, hβ, -, hε⟩ := T.exists_eq_add_of_coeff_twistedAction_powerPacking a g j F hα
  have hβ' : T.defect a a' i β.val ≤ h := le_of_not_gt fun hlt ↦
    hβ (Ideal.mem_bot.mp ((T.mem_defectConditions_iff.mp (hF u)) g hg β ⟨i, hlt⟩))
  have hε' := T.abs_defect_le a a' i fun s ↦
    ((hε s).trans_lt (sum_packingOffset_mem_Ico a u s).2).le
  rw [map_add, map_nsmul, nsmul_eq_mul]
  push_cast at hε' ⊢
  nlinarith only [mul_le_mul_of_nonneg_left hβ' (by positivity : 0 ≤ (T.q : ℝ) ^ j),
    le_of_abs_le hε']

end Action

end TauCeti.FrobeniusCycle
