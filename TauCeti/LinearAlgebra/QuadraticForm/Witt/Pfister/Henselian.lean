/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Valuation.ValuationRing
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import TauCeti.LinearAlgebra.QuadraticForm.Witt.Pfister.Quadratic
import TauCeti.LinearAlgebra.QuadraticForm.Henselian
import TauCeti.RingTheory.Henselian.SquareClasses

/-!
# Unit reduction, the principal-unit and the independent-value criteria for quadratic Pfister forms

Let `R` be a henselian valuation ring, of arbitrary rank, with fraction field `K` and residue
field `κ`. A *unit Pfister form* is a quadratic Pfister form `⟨⟨ε₁, …, εₘ⟩⟩_b ⊗ [1, a₀]` over `K`
whose slots `εᵢ` are units of `R` and whose terminal entry `a₀` lies in `R` with `1 - 4 a₀` a unit.
Its reduction `⟨⟨r ε₁, …, r εₘ⟩⟩_b ⊗ [1, r a₀]` over `κ`, with `r : R → κ` the residue map, is
then nonsingular, and the form is isotropic over `K` exactly when its reduction is isotropic over
`κ`. This holds in every characteristic,
including the dyadic case of residue characteristic two.

The unit Pfister form and its reduction are the coordinate scalar extensions to `K` and to `κ` of
one quadratic form over `R`, the quadratic Pfister form `TauCeti.quadraticPfister ε a₀`. The
statement is then `QuadraticForm.anisotropic_extendScalars_iff_residueField`.

The hypothesis that `1 - 4 a₀` is a unit cannot be dropped: over `ℚ₃`, with `a₀ = -1 / 2` and
`1 - 4 a₀ = 3`, the form `[1, -1 / 2] ≅ ⟨1, -3⟩` is anisotropic, while its reduction
`[1, 1] = (x - y)²` over `𝔽₃` is isotropic.

Only the reduction step uses the valuation ring: over any henselian local ring, an isotropic
nonsingular reduction makes the form isotropic over every nontrivial `R`-algebra.

If some slot `εᵢ` is a principal unit, the form is isotropic, with no condition on `a₀`. When `2`
is a unit of `R`, Hensel's lemma makes `εᵢ` a square, and a Pfister form with a square slot is
isotropic. When `2` is not a unit, `1 - 4 a₀` is automatically a unit, the reduced slot
`r εᵢ = 1` is a square, and the residual zero lifts.

Finally, let `π₁, …, πₛ` be units of `K` whose valuations are independent modulo squares in the
value group: no product `∏ i ∈ S, v (πᵢ)` over a nonempty set `S` of indices is a square. Then the
unit Pfister form `ρ` and the larger form `⟨⟨π₁, …, πₛ⟩⟩_b ⊗ ρ` are isotropic together. If the
reduction of `ρ` is anisotropic, the value of `ρ` at a nonzero vector `x` is the square of a
coordinate of greatest valuation times a unit, so it has square valuation. The form
`⟨⟨π₁, …, πₛ⟩⟩_b ⊗ ρ` is the orthogonal sum of the forms `(∏ i ∈ S, -πᵢ) ρ`, whose values at
nonzero vectors have valuations in pairwise distinct classes modulo squares; two such values never
cancel, so the sum is anisotropic. The proof adds the slots `πᵢ` one at a time, through
`⟨⟨b⟩⟩_b ⊗ ρ' = ρ' ⊥ -b ρ'`. This direction holds for every valuation on `K`, with no henselian
hypothesis.

## Main results

* `TauCeti.not_anisotropic_quadraticPfister_of_not_anisotropic_residue`: over a henselian local
  ring, a zero of the nonsingular reduction lifts to a zero of the quadratic Pfister form.
* `TauCeti.anisotropic_quadraticPfister_iff_residue`: **unit reduction**, a unit Pfister form over
  the fraction field of a henselian valuation ring is anisotropic exactly when its reduction to the
  residue field is.
* `TauCeti.not_anisotropic_quadraticPfister_of_residue_eq_one`: **the principal-unit criterion**,
  over a henselian local ring, a quadratic Pfister form with unit slots one of which is a principal
  unit is isotropic.
* `TauCeti.anisotropic_quadraticPfister_append_of_isSquare_valuation`: for any valuation on `K`,
  adding slots with independent valuations modulo squares to a quadratic Pfister form whose values
  at nonzero vectors are nonzero with square valuations gives an anisotropic form.
* `TauCeti.anisotropic_quadraticPfister_append_of_anisotropic_residue`: over a valuation subring,
  not necessarily henselian, adding such slots to a unit Pfister form with anisotropic reduction
  gives an anisotropic form.
* `TauCeti.quadraticPfister_isotropic_tfae_of_independent_values`: **the independent-value
  criterion**, over a henselian valuation subring: the reduction of a unit Pfister form `ρ` is
  isotropic, `ρ` is isotropic, and `⟨⟨π₁, …, πₛ⟩⟩_b ⊗ ρ` is isotropic, all at once.

## References

* P. Dittmann and F. Pop, *Characterizing finitely generated fields by a single field axiom*,
  §3, Proposition 3.2(1), (2) and its proof, assertion (∗).
* R. Elman, N. Karpenko, and A. Merkurjev, *The Algebraic and Geometric Theory of Quadratic
  Forms*, American Mathematical Society Colloquium Publications 56 (2008), §9.B, for quadratic
  Pfister forms in every characteristic.
-/

public section

open IsLocalRing QuadraticMap

namespace TauCeti

variable {R : Type*} [CommRing R] {m : ℕ}

/-- If `1 - 4 a₀` is a unit, the reduction of the quadratic Pfister form is nonsingular, so its
quadratic radical is trivial. -/
private theorem radical_quadraticPfister_residue_eq_bot [IsLocalRing R]
    (ε : Fin m → Rˣ) {a₀ : R} (ha₀ : IsUnit (1 - 4 * a₀)) :
    (quadraticPfister (fun i ↦ Units.map (residue R : R →* ResidueField R) (ε i))
      (residue R a₀)).radical = ⊥ := by
  have h := (residue_ne_zero_iff_isUnit _).mpr ha₀
  rw [map_sub, map_one, map_mul, map_ofNat] at h
  exact eq_bot_mono radical_le_ker_polarBilin
    (LinearMap.BilinForm.Nondegenerate.ker_eq_bot
      ((nondegenerate_polarBilin_quadraticPfister_iff _ _).mpr h))

/-- **Lifting a residual zero of a quadratic Pfister form.** Let `R` be a henselian local ring, `S`
a nontrivial `R`-algebra, `ε₁, …, εₘ` units of `R` and `a₀ ∈ R` with `1 - 4 a₀` a unit. If the
reduction `⟨⟨r ε₁, …, r εₘ⟩⟩_b ⊗ [1, r a₀]` is isotropic over the residue field, `r` being the
residue map, then `⟨⟨ε₁, …, εₘ⟩⟩_b ⊗ [1, a₀]` is isotropic over `S`. -/
theorem not_anisotropic_quadraticPfister_of_not_anisotropic_residue [HenselianLocalRing R]
    {S : Type*} [CommRing S] [Nontrivial S] [Algebra R S] (ε : Fin m → Rˣ) {a₀ : R}
    (ha₀ : IsUnit (1 - 4 * a₀))
    (h : ¬(quadraticPfister (fun i ↦ Units.map (residue R : R →* ResidueField R) (ε i))
      (residue R a₀)).Anisotropic) :
    ¬(quadraticPfister (fun i ↦ Units.map (algebraMap R S : R →* S) (ε i))
      (algebraMap R S a₀)).Anisotropic := by
  have hκ : QuadraticForm.extendScalars (ResidueField R) (quadraticPfister ε a₀) =
      quadraticPfister (fun i ↦ Units.map (residue R : R →* ResidueField R) (ε i))
        (residue R a₀) := by
    rw [extendScalars_quadraticPfister, ResidueField.algebraMap_eq]
  rw [← hκ] at h
  rw [← extendScalars_quadraticPfister]
  refine QuadraticForm.not_anisotropic_extendScalars_of_not_anisotropic_residueField _ ?_ h
  rw [hκ]
  exact radical_quadraticPfister_residue_eq_bot ε ha₀

/-- **Unit reduction** (Dittmann--Pop, proof of Proposition 3.2, assertion (∗)). Let `R` be a
henselian valuation ring, of arbitrary rank, with fraction field `K`. For units `ε₁, …, εₘ` of `R`
and `a₀ ∈ R` with `1 - 4 a₀` a unit, the quadratic Pfister form `⟨⟨ε₁, …, εₘ⟩⟩_b ⊗ [1, a₀]` over
`K` is anisotropic exactly when its reduction `⟨⟨r ε₁, …, r εₘ⟩⟩_b ⊗ [1, r a₀]` over the residue
field is anisotropic, `r` being the residue map. This holds in every characteristic, including
residue characteristic two. -/
theorem anisotropic_quadraticPfister_iff_residue [IsDomain R] [ValuationRing R]
    [HenselianLocalRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (ε : Fin m → Rˣ) {a₀ : R} (ha₀ : IsUnit (1 - 4 * a₀)) :
    (quadraticPfister (fun i ↦ Units.map (algebraMap R K : R →* K) (ε i))
        (algebraMap R K a₀)).Anisotropic ↔
      (quadraticPfister (fun i ↦ Units.map (residue R : R →* ResidueField R) (ε i))
        (residue R a₀)).Anisotropic := by
  have hκ : QuadraticForm.extendScalars (ResidueField R) (quadraticPfister ε a₀) =
      quadraticPfister (fun i ↦ Units.map (residue R : R →* ResidueField R) (ε i))
        (residue R a₀) := by
    rw [extendScalars_quadraticPfister, ResidueField.algebraMap_eq]
  rw [← extendScalars_quadraticPfister, ← hκ]
  refine QuadraticForm.anisotropic_extendScalars_iff_residueField _ ?_
  rw [hκ]
  exact radical_quadraticPfister_residue_eq_bot ε ha₀

/-- **The principal-unit criterion** (Dittmann--Pop, Proposition 3.2(1)). Let `R` be a henselian
local ring, `S` a nontrivial `R`-algebra, `ε₁, …, εₘ` units of `R` and `a₀ ∈ R`. If some slot `εᵢ`
is a principal unit, that is reduces to `1` in the residue field, then the quadratic Pfister form
`⟨⟨ε₁, …, εₘ⟩⟩_b ⊗ [1, a₀]` is isotropic over `S`. No condition is imposed on `1 - 4 a₀`. A
principal unit as terminal entry alone gives nothing: over `𝔽₂((t))` the form `[1, 1 + t]` is
anisotropic, its reduction `[1, 1]` being anisotropic over `𝔽₂`. -/
theorem not_anisotropic_quadraticPfister_of_residue_eq_one [HenselianLocalRing R] {S : Type*}
    [CommRing S] [Nontrivial S] [Algebra R S] (ε : Fin m → Rˣ) (a₀ : R) {i : Fin m}
    (hi : residue R (ε i) = 1) :
    ¬(quadraticPfister (fun j ↦ Units.map (algebraMap R S : R →* S) (ε j))
      (algebraMap R S a₀)).Anisotropic := by
  have hres : IsSquare (residue R (ε i)) := ⟨1, by rw [hi, mul_one]⟩
  by_cases h2 : IsUnit (2 : R)
  · -- If `2` is a unit, `εᵢ` is a square by Hensel's lemma, since its residue `1` is.
    have hsq := ((HenselianLocalRing.isSquare_iff_residue_isSquare h2 (ε i).isUnit).mpr hres).map
      (algebraMap R S)
    exact not_anisotropic_quadraticPfister_of_isSquare _ _ (i := i) (by simpa using hsq)
  · -- Otherwise `2` lies in the maximal ideal, so `1 - 4 a₀` is a unit, and the reduction, whose
    -- slot `r εᵢ = 1` is a square, is isotropic.
    have h4 : 4 * a₀ ∈ maximalIdeal R := by
      rw [show (4 : R) * a₀ = 2 * (2 * a₀) by ring]
      exact Ideal.mul_mem_right _ _ ((mem_maximalIdeal _).mpr h2)
    have ha₀ : IsUnit (1 - 4 * a₀) :=
      isUnit_one_sub_self_of_mem_nonunits _ ((mem_maximalIdeal _).mp h4)
    exact not_anisotropic_quadraticPfister_of_not_anisotropic_residue ε ha₀
      (not_anisotropic_quadraticPfister_of_isSquare _ _ (i := i) (by simpa using hres))

/-! ### The independent-value criterion -/

section Valuation

variable {K : Type*} [Field K] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

/-- If no product of the values `v (π i)` over a nonempty set of indices is a square, then no
product `∏ j, v (π j) ^ e j` with an odd exponent `e i` is a square. -/
private theorem not_isSquare_prod_pow (v : Valuation K Γ₀) {s : ℕ} {π : Fin s → Kˣ}
    (hπ : ∀ S : Finset (Fin s), S.Nonempty → ¬IsSquare (∏ i ∈ S, v (π i)))
    (e : Fin s → ℕ) {i : Fin s} (hi : Odd (e i)) : ¬IsSquare (∏ j, v (π j) ^ e j) := by
  classical
  intro hsq
  refine hπ (Finset.univ.filter fun j ↦ Odd (e j)) ⟨i, by simp [hi]⟩ ?_
  have hc : ∏ j, v (π j) ^ (e j / 2) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _ ((v.ne_zero_iff).mpr (π j).ne_zero)
  -- `v (π j) ^ e j` is `v (π j)` or `1`, according to the parity of `e j`, times a square.
  have h : ∏ j, v (π j) ^ e j = (∏ j ∈ Finset.univ.filter fun j ↦ Odd (e j), v (π j)) *
      (∏ j, v (π j) ^ (e j / 2)) ^ 2 := by
    rw [Finset.prod_filter, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    conv_lhs => rw [← Nat.div_add_mod (e j) 2]
    rw [pow_add, pow_mul', mul_comm]
    congr 1
    rcases Nat.mod_two_eq_zero_or_one (e j) with h | h <;> simp [Nat.odd_iff, h]
  have := hsq.div (IsSquare.sq (∏ j, v (π j) ^ (e j / 2)))
  rwa [h, mul_div_cancel_right₀ _ (pow_ne_zero 2 hc)] at this

/-- The inductive step of the independent-value criterion. Let `ρ` be a form whose values at
nonzero vectors are nonzero, with valuations in the classes of the products `∏ j, v (π j) ^ e j`
modulo squares. If `v b` lies in none of these classes, then the values of `ρ ⊥ -b ρ` at nonzero
vectors are nonzero, with valuations in the classes of the products for the slots `b, π`. -/
private theorem forall_ne_zero_prod_neg_smul {M : Type*} [AddCommGroup M] [Module K M]
    (v : Valuation K Γ₀) {ρ : QuadraticForm K M} (b : Kˣ) {n : ℕ} (π : Fin n → Kˣ)
    (hπ : ∀ e : Fin n → ℕ, ¬IsSquare (v b * ∏ j, v (π j) ^ e j))
    (hρ : ∀ x ≠ 0, ρ x ≠ 0 ∧ ∃ e : Fin n → ℕ, IsSquare (v (ρ x) * ∏ j, v (π j) ^ e j)) :
    ∀ x ≠ 0, ρ.prod (-(b : K) • ρ) x ≠ 0 ∧ ∃ e : Fin (n + 1) → ℕ,
      IsSquare (v (ρ.prod (-(b : K) • ρ) x) *
        ∏ j, v ((Fin.cons b π : Fin (n + 1) → Kˣ) j : K) ^ e j) := by
  -- The value `ρ x` has exponent `0` at the new slot, and the value `-b ρ y` has exponent `1`.
  have h₀ (x : M) (hx : x ≠ 0) : ρ x ≠ 0 ∧ ∃ e : Fin (n + 1) → ℕ,
      IsSquare (v (ρ x) * ∏ j, v ((Fin.cons b π : Fin (n + 1) → Kˣ) j : K) ^ e j) := by
    obtain ⟨hx0, e, he⟩ := hρ x hx
    exact ⟨hx0, Fin.cons 0 e, by simpa [Fin.prod_univ_succ] using he⟩
  have h₁ (y : M) (hy : y ≠ 0) : -(b : K) * ρ y ≠ 0 ∧ ∃ e : Fin (n + 1) → ℕ,
      IsSquare (v (-(b : K) * ρ y) *
        ∏ j, v ((Fin.cons b π : Fin (n + 1) → Kˣ) j : K) ^ e j) := by
    obtain ⟨hy0, e, he⟩ := hρ y hy
    refine ⟨mul_ne_zero (neg_ne_zero.mpr b.ne_zero) hy0, Fin.cons 1 e, ?_⟩
    convert (IsSquare.sq (v b)).mul he using 1
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, pow_one, map_mul,
      Valuation.map_neg, _root_.sq]
    simp only [mul_left_comm, mul_assoc]
  rintro ⟨x, y⟩ hxy
  simp only [QuadraticMap.prod_apply, smul_apply, smul_eq_mul]
  by_cases hy : y = 0
  · have hx : x ≠ 0 := by rintro rfl; exact hxy (by simp [hy])
    simpa [hy] using h₀ x hx
  by_cases hx : x = 0
  · simpa [hx] using h₁ y hy
  obtain ⟨hx0, e₁, he₁⟩ := hρ x hx
  obtain ⟨hy0, e₂, he₂⟩ := hρ y hy
  -- The two summands have distinct valuations: otherwise `v b` times a product of values
  -- `v (π j)` would be a square.
  have hne : v (ρ x) ≠ v (-(b : K) * ρ y) := by
    intro heq
    rw [map_mul, Valuation.map_neg] at heq
    have hy' : v (ρ y) ≠ 0 := (v.ne_zero_iff).mpr hy0
    refine hπ (e₁ + e₂) ?_
    have := (he₁.mul he₂).div (IsSquare.sq (v (ρ y)))
    convert this using 1
    rw [eq_div_iff (pow_ne_zero 2 hy'), heq]
    simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib, _root_.sq]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  have hsum := v.map_add_of_distinct_val hne
  have hmax : max (v (ρ x)) (v (-(b : K) * ρ y)) ≠ 0 :=
    (lt_max_of_lt_left (pos_iff_ne_zero.mpr ((v.ne_zero_iff).mpr hx0))).ne'
  refine ⟨fun h ↦ hmax (by rw [← hsum, h, map_zero]), ?_⟩
  rw [hsum]
  rcases max_choice (v (ρ x)) (v (-(b : K) * ρ y)) with h | h <;> rw [h]
  · exact (h₀ x hx).2
  · exact (h₁ y hy).2

/-- The values of `⟨⟨π⟩⟩_b ⊗ ρ` at nonzero vectors are nonzero, with valuations in the classes of
the products `∏ j, v (π j) ^ e j` modulo squares, when the values of `ρ` at nonzero vectors are
nonzero with square valuations and no such product with an odd exponent is a square. -/
private theorem forall_ne_zero_quadraticPfister_append (v : Valuation K Γ₀) (c : Fin m → Kˣ)
    (a₀ : K)
    (hρ : ∀ x ≠ 0, quadraticPfister c a₀ x ≠ 0 ∧ IsSquare (v (quadraticPfister c a₀ x)))
    {s : ℕ} (π : Fin s → Kˣ)
    (hπ : ∀ (e : Fin s → ℕ) (i : Fin s), Odd (e i) → ¬IsSquare (∏ j, v (π j) ^ e j)) :
    ∀ x ≠ 0, quadraticPfister (Fin.append π c) a₀ x ≠ 0 ∧ ∃ e : Fin s → ℕ,
      IsSquare (v (quadraticPfister (Fin.append π c) a₀ x) * ∏ j, v (π j) ^ e j) := by
  induction s with
  | zero =>
    obtain rfl : π = Fin.elim0 := Subsingleton.elim _ _
    rw [Fin.elim0_append]
    obtain ⟨f⟩ := quadraticPfister_comp_cast_equivalent (Nat.zero_add m) c a₀
    intro x hx
    rw [← f.map_app x]
    obtain ⟨h0, hsq⟩ := hρ (f x) (by simpa using hx)
    exact ⟨h0, Fin.elim0, by simpa using hsq⟩
  | succ s ih =>
    obtain ⟨b, π, rfl⟩ : ∃ b π', π = Fin.cons b π' :=
      ⟨π 0, Fin.tail π, (Fin.cons_self_tail π).symm⟩
    obtain ⟨f⟩ := quadraticPfister_append_cons_equivalent_prod b π c a₀
    intro x hx
    rw [← f.map_app x]
    refine forall_ne_zero_prod_neg_smul v b π (fun e ↦ ?_) (ih π fun e i hi ↦ ?_) (f x)
      (by simpa using hx)
    · simpa [Fin.prod_univ_succ] using hπ (Fin.cons 1 e) 0 (by simp)
    · simpa [Fin.prod_univ_succ] using hπ (Fin.cons 0 e) i.succ (by simpa using hi)

/-- **Independent values keep a Pfister form anisotropic.** Let `v` be a valuation on `K`, and
let `ρ = ⟨⟨c₁, …, cₘ⟩⟩_b ⊗ [1, a₀]` be a quadratic Pfister form whose values at nonzero vectors are
nonzero with square valuations. Let `π₁, …, πₛ` be units whose valuations are independent modulo
squares: no product `∏ i ∈ S, v (π i)` over a nonempty `S` is a square. Then
`⟨⟨π₁, …, πₛ⟩⟩_b ⊗ ρ`, the quadratic Pfister form with slots `Fin.append π c`, is anisotropic. -/
theorem anisotropic_quadraticPfister_append_of_isSquare_valuation (v : Valuation K Γ₀) {s : ℕ}
    (π : Fin s → Kˣ) (c : Fin m → Kˣ) (a₀ : K)
    (hπ : ∀ S : Finset (Fin s), S.Nonempty → ¬IsSquare (∏ i ∈ S, v (π i)))
    (hρ : ∀ x ≠ 0, quadraticPfister c a₀ x ≠ 0 ∧ IsSquare (v (quadraticPfister c a₀ x))) :
    (quadraticPfister (Fin.append π c) a₀).Anisotropic := fun x hx ↦ by_contra fun hx0 ↦
  (forall_ne_zero_quadraticPfister_append v c a₀ hρ π
    (fun e _ hi ↦ not_isSquare_prod_pow v hπ e hi) x hx0).1 hx

end Valuation

variable {K : Type*} [Field K]

/-- **Anisotropic reduction and independent values** (Dittmann--Pop, proof of
Proposition 3.2(2)). Let `O` be a valuation subring of `K`, `ε₁, …, εₘ` units of `O` and `a₀ ∈ O`
such that the reduction `⟨⟨r ε₁, …, r εₘ⟩⟩_b ⊗ [1, r a₀]` over the residue field is anisotropic,
`r` being the residue map. Let `π₁, …, πₛ` be units of `K` whose valuations are independent modulo
squares in the value group. Then `⟨⟨π₁, …, πₛ⟩⟩_b ⊗ ⟨⟨ε₁, …, εₘ⟩⟩_b ⊗ [1, a₀]` is anisotropic over
`K`. Neither henselianity nor a condition on `1 - 4 a₀` is needed. -/
theorem anisotropic_quadraticPfister_append_of_anisotropic_residue (O : ValuationSubring K)
    {s : ℕ} (ε : Fin m → Oˣ) (a₀ : O) (π : Fin s → Kˣ)
    (hπ : ∀ S : Finset (Fin s), S.Nonempty → ¬IsSquare (∏ i ∈ S, O.valuation (π i : K)))
    (h : (quadraticPfister (fun i ↦ Units.map (residue O : O →* ResidueField O) (ε i))
      (residue O a₀)).Anisotropic) :
    (quadraticPfister (Fin.append π fun i ↦ Units.map (algebraMap O K : O →* K) (ε i))
      (algebraMap O K a₀)).Anisotropic := by
  have hκ : QuadraticForm.extendScalars (ResidueField O) (quadraticPfister ε a₀) =
      quadraticPfister (fun i ↦ Units.map (residue O : O →* ResidueField O) (ε i))
        (residue O a₀) := by
    rw [extendScalars_quadraticPfister, ResidueField.algebraMap_eq]
  rw [← hκ] at h
  refine anisotropic_quadraticPfister_append_of_isSquare_valuation O.valuation π _ _ hπ
    fun x hx ↦ ?_
  rw [← extendScalars_quadraticPfister]
  obtain ⟨j, hj, hval⟩ := QuadraticForm.exists_valuation_extendScalars_apply_eq_sq _ h hx
  -- The coordinate `x j` of greatest valuation is nonzero, since `x` is.
  have hxj : O.valuation (x j) ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    exact ((pos_iff_ne_zero.mpr ((O.valuation.ne_zero_iff).mpr hi)).trans_le (hj i)).ne'
  refine ⟨fun h0 ↦ hxj ?_, ⟨_, hval.trans (sq _)⟩⟩
  rw [h0, map_zero] at hval
  exact pow_eq_zero_iff two_ne_zero |>.mp hval.symm

/-- **The independent-value criterion** (Dittmann--Pop, Proposition 3.2(2) and its proof). Let `O`
be a henselian valuation subring of `K`, of arbitrary rank, `ε₁, …, εₘ` units of `O` and `a₀ ∈ O`
with `1 - 4 a₀` a unit, so that the unit Pfister form `⟨⟨ε₁, …, εₘ⟩⟩_b ⊗ [1, a₀]` has nonsingular
reduction. Let `π₁, …, πₛ` be units of `K` whose valuations are independent modulo squares in the
value group: no product `∏ i ∈ S, v (π i)` over a nonempty `S` is a square. Then the following are
equivalent:
* the reduction `⟨⟨r ε₁, …, r εₘ⟩⟩_b ⊗ [1, r a₀]` is isotropic over the residue field, `r` being
  the residue map;
* `⟨⟨ε₁, …, εₘ⟩⟩_b ⊗ [1, a₀]` is isotropic over `K`;
* `⟨⟨π₁, …, πₛ⟩⟩_b ⊗ ⟨⟨ε₁, …, εₘ⟩⟩_b ⊗ [1, a₀]`, the quadratic Pfister form with slots
  `Fin.append π ε`, is isotropic over `K`.
With no `π` this is unit reduction, `TauCeti.anisotropic_quadraticPfister_iff_residue`. -/
theorem quadraticPfister_isotropic_tfae_of_independent_values (O : ValuationSubring K)
    [HenselianLocalRing O] {s : ℕ} (ε : Fin m → Oˣ) (a₀ : O) (ha₀ : IsUnit (1 - 4 * a₀))
    (π : Fin s → Kˣ)
    (hπ : ∀ S : Finset (Fin s), S.Nonempty → ¬IsSquare (∏ i ∈ S, O.valuation (π i : K))) :
    [¬(quadraticPfister (fun i ↦ Units.map (residue O : O →* ResidueField O) (ε i))
        (residue O a₀)).Anisotropic,
      ¬(quadraticPfister (fun i ↦ Units.map (algebraMap O K : O →* K) (ε i))
        (algebraMap O K a₀)).Anisotropic,
      ¬(quadraticPfister (Fin.append π fun i ↦ Units.map (algebraMap O K : O →* K) (ε i))
        (algebraMap O K a₀)).Anisotropic].TFAE := by
  tfae_have 1 → 2 := not_anisotropic_quadraticPfister_of_not_anisotropic_residue (S := K) ε ha₀
  tfae_have 2 → 3 := not_anisotropic_quadraticPfister_append π
  tfae_have 3 → 1 := fun h h' ↦
    h (anisotropic_quadraticPfister_append_of_anisotropic_residue O ε a₀ π hπ h')
  tfae_finish

end TauCeti
