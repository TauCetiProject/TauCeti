/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.QuadraticForm.Witt.Pfister.Basic
import TauCeti.LinearAlgebra.QuadraticForm.Witt.Round

/-!
# Pfister forms are round

Over any field, the units represented by a diagonal Pfister form `⟨⟨a₁, …, aₙ⟩⟩` are exactly its
similarity factors, the units `c` with `c • ⟨⟨a₁, …, aₙ⟩⟩ ≅ ⟨⟨a₁, …, aₙ⟩⟩`.

This is the case `Q = ⟨1⟩` of a statement about the tensor product `⟨⟨a₁, …, aₙ⟩⟩_b ⊗ Q` of a
bilinear Pfister form with a quadratic form `Q`: if every unit represented by `Q` is a similarity
factor of `Q`, then the same holds for the tensor product. It rests on the roundness step
`TauCeti.smul_prod_neg_smul_equivalent_of_represents`. For `Q = [1, a₀]` the tensor product is a
quadratic Pfister form.

## Main results

* `TauCeti.pi_pfisterForm_smul_smul_equivalent_of_represents`: if every unit represented by `Q` is a
  similarity factor of `Q`, then every unit represented by `⟨⟨a₁, …, aₙ⟩⟩_b ⊗ Q` is a similarity
  factor of it.
* `TauCeti.presentedForm_pfisterForm_smul_equivalent_of_represents`: every unit represented by a
  Pfister form is a similarity factor of it.
* `TauCeti.presentedForm_pfisterForm_smul_equivalent_iff`: **Pfister forms are round**.
* `Units.pfisterFormClass_cons_mul_of_represents`: if `2` is invertible, a slot may be multiplied by
  a unit that the Pfister form of the other slots represents.
* `TauCeti.not_anisotropic_pfisterFormClass_cons_iff`: if `2` is invertible, `⟨⟨c, a₁, …, aₙ⟩⟩` is
  isotropic exactly when `⟨⟨a₁, …, aₙ⟩⟩` represents the unit `c`.

## References

* T. Y. Lam, *Introduction to Quadratic Forms over Fields* (2005), Chapter X, §1, with the
  convention `⟨⟨a⟩⟩ = ⟨1, a⟩`. Here `⟨⟨a⟩⟩ = ⟨1, -a⟩`.
* R. Elman, N. Karpenko, and A. Merkurjev, *The Algebraic and Geometric Theory of Quadratic Forms*,
  American Mathematical Society Colloquium Publications 56 (2008), Chapter II, §9: Proposition 9.8
  (p. 54) for the inductive step, and Corollary 9.9 (p. 54), the same theorem for quadratic Pfister
  forms. Proposition 9.8 also contains the isotropy criterion.
-/

public section

open QuadraticMap

namespace TauCeti

variable {K : Type*} [Field K] {n : ℕ}

/-- Let `Q` be a quadratic form, every represented unit of which is a similarity factor. Then every
unit represented by `⟨⟨a₁, …, aₙ⟩⟩_b ⊗ Q`, the orthogonal sum of the forms `w k • Q` over the
weights `w k` of `TauCeti.pfisterForm a`, is a similarity factor of it. -/
theorem pi_pfisterForm_smul_smul_equivalent_of_represents {V : Type*} [AddCommGroup V] [Module K V]
    {Q : QuadraticForm K V} (hQ : ∀ c : Kˣ, Q.Represents (c : K) → ((c : K) • Q).Equivalent Q)
    (a : Fin n → Kˣ) {c : Kˣ}
    (hc : (QuadraticMap.pi fun k ↦ (pfisterForm a k : K) • Q).Represents (c : K)) :
    ((c : K) • QuadraticMap.pi fun k ↦ (pfisterForm a k : K) • Q).Equivalent
      (QuadraticMap.pi fun k ↦ (pfisterForm a k : K) • Q) := by
  induction n generalizing c with
  | zero =>
    have : Unique (Fin (2 ^ 0)) := (finCongr (pow_zero 2)).unique
    have e : (QuadraticMap.pi fun k ↦ (pfisterForm a k : K) • Q).Equivalent Q :=
      ⟨{ toLinearEquiv := LinearEquiv.funUnique (Fin (2 ^ 0)) K V, map_app' x := by simp }⟩
    exact (e.smul _).trans ((hQ c ((e.some.represents_iff _).mp hc)).trans e.symm)
  | succ n ih =>
    cases a using Fin.consCases with
    | cons b a =>
      have e := b.pi_pfisterForm_cons_smul_equivalent_prod a Q
      refine (e.smul _).trans (Equivalent.trans ?_ e.symm)
      exact smul_prod_neg_smul_equivalent_of_represents (fun d hd ↦ ih a hd) _ c
        ((e.some.represents_iff _).mp hc)

/-- Every unit represented by a Pfister form is a similarity factor of it. -/
theorem presentedForm_pfisterForm_smul_equivalent_of_represents (a : Fin n → Kˣ) {c : Kˣ}
    (hc : (presentedForm ⟨2 ^ n, pfisterForm a⟩).Represents (c : K)) :
    ((c : K) • presentedForm ⟨2 ^ n, pfisterForm a⟩).Equivalent
      (presentedForm ⟨2 ^ n, pfisterForm a⟩) := by
  rw [presentedForm_eq_pi] at hc ⊢
  refine pi_pfisterForm_smul_smul_equivalent_of_represents (fun d hd ↦ ?_) a hc
  exact ((isRepresentedBy_smul_sq_iff _ d.ne_zero).mpr hd).equivalent_of_finrank_eq rfl

/-- **Pfister forms are round**: over any field, a unit is a similarity factor of a Pfister form
exactly when the form represents it. -/
@[simp↓]
theorem presentedForm_pfisterForm_smul_equivalent_iff (a : Fin n → Kˣ) (c : Kˣ) :
    ((c : K) • presentedForm ⟨2 ^ n, pfisterForm a⟩).Equivalent
        (presentedForm ⟨2 ^ n, pfisterForm a⟩) ↔
      c ∈ unitValueSet (presentedForm ⟨2 ^ n, pfisterForm a⟩) :=
  ⟨fun h ↦ mem_unitValueSet.mpr
      (represents_of_smul_equivalent (represents_presentedForm_pfisterForm_one a) h),
    fun h ↦ presentedForm_pfisterForm_smul_equivalent_of_represents a (mem_unitValueSet.mp h)⟩

/-- In fold zero the form is `⟨1⟩`, and the square of a unit is a similarity factor of it. -/
example (a : Fin 0 → Kˣ) (r : Kˣ) :
    (((r ^ 2 : Kˣ) : K) • presentedForm ⟨2 ^ 0, pfisterForm a⟩).Equivalent
      (presentedForm ⟨2 ^ 0, pfisterForm a⟩) :=
  presentedForm_pfisterForm_smul_equivalent_of_represents a
    ((represents_iff _ _).mpr (Set.mem_range.mpr
      ⟨fun _ ↦ r, by rw [presentedForm_apply]; simp [pow_two]⟩))

variable [Invertible (2 : K)]

/-- If a Pfister form `ρ` over a field in which `2` is invertible represents the unit `y`, then
`⟨y⟩ ⊗ ρ ≅ ρ`. -/
theorem mk_rankOne_mul_pfisterFormClass_of_represents (a : Fin n → Kˣ) {y : Kˣ}
    (hy : (presentedForm ⟨2 ^ n, pfisterForm a⟩).Represents (y : K)) :
    Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ y⟩ * pfisterFormClass a = pfisterFormClass a := by
  have h := formClass_smul y _ (nondegenerate_presentedForm ⟨2 ^ n, pfisterForm a⟩)
  rw [formClass_mk _ _ _ (presentedForm_pfisterForm_smul_equivalent_of_represents a hy),
    formClass_presentedForm, ← pfisterFormClass_eq_mk] at h
  exact h.symm

/-- If the Pfister form `⟨⟨a₁, …, aₙ⟩⟩` over a field in which `2` is invertible represents the unit
`y`, then `⟨⟨b y, a₁, …, aₙ⟩⟩ ≅ ⟨⟨b, a₁, …, aₙ⟩⟩` for every unit `b`. -/
theorem _root_.Units.pfisterFormClass_cons_mul_of_represents (b : Kˣ) {a : Fin n → Kˣ} {y : Kˣ}
    (hy : (presentedForm ⟨2 ^ n, pfisterForm a⟩).Represents (y : K)) :
    pfisterFormClass (Fin.cons (b * y) a) = pfisterFormClass (Fin.cons b a) := by
  rw [pfisterFormClass_cons, pfisterFormClass_cons, add_mul, add_mul, ← neg_mul,
    ← RegularFormClass.mk_rankOne_mul_mk_rankOne, mul_assoc,
    mk_rankOne_mul_pfisterFormClass_of_represents a hy]

/-- Over a field in which `2` is invertible, the Pfister form `⟨⟨c, a₁, …, aₙ⟩⟩` is isotropic
exactly when `⟨⟨a₁, …, aₙ⟩⟩` represents the unit `c`. -/
theorem not_anisotropic_pfisterFormClass_cons_iff (a : Fin n → Kˣ) (c : Kˣ) :
    ¬ (pfisterFormClass (Fin.cons c a)).Anisotropic ↔
      (presentedForm ⟨2 ^ n, pfisterForm a⟩).Represents (c : K) := by
  have e := c.pi_pfisterForm_cons_smul_equivalent_prod a sq
  rw [← presentedForm_eq_pi ⟨2 ^ (n + 1), pfisterForm (Fin.cons c a)⟩,
    ← presentedForm_eq_pi ⟨2 ^ n, pfisterForm a⟩] at e
  rw [pfisterFormClass_eq_mk, RegularFormClass.anisotropic_mk, e.anisotropic_iff]
  exact (prod_neg_smul_tfae
    (fun d hd ↦ presentedForm_pfisterForm_smul_equivalent_of_represents a hd)
    (nondegenerate_polar_iff.mpr (nondegenerate_presentedForm _)) c).out 1 3

end TauCeti
