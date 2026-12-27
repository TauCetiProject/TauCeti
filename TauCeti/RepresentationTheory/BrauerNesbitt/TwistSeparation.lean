/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.OrderOfElement
public import TauCeti.RepresentationTheory.Character.Twist
public import TauCeti.RepresentationTheory.Charpoly
public import TauCeti.RepresentationTheory.Semisimple
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Algebra.Polynomial.BigOperators
import TauCeti.Data.Multiset.VAddSeparation
import TauCeti.LinearAlgebra.Charpoly.Inverse
import TauCeti.LinearAlgebra.Matrix.Charpoly.Smul
import TauCeti.RepresentationTheory.BrauerNesbitt.IrreducibleCharpoly

/-!
# Separating the fixed and the twisted part of a family of representations

Let `μ` be a character of infinite order of a monoid `G` over a field `k`, and let `σ` and `τ` be
finite-dimensional representations of `G`. The characteristic polynomials of the family
`ρ m = σ ⊕ τ ⊗ μ ^ m`, for integers `m`, satisfy a three-term relation: for all `m`, `p`, `q` the
representations

`ρ m ⊗ μ ^ q ⊕ ρ p ⊗ μ ^ m ⊕ ρ q ⊗ μ ^ p` and `ρ m ⊗ μ ^ p ⊕ ρ p ⊗ μ ^ q ⊕ ρ q ⊗ μ ^ m`

have the same characteristic polynomials.

`Representation.exists_charpoly_eq_mul_charpoly_charTwist_zpow` is the converse for a family
indexed by an infinite set of integers: the relation yields semisimple `σ` and `τ` with the
characteristic polynomials of `ρ m` equal to those of `σ ⊕ τ ⊗ μ ^ m` for every `m`. No assumption
on the field is needed. The relation only involves characteristic polynomials, so in a topological
situation it can be checked on a dense subset of `G`.

The proof factors the characteristic polynomials into irreducible ones, on which twisting by `μ`
acts without fixed points, and applies `Multiset.exists_eq_add_map_vadd`.
-/

public section

open Polynomial Module

namespace Representation

variable {k G V : Type*} [Field k] [Monoid G]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- Scaling the roots of a function `G → k[X]` by the `n`-th power of a character `μ`. This takes
the characteristic polynomial function of `ρ` to that of `ρ ⊗ μ ^ n`. -/
private noncomputable def twist (μ : G →* kˣ) (n : ℤ) (P : G → k[X]) : G → k[X] :=
  fun g ↦ (P g).scaleRoots ((μ g ^ n : kˣ) : k)

private theorem twist_apply (μ : G →* kˣ) (n : ℤ) (P : G → k[X]) (g : G) :
    twist μ n P g = (P g).scaleRoots ((μ g ^ n : kˣ) : k) :=
  rfl

private theorem twist_charpoly (μ : G →* kˣ) (n : ℤ) (ρ : Representation k G V) :
    twist μ n (fun g ↦ (ρ g).charpoly) = fun g ↦ (charTwist (μ ^ n) ρ g).charpoly :=
  funext fun g ↦ by
    rw [twist_apply, charTwist_apply, LinearMap.charpoly_smul_eq_scaleRoots, pow_apply]

/-- The integers act on functions `G → k[X]` through the powers of a character. -/
private noncomputable abbrev twistAddAction (μ : G →* kˣ) : AddAction ℤ (G → k[X]) where
  vadd := twist μ
  zero_vadd P := funext fun g ↦ (twist_apply μ 0 P g).trans (by simp)
  add_vadd m n P := funext fun g ↦ (twist_apply μ (m + n) P g).trans <| by
    rw [add_comm, zpow_add, Units.val_mul, scaleRoots_mul]
    rfl

private theorem prod_map_twist (μ : G →* kˣ) (n : ℤ) (s : Multiset (G → k[X])) :
    (s.map (twist μ n)).prod = twist μ n s.prod := by
  induction s using Multiset.induction_on with
  | empty => exact funext fun g ↦ by simp [twist_apply]
  | cons P s ih =>
    exact funext fun g ↦ by
      simp only [Multiset.map_cons, Multiset.prod_cons, ih, Pi.mul_apply, twist_apply,
        mul_scaleRoots_of_noZeroDivisors]

private theorem twist_mem_irreducibleCharpolys (μ : G →* kˣ) (n : ℤ) {P : G → k[X]}
    (hP : P ∈ irreducibleCharpolys k G) : twist μ n P ∈ irreducibleCharpolys k G := by
  obtain ⟨l, θ, hθ, rfl⟩ := mem_irreducibleCharpolys_iff.mp hP
  rw [twist_charpoly]
  exact charpoly_mem_irreducibleCharpolys (charTwist (μ ^ n) θ)

/-- A character of infinite order acts without fixed points on irreducible characteristic
polynomial functions with invertible constant coefficients. -/
private theorem eq_zero_of_twist_eq {μ : G →* kˣ} (hμ : ¬ IsOfFinOrder μ) {P : G → k[X]}
    (hP : P ∈ irreducibleCharpolys k G) (h₀ : ∀ g, (P g).coeff 0 ≠ 0) {n : ℤ}
    (hn : twist μ n P = P) : n = 0 := by
  obtain ⟨l, θ, hθ, rfl⟩ := mem_irreducibleCharpolys_iff.mp hP
  have hl : l ≠ 0 := by
    have := hθ.nontrivial
    simpa using (finrank_pos (R := k) (M := Fin l → k)).ne'
  suffices h : μ ^ (n * l) = 1 from (mul_eq_zero.mp (injective_zpow_iff_not_isOfFinOrder.mpr hμ
    (h.trans (zpow_zero μ).symm))).resolve_right (mod_cast hl)
  refine MonoidHom.ext fun g ↦ Units.ext ?_
  have h₁ := congrArg (fun P : k[X] ↦ P.coeff 0) (congrFun hn g)
  simp only [twist_apply, coeff_scaleRoots, LinearMap.charpoly_natDegree, finrank_fin_fun,
    tsub_zero] at h₁
  have h₂ := mul_left_cancel₀ (h₀ g) (h₁.trans (mul_one _).symm)
  rw [pow_apply, zpow_mul, zpow_natCast, Units.val_pow_eq_pow_val, h₂, one_apply,
    Units.val_one]

/-- A factorization of the characteristic polynomials of `ρ` has at most `finrank k V` factors. -/
private theorem card_le_finrank_of_prod_eq_charpoly {ρ : Representation k G V}
    {s : Multiset (G → k[X])} (hs : ∀ P ∈ s, P ∈ irreducibleCharpolys k G)
    (h : s.prod = fun g ↦ (ρ g).charpoly) : s.card ≤ finrank k V := by
  have h₁ : (s.map fun P ↦ P 1).prod = (ρ 1).charpoly := by
    rw [← congrFun h 1]
    exact (map_multiset_prod (Pi.evalMonoidHom (fun _ : G ↦ k[X]) 1) s).symm
  have h₂ := congrArg natDegree h₁
  rw [LinearMap.charpoly_natDegree, natDegree_multiset_prod_of_monic _ (by
    simpa using fun P hP ↦ monic_of_mem_irreducibleCharpolys (hs P hP) 1), Multiset.map_map] at h₂
  rw [← h₂]
  simpa using Multiset.card_nsmul_le_sum (s := s.map (natDegree ∘ fun P ↦ P 1)) (a := 1)
    fun d hd ↦ by
    obtain ⟨P, hP, rfl⟩ := Multiset.mem_map.mp hd
    exact natDegree_pos_of_mem_irreducibleCharpolys (hs P hP) 1

/-- **Separation of a fixed and a twisted part.** Let `μ` be a character of infinite order and `M`
an infinite set of integers. If the characteristic polynomials of the representations `ρ m`, for
`m ∈ M`, satisfy the three-term relation of a family `σ ⊕ τ ⊗ μ ^ m`, then there are semisimple
`σ` and `τ` for which `ρ m` has the characteristic polynomials of `σ ⊕ τ ⊗ μ ^ m` for every
`m ∈ M`. -/
theorem exists_charpoly_eq_mul_charpoly_charTwist_zpow {μ : G →* kˣ} (hμ : ¬ IsOfFinOrder μ)
    {M : Set ℤ} (hM : M.Infinite) (ρ : M → Representation k G V)
    (hunit : ∀ m g, IsUnit (ρ m g))
    (hrel : ∀ (m p q : M) (g : G),
      (charTwist (μ ^ (q : ℤ)) (ρ m) g).charpoly * (charTwist (μ ^ (m : ℤ)) (ρ p) g).charpoly *
          (charTwist (μ ^ (p : ℤ)) (ρ q) g).charpoly =
        (charTwist (μ ^ (p : ℤ)) (ρ m) g).charpoly * (charTwist (μ ^ (q : ℤ)) (ρ p) g).charpoly *
          (charTwist (μ ^ (m : ℤ)) (ρ q) g).charpoly) :
    ∃ (a b : ℕ) (σ : Representation k G (Fin a → k)) (τ : Representation k G (Fin b → k)),
      σ.IsSemisimpleRepresentation ∧ τ.IsSemisimpleRepresentation ∧
      ∀ (m : M) (g : G), (ρ m g).charpoly =
        (σ g).charpoly * (charTwist (μ ^ (m : ℤ)) τ g).charpoly := by
  let _ := twistAddAction (k := k) μ
  choose R hR hRprod using fun m ↦ exists_multiset_prod_eq_charpoly (ρ m)
  have hfree (m : M) (P) (hP : P ∈ R m) (n : ℤ) (hn : twist μ n P = P) : n = 0 := by
    refine eq_zero_of_twist_eq hμ (hR m P hP) (fun g h ↦ ?_) hn
    refine LinearMap.isUnit_iff_coeff_zero_charpoly_ne_zero.mp (hunit m g) ?_
    obtain ⟨Q, hQ⟩ := Multiset.exists_cons_of_mem hP
    rw [← congrFun (hRprod m) g, hQ, Multiset.prod_cons, Pi.mul_apply, mul_coeff_zero, h, zero_mul]
  have hirr (m : M) (n : ℤ) (P) (hP : P ∈ (R m).map (twist μ n)) :
      P ∈ irreducibleCharpolys k G := by
    obtain ⟨Q, hQ, rfl⟩ := Multiset.mem_map.mp hP
    exact twist_mem_irreducibleCharpolys μ n (hR m Q hQ)
  have hR' (m p q : M) : (R m).map (twist μ q) + (R p).map (twist μ m) + (R q).map (twist μ p) =
      (R m).map (twist μ p) + (R p).map (twist μ q) + (R q).map (twist μ m) := by
    refine multiset_eq_of_prod_eq_of_mem_irreducibleCharpolys ?_ ?_ ?_
    iterate 2
      intro P hP
      rcases Multiset.mem_add.mp hP with hP | hP
      · exact (Multiset.mem_add.mp hP).elim (hirr _ _ P) (hirr _ _ P)
      · exact hirr _ _ P hP
    simp only [Multiset.prod_add, prod_map_twist, hRprod, twist_charpoly]
    exact funext (hrel m p q)
  obtain ⟨X, Y, hXY⟩ := Multiset.exists_eq_add_map_vadd hM R
    (fun m ↦ card_le_finrank_of_prod_eq_charpoly (hR m) (hRprod m)) hfree hR'
  replace hXY (m : M) : R m = X + Y.map (twist μ m) := hXY m
  obtain ⟨m₀, hm₀⟩ := hM.nonempty
  have hX (P) (hP : P ∈ X) : P ∈ irreducibleCharpolys k G :=
    hR ⟨m₀, hm₀⟩ P (by rw [hXY]; exact Multiset.mem_add.mpr (.inl hP))
  have hY (P) (hP : P ∈ Y) : P ∈ irreducibleCharpolys k G := by
    rw [← neg_vadd_vadd m₀ P]
    refine twist_mem_irreducibleCharpolys μ _ (hR ⟨m₀, hm₀⟩ _ ?_)
    rw [hXY]
    exact Multiset.mem_add.mpr (.inr (Multiset.mem_map_of_mem _ hP))
  obtain ⟨a, σ, hσ, hσX⟩ := exists_isSemisimpleRepresentation_charpoly_eq_prod X hX
  obtain ⟨b, τ, hτ, hτY⟩ := exists_isSemisimpleRepresentation_charpoly_eq_prod Y hY
  refine ⟨a, b, σ, τ, hσ, hτ, fun m g ↦ ?_⟩
  rw [← congrFun (hRprod m) g, hXY, Multiset.prod_add, prod_map_twist, ← hτY, twist_charpoly,
    Pi.mul_apply, ← congrFun hσX g]

end Representation
