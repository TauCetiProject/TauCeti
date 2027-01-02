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
import TauCeti.Data.Multiset.VAddSeparation
import TauCeti.LinearAlgebra.Charpoly.Inverse
import TauCeti.LinearAlgebra.Matrix.Charpoly.Smul
import TauCeti.RepresentationTheory.BrauerNesbitt.IrreducibleCharpoly
import TauCeti.RingTheory.Polynomial.ScaleRoots

/-!
# Separating the fixed and the twisted part of a family of representations

Let `μ` be a character of infinite order of a monoid `G` over a field `k`, and let `σ` and `τ` be
finite-dimensional representations of `G`. The characteristic polynomials of the family
`ρ m = σ ⊕ τ ⊗ μ ^ m`, for integers `m`, satisfy a three-term relation: for all `m`, `p`, `q` the
representations

`ρ m ⊗ μ ^ q ⊕ ρ p ⊗ μ ^ m ⊕ ρ q ⊗ μ ^ p` and `ρ m ⊗ μ ^ p ⊕ ρ p ⊗ μ ^ q ⊕ ρ q ⊗ μ ^ m`

have the same characteristic polynomials.

`Representation.exists_charpoly_eq_mul_charpoly_charTwist_zpow` is the converse for a family
indexed by an infinite set of integers, whose operators `ρ m g` are all invertible: the relation
yields semisimple `σ` and `τ` with the characteristic polynomials of `ρ m` equal to those of
`σ ⊕ τ ⊗ μ ^ m` for every `m`. Invertibility is automatic if `G` is a group. No assumption on the
field is needed. The relation only involves characteristic polynomials: if `G` is a topological
monoid, `k` is a Hausdorff topological field, and `μ` and the `ρ m` are continuous, it can be
checked on a dense subset of `G`.

The proof factors the characteristic polynomials into irreducible ones and applies
`Set.Infinite.exists_eq_add_map_vadd`. Since the operators are invertible, the factors have nonzero
constant coefficients at every `g`, and on such irreducible characteristic polynomial functions
twisting by a nonzero power of `μ` has no fixed points.
-/

public section

open Polynomial Module

namespace Representation

variable {k G V : Type*} [Field k] [Monoid G]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- Scaling the roots of a function `G → k[X]` by the values of a character `χ`. This takes the
characteristic polynomial function of `ρ` to that of `ρ ⊗ χ`. -/
private noncomputable def twist (χ : G →* kˣ) : (G → k[X]) ≃* (G → k[X]) :=
  .piCongrRight fun g ↦ scaleRootsMulEquiv (χ g)

private theorem twist_apply (χ : G →* kˣ) (P : G → k[X]) :
    twist χ P = fun g ↦ (P g).scaleRoots (χ g : k) :=
  funext fun _ ↦ scaleRootsMulEquiv_apply _ _

private theorem twist_charpoly (χ : G →* kˣ) (ρ : Representation k G V) :
    twist χ (fun g ↦ (ρ g).charpoly) = fun g ↦ (charTwist χ ρ g).charpoly := by
  simp only [twist_apply, charTwist_apply, LinearMap.charpoly_smul_eq_scaleRoots]

private theorem twist_zpow_add (μ : G →* kˣ) (m n : ℤ) (P : G → k[X]) :
    twist (μ ^ (m + n)) P = twist (μ ^ m) (twist (μ ^ n) P) := by
  simp only [twist_apply, ← scaleRoots_mul, ← Units.val_mul, pow_apply, ← zpow_add, add_comm m n]

private theorem twist_zpow_zero (μ : G →* kˣ) (P : G → k[X]) : twist (μ ^ (0 : ℤ)) P = P := by
  simp only [twist_apply, pow_apply, zpow_zero, Units.val_one, scaleRoots_one]

/-- The integers act on functions `G → k[X]` through the powers of a character. -/
private noncomputable abbrev twistAddAction (μ : G →* kˣ) : AddAction ℤ (G → k[X]) where
  vadd n := twist (μ ^ n)
  zero_vadd := twist_zpow_zero μ
  add_vadd := twist_zpow_add μ

/-- If `μ` is a character of infinite order, then twisting by a nonzero power of `μ` fixes no
irreducible characteristic polynomial function with nonzero constant coefficients. -/
private theorem eq_zero_of_twist_eq {μ : G →* kˣ} (hμ : ¬ IsOfFinOrder μ) {P : G → k[X]}
    (hP : P ∈ irreducibleCharpolys k G) (h₀ : ∀ g, (P g).coeff 0 ≠ 0) {n : ℤ}
    (hn : twist (μ ^ n) P = P) : n = 0 := by
  obtain ⟨l, θ, hθ, rfl⟩ := mem_irreducibleCharpolys_iff.mp hP
  have hl : l ≠ 0 := by simpa using hθ.finrank_pos.ne'
  suffices h : μ ^ (n * l) = 1 from (mul_eq_zero.mp (injective_zpow_iff_not_isOfFinOrder.mpr hμ
    (h.trans (zpow_zero μ).symm))).resolve_right (mod_cast hl)
  refine MonoidHom.ext fun g ↦ Units.ext ?_
  have h₁ := congrArg (fun P : k[X] ↦ P.coeff 0) (congrFun hn g)
  simp only [twist_apply, coeff_scaleRoots, LinearMap.charpoly_natDegree, finrank_fin_fun,
    tsub_zero] at h₁
  have h₂ : ((μ ^ n) g : k) ^ l = 1 := mul_left_cancel₀ (h₀ g) (h₁.trans (mul_one _).symm)
  simpa [pow_apply, zpow_mul] using h₂

/-- **Separation of a fixed and a twisted part.** Let `μ` be a character of infinite order and `M`
an infinite set of integers. Let `ρ m`, for `m ∈ M`, be representations of the monoid `G` on `V` all
of whose operators `ρ m g` are invertible. If their characteristic polynomials satisfy the
three-term relation of a family `σ ⊕ τ ⊗ μ ^ m`, then there are semisimple `σ` and `τ` for which
`ρ m` has the characteristic polynomials of `σ ⊕ τ ⊗ μ ^ m` for every `m ∈ M`. -/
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
  have hvadd (n : ℤ) (P : G → k[X]) : n +ᵥ P = twist (μ ^ n) P := rfl
  choose R hR hRprod using fun m ↦ exists_multiset_prod_eq_charpoly (ρ m)
  have hfree (m : M) (P) (hP : P ∈ R m) (n : ℤ) (hn : twist (μ ^ n) P = P) : n = 0 := by
    refine eq_zero_of_twist_eq hμ (hR m P hP) (fun g h ↦ ?_) hn
    refine LinearMap.isUnit_iff_coeff_zero_charpoly_ne_zero.mp (hunit m g) ?_
    obtain ⟨Q, hQ⟩ := Multiset.exists_cons_of_mem hP
    have hPQ : (ρ m g).charpoly = P g * Q.prod g := by
      simpa only [hQ, Multiset.prod_cons, Pi.mul_apply] using (congrFun (hRprod m) g).symm
    simp [hPQ, h]
  have hirr (m : M) (n : ℤ) (P) (hP : P ∈ (R m).map (twist (μ ^ n))) :
      P ∈ irreducibleCharpolys k G := by
    obtain ⟨Q, hQ, rfl⟩ := Multiset.mem_map.mp hP
    exact twist_apply (μ ^ n) Q ▸ (μ ^ n).scaleRoots_mem_irreducibleCharpolys (hR m Q hQ)
  have hR' (m p q : M) :
      (R m).map (twist (μ ^ (q : ℤ))) + (R p).map (twist (μ ^ (m : ℤ))) +
          (R q).map (twist (μ ^ (p : ℤ))) =
        (R m).map (twist (μ ^ (p : ℤ))) + (R p).map (twist (μ ^ (q : ℤ))) +
          (R q).map (twist (μ ^ (m : ℤ))) := by
    refine multiset_eq_of_prod_eq_of_mem_irreducibleCharpolys ?_ ?_ ?_
    iterate 2
      intro P hP
      rcases Multiset.mem_add.mp hP with hP | hP
      · exact (Multiset.mem_add.mp hP).elim (hirr _ _ P) (hirr _ _ P)
      · exact hirr _ _ P hP
    simp only [Multiset.prod_add, ← map_multiset_prod, hRprod, twist_charpoly]
    exact funext (hrel m p q)
  obtain ⟨X, Y, hXY⟩ := hM.exists_eq_add_map_vadd R
    (fun m ↦ card_le_finrank_of_prod_eq_charpoly (hR m) (hRprod m))
    (by simpa only [hvadd] using hfree) (by simpa only [hvadd] using hR')
  simp only [hvadd] at hXY
  obtain ⟨m₀, hm₀⟩ := hM.nonempty
  have hX (P) (hP : P ∈ X) : P ∈ irreducibleCharpolys k G :=
    hR ⟨m₀, hm₀⟩ P (by rw [hXY]; exact Multiset.mem_add.mpr (.inl hP))
  have hY (P) (hP : P ∈ Y) : P ∈ irreducibleCharpolys k G := by
    have hP' : twist (μ ^ m₀) P ∈ irreducibleCharpolys k G := hR ⟨m₀, hm₀⟩ _ <| by
      rw [hXY]
      exact Multiset.mem_add.mpr (.inr (Multiset.mem_map_of_mem _ hP))
    have h := (μ ^ (-m₀)).scaleRoots_mem_irreducibleCharpolys hP'
    rwa [← twist_apply, ← twist_zpow_add, neg_add_cancel, twist_zpow_zero] at h
  obtain ⟨a, σ, hσ, hσX⟩ := X.exists_isSemisimpleRepresentation_charpoly_eq_prod hX
  obtain ⟨b, τ, hτ, hτY⟩ := Y.exists_isSemisimpleRepresentation_charpoly_eq_prod hY
  refine ⟨a, b, σ, τ, hσ, hτ, fun m g ↦ ?_⟩
  have hprod : (R m).prod = X.prod * twist (μ ^ (m : ℤ)) Y.prod := by
    simp only [hXY, Multiset.prod_add, map_multiset_prod]
  rw [hRprod, ← hσX, ← hτY, twist_charpoly] at hprod
  exact congrFun hprod g

end Representation
