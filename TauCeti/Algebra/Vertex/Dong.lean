/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Vertex.NthProduct
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.Algebra.Module.NilpotentAction

/-!
# Dong's lemma for vertex operators

Dong's lemma states that mutual locality of fields is preserved under all integer residue products:
if `A`, `B`, `C : VertexOperator R V` are pairwise mutually local, then `nthProduct n A B` is
mutually local with `C` for every `n : ℤ`.

We prove Dong's lemma over an arbitrary commutative ring `R`, without dividing by factorials:

1. For `n : ℕ`, `nonnegResidueProduct n A B` has locality order `r₀ + r₁ + r₂` with `C` whenever
   `(A, B)`, `(A, C)`, `(B, C)` have locality orders `r₀`, `r₁`, `r₂`. This is proved directly on
   three-variable endomorphism distributions via the Jacobi identity and the commuting difference
   operators `z₁ - z₂`, `z₁ - z₃`, `z₂ - z₃`.
2. For `normalOrder A B`, decomposing `[(:AB:)₍ₘ₎, C₍ₙ₎]` via the derivation property of `[·, C₍ₙ₎]`
   gives one sum killed by `(w - z)^r₂` and a split Cauchy-kernel sum whose `(w - z)` differences
   telescope in `r₁` steps to commutators `[B₍ₘ₎, (A₍ⱼ₎ C)₍ₙ₎]`, which are killed by
   `(w - z)^(r₀ + r₁ + r₂)` by step 1. Thus `normalOrder A B` has locality order
   `r₀ + 2 * r₁ + r₂` with `C`.
3. Combining step 2 with `IsLocalOfOrder.hasseDeriv_left` gives locality order
   `r₀ + 2 * r₁ + r₂ + 3 * (-n - 1).toNat` for `nthProduct n A B` at every integer `n : ℤ`.

## Main results

* `VertexOperator.IsLocalOfOrder.nonnegResidueProduct_left`,
  `VertexOperator.IsLocalOfOrder.nonnegResidueProduct_right`: locality of nonnegative residue
  products.
* `VertexOperator.IsLocalOfOrder.normalOrder_left`,
  `VertexOperator.IsLocalOfOrder.normalOrder_right`: locality of normal-ordered products.
* `VertexOperator.IsLocalOfOrder.nthProduct_left`,
  `VertexOperator.IsLocalOfOrder.nthProduct_right`: **Dong's lemma** for all integer products.

## References

* C. Dong, J. Lepowsky, *Generalized Vertex Algebras and Relative Vertex Operators*, Progress in
  Mathematics 112, Birkhäuser, 1993, Chapter 3 (for Dong's lemma).
* V. Kac, *Vertex Algebras for Beginners*, 2nd ed., Lemma 3.2.
* H. Li, *Local systems of vertex operators, vertex superalgebras and modules*, J. Pure Appl.
  Algebra 109 (1996), Proposition 2.2.4.
* E. Frenkel, D. Ben-Zvi, *Vertex Algebras and Algebraic Curves*, 2nd ed., §2.3.4 and §3.2.1.
-/

public section

noncomputable section

open scoped VertexOperator
open Finset TauCeti

namespace VertexOperator

/-! ### Three-variable formal distributions and difference operators -/

section Dist3

variable {M : Type*} [AddCommGroup M]

private def δ₁₂ : AddMonoid.End (ℤ → ℤ → ℤ → M) where
  toFun f x y z := f (x + 1) y z - f x (y + 1) z
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp only [Pi.add_apply]; abel

@[simp]
private theorem δ₁₂_apply (f : ℤ → ℤ → ℤ → M) (x y z : ℤ) :
    δ₁₂ f x y z = f (x + 1) y z - f x (y + 1) z := (rfl)

private def δ₁₃ : AddMonoid.End (ℤ → ℤ → ℤ → M) where
  toFun f x y z := f (x + 1) y z - f x y (z + 1)
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp only [Pi.add_apply]; abel

@[simp]
private theorem δ₁₃_apply (f : ℤ → ℤ → ℤ → M) (x y z : ℤ) :
    δ₁₃ f x y z = f (x + 1) y z - f x y (z + 1) := (rfl)

private def δ₂₃ : AddMonoid.End (ℤ → ℤ → ℤ → M) where
  toFun f x y z := f x (y + 1) z - f x y (z + 1)
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp only [Pi.add_apply]; abel

@[simp]
private theorem δ₂₃_apply (f : ℤ → ℤ → ℤ → M) (x y z : ℤ) :
    δ₂₃ f x y z = f x (y + 1) z - f x y (z + 1) := (rfl)

private theorem δ₁₃_sub_δ₁₂ : δ₁₃ (M := M) - δ₁₂ = δ₂₃ := by
  ext f x y z
  rw [← AddMonoid.End.smul_def, sub_smul, AddMonoid.End.smul_def, AddMonoid.End.smul_def]
  simp only [Pi.sub_apply, δ₁₃_apply, δ₁₂_apply, δ₂₃_apply]
  abel

private theorem commute_δ₁₂_δ₁₃ : Commute (δ₁₂ (M := M)) δ₁₃ := by
  rw [commute_iff_eq]
  ext f x y z
  simp only [AddMonoid.End.coe_mul, Function.comp_apply, δ₁₂_apply, δ₁₃_apply]
  abel

private theorem commute_δ₁₂_δ₂₃ : Commute (δ₁₂ (M := M)) δ₂₃ := by
  rw [← δ₁₃_sub_δ₁₂]
  exact commute_δ₁₂_δ₁₃.sub_right (Commute.refl _)

private theorem commute_δ₁₃_δ₂₃ : Commute (δ₁₃ (M := M)) δ₂₃ := by
  rw [← δ₁₃_sub_δ₁₂]
  exact (Commute.refl _).sub_right commute_δ₁₂_δ₁₃.symm

private theorem δ₁₂_pow_apply (N : ℕ) (f : ℤ → ℤ → ℤ → M) (x y z : ℤ) :
    ((δ₁₂ ^ N) f) x y z = (FormalDistribution.mulSub ^ N) (fun x' y' ↦ f x' y' z) x y := by
  induction N generalizing x y with
  | zero => rfl
  | succ N ih =>
    rw [pow_succ', pow_succ', AddMonoid.End.coe_mul, AddMonoid.End.coe_mul,
      Function.comp_apply, Function.comp_apply, δ₁₂_apply, FormalDistribution.mulSub_apply, ih, ih]

private theorem δ₁₃_pow_apply (N : ℕ) (f : ℤ → ℤ → ℤ → M) (x y z : ℤ) :
    ((δ₁₃ ^ N) f) x y z = (FormalDistribution.mulSub ^ N) (fun x' z' ↦ f x' y z') x z := by
  induction N generalizing x z with
  | zero => rfl
  | succ N ih =>
    rw [pow_succ', pow_succ', AddMonoid.End.coe_mul, AddMonoid.End.coe_mul,
      Function.comp_apply, Function.comp_apply, δ₁₃_apply, FormalDistribution.mulSub_apply, ih, ih]

private theorem δ₂₃_pow_apply (N : ℕ) (f : ℤ → ℤ → ℤ → M) (x y z : ℤ) :
    ((δ₂₃ ^ N) f) x y z = (FormalDistribution.mulSub ^ N) (f x) y z := by
  induction N generalizing y z with
  | zero => rfl
  | succ N ih =>
    rw [pow_succ', pow_succ', AddMonoid.End.coe_mul, AddMonoid.End.coe_mul,
      Function.comp_apply, Function.comp_apply, δ₂₃_apply, FormalDistribution.mulSub_apply, ih, ih]

end Dist3

/-! ### Telescoping split Cauchy-kernel distributions -/

section SplitDist

variable {M : Type*} [AddCommGroup M]

private def SplitTrunc (G₁ G₂ : ℤ → ℤ → ℤ → M) : Prop :=
  ∀ y z : ℤ, (∃ P : ℕ, ∀ i : ℕ, P ≤ i → G₁ (-(i : ℤ) - 1) (y + i) z = 0) ∧
    (∃ Q : ℕ, ∀ i : ℕ, Q ≤ i → G₂ (i : ℤ) (y - 1 - i) z = 0)

private def splitDist (G₁ G₂ : ℤ → ℤ → ℤ → M) : FormalDistribution M :=
  fun y z ↦ (∑ᶠ i : ℕ, G₁ (-(i : ℤ) - 1) (y + i) z) + ∑ᶠ i : ℕ, G₂ (i : ℤ) (y - 1 - i) z

private theorem SplitTrunc.delta13 {G₁ G₂ : ℤ → ℤ → ℤ → M} (h : SplitTrunc G₁ G₂) :
    SplitTrunc (δ₁₃ G₁) (δ₁₃ G₂) := by
  intro y z
  obtain ⟨⟨P₁, hP₁⟩, ⟨Q₁, hQ₁⟩⟩ := h (y + 1) z
  obtain ⟨⟨P₂, hP₂⟩, ⟨Q₂, hQ₂⟩⟩ := h y (z + 1)
  refine ⟨⟨max (P₁ + 1) P₂, fun i hi ↦ ?_⟩, ⟨max Q₁ Q₂, fun i hi ↦ ?_⟩⟩
  · rw [δ₁₃_apply]
    have h₁ : G₁ (-(i : ℤ) - 1 + 1) (y + i) z = 0 := by
      have hi₁ : P₁ + 1 ≤ i := le_trans (le_max_left _ _) hi
      simpa only [show -(i : ℤ) - 1 + 1 = -((i - 1 : ℕ) : ℤ) - 1 by omega,
        show y + (i : ℤ) = y + 1 + ((i - 1 : ℕ) : ℤ) by omega] using hP₁ (i - 1) (by omega)
    rw [h₁, hP₂ i (le_trans (le_max_right _ _) hi), sub_zero]
  · rw [δ₁₃_apply]
    have h₁ : G₂ ((i : ℤ) + 1) (y - 1 - i) z = 0 := by
      simpa only [Nat.cast_add, Nat.cast_one,
        show y + 1 - 1 - ((i : ℤ) + 1) = y - 1 - i by omega] using
        hQ₁ (i + 1) (by have := le_trans (le_max_left _ _) hi; omega)
    rw [h₁, hQ₂ i (le_trans (le_max_right _ _) hi), sub_zero]

private theorem mulSub_splitDist {G₁ G₂ : ℤ → ℤ → ℤ → M} (h : SplitTrunc G₁ G₂) :
    FormalDistribution.mulSub (splitDist G₁ G₂) =
      splitDist (δ₁₃ G₁) (δ₁₃ G₂) - fun y z ↦ G₁ 0 y z - G₂ 0 y z := by
  ext y z
  -- Truncate all six finsums at a common cutoff `K`, then peel off `i = 0` to telescope.
  obtain ⟨⟨P₁, hP₁⟩, ⟨Q₁, hQ₁⟩⟩ := h (y + 1) z
  obtain ⟨⟨P₂, hP₂⟩, ⟨Q₂, hQ₂⟩⟩ := h y (z + 1)
  obtain ⟨⟨P₃, hP₃⟩, ⟨Q₃, hQ₃⟩⟩ := h.delta13 y z
  let K := max (max P₁ P₂) (max (max Q₁ Q₂) (max P₃ Q₃)) + 1
  have h₁ := finsum_eq_sum_range_of_forall_eq_zero (K := K) fun i hi ↦ hP₁ i (by omega)
  have h₂ := finsum_eq_sum_range_of_forall_eq_zero (K := K + 1) fun i hi ↦ hP₂ i (by omega)
  have h₃ := finsum_eq_sum_range_of_forall_eq_zero (K := K + 1) fun i hi ↦ hP₃ i (by omega)
  have h₄ := finsum_eq_sum_range_of_forall_eq_zero (K := K + 1) fun i hi ↦ hQ₁ i (by omega)
  have h₅ := finsum_eq_sum_range_of_forall_eq_zero (K := K) fun i hi ↦ hQ₂ i (by omega)
  have h₆ := finsum_eq_sum_range_of_forall_eq_zero (K := K) fun i hi ↦ hQ₃ i (by omega)
  simp only [FormalDistribution.mulSub_apply, Pi.sub_apply, splitDist]
  rw [h₁, h₂, h₃, h₄, h₅, h₆]
  simp only [δ₁₃_apply, sum_sub_distrib]
  rw [sum_range_succ' (fun j ↦ G₁ (-(j : ℤ) - 1 + 1) (y + j) z) K,
    sum_range_succ' (fun j ↦ G₂ (j : ℤ) (y + 1 - 1 - j) z) K]
  have e₁ : ∑ i ∈ range K, G₁ (-((i + 1 : ℕ) : ℤ) - 1 + 1) (y + (i + 1 : ℕ)) z =
      ∑ i ∈ range K, G₁ (-(i : ℤ) - 1) (y + 1 + i) z :=
    sum_congr rfl fun i _ ↦ by
      rw [show -((i + 1 : ℕ) : ℤ) - 1 + 1 = -(i : ℤ) - 1 by push_cast; omega,
        show y + ((i + 1 : ℕ) : ℤ) = y + 1 + i by push_cast; omega]
  have e₂ : ∑ i ∈ range K, G₂ ((i + 1 : ℕ) : ℤ) (y + 1 - 1 - (i + 1 : ℕ)) z =
      ∑ i ∈ range K, G₂ ((i : ℤ) + 1) (y - 1 - i) z :=
    sum_congr rfl fun i _ ↦ by
      rw [Nat.cast_add, Nat.cast_one, show y + 1 - 1 - ((i : ℤ) + 1) = y - 1 - i by omega]
  rw [e₁, e₂]
  simp only [Nat.cast_zero, neg_zero, zero_sub, neg_add_cancel, add_zero, sub_zero,
    add_sub_cancel_right]
  abel

private theorem mulSub_pow_splitDist_eq_zero {G₁ G₂ : ℤ → ℤ → ℤ → M} {M₀ r₁ : ℕ}
    (h : SplitTrunc G₁ G₂) (hG₁ : (δ₁₃ ^ r₁) G₁ = 0) (hG₂ : (δ₁₃ ^ r₁) G₂ = 0)
    (hb : ∀ j < r₁, (FormalDistribution.mulSub ^ M₀)
      (fun y z ↦ ((δ₁₃ ^ j) G₁) 0 y z - ((δ₁₃ ^ j) G₂) 0 y z) = 0) :
    (FormalDistribution.mulSub ^ (M₀ + r₁)) (splitDist G₁ G₂) = 0 := by
  induction r₁ generalizing G₁ G₂ with
  | zero =>
    simp only [pow_zero, AddMonoid.End.one_apply] at hG₁ hG₂
    have hs : splitDist G₁ G₂ = 0 := by ext y z; simp [splitDist, hG₁, hG₂]
    simp [hs]
  | succ r₁ ih =>
    rw [← Nat.add_assoc, pow_succ, AddMonoid.End.coe_mul, Function.comp_apply,
      mulSub_splitDist h, map_sub]
    have h₁ : (FormalDistribution.mulSub ^ (M₀ + r₁)) (splitDist (δ₁₃ G₁) (δ₁₃ G₂)) = 0 := by
      refine ih h.delta13 ?_ ?_ fun j hj ↦ ?_
      · rwa [← Function.comp_apply (f := δ₁₃ ^ r₁), ← AddMonoid.End.coe_mul, ← pow_succ]
      · rwa [← Function.comp_apply (f := δ₁₃ ^ r₁), ← AddMonoid.End.coe_mul, ← pow_succ]
      · simpa only [← Function.comp_apply (f := δ₁₃ ^ j), ← AddMonoid.End.coe_mul, ← pow_succ]
          using hb (j + 1) (Nat.succ_lt_succ hj)
    have h₂ : (FormalDistribution.mulSub ^ (M₀ + r₁)) (fun y z ↦ G₁ 0 y z - G₂ 0 y z) = 0 := by
      rw [Nat.add_comm M₀ r₁, pow_add, AddMonoid.End.coe_mul, Function.comp_apply]
      simpa only [pow_zero, AddMonoid.End.one_apply, map_zero] using
        congrArg (FormalDistribution.mulSub ^ r₁) (hb 0 (Nat.zero_lt_succ r₁))
    rw [h₁, h₂, sub_zero]

end SplitDist

/-! ### Dong's lemma -/

namespace IsLocalOfOrder

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem mulSub_pow_lie_left (X : Module.End R V)
    (c : FormalDistribution (Module.End R V)) (N : ℕ) (m n : ℤ) :
    (FormalDistribution.mulSub ^ N) (fun x y ↦ ⁅X, c x y⁆) m n =
      ⁅X, (FormalDistribution.mulSub ^ N) c m n⁆ :=
  FormalDistribution.mulSub_pow_comp (LieAlgebra.ad R (Module.End R V) X).toAddMonoidHom c N m n

private theorem mulSub_pow_lie_right (Y : Module.End R V)
    (c : FormalDistribution (Module.End R V)) (N : ℕ) (m n : ℤ) :
    (FormalDistribution.mulSub ^ N) (fun x y ↦ ⁅c x y, Y⁆) m n =
      ⁅(FormalDistribution.mulSub ^ N) c m n, Y⁆ :=
  FormalDistribution.mulSub_pow_comp
    ((LieAlgebra.ad R (Module.End R V)).toLinearMap.flip Y).toAddMonoidHom c N m n

private theorem mulSub_pow_apply_end (u : V)
    (c : FormalDistribution (Module.End R V)) (N : ℕ) (m n : ℤ) :
    (FormalDistribution.mulSub ^ N) (fun x y ↦ (c x y) u) m n =
      ((FormalDistribution.mulSub ^ N) c m n) u :=
  FormalDistribution.mulSub_pow_comp (LinearMap.applyₗ (R := R) u).toAddMonoidHom c N m n

private theorem lie_ncoeff_eq_commutatorDistribution (A B : VertexOperator R V) (x y : ℤ) :
    ⁅A[[x]], B[[y]]⁆ = A.commutatorDistribution B x y := by
  rw [Ring.lie_def, commutatorDistribution_apply]

private theorem δ₂₃_pow_jacobi_eq_zero {A B C : VertexOperator R V} {r₀ r₁ r₂ : ℕ}
    (hAB : A.IsLocalOfOrder B r₀) (hAC : A.IsLocalOfOrder C r₁) (hBC : B.IsLocalOfOrder C r₂) :
    (δ₂₃ ^ (r₀ + r₁ + r₂)) (fun x y z ↦ ⁅⁅A[[x]], B[[y]]⁆, C[[z]]⁆) = 0 := by
  let w : ℤ → ℤ → ℤ → Module.End R V := fun x y z ↦ ⁅⁅A[[x]], B[[y]]⁆, C[[z]]⁆
  let w₁ : ℤ → ℤ → ℤ → Module.End R V := fun x y z ↦ ⁅A[[x]], ⁅B[[y]], C[[z]]⁆⁆
  let w₂ : ℤ → ℤ → ℤ → Module.End R V := fun x y z ↦ ⁅B[[y]], ⁅A[[x]], C[[z]]⁆⁆
  have hw : w = w₁ - w₂ := funext fun x ↦ funext fun y ↦ funext fun z ↦
    eq_sub_of_add_eq (leibniz_lie (A[[x]]) (B[[y]]) (C[[z]])).symm
  have hAB' := (isLocalOfOrder_iff_mulSub_pow_eq_zero A B r₀).mp hAB
  have hAC' := (isLocalOfOrder_iff_mulSub_pow_eq_zero A C r₁).mp hAC
  have hBC' := (isLocalOfOrder_iff_mulSub_pow_eq_zero B C r₂).mp hBC
  have hw_r₀ : (δ₁₂ ^ r₀) w = 0 := funext fun x ↦ funext fun y ↦ funext fun z ↦ by
    rw [δ₁₂_pow_apply]
    simp only [w, lie_ncoeff_eq_commutatorDistribution A B]
    rw [mulSub_pow_lie_right, hAB', Pi.zero_apply, Pi.zero_apply, zero_lie]; rfl
  have hw₁ : (δ₂₃ ^ r₂) w₁ = 0 := funext fun x ↦ funext fun y ↦ funext fun z ↦ by
    rw [δ₂₃_pow_apply]
    simp only [w₁, lie_ncoeff_eq_commutatorDistribution B C]
    rw [mulSub_pow_lie_left, hBC', Pi.zero_apply, Pi.zero_apply, lie_zero]; rfl
  have hw₂ : (δ₁₃ ^ r₁) w₂ = 0 := funext fun x ↦ funext fun y ↦ funext fun z ↦ by
    rw [δ₁₃_pow_apply]
    simp only [w₂, lie_ncoeff_eq_commutatorDistribution A C]
    rw [mulSub_pow_lie_left, hAC', Pi.zero_apply, Pi.zero_apply, lie_zero]; rfl
  have hu₁ : (δ₁₃ ^ r₁) ((δ₂₃ ^ r₂) w) = 0 := by
    rw [hw, map_sub, hw₁, zero_sub, map_neg, neg_eq_zero, ← Function.comp_apply (f := δ₁₃ ^ r₁),
      ← AddMonoid.End.coe_mul, ((commute_δ₁₃_δ₂₃.pow_left r₁).pow_right r₂).eq,
      AddMonoid.End.coe_mul, Function.comp_apply, hw₂, map_zero]
  have hu₀ : (δ₁₂ ^ r₀) ((δ₂₃ ^ r₂) w) = 0 := by
    rw [← Function.comp_apply (f := δ₁₂ ^ r₀), ← AddMonoid.End.coe_mul,
      ((commute_δ₁₂_δ₂₃.pow_left r₀).pow_right r₂).eq, AddMonoid.End.coe_mul,
      Function.comp_apply, hw_r₀, map_zero]
  have hsub := commute_δ₁₂_δ₁₃.symm.sub_pow_smul_eq_zero_of_add_le_succ_of_pow_smul_eq_zero
    ((AddMonoid.End.smul_def _ _).trans hu₁) ((AddMonoid.End.smul_def _ _).trans hu₀)
    (Nat.le_succ _)
  have hr : r₁ + r₀ + r₂ = r₀ + r₁ + r₂ := by omega
  rwa [δ₁₃_sub_δ₁₂, ← AddMonoid.End.smul_def _ w, ← mul_smul, ← pow_add, hr,
    AddMonoid.End.smul_def] at hsub

/-- **Dong's lemma for nonnegative residue products.** If `(A, B)`, `(A, C)`, `(B, C)` are mutually
local of orders `r₀`, `r₁`, `r₂`, then `nonnegResidueProduct n A B` is local with `C` of order
`r₀ + r₁ + r₂` for every `n : ℕ`. -/
theorem nonnegResidueProduct_left {A B C : VertexOperator R V} {r₀ r₁ r₂ : ℕ}
    (hAB : A.IsLocalOfOrder B r₀) (hAC : A.IsLocalOfOrder C r₁) (hBC : B.IsLocalOfOrder C r₂)
    (n : ℕ) :
    (nonnegResidueProduct n A B).IsLocalOfOrder C (r₀ + r₁ + r₂) := by
  rw [isLocalOfOrder_iff_mulSub_pow_eq_zero]
  let w : ℤ → ℤ → ℤ → Module.End R V := fun x y z ↦ ⁅⁅A[[x]], B[[y]]⁆, C[[z]]⁆
  have hres : (nonnegResidueProduct n A B).commutatorDistribution C = ((δ₁₂ ^ n) w) 0 := by
    funext y z
    rw [δ₁₂_pow_apply]
    simp only [w, lie_ncoeff_eq_commutatorDistribution A B]
    rw [mulSub_pow_lie_right, ← lie_ncoeff_eq_commutatorDistribution,
      ncoeff_nonnegResidueProduct_eq_residue, FormalDistribution.residue_apply]
  funext y z
  rw [hres, ← δ₂₃_pow_apply, ← Function.comp_apply (f := δ₂₃ ^ (r₀ + r₁ + r₂)),
    ← AddMonoid.End.coe_mul, ((commute_δ₁₂_δ₂₃.pow_left n).pow_right (r₀ + r₁ + r₂)).symm.eq,
    AddMonoid.End.coe_mul, Function.comp_apply, δ₂₃_pow_jacobi_eq_zero hAB hAC hBC, map_zero]
  rfl

/-- Symmetric form of `nonnegResidueProduct_left` in the second factor. -/
theorem nonnegResidueProduct_right {A B C : VertexOperator R V} {r₀ r₁ r₂ : ℕ}
    (hBC : B.IsLocalOfOrder C r₀) (hAB : A.IsLocalOfOrder B r₁) (hAC : A.IsLocalOfOrder C r₂)
    (n : ℕ) :
    A.IsLocalOfOrder (nonnegResidueProduct n B C) (r₀ + r₁ + r₂) :=
  (hBC.nonnegResidueProduct_left hAB.symm hAC.symm n).symm

private theorem mulSub_pow_normalOrder_bc_eq_zero {A B C : VertexOperator R V} {r₂ : ℕ}
    (hBC : B.IsLocalOfOrder C r₂) (v : V) :
    (FormalDistribution.mulSub ^ r₂)
      (fun y z ↦ (∑ᶠ i : ℕ, (A[[-(i : ℤ) - 1]]) ((⁅B[[y + i]], C[[z]]⁆) v)) +
        ∑ᶠ i : ℕ, (⁅B[[y - 1 - i]], C[[z]]⁆) ((A[[(i : ℤ)]]) v)) = 0 := by
  have hBC' := (isLocalOfOrder_iff_mulSub_pow_eq_zero B C r₂).mp hBC
  ext y z
  -- Choose a uniform cutoff `K` across all `pq ∈ antidiagonal r₂`, swap sums, and kill inner sums.
  obtain ⟨Q, hQ⟩ := A.exists_forall_ncoeff_apply_eq_zero v
  obtain ⟨P₀, hP₀⟩ := B.exists_forall_ncoeff_apply_eq_zero v
  choose P hP using fun q : ℕ ↦ B.exists_forall_ncoeff_apply_eq_zero ((C[[z + q]]) v)
  let K := max Q (P₀ + y.natAbs + ∑ q ∈ range (r₂ + 1), P q)
  rw [FormalDistribution.mulSub_pow_apply]
  have hterm : ∀ pq ∈ antidiagonal r₂,
      r₂.choose pq.1 • (-1 : ℤ) ^ pq.2 •
        ((∑ᶠ i : ℕ, (A[[-(i : ℤ) - 1]]) ((⁅B[[y + pq.1 + i]], C[[z + pq.2]]⁆) v)) +
          ∑ᶠ i : ℕ, (⁅B[[y + pq.1 - 1 - i]], C[[z + pq.2]]⁆) ((A[[(i : ℤ)]]) v)) =
      (∑ i ∈ range K, (A[[-(i : ℤ) - 1]]) ((r₂.choose pq.1 • (-1 : ℤ) ^ pq.2 •
          B.commutatorDistribution C (y + i + pq.1) (z + pq.2)) v)) +
        ∑ i ∈ range K, (r₂.choose pq.1 • (-1 : ℤ) ^ pq.2 •
          B.commutatorDistribution C (y - 1 - i + pq.1) (z + pq.2)) ((A[[(i : ℤ)]]) v) := by
    intro pq hpq
    have hpq₂ : pq.2 ∈ range (r₂ + 1) := mem_range.mpr (by have := mem_antidiagonal.mp hpq; omega)
    have hle : P pq.2 ≤ ∑ q ∈ range (r₂ + 1), P q :=
      single_le_sum (fun q _ ↦ Nat.zero_le (P q)) hpq₂
    have hs₁ : (∑ᶠ i : ℕ, (A[[-(i : ℤ) - 1]]) ((⁅B[[y + pq.1 + i]], C[[z + pq.2]]⁆) v)) =
        ∑ i ∈ range K, (A[[-(i : ℤ) - 1]]) ((⁅B[[y + pq.1 + i]], C[[z + pq.2]]⁆) v) :=
      finsum_eq_sum_range_of_forall_eq_zero fun i hi ↦ by
        simp [Ring.lie_def, hP pq.2 (y + pq.1 + i) (by omega), hP₀ (y + pq.1 + i) (by omega)]
    have hs₂ : (∑ᶠ i : ℕ, (⁅B[[y + pq.1 - 1 - i]], C[[z + pq.2]]⁆) ((A[[(i : ℤ)]]) v)) =
        ∑ i ∈ range K, (⁅B[[y + pq.1 - 1 - i]], C[[z + pq.2]]⁆) ((A[[(i : ℤ)]]) v) :=
      finsum_eq_sum_range_of_forall_eq_zero fun i hi ↦ by simp [hQ i (by omega)]
    rw [hs₁, hs₂, smul_add, smul_add, smul_sum, smul_sum, smul_sum, smul_sum]
    congr 1 <;> refine sum_congr rfl fun i _ ↦ ?_
    · rw [← map_zsmul, ← map_nsmul, LinearMap.smul_apply, LinearMap.smul_apply,
        commutatorDistribution_apply, ← Ring.lie_def,
        show y + (pq.1 : ℤ) + i = y + i + pq.1 by omega]
    · rw [LinearMap.smul_apply, LinearMap.smul_apply, commutatorDistribution_apply, ← Ring.lie_def,
        show y + (pq.1 : ℤ) - 1 - i = y - 1 - i + pq.1 by omega]
  rw [sum_congr rfl hterm, sum_add_distrib, sum_comm, sum_comm (s := antidiagonal r₂)]
  have hz₁ : ∑ i ∈ range K, ∑ pq ∈ antidiagonal r₂, (A[[-(i : ℤ) - 1]])
      ((r₂.choose pq.1 • (-1 : ℤ) ^ pq.2 •
        B.commutatorDistribution C (y + i + pq.1) (z + pq.2)) v) = 0 :=
    sum_eq_zero fun i _ ↦ by
      rw [← map_sum, ← LinearMap.sum_apply, ← FormalDistribution.mulSub_pow_apply, hBC',
        Pi.zero_apply, Pi.zero_apply, LinearMap.zero_apply, map_zero]
  have hz₂ : ∑ i ∈ range K, ∑ pq ∈ antidiagonal r₂,
      (r₂.choose pq.1 • (-1 : ℤ) ^ pq.2 •
        B.commutatorDistribution C (y - 1 - i + pq.1) (z + pq.2)) ((A[[(i : ℤ)]]) v) = 0 :=
    sum_eq_zero fun i _ ↦ by
      rw [← LinearMap.sum_apply, ← FormalDistribution.mulSub_pow_apply, hBC',
        Pi.zero_apply, Pi.zero_apply, LinearMap.zero_apply]
  rw [hz₁, hz₂, add_zero]; rfl

private theorem normalOrder_commutator_decomp (A B C : VertexOperator R V) (v : V) (y z : ℤ) :
    ((normalOrder A B).commutatorDistribution C y z) v =
      ((∑ᶠ i : ℕ, (A[[-(i : ℤ) - 1]]) ((⁅B[[y + i]], C[[z]]⁆) v)) +
        ∑ᶠ i : ℕ, (⁅B[[y - 1 - i]], C[[z]]⁆) ((A[[(i : ℤ)]]) v)) +
      splitDist (fun x y' z' ↦ (⁅A[[x]], C[[z']]⁆) ((B[[y']]) v))
        (fun x y' z' ↦ (B[[y']]) ((⁅A[[x]], C[[z']]⁆) v)) y z := by
  obtain ⟨P₁, hP₁⟩ := B.exists_forall_ncoeff_apply_eq_zero v
  obtain ⟨P₂, hP₂⟩ := B.exists_forall_ncoeff_apply_eq_zero ((C[[z]]) v)
  obtain ⟨Q₁, hQ₁⟩ := A.exists_forall_ncoeff_apply_eq_zero v
  obtain ⟨Q₂, hQ₂⟩ := A.exists_forall_ncoeff_apply_eq_zero ((C[[z]]) v)
  let K := max (max P₁ P₂) (max Q₁ Q₂) + y.natAbs + 1
  have hBv (i : ℕ) (hi : K ≤ i) : (B[[y + i]]) v = 0 := hP₁ _ (by omega)
  have hBCv (i : ℕ) (hi : K ≤ i) : (B[[y + i]]) ((C[[z]]) v) = 0 := hP₂ _ (by omega)
  have hAv (i : ℕ) (hi : K ≤ i) : (A[[(i : ℤ)]]) v = 0 := hQ₁ _ (by omega)
  have hACv (i : ℕ) (hi : K ≤ i) : (A[[(i : ℤ)]]) ((C[[z]]) v) = 0 := hQ₂ _ (by omega)
  rw [commutatorDistribution_apply, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
    ncoeff_normalOrder, normalOrderCoeff_eq_sum A B y ((C[[z]]) v) hBCv hACv,
    normalOrderCoeff_eq_sum A B y v hBv hAv, map_add, map_sum, map_sum]
  simp only [splitDist]
  rw [finsum_eq_sum_range_of_forall_eq_zero (K := K) fun i hi ↦ by
      simp [Ring.lie_def, hBCv i hi, hBv i hi],
    finsum_eq_sum_range_of_forall_eq_zero (K := K) fun i hi ↦ by simp [hAv i hi],
    finsum_eq_sum_range_of_forall_eq_zero (K := K) fun i hi ↦ by simp [hBv i hi],
    finsum_eq_sum_range_of_forall_eq_zero (K := K) fun i hi ↦ by
      simp [Ring.lie_def, hACv i hi, hAv i hi] ]
  have hleib (X Y Z : Module.End R V) :
      X (Y (Z v)) - Z (X (Y v)) = (⁅X, Z⁆) (Y v) + X ((⁅Y, Z⁆) v) := by
    simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, map_sub]
    abel
  have hsub (a b c d : V) : (a + b) - (c + d) = (a - c) + (b - d) := by abel
  have hadd (a b c d : V) : (a + b) + (c + d) = (a + c) + (b + d) := by abel
  rw [hsub, ← sum_sub_distrib, ← sum_sub_distrib, hadd, ← sum_add_distrib, ← sum_add_distrib,
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [hleib (A[[-(i : ℤ) - 1]]) (B[[y + i]]) (C[[z]]),
    add_comm ((⁅A[[-(i : ℤ) - 1]], C[[z]]⁆) _),
    show y - (i : ℤ) - 1 = y - 1 - i by omega, hleib (B[[y - 1 - i]]) (A[[(i : ℤ)]]) (C[[z]])]

private theorem mulSub_pow_normalOrder_ac_eq_zero {A B C : VertexOperator R V} {r₀ r₁ r₂ : ℕ}
    (hAB : A.IsLocalOfOrder B r₀) (hAC : A.IsLocalOfOrder C r₁) (hBC : B.IsLocalOfOrder C r₂)
    (v : V) :
    (FormalDistribution.mulSub ^ (r₀ + 2 * r₁ + r₂))
      (splitDist (fun x y z ↦ (⁅A[[x]], C[[z]]⁆) ((B[[y]]) v))
        (fun x y z ↦ (B[[y]]) ((⁅A[[x]], C[[z]]⁆) v))) = 0 := by
  -- Telescope `splitDist` in `r₁` steps along `δ₁₃`; each boundary residue is a commutator
  -- `[B[[y]], (nonnegResidueProduct j A C)[[z]]] v`, killed in `r₀ + r₁ + r₂` steps by Dong step 1.
  have hAC' := (isLocalOfOrder_iff_mulSub_pow_eq_zero A C r₁).mp hAC
  let F₁ : ℤ → ℤ → ℤ → V := fun x y z ↦ (⁅A[[x]], C[[z]]⁆) ((B[[y]]) v)
  let F₂ : ℤ → ℤ → ℤ → V := fun x y z ↦ (B[[y]]) ((⁅A[[x]], C[[z]]⁆) v)
  have hF₁ (j : ℕ) (x y z : ℤ) : ((δ₁₃ ^ j) F₁) x y z =
      ((FormalDistribution.mulSub ^ j) (A.commutatorDistribution C) x z) ((B[[y]]) v) := by
    rw [δ₁₃_pow_apply]
    simp only [F₁, lie_ncoeff_eq_commutatorDistribution A C]
    exact mulSub_pow_apply_end ((B[[y]]) v) (A.commutatorDistribution C) j x z
  have hF₂ (j : ℕ) (x y z : ℤ) : ((δ₁₃ ^ j) F₂) x y z =
      (B[[y]]) (((FormalDistribution.mulSub ^ j) (A.commutatorDistribution C) x z) v) := by
    rw [δ₁₃_pow_apply]
    simp only [F₂, lie_ncoeff_eq_commutatorDistribution A C]
    exact FormalDistribution.mulSub_pow_comp
      (B[[y]] ∘ₗ LinearMap.applyₗ (R := R) v).toAddMonoidHom (A.commutatorDistribution C) j x z
  have htrunc : SplitTrunc F₁ F₂ := fun y z ↦ by
    obtain ⟨P, hP⟩ := B.exists_forall_ncoeff_apply_eq_zero v
    obtain ⟨Q₁, hQ₁⟩ := A.exists_forall_ncoeff_apply_eq_zero v
    obtain ⟨Q₂, hQ₂⟩ := A.exists_forall_ncoeff_apply_eq_zero ((C[[z]]) v)
    refine ⟨⟨P + y.natAbs, fun i hi ↦ by simp [F₁, hP (y + i) (by omega)]⟩,
      ⟨max Q₁ Q₂, fun i hi ↦ by
        simp [F₂, Ring.lie_def, hQ₂ i (by have := le_trans (le_max_right _ _) hi; omega),
          hQ₁ i (by have := le_trans (le_max_left _ _) hi; omega)]⟩⟩
  rw [show r₀ + 2 * r₁ + r₂ = (r₀ + r₁ + r₂) + r₁ by omega]
  refine mulSub_pow_splitDist_eq_zero htrunc
    (funext fun x ↦ funext fun y ↦ funext fun z ↦ by
      rw [hF₁, hAC', Pi.zero_apply, Pi.zero_apply, LinearMap.zero_apply]; rfl)
    (funext fun x ↦ funext fun y ↦ funext fun z ↦ by
      rw [hF₂, hAC', Pi.zero_apply, Pi.zero_apply, LinearMap.zero_apply, map_zero]; rfl)
    fun j _ ↦ ?_
  have hloc := (hAC.nonnegResidueProduct_left hAB hBC.symm j).symm
  rw [show r₁ + r₀ + r₂ = r₀ + r₁ + r₂ by omega, isLocalOfOrder_iff_mulSub_pow_eq_zero] at hloc
  have hb : (fun y z ↦ ((δ₁₃ ^ j) F₁) 0 y z - ((δ₁₃ ^ j) F₂) 0 y z) =
      -(fun y z ↦ (B.commutatorDistribution (nonnegResidueProduct j A C) y z) v) := by
    ext y z
    rw [Pi.neg_apply, Pi.neg_apply, hF₁, hF₂, commutatorDistribution_apply,
      ncoeff_nonnegResidueProduct_eq_residue, FormalDistribution.residue_apply,
      LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, neg_sub]
  rw [hb, map_neg, neg_eq_zero]
  ext y z
  rw [mulSub_pow_apply_end, hloc]
  simp only [Pi.zero_apply, LinearMap.zero_apply]

/-- **Dong's lemma for normal ordering.** If `(A, B)`, `(A, C)`, `(B, C)` are mutually local of
orders `r₀`, `r₁`, `r₂`, then `normalOrder A B` is local with `C` of order `r₀ + 2 * r₁ + r₂`. -/
theorem normalOrder_left {A B C : VertexOperator R V} {r₀ r₁ r₂ : ℕ}
    (hAB : A.IsLocalOfOrder B r₀) (hAC : A.IsLocalOfOrder C r₁) (hBC : B.IsLocalOfOrder C r₂) :
    (normalOrder A B).IsLocalOfOrder C (r₀ + 2 * r₁ + r₂) := by
  rw [isLocalOfOrder_iff_mulSub_pow_eq_zero]
  ext y₀ z₀ v
  rw [← mulSub_pow_apply_end v ((normalOrder A B).commutatorDistribution C)
    (r₀ + 2 * r₁ + r₂) y₀ z₀, Pi.zero_apply, Pi.zero_apply, LinearMap.zero_apply]
  have hdecomp : (fun y z ↦ ((normalOrder A B).commutatorDistribution C y z) v) =
      (fun y z ↦ (∑ᶠ i : ℕ, (A[[-(i : ℤ) - 1]]) ((⁅B[[y + i]], C[[z]]⁆) v)) +
        ∑ᶠ i : ℕ, (⁅B[[y - 1 - i]], C[[z]]⁆) ((A[[(i : ℤ)]]) v)) +
      splitDist (fun x y z ↦ (⁅A[[x]], C[[z]]⁆) ((B[[y]]) v))
        (fun x y z ↦ (B[[y]]) ((⁅A[[x]], C[[z]]⁆) v)) := by
    ext y z
    exact normalOrder_commutator_decomp A B C v y z
  rw [hdecomp, map_add, Pi.add_apply, Pi.add_apply]
  have h₁ : ((FormalDistribution.mulSub ^ (r₀ + 2 * r₁ + r₂))
      (fun y z ↦ (∑ᶠ i : ℕ, (A[[-(i : ℤ) - 1]]) ((⁅B[[y + i]], C[[z]]⁆) v)) +
        ∑ᶠ i : ℕ, (⁅B[[y - 1 - i]], C[[z]]⁆) ((A[[(i : ℤ)]]) v))) y₀ z₀ = 0 := by
    rw [show r₀ + 2 * r₁ + r₂ = (r₀ + 2 * r₁) + r₂ by omega, pow_add, AddMonoid.End.coe_mul,
      Function.comp_apply, mulSub_pow_normalOrder_bc_eq_zero hBC v, map_zero, Pi.zero_apply,
      Pi.zero_apply]
  rw [h₁, mulSub_pow_normalOrder_ac_eq_zero hAB hAC hBC v, Pi.zero_apply, Pi.zero_apply, add_zero]

/-- Symmetric form of `normalOrder_left` in the second factor. -/
theorem normalOrder_right {A B C : VertexOperator R V} {r₀ r₁ r₂ : ℕ}
    (hBC : B.IsLocalOfOrder C r₀) (hAB : A.IsLocalOfOrder B r₁) (hAC : A.IsLocalOfOrder C r₂) :
    A.IsLocalOfOrder (normalOrder B C) (r₀ + 2 * r₁ + r₂) :=
  (hBC.normalOrder_left hAB.symm hAC.symm).symm

/-- **Dong's lemma.** Mutual locality of fields is preserved by every integer residue product
`nthProduct n A B` (`n : ℤ`), over any commutative ring. -/
theorem nthProduct_left {A B C : VertexOperator R V} {r₀ r₁ r₂ : ℕ}
    (hAB : A.IsLocalOfOrder B r₀) (hAC : A.IsLocalOfOrder C r₁) (hBC : B.IsLocalOfOrder C r₂)
    (n : ℤ) :
    (nthProduct n A B).IsLocalOfOrder C (r₀ + 2 * r₁ + r₂ + 3 * (-n - 1).toNat) := by
  by_cases hn : 0 ≤ n
  · rw [nthProduct_of_nonneg hn]
    exact (hAB.nonnegResidueProduct_left hAC hBC n.toNat).mono (by omega)
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -(k : ℤ) - 1 := ⟨(-n - 1).toNat, by omega⟩
    rw [nthProduct_neg_natCast_sub_one, show (-(-(k : ℤ) - 1) - 1).toNat = k by omega,
      show r₀ + 2 * r₁ + r₂ + 3 * k = (r₀ + k) + 2 * (r₁ + k) + r₂ by omega]
    exact (hAB.hasseDeriv_left k).normalOrder_left (hAC.hasseDeriv_left k) hBC

/-- Symmetric form of `nthProduct_left` (**Dong's lemma** in the second factor). -/
theorem nthProduct_right {A B C : VertexOperator R V} {r₀ r₁ r₂ : ℕ}
    (hBC : B.IsLocalOfOrder C r₀) (hAB : A.IsLocalOfOrder B r₁) (hAC : A.IsLocalOfOrder C r₂)
    (n : ℤ) :
    A.IsLocalOfOrder (nthProduct n B C) (r₀ + 2 * r₁ + r₂ + 3 * (-n - 1).toNat) :=
  (hBC.nthProduct_left hAB.symm hAC.symm n).symm

end IsLocalOfOrder

end VertexOperator

/-! ### Quantitative locality for finite integer residue words -/

namespace VertexOperator

variable {R V ι : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- A finite word of integer residue products, with the identity field as its vacuum word. -/
def nthProductWord (F : ι → VertexOperator R V) : List (ι × ℤ) → VertexOperator R V
  | [] => idField
  | p :: w => nthProduct p.2 (F p.1) (nthProductWord F w)

/-- The empty residue word is the identity field. -/
@[simp]
theorem nthProductWord_nil (F : ι → VertexOperator R V) : nthProductWord F [] = idField := by rfl

/-- Adding an integer mode to a residue word applies its residue product. -/
@[simp]
theorem nthProductWord_cons (F : ι → VertexOperator R V) (p : ι × ℤ) (w : List (ι × ℤ)) :
    nthProductWord F (p :: w) = nthProduct p.2 (F p.1) (nthProductWord F w) := by rfl

/-- The locality bound of a residue word against one generating field. -/
@[expose] def nthProductAtomBound (N : ℕ) : List ℤ → ℕ
  | [] => 0
  | n :: w => 2 * nthProductAtomBound N w + 2 * N + 3 * (-n - 1).toNat

/-- The locality bound of two residue words, including every negative residue index. -/
@[expose] def nthProductWordBound (N : ℕ) : List ℤ → List ℤ → ℕ
  | [], _ => 0
  | n :: w, v => nthProductAtomBound N w + 2 * nthProductAtomBound N v +
      nthProductWordBound N w v + 3 * (-n - 1).toNat

/-- Every finite residue word has a computable locality bound with a generating field. -/
theorem isLocalOfOrder_nthProductWord_atom (F : ι → VertexOperator R V) {N : ℕ}
    (hF : ∀ i j, (F i).IsLocalOfOrder (F j) N) (w : List (ι × ℤ)) (j : ι) :
    (nthProductWord F w).IsLocalOfOrder (F j) (nthProductAtomBound N (w.map Prod.snd)) := by
  induction w generalizing j with
  | nil => exact isLocalOfOrder_idField _
  | cons p w ih =>
      change (nthProduct p.2 (F p.1) (nthProductWord F w)).IsLocalOfOrder (F j)
        (2 * nthProductAtomBound N (w.map Prod.snd) + 2 * N + 3 * (-p.2 - 1).toNat)
      exact ((ih p.1).symm.nthProduct_left (hF p.1 j) (ih j) p.2).mono (by omega)

/-- Every pair of finite integer residue words has a computable locality bound. -/
theorem isLocalOfOrder_nthProductWord (F : ι → VertexOperator R V) {N : ℕ}
    (hF : ∀ i j, (F i).IsLocalOfOrder (F j) N) (w v : List (ι × ℤ)) :
    (nthProductWord F w).IsLocalOfOrder (nthProductWord F v)
      (nthProductWordBound N (w.map Prod.snd) (v.map Prod.snd)) := by
  induction w with
  | nil => exact isLocalOfOrder_idField _
  | cons p w ih =>
      simpa only [nthProductWord_cons, List.map_cons, nthProductWordBound] using
        (isLocalOfOrder_nthProductWord_atom F hF w p.1).symm.nthProduct_left
          (isLocalOfOrder_nthProductWord_atom F hF v p.1).symm ih p.2

private theorem hasseDeriv_left_zero {A B : VertexOperator R V}
    (h : A.IsLocalOfOrder B 0) (k : ℕ) : (hasseDeriv k A).IsLocalOfOrder B 0 := by
  apply isLocalOfOrder_zero_iff.2
  intro m n
  rw [commute_iff_eq, ncoeff_hasseDeriv]
  have hc := (isLocalOfOrder_zero_iff.1 h (m - k) n).eq
  simp only [smul_mul_assoc, mul_smul_comm, hc]

/-- Pairwise commuting fields stay commuting after every integer residue product. -/
theorem IsLocalOfOrder.nthProduct_left_zero {A B C : VertexOperator R V}
    (hAB : A.IsLocalOfOrder B 0) (hAC : A.IsLocalOfOrder C 0) (hBC : B.IsLocalOfOrder C 0)
    (n : ℤ) : (nthProduct n A B).IsLocalOfOrder C 0 := by
  by_cases hn : 0 ≤ n
  · rw [hAB.nthProduct_eq_zero hn]
    exact isLocalOfOrder_zero_iff.2 fun _ _ ↦ by simp
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -(k : ℤ) - 1 := ⟨(-n - 1).toNat, by omega⟩
    rw [nthProduct_neg_natCast_sub_one]
    simpa only [Nat.zero_add, Nat.mul_zero] using
      (hasseDeriv_left_zero hAB k).normalOrder_left (hasseDeriv_left_zero hAC k) hBC

private theorem isLocalOfOrder_nthProductWord_atom_zero (F : ι → VertexOperator R V)
    (hF : ∀ i j, (F i).IsLocalOfOrder (F j) 0) (w : List (ι × ℤ)) (j : ι) :
    (nthProductWord F w).IsLocalOfOrder (F j) 0 := by
  induction w generalizing j with
  | nil => exact isLocalOfOrder_idField _
  | cons p w ih =>
      simpa only [nthProductWord_cons] using
        (ih p.1).symm.nthProduct_left_zero (hF p.1 j) (ih j) p.2

/-- All finite integer residue words in commuting generating fields commute. -/
theorem isLocalOfOrder_nthProductWord_zero (F : ι → VertexOperator R V)
    (hF : ∀ i j, (F i).IsLocalOfOrder (F j) 0) (w v : List (ι × ℤ)) :
    (nthProductWord F w).IsLocalOfOrder (nthProductWord F v) 0 := by
  induction w with
  | nil => exact isLocalOfOrder_idField _
  | cons p w ih =>
      simpa only [nthProductWord_cons] using
        (isLocalOfOrder_nthProductWord_atom_zero F hF w p.1).symm.nthProduct_left_zero
          (isLocalOfOrder_nthProductWord_atom_zero F hF v p.1).symm ih p.2

end VertexOperator

/-! ### Locality on the finite support of residue words -/

namespace VertexOperator

variable {R V ι : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- A residue word depends only on its generating fields at the indices in that word. -/
theorem nthProductWord_congr (F G : ι → VertexOperator R V) (w : List (ι × ℤ))
    (h : ∀ p ∈ w, F p.1 = G p.1) : nthProductWord F w = nthProductWord G w := by
  induction w with
  | nil => simp
  | cons p w ih =>
      rw [nthProductWord_cons, nthProductWord_cons, h p (by simp),
        ih (fun q hq ↦ h q (by simp [hq]))]

/-- Locality on a finite set of generators bounds words supported in that set. -/
theorem isLocalOfOrder_nthProductWord_of_mem (F : ι → VertexOperator R V)
    (s : Finset ι) {N : ℕ}
    (hF : ∀ i ∈ s, ∀ j ∈ s, (F i).IsLocalOfOrder (F j) N)
    (w v : List (ι × ℤ)) (hw : ∀ p ∈ w, p.1 ∈ s) (hv : ∀ p ∈ v, p.1 ∈ s) :
    (nthProductWord F w).IsLocalOfOrder (nthProductWord F v)
      (nthProductWordBound N (w.map Prod.snd) (v.map Prod.snd)) := by
  classical
  let G (i : ι) : VertexOperator R V := if i ∈ s then F i else 0
  have hG : ∀ i j, (G i).IsLocalOfOrder (G j) N := by
    intro i j
    by_cases hi : i ∈ s <;> by_cases hj : j ∈ s
    · simpa only [G, ite_eq_left hi, ite_eq_left hj] using hF i hi j hj
    all_goals
      simp only [G, hi, hj, ite_true, ite_false]
      exact (isLocalOfOrder_zero_iff.2 (fun _ _ ↦ by simp)).mono (Nat.zero_le N)
  have heq (l : List (ι × ℤ)) (hl : ∀ p ∈ l, p.1 ∈ s) :
      nthProductWord G l = nthProductWord F l :=
    nthProductWord_congr G F l (fun p hp ↦ by simp [G, hl p hp])
  rw [← heq w hw, ← heq v hv]
  exact isLocalOfOrder_nthProductWord G hG w v

/-- The largest supplied pair bound among the generators appearing in two residue words. -/
@[expose] def nthProductSupportBound [DecidableEq ι] (order : ι → ι → ℕ)
    (w v : List (ι × ℤ)) : ℕ :=
  let s := ((w ++ v).map Prod.fst).toFinset
  (s ×ˢ s).sup (fun p ↦ order p.1 p.2)

/-- Individual pair bounds suffice for every finite integer residue word. -/
theorem isLocalOfOrder_nthProductWord_pairwise [DecidableEq ι]
    (F : ι → VertexOperator R V) (order : ι → ι → ℕ)
    (hF : ∀ i j, (F i).IsLocalOfOrder (F j) (order i j)) (w v : List (ι × ℤ)) :
    (nthProductWord F w).IsLocalOfOrder (nthProductWord F v)
      (nthProductWordBound (nthProductSupportBound order w v)
        (w.map Prod.snd) (v.map Prod.snd)) := by
  let s := ((w ++ v).map Prod.fst).toFinset
  apply isLocalOfOrder_nthProductWord_of_mem F s
  · intro i hi j hj
    apply (hF i j).mono
    change order i j ≤ (s ×ˢ s).sup (fun p ↦ order p.1 p.2)
    exact Finset.le_sup (f := fun p ↦ order p.1 p.2)
      (show (i, j) ∈ s ×ˢ s from Finset.mem_product.2 ⟨hi, hj⟩)
  · intro p hp
    exact List.mem_toFinset.2 (List.mem_map.2 ⟨p, List.mem_append_left v hp, rfl⟩)
  · intro p hp
    exact List.mem_toFinset.2 (List.mem_map.2 ⟨p, List.mem_append_right w hp, rfl⟩)

/-- Pairwise local generating fields have mutually local finite integer residue words. -/
theorem exists_isLocalOfOrder_nthProductWord (F : ι → VertexOperator R V)
    (hF : ∀ i j, ∃ N, (F i).IsLocalOfOrder (F j) N) (w v : List (ι × ℤ)) :
    ∃ N, (nthProductWord F w).IsLocalOfOrder (nthProductWord F v) N := by
  classical
  exact ⟨_, isLocalOfOrder_nthProductWord_pairwise F
    (fun i j ↦ (hF i j).choose) (fun i j ↦ (hF i j).choose_spec) w v⟩

end VertexOperator

namespace VertexOperator

variable {R V ι : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- A common locality bound for the spans of two finite sets of residue words. -/
@[expose] def nthProductSpanBound [DecidableEq ι] (order : ι → ι → ℕ)
    (s t : Finset (List (ι × ℤ))) : ℕ :=
  (s ×ˢ t).sup (fun p ↦ nthProductWordBound (nthProductSupportBound order p.1 p.2)
    (p.1.map Prod.snd) (p.2.map Prod.snd))

/-- Finite linear combinations of residue words have a computable common locality order. -/
theorem isLocalOfOrder_nthProductWord_span [DecidableEq ι]
    (F : ι → VertexOperator R V) (order : ι → ι → ℕ)
    (hF : ∀ i j, (F i).IsLocalOfOrder (F j) (order i j))
    (s t : Finset (List (ι × ℤ))) {A B : VertexOperator R V}
    (hA : A ∈ Submodule.span R (nthProductWord F '' (s : Set (List (ι × ℤ)))))
    (hB : B ∈ Submodule.span R (nthProductWord F '' (t : Set (List (ι × ℤ))))) :
    A.IsLocalOfOrder B (nthProductSpanBound order s t) := by
  induction hA, hB using Submodule.span_induction₂ with
  | mem_mem A B hA hB =>
    obtain ⟨w, hw, rfl⟩ := hA
    obtain ⟨v, hv, rfl⟩ := hB
    apply (isLocalOfOrder_nthProductWord_pairwise F order hF w v).mono
    change nthProductWordBound (nthProductSupportBound order w v)
      (w.map Prod.snd) (v.map Prod.snd) ≤ (s ×ˢ t).sup (fun p ↦
        nthProductWordBound (nthProductSupportBound order p.1 p.2)
          (p.1.map Prod.snd) (p.2.map Prod.snd))
    exact Finset.le_sup (s := s ×ˢ t) (b := (w, v))
      (f := fun p : List (ι × ℤ) × List (ι × ℤ) ↦ nthProductWordBound
      (nthProductSupportBound order p.1 p.2) (p.1.map Prod.snd) (p.2.map Prod.snd))
      (show (w, v) ∈ s ×ˢ t from Finset.mem_product.2 ⟨hw, hv⟩)
  | zero_left B _ => exact .zero_left B _
  | zero_right A _ => exact .zero_right A _
  | add_left _ _ _ _ _ _ h h' => exact h.add_left h'
  | add_right _ _ _ _ _ _ h h' => exact h.add_right h'
  | smul_left r _ _ _ _ h => exact h.smul_left r
  | smul_right r _ _ _ _ h => exact h.smul_right r

end VertexOperator
