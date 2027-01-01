/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Cocharacter
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Basic
public import TauCeti.LinearAlgebra.Basis.DiagonalTorus.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
import TauCeti.Algebra.Group.Subgroup.Closure

/-!
# Weights of the split torus as characters

The character lattice of the rank-`σ` split torus is `σ →₀ ℤ`, while a weight of a
representation written in a basis is an exponent vector `μ : σ → ℤ`, the datum
`TauCeti.torusCharacter` evaluates at a point. For finite `σ` these are the same thing, and this
file records the translation:

* `TauCeti.SplitTorus.weightCharacter` turns an exponent vector into a character;
* `TauCeti.SplitTorus.charOfPoint_weightCharacter` says that evaluating that character at a point
  of the torus gives the monomial `∏ j, s j ^ μ j` in the coordinates `s` of the point;
* `TauCeti.SplitTorus.closure_range_weightCharacter_eq_top_iff` says that a family of weights
  generates the character group exactly when it spans the lattice of exponent vectors.

The last statement is the hypothesis under which a diagonal representation with these weights is
faithful, so it is what turns a spanning set of weights into a closed immersion of the torus.

## Main declarations

* `TauCeti.SplitTorus.weightCharacter`: the character of `𝔾ₘ^σ` with a prescribed exponent
  vector.

## Main results

* `TauCeti.SplitTorus.prod_ofAdd_single_eq_weightCharacter`: a weight character is the product of
  the powers of the coordinate characters given by its exponent vector.
* `TauCeti.SplitTorus.weightCharacter_surjective`: every character of a split torus of finite rank
  has an integral exponent vector; in rank one it is given by one integer
  (`TauCeti.SplitTorus.exists_weightCharacter_const_eq`).
* `TauCeti.SplitTorus.apply_weightCharacter`: evaluation of a weight character under an
  arbitrary multiplicative character.
* `TauCeti.SplitTorus.charOfPoint_weightCharacter`: the value of a weight character at a point.
* `TauCeti.SplitTorus.pairing_weightCharacter_eval`: a weight character pairs with the `i`-th
  coordinate cocharacter to the `i`-th entry of its exponent vector.
* `TauCeti.SplitTorus.weightCharacter_neg` and
  `TauCeti.SplitTorus.single_weightCharacter_mul_single_weightCharacter_neg`: the character of the
  negative exponent vector is the inverse character, and the two multiply to one in the group
  algebra of the character lattice.
* `TauCeti.SplitTorus.closure_range_weightCharacter_eq_top_iff`: weights generate the character
  group exactly when they span the lattice of exponent vectors.
* `TauCeti.SplitTorus.finite_quotient_of_weightCharacter_mem`: a group of characters containing
  linearly independent weights, as many as the rank of the torus, has finite index.

## References

Milne, *Algebraic Groups* (2017), §12.c, describes the character lattice of a split torus.
-/

public section

open WithConv

namespace TauCeti

namespace SplitTorus

universe u v w

variable {R : Type u} {A : Type v} {σ : Type w}
variable [CommSemiring R] [CommRing A] [Algebra R A] [Fintype σ]

/-- The character of the rank-`σ` split torus with exponent vector `μ`, that is, the Laurent
monomial `∏ j, x_j ^ μ j`. -/
noncomputable def weightCharacter (μ : σ → ℤ) : Multiplicative (σ →₀ ℤ) :=
  Multiplicative.ofAdd (Finsupp.equivFunOnFinite.symm μ)

/-- The weight character of an exponent vector is the character of the corresponding finitely
supported exponent vector. -/
theorem weightCharacter_def (μ : σ → ℤ) :
    weightCharacter μ = Multiplicative.ofAdd (Finsupp.equivFunOnFinite.symm μ) := by
  rw [weightCharacter]

/-- A finitely supported exponent vector represents its own integral character. -/
theorem weightCharacter_coe (f : σ →₀ ℤ) :
    weightCharacter ⇑f = Multiplicative.ofAdd f := by
  rw [weightCharacter, Finsupp.equivFunOnFinite_symm_coe]

/-- The product of the powers `x_j ^ μ j` of the coordinate characters of the split torus is the
character with exponent vector `μ`. -/
theorem prod_ofAdd_single_eq_weightCharacter (μ : σ → ℤ) :
    ∏ j, Multiplicative.ofAdd (Finsupp.single j (μ j)) = weightCharacter μ := by
  rw [weightCharacter, Finsupp.equivFunOnFinite_symm_eq_sum, ofAdd_sum]

@[simp]
theorem toAdd_weightCharacter (μ : σ → ℤ) (j : σ) :
    Multiplicative.toAdd (weightCharacter μ) j = μ j := by
  simp [weightCharacter]

/-- The character with exponent vector `μ` pairs with the `i`-th coordinate cocharacter to `μ i`. -/
@[simp]
theorem pairing_weightCharacter_eval (μ : σ → ℤ) (i : σ) :
    DiagonalizableGroup.pairing (weightCharacter μ)
      (FunLike.evalAddMonoidHom (σ →₀ ℤ) i).toMultiplicative = μ i := by
  simp [DiagonalizableGroup.pairing_def]

/-- Integral exponent vectors are determined by their split-torus characters. -/
theorem weightCharacter_injective : Function.Injective (weightCharacter (σ := σ)) :=
  Multiplicative.ofAdd.injective.comp Finsupp.equivFunOnFinite.symm.injective

/-- Every character of a split torus of finite rank has an integral exponent vector. -/
theorem weightCharacter_surjective : Function.Surjective (weightCharacter (σ := σ)) := fun x ↦
  ⟨x.toAdd, weightCharacter_coe x.toAdd⟩

/-- Every character of a split torus of rank one is given by one integral exponent. -/
theorem exists_weightCharacter_const_eq [Subsingleton σ] (x : Multiplicative (σ →₀ ℤ)) :
    ∃ n : ℤ, (weightCharacter fun _ ↦ n) = x := by
  obtain ⟨μ, rfl⟩ := weightCharacter_surjective x
  cases isEmpty_or_nonempty σ with
  | inl _ => exact ⟨0, congrArg _ (Subsingleton.elim _ _)⟩
  | inr h =>
    obtain ⟨i⟩ := h
    exact ⟨μ i, congrArg _ (funext fun j ↦ congrArg μ (Subsingleton.elim i j))⟩

/-- Relabelling the exponent coordinates along `e` relabels the weight character. -/
theorem toMultiplicative_domCongr_weightCharacter {τ : Type*} [Fintype τ] (e : σ ≃ τ)
    (μ : σ → ℤ) :
    AddEquiv.toMultiplicative (Finsupp.domCongr e) (weightCharacter μ) =
      weightCharacter fun j ↦ μ (e.symm j) := by
  apply Multiplicative.toAdd.injective
  ext j
  simp [Finsupp.domCongr]

/-- The character of an exponent vector is trivial exactly when the exponent vector is zero. -/
@[simp]
theorem weightCharacter_eq_one_iff {μ : σ → ℤ} : weightCharacter μ = 1 ↔ μ = 0 := by
  rw [weightCharacter, ofAdd_eq_one, ← Finsupp.equivFunOnFinite_symm_coe 0, FunLike.coe_zero,
    Equiv.apply_eq_iff_eq]

/-- The weight character of the negative of an exponent vector is the inverse character. -/
@[simp]
theorem weightCharacter_neg (μ : σ → ℤ) : weightCharacter (-μ) = (weightCharacter μ)⁻¹ := by
  apply Multiplicative.toAdd.injective
  ext j
  simp

/-- In the group algebra of the character lattice, the characters of an exponent vector and of
its negative multiply to one. -/
theorem single_weightCharacter_mul_single_weightCharacter_neg (μ : σ → ℤ) :
    MonoidAlgebra.single (weightCharacter μ) (1 : R) *
      MonoidAlgebra.single (weightCharacter (-μ)) 1 = 1 := by
  rw [MonoidAlgebra.single_mul_single, mul_one, weightCharacter_neg, mul_inv_cancel,
    MonoidAlgebra.one_def]

omit [Algebra R A] in
/-- Evaluating a split-torus weight under a multiplicative character gives the corresponding
monomial in the free-abelian coordinates of that character. -/
theorem apply_weightCharacter
    (χ : Multiplicative (σ →₀ ℤ) →* Aˣ) (μ : σ → ℤ) :
    χ (weightCharacter μ) = torusCharacter (freeAbelianCharEquiv χ) μ := by
  rw [weightCharacter]
  conv_lhs =>
    rw [← freeAbelianCharEquiv.symm_apply_apply χ,
      freeAbelianCharEquiv_symm_apply_ofAdd]
  rw [torusCharacter_def, Finsupp.prod_fintype _ _ fun _ => zpow_zero _]
  exact Finset.prod_congr rfl fun j _ => by simp

/-- **The value of a weight character at a point of the split torus** is the corresponding
monomial in the coordinates of the point. -/
@[simp]
theorem charOfPoint_weightCharacter
    (q : WithConv (MonoidAlgebra R (Multiplicative (σ →₀ ℤ)) →ₐ[R] A)) (μ : σ → ℤ) :
    DiagonalizableGroup.charOfPoint q.ofConv (weightCharacter μ) =
      torusCharacter (pointsMulEquiv q) μ := by
  have hcoord := pointsMulEquiv_eq_freeAbelianCharEquiv (R := R) (A := A) q
  rw [← DiagonalizableGroup.pointsMulEquiv_apply, apply_weightCharacter, ← hcoord]

/-- **A family of weights generates the character group of the split torus exactly when it spans
the lattice of exponent vectors.** -/
theorem closure_range_weightCharacter_eq_top_iff {η : Type*} (wt : η → σ → ℤ) :
    Subgroup.closure (Set.range fun x => weightCharacter (wt x)) = ⊤ ↔
      Submodule.span ℤ (Set.range wt) = ⊤ := by
  set f : η → (σ →₀ ℤ) := fun x => Finsupp.equivFunOnFinite.symm (wt x) with hf
  have hmap : Submodule.map (Finsupp.linearEquivFunOnFinite ℤ ℤ σ).symm.toLinearMap
      (Submodule.span ℤ (Set.range wt)) = Submodule.span ℤ (Set.range f) := by
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  have hgroup : Subgroup.closure (Set.range fun x => weightCharacter (wt x)) = ⊤ ↔
      AddSubgroup.closure (Set.range f) = ⊤ := by
    simpa only [weightCharacter, hf, Function.comp_def] using
      Subgroup.closure_range_ofAdd_comp_eq_top_iff f
  have hadd : AddSubgroup.closure (Set.range f) = ⊤ ↔
      Submodule.span ℤ (Set.range f) = ⊤ := by
    constructor
    · intro h
      rw [← AddSubgroup.toIntSubmodule_closure, h]
      rfl
    · intro h
      apply AddSubgroup.toIntSubmodule.injective
      rw [AddSubgroup.toIntSubmodule_closure, h]
      rfl
  rw [hgroup, hadd, ← hmap, Submodule.map_eq_top_iff]

/-- Spanning weights generate the character group of the split torus. -/
theorem closure_range_weightCharacter_eq_top {η : Type*} (wt : η → σ → ℤ)
    (hwt : Submodule.span ℤ (Set.range wt) = ⊤) :
    Subgroup.closure (Set.range fun x => weightCharacter (wt x)) = ⊤ :=
  (closure_range_weightCharacter_eq_top_iff wt).2 hwt

/-- A group of characters of the rank-`σ` split torus has finite index in the character group if it
contains the characters of linearly independent weights `v i`, for `i` in `σ`. -/
theorem finite_quotient_of_weightCharacter_mem {v : σ → σ → ℤ} (hv : LinearIndependent ℤ v)
    {S : Subgroup (Multiplicative (σ →₀ ℤ))} (hS : ∀ i, weightCharacter (v i) ∈ S) :
    Finite (Multiplicative (σ →₀ ℤ) ⧸ S) := by
  let A : AddSubgroup (σ →₀ ℤ) := Subgroup.toAddSubgroup' S
  let N : Submodule ℤ (σ →₀ ℤ) := A.toIntSubmodule
  have hN {m : σ →₀ ℤ} : m ∈ N ↔ Multiplicative.ofAdd m ∈ S := by
    rw [← SetLike.mem_coe, AddSubgroup.coe_toIntSubmodule, SetLike.mem_coe,
      Subgroup.mem_toAddSubgroup']
  let w (i : σ) : N := ⟨Finsupp.equivFunOnFinite.symm (v i), by
    simpa [hN, weightCharacter_def] using hS i⟩
  have hw : LinearIndependent ℤ w := by
    refine LinearIndependent.of_comp
      ((Finsupp.linearEquivFunOnFinite ℤ ℤ σ).toLinearMap ∘ₗ N.subtype) ?_
    convert hv with i
    ext j
    simp [w]
  have : Finite ((σ →₀ ℤ) ⧸ N) :=
    Submodule.finiteQuotientOfFreeOfRankEq N <| le_antisymm N.finrank_le <| by
      simpa using hw.fintype_card_le_finrank
  have hA : A.FiniteIndex := by
    -- The quotient by a submodule is defined as the quotient by its additive subgroup.
    have : Finite ((σ →₀ ℤ) ⧸ N.toAddSubgroup) := ‹_›
    rw [← AddSubgroup.toIntSubmodule_toAddSubgroup A]
    exact AddSubgroup.finiteIndex_of_finite_quotient
  have : S.FiniteIndex := by
    rwa [← AddSubgroup.finiteIndex_toSubgroup_iff, AddSubgroup.toSubgroup.apply_symm_apply] at hA
  infer_instance

end SplitTorus

end TauCeti
