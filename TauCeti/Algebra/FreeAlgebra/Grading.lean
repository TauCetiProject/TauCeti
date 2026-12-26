/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.Star.Free
public import TauCeti.LinearAlgebra.FreeAlgebra
public import TauCeti.RingTheory.GradedAlgebra.Generators

import TauCeti.Algebra.FreeAlgebra
import TauCeti.Algebra.FreeAlgebra.Rescale
import TauCeti.Algebra.Star.Free
import TauCeti.LinearAlgebra.LinearIndependent.SpanEq
import TauCeti.RingTheory.GradedAlgebra.BraidedTensorProduct.Basic

/-!
# Gradings of free algebras by generator degrees

An assignment of degrees to the generators of a free algebra gives a grading whose pieces are
the spans of words of the corresponding total degree. An element lies in a piece exactly when its
coefficients on all words of other degrees vanish. Over a commutative semiring satisfying the strong
rank condition, the `Module.finrank` of a piece is the `Nat.card` of the set of words of its degree;
both are zero when there are infinitely many such words. When the degrees count occurrences of each
generator, every piece is a finite module. For degrees in a commutative monoid the word reversal
`star` preserves every piece.

Evaluation at homogeneous elements of the same degrees commutes with the projections to the pieces.
If no nonempty word has degree zero, the piece of degree zero consists of the constants.
-/

public section

open scoped DirectSum

namespace TauCeti.GradedAlgebra

open FreeAlgebra

variable {R I Γ : Type*} [CommSemiring R] [AddMonoid Γ]

/-- The piece of degree `n` is spanned by the word basis vectors of degree `n`. -/
private theorem wordSpan_ι_eq_span (deg : I → Γ) (n : Γ) :
    wordSpan R (ι R) deg n =
      Submodule.span R (basisFreeMonoid R I '' {w | (w.toList.map deg).sum = n}) := by
  rw [wordSpan_def]
  congr 1
  ext a
  simp only [Set.mem_ofPred_eq, Set.mem_image, basisFreeMonoid_apply, FreeMonoid.exists]

/-- An element of a free algebra is homogeneous of degree `n` exactly when its coefficients on all
words of other degrees vanish. -/
theorem mem_wordSpan_ι_iff {deg : I → Γ} {n : Γ} {f : FreeAlgebra R I} :
    f ∈ wordSpan R (ι R) deg n ↔
      ∀ w : FreeMonoid I, (w.toList.map deg).sum ≠ n → (basisFreeMonoid R I).repr f w = 0 := by
  rw [wordSpan_ι_eq_span, Module.Basis.mem_span_image, Finsupp.support_subset_iff]
  simp only [Set.mem_ofPred_eq, ne_eq]

/-- Over a commutative semiring satisfying the strong rank condition, the `Module.finrank` of the
piece of degree `n` of a free algebra is the `Nat.card` of the set of words of degree `n`. Both are
zero when there are infinitely many words of degree `n`. -/
theorem finrank_wordSpan_ι {S : Type*} [CommSemiring S] [StrongRankCondition S]
    (deg : I → Γ) (n : Γ) :
    Module.finrank S (wordSpan S (ι S) deg n) =
      Nat.card {l : List I // (l.map deg).sum = n} := by
  rw [wordSpan_ι_eq_span, (basisFreeMonoid S I).linearIndependent.finrank_span_image,
    Set.ncard_ofPred]
  exact Nat.card_congr
    (FreeMonoid.toListEquiv.subtypeEquiv fun _ => by simp [FreeMonoid.toListEquiv])

end TauCeti.GradedAlgebra

namespace FreeAlgebra

open TauCeti.GradedAlgebra (finite_wordSpan_single isInternal_wordSpan_of_algHom
  mem_wordSpan_self wordSpan)

variable {R I Γ : Type*} [CommSemiring R] [AddMonoid Γ] [DecidableEq Γ]

/-- Word spans for any assignment of degrees to free generators form an internal direct sum. -/
theorem isInternal_wordSpan_ι (deg : I → Γ) :
    DirectSum.IsInternal (wordSpan R (ι R) deg) := by
  let G := fun n => ↥(wordSpan R (ι R) deg n)
  let e (i : I) := DirectSum.of G (deg i) ⟨ι R i, mem_wordSpan_self (ι R) deg i⟩
  apply isInternal_wordSpan_of_algHom (ι R) deg (lift R e)
  · ext i
    simp only [Function.comp_apply, AlgHom.comp_apply, lift_ι_apply, AlgHom.id_apply]
    exact DirectSum.coeAlgHom_of (wordSpan R (ι R) deg) (deg i) _
  · intro i
    rw [lift_ι_apply]
    exact DirectSum.of_mem_summand _ _

/-- The grading of the free algebra induced by an assignment of generator degrees. -/
noncomputable instance instGradedAlgebraWordSpan (deg : I → Γ) :
    GradedAlgebra (wordSpan R (ι R) deg) :=
  (isInternal_wordSpan_ι deg).gradedAlgebra

/-- At each multidegree, the finitely many words span a finite module. -/
instance instFiniteWordSpanSingle (ν : I →₀ ℕ) :
    Module.Finite R (wordSpan R (ι R) (fun i : I => Finsupp.single i 1) ν) :=
  finite_wordSpan_single R (ι R) ν

section Components

variable {𝒯 : Γ → Submodule R (FreeAlgebra R I)}
  [GradedAlgebra 𝒯] {deg : I → Γ} (hι : ∀ i, ι R i ∈ 𝒯 (deg i))
include hι

/-- If the elements `a i` of a graded algebra have the degrees of the free generators, then the
component of degree `g` of a polynomial in the `a i` is the value of the component of degree `g` of
this polynomial. -/
theorem decompose_lift {A : Type*} [Semiring A] [Algebra R A] {𝒜 : Γ → Submodule R A}
    [GradedAlgebra 𝒜] {a : I → A} (ha : ∀ i, a i ∈ 𝒜 (deg i)) (x : FreeAlgebra R I) (g : Γ) :
    (DirectSum.decompose 𝒜 (lift R a x) g : A) = lift R a (DirectSum.decompose 𝒯 x g) := by
  let L : 𝒯 →ₐᵍ[R] 𝒜 := GradedAlgHom.ofAdjoinRangeEqTop (lift R a) (adjoin_range_ι R I) hι
    fun i => by simpa using ha i
  have hL (y : FreeAlgebra R I) : L y = lift R a y := by
    simp only [L, GradedAlgHom.coe_ofAdjoinRangeEqTop]
  simpa only [hL] using (map_directSumDecompose 𝒯 𝒜 L (x := x) (i := g)).symm

/-- If no nonempty word in the free generators has degree zero, the component of degree zero of an
element of the free algebra is its constant term. -/
theorem decompose_zero_eq_algebraMap (hdeg : ∀ l : List I, (l.map deg).sum = 0 → l = [])
    (x : FreeAlgebra R I) :
    (DirectSum.decompose 𝒯 x 0 : FreeAlgebra R I) = algebraMap R _ (algebraMapInv x) := by
  suffices h : GradedAlgebra.proj 𝒯 0 =
      Algebra.linearMap R _ ∘ₗ (algebraMapInv : FreeAlgebra R I →ₐ[R] R).toLinearMap by
    simpa [GradedAlgebra.proj_apply] using DFunLike.congr_fun h x
  refine (basisFreeMonoid R I).ext fun w => ?_
  have hw : (w.toList.map (ι R)).prod ∈ 𝒯 (w.toList.map deg).sum :=
    SetLike.list_prod_map_mem_graded _ _ _ fun i _ => hι i
  simp only [TauCeti.basisFreeMonoid_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    GradedAlgebra.proj_apply]
  cases hl : w.toList with
  | nil =>
    rw [List.map_nil, List.prod_nil,
      DirectSum.decompose_of_mem_same _ (SetLike.one_mem_graded 𝒯)]
    simp
  | cons i l =>
    have h : ((i :: l).map deg).sum ≠ 0 := fun h => List.cons_ne_nil i l (hdeg _ h)
    rw [DirectSum.decompose_of_mem_ne _ (hl ▸ hw) h]
    simp

end Components

section Star

variable {R I Γ : Type*} [CommSemiring R] [AddCommMonoid Γ] {deg : I → Γ} {n : Γ}
  {x : FreeAlgebra R I}

/-- For generator degrees in a commutative monoid, word reversal preserves the degree. -/
theorem star_mem_wordSpan (hx : x ∈ wordSpan R (ι R) deg n) : star x ∈ wordSpan R (ι R) deg n := by
  simpa using TauCeti.GradedAlgebra.unop_map_mem_of_mem_wordSpan (ℬ := wordSpan R (ι R) deg)
    (starHom (R := R) (X := I)) (AddMonoidHom.id Γ)
    (fun i => by simpa using mem_wordSpan_self (ι R) deg i) hx

/-- For generator degrees in a commutative monoid, an element of the free algebra is homogeneous of
degree `n` exactly when its word reversal is. -/
@[simp]
theorem star_mem_wordSpan_iff : star x ∈ wordSpan R (ι R) deg n ↔ x ∈ wordSpan R (ι R) deg n :=
  ⟨fun hx => star_star x ▸ star_mem_wordSpan hx, star_mem_wordSpan⟩

end Star

section BraidedCommutation

open TauCeti.BraidedTensorProduct (rightRescaleChar rightRescaleChar_apply)
open TauCeti.GradedAlgebra

variable {S J A G : Type*} [CommSemiring S] [Semiring A] [Algebra S A] [AddMonoid G]
  [DecidableEq G] (𝒯 : G → Submodule S (FreeAlgebra S J)) [GradedAlgebra 𝒯] {deg : J → G}
  (hι : ∀ i, ι S i ∈ 𝒯 (deg i)) (χ : AddChar G (AddChar G S))

include hι in
/-- Families satisfying a braided commutation relation satisfy it on homogeneous elements of the
free algebra. -/
theorem lift_mul_lift_of_mem_grade {a b : J → A}
    (hab : ∀ i j, b j * a i = χ (deg j) (deg i) • (a i * b j)) {m n : G} {x y : FreeAlgebra S J}
    (hx : x ∈ 𝒯 m) (hy : y ∈ 𝒯 n) :
    lift S b y * lift S a x = χ n m • (lift S a x * lift S b y) := by
  rw [grade_eq_wordSpan 𝒯 (ι S) deg (adjoin_range_ι S J) hι] at hx hy
  have h₁ (j : J) : b j * lift S a x = χ (deg j) m • (lift S a x * b j) := by
    rw [TauCeti.mul_lift_eq_lift_diagScale_mul (fun i => χ (deg j) (deg i)) (fun i => hab i j) x,
      AlgHom.apply_eq_smul_of_mem_wordSpan _ (χ (deg j)) (fun i => diagScale_ι _ i) hx, map_smul,
      smul_mul_assoc]
  have h₂ := AlgHom.apply_eq_smul_of_mem_wordSpan (diagScale (fun j => χ (deg j) m))
    (rightRescaleChar χ m) (fun j => by rw [rightRescaleChar_apply, diagScale_ι]) hy
  rw [TauCeti.lift_mul_eq_mul_lift_diagScale (fun j => χ (deg j) m) h₁ y, h₂,
    rightRescaleChar_apply, map_smul, mul_smul_comm]

end BraidedCommutation

end FreeAlgebra
