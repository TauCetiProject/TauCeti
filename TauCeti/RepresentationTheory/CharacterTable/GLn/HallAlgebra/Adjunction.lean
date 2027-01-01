/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Mackey
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Projection
import TauCeti.LinearAlgebra.GeneralLinearGroup.Basic
import TauCeti.LinearAlgebra.Dimension.Submodule
import TauCeti.LinearAlgebra.GeneralLinearGroup.SubmoduleOrbit
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Basis
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import TauCeti.LinearAlgebra.Submodule.Basic

/-!
# The adjoint of the induction product, and cuspidal elements

For class functions `A`, `A′` on all square matrices over a finite field `k`, the pairing in rank
`n` is the inner product of their restrictions to `GL_n(k)`,
`⟨A, A′⟩_n = |GL_n(k)|⁻¹ Σ_{g ∈ GL_n(k)} conj (A g) · A′ g`. It does not see the values at singular
matrices, so for `n ≥ 1` it is degenerate even on the functions supported in size `n`. We call it
the inner product in rank `n`. For `f` and `d`, the function `∂_{d,f} A : a ↦ ⟨f, δA(a, ·)⟩_d` pairs
`f` with the block average of `A`. It is the adjoint of multiplication by `f` when `f` lives in size
`d`, and for cuspidal `f` and `d ≠ 0`, `∂_{d,f}` is a derivation (it satisfies the Leibniz rule).

## Main definitions

* `TauCeti.HallAlgebra.rankInner n A A′`: the inner product `⟨A, A′⟩_n` over `GL_n(k)`.
* `TauCeti.HallAlgebra.mulAdjoint d f A`: the function `∂_{d,f} A`.
* `TauCeti.HallAlgebra.mulAdjointDerivation hc hd`: `∂_{d,c}` bundled as a
  `Derivation ℂ (HallAlgebra k) (HallAlgebra k)` when `rankPart d c` is cuspidal and `d ≠ 0`.

## Main results

* `TauCeti.HallAlgebra.rankInner_eq_of_rankPart_eq_left`,
  `TauCeti.HallAlgebra.rankInner_eq_of_rankPart_eq_right`: `⟨A, A′⟩_n` depends only on the parts of
  rank `n` of `A` and `A′`.
* `TauCeti.HallAlgebra.rankInner_mul_eq_sum_mulAdjoint`:
  `⟨A ∗ B, X⟩_n = Σ_{p + q = n} ⟨A, ∂_{q,B} X⟩_p`. The pairs `(g, U)` of an invertible `g` and a
  `g`-invariant subspace `U` are counted by `U` first: the subspaces of one dimension form one
  orbit of `GL_n(k)`, and the stabiliser of `U` is the group of block upper triangular maps for
  `V = U ⊕ Z`, parametrised by its three blocks.
* `TauCeti.HallAlgebra.rankInner_mul_eq_rankInner_mulAdjoint` (adjunction): if `f` vanishes off
  the classes of size `d`, then `⟨f ∗ A′, A⟩_{d+n} = ⟨A′, ∂_{d,f} A⟩_n`.
* `TauCeti.HallAlgebra.rankInner_eq_of_support_one`,
  `TauCeti.HallAlgebra.mulAdjoint_ofEnd_eq_of_support_one`, and
  `TauCeti.HallAlgebra.mul_ofEnd_one_mul_natCard_GL`: inner-product and adjoint evaluation against
  functions supported on identity classes, yielding parabolic index scaling of `(f ∗ F)(1_{d+m})`.
* `TauCeti.HallAlgebra.mulAdjoint_of_isCuspidal`: for cuspidal `c` and `d ≠ 0`,
  `∂_{d,f} c = ⟨f, c⟩_d · 1`.
* `TauCeti.HallAlgebra.rankInner_mul_of_isCuspidal`: for cuspidal `c` and `d ≠ 0`,
  `⟨c, F ∗ H⟩_d = ⟨c, F⟩_d · H(o) + F(o) · ⟨c, H⟩_d`, for the class `o` of size `0`.
* `TauCeti.HallAlgebra.mulAdjoint_mul`: for cuspidal `c` and `d ≠ 0`, `∂_{d,c}` is a derivation,
  by Mackey's formula `TauCeti.HallAlgebra.blockAverage_mul`.
* `TauCeti.HallAlgebra.mulAdjoint_one`, `TauCeti.HallAlgebra.mulAdjoint_one_of_ne_zero`,
  `TauCeti.HallAlgebra.mulAdjoint_constOne`, and
  `TauCeti.HallAlgebra.mulAdjoint_constOne_eq_zero_iff`: action of `∂_{d,f}` on `1` and `𝟙`.
* `TauCeti.HallAlgebra.rankInner_prod_mul_of_mulAdjoint_eq_zero`:
  `⟨∏_{i ∈ s} f_i, A * B⟩_r = B o * ⟨∏_{i ∈ s} f_i, A⟩_r` when each `f_i` is cuspidal, supported
  in rank `d_i`, and satisfies `∂_{d_i, f_i} B = 0`.
* `TauCeti.HallAlgebra.rankInner_prod_mul_constOne` and
  `TauCeti.HallAlgebra.rankInner_prod_mul_moebius`: invariance of `⟨∏_{i ∈ s} f_i, ·⟩_r` under
  right multiplication by `𝟙` and `μ` when each `f_i` is cuspidal, supported in rank `d_i`, and
  orthogonal to `𝟙`.
* `TauCeti.HallAlgebra.rankInner_mul_constOne_eq_zero`: `⟨f * F, 𝟙⟩_r = 0` whenever `f` is
  supported in rank `d` with `⟨f, 𝟙⟩_d = 0`.

## References

* J. A. Green, *The characters of the finite general linear groups*, Trans. Amer. Math. Soc. 80
  (1955), 402–447.
* A. V. Zelevinsky, *Representations of finite classical groups: a Hopf algebra approach*,
  Lecture Notes in Math. 869 (1981), §9.
* Adapted from `src/Lib/LocalGL/Green/HallAlgebra.lean` in grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC):
  `New.Hall.rankInner`, `New.Hall.skew`, `New.Hall.rankInner_eq_classInner_simClassOf`,
  `New.Hall.rankInner_mul_eq_sum_skew`, `New.Hall.rankInner_mul_eq_rankInner_skew`,
  `New.Hall.mul_apply_of_dim_zero`, `New.Hall.rankInner_mul_of_isCuspidal`,
  `New.Hall.skew_of_isCuspidal` and `New.Hall.skew_mul`; the finite means `New.finMean` of
  `src/Lib/General/Groups/CharacterTheory.lean` are `Mathlib`'s `Finset.expect` here.
* `rankInner_prod_mul_of_mulAdjoint_eq_zero`, `rankInner_prod_mul_constOne`,
  `rankInner_prod_mul_moebius`, and `rankInner_mul_constOne_eq_zero` are adapted from
  `src/Lib/LocalGL/Green/LabelCharacters.lean` in grh-lean
  (https://github.com/lsernau/grh-lean at commit 647eeedb4f0aad9f7b0068b7d46818b5e505f4fe,
  Apache 2.0, Copyright 2026 Anthropic PBC): `New.rankInner_labelChar_mul_constOne`, generalized
  to arbitrary multisets of cuspidal functions and a general right factor `B`.
-/

public section

open Module TauCeti.SimilarityClass ComplexConjugate
open scoped BigOperators

open Module.End (blockTriangular blockTriangular_apply)
open Submodule (blockUnit blockUnit_apply blockUnit_mem_stabilizer)

namespace TauCeti.HallAlgebra

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k]

/-- The inner product `⟨A, A′⟩_n` of the restrictions of `A` and `A′` to `GL_n(k)`: the mean over
`g ∈ GL_n(k)` of `conj (A g) · A′ g`. It depends only on the values of `A` and `A′` at the classes
of invertible `n × n` matrices. -/
noncomputable def rankInner (n : ℕ) (F H : HallAlgebra k) : ℂ :=
  𝔼 g : GL (Fin n) k, conj (F (ofEnd (Matrix.toLin' (g : Matrix (Fin n) (Fin n) k)))) *
    H (ofEnd (Matrix.toLin' (g : Matrix (Fin n) (Fin n) k)))

/-- The inner product `⟨A, A′⟩_n` is the mean over `g ∈ GL_n(k)` of `conj (A g) · A′ g`. -/
theorem rankInner_def (n : ℕ) (F H : HallAlgebra k) :
    rankInner n F H =
      𝔼 g : GL (Fin n) k, conj (F (ofEnd (Matrix.toLin' (g : Matrix (Fin n) (Fin n) k)))) *
        H (ofEnd (Matrix.toLin' (g : Matrix (Fin n) (Fin n) k))) :=
  (rfl)

/-- The function `∂_{d,f} A : a ↦ ⟨f, δA(a, ·)⟩_d`, pairing `f` in rank `d` with the block average
of `A`. -/
noncomputable def mulAdjoint (d : ℕ) (f F : HallAlgebra k) : HallAlgebra k :=
  fun a ↦ rankInner d f (blockAverage F a)

/-- The value of `∂_{d,f} A` at `a` is `⟨f, δA(a, ·)⟩_d`. -/
@[simp]
theorem mulAdjoint_apply (d : ℕ) (f F : HallAlgebra k) (a : SimilarityClass k) :
    mulAdjoint d f F a = rankInner d f (blockAverage F a) :=
  (rfl)

/-- The function `∂_{d,f} 0` is `0`. -/
@[simp]
theorem mulAdjoint_zero (d : ℕ) (f : HallAlgebra k) : mulAdjoint d f 0 = 0 :=
  ext fun _ ↦ by simp [rankInner_def]

/-- The function `∂_{d,f} A` is additive in `A`. -/
@[simp]
theorem mulAdjoint_add (d : ℕ) (f F H : HallAlgebra k) :
    mulAdjoint d f (F + H) = mulAdjoint d f F + mulAdjoint d f H :=
  ext fun _ ↦ by simp [rankInner_def, mul_add, Finset.expect_add_distrib]

/-- The function `∂_{d,f} A` commutes with complex scalars in `A`. -/
@[simp]
theorem mulAdjoint_smul (d : ℕ) (f : HallAlgebra k) (c : ℂ) (F : HallAlgebra k) :
    mulAdjoint d f (c • F) = c • mulAdjoint d f F :=
  ext fun _ ↦ by simp [rankInner_def, Finset.mul_expect, mul_left_comm]

omit [Fintype k] [DecidableEq k] in
/-- The automorphisms of a finite-dimensional space over a finite field form a finite group. -/
private local instance finite_units_end [Finite k] {V : Type*} [AddCommGroup V] [Module k V]
    [Module.Finite k V] : Finite (Module.End k V)ˣ :=
  have : Finite (Module.End k V) := Module.finite_of_finite k
  inferInstance

/-! ### Inner products as means over automorphisms -/

section Units

attribute [local instance low] Fintype.ofFinite

variable {V : Type*} [AddCommGroup V] [Module k V] [Module.Finite k V]

/-- The inner product in rank `dim V` is the mean over the automorphisms of `V`. -/
theorem rankInner_finrank_eq_expect [Fintype (Module.End k V)ˣ] (F H : HallAlgebra k) :
    rankInner (finrank k V) F H =
      𝔼 g : (Module.End k V)ˣ, conj (F (ofEnd (g : Module.End k V))) *
        H (ofEnd (g : Module.End k V)) := by
  -- Conjugate by the coordinates of a basis of `V`.
  let b := (finBasis k V).equivFun
  let E : GL (Fin (finrank k V)) k ≃ (Module.End k V)ˣ :=
    (Matrix.GeneralLinearGroup.toLin.trans
      (LinearMap.GeneralLinearGroup.congrLinearEquiv b.symm)).toEquiv
  have h_class (g : GL (Fin (finrank k V)) k) :
      ofEnd (Matrix.toLin' (g : Matrix (Fin (finrank k V)) (Fin (finrank k V)) k)) =
        ofEnd ((E g : (Module.End k V)ˣ) : Module.End k V) :=
    ofEnd_eq_of_apply_eq b.symm fun x ↦ by simp [E]
  exact Fintype.expect_equiv E _ _ fun g ↦ by rw [h_class]

end Units

/-! ### The stabiliser of a subspace -/

section Stabilizer

open Pointwise MulAction

attribute [local instance low] Fintype.ofFinite

variable {V : Type*} [AddCommGroup V] [Module k V] [Module.Finite k V]

variable {U Z : Submodule k V} (hUZ : IsCompl U Z)

/-- The term of a pair `(g, U)` in the expansion of `⟨A ∗ B, X⟩`. -/
private noncomputable def pairTerm (A B X : HallAlgebra k) (g : (Module.End k V)ˣ)
    {U : Submodule k V} (hU : U ∈ (g : Module.End k V).invtSubmodule) : ℂ :=
  conj (A (ofEnd ((g : Module.End k V).invtRestrict hU))) *
    conj (B (ofEnd ((g : Module.End k V).invtQuot hU))) * X (ofEnd (g : Module.End k V))

omit [Fintype k] [DecidableEq k] in
/-- On the automorphism with blocks `a`, `b`, `x`, the restriction to `U` has the class of `a`, the
map on `V ⧸ U` the class of `b`, and the whole map the class of the block map on `U × Z`. -/
private theorem pairTerm_blockUnit (A B X : HallAlgebra k) (a : (Module.End k U)ˣ)
    (b : (Module.End k Z)ˣ) (x : Z →ₗ[k] U) :
    pairTerm A B X (blockUnit hUZ a b x)
        (Submodule.mem_invtSubmodule_of_mem_stabilizer (blockUnit_mem_stabilizer hUZ a b x)) =
      conj (A (ofEnd (a : Module.End k U))) * conj (B (ofEnd (b : Module.End k Z))) *
        X (ofEnd (blockTriangular (a : Module.End k U) (b : Module.End k Z) x)) := by
  let e := U.prodEquivOfIsCompl Z hUZ
  have h_mem := Submodule.mem_invtSubmodule_of_mem_stabilizer (blockUnit_mem_stabilizer hUZ a b x)
  rw [pairTerm, ofEnd_invtRestrict_eq_of_injective (g := (a : Module.End k U)) U.subtype
      (fun u ↦ by simp [blockUnit_apply]) h_mem U.injective_subtype U.range_subtype,
    ofEnd_invtQuot_eq_of_surjective (g' := (b : Module.End k Z))
      (LinearMap.snd k U Z ∘ₗ e.symm.toLinearMap) (fun v ↦ by simp [e, blockUnit_apply]) h_mem
      ((LinearMap.snd_surjective (R := k) (M := U) (M₂ := Z)).comp e.symm.surjective) ?_,
    ofEnd_eq_of_apply_eq (g' := blockTriangular (a : Module.End k U) (b : Module.End k Z) x)
      e.symm fun v ↦ by simp [e, blockUnit_apply]]
  ext v
  simp [e]

include hUZ in
/-- The mean over the stabiliser of `U` of the term of `(g, U)` is `⟨A, ∂_{q,B} X⟩_p`, with
`p = dim U` and `q = dim Z`. -/
private theorem expect_stabilizer (A B X : HallAlgebra k) :
    𝔼 g : stabilizer (Module.End k V)ˣ U,
        pairTerm A B X g (Submodule.mem_invtSubmodule_of_mem_stabilizer (M := V) (U := U) g.prop) =
      rankInner (finrank k U) A (mulAdjoint (finrank k Z) B X) := by
  have : Finite (Z →ₗ[k] U) := Module.finite_of_finite k
  rw [← Fintype.expect_bijective (Submodule.stabilizerBlockEquiv hUZ)
    (Submodule.stabilizerBlockEquiv hUZ).bijective
    (fun t ↦ conj (A (ofEnd (t.1 : Module.End k U))) * conj (B (ofEnd (t.2.1 : Module.End k Z))) *
      X (ofEnd (blockTriangular (t.1 : Module.End k U) (t.2.1 : Module.End k Z) t.2.2))) _
    fun t ↦ by
      rw [← pairTerm_blockUnit hUZ A B X t.1 t.2.1 t.2.2]
      simp only [Submodule.coe_stabilizerBlockEquiv_apply]]
  simp_rw [rankInner_finrank_eq_expect, mulAdjoint_apply, rankInner_finrank_eq_expect,
    blockAverage_ofEnd, Finset.mul_expect, ← Finset.univ_product_univ, Finset.expect_product,
    mul_assoc]

end Stabilizer

/-! ### Counting the pairs `(g, U)` by `U` -/

section Orbit

open Pointwise MulAction

attribute [local instance low] Fintype.ofFinite

variable {V : Type*} [AddCommGroup V] [Module k V] [Module.Finite k V]

/-- The sum over the stabiliser of `U` of the term of `(g, U)` is `|Stab(U)|` times
`⟨A, ∂_{q,B} X⟩_p`, with `p = dim U` and `q = dim V - p`. -/
private theorem sum_stabilizer_pairTerm (A B X : HallAlgebra k) (U : Submodule k V) :
    ∑ g : stabilizer (Module.End k V)ˣ U,
        pairTerm A B X g (Submodule.mem_invtSubmodule_of_mem_stabilizer (M := V) (U := U) g.prop) =
      Fintype.card (stabilizer (Module.End k V)ˣ U) *
        rankInner (finrank k U) A (mulAdjoint (finrank k V - finrank k U) B X) := by
  obtain ⟨Z, hZ⟩ := U.exists_isCompl
  have h_dim : finrank k Z = finrank k V - finrank k U := by
    have := Submodule.finrank_add_eq_of_isCompl hZ
    omega
  have h_mean := expect_stabilizer hZ A B X
  rw [Fintype.expect_eq_sum_div_card, h_dim] at h_mean
  rw [← h_mean, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]

/-- `⟨A ∗ B, X⟩` in rank `dim V`, expanded over the dimension `p` of the invariant subspace. -/
private theorem rankInner_mul_finrank (A B X : HallAlgebra k) :
    rankInner (finrank k V) (A * B) X =
      ∑ p ∈ Finset.range (finrank k V + 1),
        rankInner p A (mulAdjoint (finrank k V - p) B X) := by
  classical
  -- The pairs `(g, U)` with `U` invariant under `g`, listed by `U` first.
  let pairs : (Σ U : Submodule k V, stabilizer (Module.End k V)ˣ U) ≃
      Σ g : (Module.End k V)ˣ, (g : Module.End k V).invtSubmodule :=
    { toFun x := ⟨x.2, x.1, Submodule.mem_invtSubmodule_of_mem_stabilizer x.2.prop⟩
      invFun y := ⟨y.2.val, y.1, mem_stabilizer_iff.2 (Submodule.units_smul_eq_of_forall_mem _
        ((Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).1 y.2.prop) rfl)⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  have h_exp (g : (Module.End k V)ˣ) :
      conj ((A * B) (ofEnd (g : Module.End k V))) * X (ofEnd (g : Module.End k V)) =
        ∑ W : (g : Module.End k V).invtSubmodule, pairTerm A B X g W.prop := by
    simp [pairTerm, mul_ofEnd_eq_sum, Finset.sum_mul]
  have h_lhs : rankInner (finrank k V) (A * B) X =
      ∑ U : Submodule k V,
        rankInner (finrank k U) A (mulAdjoint (finrank k V - finrank k U) B X) /
          (Finset.univ.filter fun Y : Submodule k V ↦ finrank k Y = finrank k U).card := by
    rw [rankInner_finrank_eq_expect, Fintype.expect_eq_sum_div_card]
    simp_rw [h_exp]
    rw [← Fintype.sum_sigma (fun j : Σ g : (Module.End k V)ˣ, (g : Module.End k V).invtSubmodule ↦
        pairTerm A B X j.1 j.2.prop), ← Fintype.sum_equiv pairs _ _ fun _ ↦ rfl,
      Fintype.sum_sigma, Finset.sum_div]
    refine Finset.sum_congr rfl fun U _ ↦
      (congrArg (· / (Fintype.card (Module.End k V)ˣ : ℂ))
        (sum_stabilizer_pairTerm A B X U)).trans ?_
    -- Orbit-stabiliser: `|GL(V)|` is `|Stab(U)|` times the number of subspaces of dimension
    -- `dim U`.
    have h := U.card_stabilizer_mul_card_finrank_eq
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_subtype (p := fun Y : Submodule k V ↦ finrank k Y = finrank k U)] at h
    rw [mul_comm, mul_div_assoc, ← h, Nat.cast_mul,
      div_mul_cancel_left₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), div_eq_mul_inv]
  -- Group the subspaces by dimension.
  rw [h_lhs, Finset.sum_comp (fun p ↦ rankInner p A (mulAdjoint (finrank k V - p) B X) /
    (Finset.univ.filter fun Y : Submodule k V ↦ finrank k Y = p).card),
    Submodule.image_finrank_eq_range]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have h_ne : (Finset.univ.filter fun Y : Submodule k V ↦ finrank k Y = p).card ≠ 0 := by
    rw [← Submodule.image_finrank_eq_range] at hp
    obtain ⟨U, -, hU⟩ := Finset.mem_image.1 hp
    exact Finset.card_ne_zero.2 ⟨U, by simpa using hU⟩
  rw [nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 h_ne)]

end Orbit

/-! ### The adjunction and cuspidal elements -/

section Adjunction

/-- `⟨A ∗ B, X⟩_n = Σ_{p + q = n} ⟨A, ∂_{q,B} X⟩_p`. -/
theorem rankInner_mul_eq_sum_mulAdjoint (n : ℕ) (A B X : HallAlgebra k) :
    rankInner n (A * B) X =
      ∑ p ∈ Finset.antidiagonal n, rankInner p.1 A (mulAdjoint p.2 B X) := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simpa using rankInner_mul_finrank (V := Fin n → k) A B X

/-- Conjugating the inner product exchanges its arguments. -/
@[simp]
theorem conj_rankInner (n : ℕ) (F H : HallAlgebra k) :
    conj (rankInner n F H) = rankInner n H F := by
  simp [rankInner, map_expect, mul_comm]

/-- The inner product is linear in its second argument. -/
@[simp]
theorem rankInner_smul_right (n : ℕ) (F H : HallAlgebra k) (a : ℂ) :
    rankInner n F (a • H) = a * rankInner n F H := by
  simp [rankInner, Finset.mul_expect, mul_left_comm]

/-- The inner product is conjugate-linear in its first argument. -/
@[simp]
theorem rankInner_smul_left (n : ℕ) (F H : HallAlgebra k) (a : ℂ) :
    rankInner n (a • F) H = conj a * rankInner n F H := by
  rw [← conj_rankInner, rankInner_smul_right, map_mul, conj_rankInner]

/-- The inner product is additive in its second argument. -/
@[simp]
theorem rankInner_add_right (n : ℕ) (F H H' : HallAlgebra k) :
    rankInner n F (H + H') = rankInner n F H + rankInner n F H' := by
  simp [rankInner, mul_add, Finset.expect_add_distrib]

/-- The inner product commutes with finite sums in its second argument. -/
theorem rankInner_sum_right {ι : Type*} (s : Finset ι) (n : ℕ) (F : HallAlgebra k)
    (H : ι → HallAlgebra k) : rankInner n F (∑ i ∈ s, H i) = ∑ i ∈ s, rankInner n F (H i) := by
  simp [rankInner, Finset.mul_sum, Finset.expect_sum_comm]

/-- The inner product vanishes if its first argument vanishes on the classes of size `n`. -/
theorem rankInner_eq_zero_of_left {n : ℕ} {F : HallAlgebra k}
    (hF : ∀ c : SimilarityClass k, c.dim = n → F c = 0) (H : HallAlgebra k) :
    rankInner n F H = 0 :=
  Finset.expect_eq_zero fun g _ ↦ by rw [hF _ (by simp), map_zero, zero_mul]

/-- The inner product vanishes if its second argument vanishes on the classes of size `n`. -/
theorem rankInner_eq_zero_of_right {n : ℕ} (F : HallAlgebra k) {H : HallAlgebra k}
    (hH : ∀ c : SimilarityClass k, c.dim = n → H c = 0) :
    rankInner n F H = 0 :=
  Finset.expect_eq_zero fun g _ ↦ by rw [hH _ (by simp), mul_zero]

/-- The rank-`n` inner product with `H|_m` on the right is `⟨F, H⟩_n` if `n = m` and `0`
otherwise. -/
@[simp]
theorem rankInner_rankPart_right (n m : ℕ) (F H : HallAlgebra k) :
    rankInner n F (rankPart m H) = if n = m then rankInner n F H else 0 := by
  split_ifs with h
  · subst h
    simp [rankInner_def, rankPart_apply]
  · exact rankInner_eq_zero_of_right F (fun c hc ↦ by simp [rankPart_apply, hc, h])

/-- The rank-`n` inner product with `F|_m` on the left is `⟨F, H⟩_n` if `n = m` and `0`
otherwise. -/
@[simp]
theorem rankInner_rankPart_left (n m : ℕ) (F H : HallAlgebra k) :
    rankInner n (rankPart m F) H = if n = m then rankInner n F H else 0 := by
  rw [← conj_rankInner, rankInner_rankPart_right, apply_ite conj, conj_rankInner, map_zero]

/-- The inner product in rank `n` depends only on the part of rank `n` of its left argument. -/
theorem rankInner_eq_of_rankPart_eq_left {n : ℕ} {F F' : HallAlgebra k}
    (h : rankPart n F = rankPart n F') (G : HallAlgebra k) :
    rankInner n F G = rankInner n F' G := by
  simpa using congrArg (rankInner n · G) h

/-- The inner product in rank `n` depends only on the part of rank `n` of its right argument. -/
theorem rankInner_eq_of_rankPart_eq_right {n : ℕ} {G G' : HallAlgebra k}
    (h : rankPart n G = rankPart n G') (F : HallAlgebra k) :
    rankInner n F G = rankInner n F G' := by
  simpa using congrArg (rankInner n F ·) h

/-- `∂_{d, f|_m} F` equals `∂_{d, f} F` if `d = m` and `0` otherwise. -/
@[simp]
theorem mulAdjoint_rankPart_left (d m : ℕ) (f F : HallAlgebra k) :
    mulAdjoint d (rankPart m f) F = if d = m then mulAdjoint d f F else 0 := by
  ext a
  split_ifs with h <;> simp [h]

/-- In rank `0` the inner product is the product of the values at the class of size `0`. -/
theorem rankInner_zero (F H : HallAlgebra k) {o : SimilarityClass k} (ho : o.dim = 0) :
    rankInner 0 F H = conj (F o) * H o := by
  have h_class (g : GL (Fin 0) k) : ofEnd (g : Matrix (Fin 0) (Fin 0) k).mulVecLin = o :=
    eq_of_dim_eq_zero (by simp) ho
  simp [rankInner, h_class]

/-- **Adjunction.** If `f` vanishes off the classes of size `d`, then
`⟨f ∗ A′, A⟩_{d+n} = ⟨A′, ∂_{d,f} A⟩_n`. -/
theorem rankInner_mul_eq_rankInner_mulAdjoint {d : ℕ} (n : ℕ) {f : HallAlgebra k}
    (hf : ∀ c : SimilarityClass k, c.dim ≠ d → f c = 0) (A' A : HallAlgebra k) :
    rankInner (d + n) (f * A') A = rankInner n A' (mulAdjoint d f A) := by
  -- Only the pair of sizes `(n, d)` survives, as `f` vanishes off size `d`.
  rw [mul_comm, rankInner_mul_eq_sum_mulAdjoint,
    Finset.sum_eq_single (n, d) (fun pq hpq hne ↦ ?_) (by simp [add_comm])]
  obtain ⟨p, q⟩ := pq
  have hq : q ≠ d := by
    rintro rfl
    exact hne (Prod.ext (by simp at hpq; omega) rfl)
  exact rankInner_eq_zero_of_right _ fun a _ ↦
    rankInner_eq_zero_of_left (fun c hc ↦ hf c (hc ▸ hq)) _

/-- If `H` vanishes on the classes of all invertible `n × n` matrices other than `1`, then
`⟨F, H⟩_n` is `|GL_n(k)|⁻¹ · conj (F(1_n)) · H(1_n)`. -/
theorem rankInner_eq_of_support_one {n : ℕ} (F : HallAlgebra k) {H : HallAlgebra k}
    (hH : ∀ g : GL (Fin n) k, g ≠ 1 →
      H (ofEnd (Matrix.toLin' (g : Matrix (Fin n) (Fin n) k))) = 0) :
    rankInner n F H =
      (Nat.card (GL (Fin n) k) : ℂ)⁻¹ *
        (conj (F (ofEnd (1 : Module.End k (Fin n → k)))) *
          H (ofEnd (1 : Module.End k (Fin n → k)))) := by
  rw [rankInner_def, Finset.expect_eq_single_of_mem (1 : GL (Fin n) k) (Finset.mem_univ _)
    (fun g _ hg ↦ by rw [hH g hg, mul_zero])]
  simp [NNRat.smul_def, Nat.card_eq_fintype_card]

/-- If `H` vanishes on all non-identity classes, then `∂_{d, f} H` at an invertible `m × m` matrix
`a` vanishes for `a ≠ 1`, and at `a = 1` equals
`|GL_d(k)|⁻¹ · conj (f(1_d)) · (|k| ^ (d * m))⁻¹ · H(1_{m + d})`. -/
theorem mulAdjoint_ofEnd_eq_of_support_one {d m : ℕ} (f : HallAlgebra k) {H : HallAlgebra k}
    (hH : ∀ c : SimilarityClass k, c.rep ≠ 1 → H c = 0)
    (a : GL (Fin m) k) :
    mulAdjoint d f H (ofEnd (Matrix.toLin' (a : Matrix (Fin m) (Fin m) k))) =
      if a = 1 then
        (Nat.card (GL (Fin d) k) : ℂ)⁻¹ *
          (conj (f (ofEnd (1 : Module.End k (Fin d → k)))) *
            (((Nat.card k : ℂ) ^ (d * m))⁻¹ *
              H (ofEnd (1 : Module.End k (Fin (m + d) → k)))))
      else 0 := by
  classical
  have : Finite ((Fin d → k) →ₗ[k] Fin m → k) := Module.finite_of_finite k
  have : Fintype ((Fin d → k) →ₗ[k] Fin m → k) := Fintype.ofFinite _
  have hbt (b : GL (Fin d) k) (x : (Fin d → k) →ₗ[k] Fin m → k) :
      blockTriangular (Matrix.toLin' (a : Matrix (Fin m) (Fin m) k))
        (Matrix.toLin' (b : Matrix (Fin d) (Fin d) k)) x = 1 ↔ a = 1 ∧ b = 1 ∧ x = 0 := by
    rw [Module.End.blockTriangular_eq_one_iff, Matrix.toLin'_coe_eq_one_iff,
      Matrix.toLin'_coe_eq_one_iff]
  have h_blk (b : GL (Fin d) k) :
      blockAverage H (ofEnd (Matrix.toLin' (a : Matrix (Fin m) (Fin m) k)))
        (ofEnd (Matrix.toLin' (b : Matrix (Fin d) (Fin d) k))) =
        if a = 1 ∧ b = 1 then
          ((Nat.card k : ℂ) ^ (d * m))⁻¹ * H (ofEnd (1 : Module.End k (Fin (m + d) → k)))
        else 0 := by
    rw [blockAverage_ofEnd,
      Finset.expect_eq_single_of_mem (0 : (Fin d → k) →ₗ[k] Fin m → k) (Finset.mem_univ _)
        (fun x _ hx ↦ hH _ (by rw [ne_eq, rep_ofEnd_eq_one_iff, hbt]; simp [hx]))]
    by_cases hab : a = 1 ∧ b = 1
    · rcases hab with ⟨rfl, rfl⟩
      have hcard : Fintype.card ((Fin d → k) →ₗ[k] Fin m → k) = Nat.card k ^ (d * m) := by
        rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := k)]
        simp [finrank_linearMap]
      rw [(hbt 1 0).mpr ⟨rfl, rfl, rfl⟩, ofEnd_one_eq_ofEnd_one (V' := Fin (m + d) → k) (by simp)]
      simp [NNRat.smul_def, hcard]
    · rw [ite_eq_right (fun h ↦ (hab h).elim),
        hH _ (by rw [ne_eq, rep_ofEnd_eq_one_iff, hbt]; simp [hab]), smul_zero]
  by_cases ha : a = 1
  · subst ha
    rw [ite_eq_left rfl, mulAdjoint_apply,
      rankInner_eq_of_support_one f (fun b hb ↦ by rw [h_blk, ite_eq_right fun h ↦ hb h.right])]
    have h1 := h_blk 1
    simp only [Units.val_one, Matrix.toLin'_apply', Matrix.mulVecLin_one, ofEnd_id,
      and_self, ↓reduceIte] at h1
    simp only [Units.val_one, Matrix.toLin'_apply', Matrix.mulVecLin_one, ofEnd_id, h1]
  · rw [ite_eq_right ha, mulAdjoint_apply, rankInner_def]
    exact Finset.expect_eq_zero fun b _ ↦ by
      rw [h_blk, ite_eq_right fun h ↦ ha h.left, mul_zero]

variable {c : HallAlgebra k}

/-- For cuspidal `c` and `d ≠ 0`, `∂_{d,f} c` is `⟨f, c⟩_d` times the unit. -/
theorem mulAdjoint_of_isCuspidal (hc : c.IsCuspidal) {d : ℕ} (hd : d ≠ 0) (f : HallAlgebra k) :
    mulAdjoint d f c = rankInner d f c • 1 := by
  ext o
  by_cases ho : o.dim = 0
  · -- At a class of size `0` the block average of `c` is `c`.
    simp [mulAdjoint_apply, blockAverage_eq_self_of_dim_eq_zero c ho, ho]
  · -- At any other class it vanishes on blocks of size `d ≠ 0`.
    rw [mulAdjoint_apply, rankInner_eq_zero_of_right _ fun b hb ↦
      hc.blockAverage_eq_zero ho (hb ▸ hd)]
    simp [ho]

/-- For cuspidal `c` and `d ≠ 0`, the pairing with `c` in rank `d` satisfies the Leibniz rule, the
other factor being evaluated at the class `o` of size `0`. -/
theorem rankInner_mul_of_isCuspidal (hc : c.IsCuspidal) {d : ℕ} (hd : d ≠ 0)
    (F H : HallAlgebra k) {o : SimilarityClass k} (ho : o.dim = 0) :
    rankInner d c (F * H) = rankInner d c F * H o + F o * rankInner d c H := by
  -- In the expansion of `⟨F ∗ H, c⟩_d` only the sizes `(d, 0)` and `(0, d)` contribute.
  have h_sum : rankInner d (F * H) c =
      rankInner d F (mulAdjoint 0 H c) + rankInner 0 F (mulAdjoint d H c) := by
    rw [rankInner_mul_eq_sum_mulAdjoint, Finset.sum_eq_add (d, 0) (0, d) (by simp [hd]) ?_
      (by simp) (by simp)]
    rintro ⟨p, q⟩ h_mem ⟨h_ne₁, h_ne₂⟩
    have h_add : p + q = d := Finset.mem_antidiagonal.1 h_mem
    have hp : p ≠ 0 := by rintro rfl; exact h_ne₂ (by simp_all)
    have hq : q ≠ 0 := by rintro rfl; exact h_ne₁ (by simp_all)
    -- On classes of size `p ≠ 0`, `∂_{q,H} c` vanishes since `c` is cuspidal and `q ≠ 0`.
    refine rankInner_eq_zero_of_right _ fun a ha ↦ ?_
    rw [mulAdjoint_apply, rankInner_eq_zero_of_right _ fun b hb ↦
      hc.blockAverage_eq_zero (ha ▸ hp) (hb ▸ hq)]
  have h_zero_dim : mulAdjoint 0 H c = conj (H o) • c :=
    ext fun a ↦ by
      rw [mulAdjoint_apply, rankInner_zero _ _ ho, blockAverage_of_dim_eq_zero_right c ho,
        smul_apply]
  have h_d : mulAdjoint d H c o = rankInner d H c := by
    rw [mulAdjoint_apply, blockAverage_eq_self_of_dim_eq_zero c ho]
  rw [← conj_rankInner, h_sum, h_zero_dim, rankInner_zero _ _ ho, h_d]
  simp [rankInner_smul_right, conj_rankInner]
  ring

/-- **Leibniz rule.** For cuspidal `c` and `d ≠ 0`, `∂_{d,c}` is a derivation of the Hall
algebra: `∂_{d,c}(A ∗ A′) = ∂_{d,c} A ∗ A′ + A ∗ ∂_{d,c} A′`. -/
theorem mulAdjoint_mul (hc : c.IsCuspidal) {d : ℕ} (hd : d ≠ 0) (F H : HallAlgebra k) :
    mulAdjoint d c (F * H) = mulAdjoint d c F * H + F * mulAdjoint d c H := by
  refine ext_ofEnd fun _ g ↦ ?_
  have := Fintype.ofFinite g.invtSubmodule
  let o : SimilarityClass k := ofEnd (0 : Module.End k (Fin 0 → k))
  have ho : o.dim = 0 := by simp [o]
  -- By Mackey's formula both sides are sums over the `g`-invariant subspaces `W`.
  have h_mackey : blockAverage (F * H) (ofEnd g) =
      ∑ W : g.invtSubmodule, blockAverage F (ofEnd (g.invtRestrict W.prop)) *
        blockAverage H (ofEnd (g.invtQuot W.prop)) :=
    ext_ofEnd fun _ b ↦ by rw [blockAverage_mul, finsum_eq_sum_of_fintype, finset_sum_apply]
  rw [mulAdjoint_apply, h_mackey, rankInner_sum_right, add_apply, mul_ofEnd_eq_sum,
    mul_ofEnd_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun W _ ↦ ?_
  -- The term of `W` is the Leibniz rule for the block averages at `g|_W` and `g|_{V/W}`.
  rw [rankInner_mul_of_isCuspidal hc hd _ _ ho, mulAdjoint_apply, mulAdjoint_apply,
    blockAverage_of_dim_eq_zero_right _ ho, blockAverage_of_dim_eq_zero_right _ ho]

/-- The multiplication adjoint `∂_{d, f}` scales the unit `1` by `⟨f, 1⟩_d`.
Adapted from grh-lean (`src/Lib/LocalGL/Green/TauFunctions.lean`, Apache 2.0, Copyright 2026
Anthropic PBC). -/
theorem mulAdjoint_one (d : ℕ) (f : HallAlgebra k) :
    mulAdjoint d f 1 = rankInner d f 1 • 1 := by
  ext a
  have hba : blockAverage (1 : HallAlgebra k) a = (1 : HallAlgebra k) a • 1 :=
    ext fun b ↦ by simp [blockAverage_one]
  rw [mulAdjoint_apply, hba, rankInner_smul_right, smul_apply, mul_comm]

/-- For `d ≠ 0` and any `f`, the multiplication adjoint `∂_{d, f}` annihilates the unit `1`.
Adapted from grh-lean (`src/Lib/LocalGL/Green/TauFunctions.lean`, Apache 2.0, Copyright 2026
Anthropic PBC). -/
@[simp]
theorem mulAdjoint_one_of_ne_zero {d : ℕ} (hd : d ≠ 0) (f : HallAlgebra k) :
    mulAdjoint d f 1 = 0 := by
  rw [mulAdjoint_one, one_eq_rankPart]
  simp [hd]

/-- The multiplication adjoint `∂_{d, f}` scales the constant function `𝟙` by `⟨f, 𝟙⟩_d`.
Adapted from grh-lean (`src/Lib/LocalGL/Green/LabelCharacters.lean`, Apache 2.0, Copyright 2026
Anthropic PBC). -/
theorem mulAdjoint_constOne (d : ℕ) (f : HallAlgebra k) :
    mulAdjoint d f constOne = rankInner d f constOne • constOne := by
  ext a
  simp [blockAverage_constOne]

/-- `∂_{d, f} 𝟙 = 0` iff `⟨f, 𝟙⟩_d = 0`.
Adapted from grh-lean (`src/Lib/LocalGL/Green/LabelCharacters.lean`, Apache 2.0, Copyright 2026
Anthropic PBC). -/
@[simp]
theorem mulAdjoint_constOne_eq_zero_iff (d : ℕ) (f : HallAlgebra k) :
    mulAdjoint d f constOne = 0 ↔ rankInner d f constOne = 0 := by
  rw [mulAdjoint_constOne, smul_eq_zero_iff_left constOne_ne_zero]

/-- For `c` whose rank-`d` part is cuspidal and `d ≠ 0`, `mulAdjoint d c` bundled as a
`ℂ`-derivation of `HallAlgebra k`. To apply the finite-product Leibniz rule
`Derivation.leibniz_prod` to this derivation, import `TauCeti.RingTheory.Derivation.Basic`.
Adapted from grh-lean (`src/Lib/LocalGL/Green/TauFunctions.lean`, Apache 2.0, Copyright 2026
Anthropic PBC). -/
noncomputable def mulAdjointDerivation {c : HallAlgebra k} {d : ℕ}
    (hc : (rankPart d c).IsCuspidal) (hd : d ≠ 0) :
    Derivation ℂ (HallAlgebra k) (HallAlgebra k) :=
  Derivation.mk'
    { toFun := mulAdjoint d c
      map_add' := mulAdjoint_add d c
      map_smul' := fun r F ↦ by simp [mulAdjoint_smul] }
    fun F H ↦ by
      have h : mulAdjoint d c (F * H) = mulAdjoint d c F * H + F * mulAdjoint d c H := by
        simpa using mulAdjoint_mul hc hd F H
      simp only [LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]
      rw [h, add_comm, mul_comm (mulAdjoint d c F)]

/-- Evaluating the bundled derivation `mulAdjointDerivation hc hd` at `F` gives
`mulAdjoint d c F`. -/
@[simp]
theorem mulAdjointDerivation_apply {c : HallAlgebra k} {d : ℕ}
    (hc : (rankPart d c).IsCuspidal) (hd : d ≠ 0) (F : HallAlgebra k) :
    mulAdjointDerivation hc hd F = mulAdjoint d c F := by
  rw [mulAdjointDerivation]
  simp only [Derivation.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]

/-- If `c` has cuspidal rank-`d` part (`d ≠ 0`) and `mulAdjoint d c` annihilates every factor in a
multiset `s`, then it annihilates their Hall-algebra product. -/
theorem mulAdjoint_multiset_prod_eq_zero {ι : Type*} {d : ℕ} {c : HallAlgebra k}
    (hc : (rankPart d c).IsCuspidal) (hd : d ≠ 0)
    {s : Multiset ι} {g : ι → HallAlgebra k} (hg : ∀ i ∈ s, mulAdjoint d c (g i) = 0) :
    mulAdjoint d c (s.map g).prod = 0 := by
  let D := mulAdjointDerivation hc hd
  rw [← mulAdjointDerivation_apply hc hd]
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, D.leibniz,
      ih fun i hi ↦ hg i (Multiset.mem_cons_of_mem hi), smul_zero, zero_add,
      mulAdjointDerivation_apply, hg a (Multiset.mem_cons_self a s), smul_zero]

/-- If every factor `f i` (`i ∈ s`) is cuspidal, supported in rank `d i`, and satisfies
`∂_{d i, f i} B = 0`, then right multiplication by `B` scales the rank-`r` inner product with
`∏_{i ∈ s} f i` by the rank-`0` value `B o`. -/
theorem rankInner_prod_mul_of_mulAdjoint_eq_zero {ι : Type*} {s : Multiset ι} {d : ι → ℕ}
    {f : ι → HallAlgebra k} {B : HallAlgebra k}
    (hf_cusp : ∀ i ∈ s, (f i).IsCuspidal)
    (hf_dim : ∀ i ∈ s, ∀ c : SimilarityClass k, c.dim ≠ d i → f i c = 0)
    (hB : ∀ i ∈ s, mulAdjoint (d i) (f i) B = 0) (r : ℕ) (A : HallAlgebra k)
    {o : SimilarityClass k} (ho : o.dim = 0) :
    rankInner r (s.map f).prod (A * B) = B o * rankInner r (s.map f).prod A := by
  induction s using Multiset.induction_on generalizing r A with
  | empty =>
    by_cases hr : r = 0
    · subst hr
      have h_adj := rankInner_mul_eq_sum_mulAdjoint 0 A B 1
      rw [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, rankInner_zero _ _ ho,
        rankInner_zero _ _ ho, mulAdjoint_one, smul_apply, rankInner_zero _ _ ho] at h_adj
      simp only [one_apply, ho, ↓reduceIte, mul_one] at h_adj
      have h_mul : (A * B) o = A o * B o := by simpa using congrArg conj h_adj
      simp [rankInner_zero _ _ ho, ho, h_mul, mul_comm (A o)]
    · have h1 : ∀ c : SimilarityClass k, c.dim = r → (1 : HallAlgebra k) c = 0 :=
        fun c hc ↦ by simp [one_apply, hc, hr]
      simp [rankInner_eq_zero_of_left h1]
  | cons i s ih =>
    have hi : i ∈ i ::ₘ s := Multiset.mem_cons_self i s
    have h_sub : ∀ j ∈ s, j ∈ i ::ₘ s := fun _ hj ↦ Multiset.mem_cons_of_mem hj
    simp only [Multiset.map_cons, Multiset.prod_cons]
    by_cases hdi : d i = 0
    · have h0 := congrFun (hB i hi)
      simp only [hdi, mulAdjoint_apply, rankInner_zero _ _ ho,
        blockAverage_of_dim_eq_zero_right _ ho, zero_apply, mul_eq_zero, map_eq_zero] at h0
      by_cases hfi : f i o = 0
      · have hfi_zero : f i = 0 := ext fun c ↦ by
          by_cases hc : c.dim = 0
          · rwa [eq_of_dim_eq_zero hc ho]
          · exact hf_dim i hi c (hdi ▸ hc)
        simp [hfi_zero, rankInner_eq_zero_of_left (fun _ _ ↦ zero_apply _)]
      · have hB_zero : B = 0 := ext fun c ↦ (h0 c).resolve_left hfi
        simp [hB_zero, rankInner_eq_zero_of_right _ (fun _ _ ↦ zero_apply _)]
    · rcases lt_or_ge r (d i) with hlt | hle
      · have h_zero : ∀ c : SimilarityClass k, c.dim = r → (f i * (s.map f).prod) c = 0 :=
          fun c hc ↦ mul_apply_eq_zero_of_dim_lt (m := d i) (n := 0)
            (fun x hx ↦ hf_dim i hi x hx.ne) (fun _ hx ↦ (Nat.not_lt_zero _ hx).elim) c (by omega)
        simp [rankInner_eq_zero_of_left h_zero]
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hle
        rw [rankInner_mul_eq_rankInner_mulAdjoint m (hf_dim i hi),
          rankInner_mul_eq_rankInner_mulAdjoint m (hf_dim i hi),
          mulAdjoint_mul (hf_cusp i hi) hdi, hB i hi, mul_zero, add_zero]
        exact ih (fun j hj ↦ hf_cusp j (h_sub j hj)) (fun j hj ↦ hf_dim j (h_sub j hj))
          (fun j hj ↦ hB j (h_sub j hj)) m (mulAdjoint (d i) (f i) A)

/-- If every factor `f i` (`i ∈ s`) is cuspidal, supported in rank `d i`, and orthogonal to `𝟙`,
then pairing with `∏_{i ∈ s} f i` is invariant under right multiplication by `𝟙`. -/
theorem rankInner_prod_mul_constOne {ι : Type*} {s : Multiset ι} {d : ι → ℕ}
    {f : ι → HallAlgebra k} (hf_cusp : ∀ i ∈ s, (f i).IsCuspidal)
    (hf_dim : ∀ i ∈ s, ∀ c : SimilarityClass k, c.dim ≠ d i → f i c = 0)
    (h_orth : ∀ i ∈ s, rankInner (d i) (f i) constOne = 0) (r : ℕ) (A : HallAlgebra k) :
    rankInner r (s.map f).prod (A * constOne) = rankInner r (s.map f).prod A := by
  let o : SimilarityClass k := ofEnd (0 : Module.End k (Fin 0 → k))
  simpa [constOne_apply] using rankInner_prod_mul_of_mulAdjoint_eq_zero hf_cusp hf_dim
    (fun i hi ↦ (mulAdjoint_constOne_eq_zero_iff (d i) (f i)).mpr (h_orth i hi)) r A
    (by simp [o] : o.dim = 0)

/-- If every factor `f i` (`i ∈ s`) is cuspidal, supported in rank `d i`, and orthogonal to `𝟙`,
then pairing with `∏_{i ∈ s} f i` is invariant under right multiplication by `μ = moebius`. -/
theorem rankInner_prod_mul_moebius {ι : Type*} {s : Multiset ι} {d : ι → ℕ}
    {f : ι → HallAlgebra k} (hf_cusp : ∀ i ∈ s, (f i).IsCuspidal)
    (hf_dim : ∀ i ∈ s, ∀ c : SimilarityClass k, c.dim ≠ d i → f i c = 0)
    (h_orth : ∀ i ∈ s, rankInner (d i) (f i) constOne = 0) (r : ℕ) (A : HallAlgebra k) :
    rankInner r (s.map f).prod (A * moebius) = rankInner r (s.map f).prod A := by
  rw [← rankInner_prod_mul_constOne hf_cusp hf_dim h_orth r (A * moebius), mul_assoc,
    moebius_mul_constOne, mul_one]

/-- Any Hall-algebra product `f * F` whose first factor is supported in rank `d` and orthogonal to
`𝟙` is orthogonal to `𝟙` in every rank `r`. -/
theorem rankInner_mul_constOne_eq_zero {d : ℕ} {f : HallAlgebra k}
    (hf_dim : ∀ c : SimilarityClass k, c.dim ≠ d → f c = 0)
    (h_orth : rankInner d f constOne = 0) (F : HallAlgebra k) (r : ℕ) :
    rankInner r (f * F) constOne = 0 := by
  rcases lt_or_ge r d with hlt | hle
  · exact rankInner_eq_zero_of_left (fun c hc ↦ mul_apply_eq_zero_of_dim_lt (m := d) (n := 0)
      (fun x hx ↦ hf_dim x hx.ne) (fun _ hx ↦ (Nat.not_lt_zero _ hx).elim) c (by omega)) _
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [rankInner_mul_eq_rankInner_mulAdjoint m hf_dim,
      (mulAdjoint_constOne_eq_zero_iff d f).mpr h_orth]
    exact rankInner_eq_zero_of_right _ fun _ _ ↦ zero_apply _

end Adjunction

section IdentityEval

variable {k : Type*} [Field k] [Finite k]

/-- If `f : HallAlgebra k` vanishes off dimension `d`, then for any `F : HallAlgebra k`,
`(f * F)(1_{d+m}) · |GL_d(k)| · |GL_m(k)| · |k| ^ (d * m) = f(1_d) · F(1_m) · |GL_{d+m}(k)|`.
Adapted from grh-lean (`src/Lib/LocalGL/Green/TauFunctions.lean`, Apache 2.0, Copyright 2026
Anthropic PBC). -/
theorem mul_ofEnd_one_mul_natCard_GL {d : ℕ} {f : HallAlgebra k}
    (hf : ∀ c : SimilarityClass k, c.dim ≠ d → f c = 0) (m : ℕ) (F : HallAlgebra k) :
    (f * F) (ofEnd (1 : Module.End k (Fin (d + m) → k))) *
        (Nat.card (GL (Fin d) k) * Nat.card (GL (Fin m) k) * (Nat.card k : ℂ) ^ (d * m)) =
      f (ofEnd (1 : Module.End k (Fin d → k))) * F (ofEnd (1 : Module.End k (Fin m → k))) *
        Nat.card (GL (Fin (d + m)) k) := by
  classical
  have : Fintype k := Fintype.ofFinite k
  let δ : HallAlgebra k := fun c ↦ if c.rep = 1 then 1 else 0
  have hδ : ∀ c : SimilarityClass k, c.rep ≠ 1 → δ c = 0 := fun c hc ↦ ite_eq_right hc
  have hδ_one (n : ℕ) : δ (ofEnd (1 : Module.End k (Fin n → k))) = 1 := by
    simp [δ, rep_ofEnd_eq_one_iff]
  have hδ_ne (g : GL (Fin (d + m)) k) (hg : g ≠ 1) :
      δ (ofEnd (Matrix.toLin' (g : Matrix (Fin (d + m)) (Fin (d + m)) k))) = 0 :=
    hδ _ (rep_ofEnd_eq_one_iff.not.2 (Matrix.toLin'_coe_eq_one_iff.not.2 hg))
  have h_adj := rankInner_mul_eq_rankInner_mulAdjoint m hf F δ
  rw [rankInner_eq_of_support_one (f * F) hδ_ne,
    rankInner_eq_of_support_one F fun a ha ↦ by
      rw [mulAdjoint_ofEnd_eq_of_support_one f hδ a, ite_eq_right ha]] at h_adj
  have h_ma := mulAdjoint_ofEnd_eq_of_support_one (d := d) f hδ (1 : GL (Fin m) k)
  simp only [Units.val_one, Matrix.toLin'_apply', Matrix.mulVecLin_one, ofEnd_id,
    ↓reduceIte, hδ_one, mul_one] at h_ma
  rw [hδ_one, mul_one, h_ma] at h_adj
  have h_eq := congrArg conj h_adj
  simp only [map_mul, map_inv₀, map_pow, Complex.conj_natCast, RingHomCompTriple.comp_apply,
    RingHom.id_apply] at h_eq
  field_simp [Nat.cast_ne_zero.mpr (Nat.card_pos (α := GL (Fin (d + m)) k)).ne',
    Nat.cast_ne_zero.mpr (Nat.card_pos (α := GL (Fin d) k)).ne',
    Nat.cast_ne_zero.mpr (Nat.card_pos (α := GL (Fin m) k)).ne',
    Nat.cast_ne_zero.mpr (Nat.card_pos (α := k)).ne'] at h_eq
  linear_combination h_eq

end IdentityEval

end TauCeti.HallAlgebra

