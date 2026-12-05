/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Bimodule.Components
public import TauCeti.Algebra.Homology.AInfinity.Bimodule.Diagonal
public import TauCeti.Algebra.Homology.AInfinity.Bimodule.Ungraded
public import TauCeti.Algebra.Homology.AInfinity.Module.Right.ForgetGrading
import TauCeti.Algebra.CharP.NegOnePow
import TauCeti.LinearAlgebra.Multilinear.Flip

/-!
# Forgetting the grading of an `A∞` bimodule in characteristic two

Tau Ceti's `A∞` bimodules (`TauCeti.AInfinityBimodule`) are `ℤ`-graded, stored as square-zero
coderivations of the cofree bar bicomodule `Tᶜ(sA) ⊗ sM ⊗ Tᶜ(sB)` with Koszul signs. Bordered
Heegaard Floer homology works instead over `𝔽₂` with algebras which carry no `ℤ`-grading, and its
type `AA` bimodules are the ungraded `A∞` bimodules `TauCeti.UngradedAInfinityBimodule`, whose
relations have no signs. This file compares the two: over a ring of characteristic two, a
`ℤ`-graded `A∞` bimodule over nonunital DG algebras `(A, dA)` and `(B, dB)` is an ungraded `A∞`
bimodule over `(A, dA)` and `(B, dB)` with the same operations
(`TauCeti.AInfinityBimodule.toUngradedAInfinityBimodule`). This is the two-sided counterpart of
`TauCeti.AInfinityRightModule.toUngradedAInfinityRightModule`.

The comparison reads the square-zero law of the bar differential on pure words. In characteristic
two every Koszul twist is the identity (`TauCeti.InternalGrading.koszulTwist_eq_id_of_charTwo`), so
the suspended operations are the unsuspended ones, and no homogeneity of the inputs is needed.

* The Taylor map composed with the coderivation it generates, on `a₁ ⋯ aᵢ ⊗ x ⊗ b₁ ⋯ bⱼ`
  (`TauCeti.AInfinityBimodule.gradedCoderiv_tmul_subword`,
  `TauCeti.AInfinityBimodule.leftTaylor_tmul_subword`), splits into the composite terms, which
  are those of the ungraded relation, and the terms in which the bar differential of `A` acts on
  the left word or the bar differential of `B` acts on the right word.
* Over a DG algebra the bar differential of a pure word replaces one letter by its differential or
  two adjacent letters by their product
  (`TauCeti.IsNonUnitalDGAlgebra.apply_coaugmentedBarDifferential_of_tprod_of_charTwo`): these are
  the differential and product terms of the ungraded relation.

The diagonal bimodule of a DG algebra forgets to the identity type `AA` bimodule
(`TauCeti.IsNonUnitalDGAlgebra.toUngradedAInfinityBimodule_toBimodule`).

## Main definitions

* `TauCeti.AInfinityBimodule.ungradedAct`: the operations `m_{i,1,j}` of an `A∞` bimodule as
  multilinear maps in the left and in the right inputs with values in the endomorphisms of the
  bimodule.
* `TauCeti.AInfinityBimodule.toUngradedAInfinityBimodule`: in characteristic two, an `A∞` bimodule
  over nonunital DG algebras as an ungraded `A∞` bimodule.

## Main results

* `TauCeti.AInfinityBimodule.toUngradedAInfinityBimodule_act`: the operations of the ungraded
  bimodule are those of the graded bimodule.
* `TauCeti.IsNonUnitalDGAlgebra.toUngradedAInfinityBimodule_toBimodule`: the diagonal bimodule of
  a DG algebra forgets to the algebra as a differential bimodule over itself.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bimodules in bordered Heegaard Floer
  homology*, Geom. Topol. **19** (2015), 525–724,
  [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), §2.2 (type `AA` bimodules over `𝔽₂`).
* B. Keller, *Introduction to A-infinity algebras and modules*, Homology Homotopy Appl. **3**
  (2001), 1–35, Sections 4–5 (`A∞` modules and bimodules and their bar constructions).
-/

public section

open Finset

namespace TauCeti

variable {R A B M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

namespace AInfinityBimodule

/-! ### The operations as multilinear maps in the algebra inputs -/

section UngradedAct

variable [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  {AA : AInfinityAlgebra R A} {BB : AInfinityAlgebra R B} (MM : AInfinityBimodule AA BB M)

/-- The operation `m_{i,1,j}` of an `A∞` bimodule, with its `i` left inputs first and its `j`
right inputs second: a multilinear map in the left inputs with values in the multilinear maps in
the right inputs with values in the linear endomorphisms of the bimodule. This is the form of the
operations of an ungraded `A∞` bimodule (`TauCeti.UngradedAInfinityBimodule`). -/
noncomputable def ungradedAct (i j : ℕ) :
    MultilinearMap (RingHom.id R) (fun _ : Fin i => A)
      (MultilinearMap (RingHom.id R) (fun _ : Fin j => B) (M →ₗ[R] M)) where
  toFun a := ((MM.m i j).flipMultilinear a).flipMultilinear
  map_update_add' a l u v := by ext b x; simp
  map_update_smul' a l c u := by ext b x; simp

@[simp]
theorem ungradedAct_apply (i j : ℕ) (a : Fin i → A) (b : Fin j → B) (x : M) :
    MM.ungradedAct i j a b x = MM.m i j x a b := by
  simp only [ungradedAct, MultilinearMap.coe_mk, LinearMap.flipMultilinear_apply_apply]

/-- In characteristic two, the Taylor map on pure words is the operation `m_{i,1,j}`: the Koszul
twists of the suspension are the identity. -/
private theorem taylor_tmul_of_tprod_of_charTwo [CharP R 2] (i j : ℕ) (a : Fin i → A) (x : M)
    (b : Fin j → B) :
    MM.taylor ((TensorWords.of R A i (PiTensorProduct.tprod R a) ⊗ₜ x) ⊗ₜ
        TensorWords.of R B j (PiTensorProduct.tprod R b)) = MM.ungradedAct i j a b x := by
  simp only [taylor_tmul_of_tprod, InternalGrading.koszulTwist_eq_id_of_charTwo,
    LinearMap.id_apply, ungradedAct_apply]

/-- In characteristic two, the operations `m_{i,1,k}` with left inputs `a`, evaluated at `x`, are
the Taylor map with left word `a` and bimodule input `x` on pure right words. -/
private theorem ungradedAct_apply_eq_taylor_of_charTwo [CharP R 2] (i : ℕ) (a : Fin i → A) (x : M)
    (k : ℕ) (b : Fin k → B) :
    MM.ungradedAct i k a b x =
      (MM.taylor ∘ₗ TensorProduct.mk R _ (TensorWords R B)
        (TensorWords.of R A i (PiTensorProduct.tprod R a) ⊗ₜ x)).compMultilinearMap
        ((TensorWords.of R B k).compMultilinearMap (PiTensorProduct.tprod R)) b := by
  simp only [← taylor_tmul_of_tprod_of_charTwo, LinearMap.compMultilinearMap_apply,
    LinearMap.comp_apply, TensorProduct.mk_apply]

end UngradedAct

end AInfinityBimodule

/- The ungraded relations (`TauCeti.UngradedAInfinityBimodule`) are stated over algebras, so from
here on the carriers are rings. -/
variable [Ring A] [Algebra R A] [Ring B] [Algebra R B]

namespace AInfinityBimodule

section UngradedComp

variable {AA : AInfinityAlgebra R A} {BB : AInfinityAlgebra R B} (MM : AInfinityBimodule AA BB M)

/-- In characteristic two, the left family of the operations `m_{k,1,j}` with right inputs `b`,
evaluated at `x`, is the Taylor map with bimodule input `x` and right word `b` on pure left
words. -/
private theorem ungradedBimoduleLeftFamily_apply_eq_taylor_of_charTwo [CharP R 2] (j : ℕ)
    (b : Fin j → B) (x : M) (k : ℕ) (a : Fin k → A) :
    ungradedBimoduleLeftFamily MM.ungradedAct j b k a x =
      (MM.taylor ∘ₗ (TensorProduct.mk R _ (TensorWords R B)).flip
          (TensorWords.of R B j (PiTensorProduct.tprod R b)) ∘ₗ
        (TensorProduct.mk R (TensorWords R A) M).flip x).compMultilinearMap
        ((TensorWords.of R A k).compMultilinearMap (PiTensorProduct.tprod R)) a := by
  simp only [ungradedBimoduleLeftFamily_apply, ← taylor_tmul_of_tprod_of_charTwo,
    LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearMap.flip_apply,
    TensorProduct.mk_apply]

/-- In characteristic two, the composite terms of the square of the bar differential on a pure word,
two operations applied in succession, are the composite terms of the ungraded relation. -/
private theorem sum_sum_taylor_tmul_taylor_subword_of_charTwo [CharP R 2] (i j : ℕ)
    (a : Fin i → A) (b : Fin j → B) (x : M) :
    ∑ q ∈ range (j + 1), ∑ p ∈ range (i + 1),
        MM.taylor ((TensorWords.subword R a 0 p ⊗ₜ
            MM.taylor ((TensorWords.subword R a p (i - p) ⊗ₜ x) ⊗ₜ
              TensorWords.subword R b 0 q)) ⊗ₜ
          TensorWords.subword R b q (j - q)) =
      ungradedBimoduleStasheffComp MM.ungradedAct i j a b x := by
  rw [ungradedBimoduleStasheffComp_def, Finset.sum_comm, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hp := p.isLt
  have hq := q.isLt
  rw [TensorWords.subword_eq_of_tprod R _ (by omega : 0 + (p : ℕ) ≤ i),
    TensorWords.subword_eq_of_tprod R _ (by omega : (p : ℕ) + (i - p) ≤ i),
    TensorWords.subword_eq_of_tprod R _ (by omega : 0 + (q : ℕ) ≤ j),
    TensorWords.subword_eq_of_tprod R _ (by omega : (q : ℕ) + (j - q) ≤ j),
    taylor_tmul_of_tprod_of_charTwo, taylor_tmul_of_tprod_of_charTwo]
  simp only [zero_add]

end UngradedComp

/-! ### The Stasheff relations in characteristic two -/

section DG

variable {𝒜 : ℤ → Submodule R A} [SetLike.GradedMul 𝒜] [DirectSum.Decomposition 𝒜]
  {dA : A →ₗ[R] A} {hA : IsNonUnitalDGAlgebra 𝒜 dA}
  {ℬ : ℤ → Submodule R B} [SetLike.GradedMul ℬ] [DirectSum.Decomposition ℬ]
  {dB : B →ₗ[R] B} {hB : IsNonUnitalDGAlgebra ℬ dB}
  (MM : AInfinityBimodule hA.toAInfinityAlgebra hB.toAInfinityAlgebra M)

/-- In characteristic two, the terms of the square of the bar differential on a pure word in which
the bar differential of `A` acts on the left word: only the empty prefix of the right word survives
the counit, and they are the differential and product terms of the ungraded relation in the left
inputs. -/
private theorem sum_taylor_counit_smul_tmul_of_charTwo [CharP R 2] (i j : ℕ) (a : ℕ → A)
    (b : Fin j → B) (x : M) :
    ∑ q ∈ range (j + 1),
        MM.taylor ((Coalgebra.counit (R := R) (TensorWords.subword R b 0 q) •
            hA.toAInfinityAlgebra.coaugmentedBarDifferential
              (TensorWords.subword R (fun l : Fin i ↦ a l) 0 i) ⊗ₜ x) ⊗ₜ
          TensorWords.subword R b q (j - q)) =
      ungradedStasheffDiff (ungradedBimoduleLeftFamily MM.ungradedAct j b) dA i
          (fun l : Fin i ↦ a l) x +
        ungradedStasheffMul (ungradedBimoduleLeftFamily MM.ungradedAct j b) i
          (fun l : Fin i ↦ a l) x := by
  -- Only the empty prefix of the right word survives the counit.
  rw [Finset.sum_range_succ', Finset.sum_eq_zero fun q _ ↦ by
    rw [TensorWords.counit_eq_counit, TensorWords.counit_subword_of_pos R _ (by omega),
      zero_smul, TensorProduct.zero_tmul, map_zero], zero_add,
    TensorWords.subword_length_zero R _ (by omega), Nat.sub_zero, TensorWords.counit_eq_counit,
    TensorWords.counit_one, one_smul, ← TensorWords.of_tprod_eq_subword,
    ← TensorWords.of_tprod_eq_subword]
  have hΦ := hA.apply_coaugmentedBarDifferential_of_tprod_of_charTwo
    (MM.taylor ∘ₗ (TensorProduct.mk R _ (TensorWords R B)).flip
      (TensorWords.of R B j (PiTensorProduct.tprod R b)) ∘ₗ
      (TensorProduct.mk R (TensorWords R A) M).flip x) i a
  simp only [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply] at hΦ
  rw [hΦ]
  congr 1
  · exact (ungradedStasheffDiff_apply_eq_of_apply_eq _ _
      (MM.ungradedBimoduleLeftFamily_apply_eq_taylor_of_charTwo j b x) _ _ _).symm
  · exact (ungradedStasheffMul_apply_eq_of_apply_eq _ _
      (MM.ungradedBimoduleLeftFamily_apply_eq_taylor_of_charTwo j b x) _ _).symm

/-- In characteristic two, the terms of the square of the bar differential on a pure word in which
the bar differential of `B` acts on the right word are the differential and product terms of the
ungraded relation in the right inputs. -/
private theorem taylor_tmul_coaugmentedBarDifferential_of_charTwo [CharP R 2] (i j : ℕ)
    (a : Fin i → A) (b : ℕ → B) (x : M) :
    MM.taylor ((TensorWords.subword R a 0 i ⊗ₜ x) ⊗ₜ
        hB.toAInfinityAlgebra.coaugmentedBarDifferential
          (TensorWords.subword R (fun l : Fin j ↦ b l) 0 j)) =
      ungradedStasheffDiff (fun n ↦ MM.ungradedAct i n a) dB j (fun l : Fin j ↦ b l) x +
        ungradedStasheffMul (fun n ↦ MM.ungradedAct i n a) j (fun l : Fin j ↦ b l) x := by
  rw [← TensorWords.of_tprod_eq_subword, ← TensorWords.of_tprod_eq_subword]
  have hΦ := hB.apply_coaugmentedBarDifferential_of_tprod_of_charTwo
    (MM.taylor ∘ₗ TensorProduct.mk R _ (TensorWords R B)
      (TensorWords.of R A i (PiTensorProduct.tprod R a) ⊗ₜ x)) j b
  simp only [LinearMap.comp_apply, TensorProduct.mk_apply] at hΦ
  rw [hΦ]
  congr 1
  · exact (ungradedStasheffDiff_apply_eq_of_apply_eq _ _
      (MM.ungradedAct_apply_eq_taylor_of_charTwo i a x) _ _ _).symm
  · exact (ungradedStasheffMul_apply_eq_of_apply_eq _ _
      (MM.ungradedAct_apply_eq_taylor_of_charTwo i a x) _ _).symm

/-- In characteristic two, the operations of an `A∞` bimodule over DG algebras satisfy the ungraded
`A∞` bimodule relation: it is the Taylor component of the square of the bar differential on a pure
word. -/
private theorem stasheff_ungradedAct [CharP R 2] (i j : ℕ) (a : Fin i → A) (b : Fin j → B)
    (x : M) :
    ungradedBimoduleStasheffComp MM.ungradedAct i j a b x +
        ungradedStasheffDiff (ungradedBimoduleLeftFamily MM.ungradedAct j b) dA i a x +
        ungradedStasheffMul (ungradedBimoduleLeftFamily MM.ungradedAct j b) i a x +
        ungradedStasheffDiff (fun n => MM.ungradedAct i n a) dB j b x +
        ungradedStasheffMul (fun n => MM.ungradedAct i n a) j b x = 0 := by
  -- Extend the tuples to families indexed by the naturals, the form taken by the bar differential
  -- of a DG algebra.
  obtain ⟨a, rfl⟩ : ∃ a' : ℕ → A, (fun l : Fin i ↦ a' l) = a :=
    ⟨fun k ↦ if hk : k < i then a ⟨k, hk⟩ else 0, funext fun l ↦ by simp⟩
  obtain ⟨b, rfl⟩ : ∃ b' : ℕ → B, (fun l : Fin j ↦ b' l) = b :=
    ⟨fun k ↦ if hk : k < j then b ⟨k, hk⟩ else 0, funext fun l ↦ by simp⟩
  have h := LinearMap.congr_fun MM.taylor_comp_gradedCoderiv
    ((TensorWords.of R A i (PiTensorProduct.tprod R fun l : Fin i ↦ a l) ⊗ₜ x) ⊗ₜ
      TensorWords.of R B j (PiTensorProduct.tprod R fun l : Fin j ↦ b l))
  rw [LinearMap.comp_apply, LinearMap.zero_apply, TensorWords.of_tprod_eq_subword,
    TensorWords.of_tprod_eq_subword, gradedCoderiv_tmul_subword] at h
  simp only [InternalGrading.twistedTuple_eq_self_of_charTwo,
    InternalGrading.koszulTwist_eq_id_of_charTwo, LinearMap.id_apply, leftTaylor_tmul_subword,
    TensorProduct.add_tmul, TensorProduct.sum_tmul, map_add, map_sum, Finset.sum_add_distrib,
    zero_add] at h
  rw [sum_sum_taylor_tmul_taylor_subword_of_charTwo, sum_taylor_counit_smul_tmul_of_charTwo,
    taylor_tmul_coaugmentedBarDifferential_of_charTwo] at h
  rw [← h]
  abel

/-! ### The ungraded bimodule -/

/-- **Forgetting the grading of an `A∞` bimodule in characteristic two.** Over a ring of
characteristic two, a `ℤ`-graded `A∞` bimodule over nonunital DG algebras `(A, dA)` on the left and
`(B, dB)` on the right is an ungraded `A∞` bimodule over `(A, dA)` and `(B, dB)` with the same
operations: `m_{i,1,j}(a₁, …, aᵢ, x, b₁, …, bⱼ)` is `MM.m i j x a b`
(`TauCeti.AInfinityBimodule.toUngradedAInfinityBimodule_act`). Its relations are the components of
the square-zero law of the bimodule bar differential: in characteristic two the Koszul twists of
the suspension are the identity, so on pure words the Taylor map is the operation `m_{i,1,j}`, and
the bar differentials of the DG algebras replace a letter by its differential or two adjacent
letters by their product. No homogeneity is needed. -/
noncomputable def toUngradedAInfinityBimodule [CharP R 2] : UngradedAInfinityBimodule dA dB M where
  act := MM.ungradedAct
  stasheff := MM.stasheff_ungradedAct

/-- The operation `m_{i,1,j}` of the ungraded bimodule is the operation `m_{i,1,j}` of the graded
bimodule. -/
@[simp]
theorem toUngradedAInfinityBimodule_act [CharP R 2] (i j : ℕ) (a : Fin i → A) (b : Fin j → B)
    (x : M) : MM.toUngradedAInfinityBimodule.act i j a b x = MM.m i j x a b :=
  MM.ungradedAct_apply i j a b x

end DG

end AInfinityBimodule

/-! ### The diagonal bimodule -/

namespace IsNonUnitalDGAlgebra

variable {𝒜 : ℤ → Submodule R A} [SetLike.GradedMul 𝒜] [DirectSum.Decomposition 𝒜]
  {d : A →ₗ[R] A}

/-- **The diagonal bimodule of a DG algebra forgets to the identity type `AA` bimodule.** In
characteristic two, the ungraded bimodule of the diagonal `A∞` bimodule of a nonunital DG algebra
`(A, d)` is `A` with `m_{0,1,0} = d`, `m_{1,1,0}(a, x) = a * x`, `m_{0,1,1}(x, b) = x * b` and no
other operations: the differential bimodule of the ungraded DG algebra `(A, d)` over itself. -/
theorem toUngradedAInfinityBimodule_toBimodule [CharP R 2] (h : IsNonUnitalDGAlgebra 𝒜 d) :
    h.toAInfinityAlgebra.toBimodule.toUngradedAInfinityBimodule =
      h.isUngradedDGAlgebra.toUngradedAInfinityBimodule := by
  ext i j a b x
  rw [AInfinityBimodule.toUngradedAInfinityBimodule_act, ← AInfinityBimodule.ungradedAct_apply,
    ← AInfinityBimodule.taylor_tmul_of_tprod_of_charTwo,
    AInfinityAlgebra.toBimodule_taylor_of_tprod, AInfinityAlgebra.taylor_of_tprod]
  simp only [InternalGrading.koszulTwist_eq_id_of_charTwo, LinearMap.id_apply]
  match i, j with
  | 0, 0 =>
    rw [toAInfinityAlgebra_m_one_apply,
      IsUngradedDGRightModule.toUngradedAInfinityBimodule_act_zero_zero]
    simp only [Fin.append_left_nil a _ rfl, Fin.cast_refl, Function.comp_apply, id_eq,
      Fin.cons_zero]
  | 1, 0 =>
    rw [toAInfinityAlgebra_m_two_apply,
      IsUngradedDGRightModule.toUngradedAInfinityBimodule_act_one_zero, smul_eq_mul]
    simp only [Fin.append_left_eq_cons a, Fin.cast_refl, Function.comp_apply, id_eq,
      Fin.cons_zero, Fin.cons_one]
  | 0, 1 =>
    rw [toAInfinityAlgebra_m_two_apply,
      IsUngradedDGRightModule.toUngradedAInfinityBimodule_act_zero_one,
      op_smul_eq_mul]
    simp only [Fin.append_left_nil a _ rfl, Fin.cast_refl, Function.comp_apply, id_eq,
      Fin.cons_zero, Fin.cons_one]
  | i + 2, j =>
    rw [toAInfinityAlgebra_m_of_three_le h (by omega),
      IsUngradedDGRightModule.toUngradedAInfinityBimodule_act_add_two]
    simp only [_root_.zero_apply, LinearMap.zero_apply]
  | 1, j + 1 =>
    rw [toAInfinityAlgebra_m_of_three_le h (by omega),
      IsUngradedDGRightModule.toUngradedAInfinityBimodule_act_one_add_one]
    simp only [_root_.zero_apply, LinearMap.zero_apply]
  | 0, j + 2 =>
    rw [toAInfinityAlgebra_m_of_three_le h (by omega),
      IsUngradedDGRightModule.toUngradedAInfinityBimodule_act_zero_add_two]
    simp only [_root_.zero_apply, LinearMap.zero_apply]

end IsNonUnitalDGAlgebra

end TauCeti
