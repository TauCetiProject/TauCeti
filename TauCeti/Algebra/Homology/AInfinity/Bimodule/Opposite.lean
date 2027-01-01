/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Bimodule.Ungraded
public import TauCeti.Algebra.Homology.AInfinity.Module.Right.Opposite
import TauCeti.Data.Fin.Rev
import TauCeti.LinearAlgebra.Multilinear.Family

/-!
# The opposite of an ungraded `A∞` bimodule

Let `_B M_A` be an ungraded `A∞` bimodule (`TauCeti.UngradedAInfinityBimodule`), with operations
`m_{i,1,j} : B^{⊗ i} ⊗ M ⊗ A^{⊗ j} → M`. Exchanging the two sides and reversing the order of the
inputs on each side gives operations

`m^op_{j,1,i}(c₁, …, cⱼ, m, e₁, …, eᵢ) = m_{i,1,j}(unop eᵢ, …, unop e₁, m, unop cⱼ, …, unop c₁)`

with left inputs `cₗ ∈ Aᵐᵒᵖ` and right inputs `eₗ ∈ Bᵐᵒᵖ`, and these make `M` an `A∞` bimodule
`_{Aᵐᵒᵖ} M_{Bᵐᵒᵖ}` over the opposite algebras, with the differentials `op ∘ dA ∘ unop` and
`op ∘ dB ∘ unop` (`TauCeti.UngradedAInfinityBimodule.op`). Each kind of term of the relation
of `m^op` with `j` left and `i` right inputs is a term of the relation of `M` with `i` left and `j`
right inputs on the reversed tuples. The differential and product terms in the left inputs of
`m^op` are those in the right inputs of `M`, and conversely, by the comparisons of
`TauCeti.Algebra.Homology.AInfinity.Module.Right.Opposite` for families of multilinear maps read on
reversed inputs. The composite terms correspond by exchanging the two cut points: the term of
`m^op` cutting the left inputs after `p` and the right inputs after `q` is the term of `M` cutting
the left inputs after `i - q` and the right inputs after `j - p`
(`TauCeti.UngradedAInfinityBimodule.ungradedBimoduleComp_op`).

A type `AA` bimodule of bordered Floer homology is right over the algebras of both of its
boundary components. In the convention of `TauCeti.UngradedAInfinityBimodule` one of them acts on
the left through its opposite, and the box tensor product with a type `D` structure
(`TauCeti.TypeDStructure.typeAABoxModule`) pairs the right side. The opposite bimodule exchanges
the roles of the two boundary components, so that the same construction pairs the other side; this
is how both box tensor products of a type `AA` bimodule with type `D` structures are formed, and
compared, in `TauCeti.LowDimTopology.Bordered.TypeAA.Associativity`.

## Main definitions

* `TauCeti.UngradedAInfinityBimodule.opFamily`: a family of maps with left and right inputs, read
  on exchanged, reversed, unopposed inputs.
* `TauCeti.UngradedAInfinityBimodule.op`: the opposite bimodule `_{Aᵐᵒᵖ} M_{Bᵐᵒᵖ}`.

## Main results

* `TauCeti.UngradedAInfinityBimodule.ungradedBimoduleComp_op`: the composite terms of two
  families read on exchanged, reversed inputs are the composite terms of the families.
* `TauCeti.UngradedAInfinityBimodule.ungradedStasheffDiff_add_ungradedStasheffMul_op`: the
  differential and product terms of a family read on exchanged, reversed inputs.
* `TauCeti.UngradedAInfinityBimodule.op_act`: the operations of the opposite bimodule.
* `TauCeti.UngradedAInfinityBimodule.op_act_eq_zero`: the opposite bimodule has no
  operation with `j` left and `i` right inputs when `M` has none with `i` left and `j` right
  inputs, so it is bounded on one side when `M` is bounded on the other
  (`TauCeti.UngradedAInfinityBimodule.exists_op_act_eq_zero`).
* `TauCeti.UngradedAInfinityBimodule.isStrictlyUnital_op_iff`: the opposite bimodule is strictly
  unital exactly when `M` is.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bimodules in bordered Heegaard Floer
  homology*, Geom. Topol. **19** (2015), 525–724,
  [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), §2.2 (type `AA` bimodules and their
  structure equations).
-/

public section

open Finset MulOpposite

namespace TauCeti

variable {R A B M : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  [AddCommGroup M] [Module R M]

namespace UngradedAInfinityBimodule

section Comp

variable {M' N : Type*} [AddCommGroup M'] [Module R M'] [AddCommGroup N] [Module R N]

/-- **The composite terms of families read on exchanged, reversed inputs.** Let `φ'` and `ψ'` be
the families `φ` and `ψ` with their two sides exchanged and read on reversed, unopposed inputs,
`φ'_{j,i}(c, e) = φ_{i,j}(unop eᵢ, …, unop e₁; unop cⱼ, …, unop c₁)`. Then the composite terms of
`φ'` after `ψ'` with `j` left and `i` right inputs are those of `φ` after `ψ` with `i` left and
`j` right inputs on the reversed tuples. The term of `φ'` cutting the left inputs after `p` and the
right inputs after `q` is the term of `φ` cutting the left inputs after `i - q` and the right
inputs after `j - p`. For `φ = ψ` the operations of a bimodule these are the composite terms of
its opposite bimodule. -/
theorem ungradedBimoduleComp_op
    (φ : (i j : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => B)
      (MultilinearMap (RingHom.id R) (fun _ : Fin j => A) (M' →ₗ[R] N)))
    (φ' : (j i : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin j => Aᵐᵒᵖ)
      (MultilinearMap (RingHom.id R) (fun _ : Fin i => Bᵐᵒᵖ) (M' →ₗ[R] N)))
    (hφ : ∀ j i c e, φ' j i c e =
      φ i j (fun l => unop (e (Fin.rev l))) (fun l => unop (c (Fin.rev l))))
    (ψ : (i j : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => B)
      (MultilinearMap (RingHom.id R) (fun _ : Fin j => A) (M →ₗ[R] M')))
    (ψ' : (j i : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin j => Aᵐᵒᵖ)
      (MultilinearMap (RingHom.id R) (fun _ : Fin i => Bᵐᵒᵖ) (M →ₗ[R] M')))
    (hψ : ∀ j i c e, ψ' j i c e =
      ψ i j (fun l => unop (e (Fin.rev l))) (fun l => unop (c (Fin.rev l))))
    (j i : ℕ) (c : Fin j → Aᵐᵒᵖ) (e : Fin i → Bᵐᵒᵖ) (m : M) :
    ungradedBimoduleComp φ' ψ' j i c e m =
      ungradedBimoduleComp φ ψ i j (fun l => unop (e (Fin.rev l)))
        (fun l => unop (c (Fin.rev l))) m := by
  rw [ungradedBimoduleComp_def, ungradedBimoduleComp_def, sum_comm]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun p => ?_
  refine Fintype.sum_equiv Fin.revPerm _ _ fun q => ?_
  have hp := p.isLt
  have hq := q.isLt
  simp only [hφ, hψ, Fin.revPerm_apply]
  refine (LinearMap.congr_fun (multilinearFamily_congr₂ φ (by simp) (by simp; omega)
    (fun l => ?_) (fun l => ?_)) _).trans (congrArg _ (LinearMap.congr_fun
      (multilinearFamily_congr₂ ψ (by simp; omega) (by simp) (fun l => ?_)
        (fun l => ?_)) m))
  · exact congrArg (fun k => unop (e k)) (Fin.ext (by simp; omega))
  · exact congrArg (fun k => unop (c k)) (Fin.ext (by simp; omega))
  · exact congrArg (fun k => unop (e k)) (Fin.ext (by simp; omega))
  · exact congrArg (fun k => unop (c k)) (Fin.ext (by simp; omega))

/-- **The differential and product terms of a family read on exchanged, reversed inputs.** For `φ'`
the family `φ` with its two sides exchanged and read on reversed, unopposed inputs, the differential
and product terms of `φ'` in its left and right inputs are those of `φ` on the reversed tuples, the
terms in the left inputs becoming those in the right inputs and conversely. -/
theorem ungradedStasheffDiff_add_ungradedStasheffMul_op
    (φ : (i j : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => B)
      (MultilinearMap (RingHom.id R) (fun _ : Fin j => A) (M →ₗ[R] N)))
    (φ' : (j i : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin j => Aᵐᵒᵖ)
      (MultilinearMap (RingHom.id R) (fun _ : Fin i => Bᵐᵒᵖ) (M →ₗ[R] N)))
    (hφ : ∀ j i c e, φ' j i c e =
      φ i j (fun l => unop (e (Fin.rev l))) (fun l => unop (c (Fin.rev l))))
    (dB : B →ₗ[R] B) (dA : A →ₗ[R] A) (j i : ℕ) (c : Fin j → Aᵐᵒᵖ) (e : Fin i → Bᵐᵒᵖ) :
    ungradedStasheffDiff (ungradedBimoduleLeftFamily φ' i e) ((opLinearEquiv R).conj dA) j c +
        ungradedStasheffMul (ungradedBimoduleLeftFamily φ' i e) j c +
        ungradedStasheffDiff (fun n => φ' j n c) ((opLinearEquiv R).conj dB) i e +
        ungradedStasheffMul (fun n => φ' j n c) i e =
      ungradedStasheffDiff (ungradedBimoduleLeftFamily φ j fun l => unop (c (Fin.rev l))) dB i
          (fun l => unop (e (Fin.rev l))) +
        ungradedStasheffMul (ungradedBimoduleLeftFamily φ j fun l => unop (c (Fin.rev l))) i
          (fun l => unop (e (Fin.rev l))) +
        ungradedStasheffDiff (fun n => φ i n fun l => unop (e (Fin.rev l))) dA j
          (fun l => unop (c (Fin.rev l))) +
        ungradedStasheffMul (fun n => φ i n fun l => unop (e (Fin.rev l))) j
          (fun l => unop (c (Fin.rev l))) := by
  have hleft (n : ℕ) (c' : Fin n → Aᵐᵒᵖ) : ungradedBimoduleLeftFamily φ' i e n c' =
      φ i n (fun l => unop (e (Fin.rev l))) fun l => unop (c' (Fin.rev l)) := by
    rw [ungradedBimoduleLeftFamily_apply, hφ]
  have hright (n : ℕ) (e' : Fin n → Bᵐᵒᵖ) : φ' j n c e' =
      ungradedBimoduleLeftFamily φ j (fun l => unop (c (Fin.rev l))) n
        fun l => unop (e' (Fin.rev l)) := by
    rw [ungradedBimoduleLeftFamily_apply, hφ]
  rw [ungradedStasheffDiff_op _ _ hleft, ungradedStasheffMul_op _ _ hleft,
    ungradedStasheffDiff_op _ _ hright, ungradedStasheffMul_op _ _ hright]
  abel

/-- A family of maps with left inputs in `B` and right inputs in `A`, **read on exchanged,
reversed, unopposed inputs**:
`opFamily φ j i (c, e) = φ i j (unop eᵢ, …, unop e₁; unop cⱼ, …, unop c₁)`, with left inputs in
`Aᵐᵒᵖ` and right inputs in `Bᵐᵒᵖ`. The operations of the opposite bimodule
(`TauCeti.UngradedAInfinityBimodule.op`) and the components of the opposites of morphisms and
homotopies have this form. -/
noncomputable def opFamily {V : Type*} [AddCommGroup V] [Module R V]
    (φ : (i j : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => B)
      (MultilinearMap (RingHom.id R) (fun _ : Fin j => A) V)) (j i : ℕ) :
    MultilinearMap (RingHom.id R) (fun _ : Fin j => Aᵐᵒᵖ)
      (MultilinearMap (RingHom.id R) (fun _ : Fin i => Bᵐᵒᵖ) V) where
  toFun c :=
    { toFun e := φ i j (fun l => unop (e (Fin.rev l))) (fun l => unop (c (Fin.rev l)))
      map_update_add' e k x y := by
        simp only [Fin.comp_update_comp_rev, unop_add, MultilinearMap.map_update_add, add_apply]
      map_update_smul' e k r x := by
        simp only [Fin.comp_update_comp_rev, unop_smul, MultilinearMap.map_update_smul,
          smul_apply] }
  map_update_add' c k x y := by
    ext e
    simp only [Fin.comp_update_comp_rev, unop_add, MultilinearMap.map_update_add,
      MultilinearMap.coe_mk, add_apply]
  map_update_smul' c k r x := by
    ext e
    simp only [Fin.comp_update_comp_rev, unop_smul, MultilinearMap.map_update_smul,
      MultilinearMap.coe_mk, smul_apply]

/-- The values of `TauCeti.UngradedAInfinityBimodule.opFamily`, as in its definition. -/
@[simp]
theorem opFamily_apply {V : Type*} [AddCommGroup V] [Module R V]
    (φ : (i j : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => B)
      (MultilinearMap (RingHom.id R) (fun _ : Fin j => A) V)) (j i : ℕ) (c : Fin j → Aᵐᵒᵖ)
    (e : Fin i → Bᵐᵒᵖ) :
    opFamily φ j i c e =
      φ i j (fun l => unop (e (Fin.rev l))) (fun l => unop (c (Fin.rev l))) :=
  (rfl)

end Comp

variable {dB : B →ₗ[R] B} {dA : A →ₗ[R] A} (Mm : UngradedAInfinityBimodule dB dA M)

/-- **The opposite bimodule.** An ungraded `A∞` bimodule `_B M_A` is an ungraded `A∞` bimodule
`_{Aᵐᵒᵖ} M_{Bᵐᵒᵖ}`, with the differentials `op ∘ dA ∘ unop` and `op ∘ dB ∘ unop`, through the
operations
`m^op_{j,1,i}(c₁, …, cⱼ, m, e₁, …, eᵢ) = m_{i,1,j}(unop eᵢ, …, unop e₁, m, unop cⱼ, …, unop c₁)`:
the two sides are exchanged and the inputs on each side reversed. -/
noncomputable def op :
    UngradedAInfinityBimodule ((opLinearEquiv R).conj dA) ((opLinearEquiv R).conj dB) M where
  act := opFamily Mm.act
  stasheff j i c e m := by
    have h := LinearMap.congr_fun (ungradedStasheffDiff_add_ungradedStasheffMul_op Mm.act _
      (opFamily_apply Mm.act) dB dA j i c e) m
    simp only [LinearMap.add_apply] at h
    rw [ungradedBimoduleComp_op Mm.act _ (opFamily_apply Mm.act) Mm.act _ (opFamily_apply Mm.act)]
    simp only [add_assoc] at h ⊢
    rw [h]
    simpa only [add_assoc] using Mm.stasheff i j _ _ m

/-- The operation `m^op_{j,1,i}(c₁, …, cⱼ, ·, e₁, …, eᵢ)` of the opposite bimodule is the operation
`m_{i,1,j}(unop eᵢ, …, unop e₁, ·, unop cⱼ, …, unop c₁)` of `M`. -/
@[simp]
theorem op_act (j i : ℕ) (c : Fin j → Aᵐᵒᵖ) (e : Fin i → Bᵐᵒᵖ) :
    Mm.op.act j i c e =
      Mm.act i j (fun l => unop (e (Fin.rev l))) (fun l => unop (c (Fin.rev l))) :=
  opFamily_apply Mm.act j i c e

/-- The opposite bimodule has no operation with `j` left and `i` right inputs when `M` has none
with `i` left and `j` right inputs. -/
theorem op_act_eq_zero {i j : ℕ} (h : Mm.act i j = 0) : Mm.op.act j i = 0 := by
  ext c e m
  simp [h]

/-- If, for each number of right inputs, the operations of `M` vanish from some number of left
inputs on, then, for each number of left inputs, those of the opposite bimodule vanish from some
number of right inputs on. -/
theorem exists_op_act_eq_zero (h : ∀ j, ∃ K, ∀ n, K ≤ n → Mm.act n j = 0) (j : ℕ) :
    ∃ K, ∀ n, K ≤ n → Mm.op.act j n = 0 :=
  (h j).imp fun _ hK n hn => Mm.op_act_eq_zero (hK n hn)

/-- **Strict unitality of the opposite bimodule.** The opposite bimodule is strictly unital for
families of left units in `Aᵐᵒᵖ` and right units in `Bᵐᵒᵖ` exactly when `M` is strictly unital for
the unopposed families, with the two sides exchanged. -/
theorem isStrictlyUnital_op_iff {Mm : UngradedAInfinityBimodule dB dA M} {S T : Type*}
    {ιB : S → Bᵐᵒᵖ} {ιA : T → Aᵐᵒᵖ} :
    Mm.op.IsStrictlyUnital ιA ιB ↔
      Mm.IsStrictlyUnital (fun s => unop (ιB s)) fun t => unop (ιA t) := by
  refine ⟨fun h => (isStrictlyUnital_iff _).2 fun i j hij b a hu => ?_,
    fun h => (isStrictlyUnital_iff _).2 fun j i hij c e hu => ?_⟩
  · have hop : Mm.act i j b a =
        Mm.op.act j i (fun l => MulOpposite.op (a (Fin.rev l)))
          fun l => MulOpposite.op (b (Fin.rev l)) := by simp
    rw [hop]
    rcases hu with ⟨l, s, hl⟩ | ⟨l, t, hl⟩
    · exact h.act_eq_zero_of_right (by omega) _ (l := Fin.rev l) (t := s) (by simp [hl])
    · exact h.act_eq_zero_of_left (by omega) _ (l := Fin.rev l) (s := t) (by simp [hl])
  · rw [op_act]
    rcases hu with ⟨l, t, hl⟩ | ⟨l, s, hl⟩
    · exact h.act_eq_zero_of_right (by omega) _ (l := Fin.rev l) (t := t) (by simp [hl])
    · exact h.act_eq_zero_of_left (by omega) _ (l := Fin.rev l) (s := s) (by simp [hl])

/-- **The opposite of a strictly unital bimodule is strictly unital**, for the opposites of the
units on the right, which become units on the left, and conversely. -/
theorem IsStrictlyUnital.op {Mm : UngradedAInfinityBimodule dB dA M} {S T : Type*} {ιB : S → Bᵐᵒᵖ}
    {ιA : T → A} (h : Mm.IsStrictlyUnital (fun s => unop (ιB s)) ιA) :
    Mm.op.IsStrictlyUnital (fun t => MulOpposite.op (ιA t)) ιB :=
  isStrictlyUnital_op_iff.2 (by simpa only [unop_op] using h)

end UngradedAInfinityBimodule

end TauCeti
