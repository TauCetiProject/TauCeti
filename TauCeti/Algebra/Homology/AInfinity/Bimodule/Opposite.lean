/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Bimodule.Ungraded
public import TauCeti.Algebra.Homology.AInfinity.Module.Right.Opposite
import TauCeti.LinearAlgebra.Multilinear.Family

/-!
# The opposite of an ungraded `A∞` bimodule

Let `_B M_A` be an ungraded `A∞` bimodule (`TauCeti.UngradedAInfinityBimodule`), with operations
`m_{i,1,j} : B^{⊗ i} ⊗ M ⊗ A^{⊗ j} → M`. Exchanging the two sides and reversing the order of the
inputs on each side gives operations

`m^op_{j,1,i}(c₁, …, cⱼ, m, e₁, …, eᵢ) = m_{i,1,j}(unop eᵢ, …, unop e₁, m, unop cⱼ, …, unop c₁)`

with left inputs `cₗ ∈ Aᵐᵒᵖ` and right inputs `eₗ ∈ Bᵐᵒᵖ`, and these make `M` an `A∞` bimodule
`_{Aᵐᵒᵖ} M_{Bᵐᵒᵖ}` over the opposite algebras, with the differentials `op ∘ dA ∘ unop` and
`op ∘ dB ∘ unop` (`TauCeti.UngradedAInfinityBimodule.opposite`). Each kind of term of the relation
of `m^op` with `j` left and `i` right inputs is a term of the relation of `M` with `i` left and `j`
right inputs on the reversed tuples. The differential and product terms in the left inputs of
`m^op` are those in the right inputs of `M`, and conversely, by the comparisons of
`TauCeti.Algebra.Homology.AInfinity.Module.Right.Opposite` for families of multilinear maps read on
reversed inputs. The composite terms correspond by exchanging the two cut points: the term of
`m^op` cutting the left inputs after `p` and the right inputs after `q` is the term of `M` cutting
the left inputs after `i - q` and the right inputs after `j - p`
(`TauCeti.UngradedAInfinityBimodule.ungradedBimoduleComp_opposite`).

A type `AA` bimodule of bordered Floer homology is right over the algebras of both of its
boundary components. In the convention of `TauCeti.UngradedAInfinityBimodule` one of them acts on
the left through its opposite, and the box tensor product with a type `D` structure
(`TauCeti.TypeDStructure.typeAABoxModule`) pairs the right side. The opposite bimodule exchanges
the roles of the two boundary components, so that the same construction pairs the other side; this
is how both box tensor products of a type `AA` bimodule with type `D` structures are formed, and
compared, in `TauCeti.LowDimTopology.Bordered.TypeAA.Associativity`.

## Main definitions

* `TauCeti.UngradedAInfinityBimodule.opposite`: the opposite bimodule `_{Aᵐᵒᵖ} M_{Bᵐᵒᵖ}`.

## Main results

* `TauCeti.UngradedAInfinityBimodule.ungradedBimoduleComp_opposite`: the composite terms of two
  families read on exchanged, reversed inputs are the composite terms of the families.
* `TauCeti.UngradedAInfinityBimodule.opposite_act`: the operations of the opposite bimodule.
* `TauCeti.UngradedAInfinityBimodule.opposite_act_eq_zero`: the opposite bimodule has no
  operation with `j` left and `i` right inputs when `M` has none with `i` left and `j` right
  inputs, so it is bounded on one side when `M` is bounded on the other.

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

/-- Reading a tuple of an opposite algebra reversed and unopposed turns the update of the entry `k`
into the update of the entry `rev k`. -/
private theorem unop_update_rev {C : Type*} {n : ℕ} [DecidableEq (Fin n)] (c : Fin n → Cᵐᵒᵖ)
    (k : Fin n) (z : Cᵐᵒᵖ) :
    (fun l => unop (Function.update c k z (Fin.rev l))) =
      Function.update (fun l => unop (c (Fin.rev l))) (Fin.rev k) (unop z) := by
  funext l
  simp only [Function.update_apply, Fin.rev_eq_iff, apply_ite unop]

/-- Two applications of a family of maps multilinear in two tuples agree when the lengths agree
and the entries agree along `Fin.cast`. -/
private theorem bimoduleFamily_congr {C D V : Type*} [AddCommGroup C] [Module R C] [AddCommGroup D]
    [Module R D] [AddCommGroup V] [Module R V]
    (φ : (i j : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => C)
      (MultilinearMap (RingHom.id R) (fun _ : Fin j => D) V))
    {i i' j j' : ℕ} (hi : i = i') (hj : j = j') {c : Fin i → C} {c' : Fin i' → C} {e : Fin j → D}
    {e' : Fin j' → D} (hc : ∀ l, c l = c' (Fin.cast hi l)) (he : ∀ l, e l = e' (Fin.cast hj l)) :
    φ i j c e = φ i' j' c' e' := by
  subst hi hj
  exact congrArg₂ (fun c e => φ i j c e) (funext hc) (funext he)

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
theorem ungradedBimoduleComp_opposite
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
  refine (LinearMap.congr_fun (bimoduleFamily_congr φ (by simp) (by simp; omega)
    (fun l => ?_) (fun l => ?_)) _).trans (congrArg _ (LinearMap.congr_fun
      (bimoduleFamily_congr ψ (by simp; omega) (by simp) (fun l => ?_)
        (fun l => ?_)) m))
  · exact congrArg (fun k => unop (e k)) (Fin.ext (by simp; omega))
  · exact congrArg (fun k => unop (c k)) (Fin.ext (by simp; omega))
  · exact congrArg (fun k => unop (e k)) (Fin.ext (by simp; omega))
  · exact congrArg (fun k => unop (c k)) (Fin.ext (by simp; omega))

end Comp

variable {dB : B →ₗ[R] B} {dA : A →ₗ[R] A} (Mm : UngradedAInfinityBimodule dB dA M)

/-- The relations of operations read from those of `M` on exchanged, reversed inputs: each term of
the relation with `j` left and `i` right inputs is a term of the relation of `M` with `i` left and
`j` right inputs, the terms in the left inputs becoming those in the right inputs and conversely. -/
private theorem stasheff_of_act_eq
    (act : (j i : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin j => Aᵐᵒᵖ)
      (MultilinearMap (RingHom.id R) (fun _ : Fin i => Bᵐᵒᵖ) (M →ₗ[R] M)))
    (hact : ∀ j i c e, act j i c e =
      Mm.act i j (fun l => unop (e (Fin.rev l))) (fun l => unop (c (Fin.rev l))))
    (j i : ℕ) (c : Fin j → Aᵐᵒᵖ) (e : Fin i → Bᵐᵒᵖ) (m : M) :
    ungradedBimoduleComp act act j i c e m +
        ungradedStasheffDiff (ungradedBimoduleLeftFamily act i e)
          ((opLinearEquiv R).conj dA) j c m +
        ungradedStasheffMul (ungradedBimoduleLeftFamily act i e) j c m +
        ungradedStasheffDiff (fun n => act j n c) ((opLinearEquiv R).conj dB) i e m +
        ungradedStasheffMul (fun n => act j n c) i e m = 0 := by
  set b : Fin i → B := fun l => unop (e (Fin.rev l))
  set a : Fin j → A := fun l => unop (c (Fin.rev l))
  have hleft (n : ℕ) (c' : Fin n → Aᵐᵒᵖ) : ungradedBimoduleLeftFamily act i e n c' =
      Mm.act i n b fun l => unop (c' (Fin.rev l)) := by
    rw [ungradedBimoduleLeftFamily_apply, hact]
  have hright (n : ℕ) (e' : Fin n → Bᵐᵒᵖ) : act j n c e' =
      ungradedBimoduleLeftFamily Mm.act j a n fun l => unop (e' (Fin.rev l)) := by
    rw [ungradedBimoduleLeftFamily_apply, hact]
  rw [ungradedBimoduleComp_opposite Mm.act act hact Mm.act act hact,
    ungradedStasheffDiff_op _ _ hleft, ungradedStasheffMul_op _ _ hleft,
    ungradedStasheffDiff_op _ _ hright, ungradedStasheffMul_op _ _ hright]
  convert Mm.stasheff i j b a m using 1
  abel

/-- **The opposite bimodule.** An ungraded `A∞` bimodule `_B M_A` is an ungraded `A∞` bimodule
`_{Aᵐᵒᵖ} M_{Bᵐᵒᵖ}`, with the differentials `op ∘ dA ∘ unop` and `op ∘ dB ∘ unop`, through the
operations
`m^op_{j,1,i}(c₁, …, cⱼ, m, e₁, …, eᵢ) = m_{i,1,j}(unop eᵢ, …, unop e₁, m, unop cⱼ, …, unop c₁)`:
the two sides are exchanged and the inputs on each side reversed. -/
noncomputable def opposite :
    UngradedAInfinityBimodule ((opLinearEquiv R).conj dA) ((opLinearEquiv R).conj dB) M where
  act j i :=
    { toFun c :=
        { toFun e := Mm.act i j (fun l => unop (e (Fin.rev l))) (fun l => unop (c (Fin.rev l)))
          map_update_add' e k x y := by
            simp only [unop_update_rev, unop_add, MultilinearMap.map_update_add,
              add_apply]
          map_update_smul' e k r x := by
            simp only [unop_update_rev, unop_smul, MultilinearMap.map_update_smul,
              smul_apply] }
      map_update_add' c k x y := by
        ext e
        simp only [unop_update_rev, unop_add, MultilinearMap.map_update_add,
          MultilinearMap.coe_mk, add_apply]
      map_update_smul' c k r x := by
        ext e
        simp only [unop_update_rev, unop_smul, MultilinearMap.map_update_smul,
          MultilinearMap.coe_mk, smul_apply] }
  stasheff := Mm.stasheff_of_act_eq _ fun _ _ _ _ => rfl

/-- The operation `m^op_{j,1,i}(c₁, …, cⱼ, ·, e₁, …, eᵢ)` of the opposite bimodule is the operation
`m_{i,1,j}(unop eᵢ, …, unop e₁, ·, unop cⱼ, …, unop c₁)` of `M`. -/
@[simp]
theorem opposite_act (j i : ℕ) (c : Fin j → Aᵐᵒᵖ) (e : Fin i → Bᵐᵒᵖ) :
    Mm.opposite.act j i c e =
      Mm.act i j (fun l => unop (e (Fin.rev l))) (fun l => unop (c (Fin.rev l))) :=
  (rfl)

/-- The opposite bimodule has no operation with `j` left and `i` right inputs when `M` has none
with `i` left and `j` right inputs. -/
theorem opposite_act_eq_zero {i j : ℕ} (h : Mm.act i j = 0) : Mm.opposite.act j i = 0 := by
  ext c e m
  simp [h]

end UngradedAInfinityBimodule

end TauCeti
