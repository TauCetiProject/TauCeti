/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Module.Right.Ungraded

/-!
# Ungraded `A∞` bimodules: type `AA` bimodules

Let `(B, dB)` and `(A, dA)` be algebras with linear maps `dB` and `dA`, thought of as ungraded
differential algebras (`TauCeti.IsUngradedDGAlgebra`). An **ungraded `A∞` bimodule** `_B M_A`,
left over `B` and right over `A`, is a module `M` with operations

`m_{i,1,j} : B^{⊗ i} ⊗ M ⊗ A^{⊗ j} → M`

for all `i, j ≥ 0`, here `act i j`, multilinear in the algebra inputs and linear in the module
input, satisfying for all `b₁, …, bᵢ`, `m` and `a₁, …, aⱼ` the relation

`∑ m_{p,1,j-q}(b₁, …, b_p, m_{i-p,1,q}(b_{p+1}, …, bᵢ, m, a₁, …, a_q), a_{q+1}, …, aⱼ)`
`  + ∑_l m_{i,1,j}(…, dB b_l, …) + ∑_l m_{i-1,1,j}(…, b_l b_{l+1}, …)`
`  + ∑_l m_{i,1,j}(…, dA a_l, …) + ∑_l m_{i,1,j-1}(…, a_l a_{l+1}, …) = 0`

(`TauCeti.UngradedAInfinityBimodule`), the first sum running over `p ≤ i` and `q ≤ j`. Over a
ring of characteristic two these are the `A∞` relations of a bimodule: every Koszul sign is
`±1`, hence `1`. They are the type `AA` bimodules of bordered Heegaard Floer homology over `𝔽₂`,
such as the bimodule `CFAA` of a three-manifold with two parametrized boundary components. The
generic `A∞` bimodules of Tau Ceti (`TauCeti.AInfinityBimodule`) are `ℤ`-graded with operations of
degree `1 - i - j`, which an ungraded differential cannot carry; this file is their ungraded
analogue, whose relations agree with the `A∞` relations in characteristic two. No comparison map
from `TauCeti.AInfinityBimodule` is constructed here.

The terms of the relation that do not compose two operations are those of the relations of the
one-sided modules: with the left inputs fixed, the operations form a family of multilinear maps
in the right inputs, and with the right inputs fixed a family in the left inputs
(`TauCeti.ungradedBimoduleLeftFamily`); the differential and product terms are
`TauCeti.ungradedStasheffDiff` and `TauCeti.ungradedStasheffMul` of these families. Only the
composite terms are new (`TauCeti.ungradedBimoduleStasheffComp`).

* **Forgetting the left action.** The operations with no left input, `m_{0,1,j}`, form an `A∞`
  right module over `A` (`TauCeti.UngradedAInfinityBimodule.toRightModule`): the relations with
  `i = 0` are those of a right module
  (`TauCeti.ungradedBimoduleStasheffComp_zero_left`). In particular, forgetting the left action,
  the box tensor product of the underlying right module with a type `D` structure over `A` is
  available through `TauCeti.TypeDStructure.typeABoxDifferential`; the box tensor product of the
  bimodule itself, with its residual left action, is not constructed here.
* **Differential bimodules.** A `(B, A)`-bimodule `M` with a square-zero map `dM` satisfying the
  Leibniz rules `dM (b • m) = b • dM m + dB b • m` and `dM (m • a) = dM m • a + m • dA a` is an
  `A∞` bimodule over a ring of characteristic two, with `m_{0,1,0} = dM`, `m_{1,1,0}` and
  `m_{0,1,1}` the two actions, and all other operations zero
  (`TauCeti.IsUngradedDGRightModule.toUngradedAInfinityBimodule`). The relations with
  `i + j = 1` are the Leibniz rules, those with `i + j = 2` are associativity of the two actions
  and their commutation, and the others hold trivially. In particular an ungraded differential
  algebra is an `A∞` bimodule over itself
  (`TauCeti.IsUngradedDGAlgebra.toUngradedAInfinityBimodule`), the identity type `AA` bimodule.
  The operations with no left input are those of the differential right module
  `TauCeti.IsUngradedDGRightModule.toUngradedAInfinityRightModule`, so its right module is that
  module (`TauCeti.IsUngradedDGRightModule.toRightModule_toUngradedAInfinityBimodule`).

## Main definitions

* `TauCeti.UngradedAInfinityBimodule`: an ungraded `A∞` bimodule.
* `TauCeti.ungradedBimoduleStasheffComp`: the composite terms of its relations.
* `TauCeti.ungradedBimoduleLeftFamily`: the operations with fixed right inputs, as a family of
  multilinear maps in the left inputs.
* `TauCeti.UngradedAInfinityBimodule.toRightModule`: the underlying `A∞` right module.
* `TauCeti.IsUngradedDGRightModule.toUngradedAInfinityBimodule`: a differential bimodule as an
  `A∞` bimodule.
* `TauCeti.IsUngradedDGAlgebra.toUngradedAInfinityBimodule`: a differential algebra as an `A∞`
  bimodule over itself.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bimodules in bordered Heegaard Floer
  homology*, Geom. Topol. **19** (2015), 525–724,
  [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), §2.2 (type `AA` bimodules over `𝔽₂` and
  their structure equations).
* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bordered Heegaard Floer homology*, Mem. Amer.
  Math. Soc. **254** (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687),
  Chapter 2 (`A∞` modules over `𝔽₂`).
-/

public section

open Finset MulOpposite

namespace TauCeti

variable {R A B M : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  [AddCommGroup M] [Module R M]

/-! ### The relations -/

section Stasheff

variable (act : (i j : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => B)
  (MultilinearMap (RingHom.id R) (fun _ : Fin j => A) (M →ₗ[R] M)))

/-- The **composite terms** of the `A∞` bimodule relation with `i` left and `j` right inputs:
`∑ m_{p,1,j-q}(b₁, …, b_p, m_{i-p,1,q}(b_{p+1}, …, bᵢ, m, a₁, …, a_q), a_{q+1}, …, aⱼ)` over
`p ≤ i` and `q ≤ j`, where `act i j` is `m_{i,1,j}`. The inner operation takes the inputs next to
the module input. -/
noncomputable def ungradedBimoduleStasheffComp (i j : ℕ) (b : Fin i → B) (a : Fin j → A)
    (m : M) : M :=
  ∑ p : Fin (i + 1), ∑ q : Fin (j + 1),
    act p (j - q) (fun l => b ⟨l, by have := l.isLt; have := p.isLt; omega⟩)
      (fun l => a ⟨q + l, by have := l.isLt; omega⟩)
      (act (i - p) q (fun l => b ⟨p + l, by have := l.isLt; omega⟩)
        (fun l => a ⟨l, by have := l.isLt; have := q.isLt; omega⟩) m)

theorem ungradedBimoduleStasheffComp_def (i j : ℕ) (b : Fin i → B) (a : Fin j → A) (m : M) :
    ungradedBimoduleStasheffComp act i j b a m =
      ∑ p : Fin (i + 1), ∑ q : Fin (j + 1),
        act p (j - q) (fun l => b ⟨l, by have := l.isLt; have := p.isLt; omega⟩)
          (fun l => a ⟨q + l, by have := l.isLt; omega⟩)
          (act (i - p) q (fun l => b ⟨p + l, by have := l.isLt; omega⟩)
            (fun l => a ⟨l, by have := l.isLt; have := q.isLt; omega⟩) m) :=
  (rfl)

/-- The operations `m_{n,1,j}` with the right inputs fixed to `a`, as a family of multilinear maps
in the left inputs. The differential and product terms of the bimodule relations in the left
inputs are `TauCeti.ungradedStasheffDiff` and `TauCeti.ungradedStasheffMul` of this family. -/
noncomputable def ungradedBimoduleLeftFamily (j : ℕ) (a : Fin j → A) (n : ℕ) :
    MultilinearMap (RingHom.id R) (fun _ : Fin n => B) (M →ₗ[R] M) where
  toFun b := act n j b a
  map_update_add' b l x y := by simp
  map_update_smul' b l c x := by simp

@[simp]
theorem ungradedBimoduleLeftFamily_apply (j : ℕ) (a : Fin j → A) (n : ℕ) (b : Fin n → B) :
    ungradedBimoduleLeftFamily act j a n b = act n j b a :=
  (rfl)

/-- With no left inputs, the composite terms of the bimodule relation are those of the right-module
relation of the operations `m_{0,1,j}`. -/
theorem ungradedBimoduleStasheffComp_zero_left (j : ℕ) (b : Fin 0 → B) (a : Fin j → A) (m : M) :
    ungradedBimoduleStasheffComp act 0 j b a m =
      ungradedStasheffComp (fun n => act 0 n b) j a m := by
  rw [ungradedBimoduleStasheffComp_def, Fin.sum_univ_one, ungradedStasheffComp_def]
  -- The two sides differ only in their empty tuples of left inputs, which `congr!` identifies
  -- as elements of the subsingleton `Fin 0 → B`.
  congr!

/-- With no left inputs, the bimodule relation is the right-module relation of the operations
`m_{0,1,j}`: the differential and product terms in the left inputs are empty sums. -/
private theorem ungradedBimoduleStasheff_zero_left (dB : B →ₗ[R] B) (dA : A →ₗ[R] A) (j : ℕ)
    (b : Fin 0 → B) (a : Fin j → A) (m : M) :
    ungradedBimoduleStasheffComp act 0 j b a m +
        ungradedStasheffDiff (ungradedBimoduleLeftFamily act j a) dB 0 b m +
        ungradedStasheffMul (ungradedBimoduleLeftFamily act j a) 0 b m +
        ungradedStasheffDiff (fun n => act 0 n b) dA j a m +
        ungradedStasheffMul (fun n => act 0 n b) j a m =
      ungradedStasheffComp (fun n => act 0 n b) j a m +
        ungradedStasheffDiff (fun n => act 0 n b) dA j a m +
        ungradedStasheffMul (fun n => act 0 n b) j a m := by
  rw [ungradedBimoduleStasheffComp_zero_left, ungradedStasheffMul_zero_apply, add_zero,
    ungradedStasheffDiff_def (ungradedBimoduleLeftFamily act j a), Fin.sum_univ_zero,
    LinearMap.zero_apply, add_zero]

end Stasheff

/-- An **ungraded `A∞` bimodule** `_B M_A`, left over the algebra `B` with differential `dB` and
right over the algebra `A` with differential `dA`: a type `AA` bimodule of bordered Floer
theory. The operation `act i j` is `m_{i,1,j} : B^{⊗ i} ⊗ M ⊗ A^{⊗ j} → M`, multilinear in the
left and in the right inputs and linear in the module input. The relation with `i` left and `j`
right inputs says that the composite terms `TauCeti.ungradedBimoduleStasheffComp`, the
differential and product terms in the left inputs, and the differential and product terms in the
right inputs sum to zero. No sign appears: over a ring of characteristic two these are the `A∞`
relations, and no characteristic is imposed by the definition itself. -/
@[ext]
structure UngradedAInfinityBimodule (dB : B →ₗ[R] B) (dA : A →ₗ[R] A) (M : Type*)
    [AddCommGroup M] [Module R M] where
  /-- The operation `m_{i,1,j}`, with `i` left and `j` right inputs. -/
  act : (i j : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => B)
    (MultilinearMap (RingHom.id R) (fun _ : Fin j => A) (M →ₗ[R] M))
  /-- The `A∞` relation with `i` left and `j` right inputs. -/
  stasheff (i j : ℕ) (b : Fin i → B) (a : Fin j → A) (m : M) :
    ungradedBimoduleStasheffComp act i j b a m +
        ungradedStasheffDiff (ungradedBimoduleLeftFamily act j a) dB i b m +
        ungradedStasheffMul (ungradedBimoduleLeftFamily act j a) i b m +
        ungradedStasheffDiff (fun n => act i n b) dA j a m +
        ungradedStasheffMul (fun n => act i n b) j a m = 0

namespace UngradedAInfinityBimodule

variable {dB : B →ₗ[R] B} {dA : A →ₗ[R] A} (Mm : UngradedAInfinityBimodule dB dA M)

/-! ### Forgetting the left action -/

/-- The **underlying right module** of an `A∞` bimodule: the operations `m_{0,1,j}` with no left
input form an `A∞` right module over `A`. The relations with no left input are those of a right
module, the terms in the left inputs being empty sums. -/
noncomputable def toRightModule : UngradedAInfinityRightModule dA M where
  act n := Mm.act 0 n Fin.elim0
  stasheff n a m :=
    (ungradedBimoduleStasheff_zero_left Mm.act dB dA n Fin.elim0 a m).symm.trans
      (Mm.stasheff 0 n Fin.elim0 a m)

/-- The operations of the underlying right module are the operations with no left input. -/
@[simp]
theorem toRightModule_act (n : ℕ) (a : Fin n → A) :
    Mm.toRightModule.act n a = Mm.act 0 n Fin.elim0 a :=
  (rfl)

/-- The operation `m_{0,1,0}` squares to zero: the relation with no algebra inputs. -/
@[simp]
theorem act_zero_zero_act_zero_zero (b b' : Fin 0 → B) (a a' : Fin 0 → A) (m : M) :
    Mm.act 0 0 b a (Mm.act 0 0 b' a' m) = 0 := by
  rw [Subsingleton.elim b Fin.elim0, Subsingleton.elim b' Fin.elim0, ← Mm.toRightModule_act,
    ← Mm.toRightModule_act]
  exact Mm.toRightModule.act_zero_act_zero a a' m

/-! ### Strict units -/

section StrictUnit

variable {S T : Type*} {ιB : S → B} {ιA : T → A}

/-- An ungraded `A∞` bimodule is **strictly unital** for families `ιB` of elements of `B` and
`ιA` of elements of `A`, typically their idempotents, when every operation `m_{i,1,j}` with
`i + j ≥ 2` vanishes as soon as one of its left inputs is some `ιB s` or one of its right inputs
is some `ιA t`. The actions `m_{1,1,0}(ιB s, ·)` and `m_{0,1,1}(·, ιA t)` are not prescribed. -/
def IsStrictlyUnital (ιB : S → B) (ιA : T → A) : Prop :=
  ∀ i j, 2 ≤ i + j → ∀ (b : Fin i → B) (a : Fin j → A),
    ((∃ l s, b l = ιB s) ∨ ∃ l t, a l = ιA t) → Mm.act i j b a = 0

/-- The defining property of a strictly unital bimodule, for proving strict unitality without
unfolding the definition. -/
theorem isStrictlyUnital_iff : Mm.IsStrictlyUnital ιB ιA ↔
    ∀ i j, 2 ≤ i + j → ∀ (b : Fin i → B) (a : Fin j → A),
      ((∃ l s, b l = ιB s) ∨ ∃ l t, a l = ιA t) → Mm.act i j b a = 0 :=
  Iff.rfl

variable {Mm}

/-- A strictly unital bimodule's operations with at least two algebra inputs vanish on a unit
left input. -/
theorem IsStrictlyUnital.act_eq_zero_of_left (hMm : Mm.IsStrictlyUnital ιB ιA) {i j : ℕ}
    (hij : 2 ≤ i + j) {b : Fin i → B} (a : Fin j → A) {l : Fin i} {s : S} (hl : b l = ιB s) :
    Mm.act i j b a = 0 :=
  hMm i j hij b a (Or.inl ⟨l, s, hl⟩)

/-- A strictly unital bimodule's operations with at least two algebra inputs vanish on a unit
right input. -/
theorem IsStrictlyUnital.act_eq_zero_of_right (hMm : Mm.IsStrictlyUnital ιB ιA) {i j : ℕ}
    (hij : 2 ≤ i + j) (b : Fin i → B) {a : Fin j → A} {l : Fin j} {t : T} (hl : a l = ιA t) :
    Mm.act i j b a = 0 :=
  hMm i j hij b a (Or.inr ⟨l, t, hl⟩)

/-- The underlying right module of a strictly unital bimodule is strictly unital. In particular,
if the idempotents are cycles, the box tensor differential restricts to
`TauCeti.TypeDStructure.typeABoxTensor` (`TauCeti.TypeDStructure.typeABoxTensorDifferential`). -/
theorem IsStrictlyUnital.toRightModule (hMm : Mm.IsStrictlyUnital ιB ιA) :
    Mm.toRightModule.IsStrictlyUnital ιA := by
  refine (UngradedAInfinityRightModule.isStrictlyUnital_iff _).2 fun n hn a l t hl => ?_
  rw [Mm.toRightModule_act]
  exact hMm.act_eq_zero_of_right (by omega) _ hl

end StrictUnit

end UngradedAInfinityBimodule

/-! ### Differential bimodules as `A∞` bimodules -/

namespace IsUngradedDGRightModule

variable [Module B M] [IsScalarTower R B M] [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M]
  {dB : B →ₗ[R] B} {dA : A →ₗ[R] A} {dM : M →ₗ[R] M}

/-- The operations of a differential bimodule: the operations `m_{0,1,j}` with no left input are
those of the differential right module `toUngradedAInfinityRightModule` (`dM`, the right action,
and zero), `m_{1,1,0}` is the left action, and all other operations vanish. -/
private noncomputable def dgBimoduleAct [CharP R 2] (hM : IsUngradedDGRightModule dA dM) :
    (i j : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => B)
      (MultilinearMap (RingHom.id R) (fun _ : Fin j => A) (M →ₗ[R] M))
  | 0, j => MultilinearMap.constOfIsEmpty (RingHom.id R) _ (hM.toUngradedAInfinityRightModule.act j)
  | 1, 0 => MultilinearMap.ofSubsingleton (RingHom.id R) B _ 0
      ((MultilinearMap.constLinearEquivOfIsEmpty R (RingHom.id R) (fun _ : Fin 0 => A)
          (M →ₗ[R] M)).toLinearMap ∘ₗ
        (Algebra.lsmul R R M).toLinearMap)
  | _, _ => 0

/-- The operations `m_{0,1,j}` of a differential bimodule at an index that is not syntactically a
numeral, as needed after expanding the sums of the relations; the value comes from the right
module. -/
private theorem dgBimoduleAct_apply_of_eq_zero_zero [CharP R 2] (hM : IsUngradedDGRightModule dA dM)
    {i j : ℕ} (hi : i = 0) (hj : j = 0) (b : Fin i → B) (a : Fin j → A) (m : M) :
    dgBimoduleAct hM i j b a m = dM m := by
  subst hi hj
  exact hM.toUngradedAInfinityRightModule_act_zero a m

private theorem dgBimoduleAct_apply_of_eq_zero_one [CharP R 2] (hM : IsUngradedDGRightModule dA dM)
    {i j : ℕ} (hi : i = 0) (hj : j = 1) (b : Fin i → B) (a : Fin j → A) (m : M) :
    dgBimoduleAct hM i j b a m = op (a ⟨0, by omega⟩) • m := by
  subst hi hj
  exact hM.toUngradedAInfinityRightModule_act_one a m

private theorem dgBimoduleAct_apply_of_eq_one_zero [CharP R 2] (hM : IsUngradedDGRightModule dA dM)
    {i j : ℕ} (hi : i = 1) (hj : j = 0) (b : Fin i → B) (a : Fin j → A) (m : M) :
    dgBimoduleAct hM i j b a m = b ⟨0, by omega⟩ • m := by
  subst hi hj
  rfl

private theorem dgBimoduleAct_eq_zero_of_two_le [CharP R 2] (hM : IsUngradedDGRightModule dA dM)
    {i j : ℕ} (h : 2 ≤ i + j) : dgBimoduleAct (B := B) hM i j = 0 := by
  match i, j, h with
  | n + 2, j, _ => rfl
  | 1, n + 1, _ => rfl
  | 0, n + 2, _ =>
    ext b a m
    exact congrArg (· a m) (hM.toUngradedAInfinityRightModule_act_add_two n)

private theorem dgBimoduleAct_apply_of_two_le [CharP R 2] (hM : IsUngradedDGRightModule dA dM)
    {i j : ℕ} (h : 2 ≤ i + j) (b : Fin i → B) (a : Fin j → A) (m : M) :
    dgBimoduleAct hM i j b a m = 0 := by
  rw [dgBimoduleAct_eq_zero_of_two_le hM h]
  rfl

/-- The relations of a differential bimodule with at least three algebra inputs hold trivially:
every term involves an operation with at least two algebra inputs. -/
private theorem dgBimoduleAct_stasheff_of_three_le [CharP R 2] (hM : IsUngradedDGRightModule dA dM)
    {i j : ℕ} (hij : 3 ≤ i + j) (b : Fin i → B) (a : Fin j → A) (m : M) :
    ungradedBimoduleStasheffComp (dgBimoduleAct hM) i j b a m +
        ungradedStasheffDiff (ungradedBimoduleLeftFamily (dgBimoduleAct hM) j a) dB i b m +
        ungradedStasheffMul (ungradedBimoduleLeftFamily (dgBimoduleAct hM) j a) i b m +
        ungradedStasheffDiff (fun n => dgBimoduleAct hM i n b) dA j a m +
        ungradedStasheffMul (fun n => dgBimoduleAct hM i n b) j a m = 0 := by
  have hcomp : ungradedBimoduleStasheffComp (dgBimoduleAct hM) i j b a m = 0 :=
    sum_eq_zero fun p _ => sum_eq_zero fun q _ => by
      have := p.isLt
      have := q.isLt
      rcases le_or_gt 2 ((p : ℕ) + (j - q)) with h | h
      · exact dgBimoduleAct_apply_of_two_le hM h _ _ _
      · rw [dgBimoduleAct_apply_of_two_le hM (by omega) _ _ m, map_zero]
  have hdB : ungradedStasheffDiff (ungradedBimoduleLeftFamily (dgBimoduleAct hM) j a) dB i b m
      = 0 := by
    rw [ungradedStasheffDiff_apply]
    exact sum_eq_zero fun l _ => dgBimoduleAct_apply_of_two_le hM (by omega) _ _ _
  have hdA : ungradedStasheffDiff (fun n => dgBimoduleAct hM i n b) dA j a m = 0 := by
    rw [ungradedStasheffDiff_apply]
    exact sum_eq_zero fun l _ => dgBimoduleAct_apply_of_two_le hM (by omega) _ _ _
  have hmB : ungradedStasheffMul (ungradedBimoduleLeftFamily (dgBimoduleAct hM) j a) i b m
      = 0 := by
    cases i with
    | zero => exact ungradedStasheffMul_zero_apply _ _ _
    | succ k =>
      rw [ungradedStasheffMul_succ_apply]
      exact sum_eq_zero fun l _ => dgBimoduleAct_apply_of_two_le hM (by omega) _ _ _
  have hmA : ungradedStasheffMul (fun n => dgBimoduleAct hM i n b) j a m = 0 := by
    cases j with
    | zero => exact ungradedStasheffMul_zero_apply _ _ _
    | succ k =>
      rw [ungradedStasheffMul_succ_apply]
      exact sum_eq_zero fun l _ => dgBimoduleAct_apply_of_two_le hM (by omega) _ _ _
  rw [hcomp, hdB, hdA, hmB, hmA, add_zero, add_zero, add_zero, add_zero]

variable [SMulCommClass B Aᵐᵒᵖ M]

/-- **A differential bimodule is an `A∞` bimodule**, over a ring of characteristic two. Let `M` be
a `(B, A)`-bimodule, the right action written as an action of `Aᵐᵒᵖ`, with a differential `dM`
satisfying the Leibniz rule `dM (m • a) = dM m • a + m • dA a` of a differential right module and
the Leibniz rule `dM (b • m) = b • dM m + dB b • m` for the left action. Its operations are
`m_{0,1,0} = dM`, the left action `m_{1,1,0}(b, m) = b • m`, the right action
`m_{0,1,1}(m, a) = m • a`, and `m_{i,1,j} = 0` for `i + j ≥ 2`. The operations with no left input
are those of `toUngradedAInfinityRightModule`, whose relations are the relations with no left
input. Those with one left input are the left Leibniz rule and the commutation of the two
actions, the one with two left inputs is associativity of the left action, and the others hold
trivially. -/
noncomputable def toUngradedAInfinityBimodule [CharP R 2] (hM : IsUngradedDGRightModule dA dM)
    (hL : ∀ (b : B) (m : M), dM (b • m) = b • dM m + dB b • m) :
    UngradedAInfinityBimodule dB dA M where
  act := dgBimoduleAct hM
  stasheff i j b a m := by
    have h2 (x : M) : x + x = 0 := add_self_eq_zero_of_charTwo R x
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · exact (ungradedBimoduleStasheff_zero_left _ dB dA j b a m).trans
        (hM.toUngradedAInfinityRightModule.stasheff j a m)
    rcases le_or_gt 3 (i + j) with hij | hij
    · exact dgBimoduleAct_stasheff_of_three_le hM hij b a m
    have hi' : i ≤ 2 := by omega
    have hj : j ≤ 1 := by omega
    interval_cases i <;> interval_cases j <;> (try omega) <;>
      simp (disch := omega) only [ungradedBimoduleStasheffComp_def, ungradedStasheffDiff_apply,
        ungradedStasheffMul_succ_apply, ungradedStasheffMul_zero_apply, Fin.sum_univ_succ,
        Fin.sum_univ_zero, ungradedBimoduleLeftFamily_apply, Fin.val_zero, Fin.val_succ,
        dgBimoduleAct_apply_of_eq_zero_zero, dgBimoduleAct_apply_of_eq_one_zero,
        dgBimoduleAct_apply_of_eq_zero_one, dgBimoduleAct_apply_of_two_le, map_zero, add_zero,
        zero_add, Fin.zero_eta, Fin.mk_one, Function.update_self]
    -- The cases `(i, j) = (1, 0), (1, 1), (2, 0)`: the left Leibniz rule, the commutation of the
    -- two actions and associativity of the left action.
    · rw [hL, add_right_comm (b 0 • dM m), h2, zero_add, h2]
    · rw [smul_comm (b 0) (op (a 0)) m, h2]
    · rw [Fin.contractNth_apply_of_eq _ _ _ _ rfl, Fin.castSucc_zero, Fin.succ_zero_eq_one,
        mul_smul, h2]

/-- The operations with no left input of a differential bimodule viewed as an `A∞` bimodule are
those of the differential right module viewed as an `A∞` module. -/
@[simp]
theorem toUngradedAInfinityBimodule_act_zero_left [CharP R 2] (hM : IsUngradedDGRightModule dA dM)
    (hL : ∀ (b : B) (m : M), dM (b • m) = b • dM m + dB b • m) (j : ℕ) (b : Fin 0 → B)
    (a : Fin j → A) :
    (hM.toUngradedAInfinityBimodule hL).act 0 j b a = hM.toUngradedAInfinityRightModule.act j a :=
  (rfl)

/-- The operation `m_{0,1,0}` of a differential bimodule viewed as an `A∞` bimodule is its
differential. -/
theorem toUngradedAInfinityBimodule_act_zero_zero [CharP R 2] (hM : IsUngradedDGRightModule dA dM)
    (hL : ∀ (b : B) (m : M), dM (b • m) = b • dM m + dB b • m) (b : Fin 0 → B) (a : Fin 0 → A)
    (m : M) : (hM.toUngradedAInfinityBimodule hL).act 0 0 b a m = dM m :=
  hM.toUngradedAInfinityRightModule_act_zero a m

/-- The operation `m_{1,1,0}` of a differential bimodule viewed as an `A∞` bimodule is its left
action. -/
@[simp]
theorem toUngradedAInfinityBimodule_act_one_zero [CharP R 2] (hM : IsUngradedDGRightModule dA dM)
    (hL : ∀ (b : B) (m : M), dM (b • m) = b • dM m + dB b • m) (b : Fin 1 → B) (a : Fin 0 → A)
    (m : M) : (hM.toUngradedAInfinityBimodule hL).act 1 0 b a m = b 0 • m :=
  (rfl)

/-- The operation `m_{0,1,1}` of a differential bimodule viewed as an `A∞` bimodule is its right
action. -/
theorem toUngradedAInfinityBimodule_act_zero_one [CharP R 2] (hM : IsUngradedDGRightModule dA dM)
    (hL : ∀ (b : B) (m : M), dM (b • m) = b • dM m + dB b • m) (b : Fin 0 → B) (a : Fin 1 → A)
    (m : M) : (hM.toUngradedAInfinityBimodule hL).act 0 1 b a m = op (a 0) • m :=
  hM.toUngradedAInfinityRightModule_act_one a m

/-- The operations `m_{i+2,1,j}` of a differential bimodule viewed as an `A∞` bimodule vanish. -/
@[simp]
theorem toUngradedAInfinityBimodule_act_add_two [CharP R 2] (hM : IsUngradedDGRightModule dA dM)
    (hL : ∀ (b : B) (m : M), dM (b • m) = b • dM m + dB b • m) (i j : ℕ) :
    (hM.toUngradedAInfinityBimodule hL).act (i + 2) j = 0 :=
  (rfl)

/-- The operations `m_{1,1,j+1}` of a differential bimodule viewed as an `A∞` bimodule vanish. -/
@[simp]
theorem toUngradedAInfinityBimodule_act_one_add_one [CharP R 2]
    (hM : IsUngradedDGRightModule dA dM)
    (hL : ∀ (b : B) (m : M), dM (b • m) = b • dM m + dB b • m) (j : ℕ) :
    (hM.toUngradedAInfinityBimodule hL).act 1 (j + 1) = 0 :=
  (rfl)

/-- The operations `m_{0,1,j+2}` of a differential bimodule viewed as an `A∞` bimodule vanish. -/
@[simp]
theorem toUngradedAInfinityBimodule_act_zero_add_two [CharP R 2]
    (hM : IsUngradedDGRightModule dA dM)
    (hL : ∀ (b : B) (m : M), dM (b • m) = b • dM m + dB b • m) (j : ℕ) :
    (hM.toUngradedAInfinityBimodule hL).act 0 (j + 2) = 0 :=
  dgBimoduleAct_eq_zero_of_two_le hM (by omega)

/-- The operations `m_{i,1,j}`, `i + j ≥ 2`, of a differential bimodule viewed as an `A∞` bimodule
vanish. -/
theorem toUngradedAInfinityBimodule_act_eq_zero_of_two_le [CharP R 2]
    (hM : IsUngradedDGRightModule dA dM)
    (hL : ∀ (b : B) (m : M), dM (b • m) = b • dM m + dB b • m) {i j : ℕ} (hij : 2 ≤ i + j) :
    (hM.toUngradedAInfinityBimodule hL).act i j = 0 :=
  dgBimoduleAct_eq_zero_of_two_le hM hij

/-- The right module underlying a differential bimodule viewed as an `A∞` bimodule is the
differential right module viewed as an `A∞` module. -/
@[simp]
theorem toRightModule_toUngradedAInfinityBimodule [CharP R 2] (hM : IsUngradedDGRightModule dA dM)
    (hL : ∀ (b : B) (m : M), dM (b • m) = b • dM m + dB b • m) :
    (hM.toUngradedAInfinityBimodule hL).toRightModule = hM.toUngradedAInfinityRightModule :=
  (rfl)

/-- A differential bimodule viewed as an `A∞` bimodule is strictly unital for all families of
elements: its operations `m_{i,1,j}`, `i + j ≥ 2`, vanish. -/
theorem isStrictlyUnital_toUngradedAInfinityBimodule [CharP R 2]
    (hM : IsUngradedDGRightModule dA dM)
    (hL : ∀ (b : B) (m : M), dM (b • m) = b • dM m + dB b • m) {S T : Type*} (ιB : S → B)
    (ιA : T → A) : (hM.toUngradedAInfinityBimodule hL).IsStrictlyUnital ιB ιA :=
  fun _ _ hij _ _ _ => by rw [toUngradedAInfinityBimodule_act_eq_zero_of_two_le hM hL hij]; rfl

end IsUngradedDGRightModule

namespace IsUngradedDGAlgebra

variable {d : A →ₗ[R] A}

/-- **The identity type `AA` bimodule.** Over a ring of characteristic two, an ungraded
differential algebra `(A, d)` is an `A∞` bimodule over itself, with `m_{0,1,0} = d`,
`m_{1,1,0}(a, x) = a * x`, `m_{0,1,1}(x, a) = x * a`, and all other operations zero. -/
noncomputable def toUngradedAInfinityBimodule [CharP R 2] (hd : IsUngradedDGAlgebra d) :
    UngradedAInfinityBimodule d d A :=
  hd.isUngradedDGRightModule.toUngradedAInfinityBimodule hd.map_smul_left

/-- The identity type `AA` bimodule is the differential bimodule `A` over itself, so the API of
`TauCeti.IsUngradedDGRightModule.toUngradedAInfinityBimodule` (vanishing of the higher operations,
strict unitality, the underlying right module) applies to it. -/
theorem toUngradedAInfinityBimodule_eq [CharP R 2] (hd : IsUngradedDGAlgebra d) :
    hd.toUngradedAInfinityBimodule =
      hd.isUngradedDGRightModule.toUngradedAInfinityBimodule hd.map_smul_left :=
  (rfl)

/-- The operation `m_{0,1,0}` of a differential algebra viewed as an `A∞` bimodule over itself is
its differential. -/
@[simp]
theorem toUngradedAInfinityBimodule_act_zero_zero [CharP R 2] (hd : IsUngradedDGAlgebra d)
    (b a : Fin 0 → A) (x : A) : hd.toUngradedAInfinityBimodule.act 0 0 b a x = d x :=
  IsUngradedDGRightModule.toUngradedAInfinityBimodule_act_zero_zero _ _ b a x

/-- The operations `m_{1,1,0}` and `m_{0,1,1}` of a differential algebra viewed as an `A∞`
bimodule over itself are left and right multiplication. -/
@[simp]
theorem toUngradedAInfinityBimodule_act_one_zero [CharP R 2] (hd : IsUngradedDGAlgebra d)
    (b : Fin 1 → A) (a : Fin 0 → A) (x : A) :
    hd.toUngradedAInfinityBimodule.act 1 0 b a x = b 0 * x :=
  (rfl)

@[simp, inherit_doc toUngradedAInfinityBimodule_act_one_zero]
theorem toUngradedAInfinityBimodule_act_zero_one [CharP R 2] (hd : IsUngradedDGAlgebra d)
    (b : Fin 0 → A) (a : Fin 1 → A) (x : A) :
    hd.toUngradedAInfinityBimodule.act 0 1 b a x = x * a 0 :=
  IsUngradedDGRightModule.toUngradedAInfinityBimodule_act_zero_one _ _ b a x

/-- The operations `m_{i+2,1,j}` of the identity type `AA` bimodule vanish. -/
@[simp]
theorem toUngradedAInfinityBimodule_act_add_two [CharP R 2] (hd : IsUngradedDGAlgebra d)
    (i j : ℕ) : hd.toUngradedAInfinityBimodule.act (i + 2) j = 0 :=
  (rfl)

/-- The operations `m_{1,1,j+1}` of the identity type `AA` bimodule vanish. -/
@[simp]
theorem toUngradedAInfinityBimodule_act_one_add_one [CharP R 2] (hd : IsUngradedDGAlgebra d)
    (j : ℕ) : hd.toUngradedAInfinityBimodule.act 1 (j + 1) = 0 :=
  (rfl)

/-- The operations `m_{0,1,j+2}` of the identity type `AA` bimodule vanish. -/
@[simp]
theorem toUngradedAInfinityBimodule_act_zero_add_two [CharP R 2] (hd : IsUngradedDGAlgebra d)
    (j : ℕ) : hd.toUngradedAInfinityBimodule.act 0 (j + 2) = 0 :=
  IsUngradedDGRightModule.toUngradedAInfinityBimodule_act_zero_add_two _ _ j

/-- The right module underlying the identity type `AA` bimodule is the differential algebra
viewed as an `A∞` module over itself. -/
@[simp]
theorem toRightModule_toUngradedAInfinityBimodule [CharP R 2] (hd : IsUngradedDGAlgebra d) :
    hd.toUngradedAInfinityBimodule.toRightModule =
      hd.isUngradedDGRightModule.toUngradedAInfinityRightModule :=
  (rfl)

/-- The identity type `AA` bimodule is strictly unital for all families of elements. -/
theorem isStrictlyUnital_toUngradedAInfinityBimodule [CharP R 2] (hd : IsUngradedDGAlgebra d)
    {S T : Type*} (ιB : S → A) (ιA : T → A) :
    hd.toUngradedAInfinityBimodule.IsStrictlyUnital ιB ιA :=
  IsUngradedDGRightModule.isStrictlyUnital_toUngradedAInfinityBimodule _ _ ιB ιA

end IsUngradedDGAlgebra

end TauCeti
