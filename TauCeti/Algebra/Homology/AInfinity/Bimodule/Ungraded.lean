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
analogue, whose relations agree with the `A∞` relations in characteristic two. Over DG algebras in
characteristic two, `TauCeti.AInfinityBimodule.toUngradedAInfinityBimodule` (in
`TauCeti.Algebra.Homology.AInfinity.Bimodule.ForgetGrading`) forgets the grading of a bimodule.
Morphisms of ungraded `A∞` bimodules are in
`TauCeti.Algebra.Homology.AInfinity.Bimodule.Hom.Ungraded`.

The terms of the relation that do not compose two operations are those of the relations of the
one-sided modules: with the left inputs fixed, the operations form a family of multilinear maps
in the right inputs, and with the right inputs fixed a family in the left inputs
(`TauCeti.ungradedBimoduleLeftFamily`); the differential and product terms are
`TauCeti.ungradedStasheffDiff` and `TauCeti.ungradedStasheffMul` of these families. Only the
composite terms are new: the composite terms `TauCeti.ungradedBimoduleComp` of the operations after
themselves.

* **Forgetting the left action.** The operations with no left input, `m_{0,1,j}`, form an `A∞`
  right module over `A` (`TauCeti.UngradedAInfinityBimodule.toRightModule`): the relations with
  `i = 0` are those of a right module
  (`TauCeti.ungradedBimoduleComp_self_zero_left`). In particular, forgetting the left action,
  the box tensor product of the underlying right module with a type `D` structure over `A` is
  available through `TauCeti.TypeDStructure.typeABoxDifferential`; the box tensor product of the
  bimodule itself, with its residual left action, is in
  `TauCeti.LowDimTopology.Bordered.TypeAA.BoxTypeD`.
* **Strict units.** A bimodule is strictly unital for families `ιB` and `ιA`, typically the
  idempotents, when its operations with at least two algebra inputs vanish on a unit input
  (`TauCeti.UngradedAInfinityBimodule.IsStrictlyUnital`). Over a ring of characteristic two, a
  right unit `ιA t` with `dA (ιA t) = 0` acting by `m_{0,1,1}(·, ιA t)` on the output of an
  operation is absorbed by that operation:
  `m_{0,1,1}(m_{i,1,0}(b, m), ιA t) = m_{i,1,0}(b, m_{0,1,1}(m, ιA t))`
  (`TauCeti.UngradedAInfinityBimodule.IsStrictlyUnital.act_zero_one_act_zero`) and
  `m_{0,1,1}(m_{i,1,n+1}(b, m, a), ιA t) = m_{i,1,n+1}(b, m, a₁, …, aₙ, aₙ₊₁ ιA t)`
  (`TauCeti.UngradedAInfinityBimodule.IsStrictlyUnital.act_zero_one_act`). These are the
  bimodule forms of `TauCeti.UngradedAInfinityRightModule.IsStrictlyUnital.act_one_act`, with any
  number of left inputs.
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
* **Matrices.** For a finite type `X`, the row vectors `X → M` form an `A∞` bimodule over `B` and
  the matrix algebra `Matrix X X A`, the **matrix bimodule**
  (`TauCeti.UngradedAInfinityBimodule.matrix`): for fixed left inputs, its operations are the sums
  `TauCeti.ungradedMatrixAct` of the operations of `M` along the paths `x₀ → ⋯ → xⱼ` in `X`, as for
  the matrix module of a right module (`TauCeti.UngradedAInfinityRightModule.matrix`), and its
  relations are those of `M` along each path. Its underlying right module is the matrix module of
  the underlying right module of `M`
  (`TauCeti.UngradedAInfinityBimodule.toRightModule_matrix`).

## Main definitions

* `TauCeti.UngradedAInfinityBimodule`: an ungraded `A∞` bimodule.
* `TauCeti.ungradedBimoduleComp`: the composite terms of one family after another; those of the
  operations after themselves are the composite terms of the relations.
* `TauCeti.ungradedBimoduleLeftFamily`: the operations with fixed right inputs, as a family of
  multilinear maps in the left inputs.
* `TauCeti.UngradedAInfinityBimodule.toRightModule`: the underlying `A∞` right module.
* `TauCeti.UngradedAInfinityBimodule.matrixAct` and `TauCeti.UngradedAInfinityBimodule.matrix`: the
  bimodule of row vectors over `B` and the matrix algebra `Matrix X X A`.
* `TauCeti.IsUngradedDGRightModule.toUngradedAInfinityBimodule`: a differential bimodule as an
  `A∞` bimodule.
* `TauCeti.IsUngradedDGAlgebra.toUngradedAInfinityBimodule`: a differential algebra as an `A∞`
  bimodule over itself.

## Main results

* `TauCeti.UngradedAInfinityBimodule.IsStrictlyUnital.act_zero_one_act_zero` and
  `TauCeti.UngradedAInfinityBimodule.IsStrictlyUnital.act_zero_one_act`: the action of a unit
  cycle on the output of an operation of a strictly unital bimodule.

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

section Comp

variable {M' N : Type*} [AddCommGroup M'] [Module R M'] [AddCommGroup N] [Module R N]
  (φ : (i j : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => B)
    (MultilinearMap (RingHom.id R) (fun _ : Fin j => A) (M' →ₗ[R] N)))
  (ψ : (i j : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => B)
    (MultilinearMap (RingHom.id R) (fun _ : Fin j => A) (M →ₗ[R] M')))

/-- The **composite terms** of a family `φ` after a family `ψ`, with `i` left and `j` right inputs:
`∑ φ_{p,1,j-q}(b₁, …, b_p, ψ_{i-p,1,q}(b_{p+1}, …, bᵢ, m, a₁, …, a_q), a_{q+1}, …, aⱼ)` over
`p ≤ i` and `q ≤ j`. The inner family takes the inputs next to the module input. With `φ = ψ` the
operations of a bimodule, these are the composite terms of its relations
(`TauCeti.UngradedAInfinityBimodule`); with one of them the components of a morphism, they are
the composite terms of the relations of the morphism. -/
noncomputable def ungradedBimoduleComp (i j : ℕ) (b : Fin i → B) (a : Fin j → A) (m : M) : N :=
  ∑ p : Fin (i + 1), ∑ q : Fin (j + 1),
    φ p (j - q) (fun l => b ⟨l, by have := l.isLt; have := p.isLt; omega⟩)
      (fun l => a ⟨q + l, by have := l.isLt; omega⟩)
      (ψ (i - p) q (fun l => b ⟨p + l, by have := l.isLt; omega⟩)
        (fun l => a ⟨l, by have := l.isLt; have := q.isLt; omega⟩) m)

theorem ungradedBimoduleComp_def (i j : ℕ) (b : Fin i → B) (a : Fin j → A) (m : M) :
    ungradedBimoduleComp φ ψ i j b a m =
      ∑ p : Fin (i + 1), ∑ q : Fin (j + 1),
        φ p (j - q) (fun l => b ⟨l, by have := l.isLt; have := p.isLt; omega⟩)
          (fun l => a ⟨q + l, by have := l.isLt; omega⟩)
          (ψ (i - p) q (fun l => b ⟨p + l, by have := l.isLt; omega⟩)
            (fun l => a ⟨l, by have := l.isLt; have := q.isLt; omega⟩) m) :=
  (rfl)

/-- With no left inputs, the composite terms of two families are the composite terms of their
operations with no left input, as for right modules. -/
theorem ungradedBimoduleComp_zero_left (j : ℕ) (b : Fin 0 → B) (a : Fin j → A) (m : M) :
    ungradedBimoduleComp φ ψ 0 j b a m =
      ∑ k : Fin (j + 1), φ 0 (j - k) b (fun l => a ⟨k + l, by have := l.isLt; omega⟩)
        (ψ 0 k b (fun l => a ⟨l, by have := l.isLt; have := k.isLt; omega⟩) m) := by
  rw [ungradedBimoduleComp_def, Fin.sum_univ_one]
  -- The two sides differ only in their empty tuples of left inputs, which `congr!` identifies
  -- as elements of the subsingleton `Fin 0 → B`.
  congr!

/-- The operations `m_{n,1,j}` with the right inputs fixed to `a`, as a family of multilinear maps
in the left inputs. The differential and product terms of the bimodule relations in the left
inputs are `TauCeti.ungradedStasheffDiff` and `TauCeti.ungradedStasheffMul` of this family. -/
noncomputable def ungradedBimoduleLeftFamily
    (act : (i j : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => B)
      (MultilinearMap (RingHom.id R) (fun _ : Fin j => A) (M →ₗ[R] N))) (j : ℕ) (a : Fin j → A)
    (n : ℕ) : MultilinearMap (RingHom.id R) (fun _ : Fin n => B) (M →ₗ[R] N) where
  toFun b := act n j b a
  map_update_add' b l x y := by simp
  map_update_smul' b l c x := by simp

@[simp]
theorem ungradedBimoduleLeftFamily_apply
    (act : (i j : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => B)
      (MultilinearMap (RingHom.id R) (fun _ : Fin j => A) (M →ₗ[R] N))) (j : ℕ) (a : Fin j → A)
    (n : ℕ) (b : Fin n → B) : ungradedBimoduleLeftFamily act j a n b = act n j b a :=
  (rfl)

end Comp

variable (act : (i j : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => B)
  (MultilinearMap (RingHom.id R) (fun _ : Fin j => A) (M →ₗ[R] M)))

/-- With no left inputs, the composite terms of the bimodule relation are those of the right-module
relation of the operations `m_{0,1,j}`. -/
theorem ungradedBimoduleComp_self_zero_left (j : ℕ) (b : Fin 0 → B) (a : Fin j → A) (m : M) :
    ungradedBimoduleComp act act 0 j b a m = ungradedStasheffComp (fun n => act 0 n b) j a m := by
  rw [ungradedBimoduleComp_zero_left, ungradedStasheffComp_def]

/-- With no left inputs, the bimodule relation is the right-module relation of the operations
`m_{0,1,j}`: the differential and product terms in the left inputs are empty sums. -/
private theorem ungradedBimoduleStasheff_zero_left (dB : B →ₗ[R] B) (dA : A →ₗ[R] A) (j : ℕ)
    (b : Fin 0 → B) (a : Fin j → A) (m : M) :
    ungradedBimoduleComp act act 0 j b a m +
        ungradedStasheffDiff (ungradedBimoduleLeftFamily act j a) dB 0 b m +
        ungradedStasheffMul (ungradedBimoduleLeftFamily act j a) 0 b m +
        ungradedStasheffDiff (fun n => act 0 n b) dA j a m +
        ungradedStasheffMul (fun n => act 0 n b) j a m =
      ungradedStasheffComp (fun n => act 0 n b) j a m +
        ungradedStasheffDiff (fun n => act 0 n b) dA j a m +
        ungradedStasheffMul (fun n => act 0 n b) j a m := by
  rw [ungradedBimoduleComp_self_zero_left, ungradedStasheffMul_zero_apply, add_zero,
    ungradedStasheffDiff_def (ungradedBimoduleLeftFamily act j a), Fin.sum_univ_zero,
    LinearMap.zero_apply, add_zero]

end Stasheff

/-- An **ungraded `A∞` bimodule** `_B M_A`, left over the algebra `B` with differential `dB` and
right over the algebra `A` with differential `dA`: a type `AA` bimodule of bordered Floer
theory. The operation `act i j` is `m_{i,1,j} : B^{⊗ i} ⊗ M ⊗ A^{⊗ j} → M`, multilinear in the
left and in the right inputs and linear in the module input. The relation with `i` left and `j`
right inputs says that the composite terms `TauCeti.ungradedBimoduleComp` of `act` after itself, the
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
    ungradedBimoduleComp act act i j b a m +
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

/-- Operations with equal numbers of left and of right inputs, and equal inputs, agree. -/
theorem act_congr {i i' j j' : ℕ} (hi : i = i') (hj : j = j') {b : Fin i → B} {b' : Fin i' → B}
    {a : Fin j → A} {a' : Fin j' → A} (hb : ∀ l, b l = b' (Fin.cast hi l))
    (ha : ∀ l, a l = a' (Fin.cast hj l)) : Mm.act i j b a = Mm.act i' j' b' a' := by
  subst hi hj
  rw [funext hb, funext ha]
  rfl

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

/-- In a relation of a strictly unital bimodule with a unit among its right inputs, the
differential terms in the left inputs vanish: each has the unit among at least two inputs. -/
private theorem IsStrictlyUnital.stasheffDiff_left_eq_zero (hMm : Mm.IsStrictlyUnital ιB ιA)
    {i j : ℕ} {a : Fin j → A} {l : Fin j} {t : T} (hl : a l = ιA t) (b : Fin i → B) (m : M) :
    ungradedStasheffDiff (ungradedBimoduleLeftFamily Mm.act j a) dB i b m = 0 := by
  rw [ungradedStasheffDiff_apply]
  exact Finset.sum_eq_zero fun k _ => by
    rw [ungradedBimoduleLeftFamily_apply,
      hMm.act_eq_zero_of_right (by have := k.isLt; have := l.isLt; omega) _ hl,
      LinearMap.zero_apply]

/-- In a relation of a strictly unital bimodule with a unit among its right inputs, the product
terms in the left inputs vanish: each has the unit among at least two inputs. -/
private theorem IsStrictlyUnital.stasheffMul_left_eq_zero (hMm : Mm.IsStrictlyUnital ιB ιA)
    {i j : ℕ} {a : Fin j → A} {l : Fin j} {t : T} (hl : a l = ιA t) (b : Fin i → B) (m : M) :
    ungradedStasheffMul (ungradedBimoduleLeftFamily Mm.act j a) i b m = 0 := by
  cases i with
  | zero => exact ungradedStasheffMul_zero_apply _ _ _
  | succ i =>
    rw [ungradedStasheffMul_succ_apply]
    exact Finset.sum_eq_zero fun k _ => by
      rw [ungradedBimoduleLeftFamily_apply,
        hMm.act_eq_zero_of_right (by have := k.isLt; have := l.isLt; omega) _ hl,
        LinearMap.zero_apply]

/-- **The action of a unit on the output of an operation without right inputs.** For a strictly
unital bimodule over a ring of characteristic two, with `dA (ιA t) = 0`,
`m_{0,1,1}(m_{i,1,0}(b, m), ιA t) = m_{i,1,0}(b, m_{0,1,1}(m, ιA t))`. This is the relation with
left inputs `b` and the single right input `ιA t`: every other term has `ιA t` among the inputs of
an operation with at least two algebra inputs, or contains `dA (ιA t) = 0`. -/
theorem IsStrictlyUnital.act_zero_one_act_zero [CharP R 2] (hMm : Mm.IsStrictlyUnital ιB ιA)
    {t : T} (ht : dA (ιA t) = 0) {i : ℕ} (b : Fin i → B) (b₀ : Fin 0 → B) (a₀ : Fin 0 → A)
    (m : M) :
    Mm.act 0 1 b₀ (fun _ => ιA t) (Mm.act i 0 b a₀ m) =
      Mm.act i 0 b a₀ (Mm.act 0 1 b₀ (fun _ => ιA t) m) := by
  have h := Mm.stasheff i 1 b (fun _ => ιA t) m
  -- Among the composite terms only `m_{0,1,1}(m_{i,1,0}(b, m), ι t)` and
  -- `m_{i,1,0}(b, m_{0,1,1}(m, ι t))` survive.
  have hcomp : ungradedBimoduleComp Mm.act Mm.act i 1 b (fun _ => ιA t) m =
      Mm.act 0 1 b₀ (fun _ => ιA t) (Mm.act i 0 b a₀ m) +
        Mm.act i 0 b a₀ (Mm.act 0 1 b₀ (fun _ => ιA t) m) := by
    rw [ungradedBimoduleComp_def, Finset.sum_comm, Fin.sum_univ_succ, Fin.sum_univ_one,
      Finset.sum_eq_single (0 : Fin (i + 1)), Finset.sum_eq_single (Fin.last i)]
    · rw [Mm.act_congr (i := ((0 : Fin (i + 1)) : ℕ)) (j := 1 - ((0 : Fin 2) : ℕ)) (i' := 0)
          (j' := 1) (by simp) (by simp) (b' := b₀) (a' := fun _ => ιA t)
          (fun l => (Fin.cast (by simp) l).elim0) (fun _ => rfl),
        Mm.act_congr (i := i - ((0 : Fin (i + 1)) : ℕ)) (j := ((0 : Fin 2) : ℕ)) (i' := i)
          (j' := 0) (by simp) (by simp) (b' := b) (a' := a₀)
          (fun l => congrArg b (Fin.ext (zero_add _)))
          (fun l => (Fin.cast (by simp) l).elim0),
        Mm.act_congr (i := ((Fin.last i : Fin (i + 1)) : ℕ))
          (j := 1 - ((Fin.succ 0 : Fin 2) : ℕ)) (i' := i) (j' := 0) (by simp) (by simp) (b' := b)
          (a' := a₀) (fun l => congrArg b (Fin.ext (by simp)))
          (fun l => (Fin.cast (by simp) l).elim0),
        Mm.act_congr (i := i - ((Fin.last i : Fin (i + 1)) : ℕ))
          (j := ((Fin.succ 0 : Fin 2) : ℕ)) (i' := 0) (j' := 1) (by simp) (by simp) (b' := b₀)
          (a' := fun _ => ιA t) (fun l => (Fin.cast (by simp) l).elim0) (fun _ => rfl)]
    · intro p _ hp
      have hp' : (p : ℕ) < i := Fin.val_lt_last hp
      rw [hMm.act_eq_zero_of_right (i := i - p) (j := ((Fin.succ 0 : Fin 2) : ℕ))
        (by simp; omega) _ (l := ⟨0, by simp⟩) (t := t) rfl, LinearMap.zero_apply,
        map_zero]
    · simp
    · intro p _ hp
      have hp' : (p : ℕ) ≠ 0 := fun h => hp (Fin.ext h)
      rw [hMm.act_eq_zero_of_right (i := p) (j := 1 - ((0 : Fin 2) : ℕ)) (by simp; omega) _
        (l := ⟨0, by simp⟩) (t := t) rfl, LinearMap.zero_apply]
    · simp
  -- The terms in the left inputs keep the unit among at least two inputs, and the terms in the
  -- right inputs have `d (ι t) = 0` or are empty sums.
  have hdiffR : ungradedStasheffDiff (fun n => Mm.act i n b) dA 1 (fun _ => ιA t) m = 0 := by
    rw [ungradedStasheffDiff_apply, Fin.sum_univ_one,
      (Mm.act i 1 b).map_coord_zero 0 (by simp [ht]), LinearMap.zero_apply]
  rw [hcomp, hMm.stasheffDiff_left_eq_zero (l := 0) rfl, hMm.stasheffMul_left_eq_zero (l := 0) rfl,
    hdiffR, ungradedStasheffMul_succ_apply, Fin.sum_univ_zero, add_zero, add_zero, add_zero,
    add_zero] at h
  exact (add_eq_zero_iff_eq_of_charTwo R).mp h

/-- In the relation of a strictly unital bimodule with right inputs `a₁, …, aₙ₊₁, ιA t`, the only
composite term that survives is `m_{0,1,1}(m_{i,1,n+1}(b, m, a), ιA t)`: every other one has
`ιA t` among the inputs of an operation with at least two algebra inputs. -/
private theorem IsStrictlyUnital.ungradedBimoduleComp_snoc (hMm : Mm.IsStrictlyUnital ιB ιA)
    {t : T} {i n : ℕ} (b : Fin i → B) (a : Fin (n + 1) → A) (b₀ : Fin 0 → B) (m : M) :
    ungradedBimoduleComp Mm.act Mm.act i (n + 2) b (Fin.snoc a (ιA t)) m =
      Mm.act 0 1 b₀ (fun _ => ιA t) (Mm.act i (n + 1) b a m) := by
  set a' : Fin (n + 2) → A := Fin.snoc a (ιA t) with ha'
  have ha'l : a' (Fin.last (n + 1)) = ιA t := by simp [ha']
  have ha'c (l : Fin (n + 1)) : a' l.castSucc = a l := by simp [ha']
  have hout (p : Fin (i + 1)) (q : Fin (n + 3)) (hq : (q : ℕ) ≠ n + 2)
      (hpq : (p : ℕ) ≠ 0 ∨ (q : ℕ) ≠ n + 1) (m' : M) :
      Mm.act p (n + 2 - q) (fun l => b ⟨l, l.isLt.trans_le (Nat.lt_succ_iff.mp p.isLt)⟩)
        (fun l => a' ⟨q + l, Nat.add_lt_of_lt_sub' l.isLt⟩) m' = 0 := by
    rw [hMm.act_eq_zero_of_right (by omega) _ (l := ⟨n + 1 - q, by omega⟩) (t := t)
      (by rw [← ha'l]; exact congrArg a' (Fin.ext (by simp only [Fin.val_last]; omega))),
      LinearMap.zero_apply]
  have hin (p : Fin (i + 1)) (q : Fin (n + 3)) (hq : (q : ℕ) = n + 2) :
      Mm.act (i - p) q (fun l => b ⟨p + l, by have := l.isLt; omega⟩)
        (fun l => a' ⟨l, by have := l.isLt; have := q.isLt; omega⟩) m = 0 := by
    rw [hMm.act_eq_zero_of_right (by omega) _ (l := ⟨n + 1, by omega⟩) (t := t)
      (by rw [← ha'l]; rfl), LinearMap.zero_apply]
  rw [ungradedBimoduleComp_def, Finset.sum_eq_single (0 : Fin (i + 1)),
    Finset.sum_eq_single (⟨n + 1, by omega⟩ : Fin (n + 3))]
  · rw [Mm.act_congr (i := ((0 : Fin (i + 1)) : ℕ))
        (j := n + 2 - ((⟨n + 1, by omega⟩ : Fin (n + 3)) : ℕ)) (i' := 0) (j' := 1) (by simp)
        (by simp) (b' := b₀) (a' := fun _ => ιA t) (fun l => (Fin.cast (by simp) l).elim0)
        (fun l => by rw [← ha'l]; congr 1; ext; simp; omega),
      Mm.act_congr (i := i - ((0 : Fin (i + 1)) : ℕ))
        (j := ((⟨n + 1, by omega⟩ : Fin (n + 3)) : ℕ)) (i' := i) (j' := n + 1) (by simp)
        rfl (b' := b) (a' := a) (fun l => congrArg b (Fin.ext (zero_add _)))
        (fun l => by rw [← ha'c]; exact congrArg a' (Fin.ext (by simp)))]
  · intro q _ hq
    have hq' : (q : ℕ) ≠ n + 1 := fun h => hq (Fin.ext h)
    by_cases hql : (q : ℕ) = n + 2
    · rw [hin 0 q hql, map_zero]
    · exact hout 0 q hql (Or.inr hq') _
  · simp
  · intro p _ hp
    have hp' : (p : ℕ) ≠ 0 := fun h => hp (Fin.ext h)
    refine Finset.sum_eq_zero fun q _ => ?_
    by_cases hql : (q : ℕ) = n + 2
    · rw [hin p q hql, map_zero]
    · exact hout p q hql (Or.inl hp') _
  · simp

/-- **The action of a unit on the output of an operation.** For a strictly unital bimodule over a
ring of characteristic two, with `dA (ιA t) = 0`,
`m_{0,1,1}(m_{i,1,n+1}(b, m, a₁, …, aₙ₊₁), ιA t) = m_{i,1,n+1}(b, m, a₁, …, aₙ₊₁ ιA t)`. This is
the relation with left inputs `b` and right inputs `a₁, …, aₙ₊₁, ιA t`: every other term has
`ιA t` among the inputs of an operation with at least two algebra inputs, or contains
`dA (ιA t) = 0`. -/
theorem IsStrictlyUnital.act_zero_one_act [CharP R 2] (hMm : Mm.IsStrictlyUnital ιB ιA)
    {t : T} (ht : dA (ιA t) = 0) {i n : ℕ} (b : Fin i → B) (a : Fin (n + 1) → A) (b₀ : Fin 0 → B)
    (m : M) :
    Mm.act 0 1 b₀ (fun _ => ιA t) (Mm.act i (n + 1) b a m) =
      Mm.act i (n + 1) b (Function.update a (Fin.last n) (a (Fin.last n) * ιA t)) m := by
  set a' : Fin (n + 2) → A := Fin.snoc a (ιA t) with ha'
  have ha'l : a' (Fin.last (n + 1)) = ιA t := by simp [ha']
  have ha'c (l : Fin (n + 1)) : a' l.castSucc = a l := by simp [ha']
  have h := Mm.stasheff i (n + 2) b a' m
  -- The differential terms in the right inputs vanish: `d (ι t) = 0`, and the unit remains in
  -- the other terms.
  have hdiffR : ungradedStasheffDiff (fun k => Mm.act i k b) dA (n + 2) a' m = 0 := by
    rw [ungradedStasheffDiff_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hl : l = Fin.last (n + 1)
    · subst hl
      rw [(Mm.act i (n + 2) b).map_coord_zero (Fin.last (n + 1)) (by simp [ha'l, ht]),
        LinearMap.zero_apply]
    · rw [hMm.act_eq_zero_of_right (by omega) _ (l := Fin.last (n + 1)) (t := t)
        (by rw [Function.update_of_ne (Ne.symm hl), ha'l]), LinearMap.zero_apply]
  -- Among the product terms in the right inputs only the product `aₙ₊₁ * ι t` survives.
  have hmulR : ungradedStasheffMul (fun k => Mm.act i k b) (n + 2) a' m =
      Mm.act i (n + 1) b (Function.update a (Fin.last n) (a (Fin.last n) * ιA t)) m := by
    rw [ungradedStasheffMul_succ_apply, Finset.sum_eq_single (Fin.last n)]
    · congr 2
      funext k
      by_cases hk : k = Fin.last n
      · subst hk
        rw [Fin.contractNth_apply_of_eq _ _ _ _ rfl, Function.update_self, ha'c, Fin.succ_last,
          ha'l]
      · have hk' : (k : ℕ) < n := Fin.val_lt_last hk
        rw [Fin.contractNth_apply_of_lt _ _ _ _ (by simpa using hk'), ha'c,
          Function.update_of_ne hk]
    · intro l _ hl
      have hl' : (l : ℕ) < n := Fin.val_lt_last hl
      rw [hMm.act_eq_zero_of_right (by omega) _ (l := Fin.last n) (t := t)
        (by rw [Fin.contractNth_apply_of_gt _ _ _ _ (by simpa using hl'), Fin.succ_last, ha'l]),
        LinearMap.zero_apply]
    · simp
  rw [hMm.ungradedBimoduleComp_snoc (b₀ := b₀), hMm.stasheffDiff_left_eq_zero ha'l,
    hMm.stasheffMul_left_eq_zero ha'l, hdiffR, hmulR, add_zero, add_zero, add_zero] at h
  exact (add_eq_zero_iff_eq_of_charTwo R).mp h

end StrictUnit

/-! ### The bimodule of row vectors over the matrix algebra -/

section Matrix

variable (X : Type*) [Fintype X] [DecidableEq X]

/-- The operations of the **matrix bimodule**: `m_{i,1,j}(b, φ, F₁, …, Fⱼ)` sends a row vector
`φ : X → M` to the row vector whose `z`-component is the sum, over the paths
`x₀ → x₁ → ⋯ → xⱼ = z` in `X`, of `m_{i,1,j}(b, φ x₀, F₁ x₀ x₁, …, Fⱼ xⱼ₋₁ xⱼ)`
(`TauCeti.UngradedAInfinityBimodule.matrixAct_apply`): for fixed left inputs, the path sums
`TauCeti.ungradedMatrixAct` of the operations of `M`. -/
noncomputable def matrixAct (i j : ℕ) :
    MultilinearMap (RingHom.id R) (fun _ : Fin i => B)
      (MultilinearMap (RingHom.id R) (fun _ : Fin j => Matrix X X A) ((X → M) →ₗ[R] X → M)) :=
  (ungradedMatrixAct X j).compMultilinearMap (Mm.act i j)

/-- For fixed left inputs `b`, the operation `m_{i,1,j}(b, ·, ·)` of the matrix bimodule is the
path sum of the operation `m_{i,1,j}(b, ·, ·)` of `M`. -/
theorem matrixAct_apply_eq (i j : ℕ) (b : Fin i → B) :
    Mm.matrixAct X i j b = ungradedMatrixAct X j (Mm.act i j b) :=
  (rfl)

/-- The `z`-component of `m_{i,1,j}(b, φ, F₁, …, Fⱼ)` in the matrix bimodule is the sum over the
paths `x₀ → ⋯ → xⱼ = z` of `m_{i,1,j}(b, φ x₀, F₁ x₀ x₁, …, Fⱼ xⱼ₋₁ xⱼ)`. -/
theorem matrixAct_apply (i j : ℕ) (b : Fin i → B) (F : Fin j → Matrix X X A) (φ : X → M)
    (z : X) :
    Mm.matrixAct X i j b F φ z = ∑ x : Fin (j + 1) → X,
      if x (Fin.last j) = z then Mm.act i j b (fun l => F l (x l.castSucc) (x l.succ)) (φ (x 0))
      else 0 := by
  rw [matrixAct_apply_eq, ungradedMatrixAct_apply]

/-- The composite terms of the matrix bimodule are sums over paths. -/
private theorem stasheffComp_matrixAct (i j : ℕ) (b : Fin i → B) (F : Fin j → Matrix X X A)
    (φ : X → M) (z : X) :
    ungradedBimoduleComp (Mm.matrixAct X) (Mm.matrixAct X) i j b F φ z = ∑ x : Fin (j + 1) → X,
      if x (Fin.last j) = z then
        ungradedBimoduleComp Mm.act Mm.act i j b (fun l => F l (x l.castSucc) (x l.succ))
          (φ (x 0))
      else 0 := by
  simp only [ungradedBimoduleComp_def, Finset.sum_apply, matrixAct_apply_eq]
  rw [sum_congr rfl fun p _ => sum_congr rfl fun q _ => ungradedMatrixAct_ungradedMatrixAct_apply X
    (Nat.add_sub_of_le (Nat.lt_succ_iff.mp q.isLt)) _ _ _ _ φ z]
  simp only [ite_sum_zero]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  conv_rhs => rw [sum_comm]
  -- The two sides differ only in writing the vertex `w ⟨q + l, _⟩` of a path as
  -- `w ⟨q + l, _⟩.castSucc`, and `w ⟨q + l + 1, _⟩` as `w ⟨q + l, _⟩.succ`.
  rfl

/-- The differential terms of the relations of the matrix bimodule in its left inputs are sums
over paths. -/
private theorem stasheffDiff_left_matrixAct (i j : ℕ) (b : Fin i → B) (F : Fin j → Matrix X X A)
    (φ : X → M) (z : X) :
    ungradedStasheffDiff (ungradedBimoduleLeftFamily (Mm.matrixAct X) j F) dB i b φ z =
      ∑ x : Fin (j + 1) → X, if x (Fin.last j) = z then
        ungradedStasheffDiff (ungradedBimoduleLeftFamily Mm.act j
          (fun l => F l (x l.castSucc) (x l.succ))) dB i b (φ (x 0))
      else 0 := by
  simp only [ungradedStasheffDiff_apply, Finset.sum_apply, ungradedBimoduleLeftFamily_apply,
    matrixAct_apply]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  split_ifs <;> simp

/-- The product terms of the relations of the matrix bimodule in its left inputs are sums over
paths. -/
private theorem stasheffMul_left_matrixAct (i j : ℕ) (b : Fin i → B) (F : Fin j → Matrix X X A)
    (φ : X → M) (z : X) :
    ungradedStasheffMul (ungradedBimoduleLeftFamily (Mm.matrixAct X) j F) i b φ z =
      ∑ x : Fin (j + 1) → X, if x (Fin.last j) = z then
        ungradedStasheffMul (ungradedBimoduleLeftFamily Mm.act j
          (fun l => F l (x l.castSucc) (x l.succ))) i b (φ (x 0))
      else 0 := by
  cases i with
  | zero => simp
  | succ i =>
    simp only [ungradedStasheffMul_succ_apply, Finset.sum_apply, ungradedBimoduleLeftFamily_apply,
      matrixAct_apply]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    split_ifs <;> simp

/-- The **matrix bimodule**: the row vectors `X → M` form an ungraded `A∞` bimodule over `B` and
the matrix algebra `Matrix X X A`, with the entrywise differential and the operations
`TauCeti.UngradedAInfinityBimodule.matrixAct`. Its relations are those of `M` along each path. -/
noncomputable def matrix :
    UngradedAInfinityBimodule dB (dA.mapMatrix : Matrix X X A →ₗ[R] Matrix X X A) (X → M) where
  act := Mm.matrixAct X
  stasheff i j b F φ := by
    funext z
    simp only [Pi.add_apply, Pi.zero_apply]
    rw [stasheffComp_matrixAct, stasheffDiff_left_matrixAct, stasheffMul_left_matrixAct,
      funext fun n => Mm.matrixAct_apply_eq X i n b, ungradedStasheffDiff_ungradedMatrixAct,
      ungradedStasheffMul_ungradedMatrixAct, ← sum_add_distrib, ← sum_add_distrib,
      ← sum_add_distrib, ← sum_add_distrib]
    refine sum_eq_zero fun x _ => ?_
    split_ifs
    · exact Mm.stasheff i j b _ _
    · simp

@[simp]
theorem matrix_act : (Mm.matrix X).act = Mm.matrixAct X :=
  (rfl)

/-- If the operations `m_{i,1,j}` of `M` vanish, so do those of the matrix bimodule. -/
theorem matrixAct_eq_zero_of_act_eq_zero {i j : ℕ} (h : Mm.act i j = 0) :
    Mm.matrixAct X i j = 0 := by
  refine MultilinearMap.ext fun b => MultilinearMap.ext fun F => LinearMap.ext fun φ =>
    funext fun z => ?_
  simp [matrixAct_apply, h]

/-- With no left inputs, the matrix bimodule has the operations of the matrix module of the
underlying right module. -/
theorem matrixAct_zero_left (j : ℕ) (b : Fin 0 → B) :
    Mm.matrixAct X 0 j b = Mm.toRightModule.matrixAct X j := by
  refine MultilinearMap.ext fun F => LinearMap.ext fun φ => funext fun z => ?_
  rw [matrixAct_apply, UngradedAInfinityRightModule.matrixAct_apply]
  simp only [toRightModule_act, Subsingleton.elim b Fin.elim0]

/-- The right module underlying the matrix bimodule is the matrix module of the underlying right
module. -/
@[simp]
theorem toRightModule_matrix : (Mm.matrix X).toRightModule = Mm.toRightModule.matrix X :=
  UngradedAInfinityRightModule.ext <| funext fun j => MultilinearMap.ext fun F => by
    rw [toRightModule_act, matrix_act, matrixAct_zero_left, UngradedAInfinityRightModule.matrix_act]

end Matrix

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
    ungradedBimoduleComp (dgBimoduleAct hM) (dgBimoduleAct hM) i j b a m +
        ungradedStasheffDiff (ungradedBimoduleLeftFamily (dgBimoduleAct hM) j a) dB i b m +
        ungradedStasheffMul (ungradedBimoduleLeftFamily (dgBimoduleAct hM) j a) i b m +
        ungradedStasheffDiff (fun n => dgBimoduleAct hM i n b) dA j a m +
        ungradedStasheffMul (fun n => dgBimoduleAct hM i n b) j a m = 0 := by
  have hcomp : ungradedBimoduleComp (dgBimoduleAct hM) (dgBimoduleAct hM) i j b a m = 0 := by
    rw [ungradedBimoduleComp_def]
    exact sum_eq_zero fun p _ => sum_eq_zero fun q _ => by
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
      simp (disch := omega) only [ungradedBimoduleComp_def, ungradedStasheffDiff_apply,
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
`m_{1,1,0}(a, x) = a * x`, `m_{0,1,1}(x, a) = x * a`, and all other operations zero. It is
reducible to the differential bimodule `A` over itself, so the API of
`TauCeti.IsUngradedDGRightModule.toUngradedAInfinityBimodule` (its operations, their vanishing,
strict unitality and the underlying right module) applies to it directly. -/
noncomputable abbrev toUngradedAInfinityBimodule [CharP R 2] (hd : IsUngradedDGAlgebra d) :
    UngradedAInfinityBimodule d d A :=
  hd.isUngradedDGRightModule.toUngradedAInfinityBimodule hd.map_smul_left

end IsUngradedDGAlgebra

end TauCeti
