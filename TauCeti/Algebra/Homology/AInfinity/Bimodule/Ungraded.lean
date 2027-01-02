/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Module.Right.Ungraded.Matrix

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
  (`TauCeti.ungradedBimoduleComp_self_zero_left`). Symmetrically, the operations with no right
  input satisfy the relations of a left module over `B`
  (`TauCeti.UngradedAInfinityBimodule.stasheff_left`). In particular, forgetting the left action,
  the box tensor product of the underlying right module with a type `D` structure over `A` is
  available through `TauCeti.TypeDStructure.typeABoxDifferential`; the box tensor product of the
  bimodule itself, with its residual left action, is in
  `TauCeti.LowDimTopology.Bordered.TypeAA.BoxTypeD`.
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
* **Strict units.** A bimodule is strictly unital for families `ιB` and `ιA`
  (`TauCeti.UngradedAInfinityBimodule.IsStrictlyUnital`) when its operations with at least two
  algebra inputs vanish on every tuple containing a unit. If moreover `dA (ιA t) = 0`, the relation
  with last right input `ιA t` reduces, over a ring of characteristic two, to
  `m_{0,1,1}(m_{i,1,n+1}(b, m, a₁, …, aₙ₊₁), ιA t) = m_{i,1,n+1}(b, m, a₁, …, aₙ₊₁ ιA t)`
  (`TauCeti.UngradedAInfinityBimodule.IsStrictlyUnital.act_zero_one_act`), and the one with no
  other right input to the commutation of `m_{0,1,1}(·, ιA t)` with `m_{i,1,0}(b, ·)`
  (`TauCeti.UngradedAInfinityBimodule.IsStrictlyUnital.act_zero_one_act_zero`).
* **Matrices.** For a finite type `X`, the row vectors `X → M` form an `A∞` bimodule over `B` and
  the matrix algebra `Matrix X X A`, the **matrix bimodule**
  (`TauCeti.UngradedAInfinityBimodule.matrix`): for fixed left inputs, its operations are the sums
  `TauCeti.ungradedMatrixAct` of the operations of `M` along the paths `x₀ → ⋯ → xⱼ` in `X`, as for
  the matrix module of a right module (`TauCeti.UngradedAInfinityRightModule.matrix`), and its
  relations are those of `M` along each path. Its underlying right module is the matrix module of
  the underlying right module of `M`
  (`TauCeti.UngradedAInfinityBimodule.toRightModule_matrix`). The terms of the relations of path
  sums are sums over paths for any families of multilinear maps
  (`TauCeti.ungradedBimoduleComp_ungradedMatrixAct`,
  `TauCeti.ungradedStasheffDiff_left_ungradedMatrixAct`,
  `TauCeti.ungradedStasheffMul_left_ungradedMatrixAct`), which also gives the morphisms of matrix
  bimodules.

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

/-- With no right inputs, the composite terms of two families are the composite terms of their
operations with no right input, as for left modules. -/
theorem ungradedBimoduleComp_zero_right (i : ℕ) (b : Fin i → B) (a : Fin 0 → A) (m : M) :
    ungradedBimoduleComp φ ψ i 0 b a m =
      ∑ p : Fin (i + 1), φ p 0 (fun l => b ⟨l, by have := l.isLt; have := p.isLt; omega⟩) a
        (ψ (i - p) 0 (fun l => b ⟨p + l, by have := l.isLt; omega⟩) a m) := by
  rw [ungradedBimoduleComp_def]
  refine sum_congr rfl fun p _ => ?_
  rw [Fin.sum_univ_one]
  -- The two sides differ only in their empty tuples of right inputs.
  congr!

/-- The operations `m_{n,1,j}` with the right inputs fixed to `a`, as a family of multilinear maps
in the left inputs. The differential and product terms of the bimodule relations in the left
inputs are `TauCeti.ungradedStasheffDiff` and `TauCeti.ungradedStasheffMul` of this family. The
construction applies to any family of maps multilinear in left and right inputs. -/
noncomputable def ungradedBimoduleLeftFamily {V : Type*} [AddCommGroup V] [Module R V]
    (act : (i j : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => B)
      (MultilinearMap (RingHom.id R) (fun _ : Fin j => A) V)) (j : ℕ) (a : Fin j → A)
    (n : ℕ) : MultilinearMap (RingHom.id R) (fun _ : Fin n => B) V where
  toFun b := act n j b a
  map_update_add' b l x y := by simp
  map_update_smul' b l c x := by simp

@[simp]
theorem ungradedBimoduleLeftFamily_apply {V : Type*} [AddCommGroup V] [Module R V]
    (act : (i j : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => B)
      (MultilinearMap (RingHom.id R) (fun _ : Fin j => A) V)) (j : ℕ) (a : Fin j → A)
    (n : ℕ) (b : Fin n → B) : ungradedBimoduleLeftFamily act j a n b = act n j b a :=
  (rfl)

/-- Components of a family with equal numbers of inputs, equal inputs and equal module inputs
agree. -/
theorem ungradedFamily_apply_congr
    (F : (i j : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => B)
      (MultilinearMap (RingHom.id R) (fun _ : Fin j => A) (M →ₗ[R] N)))
    {i i' j j' : ℕ} (hi : i = i') (hj : j = j') {b : Fin i → B} {b' : Fin i' → B}
    {a : Fin j → A} {a' : Fin j' → A} (hb : ∀ l, b l = b' (Fin.cast hi l))
    (ha : ∀ l, a l = a' (Fin.cast hj l)) {m m' : M} (hm : m = m') :
    F i j b a m = F i' j' b' a' m' := by
  subst hi hj hm
  simp only [Fin.cast_eq_self] at hb ha
  rw [funext hb, funext ha]

/-- When all the left inputs are taken first, the remaining components have no left input. -/
theorem ungradedFamily_sub_last
    (F : (i j : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => B)
      (MultilinearMap (RingHom.id R) (fun _ : Fin j => A) (M →ₗ[R] N))) (i : ℕ) (b : Fin i → B) :
    (fun n => F (i - Fin.last i) n fun l => b ⟨Fin.last i + l, by omega⟩) =
      fun n => F 0 n Fin.elim0 :=
  funext fun n => MultilinearMap.ext fun a => LinearMap.ext fun m =>
    ungradedFamily_apply_congr F (by simp) rfl (fun l => absurd l.isLt (by simp)) (fun _ => rfl) rfl

/-- When no left input is taken first, the remaining components take all the left inputs. -/
theorem ungradedFamily_sub_zero
    (F : (i j : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => B)
      (MultilinearMap (RingHom.id R) (fun _ : Fin j => A) (M →ₗ[R] N))) (i : ℕ) (b : Fin i → B) :
    (fun n => F (i - (0 : Fin (i + 1))) n fun l => b ⟨(0 : Fin (i + 1)) + l, by omega⟩) =
      fun n => F i n b :=
  funext fun _ => MultilinearMap.ext fun _ => LinearMap.ext fun _ =>
    ungradedFamily_apply_congr F rfl rfl (fun _ => congrArg b (Fin.ext (Nat.zero_add _)))
      (fun _ => rfl) rfl

/-- Of the ways of splitting `i` left inputs, only the one taking all of them first leaves none: a
sum of terms which vanish unless no left input is left is the term of this split. -/
theorem sum_ite_sub_val_eq_zero {C Y : Type*} [AddCommMonoid Y] (g : (p : ℕ) → (Fin p → C) → Y)
    (i : ℕ) (b : Fin i → C) :
    ∑ p : Fin (i + 1), (if i - (p : ℕ) = 0 then g p (fun l => b ⟨l, by omega⟩) else 0) = g i b := by
  rw [Fintype.sum_eq_single (Fin.last i) fun p hp =>
      ite_eq_right (by have := Fin.val_lt_last hp; omega), ite_eq_left (by simp)]
  -- The value of `Fin.last i` is `i` by definition, and `fun l => b ⟨l, _⟩` is `b` by eta.
  rfl

/-- Of the ways of splitting `i` left inputs, only the one taking none of them first leaves all: a
sum of terms which vanish unless no left input is taken first is the term of this split. -/
theorem sum_ite_val_eq_zero {C Y : Type*} [AddCommMonoid Y] (g : (p : ℕ) → (Fin p → C) → Y)
    (i : ℕ) (b : Fin i → C) :
    ∑ p : Fin (i + 1), (if (p : ℕ) = 0 then g (i - p) (fun l => b ⟨p + l, by omega⟩) else 0) =
      g i b := by
  rw [Fintype.sum_eq_single 0 fun p hp => ite_eq_right (Fin.val_ne_zero_iff.mpr hp),
    ite_eq_left (Fin.val_zero _)]
  exact congrArg (g i) (funext fun l => congrArg b (Fin.ext (Nat.zero_add _)))

/-- **The composite terms of operations with a differential in arity zero.** Let `L` be a family of
operations with left inputs on `N` which, on the elements `Φ y`, are those of a family `F` on `Y`
plus, with no left input, a differential `δ` with `Φ (δ (δ y)) = 0`:
`L i b (Φ y) = Φ (F i b y) + [i = 0] Φ (δ y)`. Then the composite terms of `L` on `Φ y` are those of
`F`, together with `F_i ∘ δ` (from the split with all the left inputs first) and `δ ∘ F_i` (from
the split with none). -/
theorem sum_comp_apply_of_apply_eq_add_ite {C Y : Type*} (L : (i : ℕ) → (Fin i → C) → N →ₗ[R] N)
    (Φ : Y → N) (F : (i : ℕ) → (Fin i → C) → Y → Y) (δ : Y → Y)
    (hL : ∀ i b y, L i b (Φ y) = Φ (F i b y) + if i = 0 then Φ (δ y) else 0)
    (hδ : ∀ y, Φ (δ (δ y)) = 0) (i : ℕ) (b : Fin i → C) (y : Y) :
    ∑ p : Fin (i + 1), L p (fun l => b ⟨l, by omega⟩)
        (L (i - p) (fun l => b ⟨p + l, by omega⟩) (Φ y)) =
      ∑ p : Fin (i + 1), Φ (F p (fun l => b ⟨l, by omega⟩)
          (F (i - p) (fun l => b ⟨p + l, by omega⟩) y)) +
        (Φ (F i b (δ y)) + Φ (δ (F i b y))) := by
  have hp (p : Fin (i + 1)) : L p (fun l => b ⟨l, by omega⟩)
        (L (i - p) (fun l => b ⟨p + l, by omega⟩) (Φ y)) =
      Φ (F p (fun l => b ⟨l, by omega⟩) (F (i - p) (fun l => b ⟨p + l, by omega⟩) y)) +
        ((if p = Fin.last i then Φ (F i b (δ y)) else 0) +
          if p = 0 then Φ (δ (F i b y)) else 0) := by
    rw [hL, map_add, hL, add_assoc, add_comm _ (L _ _ _)]
    congr 2
    · -- With all the left inputs first, the inner operation is `δ`.
      by_cases h : p = Fin.last i
      · subst h
        rw [ite_eq_left (by simp), ite_eq_left rfl, hL, hδ, ite_self, add_zero]
        rfl
      · have := Fin.val_lt_last h
        rw [ite_eq_right (by omega), ite_eq_right h, map_zero]
    · -- With no left input first, the outer operation is `δ`.
      by_cases h : p = 0
      · subst h
        rw [ite_eq_left (Fin.val_zero _), ite_eq_left rfl]
        exact congrArg (fun z => Φ (δ z))
          (congrFun (congrArg (F i) (funext fun l => congrArg b (Fin.ext (Nat.zero_add _)))) y)
      · rw [ite_eq_right (Fin.val_ne_zero_iff.mpr h), ite_eq_right h]
  rw [sum_congr rfl fun p _ => hp p, sum_add_distrib, sum_add_distrib, Finset.sum_ite_eq',
    Finset.sum_ite_eq', ite_eq_left (mem_univ _), ite_eq_left (mem_univ _)]

end Comp

/-! ### Families vanishing on right units -/

section RightUnit

variable {M' N : Type*} [AddCommGroup M'] [Module R M'] [AddCommGroup N] [Module R N]
  {T : Type*} {ιA : T → A}
  {F : (i j : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => B)
    (MultilinearMap (RingHom.id R) (fun _ : Fin j => A) (M →ₗ[R] N))}

/-- The differential terms in the left inputs of a relation of a family vanish when one of the
right inputs is a unit on which the components with at least two algebra inputs vanish: each of
them has the unit among at least two algebra inputs. -/
theorem ungradedStasheffDiff_leftFamily_eq_zero_of_right
    (hF : ∀ i j (b : Fin i → B) (a : Fin j → A) (l : Fin j) (t : T), 2 ≤ i + j → a l = ιA t →
      F i j b a = 0)
    {dB : B →ₗ[R] B} {i j : ℕ} (b : Fin i → B) {c : Fin j → A} {k : Fin j} {t : T}
    (hk : c k = ιA t) (m : M) :
    ungradedStasheffDiff (ungradedBimoduleLeftFamily F j c) dB i b m = 0 := by
  rw [ungradedStasheffDiff_apply]
  refine sum_eq_zero fun l _ => ?_
  rw [ungradedBimoduleLeftFamily_apply,
    hF _ _ _ _ k t (by have := l.isLt; have := k.isLt; omega) hk, LinearMap.zero_apply]

/-- The product terms in the left inputs of a relation of a family vanish when one of the right
inputs is a unit on which the components with at least two algebra inputs vanish: each of them has
the unit among at least two algebra inputs. -/
theorem ungradedStasheffMul_leftFamily_eq_zero_of_right
    (hF : ∀ i j (b : Fin i → B) (a : Fin j → A) (l : Fin j) (t : T), 2 ≤ i + j → a l = ιA t →
      F i j b a = 0)
    {i j : ℕ} (b : Fin i → B) {c : Fin j → A} {k : Fin j} {t : T} (hk : c k = ιA t) (m : M) :
    ungradedStasheffMul (ungradedBimoduleLeftFamily F j c) i b m = 0 := by
  cases i with
  | zero => exact ungradedStasheffMul_zero_apply _ _ _
  | succ i =>
    rw [ungradedStasheffMul_succ_apply]
    refine sum_eq_zero fun l _ => ?_
    rw [ungradedBimoduleLeftFamily_apply,
      hF _ _ _ _ k t (by have := l.isLt; have := k.isLt; omega) hk, LinearMap.zero_apply]

/-- The differential terms in the right inputs `a₁, …, aₙ₊₁, ιA t` of a relation of a family
vanish when `dA (ιA t) = 0` and the components with at least two algebra inputs vanish on the unit
`ιA t`, which remains in the other terms. -/
theorem ungradedStasheffDiff_snoc_eq_zero
    (hF : ∀ i j (b : Fin i → B) (a : Fin j → A) (l : Fin j) (t : T), 2 ≤ i + j → a l = ιA t →
      F i j b a = 0)
    {dA : A →ₗ[R] A} {t : T} (ht : dA (ιA t) = 0) {i n : ℕ} (b : Fin i → B)
    (a : Fin (n + 1) → A) (m : M) :
    ungradedStasheffDiff (fun n => F i n b) dA (n + 2) (Fin.snoc a (ιA t)) m = 0 := by
  have hcl : (Fin.snoc a (ιA t) : Fin (n + 2) → A) (Fin.last (n + 1)) = ιA t := by simp
  rw [ungradedStasheffDiff_apply]
  refine sum_eq_zero fun l _ => ?_
  by_cases hl : l = Fin.last (n + 1)
  · subst hl
    rw [(F i (n + 2) b).map_coord_zero (Fin.last (n + 1)) (by simp [hcl, ht]),
      LinearMap.zero_apply]
  · rw [hF _ _ _ _ (Fin.last (n + 1)) t (by omega)
      (by rw [Function.update_of_ne (Ne.symm hl), hcl]), LinearMap.zero_apply]

/-- The differential term in the single right input `ιA t` of a relation of a family vanishes when
`dA (ιA t) = 0`. -/
theorem ungradedStasheffDiff_one_eq_zero {dA : A →ₗ[R] A} {t : T} (ht : dA (ιA t) = 0) {i : ℕ}
    (b : Fin i → B) (m : M) :
    ungradedStasheffDiff (fun n => F i n b) dA 1 (fun _ => ιA t) m = 0 := by
  rw [ungradedStasheffDiff_apply, Fin.sum_univ_one, (F i 1 b).map_coord_zero 0 (by simp [ht]),
    LinearMap.zero_apply]

/-- Among the product terms in the right inputs `a₁, …, aₙ₊₁, ιA t` of a relation of a family
whose components with at least two algebra inputs vanish on the unit `ιA t`, only the one with the
product `aₙ₊₁ * ιA t` survives. -/
theorem ungradedStasheffMul_snoc
    (hF : ∀ i j (b : Fin i → B) (a : Fin j → A) (l : Fin j) (t : T), 2 ≤ i + j → a l = ιA t →
      F i j b a = 0)
    {t : T} {i n : ℕ} (b : Fin i → B) (a : Fin (n + 1) → A) (m : M) :
    ungradedStasheffMul (fun n => F i n b) (n + 2) (Fin.snoc a (ιA t)) m =
      F i (n + 1) b (Function.update a (Fin.last n) (a (Fin.last n) * ιA t)) m := by
  rw [ungradedStasheffMul_succ_apply, sum_eq_single (Fin.last n)]
  · congr 2
    funext k
    by_cases hk : k = Fin.last n
    · subst hk
      rw [Fin.contractNth_apply_of_eq _ _ _ _ rfl, Function.update_self, Fin.snoc_castSucc,
        Fin.succ_last, Fin.snoc_last]
    · have hk' : (k : ℕ) < n := Fin.val_lt_last hk
      rw [Fin.contractNth_apply_of_lt _ _ _ _ (by simpa using hk'), Fin.snoc_castSucc,
        Function.update_of_ne hk]
  · intro l _ hl
    have hl' : (l : ℕ) < n := Fin.val_lt_last hl
    rw [hF _ _ _ _ (Fin.last n) t (by omega)
      (by rw [Fin.contractNth_apply_of_gt _ _ _ _ (by simpa using hl'), Fin.succ_last,
        Fin.snoc_last]), LinearMap.zero_apply]
  · simp

/-- Among the composite terms of a family `G` after a family `F`, with right inputs
`a₁, …, aₙ₊₁, ιA t`, only `G_{0,1,1}(F_{i,1,n+1}(b, m, a₁, …, aₙ₊₁), ιA t)` survives when the
components of both families with at least two algebra inputs vanish on the unit `ιA t`. -/
theorem ungradedBimoduleComp_snoc
    {G : (i j : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => B)
      (MultilinearMap (RingHom.id R) (fun _ : Fin j => A) (N →ₗ[R] M'))}
    (hG : ∀ i j (b : Fin i → B) (a : Fin j → A) (l : Fin j) (t : T), 2 ≤ i + j → a l = ιA t →
      G i j b a = 0)
    (hF : ∀ i j (b : Fin i → B) (a : Fin j → A) (l : Fin j) (t : T), 2 ≤ i + j → a l = ιA t →
      F i j b a = 0)
    {t : T} {i n : ℕ} (b : Fin i → B) (a : Fin (n + 1) → A) (m : M) :
    ungradedBimoduleComp G F i (n + 2) b (Fin.snoc a (ιA t)) m =
      G 0 1 Fin.elim0 (fun _ => ιA t) (F i (n + 1) b a m) := by
  set c : Fin (n + 2) → A := Fin.snoc a (ιA t) with hc
  have hcl : c (Fin.last (n + 1)) = ιA t := by simp [hc]
  rw [ungradedBimoduleComp_def, sum_eq_single (0 : Fin (i + 1)) (fun p _ hp => by
      have hp' : (p : ℕ) ≠ 0 := fun h => hp (Fin.ext h)
      refine sum_eq_zero fun q _ => ?_
      have := q.isLt
      by_cases hq : (q : ℕ) = n + 2
      · rw [hF (i - p) q _ _ ⟨n + 1, by omega⟩ t (by omega) (by rw [← hcl]; congr 1),
          LinearMap.zero_apply, map_zero]
      · rw [hG p (n + 2 - q) _ _ ⟨n + 1 - q, by omega⟩ t (by omega)
          (by rw [← hcl]; congr 1; ext; simp; omega), LinearMap.zero_apply]) (by simp),
    sum_eq_single (⟨n + 1, by omega⟩ : Fin (n + 3)) (fun q _ hq => by
      have hq' : (q : ℕ) ≠ n + 1 := fun h => hq (Fin.ext h)
      have := q.isLt
      by_cases hq2 : (q : ℕ) = n + 2
      · rw [hF (i - (0 : Fin (i + 1))) q _ _ ⟨n + 1, by omega⟩ t (by omega)
          (by rw [← hcl]; congr 1), LinearMap.zero_apply, map_zero]
      · rw [hG (0 : Fin (i + 1)) (n + 2 - q) _ _ ⟨n + 1 - q, by omega⟩ t (by simp; omega)
          (by rw [← hcl]; congr 1; ext; simp; omega), LinearMap.zero_apply]) (by simp)]
  have hcc (l : Fin (n + 1)) : c l.castSucc = a l := by simp [hc]
  exact ungradedFamily_apply_congr G rfl (by simp) (fun l => l.elim0)
    (fun l => by have := l.isLt; rw [← hcl]; congr 1; ext; simp at this ⊢; omega)
    (ungradedFamily_apply_congr F (by simp) rfl
      (fun l => congrArg b (Fin.ext (by
        simp only [Fin.val_zero, zero_add]; exact (Fin.val_cast _ _).symm)))
      (fun l => by rw [← hcc]; rfl) rfl)

/-- Among the composite terms of a family `G` after a family `F`, with the single right input
`ιA t`, only `G_{0,1,1}(F_{i,1,0}(b, m), ιA t)` and `G_{i,1,0}(b, F_{0,1,1}(m, ιA t))` survive when
the components of both families with at least two algebra inputs vanish on the unit `ιA t`. -/
theorem ungradedBimoduleComp_one
    {G : (i j : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => B)
      (MultilinearMap (RingHom.id R) (fun _ : Fin j => A) (N →ₗ[R] M'))}
    (hG : ∀ i j (b : Fin i → B) (a : Fin j → A) (l : Fin j) (t : T), 2 ≤ i + j → a l = ιA t →
      G i j b a = 0)
    (hF : ∀ i j (b : Fin i → B) (a : Fin j → A) (l : Fin j) (t : T), 2 ≤ i + j → a l = ιA t →
      F i j b a = 0)
    {t : T} {i : ℕ} (b : Fin i → B) (a : Fin 0 → A) (m : M) :
    ungradedBimoduleComp G F i 1 b (fun _ => ιA t) m =
      G 0 1 Fin.elim0 (fun _ => ιA t) (F i 0 b a m) +
        G i 0 b a (F 0 1 Fin.elim0 (fun _ => ιA t) m) := by
  rw [ungradedBimoduleComp_def]
  simp only [Fin.sum_univ_succ (n := 1), Fin.sum_univ_one, sum_add_distrib]
  rw [sum_eq_single (0 : Fin (i + 1)) (fun p _ hp => by
      have hp' : (p : ℕ) ≠ 0 := fun h => hp (Fin.ext h)
      rw [hG p _ _ _ ⟨0, by simp⟩ t (by simp; omega) rfl, LinearMap.zero_apply]) (by simp),
    sum_eq_single (Fin.last i) (fun p _ hp => by
      have hp' : (p : ℕ) < i := Fin.val_lt_last hp
      rw [hF (i - p) _ _ _ ⟨0, by simp⟩ t (by simp; omega) rfl, LinearMap.zero_apply,
        map_zero]) (by simp)]
  congr 1
  · exact ungradedFamily_apply_congr G rfl (by simp) (fun l => l.elim0) (fun _ => rfl)
      (ungradedFamily_apply_congr F (by simp) rfl
        (fun l => congrArg b (Fin.ext (by
          simp only [Fin.val_zero, zero_add]; exact (Fin.val_cast _ _).symm)))
        (fun l => l.elim0) rfl)
  · refine ungradedFamily_apply_congr G (by simp) (by simp) (fun l => congrArg b (Fin.ext rfl))
      (fun l => l.elim0) ?_
    exact ungradedFamily_apply_congr F (by simp) (by simp) (fun l => absurd l.isLt (by simp))
      (fun _ => rfl) rfl

end RightUnit

variable (act : (i j : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => B)
  (MultilinearMap (RingHom.id R) (fun _ : Fin j => A) (M →ₗ[R] M)))

/-- With no left inputs, the composite terms of the bimodule relation are those of the right-module
relation of the operations `m_{0,1,j}`. -/
theorem ungradedBimoduleComp_self_zero_left (j : ℕ) (b : Fin 0 → B) (a : Fin j → A) (m : M) :
    ungradedBimoduleComp act act 0 j b a m = ungradedStasheffComp (fun n => act 0 n b) j a m := by
  rw [ungradedBimoduleComp_zero_left, ungradedStasheffComp_def]

/-- With no left inputs, the bimodule relation is the right-module relation of the operations
`m_{0,1,j}`: the differential and product terms in the left inputs are empty sums. -/
theorem ungradedBimoduleStasheff_zero_left (dB : B →ₗ[R] B) (dA : A →ₗ[R] A) (j : ℕ)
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

/-- With no right inputs, the composite terms of the bimodule relation are those of the relation of
a left module for the operations `m_{i,1,0}`, and the differential and product terms in the right
inputs are empty sums. -/
theorem ungradedBimoduleStasheff_zero_right (dB : B →ₗ[R] B) (dA : A →ₗ[R] A) (i : ℕ)
    (b : Fin i → B) (m : M) :
    ungradedBimoduleComp act act i 0 b Fin.elim0 m +
        ungradedStasheffDiff (ungradedBimoduleLeftFamily act 0 Fin.elim0) dB i b m +
        ungradedStasheffMul (ungradedBimoduleLeftFamily act 0 Fin.elim0) i b m +
        ungradedStasheffDiff (fun n => act i n b) dA 0 Fin.elim0 m +
        ungradedStasheffMul (fun n => act i n b) 0 Fin.elim0 m =
      ∑ p : Fin (i + 1), act p 0 (fun l => b ⟨l, by omega⟩) Fin.elim0
          (act (i - p) 0 (fun l => b ⟨p + l, by omega⟩) Fin.elim0 m) +
        ungradedStasheffDiff (ungradedBimoduleLeftFamily act 0 Fin.elim0) dB i b m +
        ungradedStasheffMul (ungradedBimoduleLeftFamily act 0 Fin.elim0) i b m := by
  rw [ungradedStasheffMul_zero_apply, add_zero, ungradedStasheffDiff_apply (act i · b),
    Fin.sum_univ_zero, add_zero, ungradedBimoduleComp_zero_right]

end Stasheff

/-- A bound for the number of right inputs from `U` from which a family vanishes, uniform in the
number `p ≤ i` of left inputs: the specialization of Mathlib's `Set.Finite.eventually_all` to
`Filter.atTop` and the finitely many `p ≤ i`. -/
theorem exists_forall_le_forall_ge_act_apply_eq_zero {P Q : Type*} [AddCommGroup P] [Module R P]
    [AddCommGroup Q] [Module R Q]
    (act : (i j : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => B)
      (MultilinearMap (RingHom.id R) (fun _ : Fin j => A) (P →ₗ[R] Q))) {U : Set A}
    (hU : ∀ i, ∃ K, ∀ n, K ≤ n → ∀ (b : Fin i → B) (u : Fin n → A), (∀ l, u l ∈ U) →
      act i n b u = 0) (i : ℕ) :
    ∃ K, ∀ p ≤ i, ∀ n, K ≤ n → ∀ (b : Fin p → B) (u : Fin n → A), (∀ l, u l ∈ U) →
      act p n b u = 0 := by
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.1 <|
    (Set.finite_Iic i).eventually_all.2 fun p _ => Filter.eventually_atTop.2 (hU p)
  exact ⟨K, fun p hp n hn => hK n hn p hp⟩

section MatrixFamily

variable (X : Type*) [Fintype X] [DecidableEq X] {M' N : Type*} [AddCommGroup M'] [Module R M']
  [AddCommGroup N] [Module R N]

/-- The composite terms of the path sums of two families of multilinear maps, for fixed left
inputs, are the sums over paths of their composite terms. Applied to the operations of a bimodule
they are the composite terms of its matrix bimodule, and applied to the components of a morphism
those of the morphism of matrix bimodules. -/
theorem ungradedBimoduleComp_ungradedMatrixAct
    (φ : (i j : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => B)
      (MultilinearMap (RingHom.id R) (fun _ : Fin j => A) (M' →ₗ[R] N)))
    (ψ : (i j : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => B)
      (MultilinearMap (RingHom.id R) (fun _ : Fin j => A) (M →ₗ[R] M')))
    (i j : ℕ) (b : Fin i → B) (F : Fin j → Matrix X X A) (χ : X → M) (z : X) :
    ungradedBimoduleComp (fun p q => (ungradedMatrixAct X q).compMultilinearMap (φ p q))
        (fun p q => (ungradedMatrixAct X q).compMultilinearMap (ψ p q)) i j b F χ z =
      ∑ x : Fin (j + 1) → X, if x (Fin.last j) = z then
        ungradedBimoduleComp φ ψ i j b (fun l => F l (x l.castSucc) (x l.succ)) (χ (x 0))
      else 0 := by
  simp only [ungradedBimoduleComp_def, Finset.sum_apply, LinearMap.compMultilinearMap_apply]
  rw [sum_congr rfl fun p _ => sum_congr rfl fun q _ => ungradedMatrixAct_ungradedMatrixAct_apply X
    (Nat.add_sub_of_le (Nat.lt_succ_iff.mp q.isLt)) _ _ _ _ χ z]
  simp only [ite_sum_zero]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  conv_rhs => rw [sum_comm]
  -- The two sides differ only in writing the vertex `w ⟨q + l, _⟩` of a path as
  -- `w ⟨q + l, _⟩.castSucc`, and `w ⟨q + l + 1, _⟩` as `w ⟨q + l, _⟩.succ`.
  rfl

variable (φ : (i j : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => B)
  (MultilinearMap (RingHom.id R) (fun _ : Fin j => A) (M →ₗ[R] M')))

/-- The differential terms in the left inputs of the path sums of a family of multilinear maps are
the sums over paths of its differential terms in the left inputs. -/
theorem ungradedStasheffDiff_left_ungradedMatrixAct (i j : ℕ) (b : Fin i → B)
    (F : Fin j → Matrix X X A) (χ : X → M) (z : X) :
    ungradedStasheffDiff (ungradedBimoduleLeftFamily
        (fun p q => (ungradedMatrixAct X q).compMultilinearMap (φ p q)) j F) dB i b χ z =
      ∑ x : Fin (j + 1) → X, if x (Fin.last j) = z then
        ungradedStasheffDiff (ungradedBimoduleLeftFamily φ j
          (fun l => F l (x l.castSucc) (x l.succ))) dB i b (χ (x 0))
      else 0 := by
  simp only [ungradedStasheffDiff_apply, Finset.sum_apply, ungradedBimoduleLeftFamily_apply,
    LinearMap.compMultilinearMap_apply, ungradedMatrixAct_apply]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  split_ifs <;> simp

/-- The product terms in the left inputs of the path sums of a family of multilinear maps are the
sums over paths of its product terms in the left inputs. -/
theorem ungradedStasheffMul_left_ungradedMatrixAct (i j : ℕ) (b : Fin i → B)
    (F : Fin j → Matrix X X A) (χ : X → M) (z : X) :
    ungradedStasheffMul (ungradedBimoduleLeftFamily
        (fun p q => (ungradedMatrixAct X q).compMultilinearMap (φ p q)) j F) i b χ z =
      ∑ x : Fin (j + 1) → X, if x (Fin.last j) = z then
        ungradedStasheffMul (ungradedBimoduleLeftFamily φ j
          (fun l => F l (x l.castSucc) (x l.succ))) i b (χ (x 0))
      else 0 := by
  cases i with
  | zero => simp
  | succ i =>
    simp only [ungradedStasheffMul_succ_apply, Finset.sum_apply, ungradedBimoduleLeftFamily_apply,
      LinearMap.compMultilinearMap_apply, ungradedMatrixAct_apply]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    split_ifs <;> simp

/-- The path sums of a multilinear map in the left and the right inputs vanish on left inputs `b`
and matrices `G` when the map vanishes as soon as one of its left inputs is some `ιB s` or one of
its right inputs is some `ιA t`, and either one of the left inputs is some `ιB s` or one of the
matrices is a diagonal matrix of units: along a path, such a matrix contributes a unit on the
diagonal and `0` off it. -/
theorem ungradedMatrixAct_compMultilinearMap_apply_eq_zero {S T : Type*} {ιB : S → B}
    {ιA : T → A} {i j : ℕ}
    {f : MultilinearMap (RingHom.id R) (fun _ : Fin i => B)
      (MultilinearMap (RingHom.id R) (fun _ : Fin j => A) (M →ₗ[R] N))} {b : Fin i → B}
    (hf : ∀ a : Fin j → A, ((∃ l s, b l = ιB s) ∨ ∃ l t, a l = ιA t) → f b a = 0)
    {G : Fin j → Matrix X X A}
    (hbG : (∃ l s, b l = ιB s) ∨ ∃ l, ∃ e : X → T, G l = Matrix.diagonal fun x => ιA (e x)) :
    (ungradedMatrixAct X j).compMultilinearMap f b G = 0 := by
  refine LinearMap.ext fun φ => funext fun z => ?_
  rw [LinearMap.compMultilinearMap_apply, ungradedMatrixAct_apply, LinearMap.zero_apply,
    Pi.zero_apply]
  refine sum_eq_zero fun x _ => ?_
  split_ifs
  · rcases hbG with ⟨l, s, hl⟩ | ⟨l, e, hl⟩
    · rw [hf _ (Or.inl ⟨l, s, hl⟩), LinearMap.zero_apply]
    · by_cases hx : x l.castSucc = x l.succ
      · rw [hf _ (Or.inr ⟨l, e (x l.castSucc), by simp [hl, ← hx]⟩), LinearMap.zero_apply]
      · rw [(f b).map_coord_zero l (by simp [hl, Matrix.diagonal_apply_ne _ hx]),
          LinearMap.zero_apply]
  · rfl

end MatrixFamily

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

/-- The operations with no left input, as a family, are those of the underlying right module. -/
theorem act_zero_left : (fun n => Mm.act 0 n Fin.elim0) = Mm.toRightModule.act :=
  (rfl)

/-- The operation `m_{0,1,0}` squares to zero: the relation with no algebra inputs. -/
@[simp]
theorem act_zero_zero_act_zero_zero (b b' : Fin 0 → B) (a a' : Fin 0 → A) (m : M) :
    Mm.act 0 0 b a (Mm.act 0 0 b' a' m) = 0 := by
  rw [Subsingleton.elim b Fin.elim0, Subsingleton.elim b' Fin.elim0, ← Mm.toRightModule_act,
    ← Mm.toRightModule_act]
  exact Mm.toRightModule.act_zero_act_zero a a' m

/-- The operations with no right input of any `A∞` bimodule satisfy the relations of a left `A∞`
module over `B`. -/
theorem stasheff_left (i : ℕ) (b : Fin i → B) (m : M) :
    ∑ p : Fin (i + 1), Mm.act p 0 (fun l => b ⟨l, by omega⟩) Fin.elim0
        (Mm.act (i - p) 0 (fun l => b ⟨p + l, by omega⟩) Fin.elim0 m) +
      ungradedStasheffDiff (ungradedBimoduleLeftFamily Mm.act 0 Fin.elim0) dB i b m +
      ungradedStasheffMul (ungradedBimoduleLeftFamily Mm.act 0 Fin.elim0) i b m = 0 := by
  rw [← ungradedBimoduleStasheff_zero_right Mm.act dB dA]
  exact Mm.stasheff i 0 b Fin.elim0 m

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

/-- The vanishing of `IsStrictlyUnital.act_eq_zero_of_right` for the whole family of operations, in
the form taken by the family lemmas such as `ungradedBimoduleComp_snoc`. -/
theorem IsStrictlyUnital.act_eq_zero_of_right_family (hMm : Mm.IsStrictlyUnital ιB ιA) :
    ∀ i j (b : Fin i → B) (a : Fin j → A) (l : Fin j) (t : T), 2 ≤ i + j → a l = ιA t →
      Mm.act i j b a = 0 :=
  fun _ _ b _ _ _ hij hl => hMm.act_eq_zero_of_right hij b hl

/-- The underlying right module of a strictly unital bimodule is strictly unital. In particular,
if the idempotents are cycles, the box tensor differential restricts to
`TauCeti.TypeDStructure.typeABoxTensor` (`TauCeti.TypeDStructure.typeABoxTensorDifferential`). -/
theorem IsStrictlyUnital.toRightModule (hMm : Mm.IsStrictlyUnital ιB ιA) :
    Mm.toRightModule.IsStrictlyUnital ιA := by
  refine (UngradedAInfinityRightModule.isStrictlyUnital_iff _).2 fun n hn a l t hl => ?_
  rw [Mm.toRightModule_act]
  exact hMm.act_eq_zero_of_right (by omega) _ hl

/-- **A right unit commutes with the operations without right inputs.** For a strictly unital
bimodule over a ring of characteristic two, with `dA (ιA t) = 0`,
`m_{0,1,1}(m_{i,1,0}(b₁, …, bᵢ, m), ιA t) = m_{i,1,0}(b₁, …, bᵢ, m_{0,1,1}(m, ιA t))`. -/
theorem IsStrictlyUnital.act_zero_one_act_zero [CharP R 2] (hMm : Mm.IsStrictlyUnital ιB ιA)
    {t : T} (ht : dA (ιA t) = 0) {i : ℕ} (b : Fin i → B) (a : Fin 0 → A) (m : M) :
    Mm.act 0 1 Fin.elim0 (fun _ => ιA t) (Mm.act i 0 b a m) =
      Mm.act i 0 b a (Mm.act 0 1 Fin.elim0 (fun _ => ιA t) m) := by
  -- This is the relation with left inputs `b₁, …, bᵢ` and the single right input `ιA t`: every
  -- other term has `ιA t` among the inputs of an operation with at least two algebra inputs, and
  -- the differential term in the right input vanishes since `dA (ιA t) = 0`.
  have hF := hMm.act_eq_zero_of_right_family
  have h := Mm.stasheff i 1 b (fun _ => ιA t) m
  rw [ungradedBimoduleComp_one hF hF b a,
    ungradedStasheffDiff_leftFamily_eq_zero_of_right hF b (k := 0) rfl,
    ungradedStasheffMul_leftFamily_eq_zero_of_right hF b (k := 0) rfl,
    ungradedStasheffDiff_one_eq_zero ht, ungradedStasheffMul_succ_apply, Fin.sum_univ_zero] at h
  simp only [add_zero] at h
  rwa [add_eq_zero_iff_eq_of_charTwo R] at h

/-- **A right unit acting on the output of an operation.** For a strictly unital bimodule over a
ring of characteristic two, with `dA (ιA t) = 0`,
`m_{0,1,1}(m_{i,1,n+1}(b, m, a₁, …, aₙ₊₁), ιA t) = m_{i,1,n+1}(b, m, a₁, …, aₙ₊₁ ιA t)`. -/
theorem IsStrictlyUnital.act_zero_one_act [CharP R 2] (hMm : Mm.IsStrictlyUnital ιB ιA)
    {t : T} (ht : dA (ιA t) = 0) {i n : ℕ} (b : Fin i → B) (a : Fin (n + 1) → A) (m : M) :
    Mm.act 0 1 Fin.elim0 (fun _ => ιA t) (Mm.act i (n + 1) b a m) =
      Mm.act i (n + 1) b (Function.update a (Fin.last n) (a (Fin.last n) * ιA t)) m := by
  -- This is the relation with left inputs `b` and right inputs `a₁, …, aₙ₊₁, ιA t`: every other
  -- term has `ιA t` among the inputs of an operation with at least two algebra inputs.
  have hcl : (Fin.snoc a (ιA t) : Fin (n + 2) → A) (Fin.last (n + 1)) = ιA t := by simp
  have hF := hMm.act_eq_zero_of_right_family
  have h := Mm.stasheff i (n + 2) b (Fin.snoc a (ιA t)) m
  rw [ungradedBimoduleComp_snoc hF hF,
    ungradedStasheffDiff_leftFamily_eq_zero_of_right hF b hcl,
    ungradedStasheffMul_leftFamily_eq_zero_of_right hF b hcl,
    ungradedStasheffDiff_snoc_eq_zero hF ht,
    ungradedStasheffMul_snoc hF] at h
  simp only [add_zero] at h
  rwa [add_eq_zero_iff_eq_of_charTwo R] at h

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

theorem matrixAct_def :
    Mm.matrixAct X = fun i j => (ungradedMatrixAct X j).compMultilinearMap (Mm.act i j) :=
  (rfl)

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

/-- The **matrix bimodule**: the row vectors `X → M` form an ungraded `A∞` bimodule over `B` and
the matrix algebra `Matrix X X A`, with the entrywise differential and the operations
`TauCeti.UngradedAInfinityBimodule.matrixAct`. Its relations are those of `M` along each path. -/
noncomputable def matrix :
    UngradedAInfinityBimodule dB (dA.mapMatrix : Matrix X X A →ₗ[R] Matrix X X A) (X → M) where
  act := Mm.matrixAct X
  stasheff i j b F φ := by
    funext z
    simp only [Pi.add_apply, Pi.zero_apply]
    rw [funext fun n => Mm.matrixAct_apply_eq X i n b]
    simp only [matrixAct_def]
    rw [ungradedBimoduleComp_ungradedMatrixAct, ungradedStasheffDiff_left_ungradedMatrixAct,
      ungradedStasheffMul_left_ungradedMatrixAct, ungradedStasheffDiff_ungradedMatrixAct,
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

variable {S T : Type*} {ιB : S → B} {ιA : T → A} {Mm}

/-- **The matrix bimodule of a strictly unital bimodule is strictly unital**, for the same units
on the left and the diagonal matrices of units on the right. -/
theorem IsStrictlyUnital.matrix (hMm : Mm.IsStrictlyUnital ιB ιA) :
    (Mm.matrix X).IsStrictlyUnital ιB fun e : X → T => Matrix.diagonal fun x => ιA (e x) :=
  (isStrictlyUnital_iff _).2 fun i j hij b _ hbF =>
    ungradedMatrixAct_compMultilinearMap_apply_eq_zero X (hMm i j hij b) hbF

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
  rw [add_ungradedStasheffDiff_add_ungradedStasheffMul_of_apply_eq_zero
      (fun n => dgBimoduleAct hM i n b)
      fun k _ hk _ => dgBimoduleAct_apply_of_two_le hM (by omega) _ _ _,
    add_ungradedStasheffDiff_add_ungradedStasheffMul_of_apply_eq_zero
      (ungradedBimoduleLeftFamily (dgBimoduleAct hM) j a) fun k _ hk _ => by
        rw [ungradedBimoduleLeftFamily_apply]
        exact dgBimoduleAct_apply_of_two_le hM (by omega) _ _ _,
    hcomp]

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
