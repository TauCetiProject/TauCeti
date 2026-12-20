/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.Logic.Equiv.Fin.Rotate
public import TauCeti.Algebra.Group.Hom.TwistedNorm.Basic
public import TauCeti.GroupTheory.FixedSubgroup

/-!
# Cyclic tuples of twisted norm one

Let `Θ` be an endomorphism of a group `G` with `Θ ^ r = 1`. The **norm-one tuples** are the tuples
`(g₀, …, g_{r-1})` with `g₀ * Θ g₁ * ⋯ * Θ ^ (r-1) g_{r-1} = 1`. Two actions are defined on them:

* `G` acts by twisted conjugation `h • (g_i) = (h * g_i * (Θ h)⁻¹)`;
* the cyclic group `C_r` acts by the rotation `(g_i) ↦ (g_{i+1})`.

The two actions commute. The tuples fixed by the rotation are the constant tuples `(g, …, g)` with
twisted norm `g * Θ g * ⋯ * Θ ^ (r-1) g = 1`. The constant tuple `1` is one of them, and its
stabilizer in `G` is the group `G^Θ` of fixed points of `Θ`. So the orbit of `1` is a copy of
`G ⧸ G^Θ` in the fixed tuples. Without its `G`-action, the set of norm-one tuples is a product of
`r - 1` copies of `G`.

Fargues and Scholze use the corresponding affine scheme to resolve the coordinate ring of `G ⧸ G^Θ`
by coordinate rings of powers of `G`. This file has the statements on points.

## Main definitions

* `MonoidHom.twistedProd`: the product `g₀ * Θ g₁ * ⋯ * Θ ^ (n-1) g_{n-1}` of a tuple.
* `MonoidHom.NormOneTuple`: the type of tuples with twisted product `1`.
* `MonoidHom.NormOneTuple.mulAction`: the action of `G` by twisted conjugation.
* `MonoidHom.NormOneTuple.rotate`: the rotation.

## Main results

* `MonoidHom.NormOneTuple.equivTail`: a norm-one tuple is determined by `g₁, …, g_{r-1}`, which are
  arbitrary.
* `MonoidHom.NormOneTuple.rotate_smul`: the two actions commute.
* `MonoidHom.NormOneTuple.rotate_pow`: the rotation has order dividing `r`.
* `MonoidHom.NormOneTuple.fixedEquiv`: the fixed tuples are the elements of twisted norm one.
* `MonoidHom.NormOneTuple.stabilizer_one`: the stabilizer of the constant tuple `1`.

## References

* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Lemma VIII.5.16](https://arxiv.org/abs/2102.13459)
-/

public section

open scoped Fin.NatCast

namespace MonoidHom

section Monoid

variable {M : Type*} [Monoid M] (Θ : M →* M)

/-- The **twisted product** `g₀ * Θ g₁ * ⋯ * Θ ^ (n-1) g_{n-1}` of a tuple. -/
def twistedProd {n : ℕ} (g : Fin n → M) : M :=
  (List.ofFn fun i : Fin n ↦ (⇑Θ)^[(i : ℕ)] (g i)).prod

@[simp]
theorem twistedProd_zero (g : Fin 0 → M) : Θ.twistedProd g = 1 := by
  simp [twistedProd]

theorem twistedProd_succ {n : ℕ} (g : Fin (n + 1) → M) :
    Θ.twistedProd g = g 0 * Θ (Θ.twistedProd (Fin.tail g)) := by
  simp [twistedProd, List.ofFn_succ, map_list_prod, List.map_ofFn, Function.comp_def, Fin.tail,
    Function.iterate_succ_apply']

theorem twistedProd_snoc {n : ℕ} (g : Fin n → M) (x : M) :
    Θ.twistedProd (Fin.snoc g x : Fin (n + 1) → M) = Θ.twistedProd g * (⇑Θ)^[n] x := by
  rw [twistedProd, twistedProd, List.ofFn_succ_last]
  simp

/-- The twisted product of a constant tuple is the twisted norm. -/
@[simp]
theorem twistedProd_const (n : ℕ) (x : M) :
    Θ.twistedProd (fun _ : Fin n ↦ x) = Θ.twistedNorm n x := by
  induction n with
  | zero => simp
  | succ n ih => rw [twistedProd_succ, twistedNorm_succ, ← ih]; rfl

end Monoid

variable {G : Type*} [Group G] (Θ : G →* G)

/-- Twisted conjugation of all entries by `h` carries the twisted product `P` to
`h * P * (Θ ^ n h)⁻¹`. -/
theorem twistedProd_mul_mul_inv {n : ℕ} (h : G) (g : Fin n → G) :
    Θ.twistedProd (fun i ↦ h * g i * (Θ h)⁻¹) = h * Θ.twistedProd g * ((⇑Θ)^[n] h)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ht : Fin.tail (fun i ↦ h * g i * (Θ h)⁻¹) = fun i ↦ h * Fin.tail g i * (Θ h)⁻¹ := rfl
    rw [twistedProd_succ, twistedProd_succ, ht, ih, map_mul, map_mul, map_inv,
      ← Function.iterate_succ_apply' (⇑Θ)]
    simp [mul_assoc]

/-- The twisted product of a rotated tuple. -/
theorem map_twistedProd_comp_finRotate {n : ℕ} (g : Fin (n + 1) → G) :
    Θ (Θ.twistedProd (g ∘ finRotate (n + 1))) =
      (g 0)⁻¹ * Θ.twistedProd g * (⇑Θ)^[n + 1] (g 0) := by
  have h : g ∘ finRotate (n + 1) = Fin.snoc (Fin.tail g) (g 0) := by
    funext i
    refine Fin.lastCases ?_ (fun i ↦ ?_) i
    · simp
    · simp [Fin.tail]
  rw [h, twistedProd_snoc, map_mul, ← Function.iterate_succ_apply' (⇑Θ), twistedProd_succ,
    inv_mul_cancel_left]

/-- The **norm-one tuples** `(g₀, …, g_{n-1})` of an endomorphism `Θ`: those with
`g₀ * Θ g₁ * ⋯ * Θ ^ (n-1) g_{n-1} = 1`. -/
structure NormOneTuple (n : ℕ) where
  /-- The entries of a norm-one tuple. -/
  toFun : Fin n → G
  /-- The twisted product of the entries is `1`. -/
  twistedProd_toFun : Θ.twistedProd toFun = 1

namespace NormOneTuple

variable {Θ} {n : ℕ}

instance : FunLike (NormOneTuple Θ n) (Fin n) G where
  coe := toFun
  coe_injective := fun x y h ↦ by cases x; cases y; congr

@[ext]
theorem ext {x y : NormOneTuple Θ n} (h : ∀ i, x i = y i) : x = y :=
  DFunLike.ext _ _ h

theorem twistedProd_coe (x : NormOneTuple Θ n) : Θ.twistedProd x = 1 :=
  x.twistedProd_toFun

@[simp]
theorem coe_mk (g : Fin n → G) (hg : Θ.twistedProd g = 1) : ⇑(mk g hg) = g :=
  (rfl)

/-- The constant norm-one tuple `1`. -/
instance : One (NormOneTuple Θ n) where
  one := mk (fun _ ↦ 1) (by
    rw [twistedProd_const]
    simpa using twistedNorm_inv_mul_apply Θ n 1)

@[simp]
theorem one_apply (i : Fin n) : (1 : NormOneTuple Θ n) i = 1 :=
  (rfl)

/-- A norm-one tuple is determined by its entries after the first one, and these entries are
arbitrary. -/
def equivTail : NormOneTuple Θ (n + 1) ≃ (Fin n → G) where
  toFun x := Fin.tail x
  invFun t := mk (Fin.cons (Θ (Θ.twistedProd t))⁻¹ t) (by
    rw [twistedProd_succ, Fin.cons_zero, Fin.tail_cons, inv_mul_cancel])
  left_inv x := by
    have h := x.twistedProd_coe
    rw [twistedProd_succ] at h
    refine DFunLike.coe_injective ?_
    rw [coe_mk, ← eq_inv_of_mul_eq_one_left h, Fin.cons_self_tail]
  right_inv t := funext fun i ↦ by simp [Fin.tail]

@[simp]
theorem equivTail_apply (x : NormOneTuple Θ (n + 1)) (i : Fin n) : equivTail x i = x i.succ :=
  (rfl)

section Action

variable (hΘ : ∀ x, (⇑Θ)^[n] x = x)

/-- The action of `G` on the norm-one tuples by twisted conjugation
`h • (g_i) = (h * g_i * (Θ h)⁻¹)`, for an endomorphism `Θ` with `Θ ^ n = 1`. Use
`letI := NormOneTuple.mulAction hΘ` to install it locally. -/
@[instance_reducible]
def mulAction : MulAction G (NormOneTuple Θ n) where
  smul h x := mk (fun i ↦ h * x i * (Θ h)⁻¹) (by
    rw [twistedProd_mul_mul_inv, twistedProd_coe, hΘ, mul_one, mul_inv_cancel])
  one_smul x := ext fun i ↦ by
    change 1 * x i * (Θ 1)⁻¹ = x i
    simp
  mul_smul h k x := ext fun i ↦ by
    change h * k * x i * (Θ (h * k))⁻¹ = h * (k * x i * (Θ k)⁻¹) * (Θ h)⁻¹
    simp [mul_assoc]

theorem mulAction_smul_apply (h : G) (x : NormOneTuple Θ n) (i : Fin n) :
    (letI := mulAction hΘ; h • x) i = h * x i * (Θ h)⁻¹ :=
  (rfl)

/-- **The stabilizer of the constant tuple `1` is the group of fixed points of `Θ`.** -/
theorem stabilizer_one [NeZero n] :
    (letI := mulAction hΘ; MulAction.stabilizer G (1 : NormOneTuple Θ n)) =
      TauCeti.fixedSubgroup Θ := by
  let := mulAction hΘ
  ext h
  rw [MulAction.mem_stabilizer_iff, TauCeti.mem_fixedSubgroup]
  constructor
  · intro H
    have h0 := DFunLike.congr_fun H 0
    rw [mulAction_smul_apply, one_apply, mul_one, mul_inv_eq_one] at h0
    exact h0.symm
  · intro H
    ext i
    rw [mulAction_smul_apply, one_apply, mul_one, H, mul_inv_cancel]

end Action

section Rotate

variable (hΘ : ∀ x, (⇑Θ)^[n + 1] x = x)

include hΘ in
private theorem twistedProd_comp_finRotate (x : NormOneTuple Θ (n + 1)) :
    Θ.twistedProd (x ∘ finRotate (n + 1)) = 1 := by
  have hinj : Function.Injective Θ := fun a b h ↦ by
    rw [← hΘ a, ← hΘ b, Function.iterate_succ_apply, Function.iterate_succ_apply, h]
  apply hinj
  rw [map_twistedProd_comp_finRotate, twistedProd_coe, hΘ, mul_one, inv_mul_cancel, map_one]

/-- The rotation `(g_i) ↦ (g_{i+1})` of the norm-one tuples, where the index `i + 1` is taken
cyclically. -/
def rotate (x : NormOneTuple Θ (n + 1)) : NormOneTuple Θ (n + 1) :=
  mk (x ∘ finRotate (n + 1)) (by exact twistedProd_comp_finRotate hΘ x)

@[simp]
theorem rotate_apply (x : NormOneTuple Θ (n + 1)) (i : Fin (n + 1)) :
    rotate hΘ x i = x (i + 1) := by
  rw [rotate, coe_mk, Function.comp_apply, finRotate_apply]

/-- The rotation commutes with twisted conjugation. -/
theorem rotate_smul (h : G) (x : NormOneTuple Θ (n + 1)) :
    letI := mulAction hΘ
    rotate hΘ (h • x) = h • rotate hΘ x := by
  ext i
  simp only [rotate_apply, mulAction_smul_apply]

theorem iterate_rotate_apply (k : ℕ) (x : NormOneTuple Θ (n + 1)) (i : Fin (n + 1)) :
    (rotate hΘ)^[k] x i = x (i + (k : Fin (n + 1))) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', rotate_apply, ih, Nat.cast_succ, add_assoc, add_comm 1]

/-- The rotation of the tuples of length `n + 1` has order dividing `n + 1`. -/
theorem rotate_pow (x : NormOneTuple Θ (n + 1)) : (rotate hΘ)^[n + 1] x = x := by
  ext i
  rw [iterate_rotate_apply, Fin.natCast_self, add_zero]

/-- A tuple is fixed by the rotation exactly when it is constant. -/
theorem rotate_eq_self_iff {x : NormOneTuple Θ (n + 1)} :
    rotate hΘ x = x ↔ ∀ i, x i = x 0 := by
  refine ⟨fun h i ↦ ?_, fun h ↦ ext fun i ↦ by rw [rotate_apply, h, h i]⟩
  have hk := iterate_rotate_apply hΘ i x 0
  rw [Function.iterate_fixed h, zero_add, Fin.cast_val_eq_self] at hk
  exact hk.symm

/-- **The tuples fixed by the rotation** are the constant tuples `(g, …, g)` with twisted norm
`g * Θ g * ⋯ * Θ ^ n g = 1`. -/
def fixedEquiv :
    {x : NormOneTuple Θ (n + 1) // rotate hΘ x = x} ≃ {g : G // Θ.twistedNorm (n + 1) g = 1} where
  toFun x := ⟨x.val 0, by
    have h : ⇑x.val = fun _ ↦ x.val 0 := funext ((rotate_eq_self_iff hΘ).1 x.property)
    rw [← twistedProd_const, ← h, twistedProd_coe]⟩
  invFun g := ⟨mk (fun _ ↦ g.val) (by rw [twistedProd_const, g.property]),
    (rotate_eq_self_iff hΘ).2 fun _ ↦ by simp⟩
  left_inv x := Subtype.ext <| ext fun i ↦ by
    simpa using ((rotate_eq_self_iff hΘ).1 x.property i).symm
  right_inv g := Subtype.ext (by simp)

@[simp]
theorem coe_fixedEquiv (x : {x : NormOneTuple Θ (n + 1) // rotate hΘ x = x}) :
    (fixedEquiv hΘ x : G) = x.val 0 :=
  (rfl)

@[simp]
theorem coe_fixedEquiv_symm_apply (g : {g : G // Θ.twistedNorm (n + 1) g = 1}) (i : Fin (n + 1)) :
    ((fixedEquiv hΘ).symm g).val i = g :=
  (rfl)

end Rotate

end NormOneTuple

end MonoidHom
