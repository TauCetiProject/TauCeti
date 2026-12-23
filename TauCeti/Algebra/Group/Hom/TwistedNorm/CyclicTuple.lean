/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Logic.Equiv.Fin.Rotate
public import TauCeti.Algebra.Group.Action.TwistedConj
public import TauCeti.Algebra.Group.Hom.TwistedNorm.Basic
import TauCeti.Algebra.BigOperators.Group.List
import TauCeti.Logic.Equiv.Fin.Rotate
public import TauCeti.GroupTheory.FixedSubgroup

/-!
# Cyclic tuples of twisted norm one

Let `Θ` be an endomorphism of a group `G` with `Θ ^ r = 1`. The definition of the tuples and the
rotation need only a monoid in which left inverses are right inverses. The **norm-one tuples** are
the tuples `(g₀, …, g_{r-1})` with `g₀ * Θ g₁ * ⋯ * Θ ^ (r-1) g_{r-1} = 1`. Two actions are defined
on them:

* `G` acts by twisted conjugation `h • (g_i) = (h * g_i * (Θ h)⁻¹)`;
* the cyclic group `C_r` acts by the powers of the rotation `(g_i) ↦ (g_{i+1})`, a permutation
  whose `r`-th power is the identity.

The two actions commute. The tuples fixed by the rotation are the constant tuples `(g, …, g)` with
twisted norm `g * Θ g * ⋯ * Θ ^ (r-1) g = 1`. The constant tuple `1` is one of them, and its
stabilizer in `G` is the group `G^Θ` of fixed points of `Θ`. So the orbit of `1` is a copy of
`G ⧸ G^Θ` in the fixed tuples. Without its `G`-action, the set of norm-one tuples is a product of
`r - 1` copies of `G`.

Let `X` be the corresponding affine scheme. Fargues and Scholze resolve the coordinate ring
`O(X^{C_r})` of the full fixed locus of the rotation by coordinate rings of powers of `G`. The orbit
of `1` lies in this fixed locus and can be smaller. This file has the statements on points.

## Main definitions

* `MonoidHom.twistedProd`: the product `g₀ * Θ g₁ * ⋯ * Θ ^ (n-1) g_{n-1}` of a tuple.
* `MonoidHom.NormOneTuple`: the type of tuples with twisted product `1`.
* `MonoidHom.NormOneTuple.mulAction`: the action of `G` by twisted conjugation.
* `MonoidHom.NormOneTuple.rotate`: the rotation, with `MonoidHom.NormOneTuple.rotatePerm`, the same
  map as a permutation.

## Main results

* `MonoidHom.twistedProd_mul_mul_map_inv`: the entries `uᵢ gᵢ Θ(uᵢ₊₁)⁻¹` have the twisted product
  `u₀ P Θⁿ(uₙ)⁻¹`, where `P` is the twisted product of the `gᵢ`.
* `MonoidHom.map_twistedProd`: compatibility with intertwining homomorphisms.
* `MonoidHom.NormOneTuple.equivTail`: a norm-one tuple is determined by `g₁, …, g_{r-1}`, which are
  arbitrary.
* `MonoidHom.NormOneTuple.rotate_smul`: the two actions commute.
* `MonoidHom.NormOneTuple.iterate_rotate_eq_self`, `MonoidHom.NormOneTuple.rotatePerm_pow_eq_one`:
  the rotation has order dividing `r`.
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

/-- The defining formula of the twisted product, as the product of a list. -/
theorem twistedProd_def {n : ℕ} (g : Fin n → M) :
    Θ.twistedProd g = (List.ofFn fun i : Fin n ↦ (⇑Θ)^[(i : ℕ)] (g i)).prod :=
  (rfl)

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
  rw [twistedProd, twistedNorm_eq_list_prod_iterate, List.ofFn_eq_map,
    ← List.map_coe_finRange_eq_range, List.map_map]
  rfl

/-- The twisted product of a tuple whose only nontrivial entry is the first one is that entry. -/
@[simp]
theorem twistedProd_mulSingle_zero {n : ℕ} (x : M) :
    Θ.twistedProd (Pi.mulSingle 0 x : Fin (n + 1) → M) = x := by
  have h : Fin.tail (Pi.mulSingle 0 x : Fin (n + 1) → M) = fun _ ↦ 1 :=
    funext fun i ↦ Pi.mulSingle_eq_of_ne (Fin.succ_ne_zero i) x
  rw [twistedProd_succ, h, twistedProd_const, twistedNorm_one, map_one, mul_one,
    Pi.mulSingle_eq_same]

/-- A homomorphism `κ` intertwining `Θ` with `Θ'` carries twisted products for `Θ` to twisted
products for `Θ'`. -/
theorem map_twistedProd {N : Type*} [Monoid N] (κ : M →* N) {Θ : M →* M} {Θ' : N →* N}
    (h : ∀ x, κ (Θ x) = Θ' (κ x)) {n : ℕ} (g : Fin n → M) :
    κ (Θ.twistedProd g) = Θ'.twistedProd (κ ∘ g) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [twistedProd_succ, twistedProd_succ, map_mul, h, ih, Fin.comp_tail,
      Function.comp_apply]

/-- The **norm-one tuples** `(g₀, …, g_{n-1})` of an endomorphism `Θ`: those with
`g₀ * Θ g₁ * ⋯ * Θ ^ (n-1) g_{n-1} = 1`. -/
structure NormOneTuple (n : ℕ) where
  /-- The entries of a norm-one tuple. -/
  toFun : Fin n → M
  /-- The twisted product of the entries is `1`. -/
  twistedProd_toFun : Θ.twistedProd toFun = 1

end Monoid

section Group

variable {G : Type*} [Group G] (Θ : G →* G)

/-- Changing the entries of a tuple by `g i ↦ u i * g i * (Θ (u (i + 1)))⁻¹` changes the twisted
product only through the first and the last entry of `u`: the inner factors cancel. -/
theorem twistedProd_mul_mul_map_inv {n : ℕ} (u : Fin (n + 1) → G) (g : Fin n → G) :
    Θ.twistedProd (fun i ↦ u i.castSucc * g i * (Θ (u i.succ))⁻¹) =
      u 0 * Θ.twistedProd g * ((⇑Θ)^[n] (u (Fin.last n)))⁻¹ := by
  simpa only [twistedProd, iterate_map_mul, iterate_map_inv, Fin.val_castSucc, Fin.val_succ,
    Fin.val_zero, Fin.val_last, Function.iterate_succ_apply, Function.iterate_zero_apply] using
    List.prod_ofFn_mul_mul_inv (fun j ↦ (⇑Θ)^[j.val] (u j)) fun i ↦ (⇑Θ)^[i.val] (g i)

/-- Twisted conjugation of all entries by `h` carries the twisted product `P` to
`h * P * (Θ ^ n h)⁻¹`. -/
theorem twistedProd_mul_mul_inv {n : ℕ} (h : G) (g : Fin n → G) :
    Θ.twistedProd (fun i ↦ h * g i * (Θ h)⁻¹) = h * Θ.twistedProd g * ((⇑Θ)^[n] h)⁻¹ :=
  Θ.twistedProd_mul_mul_map_inv (fun _ ↦ h) g

/-- The twisted product of a rotated tuple. -/
theorem map_twistedProd_comp_finRotate {n : ℕ} (g : Fin (n + 1) → G) :
    Θ (Θ.twistedProd (g ∘ finRotate (n + 1))) =
      (g 0)⁻¹ * Θ.twistedProd g * (⇑Θ)^[n + 1] (g 0) := by
  rw [Fin.comp_finRotate_eq_snoc, twistedProd_snoc, map_mul, ← Function.iterate_succ_apply' (⇑Θ),
    twistedProd_succ, inv_mul_cancel_left]

end Group

namespace NormOneTuple

variable {M : Type*} [Monoid M] {Θ : M →* M} {n : ℕ}

instance : FunLike (NormOneTuple Θ n) (Fin n) M where
  coe := toFun
  coe_injective := fun x y h ↦ by cases x; cases y; congr

@[ext]
theorem ext {x y : NormOneTuple Θ n} (h : ∀ i, x i = y i) : x = y :=
  DFunLike.ext _ _ h

@[simp]
theorem twistedProd_coe (x : NormOneTuple Θ n) : Θ.twistedProd x = 1 :=
  x.twistedProd_toFun

@[simp]
theorem toFun_eq_coe (x : NormOneTuple Θ n) : x.toFun = ⇑x :=
  (rfl)

@[simp]
theorem coe_mk (g : Fin n → M) (hg : Θ.twistedProd g = 1) : ⇑(mk g hg) = g :=
  (rfl)

/-- The constant norm-one tuple `1`. -/
instance : One (NormOneTuple Θ n) where
  one := mk (fun _ ↦ 1) (by
    simp only [twistedProd_const, twistedNorm_eq_list_prod_iterate, iterate_map_one,
      List.prod_map_one])

@[simp]
theorem one_apply (i : Fin n) : (1 : NormOneTuple Θ n) i = 1 :=
  (rfl)

section Rotate

variable {M : Type*} [Monoid M] [IsDedekindFiniteMonoid M] {Θ : M →* M} {n : ℕ}
  (hΘ : ∀ x, (⇑Θ)^[n + 1] x = x)

include hΘ in
private theorem twistedProd_comp_finRotate (x : NormOneTuple Θ (n + 1)) :
    Θ.twistedProd (x ∘ finRotate (n + 1)) = 1 := by
  -- The iterate `Θ^[n + 1]` is `Θ^[n] ∘ Θ`.
  have hinj : Function.Injective Θ :=
    Function.LeftInverse.injective (g := (⇑Θ)^[n]) fun x => by
      rw [← Function.iterate_succ_apply]; exact hΘ x
  apply hinj
  rw [Fin.comp_finRotate_eq_snoc, twistedProd_snoc, map_mul, ← Function.iterate_succ_apply' (⇑Θ),
    hΘ, map_one, mul_eq_one_comm]
  exact (twistedProd_succ Θ x).symm.trans x.twistedProd_coe

/-- The rotation `(g_i) ↦ (g_{i+1})` of the norm-one tuples, where the index `i + 1` is taken
cyclically. -/
def rotate (x : NormOneTuple Θ (n + 1)) : NormOneTuple Θ (n + 1) :=
  mk (x ∘ finRotate (n + 1)) (by exact twistedProd_comp_finRotate hΘ x)

@[simp]
theorem rotate_apply (x : NormOneTuple Θ (n + 1)) (i : Fin (n + 1)) :
    rotate hΘ x i = x (i + 1) := by
  rw [rotate, coe_mk, Function.comp_apply, finRotate_apply]

@[simp]
theorem rotate_one : rotate hΘ (1 : NormOneTuple Θ (n + 1)) = 1 := by
  ext i
  simp

@[simp]
theorem iterate_rotate_apply (k : ℕ) (x : NormOneTuple Θ (n + 1)) (i : Fin (n + 1)) :
    (rotate hΘ)^[k] x i = x (i + (k : Fin (n + 1))) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', rotate_apply, ih, Nat.cast_succ, add_assoc, add_comm 1]

/-- The rotation of the tuples of length `n + 1` has order dividing `n + 1`. -/
@[simp]
theorem iterate_rotate_eq_self (x : NormOneTuple Θ (n + 1)) : (rotate hΘ)^[n + 1] x = x := by
  ext i
  rw [iterate_rotate_apply, Fin.natCast_self, add_zero]

/-- The rotation as a permutation of the norm-one tuples of length `n + 1`. The inverse is the
`n`-th iterate of the rotation. -/
def rotatePerm : Equiv.Perm (NormOneTuple Θ (n + 1)) where
  toFun := rotate hΘ
  invFun := (rotate hΘ)^[n]
  left_inv x := by rw [← Function.iterate_succ_apply, iterate_rotate_eq_self]
  right_inv x := by rw [← Function.iterate_succ_apply' (rotate hΘ), iterate_rotate_eq_self]

@[simp]
theorem rotatePerm_apply (x : NormOneTuple Θ (n + 1)) : rotatePerm hΘ x = rotate hΘ x :=
  (rfl)

@[simp]
theorem rotatePerm_symm_apply (x : NormOneTuple Θ (n + 1)) :
    (rotatePerm hΘ).symm x = (rotate hΘ)^[n] x :=
  (rfl)

/-- The permutation `rotatePerm` has order dividing `n + 1`, so its powers are an action of the
cyclic group of order `n + 1`. -/
@[simp]
theorem rotatePerm_pow_eq_one : rotatePerm hΘ ^ (n + 1) = 1 :=
  Equiv.ext fun x ↦ by
    rw [Equiv.Perm.coe_pow, Equiv.Perm.one_apply]
    exact iterate_rotate_eq_self hΘ x

/-- A tuple is fixed by the rotation exactly when it is constant. -/
theorem rotate_eq_self_iff {x : NormOneTuple Θ (n + 1)} :
    rotate hΘ x = x ↔ ∀ i, x i = x 0 := by
  refine ⟨fun h i ↦ ?_, fun h ↦ ext fun i ↦ by rw [rotate_apply, h, h i]⟩
  exact Fin.apply_eq_apply_of_forall_apply_finRotate_eq (x := ⇑x)
    (fun j ↦ DFunLike.congr_fun h j) i 0

/-- **The tuples fixed by the rotation** are the constant tuples `(g, …, g)` with twisted norm
`g * Θ g * ⋯ * Θ ^ n g = 1`. -/
def fixedEquiv :
    {x : NormOneTuple Θ (n + 1) // rotate hΘ x = x} ≃ {g : M // Θ.twistedNorm (n + 1) g = 1} where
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
    (fixedEquiv hΘ x : M) = x.val 0 :=
  (rfl)

@[simp]
theorem coe_fixedEquiv_symm_apply (g : {g : M // Θ.twistedNorm (n + 1) g = 1}) (i : Fin (n + 1)) :
    ((fixedEquiv hΘ).symm g).val i = g :=
  (rfl)

end Rotate

section Group

variable {G : Type*} [Group G] {Θ : G →* G} {n : ℕ}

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
  right_inv t := by simp only [coe_mk, Fin.tail_cons]

@[simp]
theorem equivTail_apply (x : NormOneTuple Θ (n + 1)) (i : Fin n) : equivTail x i = x i.succ :=
  (rfl)

@[simp]
theorem coe_equivTail_symm (t : Fin n → G) :
    ⇑(equivTail (Θ := Θ).symm t) = Fin.cons (Θ (Θ.twistedProd t))⁻¹ t :=
  (rfl)

section Action

variable (hΘ : ∀ x, (⇑Θ)^[n] x = x)

/-- The action of `G` on the norm-one tuples by twisted conjugation
`h • (g_i) = (h * g_i * (Θ h)⁻¹)`, for an endomorphism `Θ` with `Θ ^ n = 1`. Use
`letI := NormOneTuple.mulAction hΘ` to install it locally. -/
@[instance_reducible]
def mulAction : MulAction G (NormOneTuple Θ n) :=
  letI : MulAction G (Fin n → G) := @Pi.mulAction _ _ G _ fun _ ↦ Θ.twistedConjAction
  letI : SMul G (NormOneTuple Θ n) := ⟨fun h x ↦ mk (fun i ↦ h * x i * (Θ h)⁻¹) (by
    rw [twistedProd_mul_mul_inv, twistedProd_coe, hΘ, mul_one, mul_inv_cancel])⟩
  Function.Injective.mulAction (⇑) DFunLike.coe_injective fun h x ↦
    funext fun i ↦ (Θ.twistedConjAction_smul h (x i)).symm

@[simp]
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

/-- The rotation commutes with twisted conjugation. -/
theorem rotate_smul (hΘ : ∀ x, (⇑Θ)^[n + 1] x = x) (h : G) (x : NormOneTuple Θ (n + 1)) :
    letI := mulAction hΘ
    rotate hΘ (h • x) = h • rotate hΘ x := by
  ext i
  simp only [rotate_apply, mulAction_smul_apply]

end Group

end NormOneTuple

end MonoidHom
