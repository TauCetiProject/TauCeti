/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Group.Units.Equiv
public import TauCeti.Algebra.GroupAction.DistribMulActionHom

/-!
# Functions on `G × S` with vanishing marginals

Let a finite group `G` act on a finite set `S`, let `C` be an additive commutative group and let
`D` be a subset of `S`. We consider the functions `f : G → S → C` whose sums over each variable
vanish and with `f s w = 0` unless `s⁻¹ • w ∈ D`. The group `G` acts on them by
`(t • f) s w = f (t⁻¹ * s) (t⁻¹ • w)`. For `C = (1/N)ℤ/ℤ`, a Galois group `G` and a finite set `S`
of places, this is the character group of a finite group in the construction of global rigid gerbs.

The main result is a universal property: for a `G`-module `A`, the equivariant homomorphisms from
`A` to this module are the families `h : S → (A →+ C)` which are supported on `D`, sum to zero and
have vanishing norm. The family attached to `H` is `w a ↦ H a 1 w`.

## Main definitions

* `TauCeti.zeroMarginalSubgroup`: the functions with vanishing marginals, with the action of `G`.
* `TauCeti.normZeroSumSubgroup`: the families of homomorphisms with vanishing sum and norm.
* `TauCeti.zeroMarginalHomEquiv`: the additive equivalence of the universal property.

## References

* (Kaletha 2018a) T. Kaletha, *Global rigid inner forms and multiplicities of discrete automorphic
  representations*, Invent. Math. 213 (2018), 271–369,
  [arXiv:1501.01667v4](https://arxiv.org/abs/1501.01667v4), §3.3 and Lemma 3.3.2.
-/

public section

namespace TauCeti

variable (G : Type*) [Group G] [Fintype G] {S : Type*} [MulAction G S] [Fintype S]

section Functions

variable (C : Type*) [AddCommGroup C] (D : Set S)

/-- The functions `f : G → S → C` whose sum over each of the two variables vanishes and which
satisfy `f s w = 0` whenever `s⁻¹ • w ∉ D`. -/
def zeroMarginalSubgroup : AddSubgroup (G → S → C) where
  carrier := {f | (∀ s, ∑ w, f s w = 0) ∧ (∀ w, ∑ s, f s w = 0) ∧
    ∀ s w, s⁻¹ • w ∉ D → f s w = 0}
  zero_mem' := by simp
  add_mem' hf hg :=
    ⟨fun s ↦ by simp [Finset.sum_add_distrib, hf.1 s, hg.1 s],
      fun w ↦ by simp [Finset.sum_add_distrib, hf.2.1 w, hg.2.1 w],
      fun s w h ↦ by simp [hf.2.2 s w h, hg.2.2 s w h]⟩
  neg_mem' hf :=
    ⟨fun s ↦ by simp [hf.1 s], fun w ↦ by simp [hf.2.1 w], fun s w h ↦ by simp [hf.2.2 s w h]⟩

variable {G C D}

/-- Membership is the vanishing of both marginals and the support condition. -/
@[simp]
theorem mem_zeroMarginalSubgroup {f : G → S → C} :
    f ∈ zeroMarginalSubgroup G C D ↔ (∀ s, ∑ w, f s w = 0) ∧ (∀ w, ∑ s, f s w = 0) ∧
      ∀ s w, s⁻¹ • w ∉ D → f s w = 0 :=
  (Iff.rfl)

/-- Two functions with vanishing marginals are equal if they have the same values. -/
@[ext]
theorem zeroMarginalSubgroup_ext {f g : zeroMarginalSubgroup G C D}
    (h : ∀ s w, (f : G → S → C) s w = (g : G → S → C) s w) : f = g :=
  Subtype.ext (funext₂ h)

/-- The action `(t • f) s w = f (t⁻¹ * s) (t⁻¹ • w)` on functions with vanishing marginals. -/
instance : SMul G (zeroMarginalSubgroup G C D) where
  smul t f := ⟨fun s w ↦ (f : G → S → C) (t⁻¹ * s) (t⁻¹ • w),
    have hf := mem_zeroMarginalSubgroup.1 f.property
    mem_zeroMarginalSubgroup.2
      ⟨fun s ↦ (Equiv.sum_comp (MulAction.toPerm t⁻¹) ((f : G → S → C) (t⁻¹ * s))).trans (hf.1 _),
        fun w ↦ (Equiv.sum_comp (Equiv.mulLeft t⁻¹)
          fun s ↦ (f : G → S → C) s (t⁻¹ • w)).trans (hf.2.1 _),
        fun s w h ↦ hf.2.2 _ _ (by simpa [mul_smul] using h)⟩⟩

/-- The values of a translate of a function with vanishing marginals. -/
@[simp]
theorem zeroMarginalSubgroup_smul_apply (t : G) (f : zeroMarginalSubgroup G C D) (s : G) (w : S) :
    ((t • f : zeroMarginalSubgroup G C D) : G → S → C) s w =
      (f : G → S → C) (t⁻¹ * s) (t⁻¹ • w) :=
  (rfl)

instance : DistribMulAction G (zeroMarginalSubgroup G C D) where
  one_smul f := by ext; simp
  mul_smul t u f := by ext; simp [mul_assoc, mul_smul]
  smul_zero t := by ext; simp
  smul_add t f g := by ext; simp

end Functions

section Families

variable (A : Type*) [AddMonoid A] [DistribMulAction G A] (C : Type*) [AddCommGroup C] (D : Set S)

/-- The families `h : S → (A →+ C)` with vanishing sum and vanishing norm which are zero outside
`D`. The norm condition says `∑ s, h (s⁻¹ • w) (s⁻¹ • a) = 0` for all `w` and `a`. -/
def normZeroSumSubgroup : AddSubgroup (S → A →+ C) where
  carrier := {h | ∑ w, h w = 0 ∧ (∀ w a, ∑ s : G, h (s⁻¹ • w) (s⁻¹ • a) = 0) ∧
    ∀ w ∉ D, h w = 0}
  zero_mem' := by simp
  add_mem' hf hg :=
    ⟨by simp [Finset.sum_add_distrib, hf.1, hg.1],
      fun w a ↦ by simp [Finset.sum_add_distrib, hf.2.1 w a, hg.2.1 w a],
      fun w h ↦ by simp [hf.2.2 w h, hg.2.2 w h]⟩
  neg_mem' hf :=
    ⟨by simp [hf.1], fun w a ↦ by simp [hf.2.1 w a], fun w h ↦ by simp [hf.2.2 w h]⟩

variable {G A C D}

/-- Membership is the vanishing of the sum and the norm and the support condition. -/
@[simp]
theorem mem_normZeroSumSubgroup {h : S → A →+ C} :
    h ∈ normZeroSumSubgroup G A C D ↔ ∑ w, h w = 0 ∧
      (∀ w a, ∑ s : G, h (s⁻¹ • w) (s⁻¹ • a) = 0) ∧ ∀ w ∉ D, h w = 0 :=
  (Iff.rfl)

omit [DistribMulAction G A] [AddMonoid A] in
/-- The values at `1` determine an equivariant map to functions with vanishing marginals. -/
theorem zeroMarginalSubgroup_apply_inv_smul {F X : Type*} [MulAction G X]
    [FunLike F X (zeroMarginalSubgroup G C D)]
    [MulActionHomClass F G X (zeroMarginalSubgroup G C D)] (H : F) (x : X) (s : G) (w : S) :
    (H (s⁻¹ • x) : G → S → C) 1 (s⁻¹ • w) = (H x : G → S → C) s w := by
  simp [map_smul]

variable (G A C D)

/-- **Universal property** of the functions with vanishing marginals: an equivariant homomorphism
`H` from `A` corresponds to the family `w a ↦ H a 1 w`, and a family `h` to the homomorphism
`a s w ↦ h (s⁻¹ • w) (s⁻¹ • a)`. -/
def zeroMarginalHomEquiv :
    (A →+[G] zeroMarginalSubgroup G C D) ≃+ normZeroSumSubgroup G A C D where
  toFun H := ⟨fun w ↦
      { toFun := fun a ↦ (H a : G → S → C) 1 w
        map_zero' := by simp
        map_add' := by simp },
    mem_normZeroSumSubgroup.2 <| by
      have hH a := mem_zeroMarginalSubgroup.1 (H a).property
      refine ⟨?_, fun w a ↦ ?_, fun w hw ↦ ?_⟩
      · ext a
        simpa using (hH a).1 1
      · simpa [zeroMarginalSubgroup_apply_inv_smul] using (hH a).2.1 w
      · ext a
        exact (hH a).2.2 1 w (by simpa using hw)⟩
  invFun h :=
    have hh := mem_normZeroSumSubgroup.1 h.property
    { toFun := fun a ↦ ⟨fun s w ↦ (h : S → A →+ C) (s⁻¹ • w) (s⁻¹ • a),
        mem_zeroMarginalSubgroup.2 ⟨fun s ↦ by
          refine (Equiv.sum_comp (MulAction.toPerm s⁻¹)
            fun w ↦ (h : S → A →+ C) w (s⁻¹ • a)).trans ?_
          rw [← sum_apply, hh.1, zero_apply],
        fun w ↦ hh.2.1 w a,
        fun s w hw ↦ by simp [hh.2.2 _ hw]⟩⟩
      map_zero' := by ext; simp
      map_add' := fun a b ↦ by ext; simp [smul_add]
      map_smul' := fun t a ↦ by ext; simp [mul_smul] }
  left_inv H := by
    ext a s w
    exact zeroMarginalSubgroup_apply_inv_smul H a s w
  right_inv h := by
    refine Subtype.ext (funext fun w ↦ AddMonoidHom.ext fun a ↦ ?_)
    -- The left-hand side is the value of the two maps above by definition only.
    change (h : S → A →+ C) ((1 : G)⁻¹ • w) ((1 : G)⁻¹ • a) = (h : S → A →+ C) w a
    simp
  map_add' _ _ := (rfl)

variable {G A C D}

/-- The family of an equivariant homomorphism consists of its values at `1`. -/
@[simp]
theorem _root_.DistribMulActionHom.zeroMarginalHomEquiv_apply_apply
    (H : A →+[G] zeroMarginalSubgroup G C D) (w : S) (a : A) :
    (zeroMarginalHomEquiv G A C D H : S → A →+ C) w a = (H a : G → S → C) 1 w :=
  (rfl)

/-- The values of the equivariant homomorphism of a family. -/
@[simp]
theorem zeroMarginalHomEquiv_symm_apply_apply (h : normZeroSumSubgroup G A C D) (a : A) (s : G)
    (w : S) :
    (((zeroMarginalHomEquiv G A C D).symm h a : zeroMarginalSubgroup G C D) : G → S → C) s w =
      (h : S → A →+ C) (s⁻¹ • w) (s⁻¹ • a) :=
  (rfl)

end Families

end TauCeti
