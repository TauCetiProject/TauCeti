/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Commutator
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Affine equivalences

This file records computations with affine equivalences. In particular, identifying the
commutator of two homotheties as a translation supports affine representations that detect
infinite-order elements, such as those used for Euclidean triangle groups.

The group `P ≃ᵃ[k] P` of affine automorphisms of an affine space `P` over a `k`-module `V` acts on
`P` by evaluation, as `Equiv.Perm.applyMulAction` and `Homeomorph.applyMulAction` do for
permutations and homeomorphisms. The translations `AffineEquiv.constVAdd k P v` form a copy of
`V` in it, the kernel of the linear part `AffineEquiv.linearHom`, and they act on `P` transitively
and freely. The corresponding statements for integral affine maps of a lattice are
`IntegralAffineEquiv.constVAddHom_injective` and `IntegralAffineEquiv.ker_latticeEquivHom`.
An affine automorphism `g` fixes a point `a` exactly when `g = AffineEquiv.ofLinearEquiv g.linear
a a`, so taking linear parts identifies the stabilizer of `a` with `V ≃ₗ[k] V`; when `P` is the
module `V` itself and `a = 0`, the stabilizer consists of the maps `e.toAffineEquiv`.

## Main definitions

* `AffineEquiv.semidirectSubgroup`: for a group `W` of linear automorphisms of a module `V` and a
  `W`-stable additive subgroup `L`, the affine automorphisms with linear part in `W` and
  translation part in `L`, a copy of the semidirect product `L ⋊ W` in the affine group.
* `AffineEquiv.applyMulAction`: the action of the group `P ≃ᵃ[k] P` of affine automorphisms of an
  affine space `P` on `P` by evaluation, with `AffineEquiv.smul_def`. It is faithful
  (`AffineEquiv.applyFaithfulSMul`) and transitive.
* `TauCeti.affineEquivStabilizerMulEquiv`: the isomorphism from the stabilizer of a point in
  `P ≃ᵃ[k] P` to `V ≃ₗ[k] V`.
* `AffineEquiv.equivProdUnits`: the affine self-equivalences `x ↦ a * x + b` of a commutative ring
  `R` correspond to their coefficients `(b, a) : R × Rˣ`.
* `AffineEquiv.toGL`: the embedding of the affine group of a commutative ring `R` into
  `GL (Fin 2) R` sending `x ↦ a * x + b` to the matrix `!![a, b; 0, 1]`.

## Main results

* `AffineEquiv.semidirectSubgroup_top`: `AffineEquiv.semidirectSubgroup W ⊤` is the preimage of
  `W` under the linear part.
* `AffineEquiv.apply_eq_linear_vsub_vadd`: an affine equivalence is determined by its linear part
  and its value at a base point, `f x = f.linear (x -ᵥ a) +ᵥ f a`.
* `AffineEquiv.trans_constVAdd_vsub_eq_of_linear_eq`: two affine equivalences with the same linear
  part differ by a translation.
* `AffineEquiv.apply_eq_linear_add`: an affine equivalence between modules is its linear part
  followed by the translation by the image of `0`.
* `AffineEquiv.map_add_eq_add_linear`: `f (x + v) = f x + f.linear v` for an affine equivalence `f`
  between modules.
* `AffineEquiv.linear_vsub_inv_apply`: `h.linear (p -ᵥ h⁻¹ p) = h p -ᵥ p` for an affine
  automorphism `h`.
* `AffineEquiv.linear_mul`: the linear part of a product is the product of the linear parts.
* `AffineEquiv.toAffineEquiv_linear_eq_self_iff`: an affine equivalence `g` between modules is
  `g.linear.toAffineEquiv` if and only if `g 0 = 0`.
* `AffineEquiv.ofLinearEquiv_linear_eq_self_iff`: an affine automorphism `g` sends `a` to `b` if
  and only if `g = AffineEquiv.ofLinearEquiv g.linear a b`.
* `AffineEquiv.constVAddHom_injective`, `AffineEquiv.ker_linearHom`: the translations form a copy
  of `V`, which is the kernel of the linear part; it is a normal subgroup.
* The instances `MulAction.IsPretransitive (AffineEquiv.constVAddHom k P).range P` and
  `IsCancelSMul (AffineEquiv.constVAddHom k P).range P`: the translations act regularly on `P`.
* `AffineEquiv.linearHom_surjective`: every linear automorphism is a linear part.
* `AffineEquiv.mul_mul_inv_apply_of_apply_eq_sub_smul`: conjugation by `g` carries the affine
  reflection `x ↦ x - ℓ x • v` to the one with equation `ℓ ∘ g⁻¹` and direction `g.linear v`.
* `AffineEquiv.mul_constVAdd_mul_inv`: conjugation by `g` carries the translation by `v` to the
  translation by `g.linear v`.
* `AffineEquiv.autCongr`: conjugation by an affine equivalence `e : P₁ ≃ᵃ[k] P₂`, as an isomorphism
  `(P₁ ≃ᵃ[k] P₁) ≃* (P₂ ≃ᵃ[k] P₂)`. It carries the translation by `v` to the translation by
  `e.linear v` (`AffineEquiv.autCongr_constVAdd`), and the group of translations of `P₁` onto that
  of `P₂` (`AffineEquiv.map_autCongr_range_constVAddHom`).
* `AffineEquiv.dotAction`: the dot action `f ⬝ x = f (x + ρ) - ρ` on affine automorphisms of a
  module, the conjugation by the translation by `-ρ`; it keeps linear parts
  (`AffineEquiv.linear_dotAction`) and fixes translations (`AffineEquiv.dotAction_constVAdd`).
* `TauCeti.coe_stabilizer_affineEquiv`, `TauCeti.coe_stabilizer_affineEquiv_zero`: the stabilizer
  of `a` in `P ≃ᵃ[k] P` is the range of `e ↦ AffineEquiv.ofLinearEquiv e a a`, and the stabilizer
  of `0` in `V ≃ᵃ[k] V` is the range of `LinearEquiv.toAffineEquiv`.
* `AffineEquiv.apply_eq_linear_one_mul_add`: an affine self-equivalence of a commutative ring is
  `x ↦ a * x + b`.
* `AffineEquiv.eq_homothetyUnitsMulHom_of_linear_one_ne_one`: an affine self-equivalence
  `x ↦ a * x + b` of a field with `a ≠ 1` is a homothety about its fixed point.
* `TauCeti.AffineEquiv.commutatorElement_homothetyUnitsMulHom`: the commutator of
  homotheties about two points is a translation.
-/

public section

open scoped commutatorElement

namespace AffineEquiv

variable {k V₁ V₂ : Type*} [Ring k] [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂]
  [Module k V₂]

/-- An affine equivalence is determined by its linear part and its value at a base point `a`:
`f x = f.linear (x -ᵥ a) +ᵥ f a`. -/
theorem apply_eq_linear_vsub_vadd {P₁ P₂ : Type*} [AddTorsor V₁ P₁] [AddTorsor V₂ P₂]
    (f : P₁ ≃ᵃ[k] P₂) (a x : P₁) : f x = f.linear (x -ᵥ a) +ᵥ f a := by
  rw [← f.map_vadd, vsub_vadd]

/-- Two affine equivalences with the same linear part differ by the translation by the difference of
their values at any point `a`. -/
theorem trans_constVAdd_vsub_eq_of_linear_eq {P₁ P₂ : Type*} [AddTorsor V₁ P₁] [AddTorsor V₂ P₂]
    {f g : P₁ ≃ᵃ[k] P₂} (h : f.linear = g.linear) (a : P₁) :
    g.trans (constVAdd k P₂ (f a -ᵥ g a)) = f :=
  AffineEquiv.ext fun x ↦ by
    rw [trans_apply, constVAdd_apply, apply_eq_linear_vsub_vadd g a x,
      apply_eq_linear_vsub_vadd f a x, h, vadd_comm, vsub_vadd]

/-- An affine equivalence between modules is its linear part followed by the translation by
`f 0`; this is `AffineMap.decomp` evaluated at a point. -/
theorem apply_eq_linear_add (f : V₁ ≃ᵃ[k] V₂) (x : V₁) : f x = f.linear x + f 0 :=
  congrFun f.toAffineMap.decomp x

/-- An affine equivalence between modules sends `x + v` to `f x + f.linear v`. This is
`AffineEquiv.map_vadd` for modules. -/
theorem map_add_eq_add_linear (f : V₁ ≃ᵃ[k] V₂) (x v : V₁) : f (x + v) = f x + f.linear v := by
  rw [add_comm, ← vadd_eq_add, f.map_vadd, vadd_eq_add, add_comm]

/-- The linear part of an affine automorphism `h` carries the displacement `p -ᵥ h⁻¹ p` of `h⁻¹ p`
to the displacement `h p -ᵥ p` of `p`. -/
theorem linear_vsub_inv_apply {P₁ : Type*} [AddTorsor V₁ P₁] (h : P₁ ≃ᵃ[k] P₁) (p : P₁) :
    h.linear (p -ᵥ h⁻¹ p) = h p -ᵥ p := by
  simpa [inv_def] using h.toAffineMap.linear_apply_vsub p (h⁻¹ p)

/-- The linear part of a product of affine automorphisms is the product of the linear parts. -/
@[simp]
theorem linear_mul {P₁ : Type*} [AddTorsor V₁ P₁] (f g : P₁ ≃ᵃ[k] P₁) :
    (f * g).linear = f.linear * g.linear := by
  simpa only [linearHom_apply] using map_mul linearHom f g

/-- The inverse of an affine equivalence `f` between modules sends `0` to
`f.linear.symm (-f 0)`. -/
theorem symm_apply_zero (f : V₁ ≃ᵃ[k] V₂) : f.symm 0 = f.linear.symm (-f 0) := by
  rw [LinearEquiv.eq_symm_apply]
  exact eq_neg_of_add_eq_zero_left (by rw [← apply_eq_linear_add, apply_symm_apply])

/-- Conjugating an affine map `x ↦ x - ℓ x • v` of a module, such as the affine reflection with
equation `ℓ`, by an affine automorphism `g` gives the map `x ↦ x - ℓ (g.symm x) • g.linear v`. -/
theorem mul_mul_inv_apply_of_apply_eq_sub_smul (g : V₁ ≃ᵃ[k] V₁) (ℓ : V₁ →ᵃ[k] k) (v : V₁)
    {s : V₁ ≃ᵃ[k] V₁} (hs : ∀ x, s x = x - ℓ x • v) (x : V₁) :
    (g * s * g⁻¹) x = x - ℓ (g.symm x) • g.linear v :=
  calc (g * s * g⁻¹) x = g (g.symm x - ℓ (g.symm x) • v) := by simp [mul_def, inv_def, hs]
    _ = x - ℓ (g.symm x) • g.linear v := by
      rw [apply_eq_linear_add, map_sub, map_smul, sub_add_eq_add_sub, ← apply_eq_linear_add,
        apply_symm_apply]

/-- **The semidirect product `L ⋊ W` in the affine group.** For a group `W` of linear automorphisms
of a module `V` and an additive subgroup `L` stable under `W`, the affine automorphisms of `V`
whose linear part lies in `W` and whose translation part `f 0` lies in `L`. -/
def semidirectSubgroup (W : Subgroup (V₁ ≃ₗ[k] V₁)) (L : AddSubgroup V₁)
    (hL : ∀ w ∈ W, ∀ v ∈ L, w v ∈ L) : Subgroup (V₁ ≃ᵃ[k] V₁) where
  carrier := {f | f.linear ∈ W ∧ f 0 ∈ L}
  one_mem' := ⟨by rw [← linearHom_apply, map_one]; exact one_mem W, by simp [zero_mem L]⟩
  mul_mem' := by
    rintro f g ⟨hf, hf0⟩ ⟨hg, hg0⟩
    refine ⟨by rw [linear_mul]; exact mul_mem hf hg, ?_⟩
    rw [coe_mul, Function.comp_apply, apply_eq_linear_add f (g 0)]
    exact add_mem (hL _ hf _ hg0) hf0
  inv_mem' := by
    rintro f ⟨hf, hf0⟩
    have hlin : f⁻¹.linear = f.linear⁻¹ := by rw [← linearHom_apply, map_inv, linearHom_apply]
    refine ⟨hlin ▸ inv_mem hf, ?_⟩
    rw [inv_def, symm_apply_zero, ← LinearEquiv.coe_inv]
    exact hL _ (inv_mem hf) _ (neg_mem hf0)

@[simp]
theorem mem_semidirectSubgroup_iff {W : Subgroup (V₁ ≃ₗ[k] V₁)} {L : AddSubgroup V₁}
    {hL : ∀ w ∈ W, ∀ v ∈ L, w v ∈ L} {f : V₁ ≃ᵃ[k] V₁} :
    f ∈ semidirectSubgroup W L hL ↔ f.linear ∈ W ∧ f 0 ∈ L :=
  Iff.rfl

/-- When every translation part is allowed, `AffineEquiv.semidirectSubgroup W ⊤` is the group of
affine automorphisms with linear part in `W`, the preimage of `W` under the linear part
`AffineEquiv.linearHom`. -/
@[simp]
theorem semidirectSubgroup_top {W : Subgroup (V₁ ≃ₗ[k] V₁)}
    {hL : ∀ w ∈ W, ∀ v ∈ (⊤ : AddSubgroup V₁), w v ∈ (⊤ : AddSubgroup V₁)} :
    semidirectSubgroup W ⊤ hL = W.comap linearHom :=
  Subgroup.ext fun f ↦ by
    rw [mem_semidirectSubgroup_iff, Subgroup.mem_comap, linearHom_apply,
      and_iff_left (AddSubgroup.mem_top _)]

/-- An affine equivalence `g` between modules is the affine map of its linear part if and only if
it sends `0` to `0`. -/
@[simp]
theorem toAffineEquiv_linear_eq_self_iff {g : V₁ ≃ᵃ[k] V₂} :
    g.linear.toAffineEquiv = g ↔ g 0 = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ AffineEquiv.ext fun x ↦ ?_⟩
  · rw [← h, LinearEquiv.coe_toAffineEquiv, map_zero]
  · rw [LinearEquiv.coe_toAffineEquiv, g.apply_eq_linear_add x, h, add_zero]

section Action

variable {V P : Type*} [AddCommGroup V] [Module k V] [AddTorsor V P]

/-- The group `P ≃ᵃ[k] P` of affine automorphisms of an affine space `P` acts on `P` by
evaluation. This is the analogue of `Equiv.Perm.applyMulAction` and
`Homeomorph.applyMulAction`. -/
instance applyMulAction : MulAction (P ≃ᵃ[k] P) P where
  smul g x := g x
  one_smul x := congrFun (coe_one (k := k) (P₁ := P)) x
  mul_smul g h x := congrFun (coe_mul g h) x

/-- An affine automorphism `g` of `P` acts on a point `x` by `g • x = g x`. -/
@[simp]
theorem smul_def (g : P ≃ᵃ[k] P) (x : P) : g • x = g x := (rfl)

/-- `AffineEquiv.applyMulAction` is faithful. -/
instance applyFaithfulSMul : FaithfulSMul (P ≃ᵃ[k] P) P where
  eq_of_smul_eq_smul h := AffineEquiv.ext fun x ↦ by simpa only [smul_def] using h x

end Action

section Translation

variable {V P : Type*} [AddCommGroup V] [Module k V] [AddTorsor V P]

/-- The affine automorphism `AffineEquiv.ofLinearEquiv e a b` with linear part `e` sends the point
`a` to the point `b`. -/
theorem ofLinearEquiv_apply_self (e : V ≃ₗ[k] V) (a b : P) : ofLinearEquiv e a b a = b := by
  rw [ofLinearEquiv_apply, vsub_self, map_zero, zero_vadd]

/-- An affine automorphism `g` of an affine space sends a point `a` to a point `b` if and only if
it is the affine automorphism with linear part `g.linear` sending `a` to `b`. -/
@[simp]
theorem ofLinearEquiv_linear_eq_self_iff {g : P ≃ᵃ[k] P} {a b : P} :
    ofLinearEquiv g.linear a b = g ↔ g a = b := by
  refine ⟨fun h ↦ ?_, fun h ↦ toAffineMap_injective (AffineMap.ext_linear ?_ (p := a) ?_)⟩
  · rw [← h, ofLinearEquiv_apply_self]
  · simp only [linear_toAffineMap, linear_ofLinearEquiv]
  · simp only [coe_toAffineMap, ofLinearEquiv_apply_self, h]

variable (k P)

/-- The homomorphism `AffineEquiv.constVAddHom k P` sending a vector `v` to the translation of
the affine space `P` by `v` is injective. -/
theorem constVAddHom_injective : Function.Injective (constVAddHom k P) := by
  intro v w h
  obtain ⟨x⟩ := AddTorsor.nonempty (G := V) (P := P)
  have hx : v.toAdd +ᵥ x = w.toAdd +ᵥ x := by
    simpa only [constVAddHom_apply, constVAdd_apply] using DFunLike.congr_fun h x
  exact Multiplicative.toAdd.injective (vadd_right_cancel x hx)

/-- The kernel of the linear part `AffineEquiv.linearHom` on the affine automorphisms of an
affine space `P` is the group of translations, the range of `AffineEquiv.constVAddHom k P`. -/
theorem ker_linearHom :
    (linearHom : (P ≃ᵃ[k] P) →* V ≃ₗ[k] V).ker = (constVAddHom k P).range := by
  ext g
  rw [MonoidHom.mem_ker, MonoidHom.mem_range, linearHom_apply]
  refine ⟨fun hg ↦ ?_, ?_⟩
  · obtain ⟨a⟩ := AddTorsor.nonempty (G := V) (P := P)
    refine ⟨Multiplicative.ofAdd (g a -ᵥ a),
      toAffineMap_injective (AffineMap.ext_linear ?_ (p := a) ?_)⟩
    · simp only [constVAddHom_apply, linear_toAffineMap, linear_constVAdd, hg,
        LinearEquiv.one_eq_refl]
    · simp only [constVAddHom_apply, coe_toAffineMap, constVAdd_apply, toAdd_ofAdd, vsub_vadd]
  · rintro ⟨v, rfl⟩
    simp only [constVAddHom_apply, linear_constVAdd, LinearEquiv.one_eq_refl]

/-- The translations form a normal subgroup of the group of affine automorphisms of an affine
space. -/
instance : (constVAddHom k P).range.Normal :=
  ker_linearHom k P ▸ MonoidHom.normal_ker _

/-- The translations act transitively on an affine space. -/
instance : MulAction.IsPretransitive (constVAddHom k P).range P where
  exists_smul_eq x y :=
    ⟨⟨constVAddHom k P (Multiplicative.ofAdd (y -ᵥ x)), MonoidHom.mem_range.mpr ⟨_, rfl⟩⟩, by
      simp only [Subgroup.mk_smul, smul_def, constVAddHom_apply, constVAdd_apply, toAdd_ofAdd,
        vsub_vadd]⟩

/-- The group of affine automorphisms of an affine space acts transitively on it, since the
translations already do. -/
instance : MulAction.IsPretransitive (P ≃ᵃ[k] P) P :=
  MulAction.IsPretransitive.of_smul_eq (M := (constVAddHom k P).range) Subtype.val
    (Subgroup.smul_def _ _).symm

/-- The translations act freely on an affine space: a translation fixing a point is the
identity. -/
instance : IsCancelSMul (constVAddHom k P).range P :=
  isCancelSMul_iff_eq_one_of_smul_eq.mpr fun g x h ↦ by
    obtain ⟨v, hv⟩ := MonoidHom.mem_range.mp g.property
    have hx : v.toAdd +ᵥ x = (0 : V) +ᵥ x := by
      simpa only [Subgroup.smul_def, ← hv, smul_def, constVAddHom_apply, constVAdd_apply,
        zero_vadd] using h
    have h1 : v = 1 := Multiplicative.toAdd.injective (vadd_right_cancel x hx)
    exact Subtype.ext (by rw [← hv, h1, map_one, Subgroup.coe_one])

/-- Every linear automorphism of `V` is the linear part of an affine automorphism of an affine
space `P` over `V`. -/
theorem linearHom_surjective :
    Function.Surjective (linearHom : (P ≃ᵃ[k] P) →* V ≃ₗ[k] V) := fun e ↦ by
  obtain ⟨a⟩ := AddTorsor.nonempty (G := V) (P := P)
  exact ⟨ofLinearEquiv e a a, by rw [linearHom_apply, linear_ofLinearEquiv]⟩

variable {k P}

/-- Conjugating the translation by `v` by an affine automorphism `g` of an affine space gives the
translation by `g.linear v`. -/
@[simp]
theorem mul_constVAdd_mul_inv (g : P ≃ᵃ[k] P) (v : V) :
    g * constVAdd k P v * g⁻¹ = constVAdd k P (g.linear v) := by
  ext x
  simp [inv_def]

end Translation

section AutCongr

variable {P₁ P₂ : Type*} [AddTorsor V₁ P₁] [AddTorsor V₂ P₂]

/-- Conjugation by an affine equivalence `e : P₁ ≃ᵃ[k] P₂`, as an isomorphism between the groups
of affine automorphisms of `P₁` and of `P₂`: `f` is sent to `e ∘ f ∘ e.symm`. It is the counterpart
for affine equivalences of `LinearEquiv.autCongr` and of Mathlib's `Equiv.permCongrHom`. -/
def autCongr (e : P₁ ≃ᵃ[k] P₂) : (P₁ ≃ᵃ[k] P₁) ≃* (P₂ ≃ᵃ[k] P₂) where
  toFun f := (e.symm.trans f).trans e
  invFun g := (e.trans g).trans e.symm
  left_inv f := by ext; simp
  right_inv g := by ext; simp
  map_mul' f g := by ext; simp

/-- Conjugating `f` by `e` sends `x` to `e (f (e.symm x))`. -/
@[simp]
theorem autCongr_apply_apply (e : P₁ ≃ᵃ[k] P₂) (f : P₁ ≃ᵃ[k] P₁) (x : P₂) :
    autCongr e f x = e (f (e.symm x)) :=
  (rfl)

/-- The inverse of conjugation by `e` is conjugation by `e.symm`. -/
@[simp]
theorem autCongr_symm (e : P₁ ≃ᵃ[k] P₂) : (autCongr e).symm = autCongr e.symm :=
  (rfl)

/-- Conjugation by the identity affine equivalence is the identity isomorphism. -/
@[simp]
theorem autCongr_refl : autCongr (refl k P₁) = MulEquiv.refl (P₁ ≃ᵃ[k] P₁) := by
  ext
  simp

/-- Conjugating by `e₁` and then by `e₂` is conjugating by the composite `e₁.trans e₂`. -/
@[simp]
theorem autCongr_trans {V₃ P₃ : Type*} [AddCommGroup V₃] [Module k V₃] [AddTorsor V₃ P₃]
    (e₁ : P₁ ≃ᵃ[k] P₂) (e₂ : P₂ ≃ᵃ[k] P₃) :
    (autCongr e₁).trans (autCongr e₂) = autCongr (e₁.trans e₂) := by
  ext f x
  -- Both sides send `x` to `e₂ (e₁ (f (e₁.symm (e₂.symm x))))`.
  rfl

/-- The linear part of the conjugate of `f` by `e` sends `v` to
`e.linear (f.linear (e.linear.symm v))`. -/
@[simp]
theorem linear_autCongr_apply (e : P₁ ≃ᵃ[k] P₂) (f : P₁ ≃ᵃ[k] P₁) (v : V₂) :
    (autCongr e f).linear v = e.linear (f.linear (e.linear.symm v)) :=
  (rfl)

/-- Conjugating the translation by `v` by an affine equivalence `e` gives the translation by
`e.linear v`. -/
@[simp]
theorem autCongr_constVAdd (e : P₁ ≃ᵃ[k] P₂) (v : V₁) :
    autCongr e (constVAdd k P₁ v) = constVAdd k P₂ (e.linear v) := by
  ext x
  simp

/-- Conjugation by an affine equivalence from `P₁` to `P₂` carries the group of translations of
`P₁` onto the group of translations of `P₂`. -/
@[simp]
theorem map_autCongr_range_constVAddHom (e : P₁ ≃ᵃ[k] P₂) :
    (constVAddHom k P₁).range.map (autCongr e : (P₁ ≃ᵃ[k] P₁) →* P₂ ≃ᵃ[k] P₂) =
      (constVAddHom k P₂).range := by
  ext g
  simp only [Subgroup.mem_map, MonoidHom.mem_range, exists_exists_eq_and, constVAddHom_apply,
    MonoidHom.coe_ofClass, autCongr_constVAdd]
  exact ⟨fun ⟨v, h⟩ ↦ ⟨.ofAdd (e.linear v.toAdd), h⟩,
    fun ⟨v, h⟩ ↦ ⟨.ofAdd (e.linear.symm v.toAdd), by simpa using h⟩⟩

end AutCongr

section DotAction

variable {V : Type*} [AddCommGroup V] [Module k V]

/-- **The dot action** `f ⬝ x = f (x + ρ) - ρ` of an affine automorphism of a module: `f`
conjugated by the translation by `-ρ`, as a group homomorphism. -/
def dotAction (ρ : V) : (V ≃ᵃ[k] V) →* (V ≃ᵃ[k] V) :=
  (autCongr (constVAdd k V (-ρ))).toMonoidHom

@[simp]
theorem dotAction_apply (ρ : V) (f : V ≃ᵃ[k] V) (x : V) :
    dotAction ρ f x = f (x + ρ) - ρ := by
  simp [dotAction, vadd_eq_add, add_comm, sub_eq_neg_add]

/-- The dot action keeps the linear part. -/
@[simp]
theorem linear_dotAction (ρ : V) (f : V ≃ᵃ[k] V) : (dotAction ρ f).linear = f.linear := by
  ext v
  simp [dotAction]

/-- The dot action fixes the translations. -/
@[simp]
theorem dotAction_constVAdd (ρ v : V) : dotAction ρ (constVAdd k V v) = constVAdd k V v := by
  simp [dotAction]

end DotAction

section Ring

variable {R : Type*}

/-- The linear coefficient `f.linear 1` of an affine self-equivalence of a nontrivial ring is
nonzero. -/
theorem linear_one_ne_zero [Ring R] [Nontrivial R] (f : R ≃ᵃ[R] R) : f.linear 1 ≠ 0 :=
  f.linear.map_ne_zero_iff.2 one_ne_zero

variable [CommRing R]

/-- The linear part of an affine self-equivalence of a commutative ring is multiplication by
`f.linear 1`. -/
theorem linear_apply_eq_linear_one_mul (f : R ≃ᵃ[R] R) (x : R) : f.linear x = f.linear 1 * x := by
  simpa [mul_comm] using f.linear.map_smul x 1

/-- An affine self-equivalence of a commutative ring is `x ↦ a * x + b`, with `a = f.linear 1` and
`b = f 0`. -/
theorem apply_eq_linear_one_mul_add (f : R ≃ᵃ[R] R) (x : R) : f x = f.linear 1 * x + f 0 := by
  rw [apply_eq_linear_add f x, linear_apply_eq_linear_one_mul]

/-- The linear coefficient `f.linear 1` of an affine self-equivalence of a commutative ring is a
unit, with inverse `f.linear.symm 1`. -/
theorem isUnit_linear_one (f : R ≃ᵃ[R] R) : IsUnit (f.linear 1) :=
  IsUnit.of_mul_eq_one (f.linear.symm 1) <| by
    rw [← linear_apply_eq_linear_one_mul, LinearEquiv.apply_symm_apply]

/-- The homothety with ratio `a` about `c` in a commutative ring is `z ↦ c + a * (z - c)`. -/
theorem homothetyUnitsMulHom_apply_ring (c : R) (a : Rˣ) (z : R) :
    homothetyUnitsMulHom c a z = c + a * (z - c) := by
  rw [coe_homothetyUnitsMulHom_apply, AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add,
    smul_eq_mul, add_comm]

/-- **The coefficients of an affine self-equivalence of a commutative ring.** The affine
self-equivalences of `R` are the maps `x ↦ a * x + b` with `a` a unit, and this equivalence sends
such a map to `(b, a)` (`AffineEquiv.equivProdUnits_symm_apply`). -/
noncomputable def equivProdUnits : (R ≃ᵃ[R] R) ≃ R × Rˣ where
  toFun f := (f 0, f.isUnit_linear_one.unit)
  invFun p := constVAdd R R p.1 * homothetyUnitsMulHom 0 p.2
  left_inv f := by
    ext x
    simp [AffineMap.homothety_apply, f.apply_eq_linear_one_mul_add x, add_comm]
  right_inv p := by
    set f := constVAdd R R p.1 * homothetyUnitsMulHom (0 : R) p.2
    have hf (x : R) : f x = p.2 * x + p.1 := by
      simp [f, AffineMap.homothety_apply, add_comm]
    -- The linear coefficient is the difference of the values at `1` and `0`.
    have h1 : f.linear 1 = p.2 := by simpa [hf] using (f.apply_eq_linear_one_mul_add 1).symm
    exact Prod.ext (by simp) (Units.ext h1)

/-- The translation coefficient of an affine self-equivalence `x ↦ a * x + b` is `b = f 0`. -/
@[simp]
theorem equivProdUnits_apply_fst (f : R ≃ᵃ[R] R) : (equivProdUnits f).1 = f 0 :=
  (rfl)

/-- The linear coefficient of an affine self-equivalence `x ↦ a * x + b` is `a = f.linear 1`. -/
@[simp]
theorem coe_equivProdUnits_apply_snd (f : R ≃ᵃ[R] R) :
    ((equivProdUnits f).2 : R) = f.linear 1 :=
  (rfl)

/-- The affine self-equivalence with coefficients `(b, a)` is `x ↦ a * x + b`. -/
@[simp]
theorem equivProdUnits_symm_apply (p : R × Rˣ) (x : R) :
    equivProdUnits.symm p x = p.2 * x + p.1 := by
  simp [equivProdUnits, AffineMap.homothety_apply, add_comm]

/-- The invertible matrix `!![a, b; 0, 1]` of an affine self-equivalence `x ↦ a * x + b` of a
commutative ring. The matrices of affine maps multiply as the maps compose. -/
noncomputable def toGL : (R ≃ᵃ[R] R) →* GL (Fin 2) R where
  toFun f := Matrix.GeneralLinearGroup.mk'' !![f.linear 1, f 0; 0, 1]
    (by simpa [Matrix.det_fin_two_of] using f.isUnit_linear_one)
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [one_def]
  map_mul' f g := by
    have h0 : (f * g) 0 = f.linear 1 * g 0 + f 0 := by
      rw [coe_mul, Function.comp_apply, apply_eq_linear_one_mul_add f]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [linear_apply_eq_linear_one_mul f (g.linear 1), h0, Matrix.mul_apply, Fin.sum_univ_two]

/-- The matrix of an affine self-equivalence `x ↦ a * x + b` is `!![a, b; 0, 1]`. -/
@[simp]
theorem coe_toGL (f : R ≃ᵃ[R] R) :
    (toGL f : Matrix (Fin 2) (Fin 2) R) = !![f.linear 1, f 0; 0, 1] := by
  simp [toGL]

end Ring

section Field

variable {K : Type*} [Field K]

/-- An affine self-equivalence `x ↦ a * x + b` of a field with `a ≠ 1` is the homothety with ratio
`a` about its fixed point `b / (1 - a)`. -/
theorem eq_homothetyUnitsMulHom_of_linear_one_ne_one (f : K ≃ᵃ[K] K) (hf : f.linear 1 ≠ 1) :
    f = homothetyUnitsMulHom (f 0 / (1 - f.linear 1)) (Units.mk0 _ f.linear_one_ne_zero) := by
  ext z
  rw [homothetyUnitsMulHom_apply_ring, Units.val_mk0, f.apply_eq_linear_one_mul_add]
  linear_combination -div_mul_cancel₀ (f 0) (sub_ne_zero.2 hf.symm)

end Field

/-- For a module as an affine space over itself, the affine automorphism with linear part `e`
fixing `0` is `e.toAffineEquiv`. -/
@[simp]
theorem ofLinearEquiv_zero_zero {k V : Type*} [Ring k] [AddCommGroup V] [Module k V]
    (e : V ≃ₗ[k] V) : ofLinearEquiv e (0 : V) 0 = e.toAffineEquiv := by
  ext x
  simp

end AffineEquiv

namespace TauCeti

section Stabilizer

variable (k : Type*) {V P : Type*} [Ring k] [AddCommGroup V] [Module k V] [AddTorsor V P]

/-- Taking linear parts is an isomorphism from the stabilizer of a point `a` in the group of
affine automorphisms of an affine space `P` over `V` onto the group of linear automorphisms of
`V`. Its inverse sends `e` to `AffineEquiv.ofLinearEquiv e a a`, the affine automorphism with
linear part `e` fixing `a`. -/
def affineEquivStabilizerMulEquiv (a : P) :
    MulAction.stabilizer (P ≃ᵃ[k] P) a ≃* (V ≃ₗ[k] V) where
  toFun g := (g : P ≃ᵃ[k] P).linear
  invFun e := ⟨AffineEquiv.ofLinearEquiv e a a, by
    rw [MulAction.mem_stabilizer_iff, AffineEquiv.smul_def, AffineEquiv.ofLinearEquiv_apply_self]⟩
  left_inv g := Subtype.ext <| AffineEquiv.ofLinearEquiv_linear_eq_self_iff.mpr <| by
    simpa only [MulAction.mem_stabilizer_iff, AffineEquiv.smul_def] using g.property
  right_inv e := AffineEquiv.linear_ofLinearEquiv e a a
  map_mul' g h := by rw [Subgroup.coe_mul, AffineEquiv.linear_mul]

variable {k}

/-- `TauCeti.affineEquivStabilizerMulEquiv` sends an affine automorphism fixing `a` to its linear
part. -/
@[simp]
theorem affineEquivStabilizerMulEquiv_apply {a : P} (g : MulAction.stabilizer (P ≃ᵃ[k] P) a) :
    affineEquivStabilizerMulEquiv k a g = (g : P ≃ᵃ[k] P).linear := (rfl)

/-- The inverse of `TauCeti.affineEquivStabilizerMulEquiv` sends a linear automorphism `e` to the
affine automorphism `AffineEquiv.ofLinearEquiv e a a`. -/
@[simp]
theorem coe_affineEquivStabilizerMulEquiv_symm_apply (a : P) (e : V ≃ₗ[k] V) :
    ((affineEquivStabilizerMulEquiv k a).symm e : P ≃ᵃ[k] P) =
      AffineEquiv.ofLinearEquiv e a a := (rfl)

variable (k) in
/-- The stabilizer of a point `a` in the group of affine automorphisms of an affine space `P`
over `V` consists of the maps `AffineEquiv.ofLinearEquiv e a a` for `e` a linear automorphism of
`V`. -/
theorem coe_stabilizer_affineEquiv (a : P) :
    (MulAction.stabilizer (P ≃ᵃ[k] P) a : Set (P ≃ᵃ[k] P)) =
      Set.range fun e : V ≃ₗ[k] V ↦ AffineEquiv.ofLinearEquiv e a a := by
  have h := (affineEquivStabilizerMulEquiv k a).symm.surjective.range_comp
    (Subtype.val : MulAction.stabilizer (P ≃ᵃ[k] P) a → P ≃ᵃ[k] P)
  simpa only [Function.comp_def, coe_affineEquivStabilizerMulEquiv_symm_apply,
    Subtype.range_coe_subtype, SetLike.setOfPred_mem_eq] using h.symm

end Stabilizer

/-- The stabilizer of `0` in the group of affine automorphisms of a module `V` consists of the
linear automorphisms of `V`: it is the range of `LinearEquiv.toAffineEquiv`. -/
theorem coe_stabilizer_affineEquiv_zero (k V : Type*) [Ring k] [AddCommGroup V] [Module k V] :
    (MulAction.stabilizer (V ≃ᵃ[k] V) (0 : V) : Set (V ≃ᵃ[k] V)) =
      Set.range LinearEquiv.toAffineEquiv := by
  simp only [coe_stabilizer_affineEquiv, AffineEquiv.ofLinearEquiv_zero_zero]

namespace AffineEquiv

variable {R V P : Type*} [CommRing R] [AddCommGroup V] [Module R V] [AddTorsor V P]

/-- The commutator of homotheties with ratios `ω` and `η` about `p` and `q`, respectively, is
translation by `((ω - 1) * (1 - η)) • (q -ᵥ p)`. -/
@[simp]
theorem commutatorElement_homothetyUnitsMulHom (p q : P) (ω η : Rˣ) :
    ⁅_root_.AffineEquiv.homothetyUnitsMulHom p ω, _root_.AffineEquiv.homothetyUnitsMulHom q η⁆ =
      _root_.AffineEquiv.constVAdd R P ((((ω : R) - 1) * (1 - η)) • (q -ᵥ p)) := by
  rw [commutatorElement_def, ← map_inv, ← map_inv]
  ext z
  -- Write every point as a vector based at `p`, reducing to a computation in `V`.
  rw [← vsub_vadd q p, ← vsub_vadd z p]
  generalize q -ᵥ p = u
  generalize z -ᵥ p = w
  simp only [_root_.AffineEquiv.coe_mul, Function.comp_apply,
    _root_.AffineEquiv.coe_homothetyUnitsMulHom_apply, AffineMap.homothety_apply,
    _root_.AffineEquiv.constVAdd_apply, vadd_vsub_vadd_cancel_right, vadd_vadd, vadd_vsub]
  congr 1
  linear_combination (norm := module)
    ω.mul_inv • (((η : R) * ↑η⁻¹) • (w - u) + (η : R) • u) + η.mul_inv • (w - u)

end AffineEquiv

end TauCeti
