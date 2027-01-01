/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.HopfAlgebra.GroupLike
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import Mathlib.Topology.Algebra.Ring.Real
public import TauCeti.Algebra.Bialgebra.GroupLike.Map

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.LinearCombination
import TauCeti.GroupTheory.Divisible.Basic
import TauCeti.Topology.Algebra.Module.Finite

/-!
# The real vector space of rational characters

Let `G = Spec H` be an affine group scheme over a commutative ring `k`, given by a Hopf algebra
`H`. Its characters defined over `k` are the group-like elements of `H`; they form the group
`X*_k(G) = GroupLike k H`. The real vector space
```
a_G = Hom_ℤ(X*_k(G), ℝ)
```
(`TauCeti.RealCharacterSpace k H`) is the space in which the Harish-Chandra map of an adelic group
takes its values: an element `a ∈ a_G` pairs with a character `χ` to the real number `a χ`, and
the pairing is additive in `χ`. It carries the module topology, the finest topology making it a
topological real vector space. When `X*_k(G)` is finitely generated, `a_G` is finite-dimensional
and this is its topology as a finite-dimensional real vector space; when `X*_k(G)` is moreover
free, the dimension of `a_G` is the rank of `X*_k(G)`.

A bialgebra map `φ : H' → H`, the coordinate map of a homomorphism `G → G'`, pulls characters of
`G'` back to characters of `G`; precomposition with this pullback is the linear map
`a(φ) : a_G → a_{G'}` (`TauCeti.RealCharacterSpace.map`), with `a(φ) a χ' = a (φ χ')`. It is
functorial, covariantly in the group.

When `X*_k(G)` is finitely generated, a map into `a_G` is continuous exactly when its pairing with
each character is (`TauCeti.RealCharacterSpace.continuous_iff`): pairing with a finite generating
set of characters is an injective linear map into a finite product of copies of `ℝ`, and a linear
left inverse of it is continuous.

## Main declarations

* `TauCeti.RealCharacterSpace`: the real vector space `a_G = Hom_ℤ(X*_k(G), ℝ)`, with its
  pairing `a χ`, its constructor `TauCeti.RealCharacterSpace.mk` from an additive function of
  characters, and `TauCeti.RealCharacterSpace.linearEquiv` to the additive homomorphisms
  `Additive X*_k(G) →+ ℝ`.
* `TauCeti.RealCharacterSpace.map`: the linear map `a(φ) : a_G → a_{G'}` of a bialgebra map
  `φ : H' → H`, with `TauCeti.RealCharacterSpace.map_id` and
  `TauCeti.RealCharacterSpace.map_comp`, and
  `TauCeti.RealCharacterSpace.map_bijective_of_forall_exists_pow`.
* `TauCeti.RealCharacterSpace.pairing`: the pairing with a character, as a linear functional.
* `TauCeti.RealCharacterSpace.continuous_iff`: continuity into `a_G` is tested on each
  character, when the characters are finitely generated; `a_G` is then finite-dimensional.
* `TauCeti.RealCharacterSpace.forall_apply_eq_zero_iff`: every element of `a_G` vanishes on a
  character exactly when the character has finite order.
* `TauCeti.RealCharacterSpace.finrank_eq`: `a_G` has dimension the rank of `X*_k(G)`, when the
  characters form a free abelian group of finite rank.

## References

* J. Arthur, *An introduction to the trace formula*, Clay Math. Proc. 4 (2005), §3, p. 16.
-/

public section

noncomputable section

open Module

namespace TauCeti

variable (k H : Type*) [CommSemiring k] [Semiring H] [HopfAlgebra k H]

/-- The **real vector space of rational characters** `a_G = Hom_ℤ(X*_k(G), ℝ)` of the affine group
scheme `G = Spec H`: the additive homomorphisms from the group of characters `X*_k(G)`, the
group-like elements of `H`, to `ℝ`. An element `a` pairs with a character `χ` to `a χ`. It carries
the module topology. Use `TauCeti.RealCharacterSpace.linearEquiv` to pass to the additive
homomorphisms themselves. -/
def RealCharacterSpace : Type _ :=
  Additive (GroupLike k H) →+ ℝ

namespace RealCharacterSpace

instance : AddCommGroup (RealCharacterSpace k H) :=
  inferInstanceAs (AddCommGroup (Additive (GroupLike k H) →+ ℝ))

instance : Module ℝ (RealCharacterSpace k H) :=
  inferInstanceAs (Module ℝ (Additive (GroupLike k H) →+ ℝ))

/-- The real vector space `a_G` is the space of additive homomorphisms `Additive X*_k(G) →+ ℝ`. -/
def linearEquiv : RealCharacterSpace k H ≃ₗ[ℝ] (Additive (GroupLike k H) →+ ℝ) :=
  LinearEquiv.refl ℝ _

/-- An element `a` of `a_G` pairs with a character `χ` to the real number `a χ`. -/
instance : FunLike (RealCharacterSpace k H) (GroupLike k H) ℝ where
  coe a χ := linearEquiv k H a (Additive.ofMul χ)
  coe_injective _ _ h :=
    (linearEquiv k H).injective <| AddMonoidHom.ext fun χ ↦ congr_fun h χ.toMul

/-- The real vector space `a_G` carries the module topology, the finest topology making it a
topological real vector space. -/
instance : TopologicalSpace (RealCharacterSpace k H) := moduleTopology ℝ _

instance : IsModuleTopology ℝ (RealCharacterSpace k H) := ⟨rfl⟩

instance : ContinuousAdd (RealCharacterSpace k H) := IsModuleTopology.toContinuousAdd ℝ _

instance : IsTopologicalAddGroup (RealCharacterSpace k H) :=
  IsModuleTopology.isTopologicalAddGroup ℝ _

variable {k H}

/-- Two elements of `a_G` are equal when they pair equally with every character. -/
@[ext]
theorem ext {a b : RealCharacterSpace k H} (h : ∀ χ, a χ = b χ) : a = b :=
  DFunLike.ext a b h

/-- The pairing with the trivial character vanishes. -/
@[simp]
theorem apply_one (a : RealCharacterSpace k H) : a 1 = 0 :=
  (linearEquiv k H a).map_zero

/-- The pairing is additive in the character. -/
@[simp]
theorem apply_mul (a : RealCharacterSpace k H) (χ ψ : GroupLike k H) : a (χ * ψ) = a χ + a ψ :=
  (linearEquiv k H a).map_add (Additive.ofMul χ) (Additive.ofMul ψ)

/-- The pairing with an inverse character is the negative of the pairing. -/
@[simp]
theorem apply_inv (a : RealCharacterSpace k H) (χ : GroupLike k H) : a χ⁻¹ = -a χ :=
  (linearEquiv k H a).map_neg (Additive.ofMul χ)

/-- The pairing with a power of a character is the corresponding multiple of the pairing. -/
@[simp]
theorem apply_zpow (a : RealCharacterSpace k H) (χ : GroupLike k H) (n : ℤ) :
    a (χ ^ n) = n * a χ := by
  rw [← zsmul_eq_mul]
  exact map_zsmul (linearEquiv k H a) n (Additive.ofMul χ)

/-- The pairing with a natural power of a character is the corresponding multiple of the
pairing. -/
@[simp]
theorem apply_pow (a : RealCharacterSpace k H) (χ : GroupLike k H) (n : ℕ) :
    a (χ ^ n) = n * a χ := by
  simpa using apply_zpow a χ n

@[simp]
theorem zero_apply (χ : GroupLike k H) : (0 : RealCharacterSpace k H) χ = 0 :=
  (rfl)

@[simp]
theorem add_apply (a b : RealCharacterSpace k H) (χ : GroupLike k H) : (a + b) χ = a χ + b χ :=
  (rfl)

@[simp]
theorem neg_apply (a : RealCharacterSpace k H) (χ : GroupLike k H) : (-a) χ = -a χ :=
  (rfl)

@[simp]
theorem sub_apply (a b : RealCharacterSpace k H) (χ : GroupLike k H) : (a - b) χ = a χ - b χ :=
  (rfl)

@[simp]
theorem smul_apply (c : ℝ) (a : RealCharacterSpace k H) (χ : GroupLike k H) :
    (c • a) χ = c * a χ :=
  (rfl)

/-- The element of `a_G` given by a function of characters that is additive in the character. -/
def mk (f : GroupLike k H → ℝ) (hf : ∀ χ ψ, f (χ * ψ) = f χ + f ψ) : RealCharacterSpace k H :=
  (linearEquiv k H).symm <|
    AddMonoidHom.mk' (fun χ : Additive (GroupLike k H) ↦ f χ.toMul) fun χ ψ ↦ hf χ.toMul ψ.toMul

@[simp]
theorem mk_apply (f : GroupLike k H → ℝ) (hf : ∀ χ ψ, f (χ * ψ) = f χ + f ψ) (χ : GroupLike k H) :
    mk f hf χ = f χ :=
  (rfl)

@[simp]
theorem linearEquiv_apply (a : RealCharacterSpace k H) (χ : GroupLike k H) :
    linearEquiv k H a (Additive.ofMul χ) = a χ :=
  (rfl)

@[simp]
theorem linearEquiv_symm_apply (f : Additive (GroupLike k H) →+ ℝ) (χ : GroupLike k H) :
    (linearEquiv k H).symm f χ = f (Additive.ofMul χ) :=
  (rfl)

section map

variable {H' H'' : Type*} [Semiring H'] [HopfAlgebra k H'] [Semiring H''] [HopfAlgebra k H'']

/-- The linear map `a(φ) : a_G → a_{G'}` attached to a bialgebra map `φ : H' → H`, the coordinate
map of a homomorphism `G → G'`: it pairs with a character `χ'` of `G'` by pairing with its
pullback `φ χ'` to `G`. -/
def map (φ : H' →ₐc[k] H) : RealCharacterSpace k H →ₗ[ℝ] RealCharacterSpace k H' where
  toFun a := mk (fun χ' ↦ a (φ.mapGroupLike χ')) fun χ' ψ' ↦ by simp
  map_add' _ _ := (rfl)
  map_smul' _ _ := (rfl)

@[simp]
theorem map_apply (φ : H' →ₐc[k] H) (a : RealCharacterSpace k H) (χ' : GroupLike k H') :
    map φ a χ' = a (φ.mapGroupLike χ') :=
  (rfl)

variable (k H) in
/-- The identity bialgebra map induces the identity of `a_G`. -/
@[simp]
theorem map_id : map (BialgHom.id k H) = LinearMap.id :=
  LinearMap.ext fun _ ↦ ext fun _ ↦ by simp

/-- `a(φ ∘ ψ) = a(ψ) ∘ a(φ)` for bialgebra maps `ψ : H'' → H'` and `φ : H' → H`. -/
theorem map_comp (φ : H' →ₐc[k] H) (ψ : H'' →ₐc[k] H') :
    map (φ.comp ψ) = map ψ ∘ₗ map φ :=
  LinearMap.ext fun _ ↦ ext fun _ ↦ by simp

/-- If a positive power of every character of `G` is the pullback of a character of `G'`, then
`a(φ) : a_G → a_{G'}` is injective. -/
theorem map_injective_of_forall_exists_pow {φ : H' →ₐc[k] H}
    (hφ : ∀ χ : GroupLike k H, ∃ n, 0 < n ∧ ∃ χ' : GroupLike k H', φ.mapGroupLike χ' = χ ^ n) :
    Function.Injective (map φ) := by
  refine (injective_iff_map_eq_zero _).2 fun a ha ↦ ext fun χ ↦ ?_
  obtain ⟨n, hn, χ', hχ'⟩ := hφ χ
  have h : (n : ℝ) * a χ = 0 := by
    rw [← apply_pow, ← hχ', ← map_apply, ha, zero_apply]
  simpa [hn.ne'] using h

/-- Suppose that a positive power of every character of `G` is the pullback of a character of
`G'`, and that only characters of finite order of `G'` have trivial pullback. Then
`a(φ) : a_G → a_{G'}` is bijective. -/
theorem map_bijective_of_forall_exists_pow {k H H' : Type*} [CommSemiring k] [CommSemiring H]
    [HopfAlgebra k H] [Semiring H'] [HopfAlgebra k H'] {φ : H' →ₐc[k] H}
    (hφ : ∀ χ : GroupLike k H, ∃ n, 0 < n ∧ ∃ χ' : GroupLike k H', φ.mapGroupLike χ' = χ ^ n)
    (hφ' : ∀ χ' : GroupLike k H', φ.mapGroupLike χ' = 1 → IsOfFinOrder χ') :
    Function.Bijective (map φ) := by
  refine ⟨map_injective_of_forall_exists_pow hφ, fun b ↦ ?_⟩
  -- The value of `b` at a character of `G'` depends only on the pullback of that character.
  have hb {χ' ψ' : GroupLike k H'} (h : φ.mapGroupLike χ' = φ.mapGroupLike ψ') : b χ' = b ψ' := by
    obtain ⟨m, hm, hm'⟩ :=
      (hφ' (χ' * ψ'⁻¹) (by rw [map_mul, map_inv, h, mul_inv_cancel])).exists_pow_eq_one
    have h0 := apply_pow b (χ' * ψ'⁻¹) m
    rw [hm', apply_one, zero_eq_mul, or_iff_right (Nat.cast_ne_zero.2 hm.ne')] at h0
    simpa [← sub_eq_add_neg, sub_eq_zero] using h0
  choose n hn e he using hφ
  refine ⟨mk (fun χ ↦ b (e χ) / n χ) fun χ ψ ↦ ?_, ext fun χ' ↦ ?_⟩
  · have h : b (e (χ * ψ) ^ (n χ * n ψ)) =
        b ((e χ ^ n ψ * e ψ ^ n χ) ^ n (χ * ψ)) := hb <| by
      simp only [map_pow, map_mul, he]
      simp only [← pow_mul, mul_pow, mul_comm]
    simp only [apply_pow, apply_mul, Nat.cast_mul] at h
    have h₁ := (Nat.cast_ne_zero (R := ℝ)).2 (hn χ).ne'
    have h₂ := (Nat.cast_ne_zero (R := ℝ)).2 (hn ψ).ne'
    have h₃ := (Nat.cast_ne_zero (R := ℝ)).2 (hn (χ * ψ)).ne'
    rw [div_add_div _ _ h₁ h₂, div_eq_div_iff h₃ (mul_ne_zero h₁ h₂)]
    linear_combination h
  · have h := hb ((he (φ.mapGroupLike χ')).trans (map_pow _ _ _).symm)
    have h₁ := (Nat.cast_ne_zero (R := ℝ)).2 (hn (φ.mapGroupLike χ')).ne'
    rw [map_apply, mk_apply, h, apply_pow, mul_div_cancel_left₀ _ h₁]

/-- The map `a(φ)` is continuous, as is every linear map out of a space with the module
topology. -/
@[fun_prop]
theorem continuous_map (φ : H' →ₐc[k] H) : Continuous (map φ) :=
  IsModuleTopology.continuous_of_linearMap _

end map

section pairing

variable (H) in
/-- The pairing `a ↦ a χ` with a character `χ`, as a linear functional on `a_G`. -/
def pairing (χ : GroupLike k H) : RealCharacterSpace k H →ₗ[ℝ] ℝ where
  toFun a := a χ
  map_add' _ _ := (rfl)
  map_smul' _ _ := (rfl)

@[simp]
theorem pairing_apply (χ : GroupLike k H) (a : RealCharacterSpace k H) : pairing H χ a = a χ :=
  (rfl)

/-- The pairing with a finite generating set of characters is injective on `a_G`. -/
private theorem ker_pi_pairing {s : Set (GroupLike k H)} (hs : Subgroup.closure s = ⊤) :
    LinearMap.ker (LinearMap.pi fun χ : s ↦ pairing H χ.val) = ⊥ := by
  refine LinearMap.ker_eq_bot'.2 fun a ha ↦ ext fun χ ↦ ?_
  have hχ : χ ∈ Subgroup.closure s := hs ▸ Subgroup.mem_top χ
  induction hχ using Subgroup.closure_induction with
  | mem χ hχ => exact congr_fun ha ⟨χ, hχ⟩
  | one => simp
  | mul χ ψ _ _ hχ hψ => simp [hχ, hψ]
  | inv χ _ hχ => simp [hχ]

/-- When the characters `X*_k(G)` are finitely generated, `a_G` is finite-dimensional: pairing
with a finite generating set embeds it in a finite product of copies of `ℝ`. -/
instance [Group.FG (GroupLike k H)] : FiniteDimensional ℝ (RealCharacterSpace k H) := by
  obtain ⟨s, hs, hsfin⟩ := Group.fg_iff.1 ‹Group.FG (GroupLike k H)›
  have : Finite s := hsfin.to_subtype
  exact Module.Finite.of_injective _ (LinearMap.ker_eq_bot.1 (ker_pi_pairing hs))

/-- The pairing with a character is continuous on `a_G`. -/
@[fun_prop]
theorem continuous_apply (χ : GroupLike k H) :
    Continuous fun a : RealCharacterSpace k H ↦ a χ :=
  IsModuleTopology.continuous_of_linearMap (pairing H χ)

/-- The topology of `a_G` is Hausdorff, as the characters separate the points. -/
instance : T2Space (RealCharacterSpace k H) :=
  .of_injective_continuous (f := fun a (χ : GroupLike k H) ↦ a χ) DFunLike.coe_injective
    (continuous_pi continuous_apply)

instance [Group.FG (GroupLike k H)] : LocallyCompactSpace (RealCharacterSpace k H) :=
  locallyCompactSpace_of_isModuleTopology ℝ

instance [Group.FG (GroupLike k H)] : SecondCountableTopology (RealCharacterSpace k H) :=
  secondCountableTopology_of_isModuleTopology ℝ

/-- **Continuity is tested on characters.** When the group of characters `X*_k(G)` is finitely
generated, a map into `a_G` is continuous exactly when its pairing with each character is. -/
theorem continuous_iff [Group.FG (GroupLike k H)] {X : Type*} [TopologicalSpace X]
    {f : X → RealCharacterSpace k H} : Continuous f ↔ ∀ χ, Continuous fun x ↦ f x χ := by
  refine ⟨fun hf χ ↦ (continuous_apply χ).comp hf, fun hf ↦ ?_⟩
  obtain ⟨s, hs, hsfin⟩ := Group.fg_iff.1 ‹Group.FG (GroupLike k H)›
  have : Finite s := hsfin.to_subtype
  -- Pairing with the finite generating set `s` is injective, and a linear left inverse of it is
  -- continuous, since `ℝ^s` has the module topology.
  obtain ⟨Q, hQ⟩ := LinearMap.exists_leftInverse_of_injective _ (ker_pi_pairing hs)
  have hf' : f = fun x ↦ Q (LinearMap.pi (fun χ : s ↦ pairing H χ.val) (f x)) :=
    funext fun x ↦ (LinearMap.congr_fun hQ (f x)).symm
  rw [hf']
  exact (IsModuleTopology.continuous_of_linearMap Q).comp (continuous_pi fun χ ↦ hf χ)

end pairing

section finrank

variable {k H : Type*} [CommSemiring k] [CommSemiring H] [HopfAlgebra k H]

/-- **The elements of `a_G` separate the characters of `G` up to finite order.** -/
theorem forall_apply_eq_zero_iff {χ : GroupLike k H} :
    (∀ a : RealCharacterSpace k H, a χ = 0) ↔ IsOfFinOrder χ := by
  refine ⟨fun h ↦ ?_, fun h a ↦ ?_⟩
  · -- Otherwise, as `ℝ` is divisible, some homomorphism to `ℝ` takes the value `1` at `χ`.
    by_contra hχ
    obtain ⟨f, -, h1⟩ := (⊥ : AddSubgroup (Additive (GroupLike k H)))
      |>.exists_addMonoidHom_eq_zero_and_apply_eq (d := .ofMul χ) (fun n hn h ↦
        hχ (isOfFinOrder_iff_zpow_eq_one.2 ⟨n, hn, AddSubgroup.mem_bot.1 h⟩)) (1 : ℝ)
    have h0 := h ((linearEquiv k H).symm f)
    rw [linearEquiv_symm_apply, h1] at h0
    exact one_ne_zero h0
  · obtain ⟨n, hn, hχ⟩ := isOfFinOrder_iff_pow_eq_one.1 h
    have := a.apply_pow χ n
    rw [hχ, apply_one, eq_comm, mul_eq_zero] at this
    exact this.resolve_left (Nat.cast_ne_zero.2 hn.ne')

variable [Module.Free ℤ (Additive (GroupLike k H))] [Module.Finite ℤ (Additive (GroupLike k H))]

/-- A basis of the free abelian group `X*_k(G)` identifies `a_G` with the real functions on its
index set. -/
private def equivFun :
    RealCharacterSpace k H ≃ₗ[ℝ] (Free.ChooseBasisIndex ℤ (Additive (GroupLike k H)) → ℝ) :=
  (linearEquiv k H).trans ((addMonoidHomLequivInt ℝ).trans
    ((Free.chooseBasis ℤ (Additive (GroupLike k H))).constr ℝ).symm)

/-- **The dimension of `a_G`.** When the characters `X*_k(G)` form a free abelian group of finite
rank, `a_G` is a real vector space of dimension that rank. -/
theorem finrank_eq :
    finrank ℝ (RealCharacterSpace k H) = finrank ℤ (Additive (GroupLike k H)) := by
  rw [equivFun.finrank_eq, Module.finrank_pi, finrank_eq_card_chooseBasisIndex]

end finrank

end RealCharacterSpace

end TauCeti
