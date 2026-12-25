/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Data.Sym.Orderings
public import TauCeti.LinearAlgebra.SymmetricPower.Basis
public import TauCeti.LinearAlgebra.TensorPower.Symmetric.Basic
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.Data.Nat.Factorial.NatCast
import TauCeti.LinearAlgebra.SymmetricPower.Coordinates

/-!
# Symmetric tensors and the symmetric power

The symmetric tensors of degree `n` are the invariants of the symmetric group on `⨂[R]^n M`, and
the symmetric power `Sym[R]^n M` is its quotient of coinvariants. This file studies the natural
map from the first to the second, `TensorPower.symmetricTensorsToSymmetricPower`.

In the other direction the symmetrization `SymmetricPower.toTensorPower` has symmetric values, and
both composites are multiplication by `n!`. So for every module the two are isomorphic when `n!` is
a unit.

For a free module less is needed. In a basis indexed by `κ`, the natural map sends the sum of the
orderings of a monomial to the number of these orderings times the monomial. It is therefore
bijective exactly when the multinomial coefficients of all unordered `n`-tuples in `κ` are units.
In rank two these are the binomial coefficients `n.choose i`. They can be units when `n!` is not:
for `n = 3` they are `1` and `3`, which are units in characteristic two.

## Main declarations

* `TensorPower.symmetricTensorsToSymmetricPower R M n`: the natural map, compatible with linear
  maps by `TensorPower.symmetricTensorsToSymmetricPower_mapSymmetricTensors`.
* `TensorPower.symmetricPowerToSymmetricTensors R M n`: the symmetrization.
* `TensorPower.symmetricTensorsEquivSymmetricPower`: the natural map as an equivalence, when `n!`
  is a unit. The inverse is the symmetrization divided by `n!`. Both commute with linear maps.
* `TensorPower.symmetricTensorsToSymmetricPower_bijective_of_isUnit_factorial`: the natural map is
  bijective when `n!` is a unit.
* `Module.Basis.symmetricPower_repr_symmetricTensorsToSymmetricPower`: the natural map in
  coordinates.
* `TensorPower.symmetricTensorsToSymmetricPower_injective_of_isLeftRegular`: for a free module it is
  injective when the multinomial coefficients are regular.
* `TensorPower.symmetricTensorsToSymmetricPower_bijective_iff`: for a free module it is bijective
  exactly when the multinomial coefficients are units.
* `TensorPower.symmetricTensorsToSymmetricPower_bijective_iff_isUnit_choose`: the case of rank two.
-/

public section

open Module PiTensorProduct
open scoped TensorProduct

namespace TensorPower

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

variable (R M) in
/-- The natural map from the symmetric tensors, the invariants of the symmetric group on
`⨂[R]^n M`, to the symmetric power, its coinvariants. -/
noncomputable def symmetricTensorsToSymmetricPower (n : ℕ) :
    symmetricTensors R M n →ₗ[R] Sym[R]^n M :=
  SymmetricPower.mk R (Fin n) M ∘ₗ (symmetricTensors R M n).subtype

variable {n : ℕ}

/-- The natural map sends a symmetric tensor to its class. -/
theorem symmetricTensorsToSymmetricPower_apply (x : symmetricTensors R M n) :
    symmetricTensorsToSymmetricPower R M n x = SymmetricPower.mk R (Fin n) M x :=
  (rfl)

/-- The natural map commutes with the maps induced by a linear map. -/
@[simp]
theorem symmetricTensorsToSymmetricPower_mapSymmetricTensors {N : Type*} [AddCommMonoid N]
    [Module R N] (f : M →ₗ[R] N) (x : symmetricTensors R M n) :
    symmetricTensorsToSymmetricPower R N n (mapSymmetricTensors f n x) =
      SymmetricPower.map f (symmetricTensorsToSymmetricPower R M n x) := by
  simp [symmetricTensorsToSymmetricPower_apply]

/-! ### Symmetrization -/

variable (R M n) in
/-- The symmetrization `SymmetricPower.toTensorPower`, with values in the symmetric tensors. -/
noncomputable def symmetricPowerToSymmetricTensors : Sym[R]^n M →ₗ[R] symmetricTensors R M n :=
  (SymmetricPower.toTensorPower R (Fin n) M).codRestrict _ <|
    LinearMap.apply_mem_of_forall_symmetricPower_tprod _ _ fun m ↦
      mem_symmetricTensors.mpr fun τ ↦ by
        simp only [SymmetricPower.toTensorPower_tprod, map_sum, reindex_tprod]
        exact Fintype.sum_equiv (Equiv.mulRight τ⁻¹) _ _ fun σ ↦ by
          simp only [Equiv.coe_mulRight, Equiv.Perm.mul_apply, Equiv.Perm.inv_def]

/-- The tensor underlying the symmetrization. -/
@[simp]
theorem coe_symmetricPowerToSymmetricTensors_apply (y : Sym[R]^n M) :
    (symmetricPowerToSymmetricTensors R M n y : ⨂[R]^n M) =
      SymmetricPower.toTensorPower R (Fin n) M y :=
  (rfl)

/-- The symmetrization commutes with the maps induced by a linear map. -/
@[simp]
theorem symmetricPowerToSymmetricTensors_map {N : Type*} [AddCommMonoid N] [Module R N]
    (f : M →ₗ[R] N) (y : Sym[R]^n M) :
    symmetricPowerToSymmetricTensors R N n (SymmetricPower.map f y) =
      mapSymmetricTensors f n (symmetricPowerToSymmetricTensors R M n y) :=
  Subtype.ext <| by
    simpa using LinearMap.congr_fun (SymmetricPower.toTensorPower_comp_map (ι := Fin n) f) y

/-- Symmetrizing and projecting back to the symmetric power is multiplication by `n!`. -/
@[simp]
theorem symmetricTensorsToSymmetricPower_symmetricPowerToSymmetricTensors (y : Sym[R]^n M) :
    symmetricTensorsToSymmetricPower R M n (symmetricPowerToSymmetricTensors R M n y) =
      n.factorial • y := by
  rw [symmetricTensorsToSymmetricPower_apply, coe_symmetricPowerToSymmetricTensors_apply,
    ← LinearMap.comp_apply, SymmetricPower.mk_comp_toTensorPower, Fintype.card_fin,
    LinearMap.smul_apply, LinearMap.id_apply]

/-- Symmetrizing the class of a symmetric tensor is multiplication by `n!`. -/
@[simp]
theorem symmetricPowerToSymmetricTensors_symmetricTensorsToSymmetricPower
    (x : symmetricTensors R M n) :
    symmetricPowerToSymmetricTensors R M n (symmetricTensorsToSymmetricPower R M n x) =
      n.factorial • x :=
  Subtype.ext <| by
    simp [symmetricTensorsToSymmetricPower_apply, mem_symmetricTensors.mp x.property,
      Fintype.card_perm]

/-- When `n!` is a unit, the natural map is an equivalence from the symmetric tensors of any module
to its symmetric power. The inverse is the symmetrization divided by `n!`.

In degree two this is `TauCeti.symmetricTensorsEquivSymmetricPower`, for the binary tensor square.
Over a commutative ring, `SymmetricPower.toInvariantsEquiv` is the other normalization, for the
invariants of the permutation representation: it is the symmetrization itself, and its inverse is
the natural map divided by `n!`. -/
noncomputable def symmetricTensorsEquivSymmetricPower (hn : IsUnit (n.factorial : R)) :
    symmetricTensors R M n ≃ₗ[R] Sym[R]^n M :=
  LinearEquiv.ofLinearMap (symmetricTensorsToSymmetricPower R M n)
    (Ring.inverse (n.factorial : R) • symmetricPowerToSymmetricTensors R M n)
    (LinearMap.ext fun y ↦ by simp [TauCeti.inverse_factorial_smul_factorial_nsmul hn])
    (LinearMap.ext fun x ↦ by simp [TauCeti.inverse_factorial_smul_factorial_nsmul hn])

/-- The equivalence is the natural map. -/
theorem symmetricTensorsEquivSymmetricPower_apply (hn : IsUnit (n.factorial : R))
    (x : symmetricTensors R M n) :
    symmetricTensorsEquivSymmetricPower hn x = symmetricTensorsToSymmetricPower R M n x :=
  (rfl)

/-- The inverse equivalence is the symmetrization divided by `n!`. -/
theorem symmetricTensorsEquivSymmetricPower_symm_apply (hn : IsUnit (n.factorial : R))
    (y : Sym[R]^n M) :
    (symmetricTensorsEquivSymmetricPower hn).symm y =
      Ring.inverse (n.factorial : R) • symmetricPowerToSymmetricTensors R M n y :=
  (rfl)

/-- The equivalence commutes with the maps induced by a linear map. -/
@[simp]
theorem symmetricTensorsEquivSymmetricPower_mapSymmetricTensors {N : Type*} [AddCommMonoid N]
    [Module R N] (hn : IsUnit (n.factorial : R)) (f : M →ₗ[R] N) (x : symmetricTensors R M n) :
    symmetricTensorsEquivSymmetricPower hn (mapSymmetricTensors f n x) =
      SymmetricPower.map f (symmetricTensorsEquivSymmetricPower hn x) := by
  simp only [symmetricTensorsEquivSymmetricPower_apply,
    symmetricTensorsToSymmetricPower_mapSymmetricTensors]

/-- The inverse equivalence commutes with the maps induced by a linear map. -/
@[simp]
theorem symmetricTensorsEquivSymmetricPower_symm_map {N : Type*} [AddCommMonoid N] [Module R N]
    (hn : IsUnit (n.factorial : R)) (f : M →ₗ[R] N) (y : Sym[R]^n M) :
    (symmetricTensorsEquivSymmetricPower hn).symm (SymmetricPower.map f y) =
      mapSymmetricTensors f n ((symmetricTensorsEquivSymmetricPower hn).symm y) := by
  rw [LinearEquiv.symm_apply_eq, symmetricTensorsEquivSymmetricPower_mapSymmetricTensors,
    LinearEquiv.apply_symm_apply]

variable (M) in
/-- When `n!` is a unit, the natural map from the symmetric tensors to the symmetric power is
bijective, for every module. -/
theorem symmetricTensorsToSymmetricPower_bijective_of_isUnit_factorial
    (hn : IsUnit (n.factorial : R)) :
    Function.Bijective (symmetricTensorsToSymmetricPower R M n) := by
  rw [← funext (symmetricTensorsEquivSymmetricPower_apply hn)]
  exact (symmetricTensorsEquivSymmetricPower hn).bijective

/-! ### Free modules -/

/-- The coordinate of the class of a symmetric tensor at a monomial is the coordinate of the tensor
at any ordering of the monomial, times the number of orderings. -/
theorem _root_.Module.Basis.symmetricPower_repr_symmetricTensorsToSymmetricPower {κ : Type*}
    [DecidableEq κ] (b : Basis κ R M) (x : symmetricTensors R M n) (w : Fin n → κ) :
    (b.symmetricPower n).repr (symmetricTensorsToSymmetricPower R M n x) (Sym.ofFn w) =
      (Sym.ofFn w : Multiset κ).countPerms •
        (Basis.piTensorProduct fun _ ↦ b).repr (x : ⨂[R]^n M) w := by
  have h (p : Fin n → κ) (hp : Sym.ofFn p = Sym.ofFn w) :
      (Basis.piTensorProduct fun _ ↦ b).repr (x : ⨂[R]^n M) p =
        (Basis.piTensorProduct fun _ ↦ b).repr (x : ⨂[R]^n M) w := by
    obtain ⟨σ, rfl⟩ := Sym.ofFn_eq_ofFn_iff.1 hp.symm
    exact (mem_symmetricTensors_iff_repr b).1 x.property σ w
  rw [symmetricTensorsToSymmetricPower_apply, b.symmetricPower_repr_mk, finsum_mem_congr rfl h,
    Set.finsum_mem_const, ← Nat.card_coe_set_eq, Set.coe_ofPred, Sym.natCard_ofFn_eq_countPerms]

/-- For a free module, the natural map from the symmetric tensors to the symmetric power is
injective when the multinomial coefficients are regular, for instance over `ℤ`. -/
theorem symmetricTensorsToSymmetricPower_injective_of_isLeftRegular {κ : Type*} [DecidableEq κ]
    (b : Basis κ R M)
    (h : ∀ s : Sym κ n, IsLeftRegular ((s : Multiset κ).countPerms : R)) :
    Function.Injective (symmetricTensorsToSymmetricPower R M n) := fun x y hxy ↦
  Subtype.ext <| (Basis.piTensorProduct fun _ ↦ b).ext_elem fun w ↦ h (Sym.ofFn w) <| by
    simp only [← nsmul_eq_mul, ← b.symmetricPower_repr_symmetricTensorsToSymmetricPower, hxy]

/-- **The comparison for a free module.** The natural map from the symmetric tensors to the
symmetric power is bijective exactly when the multinomial coefficient of every unordered `n`-tuple
of basis indices is a unit. The basis may be infinite. -/
theorem symmetricTensorsToSymmetricPower_bijective_iff {κ : Type*} [DecidableEq κ]
    (b : Basis κ R M) :
    Function.Bijective (symmetricTensorsToSymmetricPower R M n) ↔
      ∀ s : Sym κ n, IsUnit ((s : Multiset κ).countPerms : R) := by
  let B := Basis.piTensorProduct fun _ : Fin n ↦ b
  refine ⟨fun h s ↦ ?_, fun h ↦
    ⟨symmetricTensorsToSymmetricPower_injective_of_isLeftRegular b
      fun s ↦ (h s).isRegular.left, ?_⟩⟩
  · obtain ⟨w, rfl⟩ := Sym.ofFn_surjective s
    obtain ⟨x, hx⟩ := h.2 (b.symmetricPower n (Sym.ofFn w))
    have := b.symmetricPower_repr_symmetricTensorsToSymmetricPower x w
    rw [hx, Basis.repr_self, Finsupp.single_eq_same, nsmul_eq_mul] at this
    exact .of_mul_eq_one _ this.symm
  · -- The sum of the orderings of a monomial goes to a unit multiple of the monomial.
    rw [← LinearMap.range_eq_top, eq_top_iff, ← (b.symmetricPower n).span_eq, Submodule.span_le]
    rintro _ ⟨s, rfl⟩
    let t := ∑ p ∈ (Sym.finite_setOf_ofFn_eq s).toFinset, B p
    have ht (w : Fin n → κ) : B.repr t w = if Sym.ofFn w = s then 1 else 0 := by
      simp [t, Finsupp.single_apply]
    have hts : t ∈ symmetricTensors R M n := (mem_symmetricTensors_iff_repr b).2 fun σ w ↦ by
      rw [ht, ht, Sym.ofFn_comp_perm]
    obtain ⟨u, hu⟩ := h s
    refine ⟨(↑u⁻¹ : R) • ⟨t, hts⟩, (b.symmetricPower n).ext_elem fun s' ↦ ?_⟩
    obtain ⟨w, rfl⟩ := Sym.ofFn_surjective s'
    rw [map_smul, map_smul, smul_apply,
      b.symmetricPower_repr_symmetricTensorsToSymmetricPower, Basis.repr_self, ht]
    by_cases hw : Sym.ofFn w = s
    · subst hw
      rw [ite_eq_left rfl, nsmul_eq_mul, _root_.mul_one, ← hu, smul_eq_mul, Units.inv_mul,
        Finsupp.single_eq_same]
    · simp [hw, Finsupp.single_eq_of_ne hw]

/-- For a free module of rank two, the natural map from the symmetric tensors to the symmetric power
is bijective exactly when all the binomial coefficients `n.choose i` are units. -/
theorem symmetricTensorsToSymmetricPower_bijective_iff_isUnit_choose (b : Basis (Fin 2) R M) :
    Function.Bijective (symmetricTensorsToSymmetricPower R M n) ↔
      ∀ i ≤ n, IsUnit (n.choose i : R) := by
  rw [symmetricTensorsToSymmetricPower_bijective_iff b,
    (TauCeti.symFinTwoEquiv n).symm.surjective.forall, Fin.forall_iff]
  simp only [TauCeti.countPerms_symFinTwoEquiv_symm, Nat.lt_succ_iff]

end TensorPower
