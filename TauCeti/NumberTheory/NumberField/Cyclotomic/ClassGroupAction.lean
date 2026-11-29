/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
public import TauCeti.NumberTheory.ClassGroup.Equiv
public import TauCeti.NumberTheory.NumberField.ClassNumber.RingEquiv
public import TauCeti.NumberTheory.Padics.TensorPrimaryComponent
import TauCeti.Algebra.BigOperators.ZPow
import TauCeti.Algebra.MonoidAlgebra.Basic
import TauCeti.NumberTheory.NumberField.Cyclotomic.Galois

/-!
# The Galois action on the ideal class group of a cyclotomic field

Let `K` be the `m`-th cyclotomic field over `ℚ`. Mathlib identifies `Gal(K/ℚ)` with `(ZMod m)ˣ`
through `IsCyclotomicExtension.Rat.galEquivZMod`, under which a residue `a` corresponds to the
automorphism `σ_a` with `σ_a ζ = ζ ^ a` on every `m`-th root of unity `ζ`. Transporting `σ_a` to the
ring of integers and then to ideal classes gives the covariant action `σ_a [𝔞] = [σ_a 𝔞]` of
`(ZMod m)ˣ` on `ClassGroup (𝓞 K)`. Its scalar extension to `R ⊗[ℤ] Additive (ClassGroup (𝓞 K))`,
for a ring `R` such as `ℤ_[p]`, is the Galois module in which the tame character eigenspaces of the
cyclotomic class group are cut out and on which Stickelberger elements act.

The action is covariant: no inverse is inserted, so `a` acts through `σ_a` itself and not through
`σ_a⁻¹`. Both actions are bundled as monoid homomorphisms, so the identity residue acts trivially
and products of residues act by composition (`map_one`, `map_mul`). Over `ℤ`,
`cyclotomicClassActionIntAlgHom` lifts the action to `MonoidAlgebra ℤ (ZMod m)ˣ`, and when `R` is
commutative, `cyclotomicClassActionAlgHom` lifts the scalar-extended action to
`MonoidAlgebra R (ZMod m)ˣ`.

## Main definitions

* `TauCeti.cyclotomicClassGroupAction m K`: the action `(ZMod m)ˣ →* MulAut (ClassGroup (𝓞 K))`.
* `TauCeti.cyclotomicClassAction R m K`: its scalar extension
  `(ZMod m)ˣ →* Module.End R (R ⊗[ℤ] Additive (ClassGroup (𝓞 K)))`.
* `TauCeti.cyclotomicClassActionIntAlgHom m K`: the integral group-ring lift
  `MonoidAlgebra ℤ (ZMod m)ˣ →ₐ[ℤ] Module.End ℤ (Additive (ClassGroup (𝓞 K)))`.
* `TauCeti.cyclotomicClassActionAlgHom R m K`: the `R`-algebra lift
  `MonoidAlgebra R (ZMod m)ˣ →ₐ[R] Module.End R (R ⊗[ℤ] Additive (ClassGroup (𝓞 K)))`.

## Main results

* `TauCeti.cyclotomicClassGroupAction_mk0`: `σ_a` sends the class of a nonzero ideal `𝔞` to the
  class of its image `σ_a 𝔞`.
* `TauCeti.classGroup_mulEquiv_cyclotomicClassGroupAction`, `TauCeti.classGroup_mulEquiv_prod_zpow`,
  and `TauCeti.prod_cyclotomicClassGroupAction_zpow_mul`: equivariance under field isomorphisms and
  associativity of the covariant `ℤ[(ZMod m)ˣ]`-action on `ClassGroup (𝓞 K)`.
* `TauCeti.cyclotomicClassAction_tmul`: on a pure tensor, `r ⊗ c ↦ r ⊗ σ_a c`.
* `TauCeti.cyclotomicClassActionIntAlgHom_apply`, `TauCeti.cyclotomicClassActionAlgHom_single`,
  `TauCeti.cyclotomicClassActionAlgHom_apply`, `TauCeti.cyclotomicClassActionAlgHom_tmul`, and
  `TauCeti.cyclotomicClassActionAlgHom_mapRingHom_intCast`: basis, coefficient-sum, and base-change
  evaluations of the group-ring actions.
* `TauCeti.primaryComponentEquivPadicIntTensor_primaryProj_prod_zpow`: `ℤ_p`-tensor comparison
  between `CommGroup.primaryProj` and `cyclotomicClassActionAlgHom`.

## References

* R. Sharifi, *Iwasawa theory*, §1.3, Propositions 1.3.1–1.3.2.
-/

public section

open NumberField IsCyclotomicExtension.Rat
open scoped TensorProduct nonZeroDivisors

namespace TauCeti

section

variable (R : Type*) [Ring R] (m : ℕ) [NeZero m] (K : Type*) [Field K] [NumberField K]
  [IsCyclotomicExtension {m} ℚ K]

/-- The covariant action of `(ZMod m)ˣ ≃* Gal(K/ℚ)` on the ideal class group of the `m`-th
cyclotomic field `K`: the residue `a` acts by the class-group automorphism induced by the
automorphism `σ_a` of `𝓞 K`, where `σ_a ζ = ζ ^ a` for every `m`-th root of unity `ζ`. It is the
Galois action `classGroupAction` transported along `galEquivZMod m K`. -/
noncomputable def cyclotomicClassGroupAction : (ZMod m)ˣ →* MulAut (ClassGroup (𝓞 K)) :=
  (classGroupAction (K ≃ₐ[ℚ] K) K).comp (galEquivZMod m K).symm.toMonoidHom

variable {m K} in
/-- The residue `a` acts on ideal classes through the class-group isomorphism
`RingEquiv.classGroupEquiv` of the automorphism `σ_a = (galEquivZMod m K).symm a` of `K`. -/
theorem cyclotomicClassGroupAction_apply (a : (ZMod m)ˣ) (c : ClassGroup (𝓞 K)) :
    cyclotomicClassGroupAction m K a c =
      ((galEquivZMod m K).symm a).toRingEquiv.classGroupEquiv c :=
  DFunLike.congr_fun (classGroupAction_apply _) c

variable {m K} in
/-- **The action on ideal classes.** The residue `a` sends the class of a nonzero ideal `𝔞` of
`𝓞 K` to the class of its image `σ_a 𝔞`. -/
@[simp]
theorem cyclotomicClassGroupAction_mk0 (a : (ZMod m)ˣ) (I : (Ideal (𝓞 K))⁰) :
    cyclotomicClassGroupAction m K a (ClassGroup.mk0 I) = ClassGroup.mk0
      ⟨I.val.map (RingOfIntegers.mapRingEquiv ((galEquivZMod m K).symm a).toRingEquiv),
        mem_nonZeroDivisors_iff_ne_zero.mpr <|
          (Ideal.map_eq_bot_iff_of_injective (RingEquiv.injective _)).not.mpr
            (mem_nonZeroDivisors_iff_ne_zero.mp I.property)⟩ :=
  (cyclotomicClassGroupAction_apply a _).trans (RingEquiv.classGroupEquiv_mk0 _ I)

/-- Transporting ideal classes along a field isomorphism `e : K ≃+* K'` between `m`-th
cyclotomic extensions of `ℚ` commutes with `cyclotomicClassGroupAction`. -/
theorem classGroup_mulEquiv_cyclotomicClassGroupAction {m : ℕ} [NeZero m]
    {K K' : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
    [Field K'] [NumberField K'] [IsCyclotomicExtension {m} ℚ K']
    (e : K ≃+* K') (a : (ZMod m)ˣ) (c : ClassGroup (𝓞 K)) :
    ClassGroup.mulEquiv (RingOfIntegers.mapRingEquiv e) (cyclotomicClassGroupAction m K a c) =
      cyclotomicClassGroupAction m K' a
        (ClassGroup.mulEquiv (RingOfIntegers.mapRingEquiv e) c) := by
  let eAlg : K ≃ₐ[ℚ] K' := AlgEquiv.ofRingEquiv (f := e) fun q ↦ map_ratCast e q
  have hconj :
      (((galEquivZMod m K).symm a).toRingEquiv).trans e =
        e.trans (((galEquivZMod m K').symm a).toRingEquiv) := by
    ext x
    simp only [RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv]
    have hmap := eAlg.map_galEquivZMod_symm a x
    simpa only [eAlg, AlgEquiv.ofRingEquiv_apply] using hmap
  rw [cyclotomicClassGroupAction_apply, cyclotomicClassGroupAction_apply,
    ← RingEquiv.classGroupEquiv_def, ← MulEquiv.trans_apply, ← RingEquiv.classGroupEquiv_trans,
    hconj, RingEquiv.classGroupEquiv_trans, MulEquiv.trans_apply]

/-- Transporting ideal classes along a field isomorphism `e : K ≃+* K'` is equivariant for the
integral group-ring action of `ℤ[(ZMod m)ˣ]`. -/
theorem classGroup_mulEquiv_prod_zpow {m : ℕ} [NeZero m]
    {K K' : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
    [Field K'] [NumberField K'] [IsCyclotomicExtension {m} ℚ K']
    (e : K ≃+* K') (x : MonoidAlgebra ℤ (ZMod m)ˣ) (c : ClassGroup (𝓞 K)) :
    ClassGroup.mulEquiv (RingOfIntegers.mapRingEquiv e)
        (∏ a : (ZMod m)ˣ, cyclotomicClassGroupAction m K a c ^ x.coeff a) =
      ∏ a : (ZMod m)ˣ,
        cyclotomicClassGroupAction m K' a
          (ClassGroup.mulEquiv (RingOfIntegers.mapRingEquiv e) c) ^ x.coeff a := by
  rw [map_prod]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [map_zpow, classGroup_mulEquiv_cyclotomicClassGroupAction]

/-- Associativity of the covariant `ℤ[(ZMod m)ˣ]`-action on `ClassGroup (𝓞 K)`. -/
theorem prod_cyclotomicClassGroupAction_zpow_mul {m : ℕ} [NeZero m]
    (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
    (x y : MonoidAlgebra ℤ (ZMod m)ˣ) (c : ClassGroup (𝓞 K)) :
    (∏ a : (ZMod m)ˣ,
      cyclotomicClassGroupAction m K a
        (∏ b : (ZMod m)ˣ, cyclotomicClassGroupAction m K b c ^ y.coeff b) ^ x.coeff a) =
      ∏ d : (ZMod m)ˣ, cyclotomicClassGroupAction m K d c ^ (x * y).coeff d := by
  classical
  have hreindex (a : (ZMod m)ˣ) :
      cyclotomicClassGroupAction m K a
          (∏ b : (ZMod m)ˣ, cyclotomicClassGroupAction m K b c ^ y.coeff b) =
        ∏ d : (ZMod m)ˣ, cyclotomicClassGroupAction m K d c ^ y.coeff (a⁻¹ * d) := by
    rw [map_prod]
    refine Fintype.prod_equiv (Equiv.mulLeft a) _ _ fun b ↦ ?_
    simp [map_zpow, ← MulAut.mul_apply, ← map_mul]
  calc
    ∏ a : (ZMod m)ˣ,
        cyclotomicClassGroupAction m K a
          (∏ b : (ZMod m)ˣ, cyclotomicClassGroupAction m K b c ^ y.coeff b) ^ x.coeff a
        = ∏ a : (ZMod m)ˣ,
            (∏ d : (ZMod m)ˣ,
              cyclotomicClassGroupAction m K d c ^ y.coeff (a⁻¹ * d)) ^ x.coeff a :=
          Finset.prod_congr rfl fun a _ ↦ by rw [hreindex a]
    _ = ∏ d : (ZMod m)ˣ,
          cyclotomicClassGroupAction m K d c ^
            ∑ a : (ZMod m)ˣ, x.coeff a * y.coeff (a⁻¹ * d) :=
          Finset.prod_prod_zpow Finset.univ Finset.univ (fun _ _ ↦ Group.isUnit _) _ _
    _ = ∏ d : (ZMod m)ˣ, cyclotomicClassGroupAction m K d c ^ (x * y).coeff d :=
          Finset.prod_congr rfl fun d _ ↦ by rw [MonoidAlgebra.coeff_mul_eq_sum]

/-- **The cyclotomic class action.** The scalar extension, to `R ⊗[ℤ] Additive (ClassGroup (𝓞 K))`,
of the covariant action `cyclotomicClassGroupAction m K` of `(ZMod m)ˣ` on the ideal class group of
the `m`-th cyclotomic field `K`. The residue `a` acts by `r ⊗ c ↦ r ⊗ σ_a c`. -/
noncomputable def cyclotomicClassAction :
    (ZMod m)ˣ →* Module.End R (R ⊗[ℤ] Additive (ClassGroup (𝓞 K))) where
  toFun a := LinearMap.baseChange R
    (cyclotomicClassGroupAction m K a).toAdditive.toAddMonoidHom.toIntLinearMap
  map_one' := by
    ext c
    simp
  map_mul' a b := by
    ext c
    simp

variable {R m K} in
/-- The cyclotomic class action is the scalar extension of the action on ideal classes. -/
theorem cyclotomicClassAction_apply (a : (ZMod m)ˣ) :
    cyclotomicClassAction R m K a = LinearMap.baseChange R
      (cyclotomicClassGroupAction m K a).toAdditive.toAddMonoidHom.toIntLinearMap :=
  (rfl)

variable {R m K} in
/-- **The action on pure tensors.** The residue `a` sends `r ⊗ c` to `r ⊗ σ_a c`. -/
@[simp]
theorem cyclotomicClassAction_tmul (a : (ZMod m)ˣ) (r : R) (c : ClassGroup (𝓞 K)) :
    cyclotomicClassAction R m K a (r ⊗ₜ Additive.ofMul c) =
      r ⊗ₜ Additive.ofMul (cyclotomicClassGroupAction m K a c) := by
  simp [cyclotomicClassAction_apply]

end

section CommRing

/-- **The integral group-ring lift of the cyclotomic class action.** Extends
`cyclotomicClassGroupAction m K` to a `ℤ`-algebra homomorphism
`MonoidAlgebra ℤ (ZMod m)ˣ →ₐ[ℤ] Module.End ℤ (Additive (ClassGroup (𝓞 K)))`. -/
noncomputable def cyclotomicClassActionIntAlgHom (m : ℕ) [NeZero m]
    (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K] :
    MonoidAlgebra ℤ (ZMod m)ˣ →ₐ[ℤ] Module.End ℤ (Additive (ClassGroup (𝓞 K))) :=
  MonoidAlgebra.lift ℤ (Module.End ℤ (Additive (ClassGroup (𝓞 K)))) (ZMod m)ˣ
    { toFun := fun a ↦ (cyclotomicClassGroupAction m K a).toAdditive.toAddMonoidHom.toIntLinearMap
      map_one' := by ext c; simp
      map_mul' := fun a b ↦ by ext c; simp }

/-- Evaluation of `cyclotomicClassActionIntAlgHom` on `Additive.ofMul c`. -/
theorem cyclotomicClassActionIntAlgHom_apply {m : ℕ} [NeZero m]
    {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
    (x : MonoidAlgebra ℤ (ZMod m)ˣ) (c : ClassGroup (𝓞 K)) :
    cyclotomicClassActionIntAlgHom m K x (Additive.ofMul c) =
      Additive.ofMul (∏ a : (ZMod m)ˣ, cyclotomicClassGroupAction m K a c ^ x.coeff a) := by
  rw [cyclotomicClassActionIntAlgHom, MonoidAlgebra.lift_apply_eq_sum]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, ofMul_prod, ofMul_zpow]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  -- `toIntLinearMap` of `(cyclotomicClassGroupAction m K a).toAdditive` acts via `Additive.ofMul`.
  rfl

variable (R : Type*) [CommRing R] (m : ℕ) [NeZero m] (K : Type*) [Field K] [NumberField K]
  [IsCyclotomicExtension {m} ℚ K]

/-- **The group-ring lift of the cyclotomic class action.** Extends `cyclotomicClassAction R m K`
to an `R`-algebra homomorphism `MonoidAlgebra R (ZMod m)ˣ →ₐ[R] Module.End R (...)`. -/
noncomputable def cyclotomicClassActionAlgHom :
    MonoidAlgebra R (ZMod m)ˣ →ₐ[R] Module.End R (R ⊗[ℤ] Additive (ClassGroup (𝓞 K))) :=
  MonoidAlgebra.lift R (Module.End R (R ⊗[ℤ] Additive (ClassGroup (𝓞 K)))) (ZMod m)ˣ
    (cyclotomicClassAction R m K)

variable {R m K}

/-- Basis evaluation for `cyclotomicClassActionAlgHom`: `single a r` acts as `r` times
`cyclotomicClassAction R m K a`. -/
@[simp]
theorem cyclotomicClassActionAlgHom_single (a : (ZMod m)ˣ) (r : R) :
    cyclotomicClassActionAlgHom R m K (MonoidAlgebra.single a r) =
      r • cyclotomicClassAction R m K a :=
  MonoidAlgebra.lift_single _ a r

/-- Coefficient-sum evaluation for `cyclotomicClassActionAlgHom`. -/
theorem cyclotomicClassActionAlgHom_apply (x : MonoidAlgebra R (ZMod m)ˣ) :
    cyclotomicClassActionAlgHom R m K x =
      ∑ a : (ZMod m)ˣ, x.coeff a • cyclotomicClassAction R m K a :=
  MonoidAlgebra.lift_apply_eq_sum _ x

/-- Action of a group-ring element on a pure tensor `r ⊗ c`. -/
theorem cyclotomicClassActionAlgHom_tmul (x : MonoidAlgebra R (ZMod m)ˣ) (r : R)
    (c : ClassGroup (𝓞 K)) :
    cyclotomicClassActionAlgHom R m K x (r ⊗ₜ Additive.ofMul c) =
      ∑ a : (ZMod m)ˣ,
        (x.coeff a * r) ⊗ₜ Additive.ofMul (cyclotomicClassGroupAction m K a c) := by
  simp [cyclotomicClassActionAlgHom_apply, TensorProduct.smul_tmul']

/-- Base-change comparison between `cyclotomicClassActionAlgHom R m K` on integer-valued
group-ring elements and `cyclotomicClassActionIntAlgHom m K`. -/
theorem cyclotomicClassActionAlgHom_mapRingHom_intCast (R : Type*) [CommRing R]
    {m : ℕ} [NeZero m] {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
    (x : MonoidAlgebra ℤ (ZMod m)ˣ) :
    cyclotomicClassActionAlgHom R m K (MonoidAlgebra.mapRingHom (ZMod m)ˣ (Int.castRingHom R) x) =
      Module.End.baseChangeHom ℤ R (Additive (ClassGroup (𝓞 K)))
        (cyclotomicClassActionIntAlgHom m K x) := by
  let φ₁ : MonoidAlgebra ℤ (ZMod m)ˣ →ₐ[ℤ]
      Module.End R (R ⊗[ℤ] Additive (ClassGroup (𝓞 K))) :=
    ((cyclotomicClassActionAlgHom R m K).restrictScalars ℤ).comp
      (MonoidAlgebra.mapAlgHom (ZMod m)ˣ (Algebra.ofId ℤ R))
  let φ₂ : MonoidAlgebra ℤ (ZMod m)ˣ →ₐ[ℤ]
      Module.End R (R ⊗[ℤ] Additive (ClassGroup (𝓞 K))) :=
    (Module.End.baseChangeHom ℤ R (Additive (ClassGroup (𝓞 K)))).comp
      (cyclotomicClassActionIntAlgHom m K)
  have hφ : φ₁ = φ₂ := by
    refine MonoidAlgebra.algHom_ext (fun a ↦ ?_) (AlgHom.ext fun r ↦ ?_)
    · simp only [φ₁, φ₂, AlgHom.comp_apply, AlgHom.restrictScalars_apply,
        MonoidAlgebra.mapAlgHom_single, map_one, cyclotomicClassActionAlgHom_single, one_smul,
        cyclotomicClassActionIntAlgHom, MonoidAlgebra.lift_single, cyclotomicClassAction_apply]
      -- `Module.End.baseChangeHom` applies `LinearMap.baseChange R` to the underlying endomorphism.
      rfl
    · simp [φ₁, φ₂, MonoidAlgebra.singleOneAlgHom]
  exact DFunLike.congr_fun hφ x

/-- Comparison between the `p`-primary projection of the covariant `ℤ[(ZMod m)ˣ]`-action and the
scalar-extended group-ring action `cyclotomicClassActionAlgHom` on
`ℤ_[p] ⊗[ℤ] Additive (ClassGroup (𝓞 K))` under
`AddCommGroup.primaryComponentEquivPadicIntTensor`. -/
theorem primaryComponentEquivPadicIntTensor_primaryProj_prod_zpow {m : ℕ} [NeZero m]
    (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
    (x : MonoidAlgebra ℤ (ZMod m)ˣ) (c : ClassGroup (𝓞 K)) :
    AddCommGroup.primaryComponentEquivPadicIntTensor p (Additive (ClassGroup (𝓞 K)))
        AddMonoid.ExponentExists.of_finite
        ⟨Additive.ofMul
            (CommGroup.primaryProj p (ClassGroup (𝓞 K)) Monoid.ExponentExists.of_finite
              (∏ a : (ZMod m)ˣ, cyclotomicClassGroupAction m K a c ^ x.coeff a) :
              ClassGroup (𝓞 K)),
          (CommGroup.primaryProj p (ClassGroup (𝓞 K))
            Monoid.ExponentExists.of_finite _).property⟩ =
      cyclotomicClassActionAlgHom ℤ_[p] m K
        (MonoidAlgebra.mapRingHom (ZMod m)ˣ (Int.castRingHom ℤ_[p]) x)
        ((1 : ℤ_[p]) ⊗ₜ[ℤ] Additive.ofMul c) := by
  rw [cyclotomicClassActionAlgHom_mapRingHom_intCast]
  -- `Module.End.baseChangeHom` is `AlgHom.ofLinearMap (LinearMap.baseChangeHom ...)` with no
  -- Mathlib `apply` lemma, so identifying it with `LinearMap.baseChange` uses defeq.
  change _ = ((cyclotomicClassActionIntAlgHom m K x).baseChange ℤ_[p])
    ((1 : ℤ_[p]) ⊗ₜ[ℤ] Additive.ofMul c)
  rw [LinearMap.baseChange_tmul, cyclotomicClassActionIntAlgHom_apply,
    AddCommGroup.primaryComponentEquivPadicIntTensor_apply, CommGroup.one_tmul_primaryProj]

end CommRing

end TauCeti
