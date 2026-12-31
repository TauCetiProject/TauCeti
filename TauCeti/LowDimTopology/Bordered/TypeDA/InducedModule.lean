/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Module.Right.BalancedTensor
public import TauCeti.LowDimTopology.Bordered.InducedModule
public import TauCeti.LowDimTopology.Bordered.TypeDA.LeftBounded

/-!
# The bimodule induced by a type `DA` bimodule

Let `P = ^B P_A` be a type `DA` bimodule over differential algebras `(A, dA)` and `(B, dB)`, over a
ring of characteristic two, with idempotent cycles `ιB s` in `B`. The differential left `B`-module
`B ⊠ P` induced by the type `D` structure underlying `P`
(`TauCeti.TypeDStructure.inducedModule`), whose elements are the row vectors `ψ : Y → B` with
`ψ y * ιB (idem y) = ψ y`, standing for `∑ y, ψ y ⊗ y`, is also an `A∞` right module over `A`
(`TauCeti.TypeDAStructure.inducedModule`), with operations

`m₁ ψ = dB ψ + ψ ⬝ δ₀` and `m_{n+1}(ψ, a₁, …, aₙ) = ψ ⬝ δₙ(a₁, …, aₙ)` for `n ≥ 1`,

where `δₙ` is the coefficient matrix of `P` with `n` algebra inputs. On the generators this is the
structure map of `P`: `m_{n+1}(1 ⊗ y, a₁, …, aₙ) = δ¹_{n+1}(y, a₁, …, aₙ)`
(`TauCeti.TypeDAStructure.coe_inducedModule_act_generator`). The operation `m₁` satisfies the
Leibniz rule for the left action of `B` and the others are left `B`-linear
(`TauCeti.TypeDAStructure.isLeftDG_inducedModule`), so `B ⊠ P` is an `A∞` bimodule whose left
operations are those of a differential module, and it can be tensored over `B` with differential
right modules (`TauCeti.UngradedAInfinityRightModule.balancedTensor`).

## Main definitions

* `TauCeti.TypeDAStructure.inducedModule`: `B ⊠ P` as an `A∞` right module over `A`.

## Main results

* `TauCeti.TypeDAStructure.coeff_mem_morphisms`: the coefficient matrices of `P` are morphisms of
  the underlying type `D` structure.
* `TauCeti.TypeDAStructure.inducedModule_act_zero`,
  `TauCeti.TypeDAStructure.inducedModule_act_of_ne_zero`: the operations as maps of induced modules
  of type `D` structures.
* `TauCeti.TypeDAStructure.isLeftDG_inducedModule`: `B ⊠ P` is left differential graded over `B`.
* `TauCeti.TypeDAStructure.isStrictlyUnital_inducedModule`: `B ⊠ P` is strictly unital when `P` is.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bimodules in bordered Heegaard Floer homology*,
  Geom. Topol. **19** (2015), 525–724, [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), §2
  (the bimodule `B ⊠ P` induced by a type `DA` bimodule `P`).
-/

public section

namespace TauCeti

namespace TypeDAStructure

variable {R A B : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {S : Type*} {ιB : S → B} {Y : Type*} [Fintype Y]
  (P : TypeDAStructure dA dB ιB Y)

/-- The coefficient matrices of a type `DA` bimodule are morphisms of its underlying type `D`
structure. -/
theorem coeff_mem_morphisms (n : ℕ) (a : Fin n → A) :
    P.coeff n a ∈ TypeDStructure.morphisms P.toTypeD P.toTypeD :=
  TypeDStructure.mem_morphisms_iff.mpr fun y y' => by
    rw [toTypeD_idem]
    exact ⟨P.idem_mul_coeff n a y y', P.coeff_mul_idem n a y y'⟩

variable [CharP R 2] (hdB : IsUngradedDGAlgebra dB) (hdι : ∀ s, dB (ιB s) = 0)

include hdι in
/-- The operations of `B ⊠ P` on all row vectors `Y → B` preserve the induced module. -/
private theorem boxModule_act_mem_inducedModule (n : ℕ) (a : Fin n → A) {ψ : Y → B}
    (hψ : ψ ∈ P.toTypeD.inducedModule) :
    (P.boxModule hdB.isUngradedDGRightModule).act n a ψ ∈ P.toTypeD.inducedModule := by
  rw [boxModule_act_apply]
  refine add_mem ?_ (TypeDStructure.mem_inducedModule_iff_mem_boxTensor.mpr
    (TypeDStructure.continuationMap_mem_boxTensor (P.coeff_mem_morphisms n a) ψ))
  split_ifs
  · refine TypeDStructure.mem_inducedModule_iff.mpr fun y => ?_
    have h := congrArg dB (TypeDStructure.mem_inducedModule_iff.mp hψ y)
    rwa [hdB.map_mul, hdι, mul_zero, add_zero] at h
  · exact zero_mem _

/-- **The `A∞` right module `B ⊠ P` over `A`** induced by a type `DA` bimodule `P = ^B P_A`, on the
differential left `B`-module induced by the type `D` structure underlying `P`: its operations are
`m₁ ψ = dB ψ + ψ ⬝ δ₀` and `m_{n+1}(ψ, a₁, …, aₙ) = ψ ⬝ δₙ(a₁, …, aₙ)`. -/
noncomputable def inducedModule : UngradedAInfinityRightModule dA P.toTypeD.inducedModule :=
  (P.boxModule hdB.isUngradedDGRightModule).restrict (P.toTypeD.inducedModule.restrictScalars R)
    fun n a _ hψ => P.boxModule_act_mem_inducedModule hdB hdι n a hψ

/-- The operations of `B ⊠ P` are those of `TauCeti.TypeDAStructure.boxModule` for the regular
right module `B`. -/
theorem coe_inducedModule_act_apply (n : ℕ) (a : Fin n → A) (ψ : P.toTypeD.inducedModule) :
    ((P.inducedModule hdB hdι).act n a ψ : Y → B) =
      (P.boxModule hdB.isUngradedDGRightModule).act n a ψ :=
  UngradedAInfinityRightModule.coe_restrict_act_apply ..

/-- The operation `m₁` of `B ⊠ P` is the differential of the module induced by the type `D`
structure underlying `P`. -/
@[simp]
theorem inducedModule_act_zero (a : Fin 0 → A) :
    (P.inducedModule hdB hdι).act 0 a = P.toTypeD.inducedDifferential hdB hdι := by
  refine LinearMap.ext fun ψ => Subtype.ext (funext fun y => ?_)
  rw [coe_inducedModule_act_apply, boxModule_act_apply,
    TypeDStructure.coe_inducedDifferential_apply, TypeDStructure.boxDifferential_apply,
    toTypeD_coeff, Subsingleton.elim a Fin.elim0]
  simp

/-- The operation `m_{n+1}(·, a₁, …, aₙ)` of `B ⊠ P`, for `n ≥ 1`, is the left `B`-linear map
induced by the coefficient matrix `δₙ(a₁, …, aₙ)`. -/
theorem inducedModule_act_of_ne_zero {n : ℕ} (hn : n ≠ 0) (a : Fin n → A) :
    (P.inducedModule hdB hdι).act n a =
      (TypeDStructure.inducedHom P.toTypeD P.toTypeD
        ⟨P.coeff n a, P.coeff_mem_morphisms n a⟩).restrictScalars R := by
  refine LinearMap.ext fun ψ => Subtype.ext ?_
  rw [coe_inducedModule_act_apply, boxModule_act_apply, ite_eq_right hn, zero_add,
    LinearMap.restrictScalars_apply, TypeDStructure.coe_inducedHom_apply]

/-- **The operations of `B ⊠ P` on the generators are the structure maps of `P`**:
`m_{n+1}(1 ⊗ y, a₁, …, aₙ)` is the row at `y` of the coefficient matrix `δₙ(a₁, …, aₙ)`, that is
`δ¹_{n+1}(y, a₁, …, aₙ)`. -/
theorem coe_inducedModule_act_generator [DecidableEq Y] (hidem : ∀ s, IsIdempotentElem (ιB s))
    (n : ℕ) (a : Fin n → A) (y : Y) :
    ((P.inducedModule hdB hdι).act n a (P.toTypeD.generator hidem y) : Y → B) = P.coeff n a y := by
  cases n with
  | zero =>
    rw [inducedModule_act_zero, TypeDStructure.coe_inducedDifferential_generator, toTypeD_coeff,
      Subsingleton.elim a Fin.elim0]
  | succ n =>
    rw [P.inducedModule_act_of_ne_zero hdB hdι n.succ_ne_zero, LinearMap.restrictScalars_apply,
      TypeDStructure.coe_inducedHom_generator]

/-- The operation `m_{n+1}` of `B ⊠ P`, `n ≥ 1`, vanishes on inputs on which `δ¹_{n+1}` does. -/
theorem inducedModule_act_eq_zero {n : ℕ} (hn : n ≠ 0) {a : Fin n → A} (h : P.coeff n a = 0) :
    (P.inducedModule hdB hdι).act n a = 0 := by
  refine LinearMap.ext fun ψ => Subtype.ext ?_
  rw [coe_inducedModule_act_apply, boxModule_act_apply, ite_eq_right hn, h, continuationMap_zero]
  simp

/-- **`B ⊠ P` is left differential graded over `B`**: `m₁` satisfies the Leibniz rule for the left
action of `B`, and the other operations are left `B`-linear. -/
theorem isLeftDG_inducedModule : (P.inducedModule hdB hdι).IsLeftDG dB where
  act_zero_smul a b ψ := by
    rw [inducedModule_act_zero, TypeDStructure.inducedDifferential_smul]
  act_smul_of_ne_zero hn a b ψ := by
    rw [P.inducedModule_act_of_ne_zero hdB hdι hn, LinearMap.restrictScalars_apply, map_smul,
      LinearMap.restrictScalars_apply]

/-- **`B ⊠ P` is strictly unital when `P` is**, for the idempotents `ιA` of `A`. -/
theorem isStrictlyUnital_inducedModule [DecidableEq Y] {T : Type*} [DecidableEq T] {ιA : T → A}
    {idemA : Y → T} (hPu : P.IsStrictlyUnital ιA idemA) :
    (P.inducedModule hdB hdι).IsStrictlyUnital ιA :=
  (UngradedAInfinityRightModule.isStrictlyUnital_iff _).2 fun _ hn a i s hi =>
    P.inducedModule_act_eq_zero hdB hdι (by omega) (hPu.coeff_eq_zero hn a i s hi)

end TypeDAStructure

end TauCeti
