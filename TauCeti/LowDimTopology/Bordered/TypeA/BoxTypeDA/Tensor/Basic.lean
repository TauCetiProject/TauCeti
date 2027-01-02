/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.TypeA.BoxTypeDA
public import TauCeti.LowDimTopology.Bordered.TypeDA.Identity
import TauCeti.Algebra.Homology.AInfinity.Module.Right.Ungraded.StrictUnit
import TauCeti.Data.Fin.Cast
import TauCeti.LowDimTopology.Bordered.TypeA.BoxTypeDA.Identity.Basic

/-!
# The box tensor product of a type `A` module with a type `DA` bimodule over the idempotents

Let `M` be an `A∞` right module over `(B, dB)` and `P = ^B P_A` a type `DA` bimodule
(`TauCeti.TypeDAStructure`) with generators `Y`, over a ring of characteristic two, such that `P` is
left bounded or the operations of `M` vanish from some arity on. The type `A` module `M ⊠ P` of
`TauCeti.TypeDAStructure.typeABoxModule` is built on all the row vectors `ψ : Y → M`, standing for
`∑ y, ψ y ⊗ y` over `R`. The box tensor product of bordered Floer theory is taken over the ring of
idempotents of `B`: the elementary tensor `m ⊗ y` only survives on the summand `m₂(m, ιB (idem y))`
of `m`. This file passes to that tensor product, and proves that the identity bimodule is a unit for
it.

* **The box tensor product over the idempotents.** `M ⊠_I P` is the submodule of row vectors with
  `m₂(ψ y, ιB (idem y)) = ψ y` for every generator `y`
  (`TauCeti.TypeDAStructure.typeABoxTensor`). When `M` is strictly unital and the idempotents are
  cycles, every operation of `M ⊠ P` preserves it
  (`TauCeti.TypeDAStructure.typeABoxAct_mem_typeABoxTensor`): in the matrix module of `M` over `Y`,
  the membership condition says that the diagonal unit `diag (ιB ∘ idem)` fixes `ψ`, and the
  operations of `M ⊠ P` are a twisted differential along the block matrix of `P`, whose entries
  to `y` lie in the summand of `ιB (idem y)` on the right. So `M ⊠_I P` is again an `A∞` module
  over `(A, dA)` (`TauCeti.TypeDAStructure.typeABoxTensorModule`), whose operations vanish from
  some arity on when those of `M` and `P` do, so that it can be paired again. When `P` is strictly
  unital for the idempotents `ιA` of `A`, so is `M ⊠_I P`
  (`TauCeti.TypeDAStructure.isStrictlyUnital_typeABoxTensorModule`), and its operation
  `m₂(·, ιA s)` keeps the components at the generators with right idempotent `s` and kills the
  others (`TauCeti.TypeDAStructure.coe_typeABoxTensorModule_act_one_idem_apply`).
* **The unit law.** Let the idempotents `ι s` of `A` be orthogonal cycles summing to `1`, and let
  `[I]` be the identity bimodule (`TauCeti.TypeDAStructure.identity`), with one generator `s` at
  each idempotent and the single operation `δ¹₂(s, a) = ∑ t, ι s * a * ι t ⊗ t`. The block matrix
  of `[I]` only has entries from `x` to `x + 1`, so the operations of `M ⊠ [I]` are those of the
  matrix module of `M` along the matrices `(ι s * aₗ * ι t)_{s, t}`
  (`TauCeti.TypeDAStructure.typeABoxAct_identity_apply`). For a strictly unital `M`, on
  `M ⊠_I [I]` the units on the left of these inputs are absorbed by the previous input and by `ψ`,
  and summing the units on the right gives `aₗ * ∑ t, ι t = aₗ`, so that
  `∑ s, m_{n+1}(ψ, a₁, …, aₙ) s = m_{n+1}(∑ s, ψ s, a₁, …, aₙ)`
  (`TauCeti.TypeDAStructure.sum_typeABoxAct_identity_apply`). When moreover `m₂(m, 1) = m`, the
  map `ψ ↦ ∑ s, ψ s` is a linear equivalence `M ⊠_I [I] ≃ M` with inverse
  `m ↦ (s ↦ m₂(m, ι s))` (`TauCeti.TypeDAStructure.typeABoxTensorIdentityEquiv`), and it intertwines
  the operations (`TauCeti.TypeDAStructure.typeABoxTensorIdentityEquiv_act`), so that both it and
  its inverse are strict morphisms of `A∞` modules
  (`TauCeti.UngradedAInfinityRightModuleHom.ofLinearMap`). The identity bimodule is left bounded
  (`TauCeti.TypeDAStructure.isLeftBounded_identity`), so the unit law holds for every such `M`, with
  no bound on its operations.

On all row vectors the unit law fails: `M ⊠ [I]` has the row vectors with `ψ s` outside the summand
of `ι s`, the elementary tensors that vanish over the idempotents.

## Main definitions

* `TauCeti.TypeDAStructure.typeABoxTensor`: the row vectors of `M ⊠_I P`.
* `TauCeti.TypeDAStructure.typeABoxTensorProj`: the projection of the row vectors onto `M ⊠_I P`,
  when the units of `B` are idempotent cycles.
* `TauCeti.TypeDAStructure.typeABoxTensorModule`: the `A∞` module `M ⊠_I P`.
* `TauCeti.TypeDAStructure.typeABoxTensorIdentityEquiv`: the identification `M ⊠_I [I] ≃ M`.

## Main results

* `TauCeti.TypeDAStructure.typeABoxAct_mem_typeABoxTensor`: the operations of `M ⊠ P` preserve
  `M ⊠_I P`.
* `TauCeti.TypeDAStructure.exists_forall_ge_typeABoxTensorModule_act_eq_zero`: the operations of
  `M ⊠_I P` vanish from some arity on.
* `TauCeti.TypeDAStructure.isStrictlyUnital_typeABoxTensorModule`: `M ⊠_I P` is strictly unital.
* `TauCeti.TypeDAStructure.coe_typeABoxTensorModule_act_one_idem_apply`: the operation
  `m₂(·, ιA s)` of `M ⊠_I P`.
* `TauCeti.TypeDAStructure.typeABoxAct_identity_apply`: the operations of `M ⊠ [I]`.
* `TauCeti.TypeDAStructure.sum_typeABoxAct_identity_apply`: summing the components of the
  operations of `M ⊠_I [I]`.
* `TauCeti.TypeDAStructure.typeABoxTensorIdentityEquiv_act`: `M ⊠_I [I] ≃ M` intertwines the
  operations.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bimodules in bordered Heegaard Floer homology*,
  Geom. Topol. **19** (2015), 525–724, [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), §2
  (box tensor products of type `A` modules with type `DA` bimodules over the idempotents, and the
  identity type `DA` bimodule).
-/

public section

open Finset

namespace TauCeti

namespace TypeDAStructure

variable {R A B : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  {M : Type*} [AddCommGroup M] [Module R M]

/-! ### The box tensor product over the idempotents -/

section BoxTensor

variable {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {S : Type*} {ιB : S → B} {Y : Type*} [Fintype Y]
  (P : TypeDAStructure dA dB ιB Y) (Mm : UngradedAInfinityRightModule dB M)

/-- The row vectors of the **box tensor product** `M ⊠_I P` over the idempotents of a type `A`
module `M` with a type `DA` bimodule `P`: the row vectors `ψ : Y → M`, standing for
`∑ y, ψ y ⊗ y`, with `m₂(ψ y, ιB (idem y)) = ψ y` for every generator `y`. For a strictly unital
module whose idempotents are cycles the operations of `M ⊠ P` preserve them
(`TauCeti.TypeDAStructure.typeABoxAct_mem_typeABoxTensor`), and they form the `A∞` module
`TauCeti.TypeDAStructure.typeABoxTensorModule`. -/
def typeABoxTensor : Submodule R (Y → M) where
  carrier := {ψ | ∀ y, Mm.act 1 (fun _ => ιB (P.idem y)) (ψ y) = ψ y}
  add_mem' {φ ψ} hφ hψ y := by simp [hφ y, hψ y]
  zero_mem' := by simp
  smul_mem' r φ hφ y := by simp [hφ y]

@[simp]
theorem mem_typeABoxTensor_iff {ψ : Y → M} :
    ψ ∈ P.typeABoxTensor Mm ↔ ∀ y, Mm.act 1 (fun _ => ιB (P.idem y)) (ψ y) = ψ y :=
  Iff.rfl

/-- The row vectors of the box tensor product of `M` with the type `D` structure underlying `P` are
those of `M ⊠_I P`. -/
theorem toTypeD_typeABoxTensor : P.toTypeD.typeABoxTensor Mm = P.typeABoxTensor Mm := by
  ext ψ
  rw [mem_typeABoxTensor_iff, TypeDStructure.mem_typeABoxTensor_iff, toTypeD_idem]

/-- The **projection onto the box tensor product** `M ⊠_I P` of the row vectors `Y → M`, for a
strictly unital module `M` whose units `ιB s` are idempotent cycles, over a ring of characteristic
two: `ψ ↦ (y ↦ m₂(ψ y, ιB (idem y)))`. It exhibits `M ⊠_I P` as a direct summand of `Y → M`. -/
noncomputable def typeABoxTensorProj [CharP R 2] (hMm : Mm.IsStrictlyUnital ιB)
    (hι : ∀ s, dB (ιB s) = 0) (hidem : ∀ s, IsIdempotentElem (ιB s)) :
    (Y → M) →ₗ[R] P.typeABoxTensor Mm :=
  (LinearMap.pi fun y => Mm.act 1 (fun _ => ιB (P.idem y)) ∘ₗ LinearMap.proj y).codRestrict _
    fun ψ y => hMm.act_one_act_one (hι _) (hidem _) (ψ y)

/-- The projection onto `M ⊠_I P` acts on the component at `y` by `m₂(·, ιB (idem y))`. -/
@[simp]
theorem coe_typeABoxTensorProj_apply [CharP R 2] (hMm : Mm.IsStrictlyUnital ιB)
    (hι : ∀ s, dB (ιB s) = 0) (hidem : ∀ s, IsIdempotentElem (ιB s)) (ψ : Y → M) :
    (P.typeABoxTensorProj Mm hMm hι hidem ψ : Y → M) =
      fun y => Mm.act 1 (fun _ => ιB (P.idem y)) (ψ y) :=
  (rfl)

/-- The projection restricts to the identity on `M ⊠_I P`. -/
@[simp]
theorem typeABoxTensorProj_coe [CharP R 2] (hMm : Mm.IsStrictlyUnital ιB)
    (hι : ∀ s, dB (ιB s) = 0) (hidem : ∀ s, IsIdempotentElem (ιB s)) (ψ : P.typeABoxTensor Mm) :
    P.typeABoxTensorProj Mm hMm hι hidem ψ = ψ :=
  Subtype.ext <| funext ψ.property

variable [DecidableEq Y] {P Mm}

/-- **The operations of `M ⊠ P` preserve `M ⊠_I P`** when `M` is strictly unital and its
idempotents are cycles, over a ring of characteristic two. -/
theorem typeABoxAct_mem_typeABoxTensor [CharP R 2] (hMm : Mm.IsStrictlyUnital ιB)
    (hι : ∀ s, dB (ιB s) = 0) (h : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0)
    (n : ℕ) (a : Fin n → A) {ψ : Y → M} (hψ : ψ ∈ P.typeABoxTensor Mm) :
    P.typeABoxAct Mm n a ψ ∈ P.typeABoxTensor Mm := by
  -- In the matrix module of `M` over `Y`, membership says that the diagonal unit
  -- `diag (ιB ∘ idem)` fixes the row vector under `m₂`.
  have hfix (φ : Y → M) : (Mm.matrix Y).act 1 (fun _ => Matrix.diagonal fun y => ιB (P.idem y)) φ =
      φ ↔ φ ∈ P.typeABoxTensor Mm := by
    simp only [UngradedAInfinityRightModule.matrix_act, funext_iff,
      UngradedAInfinityRightModule.matrixAct_one_diagonal_apply, mem_typeABoxTensor_iff]
  have hD : dB.mapMatrix (Matrix.diagonal fun y => ιB (P.idem y)) = 0 := by
    rw [LinearMap.mapMatrix_apply, Matrix.diagonal_map (map_zero dB)]
    simp [hι]
  rw [← hfix, P.typeABoxAct_apply_eq_twistedDifferential Mm h]
  refine (hMm.matrix Y).act_one_matrix_twistedDifferential_apply (Fin (n + 1)) (s := P.idem) hD
    (fun x => ?_) ?_
  · ext y y'
    rw [Matrix.mul_diagonal, P.blockMatrix_apply_mul_idem]
  · by_cases h0 : Fin.last n = 0
    · rw [h0, Pi.single_eq_same, hfix]
      exact hψ
    · rw [Pi.single_eq_of_ne h0, map_zero]

variable (P) in
/-- **The box tensor product `M ⊠_I P` over the idempotents** of a strictly unital type `A`
module `M`, whose idempotents are cycles, with a type `DA` bimodule `P`, over a ring of
characteristic two, when `P` is left bounded or the operations of `M` vanish from some arity on:
the restriction of the `A∞` module `M ⊠ P` (`TauCeti.TypeDAStructure.typeABoxModule`) to the row
vectors of `TauCeti.TypeDAStructure.typeABoxTensor`. -/
noncomputable def typeABoxTensorModule [CharP R 2] (hMm : Mm.IsStrictlyUnital ιB)
    (hι : ∀ s, dB (ιB s) = 0) (h : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0) :
    UngradedAInfinityRightModule dA (P.typeABoxTensor Mm) :=
  (P.typeABoxModule Mm h).restrict (P.typeABoxTensor Mm) fun n a _ hψ => by
    rw [typeABoxModule_act]
    exact typeABoxAct_mem_typeABoxTensor hMm hι h n a hψ

/-- The operations of `M ⊠_I P` are those of `M ⊠ P`. -/
@[simp]
theorem coe_typeABoxTensorModule_act_apply [CharP R 2] (hMm : Mm.IsStrictlyUnital ιB)
    (hι : ∀ s, dB (ιB s) = 0) (h : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0)
    (n : ℕ) (a : Fin n → A) (ψ : P.typeABoxTensor Mm) :
    ((P.typeABoxTensorModule hMm hι h).act n a ψ : Y → M) = P.typeABoxAct Mm n a ψ := by
  rw [typeABoxTensorModule, UngradedAInfinityRightModule.coe_restrict_act_apply,
    typeABoxModule_act]

variable (P) in
/-- For a differential module `M`, the operations of `M ⊠_I P` are those of
`TauCeti.TypeDAStructure.boxModule`: `m₁ ψ = dM ψ + ψ ⬝ δ₀` and `m_{n+1}(ψ, a) = ψ ⬝ δₙ(a)`. No
boundedness of `P` is needed, as a differential module has no operations beyond `m₂`. -/
theorem coe_typeABoxTensorModule_toUngradedAInfinityRightModule_act_apply [CharP R 2]
    [Module Bᵐᵒᵖ M] [SMulCommClass R Bᵐᵒᵖ M] [IsScalarTower R Bᵐᵒᵖ M] {dM : M →ₗ[R] M}
    (hM : IsUngradedDGRightModule dB dM) (hι : ∀ s, dB (ιB s) = 0) (n : ℕ) (a : Fin n → A)
    (ψ : P.typeABoxTensor hM.toUngradedAInfinityRightModule) :
    ((P.typeABoxTensorModule (hM.isStrictlyUnital_toUngradedAInfinityRightModule ιB) hι
        (.inr ⟨2, fun _ => hM.toUngradedAInfinityRightModule_act_eq_zero_of_two_le⟩)).act n a ψ :
        Y → M) = (P.boxModule hM).act n a ψ := by
  rw [coe_typeABoxTensorModule_act_apply, ← typeABoxModule_toUngradedAInfinityRightModule,
    typeABoxModule_act]

/-- The operations of `M ⊠_I P` vanish from some arity on when those of `M` and `P` do, so that
`M ⊠_I P` can be paired again. -/
theorem exists_forall_ge_typeABoxTensorModule_act_eq_zero [CharP R 2]
    (hMm : Mm.IsStrictlyUnital ιB) (hι : ∀ s, dB (ιB s) = 0)
    (hM : ∃ K, ∀ k, K ≤ k → Mm.act k = 0) (hP : ∃ L, ∀ l, L ≤ l → P.coeff l = 0) :
    ∃ K, ∀ k, K ≤ k → (P.typeABoxTensorModule hMm hι (Or.inr hM)).act k = 0 := by
  obtain ⟨K, hK⟩ := P.exists_forall_ge_typeABoxModule_act_eq_zero Mm hM hP
  refine ⟨K, fun k hk => MultilinearMap.ext fun a => LinearMap.ext fun ψ => Subtype.ext ?_⟩
  have h := hK k hk
  rw [typeABoxModule_act] at h
  rw [coe_typeABoxTensorModule_act_apply, h]
  rfl

end BoxTensor

/-! ### Strict units of `M ⊠_I P` -/

section StrictUnit

variable {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {S : Type*} {ιB : S → B} {Y : Type*} [Fintype Y]
  [DecidableEq Y] {P : TypeDAStructure dA dB ιB Y} {Mm : UngradedAInfinityRightModule dB M}
  {T : Type*} [DecidableEq T] {ιA : T → A} {idemA : Y → T} [CharP R 2]

/-- **`M ⊠_I P` is strictly unital** when `M` is strictly unital for the units `ιB` of `B` and `P`
is strictly unital for the idempotents `ιA` of `A`, as `M ⊠ P` is
(`TauCeti.TypeDAStructure.isStrictlyUnital_typeABoxModule`). -/
theorem isStrictlyUnital_typeABoxTensorModule (hMm : Mm.IsStrictlyUnital ιB)
    (hι : ∀ s, dB (ιB s) = 0) (h : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0)
    (hPu : P.IsStrictlyUnital ιA idemA) :
    (P.typeABoxTensorModule hMm hι h).IsStrictlyUnital ιA :=
  (P.isStrictlyUnital_typeABoxModule Mm hMm hPu h).restrict _ _

/-- **The operation `m₂(·, ιA s)` of `M ⊠_I P`** keeps the components of a row vector at the
generators with right idempotent `s` and kills the others, for `M` strictly unital for the units
`ιB` and `P` strictly unital for the idempotents `ιA`. -/
theorem coe_typeABoxTensorModule_act_one_idem_apply (hMm : Mm.IsStrictlyUnital ιB)
    (hι : ∀ s, dB (ιB s) = 0) (h : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0)
    (hPu : P.IsStrictlyUnital ιA idemA) (s : T) (ψ : P.typeABoxTensor Mm) (y : Y) :
    ((P.typeABoxTensorModule hMm hι h).act 1 (fun _ => ιA s) ψ : Y → M) y =
      if idemA y = s then (ψ : Y → M) y else 0 := by
  rw [coe_typeABoxTensorModule_act_apply,
    P.typeABoxAct_one_idem_apply Mm hMm hPu h, ψ.property y]

end StrictUnit

/-! ### The identity bimodule is a unit -/

section Identity

variable {d : A →ₗ[R] A} {S : Type*} {ι : S → A} [Fintype S] [DecidableEq S] [CharP R 2]
  {Mm : UngradedAInfinityRightModule d M} (hd : IsUngradedDGAlgebra d) (hι : ∀ s, d (ι s) = 0)
  (hιι : ∀ s, ι s * ι s = ι s) (hsum : ∑ s, ι s = 1)

/-- **The operations of `M ⊠ [I]`.** The block matrix of the identity bimodule only has entries
from `x` to `x + 1`, the matrices `δ¹₂(aₓ₊₁) = (ι s * aₓ₊₁ * ι t)_{s, t}`, so the only cut of
`a₁, …, aₙ` contributing to `m_{n+1}(ψ, a₁, …, aₙ)` is the cut into single inputs: the operations
of `M ⊠ [I]` are those of the matrix module of `M` along these matrices. As `[I]` is left bounded,
the operations of `M` need not vanish from any arity on. -/
theorem typeABoxAct_identity_apply (n : ℕ) (a : Fin n → A) (ψ : S → M) :
    (identity ι hd hι hιι hsum).typeABoxAct Mm n a ψ =
      Mm.matrixAct S n (fun l => (identity ι hd hι hιι hsum).coeff 1 fun _ => a l) ψ := by
  set P := identity ι hd hι hιι hsum
  -- A path from `0` to `n` taking steps of one is the identity.
  have hpath {k : ℕ} (x : Fin (k + 1) → Fin (n + 1)) (h0 : x 0 = 0)
      (hstep : ∀ t : Fin k, (x t.succ : ℕ) = x t.castSucc + 1) (t : Fin (k + 1)) :
      (x t : ℕ) = t :=
    (Fin.apply_eq_apply_zero_add_of_succ_eq (x := fun t => (x t : ℕ)) hstep t).trans
      (by simp only [h0, Fin.val_zero, Nat.zero_add])
  -- Every other path from `0` to `n` meets a vanishing entry.
  have hterm {k : ℕ} (x : Fin (k + 1) → Fin (n + 1)) (hx : x 0 = 0 ∧ x (Fin.last k) = Fin.last n)
      (hne : ¬(k = n ∧ ∀ t, (x t : ℕ) = t)) :
      (Mm.matrix S).act k (fun t => P.blockMatrix a (x t.castSucc) (x t.succ)) ψ = 0 := by
    by_cases hs : ∀ t : Fin k, (x t.succ : ℕ) = x t.castSucc + 1
    · refine absurd ⟨?_, hpath x hx.1 hs⟩ hne
      have h := hpath x hx.1 hs (Fin.last k)
      rw [hx.2] at h
      simpa using h.symm
    · push Not at hs
      obtain ⟨t, ht⟩ := hs
      rw [((Mm.matrix S).act k).map_coord_zero t
        (identity_blockMatrix_apply_eq_zero hd hι hιι hsum a ht), LinearMap.zero_apply]
  obtain ⟨K, hK⟩ := P.exists_forall_ge_typeABoxAct_apply Mm
    (Or.inl (isLeftBounded_identity hd hι hιι hsum)) n
  rw [hK (max K (n + 1)) (le_max_left _ _),
    Finset.sum_eq_single n (fun k _ hk => Finset.sum_eq_zero fun x _ => by
      split_ifs with hx
      · exact hterm x hx fun h => hk h.1
      · rfl) (fun h => absurd (Finset.mem_range.mpr (by omega)) h),
    Fintype.sum_eq_single (fun t => t) (fun x hx => by
      split_ifs with hx'
      · exact hterm x hx' fun h => hx (funext fun t => Fin.ext (h.2 t))
      · rfl), ite_eq_left ⟨rfl, rfl⟩, UngradedAInfinityRightModule.matrix_act]
  exact congrArg (fun F => Mm.matrixAct S n F ψ)
    (funext (identity_blockMatrix_castSucc_succ hd hι hιι hsum a))

/-- **Summing the components of the operations of `M ⊠_I [I]`.** For a strictly unital module `M`
and a row vector `ψ` of `M ⊠_I [I]`, the sum of the components of `m_{n+1}(ψ, a₁, …, aₙ)` is
`m_{n+1}(∑ s, ψ s, a₁, …, aₙ)`. Each path `s₀ → s₁ → ⋯ → sₙ` contributes
`m_{n+1}(ψ s₀, ι s₀ a₁ ι s₁, …, ι sₙ₋₁ aₙ ι sₙ)`; the unit `ι s₀` is absorbed by `ψ s₀` and each
`ι sₗ` on the left of an input by the previous input, and summing over the units `ι sₗ` on the
right gives `aₗ * ∑ t, ι t = aₗ`. -/
theorem sum_typeABoxAct_identity_apply (hMm : Mm.IsStrictlyUnital ι) (n : ℕ)
    (a : Fin n → A) {ψ : S → M} (hψ : ψ ∈ (identity ι hd hι hιι hsum).typeABoxTensor Mm) :
    ∑ s, (identity ι hd hι hιι hsum).typeABoxAct Mm n a ψ s = Mm.act n a (∑ s, ψ s) := by
  simp only [mem_typeABoxTensor_iff, identity_idem] at hψ
  -- The sum of the components is the sum over all paths of generators.
  simp only [typeABoxAct_identity_apply hd hι hιι hsum,
    UngradedAInfinityRightModule.matrixAct_apply, identity_coeff_one_apply]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, map_sum]
  cases n with
  | zero =>
    rw [← (Equiv.funUnique (Fin 1) S).symm.sum_comp]
    exact Finset.sum_congr rfl fun s _ => congrArg (fun c => Mm.act 0 c _) (Subsingleton.elim _ _)
  | succ n =>
    -- Absorb the units on the left of the inputs.
    have habs (u : Fin (n + 2) → S) :
        Mm.act (n + 1) (fun l => ι (u l.castSucc) * a l * ι (u l.succ)) (ψ (u 0)) =
          Mm.act (n + 1) (fun l => a l * ι (u l.succ)) (ψ (u 0)) := by
      simp_rw [mul_assoc]
      exact hMm.act_unit_mul hι (fun l => u l.castSucc) (fun l => a l * ι (u l.succ))
        (fun l => by rw [Fin.succ_castSucc, mul_assoc, hιι]) (hψ (u 0))
    simp only [habs]
    -- Sum over the units on the right of the inputs.
    rw [← (Fin.consEquiv fun _ => S).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
    rw [← LinearMap.sum_apply, ← MultilinearMap.map_sum (Mm.act (n + 1)) fun l t => a l * ι t]
    simp only [← Finset.mul_sum, hsum, mul_one]

/-- **The identity bimodule is a unit: `M ⊠_I [I] ≃ M`.** For a strictly unital module `M` with
`m₂(m, 1) = m`, over orthogonal idempotent cycles `ι s` summing to `1`, the map `ψ ↦ ∑ s, ψ s`
identifies the row vectors of `M ⊠_I [I]` with `M`, with inverse `m ↦ (s ↦ m₂(m, ι s))`. It
intertwines the operations (`TauCeti.TypeDAStructure.typeABoxTensorIdentityEquiv_act`). -/
noncomputable def typeABoxTensorIdentityEquiv (hMm : Mm.IsStrictlyUnital ι)
    (hιo : ∀ s t, s ≠ t → ι s * ι t = 0) (hM1 : ∀ m, Mm.act 1 (fun _ => 1) m = m) :
    (identity ι hd hι hιι hsum).typeABoxTensor Mm ≃ₗ[R] M where
  toFun ψ := ∑ s, (ψ : S → M) s
  map_add' ψ φ := by simp [Finset.sum_add_distrib]
  map_smul' r ψ := by simp [Finset.smul_sum]
  invFun m := ⟨fun s => Mm.act 1 (fun _ => ι s) m, fun s => by
    simpa using hMm.act_one_act_one (hι s) (hιι s) m⟩
  left_inv ψ := by
    obtain ⟨ψ, hψ⟩ := ψ
    simp only [mem_typeABoxTensor_iff, identity_idem] at hψ
    refine Subtype.ext (funext fun t => ?_)
    -- The unit `ι t` kills the components `ψ s`, `s ≠ t`, and fixes `ψ t`.
    have h (s : S) : Mm.act 1 (fun _ => ι t) (ψ s) = if s = t then ψ t else 0 := by
      conv_lhs => rw [← hψ s]
      rw [hMm.act_one_act (hι t) (n := 0)]
      split_ifs with hst
      · subst hst
        have hu : Function.update (fun _ : Fin 1 => ι s) (Fin.last 0) (ι s * ι s) = fun _ => ι s :=
          funext fun l => by rw [Fin.fin_one_eq_zero l, hιι]; simp
        exact (congrArg (fun c => Mm.act 1 c (ψ s)) hu).trans (hψ s)
      · rw [(Mm.act (0 + 1)).map_coord_zero (Fin.last 0)
          (by rw [Function.update_self, hιo s t hst]), LinearMap.zero_apply]
    simp [map_sum, h]
  right_inv m := by
    dsimp only
    have hr (r : Fin 1 → S) :
        (fun _ : Fin 1 => ι (Equiv.funUnique (Fin 1) S r)) = fun l => ι (r l) :=
      funext fun l => by rw [Fin.fin_one_eq_zero l]; rfl
    rw [← LinearMap.sum_apply, ← (Equiv.funUnique (Fin 1) S).sum_comp]
    simp only [hr]
    rw [← MultilinearMap.map_sum (Mm.act 1) fun _ t => ι t, hsum, hM1]

/-- `M ⊠_I [I] ≃ M` sums the components of a row vector. -/
@[simp]
theorem typeABoxTensorIdentityEquiv_apply (hMm : Mm.IsStrictlyUnital ι)
    (hιo : ∀ s t, s ≠ t → ι s * ι t = 0) (hM1 : ∀ m, Mm.act 1 (fun _ => 1) m = m)
    (ψ : (identity ι hd hι hιι hsum).typeABoxTensor Mm) :
    typeABoxTensorIdentityEquiv hd hι hιι hsum hMm hιo hM1 ψ = ∑ s, (ψ : S → M) s :=
  (rfl)

/-- The inverse `M ≃ M ⊠_I [I]` sends `m` to the row vector `s ↦ m₂(m, ι s)`. -/
@[simp]
theorem coe_typeABoxTensorIdentityEquiv_symm_apply (hMm : Mm.IsStrictlyUnital ι)
    (hιo : ∀ s t, s ≠ t → ι s * ι t = 0) (hM1 : ∀ m, Mm.act 1 (fun _ => 1) m = m) (m : M)
    (s : S) :
    ((typeABoxTensorIdentityEquiv hd hι hιι hsum hMm hιo hM1).symm m : S → M) s =
      Mm.act 1 (fun _ => ι s) m :=
  (rfl)

/-- `M ⊠_I [I] ≃ M` identifies the row vectors with entries in a submodule `N` of `M` preserved by
the idempotents with the elements of `N`. -/
theorem typeABoxTensorIdentityEquiv_mem_iff (hMm : Mm.IsStrictlyUnital ι)
    (hιo : ∀ s t, s ≠ t → ι s * ι t = 0) (hM1 : ∀ m, Mm.act 1 (fun _ => 1) m = m)
    {N : Submodule R M} (hN : ∀ s, ∀ m ∈ N, Mm.act 1 (fun _ => ι s) m ∈ N)
    {ψ : (identity ι hd hι hιι hsum).typeABoxTensor Mm} :
    typeABoxTensorIdentityEquiv hd hι hιι hsum hMm hιo hM1 ψ ∈ N ↔ ∀ s, (ψ : S → M) s ∈ N := by
  refine ⟨fun h s => ?_, fun h => ?_⟩
  · rw [← (typeABoxTensorIdentityEquiv hd hι hιι hsum hMm hιo hM1).symm_apply_apply ψ,
      coe_typeABoxTensorIdentityEquiv_symm_apply]
    exact hN s _ h
  · rw [typeABoxTensorIdentityEquiv_apply]
    exact N.sum_mem fun s _ => h s

/-- **`M ⊠_I [I] ≃ M` intertwines the operations**, so that it is a strict isomorphism of `A∞`
modules (`TauCeti.UngradedAInfinityRightModuleHom.ofLinearMap`). -/
theorem typeABoxTensorIdentityEquiv_act (hMm : Mm.IsStrictlyUnital ι)
    (hιo : ∀ s t, s ≠ t → ι s * ι t = 0) (hM1 : ∀ m, Mm.act 1 (fun _ => 1) m = m)
    (n : ℕ) (a : Fin n → A)
    (ψ : (identity ι hd hι hιι hsum).typeABoxTensor Mm) :
    typeABoxTensorIdentityEquiv hd hι hιι hsum hMm hιo hM1
        ((typeABoxTensorModule (identity ι hd hι hιι hsum) hMm hι
          (Or.inl (isLeftBounded_identity hd hι hιι hsum))).act n a ψ) =
      Mm.act n a (typeABoxTensorIdentityEquiv hd hι hιι hsum hMm hιo hM1 ψ) := by
  rw [typeABoxTensorIdentityEquiv_apply, typeABoxTensorIdentityEquiv_apply,
    coe_typeABoxTensorModule_act_apply]
  exact sum_typeABoxAct_identity_apply hd hι hιι hsum hMm n a ψ.property

/-- The inverse `M ≃ M ⊠_I [I]` intertwines the operations. -/
theorem typeABoxTensorIdentityEquiv_symm_act (hMm : Mm.IsStrictlyUnital ι)
    (hιo : ∀ s t, s ≠ t → ι s * ι t = 0) (hM1 : ∀ m, Mm.act 1 (fun _ => 1) m = m)
    (n : ℕ) (a : Fin n → A) (m : M) :
    (typeABoxTensorIdentityEquiv hd hι hιι hsum hMm hιo hM1).symm (Mm.act n a m) =
      (typeABoxTensorModule (identity ι hd hι hιι hsum) hMm hι
          (Or.inl (isLeftBounded_identity hd hι hιι hsum))).act n a
        ((typeABoxTensorIdentityEquiv hd hι hιι hsum hMm hιo hM1).symm m) := by
  rw [LinearEquiv.symm_apply_eq, typeABoxTensorIdentityEquiv_act, LinearEquiv.apply_symm_apply]

end Identity

end TypeDAStructure

end TauCeti
