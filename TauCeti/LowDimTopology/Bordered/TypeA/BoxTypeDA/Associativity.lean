/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.TypeA.Associativity
public import TauCeti.LowDimTopology.Bordered.TypeA.BoxTypeDA.Tensor.Basic
import TauCeti.LowDimTopology.Bordered.TypeA.Restrict

/-!
# Associativity of the box tensor products over the idempotents

Let `M` be a strictly unital `A∞` right module over `(B, dB)`, `P = ^B P_A` a strictly unital type
`DA` bimodule with generators `Y`, compatible with right idempotents `idemA : Y → T`, and `N` a type
`D` structure over `A` with generators `X`, over a ring of characteristic two. Suppose that `P` is
left bounded and `N` is bounded, or that the operations of `M` vanish from some arity on and `N` is
bounded or the operations of `P` vanish from some arity on. The box tensor products of bordered
Floer theory are taken over the rings of idempotents. This file proves that they are associative:

`(M ⊠_I P) ⊠_I N ≅ M ⊠_I (P ⊠_I N)`,

by a linear equivalence intertwining the box tensor differentials. On all row vectors, over `R`,
this is `TauCeti.TypeDAStructure.typeABoxDifferential_typeABoxModule`; here both sides are cut down
to the elementary tensors that survive over the idempotents.

* **The left side.** `M ⊠_I P` (`TauCeti.TypeDAStructure.typeABoxTensorModule`) is strictly unital
  for the idempotents `ιA` of `A`
  (`TauCeti.TypeDAStructure.isStrictlyUnital_typeABoxTensorModule`), so its box tensor product
  `(M ⊠_I P) ⊠_I N` with `N` over the idempotents is defined
  (`TauCeti.TypeDStructure.typeABoxTensorDifferential`). Its operation `m₂(·, ιA s)` keeps the
  components at the generators `y` with `idemA y = s` and kills the others
  (`TauCeti.TypeDAStructure.coe_typeABoxTensorModule_act_one_idem_apply`), so the row vectors
  `φ : X → M ⊠_I P` of `(M ⊠_I P) ⊠_I N` are those with `φ x y = 0` whenever
  `idemA y ≠ idem x` (`TauCeti.TypeDAStructure.mem_typeABoxTensor_typeABoxTensorModule_iff`).
* **The right side.** `P ⊠_I N` (`TauCeti.TypeDAStructure.boxTensorTypeD`) has the generators
  `y ⊗ x` with `idemA y = idem x`, and `M ⊠_I (P ⊠_I N)` the row vectors on them fixed by the left
  idempotents of `P`.
* **The identification.** `φ ↦ (y ⊗ x ↦ φ x y)` is a linear equivalence between the two
  (`TauCeti.TypeDAStructure.typeABoxTensorAssoc`), with inverse extending by zero, and it
  intertwines the box tensor differentials
  (`TauCeti.TypeDAStructure.typeABoxTensorAssoc_typeABoxTensorDifferential`). The proof
  passes to all row vectors: the differential of `(M ⊠_I P) ⊠_I N` is that of `(M ⊠ P) ⊠ N`,
  which is that of `M ⊠ (P ⊠ N)` on the row vectors indexed by `Y × X`, and on row vectors vanishing
  off the matching generators that is the differential of `M ⊠ (P ⊠_I N)`.

## Main definitions

* `TauCeti.TypeDAStructure.typeABoxTensorAssoc`: the identification
  `(M ⊠_I P) ⊠_I N ≃ M ⊠_I (P ⊠_I N)`.

## Main results

* `TauCeti.TypeDAStructure.mem_typeABoxTensor_typeABoxTensorModule_iff`: the row vectors of
  `(M ⊠_I P) ⊠_I N`.
* `TauCeti.TypeDAStructure.typeABoxTensorAssoc_typeABoxTensorDifferential` and
  `TauCeti.TypeDAStructure.typeABoxTensorAssoc_symm_typeABoxTensorDifferential`: associativity,
  the identification intertwines the box tensor differentials, in both directions.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bimodules in bordered Heegaard Floer homology*,
  Geom. Topol. **19** (2015), 525–724, [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), §2.3
  (box tensor products over the idempotents, their boundedness hypotheses, and their
  associativity).
-/

public section

namespace TauCeti

namespace TypeDAStructure

variable {R A B : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B] [CharP R 2]
  {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {S : Type*} {ιB : S → B} {Y : Type*} [Fintype Y]
  [DecidableEq Y] {P : TypeDAStructure dA dB ιB Y} {T : Type*} [DecidableEq T] {ιA : T → A}
  {idemA : Y → T} {X : Type*} [Fintype X] [DecidableEq X] {N : TypeDStructure dA ιA X}
  {M : Type*} [AddCommGroup M] [Module R M] {Mm : UngradedAInfinityRightModule dB M}
  (hMm : Mm.IsStrictlyUnital ιB) (hιB : ∀ s, dB (ιB s) = 0)
  (hPM : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0) (hPu : P.IsStrictlyUnital ιA idemA)

omit [DecidableEq X] in
include hPu in
/-- **The row vectors of `(M ⊠_I P) ⊠_I N`.** A row vector `φ : X → M ⊠_I P` lies in the box tensor
product of `M ⊠_I P` with `N` over the idempotents exactly when its components `φ x y` vanish at
the generators `y ⊗ x` with `idemA y ≠ idem x`, the elementary tensors that vanish over the
idempotents. -/
theorem mem_typeABoxTensor_typeABoxTensorModule_iff {φ : X → P.typeABoxTensor Mm} :
    φ ∈ N.typeABoxTensor (P.typeABoxTensorModule hMm hιB hPM) ↔
      ∀ x y, idemA y ≠ N.idem x → (φ x : Y → M) y = 0 := by
  rw [TypeDStructure.mem_typeABoxTensor_iff]
  refine forall_congr' fun x => ?_
  rw [Subtype.ext_iff, funext_iff]
  refine forall_congr' fun y => ?_
  rw [coe_typeABoxTensorModule_act_one_idem_apply hMm hιB hPM hPu]
  by_cases hy : idemA y = N.idem x <;> simp [hy, eq_comm]

variable (hP : P.IsRightIdemCompatible ιA idemA) (hιA : ∀ s t, s ≠ t → ιA s * ιA t = 0)
  (hdB : IsUngradedDGAlgebra dB) (h : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0)

include hPu in
/-- **The identification `(M ⊠_I P) ⊠_I N ≃ M ⊠_I (P ⊠_I N)`** of the box tensor products over the
idempotents: a row vector `φ` of the left side, with components `φ x y` vanishing unless
`idemA y = idem x` (`TauCeti.TypeDAStructure.mem_typeABoxTensor_typeABoxTensorModule_iff`), is
sent to its restriction `y ⊗ x ↦ φ x y` to the generators of `P ⊠_I N`; the inverse extends by
zero. It intertwines the box tensor differentials
(`TauCeti.TypeDAStructure.typeABoxTensorAssoc_typeABoxTensorDifferential`). -/
noncomputable def typeABoxTensorAssoc :
    N.typeABoxTensor (P.typeABoxTensorModule hMm hιB hPM) ≃ₗ[R]
      (P.boxTensorTypeD N hP hιA hdB h).typeABoxTensor Mm where
  toFun φ := ⟨fun p => ((φ : X → P.typeABoxTensor Mm) p.val.2 : Y → M) p.val.1,
    TypeDStructure.mem_typeABoxTensor_iff.2 fun p => by
      rw [boxTensorTypeD_idem]
      exact (mem_typeABoxTensor_iff P Mm).1 ((φ : X → P.typeABoxTensor Mm) p.val.2).property
        p.val.1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun ψ := ⟨fun x => ⟨fun y => if hy : idemA y = N.idem x then
        (ψ : {p : Y × X // idemA p.1 = N.idem p.2} → M) ⟨(y, x), hy⟩ else 0,
      (mem_typeABoxTensor_iff P Mm).2 fun y => by
        split_ifs with hy
        · simpa using TypeDStructure.mem_typeABoxTensor_iff.1 ψ.property ⟨(y, x), hy⟩
        · exact map_zero _⟩,
    (mem_typeABoxTensor_typeABoxTensorModule_iff hMm hιB hPM hPu).2 fun _ _ hy => dite_eq_right hy⟩
  left_inv φ := by
    have hφ := (mem_typeABoxTensor_typeABoxTensorModule_iff hMm hιB hPM hPu).1 φ.property
    refine Subtype.ext (funext fun x => Subtype.ext (funext fun y => ?_))
    dsimp only
    split_ifs with hy
    · rfl
    · exact (hφ x y hy).symm
  right_inv ψ := Subtype.ext (funext fun p => dite_eq_left p.property)

/-- `(M ⊠_I P) ⊠_I N ≃ M ⊠_I (P ⊠_I N)` restricts a row vector to the generators of `P ⊠_I N`. -/
@[simp]
theorem coe_typeABoxTensorAssoc_apply
    (φ : N.typeABoxTensor (P.typeABoxTensorModule hMm hιB hPM)) :
    (typeABoxTensorAssoc hMm hιB hPM hPu hP hιA hdB h φ :
        {p : Y × X // idemA p.1 = N.idem p.2} → M) =
      fun p => ((φ : X → P.typeABoxTensor Mm) p.val.2 : Y → M) p.val.1 :=
  (rfl)

/-- The inverse `M ⊠_I (P ⊠_I N) ≃ (M ⊠_I P) ⊠_I N` extends a row vector by zero. -/
@[simp]
theorem coe_typeABoxTensorAssoc_symm_apply_apply
    (ψ : (P.boxTensorTypeD N hP hιA hdB h).typeABoxTensor Mm) (x : X) (y : Y) :
    (((typeABoxTensorAssoc hMm hιB hPM hPu hP hιA hdB h).symm ψ : X → P.typeABoxTensor Mm) x :
        Y → M) y =
      if hy : idemA y = N.idem x then (ψ : {p : Y × X // idemA p.1 = N.idem p.2} → M) ⟨(y, x), hy⟩
      else 0 :=
  (rfl)

omit [DecidableEq T] in
include h in
/-- The operations of the matrix modules of `M ⊠ P` and of `M ⊠_I P` along the coefficient matrix
of `N` vanish from some arity on, when `N` is bounded, or the operations of `P` and of `M` vanish
from some arity on. -/
private theorem exists_matrixAct_typeABoxModule_coeff_eq_zero
    (hN : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0) :
    ∃ K, ∀ n, K ≤ n → ((P.typeABoxModule Mm hPM).matrixAct X n fun _ => N.coeff) = 0 ∧
      ((P.typeABoxTensorModule hMm hιB hPM).matrixAct X n fun _ => N.coeff) = 0 := by
  have hbdd (hN : N.IsBounded) :
      ∃ K, ∀ n, K ≤ n → ((P.typeABoxModule Mm hPM).matrixAct X n fun _ => N.coeff) = 0 ∧
        ((P.typeABoxTensorModule hMm hιB hPM).matrixAct X n fun _ => N.coeff) = 0 := by
    obtain ⟨K, hK⟩ := hN.exists_matrixAct_eq_zero
    exact ⟨K, fun n hn => ⟨hK _ n hn, hK _ n hn⟩⟩
  rcases h with hN | hPb
  · exact hbdd hN
  rcases hN with hN | hM
  · exact hbdd hN
  · obtain ⟨K₁, hK₁⟩ := P.exists_forall_ge_typeABoxModule_act_eq_zero Mm hM hPb
    obtain ⟨K₂, hK₂⟩ := exists_forall_ge_typeABoxTensorModule_act_eq_zero hMm hιB hM hPb
    exact ⟨max K₁ K₂, fun n hn =>
      ⟨by rw [UngradedAInfinityRightModule.matrixAct_eq_zero_of_act_eq_zero _ X (hK₁ n (by omega)),
          _root_.zero_apply],
        by rw [UngradedAInfinityRightModule.matrixAct_eq_zero_of_act_eq_zero _ X (hK₂ n (by omega)),
          _root_.zero_apply]⟩⟩

omit [DecidableEq T] in
include hPM in
/-- The operations of the matrix module of `M` along the coefficient matrix of `P ⊠ N` vanish from
some arity on, when `P` is left bounded and `N` is bounded, or the operations of `M` vanish from
some arity on. -/
private theorem exists_matrixAct_boxTypeD_coeff_eq_zero
    (hN : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0) :
    ∃ K, ∀ n, K ≤ n → (Mm.matrixAct (Y × X) n fun _ => (P.boxTypeD N hdB h).coeff) = 0 := by
  have hbdd : (∃ K, ∀ k, K ≤ k → Mm.act k = 0) →
      ∃ K, ∀ n, K ≤ n → (Mm.matrixAct (Y × X) n fun _ => (P.boxTypeD N hdB h).coeff) = 0 :=
    fun ⟨K, hK⟩ => ⟨K, fun n hn => by
      rw [Mm.matrixAct_eq_zero_of_act_eq_zero _ (hK n hn), _root_.zero_apply]⟩
  rcases hPM with hPl | hM
  · rcases hN with hN | hM
    · obtain ⟨K, hK⟩ := (hPl.isBounded_boxTypeD hN hdB h).exists_matrixAct_eq_zero
      exact ⟨K, hK Mm⟩
    · exact hbdd hM
  · exact hbdd hM

/-- **Associativity of the box tensor products over the idempotents**,
`(M ⊠_I P) ⊠_I N ≅ M ⊠_I (P ⊠_I N)`: the identification
`TauCeti.TypeDAStructure.typeABoxTensorAssoc` intertwines the box tensor differential of the
strictly unital module `M ⊠_I P` with `N` and the box tensor differential of `M` with the type `D`
structure `P ⊠_I N`, when the idempotents of `A` and `B` are cycles. The boundedness hypotheses are
those of `TauCeti.TypeDAStructure.typeABoxDifferential_typeABoxModule`: they hold for instance when
`P` is left bounded and `N` is bounded, with no condition on `M`. -/
theorem typeABoxTensorAssoc_typeABoxTensorDifferential
    (hN : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0) (hιA' : ∀ t, dA (ιA t) = 0)
    (φ : N.typeABoxTensor (P.typeABoxTensorModule hMm hιB hPM)) :
    typeABoxTensorAssoc hMm hιB hPM hPu hP hιA hdB h
        (N.typeABoxTensorDifferential
          (isStrictlyUnital_typeABoxTensorModule hMm hιB hPM hPu) hιA'
          φ) =
      (P.boxTensorTypeD N hP hιA hdB h).typeABoxTensorDifferential hMm hιB
        (typeABoxTensorAssoc hMm hιB hPM hPu hP hιA hdB h φ) := by
  have hφ := (mem_typeABoxTensor_typeABoxTensorModule_iff hMm hιB hPM hPu).1 φ.property
  obtain ⟨K, hK⟩ := exists_matrixAct_typeABoxModule_coeff_eq_zero hMm hιB hPM h hN
  refine Subtype.ext (funext fun ⟨⟨y, z⟩, hp⟩ => ?_)
  -- On the left, pass from `M ⊠_I P` to `M ⊠ P`, then use associativity on all row vectors.
  have hc := N.typeABoxDifferential_comp_apply (P.typeABoxTensorModule hMm hιB hPM)
    (P.typeABoxModule Mm hPM) (P.typeABoxTensor Mm).subtype
    (fun n a m => by
      simp only [Submodule.subtype_apply, coe_typeABoxTensorModule_act_apply, typeABoxModule_act])
    (fun n hn => (hK n hn).2) (fun n hn => (hK n hn).1) φ z
  simp only [Submodule.subtype_apply] at hc
  rw [coe_typeABoxTensorAssoc_apply, TypeDStructure.coe_typeABoxTensorDifferential_apply,
    TypeDStructure.coe_typeABoxTensorDifferential_apply, coe_typeABoxTensorAssoc_apply]
  dsimp only
  rw [← hc, P.typeABoxDifferential_typeABoxModule N Mm hdB hPM h hN, boxTensorTypeD_eq_restrict]
  -- On the right, `P ⊠_I N` is the restriction of `P ⊠ N` to the matching generators, and the row
  -- vector vanishes off them.
  obtain ⟨K', hK'⟩ := exists_matrixAct_boxTypeD_coeff_eq_zero hPM hdB h hN
  exact (TypeDStructure.typeABoxDifferential_restrict_apply _ Mm _ hK'
    (φ := fun q => ((φ : X → P.typeABoxTensor Mm) q.2 : Y → M) q.1)
    (fun q hq => hφ q.2 q.1 hq) ⟨(y, z), hp⟩).symm

/-- The inverse identification `M ⊠_I (P ⊠_I N) ≃ (M ⊠_I P) ⊠_I N` intertwines the box tensor
differentials. -/
theorem typeABoxTensorAssoc_symm_typeABoxTensorDifferential
    (hN : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0) (hιA' : ∀ t, dA (ιA t) = 0)
    (ψ : (P.boxTensorTypeD N hP hιA hdB h).typeABoxTensor Mm) :
    (typeABoxTensorAssoc hMm hιB hPM hPu hP hιA hdB h).symm
        ((P.boxTensorTypeD N hP hιA hdB h).typeABoxTensorDifferential hMm hιB ψ) =
      N.typeABoxTensorDifferential
        (isStrictlyUnital_typeABoxTensorModule hMm hιB hPM hPu) hιA'
        ((typeABoxTensorAssoc hMm hιB hPM hPu hP hιA hdB h).symm ψ) := by
  rw [LinearEquiv.symm_apply_eq, typeABoxTensorAssoc_typeABoxTensorDifferential (hN := hN),
    LinearEquiv.apply_symm_apply]

end TypeDAStructure

end TauCeti
