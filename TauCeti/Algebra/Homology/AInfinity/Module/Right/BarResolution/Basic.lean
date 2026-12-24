/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.Multilinear.Curry
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import TauCeti.Algebra.Homology.AInfinity.Module.Right.Hom.Ungraded.Relation
import TauCeti.Data.Fin.Tuple.Basic

/-!
# The bar resolution of an ungraded `A∞` right module

Let `M` be an ungraded `A∞` right module over a differential algebra `(A, d)`, over a ring `R` of
characteristic two. Its **bar resolution** is the right `A`-module

`B M = ⨁ₙ M ⊗ A^{⊗ n} ⊗ A`,

with `A` acting on the last factor. It is a differential right module, and when `1 ∈ A` is a strict
unit of `M` it is homotopy equivalent to `M` as an `A∞` module. So a strictly unital `A∞` module is,
up to homotopy, a differential module.

We write the carrier as `A ⊗ ⨁ₙ (A^{⊗ n} ⊗ M)` (`TauCeti.UngradedBarCarrier`), for which Mathlib
provides the right action of `A`. Its generators `[m | a₀ | … | aₙ]`, with `aₙ` the coefficient on
which `A` acts, are the values of multilinear maps `TauCeti.UngradedBarCarrier.gen`. We extend them
by zero to the empty word. The differential

`D [m | a₀ | … | aₙ] = ∑ₖ [m_{k+1}(m, a₀, …, aₖ₋₁) | aₖ | … | aₙ] + ∑ₗ [m | … | d aₗ | …]`
`+ ∑ₗ [m | … | aₗ aₗ₊₁ | …]`

is then the relation `TauCeti.UngradedAInfinityRightModuleHom.relation` of the family `gen` of all
generators, with values in the zero structure
(`TauCeti.UngradedAInfinityRightModule.barDifferential_gen`). It squares to zero since the relation
does (`TauCeti.UngradedAInfinityRightModuleHom.relation_relation`).

A family `φ` of components on `M` extends to the family `E φ` on `B M` which appends its inputs to
the word (`TauCeti.UngradedBarCarrier.extend`). Writing `∂` for the relation and `m` for the
operations of `M`, one has `∂ (E φ) = E (∂ φ) + φ ∘ E m`. This gives the homotopy equivalence:

* the section `s : M → B M`, `s_{n+1}(m, a₁, …, aₙ) = [m | a₁ | … | aₙ | 1]`;
* the augmentation `ε = E m : B M → M`,
  `ε_{k+1}([m | a₀ | … | aₙ], b₁, …, bₖ) = m_{n+k+2}(m, a₀, …, aₙ, b₁, …, bₖ)`;
* the homotopy `E s` between `s ∘ ε` and the identity.

The composite `ε ∘ s` is the identity when `1` is a strict unit of `M`.

The section and the homotopy are not strictly unital. The quotient which repairs this is in
`TauCeti.Algebra.Homology.AInfinity.Module.Right.BarResolution.Normalized`.

## Main definitions

* `TauCeti.UngradedBarCarrier`: the carrier, with its generators `TauCeti.UngradedBarCarrier.gen`.
* `TauCeti.UngradedAInfinityRightModule.barDifferential` and
  `TauCeti.UngradedAInfinityRightModule.barResolution`: the differential of the bar resolution, and
  the bar resolution as an `A∞` module.
* `TauCeti.UngradedAInfinityRightModule.barSection`,
  `TauCeti.UngradedAInfinityRightModule.barAugmentation` and
  `TauCeti.UngradedAInfinityRightModule.barHomotopy`: the comparison with `M`.

## Main results

* `TauCeti.UngradedAInfinityRightModule.isUngradedDGRightModule_barDifferential`: the bar
  resolution is a differential right module.
* `TauCeti.UngradedAInfinityRightModule.barAugmentation_comp_barSection`: the section is a section
  of the augmentation.

## References

* B. Keller, *Introduction to A-infinity algebras and modules*, Homology Homotopy Appl. **3**
  (2001), 1–35, [arXiv:math/9910179](https://arxiv.org/abs/math/9910179), Section 4 (the bar
  construction of an `A∞` module).
* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bordered Heegaard Floer homology*, Mem. Amer.
  Math. Soc. **254** (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687),
  Chapter 2 (the `A∞` tensor product of modules over `𝔽₂`, built from the same bar words).
-/

public section

open Finset MulOpposite

open scoped TensorProduct DirectSum

namespace TauCeti

open UngradedAInfinityRightModuleHom

/-! ### The carrier -/

section Carrier

variable (R A M : Type*) [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module R M]

/-- The carrier `A ⊗ ⨁ₙ (A^{⊗ n} ⊗ M)` of the bar resolution of a module `M` over `A`. The
coefficient, on which `A` acts by right multiplication, is written first. -/
abbrev UngradedBarCarrier : Type _ := A ⊗[R] ⨁ n : ℕ, (⨂[R] _ : Fin n, A) ⊗[R] M

namespace UngradedBarCarrier

/-- The **generators** of the bar resolution: `gen R A M (n + 1) a m = [m | a₀ | … | aₙ]`, whose
last entry `aₙ` is the coefficient. There is no word without a coefficient, so `gen R A M 0 = 0`. -/
noncomputable def gen : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A)
    (M →ₗ[R] UngradedBarCarrier R A M)
  | 0 => 0
  | n + 1 => MultilinearMap.uncurryRight (M := fun _ => A) <|
      (LinearMap.lflip.toLinearMap ∘ₗ TensorProduct.curry
        ((TensorProduct.mk R A _).flip ∘ₗ DirectSum.lof R ℕ
          (fun n => (⨂[R] _ : Fin n, A) ⊗[R] M) n)).compMultilinearMap (PiTensorProduct.tprod R)

variable {R A M}

/-- The generator of the empty word is zero. -/
@[simp]
theorem gen_zero : gen R A M 0 = 0 := (rfl)

/-- The generators as pure tensors. -/
theorem gen_succ_apply (n : ℕ) (a : Fin (n + 1) → A) (m : M) :
    gen R A M (n + 1) a m = a (Fin.last n) ⊗ₜ[R] DirectSum.lof R ℕ
      (fun n => (⨂[R] _ : Fin n, A) ⊗[R] M) n (PiTensorProduct.tprod R (Fin.init a) ⊗ₜ[R] m) :=
  (rfl)

/-- The right action of `A` multiplies the last entry of a generator. -/
theorem op_smul_gen (c : A) (n : ℕ) (a : Fin (n + 1) → A) (m : M) :
    op c • gen R A M (n + 1) a m =
      gen R A M (n + 1) (Function.update a (Fin.last n) (a (Fin.last n) * c)) m := by
  simp [gen_succ_apply, TensorProduct.smul_tmul']

variable {V : Type*} [AddCommGroup V] [Module R V]

/-- Linear maps out of the bar resolution agree when they agree on the generators. -/
theorem hom_ext {f g : UngradedBarCarrier R A M →ₗ[R] V}
    (h : ∀ n (a : Fin (n + 1) → A) (m : M), f (gen R A M (n + 1) a m) = g (gen R A M (n + 1) a m)) :
    f = g := by
  refine TensorProduct.ext' fun x w => ?_
  induction w using DirectSum.induction_on with
  | zero => simp
  | add w w' hw hw' => simp only [TensorProduct.tmul_add, map_add, hw, hw']
  | of n w =>
    induction w using TensorProduct.inductionOn with
    | add w w' hw hw' => simp only [map_add, TensorProduct.tmul_add, hw, hw']
    | tmul t m =>
      induction t using PiTensorProduct.induction_on with
      | smul_tprod r a =>
        have h' := h n (Fin.snoc a x) m
        simp only [gen_succ_apply, Fin.snoc_last, Fin.init_snoc] at h'
        rw [← TensorProduct.smul_tmul', ← DirectSum.lof_eq_of R, map_smul, TensorProduct.tmul_smul,
          map_smul, map_smul, h']
      | add t t' ht ht' =>
        simp only [TensorProduct.add_tmul, map_add, TensorProduct.tmul_add, ht, ht']

/-- The linear map out of the bar resolution with prescribed values `φ (n + 1) a m` on the
generators `[m | a₀ | … | aₙ]`. -/
noncomputable def lift
    (φ : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] V)) :
    UngradedBarCarrier R A M →ₗ[R] V :=
  TensorProduct.lift (LinearMap.flip (DirectSum.toModule R ℕ (A →ₗ[R] V) fun n =>
    TensorProduct.lift (LinearMap.lflip.toLinearMap ∘ₗ
      PiTensorProduct.lift (φ (n + 1)).curryRight)))

/-- The value of `TauCeti.UngradedBarCarrier.lift` on a generator. -/
@[simp]
theorem lift_gen (φ : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] V))
    (n : ℕ) (a : Fin (n + 1) → A) (m : M) : lift φ (gen R A M (n + 1) a m) = φ (n + 1) a m := by
  simp [lift, gen_succ_apply]

/-- The **extension** `E φ` to the bar resolution of a family `φ` of components on `M`: it appends
its algebra inputs to the word,
`(E φ)_{k+1}([m | a₀ | … | aₙ], b₁, …, bₖ) = φ(m, a₀, …, aₙ, b₁, …, bₖ)`. -/
noncomputable def extend
    (φ : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] V)) (k : ℕ) :
    MultilinearMap (RingHom.id R) (fun _ : Fin k => A) (UngradedBarCarrier R A M →ₗ[R] V) :=
  MultilinearMap.mk' (fun b => lift fun n =>
      MultilinearMap.mk' (fun a => φ (n + k) (Fin.append a b))
        (fun a i x y => by simp only [← Fin.update_append_castAdd, MultilinearMap.map_update_add])
        (fun a i c x => by simp only [← Fin.update_append_castAdd, MultilinearMap.map_update_smul]))
    (fun b i x y => hom_ext fun n a m => by simp [← Fin.update_append_natAdd])
    (fun b i c x => hom_ext fun n a m => by simp [← Fin.update_append_natAdd])

/-- The extension of a family on a generator. -/
@[simp]
theorem extend_gen (φ : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] V))
    (k n : ℕ) (b : Fin k → A) (a : Fin (n + 1) → A) (m : M) :
    extend φ k b (gen R A M (n + 1) a m) = φ (n + 1 + k) (Fin.append a b) m := by
  simp [extend]

end UngradedBarCarrier

end Carrier

variable {R A M : Type*} [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module R M]
  {d : A →ₗ[R] A}

namespace UngradedAInfinityRightModule

open UngradedBarCarrier

variable (Mm : UngradedAInfinityRightModule d M)

/-- The **differential of the bar resolution**. On generators it is the relation of the family of
all generators (`TauCeti.UngradedAInfinityRightModule.barDifferential_gen`): it applies an operation
of `M` to an initial part of the word, differentiates an entry, or multiplies two adjacent ones. -/
noncomputable def barDifferential : UngradedBarCarrier R A M →ₗ[R] UngradedBarCarrier R A M :=
  lift (relation Mm 0 (gen R A M))

/-- The differential of a generator is the relation of the family of all generators. -/
theorem barDifferential_gen (n : ℕ) (a : Fin n → A) (m : M) :
    Mm.barDifferential (gen R A M n a m) = relation Mm 0 (gen R A M) n a m := by
  cases n with
  | zero => simp [relation_apply, ungradedStasheffDiff_apply, UngradedAInfinityRightModule.zero_act]
  | succ n => simp [barDifferential]

/-- The differential of the bar resolution squares to zero. -/
theorem barDifferential_barDifferential [CharP R 2] (hd : IsUngradedDGAlgebra d)
    (x : UngradedBarCarrier R A M) : Mm.barDifferential (Mm.barDifferential x) = 0 := by
  suffices h : Mm.barDifferential ∘ₗ Mm.barDifferential = 0 from congr($h x)
  refine hom_ext fun n a m => ?_
  have h := relation_apply_of_semiconj (Mm := Mm) (Nm := Mm) (Mm' := 0) (Nm' := 0) (gen R A M)
    (relation Mm 0 (gen R A M)) LinearMap.id Mm.barDifferential (by simp)
    (by simp [UngradedAInfinityRightModule.zero_act])
    (fun k a m => (Mm.barDifferential_gen k a m).symm) (n + 1) a m
  rw [relation_relation _ hd] at h
  rw [LinearMap.comp_apply, Mm.barDifferential_gen]
  exact h.symm

/-- The right action on a generator, on a block. -/
private theorem op_smul_gen_seqBlock (c : A) (b : ℕ → A) (i n : ℕ) (m : M) :
    op c • gen R A M (n + 1) (seqBlock b i (n + 1)) m =
      gen R A M (n + 1) (seqBlock (Function.update b (i + n) (b (i + n) * c)) i (n + 1)) m := by
  have h := seqBlock_update (b := b) (i := i) (Fin.last n) (b (i + n) * c)
  rw [Fin.val_last] at h
  rw [op_smul_gen, seqBlock_apply, Fin.val_last, h]

/-- The differential of a generator, on a block. -/
private theorem barDifferential_gen_seqBlock (b : ℕ → A) (n : ℕ) (m : M) :
    Mm.barDifferential (gen R A M n (seqBlock b 0 n) m) =
      ∑ k ∈ range (n + 1), gen R A M (n - k) (seqBlock b k (n - k)) (Mm.act k (seqBlock b 0 k) m) +
        ∑ l ∈ range n, gen R A M n (seqBlock (Function.update b l (d (b l))) 0 n) m +
        ∑ l ∈ range (n - 1), gen R A M (n - 1) (seqBlock (seqContract b l) 0 (n - 1)) m := by
  simp [barDifferential_gen, relation_seqBlock, UngradedAInfinityRightModule.zero_act]

/-- The composite terms of the Leibniz rule on a block. -/
private theorem sum_gen_update_act (b : ℕ → A) (n : ℕ) (c : A) (m : M) :
    ∑ k ∈ range (n + 1 + 1), gen R A M (n + 1 - k)
        (seqBlock (Function.update b n (b n * c)) k (n + 1 - k))
        (Mm.act k (seqBlock (Function.update b n (b n * c)) 0 k) m) =
      op c • ∑ k ∈ range (n + 1 + 1), gen R A M (n + 1 - k) (seqBlock b k (n + 1 - k))
        (Mm.act k (seqBlock b 0 k) m) := by
  set b' := Function.update b n (b n * c) with hb'
  rw [Finset.smul_sum]
  refine sum_congr rfl fun k hk => ?_
  rcases Nat.lt_succ_iff_lt_or_eq.mp (mem_range.mp hk) with hk | rfl
  · obtain ⟨r, hr⟩ : ∃ r, n = k + r := ⟨n - k, by omega⟩
    have h1 : n + 1 - k = r + 1 := by omega
    have h0 : seqBlock b' 0 k = seqBlock b 0 k := seqBlock_update_of_le _ (by omega)
    rw [h0, multilinearFamily_congr_seqBlock (gen R A M) h1 (b := b') (b' := b') (fun _ _ => rfl),
      multilinearFamily_congr_seqBlock (gen R A M) h1 (b := b) (b' := b) (fun _ _ => rfl),
      op_smul_gen_seqBlock,
      hb', hr]
  · have h0 : gen R A M (n + 1 - (n + 1)) = 0 := by rw [Nat.sub_self, gen_zero]
    simp [h0]

/-- The differential terms of the Leibniz rule on a block. -/
private theorem sum_gen_update_differential (hd : IsUngradedDGAlgebra d) (b : ℕ → A) (n : ℕ)
    (c : A) (m : M) :
    ∑ l ∈ range (n + 1), gen R A M (n + 1) (seqBlock (Function.update
        (Function.update b n (b n * c)) l (d (Function.update b n (b n * c) l))) 0 (n + 1)) m =
      op c • ∑ l ∈ range (n + 1), gen R A M (n + 1)
        (seqBlock (Function.update b l (d (b l))) 0 (n + 1)) m +
        op (d c) • gen R A M (n + 1) (seqBlock b 0 (n + 1)) m := by
  rw [Finset.smul_sum, sum_range_succ, sum_range_succ, add_assoc]
  congr 1
  · refine sum_congr rfl fun l hl => ?_
    have hl := mem_range.mp hl
    rw [op_smul_gen_seqBlock, zero_add, Function.update_of_ne hl.ne,
      Function.update_of_ne hl.ne', Function.update_comm hl.ne]
  · have h (x : A) := seqBlock_update (b := b) (i := 0) (Fin.last n) x
    simp only [zero_add, Fin.val_last] at h
    rw [op_smul_gen_seqBlock, op_smul_gen_seqBlock]
    simp only [zero_add, Function.update_self, Function.update_idem]
    rw [hd.map_mul, h, h, h, MultilinearMap.map_update_add, LinearMap.add_apply]

/-- **The Leibniz rule** of the bar resolution, `D (x * c) = D x * c + x * d c`. -/
theorem barDifferential_op_smul (hd : IsUngradedDGAlgebra d) (c : A)
    (x : UngradedBarCarrier R A M) :
    Mm.barDifferential (op c • x) = op c • Mm.barDifferential x + op (d c) • x := by
  suffices h : Mm.barDifferential ∘ₗ Algebra.lsmul R R (UngradedBarCarrier R A M) (op c) =
      Algebra.lsmul R R (UngradedBarCarrier R A M) (op c) ∘ₗ Mm.barDifferential +
        Algebra.lsmul R R (UngradedBarCarrier R A M) (op (d c)) from congr($h x)
  refine hom_ext fun n a m => ?_
  obtain ⟨b, rfl⟩ := exists_eq_seqBlock a
  simp only [LinearMap.comp_apply, LinearMap.add_apply, Algebra.lsmul_coe]
  have hopb := op_smul_gen_seqBlock (R := R) (M := M) c b 0 n m
  rw [zero_add] at hopb
  rw [hopb, barDifferential_gen_seqBlock, barDifferential_gen_seqBlock]
  set b' := Function.update b n (b n * c) with hb'
  have hmul : ∑ l ∈ range (n + 1 - 1), gen R A M (n + 1 - 1)
        (seqBlock (seqContract b' l) 0 (n + 1 - 1)) m =
      op c • ∑ l ∈ range (n + 1 - 1), gen R A M (n + 1 - 1)
        (seqBlock (seqContract b l) 0 (n + 1 - 1)) m := by
    rw [Finset.smul_sum]
    refine sum_congr rfl fun l hl => ?_
    cases n with
    | zero => simp at hl
    | succ n =>
      have hl : l < n + 1 := by simpa using hl
      refine Eq.trans ?_ (op_smul_gen_seqBlock c (seqContract b l) 0 n m).symm
      rw [zero_add]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hl | rfl
      · rw [hb', seqContract_update_of_gt _ hl, seqContract_of_gt hl]
        rfl
      · rw [hb', seqContract_update_succ, seqContract_self, mul_assoc]
        rfl
  rw [sum_gen_update_act, sum_gen_update_differential hd, hmul, smul_add, smul_add]
  abel

/-- **The bar resolution is a differential right module** over `(A, d)`, over a ring of
characteristic two. -/
theorem isUngradedDGRightModule_barDifferential [CharP R 2] (hd : IsUngradedDGAlgebra d) :
    IsUngradedDGRightModule d Mm.barDifferential where
  map_smul := Mm.barDifferential_op_smul hd
  map_map := Mm.barDifferential_barDifferential hd

/-- The **bar resolution** of an ungraded `A∞` right module, a differential right module viewed as
an `A∞` module. -/
noncomputable abbrev barResolution [CharP R 2] (hd : IsUngradedDGAlgebra d) :
    UngradedAInfinityRightModule d (UngradedBarCarrier R A M) :=
  (Mm.isUngradedDGRightModule_barDifferential hd).toUngradedAInfinityRightModule

/-! ### The section -/

/-- The components `s_{n+1}(m, a₁, …, aₙ) = [m | a₁ | … | aₙ | 1]` of the section. -/
private noncomputable def sectionMap (n : ℕ) :
    MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] UngradedBarCarrier R A M) :=
  (LinearMap.applyₗ (1 : A)).compMultilinearMap (gen R A M (n + 1)).curryRight

private theorem sectionMap_apply (n : ℕ) (a : Fin n → A) (m : M) :
    sectionMap (R := R) n a m = gen R A M (n + 1) (Fin.snoc a 1) m := by
  simp [sectionMap]

private theorem sectionMap_seqBlock (b : ℕ → A) (i n : ℕ) (m : M) :
    sectionMap (R := R) n (seqBlock b i n) m =
      gen R A M (n + 1) (seqBlock (Function.update b (i + n) 1) i (n + 1)) m := by
  rw [sectionMap_apply]
  congr 2
  funext l
  refine Fin.lastCases (by simp) (fun l => ?_) l
  rw [Fin.snoc_castSucc, seqBlock_apply, seqBlock_apply, Fin.val_castSucc,
    Function.update_of_ne (by omega)]

/-- The product terms of the relation of the section on a block. The last contraction, which
multiplies the last input by `1`, returns the block itself. -/
private theorem sum_gen_contract_update_one [CharP R 2] (b : ℕ → A) (n : ℕ) (m : M) :
    ∑ l ∈ range (n + 1 - 1), gen R A M (n + 1 - 1)
        (seqBlock (seqContract (Function.update b n 1) l) 0 (n + 1 - 1)) m +
        gen R A M n (seqBlock b 0 n) m =
      ∑ l ∈ range (n - 1), gen R A M (n - 1 + 1)
        (seqBlock (Function.update (seqContract b l) (n - 1) 1) 0 (n - 1 + 1)) m := by
  cases n with
  | zero => simp
  | succ n =>
    simp only [Nat.add_sub_cancel]
    have h : gen R A M (n + 1 + 1 - 1)
          (seqBlock (seqContract (Function.update b (n + 1) 1) n) 0 (n + 1 + 1 - 1)) m =
        gen R A M (n + 1) (seqBlock b 0 (n + 1)) m := by
      change gen R A M (n + 1) _ m = _
      congr 2
      funext l
      rw [seqContract_update_succ, mul_one, seqBlock_apply, seqBlock_apply, zero_add]
      rcases Nat.lt_succ_iff_lt_or_eq.mp l.isLt with hl | hl
      · rw [Function.update_of_ne hl.ne, seqContract_of_lt hl]
      · rw [hl, Function.update_self]
    rw [sum_range_succ, h, add_assoc, add_self_eq_zero_of_charTwo R, add_zero]
    refine sum_congr rfl fun l hl => ?_
    rw [seqContract_update_of_gt _ (mem_range.mp hl)]
    rfl

/-- Without the operations of the bar resolution, the relation of the section is `D ∘ s + gen`: the
extra term is the product of the last input with the coefficient `1`. -/
private theorem relation_sectionMap [CharP R 2] (hd : IsUngradedDGAlgebra d) (n : ℕ)
    (a : Fin n → A) (m : M) :
    relation Mm 0 (sectionMap (R := R)) n a m =
      Mm.barDifferential (sectionMap n a m) + gen R A M n a m := by
  obtain ⟨b, rfl⟩ := exists_eq_seqBlock a
  rw [sectionMap_seqBlock, barDifferential_gen_seqBlock, relation_seqBlock]
  simp only [UngradedAInfinityRightModule.zero_act, _root_.zero_apply, LinearMap.zero_apply,
    sum_const_zero, add_zero, zero_add, sectionMap_seqBlock]
  set b' := Function.update b n 1 with hb'
  have hcomp : ∑ k ∈ range (n + 1 + 1), gen R A M (n + 1 - k) (seqBlock b' k (n + 1 - k))
        (Mm.act k (seqBlock b' 0 k) m) =
      ∑ k ∈ range (n + 1), gen R A M (n - k + 1)
        (seqBlock (Function.update b (k + (n - k)) 1) k (n - k + 1))
          (Mm.act k (seqBlock b 0 k) m) := by
    have h0 : gen R A M (n + 1 - (n + 1)) = 0 := by rw [Nat.sub_self, gen_zero]
    rw [sum_range_succ, h0, _root_.zero_apply, LinearMap.zero_apply, add_zero]
    refine sum_congr rfl fun k hk => ?_
    have hk := mem_range.mp hk
    have h0 : seqBlock b' 0 k = seqBlock b 0 k := seqBlock_update_of_le _ (by omega)
    rw [h0, multilinearFamily_congr_seqBlock (gen R A M) (show n + 1 - k = n - k + 1 by omega)
      (b := b') (b' := b') (fun _ _ => rfl), hb', show k + (n - k) = n by omega]
  have hdiff : ∑ l ∈ range (n + 1), gen R A M (n + 1)
        (seqBlock (Function.update b' l (d (b' l))) 0 (n + 1)) m =
      ∑ l ∈ range n, gen R A M (n + 1)
        (seqBlock (Function.update (Function.update b l (d (b l))) n 1) 0 (n + 1)) m := by
    have h := seqBlock_update (b := b') (i := 0) (Fin.last n) 0
    rw [zero_add, Fin.val_last] at h
    rw [sum_range_succ, hb', Function.update_self, hd.map_one, ← hb', h,
      MultilinearMap.map_update_zero, LinearMap.zero_apply, add_zero]
    refine sum_congr rfl fun l hl => ?_
    have hl := mem_range.mp hl
    rw [hb', Function.update_of_ne hl.ne, Function.update_comm hl.ne]
  rw [hcomp, hdiff, ← sum_gen_contract_update_one]
  abel

/-! ### The relation of an extension -/

/-- Two tuples are adjacent blocks of one sequence. -/
private theorem exists_eq_seqBlock_of_adjacent {p q : ℕ} (a : Fin p → A) (c : Fin q → A) :
    ∃ b : ℕ → A, a = seqBlock b 0 p ∧ c = seqBlock b p q := by
  obtain ⟨b, hb⟩ := exists_eq_seqBlock (Fin.append a c)
  exact ⟨b, funext fun l => by simpa using congrFun hb (Fin.castAdd q l),
    funext fun l => by simpa using congrFun hb (Fin.natAdd p l)⟩

variable {V : Type*} [AddCommGroup V] [Module R V]

/-- The extension of a family on two adjacent blocks. -/
private theorem extend_gen_seqBlock
    (φ : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] V))
    (b : ℕ → A) (i n : ℕ) (hn : n ≠ 0) (k : ℕ) (m : M) :
    extend φ k (seqBlock b (i + n) k) (gen R A M n (seqBlock b i n) m) =
      φ (n + k) (seqBlock b i (n + k)) m := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [extend_gen, append_seqBlock]

/-- The extension of a family after the differential of the bar resolution, on a block. -/
private theorem extend_barDifferential_gen
    (φ : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] V))
    (b : ℕ → A) (n k : ℕ) (m : M) :
    extend φ k (seqBlock b (n + 1) k)
        (Mm.barDifferential (gen R A M (n + 1) (seqBlock b 0 (n + 1)) m)) =
      ∑ j ∈ range (n + 1), φ (n + 1 + k - j) (seqBlock b j (n + 1 + k - j))
          (Mm.act j (seqBlock b 0 j) m) +
        ∑ l ∈ range (n + 1), φ (n + 1 + k)
          (seqBlock (Function.update b l (d (b l))) 0 (n + 1 + k)) m +
        ∑ l ∈ range n, φ (n + k) (seqBlock (seqContract b l) 0 (n + k)) m := by
  rw [barDifferential_gen_seqBlock, map_add, map_add, map_sum, map_sum, map_sum]
  congr 1
  · congr 1
    · have h0 : gen R A M (n + 1 - (n + 1)) = 0 := by rw [Nat.sub_self, gen_zero]
      rw [sum_range_succ, h0, _root_.zero_apply, LinearMap.zero_apply, map_zero, add_zero]
      refine sum_congr rfl fun j hj => ?_
      have hj := mem_range.mp hj
      have h := extend_gen_seqBlock φ b j (n + 1 - j) (by omega) k (Mm.act j (seqBlock b 0 j) m)
      rw [show j + (n + 1 - j) = n + 1 by omega] at h
      rw [h, multilinearFamily_congr_seqBlock φ
        (show n + 1 - j + k = n + 1 + k - j by omega) fun _ _ => rfl]
    · refine sum_congr rfl fun l hl => ?_
      have h := extend_gen_seqBlock φ (Function.update b l (d (b l))) 0 (n + 1) (by omega) k m
      rwa [zero_add, seqBlock_update_of_lt _ _ (mem_range.mp hl)] at h
  · refine sum_congr rfl fun l hl => ?_
    have hl : l < n := mem_range.mp hl
    have h := extend_gen_seqBlock φ (seqContract b l) 0 n (by omega) k m
    rwa [zero_add, seqBlock_seqContract_of_lt _ hl] at h

/-- Acting on a word and then extending is the product of its coefficient with the next input. -/
private theorem extend_op_smul_gen
    (φ : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] V))
    (b : ℕ → A) (n k : ℕ) (m : M) :
    extend φ k (seqBlock b (n + 1 + 1) k)
        (op (b (n + 1)) • gen R A M (n + 1) (seqBlock b 0 (n + 1)) m) =
      φ (n + 1 + k) (seqBlock (seqContract b n) 0 (n + 1 + k)) m := by
  have h := extend_gen_seqBlock φ (seqContract b n) 0 (n + 1) (by omega) k m
  rw [zero_add, seqBlock_seqContract_of_lt _ (Nat.lt_succ_self n)] at h
  rw [← h, op_smul_gen_seqBlock]
  congr 3
  funext l
  rw [seqBlock_apply, seqBlock_apply, zero_add, zero_add]
  rcases Nat.lt_succ_iff_lt_or_eq.mp l.isLt with hl | hl
  · rw [Function.update_of_ne hl.ne, seqContract_of_lt hl]
  · rw [hl, Function.update_self, seqContract_self]

variable [CharP R 2] (hd : IsUngradedDGAlgebra d)

/-- The relation of the extension of a family, on a block: the terms of the relation of the family
in which an operation of `M` takes no input after the word. -/
private theorem relation_extend_seqBlock
    (φ : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] V))
    (b : ℕ → A) (n k : ℕ) (m : M) :
    relation (Mm.barResolution hd) 0 (extend φ) k (seqBlock b (n + 1) k)
        (gen R A M (n + 1) (seqBlock b 0 (n + 1)) m) =
      ∑ j ∈ range (n + 1), φ (n + 1 + k - j) (seqBlock b j (n + 1 + k - j))
          (Mm.act j (seqBlock b 0 j) m) +
        ∑ l ∈ range (n + 1 + k), φ (n + 1 + k)
          (seqBlock (Function.update b l (d (b l))) 0 (n + 1 + k)) m +
        ∑ l ∈ range (n + k), φ (n + k) (seqBlock (seqContract b l) 0 (n + k)) m := by
  have hdiff : ∑ l ∈ range k, extend φ k
        (seqBlock (Function.update b (n + 1 + l) (d (b (n + 1 + l)))) (n + 1) k)
          (gen R A M (n + 1) (seqBlock b 0 (n + 1)) m) =
      ∑ l ∈ range k, φ (n + 1 + k)
        (seqBlock (Function.update b (n + 1 + l) (d (b (n + 1 + l)))) 0 (n + 1 + k)) m := by
    refine sum_congr rfl fun l _ => ?_
    have h := extend_gen_seqBlock φ (Function.update b (n + 1 + l) (d (b (n + 1 + l)))) 0 (n + 1)
      (by omega) k m
    rwa [zero_add, seqBlock_update_of_le (i := 0) (j := n + 1) _ (by omega)] at h
  have hrel : relation (Mm.barResolution hd) 0 (extend φ) k (seqBlock b (n + 1) k)
        (gen R A M (n + 1) (seqBlock b 0 (n + 1)) m) =
      compMap (extend φ) (Mm.barResolution hd).act k (seqBlock b (n + 1) k)
          (gen R A M (n + 1) (seqBlock b 0 (n + 1)) m) +
        ∑ l ∈ range k, φ (n + 1 + k)
          (seqBlock (Function.update b (n + 1 + l) (d (b (n + 1 + l)))) 0 (n + 1 + k)) m +
        ∑ l ∈ range (k - 1), extend φ (k - 1) (seqBlock (seqContract b (n + 1 + l)) (n + 1) (k - 1))
          (gen R A M (n + 1) (seqBlock b 0 (n + 1)) m) := by
    rw [← hdiff, relation_seqBlock, compMap_seqBlock]
    simp [UngradedAInfinityRightModule.zero_act]
  have hB := Mm.isUngradedDGRightModule_barDifferential hd
  rw [hrel, sum_range_add _ (n + 1) k]
  cases k with
  | zero =>
    rw [barResolution, hB.compMap_act_right_zero, extend_barDifferential_gen]
    simp
  | succ k =>
    rw [barResolution, hB.compMap_act_right_succ, extend_barDifferential_gen, extend_op_smul_gen,
      show n + (k + 1) = n + 1 + k by omega, sum_range_add _ (n + 1) k,
      sum_range_succ (fun l => φ (n + 1 + k) (seqBlock (seqContract b l) 0 (n + 1 + k)) m) n]
    have hmul : ∑ l ∈ range k, extend φ k (seqBlock (seqContract b (n + 1 + l)) (n + 1) k)
          (gen R A M (n + 1) (seqBlock b 0 (n + 1)) m) =
        ∑ l ∈ range k, φ (n + 1 + k)
          (seqBlock (seqContract b (n + 1 + l)) 0 (n + 1 + k)) m := by
      refine sum_congr rfl fun l _ => ?_
      have h := extend_gen_seqBlock φ (seqContract b (n + 1 + l)) 0 (n + 1) (by omega) k m
      rwa [zero_add, seqBlock_seqContract_of_le (i := 0) (j := n + 1) (by omega)] at h
    rw [Nat.add_sub_cancel, hmul]
    abel

/-- **The relation of an extension**, `∂ (E φ) = E (∂ φ) + φ ∘ E m`. The terms of `E (∂ φ)` missing
from `∂ (E φ)` are those in which an operation of `M` takes the whole word. -/
private theorem relation_extend
    (φ : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] V)) (k : ℕ) :
    relation (Mm.barResolution hd) 0 (extend φ) k =
      extend (relation Mm 0 φ) k + compMap φ (extend Mm.act) k := by
  refine MultilinearMap.ext fun c => hom_ext fun n a m => ?_
  obtain ⟨b, rfl, rfl⟩ := exists_eq_seqBlock_of_adjacent a c
  have hE := extend_gen_seqBlock (relation Mm 0 φ) b 0 (n + 1) (by omega) k m
  rw [zero_add] at hE
  have hC : compMap φ (extend Mm.act) k (seqBlock b (n + 1) k)
        (gen R A M (n + 1) (seqBlock b 0 (n + 1)) m) =
      ∑ j ∈ range (k + 1), φ (n + 1 + k - (n + 1 + j))
        (seqBlock b (n + 1 + j) (n + 1 + k - (n + 1 + j)))
          (Mm.act (n + 1 + j) (seqBlock b 0 (n + 1 + j)) m) := by
    rw [compMap_seqBlock]
    refine sum_congr rfl fun j _ => ?_
    have h := extend_gen_seqBlock Mm.act b 0 (n + 1) (by omega) j m
    rw [zero_add] at h
    rw [h, multilinearFamily_congr_seqBlock φ
      (show n + 1 + k - (n + 1 + j) = k - j by omega) fun _ _ => rfl]
  rw [_root_.add_apply, LinearMap.add_apply, hE, hC, relation_extend_seqBlock, relation_seqBlock]
  simp only [UngradedAInfinityRightModule.zero_act, _root_.zero_apply, LinearMap.zero_apply,
    sum_const_zero, add_zero, zero_add]
  rw [show n + 1 + k + 1 = n + 1 + (k + 1) by omega, sum_range_add _ (n + 1) (k + 1),
    show n + 1 + k - 1 = n + k by omega]
  have h2 := add_self_eq_zero_of_charTwo R (∑ j ∈ range (k + 1), φ (n + 1 + k - (n + 1 + j))
        (seqBlock b (n + 1 + j) (n + 1 + k - (n + 1 + j)))
          (Mm.act (n + 1 + j) (seqBlock b 0 (n + 1 + j)) m))
  rw [← sub_eq_zero, ← neg_eq_zero, ← h2]
  abel

omit [CharP R 2] in
/-- Acting on the section replaces the coefficient `1` by the element acting. -/
private theorem op_smul_sectionMap (b : ℕ → A) (i n : ℕ) (m : M) :
    op (b (i + n)) • sectionMap (R := R) n (seqBlock b i n) m =
      gen R A M (n + 1) (seqBlock b i (n + 1)) m := by
  rw [sectionMap_seqBlock, op_smul_gen_seqBlock]
  simp

private theorem relation_barSection (n : ℕ) :
    relation Mm (Mm.barResolution hd) (sectionMap (R := R)) n = 0 := by
  refine MultilinearMap.ext fun a => LinearMap.ext fun m => ?_
  rw [relation_eq_relation_zero_add, _root_.add_apply, LinearMap.add_apply,
    relation_sectionMap _ hd]
  have hB := Mm.isUngradedDGRightModule_barDifferential hd
  cases n with
  | zero =>
    rw [barResolution, hB.compMap_act_left_zero, gen_zero]
    simpa using add_self_eq_zero_of_charTwo R _
  | succ n =>
    obtain ⟨b, rfl⟩ := exists_eq_seqBlock a
    rw [barResolution, hB.compMap_act_left_succ, op_smul_sectionMap]
    exact add_self_eq_zero_of_charTwo R _

private theorem relation_barAugmentation (n : ℕ) :
    relation (Mm.barResolution hd) Mm (extend Mm.act) n = 0 := by
  have h : relation Mm 0 Mm.act = 0 := funext fun n => by
    rw [relation_eq_compMap_add, relation_zero_act, compMap_zero_act_left, add_zero]
    exact add_self_eq_zero_of_charTwo R _
  have h' : extend (0 : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A)
      (M →ₗ[R] M)) n = 0 := MultilinearMap.ext fun c => hom_ext fun n a m => by simp
  rw [relation_eq_relation_zero_add, relation_extend, h, h', zero_add]
  exact add_self_eq_zero_of_charTwo R _

/-- The **section** `s : M → B M` of the bar resolution, the morphism of `A∞` modules
`s_{n+1}(m, a₁, …, aₙ) = [m | a₁ | … | aₙ | 1]`. -/
noncomputable def barSection : UngradedAInfinityRightModuleHom Mm (Mm.barResolution hd) where
  map := sectionMap
  stasheff n a m := by
    rw [← relation_apply, relation_barSection, _root_.zero_apply, LinearMap.zero_apply]

/-- The components of the section. -/
@[simp]
theorem barSection_map_apply (n : ℕ) (a : Fin n → A) (m : M) :
    (Mm.barSection hd).map n a m = gen R A M (n + 1) (Fin.snoc a 1) m :=
  sectionMap_apply n a m

/-- The **augmentation** `ε : B M → M` of the bar resolution, the morphism of `A∞` modules which
applies the operations of `M` to a word followed by the algebra inputs. -/
noncomputable def barAugmentation :
    UngradedAInfinityRightModuleHom (Mm.barResolution hd) Mm where
  map := extend Mm.act
  stasheff n a m := by
    rw [← relation_apply, relation_barAugmentation, _root_.zero_apply, LinearMap.zero_apply]

/-- The components of the augmentation on generators. -/
@[simp]
theorem barAugmentation_map_gen (k n : ℕ) (b : Fin k → A) (a : Fin (n + 1) → A) (m : M) :
    (Mm.barAugmentation hd).map k b (gen R A M (n + 1) a m) =
      Mm.act (n + 1 + k) (Fin.append a b) m :=
  extend_gen Mm.act k n b a m

/-- **The augmentation retracts the section**, `ε ∘ s = id`, when `1` is a strict unit of `M`:
`m₂(m, 1) = m` and the higher operations vanish on `1`. -/
theorem barAugmentation_comp_barSection (hu : Mm.IsStrictlyUnital fun _ : Unit => (1 : A))
    (hone : ∀ m, Mm.act 1 (fun _ => 1) m = m) :
    (Mm.barAugmentation hd).comp (Mm.barSection hd) = UngradedAInfinityRightModuleHom.id Mm := by
  refine UngradedAInfinityRightModuleHom.ext <| funext fun n => MultilinearMap.ext fun a =>
    LinearMap.ext fun m => ?_
  rw [comp_map_apply]
  simp only [barSection_map_apply, barAugmentation_map_gen]
  cases n with
  | zero =>
    rw [id_map_zero, Fin.sum_univ_one]
    refine (congrArg (Mm.act 1 · m) (funext fun l => ?_)).trans (hone m)
    rw [Fin.fin_one_eq_zero l]
    exact (Fin.append_left _ _ (0 : Fin 1)).trans (Fin.snoc_last (α := fun _ => A) 1 _)
  | succ n =>
    rw [id_map_add_one, _root_.zero_apply, LinearMap.zero_apply]
    refine sum_eq_zero fun k _ => ?_
    rw [hu.act_eq_zero (by omega) (i := Fin.castAdd _ (Fin.last k)) (s := ()) (by simp),
      LinearMap.zero_apply]

private theorem relation_barHomotopy (n : ℕ) :
    relation (Mm.barResolution hd) (Mm.barResolution hd) (extend sectionMap) n =
      ((Mm.barSection hd).comp (Mm.barAugmentation hd)).map n +
        (UngradedAInfinityRightModuleHom.id (Mm.barResolution hd)).map n := by
  have hcomp : ((Mm.barSection hd).comp (Mm.barAugmentation hd)).map n =
      compMap sectionMap (extend Mm.act) n :=
    MultilinearMap.ext fun a => LinearMap.ext fun m => by
      rw [comp_map_apply, compMap_apply]; rfl
  rw [hcomp, relation_eq_relation_zero_add, relation_extend, add_right_comm, add_comm]
  congr 1
  refine MultilinearMap.ext fun c => hom_ext fun p a m => ?_
  obtain ⟨b, rfl, rfl⟩ := exists_eq_seqBlock_of_adjacent a c
  have hE (φ : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A)
      (M →ₗ[R] UngradedBarCarrier R A M)) (n : ℕ) :=
    extend_gen_seqBlock φ b 0 (p + 1) (by omega) n m
  simp only [zero_add] at hE
  rw [_root_.add_apply, LinearMap.add_apply, hE, relation_sectionMap _ hd]
  have hB := Mm.isUngradedDGRightModule_barDifferential hd
  cases n with
  | zero =>
    rw [barResolution, hB.compMap_act_left_zero, hE, id_map_zero, add_right_comm,
      add_self_eq_zero_of_charTwo R, zero_add]
  | succ n =>
    have h := op_smul_sectionMap (R := R) b 0 (p + 1 + n) m
    rw [zero_add] at h
    rw [barResolution, hB.compMap_act_left_succ, hE, hE, h, id_map_add_one]
    exact add_self_eq_zero_of_charTwo R _

/-- The **homotopy** of the bar resolution between the section after the augmentation and the
identity, `([m | a₀ | … | aₙ], b₁, …, bₖ) ↦ [m | a₀ | … | aₙ | b₁ | … | bₖ | 1]`. No unitality of
`M` is needed. -/
noncomputable def barHomotopy :
    Homotopy ((Mm.barSection hd).comp (Mm.barAugmentation hd))
      (UngradedAInfinityRightModuleHom.id (Mm.barResolution hd)) where
  map := extend sectionMap
  stasheff n a m := by
    rw [← relation_apply, relation_barHomotopy, _root_.add_apply, LinearMap.add_apply]

/-- The components of the homotopy on generators. -/
@[simp]
theorem barHomotopy_map_gen (k n : ℕ) (b : Fin k → A) (a : Fin (n + 1) → A) (m : M) :
    (Mm.barHomotopy hd).map k b (gen R A M (n + 1) a m) =
      gen R A M (n + 1 + k + 1) (Fin.snoc (Fin.append a b) 1) m :=
  (extend_gen _ k n b a m).trans (sectionMap_apply _ _ m)

end UngradedAInfinityRightModule

end TauCeti
