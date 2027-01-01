/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Bimodule.Hom.Ungraded
public import TauCeti.Algebra.Homology.AInfinity.Bimodule.RightDG
public import TauCeti.Algebra.Homology.AInfinity.Module.Right.Ungraded.BarResolution.Functoriality
import TauCeti.LinearAlgebra.Multilinear.Family

/-!
# The bar resolution of an `A∞` bimodule in its right variable

Let `(B, dB)` and `(A, dA)` be ungraded differential algebras over a ring of characteristic two, and
`_B M_A` an ungraded `A∞` bimodule. The bar resolution `Bar M` of the underlying right module
(`TauCeti.UngradedAInfinityRightModule.barResolution`) is a differential right `A`-module spanned by
words `[m | a₀ | … | aₙ]`. The left operations of `M` make it an `A∞` bimodule
(`TauCeti.UngradedAInfinityBimodule.barResolution`), with

`m_{i,1,0}(b₁, …, bᵢ, [m | a₀ | … | aₙ]) =`
`  ∑_{k ≤ n} [m_{i,1,k}(b₁, …, bᵢ, m, a₀, …, aₖ₋₁) | aₖ | … | aₙ]`

for `i ≥ 1`: this is the map of bar resolutions
(`TauCeti.UngradedBarCarrier.mapFamily`) induced by the family `m_{i,1,•}(b₁, …, bᵢ, ·)`. The
operations with both left and right inputs vanish: `Bar M` is right differential graded
(`TauCeti.UngradedAInfinityBimodule.isRightDG_barResolution`), although `M` may have operations with
any number of inputs on both sides.

The **augmentation** `ε : Bar M → M` is a morphism of bimodules
(`TauCeti.UngradedAInfinityBimodule.barAugmentation`) with

`ε_{i,1,k}(b₁, …, bᵢ, [m | a₀ | … | aₙ], c₁, …, cₖ) = `
`  m_{i,1,n+1+k}(b₁, …, bᵢ, m, a₀, …, aₙ, c₁, …, cₖ)`.

Unlike the operations of `Bar M`, its components may have both left and right inputs.

## Main definitions

* `TauCeti.UngradedAInfinityBimodule.barResolution`: the bar resolution of an `A∞` bimodule in its
  right variable, an `A∞` bimodule.
* `TauCeti.UngradedAInfinityBimodule.barAugmentation`: the augmentation, a morphism of `A∞`
  bimodules.

## Main results

* `TauCeti.UngradedAInfinityBimodule.toRightModule_barResolution`: the underlying right module of
  the bar resolution is the bar resolution of the underlying right module.
* `TauCeti.UngradedAInfinityBimodule.isRightDG_barResolution`: the bar resolution is right
  differential graded.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bimodules in bordered Heegaard Floer
  homology*, Geom. Topol. **19** (2015), 525–724,
  [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), §2.3 (the bar resolution and the `A∞` tensor
  product of type `AA` bimodules).
* B. Keller, *Introduction to A-infinity algebras and modules*, Homology Homotopy Appl. **3**
  (2001), 1–35, [arXiv:math/9910179](https://arxiv.org/abs/math/9910179), Section 4 (the bar
  construction of an `A∞` module).
-/

public section

open Finset MulOpposite

namespace TauCeti

open UngradedAInfinityRightModuleHom (compMap compMap_apply relation relation_apply
  relation_eq_compMap_add compMap_apply_of_map_add_one_eq_zero_right)
open UngradedBarCarrier

variable {R A B M : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  [AddCommGroup M] [Module R M] {dB : B →ₗ[R] B} {dA : A →ₗ[R] A}

namespace UngradedAInfinityBimodule

variable (Mm : UngradedAInfinityBimodule dB dA M)

/-- The relation of a family between zero structures consists of its differential and product
terms. -/
private theorem relation_zero_zero_apply {M M' : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup M'] [Module R M']
    (φ : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] M')) (n : ℕ)
    (a : Fin n → A) (m : M) :
    relation (0 : UngradedAInfinityRightModule dA M) (0 : UngradedAInfinityRightModule dA M') φ n a
        m = ungradedStasheffDiff φ dA n a m + ungradedStasheffMul φ n a m := by
  simp [relation_apply, UngradedAInfinityRightModule.zero_act]

/-- The relation of a bimodule, with its composite terms arranged by the distribution of the left
inputs and its terms in the right inputs as a relation between zero structures. -/
private theorem stasheff_eq (i j : ℕ) (b : Fin i → B) (a : Fin j → A) (m : M) :
    ∑ p : Fin (i + 1), compMap (fun n => Mm.act p n fun l => b ⟨l, by omega⟩)
        (fun n => Mm.act (i - p) n fun l => b ⟨p + l, by omega⟩) j a m +
      ungradedStasheffDiff (ungradedBimoduleLeftFamily Mm.act j a) dB i b m +
      ungradedStasheffMul (ungradedBimoduleLeftFamily Mm.act j a) i b m +
      relation (0 : UngradedAInfinityRightModule dA M) (0 : UngradedAInfinityRightModule dA M)
        (fun n => Mm.act i n b) j a m = 0 := by
  rw [← ungradedBimoduleComp_eq_sum_compMap, relation_zero_zero_apply, ← add_assoc]
  exact Mm.stasheff i j b a m

/-! ### The left operations -/

/-- The left operations of the bar resolution: its differential, and the maps induced by the
operations of `M` with left inputs. -/
noncomputable def barLeftAct : (i : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => B)
    (UngradedBarCarrier R A M →ₗ[R] UngradedBarCarrier R A M)
  | 0 => MultilinearMap.constOfIsEmpty (RingHom.id R) _ Mm.toRightModule.barDifferential
  | i + 1 => MultilinearMap.mk'
      (fun b => (mapFamily fun n => Mm.act (i + 1) n b).restrictScalars R)
      (fun b l x y => hom_ext fun n a m => by simp [compMap_apply, sum_add_distrib])
      (fun b l c x => hom_ext fun n a m => by simp [compMap_apply, smul_sum])

/-- With no left input, the left operation of the bar resolution is its differential. -/
@[simp]
theorem barLeftAct_zero (b : Fin 0 → B) :
    Mm.barLeftAct 0 b = Mm.toRightModule.barDifferential :=
  (rfl)

/-- With no left input, in an arity known only to be zero, the left operation of the bar resolution
is its differential. -/
theorem barLeftAct_of_eq_zero {i : ℕ} (hi : i = 0) (b : Fin i → B) :
    Mm.barLeftAct i b = Mm.toRightModule.barDifferential := by
  subst hi
  rfl

/-- With left inputs, the left operations of the bar resolution are the maps induced by those of
`M`. -/
theorem barLeftAct_of_ne_zero {i : ℕ} (hi : i ≠ 0) (b : Fin i → B)
    (x : UngradedBarCarrier R A M) :
    Mm.barLeftAct i b x = mapFamily (fun n => Mm.act i n b) x := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
  rfl

/-- The differential of the bar resolution is the map induced by the operations of the module, plus
the differential for the zero operations. -/
private theorem barDifferential_eq (Nm : UngradedAInfinityRightModule dA M)
    (x : UngradedBarCarrier R A M) :
    Nm.barDifferential x = mapFamily Nm.act x +
      (0 : UngradedAInfinityRightModule dA M).barDifferential x := by
  suffices h : Nm.barDifferential = (mapFamily Nm.act).restrictScalars R +
      (0 : UngradedAInfinityRightModule dA M).barDifferential from congr($h x)
  refine hom_ext fun n a m => ?_
  rw [LinearMap.add_apply, LinearMap.coe_restrictScalars, Nm.barDifferential_gen,
    UngradedAInfinityRightModule.barDifferential_gen, mapFamily_gen,
    relation_eq_compMap_add Nm 0]
  simp [UngradedAInfinityRightModule.zero_act]

/-- The left operations of the bar resolution in every arity. -/
private theorem barLeftAct_eq (i : ℕ) (b : Fin i → B) (x : UngradedBarCarrier R A M) :
    Mm.barLeftAct i b x = mapFamily (fun n => Mm.act i n b) x +
      if i = 0 then (0 : UngradedAInfinityRightModule dA M).barDifferential x else 0 := by
  rcases eq_or_ne i 0 with rfl | hi
  · rw [barLeftAct_zero, barDifferential_eq, ite_eq_left rfl, Subsingleton.elim b Fin.elim0,
      Mm.act_zero_left]
  · rw [Mm.barLeftAct_of_ne_zero hi, ite_eq_right hi, add_zero]

/-- The left operations of the bar resolution with left inputs are right `A`-linear. -/
theorem barLeftAct_op_smul {i : ℕ} (hi : i ≠ 0) (b : Fin i → B) (c : A)
    (x : UngradedBarCarrier R A M) :
    Mm.barLeftAct i b (op c • x) = op c • Mm.barLeftAct i b x := by
  rw [Mm.barLeftAct_of_ne_zero hi, Mm.barLeftAct_of_ne_zero hi, map_smul]

/-- The differential terms of the left operations of the bar resolution on a word. -/
private theorem ungradedStasheffDiff_barLeftAct_gen {i : ℕ} (hi : i ≠ 0) (b : Fin i → B) (n : ℕ)
    (a : Fin (n + 1) → A) (m : M) :
    ungradedStasheffDiff
      (V := UngradedBarCarrier R A M →ₗ[R] UngradedBarCarrier R A M) Mm.barLeftAct dB i b
      (gen R A M (n + 1) a m) =
    ∑ k : Fin (n + 1 + 1), gen R A M (n + 1 - k) (fun l => a ⟨k + l, by omega⟩)
      (ungradedStasheffDiff (ungradedBimoduleLeftFamily Mm.act k fun l => a ⟨l, by omega⟩) dB i b
        m) := by
  simp only [ungradedStasheffDiff_apply, Mm.barLeftAct_of_ne_zero hi, mapFamily_gen,
    compMap_apply, ungradedBimoduleLeftFamily_apply, map_sum]
  exact sum_comm

/-- The product terms of the left operations of the bar resolution on a word. -/
private theorem ungradedStasheffMul_barLeftAct_gen {i : ℕ} (hi : i ≠ 0) (b : Fin i → B) (n : ℕ)
    (a : Fin (n + 1) → A) (m : M) :
    ungradedStasheffMul
      (V := UngradedBarCarrier R A M →ₗ[R] UngradedBarCarrier R A M) Mm.barLeftAct i b
      (gen R A M (n + 1) a m) =
    ∑ k : Fin (n + 1 + 1), gen R A M (n + 1 - k) (fun l => a ⟨k + l, by omega⟩)
      (ungradedStasheffMul (ungradedBimoduleLeftFamily Mm.act k fun l => a ⟨l, by omega⟩) i b
        m) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
  simp only [ungradedStasheffMul_succ_apply, ungradedBimoduleLeftFamily_apply, map_sum]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [Mm.barLeftAct_of_ne_zero l.pos.ne', mapFamily_gen, compMap_apply]

variable [CharP R 2] (hd : IsUngradedDGAlgebra dA)

include hd in
/-- The composite terms of the left operations of the bar resolution: those induced by the
composite terms of `M`, and by the terms of the relation of `M` in the right inputs. -/
private theorem sum_barLeftAct_barLeftAct (i : ℕ) (b : Fin i → B)
    (x : UngradedBarCarrier R A M) :
    ∑ p : Fin (i + 1), Mm.barLeftAct p (fun l => b ⟨l, by omega⟩)
        (Mm.barLeftAct (i - p) (fun l => b ⟨p + l, by omega⟩) x) =
      ∑ p : Fin (i + 1), mapFamily (compMap (fun n => Mm.act p n fun l => b ⟨l, by omega⟩)
          (fun n => Mm.act (i - p) n fun l => b ⟨p + l, by omega⟩)) x +
        mapFamily (relation (0 : UngradedAInfinityRightModule dA M)
          (0 : UngradedAInfinityRightModule dA M) fun n => Mm.act i n b) x := by
  have hp (p : Fin (i + 1)) : Mm.barLeftAct p (fun l => b ⟨l, by omega⟩)
        (Mm.barLeftAct (i - p) (fun l => b ⟨p + l, by omega⟩) x) =
      mapFamily (compMap (fun n => Mm.act p n fun l => b ⟨l, by omega⟩)
          (fun n => Mm.act (i - p) n fun l => b ⟨p + l, by omega⟩)) x +
        ((if p = Fin.last i then mapFamily (fun n => Mm.act i n b)
            ((0 : UngradedAInfinityRightModule dA M).barDifferential x) else 0) +
          if p = 0 then (0 : UngradedAInfinityRightModule dA M).barDifferential
            (mapFamily (fun n => Mm.act i n b) x) else 0) := by
    rw [barLeftAct_eq, barLeftAct_eq, map_add, mapFamily_compMap, LinearMap.comp_apply, add_assoc]
    congr 2
    · by_cases h : p = Fin.last i
      · subst h
        simp
      · have := Fin.val_lt_last h
        rw [ite_eq_right h, ite_eq_right (by omega), map_zero]
    · by_cases h : p = 0
      · subst h
        have hF : (fun n => Mm.act (i - (0 : Fin (i + 1))) n
            fun l => b ⟨(0 : Fin (i + 1)) + l, by omega⟩) = fun n => Mm.act i n b :=
          funext fun n => MultilinearMap.ext fun a => LinearMap.ext fun m =>
            ungradedFamily_apply_congr Mm.act rfl rfl
              (fun l => congrArg b (Fin.ext (Nat.zero_add _))) (fun _ => rfl) rfl
        rw [ite_eq_left (Fin.val_zero _), ite_eq_left rfl, hF, map_add]
        split_ifs <;>
          simp [UngradedAInfinityRightModule.barDifferential_barDifferential _ hd]
      · rw [ite_eq_right (Fin.val_ne_zero_iff.mpr h), ite_eq_right h]
  rw [sum_congr rfl fun p _ => hp p, sum_add_distrib, sum_add_distrib, Finset.sum_ite_eq',
    Finset.sum_ite_eq', ite_eq_left (mem_univ _), ite_eq_left (mem_univ _),
    mapFamily_barDifferential_add]

include hd in
/-- The left operations of the bar resolution satisfy the relations of a left `A∞` module. -/
private theorem barLeftAct_stasheff (i : ℕ) (b : Fin i → B) (x : UngradedBarCarrier R A M) :
    ∑ p : Fin (i + 1), Mm.barLeftAct p (fun l => b ⟨l, by omega⟩)
        (Mm.barLeftAct (i - p) (fun l => b ⟨p + l, by omega⟩) x) +
      ungradedStasheffDiff (V := UngradedBarCarrier R A M →ₗ[R] UngradedBarCarrier R A M)
        Mm.barLeftAct dB i b x +
      ungradedStasheffMul (V := UngradedBarCarrier R A M →ₗ[R] UngradedBarCarrier R A M)
        Mm.barLeftAct i b x = 0 := by
  rcases eq_or_ne i 0 with rfl | hi
  · rw [Fin.sum_univ_one, ungradedStasheffDiff_apply, Fin.sum_univ_zero,
      ungradedStasheffMul_zero_apply, add_zero, add_zero]
    exact Mm.toRightModule.barDifferential_barDifferential hd x
  suffices h : ∑ p : Fin (i + 1), Mm.barLeftAct p (fun l => b ⟨l, by omega⟩) ∘ₗ
        Mm.barLeftAct (i - p) (fun l => b ⟨p + l, by omega⟩) +
      ungradedStasheffDiff (V := UngradedBarCarrier R A M →ₗ[R] UngradedBarCarrier R A M)
        Mm.barLeftAct dB i b +
      ungradedStasheffMul (V := UngradedBarCarrier R A M →ₗ[R] UngradedBarCarrier R A M)
        Mm.barLeftAct i b = 0 by
    simpa only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.comp_apply,
      LinearMap.zero_apply] using congr($h x)
  refine hom_ext fun n a m => ?_
  -- On a word, the relation is the sum, over the initial parts of the word, of relations of `M`.
  have key : ∑ k : Fin (n + 1 + 1), gen R A M (n + 1 - k) (fun l => a ⟨k + l, by omega⟩)
      (∑ p : Fin (i + 1), compMap (fun n => Mm.act p n fun l => b ⟨l, by omega⟩)
          (fun n => Mm.act (i - p) n fun l => b ⟨p + l, by omega⟩) k (fun l => a ⟨l, by omega⟩) m +
        ungradedStasheffDiff (ungradedBimoduleLeftFamily Mm.act k fun l => a ⟨l, by omega⟩) dB i b
          m +
        ungradedStasheffMul (ungradedBimoduleLeftFamily Mm.act k fun l => a ⟨l, by omega⟩) i b m +
        relation (0 : UngradedAInfinityRightModule dA M) (0 : UngradedAInfinityRightModule dA M)
          (fun n => Mm.act i n b) k (fun l => a ⟨l, by omega⟩) m) = 0 :=
    sum_eq_zero fun k _ => by rw [Mm.stasheff_eq, map_zero]
  rw [LinearMap.add_apply, LinearMap.add_apply, Mm.ungradedStasheffDiff_barLeftAct_gen hi,
    Mm.ungradedStasheffMul_barLeftAct_gen hi, LinearMap.sum_apply]
  simp only [LinearMap.comp_apply]
  rw [sum_barLeftAct_barLeftAct Mm hd, LinearMap.zero_apply, ← key]
  simp only [map_add, sum_add_distrib, map_sum, mapFamily_gen, compMap_apply (gen R A M)]
  rw [sum_comm]
  abel

/-! ### The bar resolution -/

/-- The **bar resolution** of an ungraded `A∞` bimodule in its right variable: the bar resolution of
the underlying right module, a differential right module, with the left operations
`m_{i,1,0}(b₁, …, bᵢ, [m | a₀ | … | aₙ]) = ∑_{k ≤ n} [m_{i,1,k}(b₁, …, bᵢ, m, a₀, …, aₖ₋₁) | aₖ | …]`
for `i ≥ 1`. -/
noncomputable def barResolution : UngradedAInfinityBimodule dB dA (UngradedBarCarrier R A M) :=
  ofRightDG (Mm.toRightModule.isUngradedDGRightModule_barDifferential hd) Mm.barLeftAct_zero
    (fun _ hi => Mm.barLeftAct_op_smul hi) (Mm.barLeftAct_stasheff hd)

/-- The operations of the bar resolution with no right input. -/
@[simp]
theorem barResolution_act_zero_right (i : ℕ) (b : Fin i → B) (a : Fin 0 → A) :
    (Mm.barResolution hd).act i 0 b a = Mm.barLeftAct i b :=
  ofRightDG_act_zero_right ..

/-- **The underlying right module of the bar resolution** is the bar resolution of the underlying
right module. -/
@[simp]
theorem toRightModule_barResolution :
    (Mm.barResolution hd).toRightModule = Mm.toRightModule.barResolution hd :=
  toRightModule_ofRightDG ..

/-- The bar resolution is right differential graded. -/
theorem isRightDG_barResolution : (Mm.barResolution hd).IsRightDG :=
  isRightDG_ofRightDG ..

/-! ### The augmentation -/

/-- The components of the augmentation: the extensions of the operations of `M`. -/
private noncomputable def barAugmentationMap (i k : ℕ) :
    MultilinearMap (RingHom.id R) (fun _ : Fin i => B)
      (MultilinearMap (RingHom.id R) (fun _ : Fin k => A) (UngradedBarCarrier R A M →ₗ[R] M)) :=
  MultilinearMap.mk' (fun b => extend (fun n => Mm.act i n b) k)
    (fun b l x y => MultilinearMap.ext fun c => hom_ext fun n a m => by simp)
    (fun b l r x => MultilinearMap.ext fun c => hom_ext fun n a m => by simp)

omit [CharP R 2] in
private theorem barAugmentationMap_apply (i k : ℕ) (b : Fin i → B) :
    Mm.barAugmentationMap i k b = extend (fun n => Mm.act i n b) k :=
  rfl

/-- The composite terms of the relation of the augmentation, together with its terms in the right
inputs, are the extensions of those of the relation of `M`. -/
private theorem comp_barAugmentationMap (i k : ℕ) (b : Fin i → B) (c : Fin k → A)
    (x : UngradedBarCarrier R A M) :
    ungradedBimoduleComp Mm.barAugmentationMap (Mm.barResolution hd).act i k b c x +
        ungradedBimoduleComp Mm.act Mm.barAugmentationMap i k b c x +
        relation (0 : UngradedAInfinityRightModule dA (UngradedBarCarrier R A M))
          (0 : UngradedAInfinityRightModule dA M) (fun n => Mm.barAugmentationMap i n b) k c x =
      ∑ p : Fin (i + 1), extend (compMap (fun n => Mm.act p n fun l => b ⟨l, by omega⟩)
          (fun n => Mm.act (i - p) n fun l => b ⟨p + l, by omega⟩)) k c x +
        extend (relation (0 : UngradedAInfinityRightModule dA M)
          (0 : UngradedAInfinityRightModule dA M) fun n => Mm.act i n b) k c x := by
  have hlt (p : Fin i) : compMap (fun n => Mm.barAugmentationMap p n fun l => b ⟨l, by omega⟩)
          (fun n => (Mm.barResolution hd).act (i - p) n fun l => b ⟨p + l, by omega⟩) k c x +
        compMap (fun n => Mm.act p n fun l => b ⟨l, by omega⟩)
          (fun n => Mm.barAugmentationMap (i - p) n fun l => b ⟨p + l, by omega⟩) k c x =
      extend (compMap (fun n => Mm.act p n fun l => b ⟨l, by omega⟩)
          (fun n => Mm.act (i - p) n fun l => b ⟨p + l, by omega⟩)) k c x := by
    have hp := p.isLt
    rw [compMap_apply_of_map_add_one_eq_zero_right _ _ fun n => by
        rw [(Mm.isRightDG_barResolution hd).act_eq_zero n.succ_ne_zero (by omega)]; rfl,
      barResolution_act_zero_right, Mm.barLeftAct_of_ne_zero (by omega), extend_compMap, add_comm]
    rfl
  have h0 : (fun n => (Mm.barResolution hd).act 0 n Fin.elim0) =
      (Mm.toRightModule.barResolution hd).act := by
    rw [act_zero_left, Mm.toRightModule_barResolution hd]
  -- The terms in which all the left inputs are taken last are those of the relation of an extension
  -- for right modules.
  have hr := congr($(Mm.toRightModule.relation_extend hd (fun n => Mm.act i n b) k) c x)
  rw [relation_eq_compMap_add, UngradedAInfinityRightModule.zero_act,
    UngradedAInfinityRightModuleHom.compMap_zero_left, add_zero,
    show relation Mm.toRightModule 0 (fun n => Mm.act i n b) =
      fun k => compMap (fun n => Mm.act i n b) Mm.toRightModule.act k + relation 0 0
        (fun n => Mm.act i n b) k from funext fun n => by
      rw [relation_eq_compMap_add, UngradedAInfinityRightModule.zero_act,
        UngradedAInfinityRightModuleHom.compMap_zero_left, add_zero], extend_add] at hr
  simp only [_root_.add_apply, LinearMap.add_apply] at hr
  have hs := sum_congr rfl fun p (_ : p ∈ univ) => hlt p
  rw [sum_add_distrib] at hs
  have h2 := add_self_eq_zero_of_charTwo R
    (compMap (fun n => Mm.act i n b) (extend Mm.toRightModule.act) k c x)
  rw [ungradedBimoduleComp_eq_sum_compMap, ungradedBimoduleComp_eq_sum_compMap,
    Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, ungradedFamily_sub_last,
    ungradedFamily_sub_last, ungradedFamily_sub_last, h0, Mm.act_zero_left]
  simp only [barAugmentationMap_apply, Mm.act_zero_left]
  simp only [barAugmentationMap_apply] at hs
  have comb {u a v g r w x y : M} (h1 : u + v = w) (h3 : a + r = x + y + g) (h4 : g + g = 0) :
      u + a + (v + g) + r = w + x + y := by
    rw [← h1, show u + a + (v + g) + r = u + v + (a + r) + g by abel, h3,
      show u + v + (x + y + g) + g = u + v + x + y + (g + g) by abel, h4, add_zero]
  exact comb hs hr h2

/-- The **augmentation** `ε : Bar M → M` of the bar resolution of an `A∞` bimodule, the morphism of
bimodules which applies the operations of `M` to a word followed by the right inputs. -/
noncomputable def barAugmentation : UngradedAInfinityBimoduleHom (Mm.barResolution hd) Mm where
  map := Mm.barAugmentationMap
  stasheff i k b c x := by
    have hc := Mm.comp_barAugmentationMap hd i k b c x
    rw [relation_zero_zero_apply] at hc
    suffices h : ∑ p : Fin (i + 1), extend (compMap (fun n => Mm.act p n fun l => b ⟨l, by omega⟩)
            (fun n => Mm.act (i - p) n fun l => b ⟨p + l, by omega⟩)) k c +
          extend (relation (0 : UngradedAInfinityRightModule dA M)
            (0 : UngradedAInfinityRightModule dA M) fun n => Mm.act i n b) k c +
          ungradedStasheffDiff (ungradedBimoduleLeftFamily Mm.barAugmentationMap k c) dB i b +
          ungradedStasheffMul (ungradedBimoduleLeftFamily Mm.barAugmentationMap k c) i b = 0 by
      have hx := congr($h x)
      simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.zero_apply] at hx
      rw [← hc] at hx
      rw [← hx]
      abel
    -- On a word, this is the relation of `M` on the word followed by the right inputs.
    refine hom_ext fun n a m => ?_
    have hD : ungradedStasheffDiff (ungradedBimoduleLeftFamily Mm.barAugmentationMap k c) dB i b
          (gen R A M (n + 1) a m) =
        ungradedStasheffDiff (ungradedBimoduleLeftFamily Mm.act (n + 1 + k) (Fin.append a c)) dB i b
          m := by
      simp [ungradedStasheffDiff_apply, barAugmentationMap_apply]
    have hE : ungradedStasheffMul (ungradedBimoduleLeftFamily Mm.barAugmentationMap k c) i b
          (gen R A M (n + 1) a m) =
        ungradedStasheffMul (ungradedBimoduleLeftFamily Mm.act (n + 1 + k) (Fin.append a c)) i b
          m := by
      cases i with
      | zero => simp
      | succ i => simp [ungradedStasheffMul_succ_apply, barAugmentationMap_apply]
    rw [LinearMap.add_apply, LinearMap.add_apply, LinearMap.add_apply, LinearMap.sum_apply, hD, hE,
      extend_gen, LinearMap.zero_apply, ← Mm.stasheff_eq i (n + 1 + k) b (Fin.append a c) m]
    simp only [extend_gen]
    abel

/-- The components of the augmentation are the extensions of the operations of `M`. -/
theorem barAugmentation_map_apply (i k : ℕ) (b : Fin i → B) :
    (Mm.barAugmentation hd).map i k b = extend (fun n => Mm.act i n b) k :=
  (rfl)

/-- The components of the augmentation on words. -/
@[simp]
theorem barAugmentation_map_gen (i k n : ℕ) (b : Fin i → B) (c : Fin k → A) (a : Fin (n + 1) → A)
    (m : M) :
    (Mm.barAugmentation hd).map i k b c (gen R A M (n + 1) a m) =
      Mm.act i (n + 1 + k) b (Fin.append a c) m := by
  rw [barAugmentation_map_apply, extend_gen]

end UngradedAInfinityBimodule

end TauCeti
