/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Module.Right.Hom.Ungraded
public import TauCeti.Algebra.Homology.AInfinity.Module.Right.LTensor
import TauCeti.Algebra.BigOperators.Group.List
import TauCeti.Data.Fin.Basic
import TauCeti.LinearAlgebra.Multilinear.Comp.Split
import TauCeti.LinearAlgebra.Multilinear.Family

/-!
# Extending morphisms and homotopies of `A∞` modules over `A` to `A ⊗ B`

Let `(B, d_B)` be an ungraded differential algebra over a ring `R` of characteristic two. An
ungraded `A∞` right module `M` over `(A, d)` extends to the `A∞` module `B ⊗ M` over `A ⊗ B`
(`TauCeti.UngradedAInfinityRightModule.lTensor`). This file extends morphisms and homotopies in the
same way: a morphism `f : M → M'` gives the morphism `B ⊗ f : B ⊗ M → B ⊗ M'`
(`TauCeti.UngradedAInfinityRightModuleHom.lTensor`) with components

`(B ⊗ f)_{n+1}(b₀ ⊗ m, a₁ ⊗ b₁, …, aₙ ⊗ bₙ) = b₀ b₁ ⋯ bₙ ⊗ f_{n+1}(m, a₁, …, aₙ)`,

with no correction in arity one, and a homotopy `H` between `f` and `g` gives the homotopy
`B ⊗ H` between `B ⊗ f` and `B ⊗ g` (`TauCeti.UngradedAInfinityRightModuleHom.Homotopy.lTensor`),
with components given by the same formula. The components are `B`-linear for left multiplication
on the factor `B` (`MultilinearMap.lTensorMul_smul`).

**The relations.** On pure tensors, the left-hand side of the relation of length `n` of the family
`B ⊗ F`, for any family `F` of maps `M → M'`, is `b₀ b₁ ⋯ bₙ` tensored with that of `F`. Three
further terms carry `d_B` and are tensored with `F_{n+1}(m, a₁, …, aₙ)`: `d_B b₀ · b₁ ⋯ bₙ` from
`m₁` of `B ⊗ M`, `d_B (b₀ b₁ ⋯ bₙ)` from `m₁` of `B ⊗ M'`, and `b₀ · d_B (b₁ ⋯ bₙ)` from the
differential terms. By the Leibniz rule they add up to twice `d_B (b₀ ⋯ bₙ)`, which vanishes in
characteristic two. Since the left-hand side is multilinear in the algebra inputs and linear in
the module input, the relation of `B ⊗ F` is `B ⊗` the relation of `F`
(`MultilinearMap.lTensorMul`). For a morphism this is `0`, and for a homotopy it is
`B ⊗ (f + g) = B ⊗ f + B ⊗ g`.

`B ⊗ −` is a functor: it preserves identities, composites and sums
(`TauCeti.UngradedAInfinityRightModuleHom.lTensor_id`,
`TauCeti.UngradedAInfinityRightModuleHom.lTensor_comp`,
`TauCeti.UngradedAInfinityRightModuleHom.lTensor_add`). It preserves boundedness and strict
unitality, the units of `A ⊗ B` being the pure tensors of units. A type `DD` structure over `A` and
`B` is a type `D` structure over `A ⊗ B`, and its box tensor product with `B ⊗ M` realizes the
differential `B`-module of the type `D` structure `M ⊠ N` over `B`
(`TauCeti.LowDimTopology.Bordered.TypeA.TypeDD`). Through `B ⊗ −`, morphisms and homotopies of type
`A` modules therefore act on these box tensor products
(`TauCeti.LowDimTopology.Bordered.TypeA.TypeDD.Hom`).

## Main definitions

* `TauCeti.UngradedAInfinityRightModuleHom.lTensor`: the morphism `B ⊗ f`.
* `TauCeti.UngradedAInfinityRightModuleHom.Homotopy.lTensor`: the homotopy `B ⊗ H`.

## Main results

* `TauCeti.UngradedAInfinityRightModuleHom.lTensor_id`,
  `TauCeti.UngradedAInfinityRightModuleHom.lTensor_comp` and
  `TauCeti.UngradedAInfinityRightModuleHom.lTensor_add`: `B ⊗ −` preserves identities, composites
  and sums.
* `TauCeti.UngradedAInfinityRightModuleHom.IsStrictlyUnital.lTensor` and
  `TauCeti.UngradedAInfinityRightModuleHom.Homotopy.IsStrictlyUnital.lTensor`: `B ⊗ −` preserves
  strict unitality.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bimodules in bordered Heegaard Floer homology*,
  Geom. Topol. **19** (2015), 525–724, [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), §2
  (morphisms and homotopies of `A∞` modules over `𝔽₂`, and type `DD` structures as type `D`
  structures over a tensor product of algebras).
-/

public section

open scoped TensorProduct
open Finset

namespace TauCeti

namespace UngradedAInfinityRightModuleHom

/-! ### The relation of a family of components -/

section Relation

variable {R A P P' : Type*} [CommRing R] [Ring A] [Algebra R A] [AddCommGroup P] [Module R P]
  [AddCommGroup P'] [Module R P'] {d : A →ₗ[R] A}

variable (Pm : UngradedAInfinityRightModule d P) (Pm' : UngradedAInfinityRightModule d P') in
/-- The left-hand side of the relation of length `n` of a family `F` of components, as in the field
`TauCeti.UngradedAInfinityRightModuleHom.stasheff`, as a multilinear map in the algebra inputs. -/
private noncomputable def relation
    (F : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (P →ₗ[R] P')) (n : ℕ) :
    MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (P →ₗ[R] P') :=
  ∑ k : Fin (n + 1), (F (n - k)).compSplit (Pm.act k) (by have := k.isLt; omega) +
    ∑ k : Fin (n + 1), (Pm'.act (n - k)).compSplit (F k) (by have := k.isLt; omega) +
    ungradedStasheffDiffMultilinear F d n + ungradedStasheffMulMultilinear F n

variable {Pm : UngradedAInfinityRightModule d P} {Pm' : UngradedAInfinityRightModule d P'}

variable (Pm Pm') in
private theorem relation_apply
    (F : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (P →ₗ[R] P')) (n : ℕ)
    (a : Fin n → A) (p : P) :
    relation Pm Pm' F n a p =
      ∑ k : Fin (n + 1), F (n - k) (fun l => a ⟨k + l, by have := l.isLt; omega⟩)
          (Pm.act k (fun l => a ⟨l, by have := l.isLt; have := k.isLt; omega⟩) p) +
        ∑ k : Fin (n + 1), Pm'.act (n - k) (fun l => a ⟨k + l, by have := l.isLt; omega⟩)
          (F k (fun l => a ⟨l, by have := l.isLt; have := k.isLt; omega⟩) p) +
        ungradedStasheffDiff F d n a p + ungradedStasheffMul F n a p := by
  simp only [relation, _root_.add_apply, LinearMap.add_apply, _root_.sum_apply,
    LinearMap.sum_apply, MultilinearMap.compSplit_apply, ungradedStasheffDiffMultilinear_apply,
    ungradedStasheffMulMultilinear_apply]

/-- The relation of a morphism vanishes. -/
private theorem relation_eq_zero (f : UngradedAInfinityRightModuleHom Pm Pm') (n : ℕ) :
    relation Pm Pm' f.map n = 0 :=
  MultilinearMap.ext fun a => LinearMap.ext fun p => by
    rw [relation_apply]
    exact f.stasheff n a p

/-- The relation of a homotopy between `f` and `g` is `f + g`. -/
private theorem Homotopy.relation_eq {f g : UngradedAInfinityRightModuleHom Pm Pm'}
    (H : Homotopy f g) (n : ℕ) : relation Pm Pm' H.map n = f.map n + g.map n :=
  MultilinearMap.ext fun a => LinearMap.ext fun p => by
    rw [relation_apply]
    exact H.stasheff n a p

end Relation

/-! ### The relation of a family extended along `B` -/

variable {R A M M' B : Type*} [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module R M]
  [AddCommGroup M'] [Module R M'] [Ring B] [Algebra R B] {d : A →ₗ[R] A} {dB : B →ₗ[R] B}
  {Mm : UngradedAInfinityRightModule d M} {Mm' : UngradedAInfinityRightModule d M'}

section LTensorRelation

variable [CharP R 2] (hB : IsUngradedDGAlgebra dB)

/-- The composite terms with the operation of `B ⊗ M` innermost, on pure tensors: `m₁` of `B ⊗ M`
contributes `d_B b₀ ⊗ m`, which survives when the operation of `B ⊗ M` is `m₁`, that is `k = 0`. -/
private theorem lTensorMul_lTensor_act_tmul
    (F : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] M')) {n : ℕ}
    (k : Fin (n + 1)) (a : Fin n → A) (b : Fin n → B) (b₀ : B) (m : M) :
    (F (n - k)).lTensorMul B (fun l => a ⟨k + l, by omega⟩ ⊗ₜ[R] b ⟨k + l, by omega⟩)
        ((Mm.lTensor hB).act k (fun l => a ⟨l, by omega⟩ ⊗ₜ[R] b ⟨l, by omega⟩) (b₀ ⊗ₜ[R] m)) =
      (b₀ * (List.ofFn b).prod) ⊗ₜ[R]
          F (n - k) (fun l => a ⟨k + l, by omega⟩) (Mm.act k (fun l => a ⟨l, by omega⟩) m) +
        if (k : ℕ) = 0 then (dB b₀ * (List.ofFn b).prod) ⊗ₜ[R] F n a m else 0 := by
  have hk := k.isLt
  have hπ := List.prod_ofFn_mul_prod_ofFn (Nat.lt_succ_iff.mp hk) b
  rw [UngradedAInfinityRightModule.lTensor_act_tmul_tmul, map_add,
    MultilinearMap.lTensorMul_tmul_tmul, mul_assoc, hπ]
  congr 1
  split_ifs with h
  · -- When `k = 0` the block before `k` is empty, and the block after it is all of `a`.
    have h1 : (List.ofFn fun l : Fin k => b ⟨l, by omega⟩).prod = 1 := by
      rw [List.ofFn_eq_nil_iff.2 h, List.prod_nil]
    have hF : F (n - k) (fun l => a ⟨k + l, by omega⟩) = F n a :=
      multilinearFamily_congr F (by omega) fun l => congrArg a (Fin.ext (by simp [h]))
    rw [MultilinearMap.lTensorMul_tmul_tmul, ← hπ, h1, one_mul, hF]
  · exact LinearMap.map_zero _

/-- The composite terms with the operation of `B ⊗ M'` outermost, on pure tensors: `m₁` of
`B ⊗ M'` contributes `d_B (b₀ b₁ ⋯ bₙ) ⊗ F_{n+1}(m, a…)` when it is the outer operation, that is
`k = n`. -/
private theorem lTensor_act_lTensorMul_tmul
    (F : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] M')) {n : ℕ}
    (k : Fin (n + 1)) (a : Fin n → A) (b : Fin n → B) (b₀ : B) (m : M) :
    (Mm'.lTensor hB).act (n - k) (fun l => a ⟨k + l, by omega⟩ ⊗ₜ[R] b ⟨k + l, by omega⟩)
        ((F k).lTensorMul B (fun l => a ⟨l, by omega⟩ ⊗ₜ[R] b ⟨l, by omega⟩) (b₀ ⊗ₜ[R] m)) =
      (b₀ * (List.ofFn b).prod) ⊗ₜ[R]
          Mm'.act (n - k) (fun l => a ⟨k + l, by omega⟩) (F k (fun l => a ⟨l, by omega⟩) m) +
        if (k : ℕ) = n then dB (b₀ * (List.ofFn b).prod) ⊗ₜ[R] F n a m else 0 := by
  have hk := k.isLt
  have hπ := List.prod_ofFn_mul_prod_ofFn (Nat.lt_succ_iff.mp hk) b
  rw [MultilinearMap.lTensorMul_tmul_tmul, UngradedAInfinityRightModule.lTensor_act_tmul_tmul,
    mul_assoc, hπ]
  congr 1
  simp only [show (n - k = 0) = ((k : ℕ) = n) from propext (by omega)]
  split_ifs with h
  · -- When `k = n` the block after `k` is empty, and the block before it is all of `a`.
    have h1 : (List.ofFn fun l : Fin (n - k) => b ⟨k + l, by omega⟩).prod = 1 := by
      rw [List.ofFn_eq_nil_iff.2 (by omega), List.prod_nil]
    have hF : F k (fun l => a ⟨l, by omega⟩) = F n a := multilinearFamily_congr F h fun _ => rfl
    rw [← hπ, h1, mul_one, hF]
  · rfl

/-- **The relation of `B ⊗ F` is `B ⊗` the relation of `F`.** On pure tensors the terms carrying
`d_B` are `d_B b₀ · b₁ ⋯ bₙ`, `d_B (b₀ b₁ ⋯ bₙ)` and `b₀ · d_B (b₁ ⋯ bₙ)`, tensored with
`F_{n+1}(m, a…)`, and they cancel in characteristic two by the Leibniz rule. -/
private theorem relation_lTensor
    (F : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] M')) (n : ℕ) :
    relation (Mm.lTensor hB) (Mm'.lTensor hB) (fun k => (F k).lTensorMul B) n =
      (relation Mm Mm' F n).lTensorMul B := by
  refine MultilinearMap.ext_tmul fun a b => TensorProduct.ext' fun b₀ m => ?_
  -- Expand both relations, compute every term of the left one on pure tensors, and collect the
  -- terms carrying `d_B`: the `k = 0` term of the first sum, the `k = n` term of the second,
  -- and the extra differential term.
  rw [relation_apply, MultilinearMap.lTensorMul_tmul_tmul, relation_apply,
    sum_congr rfl fun k _ => lTensorMul_lTensor_act_tmul hB F k a b b₀ m,
    sum_congr rfl fun k _ => lTensor_act_lTensorMul_tmul hB F k a b b₀ m,
    ungradedStasheffDiff_lTensorMul_tmul hB, ungradedStasheffMul_lTensorMul_tmul,
    sum_add_distrib, sum_add_distrib, sum_ite_val_eq, sum_ite_val_eq, dite_eq_left n.succ_pos,
    dite_eq_left n.lt_succ_self, ← TensorProduct.tmul_sum, ← TensorProduct.tmul_sum,
    TensorProduct.tmul_add, TensorProduct.tmul_add, TensorProduct.tmul_add]
  -- By the Leibniz rule the three terms carrying `d_B` are twice `d_B c ⊗ F_{n+1}(m, a…)`.
  have hL := hB.map_mul b₀ (List.ofFn b).prod
  set c := b₀ * (List.ofFn b).prod
  have hX : (dB b₀ * (List.ofFn b).prod) ⊗ₜ[R] F n a m +
      (b₀ * dB (List.ofFn b).prod) ⊗ₜ[R] F n a m = dB c ⊗ₜ[R] F n a m := by
    rw [hL, TensorProduct.add_tmul]
  have h2 : dB c ⊗ₜ[R] F n a m + dB c ⊗ₜ[R] F n a m = 0 := add_self_eq_zero_of_charTwo R _
  rw [← sub_eq_zero, ← h2, ← hX]
  abel

end LTensorRelation

/-! ### Morphisms -/

section Morphism

variable [CharP R 2] (hB : IsUngradedDGAlgebra dB)

/-- **The morphism `B ⊗ f`** of `A∞` modules over `A ⊗ B` from `B ⊗ M` to `B ⊗ M'` induced by a
morphism `f` from `M` to `M'`, over a ring of characteristic two: its components are
`(B ⊗ f)_{n+1}(b₀ ⊗ m, a₁ ⊗ b₁, …, aₙ ⊗ bₙ) = b₀ b₁ ⋯ bₙ ⊗ f_{n+1}(m, a₁, …, aₙ)`
(`MultilinearMap.lTensorMul`). -/
noncomputable def lTensor (f : UngradedAInfinityRightModuleHom Mm Mm') :
    UngradedAInfinityRightModuleHom (Mm.lTensor hB) (Mm'.lTensor hB) where
  map k := (f.map k).lTensorMul B
  stasheff n x y := (relation_apply (Mm.lTensor hB) (Mm'.lTensor hB) _ n x y).symm.trans <| by
    rw [relation_lTensor hB, relation_eq_zero, MultilinearMap.lTensorMul_zero]
    rfl

@[simp]
theorem lTensor_map (f : UngradedAInfinityRightModuleHom Mm Mm') (n : ℕ) :
    (f.lTensor hB).map n = (f.map n).lTensorMul B :=
  (rfl)

/-- `B ⊗ f` vanishes in the arities in which `f` does. -/
theorem lTensor_map_eq_zero {f : UngradedAInfinityRightModuleHom Mm Mm'} {n : ℕ}
    (h : f.map n = 0) : (f.lTensor hB).map n = 0 := by
  rw [lTensor_map, h, MultilinearMap.lTensorMul_zero]

/-- **`B ⊗ −` preserves identities.** -/
@[simp]
theorem lTensor_id : (id Mm).lTensor hB = id (Mm.lTensor hB) := by
  ext1
  funext n
  cases n with
  | zero =>
    refine MultilinearMap.ext_tmul fun a b => TensorProduct.ext' fun b₀ m => ?_
    simp
  | succ n => rw [lTensor_map, id_map_add_one, id_map_add_one, MultilinearMap.lTensorMul_zero]

/-- **`B ⊗ −` preserves composites.** -/
@[simp]
theorem lTensor_comp {M'' : Type*} [AddCommGroup M''] [Module R M'']
    {Mm'' : UngradedAInfinityRightModule d M''} (g : UngradedAInfinityRightModuleHom Mm' Mm'')
    (f : UngradedAInfinityRightModuleHom Mm Mm') :
    (g.comp f).lTensor hB = (g.lTensor hB).comp (f.lTensor hB) := by
  ext1
  funext n
  refine MultilinearMap.ext_tmul fun a b => TensorProduct.ext' fun b₀ m => ?_
  rw [lTensor_map, MultilinearMap.lTensorMul_tmul_tmul, comp_map_apply, comp_map_apply,
    TensorProduct.tmul_sum]
  refine sum_congr rfl fun k _ => ?_
  have hπ := List.prod_ofFn_mul_prod_ofFn (Nat.lt_succ_iff.mp k.isLt) b
  rw [lTensor_map, lTensor_map, MultilinearMap.lTensorMul_tmul_tmul,
    MultilinearMap.lTensorMul_tmul_tmul, mul_assoc, hπ]

/-- **`B ⊗ −` preserves sums.** -/
@[simp]
theorem lTensor_add (f g : UngradedAInfinityRightModuleHom Mm Mm') :
    (f + g).lTensor hB = f.lTensor hB + g.lTensor hB := by
  ext1
  funext n
  rw [lTensor_map, add_map, add_map, MultilinearMap.lTensorMul_add, lTensor_map, lTensor_map]

/-- **`B ⊗ f` is strictly unital when `f` is**, for the units `ι s ⊗ ι_B t` of `A ⊗ B`. -/
theorem IsStrictlyUnital.lTensor {S T : Type*} {ι : S → A} {ιB : T → B}
    {f : UngradedAInfinityRightModuleHom Mm Mm'} (hf : f.IsStrictlyUnital ι) :
    (f.lTensor hB).IsStrictlyUnital fun st : S × T => ι st.1 ⊗ₜ[R] ιB st.2 :=
  isStrictlyUnital_iff.2 fun _ _ _ _ hi => by
    rw [lTensor_map]
    exact MultilinearMap.lTensorMul_apply_eq_zero (fun _ ha => hf.map_eq_zero ha) hi

end Morphism

/-! ### Homotopies -/

namespace Homotopy

variable [CharP R 2] (hB : IsUngradedDGAlgebra dB) {f g : UngradedAInfinityRightModuleHom Mm Mm'}

/-- **The homotopy `B ⊗ H`** between `B ⊗ f` and `B ⊗ g` induced by a homotopy `H` between `f`
and `g`, over a ring of characteristic two: its components are
`(B ⊗ H)_{n+1}(b₀ ⊗ m, a₁ ⊗ b₁, …, aₙ ⊗ bₙ) = b₀ b₁ ⋯ bₙ ⊗ h_{n+1}(m, a₁, …, aₙ)`. -/
noncomputable def lTensor (H : Homotopy f g) : Homotopy (f.lTensor hB) (g.lTensor hB) where
  map k := (H.map k).lTensorMul B
  stasheff n x y := (relation_apply (Mm.lTensor hB) (Mm'.lTensor hB) _ n x y).symm.trans <| by
    rw [relation_lTensor hB, H.relation_eq, MultilinearMap.lTensorMul_add]
    rfl

@[simp]
theorem lTensor_map (H : Homotopy f g) (n : ℕ) : (H.lTensor hB).map n = (H.map n).lTensorMul B :=
  (rfl)

/-- `B ⊗ H` vanishes in the arities in which `H` does. -/
theorem lTensor_map_eq_zero {H : Homotopy f g} {n : ℕ} (h : H.map n = 0) :
    (H.lTensor hB).map n = 0 := by
  rw [lTensor_map, h, MultilinearMap.lTensorMul_zero]

/-- **`B ⊗ H` is strictly unital when `H` is**, for the units `ι s ⊗ ι_B t` of `A ⊗ B`. -/
theorem IsStrictlyUnital.lTensor {S T : Type*} {ι : S → A} {ιB : T → B} {H : Homotopy f g}
    (hH : H.IsStrictlyUnital ι) :
    (H.lTensor hB).IsStrictlyUnital fun st : S × T => ι st.1 ⊗ₜ[R] ιB st.2 :=
  isStrictlyUnital_iff.2 fun _ _ _ _ hi => by
    rw [lTensor_map]
    exact MultilinearMap.lTensorMul_apply_eq_zero (fun _ ha => hH.map_eq_zero ha) hi

end Homotopy

end UngradedAInfinityRightModuleHom

end TauCeti
