/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# Prepending, appending and inserting on `Fin`-indexed tensor products

Prepending an initial factor `M 0` to a tensor product of `n` modules indexed by `Fin n` gives the
tensor product indexed by `Fin (n + 1)` along `Fin.cons` and `Fin.tail`:

```text
M 0 ⊗ (⨂ᵢ M (i.succ)) ≃ ⨂ᵢ Mᵢ,     x ⊗ₜ (⨂ₜ mᵢ) ↦ ⨂ₜ (Fin.cons x m)ᵢ.
```

This is the `Fin`-indexed counterpart of `PiTensorProduct.optionEquiv`, oriented to match
`Fin.consEquiv` and `Fin.consLinearEquiv` and built directly from `MultilinearMap.curryLeft` and
`LinearMap.uncurryLeft` without auxiliary index reindexings or decidable-equality assumptions. It
supplies the inductive step for tensor products indexed by ordered lists.

Symmetrically, `PiTensorProduct.finSnocEquiv` appends a final factor `M (Fin.last n)` along
`Fin.snoc` and `Fin.init`, `(⨂ᵢ M i.castSucc) ⊗ M (Fin.last n) ≃ ⨂ᵢ Mᵢ`, with curried bilinear map
`PiTensorProduct.finSnoc` sending `x` and `⨂ₜ mᵢ` to `⨂ₜ (Fin.snoc m x)ᵢ`.
With a further left factor `V`, `PiTensorProduct.lTensorFinSnocEquiv` appends the final factor to
`V ⊗ ⨂ᵢ M i.castSucc`, `(V ⊗ ⨂ᵢ M i.castSucc) ⊗ M (Fin.last n) ≃ V ⊗ ⨂ᵢ Mᵢ`.

At an arbitrary position `p`, `PiTensorProduct.insertNth` inserts a vector `x : M p` along
`Fin.insertNth`, bilinearly in `x` and the tensor.

Appending one factor at a time shows that a property of modules which holds for the scalar ring and
passes to isomorphic modules and to binary tensor products passes to all finite tensor products
(`PiTensorProduct.module_induction`).

## Main definitions

* `PiTensorProduct.finConsEquiv`: prepending a factor at `0` to a tensor product indexed by `Fin n`
  to obtain one indexed by `Fin (n + 1)`.
* `PiTensorProduct.finSnocEquiv`, `PiTensorProduct.finSnoc`: appending a factor at `Fin.last n` to
  a tensor product indexed by `Fin n` to obtain one indexed by `Fin (n + 1)`.
* `PiTensorProduct.lTensorFinSnocEquiv`: the same, with a further left factor `V`.
* `PiTensorProduct.insertNth`: inserting a vector at a position `p : Fin (n + 1)`.

## Main results

* `PiTensorProduct.finConsEquiv_tmul` and `PiTensorProduct.finConsEquiv_symm_tprod`: the formula on
  pure tensors in both directions, and `PiTensorProduct.map_finConsEquiv`: its naturality.
* `PiTensorProduct.finSnocEquiv_tmul`, `PiTensorProduct.finSnocEquiv_symm_tprod`,
  `PiTensorProduct.finSnoc_apply`, `PiTensorProduct.finSnoc_tprod`,
  `PiTensorProduct.map_finSnoc`, and `PiTensorProduct.map_finSnocEquiv`: pure-tensor formulas
  and naturality for appending at `Fin.last n`.
* `PiTensorProduct.lTensorFinSnocEquiv_tmul_tprod_tmul`,
  `PiTensorProduct.lTensorFinSnocEquiv_symm_tmul_tprod` and
  `PiTensorProduct.lTensorFinSnocEquiv_comp_rTensor_rTensor`: the formula on pure tensors in both
  directions, and naturality in `V`.
* `PiTensorProduct.insertNth_tprod`, `PiTensorProduct.map_insertNth`: the formula on pure tensors
  and naturality for inserting at `p`.
* `PiTensorProduct.module_induction`: a property of modules stable under isomorphisms and binary
  tensor products and true for the scalar ring holds for a finite tensor product if it holds for
  each factor.

## Provenance

The `PiTensorProduct.finSnocEquiv`/`PiTensorProduct.finSnoc` append API (and its lemmas) is
adapted from `grh-lean` (`https://github.com/lsernau/grh-lean`, Apache 2.0, Copyright 2026
Anthropic PBC), `grh/src/Lib/General/LinearAlgebra/TensorChains.lean` (`New.TensorChain` and its
API), rebuilt on Mathlib's `PiTensorProduct` and generalized to modules over an arbitrary
commutative semiring `R`.
-/

public section

open scoped TensorProduct

namespace PiTensorProduct

universe u v

variable (R : Type u) [CommSemiring R] {n : ℕ}

/-- Prepending an initial factor `M 0` to the tensor product of the remaining factors `M i.succ`
gives the tensor product indexed by `Fin (n + 1)`. -/
noncomputable def finConsEquiv (M : Fin (n + 1) → Type v)
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] :
    M 0 ⊗[R] (⨂[R] i : Fin n, M i.succ) ≃ₗ[R] (⨂[R] i, M i) :=
  LinearEquiv.ofLinearMap
    (TensorProduct.lift <| lift.toLinearMap.comp (tprod R (s := M)).curryLeft)
    (lift <| LinearMap.uncurryLeft
      { toFun x := (TensorProduct.mk R (M 0) (⨂[R] i : Fin n, M i.succ) x).compMultilinearMap
          (tprod R)
        map_add' x y := by ext; simp
        map_smul' r x := by ext; simp })
    (PiTensorProduct.ext <| MultilinearMap.ext fun m ↦ by
      simp)
    (TensorProduct.ext <| LinearMap.ext fun x ↦ PiTensorProduct.ext <| MultilinearMap.ext fun m ↦ by
      simp)

/-- Prepending a factor at `0` to a pure tensor indexed by `Fin n`. -/
@[simp]
theorem finConsEquiv_tmul (M : Fin (n + 1) → Type v)
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] (x : M 0) (m : ∀ i : Fin n, M i.succ) :
    finConsEquiv R M (x ⊗ₜ[R] tprod R m) = tprod R (Fin.cons x m) := by
  simp [finConsEquiv]

/-- Splitting off the initial factor of a pure tensor indexed by `Fin (n + 1)`. -/
@[simp]
theorem finConsEquiv_symm_tprod (M : Fin (n + 1) → Type v)
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] (m : ∀ i, M i) :
    (finConsEquiv R M).symm (tprod R m) = m 0 ⊗ₜ[R] tprod R (Fin.tail m) :=
  lift.tprod _

/-- `PiTensorProduct.map` commutes with `finConsEquiv`. -/
@[simp]
theorem map_finConsEquiv {M : Fin (n + 1) → Type v} {N : Fin (n + 1) → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    [∀ i, AddCommMonoid (N i)] [∀ i, Module R (N i)]
    (f : ∀ i : Fin (n + 1), M i →ₗ[R] N i) (z : M 0 ⊗[R] (⨂[R] i : Fin n, M i.succ)) :
    map f (finConsEquiv R M z) =
      finConsEquiv R N (TensorProduct.map (f 0) (map fun i : Fin n ↦ f i.succ) z) := by
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    induction y using PiTensorProduct.induction_on with
    | smul_tprod r m =>
      simp only [TensorProduct.tmul_smul, map_smul, TensorProduct.map_tmul, finConsEquiv_tmul,
        map_tprod]
      congr 2
      ext i
      refine Fin.cases ?_ (fun k ↦ ?_) i <;> simp
    | add y y' hy hy' => simp only [TensorProduct.tmul_add, map_add, hy, hy']
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Appending a final factor `M (Fin.last n)` to the tensor product of the preceding factors
`M i.castSucc` gives the tensor product indexed by `Fin (n + 1)`. -/
noncomputable def finSnocEquiv (M : Fin (n + 1) → Type v)
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] :
    (⨂[R] i : Fin n, M i.castSucc) ⊗[R] M (Fin.last n) ≃ₗ[R] (⨂[R] i, M i) :=
  LinearEquiv.ofLinearMap
    (TensorProduct.lift <| lift (tprod R (s := M)).curryRight)
    (lift <| MultilinearMap.uncurryRight
      ((TensorProduct.mk R (⨂[R] i : Fin n, M i.castSucc) (M (Fin.last n))).compMultilinearMap
        (tprod R)))
    (PiTensorProduct.ext <| MultilinearMap.ext fun m ↦ by
      simp)
    (TensorProduct.ext <| PiTensorProduct.ext <| MultilinearMap.ext fun m ↦ LinearMap.ext fun x ↦ by
      simp)

/-- Appending a factor at `Fin.last n` to a pure tensor indexed by `Fin n`. -/
@[simp]
theorem finSnocEquiv_tmul (M : Fin (n + 1) → Type v)
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    (m : ∀ i : Fin n, M i.castSucc) (x : M (Fin.last n)) :
    finSnocEquiv R M (tprod R m ⊗ₜ[R] x) = tprod R (Fin.snoc m x) := by
  simp [finSnocEquiv]

/-- Splitting off the final factor of a pure tensor indexed by `Fin (n + 1)`. -/
@[simp]
theorem finSnocEquiv_symm_tprod (M : Fin (n + 1) → Type v)
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] (m : ∀ i, M i) :
    (finSnocEquiv R M).symm (tprod R m) = tprod R (Fin.init m) ⊗ₜ[R] m (Fin.last n) := by
  rw [finSnocEquiv, LinearEquiv.symm_ofLinearMap]
  simp

/-- Appending a final factor `M (Fin.last n)` to the tensor product of `M i.castSucc` (`i : Fin n`),
as a curried bilinear map. -/
noncomputable def finSnoc (M : Fin (n + 1) → Type v)
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] :
    M (Fin.last n) →ₗ[R] (⨂[R] i : Fin n, M i.castSucc) →ₗ[R] (⨂[R] i, M i) :=
  ((TensorProduct.mk R (⨂[R] i : Fin n, M i.castSucc) (M (Fin.last n))).compr₂
    (finSnocEquiv R M).toLinearMap).flip

/-- `finSnoc R M x z` is `finSnocEquiv R M (z ⊗ₜ[R] x)`. -/
theorem finSnoc_apply (M : Fin (n + 1) → Type v)
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] (x : M (Fin.last n))
    (z : ⨂[R] i : Fin n, M i.castSucc) :
    finSnoc R M x z = finSnocEquiv R M (z ⊗ₜ[R] x) := by
  simp only [finSnoc, LinearMap.flip_apply, LinearMap.compr₂_apply, TensorProduct.mk_apply,
    LinearEquiv.coe_toLinearMap]

/-- Appending a factor at `Fin.last n` to a pure tensor indexed by `Fin n`. -/
@[simp]
theorem finSnoc_tprod (M : Fin (n + 1) → Type v)
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] (x : M (Fin.last n))
    (m : ∀ i : Fin n, M i.castSucc) :
    finSnoc R M x (tprod R m) = tprod R (Fin.snoc m x) := by
  rw [finSnoc_apply, finSnocEquiv_tmul]

/-- `PiTensorProduct.map` commutes with `finSnoc`. -/
@[simp]
theorem map_finSnoc {M : Fin (n + 1) → Type v} {N : Fin (n + 1) → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    [∀ i, AddCommMonoid (N i)] [∀ i, Module R (N i)]
    (f : ∀ i : Fin (n + 1), M i →ₗ[R] N i) (x : M (Fin.last n))
    (z : ⨂[R] i : Fin n, M i.castSucc) :
    map f (finSnoc R M x z) =
      finSnoc R N (f (Fin.last n) x) (map (fun i : Fin n ↦ f i.castSucc) z) := by
  have h : map f ∘ₗ finSnoc R M x =
      finSnoc R N (f (Fin.last n) x) ∘ₗ map (fun i : Fin n ↦ f i.castSucc) := by
    apply PiTensorProduct.ext
    ext m
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, finSnoc_tprod, map_tprod]
    congr 1
    ext i
    refine Fin.lastCases ?_ (fun k ↦ ?_) i <;> simp
  exact LinearMap.congr_fun h z

/-- `PiTensorProduct.map` commutes with `finSnocEquiv`. -/
@[simp]
theorem map_finSnocEquiv {M : Fin (n + 1) → Type v} {N : Fin (n + 1) → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    [∀ i, AddCommMonoid (N i)] [∀ i, Module R (N i)]
    (f : ∀ i : Fin (n + 1), M i →ₗ[R] N i)
    (z : (⨂[R] i : Fin n, M i.castSucc) ⊗[R] M (Fin.last n)) :
    map f (finSnocEquiv R M z) =
      finSnocEquiv R N
        (TensorProduct.map (map fun i : Fin n ↦ f i.castSucc) (f (Fin.last n)) z) := by
  induction z using TensorProduct.inductionOn with
  | tmul y x =>
    simpa only [← finSnoc_apply, TensorProduct.map_tmul] using map_finSnoc R f x y
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Appending a final factor `M (Fin.last n)` to `V ⊗ ⨂ᵢ M i.castSucc`: the identification
`(V ⊗ ⨂ᵢ M i.castSucc) ⊗ M (Fin.last n) ≃ V ⊗ ⨂ᵢ Mᵢ` by reassociation and `finSnocEquiv`. -/
noncomputable def lTensorFinSnocEquiv (V : Type*) [AddCommMonoid V] [Module R V]
    (M : Fin (n + 1) → Type v) [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] :
    (V ⊗[R] (⨂[R] i : Fin n, M i.castSucc)) ⊗[R] M (Fin.last n) ≃ₗ[R] V ⊗[R] (⨂[R] i, M i) :=
  (TensorProduct.assoc R _ _ _).trans ((finSnocEquiv R M).lTensor V)

/-- Appending a factor at `Fin.last n` to `v ⊗ₜ ⨂ₜ mᵢ`. -/
@[simp]
theorem lTensorFinSnocEquiv_tmul_tprod_tmul {V : Type*} [AddCommMonoid V] [Module R V]
    (M : Fin (n + 1) → Type v) [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] (v : V)
    (m : ∀ i : Fin n, M i.castSucc) (x : M (Fin.last n)) :
    lTensorFinSnocEquiv R V M ((v ⊗ₜ[R] tprod R m) ⊗ₜ[R] x) = v ⊗ₜ[R] tprod R (Fin.snoc m x) := by
  simp [lTensorFinSnocEquiv]

/-- Splitting off the final factor of `v ⊗ₜ ⨂ₜ mᵢ`. -/
@[simp]
theorem lTensorFinSnocEquiv_symm_tmul_tprod {V : Type*} [AddCommMonoid V] [Module R V]
    (M : Fin (n + 1) → Type v) [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] (v : V)
    (m : ∀ i, M i) :
    (lTensorFinSnocEquiv R V M).symm (v ⊗ₜ[R] tprod R m) =
      (v ⊗ₜ[R] tprod R (Fin.init m)) ⊗ₜ[R] m (Fin.last n) := by
  rw [lTensorFinSnocEquiv, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    LinearEquiv.symm_lTensor, LinearEquiv.lTensor_tmul, finSnocEquiv_symm_tprod,
    TensorProduct.assoc_symm_tmul]

/-- `lTensorFinSnocEquiv` is natural in `V`. -/
theorem lTensorFinSnocEquiv_comp_rTensor_rTensor {V V' : Type*} [AddCommMonoid V] [Module R V]
    [AddCommMonoid V'] [Module R V'] (M : Fin (n + 1) → Type v) [∀ i, AddCommMonoid (M i)]
    [∀ i, Module R (M i)] (f : V →ₗ[R] V') :
    (lTensorFinSnocEquiv R V' M).toLinearMap ∘ₗ
        (f.rTensor (⨂[R] i : Fin n, M i.castSucc)).rTensor (M (Fin.last n)) =
      f.rTensor (⨂[R] i, M i) ∘ₗ (lTensorFinSnocEquiv R V M).toLinearMap := by
  refine TensorProduct.ext (TensorProduct.ext (LinearMap.ext fun v => ?_))
  refine PiTensorProduct.ext (MultilinearMap.ext fun m => LinearMap.ext fun x => ?_)
  simp

/-- Inserting `x : M p` as the factor at `p` of a tensor product of the remaining factors
`M (p.succAbove i)`, as a curried bilinear map. -/
noncomputable def insertNth (M : Fin (n + 1) → Type v)
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] (p : Fin (n + 1)) :
    M p →ₗ[R] (⨂[R] i : Fin n, M (p.succAbove i)) →ₗ[R] (⨂[R] i, M i) :=
  lift.toLinearMap ∘ₗ (tprod R (s := M)).curryMid p

/-- Inserting a factor at `p` in a pure tensor inserts it in the family of factors. -/
@[simp]
theorem insertNth_tprod (M : Fin (n + 1) → Type v)
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] (p : Fin (n + 1)) (x : M p)
    (m : ∀ i : Fin n, M (p.succAbove i)) :
    insertNth R M p x (tprod R m) = tprod R (p.insertNth x m) := by
  simp [insertNth]

/-- `PiTensorProduct.map` commutes with `insertNth`. -/
@[simp]
theorem map_insertNth {M : Fin (n + 1) → Type v} {N : Fin (n + 1) → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    [∀ i, AddCommMonoid (N i)] [∀ i, Module R (N i)]
    (f : ∀ i : Fin (n + 1), M i →ₗ[R] N i) (p : Fin (n + 1)) (x : M p)
    (z : ⨂[R] i : Fin n, M (p.succAbove i)) :
    map f (insertNth R M p x z) =
      insertNth R N p (f p x) (map (fun i : Fin n ↦ f (p.succAbove i)) z) := by
  have h : map f ∘ₗ insertNth R M p x =
      insertNth R N p (f p x) ∘ₗ map (fun i : Fin n ↦ f (p.succAbove i)) := by
    ext m
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, insertNth_tprod, map_tprod]
    congr 1
    ext i
    refine Fin.succAboveCases p ?_ (fun k ↦ ?_) i <;> simp
  exact LinearMap.congr_fun h z

universe x

variable {R} in
/-- **Induction on finite tensor products.** Let `motive` be a property of `R`-modules that holds
for `R`, passes to isomorphic modules, and holds for `N ⊗ N'` whenever it holds for `N` and `N'`.
If it holds for every module `M i` of a finite family, it holds for `⨂[R] i, M i`. The property is
stated in one universe containing `R`, the modules and the index type, so `R` and the `M i` enter
through `ULift`. -/
theorem module_induction {motive : ∀ (N : Type (max x u v)) [AddCommMonoid N] [Module R N], Prop}
    (congr : ∀ {N N' : Type (max x u v)} [AddCommMonoid N] [Module R N] [AddCommMonoid N']
      [Module R N'], (N ≃ₗ[R] N') → motive N → motive N')
    (scalars : motive (ULift.{max x v} R))
    (tensorProduct : ∀ {N N' : Type (max x u v)} [AddCommMonoid N] [Module R N] [AddCommMonoid N']
      [Module R N'], motive N → motive N' → motive (N ⊗[R] N'))
    {ι : Type x} [Finite ι] {M : ι → Type v} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    (h : ∀ i, motive (ULift.{max x u} (M i))) : motive (⨂[R] i, M i) := by
  -- For families indexed by `Fin n`, split off the last factor.
  have key (n : ℕ) : ∀ (N : Fin n → Type (max x u v)) [∀ i, AddCommMonoid (N i)]
      [∀ i, Module R (N i)], (∀ i, motive (N i)) → motive (⨂[R] i, N i) := by
    induction n with
    | zero => exact fun N _ _ _ ↦ congr (ULift.moduleEquiv.trans (isEmptyEquiv _).symm) scalars
    | succ n ih =>
      exact fun N _ _ hN ↦
        congr (finSnocEquiv R N) (tensorProduct (ih _ fun i ↦ hN i.castSucc) (hN _))
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  exact congr ((PiTensorProduct.congr fun j ↦ ULift.moduleEquiv).trans (reindex R M e).symm)
    (key n (fun j ↦ ULift (M (e.symm j))) fun j ↦ h (e.symm j))

end PiTensorProduct
