/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.Topology.Constructions
import TauCeti.LinearAlgebra.Determinant.Trivialization
import TauCeti.LinearAlgebra.LinearEquiv.Basic

/-!
# Integer tensor powers of a free module of rank one

Let `L` be a module over a commutative ring `R` which is free of rank one, and let `j` be an
integer. For `j ≥ 0` the tensor power `L^{⊗j}` is again free of rank one, and for `j < 0` one puts
`L^{⊗j} = (L^∨)^{⊗(-j)}`. This file constructs all these modules at once, in a form in which the
multiplication `L^{⊗i} ⊗ L^{⊗j} ≃ L^{⊗(i + j)}` for integers `i`, `j` of any sign needs no case
distinction.

An element of `L^{⊗j}` is described by its coordinates in all trivializations `e : R ≃ₗ[R] L` of
`L`, that is, with respect to all bases of `L`. If the basis vector is multiplied by a unit `u`, the
coordinate is multiplied by `u ^ (-j)`. So `tensorZPow R L j` is defined as the module of functions
`f` on the set of trivializations with

```text
f (u • e) = u ^ (-j) * f e        for all u : Rˣ.
```

In this description the product of `f ∈ L^{⊗i}` and `g ∈ L^{⊗j}` is the pointwise product, a
vector `x ∈ L` is the function `e ↦ e⁻¹ x`, and a functional `φ ∈ L^∨` is the function
`e ↦ φ (e 1)`. A trivialization `e` of `L` induces the trivialization
`tensorZPow.trivialization e j : R ≃ₗ[R] tensorZPow R L j`, whose inverse is evaluation at `e`; its
value at `1` is the basis vector `(e 1)^{⊗j}`.

The definition makes sense for every module `L`. If `L` has no trivialization, then `tensorZPow`
is the zero module in every weight. The multiplication and the duality between the weights `j` and
`-j` are then still equivalences, but the results identifying the weights `0`, `1` and `-1` with
`R`, `L` and `L^∨` assume that `L` has a trivialization.
`TauCeti/LinearAlgebra/TensorPower/ZPow/TensorPower.lean` identifies `tensorZPow R L h` and
`tensorZPow R L (-h)`, for a natural number `h`, with the `h`-th tensor powers of `L` and of its
dual.

## Main definitions

* `TauCeti.tensorZPow R L j`: the integer tensor power `L^{⊗j}`.
* `TauCeti.tensorZPow.trivialization e j`: the trivialization `R ≃ₗ[R] L^{⊗j}` induced by a
  trivialization `e` of `L`.
* `TauCeti.tensorZPow.zeroEquiv`, `TauCeti.tensorZPow.oneEquiv`,
  `TauCeti.tensorZPow.negOneEquiv`: the identifications of `L^{⊗0}`, `L^{⊗1}` and `L^{⊗(-1)}` with
  `R`, `L` and the dual of `L`.
* `TauCeti.tensorZPow.mul`, `TauCeti.tensorZPow.mulEquiv`: the multiplication
  `L^{⊗i} ⊗ L^{⊗j} ≃ L^{⊗(i + j)}`.
* `TauCeti.tensorZPow.dualEquiv`: the identification of `L^{⊗(-j)}` with the dual of `L^{⊗j}`.
* `TauCeti.tensorZPow.homEquiv`: for `i + j = k`, the identification of `L^{⊗i}` with the module of
  linear maps `L^{⊗j} → L^{⊗k}`, given by the multiplication.
* `TauCeti.tensorZPow.congr`: functoriality in linear equivalences `L ≃ L'`, and
  `TauCeti.tensorZPow.congrAut`, the induced action of the automorphisms of `L`.

## Main results

* `TauCeti.tensorZPow.ext`, `TauCeti.tensorZPow.ext_of_apply_eq`: an element of `L^{⊗j}` is
  determined by its coordinates, and already by the one in a single trivialization.
* `TauCeti.tensorZPow.trivialization_smul`: the trivialization of `L^{⊗j}` induced by `u • e` is
  `u ^ j` times the one induced by `e`.
* `TauCeti.tensorZPow.natCard_eq`: `L^{⊗j}` has as many elements as `R`, if `L` has a
  trivialization.
* `TauCeti.tensorZPow.mul_trivialization`: the trivializations are multiplicative in the weight.
* `TauCeti.tensorZPow.dualEquiv_trivialization`: the basis vectors of `L^{⊗(-j)}` and `L^{⊗j}`
  induced by `e` are dual to each other.
* `TauCeti.tensorZPow.congr_eq_zpow_smul`, `TauCeti.tensorZPow.congr_eq_det_zpow_smul`:
  multiplication by a unit `u` on `L` induces multiplication by `u ^ j` on `L^{⊗j}`, and every
  automorphism `φ` of `L` induces multiplication by `(det φ) ^ j`.
* `TauCeti.tensorZPow.apply_val_congr_apply`: in a trivialization of `L`, an automorphism `φ` acts
  on `L^{⊗j}` as `φ ^ j` acts on `L`.

## References

* N. Bourbaki, *Commutative Algebra*, Chapter II, §5.4, for the group of invertible modules, in
  which `L^{⊗j}` represents the `j`-th power.
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti

variable (R L : Type*) [CommRing R] [AddCommGroup L] [Module R L]

/-- **The integer tensor power `L^{⊗j}`** of a free module `L` of rank one, for `j : ℤ`: the module
of functions `f` on the trivializations `e : R ≃ₗ[R] L` such that `f (u • e) = u ^ (-j) * f e` for
every unit `u` of `R`. The value `f e` is the coordinate of `f` with respect to the basis vector
`(e 1)^{⊗j}`. If `L` has no trivialization this is the zero module. -/
def tensorZPow (j : ℤ) : Submodule R ((R ≃ₗ[R] L) → R) where
  carrier := {f | ∀ (u : Rˣ) (e : R ≃ₗ[R] L), f (u • e) = ((u ^ (-j) : Rˣ) : R) * f e}
  add_mem' hf hg u e := by simp only [Pi.add_apply, hf u e, hg u e, mul_add]
  zero_mem' u e := by simp
  smul_mem' r f hf u e := by simp only [Pi.smul_apply, hf u e, smul_eq_mul, mul_left_comm]

variable {R L}

theorem mem_tensorZPow_iff {j : ℤ} {f : (R ≃ₗ[R] L) → R} :
    f ∈ tensorZPow R L j ↔
      ∀ (u : Rˣ) (e : R ≃ₗ[R] L), f (u • e) = ((u ^ (-j) : Rˣ) : R) * f e :=
  Iff.rfl

namespace tensorZPow

variable {i j : ℤ}

/-- Multiplying the trivialization by a unit `u` multiplies the coordinate of an element of
`L^{⊗j}` by `u ^ (-j)`. -/
@[simp]
theorem val_apply_smul (f : tensorZPow R L j) (u : Rˣ) (e : R ≃ₗ[R] L) :
    f.val (u • e) = ((u ^ (-j) : Rˣ) : R) * f.val e :=
  f.property u e

/-- Two elements of `L^{⊗j}` with the same coordinates in all trivializations of `L` are equal. One
trivialization is enough: see `TauCeti.tensorZPow.ext_of_apply_eq`. -/
@[ext]
protected theorem ext {f g : tensorZPow R L j} (h : ∀ e, f.val e = g.val e) : f = g :=
  Subtype.ext (funext h)

/-- **An element of `L^{⊗j}` is determined by its coordinate in one trivialization of `L`.** -/
theorem ext_of_apply_eq {f g : tensorZPow R L j} (e : R ≃ₗ[R] L) (h : f.val e = g.val e) :
    f = g := by
  ext e'
  rw [← LinearEquiv.det_trans_symm_smul e e', val_apply_smul, val_apply_smul, h]

/-- If `L` has no trivialization, then `L^{⊗j}` is the zero module. -/
instance [IsEmpty (R ≃ₗ[R] L)] : Subsingleton (tensorZPow R L j) :=
  ⟨fun _ _ ↦ tensorZPow.ext isEmptyElim⟩

/-- **`L^{⊗j}` is discrete** when the base ring is, in the topology of pointwise convergence of the
coordinates. -/
instance [TopologicalSpace R] [DiscreteTopology R] : DiscreteTopology (tensorZPow R L j) := by
  cases isEmpty_or_nonempty (R ≃ₗ[R] L) with
  | inl h => exact inferInstance
  | inr h =>
    obtain ⟨e⟩ := h
    -- the coordinate in one trivialization is continuous and injective
    exact .of_continuous_injective (f := fun x : tensorZPow R L j ↦ x.val e)
      ((continuous_apply e).comp continuous_subtypeVal) fun _ _ ↦ ext_of_apply_eq e

/-! ### Trivializations -/

/-- **The trivialization of `L^{⊗j}` induced by a trivialization `e` of `L`**: it sends `r` to
`r • (e 1)^{⊗j}`, the element whose coordinate with respect to `e` is `r`. Its inverse is
evaluation at `e`. -/
def trivialization (e : R ≃ₗ[R] L) (j : ℤ) : R ≃ₗ[R] tensorZPow R L j where
  toFun r := ⟨fun e' ↦ ((LinearEquiv.det (e'.trans e.symm) ^ (-j) : Rˣ) : R) * r, fun u e' ↦ by
    simp only [LinearEquiv.det_smul_trans_symm, mul_zpow, Units.val_mul, mul_assoc]⟩
  map_add' r s := tensorZPow.ext fun e' ↦ mul_add _ r s
  map_smul' r s := tensorZPow.ext fun e' ↦ mul_left_comm _ r s
  invFun f := f.val e
  left_inv r := by simp
  right_inv f := by
    ext e'
    conv_rhs => rw [← LinearEquiv.det_trans_symm_smul e e', val_apply_smul]

/-- The inverse of the trivialization of `L^{⊗j}` induced by `e` is evaluation at `e`. -/
@[simp]
theorem trivialization_symm_apply (e : R ≃ₗ[R] L) (f : tensorZPow R L j) :
    (trivialization e j).symm f = f.val e :=
  (rfl)

/-- An element `f` of `L^{⊗j}` is its coordinate `f e` times the basis vector `(e 1)^{⊗j}`. -/
@[simp]
theorem trivialization_val (e : R ≃ₗ[R] L) (f : tensorZPow R L j) :
    trivialization e j (f.val e) = f :=
  (trivialization e j).apply_symm_apply f

/-- The coordinate of `r • (e 1)^{⊗j}` with respect to a trivialization `e'` is `u ^ (-j) * r`,
where `u` is the unit with `e' = u • e` (`LinearEquiv.det_trans_symm_smul`). -/
@[simp]
theorem val_trivialization_apply (e e' : R ≃ₗ[R] L) (r : R) :
    (trivialization e j r).val e' =
      ((LinearEquiv.det (e'.trans e.symm) ^ (-j) : Rˣ) : R) * r :=
  (rfl)

/-- The coordinate of `r • (e 1)^{⊗j}` with respect to `e` is `r`. -/
theorem val_trivialization_apply_self (e : R ≃ₗ[R] L) (r : R) : (trivialization e j r).val e = r :=
  (trivialization e j).symm_apply_apply r

/-- An element of `L^{⊗j}` with coordinate `r` with respect to `e` is `r • (e 1)^{⊗j}`. -/
theorem eq_trivialization_iff {e : R ≃ₗ[R] L} {f : tensorZPow R L j} {r : R} :
    f = trivialization e j r ↔ f.val e = r := by
  rw [← LinearEquiv.symm_apply_eq, trivialization_symm_apply]

/-- **Change of trivialization**: the trivialization of `L^{⊗j}` induced by `u • e` is `u ^ j`
times the one induced by `e`. -/
theorem trivialization_smul (u : Rˣ) (e : R ≃ₗ[R] L) (j : ℤ) :
    trivialization (u • e) j = u ^ j • trivialization e j := by
  ext1 r
  refine (eq_trivialization_iff.2 ?_).symm
  rw [val_apply_smul, LinearEquiv.smul_apply, Submodule.coe_smul, Pi.smul_apply,
    val_trivialization_apply_self, smul_eq_mul, zpow_neg, Units.inv_mul_cancel_left]

/-- **Dependence on the trivialization**: the map `L^{⊗j} → L`, `f ↦ e (f e)`, which sends
`r • (e 1)^{⊗j}` to `r • e 1`, is multiplied by `u ^ (1 - j)` when `e` is multiplied by `u`. -/
theorem units_smul_apply_val (u : Rˣ) (e : R ≃ₗ[R] L) (f : tensorZPow R L j) :
    (u • e) (f.val (u • e)) = u ^ (1 - j) • e (f.val e) := by
  rw [LinearEquiv.smul_apply, val_apply_smul, sub_eq_add_neg, zpow_add, zpow_one, mul_smul,
    Units.smul_def u, Units.smul_def (u ^ (-j)), ← smul_eq_mul, map_smul]

/-- **`L^{⊗j}` is finite** when the base ring is. -/
instance [Finite R] : Finite (tensorZPow R L j) := by
  cases isEmpty_or_nonempty (R ≃ₗ[R] L) with
  | inl h => exact inferInstance
  | inr h =>
    obtain ⟨e⟩ := h
    exact .of_equiv R (trivialization e j).toEquiv

/-- **`L^{⊗j}` is a cyclic group** when the base ring is, for example when it is `ℤ/n`. -/
instance [IsAddCyclic R] : IsAddCyclic (tensorZPow R L j) := by
  cases isEmpty_or_nonempty (R ≃ₗ[R] L) with
  | inl h => exact inferInstance
  | inr h =>
    obtain ⟨e⟩ := h
    exact isAddCyclic_of_surjective (trivialization e j) (trivialization e j).surjective

variable (R L j) in
/-- **`L^{⊗j}` has as many elements as the base ring**, if `L` has a trivialization. -/
theorem natCard_eq [Nonempty (R ≃ₗ[R] L)] : Nat.card (tensorZPow R L j) = Nat.card R :=
  Nat.card_congr (trivialization (Classical.arbitrary _) j).symm.toEquiv

/-! ### Weights zero, one and minus one -/

section Weight

variable (R L) in
/-- **`L^{⊗0}` is the base ring**: `r : R` is the element with coordinate `r` in every
trivialization. -/
def zeroEquiv [Nonempty (R ≃ₗ[R] L)] : R ≃ₗ[R] tensorZPow R L 0 :=
  trivialization (Classical.arbitrary _) 0

/-- The coordinate of `r : R = L^{⊗0}` in every trivialization is `r`. -/
@[simp]
theorem val_zeroEquiv_apply [Nonempty (R ≃ₗ[R] L)] (r : R) (e : R ≃ₗ[R] L) :
    (zeroEquiv R L r).val e = r := by
  simp [zeroEquiv]

/-- The scalar corresponding to `f ∈ L^{⊗0}` is its coordinate `f e` in any trivialization `e`. -/
theorem zeroEquiv_symm_apply [Nonempty (R ≃ₗ[R] L)] (f : tensorZPow R L 0) (e : R ≃ₗ[R] L) :
    (zeroEquiv R L).symm f = f.val e := by
  rw [LinearEquiv.symm_apply_eq]
  exact ext_of_apply_eq e (by simp)

/-- **In weight zero every trivialization is the canonical one.** -/
theorem trivialization_zero [Nonempty (R ≃ₗ[R] L)] (e : R ≃ₗ[R] L) :
    trivialization e 0 = zeroEquiv R L :=
  LinearEquiv.ext fun r ↦ (eq_trivialization_iff.2 (val_zeroEquiv_apply r e)).symm

variable (R L) in
/-- **`L^{⊗1}` is `L`**: the vector `x` is the element with coordinate `e⁻¹ x` in the
trivialization `e`. -/
def oneEquiv [Nonempty (R ≃ₗ[R] L)] : L ≃ₗ[R] tensorZPow R L 1 :=
  .ofBijective
    { toFun x := ⟨fun e ↦ e.symm x, fun u e ↦ by simp⟩
      map_add' x y := tensorZPow.ext fun e ↦ map_add e.symm x y
      map_smul' r x := tensorZPow.ext fun e ↦ map_smul e.symm r x } <| by
    obtain ⟨e⟩ := ‹Nonempty (R ≃ₗ[R] L)›
    exact ⟨fun x y h ↦ e.symm.injective (congrFun (congrArg Subtype.val h) e),
      fun f ↦ ⟨e (f.val e), ext_of_apply_eq e (e.symm_apply_apply _)⟩⟩

@[simp]
theorem val_oneEquiv_apply [Nonempty (R ≃ₗ[R] L)] (x : L) (e : R ≃ₗ[R] L) :
    (oneEquiv R L x).val e = e.symm x :=
  (rfl)

/-- The vector of `L` corresponding to `f ∈ L^{⊗1}` is `e (f e)`, for every trivialization `e`. -/
theorem oneEquiv_symm_apply [Nonempty (R ≃ₗ[R] L)] (f : tensorZPow R L 1) (e : R ≃ₗ[R] L) :
    (oneEquiv R L).symm f = e (f.val e) := by
  rw [LinearEquiv.symm_apply_eq]
  exact ext_of_apply_eq e (by simp)

/-- **In weight one the trivialization induced by `e` is `e` itself.** -/
theorem trivialization_one [Nonempty (R ≃ₗ[R] L)] (e : R ≃ₗ[R] L) :
    trivialization e 1 = e.trans (oneEquiv R L) :=
  LinearEquiv.ext fun r ↦ (eq_trivialization_iff.2 (by simp)).symm

variable (R L) in
/-- **`L^{⊗(-1)}` is the dual of `L`**: the functional `φ` is the element with coordinate `φ (e 1)`
in the trivialization `e`. -/
def negOneEquiv [Nonempty (R ≃ₗ[R] L)] : Module.Dual R L ≃ₗ[R] tensorZPow R L (-1) :=
  .ofBijective
    ({ toFun φ := ⟨fun e ↦ φ (e 1), fun u e ↦ by simp⟩
       map_add' φ ψ := rfl
       map_smul' r φ := rfl } : Module.Dual R L →ₗ[R] tensorZPow R L (-1)) <| by
    obtain ⟨e⟩ := ‹Nonempty (R ≃ₗ[R] L)›
    refine ⟨fun φ ψ h ↦ ?_, fun f ↦ ⟨f.val e • e.symm.toLinearMap, ext_of_apply_eq e (by simp)⟩⟩
    have h1 : φ ∘ₗ e.toLinearMap = ψ ∘ₗ e.toLinearMap :=
      LinearMap.ext_ring (congrFun (congrArg Subtype.val h) e)
    exact LinearMap.ext fun x ↦ by simpa using LinearMap.congr_fun h1 (e.symm x)

@[simp]
theorem val_negOneEquiv_apply [Nonempty (R ≃ₗ[R] L)] (φ : Module.Dual R L) (e : R ≃ₗ[R] L) :
    (negOneEquiv R L φ).val e = φ (e 1) :=
  (rfl)

/-- The functional corresponding to `f ∈ L^{⊗(-1)}` is `x ↦ f e * e⁻¹ x`, for every trivialization
`e`. -/
theorem negOneEquiv_symm_apply [Nonempty (R ≃ₗ[R] L)] (f : tensorZPow R L (-1))
    (e : R ≃ₗ[R] L) (x : L) : (negOneEquiv R L).symm f x = f.val e * e.symm x := by
  obtain ⟨φ, rfl⟩ := (negOneEquiv R L).surjective f
  have hx : e.symm x • e 1 = x := by simpa using e.symm.apply_smul_symm_one x
  rw [LinearEquiv.symm_apply_apply, val_negOneEquiv_apply, mul_comm, ← smul_eq_mul, ← map_smul, hx]

/-- **In weight minus one the trivialization induced by `e` sends `1` to the dual basis vector**
`e⁻¹ : L → R` of `e 1`. -/
theorem trivialization_neg_one_apply_one [Nonempty (R ≃ₗ[R] L)] (e : R ≃ₗ[R] L) :
    trivialization e (-1) 1 = negOneEquiv R L e.symm.toLinearMap :=
  (eq_trivialization_iff.2 (by simp)).symm

end Weight

/-! ### Multiplication -/

variable (R L i j) in
/-- **The multiplication `L^{⊗i} × L^{⊗j} → L^{⊗(i + j)}`**, for integers `i`, `j` of any sign: the
product of the coordinates in every trivialization. -/
def mul : tensorZPow R L i →ₗ[R] tensorZPow R L j →ₗ[R] tensorZPow R L (i + j) :=
  LinearMap.mk₂ R
    (fun f g ↦ ⟨f.val * g.val, fun u e ↦ by
      rw [Pi.mul_apply, Pi.mul_apply, val_apply_smul, val_apply_smul, neg_add, zpow_add,
        Units.val_mul, mul_mul_mul_comm]⟩)
    (fun _ _ _ ↦ Subtype.ext (add_mul _ _ _)) (fun _ _ _ ↦ Subtype.ext (smul_mul_assoc _ _ _))
    (fun _ _ _ ↦ Subtype.ext (mul_add _ _ _)) (fun _ _ _ ↦ Subtype.ext (mul_smul_comm _ _ _))

@[simp]
theorem val_mul_apply (f : tensorZPow R L i) (g : tensorZPow R L j) (e : R ≃ₗ[R] L) :
    (mul R L i j f g).val e = f.val e * g.val e :=
  (rfl)

/-- **The trivializations induced by `e` are multiplicative in the weight**:
`(r • (e 1)^{⊗i}) * (s • (e 1)^{⊗j}) = (r * s) • (e 1)^{⊗(i + j)}`. -/
@[simp]
theorem mul_trivialization (e : R ≃ₗ[R] L) (r s : R) :
    mul R L i j (trivialization e i r) (trivialization e j s) = trivialization e (i + j) (r * s) :=
  eq_trivialization_iff.2 (by simp)

variable (R L i j) in
/-- **The equivalence `L^{⊗i} ⊗ L^{⊗j} ≃ L^{⊗(i + j)}`** given by the multiplication, for integers
`i`, `j` of any sign. -/
def mulEquiv : tensorZPow R L i ⊗[R] tensorZPow R L j ≃ₗ[R] tensorZPow R L (i + j) :=
  .ofBijective (TensorProduct.lift (mul R L i j)) <| by
    cases isEmpty_or_nonempty (R ≃ₗ[R] L) with
    | inl h => exact ⟨Function.injective_of_subsingleton _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩
    | inr h =>
      obtain ⟨e⟩ := h
      have h : TensorProduct.lift (mul R L i j) =
          ((TensorProduct.congr (trivialization e i).symm (trivialization e j).symm ≪≫ₗ
            TensorProduct.lid R R) ≪≫ₗ trivialization e (i + j)).toLinearMap :=
        TensorProduct.ext' fun f g ↦ eq_trivialization_iff.2 (by simp)
      rw [h]
      exact LinearEquiv.bijective _

@[simp]
theorem mulEquiv_tmul (f : tensorZPow R L i) (g : tensorZPow R L j) :
    mulEquiv R L i j (f ⊗ₜ g) = mul R L i j f g :=
  (rfl)

/-- **Tensor coherence of the trivializations**: under `L^{⊗i} ⊗ L^{⊗j} ≃ L^{⊗(i + j)}` the tensor
product of the trivializations induced by `e` is the trivialization induced by `e`. -/
theorem tensorProductCongr_trivialization_trans_mulEquiv (e : R ≃ₗ[R] L) (i j : ℤ) :
    TensorProduct.congr (trivialization e i) (trivialization e j) ≪≫ₗ mulEquiv R L i j =
      TensorProduct.lid R R ≪≫ₗ trivialization e (i + j) :=
  LinearEquiv.toLinearMap_injective (TensorProduct.ext' fun r s ↦ by simp)

/-! ### Duality -/

variable (R L j) in
/-- **`L^{⊗(-j)}` is the dual of `L^{⊗j}`**: the pairing of `f` and `g` is `f e * g e`, for every
trivialization `e`. If `L` has no trivialization, both sides are zero. -/
def dualEquiv : tensorZPow R L (-j) ≃ₗ[R] Module.Dual R (tensorZPow R L j) :=
  open Classical in
  if h : Nonempty (R ≃ₗ[R] L) then
    (trivialization h.some (-j)).symm ≪≫ₗ (LinearMap.ringLmapEquivSelf R R R).symm ≪≫ₗ
      (trivialization h.some j).symm.dualMap
  else
    have := not_nonempty_iff.1 h
    LinearEquiv.ofSubsingleton _ _

/-- The pairing of `L^{⊗(-j)}` and `L^{⊗j}` is the product of the coordinates in any
trivialization. -/
theorem dualEquiv_apply (f : tensorZPow R L (-j)) (g : tensorZPow R L j) (e : R ≃ₗ[R] L) :
    dualEquiv R L j f g = f.val e * g.val e := by
  have hL : Nonempty (R ≃ₗ[R] L) := ⟨e⟩
  let a : R ≃ₗ[R] L := hL.some
  have h : dualEquiv R L j f g = f.val a * g.val a := by simp [dualEquiv, hL, a, mul_comm]
  rw [h, ← LinearEquiv.det_trans_symm_smul a e, val_apply_smul, val_apply_smul,
    mul_mul_mul_comm]
  simp

/-- **The trivializations of `L^{⊗(-j)}` and `L^{⊗j}` induced by `e` are dual to each other.** In
particular the basis vectors `(e 1)^{⊗(-j)}` and `(e 1)^{⊗j}` pair to `1`. -/
@[simp]
theorem dualEquiv_trivialization (e : R ≃ₗ[R] L) (r s : R) :
    dualEquiv R L j (trivialization e (-j) r) (trivialization e j s) = r * s := by
  rw [dualEquiv_apply _ _ e, val_trivialization_apply_self, val_trivialization_apply_self]

/-- In weight one the pairing of `L^{⊗(-1)}` and `L^{⊗1}` is evaluation of functionals. -/
@[simp]
theorem dualEquiv_negOneEquiv_oneEquiv [Nonempty (R ≃ₗ[R] L)] (φ : Module.Dual R L) (x : L) :
    dualEquiv R L 1 (negOneEquiv R L φ) (oneEquiv R L x) = φ x := by
  obtain ⟨e⟩ := ‹Nonempty (R ≃ₗ[R] L)›
  rw [dualEquiv_apply _ _ e, val_oneEquiv_apply, ← negOneEquiv_symm_apply,
    LinearEquiv.symm_apply_apply]

/-! ### Linear maps between tensor powers -/

variable {k : ℤ}

/-- **The linear maps `L^{⊗j} → L^{⊗k}` are the multiplications by elements of `L^{⊗i}`**, for
`i + j = k`. If `L` has no trivialization, both sides are zero. -/
def homEquiv (h : i + j = k) :
    tensorZPow R L i ≃ₗ[R] (tensorZPow R L j →ₗ[R] tensorZPow R L k) :=
  .ofBijective ((mul R L i j).compr₂
    (LinearEquiv.ofEq _ _ (congrArg (tensorZPow R L) h)).toLinearMap) <| by
    have hval (f : tensorZPow R L i) (g : tensorZPow R L j) (e : R ≃ₗ[R] L) :
        ((mul R L i j).compr₂ (LinearEquiv.ofEq _ _ (congrArg (tensorZPow R L) h)).toLinearMap
          f g).val e = f.val e * g.val e := by simp
    cases isEmpty_or_nonempty (R ≃ₗ[R] L) with
    | inl _ => exact ⟨Function.injective_of_subsingleton _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩
    | inr hL =>
      obtain ⟨e⟩ := hL
      refine ⟨fun f g hfg ↦ ext_of_apply_eq e ?_,
        fun φ ↦ ⟨trivialization e i ((φ (trivialization e j 1)).val e), ?_⟩⟩
      · have h1 := congrArg (fun φ ↦ (φ (trivialization e j 1)).val e) hfg
        simpa only [hval, val_trivialization_apply_self, mul_one] using h1
      · refine LinearMap.ext fun g ↦ ext_of_apply_eq e ?_
        obtain ⟨r, rfl⟩ := (trivialization e j).surjective g
        have hr : trivialization e j r = r • trivialization e j 1 := by
          rw [← map_smul, smul_eq_mul, mul_one]
        rw [hval, hr]
        simp [mul_comm]

/-- The coordinate of the product of `f ∈ L^{⊗i}` and `g ∈ L^{⊗j}` in `L^{⊗k}`, for `i + j = k`, is
the product of the coordinates. -/
@[simp]
theorem val_homEquiv_apply (h : i + j = k) (f : tensorZPow R L i) (g : tensorZPow R L j)
    (e : R ≃ₗ[R] L) : (homEquiv h f g).val e = f.val e * g.val e :=
  (rfl)

/-- **The trivializations induced by `e` are compatible with `homEquiv`**: for `i + j = k` the
linear map attached to `r • (e 1)^{⊗i}` sends `s • (e 1)^{⊗j}` to `(r * s) • (e 1)^{⊗k}`. -/
@[simp]
theorem homEquiv_trivialization (h : i + j = k) (e : R ≃ₗ[R] L) (r s : R) :
    homEquiv h (trivialization e i r) (trivialization e j s) = trivialization e k (r * s) :=
  eq_trivialization_iff.2 (by simp)

/-- The element of `L^{⊗i}` corresponding to a linear map `φ : L^{⊗j} → L^{⊗k}` has as coordinate
with respect to `e` the coordinate of the image of the basis vector `(e 1)^{⊗j}`. -/
@[simp]
theorem val_homEquiv_symm_apply (h : i + j = k) (φ : tensorZPow R L j →ₗ[R] tensorZPow R L k)
    (e : R ≃ₗ[R] L) : ((homEquiv h).symm φ).val e = (φ (trivialization e j 1)).val e := by
  obtain ⟨f, rfl⟩ := (homEquiv h).surjective φ
  rw [LinearEquiv.symm_apply_apply, val_homEquiv_apply, val_trivialization_apply_self, mul_one]

/-- For `k = i + j` the linear map attached to `f ∈ L^{⊗i}` is the multiplication by `f`. -/
theorem homEquiv_rfl_apply (f : tensorZPow R L i) :
    homEquiv (rfl : i + j = i + j) f = mul R L i j f :=
  LinearMap.ext fun g ↦ tensorZPow.ext fun e ↦ by simp

/-- For `k = 0` the linear map attached to `f ∈ L^{⊗(-j)}` is the pairing with `f`. -/
theorem homEquiv_neg_add_cancel_apply [Nonempty (R ≃ₗ[R] L)] (f : tensorZPow R L (-j))
    (g : tensorZPow R L j) :
    homEquiv (neg_add_cancel j) f g = zeroEquiv R L (dualEquiv R L j f g) :=
  tensorZPow.ext fun e ↦ by simp [dualEquiv_apply f g e]

/-! ### Functoriality -/

section Congr

variable {L' L'' : Type*} [AddCommGroup L'] [Module R L'] [AddCommGroup L''] [Module R L'']

/-- **Functoriality of `L^{⊗j}`** in linear equivalences `φ : L ≃ₗ[R] L'`, for every integer `j`:
the coordinate of `congr j φ f` with respect to `e'` is the coordinate of `f` with respect to
`φ⁻¹ ∘ e'`. -/
def congr (j : ℤ) (φ : L ≃ₗ[R] L') : tensorZPow R L j ≃ₗ[R] tensorZPow R L' j where
  toFun f := ⟨fun e ↦ f.val (e.trans φ.symm), fun u e ↦ by
    simp only [LinearEquiv.smul_trans, val_apply_smul]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := ⟨fun e ↦ f.val (e.trans φ), fun u e ↦ by
    simp only [LinearEquiv.smul_trans, val_apply_smul]⟩
  left_inv f := tensorZPow.ext fun e ↦ congrArg f.val (φ.trans_symm_cancel_right e)
  right_inv f := tensorZPow.ext fun e ↦ congrArg f.val (φ.symm.trans_symm_cancel_right e)

@[simp]
theorem val_congr_apply (φ : L ≃ₗ[R] L') (f : tensorZPow R L j) (e : R ≃ₗ[R] L') :
    (congr j φ f).val e = f.val (e.trans φ.symm) :=
  (rfl)

@[simp]
theorem congr_symm (φ : L ≃ₗ[R] L') : (congr j φ).symm = congr j φ.symm :=
  (rfl)

@[simp]
theorem congr_refl : congr j (LinearEquiv.refl R L) = LinearEquiv.refl R _ :=
  (rfl)

theorem congr_trans (φ : L ≃ₗ[R] L') (ψ : L' ≃ₗ[R] L'') :
    congr j (φ.trans ψ) = (congr j φ).trans (congr j ψ) :=
  (rfl)

/-- `congr j φ` carries the trivialization induced by `e` to the one induced by `φ ∘ e`. -/
@[simp]
theorem congr_trivialization (φ : L ≃ₗ[R] L') (e : R ≃ₗ[R] L) (r : R) :
    congr j φ (trivialization e j r) = trivialization (e.trans φ) j r :=
  eq_trivialization_iff.2 <| by
    rw [val_congr_apply, LinearEquiv.trans_symm_cancel_right, val_trivialization_apply_self]

/-- Functoriality is compatible with the multiplication. -/
theorem congr_mul (φ : L ≃ₗ[R] L') (f : tensorZPow R L i) (g : tensorZPow R L j) :
    congr (i + j) φ (mul R L i j f g) = mul R L' i j (congr i φ f) (congr j φ g) :=
  (rfl)

/-- Functoriality is compatible with the identification of `L^{⊗i}` with the linear maps
`L^{⊗j} → L^{⊗k}`. -/
theorem congr_homEquiv_apply {k : ℤ} (h : i + j = k) (φ : L ≃ₗ[R] L') (f : tensorZPow R L i)
    (g : tensorZPow R L j) :
    congr k φ (homEquiv h f g) = homEquiv h (congr i φ f) (congr j φ g) :=
  tensorZPow.ext fun e ↦ by simp

/-- In weight zero `congr 0 φ` is the identity of `R`. -/
@[simp]
theorem congr_zeroEquiv [Nonempty (R ≃ₗ[R] L)] [Nonempty (R ≃ₗ[R] L')] (φ : L ≃ₗ[R] L') (r : R) :
    congr 0 φ (zeroEquiv R L r) = zeroEquiv R L' r :=
  tensorZPow.ext fun e ↦ by simp

/-- In weight one `congr 1 φ` is `φ`. -/
@[simp]
theorem congr_oneEquiv [Nonempty (R ≃ₗ[R] L)] [Nonempty (R ≃ₗ[R] L')] (φ : L ≃ₗ[R] L') (x : L) :
    congr 1 φ (oneEquiv R L x) = oneEquiv R L' (φ x) :=
  tensorZPow.ext fun e ↦ by simp

/-- In weight minus one `congr (-1) φ` is composition with `φ⁻¹`. -/
@[simp]
theorem congr_negOneEquiv [Nonempty (R ≃ₗ[R] L)] [Nonempty (R ≃ₗ[R] L')] (φ : L ≃ₗ[R] L')
    (ψ : Module.Dual R L) :
    congr (-1) φ (negOneEquiv R L ψ) = negOneEquiv R L' (ψ ∘ₗ φ.symm.toLinearMap) :=
  tensorZPow.ext fun e ↦ by simp

/-- Functoriality is compatible with the pairing of `L^{⊗(-j)}` and `L^{⊗j}`. -/
@[simp]
theorem dualEquiv_congr_congr (φ : L ≃ₗ[R] L') (f : tensorZPow R L (-j)) (g : tensorZPow R L j) :
    dualEquiv R L' j (congr (-j) φ f) (congr j φ g) = dualEquiv R L j f g := by
  cases isEmpty_or_nonempty (R ≃ₗ[R] L) with
  | inl h => rw [Subsingleton.elim f 0, map_zero, map_zero, map_zero, LinearMap.zero_apply,
      LinearMap.zero_apply]
  | inr h =>
    obtain ⟨e⟩ := h
    rw [dualEquiv_apply _ _ (e.trans φ), dualEquiv_apply _ _ e, val_congr_apply, val_congr_apply,
      LinearEquiv.trans_symm_cancel_right]

/-- **An automorphism of `L` which is multiplication by a unit `u` acts on `L^{⊗j}` as
multiplication by `u ^ j`.** -/
theorem congr_eq_zpow_smul {φ : L ≃ₗ[R] L} {u : Rˣ} (h : ∀ x, φ x = u • x) (f : tensorZPow R L j) :
    congr j φ f = u ^ j • f := by
  ext e
  have he : e.trans φ.symm = u⁻¹ • e :=
    LinearEquiv.ext fun r ↦ by
      rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_eq, h, LinearEquiv.smul_apply,
        ← Units.smul_def, smul_inv_smul]
  simp [he, val_apply_smul, Units.smul_def]

/-- **An automorphism `φ` of `L` acts on `L^{⊗j}` as multiplication by `(det φ) ^ j`.** -/
theorem congr_eq_det_zpow_smul (φ : L ≃ₗ[R] L) (f : tensorZPow R L j) :
    congr j φ f = LinearEquiv.det φ ^ j • f := by
  cases isEmpty_or_nonempty (R ≃ₗ[R] L) with
  | inl h => exact Subsingleton.elim _ _
  | inr h =>
    obtain ⟨e⟩ := h
    exact congr_eq_zpow_smul (e.apply_eq_det_smul_of_equiv φ) f

/-- **In a trivialization `e` of `L`, an automorphism `φ` acts on `L^{⊗j}` as `φ ^ j` acts on `L`**:
if `f` has coordinate `r` with respect to `e`, the coordinate `r'` of `congr j φ f` satisfies
`e r' = (φ ^ j) (e r)`. -/
theorem apply_val_congr_apply (e : R ≃ₗ[R] L) (φ : L ≃ₗ[R] L) (f : tensorZPow R L j) :
    e ((congr j φ f).val e) = (φ ^ j) (e (f.val e)) := by
  rw [congr_eq_det_zpow_smul, e.apply_eq_det_smul_of_equiv (φ ^ j), map_zpow]
  simp [Units.smul_def, -smul_eq_mul]

variable (R L j) in
/-- The action of the automorphisms of `L` on `L^{⊗j}`. -/
def congrAut : (L ≃ₗ[R] L) →* (tensorZPow R L j ≃ₗ[R] tensorZPow R L j) where
  toFun := congr j
  map_one' := congr_refl
  map_mul' φ ψ := congr_trans ψ φ

@[simp]
theorem congrAut_apply (φ : L ≃ₗ[R] L) : congrAut R L j φ = congr j φ :=
  (rfl)

end Congr

end tensorZPow

end TauCeti
