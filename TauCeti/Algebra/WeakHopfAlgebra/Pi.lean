/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Pi
public import TauCeti.Algebra.WeakHopfAlgebra.Basic
public import TauCeti.RingTheory.TensorProduct.Pi

/-!
# Finite products of weak Hopf algebras

A finite product `Π i, A i` of weak bialgebras, with the pointwise algebra structure and Mathlib's
product coalgebra structure `Δ(single i a) = (single i ⊗ single i) (Δ a)`, is a weak bialgebra.
Its counital maps are computed componentwise. If every `A i` is a weak Hopf algebra, then so is
the product, with the antipode applied componentwise.

Taking every factor to be the Hopf algebra `R` gives the algebra `n → R` of functions on a finite
type. It is the algebra of the discrete groupoid with object set `n`, whose only morphisms are
identities: its unit is the sum of the identities and `Δ(1) = ∑ i, eᵢ ⊗ eᵢ`, which differs from
`1 ⊗ 1` as soon as `n` has two elements (`Pi.comul_one_ne_one`). So for such `n` this
comultiplication does not make `n → R` a bialgebra. Both counital maps and the antipode of
`n → R` are the identity.

## Main results

* `TauCeti.WeakBialgebra.instPi`, `TauCeti.WeakHopfAlgebra.instPi`: the weak bialgebra and weak
  Hopf algebra structures on a finite product.
* `TauCeti.WeakBialgebra.targetCounit_pi_apply`, `TauCeti.WeakBialgebra.sourceCounit_pi_apply`,
  `TauCeti.WeakHopfAlgebra.antipode_pi_apply`: the counital maps and the antipode of a finite
  product are computed componentwise.
* `TauCeti.WeakBialgebra.targetCounit_fun`, `TauCeti.WeakBialgebra.sourceCounit_fun`,
  `TauCeti.WeakHopfAlgebra.antipode_fun_apply`: both counital maps and the antipode of `n → R`
  are the identity.

## Implementation notes

Instance search does not find the distributivity laws of the triple tensor power of `Π i, A i`,
so the proofs computing products there first record its semiring structure as a local instance.

## References

* [G. Böhm, F. Nill and K. Szlachányi, *Weak Hopf algebras I: Integral theory and
  C*-structure*, J. Algebra 221 (1999), §2]
-/

public section

open Coalgebra TensorProduct

namespace TauCeti

variable {R ι : Type*} [CommSemiring R] [DecidableEq ι] {A : ι → Type*}
  [Π i, Semiring (A i)]

namespace WeakBialgebra

section Algebra

variable [Π i, Algebra R (A i)]

/-- The `j`-th part of the triple product `(Δ(1) ⊗ 1)(1 ⊗ Δ(1))`, for one summand of `Δ(1)`. -/
private theorem assoc_map_single_tmul_one_mul (i j : ι) (u : A i ⊗[R] A i)
    (v : A j ⊗[R] A j) :
    TensorProduct.assoc R _ _ _
        (map (LinearMap.single R A i) (LinearMap.single R A i) u ⊗ₜ (1 : Π i, A i)) *
        ((1 : Π i, A i) ⊗ₜ map (LinearMap.single R A j) (LinearMap.single R A j) v) =
      map (LinearMap.single R A j) (map (LinearMap.single R A j) (LinearMap.single R A j))
        (TensorProduct.assoc R _ _ _ (map (LinearMap.proj j) (LinearMap.proj j)
          (map (LinearMap.single R A i) (LinearMap.single R A i) u) ⊗ₜ (1 : A j)) *
          ((1 : A j) ⊗ₜ v)) := by
  let _ : Semiring ((Π i, A i) ⊗[R] ((Π i, A i) ⊗[R] (Π i, A i))) := inferInstance
  induction u using TensorProduct.inductionOn with
  | add u u' hu hu' => simp only [map_add, add_tmul, add_mul, hu, hu']
  | tmul a b =>
    induction v using TensorProduct.inductionOn with
    | add v v' hv hv' => simp only [map_add, tmul_add, mul_add, hv, hv']
    | tmul c d =>
      rcases eq_or_ne j i with rfl | h
      · simp [← Pi.single_mul_right]
      · simp [← Pi.single_mul_right, Pi.single_eq_of_ne h]

/-- The `j`-th part of the triple product `(1 ⊗ Δ(1))(Δ(1) ⊗ 1)`, for one summand of `Δ(1)`. -/
private theorem one_tmul_map_single_mul_assoc (i j : ι) (u : A i ⊗[R] A i)
    (v : A j ⊗[R] A j) :
    ((1 : Π i, A i) ⊗ₜ map (LinearMap.single R A j) (LinearMap.single R A j) v) *
        TensorProduct.assoc R _ _ _
          (map (LinearMap.single R A i) (LinearMap.single R A i) u ⊗ₜ (1 : Π i, A i)) =
      map (LinearMap.single R A j) (map (LinearMap.single R A j) (LinearMap.single R A j))
        (((1 : A j) ⊗ₜ v) * TensorProduct.assoc R _ _ _ (map (LinearMap.proj j) (LinearMap.proj j)
          (map (LinearMap.single R A i) (LinearMap.single R A i) u) ⊗ₜ (1 : A j))) := by
  let _ : Semiring ((Π i, A i) ⊗[R] ((Π i, A i) ⊗[R] (Π i, A i))) := inferInstance
  induction u using TensorProduct.inductionOn with
  | add u u' hu hu' => simp only [map_add, add_tmul, mul_add, hu, hu']
  | tmul a b =>
    induction v using TensorProduct.inductionOn with
    | add v v' hv hv' => simp only [map_add, tmul_add, add_mul, hv, hv']
    | tmul c d =>
      rcases eq_or_ne j i with rfl | h
      · simp [← Pi.single_mul_left]
      · simp [← Pi.single_mul_left, Pi.single_eq_of_ne h]

variable [Fintype ι] [Π i, CoalgebraStruct R (A i)]

/-- `(Δ(f) ⊗ 1)(1 ⊗ Δ(g))` in a finite product, computed componentwise. -/
private theorem assoc_comul_tmul_one_mul (f g : Π i, A i) :
    TensorProduct.assoc R _ _ _ (comul (R := R) f ⊗ₜ (1 : Π i, A i)) * (1 ⊗ₜ comul g) =
      ∑ j, map (LinearMap.single R A j) (map (LinearMap.single R A j) (LinearMap.single R A j))
        (TensorProduct.assoc R _ _ _ (comul (R := R) (f j) ⊗ₜ (1 : A j)) *
          (1 ⊗ₜ comul (g j))) := by
  let _ : Semiring ((Π i, A i) ⊗[R] ((Π i, A i) ⊗[R] (Π i, A i))) := inferInstance
  rw [Pi.comul_eq_sum g, tmul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Pi.comul_apply_eq_map_proj (R := R) f j, Pi.comul_eq_sum f]
  simp only [map_sum, sum_tmul, Finset.sum_mul, assoc_map_single_tmul_one_mul]

/-- `(1 ⊗ Δ(g))(Δ(f) ⊗ 1)` in a finite product, computed componentwise. -/
private theorem one_tmul_comul_mul_assoc (f g : Π i, A i) :
    (1 ⊗ₜ comul g) * TensorProduct.assoc R _ _ _ (comul (R := R) f ⊗ₜ (1 : Π i, A i)) =
      ∑ j, map (LinearMap.single R A j) (map (LinearMap.single R A j) (LinearMap.single R A j))
        ((1 ⊗ₜ comul (g j)) *
          TensorProduct.assoc R _ _ _ (comul (R := R) (f j) ⊗ₜ (1 : A j))) := by
  let _ : Semiring ((Π i, A i) ⊗[R] ((Π i, A i) ⊗[R] (Π i, A i))) := inferInstance
  rw [Pi.comul_eq_sum g, tmul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Pi.comul_apply_eq_map_proj (R := R) f j, Pi.comul_eq_sum f]
  simp only [map_sum, sum_tmul, Finset.mul_sum, one_tmul_map_single_mul_assoc]

/-- `x ↦ ε(a x)` on the `i`-th component of a finite product only sees `a i`. -/
private theorem counit_comp_mulLeft_comp_single (a : Π i, A i) (i : ι) :
    (counit ∘ₗ LinearMap.mulLeft R a) ∘ₗ LinearMap.single R A i =
      counit ∘ₗ LinearMap.mulLeft R (a i) :=
  LinearMap.ext fun x ↦ by simp [← Pi.single_mul_right]

/-- `x ↦ ε(x c)` on the `i`-th component of a finite product only sees `c i`. -/
private theorem counit_comp_mulRight_comp_single (c : Π i, A i) (i : ι) :
    (counit ∘ₗ LinearMap.mulRight R c) ∘ₗ LinearMap.single R A i =
      counit ∘ₗ LinearMap.mulRight R (c i) :=
  LinearMap.ext fun x ↦ by simp [← Pi.single_mul_left]

/-- The `j`-th component of `x₁ y₂`, where `x` and `y` are obtained from `f` by componentwise
linear maps, depends only on the `j`-th component of `f`. -/
private theorem mul'_map_comul_apply {F G : (Π i, A i) →ₗ[R] (Π i, A i)} {j : ι}
    {F' G' : A j →ₗ[R] A j} (hF : ∀ f, F f j = F' (f j)) (hG : ∀ f, G f j = G' (f j))
    (f : Π i, A i) :
    LinearMap.mul' R (Π i, A i) (map F G (comul f)) j =
      LinearMap.mul' R (A j) (map F' G' (comul (f j))) := by
  rw [Pi.comul_apply_eq_map_proj (R := R) f j]
  induction comul (R := R) f using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]
  | tmul a b => simp [hF, hG]

end Algebra

section Pi

variable [Fintype ι] [Π i, WeakBialgebra R (A i)]

/-- A finite product of weak bialgebras is a weak bialgebra. -/
instance instPi : WeakBialgebra R (Π i, A i) where
  toAlgebra := Pi.algebra _ _
  toCoalgebra := Pi.instCoalgebra
  comul_mul f g := by
    rw [Pi.comul_eq_sum (f * g), Pi.comul_eq_sum g, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Algebra.TensorProduct.mul_map_single_single, ← Pi.comul_apply_eq_map_proj, Pi.mul_apply,
      comul_mul]
  counit_mul_mul a b c := by
    simp only [Pi.counit_eq_sum, Pi.comul_eq_sum b, map_sum, map_map,
      counit_comp_mulLeft_comp_single, counit_comp_mulRight_comp_single, Pi.mul_apply,
      counit_mul_mul]
  counit_mul_mul_swap a b c := by
    simp only [Pi.counit_eq_sum, Pi.comul_eq_sum b, map_sum, map_map,
      counit_comp_mulLeft_comp_single, counit_comp_mulRight_comp_single, Pi.mul_apply,
      counit_mul_mul_swap]
  lTensor_comul_comul_one := by
    simp only [Pi.lTensor_comul_comul_eq_sum, assoc_comul_tmul_one_mul, Pi.one_apply,
      lTensor_comul_comul_one]
  lTensor_comul_comul_one_swap := by
    simp only [Pi.lTensor_comul_comul_eq_sum, one_tmul_comul_mul_assoc, Pi.one_apply,
      lTensor_comul_comul_one_swap]

/-- The target counital map of a finite product of weak bialgebras is computed componentwise. -/
@[simp]
theorem targetCounit_pi_apply (f : Π i, A i) (j : ι) :
    targetCounit R f j = targetCounit R (f j) := by
  have : targetCounit R f = ∑ i, Pi.single i (targetCounit R (f i)) := by
    simp only [targetCounit_apply, Pi.comul_eq_sum (1 : Π i, A i), Finset.sum_mul, map_sum,
      Algebra.TensorProduct.map_single_single_mul, TensorProduct.map_tmul, LinearMap.proj_apply,
      Pi.one_apply, Pi.lift_lsmul_counit_map_single]
  rw [this, Finset.univ_sum_single]

/-- The source counital map of a finite product of weak bialgebras is computed componentwise. -/
@[simp]
theorem sourceCounit_pi_apply (f : Π i, A i) (j : ι) :
    sourceCounit R f j = sourceCounit R (f j) := by
  have : sourceCounit R f = ∑ i, Pi.single i (sourceCounit R (f i)) := by
    simp only [sourceCounit_apply, Pi.comul_eq_sum (1 : Π i, A i), Finset.mul_sum, map_sum,
      Algebra.TensorProduct.mul_map_single_single, TensorProduct.map_tmul, LinearMap.proj_apply,
      Pi.one_apply, Pi.rid_lTensor_counit_map_single]
  rw [this, Finset.univ_sum_single]

end Pi

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- On the functions `n → R` on a finite type, the target counital map is the identity. -/
@[simp]
theorem targetCounit_fun (f : n → R) : targetCounit R f = f := by
  ext k
  simp [targetCounit_eq_of_comul_one (R := R) (A := R) Bialgebra.comul_one]

/-- On the functions `n → R` on a finite type, the source counital map is the identity. -/
@[simp]
theorem sourceCounit_fun (f : n → R) : sourceCounit R f = f := by
  ext k
  simp [sourceCounit_eq_of_comul_one (R := R) (A := R) Bialgebra.comul_one]

end WeakBialgebra

namespace WeakHopfAlgebra

open WeakBialgebra

section Pi

variable [Fintype ι] [Π i, WeakHopfAlgebra R (A i)]

/-- A finite product of weak Hopf algebras is a weak Hopf algebra, with the antipode applied
componentwise. -/
instance instPi : WeakHopfAlgebra R (Π i, A i) where
  antipode := LinearMap.piMap fun i ↦ antipode R
  mul_antipode_lTensor_comul := LinearMap.ext fun f ↦ funext fun j ↦ by
    rw [targetCounit_pi_apply, ← mul_antipode_lTensor_comul_apply, LinearMap.comp_apply,
      LinearMap.comp_apply, LinearMap.lTensor_def, LinearMap.lTensor_def]
    exact mul'_map_comul_apply (fun _ ↦ rfl) (fun _ ↦ rfl) f
  mul_antipode_rTensor_comul := LinearMap.ext fun f ↦ funext fun j ↦ by
    rw [sourceCounit_pi_apply, ← mul_antipode_rTensor_comul_apply, LinearMap.comp_apply,
      LinearMap.comp_apply, LinearMap.rTensor_def, LinearMap.rTensor_def]
    exact mul'_map_comul_apply (fun _ ↦ rfl) (fun _ ↦ rfl) f
  antipode_mul_mul_antipode := LinearMap.ext fun f ↦ funext fun j ↦ by
    have h (g : Π i, A i) : (LinearMap.mul' R (Π i, A i) ∘ₗ
        (LinearMap.piMap fun i ↦ antipode R).rTensor _ ∘ₗ comul) g j =
        (LinearMap.mul' R (A j) ∘ₗ (antipode R).rTensor (A j) ∘ₗ comul) (g j) := by
      simp only [LinearMap.comp_apply, LinearMap.rTensor_def]
      exact mul'_map_comul_apply (fun _ ↦ rfl) (fun _ ↦ rfl) g
    rw [LinearMap.comp_apply, LinearMap.comp_apply, mul'_map_comul_apply h (fun _ ↦ rfl) f]
    exact antipode_mul_mul_antipode_apply (f j)

/-- The antipode of a finite product of weak Hopf algebras is computed componentwise. -/
@[simp]
theorem antipode_pi_apply (f : Π i, A i) (j : ι) : antipode R f j = antipode R (f j) :=
  rfl

end Pi

/-- The antipode of the functions `n → R` on a finite type is the identity. -/
@[simp]
theorem antipode_fun_apply {n : Type*} [Fintype n] [DecidableEq n] (f : n → R) :
    antipode R f = f := by
  ext j
  simp

end WeakHopfAlgebra

end TauCeti
