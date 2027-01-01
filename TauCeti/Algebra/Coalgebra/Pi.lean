/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.RingTheory.Coalgebra.Hom
public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.RingTheory.TensorProduct.Pi
import TauCeti.LinearAlgebra.Pi.Range

/-!
# Comultiplication and counit of a finite product of coalgebras

Mathlib's coalgebra structure on a finite product `Π i, A i` is defined on the elements
`Pi.single i a`. This file records its comultiplication and counit on an arbitrary element, as
sums over the index type: `Δ f = ∑ i, (single i ⊗ single i) (Δ (f i))` and
`ε f = ∑ i, ε (f i)`. It also computes the comultiplication of a component, the iterated
comultiplication, and the counit contractions `ε(a₁) a₂` and `a₁ ε(a₂)` componentwise. When
every `A i` is moreover an algebra, it computes componentwise the products in
`(Π i, A i)^{⊗ 3}` and the expressions `F(f₁) G(f₂)` for componentwise linear maps `F` and `G`.
Coalgebra maps out of the product correspond to families of coalgebra maps out of the factors.

For the algebra `n → R` of functions on a finite type, with indicator functions `eᵢ`, this gives
`Δ f = ∑ i, eᵢ ⊗ f i eᵢ`. Multiplication after comultiplication is then the identity, and
`Δ(1) = ∑ i, eᵢ ⊗ eᵢ` differs from `1 ⊗ 1` as soon as `n` has two elements and `R` is
nontrivial.

## Main results

* `Pi.comul_eq_sum`, `Pi.counit_eq_sum`: the comultiplication and counit of `Π i, A i`.
* `Pi.comul_apply_eq_map_proj`: `Δ (f j) = (proj j ⊗ proj j) (Δ f)`.
* `Pi.lTensor_comul_comul_eq_sum`: the iterated comultiplication of `Π i, A i`, componentwise.
* `Pi.lift_lsmul_counit_map_single`, `Pi.rid_lTensor_counit_map_single`: the counit
  contractions `ε(a₁) a₂` and `a₁ ε(a₂)` commute with `Pi.single`.
* `Pi.assoc_comul_tmul_one_mul`, `Pi.one_tmul_comul_mul_assoc`: the triple products
  `(Δ(f) ⊗ 1)(1 ⊗ Δ(g))` and `(1 ⊗ Δ(g))(Δ(f) ⊗ 1)`, componentwise.
* `Pi.counit_comp_mulLeft_comp_single`, `Pi.counit_comp_mulRight_comp_single`: the functionals
  `x ↦ ε(a x)` and `x ↦ ε(x c)` on the `i`-th component.
* `Pi.mul'_map_comul_apply`, `Pi.mul'_lTensor_piMap_comul_apply`,
  `Pi.mul'_rTensor_piMap_comul_apply`: the components of `F(f₁) G(f₂)` for componentwise
  linear maps `F` and `G`.
* `Pi.singleCoalgHom`, `Pi.coalgHomDesc`, `Pi.coalgHom_ext`: a finite product of coalgebras is
  their coproduct, with the coalgebra maps `Pi.single i` as inclusions.
* `Pi.range_coalgHomDesc`: the range of a map out of a finite product is the sum of the ranges.
* `Pi.lTensor_coalgHomDesc_injective`: a map out of a finite product stays injective after base
  change, if its base change is identified with an injective map of the same kind.
* `Pi.comul_eq_sum_single`: `Δ f = ∑ i, eᵢ ⊗ f i eᵢ` on `n → R`.
* `Pi.mul'_comp_comul`: multiplication after comultiplication is the identity on `n → R`.
* `Pi.comul_one_ne_one`: `Δ(1) ≠ 1 ⊗ 1` on `n → R` when `n` has two distinct elements and `R` is
  nontrivial.

## Implementation notes

Instance search does not find the distributivity laws of the triple tensor power of `Π i, A i`,
so the proofs computing products there first record its semiring structure as a local instance.
-/

public section

open Coalgebra TensorProduct

namespace Pi

variable {R n : Type*} [CommSemiring R] [Fintype n] [DecidableEq n]

section Product

variable {A : n → Type*} [Π i, AddCommMonoid (A i)] [Π i, Module R (A i)]
  [Π i, CoalgebraStruct R (A i)]

/-- The comultiplication of a finite product of coalgebras is
`Δ f = ∑ i, (single i ⊗ single i) (Δ (f i))`. -/
theorem comul_eq_sum (f : Π i, A i) :
    comul (R := R) f =
      ∑ i, map (LinearMap.single R A i) (LinearMap.single R A i) (comul (f i)) := by
  conv_lhs => rw [← Finset.univ_sum_single f]
  simp [map_sum]

/-- The counit of a finite product of coalgebras is `ε f = ∑ i, ε (f i)`. -/
theorem counit_eq_sum (f : Π i, A i) : counit (R := R) f = ∑ i, counit (R := R) (f i) := by
  conv_lhs => rw [← Finset.univ_sum_single f]
  simp [map_sum]

/-- The comultiplication of the `j`-th component of an element of a finite product of coalgebras is
the `j`-th component of its comultiplication: `Δ (f j) = (proj j ⊗ proj j) (Δ f)`. -/
theorem comul_apply_eq_map_proj (f : Π i, A i) (j : n) :
    comul (R := R) (f j) = map (LinearMap.proj j) (LinearMap.proj j) (comul f) :=
  congr($(comul_comp_proj (R := R) (A := A) j) f)

/-- The iterated comultiplication `(id ⊗ Δ) ∘ Δ` of a finite product of coalgebras is computed
componentwise: `(id ⊗ Δ) (Δ f) = ∑ i, (single i ⊗ single i ⊗ single i) ((id ⊗ Δ) (Δ (f i)))`. -/
theorem lTensor_comul_comul_eq_sum (f : Π i, A i) :
    comul.lTensor _ (comul (R := R) f) =
      ∑ i, map (LinearMap.single R A i) (map (LinearMap.single R A i) (LinearMap.single R A i))
        (comul.lTensor _ (comul (R := R) (f i))) := by
  rw [comul_eq_sum f, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  induction comul (R := R) (f i) using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b => simp

/-- The contraction `a₁ ⊗ a₂ ↦ ε(a₁) a₂` of a finite product of coalgebras commutes with placing
`A i ⊗ A i` in the `i`-th components. -/
theorem lift_lsmul_counit_map_single (i : n) (w : A i ⊗[R] A i) :
    TensorProduct.lift (LinearMap.lsmul R (Π i, A i) ∘ₗ counit)
        (map (LinearMap.single R A i) (LinearMap.single R A i) w) =
      Pi.single i (TensorProduct.lift (LinearMap.lsmul R (A i) ∘ₗ counit) w) := by
  induction w using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy, Pi.single_add]
  | tmul a b => simp [Pi.single_smul]

/-- The contraction `a₁ ⊗ a₂ ↦ a₁ ε(a₂)` of a finite product of coalgebras commutes with placing
`A i ⊗ A i` in the `i`-th components. -/
theorem rid_lTensor_counit_map_single (i : n) (w : A i ⊗[R] A i) :
    TensorProduct.rid R (Π i, A i) (counit.lTensor _
        (map (LinearMap.single R A i) (LinearMap.single R A i) w)) =
      Pi.single i (TensorProduct.rid R (A i) (counit.lTensor _ w)) := by
  induction w using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy, Pi.single_add]
  | tmul a b => simp [Pi.single_smul]

end Product

section CoalgHom

variable {A : n → Type*} [Π i, AddCommMonoid (A i)] [Π i, Module R (A i)]
  [Π i, CoalgebraStruct R (A i)] {D : Type*} [AddCommMonoid D] [Module R D] [CoalgebraStruct R D]

variable (R A) in
/-- The inclusion of the `i`-th factor of a finite product of coalgebras, as a coalgebra map. -/
noncomputable def singleCoalgHom (i : n) : A i →ₗc[R] Π i, A i where
  toLinearMap := LinearMap.single R A i
  counit_comp := by ext; simp
  map_comp_comul := by ext; simp

/-- The coalgebra map out of a finite product given by coalgebra maps `f i` out of the factors:
finite products are coproducts of coalgebras. -/
noncomputable def coalgHomDesc (f : ∀ i, A i →ₗc[R] D) : (Π i, A i) →ₗc[R] D where
  toLinearMap := LinearMap.lsum R A R fun i ↦ (f i).toLinearMap
  counit_comp := by
    ext i x
    simp only [LinearMap.comp_apply, LinearMap.single_apply, Pi.counit_single]
    rw [LinearMap.lsum_piSingle]
    exact CoalgHomClass.counit_comp_apply (f i) x
  map_comp_comul := by
    ext i x
    have h (j : n) : (LinearMap.lsum R A R fun i ↦ (f i).toLinearMap) ∘ₗ LinearMap.single R A j =
        (f j).toLinearMap := LinearMap.ext fun y ↦ LinearMap.lsum_piSingle ..
    simp only [LinearMap.comp_apply, LinearMap.single_apply, Pi.comul_single,
      TensorProduct.map_map, h]
    rw [LinearMap.lsum_piSingle]
    exact CoalgHomClass.map_comp_comul_apply (f i) x

/-- The map `Pi.singleCoalgHom R A i` places an element in the `i`-th component. -/
@[simp]
theorem singleCoalgHom_apply (i : n) (a : A i) : singleCoalgHom R A i a = Pi.single i a := (rfl)

/-- The map `Pi.coalgHomDesc f` sums the values of the maps `f i` on the components. -/
@[simp]
theorem coalgHomDesc_apply (f : ∀ i, A i →ₗc[R] D) (a : Π i, A i) :
    coalgHomDesc f a = ∑ i, f i (a i) :=
  (LinearMap.congr_fun (LinearMap.lsum_apply R A R fun i ↦ (f i).toLinearMap) a).trans <| by
    simp

/-- The map `Pi.coalgHomDesc f` has the value `f i a` on `Pi.single i a`. As a simp lemma it has
priority over `coalgHomDesc_apply`, which also applies to `Pi.single i a`. -/
@[simp high]
theorem coalgHomDesc_single (f : ∀ i, A i →ₗc[R] D) (i : n) (a : A i) :
    coalgHomDesc f (Pi.single i a) = f i a :=
  LinearMap.lsum_piSingle R A R (fun i ↦ (f i).toLinearMap) i a

/-- The map `Pi.coalgHomDesc f` restricts to `f i` on the `i`-th factor. -/
@[simp]
theorem coalgHomDesc_comp_singleCoalgHom (f : ∀ i, A i →ₗc[R] D) (i : n) :
    (coalgHomDesc f).comp (singleCoalgHom R A i) = f i :=
  CoalgHom.ext fun a ↦ by
    rw [CoalgHom.comp_apply, singleCoalgHom_apply, coalgHomDesc_single]

/-- The range of `Pi.coalgHomDesc f` is the sum of the ranges of the maps `f i`. -/
theorem range_coalgHomDesc (f : ∀ i, A i →ₗc[R] D) :
    LinearMap.range (coalgHomDesc f).toLinearMap = ⨆ i, LinearMap.range (f i).toLinearMap :=
  LinearMap.range_lsum R fun i ↦ (f i).toLinearMap

/-- Two coalgebra maps out of a finite product are equal if they agree on every factor. -/
@[ext]
theorem coalgHom_ext {f g : (Π i, A i) →ₗc[R] D}
    (h : ∀ i, f.comp (singleCoalgHom R A i) = g.comp (singleCoalgHom R A i)) : f = g :=
  CoalgHom.linearMapOfClass_injective <| LinearMap.pi_ext fun i a ↦ by
    simpa using DFunLike.congr_fun (h i) a

/-- Let `B` be an `R`-algebra. Suppose that, after the tensor product with `B`, the coalgebra maps
`f i` out of the factors are identified with coalgebra maps `g i` over `B`: there are equivalences
`φ i : B ⊗ A i ≃ E i` and an additive map `e : B ⊗ D → D'` with `e (b ⊗ f i x) = g i (φ i (b ⊗ x))`.
If `Pi.coalgHomDesc g` is injective, then `Pi.coalgHomDesc f` stays injective after the tensor
product with `B`. -/
theorem lTensor_coalgHomDesc_injective {B : Type*} [CommSemiring B] [Algebra R B]
    {E : n → Type*} [Π i, AddCommMonoid (E i)] [Π i, Module B (E i)]
    [Π i, CoalgebraStruct B (E i)] {D' : Type*} [AddCommMonoid D'] [Module B D']
    [CoalgebraStruct B D'] (f : ∀ i, A i →ₗc[R] D) (g : ∀ i, E i →ₗc[B] D')
    (φ : ∀ i, B ⊗[R] A i ≃ₗ[B] E i) (e : B ⊗[R] D →+ D')
    (he : ∀ i (b : B) (x : A i), e (b ⊗ₜ f i x) = g i (φ i (b ⊗ₜ x)))
    (hg : Function.Injective (coalgHomDesc g)) :
    Function.Injective ((coalgHomDesc f).toLinearMap.lTensor B) := by
  let ε := TensorProduct.piRight R B B A ≪≫ₗ LinearEquiv.piCongrRight φ
  refine .of_comp (f := e) ?_
  convert hg.comp ε.injective using 1
  ext z
  dsimp only [Function.comp_apply]
  induction z with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b x => simp [ε, tmul_sum, he]

end CoalgHom

section Algebra

variable {A : n → Type*} [Π i, Semiring (A i)] [Π i, Algebra R (A i)]
  [Π i, CoalgebraStruct R (A i)]

/-- `(Δ(f) ⊗ 1)(1 ⊗ Δ(g))` in a finite product of algebras with coalgebra structures, computed
componentwise. -/
theorem assoc_comul_tmul_one_mul (f g : Π i, A i) :
    TensorProduct.assoc R _ _ _ (comul (R := R) f ⊗ₜ (1 : Π i, A i)) * (1 ⊗ₜ comul g) =
      ∑ j, map (LinearMap.single R A j) (map (LinearMap.single R A j) (LinearMap.single R A j))
        (TensorProduct.assoc R _ _ _ (comul (R := R) (f j) ⊗ₜ (1 : A j)) *
          (1 ⊗ₜ comul (g j))) := by
  let _ : Semiring ((Π i, A i) ⊗[R] ((Π i, A i) ⊗[R] (Π i, A i))) := inferInstance
  rw [comul_eq_sum g, tmul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [comul_apply_eq_map_proj (R := R) f j, comul_eq_sum f]
  simp only [map_sum, sum_tmul, Finset.sum_mul,
    Algebra.TensorProduct.assoc_map_single_tmul_one_mul]

/-- `(1 ⊗ Δ(g))(Δ(f) ⊗ 1)` in a finite product of algebras with coalgebra structures, computed
componentwise. -/
theorem one_tmul_comul_mul_assoc (f g : Π i, A i) :
    (1 ⊗ₜ comul g) * TensorProduct.assoc R _ _ _ (comul (R := R) f ⊗ₜ (1 : Π i, A i)) =
      ∑ j, map (LinearMap.single R A j) (map (LinearMap.single R A j) (LinearMap.single R A j))
        ((1 ⊗ₜ comul (g j)) *
          TensorProduct.assoc R _ _ _ (comul (R := R) (f j) ⊗ₜ (1 : A j))) := by
  let _ : Semiring ((Π i, A i) ⊗[R] ((Π i, A i) ⊗[R] (Π i, A i))) := inferInstance
  rw [comul_eq_sum g, tmul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [comul_apply_eq_map_proj (R := R) f j, comul_eq_sum f]
  simp only [map_sum, sum_tmul, Finset.mul_sum,
    Algebra.TensorProduct.one_tmul_map_single_mul_assoc]

/-- The functional `x ↦ ε(a x)` of a finite product, restricted to the `i`-th component, only
sees `a i`. -/
theorem counit_comp_mulLeft_comp_single (a : Π i, A i) (i : n) :
    (counit ∘ₗ LinearMap.mulLeft R a) ∘ₗ LinearMap.single R A i =
      counit ∘ₗ LinearMap.mulLeft R (a i) :=
  LinearMap.ext fun x ↦ by simp [← Pi.single_mul_right]

/-- The functional `x ↦ ε(x c)` of a finite product, restricted to the `i`-th component, only
sees `c i`. -/
theorem counit_comp_mulRight_comp_single (c : Π i, A i) (i : n) :
    (counit ∘ₗ LinearMap.mulRight R c) ∘ₗ LinearMap.single R A i =
      counit ∘ₗ LinearMap.mulRight R (c i) :=
  LinearMap.ext fun x ↦ by simp [← Pi.single_mul_left]

/-- The `j`-th component of `F(f₁) G(f₂)` in a finite product, for linear maps `F` and `G` whose
`j`-th components only depend on the `j`-th component through `F'` and `G'`, is
`F'((f j)₁) G'((f j)₂)`. -/
theorem mul'_map_comul_apply {F G : (Π i, A i) →ₗ[R] (Π i, A i)} {j : n}
    {F' G' : A j →ₗ[R] A j} (hF : ∀ f, F f j = F' (f j)) (hG : ∀ f, G f j = G' (f j))
    (f : Π i, A i) :
    LinearMap.mul' R (Π i, A i) (map F G (comul f)) j =
      LinearMap.mul' R (A j) (map F' G' (comul (f j))) := by
  rw [comul_apply_eq_map_proj (R := R) f j]
  induction comul (R := R) f using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]
  | tmul a b => simp [hF, hG]

/-- The `j`-th component of `f₁ S(f₂)` in a finite product, for the componentwise linear map
`LinearMap.piMap S`, is `(f j)₁ S_j((f j)₂)`. -/
theorem mul'_lTensor_piMap_comul_apply (S : Π i, A i →ₗ[R] A i) (f : Π i, A i) (j : n) :
    LinearMap.mul' R (Π i, A i) ((LinearMap.piMap S).lTensor _ (comul f)) j =
      LinearMap.mul' R (A j) ((S j).lTensor _ (comul (f j))) := by
  rw [LinearMap.lTensor_def, LinearMap.lTensor_def]
  exact mul'_map_comul_apply (by simp) (by simp) f

/-- The `j`-th component of `S(f₁) f₂` in a finite product, for the componentwise linear map
`LinearMap.piMap S`, is `S_j((f j)₁) (f j)₂`. -/
theorem mul'_rTensor_piMap_comul_apply (S : Π i, A i →ₗ[R] A i) (f : Π i, A i) (j : n) :
    LinearMap.mul' R (Π i, A i) ((LinearMap.piMap S).rTensor _ (comul f)) j =
      LinearMap.mul' R (A j) ((S j).rTensor _ (comul (f j))) := by
  rw [LinearMap.rTensor_def, LinearMap.rTensor_def]
  exact mul'_map_comul_apply (by simp) (by simp) f

end Algebra

/-- The comultiplication of the functions `n → R` on a finite type is `Δ f = ∑ i, eᵢ ⊗ f i eᵢ`,
where `eᵢ` is the indicator function of `i`. -/
theorem comul_eq_sum_single (f : n → R) :
    comul (R := R) f = ∑ i, Pi.single i 1 ⊗ₜ Pi.single i (f i) := by
  simp [comul_eq_sum]

/-- On the functions `n → R` on a finite type, multiplication after comultiplication is the
identity. -/
theorem mul'_comp_comul : LinearMap.mul' R (n → R) ∘ₗ comul = LinearMap.id :=
  LinearMap.ext fun f ↦ by simp [comul_eq_sum_single, ← Pi.single_mul, Finset.univ_sum_single]

/-- The comultiplication of the functions `n → R` on a finite type with two distinct elements,
over a nontrivial `R`, is not unital. -/
theorem comul_one_ne_one [Nontrivial R] {i j : n} (hij : i ≠ j) :
    comul (R := R) (1 : n → R) ≠ 1 := by
  intro h
  have := congr(LinearMap.mul' R R (map (LinearMap.proj i) (LinearMap.proj j) $h))
  simp [comul_eq_sum_single, Algebra.TensorProduct.one_def, Pi.single_apply, hij] at this

end Pi
