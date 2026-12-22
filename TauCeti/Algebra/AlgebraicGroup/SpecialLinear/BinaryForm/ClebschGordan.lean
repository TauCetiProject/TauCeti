/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.BinaryForm.Determinant
public import TauCeti.Algebra.Coalgebra.Comodule.CodRestrictOfInjective
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.TensorProduct

/-!
# The Clebsch–Gordan sequence of the binary forms

Let `k` be a field and let `R_d` be the representation of `SL₂` on the binary forms of degree `d`
(`TauCeti.SpecialLinear.binaryForms`). This file constructs, for all `a` and `b`, a short exact
sequence of representations

```text
0 → R_a ⊗ R_b → R_(a+1) ⊗ R_(b+1) → R_(a+b+2) → 0
```

over every field, in every characteristic. The second map is multiplication of polynomials. The
first is multiplication by the invariant determinant `x ⊗ y - y ⊗ x`
(`TauCeti.SpecialLinear.X_zero_tmul_X_one_sub_mem_fixedSubcomodule`), which is
`p ⊗ q ↦ xp ⊗ yq - yp ⊗ xq`.

Iterating it filters `R_a ⊗ R_b` with subquotients `R_(a+b)`, `R_(a+b-2)`, …, `R_|a-b|`, each once.
In characteristic zero, where `SL₂` is linearly reductive, the filtration splits and gives the
Clebsch–Gordan rule. In characteristic `p` the sequence need not split: for `a = b = 0` and `p = 2`
the middle term is the indecomposable tilting module of highest weight `2`.

The composite of the two maps is zero because the determinant vanishes on the diagonal. The first
map is injective because `k[x, y] ⊗ k[x, y]` is a domain, the second is surjective on monomials, and
exactness in the middle follows by counting dimensions:
`(a + 1)(b + 1) + (a + b + 3) = (a + 2)(b + 2)`.

## Main declarations

* `TauCeti.SpecialLinear.binaryFormsMul`: multiplication `R_a ⊗ R_b → R_(a+b)`.
* `TauCeti.SpecialLinear.binaryFormsDetMul`: multiplication by the determinant,
  `R_a ⊗ R_b → R_(a+1) ⊗ R_(b+1)`.
* `TauCeti.SpecialLinear.binaryFormsMul_surjective`,
  `TauCeti.SpecialLinear.binaryFormsDetMul_injective` and
  `TauCeti.SpecialLinear.exact_binaryFormsDetMul_binaryFormsMul`: the sequence is exact.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed. (2003), II.2.16 and II.4.21.
-/

public section

open scoped TensorProduct
open MvPolynomial (X)

namespace TauCeti

namespace ComoduleAlgebra

variable {R H A : Type*} [CommSemiring R] [CommSemiring H] [Bialgebra R H] [CommSemiring A]
  [Algebra R A] [ComoduleAlgebra R H A]

attribute [local instance] Comodule.tensor

variable (R H A) in
/-- Multiplication in a commutative comodule algebra is a morphism of comodules from the tensor
square with its diagonal coaction. -/
noncomputable def mulHom : Comodule.Hom R H (A ⊗[R] A) A where
  toLinearMap := LinearMap.mul' R A
  map_coact := by
    have h (s t : A ⊗[R] H) : (LinearMap.mul' R A).rTensor H (Comodule.tensorCombine (s ⊗ₜ[R] t)) =
        s * t := by
      induction s with
      | add s s' hs hs' => rw [TensorProduct.add_tmul, map_add, map_add, hs, hs', add_mul]
      | tmul a c =>
        induction t with
        | add t t' ht ht' => rw [TensorProduct.tmul_add, map_add, map_add, ht, ht', mul_add]
        | tmul b d => simp
    refine TensorProduct.ext' fun a b ↦ ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, Comodule.tensor_coact,
      Comodule.tensorCoact_tmul, LinearMap.mul'_apply, coact_mul]
    exact h _ _

@[simp]
theorem mulHom_tmul (a b : A) : mulHom R H A (a ⊗ₜ[R] b) = a * b := (rfl)

end ComoduleAlgebra

namespace SpecialLinear

universe u

variable {k : Type u} [Field k] {a b : ℕ}

attribute [local instance] polynomialComodule Comodule.tensor

/-! ### The two maps -/

/-- The inclusion `R_a ⊗ R_b → k[x, y] ⊗ k[x, y]`. -/
private noncomputable abbrev tensorIncl (a b : ℕ) :
    Comodule.Hom k (coordinateHopfAlgebra k 2) (binaryForms k a ⊗[k] binaryForms k b)
      (MvPolynomial (Fin 2) k ⊗[k] MvPolynomial (Fin 2) k) :=
  Comodule.Hom.tensorMap (Subcomodule.subtype _) (Subcomodule.subtype _)

private theorem tensorIncl_injective : Function.Injective (tensorIncl (k := k) a b) :=
  TensorProduct.map_injective_of_flat_flat _ _ (Subcomodule.subtype_injective _)
    (Subcomodule.subtype_injective _)

/-- Multiplication of polynomials, as a morphism of representations of `SL₂`. -/
private noncomputable def polynomialMul :
    Comodule.Hom k (coordinateHopfAlgebra k 2)
      (MvPolynomial (Fin 2) k ⊗[k] MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k) :=
  letI := polynomialComoduleAlgebra k 2
  ComoduleAlgebra.mulHom k (coordinateHopfAlgebra k 2) (MvPolynomial (Fin 2) k)

private theorem polynomialMul_apply (t : MvPolynomial (Fin 2) k ⊗[k] MvPolynomial (Fin 2) k) :
    polynomialMul t = LinearMap.mul' k _ t := (rfl)

private theorem polynomialMul_tensorIncl_tmul (p : binaryForms k a) (q : binaryForms k b) :
    polynomialMul (tensorIncl a b (p ⊗ₜ[k] q)) = (p * q : MvPolynomial (Fin 2) k) := by
  rw [polynomialMul_apply, Comodule.Hom.tensorMap_tmul, Subcomodule.subtype_apply,
    Subcomodule.subtype_apply, LinearMap.mul'_apply]

variable (k) in
/-- The determinant `x ⊗ y - y ⊗ x`. -/
private noncomputable abbrev detTensor : MvPolynomial (Fin 2) k ⊗[k] MvPolynomial (Fin 2) k :=
  X 0 ⊗ₜ[k] X 1 - X 1 ⊗ₜ[k] X 0

/-- Multiplication by the determinant, as a morphism of representations of `SL₂`. -/
private noncomputable def polynomialDetMul :
    Comodule.Hom k (coordinateHopfAlgebra k 2)
      (MvPolynomial (Fin 2) k ⊗[k] MvPolynomial (Fin 2) k)
      (MvPolynomial (Fin 2) k ⊗[k] MvPolynomial (Fin 2) k) :=
  letI := polynomialComoduleAlgebra k 2
  letI := ComoduleAlgebra.tensor k (coordinateHopfAlgebra k 2) (MvPolynomial (Fin 2) k)
    (MvPolynomial (Fin 2) k)
  ComoduleAlgebra.mulLeftHom (detTensor k) (ComoduleAlgebra.mem_coinvariants.mpr
    (Comodule.mem_fixedSubcomodule.mp (X_zero_tmul_X_one_sub_mem_fixedSubcomodule k)))

private theorem polynomialDetMul_apply
    (t : MvPolynomial (Fin 2) k ⊗[k] MvPolynomial (Fin 2) k) :
    polynomialDetMul t = detTensor k * t :=
  letI := polynomialComoduleAlgebra k 2
  letI := ComoduleAlgebra.tensor k (coordinateHopfAlgebra k 2) (MvPolynomial (Fin 2) k)
    (MvPolynomial (Fin 2) k)
  ComoduleAlgebra.mulLeftHom_apply (R := k) (H := coordinateHopfAlgebra k 2) _ _ t

private theorem polynomialDetMul_tensorIncl_tmul (p : binaryForms k a) (q : binaryForms k b) :
    polynomialDetMul (tensorIncl a b (p ⊗ₜ[k] q)) =
      (X 0 * (p : MvPolynomial (Fin 2) k)) ⊗ₜ[k] (X 1 * (q : MvPolynomial (Fin 2) k)) -
        (X 1 * (p : MvPolynomial (Fin 2) k)) ⊗ₜ[k] (X 0 * (q : MvPolynomial (Fin 2) k)) := by
  rw [polynomialDetMul_apply, Comodule.Hom.tensorMap_tmul, Subcomodule.subtype_apply,
    Subcomodule.subtype_apply, sub_mul, Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_mul_tmul]

/-- The product of a coordinate function and a binary form of degree `d`, as a binary form of
degree `d + 1`. -/
private noncomputable def coordMul (i : Fin 2) {d : ℕ} (p : binaryForms k d) :
    binaryForms k (d + 1) :=
  ⟨X i * (p : MvPolynomial (Fin 2) k), mem_binaryForms.mpr
    (add_comm 1 d ▸ (MvPolynomial.isHomogeneous_X k i).mul (mem_binaryForms.mp p.property))⟩

private theorem tensorIncl_coordMul (i j : Fin 2) (p : binaryForms k a) (q : binaryForms k b) :
    tensorIncl (a + 1) (b + 1) (coordMul i p ⊗ₜ[k] coordMul j q) =
      (X i * (p : MvPolynomial (Fin 2) k)) ⊗ₜ[k] (X j * (q : MvPolynomial (Fin 2) k)) := by
  rw [Comodule.Hom.tensorMap_tmul, Subcomodule.subtype_apply, Subcomodule.subtype_apply]
  rfl

variable (k a b) in
/-- **Multiplication of binary forms**, `R_a ⊗ R_b → R_(a+b)`, as a morphism of representations of
`SL₂`. -/
noncomputable def binaryFormsMul :
    Comodule.Hom k (coordinateHopfAlgebra k 2) (binaryForms k a ⊗[k] binaryForms k b)
      (binaryForms k (a + b)) :=
  (polynomialMul.comp (tensorIncl a b)).codRestrictOfInjective (Subcomodule.subtype _)
    (Subcomodule.subtype_injective _) fun t ↦ by
      induction t with
      | add s t hs ht => rw [map_add]; exact add_mem hs ht
      | tmul p q =>
        exact ⟨⟨p * q, mem_binaryForms.mpr
          ((mem_binaryForms.mp p.property).mul (mem_binaryForms.mp q.property))⟩,
          (Subcomodule.subtype_apply _ _).trans (polynomialMul_tensorIncl_tmul p q).symm⟩

private theorem coe_binaryFormsMul (t : binaryForms k a ⊗[k] binaryForms k b) :
    (binaryFormsMul k a b t : MvPolynomial (Fin 2) k) =
      LinearMap.mul' k _ (tensorIncl a b t) := by
  rw [← Subcomodule.subtype_apply, binaryFormsMul,
    Comodule.Hom.codRestrictOfInjective_comp_apply, Comodule.Hom.comp_apply, polynomialMul_apply]

/-- Multiplication of binary forms is multiplication of polynomials. -/
@[simp]
theorem coe_binaryFormsMul_tmul (p : binaryForms k a) (q : binaryForms k b) :
    (binaryFormsMul k a b (p ⊗ₜ[k] q) : MvPolynomial (Fin 2) k) = p * q := by
  rw [coe_binaryFormsMul, Comodule.Hom.tensorMap_tmul, Subcomodule.subtype_apply,
    Subcomodule.subtype_apply, LinearMap.mul'_apply]

variable (k a b) in
/-- **Multiplication by the determinant** `x ⊗ y - y ⊗ x`, as a morphism of representations
`R_a ⊗ R_b → R_(a+1) ⊗ R_(b+1)` of `SL₂`. It sends `p ⊗ q` to `xp ⊗ yq - yp ⊗ xq`
(`TauCeti.SpecialLinear.tensorMap_subtype_binaryFormsDetMul`). -/
noncomputable def binaryFormsDetMul :
    Comodule.Hom k (coordinateHopfAlgebra k 2) (binaryForms k a ⊗[k] binaryForms k b)
      (binaryForms k (a + 1) ⊗[k] binaryForms k (b + 1)) :=
  (polynomialDetMul.comp (tensorIncl a b)).codRestrictOfInjective (tensorIncl (a + 1) (b + 1))
    tensorIncl_injective fun t ↦ by
      induction t with
      | add s t hs ht => rw [map_add]; exact add_mem hs ht
      | tmul p q =>
        refine ⟨coordMul 0 p ⊗ₜ[k] coordMul 1 q - coordMul 1 p ⊗ₜ[k] coordMul 0 q, ?_⟩
        refine (map_sub (tensorIncl (k := k) (a + 1) (b + 1)).toLinearMap _ _).trans ?_
        exact (congrArg₂ _ (tensorIncl_coordMul 0 1 p q) (tensorIncl_coordMul 1 0 p q)).trans
          (polynomialDetMul_tensorIncl_tmul p q).symm

/-- In `k[x, y] ⊗ k[x, y]`, the map `TauCeti.SpecialLinear.binaryFormsDetMul` is multiplication by
the determinant `x ⊗ y - y ⊗ x`. -/
theorem tensorMap_subtype_binaryFormsDetMul (t : binaryForms k a ⊗[k] binaryForms k b) :
    Comodule.Hom.tensorMap (Subcomodule.subtype (binaryForms k (a + 1)))
        (Subcomodule.subtype (binaryForms k (b + 1))) (binaryFormsDetMul k a b t) =
      ((X 0 : MvPolynomial (Fin 2) k) ⊗ₜ[k] (X 1 : MvPolynomial (Fin 2) k) - X 1 ⊗ₜ[k] X 0) *
        Comodule.Hom.tensorMap (Subcomodule.subtype (binaryForms k a))
          (Subcomodule.subtype (binaryForms k b)) t := by
  rw [binaryFormsDetMul, Comodule.Hom.codRestrictOfInjective_comp_apply, Comodule.Hom.comp_apply,
    polynomialDetMul_apply]

/-! ### Exactness -/

/-- Multiplication by the determinant is injective, because `k[x, y] ⊗ k[x, y]` is a domain. -/
theorem binaryFormsDetMul_injective : Function.Injective (binaryFormsDetMul k a b) := by
  let e := MvPolynomial.tensorEquivSum k (Fin 2) (Fin 2) k
  have hD : e (detTensor k) ≠ 0 := by
    intro h
    have h' := congrArg (MvPolynomial.eval (Sum.elim ![1, 0] ![0, 1])) h
    simp [e, detTensor] at h'
  intro s t hst
  refine tensorIncl_injective (e.injective (mul_left_cancel₀ hD ?_))
  rw [← map_mul, ← map_mul]
  exact congrArg e ((tensorMap_subtype_binaryFormsDetMul s).symm.trans
    ((congrArg _ hst).trans (tensorMap_subtype_binaryFormsDetMul t)))

/-- Multiplication of binary forms is surjective: a monomial of degree `a + b` is a product of
monomials of degrees `a` and `b`. -/
theorem binaryFormsMul_surjective : Function.Surjective (binaryFormsMul k a b) := by
  intro f
  have hf : (f : MvPolynomial (Fin 2) k) ∈
      Submodule.map ((SMulMemClass.subtype (binaryForms k (a + b))).comp
        (binaryFormsMul k a b).toLinearMap) ⊤ := by
    rw [MvPolynomial.as_sum (f : MvPolynomial (Fin 2) k)]
    refine Submodule.sum_mem _ fun m hm ↦ ?_
    have hdeg : m 0 + m 1 = a + b := by
      have := mem_binaryForms.mp f.property (MvPolynomial.mem_support_iff.mp hm)
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using this
    -- The factor of degree `a` takes as many copies of `x` as it can.
    have hmem (i j d : ℕ) (h : i + j = d) :
        (X 0 ^ i * X 1 ^ j : MvPolynomial (Fin 2) k) ∈ binaryForms k d :=
      mem_binaryForms.mpr (h ▸ (MvPolynomial.isHomogeneous_X_pow 0 i).mul
        (MvPolynomial.isHomogeneous_X_pow 1 j))
    refine ⟨((f : MvPolynomial (Fin 2) k).coeff m) •
      ((⟨_, hmem (min (m 0) a) (a - min (m 0) a) a (by omega)⟩ : binaryForms k a) ⊗ₜ[k]
        (⟨_, hmem (m 0 - min (m 0) a) (m 1 - (a - min (m 0) a)) b (by omega)⟩ :
          binaryForms k b)), trivial, ?_⟩
    rw [map_smul]
    refine (congrArg _ (coe_binaryFormsMul_tmul _ _)).trans ?_
    rw [mul_mul_mul_comm, ← pow_add, ← pow_add, Nat.add_sub_cancel' (min_le_left _ _),
      Nat.add_sub_cancel' (by omega), MvPolynomial.monomial_eq,
      Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _, Fin.prod_univ_two, MvPolynomial.smul_eq_C_mul]
  obtain ⟨t, -, ht⟩ := hf
  exact ⟨t, Subtype.ext ht⟩

/-- The determinant vanishes on the diagonal, so the composite of the two maps is zero. -/
theorem binaryFormsMul_binaryFormsDetMul (t : binaryForms k a ⊗[k] binaryForms k b) :
    binaryFormsMul k (a + 1) (b + 1) (binaryFormsDetMul k a b t) = 0 := by
  have h : LinearMap.mul' k (MvPolynomial (Fin 2) k) (detTensor k * tensorIncl a b t) = 0 := by
    have hm (z : MvPolynomial (Fin 2) k ⊗[k] MvPolynomial (Fin 2) k) :
        LinearMap.mul' k _ z = Algebra.TensorProduct.lmul' k z := (rfl)
    rw [hm, map_mul, map_sub, Algebra.TensorProduct.lmul'_apply_tmul,
      Algebra.TensorProduct.lmul'_apply_tmul, mul_comm (X 1), sub_self, zero_mul]
  refine Subtype.ext ?_
  rw [coe_binaryFormsMul, tensorMap_subtype_binaryFormsDetMul]
  exact h

/-- A complex `U → V → W` of finite-dimensional spaces with injective first map, surjective second
map and `dim U + dim W = dim V` is exact. -/
private theorem exact_of_finrank_add_eq {U V W : Type*} [AddCommMonoid U] [Module k U]
    [AddCommMonoid V] [Module k V] [Module.Finite k V] [AddCommMonoid W] [Module k W]
    {f : U →ₗ[k] V} {g : V →ₗ[k] W} (hf : Function.Injective f) (hg : Function.Surjective g)
    (h : ∀ u, g (f u) = 0)
    (hd : Module.finrank k U + Module.finrank k W = Module.finrank k V) :
    Function.Exact f g := by
  let _ : AddCommGroup U := Module.addCommMonoidToAddCommGroup k
  let _ : AddCommGroup V := Module.addCommMonoidToAddCommGroup k
  let _ : AddCommGroup W := Module.addCommMonoidToAddCommGroup k
  have hle : LinearMap.range f ≤ LinearMap.ker g := by
    rintro _ ⟨u, rfl⟩
    exact h u
  refine LinearMap.exact_iff.mpr (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  have hr := g.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hg, finrank_top] at hr
  rw [LinearMap.finrank_range_of_inj hf]
  omega

/-- **The Clebsch–Gordan sequence is exact in the middle.** Over every field, the kernel of the
multiplication `R_(a+1) ⊗ R_(b+1) → R_(a+b+2)` of binary forms is the image of `R_a ⊗ R_b` under
multiplication by the determinant `x ⊗ y - y ⊗ x`. With
`TauCeti.SpecialLinear.binaryFormsDetMul_injective` and
`TauCeti.SpecialLinear.binaryFormsMul_surjective` this is a short exact sequence of representations
of `SL₂`. -/
theorem exact_binaryFormsDetMul_binaryFormsMul :
    Function.Exact (binaryFormsDetMul k a b) (binaryFormsMul k (a + 1) (b + 1)) := by
  have hf : Function.Injective (binaryFormsDetMul k a b).toLinearMap := binaryFormsDetMul_injective
  have hg : Function.Surjective (binaryFormsMul k (a + 1) (b + 1)).toLinearMap :=
    binaryFormsMul_surjective
  refine exact_of_finrank_add_eq hf hg binaryFormsMul_binaryFormsDetMul ?_
  rw [Module.finrank_tensorProduct, Module.finrank_tensorProduct, finrank_binaryForms,
    finrank_binaryForms, finrank_binaryForms, finrank_binaryForms, finrank_binaryForms]
  ring

end SpecialLinear

end TauCeti
