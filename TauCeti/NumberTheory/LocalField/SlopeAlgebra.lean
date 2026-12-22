/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.IsGaloisGroup
public import TauCeti.Algebra.CrossedProduct.CentralSimple
public import TauCeti.Algebra.CrossedProduct.CyclicGenerator
public import TauCeti.NumberTheory.LocalField.Unramified.Maximal
import Mathlib.LinearAlgebra.Trace

/-!
# The cyclic algebra `D_λ` of a slope

Let `K` be a nonarchimedean local field with a uniformizer `ϖ`, and let `λ = d / h` be a rational
number in lowest terms, `h > 0`. Let `K_h` be the unramified extension of `K` of degree `h` in the
algebraic closure of `K`, and let `φ` be its **arithmetic** Frobenius. This file defines the cyclic
algebra

`D_λ = (K_h / K, φ, ϖ ^ d) = ⨁_(0 ≤ i < h) K_h Π ^ i`, with `Π x = φ(x) Π` and `Π ^ h = ϖ ^ d`.

It is a central simple `K`-algebra of dimension `h ^ 2`. The algebras `D_λ` are the endomorphism
algebras of the stable vector bundles on the Fargues–Fontaine curve, where `λ` is the slope of the
bundle.

The definition uses `ϖ`, not only `K` and `λ`, and it makes sense for every `ϖ ∈ Kˣ`. The slope
label has its meaning when `ϖ` is a uniformizer. The integers `d` and `h` are `λ.num` and `λ.den`.
That `D_λ` is a division algebra, and that its local invariant is `λ` mod `ℤ`, are not proved here.

## Main definitions

* `TauCeti.unramifiedExtensionFrobenius K Ω f`: arithmetic Frobenius of the unramified extension
  of degree `f` in a separably closed field `Ω`.
* `TauCeti.SlopeAlgebra ϖ q`: the cyclic algebra `D_q`.
* `TauCeti.SlopeAlgebra.generator ϖ q`: the element `Π`.
* `TauCeti.SlopeAlgebra.basis ϖ q v`: the `K`-basis `v_i Π ^ j` for a `K`-basis `v` of `K_h`.

## Main results

* `TauCeti.SlopeAlgebra.generator_mul_inc`, `TauCeti.SlopeAlgebra.generator_pow_den`: the relations
  `Π x = φ(x) Π` and `Π ^ h = ϖ ^ d`.
* `TauCeti.SlopeAlgebra.finrank_eq`: the dimension of `D_λ` is `h ^ 2`.
* `TauCeti.SlopeAlgebra.bijective_algebraMap`: `D_λ = K` when `λ` is an integer.

## References

* L. Fargues and J.-M. Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge p-adique*,
  Astérisque 406 (2018), Definition 8.2.7.
-/

public section

noncomputable section

namespace TauCeti

section Frobenius

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] (Ω : Type*) [Field Ω] [Algebra K Ω] [IsSepClosed Ω]

/-- **Arithmetic Frobenius of the unramified extension of degree `f`** of `K` in `Ω`. It is
`TauCeti.frobeniusAlgEquiv` for the canonical structure of local field on this extension, and so for
every compatible structure (`unramifiedExtensionFrobenius_eq_frobeniusAlgEquiv`). -/
def unramifiedExtensionFrobenius (f : ℕ) :
    unramifiedExtension K Ω f ≃ₐ[K] unramifiedExtension K Ω f :=
  letI := finiteIntermediateFieldValuativeRel K Ω (unramifiedExtension K Ω f)
  letI := finiteIntermediateFieldTopology K Ω (unramifiedExtension K Ω f)
  haveI := finiteIntermediateField_isNonarchimedeanLocalField K Ω (unramifiedExtension K Ω f)
  haveI := finiteIntermediateField_valuativeExtension K Ω (unramifiedExtension K Ω f)
  haveI : IsUnramified K (unramifiedExtension K Ω f) := isUnramified_unramifiedExtension
  frobeniusAlgEquiv (K := K) (L := unramifiedExtension K Ω f)

variable {K Ω}

/-- The Frobenius of an unramified extension is the restriction of the arithmetic Frobenius of the
maximal unramified extension. -/
theorem coe_unramifiedExtensionFrobenius_apply {f : ℕ} (x : unramifiedExtension K Ω f) :
    (unramifiedExtensionFrobenius K Ω f x : Ω) = maximalUnramifiedFrobenius K Ω
      ⟨x, unramifiedExtension_le_maximalUnramifiedExtension K Ω f x.property⟩ := by
  let := finiteIntermediateFieldValuativeRel K Ω (unramifiedExtension K Ω f)
  let := finiteIntermediateFieldTopology K Ω (unramifiedExtension K Ω f)
  have := finiteIntermediateField_isNonarchimedeanLocalField K Ω (unramifiedExtension K Ω f)
  have := finiteIntermediateField_valuativeExtension K Ω (unramifiedExtension K Ω f)
  have : IsUnramified K (unramifiedExtension K Ω f) := isUnramified_unramifiedExtension
  exact (coe_maximalUnramifiedFrobenius_apply_of_mem x.property).symm

/-- `unramifiedExtensionFrobenius` is the arithmetic Frobenius for every structure of
nonarchimedean local field on the unramified extension that is compatible with `K`. -/
theorem unramifiedExtensionFrobenius_eq_frobeniusAlgEquiv {f : ℕ}
    [ValuativeRel (unramifiedExtension K Ω f)] [TopologicalSpace (unramifiedExtension K Ω f)]
    [IsNonarchimedeanLocalField (unramifiedExtension K Ω f)]
    [ValuativeExtension K (unramifiedExtension K Ω f)]
    [IsUnramified K (unramifiedExtension K Ω f)] :
    unramifiedExtensionFrobenius K Ω f = frobeniusAlgEquiv (K := K) :=
  AlgEquiv.ext fun x ↦ Subtype.ext <| (coe_unramifiedExtensionFrobenius_apply x).trans
    (coe_maximalUnramifiedFrobenius_apply_of_mem x.property)

variable (K Ω) in
/-- Arithmetic Frobenius generates the Galois group of the unramified extension of degree `f`. -/
theorem mem_zpowers_unramifiedExtensionFrobenius (f : ℕ)
    (σ : unramifiedExtension K Ω f ≃ₐ[K] unramifiedExtension K Ω f) :
    σ ∈ Subgroup.zpowers (unramifiedExtensionFrobenius K Ω f) := by
  let := finiteIntermediateFieldValuativeRel K Ω (unramifiedExtension K Ω f)
  let := finiteIntermediateFieldTopology K Ω (unramifiedExtension K Ω f)
  have := finiteIntermediateField_isNonarchimedeanLocalField K Ω (unramifiedExtension K Ω f)
  have := finiteIntermediateField_valuativeExtension K Ω (unramifiedExtension K Ω f)
  have : IsUnramified K (unramifiedExtension K Ω f) := isUnramified_unramifiedExtension
  rw [unramifiedExtensionFrobenius_eq_frobeniusAlgEquiv, zpowers_frobeniusAlgEquiv]
  exact Subgroup.mem_top σ

variable (K Ω) in
/-- The Frobenius of the unramified extension of degree `f ≠ 0` has order `f`. -/
theorem orderOf_unramifiedExtensionFrobenius {f : ℕ} (hf : f ≠ 0) :
    orderOf (unramifiedExtensionFrobenius K Ω f) = f := by
  rw [orderOf_eq_card_of_forall_mem_zpowers (mem_zpowers_unramifiedExtensionFrobenius K Ω f),
    natCard_algEquiv_unramifiedExtension hf]

end Frobenius

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] (ϖ : Kˣ) (q : ℚ)

/-- **The cyclic algebra `D_q` of a slope `q = d / h`** in lowest terms, `h > 0`: the cyclic algebra
`(K_h / K, φ, ϖ ^ d)`, where `K_h` is the unramified extension of degree `h` in the algebraic
closure of `K` and `φ` is its arithmetic Frobenius. Here `ϖ` is a uniformizer of `K`; the
construction works for every `ϖ ∈ Kˣ`.

It is an abbreviation, so the ring structure of `TauCeti.CrossedProduct`, its central simple
structure and `TauCeti.BrauerGroup.crossedProductClass` apply to it. -/
abbrev SlopeAlgebra : Type _ :=
  CrossedProduct (TwoCocycle.cyclic
    (mem_zpowers_unramifiedExtensionFrobenius K (AlgebraicClosure K) q.den) (ϖ ^ q.num))

namespace SlopeAlgebra

/-- The element `Π` of `D_q`. For `q = d / h` in lowest terms it satisfies `Π x = φ(x) Π` and
`Π ^ h = ϖ ^ d`. -/
abbrev generator : SlopeAlgebra ϖ q :=
  CrossedProduct.cyclicGenerator _ _

/-- **The relation `Π x = φ(x) Π`** in `D_q`, for `x ∈ K_h` and the arithmetic Frobenius `φ`. -/
theorem generator_mul_inc (x : unramifiedExtension K (AlgebraicClosure K) q.den) :
    generator ϖ q * CrossedProduct.inc _ x =
      CrossedProduct.inc _ (unramifiedExtensionFrobenius K (AlgebraicClosure K) q.den x) *
        generator ϖ q :=
  CrossedProduct.cyclicGenerator_mul_inc _ _ x

/-- **The relation `Π ^ h = ϖ ^ d`** in `D_q`, for `q = d / h` in lowest terms. -/
theorem generator_pow_den :
    generator ϖ q ^ q.den = algebraMap K (SlopeAlgebra ϖ q) ((ϖ ^ q.num : Kˣ) : K) := by
  have h := CrossedProduct.cyclicGenerator_pow_orderOf
    (mem_zpowers_unramifiedExtensionFrobenius K (AlgebraicClosure K) q.den) (ϖ ^ q.num)
    (isOfFinOrder_of_finite _)
  rwa [orderOf_unramifiedExtensionFrobenius K (AlgebraicClosure K) q.den_nz] at h

/-- **The `K`-basis `v_i Π ^ j` of `D_q`**, for a `K`-basis `v` of `K_h` and `0 ≤ j < h`, where `h`
is the denominator of `q`. -/
def basis {ι : Type*} (v : Module.Basis ι K (unramifiedExtension K (AlgebraicClosure K) q.den)) :
    Module.Basis (ι × Fin q.den) K (SlopeAlgebra ϖ q) :=
  haveI : NeZero q.den := ⟨q.den_nz⟩
  v.smulTower (CrossedProduct.cyclicPowBasis _ _
    (orderOf_unramifiedExtensionFrobenius K (AlgebraicClosure K) q.den_nz))

/-- The vectors of `basis` are the products `v_i Π ^ j`. -/
@[simp]
theorem basis_apply {ι : Type*}
    (v : Module.Basis ι K (unramifiedExtension K (AlgebraicClosure K) q.den))
    (ij : ι × Fin q.den) :
    basis ϖ q v ij = CrossedProduct.inc _ (v ij.1) * generator ϖ q ^ (ij.2 : ℕ) := by
  have : NeZero q.den := ⟨q.den_nz⟩
  rw [basis, Module.Basis.smulTower_apply, CrossedProduct.cyclicPowBasis_apply,
    CrossedProduct.smul_def]

/-- **The algebra `D_q` has dimension `h ^ 2`** over `K`, where `h` is the denominator of `q`. -/
theorem finrank_eq : Module.finrank K (SlopeAlgebra ϖ q) = q.den ^ 2 := by
  rw [CrossedProduct.finrank_eq_finrank_sq, finrank_unramifiedExtension q.den_nz]

/-- **For an integral slope, `D_q` is `K`.** -/
theorem bijective_algebraMap (hq : q.den = 1) :
    Function.Bijective (algebraMap K (SlopeAlgebra ϖ q)) :=
  Module.Free.bijective_algebraMap_of_finrank_eq_one (by rw [finrank_eq, hq, one_pow])

/-! ### Checks -/

/-- `D_q` is a central simple algebra. -/
example : IsSimpleRing (SlopeAlgebra ϖ q) ∧ Algebra.IsCentral K (SlopeAlgebra ϖ q) ∧
    FiniteDimensional K (SlopeAlgebra ϖ q) :=
  ⟨inferInstance, inferInstance, inferInstance⟩

/-- `D_3` is `K`. -/
example : Nonempty (K ≃ₐ[K] SlopeAlgebra ϖ 3) :=
  ⟨AlgEquiv.ofBijective (Algebra.ofId K _) (bijective_algebraMap ϖ 3 (by norm_num))⟩

/-- `D_{1/2}` has dimension `4`. -/
example : Module.finrank K (SlopeAlgebra ϖ (1 / 2)) = 4 := by
  rw [finrank_eq, show (1 / 2 : ℚ).den = 2 by norm_num]
  norm_num

/-- In `D_{1/2}`, `Π ^ 2 = ϖ`. -/
example : generator ϖ (1 / 2) ^ 2 = algebraMap K _ (ϖ : K) := by
  have hn : (1 / 2 : ℚ).num = 1 := by norm_num
  have hd : (1 / 2 : ℚ).den = 2 := by norm_num
  exact (congrArg (generator ϖ (1 / 2) ^ ·) hd.symm).trans <|
    (generator_pow_den ϖ (1 / 2)).trans (congrArg (algebraMap K _) (by rw [hn, zpow_one]))

/-- In `D_{-1/3}`, `Π ^ 3 = ϖ⁻¹`, not `ϖ`. -/
example : generator ϖ (-1 / 3) ^ 3 = algebraMap K _ ((ϖ : K)⁻¹) := by
  have hn : (-1 / 3 : ℚ).num = -1 := by norm_num
  have hd : (-1 / 3 : ℚ).den = 3 := by norm_num
  exact (congrArg (generator ϖ (-1 / 3) ^ ·) hd.symm).trans <|
    (generator_pow_den ϖ (-1 / 3)).trans (congrArg (algebraMap K _) (by simp [hn]))

end SlopeAlgebra

end TauCeti
