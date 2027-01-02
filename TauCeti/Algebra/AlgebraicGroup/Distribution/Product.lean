/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Distribution.Basic
public import TauCeti.Algebra.Bialgebra.Tensor.Product
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.RingTheory.Finiteness.Projective

/-!
# Distributions on a product of affine monoid schemes

Let `A` and `B` be commutative bialgebras over `R`, the coordinate rings of affine monoid schemes
`G` and `H` over `R`, so that `A ⊗[R] B` is the coordinate ring of `G × H`. The *exterior product*
of a functional `μ` on `A` and a functional `ν` on `B` is the functional `a ⊗ b ↦ μ a * ν b` on
`A ⊗[R] B`. It is the convolution of the push-forward of `μ` along `g ↦ (g, 1)` with the
push-forward of `ν` along `h ↦ (1, h)`, in either order, so the exterior product of a
distribution of order at most `n` with one of order at most `m` is a distribution of order at
most `n + m`, and the exterior product is a morphism of algebras

  `Dist(G) ⊗ Dist(H) → Dist(G × H)`.

Conversely, a distribution `ξ` of order at most `n` on `G × H` vanishes on
`I ^ (n + 1) ⊗ B + A ⊗ J ^ (n + 1)`, where `I` and `J` are the augmentation ideals. When the
jets `A ⧸ I ^ (n + 1)` of `G` form a finite projective `R`-module, choose `a₁, …, a_k` in `A` and
distributions `β₁, …, β_k` of order at most `n` on `G` with `a ≡ ∑ i, β i a • a i` modulo
`I ^ (n + 1)`. Then

  `ξ = ∑ i, β i ⊗ ξ (a i ⊗ ·)`,

a sum of exterior products of distributions of order at most `n`. The same coordinates show
that the exterior product is injective. So, when all jets of `G` are finite projective,

  `Dist(G) ⊗ Dist(H) ≃ Dist(G × H)`

as algebras. Over a field this is the case as soon as the augmentation ideal of `A` is finitely
generated, for instance for an algebraic group. This identification is what turns the
push-forward of distributions along the diagonal of `G` into a comultiplication on `Dist(G)`.

## Main declarations

* `TauCeti.Bialgebra.mulTensor_mem_distributions`: the exterior product adds orders.
* `TauCeti.Bialgebra.distributionAlgebraTensor`: the exterior product as a morphism of algebras
  `Dist(G) ⊗ Dist(H) → Dist(G × H)`. Its restrictions to the two factors are the push-forwards
  along the inclusions of the factors (`TauCeti.Bialgebra.distributionAlgebraTensor_tmul_one`,
  `TauCeti.Bialgebra.distributionAlgebraTensor_one_tmul`), and it is natural
  (`TauCeti.Bialgebra.distributionAlgebraMap_map_comp_distributionAlgebraTensor`).
* `TauCeti.Bialgebra.leftTensorIdeal_augmentationIdeal_pow_le` and
  `TauCeti.Bialgebra.rightTensorIdeal_augmentationIdeal_pow_le`: the ideals `I ^ n ⊗ B` and
  `A ⊗ J ^ n` lie in the `n`-th power of the augmentation ideal of `A ⊗[R] B`.
* `TauCeti.Bialgebra.exists_sum_mulTensor_eq_of_mem_distributions`: when the jets of order `n`
  of `G` are finite projective, a distribution of order at most `n` on the product is a sum of
  exterior products of distributions of order at most `n`.
* `TauCeti.Bialgebra.distributionAlgebraTensor_injective`,
  `TauCeti.Bialgebra.distributionAlgebraTensor_surjective` and
  `TauCeti.Bialgebra.distributionAlgebraTensorEquiv`: the exterior product is an isomorphism when
  the jets of the first factor are finite projective.
* `TauCeti.Bialgebra.distributionAlgebraTensor_bijective_of_fg`: the case of a finitely
  generated augmentation ideal with projective jets, which covers algebraic monoids over a
  field.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, second edition, Part I, §7.4 and §7.7.
-/

public section

open TensorProduct WithConv

namespace TauCeti

namespace Bialgebra

variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B] [Bialgebra R A] [Bialgebra R B]

/-! ### The exterior product of distributions -/

/-- The exterior product of a distribution of order at most `n` on `G` with a distribution of
order at most `m` on `H` is a distribution of order at most `n + m` on `G × H`. -/
theorem mulTensor_mem_distributions {n m : ℕ} {μ : ConvolutionDual R A}
    {ν : ConvolutionDual R B} (hμ : μ ∈ distributions R A n) (hν : ν ∈ distributions R B m) :
    mulTensor μ ν ∈ distributions R (A ⊗[R] B) (n + m) := by
  -- the exterior products with the counit are the push-forwards along `g ↦ (g, 1)` and
  -- `h ↦ (1, h)`
  have hl : CoalgHom.convPrecomp (TensorProduct.projectLeft (H₁ := A) (H₂ := B)).toCoalgHom μ =
      mulTensor μ 1 :=
    ofConv_injective <| TensorProduct.ext' fun a b ↦ by simp [mul_comm]
  have hr : CoalgHom.convPrecomp (TensorProduct.projectRight (H₁ := A) (H₂ := B)).toCoalgHom ν =
      mulTensor 1 ν :=
    ofConv_injective <| TensorProduct.ext' fun a b ↦ by simp
  -- and `μ ⊗ ν` is the convolution of the two
  have h := mul_mem_distributions
    ((TensorProduct.projectLeft (H₁ := A) (H₂ := B)).convPrecomp_mem_distributions hμ)
    ((TensorProduct.projectRight (H₁ := A) (H₂ := B)).convPrecomp_mem_distributions hν)
  rwa [hl, hr, mulTensor_convMul, mul_one, one_mul] at h

variable (R A B) in
/-- The exterior product of distributions, as a morphism of algebras from the tensor product of
the algebras of distributions of `G` and `H` to the algebra of distributions of `G × H`: it
takes `μ ⊗ ν` to the functional `a ⊗ b ↦ μ a * ν b`. -/
noncomputable def distributionAlgebraTensor :
    distributionAlgebra R A ⊗[R] distributionAlgebra R B →ₐ[R]
      distributionAlgebra R (A ⊗[R] B) :=
  (mulTensorAlgHom.comp (Algebra.TensorProduct.map (distributionAlgebra R A).val
    (distributionAlgebra R B).val)).codRestrict (distributionAlgebra R (A ⊗[R] B)) fun z ↦ by
      induction z with
      | tmul μ ν =>
        obtain ⟨n, hn⟩ := mem_distributionAlgebra_iff.1 μ.property
        obtain ⟨m, hm⟩ := mem_distributionAlgebra_iff.1 ν.property
        simpa using mem_distributionAlgebra_iff.2 ⟨n + m, mulTensor_mem_distributions hn hm⟩
      | add z w hz hw => simpa using add_mem hz hw

/-- The exterior product of two distributions is their exterior product as functionals. -/
@[simp]
theorem coe_distributionAlgebraTensor_tmul (μ : distributionAlgebra R A)
    (ν : distributionAlgebra R B) :
    (distributionAlgebraTensor R A B (μ ⊗ₜ[R] ν) : ConvolutionDual R (A ⊗[R] B)) =
      mulTensor (μ : ConvolutionDual R A) (ν : ConvolutionDual R B) := by
  simp [distributionAlgebraTensor]

/-- The exterior product of a tensor of distributions is the exterior product of the underlying
tensor of functionals. -/
theorem coe_distributionAlgebraTensor
    (t : distributionAlgebra R A ⊗[R] distributionAlgebra R B) :
    (distributionAlgebraTensor R A B t : ConvolutionDual R (A ⊗[R] B)) =
      mulTensorAlgHom (Algebra.TensorProduct.map (distributionAlgebra R A).val
        (distributionAlgebra R B).val t) :=
  (rfl)

/-- The exterior product of a distribution `μ` on `G` with the counit is the push-forward of `μ`
along the inclusion `g ↦ (g, 1)` of the first factor. -/
theorem distributionAlgebraTensor_tmul_one (μ : distributionAlgebra R A) :
    distributionAlgebraTensor R A B (μ ⊗ₜ[R] 1) =
      (TensorProduct.projectLeft (H₁ := A) (H₂ := B)).distributionAlgebraMap μ :=
  Subtype.ext <| ofConv_injective <| TensorProduct.ext' fun a b ↦ by simp [mul_comm]

/-- The exterior product of the counit with a distribution `ν` on `H` is the push-forward of `ν`
along the inclusion `h ↦ (1, h)` of the second factor. -/
theorem distributionAlgebraTensor_one_tmul (ν : distributionAlgebra R B) :
    distributionAlgebraTensor R A B (1 ⊗ₜ[R] ν) =
      (TensorProduct.projectRight (H₁ := A) (H₂ := B)).distributionAlgebraMap ν :=
  Subtype.ext <| ofConv_injective <| TensorProduct.ext' fun a b ↦ by simp

/-- The push-forward of the exterior product of `μ` and `ν` along the projection of `G × H` to
`G` is `μ` multiplied by the value of `ν` at the constant function `1`. -/
@[simp]
theorem distributionAlgebraMap_includeLeft_distributionAlgebraTensor_tmul
    (μ : distributionAlgebra R A) (ν : distributionAlgebra R B) :
    (TensorProduct.includeLeft (H₁ := A) (H₂ := B)).distributionAlgebraMap
        (distributionAlgebraTensor R A B (μ ⊗ₜ[R] ν)) =
      (ν : ConvolutionDual R B).ofConv 1 • μ :=
  Subtype.ext <| ofConv_injective <| LinearMap.ext fun a ↦ by simp [mul_comm]

/-- The push-forward of the exterior product of `μ` and `ν` along the projection of `G × H` to
`H` is `ν` multiplied by the value of `μ` at the constant function `1`. -/
@[simp]
theorem distributionAlgebraMap_includeRight_distributionAlgebraTensor_tmul
    (μ : distributionAlgebra R A) (ν : distributionAlgebra R B) :
    (TensorProduct.includeRight (H₁ := A) (H₂ := B)).distributionAlgebraMap
        (distributionAlgebraTensor R A B (μ ⊗ₜ[R] ν)) =
      (μ : ConvolutionDual R A).ofConv 1 • ν :=
  Subtype.ext <| ofConv_injective <| LinearMap.ext fun b ↦ by simp

/-- The exterior product of distributions is natural: the push-forward along a product of two
morphisms of monoid schemes of an exterior product is the exterior product of the
push-forwards. -/
theorem distributionAlgebraMap_map_comp_distributionAlgebraTensor {A' B' : Type*} [CommRing A']
    [CommRing B'] [Bialgebra R A'] [Bialgebra R B'] (f : A →ₐc[R] A') (g : B →ₐc[R] B') :
    (_root_.Bialgebra.TensorProduct.map f g).distributionAlgebraMap.comp
        (distributionAlgebraTensor R A' B') =
      (distributionAlgebraTensor R A B).comp
        (Algebra.TensorProduct.map f.distributionAlgebraMap g.distributionAlgebraMap) :=
  Algebra.TensorProduct.ext' fun μ ν ↦
    Subtype.ext <| ofConv_injective <| TensorProduct.ext' fun a b ↦ by simp

/-! ### Distributions on a product vanish on the powers of the two augmentation ideals -/

variable (R A B) in
/-- The ideal `I ^ n ⊗ B` of functions on `G × H` lies in the `n`-th power of the augmentation
ideal of `G × H`, where `I` is the augmentation ideal of `G`. -/
theorem leftTensorIdeal_augmentationIdeal_pow_le (n : ℕ) :
    Ideal.leftTensorIdeal R B (AugmentationIdeal R A ^ n) ≤
      AugmentationIdeal R (A ⊗[R] B) ^ n :=
  (Ideal.leftTensorIdeal_le_iff R B).2 fun a ha ↦ by
    simpa using (TensorProduct.includeLeft (H₁ := A) (H₂ := B)).apply_mem_augmentationIdeal_pow ha

variable (R A B) in
/-- The ideal `A ⊗ J ^ n` of functions on `G × H` lies in the `n`-th power of the augmentation
ideal of `G × H`, where `J` is the augmentation ideal of `H`. -/
theorem rightTensorIdeal_augmentationIdeal_pow_le (n : ℕ) :
    Ideal.rightTensorIdeal R A (AugmentationIdeal R B ^ n) ≤
      AugmentationIdeal R (A ⊗[R] B) ^ n :=
  (Ideal.rightTensorIdeal_le_iff R A).2 fun b hb ↦ by
    simpa using (TensorProduct.includeRight (H₁ := A) (H₂ := B)).apply_mem_augmentationIdeal_pow hb

/-- Fixing the second argument of a distribution of order at most `n` on `G × H` gives a
distribution of order at most `n` on `G`. -/
theorem toConv_comp_flip_mk_mem_distributions {n : ℕ} {ξ : ConvolutionDual R (A ⊗[R] B)}
    (hξ : ξ ∈ distributions R (A ⊗[R] B) n) (b : B) :
    toConv (ξ.ofConv ∘ₗ (TensorProduct.mk R A B).flip b) ∈ distributions R A n :=
  mem_distributions_iff.2 fun _ ha ↦ mem_distributions_iff.1 hξ _ <|
    leftTensorIdeal_augmentationIdeal_pow_le R A B (n + 1) (Ideal.tmul_mem_leftTensorIdeal R B ha b)

/-- Fixing the first argument of a distribution of order at most `n` on `G × H` gives a
distribution of order at most `n` on `H`. -/
theorem toConv_comp_mk_mem_distributions {n : ℕ} {ξ : ConvolutionDual R (A ⊗[R] B)}
    (hξ : ξ ∈ distributions R (A ⊗[R] B) n) (a : A) :
    toConv (ξ.ofConv ∘ₗ TensorProduct.mk R A B a) ∈ distributions R B n :=
  mem_distributions_iff.2 fun _ hb ↦ mem_distributions_iff.1 hξ _ <|
    rightTensorIdeal_augmentationIdeal_pow_le R A B (n + 1)
      (Ideal.tmul_mem_rightTensorIdeal R A a hb)

/-! ### Finite projective jets -/

/-- Coordinates on the distributions of order at most `n` when the jets of order `n` are finite
projective: there are finitely many functions `a i` and distributions `β i` of order at most `n`
such that every distribution `μ` of order at most `n` is `∑ i, μ (a i) • β i`. -/
private theorem exists_forall_eq_sum_ofConv_smul (n : ℕ)
    [Module.Finite R (A ⧸ AugmentationIdeal R A ^ (n + 1))]
    [Module.Projective R (A ⧸ AugmentationIdeal R A ^ (n + 1))] :
    ∃ (k : ℕ) (a : Fin k → A) (β : Fin k → ConvolutionDual R A),
      (∀ i, β i ∈ distributions R A n) ∧
        ∀ μ ∈ distributions R A n, μ = ∑ i, μ.ofConv (a i) • β i := by
  obtain ⟨k, f, g, -, -, hfg⟩ :=
    Module.Finite.exists_comp_eq_id_of_projective R (A ⧸ AugmentationIdeal R A ^ (n + 1))
  choose a ha using fun i : Fin k ↦
    Ideal.Quotient.mk_surjective (f fun j ↦ if i = j then 1 else 0)
  refine ⟨k, a, fun i ↦ (distributionsEquivDual R A n).symm (LinearMap.proj i ∘ₗ g),
    fun i ↦ Subtype.property _, fun μ hμ ↦ ofConv_injective <| LinearMap.ext fun x ↦ ?_⟩
  -- the class of `x` in the jets is the combination of the classes of the `a i` with
  -- coefficients the coordinates of `x`
  have hx : Ideal.Quotient.mk (AugmentationIdeal R A ^ (n + 1)) x =
      ∑ i, g (Ideal.Quotient.mk _ x) i • Ideal.Quotient.mk _ (a i) := by
    simp_rw [ha]
    rw [← LinearMap.pi_apply_eq_sum_univ, ← LinearMap.comp_apply, hfg, LinearMap.id_apply]
  rw [← distributionsEquivDual_apply_mk ⟨μ, hμ⟩, hx]
  simp [mul_comm]

/-- When the jets of order `n` of `G` are finite projective, every distribution of order at most
`n` on `G × H` is a finite sum of exterior products of distributions of order at most `n` on `G`
with distributions of order at most `n` on `H`. -/
theorem exists_sum_mulTensor_eq_of_mem_distributions {n : ℕ}
    [Module.Finite R (A ⧸ AugmentationIdeal R A ^ (n + 1))]
    [Module.Projective R (A ⧸ AugmentationIdeal R A ^ (n + 1))]
    {ξ : ConvolutionDual R (A ⊗[R] B)} (hξ : ξ ∈ distributions R (A ⊗[R] B) n) :
    ∃ (k : ℕ) (μ : Fin k → ConvolutionDual R A) (ν : Fin k → ConvolutionDual R B),
      (∀ i, μ i ∈ distributions R A n) ∧ (∀ i, ν i ∈ distributions R B n) ∧
        ξ = ∑ i, mulTensor (μ i) (ν i) := by
  obtain ⟨k, a, β, hβ, h⟩ := exists_forall_eq_sum_ofConv_smul (R := R) (A := A) n
  refine ⟨k, β, fun i ↦ toConv (ξ.ofConv ∘ₗ TensorProduct.mk R A B (a i)), hβ,
    fun i ↦ toConv_comp_mk_mem_distributions hξ (a i),
    ofConv_injective <| TensorProduct.ext' fun x y ↦ ?_⟩
  have hxy := congrArg (fun μ : ConvolutionDual R A ↦ μ.ofConv x)
    (h _ (toConv_comp_flip_mk_mem_distributions hξ y))
  simpa [mul_comm] using hxy

/-- In coordinates `a i`, `β i` on the distributions of order at most `n` on `G`, a sum of pure
tensors whose first factors have order at most `n` is the sum of the `β i ⊗ ν i`, where `ν i`
collects the second factors with coefficients the values of the first factors at `a i`. -/
private theorem sum_tmul_eq_sum_tmul_sum_ofConv_smul {n k : ℕ} {a : Fin k → A}
    {β : Fin k → ConvolutionDual R A} (hβ : ∀ i, β i ∈ distributions R A n)
    (h : ∀ μ ∈ distributions R A n, μ = ∑ i, μ.ofConv (a i) • β i)
    {S : Finset (distributionAlgebra R A × distributionAlgebra R B)}
    (hS : ∀ p ∈ S, (p.1 : ConvolutionDual R A) ∈ distributions R A n) :
    ∑ p ∈ S, p.1 ⊗ₜ[R] p.2 =
      ∑ i, (⟨β i, mem_distributionAlgebra_iff.2 ⟨n, hβ i⟩⟩ : distributionAlgebra R A) ⊗ₜ[R]
        ∑ p ∈ S, (p.1 : ConvolutionDual R A).ofConv (a i) • p.2 := by
  simp_rw [tmul_sum, tmul_smul, smul_tmul']
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [← sum_tmul]
  exact congrArg (· ⊗ₜ[R] p.2) (Subtype.ext <| by simpa using h _ (hS p hp))

/-- The exterior product `Dist(G) ⊗ Dist(H) → Dist(G × H)` is injective when the jets of `G` of
every order are finite projective. -/
theorem distributionAlgebraTensor_injective
    [∀ n, Module.Finite R (A ⧸ AugmentationIdeal R A ^ (n + 1))]
    [∀ n, Module.Projective R (A ⧸ AugmentationIdeal R A ^ (n + 1))] :
    Function.Injective (distributionAlgebraTensor R A B) := fun t t' ht ↦ by
  classical
  obtain ⟨S, rfl⟩ := TensorProduct.exists_finset t
  obtain ⟨S', rfl⟩ := TensorProduct.exists_finset t'
  -- a common bound `n` for the orders of the first factors
  obtain ⟨n, hn⟩ := exists_forall_mem_distributions ((S ∪ S').image Prod.fst)
  obtain ⟨k, a, β, hβ, h⟩ := exists_forall_eq_sum_ofConv_smul (R := R) (A := A) n
  -- in the coordinates `β i` both sums are determined by the values of their images at the
  -- `a i ⊗ b`
  rw [sum_tmul_eq_sum_tmul_sum_ofConv_smul hβ h fun p hp ↦
      hn p.1 (Finset.mem_image_of_mem _ (Finset.mem_union_left _ hp)),
    sum_tmul_eq_sum_tmul_sum_ofConv_smul hβ h fun p hp ↦
      hn p.1 (Finset.mem_image_of_mem _ (Finset.mem_union_right _ hp))]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg _ <| Subtype.ext <| ofConv_injective <|
    LinearMap.ext fun b ↦ ?_
  simpa using congrArg (fun ξ : distributionAlgebra R (A ⊗[R] B) ↦
    (ξ : ConvolutionDual R (A ⊗[R] B)).ofConv (a i ⊗ₜ[R] b)) ht

/-- The exterior product `Dist(G) ⊗ Dist(H) → Dist(G × H)` is surjective when the jets of `G`
of every order are finite projective. -/
theorem distributionAlgebraTensor_surjective
    [∀ n, Module.Finite R (A ⧸ AugmentationIdeal R A ^ (n + 1))]
    [∀ n, Module.Projective R (A ⧸ AugmentationIdeal R A ^ (n + 1))] :
    Function.Surjective (distributionAlgebraTensor R A B) := fun ξ ↦ by
  obtain ⟨n, hn⟩ := mem_distributionAlgebra_iff.1 ξ.property
  obtain ⟨k, μ, ν, hμ, hν, h⟩ := exists_sum_mulTensor_eq_of_mem_distributions hn
  exact ⟨∑ i, (⟨μ i, mem_distributionAlgebra_iff.2 ⟨n, hμ i⟩⟩ : distributionAlgebra R A) ⊗ₜ[R]
    (⟨ν i, mem_distributionAlgebra_iff.2 ⟨n, hν i⟩⟩ : distributionAlgebra R B),
    Subtype.ext <| by simp [h]⟩

variable (R A B) in
/-- **The algebra of distributions of a product.** When the jets of `G` of every order are
finite projective, the exterior product identifies the tensor product of the algebras of
distributions of `G` and `H` with the algebra of distributions of `G × H`. -/
noncomputable def distributionAlgebraTensorEquiv
    [∀ n, Module.Finite R (A ⧸ AugmentationIdeal R A ^ (n + 1))]
    [∀ n, Module.Projective R (A ⧸ AugmentationIdeal R A ^ (n + 1))] :
    distributionAlgebra R A ⊗[R] distributionAlgebra R B ≃ₐ[R]
      distributionAlgebra R (A ⊗[R] B) :=
  AlgEquiv.ofBijective (distributionAlgebraTensor R A B)
    ⟨distributionAlgebraTensor_injective, distributionAlgebraTensor_surjective⟩

/-- The identification of `Dist(G) ⊗ Dist(H)` with `Dist(G × H)` is the exterior product. -/
@[simp]
theorem distributionAlgebraTensorEquiv_apply
    [∀ n, Module.Finite R (A ⧸ AugmentationIdeal R A ^ (n + 1))]
    [∀ n, Module.Projective R (A ⧸ AugmentationIdeal R A ^ (n + 1))]
    (t : distributionAlgebra R A ⊗[R] distributionAlgebra R B) :
    distributionAlgebraTensorEquiv R A B t = distributionAlgebraTensor R A B t :=
  AlgEquiv.ofBijective_apply _ _ t

/-- The inverse of the identification of `Dist(G) ⊗ Dist(H)` with `Dist(G × H)` recovers a
tensor from its exterior product. -/
@[simp]
theorem distributionAlgebraTensorEquiv_symm_apply_distributionAlgebraTensor
    [∀ n, Module.Finite R (A ⧸ AugmentationIdeal R A ^ (n + 1))]
    [∀ n, Module.Projective R (A ⧸ AugmentationIdeal R A ^ (n + 1))]
    (t : distributionAlgebra R A ⊗[R] distributionAlgebra R B) :
    (distributionAlgebraTensorEquiv R A B).symm (distributionAlgebraTensor R A B t) = t :=
  (distributionAlgebraTensorEquiv R A B).symm_apply_apply t

/-- The exterior product of the tensor corresponding to a distribution on `G × H` under the
identification of `Dist(G) ⊗ Dist(H)` with `Dist(G × H)` is that distribution. -/
@[simp]
theorem distributionAlgebraTensor_distributionAlgebraTensorEquiv_symm_apply
    [∀ n, Module.Finite R (A ⧸ AugmentationIdeal R A ^ (n + 1))]
    [∀ n, Module.Projective R (A ⧸ AugmentationIdeal R A ^ (n + 1))]
    (ξ : distributionAlgebra R (A ⊗[R] B)) :
    distributionAlgebraTensor R A B ((distributionAlgebraTensorEquiv R A B).symm ξ) = ξ :=
  (distributionAlgebraTensorEquiv_apply _).symm.trans
    ((distributionAlgebraTensorEquiv R A B).apply_symm_apply ξ)

/-- The exterior product `Dist(G) ⊗ Dist(H) → Dist(G × H)` is bijective when the augmentation
ideal of `G` is finitely generated and the jets of `G` are projective. Over a field the second
condition always holds, so this is the case of an algebraic monoid `G` over a field. -/
theorem distributionAlgebraTensor_bijective_of_fg
    [∀ n, Module.Projective R (A ⧸ AugmentationIdeal R A ^ (n + 1))]
    (h : (AugmentationIdeal R A).FG) : Function.Bijective (distributionAlgebraTensor R A B) :=
  have (n : ℕ) : Module.Finite R (A ⧸ AugmentationIdeal R A ^ (n + 1)) :=
    moduleFinite_quotient_augmentationIdeal_pow h (n + 1)
  ⟨distributionAlgebraTensor_injective, distributionAlgebraTensor_surjective⟩

section Triple

variable (k A B C : Type*) [CommRing k] [CommRing A] [CommRing B] [CommRing C]
  [Bialgebra k A] [Bialgebra k B] [Bialgebra k C]
  [∀ n, Module.Finite k (A ⧸ AugmentationIdeal k A ^ (n + 1))]
  [∀ n, Module.Projective k (A ⧸ AugmentationIdeal k A ^ (n + 1))]
  [∀ n, Module.Finite k (B ⧸ AugmentationIdeal k B ^ (n + 1))]
  [∀ n, Module.Projective k (B ⧸ AugmentationIdeal k B ^ (n + 1))]

/-- Exterior product of distributions on three affine monoid schemes, when the jets of
the first two factors are finite projective. -/
noncomputable def distributionAlgebraTripleTensorEquiv :
    ((distributionAlgebra k A ⊗[k] distributionAlgebra k B) ⊗[k] distributionAlgebra k C)
      ≃ₐ[k] distributionAlgebra k ((A ⊗[k] B) ⊗[k] C) :=
  (Algebra.TensorProduct.assoc k k k _ _ _).trans <|
    (Algebra.TensorProduct.congr (AlgEquiv.refl (R := k) (A₁ := distributionAlgebra k A))
      (distributionAlgebraTensorEquiv k B C)).trans <|
    (distributionAlgebraTensorEquiv k A (B ⊗[k] C)).trans <|
    AlgEquiv.ofAlgHom
      (_root_.Bialgebra.TensorProduct.assoc k k A B C).toBialgHom.distributionAlgebraMap
      (_root_.Bialgebra.TensorProduct.assoc k k A B C).symm.toBialgHom.distributionAlgebraMap
      (AlgHom.ext fun _ ↦ Subtype.ext <| WithConv.ext <| LinearMap.ext fun _ ↦ by simp)
      (AlgHom.ext fun _ ↦ Subtype.ext <| WithConv.ext <| LinearMap.ext fun _ ↦ by simp)

/-- On pure tensors the triple tensor comparison is the iterated exterior product. -/
@[simp]
theorem coe_distributionAlgebraTripleTensorEquiv_tmul
    (μ : distributionAlgebra k A) (ν : distributionAlgebra k B) (ξ : distributionAlgebra k C) :
    (distributionAlgebraTripleTensorEquiv k A B C ((μ ⊗ₜ[k] ν) ⊗ₜ[k] ξ) :
      ConvolutionDual k ((A ⊗[k] B) ⊗[k] C)) =
      mulTensor (mulTensor μ.val ν.val) ξ.val := by
  apply ofConv_injective
  apply TensorProduct.ext_threefold
  intro a b c
  simp [distributionAlgebraTripleTensorEquiv, mul_assoc]

end Triple

end Bialgebra

end TauCeti
