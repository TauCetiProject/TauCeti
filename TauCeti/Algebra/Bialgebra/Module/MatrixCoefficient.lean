/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.Module.TensorProduct
public import TauCeti.Algebra.HopfAlgebra.FiniteDual.Basic
public import TauCeti.Algebra.HopfAlgebra.FiniteDual.Subcoalgebra
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Matrix coefficients of modules in the convolution dual

Let `A` be an algebra over a commutative semiring `R` and `M` an `A`-module. A functional
`φ : M →ₗ[R] R` and a vector `m : M` define the *matrix coefficient*

`c_{φ,m}(a) = φ (a • m)`,

an element of the full linear dual of `A`, here viewed in the convolution dual
`TauCeti.ConvolutionDual R A`. No finiteness of `A` is assumed: the convolution dual of an
infinite-dimensional algebra carrying a coalgebra structure is an algebra, but it carries no
coalgebra structure in general. The matrix coefficients of finite-dimensional modules are the
functions on which a coalgebra structure can be described directly, through the subcoalgebras of
the finite dual of `TauCeti.Algebra.HopfAlgebra.FiniteDual.Subcoalgebra`; this file records the
identities used for that purpose.

* Over a finite basis `b` of `M`, `c_{φ,m}(x y) = ∑ᵢ c_{φ,bᵢ}(x) c_{bᵢ*,m}(y)`
  (`TauCeti.ConvolutionDual.matrixCoefficient_apply_mul`), so transposing multiplication
  sends `c_{φ,m}` to the image of `∑ᵢ c_{φ,bᵢ} ⊗ c_{bᵢ*,m}` in the dual of `A ⊗ A`
  (`TauCeti.ConvolutionDual.ofConv_matrixCoefficient_comp_mul'`), and `c_{φ,m}(1) = φ m`.
  Hence the matrix coefficients of a finite free module span a subcoalgebra of the finite dual
  (`TauCeti.ConvolutionDual.isSubcoalgebra_matrixCoefficientSubmodule`), and over a field the
  comultiplication of any subcoalgebra of the finite dual containing them is
  `Δ(c_{φ,m}) = ∑ᵢ c_{φ,bᵢ} ⊗ c_{bᵢ*,m}`
  (`TauCeti.ConvolutionDual.IsSubcoalgebra.comul_matrixCoefficient`).
* For a bialgebra `H`, convolution of matrix coefficients is the matrix coefficient of the
  coproduct tensor product module `TauCeti.BialgebraModule.Tensor`:
  `c_{φ,m} * c_{ψ,n} = c_{φ⊗ψ, m⊗n}` (`TauCeti.ConvolutionDual.matrixCoefficient_mul`), and the
  unit of the convolution algebra, the counit of `H`, is a matrix coefficient of the trivial
  module `TauCeti.BialgebraModule.Trivial` (`TauCeti.ConvolutionDual.one_eq_matrixCoefficient`).

The span `TauCeti.ConvolutionDual.matrixCoefficientSubmodule R A M` of all matrix coefficients of
`M` depends only on `M` up to isomorphism. A quotient of `M`, and over a field a submodule of `M`,
has no matrix coefficients beyond those of `M`: over a field, `c_{φ,m} = c_{ψ,g m}` for an
embedding `g` and an extension `ψ` of `φ`
(`TauCeti.ConvolutionDual.exists_matrixCoefficient_eq_of_injective`). The span for a product of
modules is the sum of the spans of the factors, the span for `M` lies in the sum of the spans for
any family of submodules spanning `M`, and, for a bialgebra, the product of the spans for two
modules lies in the span for their coproduct tensor product, while the trivial module contributes
the scalars. These are the closure properties making the span of the matrix coefficients of a
family of modules closed under finite products and tensor products, and containing the trivial
module, a subalgebra of the convolution dual, such as the algebra of representative functions of a
quantized enveloping algebra spanned by the coefficients of its finite-dimensional type 1 modules.

Over a field, if the product of any two members of a nonempty family of modules embeds into a
member, every element of the span of the matrix coefficients of the family is a single matrix
coefficient of a member, since `c_{φ,m} + c_{ψ,n}` is the matrix coefficient of the product at
`(m, n)` (`TauCeti.ConvolutionDual.matrixCoefficient_coprod`,
`TauCeti.ConvolutionDual.exists_matrixCoefficient_eq_of_mem_iSup`).

## Main definitions

* `TauCeti.ConvolutionDual.matrixCoefficient`: the matrix coefficient `c_{φ,m}`.
* `TauCeti.ConvolutionDual.matrixCoefficientBilinear`, `matrixCoefficientTensor`: bilinearity in
  the functional and the vector, and the induced map `Module.Dual R M ⊗[R] M → A*`.
* `TauCeti.ConvolutionDual.matrixCoefficientSubmodule`: the span of the matrix coefficients of `M`.
* `TauCeti.ConvolutionDual.matrixCoefficientSubalgebra`: the span of the matrix coefficients of a
  family of modules closed under tensor products and containing the trivial module, as a
  subalgebra of the convolution dual; for finite-dimensional modules over a field it is a
  subcoalgebra of the finite dual
  (`TauCeti.ConvolutionDual.isSubcoalgebra_matrixCoefficientSubalgebra`).

## References

* J. C. Jantzen, *Lectures on Quantum Groups*, Graduate Studies in Mathematics 6, AMS, 1996,
  Lemma 7.10 and §7.11.
* M. E. Sweedler, *Hopf Algebras*, W. A. Benjamin, 1969, Chapter VI.
-/

public section

open scoped TensorProduct

namespace TauCeti.ConvolutionDual

section Algebra

variable {R : Type*} (A : Type*) {M N : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
  [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M]
  [AddCommMonoid N] [Module R N] [Module A N] [IsScalarTower R A N]

/-- The matrix coefficient `a ↦ φ (a • m)` of a module `M` over `A`, attached to a functional
`φ` and a vector `m`, as an element of the convolution dual of `A`. -/
noncomputable def matrixCoefficient (φ : Module.Dual R M) (m : M) : ConvolutionDual R A :=
  WithConv.toConv (φ ∘ₗ (LinearMap.id : A →ₗ[R] A).smulRight m)

@[simp]
theorem matrixCoefficient_apply (φ : Module.Dual R M) (m : M) (a : A) :
    matrixCoefficient A φ m a = φ (a • m) := (rfl)

/-- The value of a matrix coefficient at the unit is the functional applied to the vector. -/
theorem matrixCoefficient_apply_one (φ : Module.Dual R M) (m : M) :
    matrixCoefficient A φ m 1 = φ m := by
  simp

/-- Matrix coefficients are bilinear in the functional and the vector. -/
noncomputable def matrixCoefficientBilinear :
    Module.Dual R M →ₗ[R] M →ₗ[R] ConvolutionDual R A :=
  LinearMap.mk₂ R (matrixCoefficient A)
    (fun φ ψ m => WithConv.ofConv_injective <| LinearMap.ext fun a => by simp)
    (fun r φ m => WithConv.ofConv_injective <| LinearMap.ext fun a => by simp)
    (fun φ m n => WithConv.ofConv_injective <| LinearMap.ext fun a => by simp)
    (fun r φ m => WithConv.ofConv_injective <| LinearMap.ext fun a => by
      simp [smul_comm a r m])

@[simp]
theorem matrixCoefficientBilinear_apply_apply (φ : Module.Dual R M) (m : M) :
    matrixCoefficientBilinear A φ m = matrixCoefficient A φ m := (rfl)

@[simp]
theorem matrixCoefficient_zero_left (m : M) : matrixCoefficient A (0 : Module.Dual R M) m = 0 :=
  (matrixCoefficientBilinear A).map_zero₂ m

@[simp]
theorem matrixCoefficient_zero_right (φ : Module.Dual R M) : matrixCoefficient A φ 0 = 0 :=
  (matrixCoefficientBilinear A φ).map_zero

@[simp]
theorem matrixCoefficient_add_left (φ ψ : Module.Dual R M) (m : M) :
    matrixCoefficient A (φ + ψ) m = matrixCoefficient A φ m + matrixCoefficient A ψ m :=
  (matrixCoefficientBilinear A).map_add₂ φ ψ m

@[simp]
theorem matrixCoefficient_add_right (φ : Module.Dual R M) (m n : M) :
    matrixCoefficient A φ (m + n) = matrixCoefficient A φ m + matrixCoefficient A φ n :=
  (matrixCoefficientBilinear A φ).map_add m n

@[simp]
theorem matrixCoefficient_smul_left (r : R) (φ : Module.Dual R M) (m : M) :
    matrixCoefficient A (r • φ) m = r • matrixCoefficient A φ m :=
  (matrixCoefficientBilinear A).map_smul₂ r φ m

@[simp]
theorem matrixCoefficient_smul_right (r : R) (φ : Module.Dual R M) (m : M) :
    matrixCoefficient A φ (r • m) = r • matrixCoefficient A φ m :=
  (matrixCoefficientBilinear A φ).map_smul r m

/-- The linear map `Module.Dual R M ⊗[R] M → A*` induced by the matrix coefficients. -/
noncomputable def matrixCoefficientTensor : Module.Dual R M ⊗[R] M →ₗ[R] ConvolutionDual R A :=
  TensorProduct.lift (matrixCoefficientBilinear A)

@[simp]
theorem matrixCoefficientTensor_tmul (φ : Module.Dual R M) (m : M) :
    matrixCoefficientTensor A (φ ⊗ₜ m) = matrixCoefficient A φ m := (rfl)

/-- Matrix coefficients are natural in module maps: transporting the functional back along an
`A`-linear map gives the matrix coefficient at the image vector. -/
@[simp]
theorem matrixCoefficient_comp (g : M →ₗ[A] N) (ψ : Module.Dual R N) (m : M) :
    matrixCoefficient A (ψ ∘ₗ g.restrictScalars R) m = matrixCoefficient A ψ (g m) :=
  WithConv.ofConv_injective <| LinearMap.ext fun a => by simp

/-- Over a finite basis `b` of `M`, a matrix coefficient evaluated at a product is
`c_{φ,m}(x y) = ∑ᵢ c_{φ,bᵢ}(x) c_{bᵢ*,m}(y)`. -/
theorem matrixCoefficient_apply_mul {ι : Type*} [Fintype ι] (b : Module.Basis ι R M)
    (φ : Module.Dual R M) (m : M) (x y : A) :
    matrixCoefficient A φ m (x * y) =
      ∑ i, matrixCoefficient A φ (b i) x * matrixCoefficient A (b.coord i) m y := by
  have h : x • y • m = ∑ i, b.repr (y • m) i • x • b i := by
    conv_lhs => rw [← b.sum_repr (y • m), Finset.smul_sum]
    simp_rw [smul_comm x]
  simp [mul_smul, h, mul_comm]

/-- Transposing multiplication sends a matrix coefficient to the image of
`∑ᵢ c_{φ,bᵢ} ⊗ c_{bᵢ*,m}` in the dual of `A ⊗ A`, for any finite basis `b` of `M`. -/
theorem ofConv_matrixCoefficient_comp_mul' {ι : Type*} [Fintype ι] (b : Module.Basis ι R M)
    (φ : Module.Dual R M) (m : M) :
    (matrixCoefficient A φ m).ofConv ∘ₗ LinearMap.mul' R A =
      TensorProduct.dualDistrib R A A
        (∑ i, (matrixCoefficient A φ (b i)).ofConv ⊗ₜ
          (matrixCoefficient A (b.coord i) m).ofConv) := by
  refine TensorProduct.ext' fun x y => ?_
  have := matrixCoefficient_apply_mul A b φ m x y
  simp only [matrixCoefficient_apply] at this
  simp [map_sum, TensorProduct.dualDistrib_apply, this]

/-- The span of the matrix coefficients of an `A`-module `M` in the convolution dual of `A`. -/
noncomputable def matrixCoefficientSubmodule (R A M : Type*) [CommSemiring R] [Semiring A]
    [Algebra R A] [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M] :
    Submodule R (ConvolutionDual R A) :=
  Submodule.span R (Set.range fun p : Module.Dual R M × M => matrixCoefficient A p.1 p.2)

/-- The matrix coefficient submodule is the span of all matrix coefficients. -/
theorem matrixCoefficientSubmodule_def :
    matrixCoefficientSubmodule R A M =
      Submodule.span R (Set.range fun p : Module.Dual R M × M => matrixCoefficient A p.1 p.2) :=
  (rfl)

/-- A matrix coefficient belongs to the span of all matrix coefficients. -/
@[simp]
theorem matrixCoefficient_mem_submodule (φ : Module.Dual R M) (m : M) :
    matrixCoefficient A φ m ∈ matrixCoefficientSubmodule R A M :=
  Submodule.subset_span ⟨(φ, m), rfl⟩

/-- The span of the matrix coefficients is the smallest submodule containing all of them. -/
theorem matrixCoefficientSubmodule_le {P : Submodule R (ConvolutionDual R A)}
    (hP : ∀ (φ : Module.Dual R M) (m : M), matrixCoefficient A φ m ∈ P) :
    matrixCoefficientSubmodule R A M ≤ P :=
  Submodule.span_le.mpr <| by
    rintro _ ⟨⟨φ, m⟩, rfl⟩
    exact hP φ m

/-- The span of the matrix coefficients lies in a submodule iff that submodule contains each
matrix coefficient. -/
theorem matrixCoefficientSubmodule_le_iff {P : Submodule R (ConvolutionDual R A)} :
    matrixCoefficientSubmodule R A M ≤ P ↔
      ∀ (φ : Module.Dual R M) (m : M), matrixCoefficient A φ m ∈ P :=
  ⟨fun hP φ m => hP (matrixCoefficient_mem_submodule A φ m), matrixCoefficientSubmodule_le A⟩

/-- The span of the matrix coefficients is the range of the induced map on
`Module.Dual R M ⊗[R] M`. -/
theorem range_matrixCoefficientTensor :
    LinearMap.range (matrixCoefficientTensor (R := R) (M := M) A) =
      matrixCoefficientSubmodule R A M := by
  rw [LinearMap.range_eq_map, ← TensorProduct.span_tmul_eq_top, Submodule.map_span,
    matrixCoefficientSubmodule_def]
  congr 1
  ext c
  simp

/-- An element of the convolution dual lies in the span of the matrix coefficients iff it is the
image of a tensor under `matrixCoefficientTensor`. -/
theorem mem_matrixCoefficientSubmodule_iff {c : ConvolutionDual R A} :
    c ∈ matrixCoefficientSubmodule R A M ↔
      ∃ t : Module.Dual R M ⊗[R] M, matrixCoefficientTensor A t = c := by
  rw [← range_matrixCoefficientTensor, LinearMap.mem_range]

/-- A property of the convolution dual holding on all matrix coefficients of `M`, preserved by
`0`, addition and scalar multiplication, holds on the span of the matrix coefficients. -/
@[elab_as_elim]
theorem matrixCoefficientSubmodule_induction {P : (c : ConvolutionDual R A) →
      c ∈ matrixCoefficientSubmodule R A M → Prop}
    (coeff : ∀ φ m,
      P (matrixCoefficient A φ m) (matrixCoefficient_mem_submodule A φ m))
    (zero : P 0 (Submodule.zero_mem _))
    (add : ∀ c d hc hd, P c hc → P d hd → P (c + d) (Submodule.add_mem _ hc hd))
    (smul : ∀ (r : R) c hc, P c hc → P (r • c) (Submodule.smul_mem _ r hc))
    {c : ConvolutionDual R A} (hc : c ∈ matrixCoefficientSubmodule R A M) : P c hc := by
  induction hc using Submodule.span_induction with
  | mem c hc =>
    obtain ⟨⟨φ, m⟩, rfl⟩ := hc
    exact coeff φ m
  | zero => exact zero
  | add c d hc hd ihc ihd => exact add c d hc hd ihc ihd
  | smul r c hc ih => exact smul r c hc ih

/-- The span of the matrix coefficients of a finite projective module is finite. -/
instance [Module.Finite R M] [Module.Projective R M] :
    Module.Finite R (matrixCoefficientSubmodule R A M) := by
  rw [← range_matrixCoefficientTensor]
  exact Module.Finite.range _

/-- A quotient of `M` has no new matrix coefficients. -/
theorem matrixCoefficientSubmodule_le_of_surjective (g : M →ₗ[A] N)
    (hg : Function.Surjective g) :
    matrixCoefficientSubmodule R A N ≤ matrixCoefficientSubmodule R A M :=
  matrixCoefficientSubmodule_le A fun ψ n => by
    obtain ⟨m, rfl⟩ := hg n
    rw [← matrixCoefficient_comp]
    exact matrixCoefficient_mem_submodule A _ _

/-- Isomorphic modules have the same matrix coefficients. -/
theorem matrixCoefficientSubmodule_congr (e : M ≃ₗ[A] N) :
    matrixCoefficientSubmodule R A M = matrixCoefficientSubmodule R A N :=
  le_antisymm (matrixCoefficientSubmodule_le_of_surjective A e.symm.toLinearMap e.symm.surjective)
    (matrixCoefficientSubmodule_le_of_surjective A e.toLinearMap e.surjective)

/-- The matrix coefficient of a product of modules at `(m, n)`, for the functional `φ` on the first
factor plus `ψ` on the second, is `c_{φ,m} + c_{ψ,n}`. -/
@[simp]
theorem matrixCoefficient_coprod (φ : Module.Dual R M) (ψ : Module.Dual R N) (m : M) (n : N) :
    matrixCoefficient A (φ.coprod ψ) (m, n) = matrixCoefficient A φ m + matrixCoefficient A ψ n :=
  WithConv.ofConv_injective <| LinearMap.ext fun a => by simp

/-- The matrix coefficients of a product of modules span the sum of the spaces of matrix
coefficients of the factors. -/
theorem matrixCoefficientSubmodule_prod :
    matrixCoefficientSubmodule R A (M × N) =
      matrixCoefficientSubmodule R A M ⊔ matrixCoefficientSubmodule R A N := by
  refine le_antisymm (matrixCoefficientSubmodule_le A fun φ p => ?_)
    (sup_le
      (matrixCoefficientSubmodule_le_of_surjective A (LinearMap.fst A M N) Prod.fst_surjective)
      (matrixCoefficientSubmodule_le_of_surjective A (LinearMap.snd A M N) Prod.snd_surjective))
  obtain ⟨m, n⟩ := p
  rw [← LinearMap.coprod_comp_inl_inr φ, matrixCoefficient_coprod]
  exact Submodule.add_mem_sup (matrixCoefficient_mem_submodule A _ _)
    (matrixCoefficient_mem_submodule A _ _)

/-- If submodules `p k` span `M`, every matrix coefficient of `M` is a sum of matrix coefficients
of the `p k`. -/
theorem matrixCoefficientSubmodule_le_iSup_of_iSup_eq_top {κ : Sort*} {p : κ → Submodule A M}
    (hp : ⨆ k, p k = ⊤) :
    matrixCoefficientSubmodule R A M ≤ ⨆ k, matrixCoefficientSubmodule R A (p k) := by
  refine matrixCoefficientSubmodule_le A fun φ m => ?_
  have hm : m ∈ ⨆ k, p k := hp ▸ Submodule.mem_top
  induction hm using Submodule.iSup_induction' with
  | mem k m hm =>
    have h := matrixCoefficient_comp A (p k).subtype φ ⟨m, hm⟩
    simp only [Submodule.subtype_apply] at h
    rw [← h]
    exact (le_iSup (fun k => matrixCoefficientSubmodule R A (p k)) k)
      (matrixCoefficient_mem_submodule A _ _)
  | zero => simp
  | add m n _ _ hm hn => simpa using Submodule.add_mem _ hm hn

/-- The matrix coefficients of a finite free module span a subcoalgebra of the finite dual: over a
finite basis `b`, the transposed product of `c_{φ,m}` is the pairing of
`∑ᵢ c_{φ,bᵢ} ⊗ c_{bᵢ*,m}`. -/
theorem isSubcoalgebra_matrixCoefficientSubmodule [Module.Free R M] [Module.Finite R M] :
    IsSubcoalgebra (matrixCoefficientSubmodule R A M) := by
  rw [isSubcoalgebra_iff_le_comap]
  refine matrixCoefficientSubmodule_le A fun φ m => ?_
  let b := Module.Free.chooseBasis R M
  refine ⟨∑ i, ⟨_, matrixCoefficient_mem_submodule A φ (b i)⟩ ⊗ₜ
    ⟨_, matrixCoefficient_mem_submodule A (b.coord i) m⟩, ?_⟩
  simp [LinearMap.dualMap_apply', ofConv_matrixCoefficient_comp_mul' A b φ m]

end Algebra

section Field

variable {K : Type*} (A : Type*) {M N : Type*} [Field K] [Semiring A] [Algebra K A]
  [AddCommGroup M] [Module K M] [Module A M] [IsScalarTower K A M]
  [AddCommGroup N] [Module K N] [Module A N] [IsScalarTower K A N]

/-- Over a field, every matrix coefficient `c_{φ,m}` of `M` is a matrix coefficient `c_{ψ,g m}` of
any module `N` into which `M` embeds by `g`: the functional `φ` extends along `g`. -/
theorem exists_matrixCoefficient_eq_of_injective (g : M →ₗ[A] N) (hg : Function.Injective g)
    (φ : Module.Dual K M) (m : M) :
    ∃ ψ : Module.Dual K N, matrixCoefficient A ψ (g m) = matrixCoefficient A φ m := by
  obtain ⟨r, hr⟩ := (g.restrictScalars K).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hg)
  refine ⟨φ ∘ₗ r, ?_⟩
  rw [← matrixCoefficient_comp, LinearMap.comp_assoc, hr, LinearMap.comp_id]

/-- Over a field, a submodule of `N`, or any module embedding into `N`, has no new matrix
coefficients: every functional extends along an injective linear map. -/
theorem matrixCoefficientSubmodule_le_of_injective (g : M →ₗ[A] N) (hg : Function.Injective g) :
    matrixCoefficientSubmodule K A M ≤ matrixCoefficientSubmodule K A N :=
  matrixCoefficientSubmodule_le A fun φ m =>
    have ⟨ψ, h⟩ := exists_matrixCoefficient_eq_of_injective A g hg φ m
    h ▸ matrixCoefficient_mem_submodule A ψ (g m)

/-- If the product of any two members of a nonempty family `M` of modules embeds into a member,
every element of the span of the matrix coefficients of the family is a single matrix coefficient
`c_{φ,m}` of a member: the sum `c_{φ,m} + c_{ψ,n}` is the matrix coefficient at `(m, n)` of the
product. -/
theorem exists_matrixCoefficient_eq_of_mem_iSup {ι : Type*} [Nonempty ι] {M : ι → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)] [∀ i, Module A (M i)]
    [∀ i, IsScalarTower K A (M i)]
    (hprod : ∀ i j, ∃ k, ∃ f : M i × M j →ₗ[A] M k, Function.Injective f)
    {c : ConvolutionDual K A} (hc : c ∈ ⨆ i, matrixCoefficientSubmodule K A (M i)) :
    ∃ i, ∃ (φ : Module.Dual K (M i)) (m : M i), matrixCoefficient A φ m = c := by
  let S : Submodule K (ConvolutionDual K A) :=
    { carrier := {c | ∃ i, ∃ (φ : Module.Dual K (M i)) (m : M i), matrixCoefficient A φ m = c}
      add_mem' := by
        rintro _ _ ⟨i, φ, m, rfl⟩ ⟨j, ψ, n, rfl⟩
        obtain ⟨k, f, hf⟩ := hprod i j
        obtain ⟨χ, h⟩ := exists_matrixCoefficient_eq_of_injective A f hf (φ.coprod ψ) (m, n)
        exact ⟨k, χ, f (m, n), h.trans (matrixCoefficient_coprod A φ ψ m n)⟩
      zero_mem' := ⟨Classical.arbitrary ι, 0, 0, matrixCoefficient_zero_left A 0⟩
      smul_mem' := by
        rintro a _ ⟨i, φ, m, rfl⟩
        exact ⟨i, a • φ, m, matrixCoefficient_smul_left A a φ m⟩ }
  exact (iSup_le fun i => matrixCoefficientSubmodule_le A fun φ m => ⟨i, φ, m, rfl⟩ :
    ⨆ i, matrixCoefficientSubmodule K A (M i) ≤ S) hc

/-- In a subcoalgebra of the finite dual containing the matrix coefficients of `M`, the
comultiplication of a matrix coefficient is `Δ(c_{φ,m}) = ∑ᵢ c_{φ,bᵢ} ⊗ c_{bᵢ*,m}` over any
finite basis `b` of `M`. -/
theorem IsSubcoalgebra.comul_matrixCoefficient {C : Submodule K (ConvolutionDual K A)}
    (hC : IsSubcoalgebra C) (hM : matrixCoefficientSubmodule K A M ≤ C) {ι : Type*} [Fintype ι]
    (b : Module.Basis ι K M) (φ : Module.Dual K M) (m : M) :
    hC.comul ⟨matrixCoefficient A φ m, hM (matrixCoefficient_mem_submodule A φ m)⟩ =
      ∑ i, ⟨matrixCoefficient A φ (b i), hM (matrixCoefficient_mem_submodule A φ (b i))⟩ ⊗ₜ
        ⟨matrixCoefficient A (b.coord i) m,
          hM (matrixCoefficient_mem_submodule A (b.coord i) m)⟩ := by
  rw [hC.comul_eq_iff, ofConv_matrixCoefficient_comp_mul' A b φ m]
  simp

end Field

section Bialgebra

open BialgebraModule

variable {R : Type*} (H : Type*) {M N : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H]
  [AddCommMonoid M] [Module R M] [Module H M] [IsScalarTower R H M]
  [AddCommMonoid N] [Module R N] [Module H N] [IsScalarTower R H N]

/-- The convolution product of two matrix coefficients is the matrix coefficient of the
coproduct tensor product module: `c_{φ,m} * c_{ψ,n} = c_{φ⊗ψ, m⊗n}`. -/
theorem matrixCoefficient_mul (φ : Module.Dual R M) (ψ : Module.Dual R N) (m : M) (n : N) :
    matrixCoefficient H φ m * matrixCoefficient H ψ n =
      matrixCoefficient H
        (TensorProduct.dualDistrib R M N (φ ⊗ₜ ψ) ∘ₗ (tensorEquiv R H M N).toLinearMap)
        (tmul R H m n) := by
  refine WithConv.ofConv_injective <| LinearMap.ext fun x => ?_
  let 𝓡 := Coalgebra.Repr.arbitrary R x
  -- Unfold `ofConv` back to the `WithConv` coercion `⇑c = ⇑c.ofConv`, so that
  -- `Coalgebra.Repr.convMul_apply` applies to the convolution product.
  change (matrixCoefficient H φ m * matrixCoefficient H ψ n) x = _
  rw [𝓡.convMul_apply, matrixCoefficient_apply, smul_tmul_eq_sum 𝓡]
  simp [map_sum, TensorProduct.dualDistrib_apply]

/-- The unit of the convolution dual, the counit of `H`, is the matrix coefficient of the
trivial module at `1`. -/
theorem one_eq_matrixCoefficient :
    (1 : ConvolutionDual R H) =
      matrixCoefficient H (trivialEquiv R H).toLinearMap ((trivialEquiv R H).symm 1) :=
  WithConv.ofConv_injective <| LinearMap.ext fun x => by
    simp [LinearMap.convOne_def]

/-- The product of the spans of the matrix coefficients of two modules lies in the span of
the matrix coefficients of their coproduct tensor product. -/
theorem matrixCoefficientSubmodule_mul_le :
    matrixCoefficientSubmodule R H M * matrixCoefficientSubmodule R H N ≤
      matrixCoefficientSubmodule R H (Tensor R H M N) := by
  rw [matrixCoefficientSubmodule, matrixCoefficientSubmodule, Submodule.span_mul_span,
    Submodule.span_le]
  rintro _ ⟨_, ⟨⟨φ, m⟩, rfl⟩, _, ⟨⟨ψ, n⟩, rfl⟩, rfl⟩
  dsimp only
  rw [matrixCoefficient_mul]
  exact matrixCoefficient_mem_submodule H _ _

/-- The scalars of the convolution dual are matrix coefficients of the trivial module. -/
theorem one_le_matrixCoefficientSubmodule_trivial :
    1 ≤ matrixCoefficientSubmodule R H (Trivial R H) := by
  rw [Submodule.one_le, one_eq_matrixCoefficient]
  exact matrixCoefficient_mem_submodule H _ _

end Bialgebra

section Family

open BialgebraModule

variable {K H ι : Type*} [Field K] [Semiring H] [Bialgebra K H] {M : ι → Type*}
  [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)] [∀ i, Module H (M i)]
  [∀ i, IsScalarTower K H (M i)]

/-- If the trivial module embeds into a member of the family `M`, the unit of the convolution
dual, the counit of `H`, belongs to the span of the matrix coefficients of the family. -/
theorem one_mem_iSup_matrixCoefficientSubmodule
    (hunit : ∃ i, ∃ f : Trivial K H →ₗ[H] M i, Function.Injective f) :
    (1 : ConvolutionDual K H) ∈ ⨆ i, matrixCoefficientSubmodule K H (M i) := by
  obtain ⟨i, f, hf⟩ := hunit
  exact (le_iSup (fun i => matrixCoefficientSubmodule K H (M i)) i)
    (matrixCoefficientSubmodule_le_of_injective H f hf
      (Submodule.one_le.mp (one_le_matrixCoefficientSubmodule_trivial H)))

/-- If the coproduct tensor product of any two members of the family `M` embeds into a member,
the span of the matrix coefficients of the family is closed under convolution. -/
theorem mul_mem_iSup_matrixCoefficientSubmodule
    (htensor : ∀ i j, ∃ k, ∃ f : Tensor K H (M i) (M j) →ₗ[H] M k, Function.Injective f)
    {c d : ConvolutionDual K H} (hc : c ∈ ⨆ i, matrixCoefficientSubmodule K H (M i))
    (hd : d ∈ ⨆ i, matrixCoefficientSubmodule K H (M i)) :
    c * d ∈ ⨆ i, matrixCoefficientSubmodule K H (M i) := by
  suffices h : (⨆ i, matrixCoefficientSubmodule K H (M i)) *
      (⨆ i, matrixCoefficientSubmodule K H (M i)) ≤ ⨆ i, matrixCoefficientSubmodule K H (M i) from
    h (Submodule.mul_mem_mul hc hd)
  rw [Submodule.iSup_mul]
  refine iSup_le fun i => ?_
  rw [Submodule.mul_iSup]
  refine iSup_le fun j => ?_
  obtain ⟨k, f, hf⟩ := htensor i j
  exact (matrixCoefficientSubmodule_mul_le H).trans <|
    (matrixCoefficientSubmodule_le_of_injective H f hf).trans <|
      le_iSup (fun i => matrixCoefficientSubmodule K H (M i)) k

/-- The span of the matrix coefficients of a family `M` of modules, as a subalgebra of the
convolution dual, when the trivial module and the coproduct tensor product of any two members of
the family embed into members of the family. -/
noncomputable def matrixCoefficientSubalgebra
    (hunit : ∃ i, ∃ f : Trivial K H →ₗ[H] M i, Function.Injective f)
    (htensor : ∀ i j, ∃ k, ∃ f : Tensor K H (M i) (M j) →ₗ[H] M k, Function.Injective f) :
    Subalgebra K (ConvolutionDual K H) :=
  (⨆ i, matrixCoefficientSubmodule K H (M i)).toSubalgebra
    (one_mem_iSup_matrixCoefficientSubmodule hunit)
    fun _ _ => mul_mem_iSup_matrixCoefficientSubmodule htensor

variable (hunit : ∃ i, ∃ f : Trivial K H →ₗ[H] M i, Function.Injective f)
  (htensor : ∀ i j, ∃ k, ∃ f : Tensor K H (M i) (M j) →ₗ[H] M k, Function.Injective f)

/-- As a submodule, the subalgebra spanned by the matrix coefficients of the family `M` is the
span of these matrix coefficients. -/
@[simp]
theorem toSubmodule_matrixCoefficientSubalgebra :
    Subalgebra.toSubmodule (matrixCoefficientSubalgebra hunit htensor) =
      ⨆ i, matrixCoefficientSubmodule K H (M i) :=
  Submodule.toSubalgebra_toSubmodule _ _ _

/-- Membership in the subalgebra spanned by the matrix coefficients of the family `M` is
membership in the span of these matrix coefficients. -/
@[simp]
theorem mem_matrixCoefficientSubalgebra {c : ConvolutionDual K H} :
    c ∈ matrixCoefficientSubalgebra hunit htensor ↔
      c ∈ ⨆ i, matrixCoefficientSubmodule K H (M i) :=
  Submodule.mem_toSubalgebra

/-- Every matrix coefficient of a member of the family belongs to the subalgebra it spans. -/
@[simp high]
theorem matrixCoefficient_mem_matrixCoefficientSubalgebra (i : ι) (φ : Module.Dual K (M i))
    (m : M i) : matrixCoefficient H φ m ∈ matrixCoefficientSubalgebra hunit htensor :=
  (mem_matrixCoefficientSubalgebra hunit htensor).mpr <|
    (le_iSup (fun i => matrixCoefficientSubmodule K H (M i)) i)
      (matrixCoefficient_mem_submodule H φ m)

/-- The subalgebra spanned by the matrix coefficients of the family `M` lies in a subalgebra `D`
iff `D` contains every matrix coefficient of every member of the family. -/
theorem matrixCoefficientSubalgebra_le_iff {D : Subalgebra K (ConvolutionDual K H)} :
    matrixCoefficientSubalgebra hunit htensor ≤ D ↔
      ∀ i (φ : Module.Dual K (M i)) (m : M i), matrixCoefficient H φ m ∈ D := by
  rw [← Subalgebra.toSubmodule.le_iff_le, toSubmodule_matrixCoefficientSubalgebra,
    iSup_le_iff]
  exact forall_congr' fun _ => matrixCoefficientSubmodule_le_iff H

/-- The span of the matrix coefficients of a family of finite-dimensional modules closed under the
trivial module and tensor products is a subcoalgebra of the finite dual, hence a bialgebra by
`TauCeti.ConvolutionDual.IsSubcoalgebra.bialgebra`. -/
theorem isSubcoalgebra_matrixCoefficientSubalgebra [∀ i, FiniteDimensional K (M i)] :
    IsSubcoalgebra (Subalgebra.toSubmodule (matrixCoefficientSubalgebra hunit htensor)) := by
  rw [toSubmodule_matrixCoefficientSubalgebra]
  exact IsSubcoalgebra.iSup fun _ => isSubcoalgebra_matrixCoefficientSubmodule H

end Family

end TauCeti.ConvolutionDual
