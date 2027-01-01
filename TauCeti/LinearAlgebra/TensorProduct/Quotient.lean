/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Module.Projective
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Lift
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.RingTheory.IsTensorProduct
public import Mathlib.RingTheory.QuotSMulTop
public import TauCeti.Algebra.Module.LinearMap.CompHom
public import TauCeti.Algebra.Module.Submodule.RestrictScalars
public import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension
public import TauCeti.LinearAlgebra.TensorProduct.Submodule.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.LinearAlgebra.Dual.Divisibility
import TauCeti.LinearAlgebra.Isomorphisms
import TauCeti.LinearAlgebra.Quotient.Basic
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# Cokernels commute with tensor products, heterobasically

Tensoring is right exact: for a linear map `f : M' → M` and a module `N`, the cokernel of
`f ⊗ 𝟙 N` is `(M ⧸ range f) ⊗ N`. Mathlib proves this over a commutative ring, as the exactness
of the tensored pair (`rTensor_exact`) and as the isomorphism `LinearMap.rTensor.equiv`. When
`M'` and `M` are modules over an `R`-algebra `A` and `f` is `A`-linear, the comparison isomorphism
is `A`-linear for the module structure of `TensorProduct.AlgebraTensorModule` on the left factor,
and this file records that heterobasic form.

For the cokernel `M ⧸ rM = QuotSMulTop r M` of multiplication by a scalar `r`, the base change
`A ⊗[R] (M ⧸ rM)` is the cokernel of multiplication by the image of `r` on `A ⊗[R] M`. When `r`
maps to `0` in `A` that cokernel is all of `A ⊗[R] M`, so the base change of the quotient map
`M → M ⧸ rM` is bijective (`QuotSMulTop.baseChange_mkQ_bijective`), and `A ⊗[R] M` is finitely
generated over `A` as soon as `M ⧸ rM` is finitely generated over `R`
(`QuotSMulTop.finite_baseChange`). For `R = ℤ` and a ring `A` of characteristic `ℓ`, this says
that `A ⊗[ℤ] M` only depends on `M ⧸ ℓM`, and is finitely generated when `M ⧸ ℓM` is finite
(`TauCeti.finite_baseChange_of_finite_quotSMulTop`), even when `M` is not finitely generated.

For a map of modules over a commutative ring, the same right exactness identifies scalar
extension of its cokernel with the cokernel of its scalar extension. This is the module form of
Stacks Project, Lemma 10.12.10, [Tag 00DF](https://stacks.math.columbia.edu/tag/00DF).

The heterobasic version is what identifies the base change of a module presented by generators
and relations over a noncommutative algebra `A` with the module presented by the base-changed
relations, for instance the rationalisation of a module over an integral group ring `ℤ_p[G]`.

## Main definitions

* `TensorProduct.AlgebraTensorModule.quotientRangeTensorEquiv`: the `A`-linear
  isomorphism `(M ⧸ range f) ⊗[R] N ≃ₗ[A] (M ⊗[R] N) ⧸ range (f ⊗ 𝟙 N)`.
* `TensorProduct.AlgebraTensorModule.tensorQuotEquivQuotMapSMul`: the `S`-linear isomorphism
  `N ⊗[R] (R ⧸ I) ≃ N ⧸ I S • N` for an `S`-module `N`.
* `LinearMap.cokernelBaseChangeEquiv`: the `S`-linear isomorphism
  `S ⊗[R] cokernel f ≃ₗ[S] cokernel (S ⊗[R] f)`.
* `TensorProduct.quotTensorQuotEquivQuotSup`: the `R`-linear isomorphism
  `(R ⧸ I) ⊗[R] (R ⧸ J) ≃ₗ[R] R ⧸ (I ⊔ J)`, with its values on representatives.
* `TensorProduct.quotTensorQuotEquivQuotQuot`: for `I • M ≤ P`, the `R ⧸ I`-linear isomorphism
  `(R ⧸ I) ⊗[R] (M ⧸ P) ≃ₗ[R ⧸ I] (M ⧸ I • M) ⧸ (P ⧸ I • M)`, with its values on representatives.
* `TensorProduct.quotientComapEquivOfSupEqTop`: the `R`-linear isomorphism
  `(M ⧸ f⁻¹ P) ⊗[R] (N ⧸ g⁻¹ Q) ≃ₗ[R] (M' ⧸ P) ⊗[R] (N' ⧸ Q)` for linear maps `f` and `g` whose
  ranges span the targets together with `P` and `Q`, with its values on representatives.
* `TauCeti.submoduleQuotSMulOrderIso`: the order isomorphism between the `R`-submodules of
  `M ⧸ I • M` and the `R ⧸ I`-submodules of `(R ⧸ I) ⊗[R] M`;
  `TauCeti.one_tmul_mem_submoduleQuotSMulOrderIso_iff` says that `1 ⊗ x` lies in the
  submodule attached to `N` exactly when the class of `x` lies in `N`.
* `Ideal.quotSMulTopBaseChangeEquiv`: for an ideal `J` of an `R`-algebra `S`, the `S ⧸ J`-linear
  isomorphism `(S ⊗[R] M) ⧸ J • (S ⊗[R] M) ≃ (S ⧸ J) ⊗[R] M`, with its values on representatives.

## Main results

* `LinearMap.finrank_quotient_range_rTensor_sup_range_lTensor`: over a field, the joint cokernel
  `(M ⊗ N) ⧸ (range (f ⊗ 1) + range (1 ⊗ g))` has dimension `dim (M ⧸ range f) * dim (N ⧸ range g)`.
* `IsBaseChange.iff_of_surjective_algebraMap`: for a surjection `R → S` with kernel `I`, a map
  `M → N` is a base change to `S` exactly when it is surjective with kernel `I • M`.
* `LinearMap.isBaseChange_toLinearMapOfCompHom`: a semilinear surjection `M → N` over a surjection
  `R → S` with kernel `I` is a base change to `S` when its kernel is contained in `I • M`.
* `LinearMap.tensorQuotKerEquivOfSurjective`: a semilinear surjection `f : M → N` over a surjection
  `R → S` induces an isomorphism `S ⊗[R] (M ⧸ ker f) ≃ N`.
* `IsBaseChange.quotient_iff`: scalar change to `R ⧸ I` is equivalent to surjectivity with
  kernel `I • M`; in particular `M → M ⧸ I M` is the base change to `R ⧸ I`
  (`Ideal.isBaseChange_mkQ_smul_top`).
* `Ideal.rTensor_mkₐ_mem_span_image_iff`: a submodule of `S ⊗[R] M` containing `J • (S ⊗[R] M)` is
  the inverse image of the span of its image in `(S ⧸ J) ⊗[R] M`.
* `TensorProduct.quotientScalarEquiv`: compare tensor products over `R / I` and `R` when
  both factors carry the quotient action, with pure-tensor and naturality laws.
* `TensorProduct.quotient_tensor_bijective` and `TensorProduct.quotient_map_tensor_bijective`:
  tensoring a quotient map is bijective when the quotient ideal kills the other factor.
* `TensorProduct.exists_one_tmul_eq`: every element of `(R ⧸ I) ⊗ M` is `1 ⊗ x`.
* `TensorProduct.one_tmul_eq_zero_iff_exists_smul_eq`: `1 ⊗ x` vanishes in
  `(R ⧸ (r)) ⊗ M` exactly when `x` is a multiple of `r`.
* `TensorProduct.surjective_piRight_comp_mkSemilinear` and
  `TensorProduct.exact_smul_piRight_comp_mkSemilinear`: the reduction `x ↦ (1 ⊗ x_i)_i` of a finite
  product `Π i, M i` modulo an ideal is onto, and modulo `(r)` its kernel is `r` times the product.
* `TensorProduct.ker_smul_top_le_ker_mk_one`: for an `R`-algebra `S` and `I` the kernel of
  `R → S`, the map `x ↦ 1 ⊗ x` from `M` to `S ⊗[R] M` kills `I • M`.
* `TensorProduct.ker_mk_one_of_surjective`: if `R → S` is surjective with kernel `I`, then
  `x ↦ 1 ⊗ x` from `M` to `S ⊗[R] M` has kernel `I M`.
* `TensorProduct.mk_one_bijective_of_ker_le_annihilator`: if `R → S` is surjective and its
  kernel annihilates `M`, then `x ↦ 1 ⊗ x` is a bijection `M → S ⊗[R] M`.
* `TensorProduct.ker_map_mkQ_le_iff`: the kernel of `M ⊗ N → (M ⧸ P) ⊗ (N ⧸ Q)` is spanned by the
  pure tensors with first factor in `P` or second factor in `Q`.
* `LinearMap.cokernel_baseChange_square` and
  `LinearMap.liftQ_baseChange_comp_cokernelBaseChangeEquiv_symm`: `cokernelBaseChangeEquiv` is
  compatible with the quotient maps and with maps induced out of the cokernel.
* `LinearMap.exact_lTensor_quotient_span_singleton`: if `a : M → N` and `b : N → M` compose in
  both orders to multiplication by `r`, and `r` is regular on `M`, then the reductions of `b` and
  `a` modulo `r` form an exact pair.
* `LinearMap.exact_lTensor_of_ker_eq_span_singleton`: the same exactness after scalar extension
  to any quotient of `R` by `(r)`, such as the residue field of a discrete valuation ring.
* `LinearMap.exact_comp_baseChange_quotient_span_singleton`: under the same hypotheses, with `r`
  regular on `R` and `N` projective, the `R ⧸ (r)`-duals of these reductions form an exact pair.
* `LinearMap.baseChange_quotient_eq_zero_iff`: the base change of a linear map to `R ⧸ J`
  vanishes exactly when its range lies in `J` times its target.
* `TensorProduct.AlgebraTensorModule.ker_rTensor_mkQ`: the kernel of the tensored
  quotient map `mkQ ⊗ 𝟙 N` is the range of `f ⊗ 𝟙 N`.
* `TensorProduct.AlgebraTensorModule.rTensor_mkQ_surjective`: the tensored quotient map
  is surjective.
* `TensorProduct.AlgebraTensorModule.ker_lTensor_mkQ_smul_top` and
  `TensorProduct.AlgebraTensorModule.ker_rTensor_mkQ_smul_top`: tensoring the quotient map by a
  scalar on either factor has kernel the multiples of that scalar.
* `TensorProduct.AlgebraTensorModule.ker_lTensor_mkQ_ideal_smul_top`: tensoring the quotient map
  `M → M ⧸ I M` by `N` has kernel `(I S) (N ⊗[R] M)`.
* `TensorProduct.AlgebraTensorModule.tensorQuotientEquiv_comp_lTensor_mapQ`: Mathlib's
  `M ⊗[R] (N ⧸ n) ≃ (M ⊗[R] N) ⧸ (M ⊗ n)` is natural in the pair `(N, n)`.
* `TensorProduct.AlgebraTensorModule.range_lTensor_subtype_smul_top_le`: the image of
  `N ⊗[R] I M` in `N ⊗[R] M` lies in `J (N ⊗[R] M)` when `I S ≤ J`.
* `Submodule.baseChange_eq_top_iff_subsingleton`: the extension of scalars of `p ≤ M` to `A` is
  all of `A ⊗[R] M` exactly when `A ⊗[R] (M ⧸ p) = 0`.
* `Submodule.rTensor_mkQ_apply_eq_zero_iff`: an element of `M ⊗[R] Q` vanishes in
  `(M ⧸ p) ⊗[R] Q` exactly when it comes from `p ⊗[R] Q`, for `Q` an additive commutative monoid.
* `Submodule.lTensor_mkQ_smul_top_eq_zero_iff`: the kernel of `A ⊗[R] M → A ⊗[R] (M ⧸ J M)` is
  `(J A) (A ⊗[R] M)`, for an ideal `J` of `R`.
* `Submodule.rTensor_mkQ_bijective`: if `p.subtype.rTensor N = 0`, then `p.mkQ.rTensor N` is
  bijective.
* `Submodule.baseChange_mkQ_bijective`: if `1 ⊗ x = 0` in `S ⊗[R] M` for all `x ∈ p`, then
  `p.mkQ.baseChange S` is bijective.
* `QuotSMulTop.baseChange_mkQ_bijective`: if `r` maps to `0` in `A`, the base change of
  `M → M ⧸ rM` to `A` is bijective.
* `QuotSMulTop.finite_baseChange`: if `r` maps to `0` in `A` and `M ⧸ rM` is finitely generated,
  then so is `A ⊗[R] M`.
* `TauCeti.finite_baseChange_of_finite_quotSMulTop`: in characteristic `ℓ`, `k ⊗_ℤ V` is finitely
  generated over `k` when `V ⧸ ℓV` is finite.
* `LinearMap.exact_smul_lTensor`, `LinearMap.exact_smul_rTensor`: tensoring preserves exactness of
  `(r • ·)` followed by a surjective linear map.
* `LinearMap.lTensor_bijective_of_exact_smul`, `LinearMap.rTensor_bijective_of_exact_smul`: a
  reduction modulo `r` becomes bijective after tensoring with a module killed by `r`.

## References

* [ShortProof]: `grh-lean`,
  https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207,
  file `src/Lib/PadicComparison/Descent/AlmostDescent.lean`
  (`New.Variety.tensorPush_quotient_ne_zero`);
  Apache 2.0, Copyright 2026 Anthropic, PBC. Source of the generalized quotient-bijectivity
  criterion `Submodule.rTensor_mkQ_bijective`.

## Attribution

`LinearMap.exact_smul_lTensor`, `LinearMap.exact_smul_rTensor`,
`LinearMap.lTensor_bijective_of_exact_smul`, and `LinearMap.rTensor_bijective_of_exact_smul` are
adapted from `New.Variety.IsReductionMod.lTensor` and `New.Variety.IsReductionMod.bijective_rTensor`
in `src/Lib/PadicComparison/Descent/TestCategory.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) (commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open scoped TensorProduct

namespace TensorProduct

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Every element of `(R ⧸ I) ⊗[R] M` is of the form `1 ⊗ x`. -/
theorem exists_one_tmul_eq (I : Ideal R) (y : (R ⧸ I) ⊗[R] M) : ∃ x : M, 1 ⊗ₜ x = y := by
  obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (quotTensorEquivQuotSMul M I y)
  exact ⟨x, by rw [← quotTensorEquivQuotSMul_symm_mk, hx, LinearEquiv.symm_apply_apply]⟩

/-- In `(R ⧸ (r)) ⊗[R] M`, the element `1 ⊗ x` vanishes exactly when `x` is a multiple of `r`. -/
@[simp]
theorem one_tmul_eq_zero_iff_exists_smul_eq (r : R) (x : M) :
    (1 : R ⧸ Ideal.span {r}) ⊗ₜ[R] x = 0 ↔ ∃ y : M, r • y = x := by
  rw [← quotTensorEquivQuotSMul_symm_mk, LinearEquiv.map_eq_zero_iff,
    Submodule.Quotient.mk_eq_zero, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists]
  exact ⟨fun ⟨y, _, hy⟩ ↦ ⟨y, hy⟩, fun ⟨y, hy⟩ ↦ ⟨y, Submodule.mem_top, hy⟩⟩

/-- The tensor product of two quotients of a commutative ring is the quotient by the sum of the
two ideals: `(R ⧸ I) ⊗[R] (R ⧸ J) ≃ₗ[R] R ⧸ (I ⊔ J)`, sending `[a] ⊗ [b]` to `[a * b]`. -/
noncomputable def quotTensorQuotEquivQuotSup (I J : Ideal R) :
    ((R ⧸ I) ⊗[R] (R ⧸ J)) ≃ₗ[R] R ⧸ (I ⊔ J) :=
  quotTensorEquivQuotSMul (R ⧸ J) I ≪≫ₗ
    Submodule.quotEquivOfEq _ _ (by
      ext x
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      simp [Ideal.smul_top_eq_map, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective])
    ≪≫ₗ Submodule.quotientQuotientEquivQuotientSup J I ≪≫ₗ
    Submodule.quotEquivOfEq _ _ (sup_comm J I)

/-- `TensorProduct.quotTensorQuotEquivQuotSup` sends `[a] ⊗ [b]` to `[a * b]`. -/
@[simp]
theorem quotTensorQuotEquivQuotSup_mk_tmul_mk (I J : Ideal R) (a b : R) :
    quotTensorQuotEquivQuotSup I J (Ideal.Quotient.mk I a ⊗ₜ Ideal.Quotient.mk J b) =
      Ideal.Quotient.mk (I ⊔ J) (a * b) := by
  simp only [quotTensorQuotEquivQuotSup, LinearEquiv.trans_apply, quotTensorEquivQuotSMul_mk_tmul]
  simp [← Ideal.Quotient.mk_eq_mk, ← Submodule.Quotient.mk_smul]

/-- The inverse of `TensorProduct.quotTensorQuotEquivQuotSup` sends `[a]` to `[a] ⊗ [1]`. -/
@[simp]
theorem quotTensorQuotEquivQuotSup_symm_mk (I J : Ideal R) (a : R) :
    (quotTensorQuotEquivQuotSup I J).symm (Ideal.Quotient.mk (I ⊔ J) a) =
      Ideal.Quotient.mk I a ⊗ₜ Ideal.Quotient.mk J 1 := by
  rw [LinearEquiv.symm_apply_eq, quotTensorQuotEquivQuotSup_mk_tmul_mk, mul_one]

/-- For `I • M ≤ P`, the base change to `R ⧸ I` of `M ⧸ P` is the quotient of `M ⧸ I • M` by the
image of `P`: `(R ⧸ I) ⊗[R] (M ⧸ P) ≃ₗ[R ⧸ I] (M ⧸ I • M) ⧸ N` for any `(R ⧸ I)`-submodule `N` of
`M ⧸ I • M` whose underlying `R`-submodule is the image of `P`. It sends `[r] ⊗ [x]` to
`[r] • [[x]]`. -/
noncomputable def quotTensorQuotEquivQuotQuot {I : Ideal R} {P : Submodule R M} (hP : I • ⊤ ≤ P)
    (N : Submodule (R ⧸ I) (M ⧸ I • (⊤ : Submodule R M)))
    (hN : N.restrictScalars R = P.map (I • ⊤ : Submodule R M).mkQ) :
    (R ⧸ I) ⊗[R] (M ⧸ P) ≃ₗ[R ⧸ I] (M ⧸ I • (⊤ : Submodule R M)) ⧸ N :=
  LinearEquiv.extendScalarsOfSurjective Ideal.Quotient.mk_surjective <|
    quotTensorEquivQuotSMul (M ⧸ P) I ≪≫ₗ
    Submodule.quotEquivOfEqBot _ (eq_bot_iff.2 <| Submodule.smul_le.2 fun r hr x _ ↦ by
      induction x using Submodule.Quotient.induction_on with
      | H x =>
        rw [Submodule.mem_bot, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
        exact hP (Submodule.smul_mem_smul hr Submodule.mem_top)) ≪≫ₗ
    (Submodule.quotientQuotientEquivQuotient _ P hP).symm ≪≫ₗ
    Submodule.quotEquivOfEq _ _ hN.symm ≪≫ₗ
    Submodule.Quotient.restrictScalarsEquiv R N

/-- `TensorProduct.quotTensorQuotEquivQuotQuot` sends `[r] ⊗ [x]` to `[r] • [[x]]`. -/
@[simp]
theorem quotTensorQuotEquivQuotQuot_mk_tmul_mk {I : Ideal R} {P : Submodule R M}
    (hP : I • ⊤ ≤ P) (N : Submodule (R ⧸ I) (M ⧸ I • (⊤ : Submodule R M)))
    (hN : N.restrictScalars R = P.map (I • ⊤ : Submodule R M).mkQ) (r : R) (x : M) :
    quotTensorQuotEquivQuotQuot hP N hN
        (Ideal.Quotient.mk I r ⊗ₜ Submodule.Quotient.mk x) =
      Ideal.Quotient.mk I r • Submodule.Quotient.mk (Submodule.Quotient.mk x) := by
  simp only [quotTensorQuotEquivQuotQuot, LinearEquiv.extendScalarsOfSurjective_apply,
    LinearEquiv.trans_apply, quotTensorEquivQuotSMul_mk_tmul, Submodule.quotEquivOfEqBot_apply_mk]
  rw [map_smul, map_smul, map_smul, ← Ideal.Quotient.algebraMap_eq, algebraMap_smul]
  -- Mathlib states no `_symm_mk` lemma for `Submodule.quotientQuotientEquivQuotient`; its forward
  -- map is `quotientQuotientEquivQuotientAux`, which sends `[[x]]` to `[x]`.
  rw [(LinearEquiv.symm_apply_eq _).2
      (Submodule.quotientQuotientEquivQuotientAux_mk_mk _ _ hP x).symm,
    Submodule.quotEquivOfEq_mk, Submodule.Quotient.restrictScalarsEquiv_mk]

/-- The inverse of `TensorProduct.quotTensorQuotEquivQuotQuot` sends `[[x]]` to `1 ⊗ [x]`. -/
@[simp]
theorem quotTensorQuotEquivQuotQuot_symm_mk_mk {I : Ideal R} {P : Submodule R M}
    (hP : I • ⊤ ≤ P) (N : Submodule (R ⧸ I) (M ⧸ I • (⊤ : Submodule R M)))
    (hN : N.restrictScalars R = P.map (I • ⊤ : Submodule R M).mkQ) (x : M) :
    (quotTensorQuotEquivQuotQuot hP N hN).symm
        (Submodule.Quotient.mk (Submodule.Quotient.mk x)) =
      1 ⊗ₜ Submodule.Quotient.mk x := by
  rw [LinearEquiv.symm_apply_eq, ← map_one (Ideal.Quotient.mk I),
    quotTensorQuotEquivQuotQuot_mk_tmul_mk, map_one, one_smul]

section KerMapMkQ

variable {N : Type*} [AddCommGroup N] [Module R N]

/-- The kernel of `M ⊗ N → (M ⧸ P) ⊗ (N ⧸ Q)` is the submodule spanned by the pure tensors with
first factor in `P` or second factor in `Q`: it lies in a submodule `K` exactly when `K` contains
all of these. -/
theorem ker_map_mkQ_le_iff {P : Submodule R M} {Q : Submodule R N} {K : Submodule R (M ⊗[R] N)} :
    LinearMap.ker (TensorProduct.map P.mkQ Q.mkQ) ≤ K ↔
      (∀ x ∈ P, ∀ y, x ⊗ₜ y ∈ K) ∧ ∀ x, ∀ y ∈ Q, x ⊗ₜ y ∈ K := by
  refine ⟨fun h ↦ ⟨fun x hx y ↦ h ?_, fun x y hy ↦ h ?_⟩, fun ⟨hP, hQ⟩ ↦ ?_⟩
  · simp [(Submodule.Quotient.mk_eq_zero P).2 hx]
  · simp [(Submodule.Quotient.mk_eq_zero Q).2 hy]
  · rw [TensorProduct.map_ker (LinearMap.exact_subtype_mkQ P) P.mkQ_surjective
      (LinearMap.exact_subtype_mkQ Q) Q.mkQ_surjective]
    refine sup_le ?_ ?_
    · rw [LinearMap.lTensor_def, range_map_eq_span_tmul, Submodule.span_le]
      rintro _ ⟨x, y, rfl⟩
      simpa using hQ x y y.property
    · rw [LinearMap.rTensor_def, range_map_eq_span_tmul, Submodule.span_le]
      rintro _ ⟨x, y, rfl⟩
      simpa using hP x x.property y

/-- The kernel of `M ⊗ N → (M ⧸ P) ⊗ (N ⧸ Q)` increases with `P` and `Q`. -/
theorem ker_map_mkQ_mono {P P' : Submodule R M} {Q Q' : Submodule R N} (hP : P ≤ P')
    (hQ : Q ≤ Q') :
    LinearMap.ker (TensorProduct.map P.mkQ Q.mkQ) ≤
      LinearMap.ker (TensorProduct.map P'.mkQ Q'.mkQ) :=
  ker_map_mkQ_le_iff.2 ⟨fun x hx y ↦ by simp [(Submodule.Quotient.mk_eq_zero P').2 (hP hx)],
    fun x y hy ↦ by simp [(Submodule.Quotient.mk_eq_zero Q').2 (hQ hy)]⟩

end KerMapMkQ

section ComapQuotient

variable {N M' N' : Type*} [AddCommGroup N] [Module R N] [AddCommGroup M'] [Module R M']
  [AddCommGroup N'] [Module R N'] (f : M →ₗ[R] M') (g : N →ₗ[R] N') (P : Submodule R M')
  (Q : Submodule R N') (hP : LinearMap.range f ⊔ P = ⊤) (hQ : LinearMap.range g ⊔ Q = ⊤)

/-- If the ranges of `f : M → M'` and `g : N → N'` span the targets together with `P` and `Q`, then
`f` and `g` induce an isomorphism `(M ⧸ f⁻¹ P) ⊗[R] (N ⧸ g⁻¹ Q) ≃ₗ[R] (M' ⧸ P) ⊗[R] (N' ⧸ Q)`. This
is the tensor product of two isomorphisms `LinearMap.quotientComapEquivOfSupEqTop`. -/
noncomputable def quotientComapEquivOfSupEqTop :
    (M ⧸ P.comap f) ⊗[R] (N ⧸ Q.comap g) ≃ₗ[R] (M' ⧸ P) ⊗[R] (N' ⧸ Q) :=
  TensorProduct.congr (f.quotientComapEquivOfSupEqTop P hP) (g.quotientComapEquivOfSupEqTop Q hQ)

/-- `TensorProduct.quotientComapEquivOfSupEqTop` sends `[x] ⊗ [y]` to `[f x] ⊗ [g y]`. -/
@[simp]
theorem quotientComapEquivOfSupEqTop_mk_tmul_mk (x : M) (y : N) :
    quotientComapEquivOfSupEqTop f g P Q hP hQ
        (Submodule.Quotient.mk x ⊗ₜ Submodule.Quotient.mk y) =
      Submodule.Quotient.mk (f x) ⊗ₜ Submodule.Quotient.mk (g y) := by
  simp [quotientComapEquivOfSupEqTop]

/-- The inverse of `TensorProduct.quotientComapEquivOfSupEqTop` sends `[f x] ⊗ [g y]` to
`[x] ⊗ [y]`. -/
@[simp]
theorem quotientComapEquivOfSupEqTop_symm_mk_tmul_mk (x : M) (y : N) :
    (quotientComapEquivOfSupEqTop f g P Q hP hQ).symm
        (Submodule.Quotient.mk (f x) ⊗ₜ Submodule.Quotient.mk (g y)) =
      Submodule.Quotient.mk x ⊗ₜ Submodule.Quotient.mk y := by
  rw [LinearEquiv.symm_apply_eq, quotientComapEquivOfSupEqTop_mk_tmul_mk]

/-- `TensorProduct.quotientComapEquivOfSupEqTop` is compatible with the quotient maps: it sends the
image of `z : M ⊗[R] N` to the image of `(f ⊗ g) z`. -/
@[simp]
theorem quotientComapEquivOfSupEqTop_map_mkQ (z : M ⊗[R] N) :
    quotientComapEquivOfSupEqTop f g P Q hP hQ
        (TensorProduct.map (P.comap f).mkQ (Q.comap g).mkQ z) =
      TensorProduct.map P.mkQ Q.mkQ (TensorProduct.map f g z) := by
  induction z with
  | tmul x y => simp
  | add x y hx hy => simp [hx, hy]

end ComapQuotient

/-- For an `R`-algebra `S` and `I` the kernel of `R → S`, the kernel of `x ↦ 1 ⊗ x` from `M` to
`S ⊗[R] M` contains `I • M`. If `R → S` is surjective, the two are equal
(`TensorProduct.ker_mk_one_of_surjective`). -/
theorem ker_smul_top_le_ker_mk_one {S : Type*} [Semiring S] [Algebra R S] :
    RingHom.ker (algebraMap R S) • (⊤ : Submodule R M) ≤ LinearMap.ker (mk R S M 1) :=
  Submodule.smul_le.2 fun i hi m _ ↦ by
    rw [LinearMap.mem_ker, mk_apply, ← smul_tmul, ← Algebra.algebraMap_eq_smul_one,
      RingHom.mem_ker.1 hi, zero_tmul]

/-- **Base change along a surjective ring map.** If `R → S` is surjective with kernel `I`, then
`x ↦ 1 ⊗ x` from `M` to `S ⊗[R] M` has kernel `I M`: writing `S = R ⧸ I`, the tensor product is
`M ⧸ I M`. -/
theorem ker_mk_one_of_surjective {S : Type*} [CommRing S] [Algebra R S]
    (hS : Function.Surjective (algebraMap R S)) :
    LinearMap.ker (mk R S M 1) = RingHom.ker (algebraMap R S) • ⊤ := by
  let e₀ := Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId R S) hS
  let e : (R ⧸ RingHom.ker (algebraMap R S)) ≃ₗ[R] S := e₀.toLinearEquiv
  have he : e 1 = 1 := map_one e₀
  have h : mk R S M 1 =
      e.toLinearMap.rTensor M ∘ₗ mk R (R ⧸ RingHom.ker (algebraMap R S)) M 1 := by
    ext x
    simp [he]
  rw [h, ← LinearEquiv.coe_rTensor, LinearEquiv.ker_comp]
  exact LinearMap.ker_tensorProductMk M

/-- **Base change to a quotient ring that already acts.** If `R → S` is surjective and its kernel
annihilates `M`, then `x ↦ 1 ⊗ x` is a bijection `M → S ⊗[R] M`: writing `S = R ⧸ I`, the
tensor product is `M ⧸ I M = M`. -/
theorem mk_one_bijective_of_ker_le_annihilator {S : Type*} [CommRing S] [Algebra R S]
    (hS : Function.Surjective (algebraMap R S))
    (hM : RingHom.ker (algebraMap R S) ≤ Module.annihilator R M) :
    Function.Bijective (mk R S M 1) := by
  refine ⟨LinearMap.ker_eq_bot.mp ?_, mk_surjective R M S hS⟩
  rw [ker_mk_one_of_surjective hS, eq_bot_iff]
  refine (Submodule.smul_mono_left hM).trans_eq ?_
  rw [← Submodule.annihilator_top, Submodule.annihilator_smul]

end TensorProduct

namespace TensorProduct

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ι → Type*}

/-- The composite of `TensorProduct.mkSemilinear` with `TensorProduct.piRight` sends `x` to
`(1 ⊗ x_i)_i`. -/
theorem piRight_comp_mkSemilinear_apply {R A : Type*} [CommSemiring R] [CommSemiring A]
    [Algebra R A] [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] (x : (i : ι) → M i) :
    ((piRight R A A M).toLinearMap ∘ₛₗ mkSemilinear R A) x = fun i ↦ (1 : A) ⊗ₜ[R] x i := by
  ext i
  simp

variable {R : Type*} [CommRing R] [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]

/-- The reduction `x ↦ (1 ⊗ x_i)_i` of a finite product `Π i, M i` modulo an ideal `I`, to
`Π i, (R ⧸ I) ⊗[R] M i`, is onto. -/
theorem surjective_piRight_comp_mkSemilinear (I : Ideal R) :
    Function.Surjective
      ((piRight R (R ⧸ I) (R ⧸ I) M).toLinearMap ∘ₛₗ mkSemilinear R (R ⧸ I)) := fun y ↦ by
  choose x hx using fun i ↦ exists_one_tmul_eq I (y i)
  exact ⟨x, by rw [piRight_comp_mkSemilinear_apply]; exact funext hx⟩

/-- The kernel of the reduction `x ↦ (1 ⊗ x_i)_i` of a finite product `Π i, M i` modulo `(r)`, to
`Π i, (R ⧸ (r)) ⊗[R] M i`, is `r` times the product. -/
theorem exact_smul_piRight_comp_mkSemilinear (r : R) :
    Function.Exact (r • · : ((i : ι) → M i) → (i : ι) → M i)
      ((piRight R (R ⧸ Ideal.span {r}) (R ⧸ Ideal.span {r}) M).toLinearMap ∘ₛₗ
        mkSemilinear R (R ⧸ Ideal.span {r})) := fun x ↦ by
  simp only [piRight_comp_mkSemilinear_apply, funext_iff, Pi.zero_apply,
    one_tmul_eq_zero_iff_exists_smul_eq, Set.mem_range, Pi.smul_apply]
  refine ⟨fun h ↦ ?_, fun ⟨y, hy⟩ i ↦ ⟨y i, hy i⟩⟩
  choose y hy using h
  exact ⟨y, hy⟩

end TensorProduct

namespace LinearMap

open TensorProduct

/-- **Reductions of a factorization of a regular scalar are exact.** Let `a : M → N` and
`b : N → M` satisfy `a ∘ b = r • id` and `b ∘ a = r • id`, with `r` regular on `M`. Then the
reductions `(R ⧸ (r)) ⊗ b` and `(R ⧸ (r)) ⊗ a` form an exact pair: if `a x ∈ rN`, say
`a x = r • n`, then `r • b n = b (a x) = r • x`, so `x = b n`. -/
theorem exact_lTensor_quotient_span_singleton {R M N : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] {r : R} (a : M →ₗ[R] N) (b : N →ₗ[R] M)
    (hab : a ∘ₗ b = r • id) (hba : b ∘ₗ a = r • id) (hr : IsSMulRegular M r) :
    Function.Exact (b.lTensor (R ⧸ Ideal.span {r})) (a.lTensor (R ⧸ Ideal.span {r})) := by
  intro y
  obtain ⟨x, rfl⟩ := exists_one_tmul_eq _ y
  rw [lTensor_tmul, one_tmul_eq_zero_iff_exists_smul_eq]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨1 ⊗ₜ n, ?_⟩
    rw [lTensor_tmul, hr (show r • b n = r • x by
      simpa [← map_smul, hn] using LinearMap.congr_fun hba x)]
  · rintro ⟨z, hz⟩
    obtain ⟨n, rfl⟩ := exists_one_tmul_eq _ z
    rw [lTensor_tmul, ← sub_eq_zero, ← tmul_sub, one_tmul_eq_zero_iff_exists_smul_eq] at hz
    obtain ⟨m, hm⟩ := hz
    refine ⟨n - a m, ?_⟩
    rw [smul_sub, ← map_smul, hm, map_sub, ← comp_apply, hab]
    simp

/-- **Reductions of a factorization of a regular scalar are exact.** Let `a : M → N` and
`b : N → M` compose in both orders to multiplication by `r`, with `r` regular on `M`, and let `S`
be an `R`-algebra whose structure map is surjective with kernel `(r)`. Then `S ⊗ b` and `S ⊗ a`
form an exact pair. This generalizes `LinearMap.exact_lTensor_quotient_span_singleton`, the case
`S = R ⧸ (r)`, to the residue field of a discrete valuation ring and a uniformizer, for
instance. -/
theorem exact_lTensor_of_ker_eq_span_singleton {R M N S : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] [CommRing S] [Algebra R S] {r : R}
    (hS : Function.Surjective (algebraMap R S))
    (hker : RingHom.ker (algebraMap R S) = Ideal.span {r}) (a : M →ₗ[R] N) (b : N →ₗ[R] M)
    (hab : a ∘ₗ b = r • id) (hba : b ∘ₗ a = r • id) (hr : IsSMulRegular M r) :
    Function.Exact (b.lTensor S) (a.lTensor S) := by
  let e : (R ⧸ Ideal.span {r}) ≃ₗ[R] S :=
    ((Ideal.quotientEquivAlgOfEq R hker).symm.trans
      (Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId R S) hS)).toLinearEquiv
  refine (Function.Exact.iff_of_ladder_linearEquiv (e₁ := e.rTensor N) (e₂ := e.rTensor M)
    (e₃ := e.rTensor N) ?_ ?_).mpr (exact_lTensor_quotient_span_singleton a b hab hba hr) <;>
  · rw [LinearEquiv.coe_rTensor, LinearEquiv.coe_rTensor, lTensor_comp_rTensor,
      rTensor_comp_lTensor]

/-- **Reductions of a factorization of a regular scalar are dually exact.** Let `a : M → N` and
`b : N → M` satisfy `a ∘ b = r • id` and `b ∘ a = r • id`, with `r` regular on `R` and `N`
projective. Then the `R ⧸ (r)`-duals of the reductions of `a` and `b` modulo `r` form an exact
pair: a functional on `(R ⧸ (r)) ⊗ N` vanishing on the image of the reduction of `a` factors
through the reduction of `b`. Together with `LinearMap.exact_lTensor_quotient_span_singleton`,
this says that reducing a matrix factorization modulo a non-zero-divisor gives a totally acyclic
periodic complex. -/
theorem exact_comp_baseChange_quotient_span_singleton {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module.Projective R N] {r : R}
    (a : M →ₗ[R] N) (b : N →ₗ[R] M) (hab : a ∘ₗ b = r • id)
    (hba : b ∘ₗ a = r • id) (hr : IsSMulRegular R r) :
    Function.Exact
      (fun ψ : (R ⧸ Ideal.span {r}) ⊗[R] M →ₗ[R ⧸ Ideal.span {r}] R ⧸ Ideal.span {r} ↦
        ψ ∘ₗ b.baseChange (R ⧸ Ideal.span {r}))
      (fun φ ↦ φ ∘ₗ a.baseChange (R ⧸ Ideal.span {r})) := by
  intro φ
  constructor
  · intro hφ
    -- Lift `n ↦ φ (1 ⊗ n)` to `ϕ : N → R` using projectivity of `N`.
    obtain ⟨ϕ, hϕ⟩ := Module.projective_lifting_property (Ideal.span {r}).mkQ
      (φ.restrictScalars R ∘ₗ TensorProduct.mk R (R ⧸ Ideal.span {r}) N 1)
      (Submodule.mkQ_surjective _)
    have hϕ' (n : N) : Ideal.Quotient.mk _ (ϕ n) = φ (1 ⊗ₜ n) := congr($hϕ n)
    -- Since `φ` kills the image of `a`, `r` divides every value of `ϕ ∘ a`, so `ϕ ∘ a` is `r`
    -- times a linear functional `χ : M → R`, because `r` is regular.
    obtain ⟨χ, hc⟩ := exists_smul_eq_of_forall_dvd (f := ϕ ∘ₗ a) hr.isLeftRegular fun x ↦ by
      rw [← Ideal.Quotient.eq_zero_iff_dvd, comp_apply, hϕ']
      simpa using congr($hφ (1 ⊗ₜ x))
    -- From `a ∘ b = r • id`, `r • χ (b n) = ϕ (a (b n)) = r • ϕ n`, so `χ ∘ b = ϕ`.
    have hχ (n : N) : χ (b n) = ϕ n := hr (by
      dsimp only
      rw [← LinearMap.smul_apply, hc, comp_apply, ← comp_apply a b, hab]
      simp)
    refine ⟨((Ideal.span {r}).mkQ ∘ₗ χ).liftBaseChange _, ?_⟩
    refine TensorProduct.AlgebraTensorModule.ext fun s n ↦ ?_
    rw [← mul_one s, ← smul_eq_mul, ← smul_tmul', map_smul, map_smul]
    congr 1
    simp [hχ, ← hϕ']
  · rintro ⟨ψ, rfl⟩
    refine TensorProduct.AlgebraTensorModule.ext fun s x ↦ ?_
    have hx : b (a x) = r • x := by simpa using LinearMap.congr_fun hba x
    simp [hx, Algebra.smul_def]

/-- The base change of a linear map `g : N → P` to `R ⧸ J` vanishes exactly when the range of `g`
lies in `J • P`. -/
theorem baseChange_quotient_eq_zero_iff {R N P : Type*} [CommRing R] {J : Ideal R}
    [AddCommMonoid N] [Module R N] [AddCommGroup P] [Module R P] (g : N →ₗ[R] P) :
    g.baseChange (R ⧸ J) = 0 ↔ LinearMap.range g ≤ J • (⊤ : Submodule R P) := by
  -- Under `(R ⧸ J) ⊗ P ≃ P ⧸ J • P`, the element `1 ⊗ g n = (g.baseChange _) (1 ⊗ n)` is the class
  -- of `g n`.
  have key (n : N) : g.baseChange (R ⧸ J) (1 ⊗ₜ n) = 0 ↔ g n ∈ J • (⊤ : Submodule R P) := by
    rw [LinearMap.baseChange_tmul, ← (TensorProduct.quotTensorEquivQuotSMul P J).map_eq_zero_iff,
      TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul, Submodule.Quotient.mk_eq_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ TensorProduct.AlgebraTensorModule.ext fun s n ↦ ?_⟩
  · rintro _ ⟨n, rfl⟩
    rw [← key, h, LinearMap.zero_apply]
  · obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective s
    rw [← mul_one (Ideal.Quotient.mk J r), ← smul_eq_mul, ← TensorProduct.smul_tmul',
      LinearMap.map_smul, (key n).2 (h ⟨n, rfl⟩), smul_zero, LinearMap.zero_apply]

/-- Over a field, the joint cokernel of `f ⊗ 1` and `1 ⊗ g` is the tensor product of the
cokernels (`TensorProduct.quotientTensorQuotientEquiv`), so its dimension is
`dim (M ⧸ range f) * dim (N ⧸ range g)`. -/
theorem finrank_quotient_range_rTensor_sup_range_lTensor {K M M' N N' : Type*} [Field K]
    [AddCommGroup M] [Module K M] [AddCommGroup M'] [Module K M'] [AddCommGroup N] [Module K N]
    [AddCommGroup N'] [Module K N'] (f : M' →ₗ[K] M) (g : N' →ₗ[K] N) :
    Module.finrank K ((M ⊗[K] N) ⧸ (range (f.rTensor N) ⊔ range (g.lTensor M))) =
      Module.finrank K (M ⧸ range f) * Module.finrank K (N ⧸ range g) := by
  rw [rTensor_range, lTensor_range, rTensor_def, lTensor_def, ← Module.finrank_tensorProduct,
    (TensorProduct.quotientTensorQuotientEquiv (range f) (range g)).finrank_eq]

end LinearMap

namespace TensorProduct.AlgebraTensorModule

open LinearMap

section Surjective

variable {R A M N : Type*} [CommSemiring R] [Ring A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
  [AddCommMonoid N] [Module R N]

/-- The tensored quotient map `mkQ ⊗ 𝟙 N` is surjective. -/
theorem rTensor_mkQ_surjective (p : Submodule A M) :
    Function.Surjective (AlgebraTensorModule.rTensor R N p.mkQ) := by
  rw [AlgebraTensorModule.coe_rTensor]
  exact rTensor_surjective N (Submodule.mkQ_surjective p)

end Surjective

variable {R A M M' N : Type*} [CommRing R] [Ring A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
  [AddCommGroup M'] [Module R M'] [Module A M'] [IsScalarTower R A M']
  [AddCommGroup N] [Module R N]

/-- Tensoring the exact pair `M' → M → M ⧸ range f` with `N` keeps it exact: the kernel of
`mkQ ⊗ 𝟙 N` is the range of `f ⊗ 𝟙 N`, as `A`-submodules of `M ⊗[R] N`. -/
theorem ker_rTensor_mkQ (f : M' →ₗ[A] M) :
    ker (AlgebraTensorModule.rTensor R N (range f).mkQ) =
      range (AlgebraTensorModule.rTensor R N f) := by
  have hexact : Function.Exact (f.restrictScalars R) ((range f).mkQ.restrictScalars R) := by
    rw [LinearMap.exact_iff, ker_restrictScalars, Submodule.ker_mkQ, range_restrictScalars]
  have hsurj : Function.Surjective ((range f).mkQ.restrictScalars R) :=
    Submodule.mkQ_surjective (range f)
  have h := (rTensor_exact N hexact hsurj).linearMap_ker_eq
  ext x
  rw [SetLike.ext_iff] at h
  simpa only [mem_ker, mem_range, AlgebraTensorModule.coe_rTensor] using h x

/-- **Cokernels commute with tensor products.** For an `A`-linear map `f : M' → M` and an
`R`-module `N`, the base change `(M ⧸ range f) ⊗[R] N` of the cokernel of `f` is the cokernel of
`f ⊗ 𝟙 N`, as left `A`-modules. -/
noncomputable def quotientRangeTensorEquiv (f : M' →ₗ[A] M) :
    ((M ⧸ range f) ⊗[R] N) ≃ₗ[A] (M ⊗[R] N) ⧸ range (AlgebraTensorModule.rTensor R N f) :=
  ((AlgebraTensorModule.rTensor R N (range f).mkQ).quotKerEquivOfSurjective
      (rTensor_mkQ_surjective (range f))).symm.trans
    (Submodule.quotEquivOfEq _ _ (ker_rTensor_mkQ f))

@[simp]
theorem quotientRangeTensorEquiv_mk_tmul (f : M' →ₗ[A] M) (x : M) (n : N) :
    quotientRangeTensorEquiv (N := N) f (Submodule.Quotient.mk x ⊗ₜ[R] n) =
      Submodule.Quotient.mk (x ⊗ₜ[R] n) := by
  rw [quotientRangeTensorEquiv, LinearEquiv.trans_apply, ← Submodule.mkQ_apply,
    ← AlgebraTensorModule.rTensor_tmul, LinearMap.quotKerEquivOfSurjective_symm_apply,
    Submodule.quotEquivOfEq_mk]

@[simp]
theorem quotientRangeTensorEquiv_symm_mk_tmul (f : M' →ₗ[A] M) (x : M) (n : N) :
    (quotientRangeTensorEquiv (N := N) f).symm (Submodule.Quotient.mk (x ⊗ₜ[R] n)) =
      Submodule.Quotient.mk x ⊗ₜ[R] n :=
  (LinearEquiv.symm_apply_eq _).mpr (quotientRangeTensorEquiv_mk_tmul f x n).symm

end TensorProduct.AlgebraTensorModule

namespace TensorProduct.AlgebraTensorModule

open LinearMap
open scoped Pointwise

variable {R S N M : Type*} [CommRing R] [Ring S] [Algebra R S]
  [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N]
  [AddCommGroup M] [Module R M]

/-- If `I S ≤ J`, the image of `N ⊗[R] I M` in `N ⊗[R] M` lies in `J (N ⊗[R] M)`. -/
theorem range_lTensor_subtype_smul_top_le {I : Ideal R} {J : Ideal S}
    (hIJ : I.map (algebraMap R S) ≤ J) :
    range (AlgebraTensorModule.lTensor S N (I • ⊤ : Submodule R M).subtype) ≤
      (J • ⊤ : Submodule S (N ⊗[R] M)) := by
  rintro _ ⟨w, rfl⟩
  induction w with
  | add x z hx hz => rw [map_add]; exact add_mem hx hz
  | tmul n v =>
    obtain ⟨v, hv⟩ := v
    rw [AlgebraTensorModule.lTensor_tmul, Submodule.subtype_apply, Submodule.coe_mk]
    refine Submodule.smul_induction_on hv (fun a ha m _ ↦ ?_) (fun x z hx hz ↦ ?_)
    · rw [tmul_smul, ← algebraMap_smul S a]
      exact Submodule.smul_mem_smul (hIJ (Ideal.mem_map_of_mem _ ha)) trivial
    · rw [tmul_add]
      exact add_mem hx hz

/-- Dividing `M` by an ideal `I` corresponds to dividing `N ⊗[R] M` by the extended ideal `I S`:
the kernel of `𝟙 N ⊗ mkQ : N ⊗[R] M → N ⊗[R] (M ⧸ I M)` is `(I S) (N ⊗[R] M)`. -/
theorem ker_lTensor_mkQ_ideal_smul_top (I : Ideal R) :
    ker (AlgebraTensorModule.lTensor S N (I • ⊤ : Submodule R M).mkQ) =
      (I.map (algebraMap R S) • ⊤ : Submodule S (N ⊗[R] M)) := by
  refine le_antisymm (fun z hz ↦ ?_) (Submodule.smul_le.mpr fun a ha z _ ↦ ?_)
  · obtain ⟨w, rfl⟩ := ((_root_.lTensor_exact N (LinearMap.exact_subtype_mkQ _)
      (Submodule.mkQ_surjective _)) z).mp hz
    exact range_lTensor_subtype_smul_top_le le_rfl ⟨w, rfl⟩
  · rw [mem_ker, map_smul]
    generalize AlgebraTensorModule.lTensor S N (I • ⊤ : Submodule R M).mkQ z = w
    induction ha using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨r, hr, rfl⟩ := hx
      rw [algebraMap_smul]
      induction w with
      | add a b ha hb => rw [smul_add, ha, hb, add_zero]
      | tmul n q =>
        obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ q
        rw [← tmul_smul, ← map_smul, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr
          (Submodule.smul_mem_smul hr trivial), tmul_zero]
    | zero => rw [zero_smul]
    | add x y _ _ hx hy => rw [add_smul, hx, hy, add_zero]
    | smul s x _ hx => rw [smul_eq_mul, mul_smul, hx, smul_zero]

end TensorProduct.AlgebraTensorModule

namespace TensorProduct.AlgebraTensorModule

open LinearMap
open scoped Pointwise

variable {R S N M : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N]
  [AddCommGroup M] [Module R M]

/-- The `S`-linear isomorphism `N ⊗[R] (R ⧸ I) ≃ N ⧸ I S • N` for an `S`-module `N` and an ideal
`I` of `R`. It upgrades Mathlib's `TensorProduct.tensorQuotEquivQuotSMul`, which is `R`-linear
with target `N ⧸ I • N`. -/
noncomputable def tensorQuotEquivQuotMapSMul (I : Ideal R) :
    N ⊗[R] (R ⧸ I) ≃ₗ[S] N ⧸ (I.map (algebraMap R S) • ⊤ : Submodule S N) where
  __ := tensorQuotEquivQuotSMul N I ≪≫ₗ
    Submodule.quotEquivOfEq _ _
      (by rw [Ideal.smul_restrictScalars, Submodule.restrictScalars_top]) ≪≫ₗ
    Submodule.Quotient.restrictScalarsEquiv R _
  map_smul' s x := by
    induction x with
    | add x y hx hy => simp_all
    | tmul n r =>
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
      simp only [smul_tmul']
      simp [smul_comm r s]

@[simp]
theorem tensorQuotEquivQuotMapSMul_tmul_mk (I : Ideal R) (n : N) (r : R) :
    tensorQuotEquivQuotMapSMul (S := S) I (n ⊗ₜ[R] Ideal.Quotient.mk I r) =
      Submodule.Quotient.mk (r • n) := by
  simp [tensorQuotEquivQuotMapSMul]

/-- The inverse of `tensorQuotEquivQuotMapSMul` sends the class of `n` to `n ⊗ 1`. -/
@[simp]
theorem tensorQuotEquivQuotMapSMul_symm_mk (I : Ideal R) (n : N) :
    (tensorQuotEquivQuotMapSMul (S := S) I).symm (Submodule.Quotient.mk n) = n ⊗ₜ[R] 1 := by
  rw [LinearEquiv.symm_apply_eq, ← map_one (Ideal.Quotient.mk I),
    tensorQuotEquivQuotMapSMul_tmul_mk, one_smul]

/-- The tensored quotient map `𝟙 N ⊗ mkQ` is surjective. -/
theorem lTensor_mkQ_surjective (p : Submodule R M) :
    Function.Surjective (AlgebraTensorModule.lTensor S N p.mkQ) :=
  LinearMap.lTensor_surjective N p.mkQ_surjective

/-- Dividing `M` by `x` corresponds to dividing `N ⊗[R] M` by the image of `x` in `S`: the kernel
of `𝟙 N ⊗ mkQ : N ⊗[R] M → N ⊗[R] (M ⧸ x M)` is `x (N ⊗[R] M)`. -/
theorem ker_lTensor_mkQ_smul_top (x : R) :
    ker (AlgebraTensorModule.lTensor S N (x • ⊤ : Submodule R M).mkQ) =
      (algebraMap R S x • ⊤ : Submodule S (N ⊗[R] M)) := by
  rw [← Submodule.ideal_span_singleton_smul x ⊤, ker_lTensor_mkQ_ideal_smul_top, Ideal.map_span,
    Set.image_singleton, Submodule.ideal_span_singleton_smul]

/-- The kernel of `mkQ ⊗ 𝟙 M : N ⊗[R] M → (N ⧸ y N) ⊗[R] M` is `y (N ⊗[R] M)`. -/
theorem ker_rTensor_mkQ_smul_top (y : S) :
    ker (AlgebraTensorModule.rTensor R M (y • ⊤ : Submodule S N).mkQ) =
      (y • ⊤ : Submodule S (N ⊗[R] M)) := by
  have hN : range (lsmul S N y) = y • ⊤ := by
    ext n
    simp [Submodule.mem_smul_pointwise_iff_exists]
  have hNM : range (AlgebraTensorModule.rTensor R M (lsmul S N y)) = y • ⊤ := by
    have h : ⇑(AlgebraTensorModule.rTensor R M (lsmul S N y)) = (y • ·) :=
      funext fun w ↦ (AlgebraTensorModule.smul_eq_lsmul_rTensor y w).symm
    ext w
    simp [Submodule.mem_smul_pointwise_iff_exists, h]
  rw [← hN, ker_rTensor_mkQ, hNM]

end TensorProduct.AlgebraTensorModule

namespace TensorProduct.AlgebraTensorModule

/-! ### Naturality of `tensorQuotientEquiv` -/

section Semiring

variable {R : Type*} (A B : Type*) [CommSemiring R] [Semiring A] [Algebra R A] [Semiring B]
  [Algebra R B] (M : Type*) [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M]
  {N N' : Type*} [AddCommMonoid N] [Module R N] [Module B N] [IsScalarTower R B N]
  [AddCommMonoid N'] [Module R N'] [Module B N'] [IsScalarTower R B N']

/-- A map `f : N → N'` sending `n` into `n'` sends the image of `M ⊗[R] n` in `M ⊗[R] N` into the
image of `M ⊗[R] n'` in `M ⊗[R] N'`. These images are the submodules by which
`tensorQuotientEquiv` presents `M ⊗[R] (N ⧸ n)` and `M ⊗[R] (N' ⧸ n')` as quotients. -/
theorem range_lTensor_subtype_le_comap {n : Submodule B N} {n' : Submodule B N'}
    {f : N →ₗ[B] N'} (h : n ≤ n'.comap f) :
    LinearMap.range (lTensor A M (n.subtype.restrictScalars R)) ≤
      (LinearMap.range (lTensor A M (n'.subtype.restrictScalars R))).comap
        (lTensor A M (f.restrictScalars R)) := by
  have hf : f.restrictScalars R ∘ₗ n.subtype.restrictScalars R =
      n'.subtype.restrictScalars R ∘ₗ (f.restrict h).restrictScalars R := by
    ext
    simp
  rintro _ ⟨x, rfl⟩
  exact ⟨lTensor A M ((f.restrict h).restrictScalars R) x, by
    simp only [← LinearMap.comp_apply, ← lTensor_comp, hf]⟩

end Semiring

variable {R : Type*} (A B : Type*) [CommRing R] [CommRing A] [Algebra R A] [CommRing B]
  [Algebra R B] (M : Type*) [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
  {N N' : Type*} [AddCommGroup N] [Module R N] [Module B N] [IsScalarTower R B N]
  [AddCommGroup N'] [Module R N'] [Module B N'] [IsScalarTower R B N']

/-- **Naturality of `tensorQuotientEquiv`.** For a map `f : N → N'` sending `n` into `n'`, the
identification `M ⊗[R] (N ⧸ n) ≃ (M ⊗[R] N) ⧸ (M ⊗ n)` intertwines `M ⊗ (N ⧸ n) → M ⊗ (N' ⧸ n')`,
the tensor product with the map induced by `f`, with the map induced by `M ⊗ f` on the quotients
of `M ⊗[R] N` and `M ⊗[R] N'`. No flatness is needed. -/
theorem tensorQuotientEquiv_comp_lTensor_mapQ {n : Submodule B N} {n' : Submodule B N'}
    (f : N →ₗ[B] N') (h : n ≤ n'.comap f) :
    (tensorQuotientEquiv A B M n').toLinearMap ∘ₗ
        lTensor A M ((n.mapQ n' f h).restrictScalars R) =
      (LinearMap.range (lTensor A M (n.subtype.restrictScalars R))).mapQ _
          (lTensor A M (f.restrictScalars R)) (range_lTensor_subtype_le_comap A B M h) ∘ₗ
        (tensorQuotientEquiv A B M n).toLinearMap := by
  ext m y
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  simp

end TensorProduct.AlgebraTensorModule

namespace LinearMap

open TensorProduct

variable {R S M N : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommMonoid M] [Module R M] [AddCommGroup N] [Module R N]

/-- **Cokernels commute with scalar extension.** The scalar extension of the cokernel of an
`R`-linear map is canonically the cokernel of its scalar extension. No flatness hypothesis is
needed. -/
noncomputable def cokernelBaseChangeEquiv (f : M →ₗ[R] N) :
    S ⊗[R] (N ⧸ range f) ≃ₗ[S] (S ⊗[R] N) ⧸ range (f.baseChange S) :=
  TensorProduct.AlgebraTensorModule.tensorQuotientEquiv S R S (range f) ≪≫ₗ
    Submodule.quotEquivOfEq _ _ (by
      rw [range_baseChange, Submodule.baseChange]
      ext x
      constructor <;> rintro ⟨y, rfl⟩ <;> exact ⟨y, rfl⟩)

/-- The cokernel base-change equivalence sends a pure tensor represented by `n` to the class of
the corresponding pure tensor. -/
@[simp]
theorem cokernelBaseChangeEquiv_tmul (f : M →ₗ[R] N) (s : S) (n : N) :
    f.cokernelBaseChangeEquiv (S := S) (s ⊗ₜ[R] Submodule.Quotient.mk n) =
      Submodule.Quotient.mk (s ⊗ₜ[R] n) := by
  rw [cokernelBaseChangeEquiv, LinearEquiv.trans_apply,
    TensorProduct.AlgebraTensorModule.tensorQuotientEquiv_apply_tmul,
    Submodule.quotEquivOfEq_mk]

/-- The inverse cokernel base-change equivalence sends the class of a pure tensor to the pure
tensor represented by its class. -/
@[simp]
theorem cokernelBaseChangeEquiv_symm_mk_tmul (f : M →ₗ[R] N) (s : S) (n : N) :
    (f.cokernelBaseChangeEquiv (S := S)).symm (Submodule.Quotient.mk (s ⊗ₜ[R] n)) =
      s ⊗ₜ[R] Submodule.Quotient.mk n := by
  rw [LinearEquiv.symm_apply_eq]
  simp

/-- The cokernel base-change equivalence intertwines the base-changed quotient map with the
quotient map of the base-changed linear map. -/
theorem cokernel_baseChange_square (f : M →ₗ[R] N) :
    (f.cokernelBaseChangeEquiv (S := S) :
      S ⊗[R] (N ⧸ range f) →ₗ[S] (S ⊗[R] N) ⧸ range (f.baseChange S)) ∘ₗ
        (range f).mkQ.baseChange S = (range (f.baseChange S)).mkQ := by
  ext n
  simp

/-- For maps `f : M → N` and `g : N → P` with `g ∘ f = 0`, the base change of the map
`N ⧸ range f → P` induced by `g`, precomposed with the quotient map of `S ⊗[R] N` and the inverse
of `cokernelBaseChangeEquiv`, is `g.baseChange S`. -/
theorem liftQ_baseChange_comp_cokernelBaseChangeEquiv_symm {P : Type*} [AddCommGroup P]
    [Module R P] {f : M →ₗ[R] N} {g : N →ₗ[R] P} (hfg : g ∘ₗ f = 0) :
    ((range f).liftQ g (range_le_ker_iff.2 hfg)).baseChange S ∘ₗ
        (f.cokernelBaseChangeEquiv (S := S)).symm.toLinearMap ∘ₗ (range (f.baseChange S)).mkQ =
      g.baseChange S := by
  ext m
  simp

end LinearMap

namespace Submodule

variable {R M : Type*} (A : Type*) [CommRing R] [AddCommGroup M] [Module R M] [Ring A]
  [Algebra R A]

/-- The extension of scalars `p.baseChange A` of a submodule `p ≤ M` is all of `A ⊗[R] M` exactly
when the base change `A ⊗[R] (M ⧸ p)` of the quotient vanishes. -/
theorem baseChange_eq_top_iff_subsingleton (p : Submodule R M) :
    p.baseChange A = ⊤ ↔ Subsingleton (A ⊗[R] (M ⧸ p)) := by
  -- `A ⊗ p → A ⊗ M → A ⊗ (M ⧸ p) → 0` is exact, and the first map has range `p.baseChange A`
  have hexact := lTensor_exact A (LinearMap.exact_subtype_mkQ p) p.mkQ_surjective
  have hrange (x : A ⊗[R] M) : x ∈ p.baseChange A ↔ x ∈ LinearMap.range (p.subtype.lTensor A) := by
    simp [baseChange, LinearMap.baseChange_eq_lTensor]
  refine ⟨fun h ↦ ⟨fun y z ↦ ?_⟩, fun _ ↦ eq_top_iff.mpr fun x _ ↦
    (hrange x).mpr ((hexact x).mp (Subsingleton.elim _ _))⟩
  obtain ⟨y, rfl⟩ := LinearMap.lTensor_surjective A p.mkQ_surjective y
  obtain ⟨z, rfl⟩ := LinearMap.lTensor_surjective A p.mkQ_surjective z
  rw [(hexact y).mpr ((hrange y).mp (h ▸ mem_top)), (hexact z).mpr ((hrange z).mp (h ▸ mem_top))]

variable {A} in
/-- For an ideal `J` of `R`, a tensor in `A ⊗[R] M` vanishes in `A ⊗[R] (M ⧸ J M)` if and only if it
lies in `(J A) (A ⊗[R] M)`. This is the case `N = A` of
`TensorProduct.AlgebraTensorModule.ker_lTensor_mkQ_ideal_smul_top`. -/
theorem lTensor_mkQ_smul_top_eq_zero_iff (J : Ideal R) (t : A ⊗[R] M) :
    (J • ⊤ : Submodule R M).mkQ.lTensor A t = 0 ↔
      t ∈ J.map (algebraMap R A) • (⊤ : Submodule A (A ⊗[R] M)) := by
  rw [← TensorProduct.AlgebraTensorModule.coe_lTensor (A := A), ← LinearMap.mem_ker,
    TensorProduct.AlgebraTensorModule.ker_lTensor_mkQ_ideal_smul_top]

end Submodule

namespace Submodule

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- If the inclusion `p → M` vanishes after tensoring with `N` over `R`, then the quotient map
`M → M ⧸ p` induces a bijection `M ⊗[R] N → (M ⧸ p) ⊗[R] N`. -/
theorem rTensor_mkQ_bijective {p : Submodule R M}
    (h_zero : p.subtype.rTensor N = 0) :
    Function.Bijective (p.mkQ.rTensor N) := by
  refine ⟨LinearMap.ker_eq_bot.mp ?_, LinearMap.rTensor_surjective N (Submodule.mkQ_surjective _)⟩
  rw [rTensor_mkQ, h_zero, LinearMap.range_zero]

/-- If `1 ⊗ x = 0` in `S ⊗[R] M` for every `x ∈ p`, then the quotient map `M → M ⧸ p` induces a
bijection `S ⊗[R] M → S ⊗[R] (M ⧸ p)`. -/
theorem baseChange_mkQ_bijective {S : Type*} [Ring S] [Algebra R S] {p : Submodule R M}
    (hp : ∀ x ∈ p, (1 : S) ⊗ₜ[R] x = 0) : Function.Bijective (p.mkQ.baseChange S) := by
  have h0 : p.subtype.rTensor S = 0 := TensorProduct.ext' fun x s ↦ by
    apply (TensorProduct.comm R M S).injective
    rw [LinearMap.rTensor_tmul, TensorProduct.comm_tmul, LinearMap.zero_apply, map_zero,
      Submodule.subtype_apply, ← mul_one s, ← smul_eq_mul, ← TensorProduct.smul_tmul',
      hp x x.property, smul_zero]
  rw [LinearMap.baseChange_eq_lTensor]
  exact (LinearMap.lTensor_bij_iff_rTensor_bij S _).mpr (rTensor_mkQ_bijective h0)

end Submodule

namespace QuotSMulTop

open LinearMap TensorProduct
open scoped Pointwise

variable {R A M : Type*} [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module R M]

/-- **Base change kills reduction modulo a vanishing scalar.** If `r : R` maps to `0` in the
`R`-algebra `A`, the base change `A ⊗[R] M → A ⊗[R] (M ⧸ rM)` of the quotient map is
bijective. -/
theorem baseChange_mkQ_bijective {r : R} (hr : algebraMap R A r = 0) :
    Function.Bijective ((r • ⊤ : Submodule R M).mkQ.baseChange A) :=
  Submodule.baseChange_mkQ_bijective fun x hx ↦ by
    obtain ⟨w, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
    rw [tmul_smul, smul_tmul', Algebra.smul_def, hr, zero_mul, zero_tmul]

/-- **Finiteness of a base change killing a scalar.** If `r : R` maps to `0` in the `R`-algebra
`A` and `M ⧸ rM` is finitely generated over `R`, then `A ⊗[R] M` is finitely generated over `A`:
it is isomorphic to `A ⊗[R] (M ⧸ rM)` (`QuotSMulTop.baseChange_mkQ_bijective`). -/
theorem finite_baseChange {r : R} (hr : algebraMap R A r = 0) [Module.Finite R (QuotSMulTop r M)] :
    Module.Finite A (A ⊗[R] M) :=
  Module.Finite.equiv (LinearEquiv.ofBijective _ (baseChange_mkQ_bijective (M := M) hr)).symm

end QuotSMulTop

namespace TauCeti

open scoped TensorProduct

/-- **Finiteness of the reduction in characteristic `ℓ`.** If `k` has characteristic `ℓ` and
`V ⧸ ℓV` is finite, then `k ⊗_ℤ V` is finitely generated over `k`, even when `V` is not. -/
theorem finite_baseChange_of_finite_quotSMulTop (k : Type*) [Ring k] (ℓ : ℕ) [CharP k ℓ]
    (V : Type*) [AddCommGroup V] [Finite (QuotSMulTop (ℓ : ℤ) V)] :
    Module.Finite k (k ⊗[ℤ] V) :=
  have := AddMonoid.FG.to_moduleFinite_int (G := QuotSMulTop (ℓ : ℤ) V)
  QuotSMulTop.finite_baseChange (r := (ℓ : ℤ)) (by simp)

end TauCeti

namespace TensorProduct

open LinearMap

variable {R S M : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]

/-- Tensoring the quotient by `I M` is bijective if `I` annihilates the other factor. -/
theorem quotient_tensor_bijective (I : Ideal R)
    {N : Type*} [AddCommGroup N] [Module R N]
    (hN : ∀ r ∈ I, ∀ n : N, r • n = 0) :
    Function.Bijective ((I • (⊤ : Submodule R M)).mkQ.rTensor N) := by
  refine ⟨?_, LinearMap.rTensor_surjective _ (Submodule.mkQ_surjective _)⟩
  rw [injective_iff_map_eq_zero]
  intro t ht
  obtain ⟨u, rfl⟩ := (_root_.rTensor_exact N
    (LinearMap.exact_subtype_mkQ (I • (⊤ : Submodule R M)))
    (Submodule.mkQ_surjective _) t).mp ht
  clear ht
  induction u with
  | add u v hu hv => simp only [map_add, hu, hv, add_zero]
  | tmul m n =>
    obtain ⟨m, hm⟩ := m
    simp only [LinearMap.rTensor_tmul, Submodule.subtype_apply]
    induction hm using Submodule.smul_induction_on' with
    | smul r hr m _ => rw [TensorProduct.smul_tmul, hN r hr n, tmul_zero]
    | add m _ n _ hm hn => rw [TensorProduct.add_tmul, hm, hn, add_zero]

/-- Tensoring the quotient by `I S M` is bijective if `I` annihilates the other factor. -/
theorem quotient_map_tensor_bijective (p : Ideal R)
    {N : Type*} [AddCommGroup N] [Module R N]
    (hN : ∀ r ∈ p, ∀ n : N, r • n = 0) :
    Function.Bijective
      (((p.map (algebraMap R S) • (⊤ : Submodule S M)).mkQ.restrictScalars R).rTensor N) := by
  let P := p.map (algebraMap R S) • (⊤ : Submodule S M)
  have hP : P.restrictScalars R = p • (⊤ : Submodule R M) := by
    simp only [P, Ideal.smul_restrictScalars, Submodule.restrictScalars_top]
  let e : (M ⧸ p • (⊤ : Submodule R M)) ≃ₗ[R] M ⧸ P :=
    Submodule.quotEquivOfEq _ _ hP.symm ≪≫ₗ
      Submodule.Quotient.restrictScalarsEquiv R P
  have heq : (P.mkQ.restrictScalars R).rTensor N = e.toLinearMap.rTensor N ∘ₗ
      (p • (⊤ : Submodule R M)).mkQ.rTensor N := by
    rw [← LinearMap.rTensor_comp]
    exact congrArg (LinearMap.rTensor N) (LinearMap.ext fun m ↦ by
      simp only [e, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
        LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply, Submodule.mkQ_apply,
        Submodule.quotEquivOfEq_mk, Submodule.Quotient.restrictScalarsEquiv_mk])
  rw [heq, LinearMap.coe_comp]
  exact (LinearEquiv.bijective (e.rTensor N)).comp (quotient_tensor_bijective p hN)

end TensorProduct

namespace TensorProduct

section QuotientScalars

variable {R : Type*} [CommRing R] (I : Ideal R)

/-- If `R ⧸ I` acts on both factors compatibly with `R`, tensoring over the quotient or over
`R` gives canonically isomorphic `R`-modules. The equivalence preserves pure tensors. -/
noncomputable def quotientScalarEquiv
    (M N : Type*) [AddCommGroup M] [Module R M] [Module (R ⧸ I) M]
    [IsScalarTower R (R ⧸ I) M] [AddCommGroup N] [Module R N] [Module (R ⧸ I) N]
    [IsScalarTower R (R ⧸ I) N] : M ⊗[R ⧸ I] N ≃ₗ[R] M ⊗[R] N := by
  have : CompatibleSMul R (R ⧸ I) M N :=
    CompatibleSMul.of_algebraMap_surjective _ _ Ideal.Quotient.mk_surjective
  exact equivOfCompatibleSMul R (R ⧸ I) R M N

variable {M M' N N' : Type*}
  [AddCommGroup M] [Module R M] [Module (R ⧸ I) M] [IsScalarTower R (R ⧸ I) M]
  [AddCommGroup M'] [Module R M'] [Module (R ⧸ I) M'] [IsScalarTower R (R ⧸ I) M']
  [AddCommGroup N] [Module R N] [Module (R ⧸ I) N] [IsScalarTower R (R ⧸ I) N]
  [AddCommGroup N'] [Module R N'] [Module (R ⧸ I) N'] [IsScalarTower R (R ⧸ I) N']

/-- The quotient-scalar comparison sends a pure tensor to the same pure tensor. -/
@[simp]
theorem quotientScalarEquiv_tmul (m : M) (n : N) :
    quotientScalarEquiv I M N (m ⊗ₜ[R ⧸ I] n) = m ⊗ₜ[R] n := (rfl)

/-- The inverse quotient-scalar comparison preserves pure tensors. -/
@[simp]
theorem quotientScalarEquiv_symm_tmul (m : M) (n : N) :
    (quotientScalarEquiv I M N).symm (m ⊗ₜ[R] n) = m ⊗ₜ[R ⧸ I] n := by
  apply (quotientScalarEquiv I M N).injective
  simp only [LinearEquiv.apply_symm_apply, quotientScalarEquiv_tmul]

/-- Changing from quotient scalars to base scalars commutes with tensoring two linear maps. -/
theorem quotientScalarEquiv_map (f : M →ₗ[R ⧸ I] M') (g : N →ₗ[R ⧸ I] N')
    (t : M ⊗[R ⧸ I] N) :
    quotientScalarEquiv I M' N' (TensorProduct.map f g t) =
      TensorProduct.map (f.restrictScalars R) (g.restrictScalars R)
        (quotientScalarEquiv I M N t) := by
  induction t with
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul m n => simp only [map_tmul, quotientScalarEquiv_tmul, LinearMap.restrictScalars_apply]

/-- Changing from quotient scalars to base scalars commutes with tensoring a map on the right. -/
theorem quotientScalarEquiv_lTensor (f : N →ₗ[R ⧸ I] N') (t : M ⊗[R ⧸ I] N) :
    quotientScalarEquiv I M N' (f.lTensor M t) =
      (f.restrictScalars R).lTensor M (quotientScalarEquiv I M N t) := by
  simpa only [LinearMap.lTensor_def, LinearMap.restrictScalars_id] using
    quotientScalarEquiv_map I (LinearMap.id : M →ₗ[R ⧸ I] M) f t

/-- Changing from quotient scalars to base scalars commutes with tensoring a map on the left. -/
theorem quotientScalarEquiv_rTensor (f : M →ₗ[R ⧸ I] M') (t : M ⊗[R ⧸ I] N) :
    quotientScalarEquiv I M' N (f.rTensor N t) =
      (f.restrictScalars R).rTensor N (quotientScalarEquiv I M N t) := by
  simpa only [LinearMap.rTensor_def, LinearMap.restrictScalars_id] using
    quotientScalarEquiv_map I f (LinearMap.id : N →ₗ[R ⧸ I] N) t

end QuotientScalars

end TensorProduct

namespace TauCeti

variable {R : Type*} (M : Type*) [CommRing R] [AddCommGroup M] [Module R M] (I : Ideal R)

/-- **Submodules of a reduction.** For an ideal `I` of `R`, the `R`-submodules of `M ⧸ I • M` are
the `R ⧸ I`-submodules of `(R ⧸ I) ⊗[R] M`, through the identification
`(R ⧸ I) ⊗[R] M ≅ M ⧸ I • M` of `TensorProduct.quotTensorEquivQuotSMul`: every scalar of `R ⧸ I`
acts as a scalar of `R`. -/
noncomputable def submoduleQuotSMulOrderIso :
    Submodule R (M ⧸ I • (⊤ : Submodule R M)) ≃o Submodule (R ⧸ I) ((R ⧸ I) ⊗[R] M) :=
  (Submodule.orderIsoMapComap (TensorProduct.quotTensorEquivQuotSMul M I).symm).trans
    { Submodule.equivOfScalarAction fun a : R ⧸ I ↦ by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
        exact ⟨r, fun x : (R ⧸ I) ⊗[R] M ↦ (algebraMap_smul (R ⧸ I) r x).symm⟩ with
      map_rel_iff' := by simp [le_iff_mem_imp_mem] }

/-- The vector `1 ⊗ x` of `(R ⧸ I) ⊗[R] M` lies in the submodule attached to a submodule `N` of
`M ⧸ I • M` exactly when the class of `x` lies in `N`. -/
@[simp]
theorem one_tmul_mem_submoduleQuotSMulOrderIso_iff
    (N : Submodule R (M ⧸ I • (⊤ : Submodule R M))) (x : M) :
    (1 : R ⧸ I) ⊗ₜ[R] x ∈ submoduleQuotSMulOrderIso M I N ↔ Submodule.Quotient.mk x ∈ N := by
  simp [submoduleQuotSMulOrderIso, Submodule.mem_map_equiv]

end TauCeti

namespace IsBaseChange

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- **Base change along a surjective ring map.** If `R → S` is surjective with kernel `I`, a map
`f : M → N` to an `S`-module exhibits `N` as the base change of `M` to `S` exactly when it is
surjective with kernel `I • M`. -/
theorem iff_of_surjective_algebraMap {S : Type*} [CommRing S] [Algebra R S] [Module S N]
    [IsScalarTower R S N] (hS : Function.Surjective (algebraMap R S)) (f : M →ₗ[R] N) :
    IsBaseChange S f ↔
      Function.Surjective f ∧ LinearMap.ker f = RingHom.ker (algebraMap R S) • ⊤ := by
  have hmk := TensorProduct.mk_surjective R M S hS
  have hker := TensorProduct.ker_mk_one_of_surjective (M := M) hS
  constructor
  · intro h
    have he : (h.equiv.restrictScalars R).toLinearMap ∘ₗ TensorProduct.mk R S M 1 = f :=
      LinearMap.ext fun x ↦ by simp
    rw [← he, LinearEquiv.ker_comp, hker]
    exact ⟨h.equiv.surjective.comp hmk, rfl⟩
  · rintro ⟨hf, hk⟩
    have hcomp (x : M) : f.liftBaseChange S (1 ⊗ₜ x) = f x := by simp
    refine .of_equiv (.ofBijective (f.liftBaseChange S)
      ⟨(injective_iff_map_eq_zero _).mpr fun z hz ↦ ?_, fun y ↦ ?_⟩) hcomp
    · obtain ⟨x, rfl⟩ := hmk z
      rwa [← LinearMap.mem_ker, hker, ← hk, LinearMap.mem_ker, ← hcomp]
    · exact (hf y).imp' _ fun x hx ↦ (hcomp x).trans hx

/-- A map exhibits scalar change to a quotient ring exactly when it is surjective and its
kernel is `I • ⊤`, the submodule of `I`-multiples in the source module. -/
theorem quotient_iff (I : Ideal R) [Module (R ⧸ I) N] [IsScalarTower R (R ⧸ I) N]
    (f : M →ₗ[R] N) :
    IsBaseChange (R ⧸ I) f ↔ Function.Surjective f ∧ LinearMap.ker f = I • ⊤ := by
  rw [iff_of_surjective_algebraMap Ideal.Quotient.mk_surjective, Ideal.Quotient.algebraMap_eq,
    Ideal.mk_ker]

end IsBaseChange

namespace LinearMap

variable {R S M N : Type*} [CommRing R] [CommRing S] [Algebra R S] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module S N] {f : M →ₛₗ[algebraMap R S] N}

/-- **Base change along a semilinear surjection.** Let `R → S` be surjective with kernel `I`, and
let `f : M → N` be a surjection onto an `S`-module, semilinear over `R → S`. If the kernel of `f` is
contained in `I • M`, then `f` exhibits `N` as the base change of `M` to `S`. -/
theorem isBaseChange_toLinearMapOfCompHom [Module R N] [IsScalarTower R S N]
    (hS : Function.Surjective (algebraMap R S)) (hf : Function.Surjective f)
    (hker : ker f ≤ RingHom.ker (algebraMap R S) • ⊤) :
    IsBaseChange S (f.toLinearMapOfCompHom fun a n ↦ (algebraMap_smul S a n).symm) :=
  (IsBaseChange.iff_of_surjective_algebraMap hS _).mpr ⟨by simpa using hf, le_antisymm
    (fun v hv ↦ hker (by simpa using hv)) fun v hv ↦ by
      simpa using f.map_eq_zero_of_mem_ker_smul_top hv⟩

/-- **The quotient by the kernel of a semilinear surjection.** Let `f : M → N` be a surjection onto
an `S`-module, semilinear over a surjection `R → S`. Then `s ⊗ [m] ↦ s • f m` is an isomorphism
`S ⊗[R] (M ⧸ ker f) ≃ N`. -/
noncomputable def tensorQuotKerEquivOfSurjective (hS : Function.Surjective (algebraMap R S))
    (hf : Function.Surjective f) : S ⊗[R] (M ⧸ ker f) ≃ₗ[S] N :=
  letI : Module R N := Module.compHom N (algebraMap R S)
  haveI : IsScalarTower R S N := .of_compHom R S N
  (isBaseChange_toLinearMapOfCompHom (f := (ker f).liftQ f le_rfl) hS
    (fun n ↦ (hf n).imp' _ fun _ h ↦ ((ker f).liftQ_apply f _).trans h)
    ((Submodule.ker_liftQ_eq_bot _ _ _ le_rfl).trans_le bot_le)).equiv

/-- The isomorphism `tensorQuotKerEquivOfSurjective` sends `s ⊗ [m]` to `s • f m`. -/
@[simp]
theorem tensorQuotKerEquivOfSurjective_tmul (hS : Function.Surjective (algebraMap R S))
    (hf : Function.Surjective f) (s : S) (m : M) :
    tensorQuotKerEquivOfSurjective hS hf (s ⊗ₜ Submodule.Quotient.mk m) = s • f m := by
  let : Module R N := Module.compHom N (algebraMap R S)
  have : IsScalarTower R S N := .of_compHom R S N
  rw [tensorQuotKerEquivOfSurjective, IsBaseChange.equiv_tmul, coe_toLinearMapOfCompHom,
    Submodule.liftQ_apply]

end LinearMap

namespace Ideal

variable {R : Type*} [CommRing R] (I : Ideal R) (M : Type*) [AddCommGroup M] [Module R M]

/-- The quotient map `M → M ⧸ I M` exhibits `M ⧸ I M` as the base change of `M` to `R ⧸ I`. -/
theorem isBaseChange_mkQ_smul_top : IsBaseChange (R ⧸ I) (I • (⊤ : Submodule R M)).mkQ :=
  (IsBaseChange.quotient_iff I _).mpr ⟨Submodule.mkQ_surjective _, Submodule.ker_mkQ _⟩

section BaseChange

open TensorProduct

variable {S : Type*} [CommRing S] [Algebra R S] (J : Ideal S)

/-- For an ideal `J` of an `R`-algebra `S`, the reduction of `S ⊗[R] M` modulo `J` is
`(S ⧸ J) ⊗[R] M`. -/
noncomputable def quotSMulTopBaseChangeEquiv :
    ((S ⊗[R] M) ⧸ J • (⊤ : Submodule S (S ⊗[R] M))) ≃ₗ[S ⧸ J] (S ⧸ J) ⊗[R] M :=
  (J.isBaseChange_mkQ_smul_top _).equiv.symm ≪≫ₗ
    AlgebraTensorModule.cancelBaseChange R S (S ⧸ J) (S ⧸ J) M

variable {M}

/-- `Ideal.quotSMulTopBaseChangeEquiv` sends the class of `z` to its image under
`S ⊗[R] M → (S ⧸ J) ⊗[R] M`. -/
@[simp]
theorem quotSMulTopBaseChangeEquiv_mk (z : S ⊗[R] M) :
    J.quotSMulTopBaseChangeEquiv M (Submodule.Quotient.mk z) =
      (Ideal.Quotient.mkₐ R J).toLinearMap.rTensor M z := by
  have h : (J.isBaseChange_mkQ_smul_top (S ⊗[R] M)).equiv.symm (Submodule.Quotient.mk z) =
      1 ⊗ₜ z := (J.isBaseChange_mkQ_smul_top (S ⊗[R] M)).equiv_symm_apply z
  have hmk : IsScalarTower.toAlgHom R S (S ⧸ J) = Ideal.Quotient.mkₐ R J :=
    AlgHom.ext fun _ ↦ by simp
  rw [quotSMulTopBaseChangeEquiv, LinearEquiv.trans_apply, h,
    AlgebraTensorModule.cancelBaseChange_tmul_eq_smul_rTensor, one_smul, hmk]

/-- The inverse of `Ideal.quotSMulTopBaseChangeEquiv` sends `[s] ⊗ m` to the class of `s ⊗ m`. -/
@[simp]
theorem quotSMulTopBaseChangeEquiv_symm_mk_tmul (s : S) (m : M) :
    (J.quotSMulTopBaseChangeEquiv M).symm (Ideal.Quotient.mk J s ⊗ₜ[R] m) =
      Submodule.Quotient.mk (s ⊗ₜ m) := by
  rw [LinearEquiv.symm_apply_eq, quotSMulTopBaseChangeEquiv_mk]
  simp

variable {J}

/-- A submodule `N` of `S ⊗[R] M` containing `J • (S ⊗[R] M)` is the inverse image of the span of
its image in `(S ⧸ J) ⊗[R] M`. -/
theorem rTensor_mkₐ_mem_span_image_iff {N : Submodule S (S ⊗[R] M)} (hN : J • ⊤ ≤ N)
    {z : S ⊗[R] M} :
    (Ideal.Quotient.mkₐ R J).toLinearMap.rTensor M z ∈ Submodule.span (S ⧸ J)
      ((Ideal.Quotient.mkₐ R J).toLinearMap.rTensor M '' N) ↔ z ∈ N := by
  let q := (J • ⊤ : Submodule S (S ⊗[R] M)).mkQ
  -- Through the isomorphism, the image of `N` is its image in `(S ⊗[R] M) ⧸ J • (S ⊗[R] M)`.
  have himage : (Ideal.Quotient.mkₐ R J).toLinearMap.rTensor M '' N =
      (J.quotSMulTopBaseChangeEquiv M).toLinearMap '' (q '' N) := by
    rw [← Set.image_comp]
    exact Set.image_congr fun w _ ↦ (J.quotSMulTopBaseChangeEquiv_mk w).symm
  -- That image is already a submodule, so passing to its span over `S ⧸ J` changes nothing.
  have hspan : (Submodule.span (S ⧸ J) (q '' N)).restrictScalars S = N.map q := by
    rw [Submodule.restrictScalars_span S _ Ideal.Quotient.mk_surjective, ← Submodule.map_coe,
      Submodule.span_eq]
  -- As `N` contains the kernel of the quotient map, it is the inverse image of its image.
  have hcomap : (N.map q).comap q = N := by rw [Submodule.comap_map_mkQ, sup_eq_right.2 hN]
  calc
    _ ↔ q z ∈ Submodule.span (S ⧸ J) (q '' N) := by
      rw [himage, ← Submodule.map_span, ← quotSMulTopBaseChangeEquiv_mk]
      exact (J.quotSMulTopBaseChangeEquiv M).injective.mem_set_image
    _ ↔ z ∈ (N.map q).comap q := by
      rw [← Submodule.restrictScalars_mem S, hspan, Submodule.mem_comap]
    _ ↔ z ∈ N := by rw [hcomap]

end BaseChange

end Ideal

namespace Submodule

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- An element of `M ⊗[R] Q` maps to zero in `(M ⧸ p) ⊗[R] Q` if and only if it lies in the range
of `p ⊗[R] Q → M ⊗[R] Q`. This is the elementwise form of `rTensor_mkQ`. -/
theorem rTensor_mkQ_apply_eq_zero_iff {Q : Type*} [AddCommMonoid Q] [Module R Q]
    (p : Submodule R M) (x : M ⊗[R] Q) :
    p.mkQ.rTensor Q x = 0 ↔ x ∈ LinearMap.range (p.subtype.rTensor Q) := by
  -- `Q` is a module over the ring `R`, so it has the negation that `rTensor_mkQ` asks for.
  let _ : AddCommGroup Q := Module.addCommMonoidToAddCommGroup R
  rw [← rTensor_mkQ, LinearMap.mem_ker]

end Submodule

section ReductionMod

variable {R M M' : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup M'] [Module R M'] {r : R}

/-- If `f : M →ₗ[R] M'` is surjective with kernel `r • M`, then `f.lTensor L` has kernel
`r • (L ⊗[R] M)`. -/
theorem LinearMap.exact_smul_lTensor (L : Type*) [AddCommGroup L] [Module R L]
    {f : M →ₗ[R] M'} (hf_exact : Function.Exact (r • ·) f) (hf_surj : Function.Surjective f) :
    Function.Exact (r • · : L ⊗[R] M → L ⊗[R] M) (f.lTensor L) := by
  have h := lTensor_exact L (f := DistribSMul.toLinearMap R M r)
    (fun x ↦ by simpa [Set.mem_range, DistribSMul.toLinearMap_apply] using hf_exact x) hf_surj
  rwa [LinearMap.lTensor_smul_action] at h

/-- If `f : M →ₗ[R] M'` is surjective with kernel `r • M`, then `f.rTensor L` has kernel
`r • (M ⊗[R] L)`. -/
theorem LinearMap.exact_smul_rTensor (L : Type*) [AddCommGroup L] [Module R L]
    {f : M →ₗ[R] M'} (hf_exact : Function.Exact (r • ·) f) (hf_surj : Function.Surjective f) :
    Function.Exact (r • · : M ⊗[R] L → M ⊗[R] L) (f.rTensor L) := by
  have h := rTensor_exact L (f := DistribSMul.toLinearMap R M r)
    (fun x ↦ by simpa [Set.mem_range, DistribSMul.toLinearMap_apply] using hf_exact x) hf_surj
  rwa [LinearMap.rTensor_smul_action] at h

/-- If `f : M →ₗ[R] M'` is surjective with kernel `r • M` and `r` kills `L`, then `f.lTensor L` is
bijective. -/
theorem LinearMap.lTensor_bijective_of_exact_smul {L : Type*} [AddCommGroup L] [Module R L]
    {f : M →ₗ[R] M'} (hf_exact : Function.Exact (r • ·) f) (hf_surj : Function.Surjective f)
    (hL : ∀ y : L, r • y = 0) : Function.Bijective (f.lTensor L) := by
  have h_exact := f.exact_smul_lTensor L hf_exact hf_surj
  have h_zero : (DistribSMul.toLinearMap R (L ⊗[R] M) r) = 0 :=
    TensorProduct.ext' fun x y ↦ by simp [TensorProduct.smul_tmul', hL]
  exact ⟨(LinearMap.injective_iff_eq_zero_of_exact h_exact).mpr h_zero,
    LinearMap.lTensor_surjective L hf_surj⟩

/-- If `f : M →ₗ[R] M'` is surjective with kernel `r • M` and `r` kills `L`, then `f.rTensor L` is
bijective. -/
theorem LinearMap.rTensor_bijective_of_exact_smul {L : Type*} [AddCommGroup L] [Module R L]
    {f : M →ₗ[R] M'} (hf_exact : Function.Exact (r • ·) f) (hf_surj : Function.Surjective f)
    (hL : ∀ y : L, r • y = 0) : Function.Bijective (f.rTensor L) := by
  have h_exact := f.exact_smul_rTensor L hf_exact hf_surj
  have h_zero : (DistribSMul.toLinearMap R (M ⊗[R] L) r) = 0 :=
    TensorProduct.ext' fun x y ↦ by
      simp [TensorProduct.smul_tmul', TensorProduct.smul_tmul, hL]
  exact ⟨(LinearMap.injective_iff_eq_zero_of_exact h_exact).mpr h_zero,
    LinearMap.rTensor_surjective L hf_surj⟩

end ReductionMod
