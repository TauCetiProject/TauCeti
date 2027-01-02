/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.Convolution
public import Mathlib.RingTheory.Coalgebra.Equiv
public import Mathlib.RingTheory.Coalgebra.GroupLike
public import Mathlib.RingTheory.Flat.Basic
public import TauCeti.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.LeftExact
import TauCeti.RingTheory.TensorProduct.Injective
import TauCeti.RingTheory.TensorProduct.Maps

/-!
# Comultiplication as a convolution product

Let `C` be an `R`-algebra carrying a comultiplication. This file records that, for the convolution
product of linear maps `C →ₗ[R] C ⊗[R] C`, comultiplication is the convolution product of the two
canonical inclusions `c ↦ c ⊗ₜ 1` and `c ↦ 1 ⊗ₜ c` of `C` into its tensor square.

For the convolution dual `Module.Dual R C` of a module carrying comultiplication and counit
data, the element `1` is the counit and multiplication is successive contraction of
comultiplication. The counit laws, which hold for a `Coalgebra`, make this `1` a multiplicative
identity; without them it need not be one.

The file also provides the exterior convolution product `WithConv.mulTensor`: linear maps
out of modules `M` and `N`, valued in a (not necessarily unital or associative) algebra,
applied legwise on `M ⊗[R] N` and multiplied in the codomain. Its normalization rules (zero,
addition, scalars) and its multiplicativity for the convolution product make it the engine for
composition-level convolution calculations: when the coefficient multiplication is commutative
and associative, convolution products interleave legwise. Composing a multiplicative map with a
multiplication gives its exterior square (`NonUnitalAlgHom.toConv_coe_comp_mul'`, with the
algebra-map form `AlgHom.toConv_toLinearMap_comp_mul'`), and conversely a unital linear
map satisfying this identity is an algebra map (`AlgHom.ofConvMul`). The Leibniz-rule
counterpart, that a counit-valued derivation composed with multiplication is the sum of its two
exterior products with the counit, is in `TauCeti/Algebra/AlgebraicGroup/Tangent/Basic.lean`.

The file also records how convolution algebras change with their coefficients. An algebra
map `g : B →ₐ[R] B'` induces Mathlib's `AlgHom.convPostcomp` on convolution algebras, and when
`B'` is a `B`-algebra with a finite basis over `B`, taking coordinates identifies the
convolution algebra with coefficients in `B'` with a free module over the one with coefficients
in `B`. A coalgebra equivalence of the sources together with an algebra equivalence of the
coefficients identifies the convolution algebras, by conjugation.

Finally, convolution products respect submodule-valued maps: the convolution product of maps with
values in `R`-submodules `M` and `N` of the algebra has values in `M * N`, so the `n`-th
convolution power of a map with values in `M` has values in `M ^ n`. Applied to an ideal `I`,
viewed as an `R`-submodule, and a point `x = 1 + D` of an affine group with `D` valued in `I`,
this controls the binomial expansion of the powers of `x`.

Last, a product map is dominant when one pair of points detects it: if `x` and `y` are linear maps
into an algebra whose convolution product `(x ∘ f) * (y ∘ g)` is injective, then `(f ⊗ g) ∘ Δ` is
injective.

## Main declarations

* `LinearMap.ofConv_one_eq_counit`: the convolution dual's `1` is the counit.
* `LinearMap.convMul_eq_comp_tensorComponent`: convolution-dual multiplication as contraction.
* `LinearMap.tensorComponent_lTensor_comul`: successive contractions on the right tensor factor.
* `LinearMap.toConv_comp_convMul_of_forall`: post-composition of a convolution product with a linear
  map which need not be multiplicative.
* `LinearMap.id_mul_algebraLinearMap_comp`: the convolution of the identity with a functional is
  the contraction of the comultiplication with that functional.
* `LinearMap.algebraLinearMap_comp_mul_id`: the mirror statement, contracting on the left.
* `LinearMap.comp_algebraLinearMap_comp_convMul` and
  `LinearMap.comp_convMul_algebraLinearMap_comp`: a linear map between algebras commutes with
  convolution by a functional on the left and on the right.
* `IsGroupLikeElem.ofConv_convMul_apply`: at a group-like element, a convolution product is the
  product of the values.
* `IsGroupLikeElem.evalConv`: evaluation at a group-like element, as a homomorphism of
  convolution algebras into the coefficients.
* `CoalgHom.mem_range_convPrecomp_iff_of_surjective`: the linear maps which factor through a
  surjective coalgebra homomorphism are those vanishing on its kernel.
* `TauCeti.Coalgebra.comul_eq_convMul_includeLeft_includeRight`: comultiplication as the
  convolution product of the two tensor inclusions.
* `TauCeti.Bialgebra.comulPoint_eq_include_mul`: the corresponding identity for the
  algebra-hom points of a commutative bialgebra.
* `AlgHom.toConv_comp_comulAlgHom`: the functorial form of the previous identity, after
  post-composing with an arbitrary algebra map out of the tensor square.
* `AlgHom.toConv_comp_map_comp_comulAlgHom`: the corresponding formula for an algebra map out of
  `B ⊗[R] C`, composed with `(f ⊗ g) ∘ Δ`.
* `AlgHom.toConv_mul_toConv`: the convolution product of two algebra-map points `f` and `g` is
  the point `μ ∘ (f ⊗ g) ∘ Δ`.
* `AlgHom.toConv_comp_convMul_toConv_comp_apply`: the value of the product `(a ∘ f) * (b ∘ f')` of
  points, for algebra maps `f` and `f'`, in terms of `(f ⊗ f') ∘ Δ`.
  `AlgHom.convMul_toConv_comp_apply` and `AlgHom.toConv_comp_convMul_apply` are the cases
  `g * (b ∘ f)` and `(a ∘ f) * g`, in terms of `(id ⊗ f) ∘ Δ` and `(f ⊗ id) ∘ Δ`.
* `AlgHom.convMul_comp_apply_eq_zero_of_injective`: whether a function vanishes on the products of
  the specializations of two independent points can be tested after an injective extension of the
  values of the first point.
* `AlgHom.convMul_comp_bialgHom_distrib'`: pre-composition with a morphism of bialgebras
  distributes over the convolution product of algebra maps, for a source that need not be
  commutative.
* `TauCeti.Bialgebra.ofConv_one_eq_counitAlgHom` and `TauCeti.Bialgebra.toConv_counitAlgHom`
  identify the counit with the identity base-valued point.
* `AlgHom.map_comp_comulAlgHom_of_mul`: an algebra map into a commutative bialgebra respects
  the comultiplications when pre-composition with it is multiplicative on points.
* `AlgHom.translatedAlgHom`: the algebra map of `(x, g) ↦ f(x) * g` for a point `f`, with
  `AlgHom.toConv_translatedAlgHom`: it is the product of `f` and the projection as points.
* `WithConv.mulTensor`: the exterior convolution product, with its
  normalization rules, `WithConv.mulTensor_convMul` and `WithConv.mulTensor_one_one`; its
  products with the convolution unit on opposite sides commute
  (`WithConv.commute_mulTensor_one_mulTensor_one`).
* `Units.mulTensorUnits`: the exterior product of convolution units, with multiplication
  and inversion on each factor (`Units.mulTensorUnits_mul` and `Units.mulTensorUnits_inv`).
* `WithConv.mulTensorAlgHom`: the exterior product as an algebra map from the tensor product
  of convolution algebras.
* `WithConv.ofConv_mul'_map_apply`: multiplying the legs of a tensor of convolution functionals
  after precomposing them with linear maps evaluates its exterior product on the transformed
  comultiplication.
* `NonUnitalAlgHom.toConv_coe_comp_mul'`: a non-unital algebra map composed with
  multiplication is its own exterior square, with the algebra-map form
  `AlgHom.toConv_toLinearMap_comp_mul'`; conversely, `AlgHom.ofConvMul` builds an algebra map
  from a unital linear map satisfying this identity.
* `WithConv.toConv_toLinearMap_injective`: a point `A →ₐ[R] C` is determined by its image in the
  convolution algebra of linear maps.
* `AlgHom.convPostcomp_mulTensor`: post-composition with an algebra map of the coefficients
  commutes with the exterior product.
* `Module.Basis.convCoordEquiv`: the coordinates of a convolution-algebra element in a finite
  basis of the coefficients, with `Module.Basis.convCoordEquiv_convPostcomp_mul` recording that
  they are linear over the convolution algebra of the smaller coefficient ring.
* `CoalgEquiv.convCongr`: a coalgebra equivalence of the sources and an algebra equivalence of
  the coefficients identify the convolution algebras, by `f ↦ e₂ ∘ f ∘ e₁⁻¹`.
* `LinearMap.convMul_apply_mem_mul` and `LinearMap.convPow_apply_mem_pow`: convolution products
  and powers of submodule-valued maps.
* `LinearMap.injective_map_comp_comul_of_injective_convMul`: `(f ⊗ g) ∘ Δ` is injective when a
  convolution product `(x ∘ f) * (y ∘ g)` is.
-/

public section

open TensorProduct WithConv

/-- Precomposition with a linear map that preserves comultiplication preserves convolution
products. This extends `LinearMap.convMul_comp_coalgHom_distrib` to maps that need not
preserve the counit. -/
theorem WithConv.convMul_comp_distrib_of_comul_comp
    {R C D A : Type*} [CommSemiring R]
    [AddCommMonoid C] [Module R C] [CoalgebraStruct R C]
    [AddCommMonoid D] [Module R D] [CoalgebraStruct R D]
    [NonUnitalNonAssocSemiring A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]
    (f g : WithConv (C →ₗ[R] A)) (h : D →ₗ[R] C)
    (hh : Coalgebra.comul ∘ₗ h = TensorProduct.map h h ∘ₗ Coalgebra.comul) :
    toConv ((f * g).ofConv ∘ₗ h) =
      toConv (f.ofConv ∘ₗ h) * toConv (g.ofConv ∘ₗ h) := by
  simp only [LinearMap.convMul_def, ofConv_toConv, LinearMap.comp_assoc, hh]
  rw [← LinearMap.comp_assoc _ (map h h) (map f.ofConv g.ofConv), TensorProduct.map_comp]

open scoped Coalgebra in
/-- Convolution associativity in a finite representation of the coproduct. -/
theorem Coalgebra.Repr.sum_mul_assoc {R K A : Type*} [CommSemiring R] [AddCommMonoid K]
    [Module R K] [Coalgebra R K] [NonUnitalSemiring A] [Module R A] [SMulCommClass R A A]
    [IsScalarTower R A A] {k : K} {ι : Type*} (r : Coalgebra.Repr R k ι) (p q z : K →ₗ[R] A) :
    (∑ i ∈ r.index, (∑ j ∈ (ℛ R (r.left i)).index,
      p ((ℛ R (r.left i)).left j) * q ((ℛ R (r.left i)).right j)) * z (r.right i)) =
    ∑ i ∈ r.index, p (r.left i) * ∑ j ∈ (ℛ R (r.right i)).index,
      q ((ℛ R (r.right i)).left j) * z ((ℛ R (r.right i)).right j) := by
  have h := congrArg (fun f : WithConv (K →ₗ[R] A) => f k)
    (mul_assoc (toConv p) (toConv q) (toConv z))
  simp only [Coalgebra.Repr.convMul_apply r, Coalgebra.Repr.convMul_apply (ℛ R _)] at h
  exact h

namespace LinearMap

variable {R C : Type*} [CommSemiring R]
  [AddCommMonoid C] [Module R C] [CoalgebraStruct R C]

/-- The element `1` of the convolution dual is the counit. When the counit laws hold, as for a
`Coalgebra`, it is a multiplicative identity. -/
@[simp]
theorem ofConv_one_eq_counit :
    (1 : WithConv (Module.Dual R C)).ofConv = Coalgebra.counit := by
  simp [convOne_def]

/-- Multiplication in the convolution dual is successive contraction of comultiplication. -/
theorem convMul_eq_comp_tensorComponent (f g : WithConv (Module.Dual R C)) :
    (f * g).ofConv = f.ofConv ∘ₗ tensorComponent g.ofConv ∘ₗ Coalgebra.comul := by
  have hp : f.ofConv ∘ₗ tensorComponent g.ofConv =
      LinearMap.mul' R R ∘ₗ TensorProduct.map f.ofConv g.ofConv := by
    ext c d
    simp [mul_comm]
  rw [← comp_assoc, hp, convMul_def, comp_assoc]

/-- Successive contractions of a comultiplication on the right tensor factor are
contraction by the convolution product. -/
theorem tensorComponent_lTensor_comul {M : Type*} [AddCommMonoid M] [Module R M]
    (f g : WithConv (Module.Dual R C)) (x : M ⊗[R] C) :
    tensorComponent f.ofConv
        ((tensorComponent g.ofConv).lTensor M (Coalgebra.comul.lTensor M x)) =
      tensorComponent (f * g).ofConv x := by
  simp [lTensor_def, convMul_eq_comp_tensorComponent, comp_assoc]

/-- Let `ψ : S → B` be a linear map between algebras which carries each product `α x * β y` to
`α' x * β' y`. Then `ψ ∘ (α * β) = α' * β'` for the convolution product. -/
theorem toConv_comp_convMul_of_forall {S B : Type*} [Semiring S] [Algebra R S] [Semiring B]
    [Algebra R B] (ψ : S →ₗ[R] B) {α β : WithConv (C →ₗ[R] S)} {α' β' : WithConv (C →ₗ[R] B)}
    (h : ∀ x y, ψ (α.ofConv x * β.ofConv y) = α'.ofConv x * β'.ofConv y) :
    toConv (ψ ∘ₗ (α * β).ofConv) = α' * β' := by
  ext c
  rw [ofConv_toConv, comp_apply, convMul_apply, convMul_apply]
  induction Coalgebra.comul (R := R) c using TensorProduct.inductionOn with
  | tmul x y => simp [h]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Convolving the identity of an algebra carrying a comultiplication with a functional, viewed
as an algebra-valued map, is the contraction of the comultiplication with that functional:
`c ↦ ∑ c₁ φ(c₂)`. -/
theorem id_mul_algebraLinearMap_comp {A : Type*} [Semiring A] [Algebra R A]
    [CoalgebraStruct R A] (φ : A →ₗ[R] R) :
    (toConv (LinearMap.id : A →ₗ[R] A) * toConv (Algebra.linearMap R A ∘ₗ φ)).ofConv =
      tensorComponent φ ∘ₗ Coalgebra.comul := by
  ext a
  simp only [convMul_apply, coe_comp, Function.comp_apply]
  induction (Coalgebra.comul (R := R) a : A ⊗[R] A) using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b c => simp [Algebra.smul_def, Algebra.commutes]

/-- Convolving a functional, viewed as an algebra-valued map, with the identity of an algebra
carrying a comultiplication is the contraction of the comultiplication with that functional on
the left: `c ↦ ∑ φ(c₁) c₂`. -/
theorem algebraLinearMap_comp_mul_id {A : Type*} [Semiring A] [Algebra R A]
    [CoalgebraStruct R A] (φ : A →ₗ[R] R) :
    (toConv (Algebra.linearMap R A ∘ₗ φ) * toConv (LinearMap.id : A →ₗ[R] A)).ofConv =
      (TensorProduct.lid R A).toLinearMap ∘ₗ φ.rTensor A ∘ₗ Coalgebra.comul := by
  ext a
  simp only [convMul_apply, coe_comp, Function.comp_apply]
  induction (Coalgebra.comul (R := R) a : A ⊗[R] A) using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b c => simp [Algebra.smul_def]

section LinearCoefficients

variable {A B : Type*} [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]

/-- A linear map `L : A → B` of algebras commutes with convolution on the left by a functional `φ`:
`L ∘ (φ * f) = φ * (L ∘ f)`, where `φ` takes values in the base ring. The map `L` need not be
multiplicative. For an algebra map see `LinearMap.algHom_comp_convMul_distrib`. -/
theorem comp_algebraLinearMap_comp_convMul (L : A →ₗ[R] B) (φ : C →ₗ[R] R)
    (f : WithConv (C →ₗ[R] A)) :
    L ∘ₗ (toConv (Algebra.linearMap R A ∘ₗ φ) * f).ofConv =
      (toConv (Algebra.linearMap R B ∘ₗ φ) * toConv (L ∘ₗ f.ofConv)).ofConv := by
  ext c
  simp only [convMul_apply, comp_apply]
  induction Coalgebra.comul (R := R) c using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y => simp [← Algebra.smul_def]

/-- A linear map `L : A → B` of algebras commutes with convolution on the right by a functional `φ`:
`L ∘ (f * φ) = (L ∘ f) * φ`, where `φ` takes values in the base ring. -/
theorem comp_convMul_algebraLinearMap_comp (L : A →ₗ[R] B) (f : WithConv (C →ₗ[R] A))
    (φ : C →ₗ[R] R) :
    L ∘ₗ (f * toConv (Algebra.linearMap R A ∘ₗ φ)).ofConv =
      (toConv (L ∘ₗ f.ofConv) * toConv (Algebra.linearMap R B ∘ₗ φ)).ofConv := by
  ext c
  simp only [convMul_apply, comp_apply]
  induction Coalgebra.comul (R := R) c using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y => simp [← Algebra.commutes, ← Algebra.smul_def]

end LinearCoefficients

end LinearMap

/-- A convolution product evaluated at a group-like element is the product of the values. -/
theorem IsGroupLikeElem.ofConv_convMul_apply {R C A : Type*} [CommSemiring R] [AddCommMonoid C]
    [Module R C] [Coalgebra R C] [Semiring A] [Algebra R A] {c : C} (hc : IsGroupLikeElem R c)
    (f g : WithConv (C →ₗ[R] A)) : (f * g).ofConv c = f.ofConv c * g.ofConv c := by
  rw [LinearMap.convMul_apply, hc.comul_eq_tmul_self, TensorProduct.map_tmul,
    LinearMap.mul'_apply]

namespace IsGroupLikeElem

variable {R C M : Type*} [CommSemiring R] [CommSemiring C] [Algebra R C]
  [AddCommMonoid M] [Module R M] [Coalgebra R M] {m : M}

/-- Evaluation at a group-like element, a homomorphism from the convolution algebra to the
coefficients. -/
noncomputable def evalConv (hm : IsGroupLikeElem R m) : WithConv (M →ₗ[R] C) →ₐ[C] C where
  toFun f := f.ofConv m
  map_one' := by simp [hm.counit_eq_one]
  map_mul' f g := hm.ofConv_convMul_apply f g
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' c := by simp [Algebra.algebraMap_eq_smul_one, hm.counit_eq_one]

@[simp, grind =]
theorem evalConv_apply (hm : IsGroupLikeElem R m) (f : WithConv (M →ₗ[R] C)) :
    hm.evalConv f = f.ofConv m :=
  (rfl)

end IsGroupLikeElem

/-- The range of precomposition with a surjective coalgebra homomorphism consists of the linear maps
vanishing on its kernel. -/
theorem CoalgHom.mem_range_convPrecomp_iff_of_surjective {R A C D : Type*} [CommRing R]
    [Ring A] [Algebra R A] [AddCommGroup C] [Module R C] [Coalgebra R C]
    [AddCommGroup D] [Module R D] [Coalgebra R D]
    {f : C →ₗc[R] D} (hf : Function.Surjective f) {φ : WithConv (C →ₗ[R] A)} :
    φ ∈ (f.convPrecomp (A := A)).range ↔
      LinearMap.ker (f : C →ₗ[R] D) ≤ LinearMap.ker φ.ofConv := by
  rw [LinearMap.le_ker_iff_comp_subtype_eq_zero, ← LinearMap.lcomp_apply' (S := R),
    LinearMap.exact_lcomp_of_exact_of_surjective A
      (LinearMap.exact_subtype_ker_map (f : C →ₗ[R] D)) hf,
    AlgHom.mem_range, Set.mem_range]
  constructor
  · rintro ⟨ψ, rfl⟩
    exact ⟨ψ.ofConv, by ext; simp⟩
  · rintro ⟨ψ, hψ⟩
    refine ⟨toConv ψ, ?_⟩
    ext x
    simp [← hψ]

namespace TauCeti

namespace Coalgebra

variable {R : Type*} {C : Type*} [CommSemiring R] [Semiring C] [Algebra R C]
  [_root_.CoalgebraStruct R C]

/-- **Comultiplication is the convolution product of the two tensor inclusions.** In the
convolution product on maps `C →ₗ[R] C ⊗[R] C`, the product of `includeLeft` and `includeRight`
multiplies the two legs of `Δ c` back together in order, which is `Δ` itself.

Only the comultiplication *data* is used, so this needs `CoalgebraStruct` rather than
`Coalgebra`: no coalgebra law, bialgebra compatibility or antipode axiom enters. -/
theorem comul_eq_convMul_includeLeft_includeRight :
    (toConv (Coalgebra.comul : C →ₗ[R] C ⊗[R] C) : WithConv (C →ₗ[R] C ⊗[R] C)) =
      toConv (Algebra.TensorProduct.includeLeft (R := R) (A := C) (B := C)).toLinearMap *
        toConv (Algebra.TensorProduct.includeRight (R := R) (A := C) (B := C)).toLinearMap := by
  apply WithConv.ofConv_injective
  have hmul : LinearMap.mul' R (C ⊗[R] C) ∘ₗ
      TensorProduct.map
        (Algebra.TensorProduct.includeLeft (R := R) (A := C) (B := C)).toLinearMap
        (Algebra.TensorProduct.includeRight (R := R) (A := C) (B := C)).toLinearMap =
      LinearMap.id := by
    -- Mathlib's `lmul'_comp_map` requires a commutative target algebra, whereas `C ⊗[R] C`
    -- is only a semiring here. `lift_includeLeft_includeRight` computes the same pure tensors,
    -- but identifying this linear composite still requires tensor-product extensionality.
    apply TensorProduct.ext
    ext x y
    simp
  simp only [LinearMap.convMul_def]
  rw [← LinearMap.comp_assoc, hmul]
  simp

end Coalgebra

namespace Bialgebra

variable {R : Type*} [CommSemiring R]

section Semiring

variable {H : Type*} [Semiring H] [_root_.Bialgebra R H]

/-- **Post-composition splits the comultiplication point into its two inclusions.** For any
algebra map `φ` out of the tensor square, the point `φ ∘ Δ` is the convolution product of `φ`
restricted along the two inclusions.

The convolution monoid here is the one on points of `H` with values in the *commutative* algebra
`A`, so `H` itself need only be a semiring: the tensor square `H ⊗[R] H` is used solely as the
source of `φ`, never as a convolution target. That is why this is proved from the linear-map
identity `TauCeti.Coalgebra.comul_eq_convMul_includeLeft_includeRight` rather than from
`TauCeti.Bialgebra.comulPoint_eq_include_mul`, which needs `H ⊗[R] H` to be commutative. -/
theorem _root_.AlgHom.toConv_comp_comulAlgHom {A : Type*} [CommSemiring A] [Algebra R A]
    (phi : H ⊗[R] H →ₐ[R] A) :
    toConv (phi.comp (Bialgebra.comulAlgHom R H)) =
      toConv (phi.comp (Algebra.TensorProduct.includeLeft
        (R := R) (A := H) (B := H))) *
      toConv (phi.comp (Algebra.TensorProduct.includeRight
        (R := R) (A := H) (B := H))) := by
  apply WithConv.ofConv_injective
  apply AlgHom.toLinearMap_injective
  apply WithConv.toConv_injective
  rw [AlgHom.toLinearMap_convMul, AlgHom.comp_toLinearMap, Bialgebra.toLinearMap_comulAlgHom]
  -- Split `Δ` into the two tensor inclusions and distribute `phi` over their product.
  rw [← ofConv_toConv Coalgebra.comul, Coalgebra.comul_eq_convMul_includeLeft_includeRight,
    LinearMap.algHom_comp_convMul_distrib, toConv_ofConv]
  simp only [AlgHom.comp_toLinearMap]

/-- Composing a point `phi` of `B ⊗[R] C` with `(f ⊗ g) ∘ Δ` multiplies the points `phi ∘ f` and
`phi ∘ g` given by its two factors. -/
theorem _root_.AlgHom.toConv_comp_map_comp_comulAlgHom {A B C : Type*} [CommSemiring A]
    [Algebra R A] [Semiring B] [Algebra R B] [Semiring C] [Algebra R C] (phi : B ⊗[R] C →ₐ[R] A)
    (f : H →ₐ[R] B) (g : H →ₐ[R] C) :
    toConv (phi.comp ((Algebra.TensorProduct.map f g).comp (Bialgebra.comulAlgHom R H))) =
      toConv ((phi.comp Algebra.TensorProduct.includeLeft).comp f) *
        toConv ((phi.comp Algebra.TensorProduct.includeRight).comp g) := by
  rw [← AlgHom.comp_assoc, AlgHom.toConv_comp_comulAlgHom]
  simp only [AlgHom.comp_assoc, Algebra.TensorProduct.map_comp_includeLeft,
    Algebra.TensorProduct.map_comp_includeRight]

/-- **The convolution product of two points** `f g : H →ₐ[R] A` with values in a commutative
algebra is `μ ∘ (f ⊗ g) ∘ Δ`, written as the point of `H ⊗[R] H` that `f` and `g` induce composed
with the comultiplication. Together with `AlgHom.convOne_def`, this turns `f * g = 1` into the
identity `μ ∘ (f ⊗ g) ∘ Δ = η ∘ ε` of algebra maps. -/
theorem _root_.AlgHom.toConv_mul_toConv {A : Type*} [CommSemiring A] [Algebra R A]
    (f g : H →ₐ[R] A) :
    toConv f * toConv g = toConv ((Algebra.TensorProduct.lift f g fun _ _ ↦ .all _ _).comp
      (Bialgebra.comulAlgHom R H)) := by
  rw [AlgHom.toConv_comp_comulAlgHom, Algebra.TensorProduct.lift_comp_includeLeft,
    Algebra.TensorProduct.lift_comp_includeRight']

/-- The value at `c` of the product of the points `a ∘ f` and `b ∘ f'` is the value of the product
map of `a` and `b` at `(f ⊗ f')(Δ c)`. -/
theorem _root_.AlgHom.toConv_comp_convMul_toConv_comp_apply {D E A : Type*} [Semiring D]
    [Algebra R D] [Semiring E] [Algebra R E] [CommSemiring A] [Algebra R A] (a : D →ₐ[R] A)
    (f : H →ₐ[R] D) (b : E →ₐ[R] A) (f' : H →ₐ[R] E) (c : H) :
    (toConv (a.comp f) * toConv (b.comp f')).ofConv c =
      Algebra.TensorProduct.lift a b (fun _ _ ↦ .all _ _)
        (Algebra.TensorProduct.map f f' (Coalgebra.comul (R := R) c)) := by
  rw [AlgHom.convMul_def, ofConv_toConv, ofConv_toConv, ofConv_toConv,
    Algebra.TensorProduct.map_comp, AlgHom.comp_assoc, ← AlgHom.comp_assoc,
    Algebra.TensorProduct.lmul'_comp_map, AlgHom.comp_apply, AlgHom.comp_apply,
    Bialgebra.comulAlgHom_apply]

/-- The value at `c` of the product of the points `g` and `b ∘ f` is the value of the product map of
`g` and `b` at `(id ⊗ f)(Δ c)`. -/
theorem _root_.AlgHom.convMul_toConv_comp_apply {D A : Type*} [Semiring D] [Algebra R D]
    [CommSemiring A] [Algebra R A] (g : H →ₐ[R] A) (b : D →ₐ[R] A) (f : H →ₐ[R] D) (c : H) :
    (toConv g * toConv (b.comp f)).ofConv c =
      Algebra.TensorProduct.lift g b (fun _ _ ↦ .all _ _)
        (f.toLinearMap.lTensor H (Coalgebra.comul (R := R) c)) := by
  rw [AlgHom.lTensor_toLinearMap_apply, ← AlgHom.toConv_comp_convMul_toConv_comp_apply,
    AlgHom.comp_id]

/-- The value at `c` of the product of the points `a ∘ f` and `g` is the value of the product map of
`a` and `g` at `(f ⊗ id)(Δ c)`. -/
theorem _root_.AlgHom.toConv_comp_convMul_apply {D A : Type*} [Semiring D] [Algebra R D]
    [CommSemiring A] [Algebra R A] (a : D →ₐ[R] A) (f : H →ₐ[R] D) (g : H →ₐ[R] A) (c : H) :
    (toConv (a.comp f) * toConv g).ofConv c =
      Algebra.TensorProduct.lift a g (fun _ _ ↦ .all _ _)
        (f.toLinearMap.rTensor H (Coalgebra.comul (R := R) c)) := by
  rw [AlgHom.rTensor_toLinearMap_apply, ← AlgHom.toConv_comp_convMul_toConv_comp_apply,
    AlgHom.comp_id]

/-- **Vanishing on products of two independent points is detected after an injective extension.**
Let `φ : B → B'` be an injective algebra map and `Λ` a flat algebra. If a function `x` on `H`
vanishes at the convolution product of the points `φ ∘ c` and `d` over `B' ⊗ Λ`, then it vanishes at
the product of every specialization of `c : H → B` and every specialization of `d : H → Λ`. -/
theorem _root_.AlgHom.convMul_comp_apply_eq_zero_of_injective {R H B B' Λ C : Type*} [CommRing R]
    [Semiring H] [_root_.Bialgebra R H] [CommRing B] [CommRing B'] [CommRing Λ] [CommRing C]
    [Algebra R B] [Algebra R B'] [Algebra R Λ] [Algebra R C]
    [Module.Flat R Λ] {φ : B →ₐ[R] B'} (hφ : Function.Injective φ) {c : H →ₐ[R] B}
    {d : H →ₐ[R] Λ} {x : H}
    (hx : (toConv ((Algebra.TensorProduct.includeLeft : B' →ₐ[R] B' ⊗[R] Λ).comp (φ.comp c)) *
      toConv ((Algebra.TensorProduct.includeRight : Λ →ₐ[R] B' ⊗[R] Λ).comp d)) x = 0)
    (f : B →ₐ[R] C) (g : Λ →ₐ[R] C) :
    (toConv (f.comp c) * toConv (g.comp d)) x = 0 := by
  have h : Algebra.TensorProduct.map c d (Coalgebra.comul (R := R) x) = 0 := by
    refine (map_eq_zero_iff _ (Algebra.TensorProduct.map_id_injective (H := Λ) φ hφ)).mp ?_
    rw [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp, AlgHom.id_comp]
    simpa only [AlgHom.toConv_comp_convMul_toConv_comp_apply,
      Algebra.TensorProduct.lift_includeLeft_includeRight, AlgHom.id_apply] using hx
  rw [AlgHom.toConv_comp_convMul_toConv_comp_apply, h, map_zero]

/-- **Pre-composition with a morphism of bialgebras distributes over convolution**:
`(f * g) ∘ h = (f ∘ h) * (g ∘ h)` for algebra maps `f g : H →ₐ[R] A` into a commutative algebra and
a morphism of bialgebras `h : B →ₐc[R] H`.

Mathlib's `AlgHom.convMul_comp_bialgHom_distrib` asks `B` to be commutative; here `B` need only be
a semiring. -/
theorem _root_.AlgHom.convMul_comp_bialgHom_distrib' {A B : Type*} [CommSemiring A] [Algebra R A]
    [Semiring B] [_root_.Bialgebra R B] (f g : WithConv (H →ₐ[R] A)) (h : B →ₐc[R] H) :
    (f * g).ofConv.comp (h : B →ₐ[R] H) =
      ofConv (toConv (f.ofConv.comp h) * toConv (g.ofConv.comp h)) := by
  simp only [AlgHom.convMul_def, ofConv_toConv, AlgHom.comp_assoc, BialgHom.map_comp_comulAlgHom,
    Algebra.TensorProduct.map_comp]

/-- The identity of the convolution monoid of base-valued points `H →ₐ[R] R` is the counit. -/
theorem ofConv_one_eq_counitAlgHom :
    (1 : WithConv (H →ₐ[R] R)).ofConv = Bialgebra.counitAlgHom R H := by
  rw [AlgHom.convOne_def, ofConv_toConv, Algebra.ofId_self, AlgHom.id_comp]

/-- The base-valued counit represents the identity convolution point. Use this explicitly:
`simp [AlgHom.convOne_def]` expands the identity back to the counit. -/
theorem toConv_counitAlgHom :
    toConv (Bialgebra.counitAlgHom R H) = (1 : WithConv (H →ₐ[R] R)) := by
  rw [← ofConv_one_eq_counitAlgHom, toConv_ofConv]

end Semiring

variable {H : Type*} [CommSemiring H] [_root_.Bialgebra R H]

/-- The comultiplication point of a commutative bialgebra is the convolution product of the
two canonical tensor-factor points. This is the algebra-hom form of
`Coalgebra.comul_eq_convMul_includeLeft_includeRight`. -/
theorem comulPoint_eq_include_mul :
    toConv (Bialgebra.comulAlgHom R H) =
      toConv (Algebra.TensorProduct.includeLeft
        (R := R) (A := H) (B := H)) *
      toConv (Algebra.TensorProduct.includeRight
        (R := R) (A := H) (B := H)) := by
  simpa only [AlgHom.id_comp] using
    (AlgHom.id R (H ⊗[R] H)).toConv_comp_comulAlgHom

/-- **A criterion for respecting comultiplication.** An `R`-algebra map `φ : A →ₐ[R] B` of
bialgebras, with `B` commutative, respects the comultiplications as soon as pre-composition with
`φ` is multiplicative on the convolution monoid of points of `B` with values in `B ⊗[R] B`, where
the comultiplication of `B` is the product of the two tensor inclusions
(`TauCeti.Bialgebra.comulPoint_eq_include_mul`). In particular it suffices that pre-composition
with `φ` is multiplicative on points with values in every commutative `R`-algebra. -/
theorem _root_.AlgHom.map_comp_comulAlgHom_of_mul {A B : Type*} [Semiring A] [CommSemiring B]
    [_root_.Bialgebra R A] [_root_.Bialgebra R B] (φ : A →ₐ[R] B)
    (hmul : ∀ f g : WithConv (B →ₐ[R] B ⊗[R] B),
      toConv ((f * g).ofConv.comp φ) = toConv (f.ofConv.comp φ) * toConv (g.ofConv.comp φ)) :
    (Algebra.TensorProduct.map φ φ).comp (Bialgebra.comulAlgHom R A) =
      (Bialgebra.comulAlgHom R B).comp φ := by
  refine WithConv.toConv_injective ?_
  rw [AlgHom.toConv_comp_comulAlgHom, Algebra.TensorProduct.map_comp_includeLeft,
    Algebra.TensorProduct.map_comp_includeRight, ← hmul, ← comulPoint_eq_include_mul,
    ofConv_toConv]

end Bialgebra

end TauCeti

/-! ### Translated points

Let `f : H →ₐ[R] B` be a point of the affine monoid `G = Spec H`, that is, a morphism `X → G` for
`X = Spec B`. The translated morphism is `X × G → G`, `(x, g) ↦ f(x) * g`.

The geometric language of this section, including that of its docstrings, assumes that `R`, `H`
and `B` are commutative rings; the algebraic statements hold in the generality of their
hypotheses. -/

namespace AlgHom

open Algebra.TensorProduct WithConv
open scoped TensorProduct

section Semiring

variable {R H B : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H]

/-- The algebra map `H → B ⊗ H` of the morphism `(x, g) ↦ f(x) * g`. It sends `h` to
`∑ f(h₁) ⊗ h₂`. -/
noncomputable def translatedAlgHom [Semiring B] [Algebra R B] (f : H →ₐ[R] B) : H →ₐ[R] B ⊗[R] H :=
  (Algebra.TensorProduct.map f (AlgHom.id R H)).comp (Bialgebra.comulAlgHom R H)

/-- The value of the algebra map of the translated morphism. -/
theorem translatedAlgHom_apply [Semiring B] [Algebra R B] (f : H →ₐ[R] B) (h : H) :
    f.translatedAlgHom h = Algebra.TensorProduct.map f (AlgHom.id R H) (Coalgebra.comul h) := by
  simp only [translatedAlgHom, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply]

/-- For the identity morphism of `G`, the translated morphism is the multiplication of `G`. -/
@[simp]
theorem translatedAlgHom_id :
    (AlgHom.id R H).translatedAlgHom = Bialgebra.comulAlgHom R H := by
  rw [translatedAlgHom, Algebra.TensorProduct.map_id, AlgHom.id_comp]

end Semiring

/-- The translated morphism is the product of `f` and the projection to `G`, as points of `G` with
values in `B ⊗ H`. -/
theorem toConv_translatedAlgHom {R H B : Type*} [CommSemiring R] [CommSemiring H] [Bialgebra R H]
    [CommSemiring B] [Algebra R B] (f : H →ₐ[R] B) : toConv f.translatedAlgHom =
    toConv ((includeLeft : B →ₐ[R] B ⊗[R] H).comp f) *
      toConv (includeRight : H →ₐ[R] B ⊗[R] H) := by
  rw [translatedAlgHom, AlgHom.toConv_comp_comulAlgHom, map_comp_includeLeft,
    map_comp_includeRight, AlgHom.comp_id]

end AlgHom

section ExteriorProduct

open WithConv TensorProduct

variable {R M N S : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N] [NonUnitalNonAssocSemiring S] [Module R S]
  [SMulCommClass R S S] [IsScalarTower R S S]

namespace WithConv

/-- The exterior convolution product on `M ⊗[R] N`: apply one factor on each tensor
leg and multiply the results in the coefficients. It underlies the Leibniz-rule
manipulations for counit-valued derivations (there at `N = M`): a derivation `d` composed with
the multiplication of the bialgebra is the sum `mulTensor 1 d + mulTensor d 1` of its two
exterior products with the counit. -/
def mulTensor (s : WithConv (M →ₗ[R] S)) (t : WithConv (N →ₗ[R] S)) :
    WithConv (M ⊗[R] N →ₗ[R] S) :=
  toConv (LinearMap.mul' R S ∘ₗ map s.ofConv t.ofConv)

/-- The exterior product evaluates a pure tensor legwise and multiplies the results
in the coefficients. -/
@[simp]
lemma mulTensor_apply_tmul
    (s : WithConv (M →ₗ[R] S)) (t : WithConv (N →ₗ[R] S)) (x : M) (y : N) :
    (mulTensor s t).ofConv (x ⊗ₜ[R] y) = s.ofConv x * t.ofConv y := by
  simp [mulTensor]

/-- The exterior product vanishes when the left factor is zero. -/
@[simp]
lemma mulTensor_zero_left (t : WithConv (N →ₗ[R] S)) :
    mulTensor (0 : WithConv (M →ₗ[R] S)) t = 0 := by
  refine ofConv_injective (TensorProduct.ext' fun x y => ?_)
  simp

/-- The exterior product vanishes when the right factor is zero. -/
@[simp]
lemma mulTensor_zero_right (s : WithConv (M →ₗ[R] S)) :
    mulTensor s (0 : WithConv (N →ₗ[R] S)) = 0 := by
  refine ofConv_injective (TensorProduct.ext' fun x y => ?_)
  simp

/-- The exterior product is additive in the left factor. -/
@[simp]
lemma mulTensor_add_left (s₁ s₂ : WithConv (M →ₗ[R] S)) (t : WithConv (N →ₗ[R] S)) :
    mulTensor (s₁ + s₂) t = mulTensor s₁ t + mulTensor s₂ t := by
  refine ofConv_injective (TensorProduct.ext' fun x y => ?_)
  simp [add_mul]

/-- The exterior product is additive in the right factor. -/
@[simp]
lemma mulTensor_add_right (s : WithConv (M →ₗ[R] S)) (t₁ t₂ : WithConv (N →ₗ[R] S)) :
    mulTensor s (t₁ + t₂) = mulTensor s t₁ + mulTensor s t₂ := by
  refine ofConv_injective (TensorProduct.ext' fun x y => ?_)
  simp [mul_add]

/-- Scalars pull out of the left factor of the exterior product. -/
@[simp]
lemma mulTensor_smul_left (r : R) (s : WithConv (M →ₗ[R] S)) (t : WithConv (N →ₗ[R] S)) :
    mulTensor (r • s) t = r • mulTensor s t := by
  refine ofConv_injective (TensorProduct.ext' fun x y => ?_)
  simp [smul_mul_assoc]

/-- Scalars pull out of the right factor of the exterior product. -/
@[simp]
lemma mulTensor_smul_right (r : R) (s : WithConv (M →ₗ[R] S)) (t : WithConv (N →ₗ[R] S)) :
    mulTensor s (r • t) = r • mulTensor s t := by
  refine ofConv_injective (TensorProduct.ext' fun x y => ?_)
  simp [mul_smul_comm]

end WithConv

end ExteriorProduct

section ExteriorProductAlgHom

variable {R A S : Type*} [CommSemiring R]

namespace NonUnitalAlgHom

variable [NonUnitalNonAssocSemiring A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]
  [NonUnitalNonAssocSemiring S] [Module R S] [SMulCommClass R S S] [IsScalarTower R S S]

/-- A multiplicative linear map composed with multiplication is its own exterior square:
the multiplicativity of the map, in convolution form. Neither algebra need be unital or
associative. -/
@[simp]
lemma toConv_coe_comp_mul' (g : A →ₙₐ[R] S) :
    toConv ((g : A →ₗ[R] S) ∘ₗ LinearMap.mul' R A) =
      mulTensor (toConv (g : A →ₗ[R] S)) (toConv (g : A →ₗ[R] S)) := by
  -- Not a re-derivation: this is Mathlib's `NonUnitalAlgHom.comp_mul'` transported into the
  -- file's own `mulTensor` vocabulary, which is what consumers rewrite with.
  exact congrArg toConv (NonUnitalAlgHom.comp_mul' g)

end NonUnitalAlgHom

namespace AlgHom

variable [Semiring A] [Algebra R A] [Semiring S] [Algebra R S]

/-- An algebra-map point composed with multiplication is its own exterior square. This is
`NonUnitalAlgHom.toConv_coe_comp_mul'` in the `AlgHom.toLinearMap` form that algebra-map points
are written in. -/
@[simp]
lemma toConv_toLinearMap_comp_mul' (g : A →ₐ[R] S) :
    toConv (g.toLinearMap ∘ₗ LinearMap.mul' R A) =
      mulTensor (toConv g.toLinearMap) (toConv g.toLinearMap) :=
  (g : A →ₙₐ[R] S).toConv_coe_comp_mul'

/-- **An algebra map from multiplicativity in convolution form.** A linear map `g : A → S` with
`g 1 = 1` whose composite with the multiplication of `A` is its own exterior square is an algebra
map; this is the converse of `AlgHom.toConv_toLinearMap_comp_mul'`. -/
def ofConvMul (g : WithConv (A →ₗ[R] S)) (h1 : g.ofConv 1 = 1)
    (hmul : toConv (g.ofConv ∘ₗ LinearMap.mul' R A) = mulTensor g g) : A →ₐ[R] S :=
  AlgHom.ofLinearMap g.ofConv h1 fun a b => by
    simpa only [ofConv_toConv, LinearMap.comp_apply, LinearMap.mul'_apply,
      mulTensor_apply_tmul] using congrArg (fun F => F.ofConv (a ⊗ₜ[R] b)) hmul

/-- `AlgHom.ofConvMul g` evaluates as `g`. -/
@[simp]
theorem ofConvMul_apply (g : WithConv (A →ₗ[R] S)) (h1 : g.ofConv 1 = 1)
    (hmul : toConv (g.ofConv ∘ₗ LinearMap.mul' R A) = mulTensor g g) (a : A) :
    ofConvMul g h1 hmul a = g.ofConv a :=
  (rfl)

/-- The convolution element of `AlgHom.ofConvMul g` is `g`. -/
@[simp]
theorem toConv_toLinearMap_ofConvMul (g : WithConv (A →ₗ[R] S)) (h1 : g.ofConv 1 = 1)
    (hmul : toConv (g.ofConv ∘ₗ LinearMap.mul' R A) = mulTensor g g) :
    toConv (ofConvMul g h1 hmul).toLinearMap = g :=
  (rfl)

end AlgHom

/-- A point `g : A →ₐ[R] C` is determined by its image `toConv g.toLinearMap` in the convolution
algebra of linear maps. -/
theorem WithConv.toConv_toLinearMap_injective {R A C : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] [Semiring C] [Algebra R C] :
    Function.Injective fun g : WithConv (A →ₐ[R] C) => toConv g.ofConv.toLinearMap :=
  fun _ _ h => ofConv_injective (AlgHom.toLinearMap_injective (congrArg ofConv h))

end ExteriorProductAlgHom

section ExteriorConvolution

open WithConv TensorProduct

variable {R C D S : Type*} [CommSemiring R]
  [AddCommMonoid C] [Module R C] [CoalgebraStruct R C]
  [AddCommMonoid D] [Module R D] [CoalgebraStruct R D]
  [NonUnitalSemiring S] [Module R S] [SMulCommClass R S S] [IsScalarTower R S S]

namespace WithConv

/-- Exterior convolution products interleave legwise when the two middle maps have commuting
values. -/
theorem mulTensor_convMul_of_commute
    (s u : WithConv (C →ₗ[R] S)) (t v : WithConv (D →ₗ[R] S))
    (h : ∀ x y, Commute (t.ofConv y) (u.ofConv x)) :
    mulTensor s t * mulTensor u v = mulTensor (s * u) (t * v) := by
  refine ofConv_injective (TensorProduct.ext' fun x y => ?_)
  simp only [LinearMap.convMul_apply, TensorProduct.comul_tmul, mulTensor_apply_tmul]
  induction (CoalgebraStruct.comul x : C ⊗[R] C) with
  | add a b ha hb => simp_all [add_tmul, add_mul]
  | tmul a b =>
    induction (CoalgebraStruct.comul y : D ⊗[R] D) with
    | add c d hc hd => simp_all [tmul_add, mul_add]
    | tmul c d => simp [(h b c).mul_mul_mul_comm]

end WithConv

end ExteriorConvolution

namespace WithConv

/-- The exterior product over commutative coefficients is multiplicative for convolution. -/
@[simp]
lemma mulTensor_convMul {R C D S : Type*} [CommSemiring R]
    [AddCommMonoid C] [Module R C] [CoalgebraStruct R C]
    [AddCommMonoid D] [Module R D] [CoalgebraStruct R D]
    [NonUnitalCommSemiring S] [Module R S] [SMulCommClass R S S] [IsScalarTower R S S]
    (s u : WithConv (C →ₗ[R] S)) (t v : WithConv (D →ₗ[R] S)) :
    mulTensor s t * mulTensor u v = mulTensor (s * u) (t * v) :=
  mulTensor_convMul_of_commute s u t v fun _ _ => Commute.all _ _

end WithConv

section ExteriorConvolutionOne

open WithConv

variable {R C D S : Type*} [CommSemiring R]
  [AddCommMonoid C] [Module R C]
  [AddCommMonoid D] [Module R D] [Semiring S] [Algebra R S]

namespace WithConv

/-- Pullback along the first tensor factor preserves convolution. -/
@[simp]
theorem mulTensor_one_right_mul_mulTensor_one_right [CoalgebraStruct R C] [Coalgebra R D]
    (f g : WithConv (C →ₗ[R] S)) :
    mulTensor f (1 : WithConv (D →ₗ[R] S)) * mulTensor g 1 = mulTensor (f * g) 1 := by
  rw [mulTensor_convMul_of_commute, one_mul]
  intro x y
  rw [LinearMap.convOne_apply]
  exact Algebra.commute_algebraMap_left _ _

/-- Pullback along the second tensor factor preserves convolution. -/
@[simp]
theorem mulTensor_one_left_mul_mulTensor_one_left [Coalgebra R C] [CoalgebraStruct R D]
    (f g : WithConv (D →ₗ[R] S)) :
    mulTensor (1 : WithConv (C →ₗ[R] S)) f * mulTensor 1 g = mulTensor 1 (f * g) := by
  rw [mulTensor_convMul_of_commute, one_mul]
  intro x y
  rw [LinearMap.convOne_apply]
  exact Algebra.commute_algebraMap_right _ _

/-- Convolving the two legwise pullbacks in tensor-factor order gives the exterior product. -/
@[simp]
theorem mulTensor_one_right_mul_mulTensor_one_left [Coalgebra R C] [Coalgebra R D]
    (f : WithConv (C →ₗ[R] S)) (g : WithConv (D →ₗ[R] S)) :
    mulTensor f (1 : WithConv (D →ₗ[R] S)) * mulTensor (1 : WithConv (C →ₗ[R] S)) g =
      mulTensor f g := by
  rw [mulTensor_convMul_of_commute, mul_one, one_mul]
  intro x y
  rw [LinearMap.convOne_apply, LinearMap.convOne_apply]
  exact Algebra.commute_algebraMap_left _ _

/-- The exterior products of two linear maps with the convolution unit, on opposite sides,
commute when the maps have commuting values. -/
theorem commute_mulTensor_one_left_mulTensor_one_right_of_commute [Coalgebra R C] [Coalgebra R D]
    (f : WithConv (D →ₗ[R] S)) (g : WithConv (C →ₗ[R] S))
    (h : ∀ x y, Commute (g.ofConv x) (f.ofConv y)) :
    Commute (mulTensor 1 f) (mulTensor g 1) := by
  unfold Commute SemiconjBy
  rw [mulTensor_one_right_mul_mulTensor_one_left,
    mulTensor_convMul_of_commute _ _ _ _ (fun x y => (h x y).symm), one_mul, mul_one]

end WithConv

end ExteriorConvolutionOne

section ExteriorConvolutionUnit

open WithConv

variable {R C M N : Type*} [CommSemiring R] [CommSemiring C] [Algebra R C]
  [AddCommMonoid M] [Module R M] [Coalgebra R M]
  [AddCommMonoid N] [Module R N] [Coalgebra R N]

namespace WithConv

/-- The exterior product of the two counits is the counit of the tensor product. -/
@[simp]
theorem mulTensor_one_one :
    mulTensor (1 : WithConv (M →ₗ[R] C)) (1 : WithConv (N →ₗ[R] C)) = 1 := by
  apply ofConv_injective
  apply TensorProduct.ext
  ext m n
  simp [mul_comm]

/-- The exterior product of invertible functionals, with the two inverses taken legwise. -/
noncomputable def _root_.Units.mulTensorUnits
    (u : (WithConv (M →ₗ[R] C))ˣ) (v : (WithConv (N →ₗ[R] C))ˣ) :
    (WithConv (M ⊗[R] N →ₗ[R] C))ˣ where
  val := mulTensor u v
  inv := mulTensor ↑u⁻¹ ↑v⁻¹
  val_inv := by rw [mulTensor_convMul, Units.mul_inv, Units.mul_inv, mulTensor_one_one]
  inv_val := by rw [mulTensor_convMul, Units.inv_mul, Units.inv_mul, mulTensor_one_one]

open Units (mulTensorUnits)

/-- The exterior product of the convolution units is the convolution unit. -/
@[simp]
theorem _root_.Units.mulTensorUnits_one_one :
    mulTensorUnits (1 : (WithConv (M →ₗ[R] C))ˣ) (1 : (WithConv (N →ₗ[R] C))ˣ) = 1 :=
  Units.ext mulTensor_one_one

@[simp]
theorem _root_.Units.coe_mulTensorUnits
    (u : (WithConv (M →ₗ[R] C))ˣ) (v : (WithConv (N →ₗ[R] C))ˣ) :
    (mulTensorUnits u v : WithConv (M ⊗[R] N →ₗ[R] C)) = mulTensor ↑u ↑v :=
  (rfl)

@[simp]
theorem _root_.Units.coe_inv_mulTensorUnits
    (u : (WithConv (M →ₗ[R] C))ˣ) (v : (WithConv (N →ₗ[R] C))ˣ) :
    (↑(mulTensorUnits u v)⁻¹ : WithConv (M ⊗[R] N →ₗ[R] C)) = mulTensor ↑u⁻¹ ↑v⁻¹ :=
  (rfl)

/-- The exterior product of units preserves multiplication in both factors together. -/
theorem _root_.Units.mulTensorUnits_mul
    (u u' : (WithConv (M →ₗ[R] C))ˣ) (v v' : (WithConv (N →ₗ[R] C))ˣ) :
    mulTensorUnits (u * u') (v * v') = mulTensorUnits u v * mulTensorUnits u' v' := by
  apply Units.ext
  simp

/-- Invert the two factors to invert their exterior product. -/
theorem _root_.Units.mulTensorUnits_inv
    (u : (WithConv (M →ₗ[R] C))ˣ) (v : (WithConv (N →ₗ[R] C))ˣ) :
    mulTensorUnits u⁻¹ v⁻¹ = (mulTensorUnits u v)⁻¹ := by
  apply Units.ext
  simp

/-- The exterior products of two linear maps with the convolution unit, on opposite sides,
commute. -/
theorem commute_mulTensor_one_mulTensor_one (f : WithConv (N →ₗ[R] C))
    (g : WithConv (M →ₗ[R] C)) : Commute (mulTensor 1 f) (mulTensor g 1) :=
  commute_mulTensor_one_left_mulTensor_one_right_of_commute f g fun _ _ => Commute.all _ _

/-- The exterior product as an algebra map from the tensor product of convolution algebras
to the convolution algebra of the tensor product. -/
noncomputable def mulTensorAlgHom :
    WithConv (M →ₗ[R] C) ⊗[R] WithConv (N →ₗ[R] C) →ₐ[R]
      WithConv (M ⊗[R] N →ₗ[R] C) :=
  Algebra.TensorProduct.algHomOfLinearMapTensorProduct
    (TensorProduct.lift (LinearMap.mk₂ R mulTensor mulTensor_add_left mulTensor_smul_left
      mulTensor_add_right mulTensor_smul_right))
    (fun _ _ _ _ => by simp) (by simp)

/-- On pure tensors, the exterior-product algebra map is the exterior product. -/
@[simp]
theorem mulTensorAlgHom_apply_tmul (f : WithConv (M →ₗ[R] C)) (g : WithConv (N →ₗ[R] C)) :
    mulTensorAlgHom (f ⊗ₜ[R] g) = mulTensor f g := by
  simp [mulTensorAlgHom, Algebra.TensorProduct.algHomOfLinearMapTensorProduct]

/-- Let `f₁` and `f₂` be linear endomorphisms of a subalgebra `D` of the convolution algebra
`WithConv (M →ₗ[R] C)` given by precomposition with linear endomorphisms `g₁` and `g₂` of `M`.
Multiplying the legs of a tensor `t` of `D ⊗ D` after applying `f₁ ⊗ f₂` evaluates at `x` as the
exterior product of `t` at `(g₁ ⊗ g₂) (Δ x)`. -/
theorem ofConv_mul'_map_apply {D : Subalgebra R (WithConv (M →ₗ[R] C))} {f₁ f₂ : D →ₗ[R] D}
    {g₁ g₂ : M →ₗ[R] M}
    (hf₁ : ∀ d : D, ((f₁ d : D) : WithConv (M →ₗ[R] C)).ofConv =
      (d : WithConv (M →ₗ[R] C)).ofConv ∘ₗ g₁)
    (hf₂ : ∀ d : D, ((f₂ d : D) : WithConv (M →ₗ[R] C)).ofConv =
      (d : WithConv (M →ₗ[R] C)).ofConv ∘ₗ g₂)
    (t : D ⊗[R] D) (x : M) :
    ((LinearMap.mul' R D (TensorProduct.map f₁ f₂ t) : D) : WithConv (M →ₗ[R] C)).ofConv x =
      (mulTensorAlgHom (Algebra.TensorProduct.map D.val D.val t)).ofConv
        (TensorProduct.map g₁ g₂ (Coalgebra.comul (R := R) x)) := by
  induction t using TensorProduct.inductionOn with
  | tmul c d =>
    simp only [TensorProduct.map_tmul, LinearMap.mul'_apply, Subalgebra.coe_mul,
      LinearMap.convMul_apply, hf₁, hf₂, Algebra.TensorProduct.map_tmul, Subalgebra.coe_val,
      mulTensorAlgHom_apply_tmul, mulTensor, ofConv_toConv, TensorProduct.map_comp,
      LinearMap.comp_apply]
  | add s t hs ht => simp_all

end WithConv

end ExteriorConvolutionUnit

section CoefficientChange

open WithConv

/-- Post-composition with an algebra map commutes with the exterior product. -/
theorem AlgHom.convPostcomp_mulTensor {R B B' M N : Type*} [CommSemiring R] [Semiring B]
    [Algebra R B] [Semiring B'] [Algebra R B'] [AddCommMonoid M] [Module R M] [Coalgebra R M]
    [AddCommMonoid N] [Module R N] [Coalgebra R N] (φ : B →ₐ[R] B') (f : WithConv (M →ₗ[R] B))
    (g : WithConv (N →ₗ[R] B)) :
    φ.convPostcomp (mulTensor f g) = mulTensor (φ.convPostcomp f) (φ.convPostcomp g) := by
  refine ofConv_injective (TensorProduct.ext' fun m n => ?_)
  simp

/-- A finite basis of `B'` over `B` identifies linear maps `C → B'` with families of linear maps
`C → B`, by taking coordinates. -/
noncomputable def _root_.Module.Basis.convCoordEquiv {ι B B' : Type*} [Finite ι]
    [Semiring B] [AddCommMonoid B'] [Module B B'] (b : Module.Basis ι B B') (R : Type*)
    [CommSemiring R] [Algebra R B] [Module R B'] [IsScalarTower R B B'] (C : Type*)
    [AddCommMonoid C] [Module R C] :
    WithConv (C →ₗ[R] B') ≃ₗ[R] (ι → WithConv (C →ₗ[R] B)) where
  toFun φ i := toConv ((b.coord i).restrictScalars R ∘ₗ φ.ofConv)
  invFun v := toConv ((b.equivFun.symm.toLinearMap.restrictScalars R) ∘ₗ
    _root_.LinearMap.pi fun i => (v i).ofConv)
  map_add' φ ψ := by ext; simp
  map_smul' r φ := by ext; simp
  left_inv φ := by
    ext c
    simp [LinearEquiv.symm_apply_eq, funext_iff]
  right_inv v := by
    ext i c
    simp [← Module.Basis.equivFun_apply]

section Basis

variable {ι B B' R C : Type*} [Finite ι] [CommSemiring R] [AddCommMonoid C] [Module R C]

section Module

variable [Semiring B] [AddCommMonoid B'] [Module B B'] [Algebra R B] [Module R B']
  [IsScalarTower R B B']

/-- The `i`-th component of `b.convCoordEquiv R C φ` is the `i`-th coordinate of `φ`. -/
@[simp]
theorem _root_.Module.Basis.convCoordEquiv_apply (b : Module.Basis ι B B')
    (φ : WithConv (C →ₗ[R] B')) (i : ι) :
    b.convCoordEquiv R C φ i = toConv ((b.coord i).restrictScalars R ∘ₗ φ.ofConv) :=
  (rfl)

/-- The inverse of `b.convCoordEquiv R C` reassembles a family of coordinate maps. -/
@[simp]
theorem _root_.Module.Basis.convCoordEquiv_symm_apply (b : Module.Basis ι B B')
    (v : ι → WithConv (C →ₗ[R] B)) :
    (b.convCoordEquiv R C).symm v =
      toConv ((b.equivFun.symm.toLinearMap.restrictScalars R) ∘ₗ
        _root_.LinearMap.pi fun i => (v i).ofConv) :=
  (rfl)

end Module

variable [CommSemiring B] [Semiring B'] [Algebra B B'] [Algebra R B] [Algebra R B']
  [IsScalarTower R B B']

/-- Taking coordinates in a finite basis of `B'` over `B` is linear over the convolution algebra
with coefficients in `B`, which acts on maps into `B'` through post-composition with
`algebraMap B B'`. -/
theorem _root_.Module.Basis.convCoordEquiv_convPostcomp_mul [_root_.Coalgebra R C]
    (b : Module.Basis ι B B') (f : WithConv (C →ₗ[R] B)) (φ : WithConv (C →ₗ[R] B')) (i : ι) :
    b.convCoordEquiv R C ((IsScalarTower.toAlgHom R B B').convPostcomp (C := C) f * φ) i =
      f * b.convCoordEquiv R C φ i := by
  ext c
  simp only [Module.Basis.convCoordEquiv_apply, AlgHom.convPostcomp_apply_ofConv,
    _root_.LinearMap.convMul_apply, _root_.LinearMap.comp_apply, ofConv_toConv]
  induction (CoalgebraStruct.comul c : C ⊗[R] C) with
  | tmul x y => simp [← Algebra.smul_def]
  | add x y hx hy => simp_all [map_add]

end Basis

end CoefficientChange

section Congr

variable {R A B C D : Type*} [CommSemiring R] [Semiring A] [Semiring B] [Algebra R A]
  [Algebra R B] [AddCommMonoid C] [AddCommMonoid D] [Module R C] [Module R D] [Coalgebra R C]
  [Coalgebra R D]

namespace CoalgEquiv

/-- A coalgebra equivalence `e₁ : C ≃ₗc[R] D` and an algebra equivalence `e₂ : A ≃ₐ[R] B`
identify the convolution algebras `WithConv (C →ₗ[R] A)` and `WithConv (D →ₗ[R] B)`, by
`f ↦ e₂ ∘ f ∘ e₁⁻¹`. It is postcomposition with `e₂` as an algebra map followed by
precomposition with `e₁⁻¹` as a coalgebra map. -/
noncomputable def convCongr (e₁ : C ≃ₗc[R] D) (e₂ : A ≃ₐ[R] B) :
    WithConv (C →ₗ[R] A) ≃ₐ[R] WithConv (D →ₗ[R] B) :=
  AlgEquiv.ofAlgHom
    ((CoalgHom.ofClass e₁.symm).convPrecomp.comp (AlgHom.ofClass e₂).convPostcomp)
    ((CoalgHom.ofClass e₁).convPrecomp.comp (AlgHom.ofClass e₂.symm).convPostcomp)
    (AlgHom.ext fun f ↦ WithConv.ext <| LinearMap.ext fun d ↦ by simp)
    (AlgHom.ext fun f ↦ WithConv.ext <| LinearMap.ext fun c ↦ by simp)

/-- `CoalgEquiv.convCongr e₁ e₂` sends `f` to `e₂ ∘ f ∘ e₁⁻¹`. -/
@[simp]
theorem convCongr_apply (e₁ : C ≃ₗc[R] D) (e₂ : A ≃ₐ[R] B) (f : WithConv (C →ₗ[R] A)) :
    convCongr e₁ e₂ f =
      toConv (LinearMap.ofClass e₂ ∘ₗ f.ofConv ∘ₗ LinearMap.ofClass e₁.symm) :=
  (rfl)

/-- The inverse of `CoalgEquiv.convCongr e₁ e₂` sends `f` to `e₂⁻¹ ∘ f ∘ e₁`. -/
@[simp]
theorem convCongr_symm_apply (e₁ : C ≃ₗc[R] D) (e₂ : A ≃ₐ[R] B) (f : WithConv (D →ₗ[R] B)) :
    (convCongr e₁ e₂).symm f =
      toConv (LinearMap.ofClass e₂.symm ∘ₗ f.ofConv ∘ₗ LinearMap.ofClass e₁) :=
  (rfl)

/-- `CoalgEquiv.convCongr` sends identity equivalences to the identity equivalence. -/
@[simp]
theorem convCongr_refl :
    convCongr (CoalgEquiv.refl R C) (AlgEquiv.refl : A ≃ₐ[R] A) = AlgEquiv.refl :=
  (rfl)

/-- The inverse of `CoalgEquiv.convCongr e₁ e₂` is `CoalgEquiv.convCongr` of the inverses. -/
theorem convCongr_symm (e₁ : C ≃ₗc[R] D) (e₂ : A ≃ₐ[R] B) :
    (convCongr e₁ e₂).symm = convCongr e₁.symm e₂.symm :=
  (rfl)

/-- `CoalgEquiv.convCongr` is compatible with composition of equivalences. -/
theorem convCongr_trans {A' D' : Type*} [Semiring A'] [Algebra R A'] [AddCommMonoid D']
    [Module R D'] [Coalgebra R D'] (e₁ : C ≃ₗc[R] D) (e₂ : A ≃ₐ[R] B) (e₁' : D ≃ₗc[R] D')
    (e₂' : B ≃ₐ[R] A') :
    (convCongr e₁ e₂).trans (convCongr e₁' e₂') = convCongr (e₁.trans e₁') (e₂.trans e₂') :=
  (rfl)

end CoalgEquiv

end Congr

section SubmoduleValued

open WithConv

namespace LinearMap

variable {R C A : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C] [Semiring A]
  [Algebra R A]

/-- The convolution product of a linear map with values in a submodule `M` and one with values in
a submodule `N` has values in `M * N`. -/
theorem convMul_apply_mem_mul [CoalgebraStruct R C] {M N : Submodule R A}
    {f g : WithConv (C →ₗ[R] A)} (hf : ∀ c, f c ∈ M) (hg : ∀ c, g c ∈ N) (c : C) :
    (f * g) c ∈ M * N := by
  rw [(Coalgebra.Repr.arbitrary R c).convMul_apply]
  exact (M * N).sum_mem fun i _ => Submodule.mul_mem_mul (hf _) (hg _)

/-- The `n`-th convolution power of a linear map with values in a submodule `M` has values in
`M ^ n`. -/
theorem convPow_apply_mem_pow [_root_.Coalgebra R C] {M : Submodule R A}
    {f : WithConv (C →ₗ[R] A)} (hf : ∀ c, f c ∈ M) (n : ℕ) (c : C) : (f ^ n) c ∈ M ^ n := by
  induction n generalizing c with
  | zero => simp
  | succ n ih => simpa [pow_succ, Submodule.pow_succ] using convMul_apply_mem_mul ih hf c

end LinearMap

end SubmoduleValued

section Injective

open WithConv

namespace LinearMap

variable {R C D E A : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C]
  [CoalgebraStruct R C] [AddCommMonoid D] [Module R D] [AddCommMonoid E] [Module R E]
  [NonUnitalNonAssocSemiring A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]

/-- Pulling an exterior product back along two maps followed by comultiplication gives
convolution of the two pullbacks. -/
theorem mulTensor_comp_map_comp_comul (f : C →ₗ[R] D) (g : C →ₗ[R] E)
    (x : WithConv (D →ₗ[R] A)) (y : WithConv (E →ₗ[R] A)) :
    (mulTensor x y).ofConv ∘ₗ (TensorProduct.map f g ∘ₗ Coalgebra.comul) =
      (toConv (x.ofConv ∘ₗ f) * toConv (y.ofConv ∘ₗ g)).ofConv := by
  simp only [mulTensor, LinearMap.convMul_def, ofConv_toConv, TensorProduct.map_comp,
    LinearMap.comp_assoc]

/-- **Dominance of a product map, tested on a pair of points.** Let `f : C →ₗ[R] D` and
`g : C →ₗ[R] E` be linear maps out of a module with a comultiplication, and `x : D →ₗ[R] A` and
`y : E →ₗ[R] A` linear maps into a module with bilinear multiplication. If the convolution product
`(x ∘ f) * (y ∘ g)` is injective, then so is `(f ⊗ g) ∘ Δ`.

For the restrictions `f` and `g` of functions on an affine group scheme `G` to closed subgroup
schemes `B` and `U`, and points `x` of `B` and `y` of `U` with values in `A`, the convolution
product is the point `x y` of `G`; it is injective, for instance, when `x y` is the generic point
of a dense open subscheme of an integral `G`. -/
theorem injective_map_comp_comul_of_injective_convMul (f : C →ₗ[R] D) (g : C →ₗ[R] E)
    (x : D →ₗ[R] A) (y : E →ₗ[R] A)
    (h : Function.Injective (toConv (x ∘ₗ f) * toConv (y ∘ₗ g) : WithConv (C →ₗ[R] A))) :
    Function.Injective (TensorProduct.map f g ∘ₗ Coalgebra.comul (R := R) (A := C)) := by
  refine Function.Injective.of_comp (f := (mulTensor (toConv x) (toConv y)).ofConv) ?_
  rw [← LinearMap.coe_comp, mulTensor_comp_map_comp_comul f g (toConv x) (toConv y)]
  exact h

end LinearMap

end Injective
