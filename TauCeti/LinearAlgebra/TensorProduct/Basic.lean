/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.TensorProduct.Lift
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Tensor-product naturality, contractions and trace identities

This file records how tensor reassociation interacts with tensoring composite maps, and that
`f ⊗ 𝟙` sends pure tensors with a left factor in the kernel of `f` to zero. It defines
contraction against a linear functional on the right factor, bundled as a linear map in the
functional, and records its behavior on pure tensors and under tensor-product maps.
Such contractions extract coordinates and test tensor identities, supporting componentwise
arguments about coactions and weight spaces. The file also proves the tensor identity that makes
the Casimir element of a trace commute with multiplication, and writes every tensor as a sum of
pure tensors over a finite spanning family of the right factor. More generally, it gives an
induction principle for tensors by pure tensors whose right factors lie in one of a family of
spanning submodules. It also expands pure tensors with a multiset sum in one factor, and pure
tensors of two finite linear combinations. It shows that a scalar action which can be moved across
`M ⊗[R] N` can also be moved across `M ⊗[R] (N ⊗[K] P)`. Finally, it computes the iterates of the
tensor product of two semilinear endomorphisms on pure tensors and on pure tensors of eigenvectors.

## Main declarations

* `LinearMap.assoc_rTensor_lTensor_comp`: reassociation commutes with tensoring a composite map.
* `LinearMap.lTensor_rTensor_comm`: tensoring maps on the two factors commutes elementwise.
* `LinearMap.rTensor_map_comp_tensorTensorTensorComm` and
  `LinearMap.lTensor_map_comp_tensorTensorTensorComm`: the tensor shuffle commutes with maps
  on either pair of factors.
* `LinearMap.lTensor_lTensor_of_comp_eq_smul`: composing `lTensor` with maps whose composite is
  scalar multiplication yields scalar multiplication by the extended scalar.
* `LinearMap.smul_eq_zero_of_lTensor_eq_zero` and `LinearMap.smul_mem_range_lTensor`: if `g ∘ f`,
  respectively `f ∘ g`, is multiplication by `s`, then `s` kills the kernel, respectively the
  cokernel, of `P ⊗ f`.
* `LinearMap.baseChange_bijective_of_comp_eq_smul`: a linear map with scalar inverse composites
  becomes bijective after base change to an algebra in which both scalars are units.
* `LinearMap.rTensor_add_lTensor_comp_rTensor_comp_self`: the twisted co-Leibniz operator
  `b ⊗ 𝟙 + (𝟙 ⊗ d) ∘ (τ ⊗ 𝟙)` on `N ⊗ P` composed with itself, for `τ` anticommuting with `b`;
  `LinearMap.rTensor_add_lTensor_comp_rTensor_comp_self_of_comp_self_eq_id` simplifies it for an
  involution `τ`.
* `LinearMap.injective_rTensor_congr`: injectivity of `f ⊗ 𝟙 M` is invariant under isomorphisms
  of `M`.
* `LinearMap.tmul_mem_ker_rTensor`: tensoring an element of the kernel of `f` with any `w` gives
  an element of the kernel of `f ⊗ 𝟙`.
* `TauCeti.tensorProductMulLeft`: multiply the first two algebra factors in `S ⊗ (S ⊗ M)`.
* `TauCeti.tensorProductMap_toLinearMap_eq_smul`: for a monoid that acts on `M` by linear maps, the
  map that an element induces on the first factor of a tensor product is its action.
* `LinearMap.tensorComponent`: contraction against the right factor of a tensor product.
* `LinearMap.lTensor_smulRight_apply`: the rank-one endomorphism `u ↦ φ u • n` acting on the
  right factor is contraction against `φ` followed by `· ⊗ n`.
* `LinearMap.tensorComponentEquiv`: tensors as linear maps from the dual of a finite projective
  right factor.
* `LinearMap.sum_tensorComponent_tmul`: reconstruct a tensor from a dual family.
* `LinearMap.tensorComponent_eq_liftBaseChange`: contraction as scalar-linear extension.
* `LinearMap.tensorComponent_map`, `LinearMap.tensorComponent_rTensor` and
  `LinearMap.tensorComponent_lTensor`: naturality of contraction under `TensorProduct.map`.
* `LinearMap.tensorComponent_map_of_eq_mul`: the same for semilinear maps, if the functionals agree
  up to a factor.
* `LinearMap.tensorComponent_assoc_symm`: contraction commutes with reassociation.
* `LinearMap.comp_tensorComponent`: contraction commutes with a functional on the left.
* `LinearMap.tensorComponent_dualDistrib_tensorTensorTensorComm`: contraction against a product of
  two functionals distributes over the exchange of the middle factors.
* `LinearMap.tensorComponent_comp_tensorComponent`: successive contractions combine after
  reassociation.
* `LinearMap.tensorComponent_comp_tensorComponent_assoc_symm_comm`: successive contractions
  after reordering equal contraction by a pure dual.
* `LinearMap.tensorComponent_mul_eq_sum`: contracting a product in an algebra tensor product against
  a functional which splits on products as a finite sum splits the contraction accordingly;
  `LinearMap.tensorComponent_mul` is the case of two summands.
* `LinearMap.lid_lTensor_apply` and `LinearMap.rid_rTensor_apply`: naturality of the left and
  right tensor unitors.
* `LinearMap.sum_mul_tmul_eq_sum_tmul_mul`: the Casimir element of a trace commutes with
  multiplication.
* `TensorProduct.tmul_multiset_sum`, `TensorProduct.multiset_sum_tmul`: a pure tensor with a
  multiset sum in one factor is the sum of the pure tensors.
* `TensorProduct.sum_smul_tmul_sum_smul`: the pure tensor of two finite linear combinations is
  the double sum `∑ᵢ ∑ⱼ (aᵢ * bⱼ) • (xᵢ ⊗ yⱼ)`.
* `TensorProduct.map_neg_left` and `TensorProduct.map_neg_right`: negating either argument of
  `TensorProduct.map` negates the tensor-product map.
* `TensorProduct.exists_eq_sum_tmul_of_span_eq_top`: over a finite spanning family of the right
  factor, every tensor is a sum of pure tensors with those right factors.
* `TensorProduct.inductionOn_iSup`: induction on pure tensors whose right factors lie in one of the
  members of a family of submodules spanning the right factor.
* `TensorProduct.nontrivial_right`: the right factor is nontrivial when the tensor product is.
* `TensorProduct.mk_one_eq_rTensor_comp_lid_symm`: the map `M → A ⊗[R] M`, `m ↦ 1 ⊗ m`, is the
  structure map `R → A` tensored with `M`.
* `TensorProduct.injective_mk_one_iff`: `m ↦ 1 ⊗ m` is injective iff the structure map `R → A`
  stays injective after tensoring with `M`.
* `TensorProduct.tensorTensorTensorComm_comm_tmul_comm`: exchanging the factors of both arguments
  of `tensorTensorTensorComm` exchanges the factors of its value.
* `TensorProduct.outerComm`: three-factor tensor reversal `M ⊗ (N ⊗ P) ≃ P ⊗ (N ⊗ M)`.
* `TensorProduct.outerComm_comp_assoc_comp_rTensor`, `TensorProduct.outerComm_comp_lTensor`:
  naturality of `outerComm` with maps into a tensor product on either factor.
* `TensorProduct.assoc_rTensor_tensorTensorTensorComm_tmul`: reassociating both arguments of
  `tensorTensorTensorComm` reassociates its value, and
  `TensorProduct.assoc_rTensor_comp_map_tensorTensorTensorComm_tmul` is its form after maps into
  the first two factors.
* `TensorProduct.CompatibleSMul.tensorProduct`: `K`-balanced and `R`-balanced tensors agreeing in
  `M ⊗[R] N` agree in `M ⊗[R] (N ⊗[K] P)`.
* `TensorProduct.equivOfCompatibleSMul_tmul` and `TensorProduct.equivOfCompatibleSMul_symm_tmul`:
  evaluating `TensorProduct.equivOfCompatibleSMul` and its inverse on pure tensors.
* `TensorProduct.map_sum_left` and `TensorProduct.map_sum_right`: the tensor product of linear maps
  is additive in each factor over finite sums.
* `TensorProduct.map_sub_left` and `TensorProduct.map_sub_right`, with their applied forms
  `TensorProduct.map_sub_left_apply` and `TensorProduct.map_sub_right_apply`: the tensor product of
  linear maps is subtractive in each factor.
* `TensorProduct.iterate_map_tmul`: the iterates of the tensor product of two semilinear
  endomorphisms act factorwise on pure tensors, and `TensorProduct.iterate_map_tmul_eq_smul`: a
  pure tensor of eigenvectors of their iterates is an eigenvector.

## References

* L. Kadison, *New examples of Frobenius extensions*, University Lecture Series 14, AMS, 1999
  (dual bases of Frobenius algebras and extensions, and their Casimir elements).
-/

public section

open TensorProduct
open scoped TensorProduct

namespace LinearMap

universe u v w x y

variable {R : Type u} {M : Type v} {N : Type w}
variable [CommSemiring R] [AddCommMonoid M] [Module R M]
variable [AddCommMonoid N] [Module R N]

section Naturality

variable {P Q S T : Type*}
variable [AddCommMonoid P] [Module R P] [AddCommMonoid Q] [Module R Q]
variable [AddCommMonoid S] [Module R S] [AddCommMonoid T] [Module R T]

/-- Mapping the first and third factors commutes with the tensor shuffle. -/
theorem rTensor_map_comp_tensorTensorTensorComm (f : M →ₗ[R] S) (g : P →ₗ[R] T) :
    (map f g).rTensor (N ⊗[R] Q) ∘ₗ
        (tensorTensorTensorComm R M N P Q).toLinearMap =
      (tensorTensorTensorComm R S N T Q).toLinearMap ∘ₗ
        map (f.rTensor N) (g.rTensor Q) := by
  simpa only [rTensor_def, map_id] using
    (tensorTensorTensorComm_comp_map R f (id : N →ₗ[R] N) g (id : Q →ₗ[R] Q)).symm

/-- Mapping the second and fourth factors commutes with the tensor shuffle. -/
theorem lTensor_map_comp_tensorTensorTensorComm (f : N →ₗ[R] S) (g : Q →ₗ[R] T) :
    (map f g).lTensor (M ⊗[R] P) ∘ₗ
        (tensorTensorTensorComm R M N P Q).toLinearMap =
      (tensorTensorTensorComm R M S P T).toLinearMap ∘ₗ
        map (f.lTensor M) (g.lTensor P) := by
  simpa only [lTensor_def, map_id] using
    (tensorTensorTensorComm_comp_map R (id : M →ₗ[R] M) f (id : P →ₗ[R] P) g).symm

/-- Reassociation commutes with tensoring a composite linear map and changing the last factor. -/
theorem assoc_rTensor_lTensor_comp (f : N →ₗ[R] P) (g : Q →ₗ[R] S)
    (ρ : M →ₗ[R] T ⊗[R] N) (t : M ⊗[R] Q) :
    TensorProduct.assoc R T P S ((f.lTensor T ∘ₗ ρ).rTensor S (g.lTensor M t)) =
      TensorProduct.map id (TensorProduct.map f g)
        (TensorProduct.assoc R T N Q (ρ.rTensor Q t)) := by
  simp only [lTensor_def, rTensor_map, comp_id]
  rw [← map_rTensor, ← TensorProduct.map_map_assoc]

/-- Tensoring maps on the two factors commutes, elementwise: `(𝟙 ⊗ g) ∘ (f ⊗ 𝟙)` and
`(f ⊗ 𝟙) ∘ (𝟙 ⊗ g)` agree on every element. -/
theorem lTensor_rTensor_comm (f : M →ₗ[R] P) (g : N →ₗ[R] Q) (x : M ⊗[R] N) :
    g.lTensor P (f.rTensor N x) = f.rTensor Q (g.lTensor M x) := by
  rw [← comp_apply, lTensor_comp_rTensor, ← rTensor_comp_lTensor, comp_apply]

/-- If `g₂ ∘ₗ g₁ = r • LinearMap.id`, then
`g₂.lTensor W (g₁.lTensor W x) = algebraMap R W r • x`. -/
theorem lTensor_lTensor_of_comp_eq_smul {W A B : Type*} [Semiring W] [Algebra R W]
    [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B]
    (g₁ : A →ₗ[R] B) (g₂ : B →ₗ[R] A) {r : R} (hg : g₂ ∘ₗ g₁ = r • LinearMap.id)
    (x : W ⊗[R] A) :
    g₂.lTensor W (g₁.lTensor W x) = algebraMap R W r • x := by
  rw [← LinearMap.lTensor_comp_apply, hg, LinearMap.lTensor_smul, LinearMap.lTensor_id,
    LinearMap.smul_apply, LinearMap.id_apply, IsScalarTower.algebraMap_smul]

/-- If `g ∘ f` is multiplication by `s`, then `s` kills the kernel of `P ⊗ f`. -/
theorem smul_eq_zero_of_lTensor_eq_zero {f : M →ₗ[R] N} {g : N →ₗ[R] M} {s : R} (P : Type*)
    [AddCommMonoid P] [Module R P] (h : g ∘ₗ f = s • .id) {x : P ⊗[R] M}
    (hx : f.lTensor P x = 0) : s • x = 0 := by
  have := congr($(congrArg (lTensor P) h) x)
  simpa [lTensor_comp, hx] using this.symm

/-- If `f ∘ g` is multiplication by `s`, then `s` kills the cokernel of `P ⊗ f`. -/
theorem smul_mem_range_lTensor {f : M →ₗ[R] N} {g : N →ₗ[R] M} {s : R} (P : Type*)
    [AddCommMonoid P] [Module R P] (h : f ∘ₗ g = s • .id) (y : P ⊗[R] N) :
    s • y ∈ range (f.lTensor P) := by
  have := congr($(congrArg (lTensor P) h) y)
  exact ⟨g.lTensor P y, by simpa [lTensor_comp] using this⟩

/-- A linear map `f` with two scalar inverse composites, `g ∘ₗ f = r • id` and `f ∘ₗ g = s • id`,
becomes bijective after base change to any algebra `A` in which both scalars become units. -/
theorem baseChange_bijective_of_comp_eq_smul {f : M →ₗ[R] N} {g : N →ₗ[R] M} {r s : R}
    (hgf : g ∘ₗ f = r • LinearMap.id) (hfg : f ∘ₗ g = s • LinearMap.id)
    (A : Type*) [Semiring A] [Algebra R A] (hr : IsUnit (algebraMap R A r))
    (hs : IsUnit (algebraMap R A s)) :
    Function.Bijective (f.baseChange A) := by
  have hgfA (x) := lTensor_lTensor_of_comp_eq_smul (W := A) f g hgf x
  have hfgA (y) := lTensor_lTensor_of_comp_eq_smul (W := A) g f hfg y
  simp only [← baseChange_eq_lTensor] at hgfA hfgA
  refine ⟨fun x y hxy ↦ hr.smul_left_cancel.1 ?_, fun y ↦ ?_⟩
  · rw [← hgfA, ← hgfA, hxy]
  · obtain ⟨z, rfl⟩ := hs.smul_bijective.surjective y
    exact ⟨g.baseChange A z, hfgA z⟩

/-- Injectivity of `f ⊗ 𝟙 M` only depends on `M` up to isomorphism. -/
theorem injective_rTensor_congr (f : N →ₗ[R] P) (e : M ≃ₗ[R] Q) :
    Function.Injective (f.rTensor M) ↔ Function.Injective (f.rTensor Q) := by
  have h : e.lTensor P ∘ f.rTensor M = f.rTensor Q ∘ e.lTensor N :=
    funext fun x ↦ lTensor_rTensor_comm f e.toLinearMap x
  rw [← EquivLike.comp_injective _ (e.lTensor P), h, EquivLike.injective_comp]

/-- Tensoring with any `w` sends the kernel of a linear map `f` into the kernel of `f ⊗ 𝟙`. -/
theorem tmul_mem_ker_rTensor {f : N →ₗ[R] P} {x : N} (hx : x ∈ ker f) (w : M) :
    x ⊗ₜ w ∈ ker (f.rTensor M) := by
  rw [mem_ker, rTensor_tmul, mem_ker.mp hx, zero_tmul]

/-- Tensoring any `w` with the kernel of a linear map `f` lands in the kernel of `𝟙 ⊗ f`. -/
theorem tmul_mem_ker_lTensor {f : N →ₗ[R] P} {x : N} (w : M) (hx : x ∈ ker f) :
    w ⊗ₜ x ∈ ker (f.lTensor M) := by
  rw [mem_ker, lTensor_tmul, mem_ker.mp hx, tmul_zero]

/-- Composing the twisted co-Leibniz operator `b ⊗ 𝟙 + (𝟙 ⊗ d) ∘ (τ ⊗ 𝟙)` on `N ⊗ P` with itself:
if `τ` anticommutes with `b`, the cross terms cancel and the composite is
`(b ∘ b) ⊗ 𝟙 + (𝟙 ⊗ (d ∘ d)) ∘ ((τ ∘ τ) ⊗ 𝟙)`. -/
theorem rTensor_add_lTensor_comp_rTensor_comp_self (b τ : N →ₗ[R] N) (d : P →ₗ[R] P)
    (hodd : b ∘ₗ τ + τ ∘ₗ b = 0) :
    (b.rTensor P + d.lTensor N ∘ₗ τ.rTensor P) ∘ₗ (b.rTensor P + d.lTensor N ∘ₗ τ.rTensor P) =
      (b ∘ₗ b).rTensor P + (d ∘ₗ d).lTensor N ∘ₗ (τ ∘ₗ τ).rTensor P := by
  refine ext fun w ↦ ?_
  have hcross : TensorProduct.map (b ∘ₗ τ) d w + TensorProduct.map (τ ∘ₗ b) d w = 0 := by
    rw [← LinearMap.add_apply, ← TensorProduct.map_add_left, hodd, TensorProduct.map_zero_left,
      LinearMap.zero_apply]
  have hcommute (y : N ⊗[R] P) : τ.rTensor P (d.lTensor N y) = d.lTensor N (τ.rTensor P y) :=
    (lTensor_rTensor_comm τ d y).symm
  have hlast : d.lTensor N (τ.rTensor P (d.lTensor N (τ.rTensor P w))) =
      (d ∘ₗ d).lTensor N ((τ ∘ₗ τ).rTensor P w) := by
    rw [hcommute, ← lTensor_comp_apply, ← rTensor_comp_apply]
  have hcrossLeft :
      b.rTensor P (d.lTensor N (τ.rTensor P w)) = TensorProduct.map (b ∘ₗ τ) d w := by
    rw [← comp_apply, rTensor_comp_lTensor, map_rTensor]
  have hcrossRight :
      d.lTensor N (τ.rTensor P (b.rTensor P w)) = TensorProduct.map (τ ∘ₗ b) d w := by
    rw [← rTensor_comp_apply, ← comp_apply, lTensor_comp_rTensor]
  simp only [LinearMap.add_apply, comp_apply, map_add]
  rw [hcrossLeft, hcrossRight, hlast, ← rTensor_comp_apply]
  rw [show ∀ A B X Y : N ⊗[R] P, A + Y + (X + B) = A + B + (X + Y) from fun A B X Y ↦ by abel,
    hcross, add_zero]

/-- Composing the twisted co-Leibniz operator `b ⊗ 𝟙 + (𝟙 ⊗ d) ∘ (τ ⊗ 𝟙)` on `N ⊗ P` with itself:
if `τ` is an involution anticommuting with `b`, the cross terms cancel and the composite is
`(b ∘ b) ⊗ 𝟙 + 𝟙 ⊗ (d ∘ d)`. -/
theorem rTensor_add_lTensor_comp_rTensor_comp_self_of_comp_self_eq_id (b τ : N →ₗ[R] N)
    (d : P →ₗ[R] P) (hτ : τ ∘ₗ τ = id) (hodd : b ∘ₗ τ + τ ∘ₗ b = 0) :
    (b.rTensor P + d.lTensor N ∘ₗ τ.rTensor P) ∘ₗ (b.rTensor P + d.lTensor N ∘ₗ τ.rTensor P) =
      (b ∘ₗ b).rTensor P + (d ∘ₗ d).lTensor N := by
  rw [rTensor_add_lTensor_comp_rTensor_comp_self b τ d hodd, hτ, rTensor_id, comp_id]

/-- Tensoring `f` with `P` and then with `T` is, up to the exchange of the two factors, tensoring
`f` with `T` and then with `P`. -/
theorem lTensor_lTensor_comm (f : M →ₗ[R] N) (P T : Type*) [AddCommMonoid P] [Module R P]
    [AddCommMonoid T] [Module R T] :
    (f.lTensor P).lTensor T = (TensorProduct.leftComm R P T N).toLinearMap ∘ₗ
      (f.lTensor T).lTensor P ∘ₗ (TensorProduct.leftComm R T P M).toLinearMap := by
  ext; simp

end Naturality

/-- Apply a linear functional to the right factor of a tensor, linearly in the functional. -/
noncomputable def tensorComponent : (N →ₗ[R] R) →ₗ[R] M ⊗[R] N →ₗ[R] M :=
  (compRight R (TensorProduct.rid R M).toLinearMap).comp (lTensorHom M)

/-- Contraction is the tensor product of the functional with the identity, followed by the
right tensor unitor. -/
theorem tensorComponent_def (phi : N →ₗ[R] R) :
    tensorComponent (M := M) phi = (TensorProduct.rid R M).toLinearMap ∘ₗ phi.lTensor M := (rfl)

/-- A right tensor component sends a pure tensor to the corresponding scalar multiple. -/
@[simp]
theorem tensorComponent_tmul (phi : N →ₗ[R] R) (m : M) (n : N) :
    tensorComponent (R := R) (M := M) phi (m ⊗ₜ[R] n) = phi n • m := by
  simp [tensorComponent]

/-- The endomorphism `u ↦ φ u • n` acting on the right factor of `M ⊗ N` contracts that factor
against `φ` and puts `n` in its place. -/
theorem lTensor_smulRight_apply (phi : N →ₗ[R] R) (n : N) (z : M ⊗[R] N) :
    (phi.smulRight n).lTensor M z = tensorComponent phi z ⊗ₜ[R] n := by
  induction z using TensorProduct.inductionOn with
  | tmul m u => simp [TensorProduct.smul_tmul]
  | add z z' hz hz' => simp [hz, hz', TensorProduct.add_tmul]

/-- For a finite projective right factor, contraction identifies tensors with linear maps
from its dual. This is `dualTensorHomEquiv` transported through `Module.evalEquiv` and
`TensorProduct.comm`. -/
noncomputable def tensorComponentEquiv [Module.Projective R N] [Module.Finite R N] :
    M ⊗[R] N ≃ₗ[R] (Module.Dual R N →ₗ[R] M) :=
  TensorProduct.comm R M N ≪≫ₗ
    TensorProduct.congr (Module.evalEquiv R N) (.refl R M) ≪≫ₗ
    dualTensorHomEquiv R (Module.Dual R N) M

/-- Evaluating the tensor–dual-Hom equivalence is contraction against the given functional. -/
@[simp]
theorem tensorComponentEquiv_apply [Module.Projective R N] [Module.Finite R N]
    (x : M ⊗[R] N) (φ : Module.Dual R N) :
    tensorComponentEquiv x φ = tensorComponent φ x := by
  induction x using TensorProduct.inductionOn with
  | tmul m n => simp [tensorComponentEquiv]
  | add x y hx hy => simp [hx, hy]

/-- A family of vectors and functionals that reconstructs each vector also reconstructs
any tensor, by contracting its second factor. The family need not be linearly independent. -/
theorem sum_tensorComponent_tmul {ι : Type*} [Fintype ι]
    (b : ι → N) (φ : ι → N →ₗ[R] R)
    (hb : ∀ x, ∑ i, φ i x • b i = x) (z : M ⊗[R] N) :
    ∑ i, tensorComponent (φ i) z ⊗ₜ[R] b i = z := by
  induction z using TensorProduct.inductionOn with
  | tmul m n =>
    simpa only [tensorComponent_tmul, smul_tmul, ← tmul_sum] using
      congrArg (fun n ↦ m ⊗ₜ[R] n) (hb n)
  | add z w hz hw => simp [add_tmul, Finset.sum_add_distrib, hz, hw]

/-- Over an algebra, contraction is the scalar-linear extension of the functional followed
by the algebra map. This expresses contraction as a linear map over the larger scalar ring. -/
theorem tensorComponent_eq_liftBaseChange {S : Type*} [CommSemiring S] [Algebra R S]
    (φ : N →ₗ[R] R) (z : S ⊗[R] N) :
    tensorComponent φ z = ((Algebra.linearMap R S).comp φ).liftBaseChange S z := by
  induction z using TensorProduct.inductionOn with
  | tmul s n => simp [Algebra.smul_def, mul_comm]
  | add z w hz hw => simp only [map_add, hz, hw]

/-- Taking a right tensor component commutes with a map on both tensor factors. -/
@[simp]
theorem tensorComponent_map {M' : Type x} {N' : Type y}
    [AddCommMonoid M'] [Module R M'] [AddCommMonoid N'] [Module R N']
    (phi : N' →ₗ[R] R) (f : M →ₗ[R] M') (g : N →ₗ[R] N') (t : M ⊗[R] N) :
    tensorComponent phi (TensorProduct.map f g t) =
      f (tensorComponent (phi.comp g) t) := by
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul m n => simp

/-- Contraction is natural for semilinear maps `f` and `g` along a ring homomorphism `σ`: if the
functionals satisfy `psi (g n) = u * σ (phi n)`, then contracting `f m ⊗ g n` against `psi` is `u`
times the image under `f` of the contraction of `m ⊗ n` against `phi`. -/
theorem tensorComponent_map_of_eq_mul {A B V W V' W' : Type*} [CommSemiring A] [CommSemiring B]
    {σ : A →+* B} [AddCommMonoid V] [Module A V] [AddCommMonoid W] [Module A W]
    [AddCommMonoid V'] [Module B V'] [AddCommMonoid W'] [Module B W'] {phi : W →ₗ[A] A}
    {psi : W' →ₗ[B] B} {g : W →ₛₗ[σ] W'} {u : B} (h : ∀ n, psi (g n) = u * σ (phi n))
    (f : V →ₛₗ[σ] V') (t : V ⊗[A] W) :
    tensorComponent psi (TensorProduct.map f g t) = u • f (tensorComponent phi t) := by
  induction t using TensorProduct.inductionOn with
  | tmul m n => simp [h, mul_smul]
  | add x y hx hy => simp only [map_add, hx, hy, smul_add]

/-- Taking a right tensor component commutes with a map on the left factor. -/
@[simp]
theorem tensorComponent_rTensor {M' : Type x} [AddCommMonoid M'] [Module R M']
    (phi : N →ₗ[R] R) (f : M →ₗ[R] M') (t : M ⊗[R] N) :
    tensorComponent phi (f.rTensor N t) = f (tensorComponent phi t) := by
  simp [rTensor_def]

/-- Taking a right tensor component after a map on the right factor is taking the component
against the pulled-back functional. -/
@[simp]
theorem tensorComponent_lTensor {N' : Type y} [AddCommMonoid N'] [Module R N']
    (phi : N' →ₗ[R] R) (g : N →ₗ[R] N') (t : M ⊗[R] N) :
    tensorComponent phi (g.lTensor M t) = tensorComponent (phi ∘ₗ g) t := by
  simp [lTensor_def]

section

variable {R M N P : Type*} [CommSemiring R]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
  [AddCommMonoid P] [Module R P]

/-- Contraction of the last tensor factor commutes with reassociation. -/
@[simp]
theorem tensorComponent_assoc_symm (phi : P →ₗ[R] R) (u : M ⊗[R] (N ⊗[R] P)) :
    tensorComponent phi ((TensorProduct.assoc R M N P).symm u) =
      (tensorComponent phi).lTensor M u := by
  induction u using TensorProduct.inductionOn with
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul m v =>
    induction v using TensorProduct.inductionOn with
    | add v w hv hw => simp only [tmul_add, map_add, hv, hw]
    | tmul n p =>
      simp only [TensorProduct.assoc_symm_tmul, tensorComponent_tmul,
        lTensor_tmul, TensorProduct.tmul_smul]

/-- Contracting the middle factor after reassociation is contraction of the left factor of the
second tensor factor, followed by the left unitor. -/
@[simp]
theorem rTensor_tensorComponent_assoc_symm (phi : N →ₗ[R] R) (u : M ⊗[R] (N ⊗[R] P)) :
    (tensorComponent phi).rTensor P ((TensorProduct.assoc R M N P).symm u) =
      (TensorProduct.lid R P ∘ₗ phi.rTensor P).lTensor M u := by
  induction u using TensorProduct.inductionOn with
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul m v =>
    induction v using TensorProduct.inductionOn with
    | add v w hv hw => simp only [tmul_add, map_add, hv, hw]
    | tmul n p => simp [TensorProduct.smul_tmul]

/-- Applying two tensor components successively is contraction by the composed functional
on the last two factors, after reassociation. -/
theorem tensorComponent_comp_tensorComponent (phi : N →ₗ[R] R) (psi : P →ₗ[R] R) :
    tensorComponent (M := M) phi ∘ₗ tensorComponent (M := M ⊗[R] N) psi =
      tensorComponent (M := M) (phi ∘ₗ tensorComponent psi) ∘ₗ
        (TensorProduct.assoc R M N P).toLinearMap := by
  refine TensorProduct.ext_threefold fun m n p ↦ ?_
  simp [smul_smul]

/-- Successive contractions after moving the last factor to the front equal contraction
of the first two factors by their pure dual. The remaining factor is an arbitrary module. -/
theorem tensorComponent_comp_tensorComponent_assoc_symm_comm
    (α : Module.Dual R M) (β : Module.Dual R N) :
    tensorComponent (M := P) α ∘ₗ tensorComponent β ∘ₗ
        (TensorProduct.assoc R P M N).symm.toLinearMap ∘ₗ
        (TensorProduct.comm R (M ⊗[R] N) P).toLinearMap =
      (TensorProduct.lid R P).toLinearMap ∘ₗ
        TensorProduct.map (TensorProduct.dualDistrib R M N (α ⊗ₜ[R] β)) id := by
  rw [← LinearMap.comp_assoc, tensorComponent_comp_tensorComponent]
  ext m n p
  simp [mul_comm]

/-- Contraction against a product of two functionals distributes over the exchange of the two middle
tensor factors. -/
@[simp]
theorem tensorComponent_dualDistrib_tensorTensorTensorComm {Q : Type*} [AddCommMonoid Q]
    [Module R Q] (φ : Module.Dual R N) (ψ : Module.Dual R Q) (x : M ⊗[R] N) (y : P ⊗[R] Q) :
    tensorComponent (TensorProduct.dualDistrib R N Q (φ ⊗ₜ[R] ψ))
        (TensorProduct.tensorTensorTensorComm R M N P Q (x ⊗ₜ[R] y)) =
      tensorComponent φ x ⊗ₜ[R] tensorComponent ψ y := by
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' => simp only [TensorProduct.add_tmul, map_add, hx, hx']
  | tmul m n =>
    induction y using TensorProduct.inductionOn with
    | add y y' hy hy' => simp only [TensorProduct.tmul_add, map_add, hy, hy']
    | tmul p q => simp [TensorProduct.smul_tmul', smul_smul, mul_comm]

/-- Applying functionals to both factors is independent of the order of contraction. -/
theorem comp_tensorComponent (psi : M →ₗ[R] R) (phi : N →ₗ[R] R) :
    psi ∘ₗ tensorComponent phi =
      phi ∘ₗ (TensorProduct.lid R N).toLinearMap ∘ₗ psi.rTensor N := by
  refine TensorProduct.ext' fun m n ↦ ?_
  simp only [comp_apply, tensorComponent_tmul, map_smul,
    smul_eq_mul, rTensor_tmul, LinearEquiv.coe_toLinearMap, TensorProduct.lid_tmul,
    mul_comm]

section Mul

variable {A C : Type*} [NonUnitalNonAssocSemiring A] [Module R A] [SMulCommClass R A A]
  [IsScalarTower R A A] [NonUnitalNonAssocSemiring C] [Module R C] [SMulCommClass R C C]
  [IsScalarTower R C C]

/-- Contracting the coefficient of a product in an algebra tensor product `A ⊗ C` against a
functional which splits on products as `θ (a * b) = ∑ i ∈ s, φ i a * ψ i b` splits the contraction
accordingly. The case of two summands is `LinearMap.tensorComponent_mul`. -/
theorem tensorComponent_mul_eq_sum {ι : Type*} {θ : C →ₗ[R] R} {s : Finset ι}
    {φ ψ : ι → C →ₗ[R] R} (hθ : ∀ a b, θ (a * b) = ∑ i ∈ s, φ i a * ψ i b) (x y : A ⊗[R] C) :
    tensorComponent θ (x * y) = ∑ i ∈ s, tensorComponent (φ i) x * tensorComponent (ψ i) y := by
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' => simp only [add_mul, map_add, hx, hx', Finset.sum_add_distrib]
  | tmul a c =>
    induction y using TensorProduct.inductionOn with
    | add y y' hy hy' => simp only [mul_add, map_add, hy, hy', Finset.sum_add_distrib]
    | tmul b c' =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, tensorComponent_tmul, hθ, Finset.sum_smul,
        smul_mul_smul_comm]

/-- Contracting the coefficient of a product in an algebra tensor product `A ⊗ C` against a
functional which splits on products as `θ (a * b) = φ a * ψ b + φ' a * ψ' b` splits the
contraction accordingly. For a comodule algebra this computes the contraction of the coaction of
a product. -/
theorem tensorComponent_mul {θ φ ψ φ' ψ' : C →ₗ[R] R}
    (hθ : ∀ a b, θ (a * b) = φ a * ψ b + φ' a * ψ' b) (x y : A ⊗[R] C) :
    tensorComponent θ (x * y) =
      tensorComponent φ x * tensorComponent ψ y + tensorComponent φ' x * tensorComponent ψ' y := by
  simpa using tensorComponent_mul_eq_sum (s := Finset.univ) (φ := (bif · then φ else φ'))
    (ψ := (bif · then ψ else ψ')) (by simpa using hθ) x y

end Mul

end

/-- The left tensor unitor is natural with respect to a linear map in its right factor. -/
@[simp]
theorem lid_lTensor_apply (f : M →ₗ[R] N) (t : R ⊗[R] M) :
    TensorProduct.lid R N (lTensor R f t) = f (TensorProduct.lid R M t) := by
  induction t using TensorProduct.inductionOn with
  | tmul r m => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The right tensor unitor is natural with respect to a linear map in its left factor. -/
@[simp]
theorem rid_rTensor_apply (f : M →ₗ[R] N) (t : M ⊗[R] R) :
    TensorProduct.rid R N (rTensor R f t) = f (TensorProduct.rid R M t) := by
  induction t using TensorProduct.inductionOn with
  | tmul m r => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-! ### The Casimir element of a trace

Let `φ : A →ₗ[k] k` be a trace on a `k`-algebra `A`, so `φ (a * b) = φ (b * a)`, and let `x` and
`y` be finite families dual to each other for the pairing `(a, b) ↦ φ (a * b)`, in the sense that
every element expands in either family with coefficients read off by pairing against the other:

```text
a = ∑ i, φ (a * y i) • x i,        a = ∑ i, φ (x i * a) • y i.
```

For a finite free symmetric Frobenius algebra, a basis and its dual basis give such families;
the expansion identities also allow redundant families. The **Casimir element** `∑ i, x i ⊗ y i`
of `A ⊗[k] A` then commutes with `A` in the bimodule sense:

```text
∑ i, (a * x i) ⊗ y i = ∑ i, x i ⊗ (y i * a).
```

This is what makes `1 ↦ ∑ i, x i ⊗ y i` a map of `A`-bimodules `A → A ⊗[k] A`, the coevaluation of
a symmetric Frobenius algebra; for a Frobenius coalgebra in Mathlib's sense
(`Coalgebra.IsFrobenius`) with counit `φ`, the element is the comultiplication of `1`.

The tensor identity itself needs only a `k`-module `A` with an associative multiplication.
No multiplicative identity, distributivity, or compatibility with scalar multiplication is needed.

-/

section Casimir

variable {k A : Type*} [CommSemiring k] [AddCommMonoid A] [Semigroup A] [Module k A]

/-- **The Casimir element of a trace commutes with multiplication.** If `φ` is a trace on `A`
and the finite families `x` and `y` are dual for `(a, b) ↦ φ (a * b)`, then
`∑ i, (a * x i) ⊗ y i = ∑ i, x i ⊗ (y i * a)` for every `a : A`. -/
theorem sum_mul_tmul_eq_sum_tmul_mul {ι : Type*} [Fintype ι] (φ : A →ₗ[k] k)
    (hφ : ∀ a b : A, φ (a * b) = φ (b * a)) {x y : ι → A}
    (hx : ∀ a : A, ∑ i, φ (a * y i) • x i = a) (hy : ∀ a : A, ∑ i, φ (x i * a) • y i = a)
    (a : A) :
    ∑ i, (a * x i) ⊗ₜ[k] y i = ∑ i, x i ⊗ₜ[k] (y i * a) := by
  -- Expand each `a * x i` in the family `x`; the coefficients then match those of the expansion
  -- of `y j * a` in the family `y`, by the trace property.
  have expand (i : ι) :
      (a * x i) ⊗ₜ[k] y i = ∑ j, x j ⊗ₜ[k] (φ (x i * (y j * a)) • y i) := by
    conv_lhs => rw [← hx (a * x i)]
    rw [TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [TensorProduct.smul_tmul, mul_assoc, hφ, mul_assoc]
  simp_rw [expand]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← TensorProduct.tmul_sum, hy]

end Casimir

/-- If `c : M →ₗ[R] N` has a left inverse `l` and `c.lTensor κ = 0`, then `κ ⊗[R] M` is
trivial. -/
theorem subsingleton_tensor_of_lTensor_eq_zero {R M N κ : Type*} [CommSemiring R]
    [AddCommMonoid κ] [Module R κ] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    (c : M →ₗ[R] N) (l : N →ₗ[R] M) (hl : l ∘ₗ c = LinearMap.id) (h : c.lTensor κ = 0) :
    Subsingleton (κ ⊗[R] M) := by
  have hinjective : Function.Injective (c.lTensor κ) := by
    intro x y hxy
    have h := congrArg (l.lTensor κ) hxy
    simpa only [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hl,
      LinearMap.lTensor_id, LinearMap.id_apply] using h
  constructor
  intro x y
  apply hinjective
  rw [h]
  rfl

end LinearMap

namespace TensorProduct

/-- Tensoring the identity with the identity intertwines two equal linear maps.
Specifying `M` lets `exact` apply this identity to a colinearity goal for distinct bundled
comodules whose carriers are both definitionally `M`. -/
theorem map_refl_id_comp_of_eq {R₀ C₀ M : Type*} [CommSemiring R₀]
    [AddCommMonoid C₀] [Module R₀ C₀] [AddCommMonoid M] [Module R₀ M]
    {ρ σ : M →ₗ[R₀] TensorProduct R₀ M C₀} (h : ρ = σ) :
    TensorProduct.map (LinearEquiv.refl R₀ M).toLinearMap LinearMap.id ∘ₗ ρ =
      σ ∘ₗ (LinearEquiv.refl R₀ M).toLinearMap := by
  subst h
  simp

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

/-- A pure tensor with a multiset sum in its right factor is the sum of the pure tensors. This is
the multiset version of `TensorProduct.tmul_sum`. -/
theorem tmul_multiset_sum (m : M) (s : Multiset N) :
    m ⊗ₜ[R] s.sum = (s.map (m ⊗ₜ[R] ·)).sum :=
  map_multiset_sum (mk R M N m) s

/-- A pure tensor with a multiset sum in its left factor is the sum of the pure tensors. This is
the multiset version of `TensorProduct.sum_tmul`. -/
theorem multiset_sum_tmul (s : Multiset M) (n : N) :
    s.sum ⊗ₜ[R] n = (s.map (· ⊗ₜ[R] n)).sum :=
  map_multiset_sum ((mk R M N).flip n) s

/-- The pure tensor of two finite linear combinations is the double sum of the products of the
coefficients times the pure tensors of the vectors. This is the expansion of a pure tensor of two
vectors written in bases, or in local frames, of the factors. -/
theorem sum_smul_tmul_sum_smul {ι κ : Type*} (s : Finset ι) (t : Finset κ) (a : ι → R)
    (x : ι → M) (b : κ → R) (y : κ → N) :
    (∑ i ∈ s, a i • x i) ⊗ₜ[R] (∑ j ∈ t, b j • y j) =
      ∑ i ∈ s, ∑ j ∈ t, (a i * b j) • (x i ⊗ₜ[R] y j) := by
  rw [sum_tmul]
  simp only [tmul_sum, smul_tmul_smul]

/-- If a finite family `n` spans `N`, then every element of `M ⊗[R] N` is `∑ j, mⱼ ⊗ nⱼ` for some
family `m` of elements of `M`. -/
theorem exists_eq_sum_tmul_of_span_eq_top {κ : Type*} [Fintype κ] {n : κ → N}
    (hn : Submodule.span R (Set.range n) = ⊤) (x : M ⊗[R] N) :
    ∃ m : κ → M, x = ∑ j, m j ⊗ₜ[R] n j := by
  induction x with
  | tmul a y =>
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun R).1
      (hn ▸ Submodule.mem_top : y ∈ Submodule.span R (Set.range n))
    exact ⟨fun j ↦ c j • a, by simp [tmul_sum, smul_tmul]⟩
  | add x y hx hy =>
    obtain ⟨m, rfl⟩ := hx
    obtain ⟨m', rfl⟩ := hy
    exact ⟨m + m', by simp [add_tmul, Finset.sum_add_distrib]⟩

/-- **Induction on homogeneous pure tensors.** If the submodules `p i` span `N`, then a property of
elements of `M ⊗ N` holds for all of them as soon as it holds for `0` and for the pure tensors
`m ⊗ n` with `n` in one of the `p i`, and is stable under addition. -/
@[elab_as_elim]
theorem inductionOn_iSup {ι : Sort*} {p : ι → Submodule R N} (hp : ⨆ i, p i = ⊤)
    {motive : M ⊗[R] N → Prop} (z : M ⊗[R] N) (zero : motive 0)
    (tmul : ∀ (i : ι) (m : M), ∀ n ∈ p i, motive (m ⊗ₜ n))
    (add : ∀ y z, motive y → motive z → motive (y + z)) : motive z := by
  induction z with
  | add y z hy hz => exact add y z hy hz
  | tmul m n =>
    have hn : n ∈ ⨆ i, p i := hp ▸ Submodule.mem_top
    induction hn using Submodule.iSup_induction' with
    | mem i n hn => exact tmul i m n hn
    | zero => simpa using zero
    | add n n' _ _ h h' => simpa only [tmul_add] using add _ _ h h'

/-- Splitting `F ⊗ F - id - (D ⊗ id + id ⊗ D)` into the terms in which one factor is the defect
`F - id - D` and the term `(F - id) ⊗ (F - id)` in which both factors move. -/
theorem map_sub_sub_add_eq {R : Type*} [CommSemiring R] {P : Type*} [AddCommGroup P] [Module R P]
    (F D : P →ₗ[R] P) (w : P ⊗[R] P) :
    map F F w - w - (LinearMap.rTensor _ D w + LinearMap.lTensor _ D w) =
      map (F - LinearMap.id - D) LinearMap.id w +
        map LinearMap.id (F - LinearMap.id - D) w +
        map (F - LinearMap.id) (F - LinearMap.id) w := by
  have hr : map (F - LinearMap.id) (LinearMap.id (M := P)) =
      map (F - LinearMap.id - D) LinearMap.id + map D LinearMap.id := by
    rw [← map_add_left]
    congr 1
    abel
  have hl : map (LinearMap.id (M := P)) (F - LinearMap.id) =
      map LinearMap.id (F - LinearMap.id - D) + map LinearMap.id D := by
    rw [← map_add_right]
    congr 1
    abel
  conv_lhs => rw [← add_sub_cancel LinearMap.id F]
  rw [map_add_left, map_add_right, map_add_right,
    map_id, hr, hl]
  simp only [LinearMap.add_apply, LinearMap.id_apply, LinearMap.rTensor_def,
    LinearMap.lTensor_def]
  abel

/-- Negating the left map of `TensorProduct.map` negates the tensor-product map. -/
@[simp]
theorem map_neg_left {R₁ R₂ M N M₂ N₂ : Type*} [CommSemiring R₁] [CommSemiring R₂]
    {σ₁₂ : R₁ →+* R₂} [AddCommMonoid M] [Module R₁ M] [AddCommMonoid N] [Module R₁ N]
    [AddCommGroup M₂] [Module R₂ M₂] [AddCommMonoid N₂] [Module R₂ N₂]
    (f : M →ₛₗ[σ₁₂] M₂) (g : N →ₛₗ[σ₁₂] N₂) :
    map (-f) g = -map f g := by
  simpa only [LinearMap.flip_apply, mapBilinear_apply] using
    map_neg ((mapBilinear σ₁₂ M N M₂ N₂).flip g) f

/-- Negating the right map of `TensorProduct.map` negates the tensor-product map. -/
@[simp]
theorem map_neg_right {R₁ R₂ M N M₂ N₂ : Type*} [CommSemiring R₁] [CommSemiring R₂]
    {σ₁₂ : R₁ →+* R₂} [AddCommMonoid M] [Module R₁ M] [AddCommMonoid N] [Module R₁ N]
    [AddCommGroup M₂] [Module R₂ M₂] [AddCommGroup N₂] [Module R₂ N₂]
    (f : M →ₛₗ[σ₁₂] M₂) (g : N →ₛₗ[σ₁₂] N₂) :
    map f (-g) = -map f g := by
  simpa only [mapBilinear_apply] using map_neg (mapBilinear σ₁₂ M N M₂ N₂ f) g

variable {P Q : Type*} [AddCommMonoid P] [Module R P] [AddCommMonoid Q] [Module R Q]

/-- Exchanging the factors of both arguments of `tensorTensorTensorComm` exchanges the factors of
its value: `(n ⊗ m) ⊗ (q ⊗ p) ↦ (n ⊗ q) ⊗ (m ⊗ p)` is the exchange of
`(m ⊗ n) ⊗ (p ⊗ q) ↦ (m ⊗ p) ⊗ (n ⊗ q)`. -/
theorem tensorTensorTensorComm_comm_tmul_comm (x : M ⊗[R] N) (y : P ⊗[R] Q) :
    tensorTensorTensorComm R N M Q P (TensorProduct.comm R M N x ⊗ₜ TensorProduct.comm R P Q y) =
      TensorProduct.comm R _ _ (tensorTensorTensorComm R M N P Q (x ⊗ₜ y)) := by
  induction x using TensorProduct.inductionOn with
  | add x x' h h' => simp only [map_add, add_tmul, h, h']
  | tmul m n =>
    induction y using TensorProduct.inductionOn with
    | add y y' h h' => simp only [map_add, tmul_add, h, h']
    | tmul p q => simp

variable {O S : Type*} [AddCommMonoid O] [Module R O] [AddCommMonoid S] [Module R S]

/-- **Reassociating both arguments of `tensorTensorTensorComm` reassociates its value.** The
rearrangement `((m ⊗ n) ⊗ o) ⊗ ((p ⊗ q) ⊗ s) ↦ (m ⊗ p) ⊗ ((n ⊗ q) ⊗ (o ⊗ s))`, applying
`tensorTensorTensorComm` to the outer factors, then to the first, and reassociating, agrees with
reassociating both arguments, `(m ⊗ (n ⊗ o)) ⊗ (p ⊗ (q ⊗ s))`, and then applying
`tensorTensorTensorComm` to the outer factors and to the second. -/
theorem assoc_rTensor_tensorTensorTensorComm_tmul (x : (M ⊗[R] N) ⊗[R] O)
    (y : (P ⊗[R] Q) ⊗[R] S) :
    TensorProduct.assoc R _ _ _ ((tensorTensorTensorComm R M N P Q).toLinearMap.rTensor _
        (tensorTensorTensorComm R _ O _ S (x ⊗ₜ y))) =
      (tensorTensorTensorComm R N O Q S).toLinearMap.lTensor _
        (tensorTensorTensorComm R M _ P _
          (TensorProduct.assoc R M N O x ⊗ₜ TensorProduct.assoc R P Q S y)) := by
  induction x using TensorProduct.inductionOn with
  | add x x' h h' => simp only [map_add, add_tmul, h, h']
  | tmul mn o =>
    induction mn using TensorProduct.inductionOn with
    | add z z' h h' => simp only [map_add, add_tmul, h, h']
    | tmul m n =>
      induction y using TensorProduct.inductionOn with
      | add y y' h h' => simp only [map_add, tmul_add, h, h']
      | tmul pq s =>
        induction pq using TensorProduct.inductionOn with
        | add z z' h h' => simp only [map_add, add_tmul, tmul_add, h, h']
        | tmul p q => simp

variable {X Y X' Y' : Type*} [AddCommMonoid X] [Module R X] [AddCommMonoid Y] [Module R Y]
  [AddCommMonoid X'] [Module R X'] [AddCommMonoid Y'] [Module R Y']

/-- **`TensorProduct.assoc_rTensor_tensorTensorTensorComm_tmul` after maps into the first two
factors.** Let `p : X → M ⊗ N`, `q : Y → P ⊗ Q`, `p' : X' → N ⊗ O` and `q' : Y' → Q ⊗ S`, and let
`x`, `y`, `x'`, `y'` be tensors whose images under `p ⊗ 1` and `q ⊗ 1`, reassociated, are the
images of `x'` and `y'` under `1 ⊗ p'` and `1 ⊗ q'`. Then rearranging `x ⊗ y` by
`tensorTensorTensorComm` and applying `tensorTensorTensorComm ∘ (p ⊗ q)` to the first factor gives,
after reassociation, the rearrangement of `x' ⊗ y'` with `tensorTensorTensorComm ∘ (p' ⊗ q')`
applied to the second factor. -/
theorem assoc_rTensor_comp_map_tensorTensorTensorComm_tmul {p : X →ₗ[R] M ⊗[R] N}
    {q : Y →ₗ[R] P ⊗[R] Q} {p' : X' →ₗ[R] N ⊗[R] O} {q' : Y' →ₗ[R] Q ⊗[R] S}
    {x : X ⊗[R] O} {y : Y ⊗[R] S} {x' : M ⊗[R] X'} {y' : P ⊗[R] Y'}
    (hx : TensorProduct.assoc R M N O (p.rTensor O x) = p'.lTensor M x')
    (hy : TensorProduct.assoc R P Q S (q.rTensor S y) = q'.lTensor P y') :
    TensorProduct.assoc R _ _ _
        (((tensorTensorTensorComm R M N P Q).toLinearMap ∘ₗ map p q).rTensor _
          (tensorTensorTensorComm R X O Y S (x ⊗ₜ y))) =
      ((tensorTensorTensorComm R N O Q S).toLinearMap ∘ₗ map p' q').lTensor _
        (tensorTensorTensorComm R M X' P Y' (x' ⊗ₜ y')) := by
  have hl : (map p q).rTensor (O ⊗[R] S) (tensorTensorTensorComm R X O Y S (x ⊗ₜ y)) =
      tensorTensorTensorComm R _ O _ S (p.rTensor O x ⊗ₜ q.rTensor S y) := by
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, map_tmul] using
      LinearMap.congr_fun (LinearMap.rTensor_map_comp_tensorTensorTensorComm p q) (x ⊗ₜ y)
  have hr : (map p' q').lTensor (M ⊗[R] P) (tensorTensorTensorComm R M X' P Y' (x' ⊗ₜ y')) =
      tensorTensorTensorComm R M _ P _ (p'.lTensor M x' ⊗ₜ q'.lTensor P y') := by
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, map_tmul] using
      LinearMap.congr_fun (LinearMap.lTensor_map_comp_tensorTensorTensorComm p' q') (x' ⊗ₜ y')
  rw [LinearMap.rTensor_comp_apply, hl, assoc_rTensor_tensorTensorTensorComm_tmul, hx, hy,
    LinearMap.lTensor_comp_apply, hr]

/-- If `M ⊗[R] N` is nontrivial then so is `N`: were `N` trivial, the tensor product would be
trivial too (`TensorProduct.uniqueRight`). -/
theorem nontrivial_right [Nontrivial (M ⊗[R] N)] : Nontrivial N :=
  not_subsingleton_iff_nontrivial.1 fun _ =>
    not_subsingleton (M ⊗[R] N) uniqueRight.instSubsingleton

section OuterComm

variable (R M N P) in
/-- Reverses the three factors of a right-associated triple tensor product, sending
`m ⊗ₜ (n ⊗ₜ p)` to `p ⊗ₜ (n ⊗ₜ m)`. -/
def outerComm : M ⊗[R] (N ⊗[R] P) ≃ₗ[R] P ⊗[R] (N ⊗[R] M) :=
  (TensorProduct.assoc R M N P).symm ≪≫ₗ
    TensorProduct.comm R (M ⊗[R] N) P ≪≫ₗ
    LinearEquiv.lTensor P (TensorProduct.comm R M N)

/-- `outerComm` reverses the three factors on pure tensors. -/
@[simp]
theorem outerComm_tmul (m : M) (n : N) (p : P) :
    outerComm R M N P (m ⊗ₜ[R] (n ⊗ₜ[R] p)) = p ⊗ₜ[R] (n ⊗ₜ[R] m) := by
  simp [outerComm]

/-- `outerComm` is self-inverse up to swapping the outer module arguments. -/
@[simp]
theorem outerComm_symm : (outerComm R M N P).symm = outerComm R P N M :=
  LinearEquiv.toLinearMap_injective <| ext_threefold' fun _ _ _ ↦ rfl

/-- Naturality of `outerComm` with a map `f` applied on the left factor before reassociation:
reversing after `assoc ∘ₗ f.rTensor Q` agrees with swapping the inputs and applying `comm ∘ₗ f` on
the right factor. -/
theorem outerComm_comp_assoc_comp_rTensor (f : M →ₗ[R] N ⊗[R] P) :
    (outerComm R N P Q).toLinearMap ∘ₗ
        (TensorProduct.assoc R N P Q).toLinearMap ∘ₗ f.rTensor Q =
      ((TensorProduct.comm R N P).toLinearMap ∘ₗ f).lTensor Q ∘ₗ
        (TensorProduct.comm R M Q).toLinearMap := by
  refine TensorProduct.ext' fun m q ↦ ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.rTensor_tmul,
    LinearMap.lTensor_tmul, comm_tmul]
  induction f m using TensorProduct.inductionOn with
  | add u v hu hv => simp only [add_tmul, tmul_add, map_add, hu, hv]
  | tmul n p => simp

/-- Naturality of `outerComm` with a map `f` applied on the right factor: reversing after
`f.lTensor M` agrees with swapping the inputs, applying `comm ∘ₗ f` on the left factor, and
reassociating. -/
theorem outerComm_comp_lTensor (f : Q →ₗ[R] N ⊗[R] P) :
    (outerComm R M N P).toLinearMap ∘ₗ f.lTensor M =
      (TensorProduct.assoc R P N M).toLinearMap ∘ₗ
        ((TensorProduct.comm R N P).toLinearMap ∘ₗ f).rTensor M ∘ₗ
        (TensorProduct.comm R M Q).toLinearMap := by
  refine TensorProduct.ext' fun m q ↦ ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.lTensor_tmul,
    LinearMap.rTensor_tmul, comm_tmul]
  induction f q using TensorProduct.inductionOn with
  | add u v hu hv => simp only [tmul_add, add_tmul, map_add, hu, hv]
  | tmul n p => simp

end OuterComm

variable (M) in
/-- The map `M → A ⊗[R] M`, `m ↦ 1 ⊗ m`, is `(Algebra.linearMap R A).rTensor M` composed with the
identification `M ≃ R ⊗[R] M`. -/
theorem mk_one_eq_rTensor_comp_lid_symm (A : Type*) [Semiring A] [Algebra R A] :
    mk R A M 1 = (Algebra.linearMap R A).rTensor M ∘ₗ (TensorProduct.lid R M).symm.toLinearMap := by
  ext
  simp

variable (M) in
/-- The map `M → A ⊗[R] M`, `m ↦ 1 ⊗ m`, is injective iff `(Algebra.linearMap R A).rTensor M`
is. -/
theorem injective_mk_one_iff (A : Type*) [Semiring A] [Algebra R A] :
    Function.Injective (mk R A M 1) ↔ Function.Injective ((Algebra.linearMap R A).rTensor M) := by
  rw [mk_one_eq_rTensor_comp_lid_symm, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap,
    EquivLike.injective_comp]

section CompatibleSMul

variable {K : Type*} [CommSemiring K] [Algebra R K] [Module K M] [Module K N] [IsScalarTower R K N]
  [Module K P]

/-- If `K`-balanced and `R`-balanced tensors agree in `M ⊗[R] N`, they agree in
`M ⊗[R] (N ⊗[K] P)`, where `K` acts on `N ⊗[K] P` through `N`. -/
-- A pure tensor `n ⊗ p` of `N ⊗[K] P` is the image of `n` under the `K`-linear map `· ⊗ p`.
instance CompatibleSMul.tensorProduct [CompatibleSMul R K M N] :
    CompatibleSMul R K M (N ⊗[K] P) where
  smul_tmul k m t := by
    induction t using TensorProduct.inductionOn with
    | add s t hs ht => simp only [smul_add, tmul_add, hs, ht]
    | tmul n p =>
      rw [smul_tmul']
      exact congrArg (LinearMap.lTensor M (((TensorProduct.mk K N P).flip p).restrictScalars R))
        (TensorProduct.smul_tmul (R := R) k m n)

section

variable (R) (A S : Type*) (M N) [CommSemiring A] [Module A M] [Module A N]
  [SMulCommClass R A M] [CommSemiring S] [Module S M] [SMulCommClass R S M]
  [SMulCommClass A S M] [CompatibleSMul R A M N] [CompatibleSMul A R M N]

/-- Evaluating `TensorProduct.equivOfCompatibleSMul` on a pure tensor preserves the factors. -/
@[simp]
theorem equivOfCompatibleSMul_tmul (m : M) (n : N) :
    equivOfCompatibleSMul R A S M N (m ⊗ₜ[A] n) = m ⊗ₜ[R] n :=
  rfl

/-- Evaluating `(TensorProduct.equivOfCompatibleSMul _ _ _ _ _).symm` on a pure tensor preserves
the factors. -/
@[simp]
theorem equivOfCompatibleSMul_symm_tmul (m : M) (n : N) :
    (equivOfCompatibleSMul R A S M N).symm (m ⊗ₜ[R] n) = m ⊗ₜ[A] n :=
  rfl

end

end CompatibleSMul

/-- The tensor product of linear maps is additive in its left factor, over a finite sum. -/
theorem map_sum_left {ι : Type*} (s : Finset ι) (f : ι → M →ₗ[R] P) (g : N →ₗ[R] Q) :
    map (∑ i ∈ s, f i) g = ∑ i ∈ s, map (f i) g := by
  simp only [← mapBilinear_apply, map_sum, LinearMap.sum_apply]

/-- The tensor product of linear maps is additive in its right factor, over a finite sum. -/
theorem map_sum_right {ι : Type*} (s : Finset ι) (f : M →ₗ[R] P) (g : ι → N →ₗ[R] Q) :
    map f (∑ i ∈ s, g i) = ∑ i ∈ s, map f (g i) := by
  simp only [← mapBilinear_apply, map_sum]

end TensorProduct

namespace TauCeti

attribute [local instance] SMulCommClass.symm in
/-- Let a monoid act on the `R`-module `M` by `R`-linear maps. The map that its element `g` induces
on the first factor of `M ⊗[R] N` is the action of `g`. -/
theorem tensorProductMap_toLinearMap_eq_smul {R G M N : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] [AddCommMonoid N] [Module R N] [Monoid G] [DistribMulAction G M]
    [SMulCommClass G R M] (g : G) (x : M ⊗[R] N) :
    TensorProduct.map (DistribSMul.toLinearMap R M g) LinearMap.id x = g • x := by
  induction x using TensorProduct.inductionOn with
  | tmul m n =>
    rw [TensorProduct.map_tmul, smul_tmul', DistribSMul.toLinearMap_apply, LinearMap.id_apply]
  | add x y hx hy => rw [map_add, hx, hy, TensorProduct.smul_add]

variable {R : Type*} [CommSemiring R] (S M : Type*) [Semiring S] [Algebra R S]
  [AddCommMonoid M] [Module R M]

/-- Multiply the first two factors of `S ⊗[R] (S ⊗[R] M)`, leaving the module factor fixed. -/
noncomputable def tensorProductMulLeft : S ⊗[R] (S ⊗[R] M) →ₗ[R] S ⊗[R] M :=
  (LinearMap.mul' R S).rTensor M ∘ₗ (TensorProduct.assoc R S S M).symm.toLinearMap

/-- Express multiplication of the first two factors using reassociation and tensoring. -/
theorem tensorProductMulLeft_def : tensorProductMulLeft (R := R) S M =
    (LinearMap.mul' R S).rTensor M ∘ₗ (TensorProduct.assoc R S S M).symm.toLinearMap :=
  (rfl)

@[simp]
theorem tensorProductMulLeft_tmul (s t : S) (m : M) :
    tensorProductMulLeft S M (s ⊗ₜ[R] (t ⊗ₜ[R] m)) = (s * t) ⊗ₜ[R] m := by
  simp [tensorProductMulLeft]

@[simp]
theorem tensorProductMulLeft_one_tmul (x : S ⊗[R] M) :
    tensorProductMulLeft S M (1 ⊗ₜ[R] x) = x := by
  induction x using TensorProduct.inductionOn with
  | tmul s m => simp
  | add x y hx hy => simp [tmul_add, hx, hy]

end TauCeti

namespace TensorProduct

variable {R M N P Q : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N]

/-- The tensor product of linear maps is subtractive in its left factor. -/
theorem map_sub_left [AddCommGroup P] [Module R P] [AddCommMonoid Q] [Module R Q]
    (f₁ f₂ : M →ₗ[R] P) (g : N →ₗ[R] Q) : map (f₁ - f₂) g = map f₁ g - map f₂ g := by
  simp only [← mapBilinear_apply, map_sub, LinearMap.sub_apply]

/-- `TensorProduct.map_sub_left`, applied to an element.  This form only uses subtraction in
`P ⊗[R] Q`, so it also applies where the linear endomorphisms of a tensor product have no
synthesizable subtraction, as for the tensor square of a direct sum. -/
theorem map_sub_left_apply [AddCommGroup P] [Module R P] [AddCommMonoid Q] [Module R Q]
    (f₁ f₂ : M →ₗ[R] P) (g : N →ₗ[R] Q) (z : M ⊗[R] N) :
    map (f₁ - f₂) g z = map f₁ g z - map f₂ g z := by
  rw [map_sub_left, LinearMap.sub_apply]

/-- The tensor product of linear maps is subtractive in its right factor.  The left target is an
additive group too, since Mathlib's negation on `P ⊗[R] Q` comes from the left factor. -/
theorem map_sub_right [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
    (f : M →ₗ[R] P) (g₁ g₂ : N →ₗ[R] Q) : map f (g₁ - g₂) = map f g₁ - map f g₂ := by
  simp only [← mapBilinear_apply, map_sub]

/-- `TensorProduct.map_sub_right`, applied to an element. -/
theorem map_sub_right_apply [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
    (f : M →ₗ[R] P) (g₁ g₂ : N →ₗ[R] Q) (z : M ⊗[R] N) :
    map f (g₁ - g₂) z = map f g₁ z - map f g₂ z := by
  rw [map_sub_right, LinearMap.sub_apply]

section Iterate

variable {σ : R →+* R}

/-- The iterates of the tensor product `Φ ⊗ Φ'` of two `σ`-semilinear endomorphisms act factorwise
on pure tensors. -/
@[simp]
theorem iterate_map_tmul (Φ : M →ₛₗ[σ] M) (Φ' : N →ₛₗ[σ] N) (n : ℕ) (x : M) (y : N) :
    (map Φ Φ')^[n] (x ⊗ₜ[R] y) = Φ^[n] x ⊗ₜ[R] Φ'^[n] y := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_tmul]

/-- **Tensor products of eigenvectors.** If `Φ ^ n x = α • x` and `Φ' ^ n y = β • y`, then
`(Φ ⊗ Φ') ^ n (x ⊗ y) = (α * β) • (x ⊗ y)`. -/
theorem iterate_map_tmul_eq_smul {Φ : M →ₛₗ[σ] M} {Φ' : N →ₛₗ[σ] N} {n : ℕ} {x : M} {y : N}
    {α β : R} (hx : Φ^[n] x = α • x) (hy : Φ'^[n] y = β • y) :
    (map Φ Φ')^[n] (x ⊗ₜ[R] y) = (α * β) • (x ⊗ₜ[R] y) := by
  rw [iterate_map_tmul, hx, hy, smul_tmul_smul]

end Iterate

end TensorProduct

namespace LinearMap

/-- Tensoring on the right commutes with finite sums of linear maps. -/
@[simp]
theorem rTensor_sum {R P Q M ι : Type*} [CommSemiring R] [AddCommMonoid P] [AddCommMonoid Q]
    [AddCommMonoid M] [Module R P] [Module R Q] [Module R M] (s : Finset ι)
    (f : ι → P →ₗ[R] Q) :
    (∑ j ∈ s, f j).rTensor M = ∑ j ∈ s, (f j).rTensor M := by
  simp only [← coe_rTensorHom, map_sum]

/-- Tensoring on the left commutes with finite sums of linear maps. -/
@[simp]
theorem lTensor_sum {R P Q M ι : Type*} [CommSemiring R] [AddCommMonoid P] [AddCommMonoid Q]
    [AddCommMonoid M] [Module R P] [Module R Q] [Module R M] (s : Finset ι)
    (f : ι → P →ₗ[R] Q) :
    (∑ j ∈ s, f j).lTensor M = ∑ j ∈ s, (f j).lTensor M := by
  simp only [← coe_lTensorHom, map_sum]

end LinearMap
