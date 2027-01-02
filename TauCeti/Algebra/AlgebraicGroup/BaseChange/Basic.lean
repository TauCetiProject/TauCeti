/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.FunctorOfPoints
public import Mathlib.RingTheory.HopfAlgebra.TensorProduct
public import TauCeti.RingTheory.TensorProduct.Maps
import TauCeti.Algebra.Algebra.Subalgebra.Adjoin

/-!
# Base change of bialgebra points

This file records that the usual algebraic base-change adjunction is compatible with the
convolution monoid structure on the functor of points of a bialgebra. For a bialgebra `A` over
`k`, a `k`-algebra `K`, and a commutative `K`-algebra `R`, the `R`-points of the base-changed
bialgebra `K ⊗[k] A` over `K` are the same as `k`-algebra maps `A →ₐ[k] R`, and this
identification is a monoid isomorphism for convolution. When `A` is a Hopf algebra, these are
the convolution groups of points.

This construction builds on Mathlib's tensor-product bialgebra instance, Mathlib's
tensor-product Hopf algebra antipode formula, and `AlgHom.liftEquiv`.

## Main definitions

* `TauCeti.AlgHom.baseChangePointsMulEquiv`: the convolution monoid isomorphism between
  `A →ₐ[k] R` and `K ⊗[k] A →ₐ[K] R`. When `A` is a Hopf algebra these are convolution
  groups, so this is automatically an isomorphism of groups.
* `TauCeti.AlgHom.exists_injective_baseChangePointsMulEquiv`: a ring which contains the coordinate
  ring `K ⊗[k] A` has a generic point, that is, one whose extension to `K ⊗[k] A` is injective.
* `TauCeti.AlgHom.pointsBaseChange`: base change of base-valued points,
  `WithConv (A →ₐ[k] k) →* WithConv (K ⊗[k] A →ₐ[K] K)`, as a convolution monoid homomorphism.
  It is injective if `k → K` is (`TauCeti.AlgHom.pointsBaseChange_injective`), and bijective if
  `k → K` is (`TauCeti.AlgHom.pointsBaseChange_bijective`).
* `TauCeti.AlgHom.pointsLTensor`: base change of arbitrary points,
  `WithConv (A →ₐ[k] T) →* WithConv (K ⊗[k] A →ₐ[K] K ⊗[k] T)`, `f ↦ K ⊗[k] f`, as a convolution
  monoid homomorphism.
* `TauCeti.AlgHom.baseChangePointsMulEquiv_inv_apply_tmul` and
  `TauCeti.AlgHom.baseChangePointsMulEquiv_symm_inv_apply`: pointwise formulas for
  convolution inverses of base-changed points.

## Main results

* `TauCeti.AlgHom.exists_finset_forall_baseChangePointsMulEquiv_apply_mem`: the value of a
  base-changed point at a fixed element is integral as soon as the values of the point on generators
  and finitely many scalars are.

## See also

The tensor-product bialgebra and Hopf-algebra structures and algebra base-change adjunction
used here are from Mathlib, respectively `Mathlib.RingTheory.Bialgebra.TensorProduct`,
`Mathlib.RingTheory.HopfAlgebra.TensorProduct`, and `AlgHom.liftEquiv`.
-/

public section

open _root_.Coalgebra HopfAlgebra TensorProduct WithConv

namespace TauCeti

namespace AlgHom

universe w

variable {k K A R : Type*} [CommSemiring k] [CommSemiring K] [Semiring A]
  [CommSemiring R] [Algebra k K] [_root_.Bialgebra k A] [Algebra K R] [Algebra k R]
  [IsScalarTower k K R]

private lemma liftEquiv_map_mul
    (f g : WithConv (A →ₐ[k] R)) :
    AlgHom.liftEquiv k K A R
      (WithConv.ofConv (f * g)) =
    WithConv.ofConv
      ((WithConv.toConv (AlgHom.liftEquiv k K A R f.ofConv) *
        WithConv.toConv (AlgHom.liftEquiv k K A R g.ofConv)) :
          WithConv (K ⊗[k] A →ₐ[K] R)) := by
  ext a
  suffices
      (Algebra.TensorProduct.lift f.ofConv g.ofConv (fun _ _ => .all _ _))
        (Coalgebra.comul (R := k) a) =
      (Algebra.TensorProduct.lift (AlgHom.liftEquiv k K A R f.ofConv)
        (AlgHom.liftEquiv k K A R g.ofConv) (fun _ _ => .all _ _))
        ((AlgebraTensorModule.tensorTensorTensorComm k K k K K K A A)
          (1 ⊗ₜ[K] 1 ⊗ₜ[k] Coalgebra.comul (R := k) a)) by
    simpa only [AlgHom.coe_comp, AlgHom.coe_restrictScalars', Function.comp_apply,
      Algebra.TensorProduct.includeRight_apply, AlgHom.liftEquiv_tmul, one_smul,
      AlgHom.convMul_apply, TensorProduct.comul_tmul, Bialgebra.comul_one,
      Algebra.TensorProduct.one_def] using this
  induction Coalgebra.comul (R := k) a with
  | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
  | tmul a₁ a₂ =>
      simp only [Algebra.TensorProduct.lift_tmul, AlgebraTensorModule.tensorTensorTensorComm_tmul,
        AlgHom.liftEquiv_tmul, Algebra.smul_def, map_one, one_mul]

/-- Base change of bialgebra points is a monoid isomorphism for the convolution product.

The forward direction sends `f : A →ₐ[k] R` to `s ⊗ a ↦ s • f a`; the inverse restricts a
`K`-algebra map `K ⊗[k] A →ₐ[K] R` along `a ↦ 1 ⊗ a`. -/
@[expose] noncomputable def baseChangePointsMulEquiv :
    WithConv (A →ₐ[k] R) ≃* WithConv (K ⊗[k] A →ₐ[K] R) :=
  { WithConv.congr (AlgHom.liftEquiv k K A R) with
  map_mul' f g := by
    apply WithConv.ext
    ext a
    simp [liftEquiv_map_mul] }

/-- The base-change convolution-monoid isomorphism sends `f` to `s ⊗ a ↦ s • f a`. -/
@[simp]
lemma baseChangePointsMulEquiv_apply_ofConv (f : WithConv (A →ₐ[k] R)) :
    (baseChangePointsMulEquiv (k := k) (K := K) (A := A) (R := R) f).ofConv =
      AlgHom.liftEquiv k K A R f.ofConv :=
  rfl

/-- The inverse base-change convolution-monoid isomorphism is restriction along
`A → K ⊗[k] A`. -/
@[simp]
lemma baseChangePointsMulEquiv_symm_ofConv (f : WithConv (K ⊗[k] A →ₐ[K] R)) :
    ((baseChangePointsMulEquiv (k := k) (K := K) (A := A) (R := R)).symm f).ofConv =
      (AlgHom.liftEquiv k K A R).symm f.ofConv :=
  rfl

/-- The base-change convolution-monoid isomorphism sends `f` to `s ⊗ a ↦ s • f a`. -/
@[simp]
lemma baseChangePointsMulEquiv_apply_tmul (f : WithConv (A →ₐ[k] R)) (s : K) (a : A) :
    baseChangePointsMulEquiv (k := k) (K := K) (A := A) (R := R) f (s ⊗ₜ[k] a) =
      s • f.ofConv a :=
  rfl

/-- The inverse of the base-change convolution-monoid isomorphism restricts along
`a ↦ 1 ⊗ a`. -/
@[simp]
lemma baseChangePointsMulEquiv_symm_apply (f : WithConv (K ⊗[k] A →ₐ[K] R)) (a : A) :
    ((baseChangePointsMulEquiv (k := k) (K := K) (A := A) (R := R)).symm f).ofConv a =
      f.ofConv (1 ⊗ₜ[k] a) :=
  rfl

/-- **Generic points.** If `R` contains the coordinate ring `K ⊗[k] A`, for instance as its fraction
field, there is a point of `A` with values in `R` whose extension to `K ⊗[k] A` is injective. -/
lemma exists_injective_baseChangePointsMulEquiv (k K A R : Type*) [CommSemiring k] [CommSemiring K]
    [CommSemiring A] [CommSemiring R] [Algebra k K] [_root_.Bialgebra k A] [Algebra K R]
    [Algebra k R] [IsScalarTower k K R] [Algebra (K ⊗[k] A) R] [IsScalarTower K (K ⊗[k] A) R]
    [FaithfulSMul (K ⊗[k] A) R] :
    ∃ g : WithConv (A →ₐ[k] R),
      Function.Injective (baseChangePointsMulEquiv (K := K) g).ofConv := by
  refine ⟨baseChangePointsMulEquiv.symm (toConv (IsScalarTower.toAlgHom K (K ⊗[k] A) R)), ?_⟩
  rw [MulEquiv.apply_symm_apply]
  exact FaithfulSMul.algebraMap_injective _ _

/-- Let `X` generate the `k`-algebra `A`, and let `y ∈ K ⊗[k] A`. There are finitely many elements
of `K` such that, for every point `f` of `Spec A` with values in a `K`-algebra `R`, the value at `y`
of the base change of `f` lies in every subsemiring of `R` which contains these elements and the
values of `f` on `X`. -/
theorem exists_finset_forall_baseChangePointsMulEquiv_apply_mem {X : Set A}
    (hX : Algebra.adjoin k X = ⊤) (y : K ⊗[k] A) :
    ∃ t : Finset K, ∀ (R : Type w) [CommSemiring R] [Algebra K R] [Algebra k R]
      [IsScalarTower k K R] (C : Subsemiring R), (∀ s ∈ t, algebraMap K R s ∈ C) →
        ∀ f : WithConv (A →ₐ[k] R), (∀ a ∈ X, f.ofConv a ∈ C) →
          (baseChangePointsMulEquiv f).ofConv y ∈ C := by
  have hy : y ∈ Algebra.adjoin K ((fun a : A ↦ (1 : K) ⊗ₜ[k] a) '' X) :=
    Algebra.TensorProduct.adjoin_one_tmul_image_eq_top (A := K) _ hX ▸ Algebra.mem_top
  obtain ⟨t, ht⟩ := Algebra.exists_finset_forall_mem_adjoin hy
  refine ⟨t, fun R _ _ _ _ C hC f hf ↦ ?_⟩
  -- The scalars with image in `C` form a subsemiring `O`, and `X` generates `y` over `O`.
  let O := C.comap (algebraMap K R)
  replace hy := ht O fun s hs ↦ ⟨⟨s, hC s hs⟩, rfl⟩
  clear ht
  induction hy using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨a, ha, rfl⟩ := hy
    simpa using hf a ha
  | algebraMap s =>
    rw [IsScalarTower.algebraMap_apply O K, AlgHom.commutes]
    -- The map from the subsemiring `O` to `K` is the inclusion by definition.
    exact Subsemiring.mem_comap.1 s.property
  | add y z _ _ hy hz => simpa only [map_add] using add_mem hy hz
  | mul y z _ _ hy hz => simpa only [map_mul] using mul_mem hy hz

end AlgHom

namespace AlgHom

variable {k K A R : Type*} [CommSemiring k] [CommSemiring K] [Semiring A]
  [CommSemiring R] [Algebra k K] [_root_.HopfAlgebra k A] [Algebra K R] [Algebra k R]
  [IsScalarTower k K R]

/-- Pointwise inverse formula after base change: on a pure tensor `s ⊗ a`, the convolution
inverse of a base-changed point has value `s • f (S a)`.

The `≃*` `AlgHom.baseChangePointsMulEquiv` is automatically a group isomorphism here, since
`A` is a Hopf algebra; this records the value of an inverse point on pure tensors. -/
lemma baseChangePointsMulEquiv_inv_apply_tmul (f : WithConv (A →ₐ[k] R)) (s : K) (a : A) :
    (baseChangePointsMulEquiv (k := k) (K := K) (A := A) (R := R) f)⁻¹ (s ⊗ₜ[k] a) =
      s • f.ofConv (antipode k a) := by
  rw [algHom_inv_apply]
  simp

/-- Pointwise inverse formula after restricting a base-changed point along `a ↦ 1 ⊗ a`:
the inverse of `(e.symm f)` has value `f (1 ⊗ S a)` at `a`. -/
lemma baseChangePointsMulEquiv_symm_inv_apply (f : WithConv (K ⊗[k] A →ₐ[K] R)) (a : A) :
    (((baseChangePointsMulEquiv (k := k) (K := K) (A := A) (R := R)).symm f)⁻¹).ofConv a =
      f.ofConv (1 ⊗ₜ[k] antipode k a) := by
  rw [algHom_inv_apply, baseChangePointsMulEquiv_symm_apply]

end AlgHom

namespace AlgHom

variable {k A : Type*} (K : Type*) [CommSemiring k] [CommSemiring K] [Semiring A] [Algebra k K]
  [_root_.Bialgebra k A]

/-- Base change of base-valued points along `k → K`: a point `f : A →ₐ[k] k` of a bialgebra gives
the point `s ⊗ a ↦ s * f a` of `K ⊗[k] A` over `K`. It is a monoid homomorphism for convolution,
the composite of `AlgHom.mapValue (Algebra.ofId k K)` with `AlgHom.baseChangePointsMulEquiv`. -/
noncomputable def pointsBaseChange : WithConv (A →ₐ[k] k) →* WithConv (K ⊗[k] A →ₐ[K] K) :=
  (baseChangePointsMulEquiv (k := k) (K := K) (A := A) (R := K)).toMonoidHom.comp
    (AlgHom.mapValue (Algebra.ofId k K))

/-- Base change of base-valued points is `AlgHom.mapValue (Algebra.ofId k K)` followed by the
base-change point equivalence. -/
lemma pointsBaseChange_def :
    pointsBaseChange (k := k) (A := A) K =
      (baseChangePointsMulEquiv (k := k) (K := K) (A := A) (R := K)).toMonoidHom.comp
        (AlgHom.mapValue (Algebra.ofId k K)) :=
  (rfl)

/-- The base change of a base-valued point `f` corresponds to the `K`-valued point `f` under the
base-change point equivalence. -/
lemma pointsBaseChange_apply (f : WithConv (A →ₐ[k] k)) :
    pointsBaseChange K f =
      baseChangePointsMulEquiv (R := K) (AlgHom.mapValue (Algebra.ofId k K) f) :=
  DFunLike.congr_fun (pointsBaseChange_def K) f

/-- The base change of a point `f` sends `s ⊗ a` to `s * f a`. -/
@[simp]
lemma pointsBaseChange_apply_tmul (f : WithConv (A →ₐ[k] k)) (s : K) (a : A) :
    pointsBaseChange K f (s ⊗ₜ[k] a) = s * algebraMap k K (f.ofConv a) := by
  simp [pointsBaseChange, smul_eq_mul]

/-- The base change of a point `f` is the base change `AlgHom.sectionBaseChange` of the section
`f` of `Spec A → Spec k`. -/
lemma ofConv_pointsBaseChange (f : WithConv (A →ₐ[k] k)) :
    (pointsBaseChange K f).ofConv = f.ofConv.sectionBaseChange K := by
  ext a
  simp

/-- Base change of base-valued points along an injective map `k → K` is injective. -/
lemma pointsBaseChange_injective [FaithfulSMul k K] :
    Function.Injective (pointsBaseChange (k := k) (A := A) K) := by
  rw [pointsBaseChange_def]
  exact (baseChangePointsMulEquiv (k := k) (K := K) (A := A) (R := K)).injective.comp
    (AlgHom.mapValue_injective (FaithfulSMul.algebraMap_injective k K))

/-- Along an injective map `k → K`, the base change of a point is trivial exactly when the point
is. -/
@[simp]
lemma pointsBaseChange_eq_one_iff [FaithfulSMul k K] {f : WithConv (A →ₐ[k] k)} :
    pointsBaseChange K f = 1 ↔ f = 1 :=
  map_eq_one_iff _ (pointsBaseChange_injective K)

/-- Base change of base-valued points along a bijective map `k → K` is bijective. -/
lemma pointsBaseChange_bijective (hK : Function.Bijective (algebraMap k K)) :
    Function.Bijective (pointsBaseChange (k := k) (A := A) K) := by
  let e : k ≃ₐ[k] K := AlgEquiv.ofBijective (Algebra.ofId k K) hK
  have h := (e.mapValueMulEquiv (H := A)).bijective
  rw [funext e.mapValueMulEquiv_apply, Subsingleton.elim (e : k →ₐ[k] K) (Algebra.ofId k K)] at h
  rw [pointsBaseChange_def]
  exact (baseChangePointsMulEquiv (k := k) (K := K) (A := A) (R := K)).bijective.comp h

variable {T : Type*} [CommSemiring T] [Algebra k T]

/-- Base change of points along `k → K`: a point `f : A →ₐ[k] T` of a bialgebra gives the point
`K ⊗[k] f : K ⊗[k] A →ₐ[K] K ⊗[k] T`, `s ⊗ a ↦ s ⊗ f a`, of the base change. It is a monoid
homomorphism for convolution, the composite of `AlgHom.mapValue` along `T → K ⊗[k] T` with
`AlgHom.baseChangePointsMulEquiv`. -/
noncomputable def pointsLTensor : WithConv (A →ₐ[k] T) →* WithConv (K ⊗[k] A →ₐ[K] K ⊗[k] T) :=
  (baseChangePointsMulEquiv (k := k) (K := K) (A := A) (R := K ⊗[k] T)).toMonoidHom.comp
    (AlgHom.mapValue Algebra.TensorProduct.includeRight)

/-- The base change of a point `f` is the algebra map `K ⊗[k] f`. -/
@[simp]
lemma ofConv_pointsLTensor (f : WithConv (A →ₐ[k] T)) :
    (pointsLTensor K f).ofConv = Algebra.TensorProduct.lTensor K f.ofConv := by
  ext a
  simp [pointsLTensor]

end AlgHom

end TauCeti
