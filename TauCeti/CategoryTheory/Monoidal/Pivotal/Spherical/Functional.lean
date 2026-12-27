/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Center.Decomposition
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Biproduct
public import TauCeti.CategoryTheory.Monoidal.Pivotal.ScalarTrace
public import TauCeti.CategoryTheory.Monoidal.Scalar.Center
public import TauCeti.CategoryTheory.Semisimple.Basic
public import TauCeti.RingTheory.Idempotents.Basis

/-!
# Spherical functionals on the endomorphisms of the unit

The traces of a pivotal category `C` take values in `End (𝟙_ C)`. A function `ψ` on `End (𝟙_ C)` is
*spherical* if `ψ (leftTrace f) = ψ (rightTrace f)` for every endomorphism `f` in `C`. In a
spherical category every function is spherical, and an injective function is spherical only if the
category is. When the unit is not simple the condition is weaker than sphericality: the left and
right dimensions of a simple object can be supported on two different summands of the unit, and
then they are not equal, but suitable functionals agree on them.

Let `C` be linear over a commutative semiring, with bilinear tensor product. Suppose that every
object is a finite biproduct of simple objects and that the endomorphisms of a simple object are
scalars. Then a linear map `ψ` is spherical exactly when `ψ (leftDim X) = ψ (rightDim X)` for every
simple object `X`. Suppose in addition that the scalars form a field and that `End (𝟙_ C)` has a
finite basis `b` of orthogonal idempotents, the projections to the simple summands of
the unit. For every simple object `X` there is one `i` with `X ⊗ b i = 𝟙 X` and one `j` with
`b j ⊗ X = 𝟙 X`, up to unitors. The left dimension of `X` is a multiple `l • b i` and the right
dimension is a multiple `r • b j`, and `ψ` is spherical exactly when `l • ψ (b i) = r • ψ (b j)` for
every simple object. In particular, a functional with equal nonzero weights `ψ (b i)` is spherical
exactly when `l = r` for every simple object.

## Main declarations

* `TauCeti.IsSphericalFunctional`: the condition `ψ (leftTrace f) = ψ (rightTrace f)`;
* `TauCeti.isSphericalFunctional_iff_sphericalCategory`: for injective `ψ` it is the condition that
  the category is spherical;
* `TauCeti.isSphericalFunctional_iff_map_leftDim_eq`: for linear `ψ`, reduction to the dimensions of
  simple objects, if every object is a finite biproduct of simple objects and these have scalar
  endomorphisms;
* `TauCeti.leftTrace_comp_of_isIdentityOn`, `TauCeti.comp_rightTrace_of_isIdentityOn`: the left
  trace is supported where the unit acts on the right, the right trace where it acts on the left;
* `TauCeti.isSphericalFunctional_iff_repr_smul_eq`: under the same conditions over a field, the
  equations for the weights `ψ (b i)` at a finite basis `b` of orthogonal idempotents;
* `TauCeti.isSphericalFunctional_iff_repr_eq_of_forall_eq`: the case of equal nonzero
  weights of a linear functional.

## References

* D. Penneys, *Unitary dual functors for unitary multitensor categories*, Higher Structures 4
  (2020), no. 2, 22–56, [arXiv:1808.00323](https://arxiv.org/abs/1808.00323). Numbers refer to the
  arXiv version. Definition 5.5 is the notion of a spherical state, Step 1 of the proof of Theorem D
  in §5.3 has the equations for the weights, and Remark 5.6 treats equal weights.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module

universe w v u

namespace TauCeti

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [PivotalCategory C]

/-- A function `ψ` on the endomorphisms of the unit of a pivotal category is *spherical* if it takes
the same value on the left and the right trace of every endomorphism. -/
def IsSphericalFunctional {M : Type*} (ψ : End (𝟙_ C) → M) : Prop :=
  ∀ ⦃X : C⦄ (f : X ⟶ X), ψ (End.of (leftTrace f)) = ψ (End.of (rightTrace f))

section Basic

variable {M N : Type*} {ψ : End (𝟙_ C) → M}

/-- The defining condition of a spherical function. -/
theorem isSphericalFunctional_iff : IsSphericalFunctional ψ ↔
    ∀ ⦃X : C⦄ (f : X ⟶ X), ψ (End.of (leftTrace f)) = ψ (End.of (rightTrace f)) :=
  Iff.rfl

/-- A spherical function takes the same value on the two traces of an endomorphism. -/
theorem IsSphericalFunctional.map_leftTrace_eq (hψ : IsSphericalFunctional ψ) {X : C}
    (f : X ⟶ X) : ψ (End.of (leftTrace f)) = ψ (End.of (rightTrace f)) :=
  isSphericalFunctional_iff.mp hψ f

/-- A spherical function takes the same value on the two dimensions of an object. -/
theorem IsSphericalFunctional.map_leftDim_eq (hψ : IsSphericalFunctional ψ) (X : C) :
    ψ (End.of (leftDim X)) = ψ (End.of (rightDim X)) := by
  rw [← leftTrace_id, ← rightTrace_id, hψ.map_leftTrace_eq]

/-- A function of the values of a spherical function is spherical. -/
theorem IsSphericalFunctional.comp (hψ : IsSphericalFunctional ψ) (g : M → N) :
    IsSphericalFunctional (g ∘ ψ) :=
  isSphericalFunctional_iff.mpr fun _ f ↦ congrArg g (hψ.map_leftTrace_eq f)

variable (ψ) in
/-- In a spherical category every function on the endomorphisms of the unit is spherical. -/
theorem isSphericalFunctional_of_sphericalCategory [SphericalCategory C] :
    IsSphericalFunctional ψ :=
  isSphericalFunctional_iff.mpr fun _ f ↦ by
    rw [SphericalCategory.leftTrace_eq_rightTrace f]

/-- An injective function on the endomorphisms of the unit is spherical exactly when the category
is spherical. -/
theorem isSphericalFunctional_iff_sphericalCategory (hψ : Function.Injective ψ) :
    IsSphericalFunctional ψ ↔ SphericalCategory C :=
  ⟨fun h ↦ ⟨fun f ↦ congrArg End.asHom (hψ (h.map_leftTrace_eq f))⟩,
    fun _ ↦ isSphericalFunctional_of_sphericalCategory ψ⟩

end Basic

variable [Preadditive C] [MonoidalPreadditive C]

section Semisimple

variable {R M : Type*} [CommSemiring R] [Linear R C] [MonoidalLinear R C] [AddCommMonoid M]
  [Module R M]

/-- Let `C` be a pivotal category which is linear over a commutative semiring `R`, with `R`-bilinear
tensor product. Suppose that every object is a finite biproduct of simple objects, and that the
endomorphisms of every simple object are scalars. Then an `R`-linear map on the endomorphisms of the
unit is spherical exactly when it takes the same value on the left and the right dimension of every
simple object. -/
theorem isSphericalFunctional_iff_map_leftDim_eq (hC : ∀ X : C, IsSemisimpleObject X)
    (hS : ∀ (X : C) [Simple X], Function.Surjective (algebraMap R (End X)))
    (ψ : End (𝟙_ C) →ₗ[R] M) :
    IsSphericalFunctional ψ ↔
      ∀ (X : C) [Simple X], ψ (End.of (leftDim X)) = ψ (End.of (rightDim X)) := by
  refine ⟨fun h X _ ↦ h.map_leftDim_eq X, fun h ↦ isSphericalFunctional_iff.mpr fun X f ↦ ?_⟩
  obtain ⟨ι, _, g, _, _, ⟨e⟩⟩ := IsSemisimpleObject.iff_exists_biproduct_simples.mp (hC X)
  -- Conjugate `f` to an endomorphism of `⨁ g` and compare the traces of its diagonal components,
  -- which are endomorphisms of simple objects.
  rw [← leftTrace_conj e, ← rightTrace_conj e, leftTrace_biproduct, rightTrace_biproduct]
  have hsum (g' : ι → (𝟙_ C ⟶ 𝟙_ C)) : ψ (End.of (∑ i, g' i)) = ∑ i, ψ (End.of (g' i)) := by
    rw [← map_sum]
    congr 1
    ext
    simp
  rw [hsum, hsum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  obtain ⟨r, hr⟩ := hS (g i) (End.of (biproduct.ι g i ≫ (e.inv ≫ f ≫ e.hom) ≫ biproduct.π g i))
  rw [leftTrace_eq_smul_leftDim_of_algebraMap_eq hr,
    rightTrace_eq_smul_rightDim_of_algebraMap_eq hr]
  simp [h]

end Semisimple

/-! ### The supports of the traces -/

section Support

variable {a : End (𝟙_ C)} {X : C}

/-- If the scalar `a` acts on `X` from the right as the identity, then the left trace of every
endomorphism of `X` is supported on `a`. -/
@[reassoc]
theorem leftTrace_comp_of_isIdentityOn (ha : (scalarRightRingHom C a).isIdentityOn X)
    (f : X ⟶ X) : leftTrace f ≫ a.asHom = leftTrace f := by
  rw [CatCenter.isIdentityOn_iff, End.scalarRightRingHom_app] at ha
  rw [← leftTrace_comp_whiskerLeft_scalar, ha, Category.comp_id]

/-- If the scalar `a` acts on `X` from the left as the identity, then the right trace of every
endomorphism of `X` is supported on `a`. -/
@[reassoc]
theorem comp_rightTrace_of_isIdentityOn (ha : (scalarLeftRingHom C a).isIdentityOn X)
    (f : X ⟶ X) : a.asHom ≫ rightTrace f = rightTrace f := by
  rw [CatCenter.isIdentityOn_iff, End.scalarLeftRingHom_app] at ha
  rw [← rightTrace_scalar_whiskerRight_comp, reassoc_of% ha]

end Support

/-! ### Weights of the summands of the unit -/

section Coefficients

variable {R M ι : Type*} [CommSemiring R] [Linear R C] [AddCommMonoid M] [Module R M]
  {b : Basis ι R (End (𝟙_ C))}

/-- If a member `b i` of a basis of orthogonal idempotents of `End (𝟙_ C)` acts on `X` from the
right as the identity, then the left trace of every endomorphism of `X` is the multiple of `b i` by
its coordinate at `i`. -/
theorem leftTrace_eq_repr_smul (hb : OrthogonalIdempotents b) {X : C} {i : ι}
    (hi : (scalarRightRingHom C (b i)).isIdentityOn X) (f : X ⟶ X) :
    End.of (leftTrace f) = b.repr (End.of (leftTrace f)) i • b i := by
  rw [← hb.basis_mul]
  ext
  simp [leftTrace_comp_of_isIdentityOn hi]

/-- If a member `b j` of a basis of orthogonal idempotents of `End (𝟙_ C)` acts on `X` from the
left as the identity, then the right trace of every endomorphism of `X` is the multiple of `b j` by
its coordinate at `j`. -/
theorem rightTrace_eq_repr_smul (hb : OrthogonalIdempotents b) {X : C} {j : ι}
    (hj : (scalarLeftRingHom C (b j)).isIdentityOn X) (f : X ⟶ X) :
    End.of (rightTrace f) = b.repr (End.of (rightTrace f)) j • b j := by
  rw [← hb.mul_basis]
  ext
  simp [comp_rightTrace_of_isIdentityOn hj]

/-- Let `b` be a basis of `End (𝟙_ C)` of orthogonal idempotents, and let `X` be an object on which
`b i` acts as the identity from the right and `b j` from the left. Then a linear map `ψ` on
`End (𝟙_ C)` takes the same value on the two dimensions of `X` exactly when the coefficient of the
left dimension at `b i` times `ψ (b i)` equals the coefficient of the right dimension at `b j` times
`ψ (b j)`. -/
theorem map_leftDim_eq_iff_repr_smul_eq (hb : OrthogonalIdempotents b) {X : C} {i j : ι}
    (hi : (scalarRightRingHom C (b i)).isIdentityOn X)
    (hj : (scalarLeftRingHom C (b j)).isIdentityOn X) (ψ : End (𝟙_ C) →ₗ[R] M) :
    ψ (End.of (leftDim X)) = ψ (End.of (rightDim X)) ↔
      b.repr (End.of (leftDim X)) i • ψ (b i) = b.repr (End.of (rightDim X)) j • ψ (b j) := by
  rw [← map_smul ψ, ← map_smul ψ, ← leftTrace_id, ← rightTrace_id,
    ← leftTrace_eq_repr_smul hb hi, ← rightTrace_eq_repr_smul hb hj]

end Coefficients

section Weights

variable {k M ι : Type*} [Field k] [Linear k C] [MonoidalLinear k C] [AddCommMonoid M] [Module k M]
  [Finite ι] {b : Basis ι k (End (𝟙_ C))}

/-- **The trace compatibility equations for the weights of the summands of the unit.** Let `C` be a
pivotal category which is linear over a field `k`, with `k`-bilinear tensor product. Suppose that
every object is a finite biproduct of simple objects, that the endomorphisms of every simple object
are scalars, and that `b` is a finite basis of `End (𝟙_ C)` of orthogonal idempotents. Then a
`k`-linear map `ψ` on `End (𝟙_ C)` is spherical exactly when, for every simple object `X`, on which
`b i` acts as the identity from the right and `b j` from the left, the coefficient of the left
dimension of `X` times `ψ (b i)` equals the coefficient of the right dimension times `ψ (b j)`.
There is exactly one such `i` and one such `j`, by
`CategoryTheory.CatCenter.existsUnique_isIdentityOn`. -/
theorem isSphericalFunctional_iff_repr_smul_eq (hC : ∀ X : C, IsSemisimpleObject X)
    (hS : ∀ (X : C) [Simple X], Function.Surjective (algebraMap k (End X)))
    (hb : OrthogonalIdempotents b) (ψ : End (𝟙_ C) →ₗ[k] M) :
    IsSphericalFunctional ψ ↔ ∀ (X : C) [Simple X] (i j : ι),
      (scalarRightRingHom C (b i)).isIdentityOn X → (scalarLeftRingHom C (b j)).isIdentityOn X →
        b.repr (End.of (leftDim X)) i • ψ (b i) = b.repr (End.of (rightDim X)) j • ψ (b j) := by
  rw [isSphericalFunctional_iff_map_leftDim_eq hC hS]
  refine forall₂_congr fun X _ ↦ ⟨fun h i j hi hj ↦
    (map_leftDim_eq_iff_repr_smul_eq hb hi hj ψ).mp h, fun h ↦ ?_⟩
  have := Fintype.ofFinite ι
  have hp (p : X ⟶ X) (hp : p ≫ p = p) := End.idempotent_eq_zero_or_id_of_surjective (hS X) hp
  obtain ⟨i, hi, -⟩ := CatCenter.existsUnique_isIdentityOn
    (hb.completeOrthogonalIdempotents_basis.map (scalarRightRingHom C)) (Simple.not_isZero X) hp
  obtain ⟨j, hj, -⟩ := CatCenter.existsUnique_isIdentityOn
    (hb.completeOrthogonalIdempotents_basis.map (scalarLeftRingHom C)) (Simple.not_isZero X) hp
  exact (map_leftDim_eq_iff_repr_smul_eq hb hi hj ψ).mpr (h i j hi hj)

/-- **Equal weights.** In the situation of `TauCeti.isSphericalFunctional_iff_repr_smul_eq`, a
`k`-linear functional with equal nonzero values at the members of `b` is spherical exactly when
the scalar coefficients of the left and the right dimension of every simple object agree. The two
dimensions themselves can be multiples of different summands of the unit. -/
theorem isSphericalFunctional_iff_repr_eq_of_forall_eq (hC : ∀ X : C, IsSemisimpleObject X)
    (hS : ∀ (X : C) [Simple X], Function.Surjective (algebraMap k (End X)))
    (hb : OrthogonalIdempotents b) (ψ : End (𝟙_ C) →ₗ[k] k) {w : k} (hw : w ≠ 0)
    (hψ : ∀ i, ψ (b i) = w) :
    IsSphericalFunctional ψ ↔ ∀ (X : C) [Simple X] (i j : ι),
      (scalarRightRingHom C (b i)).isIdentityOn X → (scalarLeftRingHom C (b j)).isIdentityOn X →
        b.repr (End.of (leftDim X)) i = b.repr (End.of (rightDim X)) j := by
  simp [isSphericalFunctional_iff_repr_smul_eq hC hS hb, hψ, hw]

end Weights

end TauCeti
