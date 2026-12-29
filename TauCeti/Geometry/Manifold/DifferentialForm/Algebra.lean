/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.DirectSum.Ring
public import TauCeti.Algebra.DirectSum.Shift
public import TauCeti.Geometry.Manifold.DifferentialForm.MapCoeff
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic
public import Mathlib.Algebra.DirectSum.Algebra
import TauCeti.Geometry.Manifold.ContMDiffMap.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Assoc

/-!
# The graded algebra of smooth forms

Let `R` be a normed real algebra, such as `ℝ`, `ℂ` or a matrix algebra. The smooth forms on `M`
with values in `R` are a graded ring under the wedge product, whose unit is the constant function
`1`, so that `⨁ k, Ωᵏ(M, R)` is a ring. If `R` is an algebra over a commutative semiring `S` which
acts by continuous real-linear maps, it is an `S`-algebra, a scalar acting as a constant function.
If `R` is commutative, forms of degrees `k` and `l` commute up to the sign `(-1) ^ (k * l)`.
Pullback along a smooth map is a homomorphism of these algebras, and is functorial.

The two sides of a graded identity, such as associativity, are forms of the degrees `k + l + m` and
`k + (l + m)`, which are equal only propositionally. They are compared in the graded monoid
`GradedMonoid fun k ↦ SmoothForm I M R k`.

## Main definitions

* `TauCeti.SmoothForm.instGRing`: the graded ring of smooth forms with values in a normed algebra.
* `TauCeti.SmoothForm.instGAlgebra`: its graded algebra structure.
* `TauCeti.SmoothForm.mpullbackAlgHom`: pullback along a smooth map, as an algebra homomorphism.

## Main results

* `TauCeti.SmoothForm.of_mul_of`: the product of homogeneous elements is the wedge product.
* `TauCeti.SmoothForm.of_mul_of_comm`: graded commutativity.
* `TauCeti.SmoothForm.mpullbackAlgHom_id` and `TauCeti.SmoothForm.mpullbackAlgHom_comp`: pullback is
  functorial.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Chapter 14.
-/

public section

noncomputable section

open scoped ContDiff Manifold DirectSum

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

namespace SmoothForm

section Transport

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k l : ℕ}

/-- Transporting a smooth form along an equality of degrees does not change it as an element of
the graded monoid. -/
theorem gradedMonoid_mk_cast (h : k = l) (φ : SmoothForm I M F k) :
    GradedMonoid.mk (A := fun n ↦ SmoothForm I M F n) l
      (LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm I M F n) h φ) = GradedMonoid.mk k φ := by
  subst h
  -- The transport along `rfl` is the identity.
  rfl

/-- Two smooth forms of equal degrees are equal in the graded monoid if they have the same values
on tangent vectors, after reindexing the vectors along the equality of degrees. -/
theorem gradedMonoid_mk_eq_of_apply_eq (h : k = l) {φ : SmoothForm I M F k}
    {ψ : SmoothForm I M F l}
    (hφ : ∀ x (v : Fin k → TangentSpace I x), φ.val x v = ψ.val x (v ∘ Fin.cast h.symm)) :
    GradedMonoid.mk (A := fun n ↦ SmoothForm I M F n) k φ = GradedMonoid.mk l ψ := by
  subst h
  exact congrArg _ (SmoothBundleForm.ext hφ)

end Transport

/-! ### The graded ring -/

section Ring

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] {k l m : ℕ}

/-- Wedging with a constant function `c` on the left multiplies the values of a form by `c`. -/
theorem gradedMonoid_mk_const_wedgeWith_mul (c : R) (φ : SmoothForm I M R k) :
    GradedMonoid.mk (A := fun n ↦ SmoothForm I M R n) (0 + k)
        (wedgeWith (ContinuousLinearMap.mul ℝ R) (ofFunction (ContMDiffMap.const c)) φ) =
      GradedMonoid.mk k (mapCoeff (ContinuousLinearMap.mul ℝ R c) φ) :=
  gradedMonoid_mk_eq_of_apply_eq (zero_add k) fun x v ↦ by
    rw [coe_wedgeWith, RoughForm.wedgeWith_apply_zero_left, coe_mapCoeff, RoughForm.mapCoeff_apply,
      coe_ofFunction, RoughForm.ofFunction_apply, ContMDiffMap.const_apply]

/-- Wedging with a constant function `c` on the right multiplies the values of a form by `c`. -/
theorem wedgeWith_mul_const (φ : SmoothForm I M R k) (c : R) :
    wedgeWith (ContinuousLinearMap.mul ℝ R) φ (ofFunction (ContMDiffMap.const c)) =
      mapCoeff ((ContinuousLinearMap.mul ℝ R).flip c) φ :=
  SmoothBundleForm.ext fun x v ↦ by
    simp [wedgeWith_apply_zero_right, RoughForm.ofFunction_apply, ContMDiffMap.const_apply]

/-- The wedge product of forms with values in a normed algebra is associative. -/
theorem gradedMonoid_mk_wedgeWith_mul_assoc (φ : SmoothForm I M R k) (ψ : SmoothForm I M R l)
    (χ : SmoothForm I M R m) :
    GradedMonoid.mk (A := fun n ↦ SmoothForm I M R n) (k + l + m)
        (wedgeWith (ContinuousLinearMap.mul ℝ R) (wedgeWith (ContinuousLinearMap.mul ℝ R) φ ψ) χ) =
      GradedMonoid.mk (k + (l + m))
        (wedgeWith (ContinuousLinearMap.mul ℝ R) φ
          (wedgeWith (ContinuousLinearMap.mul ℝ R) ψ χ)) :=
  gradedMonoid_mk_eq_of_apply_eq (add_assoc k l m) fun x v ↦
    wedgeWith_assoc_apply _ _ _ _ mul_assoc φ ψ χ x v

/-- The smooth forms with values in a normed algebra are a graded ring under the wedge product,
with the constant function `1` as unit. -/
instance instGRing : DirectSum.GRing (fun k ↦ SmoothForm I M R k) :=
  TauCeti.DirectSum.gRingOfMul
    (fun _ _ ↦ LinearMap.toAddMonoidHom'.comp
      (wedgeWith (ContinuousLinearMap.mul ℝ R)).toAddMonoidHom)
    (ofFunction (ContMDiffMap.const 1))
    (fun φ ↦ (gradedMonoid_mk_const_wedgeWith_mul 1 φ).trans (congrArg _ (by ext; simp)))
    (fun φ ↦ congrArg _ ((wedgeWith_mul_const φ 1).trans (by ext; simp)))
    gradedMonoid_mk_wedgeWith_mul_assoc

/-- The graded multiplication of smooth forms is the wedge product. -/
@[simp]
theorem gMul_mul (φ : SmoothForm I M R k) (ψ : SmoothForm I M R l) :
    GradedMonoid.GMul.mul (A := fun k ↦ SmoothForm I M R k) φ ψ =
      wedgeWith (ContinuousLinearMap.mul ℝ R) φ ψ :=
  (rfl)

/-- The unit of the graded ring of smooth forms is the constant function `1`. -/
@[simp]
theorem gOne_one :
    GradedMonoid.GOne.one (A := fun k ↦ SmoothForm I M R k) = ofFunction (ContMDiffMap.const 1) :=
  (rfl)

/-- The product of two homogeneous elements is their wedge product. -/
theorem of_mul_of (φ : SmoothForm I M R k) (ψ : SmoothForm I M R l) :
    DirectSum.of (fun k ↦ SmoothForm I M R k) k φ * DirectSum.of _ l ψ =
      DirectSum.of (fun k ↦ SmoothForm I M R k) (k + l)
        (wedgeWith (ContinuousLinearMap.mul ℝ R) φ ψ) := by
  rw [DirectSum.of_mul_of, gMul_mul]

variable {S : Type*} [CommSemiring S] [Algebra S R] [ContinuousConstSMul S R] [SMulCommClass ℝ S R]

/-- Scalars act on the graded algebra of smooth forms through the constant functions. -/
instance instGAlgebra : DirectSum.GAlgebra S (fun k ↦ SmoothForm I M R k) where
  toFun :=
    { toFun r := ofFunction (ContMDiffMap.const (algebraMap S R r))
      map_zero' := by ext; simp [RoughForm.ofFunction_apply, ContMDiffMap.const_apply]
      map_add' r s := by ext; simp [RoughForm.ofFunction_apply, ContMDiffMap.const_apply] }
  map_one := by simp
  map_mul r s := by
    refine Eq.trans (congrArg (GradedMonoid.mk 0) ?_)
      (gradedMonoid_mk_const_wedgeWith_mul (algebraMap S R r) _).symm
    ext
    simp [RoughForm.ofFunction_apply, ContMDiffMap.const_apply]
  commutes r a := by
    refine (gradedMonoid_mk_const_wedgeWith_mul _ a.2).trans (congrArg _ (Eq.symm ?_))
    refine (wedgeWith_mul_const _ _).trans ?_
    ext
    simp [Algebra.commutes]
  smul_def r a := by
    refine Eq.trans (congrArg (GradedMonoid.mk a.1) (?_ : r • a.2 = _))
      (gradedMonoid_mk_const_wedgeWith_mul (algebraMap S R r) a.2).symm
    ext
    simp [Algebra.smul_def]

/-- The scalar homomorphism of the graded algebra of smooth forms sends `r` to the constant
function `r`. -/
@[simp]
theorem gAlgebra_toFun (r : S) :
    DirectSum.GAlgebra.toFun (A := fun k ↦ SmoothForm I M R k) r =
      ofFunction (ContMDiffMap.const (algebraMap S R r)) :=
  (rfl)

/-! Instance resolution does not find the two compatibilities below from the algebra structure of
the direct sum, so they are restated. -/

/-- Scalars associate with the product of smooth forms. -/
instance instIsScalarTowerDirectSum :
    IsScalarTower S (⨁ k, SmoothForm I M R k) (⨁ k, SmoothForm I M R k) :=
  IsScalarTower.right (R := S) (A := ⨁ k, SmoothForm I M R k)

/-- Scalars commute with the product of smooth forms. -/
instance instSMulCommClassDirectSum :
    SMulCommClass S (⨁ k, SmoothForm I M R k) (⨁ k, SmoothForm I M R k) :=
  Algebra.to_smulCommClass (R := S) (A := ⨁ k, SmoothForm I M R k)

end Ring

/-- **Graded commutativity.** Forms of degrees `k` and `l` with values in a commutative normed
algebra commute up to the sign `(-1) ^ (k * l)`. -/
theorem of_mul_of_comm {R : Type*} [NormedCommRing R] [NormedAlgebra ℝ R] {k l : ℕ}
    (φ : SmoothForm I M R k) (ψ : SmoothForm I M R l) :
    DirectSum.of (fun k ↦ SmoothForm I M R k) k φ * DirectSum.of _ l ψ =
      (-1 : ℝ) ^ (k * l) •
        (DirectSum.of (fun k ↦ SmoothForm I M R k) l ψ * DirectSum.of _ k φ) := by
  rw [of_mul_of, of_mul_of, ← DirectSum.of_smul]
  exact DirectSum.of_eq_of_gradedMonoid_eq <| gradedMonoid_mk_eq_of_apply_eq (add_comm k l)
    fun x v ↦ wedgeWith_comm _ mul_comm φ ψ x v

/-! ### Pullback -/

section Pullback

variable {R S : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CommSemiring S] [Algebra S R]
  [ContinuousConstSMul S R] [SMulCommClass ℝ S R]
  {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']
  {E'' H'' M'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} [TopologicalSpace M''] [ChartedSpace H'' M'']
  [IsManifold I'' 1 M'']

variable (R S) in
/-- Pullback along a smooth map, as a homomorphism of the algebras of smooth forms of all
degrees. -/
def mpullbackAlgHom (f : M → M') (hf : ContMDiff I I' ∞ f) :
    (⨁ k, SmoothForm I' M' R k) →ₐ[S] ⨁ k, SmoothForm I M R k :=
  AlgHom.ofLinearMap
    (DirectSum.lmap fun _ ↦
      { toFun := mpullback f hf, map_add' := map_add _, map_smul' := mpullback_smul f hf })
    (by
      rw [DirectSum.one_def, DirectSum.one_def, ← DirectSum.lof_eq_of S, ← DirectSum.lof_eq_of S,
        DirectSum.lmap_lof]
      congr 1
      ext
      simp [RoughForm.ofFunction_apply])
    (TauCeti.DirectSum.map_mul_of_forall_gMul
      (fun _ ↦ (mpullback f hf).toAddMonoidHom) (mpullback_wedgeWith _ f hf))

/-- The pullback of a homogeneous element is the pullback of the form. -/
@[simp]
theorem mpullbackAlgHom_of (f : M → M') (hf : ContMDiff I I' ∞ f) {k : ℕ}
    (φ : SmoothForm I' M' R k) :
    mpullbackAlgHom R S f hf (DirectSum.of _ k φ) = DirectSum.of _ k (mpullback f hf φ) :=
  -- `DirectSum.lof S ℕ _ k` is `DirectSum.of _ k` by definition (`DirectSum.lof_eq_of`).
  DirectSum.lmap_lof (R := S) _ _ _

/-- The degree-`k` component of the pullback is the pullback of the degree-`k` component. -/
@[simp]
theorem mpullbackAlgHom_apply (f : M → M') (hf : ContMDiff I I' ∞ f)
    (x : ⨁ k, SmoothForm I' M' R k) (k : ℕ) :
    mpullbackAlgHom R S f hf x k = mpullback f hf (x k) :=
  (rfl)

/-- Pullback commutes with maps `g` and `g'` of degree `s` on the forms of all degrees if it
commutes with them on the forms of each degree. -/
theorem mpullbackAlgHom_shiftLinearMap (f : M → M') (hf : ContMDiff I I' ∞ f) (s : ℕ)
    {g : ∀ k, SmoothForm I' M' R k →ₗ[S] SmoothForm I' M' R (k + s)}
    {g' : ∀ k, SmoothForm I M R k →ₗ[S] SmoothForm I M R (k + s)}
    (h : ∀ k φ, mpullback f hf (g k φ) = g' k (mpullback f hf φ))
    (x : ⨁ k, SmoothForm I' M' R k) :
    mpullbackAlgHom R S f hf (DirectSum.shiftLinearMap s g x) =
      DirectSum.shiftLinearMap s g' (mpullbackAlgHom R S f hf x) := by
  simp only [mpullbackAlgHom]
  exact DirectSum.lmap_shiftLinearMap s h x

/-- Pullback along the identity is the identity. -/
@[simp]
theorem mpullbackAlgHom_id :
    mpullbackAlgHom R S (id : M → M) contMDiff_id = AlgHom.id S (⨁ k, SmoothForm I M R k) :=
  AlgHom.ext fun x ↦ DFinsupp.ext fun k ↦ by simp

/-- Pullback along a composition is the composition of the pullbacks. -/
theorem mpullbackAlgHom_comp (f : M → M') (g : M' → M'') (hf : ContMDiff I I' ∞ f)
    (hg : ContMDiff I' I'' ∞ g) :
    mpullbackAlgHom R S (g ∘ f) (hg.comp hf) =
      (mpullbackAlgHom R S f hf).comp (mpullbackAlgHom R S g hg) :=
  AlgHom.ext fun x ↦ DFinsupp.ext fun k ↦ by simp [mpullback_mpullback]

end Pullback

end SmoothForm

end TauCeti
