/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HopfAlgebra.Convolution
public import TauCeti.Algebra.Coalgebra.GroupLike.ScalarAut
import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension

/-!
# Semilinear automorphisms of bialgebras

Let `K` be a commutative semiring, `σ` a ring automorphism of `K`, and `H` a bialgebra over `K`.
A **`σ`-semilinear automorphism** of `H` is a ring automorphism `φ` of `H` with
`φ (c • x) = σ c • φ x` which is compatible with the counit and the comultiplication. If `H` is the
coordinate Hopf algebra of an affine group scheme over a Galois extension `K / k`, these are the
semilinear automorphisms of the group scheme by which an element of `Gal(K / k)` acts in the theory
of Galois descent and of Galois gerbs.

Semilinear automorphisms compose over the multiplication of the scalar automorphisms. A
`σ`-semilinear `φ` induces the automorphism `x ↦ σ ∘ x ∘ φ⁻¹` of the convolution monoid of
`K`-points `H →ₐ[K] K` (a group when `H` is a commutative Hopf algebra), and this is
multiplicative in `φ`.

No compatibility with the antipode is required in the definition, because it is automatic:
the antipode is the convolution inverse of the identity (`TauCeti.SemilinearAut.antipode_apply`).

## Main declarations

* `TauCeti.SemilinearAut H σ`: the `σ`-semilinear automorphisms of the bialgebra `H`.
* `TauCeti.SemilinearAut.refl`, `TauCeti.SemilinearAut.comp` and `TauCeti.SemilinearAut.symm`:
  the identity over `1`, the composite over `σ * τ` and the inverse over `σ⁻¹`. The group laws hold
  up to `TauCeti.SemilinearAut.cast`, which replaces the scalar automorphism by an equal one.
* `TauCeti.SemilinearAut.linear_iff`: a `σ`-semilinear automorphism is `K`-linear exactly when
  `σ = 1`.
* `TauCeti.SemilinearAut.equivBialgEquiv`: the semilinear automorphisms over `1` are the bialgebra
  automorphisms of `H`.
* `TauCeti.SemilinearAut.standard`: the action of a `k`-algebra automorphism `σ` of `K` on the
  scalar factor of `K ⊗[k] B`.
* `TauCeti.SemilinearAut.toPointsAut`: the automorphism of the points `H →ₐ[K] K`.

## References

* M. Kisin, *Mod p points on Shimura varieties of abelian type*, J. Amer. Math. Soc. 30 (2017),
  Section 3.1.1.
* J. S. Milne, *Algebraic Groups*, Cambridge University Press, 2017, A.64.
-/

public section

open Coalgebra WithConv
open scoped TensorProduct

namespace TauCeti

-- A semilinear equivalence over a scalar automorphism needs its inverse pair. Mathlib does not
-- register this pair globally.
attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {K : Type*} [CommSemiring K]

-- Mathlib registers no `RingHomCompTriple` instance for products in `RingAut K`. These two give
-- the composite of semilinear equivalences over `σ` and `τ` and of their inverses. Their priority
-- is low, so that `RingHomInvPair.triples` gives the composite of `σ` and `σ.symm`.
local instance (priority := low) (σ τ : K ≃+* K) :
    RingHomCompTriple (τ : K →+* K) (σ : K →+* K) ((σ * τ : K ≃+* K) : K →+* K) :=
  ⟨rfl⟩

local instance (priority := low) (σ τ : K ≃+* K) :
    RingHomCompTriple (σ.symm : K →+* K) (τ.symm : K →+* K) ((σ * τ).symm : K →+* K) :=
  ⟨rfl⟩

/-- A `σ`-semilinear automorphism of the bialgebra `H` over `K`: a ring automorphism of `H` that is
semilinear for the scalar automorphism `σ` and commutes with the counit and the
comultiplication. -/
structure SemilinearAut (H : Type*) [Semiring H] [Algebra K H] [CoalgebraStruct K H]
    (σ : K ≃+* K) extends H ≃ₛₗ[(σ : K →+* K)] H, H ≃* H where
  /-- The counit is carried to its image under `σ`. Use `SemilinearAut.counit_apply`. -/
  counit_apply' (x : H) : counit (R := K) (toFun x) = σ (counit x)
  /-- The comultiplication is preserved. Use `SemilinearAut.comul_apply`. -/
  comul_apply' (x : H) : comul (R := K) (toFun x) =
    TensorProduct.map toLinearEquiv.toLinearMap toLinearEquiv.toLinearMap (comul x)

/-- The multiplicative equivalence underlying a semilinear automorphism. -/
add_decl_doc SemilinearAut.toMulEquiv

/-- The semilinear equivalence underlying a semilinear automorphism. -/
add_decl_doc SemilinearAut.toLinearEquiv

namespace SemilinearAut

section CoalgebraStruct

variable {H : Type*} [Semiring H] [Algebra K H] [CoalgebraStruct K H] {σ τ υ : K ≃+* K}

instance : EquivLike (SemilinearAut H σ) H H where
  coe φ := φ.toFun
  inv φ := φ.invFun
  left_inv φ := φ.left_inv
  right_inv φ := φ.right_inv
  coe_injective' φ ψ h _ := by
    obtain ⟨e, _, _, _⟩ := φ
    obtain ⟨e', _, _, _⟩ := ψ
    obtain rfl : e = e' := LinearEquiv.ext (congrFun h)
    rfl

instance : RingEquivClass (SemilinearAut H σ) H H where
  map_mul φ := φ.map_mul'
  map_add φ := φ.map_add'

instance : SemilinearMapClass (SemilinearAut H σ) (σ : K →+* K) H H where
  map_smulₛₗ φ := φ.map_smul'

@[ext]
theorem ext {φ ψ : SemilinearAut H σ} (h : ∀ x, φ x = ψ x) : φ = ψ :=
  DFunLike.ext φ ψ h

/-- A semilinear automorphism built from its fields has the values of its semilinear
equivalence. -/
@[simp]
theorem coe_mk (e : H ≃ₛₗ[(σ : K →+* K)] H) (h₁ h₂ h₃) :
    ⇑(⟨e, h₁, h₂, h₃⟩ : SemilinearAut H σ) = e :=
  (rfl)

/-- The semilinear equivalence underlying `φ` has the same values as `φ`. -/
@[simp]
theorem coe_toLinearEquiv (φ : SemilinearAut H σ) : ⇑φ.toLinearEquiv = φ :=
  rfl

/-- The multiplicative equivalence underlying `φ` has the same values as `φ`. -/
@[simp]
theorem coe_toMulEquiv (φ : SemilinearAut H σ) : ⇑φ.toMulEquiv = φ :=
  (rfl)

/-- A `σ`-semilinear automorphism multiplies scalars through `σ`. -/
theorem apply_smul (φ : SemilinearAut H σ) (c : K) (x : H) : φ (c • x) = σ c • φ x :=
  map_smulₛₗ φ c x

/-- A `σ`-semilinear automorphism acts on scalars through `σ`. -/
@[simp]
theorem apply_algebraMap (φ : SemilinearAut H σ) (c : K) :
    φ (algebraMap K H c) = algebraMap K H (σ c) := by
  rw [Algebra.algebraMap_eq_smul_one, apply_smul, map_one, ← Algebra.algebraMap_eq_smul_one]

/-- The counit of an image under `φ` is the image of the counit under `σ`. -/
@[simp]
theorem counit_apply (φ : SemilinearAut H σ) (x : H) :
    counit (R := K) (φ x) = σ (counit x) :=
  φ.counit_apply' x

/-- The comultiplication of an image under `φ` is the image of the comultiplication under
`φ ⊗ φ`. -/
theorem comul_apply (φ : SemilinearAut H σ) (x : H) :
    comul (R := K) (φ x) =
      TensorProduct.map φ.toLinearEquiv.toLinearMap φ.toLinearEquiv.toLinearMap (comul x) :=
  φ.comul_apply' x

/-- Replace the scalar automorphism of a semilinear automorphism by an equal one. -/
protected def cast (h : σ = τ) (φ : SemilinearAut H σ) : SemilinearAut H τ :=
  h ▸ φ

/-- Replacing the scalar automorphism does not change the underlying map. -/
@[simp]
theorem coe_cast (h : σ = τ) (φ : SemilinearAut H σ) : ⇑(φ.cast h) = φ := by
  subst h
  rfl

/-- The inverse of a `σ`-semilinear automorphism, over `σ⁻¹`. -/
def symm (φ : SemilinearAut H σ) : SemilinearAut H σ⁻¹ where
  toLinearEquiv := φ.toLinearEquiv.symm
  map_mul' := map_mul (RingEquiv.ofClass φ).symm
  counit_apply' x := by
    rw [RingAut.inv_apply, RingEquiv.eq_symm_apply, ← counit_apply]
    exact congrArg counit (φ.toLinearEquiv.apply_symm_apply x)
  comul_apply' x := by
    have h := φ.comul_apply (φ.toLinearEquiv.symm x)
    rw [← coe_toLinearEquiv, LinearEquiv.apply_symm_apply] at h
    have h' := congrArg (TensorProduct.map φ.toLinearEquiv.symm.toLinearMap
      φ.toLinearEquiv.symm.toLinearMap) h
    rw [TensorProduct.map_map, LinearEquiv.symm_comp, TensorProduct.map_id,
      LinearMap.id_apply] at h'
    exact h'.symm

@[simp]
theorem apply_symm_apply (φ : SemilinearAut H σ) (x : H) : φ (φ.symm x) = x :=
  φ.toLinearEquiv.apply_symm_apply x

@[simp]
theorem symm_apply_apply (φ : SemilinearAut H σ) (x : H) : φ.symm (φ x) = x :=
  φ.toLinearEquiv.symm_apply_apply x

/-- The ring automorphism underlying the inverse is the inverse ring automorphism. -/
@[simp]
theorem ofClass_symm (φ : SemilinearAut H σ) :
    RingEquiv.ofClass φ.symm = (RingEquiv.ofClass φ).symm :=
  RingEquiv.ext fun x ↦ by
    rw [RingEquiv.coe_ofClass, RingEquiv.eq_symm_apply, RingEquiv.coe_ofClass, apply_symm_apply]

/-- The inverse of the inverse is the original map, over the scalar automorphism `σ⁻¹⁻¹`. -/
@[simp]
theorem coe_symm_symm (φ : SemilinearAut H σ) : ⇑φ.symm.symm = φ :=
  funext fun x ↦ EquivLike.injective φ.symm (by simp)

/-- The composite of a `σ`-semilinear and a `τ`-semilinear automorphism, over `σ * τ`. -/
def comp (φ : SemilinearAut H σ) (ψ : SemilinearAut H τ) : SemilinearAut H (σ * τ) where
  toLinearEquiv := ψ.toLinearEquiv.trans φ.toLinearEquiv
  map_mul' := map_mul ((RingEquiv.ofClass ψ).trans (RingEquiv.ofClass φ))
  counit_apply' x := (φ.counit_apply (ψ x)).trans <| by rw [ψ.counit_apply, RingAut.mul_apply]
  comul_apply' x := by
    refine (φ.comul_apply (ψ x)).trans ?_
    rw [comul_apply ψ, TensorProduct.map_map, LinearEquiv.coe_trans]

@[simp]
theorem comp_apply (φ : SemilinearAut H σ) (ψ : SemilinearAut H τ) (x : H) :
    φ.comp ψ x = φ (ψ x) :=
  (rfl)

/-- The ring automorphism underlying a composite is the composite of the ring automorphisms. -/
@[simp]
theorem ofClass_comp (φ : SemilinearAut H σ) (ψ : SemilinearAut H τ) :
    RingEquiv.ofClass (φ.comp ψ) = (RingEquiv.ofClass ψ).trans (RingEquiv.ofClass φ) :=
  RingEquiv.ext fun x ↦ by simp

@[simp]
theorem symm_comp_apply (φ : SemilinearAut H σ) (ψ : SemilinearAut H τ) (x : H) :
    (φ.comp ψ).symm x = ψ.symm (φ.symm x) :=
  EquivLike.injective (φ.comp ψ) (by simp)

variable (K H) in
/-- The identity, as a semilinear automorphism over the identity of the scalars. -/
def refl : SemilinearAut H (1 : K ≃+* K) where
  toLinearEquiv := LinearEquiv.refl K H
  map_mul' _ _ := rfl
  counit_apply' x := (RingAut.one_apply (counit x)).symm
  comul_apply' x := (LinearMap.congr_fun TensorProduct.map_id (comul x)).symm

@[simp]
theorem refl_apply (x : H) : refl K H x = x :=
  (rfl)

/-- The inverse of the identity is the identity. -/
@[simp]
theorem refl_symm_apply (x : H) : (refl K H).symm x = x :=
  EquivLike.injective (refl K H) (by rw [apply_symm_apply, refl_apply])

/-- The ring automorphism underlying the identity is the identity. -/
@[simp]
theorem ofClass_refl : RingEquiv.ofClass (refl K H) = RingEquiv.refl H :=
  RingEquiv.ext fun x ↦ by rw [RingEquiv.coe_ofClass, refl_apply, RingEquiv.refl_apply]

/-- Composition is associative after `cast` along `mul_assoc`. -/
theorem comp_assoc (φ : SemilinearAut H σ) (ψ : SemilinearAut H τ) (χ : SemilinearAut H υ) :
    ((φ.comp ψ).comp χ).cast (mul_assoc σ τ υ) = φ.comp (ψ.comp χ) := by
  ext; simp

@[simp]
theorem refl_comp (φ : SemilinearAut H σ) :
    (refl K H).comp φ = φ.cast (one_mul σ).symm := by
  ext; simp

@[simp]
theorem comp_refl (φ : SemilinearAut H σ) :
    φ.comp (refl K H) = φ.cast (mul_one σ).symm := by
  ext; simp

@[simp]
theorem self_comp_symm (φ : SemilinearAut H σ) :
    φ.comp φ.symm = (refl K H).cast (mul_inv_cancel σ).symm := by
  ext; simp

@[simp]
theorem symm_comp_self (φ : SemilinearAut H σ) :
    φ.symm.comp φ = (refl K H).cast (inv_mul_cancel σ).symm := by
  ext; simp

end CoalgebraStruct

section Bialgebra

variable {H : Type*} [Semiring H] [Bialgebra K H] {σ τ : K ≃+* K}

/-- A `σ`-semilinear automorphism of a bialgebra is linear exactly when `σ` is the identity. -/
theorem linear_iff (φ : SemilinearAut H σ) :
    (∀ (c : K) (x : H), φ (c • x) = c • φ x) ↔ σ = 1 := by
  refine ⟨fun h ↦ RingEquiv.ext fun c ↦ Bialgebra.algebraMap_injective (R := K) (A := H) ?_, ?_⟩
  · rw [← φ.apply_algebraMap, Algebra.algebraMap_eq_smul_one, h, map_one,
      ← Algebra.algebraMap_eq_smul_one, RingAut.one_apply]
  · rintro rfl c x
    rw [apply_smul, RingAut.one_apply]

/-- The `K`-algebra automorphism underlying a semilinear automorphism over `1`. -/
private def algEquivOfOne (φ : SemilinearAut H (1 : K ≃+* K)) : H ≃ₐ[K] H :=
  AlgEquiv.ofCommutes (RingEquiv.ofClass φ) fun c : K ↦
    (φ.apply_algebraMap c).trans (congrArg _ (RingAut.one_apply c))

private theorem algEquivOfOne_apply (φ : SemilinearAut H (1 : K ≃+* K)) (x : H) :
    φ.algEquivOfOne x = φ x :=
  rfl

/-- The semilinear automorphisms over the identity of the scalars are the bialgebra
automorphisms. -/
def equivBialgEquiv : SemilinearAut H (1 : K ≃+* K) ≃ (H ≃ₐc[K] H) where
  toFun φ := .ofAlgEquiv φ.algEquivOfOne
    (AlgHom.ext fun x ↦ (φ.counit_apply x).trans (RingAut.one_apply _))
    (AlgHom.ext fun x ↦ by
      have h (z : H ⊗[K] H) : Algebra.TensorProduct.map φ.algEquivOfOne.toAlgHom
          φ.algEquivOfOne.toAlgHom z =
          TensorProduct.map φ.toLinearEquiv.toLinearMap φ.toLinearEquiv.toLinearMap z := by
        induction z with
        | tmul x y =>
          rw [Algebra.TensorProduct.map_tmul, TensorProduct.map_tmul, AlgEquiv.toAlgHom_apply,
            AlgEquiv.toAlgHom_apply, algEquivOfOne_apply, algEquivOfOne_apply,
            LinearEquiv.coe_toLinearMap, coe_toLinearEquiv]
        | add x y hx hy => simp only [map_add, hx, hy]
      exact (h (comul x)).trans (φ.comul_apply x).symm)
  invFun e :=
    { toLinearEquiv := e.toLinearEquiv
      map_mul' := map_mul e
      counit_apply' := fun x ↦ CoalgHomClass.counit_comp_apply e x
      comul_apply' := fun x ↦ (CoalgHomClass.map_comp_comul_apply e x).symm }
  left_inv _ := ext fun _ ↦ rfl
  right_inv _ := BialgEquiv.ext fun _ ↦ rfl

@[simp]
theorem equivBialgEquiv_apply (φ : SemilinearAut H (1 : K ≃+* K)) (x : H) :
    equivBialgEquiv φ x = φ x :=
  (rfl)

@[simp]
theorem equivBialgEquiv_symm_apply (e : H ≃ₐc[K] H) (x : H) :
    equivBialgEquiv.symm e x = e x :=
  (rfl)

/-- The identity semilinear automorphism is the identity bialgebra automorphism. -/
@[simp]
theorem equivBialgEquiv_refl : equivBialgEquiv (refl K H) = BialgEquiv.refl K H :=
  BialgEquiv.ext fun x ↦ by rw [equivBialgEquiv_apply, refl_apply, BialgEquiv.refl_apply]

/-- The composite of bialgebra automorphisms is the composite of semilinear automorphisms, over
`1 * 1 = 1`. -/
theorem equivBialgEquiv_symm_trans (e f : H ≃ₐc[K] H) :
    equivBialgEquiv.symm (e.trans f) =
      ((equivBialgEquiv.symm f).comp (equivBialgEquiv.symm e)).cast (one_mul 1) :=
  ext fun x ↦ by
    rw [coe_cast, comp_apply, equivBialgEquiv_symm_apply, equivBialgEquiv_symm_apply,
      equivBialgEquiv_symm_apply, BialgEquiv.trans_apply]

/-- The inverse of a bialgebra automorphism is the inverse semilinear automorphism, over
`1⁻¹ = 1`. -/
theorem equivBialgEquiv_symm_symm (e : H ≃ₐc[K] H) :
    equivBialgEquiv.symm e.symm = (equivBialgEquiv.symm e).symm.cast inv_one :=
  ext fun x ↦ EquivLike.injective (equivBialgEquiv.symm e) <| by
    rw [coe_cast, apply_symm_apply, equivBialgEquiv_symm_apply, equivBialgEquiv_symm_apply,
      BialgEquiv.apply_symm_apply]

/-! ### The automorphism of the points -/

private def pointComp (φ : SemilinearAut H σ) (x : H →ₐ[K] K) : H →ₐ[K] K where
  toFun h := σ (x (φ.symm h))
  map_one' := by simp
  map_mul' := by simp
  map_zero' := by simp
  map_add' := by simp
  commutes' c := by simp [RingAut.inv_apply]

private theorem pointComp_apply (φ : SemilinearAut H σ) (x : H →ₐ[K] K) (h : H) :
    φ.pointComp x h = σ (x (φ.symm h)) :=
  rfl

private theorem apply_lift_map (φ : SemilinearAut H σ) (x y : H →ₐ[K] K) (z : H ⊗[K] H) :
    σ (Algebra.TensorProduct.lift x y (fun _ _ ↦ .all ..)
      (TensorProduct.map φ.symm.toLinearEquiv.toLinearMap φ.symm.toLinearEquiv.toLinearMap z)) =
      Algebra.TensorProduct.lift (φ.pointComp x) (φ.pointComp y) (fun _ _ ↦ .all ..) z := by
  induction z with
  | tmul a b =>
    refine (congrArg σ (Algebra.TensorProduct.lift_tmul x y _ (φ.symm a) (φ.symm b))).trans ?_
    rw [Algebra.TensorProduct.lift_tmul, map_mul, pointComp_apply, pointComp_apply]
  | add a b ha hb => simp only [map_add, ha, hb]

/-- The automorphism `x ↦ σ ∘ x ∘ φ⁻¹` of the convolution monoid of `K`-points of `H` induced by a
`σ`-semilinear automorphism `φ`. For a commutative Hopf algebra `H` this is the `σ`-semilinear
bijection of the group of `K`-points of the affine group scheme with coordinate algebra `H`. -/
def toPointsAut (φ : SemilinearAut H σ) : MulAut (WithConv (H →ₐ[K] K)) where
  toFun x := toConv (φ.pointComp x.ofConv)
  invFun x := toConv (φ.symm.pointComp x.ofConv)
  left_inv x := WithConv.ext <| AlgHom.ext fun h ↦ by
    simp only [pointComp_apply, RingAut.inv_apply, RingEquiv.symm_apply_apply]
    exact congrArg x.ofConv (φ.symm.apply_symm_apply h)
  right_inv x := WithConv.ext <| AlgHom.ext fun h ↦ by
    simp only [pointComp_apply, RingAut.inv_apply, RingEquiv.apply_symm_apply]
    exact congrArg x.ofConv (φ.symm.symm_apply_apply h)
  map_mul' x y := WithConv.ext <| AlgHom.ext fun h ↦ by
    refine Eq.trans ?_ (AlgHom.convMul_apply (toConv (φ.pointComp x.ofConv))
      (toConv (φ.pointComp y.ofConv)) h).symm
    refine (congrArg σ (AlgHom.convMul_apply x y (φ.symm h))).trans ?_
    rw [comul_apply]
    exact φ.apply_lift_map x.ofConv y.ofConv (comul h)

/-- The automorphism of the points, evaluated on a function. -/
@[simp]
theorem toPointsAut_apply (φ : SemilinearAut H σ) (x : WithConv (H →ₐ[K] K)) (h : H) :
    (φ.toPointsAut x).ofConv h = σ (x.ofConv (φ.symm h)) :=
  (rfl)

/-- The automorphism of the points is characterized by `φ(x)(φ(h)) = σ(x(h))`. -/
theorem toPointsAut_apply_apply (φ : SemilinearAut H σ) (x : WithConv (H →ₐ[K] K)) (h : H) :
    (φ.toPointsAut x).ofConv (φ h) = σ (x.ofConv h) := by
  rw [toPointsAut_apply, symm_apply_apply]

@[simp]
theorem toPointsAut_cast (h : σ = τ) (φ : SemilinearAut H σ) :
    (φ.cast h).toPointsAut = φ.toPointsAut := by
  subst h
  rfl

@[simp]
theorem toPointsAut_refl : (refl K H).toPointsAut = 1 :=
  MulEquiv.ext fun x ↦ WithConv.ext <| AlgHom.ext fun h ↦ by simp

/-- The induced automorphism of the points is multiplicative in `φ`. -/
@[simp]
theorem toPointsAut_comp (φ : SemilinearAut H σ) (ψ : SemilinearAut H τ) :
    (φ.comp ψ).toPointsAut = φ.toPointsAut * ψ.toPointsAut :=
  MulEquiv.ext fun x ↦ WithConv.ext <| AlgHom.ext fun h ↦ by simp

/-- The inverse of the automorphism of the points, evaluated on a function. -/
@[simp]
theorem symm_toPointsAut_apply (φ : SemilinearAut H σ) (x : WithConv (H →ₐ[K] K)) (h : H) :
    (φ.toPointsAut.symm x).ofConv h = σ.symm (x.ofConv (φ h)) := by
  rw [RingEquiv.eq_symm_apply, ← toPointsAut_apply_apply, MulEquiv.apply_symm_apply]

/-- The automorphism of the points induced by the inverse is the inverse automorphism. -/
@[simp]
theorem toPointsAut_symm (φ : SemilinearAut H σ) : φ.symm.toPointsAut = φ.toPointsAut⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← toPointsAut_comp, symm_comp_self, toPointsAut_cast,
    toPointsAut_refl]

end Bialgebra

section HopfAlgebra

variable {H : Type*} [Semiring H] [HopfAlgebra K H] {σ : K ≃+* K}

/-- A semilinear automorphism of a Hopf algebra commutes with the antipode. -/
@[simp]
theorem antipode_apply (φ : SemilinearAut H σ) (x : H) :
    HopfAlgebra.antipode K (φ x) = φ (HopfAlgebra.antipode K x) := by
  let S : H →ₗ[K] H :=
    { toFun := fun y ↦ φ (HopfAlgebra.antipode K (φ.symm y))
      map_add' := by simp
      map_smul' := fun c y ↦ by
        rw [φ.symm.apply_smul, map_smul, φ.apply_smul, RingAut.inv_apply,
          RingEquiv.apply_symm_apply, RingHom.id_apply] }
  have hS (y : H) : S (φ y) = φ (HopfAlgebra.antipode K y) :=
    congrArg (fun z ↦ φ (HopfAlgebra.antipode K z)) (φ.symm_apply_apply y)
  suffices h : S = HopfAlgebra.antipode K by rw [← hS, h]
  refine HopfAlgebra.eq_antipode_of_convMul_id_eq_one (WithConv.ext <| LinearMap.ext fun z ↦ ?_)
  obtain ⟨y, rfl⟩ := EquivLike.surjective φ z
  let r := Repr.arbitrary K y
  let r' : Repr K (φ y) _ :=
    { index := r.index, left := fun i ↦ φ (r.left i), right := fun i ↦ φ (r.right i)
      eq := by
        rw [comul_apply, ← r.eq, map_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ rfl }
  refine (r'.convMul_apply (toConv S) (toConv LinearMap.id)).trans ?_
  refine Eq.trans ?_ (LinearMap.convOne_apply (R := K) (A := H) (φ y)).symm
  rw [counit_apply, ← apply_algebraMap, ← HopfAlgebra.sum_antipode_mul_eq_algebraMap_counit r,
    map_sum]
  exact Finset.sum_congr rfl fun i _ ↦
    (congrArg (· * φ (r.right i)) (hS (r.left i))).trans (map_mul φ _ _).symm

end HopfAlgebra

section Standard

variable {k : Type*} [CommSemiring k] [Algebra k K] (B : Type*) [Semiring B] [Bialgebra k B]

private noncomputable def standardLinearEquiv (σ : K ≃ₐ[k] K) :
    K ⊗[k] B ≃ₛₗ[(σ.toRingEquiv : K →+* K)] K ⊗[k] B :=
  LinearEquiv.baseChangeₛₗ (LinearEquiv.refl k B) (τ := (σ.toRingEquiv : K →+* K))
    fun r ↦ by simp

private theorem standardLinearEquiv_apply (σ : K ≃ₐ[k] K) (x : K ⊗[k] B) :
    standardLinearEquiv B σ x = σ • x := by
  rw [standardLinearEquiv, ← ScalarAut.tensorProductMap_eq_smul]
  induction x with
  | tmul a b =>
    rw [LinearEquiv.baseChangeₛₗ_tmul, TensorProduct.map_tmul, LinearEquiv.refl_apply,
      LinearMap.id_apply]
    simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- The standard semilinear automorphism `σ ⊗ id` of the scalar extension `K ⊗[k] B` of a
bialgebra `B` over `k`, for a `k`-algebra automorphism `σ` of `K`. -/
noncomputable def standard (σ : K ≃ₐ[k] K) : SemilinearAut (K ⊗[k] B) σ.toRingEquiv where
  toLinearEquiv := standardLinearEquiv B σ
  map_mul' x y := by
    have h (z : K ⊗[k] B) : standardLinearEquiv B σ z = ScalarAut.toAlgAut (A := B) σ z := by
      rw [standardLinearEquiv_apply, ScalarAut.toAlgAut_apply, ScalarAut.tensorProductMap_eq_smul]
    exact (h (x * y)).trans ((map_mul _ x y).trans (congrArg₂ (· * ·) (h x).symm (h y).symm))
  counit_apply' x :=
    (congrArg counit (standardLinearEquiv_apply B σ x)).trans (ScalarAut.counit_smul σ x)
  comul_apply' x := by
    have hL : (standardLinearEquiv B σ).toLinearMap = ScalarAut.semilinearMap σ :=
      LinearMap.ext fun z ↦ (standardLinearEquiv_apply B σ z).trans
        (ScalarAut.semilinearMap_apply σ z).symm
    have h := ScalarAut.comul_smul (A := B) σ x
    rw [← hL, ← standardLinearEquiv_apply] at h
    exact h

/-- The standard semilinear automorphism is the scalar-factor action of `σ`. -/
@[simp]
theorem standard_apply (σ : K ≃ₐ[k] K) (x : K ⊗[k] B) : standard B σ x = σ • x :=
  standardLinearEquiv_apply B σ x

/-- The standard semilinear automorphism of the identity is the identity, over
`1 = (1 : K ≃ₐ[k] K).toRingEquiv`. -/
@[simp]
theorem standard_one :
    standard B (1 : K ≃ₐ[k] K) = (refl K (K ⊗[k] B)).cast (RingEquiv.ext fun _ ↦ by simp) :=
  ext fun x ↦ (standard_apply B 1 x).trans <| (one_smul _ x).trans <| by rw [coe_cast, refl_apply]

/-- The standard semilinear automorphism is multiplicative in `σ`. -/
theorem standard_mul (σ τ : K ≃ₐ[k] K) :
    standard B (σ * τ) =
      ((standard B σ).comp (standard B τ)).cast (RingEquiv.ext fun _ ↦ by simp) :=
  ext fun x ↦ (standard_apply B (σ * τ) x).trans <| (mul_smul σ τ x).trans <| by
    rw [coe_cast, comp_apply, standard_apply, standard_apply]

@[simp]
theorem standard_symm (σ : K ≃ₐ[k] K) :
    (standard B σ).symm = (standard B σ⁻¹).cast (RingEquiv.ext fun _ ↦ by simp) :=
  ext fun x ↦ EquivLike.injective (standard B σ) <| by
    rw [apply_symm_apply, coe_cast, standard_apply, standard_apply]
    exact (smul_inv_smul σ x).symm

/-- On the points of a scalar extension, the standard automorphism applies `σ` to the values on the
original bialgebra. -/
theorem toPointsAut_standard_one_tmul (σ : K ≃ₐ[k] K)
    (x : WithConv (K ⊗[k] B →ₐ[K] K)) (b : B) :
    ((standard B σ).toPointsAut x).ofConv (1 ⊗ₜ b) = σ (x.ofConv (1 ⊗ₜ b)) := by
  rw [toPointsAut_apply, standard_symm, coe_cast, standard_apply, ScalarAut.smul_tmul, map_one,
    AlgEquiv.coe_toRingEquiv]

end Standard

end SemilinearAut

end TauCeti
