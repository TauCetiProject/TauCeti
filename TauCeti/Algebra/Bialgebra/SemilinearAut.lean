/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HopfAlgebra.Convolution
public import TauCeti.Algebra.Coalgebra.GroupLike.ScalarAut

/-!
# Semilinear automorphisms of bialgebras

Let `K` be a commutative `k`-algebra, `σ` a `k`-algebra automorphism of `K`, and `H` a bialgebra
over `K`. A **`σ`-semilinear automorphism** of `H` is a ring automorphism `φ` of `H` with
`φ (c • x) = σ c • φ x` which is compatible with the counit and the comultiplication. If `H` is the
coordinate Hopf algebra of an affine group scheme over a Galois extension `K / k`, these are the
semilinear automorphisms of the group scheme by which an element of `Gal(K / k)` acts in the theory
of Galois descent and of Galois gerbs.

Semilinear automorphisms compose over the multiplication of the scalar automorphisms. A
`σ`-semilinear `φ` induces the automorphism `x ↦ σ ∘ x ∘ φ⁻¹` of the group of `K`-points
`H →ₐ[K] K`, and this is multiplicative in `φ`.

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
* `TauCeti.SemilinearAut.standard`: the action of `σ` on the scalar factor of `K ⊗[k] B`.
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

variable {k K : Type*} [CommSemiring k] [CommSemiring K] [Algebra k K]

/-- A `σ`-semilinear automorphism of the bialgebra `H` over `K`: a ring automorphism of `H` that is
semilinear for the scalar automorphism `σ` and commutes with the counit and the
comultiplication. -/
structure SemilinearAut (H : Type*) [Semiring H] [Algebra K H] [CoalgebraStruct K H]
    (σ : K ≃ₐ[k] K) extends H ≃ₛₗ[(σ.toRingEquiv : K →+* K)] H, H ≃* H where
  /-- The counit is carried to its image under `σ`. Use `SemilinearAut.counit_apply`. -/
  counit_apply' (x : H) : counit (R := K) (toFun x) = σ (counit x)
  /-- The comultiplication is preserved. Use `SemilinearAut.comul_apply`. -/
  comul_apply' (x : H) : comul (R := K) (toFun x) =
    TensorProduct.map toLinearEquiv.toLinearMap toLinearEquiv.toLinearMap (comul x)

/-- The multiplicative equivalence underlying a semilinear automorphism. -/
add_decl_doc SemilinearAut.toMulEquiv

/-- The semilinear equivalence underlying a semilinear automorphism. -/
add_decl_doc SemilinearAut.toLinearEquiv

/-- The tensor square of a composite of semilinear maps, applied to an element. The three scalar
maps are arbitrary, so that no composition instance is needed. -/
private theorem tensorSquare_map_map {H : Type*} [AddCommMonoid H] [Module K H]
    {σ τ υ : K →+* K} (f : H →ₛₗ[σ] H) (g : H →ₛₗ[τ] H) (h : H →ₛₗ[υ] H)
    (hfg : ∀ x, f (g x) = h x) (z : H ⊗[K] H) :
    TensorProduct.map f f (TensorProduct.map g g z) = TensorProduct.map h h z := by
  induction z with
  | tmul x y => simp only [TensorProduct.map_tmul, hfg]
  | add x y hx hy => simp only [map_add, hx, hy]

namespace SemilinearAut

section CoalgebraStruct

variable {H : Type*} [Semiring H] [Algebra K H] [CoalgebraStruct K H] {σ τ υ : K ≃ₐ[k] K}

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

instance : SemilinearMapClass (SemilinearAut H σ) (σ.toRingEquiv : K →+* K) H H where
  map_smulₛₗ φ := φ.map_smul'

@[ext]
theorem ext {φ ψ : SemilinearAut H σ} (h : ∀ x, φ x = ψ x) : φ = ψ :=
  DFunLike.ext φ ψ h

/-- The semilinear equivalence underlying `φ` has the same values as `φ`. -/
@[simp]
theorem coe_toLinearEquiv (φ : SemilinearAut H σ) : ⇑φ.toLinearEquiv = φ :=
  rfl

/-- The ring automorphism underlying a semilinear automorphism. -/
def toRingEquiv (φ : SemilinearAut H σ) : H ≃+* H :=
  { φ.toMulEquiv with map_add' := φ.map_add' }

@[simp]
theorem coe_toRingEquiv (φ : SemilinearAut H σ) : ⇑φ.toRingEquiv = φ :=
  (rfl)

/-- A semilinear automorphism is determined by its underlying ring automorphism. -/
theorem toRingEquiv_injective :
    Function.Injective (toRingEquiv : SemilinearAut H σ → H ≃+* H) := fun φ ψ h ↦
  ext fun x ↦ by rw [← coe_toRingEquiv, h, coe_toRingEquiv]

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

private def symmLinearEquiv (φ : SemilinearAut H σ) :
    H ≃ₛₗ[((σ⁻¹).toRingEquiv : K →+* K)] H :=
  { φ.toRingEquiv.symm with
    map_smul' := fun c x ↦
      (RingEquiv.symm_apply_eq φ.toRingEquiv).2 <| Eq.symm <|
        (φ.apply_smul (σ⁻¹ c) (φ.toRingEquiv.symm x)).trans <|
          congrArg₂ (· • ·) (σ.apply_symm_apply c) (φ.toRingEquiv.apply_symm_apply x) }

private theorem symmLinearEquiv_apply (φ : SemilinearAut H σ) (x : H) :
    φ.symmLinearEquiv x = φ.toRingEquiv.symm x :=
  rfl

private theorem apply_symmLinearEquiv (φ : SemilinearAut H σ) (x : H) :
    φ (φ.symmLinearEquiv x) = x := by
  rw [symmLinearEquiv_apply, ← coe_toRingEquiv, RingEquiv.apply_symm_apply]

/-- The inverse of a `σ`-semilinear automorphism, over `σ⁻¹`. -/
def symm (φ : SemilinearAut H σ) : SemilinearAut H σ⁻¹ where
  toLinearEquiv := φ.symmLinearEquiv
  map_mul' := map_mul φ.toRingEquiv.symm
  counit_apply' x := by
    have h : counit (R := K) x = σ (counit (φ.symmLinearEquiv x)) := by
      rw [← counit_apply, apply_symmLinearEquiv]
    exact ((AlgEquiv.symm_apply_eq σ).2 h).symm
  comul_apply' x := by
    have h : comul (R := K) x = TensorProduct.map φ.toLinearEquiv.toLinearMap
        φ.toLinearEquiv.toLinearMap (comul (φ.symmLinearEquiv x)) := by
      rw [← comul_apply, apply_symmLinearEquiv]
    refine Eq.trans ?_ (congrArg (TensorProduct.map _ _) h).symm
    refine Eq.trans ?_ (tensorSquare_map_map φ.symmLinearEquiv.toLinearMap
      φ.toLinearEquiv.toLinearMap LinearMap.id φ.toRingEquiv.symm_apply_apply _).symm
    rw [TensorProduct.map_id, LinearMap.id_apply]
    exact rfl

@[simp]
theorem toRingEquiv_symm (φ : SemilinearAut H σ) : φ.symm.toRingEquiv = φ.toRingEquiv.symm :=
  RingEquiv.ext fun _ ↦ (rfl)

@[simp]
theorem apply_symm_apply (φ : SemilinearAut H σ) (x : H) : φ (φ.symm x) = x :=
  φ.apply_symmLinearEquiv x

@[simp]
theorem symm_apply_apply (φ : SemilinearAut H σ) (x : H) : φ.symm (φ x) = x :=
  EquivLike.injective φ (φ.apply_symm_apply (φ x))

/-- The inverse of the inverse is the original map, over the scalar automorphism `σ⁻¹⁻¹`. -/
@[simp]
theorem coe_symm_symm (φ : SemilinearAut H σ) : ⇑φ.symm.symm = φ :=
  funext fun x ↦ EquivLike.injective φ.symm (by simp)

private def compLinearEquiv (φ : SemilinearAut H σ) (ψ : SemilinearAut H τ) :
    H ≃ₛₗ[((σ * τ).toRingEquiv : K →+* K)] H :=
  { ψ.toRingEquiv.trans φ.toRingEquiv with
    map_smul' := fun c x ↦ by simp [apply_smul] }

private theorem compLinearEquiv_apply (φ : SemilinearAut H σ) (ψ : SemilinearAut H τ) (x : H) :
    φ.compLinearEquiv ψ x = φ (ψ x) :=
  rfl

/-- The composite of a `σ`-semilinear and a `τ`-semilinear automorphism, over `σ * τ`. -/
def comp (φ : SemilinearAut H σ) (ψ : SemilinearAut H τ) : SemilinearAut H (σ * τ) where
  toLinearEquiv := φ.compLinearEquiv ψ
  map_mul' := map_mul (ψ.toRingEquiv.trans φ.toRingEquiv)
  counit_apply' x := (φ.counit_apply (ψ x)).trans (congrArg σ (ψ.counit_apply x))
  comul_apply' x := by
    refine (φ.comul_apply (ψ x)).trans ?_
    rw [comul_apply ψ]
    exact tensorSquare_map_map _ _ _ (fun y ↦ (φ.compLinearEquiv_apply ψ y).symm) _

@[simp]
theorem comp_apply (φ : SemilinearAut H σ) (ψ : SemilinearAut H τ) (x : H) :
    φ.comp ψ x = φ (ψ x) :=
  φ.compLinearEquiv_apply ψ x

@[simp]
theorem toRingEquiv_comp (φ : SemilinearAut H σ) (ψ : SemilinearAut H τ) :
    (φ.comp ψ).toRingEquiv = ψ.toRingEquiv.trans φ.toRingEquiv :=
  RingEquiv.ext fun x ↦ by simp

@[simp]
theorem comp_symm_apply (φ : SemilinearAut H σ) (ψ : SemilinearAut H τ) (x : H) :
    (φ.comp ψ).symm x = ψ.symm (φ.symm x) :=
  EquivLike.injective (φ.comp ψ) (by simp)

variable (k K H) in
/-- The identity, as a semilinear automorphism over the identity of the scalars. -/
def refl : SemilinearAut H (1 : K ≃ₐ[k] K) where
  toLinearEquiv := { RingEquiv.refl H with map_smul' := fun c x ↦ by simp }
  map_mul' _ _ := rfl
  counit_apply' _ := rfl
  comul_apply' x := by
    refine Eq.trans ?_ (tensorSquare_map_map LinearMap.id LinearMap.id _ (fun _ ↦ rfl) _)
    rw [TensorProduct.map_id, LinearMap.id_apply, LinearMap.id_apply]
    exact rfl

@[simp]
theorem refl_apply (x : H) : refl k K H x = x :=
  (rfl)

@[simp]
theorem toRingEquiv_refl : (refl k K H).toRingEquiv = RingEquiv.refl H :=
  RingEquiv.ext fun _ ↦ (rfl)

theorem comp_assoc (φ : SemilinearAut H σ) (ψ : SemilinearAut H τ) (χ : SemilinearAut H υ) :
    ((φ.comp ψ).comp χ).cast (mul_assoc σ τ υ) = φ.comp (ψ.comp χ) := by
  ext; simp

@[simp]
theorem refl_comp (φ : SemilinearAut H σ) :
    (refl k K H).comp φ = φ.cast (one_mul σ).symm := by
  ext; simp

@[simp]
theorem comp_refl (φ : SemilinearAut H σ) :
    φ.comp (refl k K H) = φ.cast (mul_one σ).symm := by
  ext; simp

@[simp]
theorem comp_symm (φ : SemilinearAut H σ) :
    φ.comp φ.symm = (refl k K H).cast (mul_inv_cancel σ).symm := by
  ext; simp

@[simp]
theorem symm_comp (φ : SemilinearAut H σ) :
    φ.symm.comp φ = (refl k K H).cast (inv_mul_cancel σ).symm := by
  ext; simp

end CoalgebraStruct

section Bialgebra

variable {H : Type*} [Semiring H] [Bialgebra K H] {σ τ : K ≃ₐ[k] K}

/-- A `σ`-semilinear automorphism of a bialgebra is linear exactly when `σ` is the identity. -/
theorem linear_iff (φ : SemilinearAut H σ) :
    (∀ (c : K) (x : H), φ (c • x) = c • φ x) ↔ σ = 1 := by
  refine ⟨fun h ↦ AlgEquiv.ext fun c ↦ Bialgebra.algebraMap_injective (R := K) (A := H) ?_, ?_⟩
  · rw [← φ.apply_algebraMap, Algebra.algebraMap_eq_smul_one, h, map_one,
      ← Algebra.algebraMap_eq_smul_one, AlgEquiv.one_apply]
  · rintro rfl c x
    rw [apply_smul, AlgEquiv.one_apply]

/-- The semilinear automorphisms over the identity of the scalars are the bialgebra
automorphisms. -/
def equivBialgEquiv : SemilinearAut H (1 : K ≃ₐ[k] K) ≃ (H ≃ₐc[K] H) where
  toFun φ := .ofAlgEquiv
    (AlgEquiv.ofCommutes φ.toRingEquiv fun c : K ↦
      (φ.apply_algebraMap c).trans (congrArg _ (AlgEquiv.one_apply c)))
    (AlgHom.ext fun x ↦ (φ.counit_apply x).trans (AlgEquiv.one_apply _))
    (AlgHom.ext fun x ↦ by
      have h (z : H ⊗[K] H) : Algebra.TensorProduct.map
          (AlgEquiv.ofCommutes φ.toRingEquiv fun c : K ↦
            (φ.apply_algebraMap c).trans (congrArg _ (AlgEquiv.one_apply c))).toAlgHom
          (AlgEquiv.ofCommutes φ.toRingEquiv fun c : K ↦
            (φ.apply_algebraMap c).trans (congrArg _ (AlgEquiv.one_apply c))).toAlgHom z =
          TensorProduct.map φ.toLinearEquiv.toLinearMap φ.toLinearEquiv.toLinearMap z := by
        induction z with
        | tmul x y => rfl
        | add x y hx hy => simp only [map_add, hx, hy]
      exact (h (comul x)).trans (φ.comul_apply x).symm)
  invFun e :=
    { toLinearEquiv := { e.toAlgEquiv.toRingEquiv with
        map_smul' := fun c x ↦ by simp }
      map_mul' := map_mul e
      counit_apply' := fun x ↦ CoalgHomClass.counit_comp_apply e x
      comul_apply' := fun x ↦ by
        refine Eq.trans ?_ (tensorSquare_map_map LinearMap.id e.toAlgEquiv.toLinearMap _
          (fun _ ↦ rfl) (comul x))
        rw [TensorProduct.map_id, LinearMap.id_apply]
        exact (CoalgHomClass.map_comp_comul_apply e x).symm }
  left_inv _ := ext fun _ ↦ rfl
  right_inv _ := BialgEquiv.ext fun _ ↦ rfl

@[simp]
theorem equivBialgEquiv_apply (φ : SemilinearAut H (1 : K ≃ₐ[k] K)) (x : H) :
    equivBialgEquiv φ x = φ x :=
  (rfl)

@[simp]
theorem equivBialgEquiv_symm_apply (e : H ≃ₐc[K] H) (x : H) :
    (equivBialgEquiv (k := k)).symm e x = e x :=
  (rfl)

/-! ### The automorphism of the points -/

private def pointComp (φ : SemilinearAut H σ) (x : H →ₐ[K] K) : H →ₐ[K] K where
  toFun h := σ (x (φ.symm h))
  map_one' := by simp
  map_mul' := by simp
  map_zero' := by simp
  map_add' := by simp
  commutes' c := by simp [AlgEquiv.aut_inv]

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
  left_inv x := WithConv.ext <| AlgHom.ext fun h ↦
    (σ.symm_apply_apply (x.ofConv (φ.symm (φ.symm.symm h)))).trans
      (congrArg x.ofConv (φ.symm.apply_symm_apply h))
  right_inv x := WithConv.ext <| AlgHom.ext fun h ↦
    (σ.apply_symm_apply (x.ofConv (φ.symm.symm (φ.symm h)))).trans
      (congrArg x.ofConv (φ.symm.symm_apply_apply h))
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
theorem toPointsAut_refl : (refl k K H).toPointsAut = 1 := by
  refine MulEquiv.ext fun x ↦ WithConv.ext <| AlgHom.ext fun h ↦ ?_
  simpa using toPointsAut_apply_apply (refl k K H) x h

@[simp]
theorem toPointsAut_comp (φ : SemilinearAut H σ) (ψ : SemilinearAut H τ) :
    (φ.comp ψ).toPointsAut = φ.toPointsAut * ψ.toPointsAut :=
  MulEquiv.ext fun x ↦ WithConv.ext <| AlgHom.ext fun h ↦ by simp

@[simp]
theorem toPointsAut_symm (φ : SemilinearAut H σ) : φ.symm.toPointsAut = φ.toPointsAut⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← toPointsAut_comp, symm_comp, toPointsAut_cast, toPointsAut_refl]

end Bialgebra

section HopfAlgebra

variable {H : Type*} [Semiring H] [HopfAlgebra K H] {σ : K ≃ₐ[k] K}

/-- A semilinear automorphism of a Hopf algebra commutes with the antipode. -/
@[simp]
theorem antipode_apply (φ : SemilinearAut H σ) (x : H) :
    HopfAlgebra.antipode K (φ x) = φ (HopfAlgebra.antipode K x) := by
  let S : H →ₗ[K] H :=
    { toFun := fun y ↦ φ (HopfAlgebra.antipode K (φ.symm y))
      map_add' := by simp
      map_smul' := fun c y ↦ by
        change φ (HopfAlgebra.antipode K (φ.symm (c • y))) =
          c • φ (HopfAlgebra.antipode K (φ.symm y))
        rw [φ.symm.apply_smul, map_smul, φ.apply_smul]
        exact congrArg (· • φ (HopfAlgebra.antipode K (φ.symm y))) (σ.apply_symm_apply c) }
  have hS (y : H) : S (φ y) = φ (HopfAlgebra.antipode K y) :=
    congrArg (fun z ↦ φ (HopfAlgebra.antipode K z)) (φ.symm_apply_apply y)
  suffices h : S = HopfAlgebra.antipode K by rw [← hS, h]
  refine HopfAlgebra.eq_antipode_of_convMul_id_eq_one (WithConv.ext <| LinearMap.ext fun z ↦ ?_)
  obtain ⟨y, rfl⟩ := EquivLike.surjective φ z
  let r := Repr.arbitrary K y
  let r' : Repr K (φ y) _ :=
    { index := r.index
      left := fun i ↦ φ (r.left i)
      right := fun i ↦ φ (r.right i)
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

variable (B : Type*) [Semiring B] [Bialgebra k B]

/-- The standard `σ`-semilinear automorphism `σ ⊗ id` of the scalar extension `K ⊗[k] B` of a
bialgebra `B` over `k`. -/
noncomputable def standard (σ : K ≃ₐ[k] K) : SemilinearAut (K ⊗[k] B) σ where
  toLinearEquiv :=
    { ScalarAut.semilinearMap (A := B) σ with
      invFun := fun x ↦ σ⁻¹ • x
      left_inv := fun x ↦
        (congrArg (σ⁻¹ • ·) (ScalarAut.semilinearMap_apply σ x)).trans (inv_smul_smul σ x)
      right_inv := fun x ↦
        (ScalarAut.semilinearMap_apply σ (σ⁻¹ • x)).trans (smul_inv_smul σ x) }
  map_mul' x y :=
    ((ScalarAut.semilinearMap_apply σ (x * y)).trans (smul_mul' σ x y)).trans <|
      congrArg₂ (· * ·) (ScalarAut.semilinearMap_apply σ x).symm
        (ScalarAut.semilinearMap_apply σ y).symm
  counit_apply' x :=
    (congrArg counit (ScalarAut.semilinearMap_apply σ x)).trans (ScalarAut.counit_smul σ x)
  comul_apply' x :=
    (congrArg comul (ScalarAut.semilinearMap_apply σ x)).trans (ScalarAut.comul_smul σ x)

/-- The standard semilinear automorphism is the scalar-factor action of `σ`. -/
@[simp]
theorem standard_apply (σ : K ≃ₐ[k] K) (x : K ⊗[k] B) : standard B σ x = σ • x :=
  ScalarAut.semilinearMap_apply σ x

@[simp]
theorem standard_one : standard B (1 : K ≃ₐ[k] K) = refl k K (K ⊗[k] B) :=
  ext fun x ↦ (standard_apply B 1 x).trans <| (one_smul _ x).trans (refl_apply x).symm

theorem standard_mul (σ τ : K ≃ₐ[k] K) :
    standard B (σ * τ) = (standard B σ).comp (standard B τ) :=
  ext fun x ↦ (standard_apply B (σ * τ) x).trans <| (mul_smul σ τ x).trans <| by
    rw [comp_apply, standard_apply, standard_apply]

@[simp]
theorem symm_standard (σ : K ≃ₐ[k] K) : (standard B σ).symm = standard B σ⁻¹ :=
  ext fun x ↦ EquivLike.injective (standard B σ) <| by
    rw [apply_symm_apply, standard_apply, standard_apply]
    exact (smul_inv_smul σ x).symm

/-- On the points of a scalar extension, the standard automorphism applies `σ` to the values on the
original bialgebra. -/
theorem toPointsAut_standard_one_tmul (σ : K ≃ₐ[k] K)
    (x : WithConv (K ⊗[k] B →ₐ[K] K)) (b : B) :
    ((standard B σ).toPointsAut x).ofConv (1 ⊗ₜ b) = σ (x.ofConv (1 ⊗ₜ b)) := by
  rw [toPointsAut_apply, symm_standard, standard_apply, ScalarAut.smul_tmul, map_one]

end Standard

end SemilinearAut

end TauCeti
