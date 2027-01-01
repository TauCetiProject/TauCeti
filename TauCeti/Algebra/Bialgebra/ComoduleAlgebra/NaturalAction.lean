/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.Map
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Corestrict
public import TauCeti.Algebra.Coalgebra.Comodule.Convolution.Basic
import TauCeti.Algebra.Coalgebra.Comodule.Convolution.Separation
import TauCeti.RingTheory.TensorProduct.Maps

/-!
# Comodule algebras and natural actions on points

Let `H` be a commutative bialgebra and `A` a commutative algebra over `R`. A right `H`-comodule
algebra structure on `A` is a right action of the affine monoid scheme `G = Spec H` on
`X = Spec A`. This file proves the corresponding Yoneda statement: such a structure is the same as a
right action of the monoid `G(S)` on the set `X(S)`, natural in the commutative `R`-algebra `S`.
Here `S` is in `Type (max v w)` for `H : Type v` and `A : Type w`, because the universal pair of
points has values in `A ⊗[R] H`. A function on `X` is a coinvariant exactly when it is constant
under all these actions.

This is the way to construct the coaction of a group on a scheme which is given by its functor of
points. The main example is the space of `1`-cocycles of a discrete group with values in `G`, with
the action of `G` by change of gauge.

## Main definitions

* `AlgHom.pointAct`: the action of `G(S)` on `X(S)` for a comodule algebra.
* `TauCeti.ComoduleAlgebra.rationalPointAct`: the left action of `G(R)` on `A` by algebra
  homomorphisms.
* `TauCeti.ComoduleAlgebra.NaturalAction`: a natural right action of `G(S)` on `X(S)`.
* `TauCeti.ComoduleAlgebra.NaturalAction.toComoduleAlgebra`: its comodule algebra.
* `TauCeti.ComoduleAlgebra.equivNaturalAction`: the two notions are equivalent.

## Main results

* `TauCeti.ComoduleAlgebra.pointAct_apply_of_mem_coinvariants`: a coinvariant is invariant on
  points.
* `AlgHom.pointAct_mem_of_coact_mem`: the monoid acts on the points of the closed subscheme of a
  stable ideal.
* `AlgHom.pointAct_comp`: an equivariant algebra map induces an equivariant map on points.
* `BialgHom.pointAct_corestrict`: the action on points through a homomorphism of monoids.
* `TauCeti.ComoduleAlgebra.mem_coinvariants_iff_forall_pointAct`: the coinvariants are the
  functions which are invariant on points with values in every commutative `R`-algebra in
  `Type (max v w)`.
* `WithConv.toLinearMap_rationalPointAct`: the linear map of the action of a rational point is its
  convolution action on the comodule `A`.
* `TauCeti.ComoduleAlgebra.mem_coinvariants_iff_forall_rationalPointAct`: if a family of rational
  points separates the functions on `Spec H` and `A` is projective over `R`, then the coinvariants
  are the elements that these points fix.
* `AlgHom.map_rationalPointAct`: an equivariant algebra map commutes with the action of the rational
  points.

## References

* J. S. Milne, *Algebraic Groups* (2017), §§4.a and 4.e.
* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Section VIII.3](https://arxiv.org/abs/2102.13459)
-/

public section

open WithConv
open Algebra.TensorProduct (includeLeft includeRight lift_comp_lTensor_counit
  lift_comp_lTensor_comul lift_comp_assoc_comp_rTensor)
open scoped TensorProduct

namespace TauCeti.ComoduleAlgebra

open Comodule (coact)

universe v w

section PointAct

variable {R H A S T : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H]
  [Semiring A] [Algebra R A] [CommSemiring S] [Algebra R S] [CommSemiring T] [Algebra R T]

variable [ComoduleAlgebra R H A]

/-- The right action of a point `g` of `Spec H` on a point `p` of `Spec A`, for a comodule algebra
`A`: the function `a` takes the value `∑ p a₀ * g a₁` at `p · g`. -/
noncomputable def _root_.AlgHom.pointAct (p : A →ₐ[R] S) (g : WithConv (H →ₐ[R] S)) : A →ₐ[R] S :=
  (Algebra.TensorProduct.lift p g.ofConv fun _ _ ↦ .all _ _).comp (coactAlgHom R H A)

/-- The translate of a point as a composite of algebra homomorphisms. -/
theorem _root_.AlgHom.pointAct_def (p : A →ₐ[R] S) (g : WithConv (H →ₐ[R] S)) :
    p.pointAct g =
      (Algebra.TensorProduct.lift p g.ofConv fun _ _ ↦ .all _ _).comp (coactAlgHom R H A) :=
  (rfl)

theorem _root_.AlgHom.pointAct_apply (p : A →ₐ[R] S) (g : WithConv (H →ₐ[R] S)) (a : A) :
    p.pointAct g a =
      Algebra.TensorProduct.lift p g.ofConv (fun _ _ ↦ .all _ _) (coact (R := R) (C := H) a) := by
  rw [AlgHom.pointAct, AlgHom.comp_apply, coactAlgHom_apply]

/-- A coinvariant has the same value at a point and at each translate of this point. The values may
be in any commutative algebra, in any universe. -/
@[simp]
theorem pointAct_apply_of_mem_coinvariants {a : A} (ha : a ∈ coinvariants R H A) (p : A →ₐ[R] S)
    (g : WithConv (H →ₐ[R] S)) : p.pointAct g a = p a := by
  rw [AlgHom.pointAct_apply, mem_coinvariants.mp ha]
  simp

/-- The action on points is natural in the algebra of values. -/
theorem _root_.AlgHom.comp_pointAct (φ : S →ₐ[R] T) (p : A →ₐ[R] S) (g : WithConv (H →ₐ[R] S)) :
    φ.comp (p.pointAct g) = (φ.comp p).pointAct (AlgHom.mapValue φ g) := by
  rw [AlgHom.pointAct_def, AlgHom.pointAct_def, ← AlgHom.comp_assoc, AlgHom.mapValue_apply,
    ofConv_toConv]
  congr 1
  exact Algebra.TensorProduct.comp_productMap p g.ofConv φ

/-- The action on points is natural in the comodule algebra: an equivariant algebra map `φ : B → A`
induces an equivariant map from the points of `A` to those of `B`. -/
theorem _root_.AlgHom.pointAct_comp {B : Type*} [Semiring B] [Algebra R B] [ComoduleAlgebra R H B]
    (p : A →ₐ[R] S) (g : WithConv (H →ₐ[R] S)) {φ : B →ₐ[R] A}
    (hφ : ∀ b : B, coact (R := R) (C := H) (φ b) =
      Algebra.TensorProduct.map φ (AlgHom.id R H) (coact (R := R) (C := H) b)) :
    (p.comp φ).pointAct g = (p.pointAct g).comp φ := by
  ext b
  have h := AlgHom.productMap_comp_map p g.ofConv φ (AlgHom.id R H)
  rw [AlgHom.comp_id] at h
  rw [AlgHom.pointAct_apply, AlgHom.comp_apply, AlgHom.pointAct_apply, hφ]
  exact (DFunLike.congr_fun h (coact (R := R) (C := H) b)).symm

/-- The convolution unit fixes every point. -/
@[simp]
theorem _root_.AlgHom.pointAct_one (p : A →ₐ[R] S) : p.pointAct (1 : WithConv (H →ₐ[R] S)) = p := by
  ext a
  have h1 := LinearMap.congr_fun (lift_comp_lTensor_counit (H := H) p) (coact a)
  rw [LinearMap.comp_apply, Comodule.lTensor_counit_coact] at h1
  rw [AlgHom.pointAct_apply]
  exact h1.symm.trans (by simp)

/-- In this right action, acting by `g * h` acts first by `g` and then by `h`. -/
theorem _root_.AlgHom.pointAct_mul (p : A →ₐ[R] S) (g h : WithConv (H →ₐ[R] S)) :
    p.pointAct (g * h) = (p.pointAct g).pointAct h := by
  ext a
  have h1 := LinearMap.congr_fun (lift_comp_lTensor_comul p g h) (coact a)
  have h2 := LinearMap.congr_fun
    (lift_comp_assoc_comp_rTensor p g.ofConv h.ofConv (coactAlgHom R H A)) (coact a)
  have hc := congrArg (Algebra.TensorProduct.lift p
    (Algebra.TensorProduct.lift g.ofConv h.ofConv fun _ _ ↦ .all _ _) fun _ _ ↦ .all _ _)
    (Comodule.coassoc_apply (R := R) (C := H) a)
  rw [toLinearMap_coactAlgHom, ← AlgHom.pointAct_def p g] at h2
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply] at h1 h2
  rw [AlgHom.pointAct_apply, AlgHom.pointAct_apply]
  rw [← h1, ← hc]
  exact h2

/-- **Points of a stable closed subscheme.** Let the coaction send `a` into the extension of the
ideal `J` to `A ⊗ H`, for example `a ∈ J` with `J` stable. If the point `p` maps `J` into the ideal
`I`, then each translate of `p` maps `a` into `I`. For `I = ⊥` and a stable ideal `J`, this says
that the monoid acts on the points of the closed subscheme `V(J)`. -/
theorem _root_.AlgHom.pointAct_mem_of_coact_mem {J : Ideal A} {a : A}
    (ha : coact (R := R) (C := H) a ∈
      J.map (S := A ⊗[R] H) (includeLeft : A →ₐ[R] A ⊗[R] H))
    (p : A →ₐ[R] S) (g : WithConv (H →ₐ[R] S)) {I : Ideal S} (hJ : ∀ b ∈ J, p b ∈ I) :
    p.pointAct g a ∈ I := by
  rw [AlgHom.pointAct_apply]
  refine (Ideal.map_le_iff_le_comap (K := I.comap (Algebra.TensorProduct.lift p g.ofConv
    fun _ _ ↦ .all _ _))).mpr (fun b hb ↦ ?_) ha
  simpa using hJ b hb

/-- A point `g` of `Spec K` acts on `Spec A` through a homomorphism `Spec K → Spec H` in the same
way as its image in `Spec H`. -/
theorem _root_.BialgHom.pointAct_corestrict {K : Type*} [Semiring K] [Bialgebra R K]
    (f : H →ₐc[R] K) (p : A →ₐ[R] S) (g : WithConv (K →ₐ[R] S)) :
    letI := Corestrict (A := A) f
    p.pointAct g = p.pointAct (BialgHom.mapDomain f g) := by
  let := Corestrict (A := A) f
  rw [AlgHom.pointAct_def, corestrict_coactAlgHom, AlgHom.pointAct_def, ← AlgHom.comp_assoc]
  congr 1
  ext <;> simp [BialgHom.mapDomain_apply]

end PointAct

section StableIdeal

variable {R H A : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H] [Semiring A]
  [Algebra R A] [ComoduleAlgebra R H A]

/-- Translation preserves the vanishing of a point on a stable ideal. -/
theorem le_ker_pointAct {J : Ideal A}
    (hJ : ∀ b : A, b ∈ J → Comodule.coact (R := R) (C := H) b ∈
      J.map (Algebra.TensorProduct.includeLeft : A →ₐ[R] TensorProduct R A H))
    {S : Type*} [CommSemiring S] [Algebra R S] (p : A →ₐ[R] S)
    (g : WithConv (H →ₐ[R] S)) (hp : J ≤ RingHom.ker (p : A →+* S)) :
    J ≤ RingHom.ker (p.pointAct g : A →+* S) := by
  let f := Algebra.TensorProduct.lift p g.ofConv fun _ _ ↦ Commute.all _ _
  have hf : J.map (Algebra.TensorProduct.includeLeft : A →ₐ[R] TensorProduct R A H) ≤
      RingHom.ker (f : TensorProduct R A H →+* S) := by
    refine Ideal.map_le_iff_le_comap.mpr fun b hb ↦ ?_
    exact (AlgHom.congr_fun
      (Algebra.TensorProduct.lift_comp_includeLeft p g.ofConv (fun _ _ ↦ .all _ _)) b).trans
        (hp hb)
  intro b hb
  exact (AlgHom.pointAct_apply p g b).trans
    (hf (hJ b hb))

end StableIdeal

section RationalPoint

variable {R H A : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H] [CommSemiring A]
  [Algebra R A] [ComoduleAlgebra R H A]

variable (R H A) in
/-- The left action of the points `g` of `Spec H` with values in `R` on a commutative comodule
algebra `A` by algebra homomorphisms: `g` sends `a` to `∑ a₀ * g a₁`. It is the translation of
functions along the right action of `Spec H` on `Spec A`. -/
noncomputable def rationalPointAct : WithConv (H →ₐ[R] R) →* (A →ₐ[R] A) where
  toFun g := (AlgHom.id R A).pointAct (AlgHom.mapValue (Algebra.ofId R A) g)
  map_one' := by
    rw [map_one, AlgHom.pointAct_one]
    exact AlgHom.ext fun a ↦ (AlgHom.one_apply a).symm
  map_mul' g h := by
    refine Eq.trans ?_ (AlgHom.ext fun a ↦ (AlgHom.mul_apply _ _ a).symm : AlgHom.comp _ _ = _)
    rw [map_mul, AlgHom.pointAct_mul, AlgHom.comp_pointAct, AlgHom.comp_id,
      AlgHom.mapValue_mapValue_ofId]

/-- The action of a rational point is its action on the universal point of `Spec A`. -/
theorem _root_.WithConv.rationalPointAct_def (g : WithConv (H →ₐ[R] R)) :
    rationalPointAct R H A g =
      (AlgHom.id R A).pointAct (AlgHom.mapValue (Algebra.ofId R A) g) :=
  (rfl)

/-- The value of the action: apply the point to the second factor of the coaction. -/
theorem _root_.WithConv.rationalPointAct_apply (g : WithConv (H →ₐ[R] R)) (a : A) :
    rationalPointAct R H A g a =
      Algebra.TensorProduct.lift (AlgHom.id R A) ((Algebra.ofId R A).comp g.ofConv)
        (fun _ _ ↦ .all _ _) (coact (R := R) (C := H) a) := by
  rw [rationalPointAct_def, AlgHom.pointAct_apply, AlgHom.mapValue_apply, ofConv_toConv]

/-- The value of a translated function at a point `p` is the value of the function at the translate
of `p`. -/
@[simp]
theorem _root_.AlgHom.comp_rationalPointAct {S : Type*} [CommSemiring S] [Algebra R S]
    (p : A →ₐ[R] S) (g : WithConv (H →ₐ[R] R)) :
    p.comp (rationalPointAct R H A g) = p.pointAct (AlgHom.mapValue (Algebra.ofId R S) g) := by
  rw [rationalPointAct_def, AlgHom.comp_pointAct, AlgHom.comp_id,
    AlgHom.mapValue_mapValue_ofId]

/-- A rational point fixes the coinvariants. -/
@[simp]
theorem rationalPointAct_apply_of_mem_coinvariants {a : A} (ha : a ∈ coinvariants R H A)
    (g : WithConv (H →ₐ[R] R)) : rationalPointAct R H A g a = a := by
  rw [rationalPointAct_def, pointAct_apply_of_mem_coinvariants ha, AlgHom.id_apply]

/-- As a linear map, the action of a rational point on a comodule algebra is its convolution action
on the underlying comodule. So the results on the convolution action, and for a Hopf algebra those
on `Comodule.basePointsRepresentation`, apply to it. -/
theorem _root_.WithConv.toLinearMap_rationalPointAct (g : WithConv (H →ₐ[R] R)) :
    (rationalPointAct R H A g).toLinearMap =
      Comodule.convolutionAction (R := R) (C := H) (M := A) (toConv g.ofConv.toLinearMap) := by
  have h : (Algebra.TensorProduct.lift (AlgHom.id R A) ((Algebra.ofId R A).comp g.ofConv)
      fun _ _ ↦ .all _ _).toLinearMap = LinearMap.tensorComponent g.ofConv.toLinearMap :=
    TensorProduct.ext' fun a x ↦ by simp [Algebra.smul_def, mul_comm]
  ext a
  rw [AlgHom.toLinearMap_apply, rationalPointAct_apply, Comodule.convolutionAction_apply,
    ofConv_toConv, ← h, AlgHom.toLinearMap_apply]

/-- An equivariant algebra map commutes with the action of the rational points. -/
theorem _root_.AlgHom.map_rationalPointAct {B : Type*} [CommSemiring B] [Algebra R B]
    [ComoduleAlgebra R H B] (φ : A →ₐ[R] B)
    (hφ : ∀ a : A, coact (R := R) (C := H) (φ a) =
      Algebra.TensorProduct.map φ (AlgHom.id R H) (coact (R := R) (C := H) a))
    (g : WithConv (H →ₐ[R] R)) (a : A) :
    φ (rationalPointAct R H A g a) = rationalPointAct R H B g (φ a) := by
  simpa only [← toLinearMap_rationalPointAct, AlgHom.toLinearMap_apply,
    AlgHom.toComoduleHom_apply] using
    (φ.toComoduleHom hφ).map_convolutionAction (toConv g.ofConv.toLinearMap) a

end RationalPoint

/-- **Coinvariants and a separating family of rational points.** Let `p` be a family of rational
points of `Spec H` that separates the elements of `H`. Then an element of a commutative comodule
algebra that is projective as an `R`-module is a coinvariant if and only if each point of the family
fixes it. This is `Comodule.coact_eq_tmul_one_iff_forall_convolutionAction_eq` for the comodule
`A`. -/
theorem mem_coinvariants_iff_forall_rationalPointAct {R H A ι : Type*} [CommSemiring R]
    [Semiring H] [Bialgebra R H] [CommRing A] [Algebra R A] [ComoduleAlgebra R H A]
    [Module.Projective R A] {p : ι → WithConv (H →ₐ[R] R)}
    (hp : ∀ x, (∀ i, (p i).ofConv x = 0) → x = 0) {a : A} :
    a ∈ coinvariants R H A ↔ ∀ i, rationalPointAct R H A (p i) a = a := by
  rw [mem_coinvariants, Comodule.coact_eq_tmul_one_iff_forall_convolutionAction_eq hp]
  simp only [← toLinearMap_rationalPointAct, AlgHom.toLinearMap_apply]

variable (R : Type*) (H : Type v) (A : Type w) [CommSemiring R] [CommSemiring H] [Bialgebra R H]
  [CommSemiring A] [Algebra R A]

variable {R H A} in
/-- The coaction is the action of the universal point of `Spec H` on the universal point of
`Spec A`. -/
@[simp]
theorem pointAct_includeLeft_includeRight [ComoduleAlgebra R H A] :
    (includeLeft : A →ₐ[R] A ⊗[R] H).pointAct (toConv includeRight) = coactAlgHom R H A := by
  simp only [AlgHom.pointAct_def, Algebra.TensorProduct.lift_includeLeft_includeRight,
    AlgHom.id_comp]

/-- **Coinvariants are the invariant functions on points.** -/
theorem mem_coinvariants_iff_forall_pointAct [ComoduleAlgebra R H A] {a : A} :
    a ∈ coinvariants R H A ↔
      ∀ (S : Type max v w) [CommSemiring S] [Algebra R S] (p : A →ₐ[R] S)
        (g : WithConv (H →ₐ[R] S)), p.pointAct g a = p a := by
  refine ⟨fun h _ _ _ p g ↦ pointAct_apply_of_mem_coinvariants h p g, fun h ↦ ?_⟩
  rw [mem_coinvariants]
  have h := h (A ⊗[R] H) includeLeft (toConv includeRight)
  rwa [pointAct_includeLeft_includeRight, coactAlgHom_apply] at h

/-- A **natural right action** of the affine monoid scheme `Spec H` on `Spec A`: an action of the
monoid of `S`-points of `Spec H` on the set of `S`-points of `Spec A`, natural in the commutative
`R`-algebra `S`. The algebras `S` are in `Type (max v w)`, because the universal pair of points has
values in `A ⊗[R] H`. -/
structure NaturalAction where
  /-- The action `p · g` on points with values in `S`. -/
  act {S : Type max v w} [CommSemiring S] [Algebra R S] (p : A →ₐ[R] S)
    (g : WithConv (H →ₐ[R] S)) : A →ₐ[R] S
  /-- The unit acts as the identity. -/
  act_one {S : Type max v w} [CommSemiring S] [Algebra R S] (p : A →ₐ[R] S) : act p 1 = p
  /-- A product acts as the composite. -/
  act_mul {S : Type max v w} [CommSemiring S] [Algebra R S] (p : A →ₐ[R] S)
    (g h : WithConv (H →ₐ[R] S)) : act p (g * h) = act (act p g) h
  /-- The action is natural in the algebra of values. -/
  comp_act {S T : Type max v w} [CommSemiring S] [Algebra R S] [CommSemiring T] [Algebra R T]
    (φ : S →ₐ[R] T) (p : A →ₐ[R] S) (g : WithConv (H →ₐ[R] S)) :
    φ.comp (act p g) = act (φ.comp p) (AlgHom.mapValue φ g)

namespace NaturalAction

attribute [simp] act_one

variable {R H A} (α : NaturalAction R H A)

/-- The coaction of a natural action: the universal point of `Spec H` acts on the universal point
of `Spec A`. -/
noncomputable def coactAlgHom : A →ₐ[R] A ⊗[R] H :=
  α.act includeLeft (toConv includeRight)

theorem coactAlgHom_def : α.coactAlgHom = α.act includeLeft (toConv includeRight) :=
  (rfl)

/-- A natural action is determined by its coaction. -/
theorem act_eq_lift_comp_coactAlgHom {S : Type max v w} [CommSemiring S] [Algebra R S]
    (p : A →ₐ[R] S) (g : WithConv (H →ₐ[R] S)) :
    α.act p g =
      (Algebra.TensorProduct.lift p g.ofConv fun _ _ ↦ .all _ _).comp α.coactAlgHom := by
  rw [coactAlgHom, α.comp_act, AlgHom.mapValue_apply, ofConv_toConv]
  rw [Algebra.TensorProduct.lift_comp_includeLeft, Algebra.TensorProduct.lift_comp_includeRight',
    toConv_ofConv]

/-- Two natural actions with the same coaction are equal. -/
@[ext]
theorem ext_coactAlgHom {α β : NaturalAction R H A}
    (h : α.coactAlgHom = β.coactAlgHom) : α = β := by
  have he : @α.act = @β.act := by
    funext S _ _ p g
    rw [act_eq_lift_comp_coactAlgHom, act_eq_lift_comp_coactAlgHom, h]
  cases α
  cases β
  congr

private theorem lTensor_counit_coactAlgHom :
    Coalgebra.counit.lTensor A ∘ₗ α.coactAlgHom.toLinearMap = (TensorProduct.mk R A R).flip 1 := by
  ext a
  have h := AlgHom.congr_fun (α.act_one (includeLeft : A →ₐ[R] A ⊗[R] H)) a
  rw [act_eq_lift_comp_coactAlgHom, AlgHom.comp_apply] at h
  have h1 := LinearMap.congr_fun
    (lift_comp_lTensor_counit (H := H) (includeLeft : A →ₐ[R] A ⊗[R] H)) (α.coactAlgHom a)
  have h2 : Coalgebra.counit.lTensor A ∘ₗ (Algebra.TensorProduct.lift
      (includeLeft : A →ₐ[R] A ⊗[R] H) (Algebra.ofId R _) fun _ _ ↦ .all _ _).toLinearMap = .id :=
    TensorProduct.ext' fun a r ↦ by
      simp [Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one, ← TensorProduct.tmul_smul]
  have h3 := LinearMap.congr_fun h2 (Coalgebra.counit.lTensor A (α.coactAlgHom a))
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.id_apply] at h1 h3 ⊢
  rw [← h3, h1, h]
  simp

private theorem coassoc_coactAlgHom :
    TensorProduct.assoc R A H H ∘ₗ α.coactAlgHom.toLinearMap.rTensor H ∘ₗ
        α.coactAlgHom.toLinearMap =
      Coalgebra.comul.lTensor A ∘ₗ α.coactAlgHom.toLinearMap := by
  ext a
  -- Two points of `Spec H` and one of `Spec A` with values in `A ⊗ (H ⊗ H)`.
  let p : A →ₐ[R] A ⊗[R] (H ⊗[R] H) := includeLeft
  let g : H →ₐ[R] A ⊗[R] (H ⊗[R] H) := includeRight.comp includeLeft
  let g' : H →ₐ[R] A ⊗[R] (H ⊗[R] H) := includeRight.comp includeRight
  have h := AlgHom.congr_fun (α.act_mul p (toConv g) (toConv g')) a
  rw [act_eq_lift_comp_coactAlgHom, act_eq_lift_comp_coactAlgHom, act_eq_lift_comp_coactAlgHom] at h
  have h1 := LinearMap.congr_fun (lift_comp_lTensor_comul p (toConv g) (toConv g'))
    (α.coactAlgHom a)
  have h2 := LinearMap.congr_fun (lift_comp_assoc_comp_rTensor p g g' α.coactAlgHom)
    (α.coactAlgHom a)
  have hid : Algebra.TensorProduct.lift p (Algebra.TensorProduct.lift g g' fun _ _ ↦ .all _ _)
      (fun _ _ ↦ .all _ _) = AlgHom.id R _ := by
    have hinner : Algebra.TensorProduct.lift g g' (fun _ _ ↦ .all _ _) =
        (includeRight : H ⊗[R] H →ₐ[R] A ⊗[R] (H ⊗[R] H)) :=
      AlgHom.productMap_comp_includeLeft_includeRight _
    rw [hinner]
    exact Algebra.TensorProduct.lift_includeLeft_includeRight
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, hid,
    AlgHom.id_apply] at h1 h2 ⊢
  simp only [AlgHom.comp_apply] at h
  rw [h2, ← h, ← h1]

/-- The comodule algebra of a natural right action on points. -/
@[instance_reducible]
noncomputable def toComoduleAlgebra : ComoduleAlgebra R H A where
  coact := α.coactAlgHom.toLinearMap
  coassoc := by exact α.coassoc_coactAlgHom
  lTensor_counit_comp_coact := by exact α.lTensor_counit_coactAlgHom
  coact_one := map_one α.coactAlgHom
  coact_mul := map_mul α.coactAlgHom

@[simp]
theorem coact_toComoduleAlgebra (a : A) :
    letI := α.toComoduleAlgebra
    coact (R := R) (C := H) a = α.coactAlgHom a :=
  (rfl)

@[simp]
theorem coactAlgHom_toComoduleAlgebra :
    letI := α.toComoduleAlgebra
    ComoduleAlgebra.coactAlgHom R H A = α.coactAlgHom :=
  letI := α.toComoduleAlgebra
  AlgHom.ext fun a ↦ ComoduleAlgebra.coactAlgHom_apply a

/-- The comodule algebra of a natural action gives back the action. -/
@[simp]
theorem pointAct_toComoduleAlgebra {S : Type max v w} [CommSemiring S] [Algebra R S]
    (p : A →ₐ[R] S) (g : WithConv (H →ₐ[R] S)) :
    letI := α.toComoduleAlgebra
    p.pointAct g = α.act p g := by
  let := α.toComoduleAlgebra
  rw [AlgHom.pointAct_def, coactAlgHom_toComoduleAlgebra, act_eq_lift_comp_coactAlgHom]

end NaturalAction

/-- **Comodule algebra structures are natural actions on points.** -/
noncomputable def equivNaturalAction : ComoduleAlgebra R H A ≃ NaturalAction R H A where
  toFun _ :=
    { act := AlgHom.pointAct
      act_one := AlgHom.pointAct_one
      act_mul := AlgHom.pointAct_mul
      comp_act := AlgHom.comp_pointAct }
  invFun α := α.toComoduleAlgebra
  left_inv c := by
    refine ComoduleAlgebra.ext (Comodule.ext (LinearMap.ext fun a ↦ ?_))
    exact (AlgHom.congr_fun (pointAct_includeLeft_includeRight (R := R) (H := H) (A := A)) a).trans
      (coactAlgHom_apply a)
  right_inv α := NaturalAction.ext_coactAlgHom <|
    (NaturalAction.coactAlgHom_def _).trans <|
      (α.pointAct_toComoduleAlgebra _ _).trans α.coactAlgHom_def.symm

@[simp]
theorem equivNaturalAction_apply_act (c : ComoduleAlgebra R H A) {S : Type max v w}
    [CommSemiring S] [Algebra R S] (p : A →ₐ[R] S) (g : WithConv (H →ₐ[R] S)) :
    (equivNaturalAction R H A c).act p g = p.pointAct g :=
  (rfl)

@[simp]
theorem equivNaturalAction_symm_apply (α : NaturalAction R H A) :
    (equivNaturalAction R H A).symm α = α.toComoduleAlgebra :=
  (rfl)

end TauCeti.ComoduleAlgebra
