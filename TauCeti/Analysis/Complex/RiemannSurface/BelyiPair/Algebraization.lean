/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.BelyiPair.Automorphism
public import TauCeti.Analysis.Complex.RiemannSurface.BelyiPair.Hom
public import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Place
public import TauCeti.FieldTheory.FunctionField.Belyi.Bundled
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.AlgHom
import TauCeti.RingTheory.IntegralClosure.IntegrallyClosed

/-!
# The algebraic function field of an analytic Belyi pair

* `TauCeti.AnalyticBelyiPair.toAlgebraicBelyiPair` gives the meromorphic function field of an
  analytic Belyi pair as an algebraic Belyi pair over `ℂ`. The three-point branch condition
  uses `MeromorphicFunction.place_surjective` and `MeromorphicFunction.ramificationIdx_place`.
* `TauCeti.AnalyticBelyiPair.toAlgebraicBelyiPair_algebraMap` identifies the algebra map
  with `MeromorphicFunction.comap` via `MeromorphicFunction.ratFuncEquiv`.
* `TauCeti.AnalyticBelyiPair.finrank_toAlgebraicBelyiPair` identifies the two degrees using
  `MeromorphicFunction.finrank_ratFunc_eq_degree`.

Algebraization is a fully faithful contravariant functor. A morphism `f : P → Q` of analytic Belyi
pairs pulls meromorphic functions back to a `ℂ(t)`-algebra map of function fields
(`TauCeti.AnalyticBelyiPair.Hom.toAlgHom`). Conversely, a `ℂ(t)`-algebra map of function fields
has a continuous point map (`MeromorphicFunction.pointMap`), which lies over the sphere because it
respects the coordinate `t`. A continuous map over the sphere is a morphism of analytic Belyi
pairs.

* `TauCeti.AnalyticBelyiPair.homEquivAlgHom`: morphisms `P → Q` of analytic Belyi pairs are the
  `ℂ(t)`-algebra maps from the function field of `Q` to that of `P`.
* `TauCeti.AnalyticBelyiPair.isoEquivAlgEquiv`: isomorphisms `P ≅ Q` are the `ℂ(t)`-algebra
  isomorphisms from the function field of `Q` to that of `P`.
* `TauCeti.AnalyticBelyiPair.isoMulEquivAlgEquiv`: the automorphism group of `P` is the opposite
  of the automorphism group of its function field over `ℂ(t)`.
* `TauCeti.AnalyticBelyiPair.toAlgebraicBelyiPairIsoClass_injective`: analytic Belyi pairs with
  isomorphic function fields over `ℂ(t)` are isomorphic.

## References

* E. Girondo and G. González-Diez, *Introduction to Compact Riemann Surfaces and Dessins
  d'Enfants*, LMS Student Texts 79, CUP, 2012, Remark 1.94, Corollary 1.93(iv) and
  Proposition 1.95.
-/

public noncomputable section

open Function OnePoint

namespace TauCeti
namespace RiemannSurface

/-- Under the identification of the places of `ℂ(t)` with the points of the sphere, the three
marked places correspond to the three marked points. -/
@[simp]
theorem MeromorphicFunction.map_place_mem_zeroOneInfty_iff {y : OnePoint ℂ} :
    (MeromorphicFunction.place y).map MeromorphicFunction.ratFuncEquiv.symm ∈
      Place.zeroOneInfty ℂ ↔ y ∈ ThricePuncturedSphere.marked := by
  cases y with
  | infty =>
    simp only [MeromorphicFunction.map_place_infty, Place.infty_mem_zeroOneInfty,
      ThricePuncturedSphere.mem_marked, or_true]
  | coe a =>
    simp only [MeromorphicFunction.map_place_coe,
      Place.adicOfIrreducible_X_sub_C_mem_zeroOneInfty_iff, ThricePuncturedSphere.mem_marked,
      OnePoint.coe_eq_coe, OnePoint.coe_ne_infty, or_false]

end RiemannSurface

namespace AnalyticBelyiPair

open RiemannSurface RiemannSurface.MeromorphicFunction

/-- The algebraic Belyi pair associated to an analytic Belyi pair. Its field is the field of
meromorphic functions on the surface and its `ℂ(t)`-algebra structure is pullback along `β`. -/
def toAlgebraicBelyiPair (P : AnalyticBelyiPair.{0}) : AlgebraicBelyiPair ℂ :=
  letI := ((comap P.β P.β.holomorphic P.β.nonconstant).comp
    ratFuncEquiv.toAlgHom).toRingHom.toAlgebra
  haveI := isScalarTower_ratFunc P.β rfl
  haveI := finiteDimensional_ratFunc P.β rfl
  { carrier := MeromorphicFunction P.X
    isAlgebraicBelyiPair := ⟨isIntegrallyClosedIn_of_isAlgClosed,
      fun {Q} hQ ↦ (place_surjective Q).elim fun x hx ↦
        have hrestrict := restrict_place P.β rfl x
        have hval : P.β x ∉ P.β.branchValues := fun hy ↦
          have hplace := map_place_mem_zeroOneInfty_iff.mpr (P.branchValues_subset hy)
          hQ (hx ▸ hrestrict.symm ▸ hplace)
        hx ▸ (ramificationIdx_place P.β rfl x).trans
          ((P.β.notMem_branchValues_iff _).mp hval x rfl)⟩ }

/-- The underlying `ℂ`-algebra of the algebraic Belyi pair is the meromorphic function field. -/
def toAlgebraicBelyiPairEquiv (P : AnalyticBelyiPair.{0}) :
    P.toAlgebraicBelyiPair ≃ₐ[ℂ] MeromorphicFunction P.X :=
  AlgEquiv.refl

/-- The rational function field acts on the algebraization by pullback along the analytic map. -/
@[simp]
theorem toAlgebraicBelyiPair_algebraMap (P : AnalyticBelyiPair.{0}) (r : RatFunc ℂ) :
    P.toAlgebraicBelyiPairEquiv (algebraMap (RatFunc ℂ) P.toAlgebraicBelyiPair r) =
      comap P.β P.β.holomorphic P.β.nonconstant (ratFuncEquiv r) :=
  (rfl)

/-- The inverse identification sends a pulled-back rational function to the corresponding
element of the algebraic Belyi pair. -/
@[simp]
theorem toAlgebraicBelyiPairEquiv_symm_comap (P : AnalyticBelyiPair.{0}) (r : RatFunc ℂ) :
    P.toAlgebraicBelyiPairEquiv.symm (comap P.β P.β.holomorphic P.β.nonconstant (ratFuncEquiv r)) =
      algebraMap (RatFunc ℂ) P.toAlgebraicBelyiPair r :=
  (P.toAlgebraicBelyiPairEquiv.symm_apply_eq).mpr (P.toAlgebraicBelyiPair_algebraMap r).symm

/-- Algebraization preserves the degree of an analytic Belyi pair. -/
@[simp]
theorem finrank_toAlgebraicBelyiPair (P : AnalyticBelyiPair.{0}) :
    Module.finrank (RatFunc ℂ) P.toAlgebraicBelyiPair = degree P.β := by
  let : Algebra (RatFunc ℂ) (MeromorphicFunction P.X) := P.toAlgebraicBelyiPair.algebraRatFunc
  exact finrank_ratFunc_eq_degree P.β rfl

/-- Two elements of the algebraization are equal when the meromorphic functions they are take the
same value at every point. -/
@[ext]
theorem toAlgebraicBelyiPair_ext {P : AnalyticBelyiPair.{0}} {g h : P.toAlgebraicBelyiPair}
    (H : ∀ x, P.toAlgebraicBelyiPairEquiv g x = P.toAlgebraicBelyiPairEquiv h x) : g = h :=
  P.toAlgebraicBelyiPairEquiv.injective (MeromorphicFunction.ext H)

/-! ### Morphisms -/

section Hom

variable {P Q R : AnalyticBelyiPair.{0}}

/-- A morphism of analytic Belyi pairs takes two distinct values. -/
private theorem Hom.exists_apply_ne (f : P.Hom Q) : ∃ x₁ x₂, f x₁ ≠ f x₂ := by
  simpa using f.toFiniteHolomorphicMap.nonconstant

/-- **Algebraization of a morphism**: a morphism `f : P → Q` of analytic Belyi pairs pulls
meromorphic functions on the surface of `Q` back to the surface of `P`, a `ℂ(t)`-algebra map of
function fields in the opposite direction. -/
def Hom.toAlgHom (f : P.Hom Q) : Q.toAlgebraicBelyiPair →ₐ[RatFunc ℂ] P.toAlgebraicBelyiPair where
  toRingHom := (P.toAlgebraicBelyiPairEquiv.symm.toAlgHom.comp
    ((comap f f.holomorphic f.exists_apply_ne).comp Q.toAlgebraicBelyiPairEquiv.toAlgHom)).toRingHom
  commutes' r := by ext; simp

/-- The algebraization of a morphism `f` sends a meromorphic function `g` to `g ∘ f`. -/
@[simp]
theorem Hom.toAlgebraicBelyiPairEquiv_toAlgHom_apply (f : P.Hom Q) (g : Q.toAlgebraicBelyiPair)
    (x : P.X) :
    P.toAlgebraicBelyiPairEquiv (f.toAlgHom g) x = Q.toAlgebraicBelyiPairEquiv g (f x) := by
  simp [toAlgHom]

/-- Algebraization sends the identity morphism to the identity. -/
@[simp]
theorem Hom.toAlgHom_id : (Hom.id P).toAlgHom = AlgHom.id (RatFunc ℂ) P.toAlgebraicBelyiPair := by
  ext; simp

/-- **Functoriality of algebraization**: it sends a composite of morphisms to the composite of
their algebraizations, in the opposite order. -/
@[simp]
theorem Hom.toAlgHom_comp (g : Q.Hom R) (f : P.Hom Q) :
    (g.comp f).toAlgHom = f.toAlgHom.comp g.toAlgHom := by
  ext; simp

/-- A `ℂ(t)`-algebra map of the algebraizations, as a `ℂ`-algebra map of fields of meromorphic
functions. -/
private def meromorphicAlgHom (σ : Q.toAlgebraicBelyiPair →ₐ[RatFunc ℂ] P.toAlgebraicBelyiPair) :
    MeromorphicFunction Q.X →ₐ[ℂ] MeromorphicFunction P.X :=
  P.toAlgebraicBelyiPairEquiv.toAlgHom.comp
    ((σ.restrictScalars ℂ).comp Q.toAlgebraicBelyiPairEquiv.symm.toAlgHom)

private theorem meromorphicAlgHom_apply
    (σ : Q.toAlgebraicBelyiPair →ₐ[RatFunc ℂ] P.toAlgebraicBelyiPair)
    (g : MeromorphicFunction Q.X) :
    meromorphicAlgHom σ g = P.toAlgebraicBelyiPairEquiv (σ (Q.toAlgebraicBelyiPairEquiv.symm g)) :=
  (rfl)

/-- The point map of a `ℂ(t)`-algebra map of the algebraizations lies over the sphere: evaluate
the defining property of the point map on the coordinate `t` pulled back to `Q`. -/
private theorem β_pointMap_meromorphicAlgHom
    (σ : Q.toAlgebraicBelyiPair →ₐ[RatFunc ℂ] P.toAlgebraicBelyiPair) (x : P.X) :
    Q.β (pointMap (meromorphicAlgHom σ) x) = P.β x := by
  have h := apply_pointMap (meromorphicAlgHom σ)
    (Q.toAlgebraicBelyiPairEquiv (algebraMap (RatFunc ℂ) Q.toAlgebraicBelyiPair RatFunc.X)) x
  rwa [meromorphicAlgHom_apply, AlgEquiv.symm_apply_apply, AlgHom.commutes,
    toAlgebraicBelyiPair_algebraMap, toAlgebraicBelyiPair_algebraMap, comap_apply, comap_apply,
    ratFuncEquiv_X, coordinate_apply, coordinate_apply] at h

/-- **The morphism of a `ℂ(t)`-algebra map of function fields**: a `ℂ(t)`-algebra map from the
function field of `Q` to that of `P` is the algebraization of a morphism `P → Q`, whose value at
`x` is the point at which every meromorphic function `g` on the surface of `Q` takes the value of
its image at `x` (`TauCeti.AnalyticBelyiPair.Hom.toAlgebraicBelyiPairEquiv_apply_ofAlgHom`). -/
def Hom.ofAlgHom (σ : Q.toAlgebraicBelyiPair →ₐ[RatFunc ℂ] P.toAlgebraicBelyiPair) : P.Hom Q :=
  .ofContinuous (continuous_pointMap (meromorphicAlgHom σ)) (β_pointMap_meromorphicAlgHom σ)

private theorem Hom.ofAlgHom_apply
    (σ : Q.toAlgebraicBelyiPair →ₐ[RatFunc ℂ] P.toAlgebraicBelyiPair) (x : P.X) :
    ofAlgHom σ x = pointMap (meromorphicAlgHom σ) x := by
  rw [ofAlgHom, coe_ofContinuous]

/-- **The defining property of `TauCeti.AnalyticBelyiPair.Hom.ofAlgHom`**: every meromorphic
function `g` on the surface of `Q` takes at the image of `x` the value of `σ g` at `x`. -/
@[simp]
theorem Hom.toAlgebraicBelyiPairEquiv_apply_ofAlgHom
    (σ : Q.toAlgebraicBelyiPair →ₐ[RatFunc ℂ] P.toAlgebraicBelyiPair) (g : Q.toAlgebraicBelyiPair)
    (x : P.X) :
    Q.toAlgebraicBelyiPairEquiv g (ofAlgHom σ x) = P.toAlgebraicBelyiPairEquiv (σ g) x := by
  rw [ofAlgHom_apply, apply_pointMap, meromorphicAlgHom_apply, AlgEquiv.symm_apply_apply]

/-- The morphism of the algebraization of a morphism is that morphism. -/
@[simp]
theorem Hom.ofAlgHom_toAlgHom (f : P.Hom Q) : ofAlgHom f.toAlgHom = f :=
  ext fun x ↦ (ofAlgHom_apply _ x).trans <| (pointMap_eq_iff _).mpr fun g ↦ by
    simp [meromorphicAlgHom_apply]

/-- The algebraization of the morphism of a `ℂ(t)`-algebra map is that map. -/
@[simp]
theorem Hom.toAlgHom_ofAlgHom (σ : Q.toAlgebraicBelyiPair →ₐ[RatFunc ℂ] P.toAlgebraicBelyiPair) :
    (ofAlgHom σ).toAlgHom = σ := by
  ext; simp

/-- **Algebraization is fully faithful on morphisms**: morphisms `P → Q` of analytic Belyi pairs
correspond to `ℂ(t)`-algebra maps from the function field of `Q` to that of `P`. -/
def homEquivAlgHom : P.Hom Q ≃ (Q.toAlgebraicBelyiPair →ₐ[RatFunc ℂ] P.toAlgebraicBelyiPair) where
  toFun := Hom.toAlgHom
  invFun := Hom.ofAlgHom
  left_inv := Hom.ofAlgHom_toAlgHom
  right_inv := Hom.toAlgHom_ofAlgHom

@[simp]
theorem homEquivAlgHom_apply (f : P.Hom Q) : homEquivAlgHom f = f.toAlgHom :=
  (rfl)

@[simp]
theorem homEquivAlgHom_symm_apply
    (σ : Q.toAlgebraicBelyiPair →ₐ[RatFunc ℂ] P.toAlgebraicBelyiPair) :
    homEquivAlgHom.symm σ = Hom.ofAlgHom σ :=
  (rfl)

end Hom

/-! ### Isomorphisms and automorphisms -/

section Iso

variable {P Q R : AnalyticBelyiPair.{0}}

/-- **Algebraization of an isomorphism**: an isomorphism `e : P ≅ Q` of analytic Belyi pairs pulls
meromorphic functions back to a `ℂ(t)`-algebra isomorphism of function fields in the opposite
direction. -/
def Iso.toAlgEquiv (e : P.Iso Q) : Q.toAlgebraicBelyiPair ≃ₐ[RatFunc ℂ] P.toAlgebraicBelyiPair :=
  .ofAlgHom e.toHom.toAlgHom e.symm.toHom.toAlgHom
    (by ext; simp)
    (by ext; simp)

/-- The algebraization of an isomorphism `e` sends a meromorphic function `g` to `g ∘ e`. -/
@[simp]
theorem Iso.toAlgebraicBelyiPairEquiv_toAlgEquiv_apply (e : P.Iso Q) (g : Q.toAlgebraicBelyiPair)
    (x : P.X) :
    P.toAlgebraicBelyiPairEquiv (e.toAlgEquiv g) x = Q.toAlgebraicBelyiPairEquiv g (e x) := by
  simp [toAlgEquiv]

/-- As an algebra map, the algebraization of an isomorphism is that of its underlying morphism. -/
@[simp]
theorem Iso.toAlgHom_toAlgEquiv (e : P.Iso Q) :
    (e.toAlgEquiv : Q.toAlgebraicBelyiPair →ₐ[RatFunc ℂ] P.toAlgebraicBelyiPair) =
      e.toHom.toAlgHom := by
  rw [toAlgEquiv, AlgEquiv.toAlgHom_ofAlgHom]

/-- Algebraization sends the identity isomorphism to the identity. -/
@[simp]
theorem Iso.toAlgEquiv_refl : (Iso.refl P).toAlgEquiv = AlgEquiv.refl := by
  ext; simp

/-- Algebraization sends a composite of isomorphisms to the composite of their algebraizations,
in the opposite order. -/
@[simp]
theorem Iso.toAlgEquiv_trans (e : P.Iso Q) (e' : Q.Iso R) :
    (e.trans e').toAlgEquiv = e'.toAlgEquiv.trans e.toAlgEquiv := by
  ext; simp

/-- Algebraization sends the inverse of an isomorphism to the inverse of its algebraization. -/
@[simp]
theorem Iso.toAlgEquiv_symm (e : P.Iso Q) : e.symm.toAlgEquiv = e.toAlgEquiv.symm :=
  AlgEquiv.ext fun _ ↦ (AlgEquiv.eq_symm_apply _).mpr <| by ext; simp

/-- The isomorphism of a `ℂ(t)`-algebra isomorphism of function fields: the morphism of the
underlying algebra map is an isomorphism, since the two pairs have the same degree. -/
def Iso.ofAlgEquiv (τ : Q.toAlgebraicBelyiPair ≃ₐ[RatFunc ℂ] P.toAlgebraicBelyiPair) : P.Iso Q :=
  (Hom.ofAlgHom (τ : Q.toAlgebraicBelyiPair →ₐ[RatFunc ℂ] P.toAlgebraicBelyiPair)).toIso <| by
    rw [← finrank_toAlgebraicBelyiPair, ← finrank_toAlgebraicBelyiPair,
      τ.toLinearEquiv.finrank_eq]

/-- **The defining property of `TauCeti.AnalyticBelyiPair.Iso.ofAlgEquiv`**: every meromorphic
function `g` on the surface of `Q` takes at the image of `x` the value of `τ g` at `x`. -/
@[simp]
theorem Iso.toAlgebraicBelyiPairEquiv_apply_ofAlgEquiv
    (τ : Q.toAlgebraicBelyiPair ≃ₐ[RatFunc ℂ] P.toAlgebraicBelyiPair) (g : Q.toAlgebraicBelyiPair)
    (x : P.X) :
    Q.toAlgebraicBelyiPairEquiv g (ofAlgEquiv τ x) = P.toAlgebraicBelyiPairEquiv (τ g) x := by
  simp [ofAlgEquiv]

/-- The isomorphism of the algebraization of an isomorphism is that isomorphism. -/
@[simp]
theorem Iso.ofAlgEquiv_toAlgEquiv (e : P.Iso Q) : ofAlgEquiv e.toAlgEquiv = e :=
  ext fun x ↦ by
    rw [ofAlgEquiv, Hom.coe_toIso, toAlgHom_toAlgEquiv, Hom.ofAlgHom_toAlgHom, coe_toHom]

/-- The algebraization of the isomorphism of a `ℂ(t)`-algebra isomorphism is that isomorphism. -/
@[simp]
theorem Iso.toAlgEquiv_ofAlgEquiv
    (τ : Q.toAlgebraicBelyiPair ≃ₐ[RatFunc ℂ] P.toAlgebraicBelyiPair) :
    (ofAlgEquiv τ).toAlgEquiv = τ := by
  ext; simp

/-- **Algebraization is fully faithful on isomorphisms**: isomorphisms `P ≅ Q` of analytic Belyi
pairs correspond to `ℂ(t)`-algebra isomorphisms from the function field of `Q` to that of `P`. -/
def isoEquivAlgEquiv :
    P.Iso Q ≃ (Q.toAlgebraicBelyiPair ≃ₐ[RatFunc ℂ] P.toAlgebraicBelyiPair) where
  toFun := Iso.toAlgEquiv
  invFun := Iso.ofAlgEquiv
  left_inv := Iso.ofAlgEquiv_toAlgEquiv
  right_inv := Iso.toAlgEquiv_ofAlgEquiv

@[simp]
theorem isoEquivAlgEquiv_apply (e : P.Iso Q) : isoEquivAlgEquiv e = e.toAlgEquiv :=
  (rfl)

@[simp]
theorem isoEquivAlgEquiv_symm_apply
    (τ : Q.toAlgebraicBelyiPair ≃ₐ[RatFunc ℂ] P.toAlgebraicBelyiPair) :
    isoEquivAlgEquiv.symm τ = Iso.ofAlgEquiv τ :=
  (rfl)

/-- **The automorphism group of an analytic Belyi pair is that of its function field**: the
automorphisms of `P` correspond to the `ℂ(t)`-algebra automorphisms of its function field,
reversing the order of composition. -/
def isoMulEquivAlgEquiv (P : AnalyticBelyiPair.{0}) :
    P.Iso P ≃* (P.toAlgebraicBelyiPair ≃ₐ[RatFunc ℂ] P.toAlgebraicBelyiPair)ᵐᵒᵖ where
  toEquiv := isoEquivAlgEquiv.trans MulOpposite.opEquiv
  map_mul' e e' := MulOpposite.unop_injective <| by ext; simp [AlgEquiv.mul_apply]

@[simp]
theorem unop_isoMulEquivAlgEquiv_apply (e : P.Iso P) :
    MulOpposite.unop (P.isoMulEquivAlgEquiv e) = e.toAlgEquiv :=
  (rfl)

end Iso

/-! ### Isomorphism classes -/

/-- **The algebraic Belyi pair of an isomorphism class of analytic Belyi pairs** of degree `n`: the
isomorphism class of the function field of any representative over `ℂ(t)`. It is well defined
because an isomorphism of analytic pairs algebraizes to one of function fields. -/
def toAlgebraicBelyiPairIsoClass (n : ℕ) :
    Quotient (isoSetoid.{0} n) → AlgebraicBelyiPair.IsoClass ℂ :=
  Quotient.lift (fun P ↦ .mk P.val.toAlgebraicBelyiPair)
    fun _ _ h ↦ (AlgebraicBelyiPair.IsoClass.mk_eq_mk (isoSetoid_r.1 h).some.toAlgEquiv).symm

@[simp]
theorem toAlgebraicBelyiPairIsoClass_mk {n : ℕ}
    (P : {P : AnalyticBelyiPair.{0} // degree P.β = n}) :
    toAlgebraicBelyiPairIsoClass n ⟦P⟧ = .mk P.val.toAlgebraicBelyiPair :=
  (rfl)

/-- Algebraization preserves the degree of an isomorphism class. -/
@[simp]
theorem degree_toAlgebraicBelyiPairIsoClass {n : ℕ} (c : Quotient (isoSetoid.{0} n)) :
    (toAlgebraicBelyiPairIsoClass n c).degree = n :=
  Quotient.inductionOn c fun P ↦ by simp [P.property]

/-- **Analytic Belyi pairs are determined by their function fields**: two analytic Belyi pairs of
degree `n` whose function fields are isomorphic over `ℂ(t)` are isomorphic. -/
theorem toAlgebraicBelyiPairIsoClass_injective (n : ℕ) :
    Injective (toAlgebraicBelyiPairIsoClass n) := by
  rintro ⟨P⟩ ⟨Q⟩ h
  obtain ⟨τ⟩ := AlgebraicBelyiPair.IsoClass.mk_eq_mk_iff.1 h
  exact Quotient.sound (isoSetoid_r.2 ⟨Iso.ofAlgEquiv τ.symm⟩)

end AnalyticBelyiPair
end TauCeti
