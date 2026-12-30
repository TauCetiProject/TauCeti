/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.RestrictedProduct.Basic
public import TauCeti.Algebra.Quaternion.Map

/-!
# Quaternion algebras over a restricted product

Let `A = Πʳ i, [R i, B i]_[𝓕]` be a restricted product of commutative rings `R i` with respect to
subrings `B i`. A quaternion over `A` has a component over each `R i`, and a family of quaternions
over the `R i` comes from a quaternion over `A` exactly when almost all of them have coordinates in
`B i`. So isomorphisms `ℍ[R i,a i,b i,c i] ≃ ℍ[R i,a' i,b' i,c' i]` that almost all preserve the
integral quaternions, those with coordinates in `B i`, assemble into an isomorphism
`ℍ[A,a,b,c] ≃ ℍ[A,a',b',c']`. Over the adeles this identifies quaternion algebras from local data.

## Main definitions

* `TauCeti.QuaternionAlgebra.evalRestrictedProduct i`: the component at `i` of a quaternion over a
  restricted product.
* `TauCeti.QuaternionAlgebra.restrictedProductMap`,
  `TauCeti.QuaternionAlgebra.restrictedProductCongr`: the homomorphism and the isomorphism over the
  restricted product given by local ones.

## Main results

* `TauCeti.QuaternionAlgebra.exists_forall_evalRestrictedProduct_eq`: a family of local quaternions,
  almost all with coordinates in `B i`, comes from a quaternion over the restricted product.
* `TauCeti.QuaternionAlgebra.evalRestrictedProduct_restrictedProductCongr`: the assembled
  isomorphism acts componentwise by the local ones.
-/

public section

noncomputable section

open _root_.QuaternionAlgebra
open scoped Quaternion RestrictedProduct

namespace TauCeti.QuaternionAlgebra

variable {ι : Type*} {R : ι → Type*} [∀ i, CommRing (R i)] {S : ι → Type*}
  [∀ i, SetLike (S i) (R i)] [∀ i, SubringClass (S i) (R i)] {B : ∀ i, S i} {𝓕 : Filter ι}
  {a b c a' b' c' : Πʳ i, [R i, B i]_[𝓕]}

/-- The component at `i` of a quaternion over a restricted product. -/
def evalRestrictedProduct (i : ι) : ℍ[Πʳ i, [R i, B i]_[𝓕],a,b,c] →+* ℍ[R i,a i,b i,c i] :=
  map a b c (RestrictedProduct.evalRingHom R i) (RestrictedProduct.evalRingHom_apply ..)
    (RestrictedProduct.evalRingHom_apply ..) (RestrictedProduct.evalRingHom_apply ..)

/-- The component at `i` is the coefficientwise map given by the evaluation at `i`. -/
theorem evalRestrictedProduct_eq_map (i : ι) :
    (evalRestrictedProduct i : ℍ[Πʳ i, [R i, B i]_[𝓕],a,b,c] →+* ℍ[R i,a i,b i,c i]) =
      map a b c (RestrictedProduct.evalRingHom R i) (RestrictedProduct.evalRingHom_apply ..)
        (RestrictedProduct.evalRingHom_apply ..) (RestrictedProduct.evalRingHom_apply ..) := (rfl)

@[simp]
theorem re_evalRestrictedProduct (i : ι) (x : ℍ[Πʳ i, [R i, B i]_[𝓕],a,b,c]) :
    (evalRestrictedProduct i x).re = x.re i := by
  rw [evalRestrictedProduct_eq_map, re_map, RestrictedProduct.evalRingHom_apply]

@[simp]
theorem imI_evalRestrictedProduct (i : ι) (x : ℍ[Πʳ i, [R i, B i]_[𝓕],a,b,c]) :
    (evalRestrictedProduct i x).imI = x.imI i := by
  rw [evalRestrictedProduct_eq_map, imI_map, RestrictedProduct.evalRingHom_apply]

@[simp]
theorem imJ_evalRestrictedProduct (i : ι) (x : ℍ[Πʳ i, [R i, B i]_[𝓕],a,b,c]) :
    (evalRestrictedProduct i x).imJ = x.imJ i := by
  rw [evalRestrictedProduct_eq_map, imJ_map, RestrictedProduct.evalRingHom_apply]

@[simp]
theorem imK_evalRestrictedProduct (i : ι) (x : ℍ[Πʳ i, [R i, B i]_[𝓕],a,b,c]) :
    (evalRestrictedProduct i x).imK = x.imK i := by
  rw [evalRestrictedProduct_eq_map, imK_map, RestrictedProduct.evalRingHom_apply]

@[simp]
theorem equivTuple_evalRestrictedProduct (i : ι) (x : ℍ[Πʳ i, [R i, B i]_[𝓕],a,b,c]) (k : Fin 4) :
    equivTuple _ _ _ (evalRestrictedProduct i x) k = equivTuple _ _ _ x k i := by
  fin_cases k <;> simp [equivTuple_apply]

/-- The component at `i` of the scalar `r` is the scalar `r i`. -/
@[simp]
theorem evalRestrictedProduct_coe (i : ι) (r : Πʳ i, [R i, B i]_[𝓕]) :
    evalRestrictedProduct i (r : ℍ[Πʳ i, [R i, B i]_[𝓕],a,b,c]) = (r i : ℍ[R i,a i,b i,c i]) :=
  map_coe ..

/-- A quaternion over a restricted product is determined by its components. -/
theorem ext_evalRestrictedProduct {x y : ℍ[Πʳ i, [R i, B i]_[𝓕],a,b,c]}
    (h : ∀ i, evalRestrictedProduct i x = evalRestrictedProduct i y) : x = y := by
  refine (equivTuple a b c).injective (funext fun k ↦ RestrictedProduct.ext _ _ fun i ↦ ?_)
  rw [← equivTuple_evalRestrictedProduct, h i, equivTuple_evalRestrictedProduct]

/-- Almost all components of a quaternion over a restricted product have coordinates in the
subrings `B i`. -/
theorem eventually_forall_equivTuple_evalRestrictedProduct_mem
    (x : ℍ[Πʳ i, [R i, B i]_[𝓕],a,b,c]) :
    ∀ᶠ i in 𝓕, ∀ k, equivTuple _ _ _ (evalRestrictedProduct i x) k ∈ B i := by
  simp only [equivTuple_evalRestrictedProduct]
  exact Filter.eventually_all.2 fun k ↦ (equivTuple a b c x k).eventually

/-- A family of quaternions, almost all with coordinates in the subrings `B i`, comes from a
quaternion over the restricted product. -/
theorem exists_forall_evalRestrictedProduct_eq (x : ∀ i, ℍ[R i,a i,b i,c i])
    (hx : ∀ᶠ i in 𝓕, ∀ k, equivTuple _ _ _ (x i) k ∈ B i) :
    ∃ y : ℍ[Πʳ i, [R i, B i]_[𝓕],a,b,c], ∀ i, evalRestrictedProduct i y = x i := by
  refine ⟨(equivTuple a b c).symm fun k ↦ RestrictedProduct.mk (fun i ↦ equivTuple _ _ _ (x i) k)
    (hx.mono fun i hi ↦ hi k), fun i ↦ (equivTuple _ _ _).injective (funext fun k ↦ ?_)⟩
  rw [equivTuple_evalRestrictedProduct, Equiv.apply_symm_apply, RestrictedProduct.mk_apply]

private theorem exists_forall_evalRestrictedProduct_eq_apply
    (f : ∀ i, ℍ[R i,a i,b i,c i] →ₐ[R i] ℍ[R i,a' i,b' i,c' i])
    (hf : ∀ᶠ i in 𝓕, ∀ x, (∀ k, equivTuple _ _ _ x k ∈ B i) →
      ∀ k, equivTuple _ _ _ (f i x) k ∈ B i) (x : ℍ[Πʳ i, [R i, B i]_[𝓕],a,b,c]) :
    ∃ y : ℍ[Πʳ i, [R i, B i]_[𝓕],a',b',c'],
      ∀ i, evalRestrictedProduct i y = f i (evalRestrictedProduct i x) := by
  apply exists_forall_evalRestrictedProduct_eq
  filter_upwards [hf, eventually_forall_equivTuple_evalRestrictedProduct_mem x] with i hi hx
  exact hi _ hx

/-- **Homomorphisms over a restricted product from local homomorphisms.** Homomorphisms `f i` of
quaternion algebras over the rings `R i`, of which almost all take quaternions with coordinates in
`B i` to quaternions with coordinates in `B i`, are the components of a homomorphism over the
restricted product. -/
def restrictedProductMap (f : ∀ i, ℍ[R i,a i,b i,c i] →ₐ[R i] ℍ[R i,a' i,b' i,c' i])
    (hf : ∀ᶠ i in 𝓕, ∀ x, (∀ k, equivTuple _ _ _ x k ∈ B i) →
      ∀ k, equivTuple _ _ _ (f i x) k ∈ B i) :
    ℍ[Πʳ i, [R i, B i]_[𝓕],a,b,c] →ₐ[Πʳ i, [R i, B i]_[𝓕]]
      ℍ[Πʳ i, [R i, B i]_[𝓕],a',b',c'] :=
  have h := exists_forall_evalRestrictedProduct_eq_apply f hf
  { toFun x := (h x).choose
    map_one' := ext_evalRestrictedProduct fun i ↦ by simpa using (h 1).choose_spec i
    map_zero' := ext_evalRestrictedProduct fun i ↦ by simpa using (h 0).choose_spec i
    map_mul' x y := ext_evalRestrictedProduct fun i ↦ by
      rw [map_mul, (h _).choose_spec, (h x).choose_spec, (h y).choose_spec, map_mul, map_mul]
    map_add' x y := ext_evalRestrictedProduct fun i ↦ by
      rw [map_add, (h _).choose_spec, (h x).choose_spec, (h y).choose_spec, map_add, map_add]
    commutes' r := ext_evalRestrictedProduct fun i ↦ by
      have hr := (f i).commutes (r i)
      simp only [coe_algebraMap] at hr ⊢
      rw [(h _).choose_spec, evalRestrictedProduct_coe, evalRestrictedProduct_coe, hr] }

/-- The components of the homomorphism over the restricted product are the local homomorphisms. -/
@[simp]
theorem evalRestrictedProduct_restrictedProductMap
    (f : ∀ i, ℍ[R i,a i,b i,c i] →ₐ[R i] ℍ[R i,a' i,b' i,c' i])
    (hf : ∀ᶠ i in 𝓕, ∀ x, (∀ k, equivTuple _ _ _ x k ∈ B i) →
      ∀ k, equivTuple _ _ _ (f i x) k ∈ B i)
    (i : ι) (x : ℍ[Πʳ i, [R i, B i]_[𝓕],a,b,c]) :
    evalRestrictedProduct i (restrictedProductMap f hf x) = f i (evalRestrictedProduct i x) :=
  (exists_forall_evalRestrictedProduct_eq_apply f hf x).choose_spec i

section Congr

variable (e : ∀ i, ℍ[R i,a i,b i,c i] ≃ₐ[R i] ℍ[R i,a' i,b' i,c' i])
  (he : ∀ᶠ i in 𝓕, ∀ x, (∀ k, equivTuple _ _ _ (e i x) k ∈ B i) ↔
    ∀ k, equivTuple _ _ _ x k ∈ B i)

/-- **Isomorphisms over a restricted product from local isomorphisms.** Let `e i` be isomorphisms
of quaternion algebras over the rings `R i`, and suppose that for almost all `i` a quaternion has
coordinates in the subring `B i` exactly when its image under `e i` does. Then the `e i` are the
components of an isomorphism over the restricted product. -/
def restrictedProductCongr :
    ℍ[Πʳ i, [R i, B i]_[𝓕],a,b,c] ≃ₐ[Πʳ i, [R i, B i]_[𝓕]]
      ℍ[Πʳ i, [R i, B i]_[𝓕],a',b',c'] :=
  AlgEquiv.ofAlgHom
    (restrictedProductMap (fun i ↦ (e i : _ →ₐ[R i] _)) (he.mono fun _ hi x ↦ (hi x).2))
    (restrictedProductMap (fun i ↦ ((e i).symm : _ →ₐ[R i] _)) (he.mono fun i hi x hx ↦
      (hi _).1 (by simpa only [AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply] using hx)))
    (AlgHom.ext fun x ↦ ext_evalRestrictedProduct fun i ↦ by simp)
    (AlgHom.ext fun x ↦ ext_evalRestrictedProduct fun i ↦ by simp)

/-- The components of the isomorphism over the restricted product are the local isomorphisms. -/
@[simp]
theorem evalRestrictedProduct_restrictedProductCongr (i : ι)
    (x : ℍ[Πʳ i, [R i, B i]_[𝓕],a,b,c]) :
    evalRestrictedProduct i (restrictedProductCongr e he x) = e i (evalRestrictedProduct i x) := by
  simp [restrictedProductCongr]

/-- The components of the inverse isomorphism are the inverses of the local isomorphisms. -/
@[simp]
theorem evalRestrictedProduct_restrictedProductCongr_symm (i : ι)
    (y : ℍ[Πʳ i, [R i, B i]_[𝓕],a',b',c']) :
    evalRestrictedProduct i ((restrictedProductCongr e he).symm y) =
      (e i).symm (evalRestrictedProduct i y) := by
  rw [AlgEquiv.eq_symm_apply, ← evalRestrictedProduct_restrictedProductCongr e he,
    AlgEquiv.apply_symm_apply]

end Congr

end TauCeti.QuaternionAlgebra
