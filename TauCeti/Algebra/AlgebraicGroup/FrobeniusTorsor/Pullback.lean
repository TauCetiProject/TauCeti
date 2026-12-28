/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import TauCeti.Algebra.AlgebraicGroup.FrobeniusTorsor.Basic
public import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete

import TauCeti.RingTheory.TensorProduct.Maps

/-!
# Pullback of torsors with a Frobenius

Let `G = Spec H` be a flat affine group over `k`, and let `θ : L → L'` be a map of commutative
`k`-algebras that intertwines the endomorphisms `σ` of `L` and `σ'` of `L'`. The pullback along `θ`
of a `G`-torsor `P` over `L` with a Frobenius over `σ` is a `G`-torsor over `L'` with a Frobenius
over `σ'`. Its coordinate ring is `L' ⊗[L, θ] A`, for `A` that of `P`, and its Frobenius is
`l' ⊗ a ↦ σ' l' ⊗ frob a`.

The pullback is used through its universal property. The projection to `P` is the map
`a ↦ 1 ⊗ a` on coordinate rings, and the maps out of the coordinate ring of the pullback, over
`θ'`, are the maps out of that of `P` over the composite of `θ` and `θ'`. The isomorphisms for
identities and composites, and their coherence, follow from this. So the groupoids of torsors with a
Frobenius over a family of rings, one for each object of a category `C`, form a pseudofunctor on
`C`.

## Main definitions

* `TauCeti.FrobeniusTorsor.pullback P θ h`: the pullback, with its projection `toPullback P θ h`.
* `TauCeti.FrobeniusTorsor.pullbackDescEquiv`: the universal property of the pullback.
* `TauCeti.FrobeniusTorsor.isoPullback`: a map over `θ` from the coordinate ring of `P` to that of
  `Q` identifies `Q` with the pullback of `P`.
* `TauCeti.FrobeniusTorsor.frobeniusIso P`: the Frobenius of `P` as an isomorphism `P ≅ σ^* P`.
* `TauCeti.FrobeniusTorsor.pullbackFunctor θ h`: the pullback functor, with the isomorphisms
  `pullbackIdIso` and `pullbackCompIso` for identities and composites.
* `TauCeti.FrobeniusTorsor.pseudofunctor H F φ`: the pseudofunctor of torsors with a Frobenius over
  the values of a functor `F` to commutative algebras with an endomorphism `φ`.

## Main results

* `TauCeti.FrobeniusTorsor.nonempty_algHom_pullback`: the pullback of a torsor with a section has a
  section.
* `TauCeti.FrobeniusTorsor.frobeniusIso_hom_naturality`: the isomorphism `P ≅ σ^* P` is natural.
* `TauCeti.FrobeniusTorsor.frobeniusIso_pullback_hom`: it is compatible with pullback along `θ`.
* `TauCeti.FrobeniusTorsor.pullbackComp_assoc`, `pullbackComp_id_left` and `pullbackComp_id_right`:
  the coherence of the isomorphisms for composites and identities.

## References

* R. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), §1 and §3.
* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*, §III.2.
-/

public section

open CategoryTheory Bicategory
open scoped TensorProduct

namespace TauCeti

universe u v w u₁ v₁

variable {k : Type w} [CommSemiring k]

namespace FrobeniusTorsor

variable {H : Type v} [Semiring H] [Bialgebra k H]
  {L L' L'' : Type u} [CommRing L] [Algebra k L] [CommRing L'] [Algebra k L']
  [CommRing L''] [Algebra k L'']
  {σ : L →ₐ[k] L} {σ' : L' →ₐ[k] L'} {σ'' : L'' →ₐ[k] L''}

/-! ### The pullback -/

section Construction

variable [Algebra L L'] [IsScalarTower k L L']

/-- The `σ'`-semilinear Frobenius `l' ⊗ a ↦ σ' l' ⊗ frob a` of a base change. -/
private noncomputable def baseChangeFrob (P : FrobeniusTorsor H σ) (σ' : L' →ₐ[k] L')
    (h : ∀ l, σ' (algebraMap L L' l) = algebraMap L L' (σ l)) :
    L' ⊗[L] P.carrier →ₐ[k] L' ⊗[L] P.carrier where
  toRingHom := Algebra.TensorProduct.mapRingHom σ.toRingHom σ'.toRingHom P.frob.toRingHom
    (RingHom.ext h) (RingHom.ext P.frob_algebraMap)
  commutes' r := by simp [Algebra.TensorProduct.algebraMap_apply]

private theorem baseChangeFrob_tmul (P : FrobeniusTorsor H σ) (σ' : L' →ₐ[k] L')
    (h : ∀ l, σ' (algebraMap L L' l) = algebraMap L L' (σ l)) (l : L') (a : P.carrier) :
    P.baseChangeFrob σ' h (l ⊗ₜ a) = σ' l ⊗ₜ P.frob a := by
  simp [baseChangeFrob]

/-- The base change of a torsor with a Frobenius along the structure map of an algebra. -/
private noncomputable def baseChange (P : FrobeniusTorsor H σ) (σ' : L' →ₐ[k] L')
    (h : ∀ l, σ' (algebraMap L L' l) = algebraMap L L' (σ l)) : FrobeniusTorsor H σ' :=
  letI := ComoduleAlgebra.baseChange L' P.isTorsor.algebraMap_mem
  { carrier := L' ⊗[L] P.carrier
    isTorsor := P.isTorsor.baseChange L'
    frob := P.baseChangeFrob σ' h
    frob_algebraMap l := by simp [Algebra.TensorProduct.algebraMap_apply, baseChangeFrob_tmul]
    coact_frob x := by
      induction x with
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul l a =>
        have hfrob : (TensorProduct.mk L L' P.carrier (σ' l)).restrictScalars k ∘ₗ
            P.frob.toLinearMap = (P.baseChangeFrob σ' h).toLinearMap ∘ₗ
              (TensorProduct.mk L L' P.carrier l).restrictScalars k :=
          LinearMap.ext fun a ↦ (P.baseChangeFrob_tmul σ' h l a).symm
        rw [baseChangeFrob_tmul, ComoduleAlgebra.coact_baseChange,
          ComoduleAlgebra.coact_baseChange, ComoduleAlgebra.baseChangeCoact_tmul_eq_rTensor,
          ComoduleAlgebra.baseChangeCoact_tmul_eq_rTensor, P.coact_frob,
          ← AlgHom.rTensor_toLinearMap_apply, ← AlgHom.rTensor_toLinearMap_apply,
          ← LinearMap.rTensor_comp_apply, ← LinearMap.rTensor_comp_apply, hfrob] }

/-- The map `a ↦ 1 ⊗ a`, as a map of algebras over `k`. -/
private noncomputable def baseChangeInclude (P : FrobeniusTorsor H σ) :
    P.carrier →ₐ[k] L' ⊗[L] P.carrier :=
  (Algebra.TensorProduct.includeRight : P.carrier →ₐ[L] L' ⊗[L] P.carrier).restrictScalars k

private theorem baseChangeInclude_apply (P : FrobeniusTorsor H σ) (a : P.carrier) :
    P.baseChangeInclude (L' := L') a = 1 ⊗ₜ a := by
  simp [baseChangeInclude]

private theorem baseChangeInclude_algebraMap (P : FrobeniusTorsor H σ) (l : L) :
    P.baseChangeInclude (algebraMap L P.carrier l) =
      algebraMap L' (L' ⊗[L] P.carrier) (algebraMap L L' l) := by
  rw [baseChangeInclude_apply, ← IsScalarTower.algebraMap_apply,
    Algebra.TensorProduct.algebraMap_apply']

private theorem coact_baseChangeInclude (P : FrobeniusTorsor H σ) (a : P.carrier) :
    letI := ComoduleAlgebra.baseChange L' P.isTorsor.algebraMap_mem
    Comodule.coact (R := k) (C := H) (P.baseChangeInclude (L' := L') a) =
      Algebra.TensorProduct.map P.baseChangeInclude (AlgHom.id k H)
        (Comodule.coact (R := k) (C := H) a) := by
  let := ComoduleAlgebra.baseChange L' P.isTorsor.algebraMap_mem
  exact ComoduleAlgebra.coact_apply_of_toLinearMap_eq
    (f := ComoduleAlgebra.baseChangeMkHom P.isTorsor.algebraMap_mem 1)
    (LinearMap.ext fun a ↦ (ComoduleAlgebra.baseChangeMkHom_apply _ 1 a).trans
      (P.baseChangeInclude_apply a).symm) a

private theorem baseChangeInclude_frob (P : FrobeniusTorsor H σ) (σ' : L' →ₐ[k] L')
    (h : ∀ l, σ' (algebraMap L L' l) = algebraMap L L' (σ l)) (a : P.carrier) :
    P.baseChangeInclude (P.frob a) = P.baseChangeFrob σ' h (P.baseChangeInclude a) := by
  simp [baseChangeInclude_apply, baseChangeFrob_tmul]

-- The coordinate ring of `P.baseChange σ' h` is by definition `L' ⊗[L] P.carrier`, with the
-- structures for which the three lemmas above are stated.
/-- The map `a ↦ 1 ⊗ a` to the base change. -/
private noncomputable def toBaseChange (P : FrobeniusTorsor H σ) (σ' : L' →ₐ[k] L')
    (h : ∀ l, σ' (algebraMap L L' l) = algebraMap L L' (σ l)) :
    SemilinearHom (IsScalarTower.toAlgHom k L L') P (P.baseChange σ' h) where
  toAlgHom := P.baseChangeInclude
  map_algebraMap := P.baseChangeInclude_algebraMap
  coact_map := P.coact_baseChangeInclude
  map_frob := P.baseChangeInclude_frob σ' h

-- The first equation is one of elements of `L' ⊗[L] P.carrier`. It is restated for the coordinate
-- ring of `P.baseChange σ' h`, which is this ring by definition, so that the proofs below do not
-- have to unfold `baseChange` and `toBaseChange`.
private theorem algebraMap_mul_toBaseChange (P : FrobeniusTorsor H σ) (σ' : L' →ₐ[k] L')
    (h : ∀ l, σ' (algebraMap L L' l) = algebraMap L L' (σ l)) (l : L') (a : P.carrier) :
    algebraMap L' (P.baseChange σ' h).carrier l * (P.toBaseChange σ' h).toAlgHom a =
      (l ⊗ₜ a : L' ⊗[L] P.carrier) := by
  have : algebraMap L' (L' ⊗[L] P.carrier) l * P.baseChangeInclude a = l ⊗ₜ a := by
    simp [Algebra.TensorProduct.algebraMap_apply, baseChangeInclude_apply]
  exact this

private theorem baseChange_induction {P : FrobeniusTorsor H σ} {σ' : L' →ₐ[k] L'}
    {h : ∀ l, σ' (algebraMap L L' l) = algebraMap L L' (σ l)}
    {p : (P.baseChange σ' h).carrier → Prop}
    (mul : ∀ (l : L') (a : P.carrier),
      p (algebraMap L' _ l * (P.toBaseChange σ' h).toAlgHom a))
    (add : ∀ x y, p x → p y → p (x + y)) (x : (P.baseChange σ' h).carrier) : p x := by
  -- The ring of `P.baseChange σ' h` is by definition `L' ⊗[L] P.carrier`, so the induction
  -- principle of the tensor product applies. There is no lemma to rewrite with, as the two are
  -- types.
  refine TensorProduct.inductionOn x (fun l a ↦ ?_) add
  rw [← algebraMap_mul_toBaseChange]
  exact mul l a

/-- The algebra map out of a base change given by its values on the two factors. -/
private noncomputable def baseChangeDescAlgHom {P : FrobeniusTorsor H σ} {σ' : L' →ₐ[k] L'}
    (h : ∀ l, σ' (algebraMap L L' l) = algebraMap L L' (σ l)) {B : Type*} [CommRing B]
    [Algebra k B] (u : L' →ₐ[k] B) (v : P.carrier →ₐ[k] B)
    (huv : ∀ l, u (algebraMap L L' l) = v (algebraMap L P.carrier l)) :
    (P.baseChange σ' h).carrier →ₐ[k] B where
  toRingHom := Algebra.TensorProduct.liftRingHom u.toRingHom v.toRingHom (RingHom.ext huv)
  commutes' r := by
    have : Algebra.TensorProduct.liftRingHom u.toRingHom v.toRingHom (RingHom.ext huv)
        (algebraMap k (L' ⊗[L] P.carrier) r) = algebraMap k B r := by
      simp [Algebra.TensorProduct.algebraMap_apply]
    -- The goal is this equation for the ring of `P.baseChange σ' h`, which is by definition
    -- `L' ⊗[L] P.carrier`. The lemmas used by `simp` are only stated for the tensor product.
    exact this

private theorem baseChangeDescAlgHom_mul {P : FrobeniusTorsor H σ} {σ' : L' →ₐ[k] L'}
    (h : ∀ l, σ' (algebraMap L L' l) = algebraMap L L' (σ l)) {B : Type*} [CommRing B]
    [Algebra k B] (u : L' →ₐ[k] B) (v : P.carrier →ₐ[k] B)
    (huv : ∀ l, u (algebraMap L L' l) = v (algebraMap L P.carrier l)) (l : L') (a : P.carrier) :
    baseChangeDescAlgHom h u v huv (algebraMap L' _ l * (P.toBaseChange σ' h).toAlgHom a) =
      u l * v a := by
  rw [algebraMap_mul_toBaseChange]
  -- `baseChangeDescAlgHom` is by definition `liftRingHom` on `L' ⊗[L] P.carrier`. This is not a
  -- rewriting step, since `liftRingHom` is not stated for the ring of `P.baseChange σ' h`.
  exact Algebra.TensorProduct.liftRingHom_tmul u.toRingHom v.toRingHom (RingHom.ext huv) l a

private theorem baseChangeDescAlgHom_algebraMap {P : FrobeniusTorsor H σ} {σ' : L' →ₐ[k] L'}
    (h : ∀ l, σ' (algebraMap L L' l) = algebraMap L L' (σ l)) {B : Type*} [CommRing B]
    [Algebra k B] (u : L' →ₐ[k] B) (v : P.carrier →ₐ[k] B)
    (huv : ∀ l, u (algebraMap L L' l) = v (algebraMap L P.carrier l)) (l : L') :
    baseChangeDescAlgHom h u v huv (algebraMap L' _ l) = u l := by
  simpa using baseChangeDescAlgHom_mul h u v huv l 1

private theorem baseChangeDescAlgHom_toBaseChange {P : FrobeniusTorsor H σ} {σ' : L' →ₐ[k] L'}
    (h : ∀ l, σ' (algebraMap L L' l) = algebraMap L L' (σ l)) {B : Type*} [CommRing B]
    [Algebra k B] (u : L' →ₐ[k] B) (v : P.carrier →ₐ[k] B)
    (huv : ∀ l, u (algebraMap L L' l) = v (algebraMap L P.carrier l)) (a : P.carrier) :
    baseChangeDescAlgHom h u v huv ((P.toBaseChange σ' h).toAlgHom a) = v a := by
  simpa using baseChangeDescAlgHom_mul h u v huv 1 a

/-- The universal property of the base change. -/
private noncomputable def baseChangeDesc {P : FrobeniusTorsor H σ} {S : FrobeniusTorsor H σ''}
    {θ' : L' →ₐ[k] L''} {θ'' : L →ₐ[k] L''} {σ' : L' →ₐ[k] L'}
    (h : ∀ l, σ' (algebraMap L L' l) = algebraMap L L' (σ l)) (φ : SemilinearHom θ'' P S)
    (hθ : ∀ l, θ' (algebraMap L L' l) = θ'' l) (hσ : ∀ l, σ'' (θ' l) = θ' (σ' l)) :
    SemilinearHom θ' (P.baseChange σ' h) S :=
  let f : (P.baseChange σ' h).carrier →ₐ[k] S.carrier :=
    baseChangeDescAlgHom h ((IsScalarTower.toAlgHom k L'' S.carrier).comp θ') φ.toAlgHom
      fun l ↦ by simp [hθ]
  have hf (l) : f (algebraMap L' _ l) = algebraMap L'' S.carrier (θ' l) := by
    simp [f, baseChangeDescAlgHom_algebraMap]
  have hf' (a) : f ((P.toBaseChange σ' h).toAlgHom a) = φ.toAlgHom a :=
    baseChangeDescAlgHom_toBaseChange ..
  have hf'' : f.comp (P.toBaseChange σ' h).toAlgHom = φ.toAlgHom := AlgHom.ext hf'
  have hcoact (y) : Algebra.TensorProduct.map f (AlgHom.id k H)
      (Algebra.TensorProduct.map (P.toBaseChange σ' h).toAlgHom (AlgHom.id k H) y) =
        Algebra.TensorProduct.map φ.toAlgHom (AlgHom.id k H) y := by
    rw [← hf'', ← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp, AlgHom.id_comp]
  { toAlgHom := f
    map_algebraMap := hf
    coact_map x := by
      induction x using baseChange_induction with
      | mul l a =>
        simp [hf, hf', hcoact, ComoduleAlgebra.coact_mul, SemilinearHom.coact_map,
          S.isTorsor.coact_algebraMap, (P.baseChange σ' h).isTorsor.coact_algebraMap]
      | add x y hx hy => simp only [map_add, hx, hy]
    map_frob x := by
      induction x using baseChange_induction with
      | mul l a => simp [hf, hf', hσ, ← SemilinearHom.map_frob]
      | add x y hx hy => simp only [map_add, hx, hy] }

private theorem baseChangeDesc_toBaseChange {P : FrobeniusTorsor H σ} {S : FrobeniusTorsor H σ''}
    {θ' : L' →ₐ[k] L''} {θ'' : L →ₐ[k] L''} {σ' : L' →ₐ[k] L'}
    (h : ∀ l, σ' (algebraMap L L' l) = algebraMap L L' (σ l)) (φ : SemilinearHom θ'' P S)
    (hθ : ∀ l, θ' (algebraMap L L' l) = θ'' l) (hσ : ∀ l, σ'' (θ' l) = θ' (σ' l)) (a : P.carrier) :
    (baseChangeDesc h φ hθ hσ).toAlgHom ((P.toBaseChange σ' h).toAlgHom a) = φ.toAlgHom a := by
  rw [baseChangeDesc, baseChangeDescAlgHom_toBaseChange]

end Construction

variable {θ : L →ₐ[k] L'} {θ' : L' →ₐ[k] L''} {θ'' : L →ₐ[k] L''}

-- `pullback`, `toPullback` and `pullbackDesc` are by definition `baseChange`, `toBaseChange` and
-- `baseChangeDesc` for the algebra structure on `L'` given by `θ`. The proofs of
-- `pullback_induction`, `pullbackDesc_toPullback` and `nonempty_algHom_pullback` unfold this. Later
-- proofs use these lemmas.
/-- **The pullback of a torsor with a Frobenius** along a map `θ : L → L'` that intertwines `σ` and
`σ'`. Its coordinate ring is `L' ⊗[L, θ] A`, for `A` that of `P`, with the Frobenius
`l' ⊗ a ↦ σ' l' ⊗ frob a`. It is characterized by its universal property, which is
`TauCeti.FrobeniusTorsor.pullbackDescEquiv`. -/
noncomputable def pullback (P : FrobeniusTorsor H σ) (θ : L →ₐ[k] L')
    (h : σ'.comp θ = θ.comp σ) : FrobeniusTorsor H σ' :=
  letI := θ.toRingHom.toAlgebra
  haveI : IsScalarTower k L L' := .of_algebraMap_eq fun r ↦ (θ.commutes r).symm
  P.baseChange σ' (DFunLike.congr_fun h)

/-- The map `a ↦ 1 ⊗ a` from the coordinate ring of `P` to that of its pullback: the projection of
the pullback to `P`. -/
noncomputable def toPullback (P : FrobeniusTorsor H σ) (θ : L →ₐ[k] L')
    (h : σ'.comp θ = θ.comp σ) : SemilinearHom θ P (P.pullback θ h) :=
  letI := θ.toRingHom.toAlgebra
  haveI : IsScalarTower k L L' := .of_algebraMap_eq fun r ↦ (θ.commutes r).symm
  P.toBaseChange σ' (DFunLike.congr_fun h)

section Universal

variable {P : FrobeniusTorsor H σ} {S : FrobeniusTorsor H σ''} {h : σ'.comp θ = θ.comp σ}

/-- A property of the elements of the coordinate ring of a pullback may be checked on sums and on
the products of an element of the base with one of the coordinate ring of `P`. -/
theorem pullback_induction {p : (P.pullback θ h).carrier → Prop}
    (mul : ∀ (l : L') (a : P.carrier),
      p (algebraMap L' _ l * (P.toPullback θ h).toAlgHom a))
    (add : ∀ x y, p x → p y → p (x + y)) (x : (P.pullback θ h).carrier) : p x := by
  let := θ.toRingHom.toAlgebra
  have : IsScalarTower k L L' := .of_algebraMap_eq fun r ↦ (θ.commutes r).symm
  exact baseChange_induction mul add x

/-- Two maps out of the coordinate ring of a pullback are equal if they agree on the coordinate ring
of `P`. -/
theorem SemilinearHom.pullback_ext {φ ψ : SemilinearHom θ' (P.pullback θ h) S}
    (H : ∀ a, φ.toAlgHom ((P.toPullback θ h).toAlgHom a) =
      ψ.toAlgHom ((P.toPullback θ h).toAlgHom a)) : φ = ψ := by
  ext x
  induction x using pullback_induction with
  | mul l a => simp [H]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- A map from the coordinate ring of `P` over the composite `θ''` of `θ` and `θ'` extends to the
coordinate ring of the pullback of `P` along `θ`, over `θ'`. -/
noncomputable def pullbackDesc (h : σ'.comp θ = θ.comp σ) (hσ : σ''.comp θ' = θ'.comp σ')
    (φ : SemilinearHom θ'' P S) (hθ : θ'.comp θ = θ'') : SemilinearHom θ' (P.pullback θ h) S :=
  letI := θ.toRingHom.toAlgebra
  haveI : IsScalarTower k L L' := .of_algebraMap_eq fun r ↦ (θ.commutes r).symm
  baseChangeDesc (DFunLike.congr_fun h) φ (DFunLike.congr_fun hθ) (DFunLike.congr_fun hσ)

@[simp]
theorem pullbackDesc_toPullback (hσ : σ''.comp θ' = θ'.comp σ') (φ : SemilinearHom θ'' P S)
    (hθ : θ'.comp θ = θ'') (a : P.carrier) :
    (pullbackDesc h hσ φ hθ).toAlgHom ((P.toPullback θ h).toAlgHom a) = φ.toAlgHom a :=
  letI := θ.toRingHom.toAlgebra
  haveI : IsScalarTower k L L' := .of_algebraMap_eq fun r ↦ (θ.commutes r).symm
  baseChangeDesc_toBaseChange (DFunLike.congr_fun h) φ (DFunLike.congr_fun hθ)
    (DFunLike.congr_fun hσ) a

/-- **The universal property of the pullback**: maps out of the coordinate ring of the pullback of
`P` along `θ`, over `θ'`, are the maps out of the coordinate ring of `P` over the composite of `θ`
and `θ'`. -/
noncomputable def pullbackDescEquiv (h : σ'.comp θ = θ.comp σ) (hσ : σ''.comp θ' = θ'.comp σ')
    (hθ : θ'.comp θ = θ'') : SemilinearHom θ'' P S ≃ SemilinearHom θ' (P.pullback θ h) S where
  toFun φ := pullbackDesc h hσ φ hθ
  invFun ψ := ψ.comp (P.toPullback θ h) hθ
  left_inv φ := by ext; simp
  right_inv ψ := SemilinearHom.pullback_ext fun a ↦ by simp

@[simp]
theorem pullbackDescEquiv_apply (hσ : σ''.comp θ' = θ'.comp σ') (hθ : θ'.comp θ = θ'')
    (φ : SemilinearHom θ'' P S) : pullbackDescEquiv h hσ hθ φ = pullbackDesc h hσ φ hθ :=
  (rfl)

@[simp]
theorem pullbackDescEquiv_symm_apply (hσ : σ''.comp θ' = θ'.comp σ') (hθ : θ'.comp θ = θ'')
    (ψ : SemilinearHom θ' (P.pullback θ h) S) :
    (pullbackDescEquiv h hσ hθ).symm ψ = ψ.comp (P.toPullback θ h) hθ :=
  (rfl)

/-- If a torsor has a section, so does its pullback. -/
theorem nonempty_algHom_pullback (hP : Nonempty (P.carrier →ₐ[L] L)) (θ : L →ₐ[k] L')
    (h : σ'.comp θ = θ.comp σ) : Nonempty ((P.pullback θ h).carrier →ₐ[L'] L') := by
  let := θ.toRingHom.toAlgebra
  have : IsScalarTower k L L' := .of_algebraMap_eq fun r ↦ (θ.commutes r).symm
  obtain ⟨s⟩ := hP
  have hs (l : L) : AlgHom.id k L' (algebraMap L L' l) =
      θ.comp (s.restrictScalars k) (algebraMap L P.carrier l) := by
    simp [RingHom.algebraMap_toAlgebra]
  -- By definition `P.pullback θ h` is the base change of `P` for this algebra structure. The
  -- lemmas on `pullbackDesc` do not apply, since it only gives maps to coordinate rings of torsors.
  exact ⟨{
    toRingHom := (baseChangeDescAlgHom (DFunLike.congr_fun h) (.id k L')
      (θ.comp (s.restrictScalars k)) hs).toRingHom
    commutes' := baseChangeDescAlgHom_algebraMap _ _ _ hs }⟩

private theorem comp_id_eq_id_comp (σ : L →ₐ[k] L) :
    σ.comp (AlgHom.id k L) = (AlgHom.id k L).comp σ :=
  (AlgHom.comp_id σ).trans (AlgHom.id_comp σ).symm

/-- **Every map over `θ` exhibits its target as the pullback of its source.** -/
noncomputable def isoPullback {Q : FrobeniusTorsor H σ'} (φ : SemilinearHom θ P Q)
    (h : σ'.comp θ = θ.comp σ) : Q ≅ P.pullback θ h :=
  (Groupoid.isoEquivHom _ _).symm ⟨pullbackDesc h (comp_id_eq_id_comp σ') φ (AlgHom.id_comp θ)⟩

@[simp]
theorem isoPullback_hom_toPullback {Q : FrobeniusTorsor H σ'} (φ : SemilinearHom θ P Q)
    (h : σ'.comp θ = θ.comp σ) (a : P.carrier) :
    (isoPullback φ h).hom.comorphism.toAlgHom ((P.toPullback θ h).toAlgHom a) = φ.toAlgHom a := by
  simp [isoPullback]

@[simp]
theorem isoPullback_inv_toAlgHom {Q : FrobeniusTorsor H σ'} (φ : SemilinearHom θ P Q)
    (h : σ'.comp θ = θ.comp σ) (a : P.carrier) :
    (isoPullback φ h).inv.comorphism.toAlgHom (φ.toAlgHom a) = (P.toPullback θ h).toAlgHom a := by
  rw [← isoPullback_hom_toPullback φ h, inv_comorphism_hom_comorphism_apply]

variable (P) in
/-- **The Frobenius of a torsor as an isomorphism** `P ≅ σ^* P`. -/
noncomputable def frobeniusIso : P ≅ P.pullback σ rfl :=
  isoPullback (.frobenius P) rfl

variable (P) in
@[simp]
theorem frobeniusIso_hom_toPullback (a : P.carrier) :
    P.frobeniusIso.hom.comorphism.toAlgHom ((P.toPullback σ rfl).toAlgHom a) = P.frob a := by
  simp [frobeniusIso]

variable (P) in
/-- The inverse of the isomorphism `P ≅ σ^* P` on coordinate rings, followed by the Frobenius of
`σ^* P`, is the map to the coordinate ring of `σ^* P`. -/
@[simp]
theorem frob_frobeniusIso_inv (a : P.carrier) :
    (P.pullback σ rfl).frob (P.frobeniusIso.inv.comorphism.toAlgHom a) =
      (P.toPullback σ rfl).toAlgHom a := by
  rw [← SemilinearHom.map_frob, ← frobeniusIso_hom_toPullback, inv_comorphism_hom_comorphism_apply]

end Universal

/-! ### The pullback functors -/

section Functor

/-- The map induced on pullbacks by a map of torsors with a Frobenius. -/
noncomputable def pullbackMap {P Q : FrobeniusTorsor H σ} (f : P ⟶ Q) (θ : L →ₐ[k] L')
    (h : σ'.comp θ = θ.comp σ) : P.pullback θ h ⟶ Q.pullback θ h :=
  ⟨pullbackDesc h (comp_id_eq_id_comp σ')
    ((P.toPullback θ h).comp f.comorphism (AlgHom.comp_id θ)) (AlgHom.id_comp θ)⟩

@[simp]
theorem pullbackMap_toPullback {P Q : FrobeniusTorsor H σ} (f : P ⟶ Q)
    (h : σ'.comp θ = θ.comp σ) (a : Q.carrier) :
    (pullbackMap f θ h).comorphism.toAlgHom ((Q.toPullback θ h).toAlgHom a) =
      (P.toPullback θ h).toAlgHom (f.comorphism.toAlgHom a) := by
  simp [pullbackMap]

-- `pullbackFunctor`, `pullbackIdIso` and `pullbackCompIso` are exposed because `@[simps]` proves
-- its lemmas by `rfl`, and the lemmas on `pseudofunctor` below do not typecheck otherwise.
/-- **The pullback functor** along a map `θ : L → L'` that intertwines `σ` and `σ'`. -/
@[simps, expose]
noncomputable def pullbackFunctor (θ : L →ₐ[k] L') (h : σ'.comp θ = θ.comp σ) :
    FrobeniusTorsor H σ ⥤ FrobeniusTorsor H σ' where
  obj P := P.pullback θ h
  map f := pullbackMap f θ h
  map_id P := congrArg Hom.mk (SemilinearHom.pullback_ext fun a ↦ by simp)
  map_comp f g := congrArg Hom.mk (SemilinearHom.pullback_ext fun a ↦ by simp)

/-- The pullback along the identity is isomorphic to the given torsor with a Frobenius. -/
noncomputable def pullbackId (P : FrobeniusTorsor H σ) {ι : L →ₐ[k] L} (hι : ι = AlgHom.id k L)
    (h : σ.comp ι = ι.comp σ) : P.pullback ι h ≅ P :=
  (Groupoid.isoEquivHom _ _).symm
    ⟨(P.toPullback ι h).comp (.id P) (by rw [hι, AlgHom.id_comp])⟩

@[simp]
theorem pullbackId_hom_apply (P : FrobeniusTorsor H σ) {ι : L →ₐ[k] L} (hι : ι = AlgHom.id k L)
    (h : σ.comp ι = ι.comp σ) (a : P.carrier) :
    (P.pullbackId hι h).hom.comorphism.toAlgHom a = (P.toPullback ι h).toAlgHom a := by
  simp [pullbackId]

@[simp]
theorem pullbackId_inv_toPullback (P : FrobeniusTorsor H σ) {ι : L →ₐ[k] L}
    (hι : ι = AlgHom.id k L) (h : σ.comp ι = ι.comp σ) (a : P.carrier) :
    (P.pullbackId hι h).inv.comorphism.toAlgHom ((P.toPullback ι h).toAlgHom a) = a := by
  rw [← pullbackId_hom_apply P hι h, inv_comorphism_hom_comorphism_apply]

/-- The isomorphism of the pullback along the identity with the given torsor is natural. -/
@[reassoc]
theorem pullbackId_hom_naturality {P Q : FrobeniusTorsor H σ} (f : P ⟶ Q) {ι : L →ₐ[k] L}
    (hι : ι = AlgHom.id k L) (h : σ.comp ι = ι.comp σ) :
    pullbackMap f ι h ≫ (Q.pullbackId hι h).hom = (P.pullbackId hι h).hom ≫ f :=
  hom_ext fun a ↦ by simp

/-- The pullback along a composite is isomorphic to the iterated pullback. -/
noncomputable def pullbackComp (P : FrobeniusTorsor H σ) (h : σ'.comp θ = θ.comp σ)
    (h' : σ''.comp θ' = θ'.comp σ') (h'' : σ''.comp θ'' = θ''.comp σ) (hθ : θ'.comp θ = θ'') :
    P.pullback θ'' h'' ≅ (P.pullback θ h).pullback θ' h' :=
  isoPullback (pullbackDesc h h' (P.toPullback θ'' h'') hθ) h'

@[simp]
theorem pullbackComp_hom_toPullback (P : FrobeniusTorsor H σ) (h : σ'.comp θ = θ.comp σ)
    (h' : σ''.comp θ' = θ'.comp σ') (h'' : σ''.comp θ'' = θ''.comp σ) (hθ : θ'.comp θ = θ'')
    (a : P.carrier) :
    (P.pullbackComp h h' h'' hθ).hom.comorphism.toAlgHom
        (((P.pullback θ h).toPullback θ' h').toAlgHom ((P.toPullback θ h).toAlgHom a)) =
      (P.toPullback θ'' h'').toAlgHom a := by
  simp [pullbackComp]

@[simp]
theorem pullbackComp_inv_toPullback (P : FrobeniusTorsor H σ) (h : σ'.comp θ = θ.comp σ)
    (h' : σ''.comp θ' = θ'.comp σ') (h'' : σ''.comp θ'' = θ''.comp σ) (hθ : θ'.comp θ = θ'')
    (a : P.carrier) :
    (P.pullbackComp h h' h'' hθ).inv.comorphism.toAlgHom ((P.toPullback θ'' h'').toAlgHom a) =
      ((P.pullback θ h).toPullback θ' h').toAlgHom ((P.toPullback θ h).toAlgHom a) := by
  rw [← pullbackComp_hom_toPullback P h h' h'' hθ, inv_comorphism_hom_comorphism_apply]

/-- Two maps to an iterated pullback are equal if they agree on the coordinate ring of `P`. -/
theorem hom_pullback_pullback_ext {P : FrobeniusTorsor H σ} {h : σ'.comp θ = θ.comp σ}
    {h' : σ''.comp θ' = θ'.comp σ'} {S : FrobeniusTorsor H σ''}
    {f g : S ⟶ (P.pullback θ h).pullback θ' h'}
    (H : ∀ a, f.comorphism.toAlgHom
          (((P.pullback θ h).toPullback θ' h').toAlgHom ((P.toPullback θ h).toAlgHom a)) =
        g.comorphism.toAlgHom
          (((P.pullback θ h).toPullback θ' h').toAlgHom ((P.toPullback θ h).toAlgHom a))) :
    f = g := by
  refine Hom.ext (SemilinearHom.pullback_ext fun x ↦ ?_)
  induction x using pullback_induction with
  | mul l a => simp [H]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The isomorphism of the pullback along a composite with the iterated pullback is natural. -/
@[reassoc]
theorem pullbackComp_hom_naturality {P Q : FrobeniusTorsor H σ} (f : P ⟶ Q)
    (h : σ'.comp θ = θ.comp σ) (h' : σ''.comp θ' = θ'.comp σ') (h'' : σ''.comp θ'' = θ''.comp σ)
    (hθ : θ'.comp θ = θ'') :
    pullbackMap f θ'' h'' ≫ (Q.pullbackComp h h' h'' hθ).hom =
      (P.pullbackComp h h' h'' hθ).hom ≫ pullbackMap (pullbackMap f θ h) θ' h' :=
  hom_pullback_pullback_ext fun a ↦ by simp

/-- The isomorphism `P ≅ σ^* P` given by the Frobenius is natural in `P`. -/
@[reassoc]
theorem frobeniusIso_hom_naturality {P Q : FrobeniusTorsor H σ} (f : P ⟶ Q) :
    f ≫ Q.frobeniusIso.hom = P.frobeniusIso.hom ≫ pullbackMap f σ rfl :=
  Hom.ext (SemilinearHom.pullback_ext fun a ↦ by simp)

/-- **The pullback of the isomorphism `P ≅ σ^* P` is that of the pullback of `P`.** The two are
compared by the isomorphisms of `θ^* σ^* P` and `σ'^* θ^* P` with the pullback along the composite
`θ ∘ σ = σ' ∘ θ`. -/
theorem frobeniusIso_pullback_hom (P : FrobeniusTorsor H σ) (h : σ'.comp θ = θ.comp σ)
    {ρ : L →ₐ[k] L'} (hρ : σ'.comp ρ = ρ.comp σ) (hθ : θ.comp σ = ρ) :
    (P.pullback θ h).frobeniusIso.hom =
      pullbackMap P.frobeniusIso.hom θ h ≫ (P.pullbackComp rfl h hρ hθ).inv ≫
        (P.pullbackComp h rfl hρ (h.trans hθ)).hom :=
  hom_pullback_pullback_ext fun a ↦ by simp

/-- The two isomorphisms from the pullback along a threefold composite to the threefold iterated
pullback agree. -/
theorem pullbackComp_assoc {L₃ : Type u} [CommRing L₃] [Algebra k L₃] {σ₃ : L₃ →ₐ[k] L₃}
    {θ₃ : L'' →ₐ[k] L₃} {θ₂₃ : L' →ₐ[k] L₃} {θ₁₂₃ : L →ₐ[k] L₃} (P : FrobeniusTorsor H σ)
    (h : σ'.comp θ = θ.comp σ) (h' : σ''.comp θ' = θ'.comp σ') (h₃ : σ₃.comp θ₃ = θ₃.comp σ'')
    (h₁₂ : σ''.comp θ'' = θ''.comp σ) (h₂₃ : σ₃.comp θ₂₃ = θ₂₃.comp σ')
    (h₁₂₃ : σ₃.comp θ₁₂₃ = θ₁₂₃.comp σ) (e₁₂ : θ'.comp θ = θ'') (e₂₃ : θ₃.comp θ' = θ₂₃)
    (e : θ₃.comp θ'' = θ₁₂₃) (e' : θ₂₃.comp θ = θ₁₂₃) :
    (P.pullbackComp h₁₂ h₃ h₁₂₃ e).hom ≫ pullbackMap (P.pullbackComp h h' h₁₂ e₁₂).hom θ₃ h₃ =
      (P.pullbackComp h h₂₃ h₁₂₃ e').hom ≫ ((P.pullback θ h).pullbackComp h' h₃ h₂₃ e₂₃).hom := by
  refine hom_pullback_pullback_ext fun x ↦ ?_
  induction x using pullback_induction with
  | mul l a => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- **Left unit coherence.** The isomorphism of the pullback along `θ` with the pullback along the
identity followed by `θ`, composed with the pullback along `θ` of the isomorphism `pullbackId`, is
the identity. -/
theorem pullbackComp_id_left (P : FrobeniusTorsor H σ) {ι : L →ₐ[k] L} (hι : ι = AlgHom.id k L)
    (h₀ : σ.comp ι = ι.comp σ) (h : σ'.comp θ = θ.comp σ) (e : θ.comp ι = θ) :
    (P.pullbackComp h₀ h h e).hom ≫ pullbackMap (P.pullbackId hι h₀).hom θ h = 𝟙 _ :=
  Hom.ext (SemilinearHom.pullback_ext fun a ↦ by simp)

/-- **Right unit coherence.** The isomorphism of the pullback along `θ` with the pullback along `θ`
followed by the identity, composed with the isomorphism `pullbackId`, is the identity. -/
theorem pullbackComp_id_right (P : FrobeniusTorsor H σ) {ι : L' →ₐ[k] L'}
    (hι : ι = AlgHom.id k L') (h : σ'.comp θ = θ.comp σ) (h₀ : σ'.comp ι = ι.comp σ')
    (e : ι.comp θ = θ) :
    (P.pullbackComp h h₀ h e).hom ≫ ((P.pullback θ h).pullbackId hι h₀).hom = 𝟙 _ :=
  Hom.ext (SemilinearHom.pullback_ext fun a ↦ by simp)

/-- Pullback along the identity is isomorphic to the identity functor. -/
@[simps!, expose]
noncomputable def pullbackIdIso {ι : L →ₐ[k] L} (hι : ι = AlgHom.id k L)
    (h : σ.comp ι = ι.comp σ) : pullbackFunctor (H := H) ι h ≅ 𝟭 (FrobeniusTorsor H σ) :=
  NatIso.ofComponents (fun P ↦ P.pullbackId hι h) fun f ↦ by
    rw [pullbackFunctor_map, Functor.id_map]
    exact pullbackId_hom_naturality f hι h

/-- Pullback along a composite is isomorphic to the composite of the pullbacks. -/
@[simps!, expose]
noncomputable def pullbackCompIso (h : σ'.comp θ = θ.comp σ) (h' : σ''.comp θ' = θ'.comp σ')
    (h'' : σ''.comp θ'' = θ''.comp σ) (hθ : θ'.comp θ = θ'') :
    pullbackFunctor (H := H) θ'' h'' ≅ pullbackFunctor θ h ⋙ pullbackFunctor θ' h' :=
  NatIso.ofComponents (fun P ↦ P.pullbackComp h h' h'' hθ) fun f ↦ by
    rw [pullbackFunctor_map, Functor.comp_map, pullbackFunctor_map, pullbackFunctor_map]
    exact pullbackComp_hom_naturality f h h' h'' hθ

end Functor

/-! ### The pseudofunctor of pullbacks -/

section Pseudofunctor

variable {k : Type w} [CommRing k] {C : Type u₁} [Category.{v₁} C]
  (H : Type v) [Semiring H] [Bialgebra k H] (F : C ⥤ CommAlgCat.{u} k) (φ : F ⟶ F)

-- The body is exposed so that the objects of `(pseudofunctor H F φ).obj R` are seen to be the
-- torsors with a Frobenius. The statements of the lemmas on `mapId` and `mapComp` below need this.
/-- **Coherent pullback of torsors with a Frobenius.** For a functor `F` to commutative algebras
over `k` with an endomorphism `φ`, the groupoids of torsors over the `F.obj R` with a Frobenius
over `φ.app R`, with their pullback functors, form a pseudofunctor. -/
@[expose]
noncomputable def pseudofunctor : LocallyDiscrete C ⥤ᵖ Cat.{max u v, max w (max u v + 1)} :=
  have hφ {R S : C} (f : R ⟶ S) :
      (φ.app S).hom.comp (F.map f).hom = (F.map f).hom.comp (φ.app R).hom :=
    congrArg CommAlgCat.Hom.hom (φ.naturality f)
  have hid (R : C) : (F.map (𝟙 R)).hom = AlgHom.id k _ :=
    congrArg CommAlgCat.Hom.hom (F.map_id R)
  have hcomp {R S T : C} (f : R ⟶ S) (g : S ⟶ T) (fg : R ⟶ T) (h : f ≫ g = fg) :
      (F.map g).hom.comp (F.map f).hom = (F.map fg).hom := by
    rw [← h, F.map_comp, CommAlgCat.hom_comp]
  LocallyDiscrete.mkCatPseudofunctor
    (obj := fun R ↦ Cat.of (FrobeniusTorsor H (φ.app R).hom))
    (fun f ↦ pullbackFunctor (F.map f).hom (hφ f))
    (fun R ↦ pullbackIdIso (hid R) (hφ _))
    (fun f g fg h ↦ pullbackCompIso (hφ f) (hφ g) (hφ fg) (hcomp f g fg h))
    (fun f g h fg gh fgh hfg hgh hfgh P ↦ pullbackComp_assoc P (hφ f) (hφ g) (hφ h) (hφ fg) (hφ gh)
      (hφ fgh) (hcomp f g fg hfg) (hcomp g h gh hgh) (hcomp fg h fgh hfgh)
      (hcomp f gh fgh (Category.comp_eq_of_comp_eq hfg hgh hfgh)))
    (fun f P ↦ pullbackComp_id_left P (hid _) (hφ _) (hφ f) (hcomp _ f f (Category.id_comp f)))
    (fun f P ↦ pullbackComp_id_right P (hid _) (hφ f) (hφ _) (hcomp f _ f (Category.comp_id f)))

@[simp]
theorem pseudofunctor_obj (R : LocallyDiscrete C) :
    (pseudofunctor H F φ).obj R = Cat.of (FrobeniusTorsor H (φ.app R.as).hom) :=
  rfl

/-- The pseudofunctor sends a map of `C` to the pullback functor. -/
@[simp]
theorem pseudofunctor_map_toFunctor {R S : LocallyDiscrete C} (f : R ⟶ S) :
    ((pseudofunctor H F φ).map f).toFunctor = pullbackFunctor (F.map f.as).hom
      (congrArg CommAlgCat.Hom.hom (φ.naturality f.as)) :=
  rfl

/-- The unit isomorphisms of the pseudofunctor are the isomorphisms `pullbackId`. -/
@[simp]
theorem pseudofunctor_mapId_hom_toNatTrans_app (R : LocallyDiscrete C)
    (P : FrobeniusTorsor H (φ.app R.as).hom) :
    ((pseudofunctor H F φ).mapId R).hom.toNatTrans.app P =
      (P.pullbackId (congrArg CommAlgCat.Hom.hom (F.map_id R.as))
        (congrArg CommAlgCat.Hom.hom (φ.naturality (𝟙 R.as)))).hom :=
  rfl

/-- The inverses of the unit isomorphisms of the pseudofunctor are those of `pullbackId`. -/
@[simp]
theorem pseudofunctor_mapId_inv_toNatTrans_app (R : LocallyDiscrete C)
    (P : FrobeniusTorsor H (φ.app R.as).hom) :
    ((pseudofunctor H F φ).mapId R).inv.toNatTrans.app P =
      (P.pullbackId (congrArg CommAlgCat.Hom.hom (F.map_id R.as))
        (congrArg CommAlgCat.Hom.hom (φ.naturality (𝟙 R.as)))).inv :=
  rfl

/-- The composition isomorphisms of the pseudofunctor are the isomorphisms `pullbackComp`. -/
@[simp]
theorem pseudofunctor_mapComp_hom_toNatTrans_app {R S T : LocallyDiscrete C} (f : R ⟶ S)
    (g : S ⟶ T) (P : FrobeniusTorsor H (φ.app R.as).hom) :
    ((pseudofunctor H F φ).mapComp f g).hom.toNatTrans.app P =
      (P.pullbackComp (congrArg CommAlgCat.Hom.hom (φ.naturality f.as))
        (congrArg CommAlgCat.Hom.hom (φ.naturality g.as))
        (congrArg CommAlgCat.Hom.hom (φ.naturality (f.as ≫ g.as)))
        (congrArg CommAlgCat.Hom.hom (F.map_comp f.as g.as)).symm).hom :=
  rfl

/-- The inverses of the composition isomorphisms of the pseudofunctor are those of
`pullbackComp`. -/
@[simp]
theorem pseudofunctor_mapComp_inv_toNatTrans_app {R S T : LocallyDiscrete C} (f : R ⟶ S)
    (g : S ⟶ T) (P : FrobeniusTorsor H (φ.app R.as).hom) :
    ((pseudofunctor H F φ).mapComp f g).inv.toNatTrans.app P =
      (P.pullbackComp (congrArg CommAlgCat.Hom.hom (φ.naturality f.as))
        (congrArg CommAlgCat.Hom.hom (φ.naturality g.as))
        (congrArg CommAlgCat.Hom.hom (φ.naturality (f.as ≫ g.as)))
        (congrArg CommAlgCat.Hom.hom (F.map_comp f.as g.as)).symm).inv :=
  rfl

end Pseudofunctor

end FrobeniusTorsor

end TauCeti
