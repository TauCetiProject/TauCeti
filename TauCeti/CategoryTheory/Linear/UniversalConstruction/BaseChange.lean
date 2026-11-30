/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Linear.UniversalConstruction.Reconstruction
public import Mathlib.LinearAlgebra.TensorProduct.Lift

/-!
# Coefficient change for resolved state spaces

A finite resolution of an identity through a distinguished object makes coefficient change
of universal-construction state spaces invertible. The comparison sends `s ⊗ [a]` to
`s • [F(a)]`, where `F` is a coefficient-compatible linear functor. Its inverse uses the
outgoing tests in the resolution as coordinates. The target category may have additional
fillings and tests: the transported resolution still reconstructs every target state.

No flatness or freeness is assumed, and no general commutation of pairing radicals with
scalar extension is asserted. This is the coefficient-change argument using explicit
identity resolutions, as in H. Goertz, L. Marino and P. Wedrich,
*Monoidal 2-categories from foam evaluation*, arXiv:2602.11120v1, Lemmas 3.24–3.26.
-/

public section

noncomputable section

open CategoryTheory TensorProduct

namespace TauCeti.UniversalConstruction

universe u v u' v' w w'

variable {R : Type w} {S : Type w'} [CommRing R] [CommRing S] [Algebra R S]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear R D] [Linear S D]
  [∀ X Y : D, IsScalarTower R S (X ⟶ Y)]
  (U : C) (ev : (U ⟶ U) →ₗ[R] R)
  (F : C ⥤ D) [F.Additive] [F.Linear R]
  (ev' : (F.obj U ⟶ F.obj U) →ₗ[S] S)
  (hmul : ∀ a b : U ⟶ U, ev (a ≫ b) = ev a * ev b)
  (hmul' : ∀ a b : F.obj U ⟶ F.obj U, ev' (a ≫ b) = ev' a * ev' b)
  (hev : ∀ k : U ⟶ U, ev' (F.map k) = algebraMap R S (ev k))

section Resolution

variable {X : C} {ι : Type*} (s : Finset ι)
  (a : ι → (U ⟶ X)) (b : ι → (X ⟶ U))
  (h : ∑ i ∈ s, b i ≫ a i = 𝟙 X)

omit [∀ X Y : D, IsScalarTower R S (X ⟶ Y)] [F.Linear R] [Linear R D] in
include hmul' hev h in
/-- A finite identity resolution guarantees that a coefficient-compatible functor sends
invisible fillings to zero states, even against additional tests in the target category. -/
theorem mk_map_eq_zero_of_mem_radical {f : U ⟶ X} (hf : f ∈ radical U ev X) :
    (Submodule.Quotient.mk (F.map f) : State (F.obj U) ev' (F.obj X)) = 0 := by
  have h' : ∑ i ∈ s, F.map (b i) ≫ F.map (a i) = 𝟙 (F.obj X) := by
    simpa only [F.map_sum, F.map_comp, F.map_id] using congrArg F.map h
  rw [← sum_statePairing_smul_eq (F.obj U) ev' hmul' s
    (fun i ↦ F.map (a i)) (fun i ↦ F.map (b i)) h'
    (Submodule.Quotient.mk (F.map f))]
  apply Finset.sum_eq_zero
  intro i _
  rw [statePairing_mk, pairing_apply, ← F.map_comp, hev,
    (mem_radical_iff U ev f).1 hf (b i), map_zero, zero_smul]

/-- The map on states induced by a coefficient-compatible functor, when the source object
has a finite identity resolution. -/
def mapOfIdEqSum : State U ev X →ₗ[R] State (F.obj U) ev' (F.obj X) :=
  (radical U ev X).liftQ
    (((radical (F.obj U) ev' (F.obj X)).mkQ.restrictScalars R).comp
      (F.mapLinearMap R)) (by
        intro f hf
        exact mk_map_eq_zero_of_mem_radical U ev F ev' hmul' hev s a b h hf)

/-- The induced map sends a filling class to the class of its image. -/
@[simp] theorem mapOfIdEqSum_mk (f : U ⟶ X) :
    mapOfIdEqSum U ev F ev' hmul' hev s a b h (Submodule.Quotient.mk f) =
      Submodule.Quotient.mk (F.map f) := (rfl)

/-- Testing a transported state against a transported outgoing morphism is scalar change
of the original pairing. -/
@[simp] theorem statePairing_mapOfIdEqSum (x : State U ev X) (g : X ⟶ U) :
    statePairing (F.obj U) ev' (F.obj X)
      (mapOfIdEqSum U ev F ev' hmul' hev s a b h x) (F.map g) =
        algebraMap R S (statePairing U ev X x g) := by
  obtain ⟨f, rfl⟩ := (radical U ev X).mkQ_surjective x
  simp only [Submodule.mkQ_apply, mapOfIdEqSum_mk, statePairing_mk,
    pairing_apply, ← F.map_comp, hev]

/-- The canonical scalar-extension comparison on a resolved state module. -/
private def baseChangeMapOfIdEqSum :
    S ⊗[R] State U ev X →ₗ[S] State (F.obj U) ev' (F.obj X) :=
  (mapOfIdEqSum U ev F ev' hmul' hev s a b h).liftBaseChange S

/-- The coefficient comparison scales the transported filling class. -/
@[simp] private theorem baseChangeMapOfIdEqSum_tmul (r : S) (x : State U ev X) :
    baseChangeMapOfIdEqSum U ev F ev' hmul' hev s a b h (r ⊗ₜ[R] x) =
      r • mapOfIdEqSum U ev F ev' hmul' hev s a b h x := (rfl)

/-- The inverse comparison contracts a target state against the transported outgoing tests,
then uses the corresponding original fillings. -/
private def baseChangeInverse :
    State (F.obj U) ev' (F.obj X) →ₗ[S] S ⊗[R] State U ev X :=
  ∑ i ∈ s, (LinearMap.toSpanSingleton S _
    ((1 : S) ⊗ₜ[R] (Submodule.Quotient.mk (a i) : State U ev X))).comp
      ((statePairing (F.obj U) ev' (F.obj X)).flip (F.map (b i)))

omit [∀ X Y : D, IsScalarTower R S (X ⟶ Y)] [F.Additive] [F.Linear R] [Linear R D] in
private theorem baseChangeInverse_apply (y : State (F.obj U) ev' (F.obj X)) :
    baseChangeInverse U ev F ev' s a b y =
      ∑ i ∈ s, statePairing (F.obj U) ev' (F.obj X) y (F.map (b i)) •
        ((1 : S) ⊗ₜ[R] (Submodule.Quotient.mk (a i) : State U ev X)) := by
  simp only [baseChangeInverse, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearMap.toSpanSingleton_apply, LinearMap.flip_apply]

private theorem baseChangeMap_inverse :
    (baseChangeMapOfIdEqSum U ev F ev' hmul' hev s a b h).comp
      (baseChangeInverse U ev F ev' s a b) = LinearMap.id := by
  have h' : ∑ i ∈ s, F.map (b i) ≫ F.map (a i) = 𝟙 (F.obj X) := by
    simpa only [F.map_sum, F.map_comp, F.map_id] using congrArg F.map h
  apply LinearMap.ext
  intro y
  simp only [LinearMap.comp_apply, baseChangeInverse_apply, map_sum, map_smul,
    baseChangeMapOfIdEqSum_tmul, mapOfIdEqSum_mk, one_smul, LinearMap.id_apply]
  exact sum_statePairing_smul_eq (F.obj U) ev' hmul' s
    (fun i ↦ F.map (a i)) (fun i ↦ F.map (b i)) h' y

include hmul in
private theorem baseChangeInverse_map :
    (baseChangeInverse U ev F ev' s a b).comp
      (baseChangeMapOfIdEqSum U ev F ev' hmul' hev s a b h) = LinearMap.id := by
  apply AlgebraTensorModule.ext
  intro r x
  simp only [LinearMap.comp_apply, baseChangeMapOfIdEqSum_tmul, map_smul,
    baseChangeInverse_apply, statePairing_mapOfIdEqSum, LinearMap.id_apply]
  have hx := congrArg (fun z : State U ev X ↦ (1 : S) ⊗ₜ[R] z)
    (sum_statePairing_smul_eq U ev hmul s a b h x)
  rw [tmul_sum] at hx
  simp only [tmul_smul] at hx
  simp only [IsScalarTower.algebraMap_smul]
  rw [hx]
  simp only [smul_tmul', smul_eq_mul, mul_one]

/-- Finite identity resolutions make scalar extension of states an isomorphism. The
comparison is canonical on filling classes; no flatness or basis hypothesis is needed. -/
def baseChangeEquivOfIdEqSum :
    S ⊗[R] State U ev X ≃ₗ[S] State (F.obj U) ev' (F.obj X) :=
  LinearEquiv.ofLinearMap (baseChangeMapOfIdEqSum U ev F ev' hmul' hev s a b h)
    (baseChangeInverse U ev F ev' s a b)
    (baseChangeMap_inverse U ev F ev' hmul' hev s a b h)
    (baseChangeInverse_map U ev F ev' hmul hmul' hev s a b h)

/-- The state-space base-change equivalence sends a pure tensor of a filling class to the
scaled class of its image under the functor. -/
@[simp] theorem baseChangeEquivOfIdEqSum_tmul_mk (r : S) (f : U ⟶ X) :
    baseChangeEquivOfIdEqSum U ev F ev' hmul hmul' hev s a b h
      (r ⊗ₜ[R] (Submodule.Quotient.mk f : State U ev X)) =
        r • Submodule.Quotient.mk (F.map f) := (rfl)

/-- The inverse base-change equivalence is computed by the transported outgoing tests. -/
theorem baseChangeEquivOfIdEqSum_symm_apply (y : State (F.obj U) ev' (F.obj X)) :
    (baseChangeEquivOfIdEqSum U ev F ev' hmul hmul' hev s a b h).symm y =
      ∑ i ∈ s, statePairing (F.obj U) ev' (F.obj X) y (F.map (b i)) •
        ((1 : S) ⊗ₜ[R] (Submodule.Quotient.mk (a i) : State U ev X)) :=
  baseChangeInverse_apply U ev F ev' s a b y

/-- The coefficient comparison is independent of the chosen finite identity resolution. -/
theorem baseChangeEquivOfIdEqSum_eq {κ : Type*} (t : Finset κ)
    (c : κ → (U ⟶ X)) (d : κ → (X ⟶ U))
    (k : ∑ j ∈ t, d j ≫ c j = 𝟙 X) :
    baseChangeEquivOfIdEqSum U ev F ev' hmul hmul' hev s a b h =
      baseChangeEquivOfIdEqSum U ev F ev' hmul hmul' hev t c d k := by
  apply LinearEquiv.toLinearMap_injective
  apply AlgebraTensorModule.ext
  intro r x
  obtain ⟨f, rfl⟩ := (radical U ev X).mkQ_surjective x
  simp only [LinearEquiv.coe_coe, Submodule.mkQ_apply, baseChangeEquivOfIdEqSum_tmul_mk]

/-- Coefficient change of resolved state modules commutes with the action of morphisms. -/
theorem baseChangeEquivOfIdEqSum_naturality {Y : C} {κ : Type*} (t : Finset κ)
    (c : κ → (U ⟶ Y)) (d : κ → (Y ⟶ U))
    (k : ∑ j ∈ t, d j ≫ c j = 𝟙 Y) (f : X ⟶ Y) :
    (stateMap (F.obj U) ev' (F.map f)).comp
        (baseChangeEquivOfIdEqSum U ev F ev' hmul hmul' hev s a b h).toLinearMap =
      (baseChangeEquivOfIdEqSum U ev F ev' hmul hmul' hev t c d k).toLinearMap.comp
        ((stateMap U ev f).baseChange S) := by
  apply AlgebraTensorModule.ext
  intro r x
  obtain ⟨g, rfl⟩ := (radical U ev X).mkQ_surjective x
  simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul, Submodule.mkQ_apply,
    LinearEquiv.coe_coe, baseChangeEquivOfIdEqSum_tmul_mk, stateMap_mk, map_smul, F.map_comp]

end Resolution

end TauCeti.UniversalConstruction
