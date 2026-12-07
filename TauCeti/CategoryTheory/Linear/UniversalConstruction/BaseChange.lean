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

section Radical

variable {X : C}
  (hrad : ∀ f ∈ radical U ev X, F.map f ∈ radical (F.obj U) ev' (F.obj X))

/-- A radical-preserving linear functor induces a map on states. No identity resolution
or multiplicativity of the evaluations is required. -/
def stateMapOfRadical : State U ev X →ₗ[R] State (F.obj U) ev' (F.obj X) :=
  (radical U ev X).liftQ
    (((radical (F.obj U) ev' (F.obj X)).mkQ.restrictScalars R).comp
      (F.mapLinearMap R)) (by
        intro f hf
        exact (Submodule.Quotient.mk_eq_zero _).2 (hrad f hf))

/-- The induced state map sends a filling class to the class of its image. -/
@[simp] theorem stateMapOfRadical_mk (f : U ⟶ X) :
    stateMapOfRadical U ev F ev' hrad (Submodule.Quotient.mk f) =
      Submodule.Quotient.mk (F.map f) := (rfl)

include hev in
/-- Testing a transported state against a transported outgoing morphism is scalar change
of the original pairing. -/
@[simp] theorem statePairing_stateMapOfRadical (x : State U ev X) (g : X ⟶ U) :
    statePairing (F.obj U) ev' (F.obj X)
      (stateMapOfRadical U ev F ev' hrad x) (F.map g) =
        algebraMap R S (statePairing U ev X x g) := by
  obtain ⟨f, rfl⟩ := (radical U ev X).mkQ_surjective x
  simp only [Submodule.mkQ_apply, stateMapOfRadical_mk, statePairing_mk,
    pairing_apply, ← F.map_comp, hev]

/-- Transport of states by a radical-preserving functor commutes with postcomposition. -/
theorem stateMapOfRadical_naturality {Y : C}
    (hradY : ∀ g ∈ radical U ev Y, F.map g ∈ radical (F.obj U) ev' (F.obj Y))
    (f : X ⟶ Y) :
    ((stateMap (F.obj U) ev' (F.map f)).restrictScalars R).comp
        (stateMapOfRadical U ev F ev' hrad) =
      (stateMapOfRadical U ev F ev' hradY).comp (stateMap U ev f) := by
  apply LinearMap.ext
  intro x
  obtain ⟨g, rfl⟩ := (radical U ev X).mkQ_surjective x
  simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, Submodule.mkQ_apply,
    stateMapOfRadical_mk, stateMap_mk, F.map_comp]

/-- Scalar extension of the radical-preserving state map commutes with postcomposition. -/
theorem stateMapOfRadical_liftBaseChange_naturality {Y : C}
    (hradY : ∀ g ∈ radical U ev Y, F.map g ∈ radical (F.obj U) ev' (F.obj Y))
    (f : X ⟶ Y) :
    (stateMap (F.obj U) ev' (F.map f)).comp
        ((stateMapOfRadical U ev F ev' hrad).liftBaseChange S) =
      ((stateMapOfRadical U ev F ev' hradY).liftBaseChange S).comp
        ((stateMap U ev f).baseChange S) := by
  rw [LinearMap.comp_liftBaseChange, stateMapOfRadical_naturality,
    LinearMap.liftBaseChange_comp]

end Radical

section Resolution

variable {X : C} {ι : Type*} (s : Finset ι)
  (a : ι → (U ⟶ X)) (b : ι → (X ⟶ U))
  (h : ∑ i ∈ s, b i ≫ a i = 𝟙 X)

omit [∀ X Y : D, IsScalarTower R S (X ⟶ Y)] [F.Linear R] [Linear R D]
  [Linear R C] [Algebra R S] [CommRing R] in
include hmul' h in
private theorem sum_statePairing_map_smul_eq (y : State (F.obj U) ev' (F.obj X)) :
    ∑ i ∈ s, statePairing (F.obj U) ev' (F.obj X) y (F.map (b i)) •
      Submodule.Quotient.mk (F.map (a i)) = y := by
  apply sum_statePairing_smul_eq (F.obj U) ev' hmul' s
    (fun i ↦ F.map (a i)) (fun i ↦ F.map (b i))
  simpa only [F.map_sum, F.map_comp, F.map_id] using congrArg F.map h

omit [∀ X Y : D, IsScalarTower R S (X ⟶ Y)] [F.Linear R] [Linear R D] in
include hmul' hev h in
/-- A finite identity resolution guarantees that a coefficient-compatible functor preserves
radicals, even against additional tests in the target category. -/
theorem map_mem_radical_of_id_eq_sum (f : U ⟶ X) (hf : f ∈ radical U ev X) :
    F.map f ∈ radical (F.obj U) ev' (F.obj X) := by
  rw [← Submodule.Quotient.mk_eq_zero]
  rw [← sum_statePairing_map_smul_eq U F ev' hmul' s a b h
    (Submodule.Quotient.mk (F.map f))]
  apply Finset.sum_eq_zero
  intro i _
  rw [statePairing_mk, pairing_apply, ← F.map_comp, hev,
    (mem_radical_iff U ev f).1 hf (b i), map_zero, zero_smul]

/-- The inverse comparison contracts a target state against the transported outgoing tests,
then uses the corresponding original fillings. -/
private def baseChangeInverse :
    State (F.obj U) ev' (F.obj X) →ₗ[S] S ⊗[R] State U ev X :=
  ∑ i ∈ s, (LinearMap.toSpanSingleton S _
    ((1 : S) ⊗ₜ[R] (Submodule.Quotient.mk (a i) : State U ev X))).comp
      (outgoingPairing (F.obj U) ev' (F.obj X) (F.map (b i)))

omit [∀ X Y : D, IsScalarTower R S (X ⟶ Y)] [F.Additive] [F.Linear R] [Linear R D] in
private theorem baseChangeInverse_apply (y : State (F.obj U) ev' (F.obj X)) :
    baseChangeInverse U ev F ev' s a b y =
      ∑ i ∈ s, statePairing (F.obj U) ev' (F.obj X) y (F.map (b i)) •
        ((1 : S) ⊗ₜ[R] (Submodule.Quotient.mk (a i) : State U ev X)) := by
  simp only [baseChangeInverse, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearMap.toSpanSingleton_apply, outgoingPairing_apply]

variable (hrad : ∀ f ∈ radical U ev X, F.map f ∈ radical (F.obj U) ev' (F.obj X))

include hmul' h in
private theorem baseChangeMap_inverse :
    ((stateMapOfRadical U ev F ev' hrad).liftBaseChange S).comp
      (baseChangeInverse U ev F ev' s a b) = LinearMap.id := by
  apply LinearMap.ext
  intro y
  simp only [LinearMap.comp_apply, baseChangeInverse_apply, map_sum, map_smul,
    LinearMap.liftBaseChange_tmul, stateMapOfRadical_mk, one_smul, LinearMap.id_apply]
  exact sum_statePairing_map_smul_eq U F ev' hmul' s a b h y

include hmul hev h in
private theorem baseChangeInverse_map :
    (baseChangeInverse U ev F ev' s a b).comp
      ((stateMapOfRadical U ev F ev' hrad).liftBaseChange S) = LinearMap.id := by
  apply AlgebraTensorModule.ext
  intro r x
  simp only [LinearMap.comp_apply, LinearMap.liftBaseChange_tmul, map_smul,
    baseChangeInverse_apply, statePairing_stateMapOfRadical U ev F ev' hev, LinearMap.id_apply]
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
  let hrad := map_mem_radical_of_id_eq_sum U ev F ev' hmul' hev s a b h
  LinearEquiv.ofLinearMap ((stateMapOfRadical U ev F ev' hrad).liftBaseChange S)
    (baseChangeInverse U ev F ev' s a b)
    (baseChangeMap_inverse U ev F ev' hmul' s a b h hrad)
    (baseChangeInverse_map U ev F ev' hmul hev s a b h hrad)

/-- The forward map of the resolved equivalence is the scalar extension of the
radical-preserving state map. -/
@[simp] theorem baseChangeEquivOfIdEqSum_toLinearMap :
    (baseChangeEquivOfIdEqSum U ev F ev' hmul hmul' hev s a b h).toLinearMap =
      (stateMapOfRadical U ev F ev'
        (map_mem_radical_of_id_eq_sum U ev F ev' hmul' hev s a b h)).liftBaseChange S := (rfl)

/-- The state-space base-change equivalence scales the transported state on pure tensors. -/
@[simp] theorem baseChangeEquivOfIdEqSum_tmul (r : S) (x : State U ev X) :
    baseChangeEquivOfIdEqSum U ev F ev' hmul hmul' hev s a b h (r ⊗ₜ[R] x) =
      r • stateMapOfRadical U ev F ev'
        (map_mem_radical_of_id_eq_sum U ev F ev' hmul' hev s a b h) x := (rfl)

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
      baseChangeEquivOfIdEqSum U ev F ev' hmul hmul' hev t c d k :=
  LinearEquiv.toLinearMap_injective rfl

end Resolution

end TauCeti.UniversalConstruction
