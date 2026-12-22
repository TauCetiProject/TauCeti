/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.KrullTopology
public import TauCeti.Algebra.TensorProduct.BaseChange
public import TauCeti.RepresentationTheory.Smooth.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Operations
import Mathlib.Topology.Algebra.MulAction
import TauCeti.Algebra.TensorProduct.Galois
import TauCeti.RepresentationTheory.GaloisDescent.Discrete

/-!
# Galois descent of an algebra along a continuous semilinear action

Let `L / k` be a Galois extension, possibly of infinite degree, and let `A` be an `L`-algebra. A
*continuous semilinear action* of `Gal(L/k)` on `A` is an action by ring automorphisms with
`ρ σ (c • a) = σ c • ρ σ a` for `c ∈ L`, such that every element of `A` has an open stabilizer in
the Krull topology. Its invariants `A₀` form a `k`-algebra, and multiplication is an equivariant
isomorphism `L ⊗[k] A₀ ≃ₐ[L] A`. So the action descends the algebra `A` to `k`. No finiteness of
`A` or of `L / k` is assumed, and `A` need not be commutative.

## Main definitions

* `TauCeti.ContinuousSemilinearAction`: continuous semilinear actions on an `L`-algebra.
* `TauCeti.ContinuousSemilinearAction.standard`: the action on a scalar extension `L ⊗[k] B`.
* `TauCeti.ContinuousSemilinearAction.ofFinite`: for a finite extension, every semilinear action
  is continuous.
* `TauCeti.ContinuousSemilinearAction.invariants`: the descended `k`-algebra.
* `TauCeti.ContinuousSemilinearAction.invariantsMap`: the map on invariants given by an
  equivariant map of `L`-algebras.
* `TauCeti.ContinuousSemilinearAction.baseChangeEquiv`: the isomorphism `L ⊗[k] A₀ ≃ₐ[L] A`.

## Main results

* `TauCeti.ContinuousSemilinearAction.continuous_iff`: open stabilizers are the same as joint
  continuity for the discrete topology on `A`.
* `TauCeti.ContinuousSemilinearAction.map_baseChangeEquiv_tmul`: the isomorphism is natural in
  equivariant maps of `L`-algebras.
* `TauCeti.galois_descent_affine`: a commutative algebra with a continuous semilinear action is
  equivariantly a scalar extension of a commutative `k`-algebra.

## References

* J. S. Milne, *Algebraic Groups* (2017), Appendix A.64.
-/

public section

open scoped TensorProduct

universe u v w

namespace TauCeti

/-- A semilinear action of `Gal(L/k)` on an `L`-algebra `A` by ring automorphisms, such that every
element of `A` has an open stabilizer in the Krull topology. -/
@[ext]
structure ContinuousSemilinearAction (k L A : Type*) [Field k] [Field L] [Algebra k L]
    [Semiring A] [Algebra L A] where
  /-- The action of the Galois group by ring automorphisms. -/
  ρ : (L ≃ₐ[k] L) →* RingAut A
  /-- The action is semilinear over the action of the Galois group on `L`. -/
  semilinear : ∀ (σ : L ≃ₐ[k] L) (c : L) (a : A), ρ σ (c • a) = σ c • ρ σ a
  /-- Every element has an open stabilizer. -/
  open_stabilizer : ∀ a : A, IsOpen {σ : L ≃ₐ[k] L | ρ σ a = a}

namespace ContinuousSemilinearAction

variable {k : Type u} {L : Type v} {A : Type w} [Field k] [Field L] [Algebra k L]

section Semiring

variable [Semiring A] [Algebra L A]

omit [Algebra L A] in
/-- The stabilizers of an action by ring automorphisms are open exactly when the action is jointly
continuous for the discrete topology on the algebra. -/
theorem continuous_iff [TopologicalSpace A] [DiscreteTopology A]
    (ρ : (L ≃ₐ[k] L) →* RingAut A) :
    (Continuous fun p : (L ≃ₐ[k] L) × A => ρ p.1 p.2) ↔
      ∀ a : A, IsOpen {σ : L ≃ₐ[k] L | ρ σ a = a} := by
  let : MulAction (L ≃ₐ[k] L) A := MulAction.compHom A ρ
  exact ⟨fun h a ↦ have : ContinuousSMul (L ≃ₐ[k] L) A := ⟨h⟩
      (continuousSMul_iff_stabilizer_isOpen.mp this a),
    fun h ↦ (continuousSMul_iff_stabilizer_isOpen.mpr h).continuous_smul⟩

/-- Every semilinear action of the Galois group of a finite extension is continuous. -/
def ofFinite [FiniteDimensional k L] (ρ : (L ≃ₐ[k] L) →* RingAut A)
    (h : ∀ (σ : L ≃ₐ[k] L) (c : L) (a : A), ρ σ (c • a) = σ c • ρ σ a) :
    ContinuousSemilinearAction k L A where
  ρ := ρ
  semilinear := h
  open_stabilizer _ := isOpen_discrete _

/-- The action of `TauCeti.ContinuousSemilinearAction.ofFinite` is the given one. -/
@[simp]
theorem ofFinite_ρ [FiniteDimensional k L] (ρ : (L ≃ₐ[k] L) →* RingAut A)
    (h : ∀ (σ : L ≃ₐ[k] L) (c : L) (a : A), ρ σ (c • a) = σ c • ρ σ a) :
    (ofFinite ρ h).ρ = ρ :=
  (rfl)

variable (k L) in
/-- The standard action on a scalar extension `L ⊗[k] B`, through the scalar factor. -/
noncomputable def standard [Algebra.IsIntegral k L] (B : Type*) [Semiring B] [Algebra k B] :
    ContinuousSemilinearAction k L (L ⊗[k] B) where
  ρ := MulSemiringAction.toRingAut (L ≃ₐ[k] L) (L ⊗[k] B)
  semilinear σ c x := by
    rw [MulSemiringAction.toRingAut_apply, MulSemiringAction.toRingEquiv_apply_apply,
      MulSemiringAction.toRingEquiv_apply_apply, Algebra.smul_def, Algebra.smul_def, smul_mul',
      Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply]
    exact congrArg (· * σ • x) (ScalarAut.smul_tmul σ _ _)
  open_stabilizer x := ScalarAut.stabilizer_isOpen_of_isIntegral x

/-- The standard action is the scalar-factor action of the Galois group. -/
@[simp]
theorem standard_ρ_apply [Algebra.IsIntegral k L] {B : Type*} [Semiring B] [Algebra k B]
    (σ : L ≃ₐ[k] L) (x : L ⊗[k] B) : (standard k L B).ρ σ x = σ • x :=
  (rfl)

variable (act : ContinuousSemilinearAction k L A) [Algebra k A] [IsScalarTower k L A]

/-- A continuous semilinear action is an action by `k`-algebra automorphisms. -/
def toAlgAut : (L ≃ₐ[k] L) →* (A ≃ₐ[k] A) where
  toFun σ := AlgEquiv.ofCommutes (act.ρ σ) fun c ↦ by
    rw [IsScalarTower.algebraMap_apply k L A, Algebra.algebraMap_eq_smul_one, act.semilinear,
      map_one, AlgEquiv.commutes]
  map_one' := AlgEquiv.ext fun a ↦ by simp
  map_mul' σ τ := AlgEquiv.ext fun a ↦ by simp

/-- The `k`-algebra automorphisms of a continuous semilinear action act as the action. -/
@[simp]
theorem toAlgAut_apply (σ : L ≃ₐ[k] L) (a : A) : act.toAlgAut σ a = act.ρ σ a :=
  (rfl)

/-- The `k`-linear representation of the Galois group underlying a continuous semilinear
action. -/
def toRepresentation : Representation k (L ≃ₐ[k] L) A :=
  (AlgEquiv.toLinearMapHom k A).comp act.toAlgAut

/-- The underlying representation acts as the action. -/
@[simp]
theorem toRepresentation_apply (σ : L ≃ₐ[k] L) (a : A) : act.toRepresentation σ a = act.ρ σ a :=
  (rfl)

/-- The underlying representation is smooth. -/
instance isSmooth_toRepresentation : act.toRepresentation.IsSmooth := by
  refine (Representation.isSmooth_iff _).mpr fun a ↦ ?_
  simpa only [Representation.coe_stabilizer, toRepresentation_apply] using act.open_stabilizer a

/-- The `k`-algebra of elements fixed by a continuous semilinear action. -/
def invariants : Subalgebra k A where
  carrier := {a | ∀ σ, act.ρ σ a = a}
  mul_mem' ha hb σ := by rw [map_mul, ha, hb]
  add_mem' ha hb σ := by rw [map_add, ha, hb]
  algebraMap_mem' c σ := (act.toAlgAut σ).commutes c

/-- An element is invariant when every element of the Galois group fixes it. -/
@[simp]
theorem mem_invariants {a : A} : a ∈ act.invariants ↔ ∀ σ, act.ρ σ a = a :=
  Iff.rfl

section Map

variable {act} {A' A'' : Type*} [Semiring A'] [Algebra L A'] [Algebra k A'] [IsScalarTower k L A']
  [Semiring A''] [Algebra L A''] [Algebra k A''] [IsScalarTower k L A'']
  {act' : ContinuousSemilinearAction k L A'} {act'' : ContinuousSemilinearAction k L A''}

/-- An equivariant map of `L`-algebras restricts to a map of `k`-algebras on the invariants. -/
def invariantsMap (f : A →ₐ[L] A') (hf : ∀ σ a, f (act.ρ σ a) = act'.ρ σ (f a)) :
    act.invariants →ₐ[k] act'.invariants :=
  ((f.restrictScalars k).comp act.invariants.val).codRestrict act'.invariants fun b ↦
    act'.mem_invariants.mpr fun σ ↦
      (hf σ b).symm.trans (congrArg f (act.mem_invariants.mp b.property σ))

/-- The map on invariants is the restriction of the given map. -/
@[simp]
theorem coe_invariantsMap (f : A →ₐ[L] A') (hf : ∀ σ a, f (act.ρ σ a) = act'.ρ σ (f a))
    (b : act.invariants) : (invariantsMap f hf b : A') = f b :=
  (rfl)

/-- The identity restricts to the identity of the invariants. -/
@[simp]
theorem invariantsMap_id :
    invariantsMap (AlgHom.id L A) (fun _ _ ↦ rfl) = AlgHom.id k act.invariants :=
  (rfl)

/-- Restriction to the invariants is compatible with composition. -/
theorem invariantsMap_comp (g : A' →ₐ[L] A'') (hg : ∀ σ a, g (act'.ρ σ a) = act''.ρ σ (g a))
    (f : A →ₐ[L] A') (hf : ∀ σ a, f (act.ρ σ a) = act'.ρ σ (f a)) :
    invariantsMap (g.comp f) (fun σ a ↦ (congrArg g (hf σ a)).trans (hg σ (f a))) =
      (invariantsMap g hg).comp (invariantsMap f hf) :=
  (rfl)

end Map

end Semiring

/-- The elements of `L ⊗[k] B` fixed by the standard action are those of `B`. -/
theorem mem_invariants_standard [IsGalois k L] {B : Type*} [Ring B] [Algebra k B]
    (x : L ⊗[k] B) :
    x ∈ (standard k L B).invariants ↔ ∃ b : B, 1 ⊗ₜ[k] b = x := by
  rw [mem_invariants, ← GaloisDescent.tensorProduct_forall_map_eq_self_iff_exists_one_tmul_eq]
  refine forall_congr' fun σ ↦ ?_
  rw [standard_ρ_apply, ← ScalarAut.algebraTensorProductMap_eq_smul]
  rfl

section Descent

variable [Ring A] [Algebra L A] (act : ContinuousSemilinearAction k L A) [Algebra k A]
  [IsScalarTower k L A]

/-- The invariants of the underlying representation are those of the action. -/
theorem invariants_toRepresentation :
    act.toRepresentation.invariants = Subalgebra.toSubmodule act.invariants := by
  ext a
  simp [Representation.mem_invariants]

variable [IsGalois k L]

private theorem liftEquiv_invariants_bijective :
    Function.Bijective (AlgHom.liftEquiv k L act.invariants A act.invariants.val) := by
  rw [← AlgHom.coe_toLinearMap, AlgHom.liftEquiv_toLinearMap]
  exact GaloisDescent.liftBaseChange_invariants_bijective (ρ := act.toRepresentation)
    act.semilinear

/-- **Galois descent of an algebra.** Extending the invariants of a continuous semilinear action
from `k` to `L` recovers the algebra, by `c ⊗ b ↦ c • b`. -/
noncomputable def baseChangeEquiv : L ⊗[k] act.invariants ≃ₐ[L] A :=
  AlgEquiv.ofBijective _ act.liftEquiv_invariants_bijective

/-- The descent isomorphism sends `c ⊗ b` to `c • b`. -/
@[simp]
theorem baseChangeEquiv_tmul (c : L) (b : act.invariants) :
    act.baseChangeEquiv (c ⊗ₜ b) = c • (b : A) := by
  simp [baseChangeEquiv, Algebra.smul_def]

/-- The inverse of the descent isomorphism sends an invariant element `b` to `1 ⊗ b`. -/
@[simp]
theorem baseChangeEquiv_symm_apply_coe (b : act.invariants) :
    act.baseChangeEquiv.symm (b : A) = 1 ⊗ₜ b :=
  (AlgEquiv.symm_apply_eq _).mpr (by simp)

/-- The descent isomorphism carries the standard action on `L ⊗[k] A₀` to the given action. -/
theorem ρ_baseChangeEquiv (σ : L ≃ₐ[k] L) (x : L ⊗[k] act.invariants) :
    act.ρ σ (act.baseChangeEquiv x) = act.baseChangeEquiv (σ • x) := by
  induction x using TensorProduct.inductionOn with
  | tmul c b =>
      rw [ScalarAut.smul_tmul, baseChangeEquiv_tmul, baseChangeEquiv_tmul, act.semilinear,
        act.mem_invariants.mp b.property]
  | add x y hx hy => rw [ScalarAut.smul_add_tensor, map_add, map_add, map_add, hx, hy]

/-- The descent isomorphism is equivariant, on pure tensors. -/
theorem ρ_baseChangeEquiv_tmul (σ : L ≃ₐ[k] L) (c : L) (b : act.invariants) :
    act.ρ σ (act.baseChangeEquiv (c ⊗ₜ b)) = act.baseChangeEquiv (σ c ⊗ₜ b) := by
  rw [ρ_baseChangeEquiv, ScalarAut.smul_tmul]

/-- The descent isomorphism is natural in equivariant maps of `L`-algebras. -/
theorem map_baseChangeEquiv_tmul {A' : Type*} [Ring A'] [Algebra L A'] [Algebra k A']
    [IsScalarTower k L A'] {act' : ContinuousSemilinearAction k L A'} (f : A →ₐ[L] A')
    (hf : ∀ σ a, f (act.ρ σ a) = act'.ρ σ (f a)) (c : L) (b : act.invariants) :
    f (act.baseChangeEquiv (c ⊗ₜ b)) = act'.baseChangeEquiv (c ⊗ₜ invariantsMap f hf b) := by
  rw [baseChangeEquiv_tmul, baseChangeEquiv_tmul, map_smul, coe_invariantsMap]

end Descent

end ContinuousSemilinearAction

/-- **Effectivity of Galois descent for affine schemes, on coordinate algebras.** A commutative
`L`-algebra with a continuous semilinear action of `Gal(L/k)` is equivariantly the scalar extension
of a commutative `k`-algebra. -/
theorem galois_descent_affine (k : Type u) (L : Type v) (A : Type w) [Field k] [Field L]
    [Algebra k L] [IsGalois k L] [CommRing A] [Algebra L A]
    (act : ContinuousSemilinearAction k L A) :
    ∃ (B : Type w) (_ : CommRing B) (_ : Algebra k B) (e : L ⊗[k] B ≃ₐ[L] A),
      ∀ (σ : L ≃ₐ[k] L) (c : L) (b : B), act.ρ σ (e (c ⊗ₜ[k] b)) = e (σ c ⊗ₜ[k] b) := by
  let : Algebra k A := ((algebraMap L A).comp (algebraMap k L)).toAlgebra
  have : IsScalarTower k L A := IsScalarTower.of_algebraMap_eq' rfl
  exact ⟨act.invariants, inferInstance, inferInstance, act.baseChangeEquiv,
    act.ρ_baseChangeEquiv_tmul⟩

end TauCeti
