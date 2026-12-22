/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.FieldTheory.KrullTopology
public import TauCeti.Algebra.TensorProduct.BaseChange
public import TauCeti.RepresentationTheory.Smooth.Basic
import TauCeti.Algebra.Algebra.SMulDistribClass
import TauCeti.Algebra.TensorProduct.Galois
import TauCeti.RepresentationTheory.GaloisDescent.Discrete
import TauCeti.RingTheory.Invariant.Basic

/-!
# Galois descent of an algebra along a continuous semilinear action

Let `L / k` be a Galois extension, possibly of infinite degree, and let `A` be an `L`-algebra. A
*continuous semilinear action* of `Gal(L/k)` on `A` is an action by ring automorphisms with
`ρ σ (c • a) = σ c • ρ σ a` for `c ∈ L`, such that every element of `A` has an open stabilizer in
the Krull topology. Its invariants `A₀` form a `k`-algebra, and multiplication is an equivariant
isomorphism `L ⊗[k] A₀ ≃ₐ[L] A`. So the action descends the algebra `A` to `k`. No finiteness of
`A` or of `L / k` is assumed, and `A` need not be commutative.

The action is a homomorphism `ρ` to the ring automorphisms of `A`. The associated
`MulSemiringAction` is `ContinuousSemilinearAction.toMulSemiringAction`. It is not an instance,
since `A` can carry several actions. The invariants are its fixed points
`FixedPoints.subalgebra`.

## Main definitions

* `TauCeti.ContinuousSemilinearAction`: continuous semilinear actions on an `L`-algebra.
* `TauCeti.ContinuousSemilinearAction.standard`: the action on a scalar extension `L ⊗[k] B`.
* `TauCeti.ContinuousSemilinearAction.ofFinite`: for a finite extension, every semilinear action
  is continuous.
* `TauCeti.ContinuousSemilinearAction.invariants`: the descended `k`-algebra.
* `AlgHom.invariantsMap`: the map on invariants given by an equivariant map of `L`-algebras.
* `TauCeti.ContinuousSemilinearAction.baseChangeEquiv`: the isomorphism `L ⊗[k] A₀ ≃ₐ[L] A`.

## Main results

* `TauCeti.ContinuousSemilinearAction.continuous_iff`: open stabilizers are the same as joint
  continuity for the discrete topology on `A`.
* `TauCeti.ContinuousSemilinearAction.ρ_baseChangeEquiv`: the isomorphism is equivariant.
* `TauCeti.ContinuousSemilinearAction.comp_baseChangeEquiv` and
  `TauCeti.ContinuousSemilinearAction.map_baseChangeEquiv`: the isomorphism is natural in
  equivariant maps of `L`-algebras.
* `TauCeti.galois_descent_affine`: a commutative algebra with a continuous semilinear action is
  equivariantly a scalar extension of a commutative `k`-algebra.

## References

* J. S. Milne, *Algebraic Groups* (2017), Appendix A.64.
* The construction generalizes the descent of a field extension in
  `TauCeti.FieldTheory.Galois.SemilinearDescent`: `TauCeti.GaloisDescent.fixedFieldBaseChangeEquiv`
  also gets an isomorphism of algebras from the descent of the underlying vector space.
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
    simp only [MulSemiringAction.toRingAut_apply, MulSemiringAction.toRingEquiv_apply_apply]
    exact ScalarAut.smul_smulₛₗ σ c x
  open_stabilizer x := ScalarAut.stabilizer_isOpen_of_isIntegral x

/-- The standard action is the scalar-factor action of the Galois group. -/
@[simp]
theorem standard_ρ_apply [Algebra.IsIntegral k L] {B : Type*} [Semiring B] [Algebra k B]
    (σ : L ≃ₐ[k] L) (x : L ⊗[k] B) : (standard k L B).ρ σ x = σ • x :=
  (rfl)

variable (act : ContinuousSemilinearAction k L A)

/-- The action of an element `σ` of the Galois group as a `σ`-semilinear map. -/
def semilinearMap (σ : L ≃ₐ[k] L) : A →ₛₗ[σ.toRingHom] A where
  toFun := act.ρ σ
  map_add' := map_add _
  map_smul' := act.semilinear σ

/-- The semilinear map of `σ` agrees pointwise with the action. -/
@[simp]
theorem semilinearMap_apply (σ : L ≃ₐ[k] L) (a : A) : act.semilinearMap σ a = act.ρ σ a :=
  (rfl)

/-- The action of the Galois group on the algebra as a `MulSemiringAction`. It is not an instance,
since an algebra can carry several continuous semilinear actions. -/
abbrev toMulSemiringAction : MulSemiringAction (L ≃ₐ[k] L) A :=
  MulSemiringAction.compHom A act.ρ

/-- Scalar multiplication for `TauCeti.ContinuousSemilinearAction.toMulSemiringAction` is the
action `ρ`. -/
theorem toMulSemiringAction_smul (σ : L ≃ₐ[k] L) (a : A) :
    letI := act.toMulSemiringAction
    σ • a = act.ρ σ a :=
  (rfl)

/-- A continuous semilinear action distributes over the scalar multiplication of `L`. -/
theorem smulDistribClass :
    letI := act.toMulSemiringAction
    SMulDistribClass (L ≃ₐ[k] L) L A := by
  let := act.toMulSemiringAction
  exact ⟨fun σ c a ↦ by
    simpa only [toMulSemiringAction_smul, AlgEquiv.smul_def] using act.semilinear σ c a⟩

variable [Algebra k A] [IsScalarTower k L A]

/-- A continuous semilinear action commutes with the scalar multiplication of `k`. -/
theorem smulCommClass :
    letI := act.toMulSemiringAction
    SMulCommClass (L ≃ₐ[k] L) k A := by
  let := act.toMulSemiringAction
  have := act.smulDistribClass
  exact MulSemiringAction.smulCommClass_of_smulDistribClass k L (L ≃ₐ[k] L) A

/-- The `k`-linear representation of the Galois group underlying a continuous semilinear
action. -/
def toRepresentation : Representation k (L ≃ₐ[k] L) A :=
  letI := act.toMulSemiringAction
  haveI := act.smulCommClass
  Representation.ofDistribMulAction k (L ≃ₐ[k] L) A

/-- The underlying representation acts as the action. -/
@[simp]
theorem toRepresentation_apply (σ : L ≃ₐ[k] L) (a : A) : act.toRepresentation σ a = act.ρ σ a :=
  (rfl)

/-- The underlying representation is smooth. -/
instance isSmooth_toRepresentation : act.toRepresentation.IsSmooth := by
  refine (Representation.isSmooth_iff _).mpr fun a ↦ ?_
  simpa only [Representation.coe_stabilizer, toRepresentation_apply] using act.open_stabilizer a

/-- The `k`-algebra of elements fixed by a continuous semilinear action. -/
def invariants : Subalgebra k A :=
  letI := act.toMulSemiringAction
  haveI := act.smulCommClass
  FixedPoints.subalgebra k A (L ≃ₐ[k] L)

/-- An element is invariant when every element of the Galois group fixes it. -/
@[simp]
theorem mem_invariants {a : A} : a ∈ act.invariants ↔ ∀ σ, act.ρ σ a = a :=
  Iff.rfl

/-- The action fixes the invariant elements. -/
@[simp]
theorem ρ_coe_invariants (σ : L ≃ₐ[k] L) (b : act.invariants) : act.ρ σ (b : A) = b :=
  act.mem_invariants.mp b.property σ

end Semiring

/-- The invariants of the underlying representation are those of the action. -/
theorem invariants_toRepresentation [Ring A] [Algebra L A] (act : ContinuousSemilinearAction k L A)
    [Algebra k A] [IsScalarTower k L A] :
    act.toRepresentation.invariants = Subalgebra.toSubmodule act.invariants := by
  let := act.toMulSemiringAction
  have := act.smulCommClass
  have h := MulSemiringAction.toSubmodule_fixedPoints_subalgebra k (L ≃ₐ[k] L) A
  exact h.symm

end ContinuousSemilinearAction

end TauCeti

namespace AlgHom

open TauCeti

variable {k : Type u} {L : Type v} [Field k] [Field L] [Algebra k L]
  {A A' A'' : Type*} [Semiring A] [Algebra L A] [Algebra k A] [IsScalarTower k L A]
  [Semiring A'] [Algebra L A'] [Algebra k A'] [IsScalarTower k L A']
  [Semiring A''] [Algebra L A''] [Algebra k A''] [IsScalarTower k L A'']
  {act : ContinuousSemilinearAction k L A} {act' : ContinuousSemilinearAction k L A'}
  {act'' : ContinuousSemilinearAction k L A''}

/-- An equivariant map of `L`-algebras restricts to a map of `k`-algebras on the invariants. -/
noncomputable def invariantsMap (f : A →ₐ[L] A') (hf : ∀ σ a, f (act.ρ σ a) = act'.ρ σ (f a)) :
    act.invariants →ₐ[k] act'.invariants :=
  letI := act.toMulSemiringAction
  letI := act'.toMulSemiringAction
  haveI := act.smulCommClass
  haveI := act'.smulCommClass
  f.fixedPointsAlgHom k (L ≃ₐ[k] L) fun σ a ↦ by
    simpa only [ContinuousSemilinearAction.toMulSemiringAction_smul] using hf σ a

/-- The map on invariants is the restriction of the given map. -/
@[simp]
theorem coe_invariantsMap (f : A →ₐ[L] A') (hf : ∀ σ a, f (act.ρ σ a) = act'.ρ σ (f a))
    (b : act.invariants) : (f.invariantsMap hf b : A') = f b := by
  let := act.toMulSemiringAction
  let := act'.toMulSemiringAction
  have := act.smulCommClass
  have := act'.smulCommClass
  exact f.coe_fixedPointsAlgHom_apply (A := k) (G := L ≃ₐ[k] L) _ b

/-- The identity restricts to the identity of the invariants. -/
@[simp]
theorem invariantsMap_id :
    (AlgHom.id L A).invariantsMap (act := act) (act' := act) (fun _ _ ↦ by simp) =
      AlgHom.id k act.invariants :=
  AlgHom.ext fun _ ↦ Subtype.ext (by simp)

/-- Restriction to the invariants is compatible with composition. -/
theorem invariantsMap_comp (g : A' →ₐ[L] A'') (hg : ∀ σ a, g (act'.ρ σ a) = act''.ρ σ (g a))
    (f : A →ₐ[L] A') (hf : ∀ σ a, f (act.ρ σ a) = act'.ρ σ (f a)) :
    (g.comp f).invariantsMap (act := act) (act' := act'') (fun _ _ ↦ by simp [hf, hg]) =
      (g.invariantsMap hg).comp (f.invariantsMap hf) :=
  AlgHom.ext fun _ ↦ Subtype.ext (by simp)

end AlgHom

namespace TauCeti

namespace ContinuousSemilinearAction

variable {k : Type u} {L : Type v} {A : Type w} [Field k] [Field L] [Algebra k L] [IsGalois k L]

/-- The elements of `L ⊗[k] B` fixed by the standard action are those of `B`. -/
theorem mem_invariants_standard {B : Type*} [Semiring B] [Algebra k B] (x : L ⊗[k] B) :
    x ∈ (standard k L B).invariants ↔ ∃ b : B, 1 ⊗ₜ[k] b = x := by
  let : Ring B := Algebra.semiringToRing k
  simp only [mem_invariants, standard_ρ_apply, ← ScalarAut.tensorProductMap_eq_smul]
  exact GaloisDescent.tensorProduct_forall_map_eq_self_iff_exists_one_tmul_eq x

variable [Semiring A] [Algebra L A] (act : ContinuousSemilinearAction k L A) [Algebra k A]
  [IsScalarTower k L A]

private theorem liftEquiv_invariants_bijective :
    Function.Bijective (AlgHom.liftEquiv k L act.invariants A act.invariants.val) := by
  let : Ring A := Algebra.semiringToRing k
  have h := GaloisDescent.liftBaseChange_invariants_bijective (ρ := act.toRepresentation)
    fun σ c a ↦ by simpa only [toRepresentation_apply] using act.semilinear σ c a
  rw [invariants_toRepresentation act, Subalgebra.toSubmodule_subtype] at h
  rwa [← AlgHom.coe_toLinearMap, AlgHom.liftEquiv_toLinearMap]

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
  refine (act.semilinearMap_apply σ _).symm.trans
    (ScalarAut.map_smul_eq_of_forall_one_tmul σ act.baseChangeEquiv.toLinearMap
      (act.semilinearMap σ) (fun b ↦ ?_) x).symm
  have hb : act.baseChangeEquiv.toLinearMap (1 ⊗ₜ b) = (b : A) := by simp
  rw [hb]
  exact (act.semilinearMap_apply σ b).trans (act.ρ_coe_invariants σ b)

section Map

variable {A' : Type*} [Semiring A'] [Algebra L A'] [Algebra k A'] [IsScalarTower k L A']
  {act} {act' : ContinuousSemilinearAction k L A'}

/-- The descent isomorphism is natural in equivariant maps of `L`-algebras, as an equality of
algebra homomorphisms. -/
theorem comp_baseChangeEquiv (f : A →ₐ[L] A') (hf : ∀ σ a, f (act.ρ σ a) = act'.ρ σ (f a)) :
    f.comp (act.baseChangeEquiv : L ⊗[k] act.invariants →ₐ[L] A) =
      (act'.baseChangeEquiv : L ⊗[k] act'.invariants →ₐ[L] A').comp
        (Algebra.TensorProduct.map (AlgHom.id L L) (f.invariantsMap hf)) :=
  Algebra.TensorProduct.ext' fun c b ↦ by simp

/-- The descent isomorphism is natural in equivariant maps of `L`-algebras. -/
theorem map_baseChangeEquiv (f : A →ₐ[L] A') (hf : ∀ σ a, f (act.ρ σ a) = act'.ρ σ (f a))
    (x : L ⊗[k] act.invariants) :
    f (act.baseChangeEquiv x) =
      act'.baseChangeEquiv
        (Algebra.TensorProduct.map (AlgHom.id L L) (f.invariantsMap hf) x) :=
  DFunLike.congr_fun (comp_baseChangeEquiv f hf) x

end Map

end ContinuousSemilinearAction

/-- **Effectivity of Galois descent for affine schemes, on coordinate algebras.** A commutative
`L`-algebra with a continuous semilinear action of `Gal(L/k)` is equivariantly the scalar extension
of a commutative `k`-algebra. -/
theorem galois_descent_affine (k : Type u) (L : Type v) (A : Type w) [Field k] [Field L]
    [Algebra k L] [IsGalois k L] [CommSemiring A] [Algebra L A]
    (act : ContinuousSemilinearAction k L A) :
    ∃ (B : Type w) (_ : CommRing B) (_ : Algebra k B) (e : L ⊗[k] B ≃ₐ[L] A),
      ∀ (σ : L ≃ₐ[k] L) (c : L) (b : B), act.ρ σ (e (c ⊗ₜ[k] b)) = e (σ c ⊗ₜ[k] b) := by
  let : CommRing A := (algebraMap L A).commSemiringToCommRing
  let : Algebra k A := ((algebraMap L A).comp (algebraMap k L)).toAlgebra
  have : IsScalarTower k L A := IsScalarTower.of_algebraMap_eq' rfl
  exact ⟨act.invariants, inferInstance, inferInstance, act.baseChangeEquiv,
    fun σ c b ↦ by rw [act.ρ_baseChangeEquiv, ScalarAut.smul_tmul]⟩

end TauCeti
