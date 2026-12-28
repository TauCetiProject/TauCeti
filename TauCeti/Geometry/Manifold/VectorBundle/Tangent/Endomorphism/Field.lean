/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Algebra.CayleyChart
public import TauCeti.Analysis.Normed.Algebra.OfNormable
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Endomorphism
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Endomorphism.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Section.FixedLocus
import TauCeti.Geometry.Manifold.VectorBundle.Section.Complete
import TauCeti.Geometry.Manifold.VectorBundle.Section.FiniteAtlas

/-!
# The Banach algebra of `C^k` tangent endomorphism fields

The `Cⁿ` sections of the endomorphism bundle `End(TM)` of a manifold `M` form a real algebra under
pointwise composition. This file constructs it, and shows that invertibility, inverses, and the
Cayley parametrization and coordinate (`TauCeti.cayleyParam`, `TauCeti.cayleyCoord`) in this algebra
are pointwise.

On a compact manifold with finite-dimensional model and for finite `k`, the `C^k` topology on this
algebra is complete and given by a norm, and multiplication is continuous. The operator norm of
multiplication on the left is an equivalent submultiplicative norm
(`TauCeti.normedRingOfNormable`), so the `C^k` tangent endomorphism fields form a Banach algebra.
This makes the calculus in Banach algebras available for them, for instance the analyticity of
inversion.

The norm is a choice. The topology and the Banach algebra structure are therefore scoped instances,
available after `open scoped TauCeti.EndomorphismField`.

## Main definitions

* `TauCeti.EndomorphismField`: the `Cⁿ` tangent endomorphism fields.
* `TauCeti.EndomorphismField.instAlgebra`: their real algebra structure.
* `TauCeti.EndomorphismField.topology`: the `Cⁿ` topology.
* `TauCeti.EndomorphismField.normedRing`, `TauCeti.EndomorphismField.normedAlgebra`,
  `TauCeti.EndomorphismField.normedSpace`: the Banach algebra structure for finite `k` on a compact
  manifold, and the underlying normed space.

## Main results

* `TauCeti.EndomorphismField.isUnit_iff`: invertibility is pointwise.
* `TauCeti.EndomorphismField.topology_eq_frameTopology`: the topology is that of any covering frame
  system.
* `TauCeti.EndomorphismField.isClosed_vanishingOn`: the fields vanishing on a set form a closed
  subspace.
* `TauCeti.EndomorphismField.instCompleteSpace`: the normed algebra is complete.
-/

public section

noncomputable section

open Bundle Set TopologicalSpace
open scoped Manifold ContDiff

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (n : ℕ∞)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The `Cⁿ` fields of tangent endomorphisms of `M`: the `Cⁿ` sections of `End(TM)`. -/
abbrev EndomorphismField : Type _ :=
  ContMDiffSection I (E →L[ℝ] E) n fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x

namespace EndomorphismField

variable {I n M}

/-! ### The algebra structure -/

/-- Pointwise composition of `Cⁿ` tangent endomorphism fields. -/
instance instMul : Mul (EndomorphismField I n M) where
  mul s t :=
    { toFun := fun x ↦ s x * t x
      contMDiff_toFun := fun x ↦ ContMDiffAt.comp₂_hom_bundle
        (g := fun p : (E →L[ℝ] E) × (E →L[ℝ] E) ↦ p.1 * p.2)
        (fun _ ↦ (contDiff_fst.mul contDiff_snd).contDiffAt)
        (fun _ L a b ↦ map_mul L.conjContinuousAlgEquiv a b)
        (f := id) contMDiffAt_id (s.contMDiff x) (t.contMDiff x) }

/-- Products of endomorphism fields are computed pointwise. -/
@[simp]
theorem mul_apply (s t : EndomorphismField I n M) (x : M) : (s * t) x = s x * t x := (rfl)

/-- The identity field. -/
instance instOne : One (EndomorphismField I n M) where
  one :=
    { toFun := fun _ ↦ 1
      contMDiff_toFun := fun x ↦ ContMDiffAt.comp₂_hom_bundle
        (g := fun _ : (E →L[ℝ] E) × (E →L[ℝ] E) ↦ 1) (fun _ ↦ contDiffAt_const)
        (fun _ L _ _ ↦ map_one L.conjContinuousAlgEquiv) (f := id) contMDiffAt_id
        ((0 : EndomorphismField I n M).contMDiff x) ((0 : EndomorphismField I n M).contMDiff x) }

/-- The unit field is the identity at every point. -/
@[simp]
theorem one_apply (x : M) : (1 : EndomorphismField I n M) x = 1 := (rfl)

/-- The `Cⁿ` tangent endomorphism fields form a ring under pointwise composition. -/
instance instRing : Ring (EndomorphismField I n M) where
  __ : AddCommGroup (EndomorphismField I n M) := inferInstance
  mul_assoc r s t := ContMDiffSection.ext fun x ↦ mul_assoc (r x) (s x) (t x)
  one_mul s := ContMDiffSection.ext fun x ↦ one_mul (s x)
  mul_one s := ContMDiffSection.ext fun x ↦ mul_one (s x)
  left_distrib r s t := ContMDiffSection.ext fun x ↦ mul_add (r x) (s x) (t x)
  right_distrib r s t := ContMDiffSection.ext fun x ↦ add_mul (r x) (s x) (t x)
  zero_mul s := ContMDiffSection.ext fun x ↦ zero_mul (s x)
  mul_zero s := ContMDiffSection.ext fun x ↦ mul_zero (s x)

/-- The `Cⁿ` tangent endomorphism fields form a real algebra. -/
instance instAlgebra : Algebra ℝ (EndomorphismField I n M) :=
  Algebra.ofModule (fun r s t ↦ ContMDiffSection.ext fun x ↦ smul_mul_assoc r (s x) (t x))
    fun r s t ↦ ContMDiffSection.ext fun x ↦ mul_smul_comm r (s x) (t x)

variable (n) in
/-- Evaluation of `Cⁿ` endomorphism fields at a point, as an algebra homomorphism. -/
def evalAlgHom (x : M) :
    EndomorphismField I n M →ₐ[ℝ] (TangentSpace I x →L[ℝ] TangentSpace I x) :=
  AlgHom.ofLinearMap
    { toFun := fun s ↦ s x
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl } rfl fun _ _ ↦ rfl

/-- `TauCeti.EndomorphismField.evalAlgHom` is evaluation. -/
@[simp]
theorem evalAlgHom_apply (x : M) (s : EndomorphismField I n M) : evalAlgHom n x s = s x := (rfl)

/-- Powers of endomorphism fields are computed pointwise. -/
@[simp]
theorem pow_apply (s : EndomorphismField I n M) (m : ℕ) (x : M) : (s ^ m) x = s x ^ m :=
  map_pow (evalAlgHom n x) s m

/-- Natural number casts of endomorphism fields are computed pointwise. -/
@[simp]
theorem natCast_apply (m : ℕ) (x : M) : (m : EndomorphismField I n M) x = m :=
  map_natCast (evalAlgHom n x) m

/-- Integer casts of endomorphism fields are computed pointwise. -/
@[simp]
theorem intCast_apply (m : ℤ) (x : M) : (m : EndomorphismField I n M) x = m :=
  map_intCast (evalAlgHom n x) m

/-- The algebra map into the endomorphism fields is computed pointwise. -/
@[simp]
theorem algebraMap_apply (r : ℝ) (x : M) :
    algebraMap ℝ (EndomorphismField I n M) r x = algebraMap ℝ _ r :=
  (evalAlgHom n x).commutes r

/-- **Invertibility is pointwise.** A `Cⁿ` endomorphism field is a unit exactly when it is
invertible at every point: the pointwise inverse is again `Cⁿ`. -/
theorem isUnit_iff [CompleteSpace E] {s : EndomorphismField I n M} :
    IsUnit s ↔ ∀ x, IsUnit (s x) := by
  refine ⟨fun h x ↦ h.map (evalAlgHom n x), fun h ↦ ?_⟩
  let t : EndomorphismField I n M :=
    { toFun := fun x ↦ Ring.inverse (s x)
      contMDiff_toFun := fun x ↦ ContMDiffAt.comp₂_hom_bundle
        (g := fun p : (E →L[ℝ] E) × (E →L[ℝ] E) ↦ Ring.inverse p.1)
        (fun L ↦ by
          have hu := (h x).map L.conjContinuousAlgEquiv
          exact ContDiffAt.comp (g := Ring.inverse) _
            (hu.unit_spec ▸ contDiffAt_ringInverse ℝ hu.unit) contDiffAt_fst)
        (fun _ L a _ ↦ map_ringInverse L.conjContinuousAlgEquiv a)
        (f := id) contMDiffAt_id (s.contMDiff x) (s.contMDiff x) }
  exact ⟨⟨s, t, ContMDiffSection.ext fun x ↦ Ring.mul_inverse_cancel _ (h x),
    ContMDiffSection.ext fun x ↦ Ring.inverse_mul_cancel _ (h x)⟩, rfl⟩

/-- The inverse of an invertible endomorphism field is computed pointwise. -/
theorem ringInverse_apply {s : EndomorphismField I n M} (hs : IsUnit s) (x : M) :
    Ring.inverse s x = Ring.inverse (s x) :=
  hs.map_ringInverse (evalAlgHom n x)

/-- The Cayley parametrization in the algebra of endomorphism fields is computed pointwise. -/
theorem cayleyParam_apply (s : EndomorphismField I n M) {η : EndomorphismField I n M}
    (hη : IsUnit (1 + η)) (x : M) : cayleyParam s η x = cayleyParam (s x) (η x) := by
  simp only [cayleyParam_def, mul_apply, ringInverse_apply hη, ContMDiffSection.coe_add,
    Pi.add_apply, one_apply]

/-- The Cayley coordinate in the algebra of endomorphism fields is computed pointwise. -/
theorem cayleyCoord_apply {s t : EndomorphismField I n M} (h : IsUnit (s + t)) (x : M) :
    cayleyCoord s t x = cayleyCoord (s x) (t x) :=
  map_cayleyCoord_of_isUnit (evalAlgHom n x) h

/-! ### The `Cⁿ` topology -/

/-- The trivialization of `End(TM)` around `x`. -/
private abbrev frame (x : M) :=
  trivializationAt (E →L[ℝ] E) (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) x

/-- The compact derivative topology of order `n` on `Cⁿ` tangent endomorphism fields: the topology
`ContMDiffSection.frameTopology` in the atlas trivializations of `End(TM)`. When the model space is
locally compact it agrees with that of any covering frame system
(`TauCeti.EndomorphismField.topology_eq_frameTopology`). -/
@[instance_reducible]
def topology : TopologicalSpace (EndomorphismField I n M) :=
  ContMDiffSection.frameTopology (I := I) (n := n) (frame (I := I))
    (fun x ↦ ⟨(frame (I := I) x).baseSet, (frame x).open_baseSet⟩) fun _ ↦ subset_rfl

scoped[TauCeti.EndomorphismField] attribute [instance] TauCeti.EndomorphismField.topology

variable (I) in
/-- The base sets of the trivializations of `End(TM)` around the points of `M` cover `M`: the
covering hypothesis of the frame system defining `TauCeti.EndomorphismField.topology`. -/
theorem exists_mem_baseSet_trivializationAt (y : M) :
    ∃ x : M, y ∈ (⟨(trivializationAt (E →L[ℝ] E)
      (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) x).baseSet,
      (trivializationAt (E →L[ℝ] E) _ x).open_baseSet⟩ : Opens M) :=
  ⟨y, Opens.mem_mk.mpr (FiberBundle.mem_baseSet_trivializationAt' y)⟩

/-- The topology of `TauCeti.EndomorphismField.topology` is that of the frame system of the
trivializations of `End(TM)` around the points of `M`. For a locally compact model any covering
frame system can be used (`TauCeti.EndomorphismField.topology_eq_frameTopology`). -/
theorem topology_eq_frameTopology_trivializationAt :
    topology (I := I) (n := n) (M := M) = ContMDiffSection.frameTopology (I := I) (n := n)
      (fun x : M ↦ trivializationAt (E →L[ℝ] E)
        (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) x)
      (fun x ↦ ⟨_, (trivializationAt (E →L[ℝ] E)
        (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) x).open_baseSet⟩)
      fun _ ↦ subset_rfl :=
  (rfl)

/-- The topology of `TauCeti.EndomorphismField.topology` is that of any covering frame system. -/
theorem topology_eq_frameTopology [LocallyCompactSpace E] {ι : Type*}
    (e : ι → Trivialization (E →L[ℝ] E)
      (π (E →L[ℝ] E) (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)))
    [∀ i, MemTrivializationAtlas (e i)]
    (U : ι → Opens M) (hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet) (hcover : ∀ x, ∃ i, x ∈ U i) :
    topology (I := I) (n := n) (M := M) = ContMDiffSection.frameTopology e U hU :=
  ContMDiffSection.frameTopology_eq_of_covers _ _ _ (exists_mem_baseSet_trivializationAt I) e U hU
    hcover

/-- Addition of endomorphism fields is continuous. -/
instance instIsTopologicalAddGroup : IsTopologicalAddGroup (EndomorphismField I n M) :=
  ContMDiffSection.isTopologicalAddGroup_frameTopology _ _ _

/-- The `Cⁿ` topology on endomorphism fields is Hausdorff. -/
instance instT2Space : T2Space (EndomorphismField I n M) :=
  ContMDiffSection.t2Space_frameTopology _ _ _ (exists_mem_baseSet_trivializationAt I)

/-- Multiplication of endomorphism fields is continuous. -/
instance instContinuousMul [LocallyCompactSpace E] : ContinuousMul (EndomorphismField I n M) where
  continuous_mul := ContMDiffSection.continuous_frameTopology_of_apply_eq_hom _ _ _
    (exists_mem_baseSet_trivializationAt I) (g := fun p : (E →L[ℝ] E) × (E →L[ℝ] E) ↦ p.1 * p.2)
    isOpen_univ
    (contDiff_fst.mul contDiff_snd).contDiffOn continuous_fst continuous_snd
    (fun _ _ _ ↦ mem_univ _) fun p x L ↦ map_mul L.conjContinuousAlgEquiv (p.1 x) (p.2 x)

/-- The endomorphism fields vanishing on a set form a closed subspace. -/
theorem isClosed_vanishingOn (S : Set M) :
    IsClosed (ContMDiffSection.vanishingOn I (E →L[ℝ] E) n
      (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) S : Set (EndomorphismField I n M)) :=
  ContMDiffSection.isClosed_vanishingOn _ _ _ (exists_mem_baseSet_trivializationAt I) S

variable {k : ℕ} [CompactSpace M] [FiniteDimensional ℝ E]

/-- On a compact manifold the `C^k` topology, `k` finite, is given by a norm. -/
instance instIsNormableSpace : IsNormableSpace ℝ (EndomorphismField I (k : ℕ∞) M) :=
  have := I.locallyCompactSpace
  ContMDiffSection.isNormableSpace_frameTopology_of_compactSpace k _ _ _
    (exists_mem_baseSet_trivializationAt I)

/-- **The Banach algebra of `C^k` tangent endomorphism fields** of a compact manifold: the operator
norm of left multiplication is a submultiplicative norm for the `C^k` topology. -/
@[expose, instance_reducible]
def normedRing : NormedRing (EndomorphismField I (k : ℕ∞) M) :=
  normedRingOfNormable ℝ _

scoped[TauCeti.EndomorphismField] attribute [instance] TauCeti.EndomorphismField.normedRing

/-- The normed algebra structure of the `C^k` tangent endomorphism fields of a compact manifold, for
the norm of `TauCeti.EndomorphismField.normedRing`. -/
@[expose, instance_reducible]
def normedAlgebra : NormedAlgebra ℝ (EndomorphismField I (k : ℕ∞) M) :=
  normedAlgebraOfNormable ℝ _

scoped[TauCeti.EndomorphismField] attribute [instance] TauCeti.EndomorphismField.normedAlgebra

/-- The normed space of `C^k` tangent endomorphism fields of a compact manifold underlying the
normed algebra `TauCeti.EndomorphismField.normedAlgebra`. Instance search does not find it through
`NormedAlgebra.toNormedSpace` when the norm is that of a `NormedAddCommGroup`, as in statements
about differentiability. -/
@[expose, instance_reducible]
def normedSpace : NormedSpace ℝ (EndomorphismField I (k : ℕ∞) M) :=
  NormedAlgebra.toNormedSpace _

scoped[TauCeti.EndomorphismField] attribute [instance] TauCeti.EndomorphismField.normedSpace

/-- The normed algebra of `C^k` tangent endomorphism fields of a compact manifold is complete. -/
instance instCompleteSpace : CompleteSpace (EndomorphismField I (k : ℕ∞) M) := by
  have := FiniteDimensional.completeSpace ℝ E
  let u : UniformSpace (EndomorphismField I (k : ℕ∞) M) :=
    ContMDiffSection.frameUniformSpace (I := I) (n := (k : ℕ∞)) (frame (I := I))
      (fun x ↦ ⟨(frame (I := I) x).baseSet, (frame x).open_baseSet⟩) fun _ ↦ subset_rfl
  have : @IsUniformAddGroup _ u _ := ContMDiffSection.isUniformAddGroup_frameUniformSpace _ _ _
  have : @CompleteSpace _ u :=
    ContMDiffSection.completeSpace_frameTopology _ _ _ (exists_mem_baseSet_trivializationAt I)
  exact completeSpace_normedRingOfNormable ℝ _ u <|
    (ContMDiffSection.frameUniformSpace_toTopologicalSpace _ _ _).trans
      topology_eq_frameTopology_trivializationAt.symm

end EndomorphismField

end TauCeti
