/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.RelationalConfiguration.Basic
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import TauCeti.Topology.Algebra.Group.Perm
public import TauCeti.MeasureTheory.Constructions.BorelSpace.Perm
import TauCeti.Dynamics.SymbolicDynamics.Basic

/-!
# Topology of relational configurations

The product topology on relational configurations is compact Hausdorff, and relabelling by a
permutation of the carrier is continuous. Restriction along a vertex map is continuous, and
jointly continuous in the vertex map when the target carrier is discrete. Specifying an atom's
truth value gives a clopen, measurable cylinder (`isClopen_setOf_eval`,
`measurableSet_setOf_eval`). Specifying the truth values of a finite set of atoms gives a clopen,
measurable finite cylinder (`isClopen_setOf_forall_eval`, `measurableSet_setOf_forall_eval`), and
the finite cylinders form a basis of the topology (`isTopologicalBasis_setOf_forall_eval`), so a
set of configurations is open exactly when each of its members lies in a finite cylinder inside
it. Read through the atom coordinates, these are the cylinders
`SymbolicDynamics.FullShift.cylinder` of the full shift on the alphabet `Bool` indexed by atoms.
On countable carriers in countable relational vocabularies the topology is Polish and its Borel
σ-algebra is the existing product σ-algebra. The same construction handles finite and empty
carriers.

For a discrete carrier, the *logic action* of its permutation group, with the topology of
pointwise convergence, is jointly continuous, for every language, so stabilizers of
configurations are closed subgroups (`TauCeti.isClosed_stabilizer`). On a countable discrete
carrier in a countable relational vocabulary both spaces are second countable and carry their
Borel σ-algebras, so the action is jointly measurable (Mathlib's instance
`ContinuousSMul.measurableSMul₂`): the coding space on `ℕ` is a Borel `S∞`-space, whose orbit
relation is isomorphism (`TauCeti.RelationalConfiguration.isoSetoid_eq_orbitRel`).

These are the usual spaces of structures used for the logic action; see Gao,
*Invariant Descriptive Set Theory*. The measurable coordinates and encoding of structures are
those of `TauCeti.RelationalConfiguration`; no second space of Boolean codes is introduced.
-/

public section

open TopologicalSpace

namespace TauCeti.RelationalConfiguration

variable {L : FirstOrder.Language} {V : Type*}

instance : TopologicalSpace (RelationalConfiguration L V) :=
  inferInstanceAs (TopologicalSpace (Atom L V → Bool))

instance : CompactSpace (RelationalConfiguration L V) :=
  inferInstanceAs (CompactSpace (Atom L V → Bool))

instance : T2Space (RelationalConfiguration L V) :=
  inferInstanceAs (T2Space (Atom L V → Bool))

/-- Reading one atom is continuous. -/
@[fun_prop]
theorem continuous_eval (a : Atom L V) :
    Continuous (fun c : RelationalConfiguration L V => c.eval a) := by
  simp only [eval_def]
  exact continuous_apply a

/-- Continuity into configurations is equivalent to continuity of every atom coordinate. -/
theorem continuous_iff {X : Type*} [TopologicalSpace X] {f : X → RelationalConfiguration L V} :
    Continuous f ↔ ∀ a, Continuous (fun x => (f x).eval a) := by
  simp only [eval_def]
  exact continuous_pi_iff

/-- Convergence of configurations is convergence of every atom coordinate. -/
theorem tendsto_nhds_iff {ι : Type*} {l : Filter ι} {f : ι → RelationalConfiguration L V}
    {c : RelationalConfiguration L V} :
    Filter.Tendsto f l (nhds c) ↔
      ∀ a, Filter.Tendsto (fun i => (f i).eval a) l (nhds (c.eval a)) := by
  simp only [eval_def]
  exact tendsto_pi_nhds

/-- Building a configuration from its atom values is continuous. -/
@[fun_prop]
theorem continuous_mk : Continuous (mk : (Atom L V → Bool) → RelationalConfiguration L V) :=
  continuous_iff.2 fun a => by simpa using (continuous_apply a (A := fun _ => Bool))

/-- Restricting along a vertex map is continuous. -/
@[fun_prop]
theorem continuous_restrict {W : Type*} (f : V → W) :
    Continuous (restrict (L := L) f) :=
  continuous_iff.2 fun a => by simpa using continuous_eval (a.map f)

/-- Restriction is jointly continuous in the vertex map and the configuration when the target
carrier is discrete. -/
theorem continuous_uncurry_restrict {W : Type*} [TopologicalSpace W] [DiscreteTopology W] :
    Continuous (Function.uncurry (restrict (L := L) (V := V) (W := W))) := by
  refine continuous_iff.2 fun a => ?_
  induction a using Atom.induction_atom with
  | h R x =>
    simp only [Function.uncurry_def, eval_restrict, Atom.map_atom]
    -- Reading the atom `R(y)` is continuous in the configuration and, trivially, in the tuple
    -- `y`, which ranges over a discrete space.
    have h : Continuous fun q : RelationalConfiguration L W × (Fin _ → W) =>
        q.1.eval (atom R q.2) :=
      continuous_prod_of_discrete_right.2 fun y => continuous_eval (atom R y)
    exact h.comp (continuous_snd.prodMk (continuous_pi fun i => (continuous_apply (x i)).comp
      continuous_fst))

/-- Each relabelling by a permutation of the carrier is continuous. -/
instance : ContinuousConstSMul (Equiv.Perm V) (RelationalConfiguration L V) :=
  ⟨fun _ => continuous_restrict _⟩

/-- **The logic action is jointly continuous**, for every language: relabelling by `σ` is
restriction along `σ⁻¹`, which is jointly continuous in the vertex map and the configuration,
and `σ⁻¹` depends continuously on `σ`. On `ℕ` this makes the coding space an `S∞`-space. -/
instance instContinuousSMulPerm [TopologicalSpace V] [DiscreteTopology V] :
    ContinuousSMul (Equiv.Perm V) (RelationalConfiguration L V) where
  continuous_smul := continuous_uncurry_restrict.comp
    (((continuous_pi Equiv.Perm.continuous_inv_apply).comp continuous_fst).prodMk continuous_snd)

/-- The configurations giving a fixed answer to one atom form a clopen cylinder. -/
theorem isClopen_setOf_eval (a : Atom L V) (b : Bool) :
    IsClopen {c : RelationalConfiguration L V | c.eval a = b} :=
  (isClopen_discrete {b}).preimage (continuous_eval a)

/-- The configurations giving prescribed answers to finitely many atoms form a clopen finite
cylinder. -/
theorem isClopen_setOf_forall_eval (s : Finset (Atom L V)) (f : Atom L V → Bool) :
    IsClopen {c : RelationalConfiguration L V | ∀ a ∈ s, c.eval a = f a} := by
  simp only [Set.ofPred_forall]
  exact isClopen_biInter_finset fun a _ => isClopen_setOf_eval a (f a)

/-- **The finite cylinders form a basis of the topology** of the coding space: every open set of
configurations is a union of sets prescribing the answers to finitely many atoms. -/
theorem isTopologicalBasis_setOf_forall_eval :
    IsTopologicalBasis (Set.range fun p : Finset (Atom L V) × (Atom L V → Bool) =>
      {c : RelationalConfiguration L V | ∀ a ∈ p.1, c.eval a = p.2 a}) := by
  -- The topology is the product topology on `Atom L V → Bool`, and reading an atom is applying
  -- the function, so these are the cylinders of the full shift.
  simp only [eval_def]
  exact SymbolicDynamics.FullShift.isTopologicalBasis_cylinders

instance [∀ n, Countable (L.Relations n)] [Countable V] :
    SecondCountableTopology (RelationalConfiguration L V) :=
  inferInstanceAs (SecondCountableTopology (Atom L V → Bool))

instance [∀ n, Countable (L.Relations n)] [Countable V] :
    PolishSpace (RelationalConfiguration L V) := by
  have : IsCompletelyMetrizableSpace (Atom L V → Bool) :=
    IsCompletelyMetrizableSpace.pi_countable
  exact inferInstanceAs (PolishSpace (Atom L V → Bool))

instance [∀ n, Countable (L.Relations n)] [Countable V] :
    BorelSpace (RelationalConfiguration L V) :=
  inferInstanceAs (BorelSpace (Atom L V → Bool))

end TauCeti.RelationalConfiguration
