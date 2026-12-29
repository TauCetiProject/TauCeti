/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Matrix
public import TauCeti.NumberTheory.HeckeRing.Commensurated
public import TauCeti.NumberTheory.HeckeRing.GLn.LocalField
public import TauCeti.NumberTheory.HeckeRing.GLn.ValuationSubring
public import TauCeti.RepresentationTheory.Irreducible
public import TauCeti.RepresentationTheory.Tensor.Restricted.Flath
public import TauCeti.RingTheory.DiscreteValuationRing.Basic

/-!
# Examples for Flath's theorem

For a family of nonarchimedean local fields `F i`, every hypothesis of Flath's theorem holds for the
restricted product of the groups `GL_n(F i)` with respect to the subgroups `GL_n(𝒪[F i])`, over an
algebraically closed field of characteristic zero. Every irreducible admissible representation of it
is a restricted tensor product, and almost all of its local factors have a line of vectors fixed by
`GL_n(𝒪[F i])`.

In a one-dimensional representation of any restricted product of groups every nonzero vector is
factorizable.
-/

public section

open Filter HeckeRing.GLn Matrix Representation TauCeti ValuativeRel
open scoped RestrictedProduct

section GeneralLinear

variable {ι : Type*} [DecidableEq ι] {F : ι → Type*} [∀ i, Field (F i)] [∀ i, ValuativeRel (F i)]
  [∀ i, TopologicalSpace (F i)] [∀ i, IsNonarchimedeanLocalField (F i)] {n : ℕ}
  {k U : Type*} [Field k] [IsAlgClosed k] [CharZero k] [AddCommGroup U] [Module k U]
  (τ : Representation k (Πʳ i, [GL (Fin n) (F i), integralGL 𝒪[F i] (F i) (Fin n)]) U)
  [IsAdmissible τ] [τ.IsIrreducible]

-- An irreducible admissible representation is the restricted tensor product of its local factors.
example : Nonempty (τ.Equiv (restrictedTensor (fun i ↦ (localFactor τ i).toRepresentation)
    (localFactorRef τ) (eventually_forall_mem_toRepresentation_localFactor_apply_ref_eq_self τ))) :=
  ⟨(localTensorEquiv τ (fun i ↦ isOpen_integralGL_integer (F i) (Fin n))
    (fun i ↦ isCompact_iff_compactSpace.2 (compactSpace_integralGL_integer (F i) (Fin n)))
    (fun _ ↦ hasUnitProOrder_of_algebra ℚ) (.of_forall fun _ ↦ inferInstance)).symm⟩

-- The local factors are irreducible.
example (i : ι) : (localFactor τ i).toRepresentation.IsIrreducible :=
  isIrreducible_localFactor τ (fun i ↦ isOpen_integralGL_integer (F i) (Fin n))
    (fun i ↦ isCompact_iff_compactSpace.2 (compactSpace_integralGL_integer (F i) (Fin n)))
    (fun _ ↦ hasUnitProOrder_of_algebra ℚ) (.of_forall fun _ ↦ inferInstance) i

-- Almost all local factors are unramified.
example : ∀ᶠ i in cofinite, Module.finrank k (invariants
    ((localFactor τ i).toRepresentation.comp (integralGL 𝒪[F i] (F i) (Fin n)).subtype)) = 1 :=
  eventually_finrank_invariants_localFactor_eq_one τ
    (fun i ↦ isOpen_integralGL_integer (F i) (Fin n))
    (fun i ↦ isCompact_iff_compactSpace.2 (compactSpace_integralGL_integer (F i) (Fin n)))
    (fun _ ↦ hasUnitProOrder_of_algebra ℚ) (.of_forall fun _ ↦ inferInstance)

end GeneralLinear

-- In a one-dimensional representation every nonzero vector is factorizable.
example {ι : Type*} [DecidableEq ι] {G : ι → Type*} [∀ i, Group (G i)] {K : ∀ i, Subgroup (G i)}
    {k : Type*} [Field k] (χ : Representation k (Πʳ i, [G i, K i]) k) {u : k} (hu : u ≠ 0) :
    IsFactorizableVector χ u where
  ne_zero := hu
  isIrreducible i := by
    refine Representation.isIrreducible_of_finrank_eq_one _ (le_antisymm ?_ ?_)
    · exact (Submodule.finrank_le _).trans_eq (Module.finrank_self k)
    · have : Nontrivial (cyclicFactor χ u i).toSubmodule :=
        ⟨cyclicFactorRef χ u i, 0, cyclicFactorRef_ne_zero hu i⟩
      exact Module.finrank_pos
