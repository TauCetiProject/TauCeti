/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.RingTheory.Localization.Finiteness
import TauCeti.LinearAlgebra.Finsupp.Supported

/-!
# Projective submodules of finite-dimensional vector spaces are finitely generated

Let `A` be a domain with field of fractions `K`. A projective `A`-submodule of a `K`-vector space is
finitely generated if its `K`-span is finite-dimensional (`Submodule.finite_of_projective`).
There is no noetherian hypothesis on `A`.

The proof embeds the module in a free module. The images of finitely many elements spanning the same
`K`-subspace involve finitely many coordinates, and no other coordinate is needed.
-/

public section

open Module nonZeroDivisors

/-- A projective module over a domain `A` contained in a vector space over the field of fractions
of `A` is finitely generated if its span is finite-dimensional. -/
theorem Submodule.finite_of_projective {A V : Type*} (K : Type*) [CommRing A] [Field K]
    [Algebra A K] [IsFractionRing A K] [AddCommGroup V] [Module A V] [Module K V]
    [IsScalarTower A K V] (M : Submodule A V) [FiniteDimensional K (Submodule.span K (M : Set V))]
    [Module.Projective A M] : Module.Finite A M := by
  have := IsDomain.of_faithfulSMul A K
  obtain ⟨s, hs⟩ := (Module.projective_def' (R := A) (P := M)).1 inferInstance
  obtain ⟨t, htM, -, hspan, -⟩ := Submodule.exists_finset_span_eq_linearIndepOn K (M : Set V)
  -- `J` contains the coordinates which occur in the elements of the span of `t`.
  obtain ⟨J, hJ⟩ :=
    (s ∘ₗ Submodule.inclusion (Submodule.span_le.2 htM)).exists_finset_support_subset
  have hsum (m : M) : (s m).sum (fun i r => r • i) = m := by
    simpa only [LinearMap.comp_apply, Finsupp.linearCombination_apply, id_eq, LinearMap.id_apply]
      using LinearMap.congr_fun hs m
  refine ⟨⟨J, eq_top_iff.2 fun m _ => Submodule.mem_span_set.2 ⟨s m, ?_, hsum m⟩⟩⟩
  obtain ⟨a, ha⟩ := multiple_mem_span_of_mem_localization_span A⁰ K t (m : V)
    (hspan ▸ Submodule.subset_span m.property)
  have hm : Submodule.inclusion (Submodule.span_le.2 htM) ⟨a • (m : V), ha⟩ = (a : A) • m :=
    Subtype.ext (by simp only [Submodule.coe_inclusion, Submodule.coe_smul, Submonoid.smul_def])
  have h := hJ ⟨a • (m : V), ha⟩
  rwa [LinearMap.comp_apply, hm, map_smul,
    Finsupp.support_smul_eq (nonZeroDivisors.coe_ne_zero a), ← Finset.coe_subset] at h
