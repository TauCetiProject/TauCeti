/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.RingTheory.Localization.Finiteness

/-!
# Projective submodules of finite-dimensional vector spaces are finitely generated

Let `A` be a domain with field of fractions `K`. A projective `A`-submodule of a finite-dimensional
`K`-vector space is finitely generated (`TauCeti.Submodule.finite_of_projective`). There is no
noetherian hypothesis on `A`.

The proof embeds the module in a free module. The images of finitely many elements spanning the same
`K`-subspace involve finitely many coordinates, and no other coordinate is needed.
-/

public section

open Module nonZeroDivisors

namespace TauCeti

/-- A projective module over a domain `A` contained in a finite-dimensional vector space over the
field of fractions of `A` is finitely generated. -/
theorem Submodule.finite_of_projective {A V : Type*} (K : Type*) [CommRing A] [IsDomain A] [Field K]
    [Algebra A K] [IsFractionRing A K] [AddCommGroup V] [Module A V] [Module K V]
    [IsScalarTower A K V] [FiniteDimensional K V] (M : Submodule A V) [Module.Projective A M] :
    Module.Finite A M := by
  classical
  obtain ⟨s, hs⟩ := (Module.projective_def' (R := A) (P := M)).1 inferInstance
  obtain ⟨t, htM, hspan, hli⟩ := exists_linearIndependent K (M : Set V)
  have : Finite t := hli.finite
  -- `J` contains the coordinates which occur in the elements of `t`.
  let J : Set M := ⋃ x : t, (s ⟨x, htM x.property⟩).support
  have hJ : J.Finite := Set.finite_iUnion fun x => Finset.finite_toSet _
  have hsJ (m : M) : s m ∈ Finsupp.supported A A J := by
    obtain ⟨a, ha⟩ := multiple_mem_span_of_mem_localization_span A⁰ K t (m : V)
      (hspan ▸ Submodule.subset_span m.property)
    have hle : Submodule.span A t ≤ ((Finsupp.supported A A J).comap s).map M.subtype := by
      refine Submodule.span_le.2 fun x hx => ⟨⟨x, htM hx⟩, ?_, rfl⟩
      exact (Finsupp.mem_supported A (s ⟨x, htM hx⟩)).2 (Set.subset_iUnion
        (fun x : t => ((s ⟨x, htM x.property⟩).support : Set M)) ⟨x, hx⟩)
    obtain ⟨y, hy, hya⟩ := hle ha
    have hy' : y = (a : A) • m := Subtype.ext hya
    rw [hy', SetLike.mem_coe, Submodule.mem_comap, map_smul, Finsupp.mem_supported'] at hy
    refine (Finsupp.mem_supported' A _).2 fun j hj => ?_
    have := hy j hj
    rw [smul_apply, smul_eq_mul] at this
    exact (mul_eq_zero.1 this).resolve_left (nonZeroDivisors.coe_ne_zero a)
  refine ⟨⟨hJ.toFinset, eq_top_iff.2 fun m _ => ?_⟩⟩
  rw [hJ.coe_toFinset, ← Set.image_id J, Finsupp.mem_span_image_iff_linearCombination]
  exact ⟨s m, hsJ m, LinearMap.congr_fun hs m⟩

end TauCeti
