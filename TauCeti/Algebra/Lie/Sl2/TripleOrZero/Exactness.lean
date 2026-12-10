/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Sl2.TripleOrZero.WeightFiltration
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Basic
import TauCeti.LinearAlgebra.Eigenspace.Transport
public import Mathlib.Algebra.Exact.Basic

/-!
# Exactness of the weight filtration

For the neutral element of a zero-inclusive `sl₂` triple, every map of finite-dimensional
Lie modules is strict for the increasing weight filtration: its image on a step is the
intersection of its whole image with that step. In particular, surjections remain surjective
on every step, and short exact sequences remain exact on every step. The filtration on a
Lie submodule is induced from the ambient module.

These statements allow weight filtrations to pass to submodules and quotients, even when the
ambient Lie algebra is not semisimple. Only the action of the triple is used.

## References

* D. Ciubotaru and M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, §2.2, Definition 2.2.
-/

public section

open LieModule Module

namespace LieSubmodule

variable {K L M : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]

/-- The filtration on a Lie submodule is the intersection with the ambient filtration.
This holds for every element, without a triple or a dimension hypothesis. -/
theorem map_weightFiltration_incl (N : LieSubmodule K L M) (h : L) (i : ℤ) :
    (TauCeti.weightFiltration K h N i).map N.toSubmodule.subtype =
      N.toSubmodule ⊓ TauCeti.weightFiltration K h M i := by
  have hinf := N.toSubmodule.inf_iSup_iInf_eigenspace
    (f := fun _ : Unit ↦ toEnd K L M h)
    (fun _ _ hx ↦ N.lie_mem hx)
    (fun j : {j : ℤ // j ≤ i} ↦ fun _ : Unit ↦ (j.val : K))
  simp only [iInf_const] at hinf
  rw [TauCeti.weightFiltration_def, Submodule.map_iSup]
  simp_rw [Submodule.map_iSup]
  simp only [iSup_subtype] at hinf
  rw [TauCeti.weightFiltration_def, hinf]
  refine iSup_congr fun j ↦ iSup_congr fun _ ↦ ?_
  simpa only [Submodule.range_subtype] using
    TauCeti.map_genEigenspace_eq_of_intertwine N.toSubmodule.injective_subtype
      (f := toEnd K L N h) (g := toEnd K L M h) (fun _ ↦ rfl) (j : K) 1

end LieSubmodule

namespace LieModuleHom

variable {K L M M' : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
  [AddCommGroup M'] [Module K M'] [LieRingModule L M'] [LieModule K L M']
  [FiniteDimensional K M] {h e f : L}

/-- A surjective module map is surjective on each integer eigenspace of the neutral element
of a zero-inclusive triple. No finite-dimensionality of the target is needed. -/
theorem map_eigenspace_toEnd_intCast_eq_of_surjective (g : M →ₗ⁅K,L⁆ M')
    (hg : Function.Surjective g) (t : TauCeti.IsSl2TripleOrZero h e f) (j : ℤ) :
    ((toEnd K L M h).eigenspace (j : K)).map (g : M →ₗ[K] M') =
      (toEnd K L M' h).eigenspace (j : K) := by
  have hle : (fun z : ℤ ↦ ((toEnd K L M h).eigenspace (z : K)).map
      (g : M →ₗ[K] M')) ≤ fun z : ℤ ↦ (toEnd K L M' h).eigenspace (z : K) := fun z ↦
    End.map_genEigenspace_le (g : M →ₗ[K] M')
      (LinearMap.ext fun m ↦ (g.map_lie h m).symm) (z : K) 1
  have htop : (⨆ z : ℤ, ((toEnd K L M h).eigenspace (z : K)).map
      (g : M →ₗ[K] M')) = ⊤ := by
    rw [← Submodule.map_iSup, t.iSup_eigenspace_toEnd_intCast_eq_top,
      Submodule.map_top, LinearMap.range_eq_top.mpr hg]
  exact congrFun (((toEnd K L M' h).eigenspaces_iSupIndep.comp
    Int.cast_injective).le_iff_eq_of_iSup_eq_top htop |>.mp hle) j

/-- Surjective module maps carry each step of the weight filtration onto the corresponding
step. -/
theorem map_weightFiltration_eq_of_surjective (g : M →ₗ⁅K,L⁆ M')
    (hg : Function.Surjective g) (t : TauCeti.IsSl2TripleOrZero h e f) (i : ℤ) :
    (TauCeti.weightFiltration K h M i).map (g : M →ₗ[K] M') =
      TauCeti.weightFiltration K h M' i := by
  simp only [TauCeti.weightFiltration_def, Submodule.map_iSup,
    g.map_eigenspace_toEnd_intCast_eq_of_surjective hg t]

/-- Every module map is strict for the filtration of a zero-inclusive triple on a
finite-dimensional source: its image on a step is its whole image intersected with that step. -/
theorem map_weightFiltration_eq_range_inf (g : M →ₗ⁅K,L⁆ M')
    (t : TauCeti.IsSl2TripleOrZero h e f) (i : ℤ) :
    (TauCeti.weightFiltration K h M i).map (g : M →ₗ[K] M') =
      LinearMap.range (g : M →ₗ[K] M') ⊓ TauCeti.weightFiltration K h M' i := by
  let q := g.codRestrict g.range (fun m ↦ ⟨m, rfl⟩)
  have hq : Function.Surjective q := by
    rintro ⟨y, x, rfl⟩
    exact ⟨x, rfl⟩
  have H := congrArg (fun P : Submodule K g.range ↦ P.map g.range.toSubmodule.subtype)
    (q.map_weightFiltration_eq_of_surjective hq t i)
  rw [g.range.map_weightFiltration_incl, ← Submodule.map_comp] at H
  have hcomp : g.range.toSubmodule.subtype ∘ₗ (q : M →ₗ[K] g.range) =
      (g : M →ₗ[K] M') := LinearMap.ext fun _ ↦ rfl
  rw [hcomp] at H
  exact H

/-- Surjective module maps stay surjective on every filtration step of a zero-inclusive triple. -/
theorem surjective_weightFiltrationMap (g : M →ₗ⁅K,L⁆ M') (hg : Function.Surjective g)
    (t : TauCeti.IsSl2TripleOrZero h e f) (i : ℤ) :
    Function.Surjective (g.weightFiltrationMap h i) := by
  intro y
  have hy : y.val ∈ (TauCeti.weightFiltration K h M i).map (g : M →ₗ[K] M') := by
    rw [g.map_weightFiltration_eq_of_surjective hg t i]
    exact y.property
  obtain ⟨x, hx, hxy⟩ := hy
  exact ⟨⟨x, hx⟩, Subtype.ext (by simpa using hxy)⟩

variable {M'' : Type*} [AddCommGroup M''] [Module K M'']
  [LieRingModule L M''] [LieModule K L M'']

/-- Exact pairs of module maps remain exact on every filtration step. Together with
`injective_weightFiltrationMap` and `surjective_weightFiltrationMap`, this says that taking
a step preserves short exact sequences of finite-dimensional modules. -/
theorem exact_weightFiltrationMap (u : M →ₗ⁅K,L⁆ M') (v : M' →ₗ⁅K,L⁆ M'')
    (huv : Function.Exact u v) (t : TauCeti.IsSl2TripleOrZero h e f) (i : ℤ) :
    Function.Exact (u.weightFiltrationMap h i) (v.weightFiltrationMap h i) := by
  intro y
  constructor
  · intro hy
    have hy0 : v y.val = 0 := by simpa using congrArg Subtype.val hy
    have hyim : y.val ∈ (TauCeti.weightFiltration K h M i).map (u : M →ₗ[K] M') := by
      rw [u.map_weightFiltration_eq_range_inf t i]
      exact ⟨(huv y.val).mp hy0, y.property⟩
    obtain ⟨x, hx, hxy⟩ := hyim
    exact ⟨⟨x, hx⟩, Subtype.ext (by simpa using hxy)⟩
  · rintro ⟨x, rfl⟩
    apply Subtype.ext
    simpa using (huv (u x.val)).mpr ⟨x.val, rfl⟩

end LieModuleHom
