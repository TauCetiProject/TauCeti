/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.Basic
public import TauCeti.Algebra.Module.Submodule.Saturation
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.LinearAlgebra.Exact

/-!
# Saturations of finitely generated submodules of a projective module

Let `V` be a projective module over a commutative ring `R`, possibly not finitely generated, and
let `P ≤ V` be a finitely generated submodule. The saturation of `P` is the set of `v` with
`r • v ∈ P` for some nonzerodivisor `r`. It is again finitely generated if `R` is noetherian. If `R`
is a Dedekind domain, it is moreover a direct summand of `V`. So every finitely generated submodule
of a projective module over a Dedekind domain lies in a finitely generated direct summand.

## Main results

* `Submodule.FG.saturation_nonZeroDivisors`: the saturation is finitely generated.
* `Submodule.FG.exists_leftInverse_subtype_saturation`: the saturation is a retract.
-/

public section

namespace Submodule

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] [Module.Projective R V]
  {P : Submodule R V}

/-- For a finitely generated submodule `P` of a projective module over a noetherian ring, there is
an endomorphism with finitely generated range which fixes every element of the saturation of `P`. -/
private theorem FG.exists_end_eq_self [IsNoetherianRing R] (hP : P.FG) :
    ∃ e : Module.End R V, (LinearMap.range e).FG ∧
      ∀ v ∈ saturation (nonZeroDivisors R) P, e v = v := by
  classical
  obtain ⟨t, rfl⟩ := hP
  obtain ⟨σ, hσ⟩ := Module.projective_def'.mp ‹Module.Projective R V›
  -- `σ v` gives coordinates of `v`; keep those which occur for the generators of `P`.
  let s := t.biUnion fun v ↦ (σ v).support
  let e : Module.End R V := ∑ i ∈ s, (FunLike.evalLinearMap R (V →₀ R) i ∘ₗ σ).smulRight i
  have he (v : V) : e v = ∑ i ∈ s, σ v i • i := by simp [e]
  refine ⟨e, .of_le (fg_span s.finite_toSet) ?_, fun v hv ↦ ?_⟩
  · rintro _ ⟨v, rfl⟩
    exact he v ▸ sum_mem fun i hi ↦ smul_mem _ _ (subset_span hi)
  · obtain ⟨a, ha, hav⟩ := mem_saturation_iff.mp hv
    refine (Module.IsTorsionFree.isSMulRegular (M := V) (isRegular_iff_mem_nonZeroDivisors.mpr ha))
      ?_
    have key : Set.EqOn e (LinearMap.id : V →ₗ[R] V) t := fun w hw ↦ by
      have hw' : (σ w).support ⊆ s := Finset.subset_biUnion_of_mem (fun v ↦ (σ v).support) hw
      rw [he, ← hσ, LinearMap.comp_apply, Finsupp.linearCombination_apply,
        Finsupp.sum_of_support_subset _ hw' _ (by simp)]
      simp only [_root_.id]
    simpa using LinearMap.eqOn_span key hav

/-- The saturation of a finitely generated submodule of a projective module over a noetherian
commutative ring is finitely generated. -/
theorem FG.saturation_nonZeroDivisors [IsNoetherianRing R] (hP : P.FG) :
    (saturation (nonZeroDivisors R) P).FG := by
  obtain ⟨e, he, heP⟩ := hP.exists_end_eq_self
  exact he.of_le fun v hv ↦ ⟨v, heP v hv⟩

/-- The saturation of a finitely generated submodule of a projective module over a Dedekind domain
is a retract of the module. -/
theorem FG.exists_leftInverse_subtype_saturation [IsDedekindDomain R] (hP : P.FG) :
    ∃ r : V →ₗ[R] saturation (nonZeroDivisors R) P, r ∘ₗ (saturation _ P).subtype = .id := by
  obtain ⟨e, he, heT⟩ := hP.exists_end_eq_self
  set T := saturation (nonZeroDivisors R) P
  have : Module.IsTorsionFree R (V ⧸ T) :=
    isClosed_saturation_nonZeroDivisors_iff.mp ((saturation _).isClosed_closure P)
  have : Module.Finite R (LinearMap.range e) := Module.Finite.iff_fg.mpr he
  -- `f` is the map `range e → V ⧸ T`. Its range is finite and torsion-free, so its kernel splits.
  let f : LinearMap.range e →ₗ[R] V ⧸ T := T.mkQ ∘ₗ (LinearMap.range e).subtype
  have : Module.FinitePresentation R (LinearMap.range f) :=
    Module.finitePresentation_of_finite R _
  have : Module.Projective R (LinearMap.range f) := Module.Flat.projective_of_finitePresentation
  obtain ⟨r, hr⟩ := f.exists_leftInverse_subtype_ker_of_projective_range
  let j : LinearMap.ker f →ₗ[R] T :=
    ((LinearMap.range e).subtype ∘ₗ (LinearMap.ker f).subtype).codRestrict T fun x ↦
      (Submodule.Quotient.mk_eq_zero T).mp x.property
  have hf (v : T) : e.rangeRestrict v ∈ LinearMap.ker f :=
    (Submodule.Quotient.mk_eq_zero T).mpr ((heT v v.property).symm ▸ v.property : e v ∈ T)
  refine ⟨j ∘ₗ r ∘ₗ e.rangeRestrict, LinearMap.ext fun v ↦ ?_⟩
  exact (congrArg j (LinearMap.congr_fun hr ⟨_, hf v⟩)).trans (Subtype.ext (heT v v.property))

end Submodule
