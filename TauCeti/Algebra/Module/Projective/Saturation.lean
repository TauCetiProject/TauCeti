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
import TauCeti.Algebra.Module.Projective.FiniteFactorization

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
  have : Module.Finite R P := Module.Finite.iff_fg.mpr hP
  obtain ⟨ι, _, b, a, hab⟩ := P.subtype.exists_finite_free_comp_eq
  have ha : (LinearMap.range a).FG := Module.Finite.iff_fg.mp inferInstance
  refine ⟨a ∘ₗ b, ha.of_le (LinearMap.range_comp_le_range b a), fun v hv ↦ ?_⟩
  obtain ⟨r, hr, hrv⟩ := mem_saturation_iff.mp hv
  apply Module.IsTorsionFree.isSMulRegular (M := V) (isRegular_iff_mem_nonZeroDivisors.mpr hr)
  simpa only [LinearMap.comp_apply, Submodule.subtype_apply, map_smul] using
    LinearMap.congr_fun hab ⟨r • v, hrv⟩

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
