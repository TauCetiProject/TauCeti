/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.Basic
public import TauCeti.Algebra.Module.Submodule.Saturation
import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.Algebra.Module.Projective.Complement
import TauCeti.LinearAlgebra.Exact
import TauCeti.RingTheory.GrothendieckRing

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
* `AddMonoidHom.exists_comp_eq_of_injective_of_isTorsionFree`: if an additive monoid `M` embeds in a
  projective `ℤ`-module `V` so that its span is finitely generated with torsion-free quotient, then
  every additive map from `M` to an abelian group extends to `V`.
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
  -- `P` is fixed by an endomorphism `V → Rⁿ → V`, whose range is finitely generated.
  obtain ⟨n, b, a, hab⟩ := P.subtype.exists_comp_comp_eq_self_of_projective
  refine ⟨a ∘ₗ b, .of_le (Module.Finite.iff_fg.mp inferInstance : (LinearMap.range a).FG)
    (LinearMap.range_comp_le_range b a), fun v hv ↦ ?_⟩
  obtain ⟨c, hc, hcv⟩ := mem_saturation_iff.mp hv
  refine (Module.IsTorsionFree.isSMulRegular (M := V) (isRegular_iff_mem_nonZeroDivisors.mpr hc)) ?_
  simpa using LinearMap.congr_fun hab ⟨_, hcv⟩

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

open Algebra GrothendieckAddGroup Submodule in
/-- **Extension of additive maps from a saturated submonoid.** Let `f : M →+ V` be an injective
additive map from a commutative monoid to a projective `ℤ`-module, such that the span of its range
is finitely generated and has torsion-free quotient. Then every additive map from `M` to an abelian
group extends along `f`. For divisible targets no hypothesis on the span is needed, see
`AddMonoidHom.exists_comp_eq_of_injective_of_isDivisibleBy`. -/
theorem AddMonoidHom.exists_comp_eq_of_injective_of_isTorsionFree {M V A : Type*} [AddCommMonoid M]
    [AddCommGroup V] [Module.Projective ℤ V] [AddCommGroup A] {f : M →+ V}
    (hf : Function.Injective f) (hfg : (span ℤ (Set.range f)).FG)
    [Module.IsTorsionFree ℤ (V ⧸ span ℤ (Set.range f))] (χ : M →+ A) :
    ∃ ψ : V →+ A, ψ.comp f = χ := by
  set P := span ℤ (Set.range f)
  -- the map induced by `f` on the Grothendieck group is an isomorphism onto the span `P`
  let g : GrothendieckAddGroup M →ₗ[ℤ] V := (lift f).toIntLinearMap
  have hgof (m : M) : g (of m) = f m := lift_of f m
  have hg : Function.Injective g := (injective_iff_map_eq_zero g).2 fun x hx ↦ by
    obtain ⟨a, b, rfl⟩ := exists_eq_sub_of x
    rw [map_sub, hgof, hgof, sub_eq_zero] at hx
    rw [hf hx, sub_self]
  have hPg : P ≤ LinearMap.range g := span_le.2 <| by
    rintro _ ⟨m, rfl⟩
    exact ⟨of m, hgof m⟩
  have hsat : saturation (nonZeroDivisors ℤ) P = P :=
    (isClosed_saturation_nonZeroDivisors_iff.2 ‹_›).closure_eq
  obtain ⟨r, hr⟩ := hfg.exists_leftInverse_subtype_saturation
  let e := LinearEquiv.ofInjective g hg
  let r' : V →ₗ[ℤ] GrothendieckAddGroup M :=
    e.symm.toLinearMap ∘ₗ inclusion (hsat.le.trans hPg) ∘ₗ r
  have hr' (m : M) : r' (f m) = of m := by
    have hm : f m ∈ saturation (nonZeroDivisors ℤ) P := hsat.ge (subset_span ⟨m, rfl⟩)
    have h : r (f m) = ⟨f m, hm⟩ := LinearMap.congr_fun hr ⟨f m, hm⟩
    refine e.injective (Subtype.ext ?_)
    simp only [r', LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply, h, coe_inclusion]
    exact (hgof m).symm
  refine ⟨(lift χ).comp r'.toAddMonoidHom, AddMonoidHom.ext fun m ↦ ?_⟩
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, hr', lift_of]
