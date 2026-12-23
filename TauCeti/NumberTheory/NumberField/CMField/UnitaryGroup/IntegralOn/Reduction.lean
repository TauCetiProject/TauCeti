/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Hom.TwistedNorm.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.BaseChange
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IntegralOn
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.IntegersExtension
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Transport
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Lift
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map

/-!
# Reduction at a place on the level at that place

Let `E` be a CM field, `G_f` its finite adelic unitary group and `w` a finite place. The level
`K_{w} = integralOn E ι {w}` consists of the `g ∈ G_f` whose component `g_w` lies in `GL_n(𝒪_w)`.
This file defines the **integral component** `K_{w} → GL_n(𝒪_w)` and the **reduction**
`K_{w} → GL_n(k_w)`, and shows how the reduction interacts with the operations used to compare
eigenforms over a CM field `K` and an extension `L`:

* transport along an isomorphism `e : K ≃+* L` carrying `w` to `w'` maps `K_{w}` onto `K_{w'}`
  and turns the reduction at `w` into the reduction at `w'` followed by the residue isomorphism
  `k_w ≃ k_{w'}` induced by `e`;
* for `σ : L ≃+* L` fixing a place `u`, the twisted norm `a · σ(a) ⋯ σ^{m-1}(a)` of `a ∈ K_{u}`
  stays in `K_{u}` and reduces to the twisted norm of the reduction under the residue automorphism
  induced by `σ`;
* base change maps `K_{v}` into `K_{w}` for `w` above `v`, and turns the reduction at `v` into the
  reduction at `w` after the residue-field map `k_v → k_w`.

Finally, read in `GL_n(E_w)`, the reduction is a homomorphism `GL_n(𝒪_w) → GL_n(k_w)`
(`localResidue`), and extending a function of `GL_n(k_w)` by zero along it and composing with the
component at `w` is the inflation of that function along the reduction on `K_{w}`
(`extend_localResidue_comp_proj`). These are the reductions of the Shintani matching of inflated
characters.

## Main definitions

* `TauCeti.finiteAdelicUnitaryGroup.integralOnProj`,
  `TauCeti.finiteAdelicUnitaryGroup.residueOnProj`: the integral component and the reduction on
  `K_{w}`.
* `TauCeti.finiteAdelicUnitaryGroup.localIntegralGL`,
  `TauCeti.finiteAdelicUnitaryGroup.localResidue`: `GL_n(𝒪_w)` inside `GL_n(E_w)` and its
  reduction.

## Main results

* `TauCeti.finiteAdelicUnitaryGroup.residueOnProj_mapEquiv`: reduction under transport.
* `TauCeti.finiteAdelicUnitaryGroup.exists_residueOnProj_twistedNorm`: twisted norms reduce to
  twisted norms.
* `TauCeti.finiteAdelicUnitaryGroup.residueOnProj_baseChange`: reduction of a base change.
* `TauCeti.finiteAdelicUnitaryGroup.extend_localResidue_comp_proj`: inflation along the
  component at `w`.

## References

The reduction and its behaviour under the Galois action and base change follow `New.reduceGL`
(`src/Lib/Adelic/Unitary/CongruenceLevels.lean`), `New.map_locMap_mem_intGL_iff`
(`src/Lib/GaloisRep/BaseChange/CommutingHeckeFamilies.lean`), and `New.reduceGL_map_locMap`,
`New.exists_mk_reduceGL_pow_eq_mk_reduceGL_twistedNorm` and `New.inflateConj`
(`src/Lib/GaloisRep/BaseChange/ShintaniLift.lean`) of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC). The source
reduces matrices over the completion with integral entries; here the reduction is read off the
level `K_{w}` of main's adelic unitary group, and transport is along any field isomorphism.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Matrix NumberField IsLocalRing

namespace TauCeti.finiteAdelicUnitaryGroup

section Proj

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

variable (E ι) in
/-- The **integral component** `g_w ∈ GL_n(𝒪_w)` of an element `g` of the level `K_{w}`. -/
def integralOnProj (w : HeightOneSpectrum (𝓞 E)) :
    integralOn E ι {w} →* GL ι (w.adicCompletionIntegers E) :=
  (MonoidHom.ofInjective (GeneralLinearGroup.map_injective (n := ι)
    (f := (w.adicCompletionIntegers E).subtype) Subtype.val_injective)).symm.toMonoidHom.comp
    (((proj E ι w).comp (integralOn E ι {w}).subtype).codRestrict _
      fun g ↦ mem_integralOn_iff.1 g.property w rfl)

/-- The integral component at `w`, read in `GL_n(E_w)`, is the component `g_w`. -/
@[simp]
theorem map_subtype_integralOnProj (w : HeightOneSpectrum (𝓞 E)) (g : integralOn E ι {w}) :
    GeneralLinearGroup.map (w.adicCompletionIntegers E).subtype (integralOnProj E ι w g) =
      proj E ι w g := by
  have h := MonoidHom.ofInjective_apply (GeneralLinearGroup.map_injective (n := ι)
    (f := (w.adicCompletionIntegers E).subtype) Subtype.val_injective)
    (x := integralOnProj E ι w g)
  rw [integralOnProj, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.apply_symm_apply] at h
  exact h.symm

/-- The integral component at `w` is the matrix over `𝒪_w` that `g_w` comes from. -/
theorem integralOnProj_eq_iff {w : HeightOneSpectrum (𝓞 E)} {g : integralOn E ι {w}}
    {k : GL ι (w.adicCompletionIntegers E)} :
    integralOnProj E ι w g = k ↔
      proj E ι w g = GeneralLinearGroup.map (w.adicCompletionIntegers E).subtype k := by
  rw [← map_subtype_integralOnProj,
    (GeneralLinearGroup.map_injective Subtype.val_injective).eq_iff]

variable (E ι) in
/-- The **reduction** `K_{w} → GL_n(k_w)` at the place `w`. -/
def residueOnProj (w : HeightOneSpectrum (𝓞 E)) :
    integralOn E ι {w} →* GL ι (ResidueField (w.adicCompletionIntegers E)) :=
  (GeneralLinearGroup.map (residue (w.adicCompletionIntegers E))).comp (integralOnProj E ι w)

/-- The reduction at `w` is the reduction of the integral component at `w`. -/
theorem residueOnProj_apply (w : HeightOneSpectrum (𝓞 E)) (g : integralOn E ι {w}) :
    residueOnProj E ι w g =
      GeneralLinearGroup.map (residue (w.adicCompletionIntegers E)) (integralOnProj E ι w g) :=
  (rfl)

end Proj

section Transport

variable {K L : Type*} [Field K] [NumberField K] [IsCMField K] [Field L] [NumberField L]
  [IsCMField L] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Transport along `e : K ≃+* L` carrying `w` to `w'` maps the level `K_{w}` onto `K_{w'}`. -/
theorem mapEquiv_mem_integralOn_singleton_iff (e : K ≃+* L) {w : HeightOneSpectrum (𝓞 K)}
    {w' : HeightOneSpectrum (𝓞 L)} (hw : ∀ x, w'.valuation L (e x) = w.valuation K x)
    {g : finiteAdelicUnitaryGroup K ι} :
    mapEquiv ι e g ∈ integralOn L ι {w'} ↔ g ∈ integralOn K ι {w} := by
  simp only [mem_integralOn_iff, Set.mem_singleton_iff, forall_eq, proj_mapEquiv e hw]
  exact GeneralLinearGroup.map_mem_range_map_subtype_iff
    (r := (w.adicCompletionIntegers K).toSubring) (s := (w'.adicCompletionIntegers L).toSubring)
    fun _ ↦ adicCompletionCongr_mem_adicCompletionIntegers_iff hw

/-- **Integral components under transport** at a single place. -/
theorem integralOnProj_mapEquiv (e : K ≃+* L) {w : HeightOneSpectrum (𝓞 K)}
    {w' : HeightOneSpectrum (𝓞 L)} (hw : ∀ x, w'.valuation L (e x) = w.valuation K x)
    (g : integralOn K ι {w}) :
    integralOnProj L ι w' ⟨mapEquiv ι e g, (mapEquiv_mem_integralOn_singleton_iff e hw).2
        g.property⟩ =
      GeneralLinearGroup.map (adicCompletionIntegersCongr w w' e hw : _ →+* _)
        (integralOnProj K ι w g) := by
  rw [integralOnProj_eq_iff, proj_mapEquiv e hw, ← map_subtype_integralOnProj]
  refine GeneralLinearGroup.ext fun i j ↦ ?_
  simp only [GeneralLinearGroup.map_apply, RingHom.coe_coe, ValuationSubring.coe_subtype,
    coe_adicCompletionIntegersCongr_apply]

/-- **Reduction under transport** at a single place: if `e : K ≃+* L` carries `w` to `w'`, the
reduction at `w'` of the transport of `g` is the image of the reduction at `w` under
`k_w ≃ k_{w'}`. -/
theorem residueOnProj_mapEquiv (e : K ≃+* L) {w : HeightOneSpectrum (𝓞 K)}
    {w' : HeightOneSpectrum (𝓞 L)} (hw : ∀ x, w'.valuation L (e x) = w.valuation K x)
    (g : integralOn K ι {w}) :
    residueOnProj L ι w' ⟨mapEquiv ι e g, (mapEquiv_mem_integralOn_singleton_iff e hw).2
        g.property⟩ =
      GeneralLinearGroup.map
        (ResidueField.mapEquiv (adicCompletionIntegersCongr w w' e hw) : _ →+* _)
        (residueOnProj K ι w g) := by
  rw [residueOnProj_apply, residueOnProj_apply, integralOnProj_mapEquiv e hw]
  refine GeneralLinearGroup.ext fun i j ↦ ?_
  simp [GeneralLinearGroup.map_apply, ResidueField.mapEquiv, ResidueField.map_residue]

end Transport

section TwistedNorm

variable {L : Type*} [Field L] [NumberField L] [IsCMField L] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

/-- **Twisted norms reduce to twisted norms** at a single place. Let `σ : L ≃+* L` fix the place
`u`. For `a ∈ K_{u}`, the twisted norm `a · σ(a) ⋯ σ^{m-1}(a)` lies in `K_{u}`, and its reduction
at `u` is the twisted norm of the reduction of `a` under the residue automorphism induced by `σ`.
-/
theorem exists_residueOnProj_twistedNorm (σ : L ≃+* L) {u : HeightOneSpectrum (𝓞 L)}
    (hu : ∀ x, u.valuation L (σ x) = u.valuation L x) {a : finiteAdelicUnitaryGroup L ι}
    (ha : a ∈ integralOn L ι {u}) (m : ℕ) :
    ∃ hN : MonoidHom.twistedNorm (mapEquiv ι σ).toMonoidHom m a ∈ integralOn L ι {u},
      MonoidHom.twistedNorm (GeneralLinearGroup.map
          (ResidueField.mapEquiv (adicCompletionIntegersCongr u u σ hu) : _ →+* _))
        m (residueOnProj L ι u ⟨a, ha⟩) = residueOnProj L ι u ⟨_, hN⟩ := by
  let τ : integralOn L ι {u} →* integralOn L ι {u} :=
    ((mapEquiv ι σ).toMonoidHom.comp (integralOn L ι {u}).subtype).codRestrict _
      fun g ↦ (mapEquiv_mem_integralOn_singleton_iff σ hu).2 g.property
  have hsub := MonoidHom.map_twistedNorm (integralOn L ι {u}).subtype
    (τ := τ) (τ' := (mapEquiv ι σ).toMonoidHom) (fun _ ↦ rfl) m ⟨a, ha⟩
  refine ⟨hsub ▸ (MonoidHom.twistedNorm τ m ⟨a, ha⟩).property, ?_⟩
  rw [← MonoidHom.map_twistedNorm (residueOnProj L ι u) (τ := τ)
    (fun g ↦ residueOnProj_mapEquiv σ hu g) m]
  exact congrArg (residueOnProj L ι u) (Subtype.ext hsub)

end TwistedNorm

section BaseChange

open scoped AdicCompletionExtension

variable {K L : Type*} [Field K] [NumberField K] [IsCMField K] [Field L] [NumberField L]
  [IsCMField L] [Algebra K L] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The base change of `g` lies in the level at a place `w` of `L` exactly when `g` lies in the
level at the place below `w`. -/
theorem baseChange_mem_integralOn_singleton_iff (w : HeightOneSpectrum (𝓞 L))
    {g : finiteAdelicUnitaryGroup K ι} :
    baseChange K L ι g ∈ integralOn L ι {w} ↔ g ∈ integralOn K ι {w.under (𝓞 K)} := by
  simp only [mem_integralOn_iff, Set.mem_singleton_iff, forall_eq, proj_baseChange]
  exact GeneralLinearGroup.map_mem_range_map_subtype_iff
    (r := ((w.under (𝓞 K)).adicCompletionIntegers K).toSubring)
    (s := (w.adicCompletionIntegers L).toSubring)
    fun x ↦ adicCompletionExtension_mem_adicCompletionIntegers_iff K L _ w x

/-- **Integral components of a base change** at a single place. -/
theorem integralOnProj_baseChange (w : HeightOneSpectrum (𝓞 L))
    (g : integralOn K ι {w.under (𝓞 K)}) :
    integralOnProj L ι w
        ⟨baseChange K L ι g, (baseChange_mem_integralOn_singleton_iff w).2 g.property⟩ =
      GeneralLinearGroup.map (algebraMap ((w.under (𝓞 K)).adicCompletionIntegers K)
        (w.adicCompletionIntegers L)) (integralOnProj K ι (w.under (𝓞 K)) g) := by
  rw [integralOnProj_eq_iff, proj_baseChange, ← map_subtype_integralOnProj]
  refine GeneralLinearGroup.ext fun i j ↦ ?_
  simp only [GeneralLinearGroup.map_apply, ValuationSubring.coe_subtype,
    algebraMap_adicCompletionIntegersExtensionAlgebra, coe_adicCompletionIntegersExtension]

/-- **Reduction of a base change** at a single place: the reduction at `w` of the base change of
`g` is the image of the reduction of `g` at the place below `w` under `k_v → k_w`. -/
theorem residueOnProj_baseChange (w : HeightOneSpectrum (𝓞 L))
    (g : integralOn K ι {w.under (𝓞 K)}) :
    residueOnProj L ι w
        ⟨baseChange K L ι g, (baseChange_mem_integralOn_singleton_iff w).2 g.property⟩ =
      GeneralLinearGroup.map (ResidueField.map (algebraMap
        ((w.under (𝓞 K)).adicCompletionIntegers K) (w.adicCompletionIntegers L)))
        (residueOnProj K ι (w.under (𝓞 K)) g) := by
  rw [residueOnProj_apply, residueOnProj_apply, integralOnProj_baseChange]
  refine GeneralLinearGroup.ext fun i j ↦ ?_
  simp [GeneralLinearGroup.map_apply, ResidueField.map_residue]

end BaseChange


section Local


variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

variable (E ι) in
/-- The subgroup `GL_n(𝒪_w)` of `GL_n(E_w)`. -/
abbrev localIntegralGL (w : HeightOneSpectrum (𝓞 E)) : Subgroup (GL ι (w.adicCompletion E)) :=
  (GeneralLinearGroup.map (n := ι) (w.adicCompletionIntegers E).subtype).range

variable (E ι) in
/-- The reduction `GL_n(𝒪_w) → GL_n(k_w)`, on the subgroup `GL_n(𝒪_w)` of `GL_n(E_w)`. -/
def localResidue (w : HeightOneSpectrum (𝓞 E)) :
    localIntegralGL E ι w →* GL ι (ResidueField (w.adicCompletionIntegers E)) :=
  (GeneralLinearGroup.map (residue (w.adicCompletionIntegers E))).comp
    (MonoidHom.ofInjective (GeneralLinearGroup.map_injective (n := ι)
      (f := (w.adicCompletionIntegers E).subtype) Subtype.val_injective)).symm.toMonoidHom

omit [IsCMField E] in
/-- The reduction `GL_n(𝒪_w) → GL_n(k_w)` is surjective. -/
theorem localResidue_surjective (w : HeightOneSpectrum (𝓞 E)) :
    Function.Surjective (localResidue E ι w) :=
  (GeneralLinearGroup.map_surjective _ (residue_surjective)).comp (MulEquiv.surjective _)

/-- The reduction of the component at `w` of `g ∈ K_{w}` is the reduction of `g` at `w`. -/
theorem localResidue_proj (w : HeightOneSpectrum (𝓞 E)) (g : integralOn E ι {w}) :
    localResidue E ι w ⟨proj E ι w g, mem_integralOn_iff.1 g.property w rfl⟩ =
      residueOnProj E ι w g :=
  (rfl)

open scoped Classical in
/-- **Inflation along the component at `w`.** Extending `f ∘ red` by zero from `GL_n(𝒪_w)` to
`GL_n(E_w)` and composing with the component at `w` is the inflation of `f` along the reduction
on the level `K_{w}`. -/
theorem extend_localResidue_comp_proj {M : Type*} [Zero M] (w : HeightOneSpectrum (𝓞 E))
    (f : GL ι (ResidueField (w.adicCompletionIntegers E)) → M) :
    Function.extend (localIntegralGL E ι w).subtype (f ∘ localResidue E ι w) 0 ∘ proj E ι w =
      fun g ↦ if h : g ∈ integralOn E ι {w} then f (residueOnProj E ι w ⟨g, h⟩) else 0 := by
  funext g
  by_cases h : g ∈ integralOn E ι {w}
  · simp only [h, ↓reduceDIte, Function.comp_apply]
    exact (Subtype.val_injective.extend_apply (f ∘ localResidue E ι w) 0
      ⟨proj E ι w g, mem_integralOn_iff.1 h w rfl⟩).trans
        (congrArg f (localResidue_proj w ⟨g, h⟩))
  · simp only [h, ↓reduceDIte, Function.comp_apply]
    refine Function.extend_apply' _ _ _ fun ⟨x, hx⟩ ↦ h (mem_integralOn_iff.2 fun v hv ↦ ?_)
    rw [Set.mem_singleton_iff.1 hv, ← hx]
    exact x.property

end Local

end TauCeti.finiteAdelicUnitaryGroup
