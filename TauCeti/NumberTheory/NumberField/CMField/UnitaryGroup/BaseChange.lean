/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Support
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary
import TauCeti.NumberTheory.NumberField.Global.Adeles.GaloisDescent

/-!
# Base change and Galois action on finite adelic unitary groups

For CM fields `K`, `L`, a ring homomorphism `𝔸_f(K) → 𝔸_f(L)` commuting with complex
conjugation maps `G_f(K) = U(1_n)(𝔸_f(K))` (`TauCeti.finiteAdelicUnitaryGroup`) to `G_f(L)` entry
by entry (`TauCeti.finiteAdelicUnitaryGroup.map`, with the transport
`TauCeti.finiteAdelicUnitaryGroup.mapEquiv` along field isomorphisms). Transport of finite adeles
along field isomorphisms and their extension along `L / K` commute with conjugation, giving the
action of `Gal(L/K)` on `G_f(L)` and the base change `bc : G_f(K) → G_f(L)`, which carries
elements supported on a set `S` of places of `K` to elements supported on the places of `L` above
`S` (`IsDedekindDomain.HeightOneSpectrum.primesAbove`).

## Main definitions

* `TauCeti.finiteAdelicUnitaryGroup.galoisAction K ι`: the action of `Gal(L/K)` on `G_f(L)`.
* `TauCeti.finiteAdelicUnitaryGroup.baseChange K L ι`: the base change `G_f(K) → G_f(L)`.

## Main results

* `TauCeti.finiteAdelicUnitaryGroup.unitarySubgroupUnitsEquiv_galoisAction`: on unitary
  matrices, the action of `σ` is `Matrix.unitaryMap`.
* `TauCeti.finiteAdelicUnitaryGroup.proj_baseChange`: the components at a finite place;
  `TauCeti.finiteAdelicUnitaryGroup.baseChange_injective`: base change is injective.
* `TauCeti.finiteAdelicUnitaryGroup.baseChange_self`,
  `TauCeti.finiteAdelicUnitaryGroup.baseChange_comp_baseChange`: the identity and tower laws.
* `TauCeti.finiteAdelicUnitaryGroup.galoisAction_baseChange`,
  `TauCeti.finiteAdelicUnitaryGroup.mapEquiv_baseChange`: `Gal(L/K)` fixes base change;
  `TauCeti.finiteAdelicUnitaryGroup.continuous_galoisAction`.
* `TauCeti.finiteAdelicUnitaryGroup.mem_range_baseChange_iff`: Galois descent, the elements of
  `G_f(L)` fixed by `Gal(L/K)` are the base changes;
  `TauCeti.finiteAdelicUnitaryGroup.mem_range_baseChange_iff_of_zpowers_eq_top` for a generator of
  a cyclic Galois group.
* `TauCeti.finiteAdelicUnitaryGroup.baseChange_mem_integralAdelicUnitaryGroup_iff`,
  `TauCeti.finiteAdelicUnitaryGroup.baseChange_mem_supportedOn_iff`: integrality and supports are
  preserved and reflected.

## Attribution

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), files
`src/Lib/GaloisRep/BaseChange/Defs.lean` (`New.baseChangeGf`, `New.galoisGf`) and
`src/Lib/GaloisRep/BaseChange/CommutingHeckeFamilies.lean` (`New.atPlace_galoisGf`,
`New.atPlace_baseChangeGf`, `New.continuous_baseChangeGf`, `New.baseChangeGf_mem_stdLevel`,
`New.baseChangeGf_mem_supportedOn`).
-/

public section
noncomputable section

open NumberField NumberField.IsCMField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  TauCeti.GlobalNumberFields
open Matrix (GeneralLinearGroup)
open scoped NumberField.AdeleRing

namespace TauCeti

variable {K L : Type*} [Field K] [NumberField K] [IsCMField K] [Field L] [NumberField L]
  [IsCMField L] {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace finiteAdelicUnitaryGroup

variable (K ι) in
/-- The action of `Gal(L/K)` on `G_f(L)`, entry by entry: `σ` acts by transport along `σ`. -/
def galoisAction [Algebra K L] : (L ≃ₐ[K] L) →* MulAut (finiteAdelicUnitaryGroup L ι) where
  toFun σ := mapEquiv ι σ.toRingEquiv
  -- By definition, `1` is `refl` and `σ * τ` is `τ.trans σ` in both `L ≃ₐ[K] L` and `MulAut`.
  map_one' := mapEquiv_refl L ι
  map_mul' σ τ := (mapEquiv_trans τ.toRingEquiv σ.toRingEquiv).symm

omit [NumberField K] [IsCMField K] in
/-- `σ ∈ Gal(L/K)` acts on `G_f(L)` by transport along `σ`. -/
@[simp]
theorem galoisAction_apply [Algebra K L] (σ : L ≃ₐ[K] L) (g : finiteAdelicUnitaryGroup L ι) :
    galoisAction K ι σ g = mapEquiv ι σ.toRingEquiv g :=
  (rfl)

omit [NumberField K] [IsCMField K] in
/-- Under `unitarySubgroupUnitsEquiv`, the action of `σ ∈ Gal(L/K)` is `Matrix.unitaryMap`. -/
theorem unitarySubgroupUnitsEquiv_galoisAction [Algebra K L] (σ : L ≃ₐ[K] L)
    (g : finiteAdelicUnitaryGroup L ι) :
    unitarySubgroupUnitsEquiv (galoisAction K ι σ g) =
      Matrix.unitaryMap (finiteAdeleEquiv L L σ.toRingEquiv : 𝔸ᶠ[L] →+* 𝔸ᶠ[L])
        (RingEquiv.finiteAdeleEquiv_star σ.toRingEquiv) (unitarySubgroupUnitsEquiv g) :=
  Subtype.ext <| (Matrix.ext fun i j ↦ by simp [galoisAction_apply] :
    (unitarySubgroupUnitsEquiv (galoisAction K ι σ g) : Matrix ι ι 𝔸ᶠ[L]) =
      (unitarySubgroupUnitsEquiv g : Matrix ι ι 𝔸ᶠ[L]).map
        (finiteAdeleEquiv L L σ.toRingEquiv : 𝔸ᶠ[L] →+* 𝔸ᶠ[L])).trans
    (Matrix.coe_unitaryMap _ _ _).symm

omit [NumberField K] [IsCMField K] in
/-- Each `σ ∈ Gal(L/K)` acts continuously on `G_f(L)`. -/
theorem continuous_galoisAction [Algebra K L] (σ : L ≃ₐ[K] L) :
    Continuous (galoisAction K ι σ) :=
  continuous_mapEquiv σ.toRingEquiv

omit [NumberField K] [IsCMField K] in
/-- The matrix of `galoisAction K ι σ g` is that of `g` with `σ` applied to the entries. -/
theorem coe_galoisAction [Algebra K L] (σ : L ≃ₐ[K] L) (g : finiteAdelicUnitaryGroup L ι) :
    (galoisAction K ι σ g : GL ι 𝔸ᶠ[L]) =
      GeneralLinearGroup.map (finiteAdeleGaloisAction K L σ : 𝔸ᶠ[L] →+* 𝔸ᶠ[L]) g := by
  rw [galoisAction_apply, coe_mapEquiv]
  exact GeneralLinearGroup.ext fun i j ↦ by simp [finiteAdeleGaloisAction_apply]

end finiteAdelicUnitaryGroup

open finiteAdelicUnitaryGroup

section BaseChange

variable [Algebra K L]

variable (K L ι) in
/-- The **base change** `G_f(K) → G_f(L)` for an extension `L / K` of CM fields, induced by the
extension of finite adeles. -/
def finiteAdelicUnitaryGroup.baseChange :
    finiteAdelicUnitaryGroup K ι →* finiteAdelicUnitaryGroup L ι :=
  map ι (finiteAdeleExtension (𝓞 K) K (𝓞 L) L) (finiteAdeleExtension_star K L)

/-- As an invertible matrix, the base change of `g` is `g` with the extension of finite adeles
applied to its entries. -/
@[simp]
theorem finiteAdelicUnitaryGroup.coe_baseChange (g : finiteAdelicUnitaryGroup K ι) :
    (baseChange K L ι g : GL ι 𝔸ᶠ[L]) =
      GeneralLinearGroup.map (finiteAdeleExtension (𝓞 K) K (𝓞 L) L) (g : GL ι 𝔸ᶠ[K]) :=
  coe_map _ _ _

omit [Algebra K L] in
/-- Base change along the trivial extension `K / K` is the identity. -/
@[simp]
theorem finiteAdelicUnitaryGroup.baseChange_self : baseChange K K ι = MonoidHom.id _ :=
  MonoidHom.ext fun g ↦ Subtype.ext <| GeneralLinearGroup.ext fun i j ↦ by
    simp only [coe_baseChange, GeneralLinearGroup.map_apply, MonoidHom.id_apply]
    -- The algebra `𝓞 K → 𝓞 K` induced by `Algebra.id K` is the identity algebra, which is the
    -- one `finiteAdeleExtension_self` is stated for, up to unfolding instances.
    exact RingHom.congr_fun (finiteAdeleExtension_self (𝓞 K) K) _

/-- **Base change in a tower** `K ⊆ L ⊆ M`: base change to `L` and then to `M` is base change
to `M`. -/
@[simp]
theorem finiteAdelicUnitaryGroup.baseChange_comp_baseChange {M : Type*} [Field M]
    [NumberField M] [IsCMField M] [Algebra L M] [Algebra K M] [IsScalarTower K L M] :
    (baseChange L M ι).comp (baseChange K L ι) = baseChange K M ι :=
  MonoidHom.ext fun g ↦ Subtype.ext <| GeneralLinearGroup.ext fun i j ↦ by
    simpa only [MonoidHom.comp_apply, coe_baseChange, GeneralLinearGroup.map_apply,
      RingHom.comp_apply] using
      RingHom.congr_fun (finiteAdeleExtension_comp (𝓞 K) K (𝓞 L) L (𝓞 M) M) _

/-- Base change is continuous. -/
theorem finiteAdelicUnitaryGroup.continuous_baseChange : Continuous (baseChange K L ι) :=
  continuous_map (continuous_finiteAdeleExtension (𝓞 K) K (𝓞 L) L)

/-- Base change is injective. -/
theorem finiteAdelicUnitaryGroup.baseChange_injective :
    Function.Injective (baseChange K L ι) := fun g g' h ↦
  Subtype.ext <| Matrix.GeneralLinearGroup.map_injective
    (IsDedekindDomain.finiteAdeleExtension_injective (𝓞 K) K (𝓞 L) L) <| by
    simpa only [coe_baseChange] using congrArg Subtype.val h

/-- **Base change at a place.** The component of the base change of `g` at a finite place `w` of
`L` is the image of the component of `g` at the place `v` of `K` below `w` under `K_v → L_w`. -/
@[simp]
theorem finiteAdelicUnitaryGroup.proj_baseChange (g : finiteAdelicUnitaryGroup K ι)
    (w : HeightOneSpectrum (𝓞 L)) :
    proj L ι w (baseChange K L ι g) =
      GeneralLinearGroup.map (adicCompletionExtension K L (w.under (𝓞 K)) w)
        (proj K ι (w.under (𝓞 K)) g) :=
  GeneralLinearGroup.ext fun i j ↦ by simp

/-- `Gal(L/K)` fixes the base change of every element of `G_f(K)`. -/
theorem finiteAdelicUnitaryGroup.galoisAction_baseChange (σ : L ≃ₐ[K] L)
    (g : finiteAdelicUnitaryGroup K ι) :
    galoisAction K ι σ (baseChange K L ι g) = baseChange K L ι g :=
  Subtype.ext <| GeneralLinearGroup.ext fun i j ↦ by
    simpa only [galoisAction_apply, coe_mapEquiv, coe_baseChange, finiteAdeleGaloisAction_apply,
      GeneralLinearGroup.map_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe] using
      finiteAdeleGaloisAction_finiteAdeleExtension K L σ ((g : GL ι 𝔸ᶠ[K]) i j)

/-- `Gal(L/K)` fixes base change, in the form `mapEquiv ι σ` that `galoisAction_apply`
produces. -/
@[simp]
theorem finiteAdelicUnitaryGroup.mapEquiv_baseChange (σ : L ≃ₐ[K] L)
    (g : finiteAdelicUnitaryGroup K ι) :
    mapEquiv ι σ.toRingEquiv (baseChange K L ι g) = baseChange K L ι g :=
  (galoisAction_apply σ (baseChange K L ι g)).symm.trans (galoisAction_baseChange σ g)

/-- An element of `G_f(K)` lies in the integral subgroup `K₀` exactly when its base change lies in
the integral subgroup `K₀` of `G_f(L)`. -/
@[simp]
theorem finiteAdelicUnitaryGroup.baseChange_mem_integralAdelicUnitaryGroup_iff
    {g : finiteAdelicUnitaryGroup K ι} :
    baseChange K L ι g ∈ integralAdelicUnitaryGroup L ι ↔ g ∈ integralAdelicUnitaryGroup K ι := by
  simp only [mem_integralAdelicUnitaryGroup_iff, coe_baseChange, GeneralLinearGroup.map_apply,
    finiteAdeleExtension_mem_integralAdeles_iff]

/-- Base change maps the elements supported on a set `S` of finite places of `K` to elements
supported on the places of `L` above `S`. -/
theorem finiteAdelicUnitaryGroup.baseChange_mem_supportedOn {S : Set (HeightOneSpectrum (𝓞 K))}
    {g : finiteAdelicUnitaryGroup K ι} (hg : g ∈ supportedOn K ι S) :
    baseChange K L ι g ∈ supportedOn L ι (primesAbove (𝓞 K) (𝓞 L) S) := by
  rw [mem_supportedOn_iff] at hg ⊢
  intro w hw
  rw [proj_baseChange, hg _ ((mem_primesAbove_iff ..).not.1 hw), map_one]

/-- An element of `G_f(K)` is supported on a set `S` of finite places of `K` exactly when its base
change is supported on the places of `L` above `S`. -/
theorem finiteAdelicUnitaryGroup.baseChange_mem_supportedOn_iff
    {S : Set (HeightOneSpectrum (𝓞 K))} {g : finiteAdelicUnitaryGroup K ι} :
    baseChange K L ι g ∈ supportedOn L ι (primesAbove (𝓞 K) (𝓞 L) S) ↔ g ∈ supportedOn K ι S := by
  refine ⟨fun h ↦ ?_, baseChange_mem_supportedOn⟩
  rw [mem_supportedOn_iff] at h ⊢
  intro v hv
  -- Lift `v` to a place `w` of `L`; the local matrix map at `w` is injective.
  obtain ⟨w, rfl⟩ := under_surjective (𝓞 K) (𝓞 L) v
  have hw := h w ((mem_primesAbove_iff ..).not.2 hv)
  rw [proj_baseChange] at hw
  refine Matrix.GeneralLinearGroup.map_injective
    (adicCompletionExtension K L (w.under (𝓞 K)) w).injective ?_
  simpa only [map_one] using hw

section Galois

variable [IsGalois K L]

/-- **Galois descent for finite adelic unitary groups**: an element of `G_f(L)` is the base change
of an element of `G_f(K)` exactly when it is fixed by `Gal(L/K)`. -/
theorem finiteAdelicUnitaryGroup.mem_range_baseChange_iff {g : finiteAdelicUnitaryGroup L ι} :
    g ∈ (baseChange K L ι).range ↔ ∀ σ : L ≃ₐ[K] L, galoisAction K ι σ g = g := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨k, rfl⟩ σ
    exact galoisAction_baseChange σ k
  · obtain ⟨k, hk⟩ := GeneralLinearGroup.exists_map_eq_of_forall_map_eq
      (IsDedekindDomain.finiteAdeleExtension_injective (𝓞 K) K (𝓞 L) L)
      (ρ := fun σ : L ≃ₐ[K] L ↦ (finiteAdeleGaloisAction K L σ : 𝔸ᶠ[L] →+* 𝔸ᶠ[L]))
      (fun _ hx ↦ (mem_range_finiteAdeleExtension_iff K L).2 hx) (g := (g : GL ι 𝔸ᶠ[L]))
      fun σ ↦ (coe_galoisAction σ g).symm.trans (congrArg Subtype.val (h σ))
    -- `k` is unitary, since its image is and the extension of finite adeles is injective.
    have hku : k ∈ unitarySubgroup (GL ι 𝔸ᶠ[K]) :=
      (GeneralLinearGroup.map_mem_unitarySubgroup_iff
        (IsDedekindDomain.finiteAdeleExtension_injective (𝓞 K) K (𝓞 L) L)
        (finiteAdeleExtension_star K L)).1 (by rw [hk]; exact g.property)
    exact ⟨⟨k, hku⟩, Subtype.ext ((coe_baseChange _).trans hk)⟩

/-- **Descent along a cyclic extension**: for a generator `σ` of `Gal(L/K)`, an element of `G_f(L)`
is a base change from `K` exactly when `σ` fixes it. -/
theorem finiteAdelicUnitaryGroup.mem_range_baseChange_iff_of_zpowers_eq_top
    {σ : L ≃ₐ[K] L} (hσ : Subgroup.zpowers σ = ⊤) {g : finiteAdelicUnitaryGroup L ι} :
    g ∈ (baseChange K L ι).range ↔ galoisAction K ι σ g = g := by
  refine mem_range_baseChange_iff.trans ⟨fun h ↦ h σ, fun h τ ↦ ?_⟩
  -- `galoisAction τ` is a power of `galoisAction σ` in `MulAut`, as `τ` is a power of `σ`.
  have hτ : galoisAction K ι τ ∈ Subgroup.zpowers (galoisAction K ι σ) := by
    rw [← MonoidHom.map_zpowers, hσ]
    exact Subgroup.mem_map_of_mem _ (Subgroup.mem_top τ)
  exact smul_eq_self_of_mem_zpowers hτ h

end Galois

end BaseChange

end TauCeti
