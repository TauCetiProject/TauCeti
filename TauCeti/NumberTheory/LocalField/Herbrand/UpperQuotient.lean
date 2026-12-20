/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.NumberTheory.LocalField.AlgebraicExtension.Tower
import TauCeti.NumberTheory.LocalField.FiniteExtension.IntermediateField
public import TauCeti.NumberTheory.LocalField.Herbrand.Jump
public import TauCeti.FieldTheory.Galois.Basic
import TauCeti.FieldTheory.Galois.Restriction
import TauCeti.RingTheory.DiscreteValuationRing.Herbrand.IntegralClosure
import TauCeti.RingTheory.IntegralClosure.Action.Basic

/-!
# The upper numbering in a Galois tower

Let `M/K` be a finite Galois extension of nonarchimedean local fields with group `G`, and let
`H ≤ G` be a normal subgroup, with fixed field `L = M^H`, so that restriction identifies `G / H`
with `Gal(L/K)`. The lower numbering is not compatible with this quotient, but the upper
numbering is:

`(G/H)^v = G^v H / H`  for every `v ≥ -1`.

This is Herbrand's theorem `(G/H)_{φ_{M/L}(u)} = G_u H / H` read through the transitivity
`ψ_{M/K} = ψ_{M/L} ∘ ψ_{L/K}` of the inverse Herbrand functions: both give
`φ_{M/L}(ψ_{M/K}(v)) = ψ_{L/K}(v)`. It is the reason upper numbering is the one that is
functorial in quotients, and hence the one that defines a filtration of an infinite Galois
group; and it transports the upper breaks along the prime-order quotient series in the proof of
the Hasse–Arf theorem.

The statement is given in three forms.

* For a tower `M/L/K` with `L/K` Galois, the image of `G^v` under restriction to `L` is the
  upper ramification group of `L/K` at `v`.
* For a normal subgroup `H`, define the quotient filtration `upperRamificationGroupQuotient H`
  of `G ⧸ H` as the image of `G^v` and express it as `G^v H / H`.
* For every compatible local-field structure on `M^H`, the restriction equivalence
  `IsGalois.normalAutEquivQuotient` carries this quotient filtration to the upper filtration of
  `M^H/K`.

As a consequence, every upper break of `L/K` is an upper break of `M/K`.

On the subgroup side, the upper filtration of `H = Gal(M/L)` is the trace of that of `G`, after
reindexing by `ψ_{L/K}`: `H ∩ G^v = H^{ψ_{L/K}(v)}`. The two compatibilities together describe the
upper breaks of `M/K` completely: they are the upper breaks of `L/K` together with the images under
`φ_{L/K}` of the upper breaks of `M/L`. Along a prime-degree tower of an abelian extension, this
reduces the integrality of the upper breaks to the integrality of `φ_{L/K}` at the single break of
each prime-degree step.

## Main definitions

* `Subgroup.upperRamificationGroupQuotient`: the upper ramification filtration of `G ⧸ H`.

## Main results

* `TauCeti.LocalFieldsRamification.map_restrictNormalHom_upperRamificationGroup`:
  `G^v` restricts onto `Gal(L/K)^v`.
* `TauCeti.LocalFieldsRamification.UpperJump.of_tower`: an upper break of `L/K` is an upper
  break of `M/K`.
* `TauCeti.LocalFieldsRamification.comap_restrictScalarsHom_upperRamificationGroup`:
  `H ∩ G^v = H^{ψ_{L/K}(v)}`.
* `upperRamificationGroup_inverseHerbrand_eq_bot_of_upperRamificationGroup_eq_bot`: in a
  compositum of finite Galois subextensions, an upper cutoff of one gives a relative upper cutoff
  over the other at the inverse Herbrand depth.
* `upperRamificationGroup_psiNat_eq_bot_of_upperRamificationGroup_eq_bot`: the integral cutoff
  specialization.
* `TauCeti.LocalFieldsRamification.upperRamificationGroup_eq_top_tower_bot` and
  `TauCeti.LocalFieldsRamification.upperRamificationGroup_eq_top_tower_top`: if `G^v = G`, the
  upper ramification groups of `L/K` and of `M/L` at `v` are the whole Galois groups.
* `TauCeti.LocalFieldsRamification.upperJump_iff_upperJump_or_upperJump_inverseHerbrand`: `v` is an
  upper break of `M/K` exactly when it is one of `L/K` or `ψ_{L/K}(v)` is one of `M/L`.
* `Subgroup.upperRamificationGroup_fixedField`: the quotient filtration maps to `Gal(M^H/K)^v`
  under `G ⧸ H ≃* Gal(M^H/K)`.
* `Subgroup.upperRamificationGroup_quotient`: the defined quotient filtration equals `G^v H / H`.
* `Subgroup.upperRamificationGroupQuotient_antitone`: the quotient filtration is decreasing.

The quotient API takes the normal subgroup `H` as its first explicit argument, so it lives in
Mathlib's `Subgroup` namespace and is available as `H.upperRamificationGroupQuotient v`.

## References

* [J.-P. Serre, *Corps Locaux*][serre1968], Chapter IV, §3, Propositions 14 and 15, and
  Chapter V, §7.
-/

public section
noncomputable section

open IntermediateField ValuativeRel

namespace TauCeti.LocalFieldsRamification

section Tower

variable (K L M : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Field M] [ValuativeRel M] [TopologicalSpace M]
  [IsNonarchimedeanLocalField M]
  [Algebra K L] [ValuativeExtension K L] [Module.Finite K L]
  [Algebra L M] [ValuativeExtension L M] [Module.Finite L M]
  [Algebra K M] [ValuativeExtension K M]
  [IsScalarTower K L M] [IsGalois K L] [IsGalois K M]

omit [ValuativeExtension L M] in
/-- **Herbrand's theorem in the upper numbering.** For a tower `M/L/K` of Galois extensions, the
image of the upper ramification group `G^v` of `M/K` under restriction to `L` is the upper
ramification group of `L/K` at the same index: `(G/H)^v = G^v H / H` for `H = Gal(M/L)`. -/
@[simp]
theorem map_restrictNormalHom_upperRamificationGroup (v : RamificationIndexDomain) :
    haveI : Module.Finite K M := Module.Finite.trans L M
    (upperRamificationGroup K M v).map (AlgEquiv.restrictNormalHom L) =
      upperRamificationGroup K L v := by
  have : Module.Finite K M := Module.Finite.trans L M
  let _ := IsScalarTower.to₁₃₄ 𝒪[K] K L M
  simp only [upperRamificationGroup_eq_isLocalRing_upperRamificationGroup_integralClosure K K M,
    upperRamificationGroup_eq_isLocalRing_upperRamificationGroup_integralClosure K K L]
  exact TauCeti.IsLocalRing.map_restrictNormalHom_upperRamificationGroup_integralClosure 𝒪[K] L v

/-- **The upper numbering of a normal subgroup.** For a tower `M/L/K` of Galois extensions, the
upper filtration of `H = Gal(M/L)` is the trace of that of `G = Gal(M/K)`, reindexed by the
inverse Herbrand function of `L/K`: `H ∩ G^v = H^{ψ_{L/K}(v)}`. -/
@[simp]
theorem comap_restrictScalarsHom_upperRamificationGroup (v : RamificationIndexDomain) :
    haveI : Module.Finite K M := Module.Finite.trans L M
    haveI := IsGalois.tower_top_of_isGalois K L M
    (upperRamificationGroup K M v).comap (AlgEquiv.restrictScalarsHom (S := L) K) =
      upperRamificationGroup L M (inverseHerbrand K L v) := by
  have : Module.Finite K M := Module.Finite.trans L M
  have := IsGalois.tower_top_of_isGalois K L M
  let _ := IsScalarTower.to₁₃₄ 𝒪[K] K L M
  simp only [upperRamificationGroup_eq_isLocalRing_upperRamificationGroup_integralClosure K K M,
    upperRamificationGroup_eq_isLocalRing_upperRamificationGroup_integralClosure K L M,
    coe_inverseHerbrand_eq_inverseHerbrandFun_integralClosure K K L]
  exact TauCeti.IsLocalRing.comap_restrictScalarsHom_upperRamificationGroup_integralClosure
    𝒪[K] L v

/-- The image of `Gal(M/L)^{ψ_{L/K}(v)}` in `Gal(M/K)` is the trace `H ∩ G^v` of the upper
filtration of `M/K` on the image `H` of `Gal(M/L)`. -/
theorem map_restrictScalarsHom_upperRamificationGroup (v : RamificationIndexDomain) :
    haveI : Module.Finite K M := Module.Finite.trans L M
    haveI := IsGalois.tower_top_of_isGalois K L M
    (upperRamificationGroup L M (inverseHerbrand K L v)).map
        (AlgEquiv.restrictScalarsHom (S := L) K) =
      (AlgEquiv.restrictScalarsHom (S := L) K).range ⊓ upperRamificationGroup K M v := by
  rw [← comap_restrictScalarsHom_upperRamificationGroup K L M, Subgroup.map_comap_eq]

omit [ValuativeExtension L M] in
/-- If the upper ramification group `G^v` of `M/K` is the whole Galois group, so is that of `L/K`
at the same index: `Gal(L/K)^v` is the image of `G^v`. -/
theorem upperRamificationGroup_eq_top_tower_bot {v : RamificationIndexDomain}
    (hv : haveI : Module.Finite K M := Module.Finite.trans L M
      upperRamificationGroup K M v = ⊤) :
    upperRamificationGroup K L v = ⊤ := by
  have : Module.Finite K M := Module.Finite.trans L M
  rw [← map_restrictNormalHom_upperRamificationGroup K L M, hv,
    Subgroup.map_top_of_surjective _ (AlgEquiv.restrictNormalHom_surjective M)]

/-- If the upper ramification group `G^v` of `M/K` is the whole Galois group, so is that of `M/L`
at the same index: `Gal(M/L)^{ψ_{L/K}(v)}` is the trace of `G^v`, and `ψ_{L/K}(v) = v` because
`Gal(L/K)^v` is the whole group. -/
theorem upperRamificationGroup_eq_top_tower_top {v : RamificationIndexDomain}
    (hv : haveI : Module.Finite K M := Module.Finite.trans L M
      upperRamificationGroup K M v = ⊤) :
    haveI := IsGalois.tower_top_of_isGalois K L M
    upperRamificationGroup L M v = ⊤ := by
  have : Module.Finite K M := Module.Finite.trans L M
  have := IsGalois.tower_top_of_isGalois K L M
  have h := comap_restrictScalarsHom_upperRamificationGroup K L M v
  rwa [hv, Subgroup.comap_top, inverseHerbrand_eq_self_of_upperRamificationGroup_eq_top K L
    (upperRamificationGroup_eq_top_tower_bot K L M hv), eq_comm] at h

/-- **Upper breaks in a tower.** For a tower `M/L/K` of Galois extensions, `v` is an upper break of
`M/K` exactly when it is an upper break of `L/K` or `ψ_{L/K}(v)` is an upper break of `M/L`. Thus
the upper breaks of `M/K` are those of `L/K` together with the images under `φ_{L/K}` of those of
`M/L`. -/
theorem upperJump_iff_upperJump_or_upperJump_inverseHerbrand (v : RamificationIndexDomain) :
    haveI : Module.Finite K M := Module.Finite.trans L M
    haveI := IsGalois.tower_top_of_isGalois K L M
    UpperJump K M v ↔ UpperJump K L v ∨ UpperJump L M (inverseHerbrand K L v) := by
  have : Module.Finite K M := Module.Finite.trans L M
  have := IsGalois.tower_top_of_isGalois K L M
  let _ := IsScalarTower.to₁₃₄ 𝒪[K] K L M
  simp only [upperJump_iff_isLocalRingUpperJump_integralClosure K K M,
    upperJump_iff_isLocalRingUpperJump_integralClosure K K L,
    upperJump_iff_isLocalRingUpperJump_integralClosure K L M,
    coe_inverseHerbrand_eq_inverseHerbrandFun_integralClosure K K L]
  exact TauCeti.IsLocalRing.upperJump_integralClosure_tower_iff 𝒪[K] L v

variable {K L M} in
omit [ValuativeExtension L M] in
/-- In a tower `M/L/K` of Galois extensions, every upper break of `L/K` is an upper break of
`M/K`. The valuative relation of `M` over `L` is not assumed: it is the unique one extending that
of `K`. -/
theorem UpperJump.of_tower {v : RamificationIndexDomain} (h : UpperJump K L v) :
    haveI : Module.Finite K M := Module.Finite.trans L M
    UpperJump K M v := by
  have : Module.Finite K M := Module.Finite.trans L M
  have := IsGalois.tower_top_of_isGalois K L M
  have : ValuativeExtension L M := by
    have h := algebraicExtension_valuativeExtension_tower K L M
    rw [algebraicExtensionValuativeRel_eq K M] at h
    exact h
  exact (upperJump_iff_upperJump_or_upperJump_inverseHerbrand K L M v).2 (Or.inl h)

end Tower

section Compositum

variable (K L M N : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Field M] [ValuativeRel M] [TopologicalSpace M]
  [IsNonarchimedeanLocalField M] [Field N] [ValuativeRel N] [TopologicalSpace N]
  [IsNonarchimedeanLocalField N]
  [Algebra K L] [ValuativeExtension K L] [Module.Finite K L]
  [Algebra L M] [ValuativeExtension L M]
  [Algebra K M] [IsScalarTower K L M]
  [Algebra K N] [ValuativeExtension K N] [Module.Finite K N]
  [Algebra N M] [IsScalarTower K N M]
  [IsGalois K L] [IsGalois K N]

/-- If the two subextensions generate the compositum, an upper ramification cutoff
of the second subextension at any ramification depth gives a relative upper cutoff over the
first at the corresponding inverse Herbrand depth. -/
theorem upperRamificationGroup_inverseHerbrand_eq_bot_of_upperRamificationGroup_eq_bot
    (hsup : (IsScalarTower.toAlgHom K L M).fieldRange ⊔
      (IsScalarTower.toAlgHom K N M).fieldRange = ⊤)
    (v : RamificationIndexDomain) (hN : upperRamificationGroup K N v = ⊥) :
    haveI : Module.Finite L M := TauCeti.finite_of_valuativeExtension L M
    haveI : Module.Finite K M := Module.Finite.trans L M
    haveI : IsGalois K M := IsGalois.of_fieldRange_sup_fieldRange_eq_top
      (IsScalarTower.toAlgHom K L M)
      (IsScalarTower.toAlgHom K N M) hsup
    haveI := IsGalois.tower_top_of_isGalois K L M
    upperRamificationGroup L M (inverseHerbrand K L v) = ⊥ := by
  haveI : Module.Finite L M := TauCeti.finite_of_valuativeExtension L M
  have : Module.Finite K M := Module.Finite.trans L M
  have : IsGalois K M := IsGalois.of_fieldRange_sup_fieldRange_eq_top (IsScalarTower.toAlgHom K L M)
    (IsScalarTower.toAlgHom K N M) hsup
  have : Module.Finite N M := Module.Finite.of_restrictScalars_finite K N M
  have : ValuativeExtension K M := ValuativeExtension.trans K L M
  have := IsGalois.tower_top_of_isGalois K L M
  rw [← comap_restrictScalarsHom_upperRamificationGroup K L M]
  apply eq_bot_iff.mpr
  intro τ hτ
  let γ := (AlgEquiv.restrictScalarsHom (S := L) K) τ
  have hNfix : γ ∈ (IsScalarTower.toAlgHom K N M).fieldRange.fixingSubgroup := by
    rw [← AlgEquiv.ker_restrictNormalHom N]
    have hmap : (upperRamificationGroup K M v).map (AlgEquiv.restrictNormalHom N) = ⊥ := by
      rw [map_restrictNormalHom_upperRamificationGroup K N M, hN]
    exact ((upperRamificationGroup K M v).map_eq_bot_iff.mp hmap) hτ
  have hLfix : γ ∈ (IsScalarTower.toAlgHom K L M).fieldRange.fixingSubgroup := by
    rw [← TauCeti.embeddingSubgroup_def,
      ← TauCeti.range_restrictScalarsHom_eq_embeddingSubgroup]
    exact ⟨τ, rfl⟩
  have hfix : γ ∈ ((IsScalarTower.toAlgHom K L M).fieldRange ⊔
      (IsScalarTower.toAlgHom K N M).fieldRange).fixingSubgroup := by
    rw [IntermediateField.fixingSubgroup_sup]
    exact ⟨hLfix, hNfix⟩
  rw [hsup, IntermediateField.fixingSubgroup_top] at hfix
  apply Subgroup.mem_bot.mpr
  apply AlgEquiv.restrictScalarsHom_injective K
  rw [map_one]
  exact Subgroup.mem_bot.mp hfix

/-- The integral specialization of the compositum upper cutoff, expressed using `psiNat`. -/
theorem upperRamificationGroup_psiNat_eq_bot_of_upperRamificationGroup_eq_bot
    (hsup : (IsScalarTower.toAlgHom K L M).fieldRange ⊔
      (IsScalarTower.toAlgHom K N M).fieldRange = ⊤)
    (n : ℕ)
    (hN : upperRamificationGroup K N ⟨n, Nat.cast_mem_ramificationIndexDomain n⟩ = ⊥) :
    haveI : Module.Finite L M := TauCeti.finite_of_valuativeExtension L M
    haveI : Module.Finite K M := Module.Finite.trans L M
    haveI : IsGalois K M := IsGalois.of_fieldRange_sup_fieldRange_eq_top
      (IsScalarTower.toAlgHom K L M)
      (IsScalarTower.toAlgHom K N M) hsup
    haveI := IsGalois.tower_top_of_isGalois K L M
    upperRamificationGroup L M ⟨psiNat K L n,
      Nat.cast_mem_ramificationIndexDomain (psiNat K L n)⟩ = ⊥ := by
  haveI : Module.Finite L M := TauCeti.finite_of_valuativeExtension L M
  have : Module.Finite K M := Module.Finite.trans L M
  have : IsGalois K M := IsGalois.of_fieldRange_sup_fieldRange_eq_top (IsScalarTower.toAlgHom K L M)
    (IsScalarTower.toAlgHom K N M) hsup
  have := IsGalois.tower_top_of_isGalois K L M
  let v : RamificationIndexDomain := ⟨n, Nat.cast_mem_ramificationIndexDomain n⟩
  have hv : inverseHerbrand K L v =
      ⟨psiNat K L n, Nat.cast_mem_ramificationIndexDomain (psiNat K L n)⟩ :=
    Subtype.ext (coe_psiNat K L n).symm
  rw [← hv]
  exact upperRamificationGroup_inverseHerbrand_eq_bot_of_upperRamificationGroup_eq_bot
    K L M N hsup v hN

end Compositum

end TauCeti.LocalFieldsRamification

namespace Subgroup

open TauCeti.LocalFieldsRamification

section Quotient

variable {K M : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field M] [ValuativeRel M] [TopologicalSpace M]
  [IsNonarchimedeanLocalField M] [Algebra K M] [ValuativeExtension K M] [IsGalois K M]
  (H : Subgroup (M ≃ₐ[K] M)) [H.Normal]

/-- The **upper ramification filtration of the quotient** `G ⧸ H`, for a normal subgroup `H` of
`G = Gal(M/K)`: the image of `G^v` under the quotient map `G → G ⧸ H`. -/
def upperRamificationGroupQuotient (v : RamificationIndexDomain) :
    Subgroup ((M ≃ₐ[K] M) ⧸ H) :=
  haveI : Module.Finite K M := TauCeti.finite_of_valuativeExtension K M
  (upperRamificationGroup K M v).map (QuotientGroup.mk' H)

/-- For a normal subgroup `H` of `G = Gal(M/K)`, the defined quotient filtration is
`G^v H / H`. -/
theorem upperRamificationGroup_quotient [Module.Finite K M] (v : RamificationIndexDomain) :
    upperRamificationGroupQuotient H v =
      (upperRamificationGroup K M v ⊔ H).map (QuotientGroup.mk' H) := by
  simp [upperRamificationGroupQuotient, Subgroup.map_sup]

/-- A representative belongs to the quotient upper ramification group exactly when it belongs
to `G^v H`. -/
@[simp]
theorem mem_upperRamificationGroupQuotient_mk_iff [Module.Finite K M]
    (v : RamificationIndexDomain) (σ : M ≃ₐ[K] M) :
    (σ : (M ≃ₐ[K] M) ⧸ H) ∈ upperRamificationGroupQuotient H v ↔
      σ ∈ upperRamificationGroup K M v ⊔ H := by
  rw [← QuotientGroup.mk'_apply H σ]
  rw [← mem_comap, upperRamificationGroupQuotient, QuotientGroup.comap_map_mk', sup_comm]

/-- The upper ramification filtration on a quotient is decreasing. -/
theorem upperRamificationGroupQuotient_antitone :
    Antitone (upperRamificationGroupQuotient H) := by
  have : Module.Finite K M := TauCeti.finite_of_valuativeExtension K M
  exact fun _ _ hvw ↦ Subgroup.map_mono (upperRamificationGroup_antitone K M hvw)

/-- Each upper ramification group in the quotient is normal. -/
instance instNormalUpperRamificationGroupQuotient (v : RamificationIndexDomain) :
    (upperRamificationGroupQuotient H v).Normal := by
  have : Module.Finite K M := TauCeti.finite_of_valuativeExtension K M
  exact Subgroup.Normal.map inferInstance (QuotientGroup.mk' H) (QuotientGroup.mk'_surjective H)

/-- **The upper numbering of a quotient, field-theoretically.** For a normal subgroup `H` of
`G = Gal(M/K)` and any local-field structure on the fixed field `M^H` compatible with `K`, the
restriction isomorphism `G ⧸ H ≃* Gal(M^H/K)` maps the quotient upper ramification group at `v`
onto the upper ramification group of `M^H/K`. -/
@[simp]
theorem upperRamificationGroup_fixedField [Module.Finite K M]
    [ValuativeRel (fixedField H)] [TopologicalSpace (fixedField H)]
    [IsNonarchimedeanLocalField (fixedField H)] [ValuativeExtension K (fixedField H)]
    (v : RamificationIndexDomain) :
    (upperRamificationGroupQuotient H v).map
        (IsGalois.normalAutEquivQuotient H) =
      upperRamificationGroup K (fixedField H) v := by
  have : ValuativeExtension (fixedField H) M :=
    _root_.IntermediateField.valuativeExtension_of_isNonarchimedeanLocalField (fixedField H)
  -- Under `G ⧸ H ≃* Gal(M^H/K)`, the class of `σ` is the restriction of `σ` to `M^H`.
  have hcomp : (IsGalois.normalAutEquivQuotient H : _ →* _).comp (QuotientGroup.mk' H) =
      AlgEquiv.restrictNormalHom (fixedField H) :=
    MonoidHom.ext (IsGalois.normalAutEquivQuotient_apply H)
  rw [upperRamificationGroupQuotient, Subgroup.map_map, hcomp,
    map_restrictNormalHom_upperRamificationGroup K (fixedField H) M]

end Quotient

end Subgroup
