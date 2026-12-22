/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.QuotientRing
public import TauCeti.NumberTheory.ModularForms.AdelicComponentGroup
public import TauCeti.NumberTheory.ModularForms.AdelicComponentGroup.Components
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CompletedIdeal
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ResidueField
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CompletedIdeal.Units
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel.Determinant
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel.NhdsBasis

/-!
# The components of the adelic quotients for `GL₂` at principal level

For `N ≥ 1` let `K(N)` be the kernel of `GL₂(Ô) → GL₂(ℤ/N)`, as a subgroup of `GL₂(𝔸_f)`. The
components `GL₂(ℚ)^+\GL₂(𝔸_f)/K(N)` are indexed by `(ℤ/N)^×`: the bijection sends the double coset
of `g ∈ GL₂(Ô)` to `det g` modulo `N`
(`TauCeti.AdelicExamples.GL2.componentsPrincipalLevelEquiv`). For `g ∈ GL₂(Ô)` the congruence group
`Γ_{g,K(N)}` of the component is `Γ(N)`, because `K(N)` is normal in `GL₂(Ô)`
(`TauCeti.AdelicExamples.GL2.componentGroup_principalLevel`).

Every open subgroup `U` contains some `K(N)`, so it has finitely many components
(`TauCeti.AdelicExamples.GL2.finite_components`).

## Main definitions

* `TauCeti.AdelicExamples.GL2.integralAdelesToZMod N`: the reduction `Ô → ℤ/N`.
* `TauCeti.AdelicExamples.GL2.componentsPrincipalLevelEquiv N`: the bijection from the components at
  level `K(N)` to `(ℤ/N)^×`.

## Main results

* `TauCeti.AdelicExamples.GL2.card_components_principalLevel`: there are `φ(N)` components at level
  `K(N)`.
* `TauCeti.AdelicExamples.GL2.exists_mem_range_integralGL_mk_eq`: each has a representative in
  `GL₂(Ô)`.
* `TauCeti.AdelicExamples.GL2.componentGroup_principalLevel`: `Γ_{g,K(N)} = Γ(N)` for `g ∈ GL₂(Ô)`.
* `TauCeti.AdelicExamples.GL2.finite_components`: finitely many components at every open level.

## References

* J. S. Milne, *Introduction to Shimura varieties*, revision of 16 September 2017, Lemma 5.13,
  p. 57.
-/

public noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix
open scoped MatrixGroups

namespace TauCeti

namespace AdelicExamples.GL2

variable (N : ℕ) [NeZero N]

private theorem span_natCast_ne_bot : Ideal.span {(N : ℤ)} ≠ ⊥ := by
  simp [NeZero.ne N]

/-- The reduction `Ô → ℤ/N` of the integral finite adeles of `ℚ` modulo `N`. -/
def integralAdelesToZMod : integralAdeles ℤ ℚ →+* ZMod N :=
  (Int.quotientSpanNatEquivZMod N).toRingHom.comp
    (integralAdelesToQuotient ℚ (span_natCast_ne_bot N))

/-- The kernel of the reduction `Ô → ℤ/N` is `NÔ`. -/
theorem ker_integralAdelesToZMod :
    RingHom.ker (integralAdelesToZMod N) = completedIdeal ℚ (Ideal.span {(N : ℤ)}) := by
  rw [integralAdelesToZMod, ← ker_integralAdelesToQuotient (span_natCast_ne_bot N)]
  exact RingHom.ker_equiv_comp (integralAdelesToQuotient ℚ (span_natCast_ne_bot N))
    (Int.quotientSpanNatEquivZMod N)

/-- The reduction `Ôˣ → (ℤ/N)ˣ` is surjective. -/
theorem units_map_integralAdelesToZMod_surjective :
    Function.Surjective (Units.map (integralAdelesToZMod N : integralAdeles ℤ ℚ →* ZMod N)) := by
  intro u
  obtain ⟨ε, hε⟩ := units_map_integralAdelesToQuotient_surjective ℚ (span_natCast_ne_bot N)
    (Units.map (Int.quotientSpanNatEquivZMod N).symm.toMonoidHom u)
  refine ⟨ε, Units.ext ?_⟩
  have h := congrArg Units.val hε
  simp only [Units.coe_map, MonoidHom.coe_ofClass] at h ⊢
  rw [integralAdelesToZMod, RingHom.comp_apply, h]
  exact (Int.quotientSpanNatEquivZMod N).apply_symm_apply _

/-- The inclusion `Ôˣ → 𝔸_f^×`. -/
private def unitsVal : (integralAdeles ℤ ℚ)ˣ →* (FiniteAdeleRing ℤ ℚ)ˣ :=
  Units.map ((integralAdeles ℤ ℚ).val.toRingHom : integralAdeles ℤ ℚ →* FiniteAdeleRing ℤ ℚ)

/-- An element of `Ôˣ` lies in `ℚ_{>0} det K(N)` exactly when it is `1` modulo `N`. -/
private theorem unitsVal_mem_iff {ε : (integralAdeles ℤ ℚ)ˣ} :
    unitsVal ε ∈ ideleRatPos ⊔
        (principalLevel ℚ (Fin 2) (Ideal.span {(N : ℤ)})).map GeneralLinearGroup.det ↔
      Units.map (integralAdelesToZMod N : integralAdeles ℤ ℚ →* ZMod N) ε = 1 := by
  have hker (δ : (integralAdeles ℤ ℚ)ˣ) :
      Units.map (Ideal.Quotient.mk (completedIdeal ℚ (Ideal.span {(N : ℤ)})) :
        integralAdeles ℤ ℚ →*
          integralAdeles ℤ ℚ ⧸ completedIdeal ℚ (Ideal.span {(N : ℤ)})) δ = 1 ↔
      Units.map (integralAdelesToZMod N : integralAdeles ℤ ℚ →* ZMod N) δ = 1 := by
    rw [Units.ext_iff, Units.ext_iff]
    simp only [Units.coe_map, MonoidHom.coe_ofClass, Units.val_one]
    rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk _), ← map_sub, Ideal.Quotient.eq_zero_iff_mem,
      ← ker_integralAdelesToZMod, RingHom.mem_ker, map_sub, map_one, sub_eq_zero]
  have hinj : Function.Injective unitsVal := Units.map_injective Subtype.val_injective
  rw [map_det_principalLevel]
  constructor
  · intro h
    obtain ⟨_, hq', _, ⟨δ, hδ, rfl⟩, hqδ⟩ := Subgroup.mem_sup.1 h
    obtain ⟨q, hq, rfl⟩ := mem_ideleRatPos_iff.1 hq'
    -- The positive rational factor is an everywhere-integral unit, so it is `1`.
    have hq1 : q = 1 := by
      refine eq_one_of_pos_of_mem_integralUnits hq ?_
      rw [← range_units_map_val_eq_integralUnits, eq_mul_inv_of_mul_eq hqδ]
      exact ⟨ε * δ⁻¹, by rw [map_mul, map_inv]; rfl⟩
    rw [hq1, map_one, one_mul] at hqδ
    rw [← hinj hqδ]
    exact (hker δ).1 hδ
  · exact fun h ↦ Subgroup.mem_sup_right ⟨ε, (hker ε).2 h, rfl⟩

/-- The map `Ôˣ → 𝔸_f^×/ℚ_{>0} det K(N)`. -/
private def unitsToComponents : (integralAdeles ℤ ℚ)ˣ →* (FiniteAdeleRing ℤ ℚ)ˣ ⧸ (ideleRatPos ⊔
    (principalLevel ℚ (Fin 2) (Ideal.span {(N : ℤ)})).map GeneralLinearGroup.det) :=
  (QuotientGroup.mk' _).comp unitsVal

omit [NeZero N] in
private theorem unitsToComponents_surjective : Function.Surjective (unitsToComponents N) := by
  rintro ⟨x⟩
  obtain ⟨y, hy, z, hz, rfl⟩ :=
    Subgroup.mem_sup.1 (ideleRatPos_sup_integralUnits ▸ Subgroup.mem_top x)
  rw [← range_units_map_val_eq_integralUnits] at hz
  obtain ⟨ε, rfl⟩ := hz
  refine ⟨ε, QuotientGroup.eq.2 ?_⟩
  rw [mul_comm y]
  exact (inv_mul_cancel_left (unitsVal ε) y).symm ▸ Subgroup.mem_sup_left hy

private theorem ker_unitsToComponents : (unitsToComponents N).ker =
    (Units.map (integralAdelesToZMod N : integralAdeles ℤ ℚ →* ZMod N)).ker := by
  ext ε
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker, ← unitsVal_mem_iff]
  exact QuotientGroup.eq_one_iff _

/-- **The components at principal level `N` are indexed by `(ℤ/N)^×`.** The bijection sends the
double coset of `g` to `ε` modulo `N` when `det g = ε ∈ Ôˣ`; see
`componentsPrincipalLevelEquiv_mk`. -/
def componentsPrincipalLevelEquiv :
    Components (principalLevel ℚ (Fin 2) (Ideal.span {(N : ℤ)})) ≃ (ZMod N)ˣ :=
  (componentsEquiv (isOpen_principalLevel ℚ (Fin 2) (span_natCast_ne_bot N))).trans <|
    ((QuotientGroup.quotientKerEquivOfSurjective _ (unitsToComponents_surjective N)).symm.trans <|
      (QuotientGroup.quotientMulEquivOfEq (ker_unitsToComponents N)).trans <|
        QuotientGroup.quotientKerEquivOfSurjective _
          (units_map_integralAdelesToZMod_surjective N)).toEquiv

/-- If `det g` is the image of `ε ∈ Ôˣ`, then the component of `g` at principal level `N` is indexed
by the class of `ε` modulo `N`. -/
theorem componentsPrincipalLevelEquiv_mk {g : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)}
    {ε : (integralAdeles ℤ ℚ)ˣ}
    (h : GeneralLinearGroup.det g =
      Units.map ((integralAdeles ℤ ℚ).val.toRingHom : integralAdeles ℤ ℚ →* _) ε) :
    componentsPrincipalLevelEquiv N (DoubleCoset.mk ratPos _ g) =
      Units.map (integralAdelesToZMod N : integralAdeles ℤ ℚ →* ZMod N) ε := by
  have h1 : (QuotientGroup.quotientKerEquivOfSurjective _ (unitsToComponents_surjective N)).symm
      (GeneralLinearGroup.det g : _ ⧸ _) = QuotientGroup.mk ε := by
    rw [MulEquiv.symm_apply_eq, h]
    rfl
  rw [componentsPrincipalLevelEquiv, Equiv.trans_apply, componentsEquiv_mk]
  exact congrArg (fun x ↦ QuotientGroup.quotientKerEquivOfSurjective _
    (units_map_integralAdelesToZMod_surjective N)
      (QuotientGroup.quotientMulEquivOfEq (ker_unitsToComponents N) x)) h1

/-- Every component at principal level `N` has a representative in `GL₂(Ô)`. -/
theorem exists_mem_range_integralGL_mk_eq
    (c : Components (principalLevel ℚ (Fin 2) (Ideal.span {(N : ℤ)}))) :
    ∃ g ∈ (integralGL ℚ (Fin 2) (R := ℤ)).range, DoubleCoset.mk ratPos _ g = c := by
  obtain ⟨ε, hε⟩ := units_map_integralAdelesToZMod_surjective N (componentsPrincipalLevelEquiv N c)
  obtain ⟨k, rfl⟩ := GeneralLinearGroup.det_surjective (n := Fin 2) ε
  refine ⟨_, ⟨k, rfl⟩, (componentsPrincipalLevelEquiv N).injective ?_⟩
  rw [← hε]
  refine componentsPrincipalLevelEquiv_mk N ?_
  rw [integralGL_def]
  exact GeneralLinearGroup.map_det _ _

/-- There are `φ(N)` components at principal level `N`. -/
theorem card_components_principalLevel :
    Nat.card (Components (principalLevel ℚ (Fin 2) (Ideal.span {(N : ℤ)}))) = N.totient := by
  rw [Nat.card_congr (componentsPrincipalLevelEquiv N), Nat.card_eq_fintype_card,
    ZMod.card_units_eq_totient]

/-- **There are finitely many components** at every open level `U`. -/
theorem finite_components {U : Subgroup (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))}
    (hU : IsOpen (U : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ)))) : Finite (Components U) := by
  obtain ⟨M, hM, hMU⟩ :=
    (hasBasis_nhds_one_map_ker_integralGL_natCast (R := ℤ) ℚ (Fin 2)).mem_iff.1
      (hU.mem_nhds U.one_mem)
  have : NeZero M := ⟨hM⟩
  have hMU' : principalLevel ℚ (Fin 2) (Ideal.span {(M : ℤ)}) ≤ U := by
    rw [principalLevel_eq_map_ker]
    exact hMU
  have : Finite (Components (principalLevel ℚ (Fin 2) (Ideal.span {(M : ℤ)}))) :=
    .of_equiv _ (componentsPrincipalLevelEquiv M).symm
  let f : Components (principalLevel ℚ (Fin 2) (Ideal.span {(M : ℤ)})) → Components U :=
    Quotient.lift (DoubleCoset.mk ratPos U) fun g h hgh ↦ by
      obtain ⟨q, hq, u, hu, rfl⟩ := DoubleCoset.rel_iff.1 hgh
      exact DoubleCoset.eq.2 ⟨q, hq, u, hMU' hu, rfl⟩
  refine Finite.of_surjective f ?_
  rintro ⟨g⟩
  exact ⟨DoubleCoset.mk ratPos _ g, rfl⟩

/-- **The congruence groups at principal level are `Γ(N)`.** For `g ∈ GL₂(Ô)`, the group
`Γ_{g,K(N)}` is the image in `GL₂(ℚ)` of the principal congruence subgroup `Γ(N)` of `SL₂(ℤ)`. -/
theorem componentGroup_principalLevel {g : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)}
    (hg : g ∈ (integralGL ℚ (Fin 2) (R := ℤ)).range) :
    componentGroup (principalLevel ℚ (Fin 2) (Ideal.span {(N : ℤ)})) g =
      (CongruenceSubgroup.Gamma N).map (SpecialLinearGroup.mapGL (n := Fin 2) (R := ℤ) ℚ) := by
  -- `K(N)` is normal in `GL₂(Ô)`, so `g` may be replaced by `1`.
  have hconj (x : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) :
      g⁻¹ * x * g ∈ principalLevel ℚ (Fin 2) (Ideal.span {(N : ℤ)}) ↔
        x ∈ principalLevel ℚ (Fin 2) (Ideal.span {(N : ℤ)}) := by
    obtain ⟨k, rfl⟩ := hg
    have (k : GL (Fin 2) (integralAdeles ℤ ℚ)) {x : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)}
        (hx : x ∈ principalLevel ℚ (Fin 2) (Ideal.span {(N : ℤ)})) :
        (integralGL ℚ (Fin 2) k)⁻¹ * x * integralGL ℚ (Fin 2) k ∈
          principalLevel ℚ (Fin 2) (Ideal.span {(N : ℤ)}) := by
      rw [principalLevel_eq_map_ker] at hx ⊢
      obtain ⟨y, hy, rfl⟩ := hx
      refine ⟨k⁻¹ * y * k, ?_, by simp⟩
      simpa using (MonoidHom.normal_ker _).conj_mem y hy k⁻¹
    refine ⟨fun h ↦ ?_, this k⟩
    simpa [mul_assoc] using this k⁻¹ h
  have h1 : componentGroup (principalLevel ℚ (Fin 2) (Ideal.span {(N : ℤ)})) g =
      componentGroup (principalLevel ℚ (Fin 2) (Ideal.span {(N : ℤ)})) 1 := by
    ext γ
    rw [mem_componentGroup_iff, mem_componentGroup_iff, hconj, inv_one, one_mul, mul_one]
  rw [h1]
  refine le_antisymm (fun γ hγ ↦ ?_) ?_
  · have hK : GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)) γ ∈
        principalLevel ℚ (Fin 2) (Ideal.span {(N : ℤ)}) := by
      simpa using (mem_componentGroup_iff.1 hγ).2
    obtain ⟨δ, rfl⟩ := mem_range_mapGL_of_det_eq_one (R := ℤ) (det_eq_one_of_mem_componentGroup
      (isCompact_principalLevel ℚ (Fin 2) _) hγ) fun i j ↦ (mem_principalLevel_iff.1 hK).1 i j
    exact ⟨δ, mapGL_mem_componentGroup_principalLevel_one_iff.1 hγ, rfl⟩
  · rintro _ ⟨δ, hδ, rfl⟩
    exact mapGL_mem_componentGroup_principalLevel_one_iff.2 hδ

end AdelicExamples.GL2

end TauCeti
