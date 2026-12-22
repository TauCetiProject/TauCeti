/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.Glauberman.CompositionSeries
import TauCeti.GroupTheory.GroupAction.Stabilizer.Normalizer
import TauCeti.GroupTheory.QuotientGroup.Subquotient
import TauCeti.RepresentationTheory.CharacterTable.Glauberman.Cyclic.ModPrime
import TauCeti.RepresentationTheory.CharacterTable.Glauberman.PGroup
import TauCeti.RepresentationTheory.CharacterTable.ModPrime
import TauCeti.RingTheory.IntegralClosure.ModPrime

/-!
# Steps of Glauberman's composition-series construction

Let `S` act on a finite group `Γ`, and let `U ≤ T` be subgroups of `S` with `U` normal in `T`, `T`
finite of order coprime to `|Γ|` and `T ⧸ U` cyclic. The step `TauCeti.glaubermanStep U T` of
Glauberman's construction takes irreducible characters of `C_Γ(T)` to irreducible characters of
`C_Γ(U)`. This file describes its image, its equivariance and the composite of two steps.

## Main results

* `TauCeti.glaubermanStep_comp_smul`: a step commutes with elements of `S` normalizing `U` and `T`.
* `TauCeti.glaubermanStep_smul_of_mem`: a step from `T` takes values in the `T`-invariant functions.
* `TauCeti.exists_glaubermanStep_eq`: every `T`-invariant irreducible character of `C_Γ(U)` is
  the step of an irreducible character of `C_Γ(T)`.
* `TauCeti.glaubermanStep_apply_of_fixedPoints_le`: a step is the identity on `C_Γ(T)` when
  `C_Γ(U) = C_Γ(T)`.
* `TauCeti.exists_glaubermanStep_glaubermanStep_eq`: for `V ≤ U ≤ T` with cyclic factors, every
  `T`-invariant irreducible character of `C_Γ(V)` is the step from `U` of the step from `T` of an
  irreducible character of `C_Γ(T)`.
* `TauCeti.glaubermanStep_glaubermanStep`: for `V ≤ U ≤ T` with `T ⧸ V` cyclic and `|T : U|` a
  power of a prime, the steps from `T` to `U` and from `U` to `V` compose to the step from `T` to
  `V`.

## References

* G. Glauberman, *Correspondences of characters for relatively prime operator groups*,
  Canad. J. Math. 20 (1968), 1465–1488, Lemma 4, p. 1476, Lemma 5, p. 1477, and Theorem 4 (b),
  p. 1478.
-/

public section

open Subgroup

namespace TauCeti

variable {k Γ S : Type*} [Field k] [Group Γ] [Group S] [MulDistribMulAction S Γ]

/-- A step depends only on the restriction of the function to `C_Γ(T)`. -/
theorem glaubermanStep_congr {U T : Subgroup S} [(U.subgroupOf T).Normal] {μ ν : Γ → k}
    (h : Set.EqOn μ ν (FixedPoints.subgroup T Γ)) :
    glaubermanStep U T μ = glaubermanStep U T ν := by
  funext x
  by_cases hx : x ∈ FixedPoints.subgroup (U.subgroupOf T) Γ
  · rw [glaubermanStep_apply_coe U T μ ⟨x, hx⟩, glaubermanStep_apply_coe U T ν ⟨x, hx⟩]
    congr 1
    funext t
    exact h (FixedPoints.mem_subgroup_quotient_iff.1 t.property)
  · rw [glaubermanStep_apply_of_notMem U T μ hx, glaubermanStep_apply_of_notMem U T ν hx]

/-- The automorphism of `C_Γ(U)`, viewed through `U ≤ T`, given by an element normalizing `U`. -/
private def smulFixedPointsEquiv {U T : Subgroup S} (hUT : U ≤ T) {b : S} (hb : b ∈ normalizer U) :
    FixedPoints.subgroup (U.subgroupOf T) Γ ≃* FixedPoints.subgroup (U.subgroupOf T) Γ :=
  ((MulDistribMulAction.toMulEquiv Γ b).subgroupMap _).trans <| MulEquiv.subgroupCongr <| by
    have hmem (x : Γ) : b • x ∈ FixedPoints.subgroup (U.subgroupOf T) Γ ↔
        x ∈ FixedPoints.subgroup (U.subgroupOf T) Γ := by
      rw [FixedPoints.subgroup_subgroupOf hUT]
      exact MulAction.mem_stabilizer_set.1 (normalizer_le_stabilizer_fixedPoints U Γ hb) x
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (hmem y).2 hy
    · exact fun hx ↦ ⟨b⁻¹ • x, (hmem _).1 (by simpa using hx), smul_inv_smul b x⟩

private theorem coe_smulFixedPointsEquiv {U T : Subgroup S} (hUT : U ≤ T) {b : S}
    (hb : b ∈ normalizer U) (x : FixedPoints.subgroup (U.subgroupOf T) Γ) :
    (smulFixedPointsEquiv hUT hb x : Γ) = b • (x : Γ) := rfl

/-- Twisting a function by an element normalizing `U` preserves irreducibility on `C_Γ(U)`. -/
private theorem comp_smul_mem_irreducibleCharacters {U : Subgroup S} {b : S}
    (hb : b ∈ normalizer U) {μ : Γ → k} (hμ : (fun x : FixedPoints.subgroup U Γ ↦ μ x) ∈
      irreducibleCharacters k (FixedPoints.subgroup U Γ)) :
    (fun x : FixedPoints.subgroup U Γ ↦ μ (b • (x : Γ))) ∈
      irreducibleCharacters k (FixedPoints.subgroup U Γ) := by
  have h := FixedPoints.subgroup_subgroupOf (α := Γ) (le_refl U)
  exact (restrict_mem_irreducibleCharacters_congr (f := fun x ↦ μ (b • x)) h).1 <|
    (smulFixedPointsEquiv le_rfl hb).comp_mem_irreducibleCharacters_iff.2 <|
      (restrict_mem_irreducibleCharacters_congr h).2 hμ

variable [IsAlgClosed k] [CharZero k] [Finite Γ] {V U T : Subgroup S} [Finite T]
  [(U.subgroupOf T).Normal]

section Cyclic

variable [IsCyclic (T ⧸ U.subgroupOf T)]

/-- **Steps are equivariant** (Glauberman 1968, Lemma 4, p. 1476): an element `b` of `S`
normalizing `U` and `T` commutes with the step from `T` to `U`. -/
theorem glaubermanStep_comp_smul (hUT : U ≤ T) (hcop : (Nat.card Γ).Coprime (Nat.card T))
    {μ : Γ → k} (hμ : (fun x : FixedPoints.subgroup T Γ ↦ μ x) ∈
      irreducibleCharacters k (FixedPoints.subgroup T Γ))
    {b : S} (hbU : b ∈ normalizer U) (hbT : b ∈ normalizer T) :
    glaubermanStep U T (fun x ↦ μ (b • x)) = fun x ↦ glaubermanStep U T μ (b • x) := by
  -- `b` acts on `C_Γ(U)` by `f`, and on `T ⧸ U` by conjugation.
  have hmem (x : Γ) : b • x ∈ FixedPoints.subgroup (U.subgroupOf T) Γ ↔
      x ∈ FixedPoints.subgroup (U.subgroupOf T) Γ := by
    rw [FixedPoints.subgroup_subgroupOf hUT]
    exact MulAction.mem_stabilizer_set.1 (normalizer_le_stabilizer_fixedPoints U Γ hbU) x
  let f := smulFixedPointsEquiv (Γ := Γ) hUT hbU
  have hfcoe (x : FixedPoints.subgroup (U.subgroupOf T) Γ) : (f x : Γ) = b • (x : Γ) :=
    coe_smulFixedPointsEquiv hUT hbU x
  let c : T ≃* T := ((MulAut.conj b).subgroupMap T).trans
    (MulEquiv.subgroupCongr (mem_normalizer_iff_map_conj_eq.1 hbT))
  have hc (t : T) : (c t : S) = b * t * b⁻¹ := by simp [c]
  have hle : U.subgroupOf T ≤ (U.subgroupOf T).comap (c : T →* T) := fun t ht ↦
    (mem_normalizer_iff.1 hbU t).1 ht
  let φ := QuotientGroup.map (U.subgroupOf T) (U.subgroupOf T) (c : T →* T) hle
  have hφ : Function.Surjective φ := QuotientGroup.map_surjective_of_surjective _ _ _
    (QuotientGroup.mk_surjective.comp c.surjective) _
  have hf (q : T ⧸ U.subgroupOf T) (x : FixedPoints.subgroup (U.subgroupOf T) Γ) :
      f (q • x) = φ q • f x := by
    induction q using QuotientGroup.induction_on with
    | H t =>
      refine Subtype.ext ?_
      rw [QuotientGroup.map_mk, hfcoe, coe_quotient_smul_fixedPoints_subgroup,
        coe_quotient_smul_fixedPoints_subgroup, hfcoe, Subgroup.smul_def, Subgroup.smul_def,
        MonoidHom.coe_ofClass, hc, mul_smul, mul_smul, inv_smul_smul]
  have hstep := cyclicCorrespondentInv_comp_mulEquiv (β := fun t ↦
    μ (b • ((t : FixedPoints.subgroup (U.subgroupOf T) Γ) : Γ)))
    (FixedPoints.coprime_natCard_quotient hcop) hφ hf
    (Subgroup.restrict_quotientFixedPoints_mem_irreducibleCharacters U T hμ)
    fun x x' hx ↦ by rw [← hx, hfcoe]
  funext x
  by_cases hx : x ∈ FixedPoints.subgroup (U.subgroupOf T) Γ
  · rw [glaubermanStep_apply_coe U T _ ⟨x, hx⟩, hstep, Function.comp_apply,
      ← glaubermanStep_apply_coe, hfcoe]
  · rw [glaubermanStep_apply_of_notMem U T _ hx,
      glaubermanStep_apply_of_notMem U T _ ((hmem x).not.2 hx)]

/-- An invariance of the input under an element normalizing `U` and `T` passes to the step. -/
theorem glaubermanStep_smul_of_mem_normalizer (hUT : U ≤ T)
    (hcop : (Nat.card Γ).Coprime (Nat.card T)) {μ : Γ → k}
    (hμ : (fun x : FixedPoints.subgroup T Γ ↦ μ x) ∈
      irreducibleCharacters k (FixedPoints.subgroup T Γ))
    {b : S} (hbU : b ∈ normalizer U) (hbT : b ∈ normalizer T)
    (hinv : ∀ x ∈ FixedPoints.subgroup T Γ, μ (b • x) = μ x) (x : Γ) :
    glaubermanStep U T μ (b • x) = glaubermanStep U T μ x := by
  rw [← congrFun (glaubermanStep_comp_smul hUT hcop hμ hbU hbT) x, glaubermanStep_congr hinv]

/-- Conversely, invariance of the step under an element normalizing `U` and `T` implies invariance
of the input on `C_Γ(T)`. -/
theorem smul_eq_of_glaubermanStep_smul (hUT : U ≤ T)
    (hcop : (Nat.card Γ).Coprime (Nat.card T)) {μ : Γ → k}
    (hμ : (fun x : FixedPoints.subgroup T Γ ↦ μ x) ∈
      irreducibleCharacters k (FixedPoints.subgroup T Γ))
    {b : S} (hbU : b ∈ normalizer U) (hbT : b ∈ normalizer T)
    (hinv : ∀ x ∈ FixedPoints.subgroup U Γ,
      glaubermanStep U T μ (b • x) = glaubermanStep U T μ x)
    {x : Γ} (hx : x ∈ FixedPoints.subgroup T Γ) : μ (b • x) = μ x :=
  eqOn_of_eqOn_glaubermanStep (μ := fun x ↦ μ (b • x)) hUT hcop
    (comp_smul_mem_irreducibleCharacters hbT hμ) hμ
    (fun y hy ↦ by rw [glaubermanStep_comp_smul hUT hcop hμ hbU hbT]; exact hinv y hy) hx

/-- The step from `T` to `U` takes values in the `T`-invariant functions. -/
theorem glaubermanStep_smul_of_mem (hUT : U ≤ T)
    (hcop : (Nat.card Γ).Coprime (Nat.card T)) {μ : Γ → k}
    (hμ : (fun x : FixedPoints.subgroup T Γ ↦ μ x) ∈
      irreducibleCharacters k (FixedPoints.subgroup T Γ))
    {t : S} (ht : t ∈ T) (x : Γ) : glaubermanStep U T μ (t • x) = glaubermanStep U T μ x :=
  glaubermanStep_smul_of_mem_normalizer hUT hcop hμ
    ((normal_subgroupOf_iff_le_normalizer hUT).1 inferInstance ht) (le_normalizer ht)
    (fun x hx ↦ by rw [show t • x = x from (FixedPoints.mem_subgroup T Γ x).1 hx ⟨t, ht⟩]) x

/-- **The image of a step**: a function vanishing off `C_Γ(U)` whose restriction to `C_Γ(U)` is a
`T`-invariant irreducible character is the step of an irreducible character of `C_Γ(T)`. -/
theorem exists_glaubermanStep_eq (hUT : U ≤ T) (hcop : (Nat.card Γ).Coprime (Nat.card T))
    {ν : Γ → k} (hν : (fun x : FixedPoints.subgroup U Γ ↦ ν x) ∈
      irreducibleCharacters k (FixedPoints.subgroup U Γ))
    (hinv : ∀ t ∈ T, ∀ x ∈ FixedPoints.subgroup U Γ, ν (t • x) = ν x)
    (hzero : ∀ x ∉ FixedPoints.subgroup U Γ, ν x = 0) :
    ∃ μ : Γ → k, (fun x : FixedPoints.subgroup T Γ ↦ μ x) ∈
        irreducibleCharacters k (FixedPoints.subgroup T Γ) ∧
      (∀ x ∉ FixedPoints.subgroup T Γ, μ x = 0) ∧ glaubermanStep U T μ = ν := by
  have hcop' := FixedPoints.coprime_natCard_quotient (H := U.subgroupOf T) hcop
  have heq := FixedPoints.subgroup_subgroupOf (α := Γ) hUT
  let χ : FixedPoints.subgroup (U.subgroupOf T) Γ → k := fun x ↦ ν x
  have hχ : χ ∈ invariantIrreducibleCharacters k (T ⧸ U.subgroupOf T)
      (FixedPoints.subgroup (U.subgroupOf T) Γ) := by
    refine mem_invariantIrreducibleCharacters_iff.2
      ⟨(restrict_mem_irreducibleCharacters_congr heq).2 hν, fun q x ↦ ?_⟩
    induction q using QuotientGroup.induction_on with
    | H t => exact hinv t t.property x (heq ▸ x.property)
  let e := FixedPoints.subgroupQuotientEquiv (H := U.subgroupOf T) (α := Γ)
  let β := cyclicCorrespondent (T ⧸ U.subgroupOf T) χ
  let μ : Γ → k := Function.extend (fun x : FixedPoints.subgroup T Γ ↦ (x : Γ)) (β ∘ e.symm) 0
  have hμ (x : FixedPoints.subgroup T Γ) : μ x = β (e.symm x) :=
    Subtype.val_injective.extend_apply _ _ x
  have hβ := cyclicCorrespondent_mem_irreducibleCharacters hcop' hχ
  refine ⟨μ, ?_, fun x hx ↦ Function.extend_apply' _ _ _ fun ⟨y, hy⟩ ↦ hx (hy ▸ y.property), ?_⟩
  · rw [show (fun x : FixedPoints.subgroup T Γ ↦ μ x) = β ∘ e.symm from funext hμ]
    exact e.symm.comp_mem_irreducibleCharacters_iff.2 hβ
  · funext x
    by_cases hx : x ∈ FixedPoints.subgroup (U.subgroupOf T) Γ
    · have hβ' : (fun t : FixedPoints.subgroup (T ⧸ U.subgroupOf T)
          (FixedPoints.subgroup (U.subgroupOf T) Γ) ↦
            μ ((t : FixedPoints.subgroup (U.subgroupOf T) Γ) : Γ)) = β := by
        funext t
        rw [← FixedPoints.coe_subgroupQuotientEquiv, hμ, MulEquiv.symm_apply_apply]
      rw [glaubermanStep_apply_coe U T μ ⟨x, hx⟩, hβ',
        cyclicCorrespondentInv_cyclicCorrespondent hcop' hχ]
    · rw [glaubermanStep_apply_of_notMem U T μ hx, hzero x (heq ▸ hx)]

/-- **A step without new fixed points**: a step from `T` to `U` with
`C_Γ(U) = C_Γ(T)` is the identity on `C_Γ(T)`. -/
theorem glaubermanStep_apply_of_fixedPoints_le (hUT : U ≤ T)
    (hcop : (Nat.card Γ).Coprime (Nat.card T))
    (hfix : FixedPoints.subgroup U Γ ≤ FixedPoints.subgroup T Γ) {μ : Γ → k}
    (hμ : (fun x : FixedPoints.subgroup T Γ ↦ μ x) ∈
      irreducibleCharacters k (FixedPoints.subgroup T Γ)) {x : Γ}
    (hx : x ∈ FixedPoints.subgroup T Γ) : glaubermanStep U T μ x = μ x := by
  have hsmul (q : T ⧸ U.subgroupOf T) (g : FixedPoints.subgroup (U.subgroupOf T) Γ) :
      q • g = g := by
    induction q using QuotientGroup.induction_on with
    | H t => exact Subtype.ext ((FixedPoints.mem_subgroup T Γ _).1
        (hfix (FixedPoints.subgroup_subgroupOf (α := Γ) hUT ▸ g.property)) t)
  let y := (FixedPoints.subgroupQuotientEquiv (H := U.subgroupOf T) (α := Γ)).symm ⟨x, hx⟩
  have hy : ((y : FixedPoints.subgroup (U.subgroupOf T) Γ) : Γ) = x := by simp [y]
  have h := cyclicCorrespondentInv_apply_of_smul_eq
    (FixedPoints.coprime_natCard_quotient hcop) hsmul
    (restrict_quotientFixedPoints_mem_irreducibleCharacters U T hμ) y
  rwa [← glaubermanStep_apply_coe, hy] at h

/-- **The image of two steps**: for `V ≤ U ≤ T` with `V` and `U` normal in `T` and cyclic factors,
a function vanishing off `C_Γ(V)` whose restriction to `C_Γ(V)` is a `T`-invariant irreducible
character is the step from `U` to `V` of the step from `T` to `U` of an irreducible character of
`C_Γ(T)`. -/
theorem exists_glaubermanStep_glaubermanStep_eq [(V.subgroupOf T).Normal] [(V.subgroupOf U).Normal]
    [IsCyclic (U ⧸ V.subgroupOf U)] (hVU : V ≤ U) (hUT : U ≤ T)
    (hcop : (Nat.card Γ).Coprime (Nat.card T)) {ν : Γ → k}
    (hν : (fun x : FixedPoints.subgroup V Γ ↦ ν x) ∈
      irreducibleCharacters k (FixedPoints.subgroup V Γ))
    (hinv : ∀ t ∈ T, ∀ x ∈ FixedPoints.subgroup V Γ, ν (t • x) = ν x)
    (hzero : ∀ x ∉ FixedPoints.subgroup V Γ, ν x = 0) :
    ∃ μ : Γ → k, (fun x : FixedPoints.subgroup T Γ ↦ μ x) ∈
        irreducibleCharacters k (FixedPoints.subgroup T Γ) ∧
      glaubermanStep V U (glaubermanStep U T μ) = ν := by
  have : Finite U := .of_injective _ (inclusion_injective hUT)
  have hcopU : (Nat.card Γ).Coprime (Nat.card U) := hcop.coprime_dvd_right (card_dvd_of_le hUT)
  have hTV : T ≤ normalizer V :=
    (normal_subgroupOf_iff_le_normalizer (hVU.trans hUT)).1 inferInstance
  have hTU : T ≤ normalizer U := (normal_subgroupOf_iff_le_normalizer hUT).1 inferInstance
  obtain ⟨η, hη, hη0, hην⟩ := exists_glaubermanStep_eq hVU hcopU hν
    (fun t ht ↦ hinv t (hUT ht)) hzero
  obtain ⟨μ, hμ, -, hμη⟩ := exists_glaubermanStep_eq hUT hcop hη
    (fun t ht x hx ↦ smul_eq_of_glaubermanStep_smul hVU hcopU hη (hTV ht) (hTU ht)
      (fun y hy ↦ by rw [hην]; exact hinv t ht y hy) hx) hη0
  exact ⟨μ, hμ, by rw [hμη, hην]⟩

end Cyclic

omit [(U.subgroupOf T).Normal] in
/-- Let `V ≤ U ≤ T` with `T ⧸ V` cyclic and `|T : U|` a power of `p`. If the step of `η` from `U`
to `V` is the step of `μ` from `T` to `V`, then `μ` and `η` agree on `C_Γ(T)` modulo `p`, up to one
sign. -/
private theorem exists_map_eq_sign_mul_of_glaubermanStep_eq [(V.subgroupOf T).Normal]
    [(V.subgroupOf U).Normal] [IsCyclic (T ⧸ V.subgroupOf T)] {F : Type*} [Field F]
    (φ : integralClosure ℤ k →+* F) {p : ℕ} [Fact p.Prime] [CharP F p] (hVU : V ≤ U) (hUT : U ≤ T)
    (hcop : (Nat.card Γ).Coprime (Nat.card T)) {n : ℕ} (hindex : U.relIndex T = p ^ n)
    {μ η : Γ → k} (hμ : (fun x : FixedPoints.subgroup T Γ ↦ μ x) ∈
      irreducibleCharacters k (FixedPoints.subgroup T Γ))
    (hη : (fun x : FixedPoints.subgroup U Γ ↦ η x) ∈
      irreducibleCharacters k (FixedPoints.subgroup U Γ))
    (h : glaubermanStep V U η = glaubermanStep V T μ) :
    ∃ ε : ℤˣ, ∀ x : FixedPoints.subgroup T Γ, ∀ u v : integralClosure ℤ k,
      (u : k) = μ x → (v : k) = η x → φ u = ((ε : ℤ) : F) * φ v := by
  have hVT := hVU.trans hUT
  have : Finite U := .of_injective _ (inclusion_injective hUT)
  have hinj := QuotientGroup.quotientMapSubgroupOfOfLe_injective (le_refl V) hUT inf_le_left
  have : IsCyclic (U ⧸ V.subgroupOf U) := isCyclic_of_injective _ hinj
  -- The correspondents of the common step for `T ⧸ V` and for `U ⧸ V` are `μ` and `η`.
  have hcopT := FixedPoints.coprime_natCard_quotient (H := V.subgroupOf T) hcop
  have hcopU := FixedPoints.coprime_natCard_quotient (H := V.subgroupOf U)
    (hcop.coprime_dvd_right (card_dvd_of_le hUT))
  have hμr := Subgroup.restrict_quotientFixedPoints_mem_irreducibleCharacters V T hμ
  have hηr := Subgroup.restrict_quotientFixedPoints_mem_irreducibleCharacters V U hη
  let χ : FixedPoints.subgroup (V.subgroupOf T) Γ → k := fun x ↦ glaubermanStep V T μ x
  have hχ : χ = cyclicCorrespondentInv (T ⧸ V.subgroupOf T) _ :=
    funext fun x ↦ glaubermanStep_apply_coe V T μ x
  let f : FixedPoints.subgroup (V.subgroupOf U) Γ ≃* FixedPoints.subgroup (V.subgroupOf T) Γ :=
    MulEquiv.subgroupCongr
      ((FixedPoints.subgroup_subgroupOf hVU).trans (FixedPoints.subgroup_subgroupOf hVT).symm)
  have hχf : χ ∘ f = cyclicCorrespondentInv (U ⧸ V.subgroupOf U) _ :=
    funext fun x ↦ (congrFun h x).symm.trans (glaubermanStep_apply_coe V U η x)
  have hf (q : U ⧸ V.subgroupOf U) (x : FixedPoints.subgroup (V.subgroupOf U) Γ) :
      f (q • x) = QuotientGroup.quotientMapSubgroupOfOfLe (le_refl V) hUT q • f x := by
    induction q using QuotientGroup.induction_on with
    | H u =>
      refine Subtype.ext ?_
      rw [QuotientGroup.quotientMapSubgroupOfOfLe_mk, coe_quotient_smul_fixedPoints_subgroup]
      simp [f, Subgroup.smul_def]
  obtain ⟨ε, hε⟩ := exists_map_cyclicCorrespondent_eq_sign_mul φ hcopT
    hinj ((QuotientGroup.index_range_quotientMapSubgroupOfOfLe le_rfl hUT hVU).trans hindex) hf
    (hχ ▸ cyclicCorrespondentInv_mem_invariantIrreducibleCharacters hcopT hμr)
  rw [hχf, cyclicCorrespondent_cyclicCorrespondentInv hcopU hηr, hχ,
    cyclicCorrespondent_cyclicCorrespondentInv hcopT hμr] at hε
  refine ⟨ε, fun x u v hu hv ↦ ?_⟩
  exact hε (FixedPoints.subgroupQuotientEquiv.symm x)
    (FixedPoints.subgroupQuotientEquiv.symm ⟨x, fixedPoints_subgroup_antitone S Γ hUT x.property⟩)
    (Subtype.ext (by simp [f])) u v (by simpa using hu) (by simpa using hv)

/-- **Two steps inside a cyclic factor compose to one step** (Glauberman 1968, Theorem 4 (b),
p. 1478): for `V ≤ U ≤ T` with `V` and `U` normal in `T`, `T ⧸ V` cyclic and `|T : U|` a power of a
prime `p`, the step from `T` to `V` is the step from `T` to `U` followed by the step from `U` to
`V`. -/
theorem glaubermanStep_glaubermanStep [(V.subgroupOf T).Normal] [(V.subgroupOf U).Normal]
    [IsCyclic (T ⧸ V.subgroupOf T)] (hVU : V ≤ U) (hUT : U ≤ T)
    (hcop : (Nat.card Γ).Coprime (Nat.card T)) {p : ℕ} [Fact p.Prime] {n : ℕ}
    (hindex : U.relIndex T = p ^ n) {μ : Γ → k}
    (hμ : (fun x : FixedPoints.subgroup T Γ ↦ μ x) ∈
      irreducibleCharacters k (FixedPoints.subgroup T Γ)) :
    glaubermanStep V U (glaubermanStep U T μ) = glaubermanStep V T μ := by
  have hVT := hVU.trans hUT
  have : IsCyclic (T ⧸ U.subgroupOf T) :=
    isCyclic_of_surjective _ (QuotientGroup.quotientMapSubgroupOfOfLe_surjective hVU)
  have : IsCyclic (U ⧸ V.subgroupOf U) := isCyclic_of_injective _
    (QuotientGroup.quotientMapSubgroupOfOfLe_injective (le_refl V) hUT inf_le_left)
  rcases eq_or_ne n 0 with rfl | hn
  · -- If `U = T` the first step is the identity on `C_Γ(T)`.
    obtain rfl : U = T := le_antisymm hUT (relIndex_eq_one.1 (hindex.trans (pow_zero p)))
    exact glaubermanStep_congr fun x hx ↦
      glaubermanStep_apply_of_fixedPoints_le le_rfl hcop le_rfl hμ hx
  -- Write the right-hand side as the step from `U` of the step from `T` of some `μ'`.
  obtain ⟨μ', hμ', hμη⟩ := exists_glaubermanStep_glaubermanStep_eq hVU hUT hcop
    (glaubermanStep_mem_irreducibleCharacters hVT hcop hμ)
    (fun t ht x _ ↦ glaubermanStep_smul_of_mem hVT hcop hμ ht x)
    fun x ↦ glaubermanStep_apply_of_notMem_fixedPoints hVT μ
  -- It suffices that `μ` and `μ'` agree on `C_Γ(T)`; both are `± η` there modulo `p`, for `η` the
  -- step of `μ'` from `T` to `U`.
  suffices h : (fun x : FixedPoints.subgroup T Γ ↦ μ x) = fun x : FixedPoints.subgroup T Γ ↦ μ' x by
    rw [glaubermanStep_congr (ν := μ') fun x hx ↦ congrFun h ⟨x, hx⟩, hμη]
  have hη := glaubermanStep_mem_irreducibleCharacters hUT hcop hμ'
  obtain ⟨F, _, _, ⟨φ⟩⟩ := exists_ringHom_integralClosure_charP k p
  have hTp : p ∣ Nat.card T :=
    (dvd_pow_self p hn).trans (hindex ▸ (U.subgroupOf T).index_dvd_card)
  have hA : IsPGroup p (T ⧸ U.subgroupOf T) :=
    IsPGroup.of_card (n := n) (by rw [← index_eq_card]; exact hindex)
  obtain ⟨ε, W, hW⟩ := glaubermanStep_exists_sub_smul_eq_nsmul_character hA hcop hμ'
  obtain ⟨ε', hε'⟩ := exists_map_eq_sign_mul_of_glaubermanStep_eq φ hVU hUT hcop hindex hμ hη hμη
  refine eq_of_map_eq_mul_of_mem_irreducibleCharacters φ
    (fun h' ↦ (Fact.out : p.Prime).ne_one <| Nat.eq_one_of_dvd_coprimes hcop
      (h'.trans (card_subgroup_dvd_card _)) hTp) hμ hμ' (((ε' : ℤ) : F) * ((ε : ℤ) : F))
    fun x u u' hu hu' ↦ ?_
  let v : integralClosure ℤ k := ⟨glaubermanStep U T μ' x,
    isIntegral_apply_of_mem_irreducibleCharacters hη
      ⟨x, fixedPoints_subgroup_antitone S Γ hUT x.property⟩⟩
  rw [hε' x u v hu rfl, map_eq_mul_of_sub_smul_eq_nsmul_character φ hW (g := x) (x := v) rfl hu',
    mul_assoc]

end TauCeti
