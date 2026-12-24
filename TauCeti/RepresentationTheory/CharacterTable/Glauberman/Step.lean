/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.Glauberman.CompositionSeries
import TauCeti.GroupTheory.GroupAction.Stabilizer.Normalizer
import TauCeti.GroupTheory.QuotientGroup.Subquotient
import TauCeti.GroupTheory.Solvable.Composition.Series
import TauCeti.RepresentationTheory.CharacterTable.Glauberman.Cyclic.ModPrime
import TauCeti.RepresentationTheory.CharacterTable.Glauberman.Cyclic.Transport
import TauCeti.RepresentationTheory.CharacterTable.Glauberman.PGroup
import TauCeti.RepresentationTheory.CharacterTable.ModPrime
import TauCeti.RingTheory.IntegralClosure.ModPrime

/-!
# Steps of Glauberman's composition-series construction

Let `S` act on a finite group `Γ`, and let `U ≤ T` be subgroups of `S` with `U` normal in `T`, `T`
finite of order coprime to `|Γ|` and `T ⧸ U` cyclic. The step `TauCeti.glaubermanStep U T` of
Glauberman's construction takes irreducible characters of `C_Γ(T)` to irreducible characters of
`C_Γ(U)`. This file describes its image, its equivariance and the composite of two steps, and
derives the invariance of the stages of the construction along a series of normal subgroups.

## Main results

* `TauCeti.glaubermanStep_comp_smul`: a step commutes with elements of `S` normalizing `U` and `T`.
* `TauCeti.glaubermanStep_apply_of_equivariant`: steps correspond under equivariant isomorphisms.
  In particular (`TauCeti.glaubermanStep_map_subtype`) a step between subgroups of a subgroup `M` of
  `S` is the step between their images in `S`, and (`TauCeti.glaubermanStep_comap_mk'`) a step
  between subgroups of `S ⧸ N`, acting on `C_Γ(N)`, is the step between their preimages in `S`.
* `TauCeti.glaubermanStep_smul_of_mem`: a step from `T` takes values in the `T`-invariant functions.
* `TauCeti.exists_glaubermanStep_eq`: every `T`-invariant irreducible character of `C_Γ(U)` is
  the step of an irreducible character of `C_Γ(T)`.
* `TauCeti.glaubermanStep_apply_of_fixedPoints_le`: a step is the identity on `C_Γ(T)` when
  `C_Γ(U) = C_Γ(T)`.
* `TauCeti.exists_glaubermanStep_glaubermanStep_eq`: for `V ≤ U ≤ T` with cyclic factors, every
  `T`-invariant irreducible character of `C_Γ(V)` is the step from `U` of the step from `T` of an
  irreducible character of `C_Γ(T)`.
* `TauCeti.restrict_eq_of_map_eq_mul_of_map_eq_mul`: irreducible characters of `C_Γ(T)` congruent
  modulo a prime divisor of `|T|`, up to factors, agree on `C_Γ(T)`.
* `TauCeti.glaubermanStep_glaubermanStep`: for `V ≤ U ≤ T` with `T ⧸ V` cyclic and `|T : U|` a
  power of a prime, the steps from `T` to `U` and from `U` to `V` compose to the step from `T` to
  `V`.
* `TauCeti.GroupCompositionSeries.glaubermanStage_smul`: if every series term is normal in `S`,
  every stage is `S`-invariant (Glauberman 1968, Lemma 5, p. 1477).
* `TauCeti.GroupCompositionSeries.glaubermanLift_mem_invariantIrreducibleCharacters`: for such a
  series, Glauberman's lift takes values in the `S`-invariant irreducible characters.
* `TauCeti.GroupCompositionSeries.glaubermanLift_bijOn`: for such a series, Glauberman's lift is
  a bijection from the irreducible characters of `C_Γ(S)` onto the `S`-invariant irreducible
  characters of `Γ` (Glauberman 1968, Lemma 5, p. 1477), so both sets have the same cardinality.

## References

* G. Glauberman, *Correspondences of characters for relatively prime operator groups*,
  Canad. J. Math. 20 (1968), 1465–1488, Lemma 4, p. 1476, Lemma 5, p. 1477, and Theorem 4 (b),
  p. 1478.
-/

public section

open Subgroup

namespace TauCeti

variable {k Γ S : Type*} [Field k] [Group Γ] [Group S] [MulDistribMulAction S Γ]

/-- Twisting a function by an element normalizing `U` preserves irreducibility on `C_Γ(U)`. -/
private theorem comp_smul_mem_irreducibleCharacters {U : Subgroup S} {b : S}
    (hb : b ∈ normalizer U) {μ : Γ → k} (hμ : (fun x : FixedPoints.subgroup U Γ ↦ μ x) ∈
      irreducibleCharacters k (FixedPoints.subgroup U Γ)) :
    (fun x : FixedPoints.subgroup U Γ ↦ μ (b • (x : Γ))) ∈
      irreducibleCharacters k (FixedPoints.subgroup U Γ) := by
  convert (smulFixedPointsEquiv hb).comp_mem_irreducibleCharacters_iff.2 hμ using 1
  funext x
  simp

variable [IsAlgClosed k] [CharZero k] [Finite Γ] {V U T : Subgroup S} [Finite T]
  [(U.subgroupOf T).Normal]

section Cyclic

variable [IsCyclic (T ⧸ U.subgroupOf T)]

/-- **Steps correspond under equivariant isomorphisms.** Let `U ≤ T` be subgroups of `S` acting on
`Γ`, and `U' ≤ T'` subgroups of `S'` acting on `Γ'`. If `f : C_Γ(U) ≃* C_Γ'(U')` is equivariant
along a surjection `φ : T ⧸ U →* T' ⧸ U'` and the functions `μ` and `μ'` correspond under `f` on
`C_Γ(T)`, then so do their steps on `C_Γ(U)`. -/
theorem glaubermanStep_apply_of_equivariant {Γ' S' : Type*} [Group Γ'] [Group S']
    [MulDistribMulAction S' Γ'] {U' T' : Subgroup S'} [(U'.subgroupOf T').Normal]
    (hcop : (Nat.card Γ).Coprime (Nat.card T))
    {f : FixedPoints.subgroup (U.subgroupOf T) Γ ≃* FixedPoints.subgroup (U'.subgroupOf T') Γ'}
    {φ : T ⧸ U.subgroupOf T →* T' ⧸ U'.subgroupOf T'} (hφ : Function.Surjective φ)
    (hf : ∀ q x, f (q • x) = φ q • f x) {μ : Γ → k} {μ' : Γ' → k}
    (hμ' : (fun x : FixedPoints.subgroup T' Γ' ↦ μ' x) ∈
      irreducibleCharacters k (FixedPoints.subgroup T' Γ'))
    (h : ∀ x : FixedPoints.subgroup (U.subgroupOf T) Γ, (x : Γ) ∈ FixedPoints.subgroup T Γ →
      μ x = μ' (f x)) (x : FixedPoints.subgroup (U.subgroupOf T) Γ) :
    glaubermanStep U T μ x = glaubermanStep U' T' μ' (f x) := by
  rw [glaubermanStep_apply_coe, glaubermanStep_apply_coe,
    cyclicCorrespondentInv_comp_mulEquiv (FixedPoints.coprime_natCard_quotient hcop) hφ hf
      (restrict_quotientFixedPoints_mem_irreducibleCharacters U' T' hμ')
      fun x x' hx ↦ by rw [h x (FixedPoints.mem_subgroup_quotient_iff.1 x.property), hx],
    Function.comp_apply]

/-- **Steps inside a subgroup**: for subgroups `U ≤ T` of a subgroup `M` of `S`, the step between
their images in `S` is the step for `M` acting on `Γ`. -/
theorem glaubermanStep_map_subtype {M : Subgroup S} {U T : Subgroup M} [Finite T]
    [(U.subgroupOf T).Normal] [IsCyclic (T ⧸ U.subgroupOf T)] (hUT : U ≤ T)
    (hcop : (Nat.card Γ).Coprime (Nat.card T)) {μ : Γ → k}
    (hμ : (fun x : FixedPoints.subgroup T Γ ↦ μ x) ∈
      irreducibleCharacters k (FixedPoints.subgroup T Γ)) :
    glaubermanStep (U.map M.subtype) (T.map M.subtype) μ = glaubermanStep U T μ := by
  have heq : FixedPoints.subgroup (U.subgroupOf T) Γ =
      FixedPoints.subgroup ((U.map M.subtype).subgroupOf (T.map M.subtype)) Γ := by
    rw [FixedPoints.subgroup_subgroupOf hUT, FixedPoints.subgroup_subgroupOf (map_mono hUT),
      FixedPoints.subgroup_map_subtype]
  let e := mapSubtypeSubquotientEquiv U T
  have hf (q : T ⧸ U.subgroupOf T) (x : FixedPoints.subgroup (U.subgroupOf T) Γ) :
      MulEquiv.subgroupCongr heq (q • x) = e q • MulEquiv.subgroupCongr heq x := by
    induction q using QuotientGroup.induction_on with
    | H t =>
      refine Subtype.ext ?_
      rw [mapSubtypeSubquotientEquiv_mk, coe_quotient_smul_fixedPoints_subgroup]
      simp [Subgroup.smul_def]
  have hμ' := (restrict_mem_irreducibleCharacters_congr (FixedPoints.subgroup_map_subtype T)).2 hμ
  funext x
  by_cases hx : x ∈ FixedPoints.subgroup (U.subgroupOf T) Γ
  · exact (glaubermanStep_apply_of_equivariant (φ := e.toMonoidHom) hcop e.surjective hf hμ'
      (fun _ _ ↦ by simp) ⟨x, hx⟩).symm
  · rw [glaubermanStep_apply_of_notMem U T μ hx, glaubermanStep_apply_of_notMem _ _ μ (heq ▸ hx)]

/-- **Steps inside a quotient**: for a normal subgroup `N` of `S` and subgroups `U ≤ T` of `S ⧸ N`,
the step between their preimages in `S` agrees on `C_Γ(N)` with the step for `S ⧸ N` acting on
`C_Γ(N)`. -/
theorem glaubermanStep_comap_mk' {N : Subgroup S} [N.Normal] {U T : Subgroup (S ⧸ N)}
    [Finite (T.comap (QuotientGroup.mk' N))] [(U.subgroupOf T).Normal]
    [IsCyclic (T ⧸ U.subgroupOf T)] (hUT : U ≤ T)
    (hcop : (Nat.card Γ).Coprime (Nat.card (T.comap (QuotientGroup.mk' N)))) {μ : Γ → k}
    (hμ : (fun x : FixedPoints.subgroup T (FixedPoints.subgroup N Γ) ↦
      μ (x : FixedPoints.subgroup N Γ)) ∈
        irreducibleCharacters k (FixedPoints.subgroup T (FixedPoints.subgroup N Γ)))
    (x : FixedPoints.subgroup N Γ) :
    glaubermanStep (U.comap (QuotientGroup.mk' N)) (T.comap (QuotientGroup.mk' N)) μ x =
      glaubermanStep U T (fun y : FixedPoints.subgroup N Γ ↦ μ y) x := by
  let π := QuotientGroup.mk' N
  let e := π.comapSubquotientEquivOfSurjective (QuotientGroup.mk'_surjective N) U T
  have : IsCyclic (T.comap π ⧸ (U.comap π).subgroupOf (T.comap π)) :=
    isCyclic_of_surjective e.symm e.symm.surjective
  have heq : (FixedPoints.subgroup (U.subgroupOf T) (FixedPoints.subgroup N Γ)).map
      (FixedPoints.subgroup N Γ).subtype =
        FixedPoints.subgroup ((U.comap π).subgroupOf (T.comap π)) Γ := by
    rw [FixedPoints.subgroup_subgroupOf hUT, FixedPoints.subgroup_subgroupOf (comap_mono hUT),
      FixedPoints.subgroup_quotient_map_subtype_eq_comap_mk']
  let f : FixedPoints.subgroup ((U.comap π).subgroupOf (T.comap π)) Γ ≃*
      FixedPoints.subgroup (U.subgroupOf T) (FixedPoints.subgroup N Γ) :=
    ((equivMapOfInjective _ _ (FixedPoints.subgroup N Γ).subtype_injective).trans
      (MulEquiv.subgroupCongr heq)).symm
  have hfcoe (x : FixedPoints.subgroup ((U.comap π).subgroupOf (T.comap π)) Γ) :
      ((f x : FixedPoints.subgroup N Γ) : Γ) = x := by
    obtain ⟨y, rfl⟩ := f.symm.surjective x
    rw [MulEquiv.apply_symm_apply]
    simp [f]
  have hf (q : T.comap π ⧸ (U.comap π).subgroupOf (T.comap π))
      (x : FixedPoints.subgroup ((U.comap π).subgroupOf (T.comap π)) Γ) :
      f (q • x) = e q • f x := by
    induction q using QuotientGroup.induction_on with
    | H t =>
      refine Subtype.ext (Subtype.ext ?_)
      rw [hfcoe, coe_quotient_smul_fixedPoints_subgroup,
        MonoidHom.comapSubquotientEquivOfSurjective_mk, coe_quotient_smul_fixedPoints_subgroup,
        Subgroup.smul_def, Subgroup.smul_def]
      -- The class of `t` in `S ⧸ N` acts on `C_Γ(N)` as `t` does.
      exact (congrArg _ (hfcoe x).symm).trans
        (coe_quotient_smul_fixedPoints_subgroup (t : S) (f x : FixedPoints.subgroup N Γ)).symm
  have hmem : (x : Γ) ∈ FixedPoints.subgroup ((U.comap π).subgroupOf (T.comap π)) Γ ↔
      x ∈ FixedPoints.subgroup (U.subgroupOf T) (FixedPoints.subgroup N Γ) := by
    rw [FixedPoints.subgroup_subgroupOf hUT, FixedPoints.subgroup_subgroupOf (comap_mono hUT),
      FixedPoints.mem_subgroup_quotient_iff_comap_mk']
  by_cases hx : (x : Γ) ∈ FixedPoints.subgroup ((U.comap π).subgroupOf (T.comap π)) Γ
  · rw [glaubermanStep_apply_of_equivariant (φ := e.toMonoidHom)
      (μ' := fun y : FixedPoints.subgroup N Γ ↦ μ y) hcop e.surjective hf hμ
      (fun y _ ↦ by rw [hfcoe]) ⟨x, hx⟩]
    exact congrArg _ (Subtype.ext (hfcoe ⟨x, hx⟩))
  · rw [glaubermanStep_apply_of_notMem _ _ μ hx,
      glaubermanStep_apply_of_notMem U T _ (mt hmem.2 hx)]

/-- **Steps are equivariant** (Glauberman 1968, Lemma 4, p. 1476): an element `b` of `S`
normalizing `U` and `T` commutes with the step from `T` to `U`. -/
theorem glaubermanStep_comp_smul (hUT : U ≤ T) (hcop : (Nat.card Γ).Coprime (Nat.card T))
    {μ : Γ → k} (hμ : (fun x : FixedPoints.subgroup T Γ ↦ μ x) ∈
      irreducibleCharacters k (FixedPoints.subgroup T Γ))
    {b : S} (hbU : b ∈ normalizer U) (hbT : b ∈ normalizer T) :
    glaubermanStep U T (fun x ↦ μ (b • x)) = fun x ↦ glaubermanStep U T μ (b • x) := by
  -- `b` acts on `C_Γ(U)` by `f`, and on `T ⧸ U` by conjugation.
  have heq := FixedPoints.subgroup_subgroupOf (α := Γ) hUT
  let f : FixedPoints.subgroup (U.subgroupOf T) Γ ≃* FixedPoints.subgroup (U.subgroupOf T) Γ :=
    (MulEquiv.subgroupCongr heq).trans
      ((smulFixedPointsEquiv hbU).trans (MulEquiv.subgroupCongr heq.symm))
  have hfcoe (x : FixedPoints.subgroup (U.subgroupOf T) Γ) : (f x : Γ) = b • (x : Γ) := by
    simp [f]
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
      simp [φ, hfcoe, hc, Subgroup.smul_def, mul_smul]
  funext x
  by_cases hx : x ∈ FixedPoints.subgroup (U.subgroupOf T) Γ
  · rw [glaubermanStep_apply_of_equivariant (μ' := μ) hcop hφ hf hμ (fun y _ ↦ by rw [hfcoe])
      ⟨x, hx⟩, hfcoe]
  · rw [heq] at hx
    rw [glaubermanStep_apply_of_notMem_fixedPoints hUT _ hx,
      glaubermanStep_apply_of_notMem_fixedPoints hUT _
        ((smul_mem_fixedPoints_subgroup_iff_of_mem_normalizer hbU x).not.2 hx)]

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

omit [CharZero k] [Finite Γ] [Finite T] in
/-- **Irreducible characters of `C_Γ(T)` congruent modulo a prime divisor of `|T|`.** Reduce the
algebraic integers along `φ` to characteristic `p`, with `p ∣ |T|`. If on `C_Γ(T)` the reduction of
`μ` is `c` times that of a function `ν` with algebraic integer values, and the reduction of `ν` is
`c'` times that of `μ'`, then the irreducible characters `μ` and `μ'` agree on `C_Γ(T)`. -/
theorem restrict_eq_of_map_eq_mul_of_map_eq_mul {F : Type*} [CommRing F]
    (φ : integralClosure ℤ k →+* F) {p : ℕ} [CharP F p] (hp : p ≠ 1)
    (hcop : (Nat.card Γ).Coprime (Nat.card T)) (hTp : p ∣ Nat.card T) {μ μ' ν : Γ → k}
    (hμ : (fun x : FixedPoints.subgroup T Γ ↦ μ x) ∈
      irreducibleCharacters k (FixedPoints.subgroup T Γ))
    (hμ' : (fun x : FixedPoints.subgroup T Γ ↦ μ' x) ∈
      irreducibleCharacters k (FixedPoints.subgroup T Γ))
    (hν : ∀ x : FixedPoints.subgroup T Γ, IsIntegral ℤ (ν x)) (c c' : F)
    (h : ∀ x : FixedPoints.subgroup T Γ, ∀ u v : integralClosure ℤ k, (u : k) = μ x →
      (v : k) = ν x → φ u = c * φ v)
    (h' : ∀ x : FixedPoints.subgroup T Γ, ∀ u v : integralClosure ℤ k, (u : k) = ν x →
      (v : k) = μ' x → φ u = c' * φ v) :
    (fun x : FixedPoints.subgroup T Γ ↦ μ x) = fun x : FixedPoints.subgroup T Γ ↦ μ' x :=
  eq_of_map_eq_mul_of_mem_irreducibleCharacters φ
    (fun hdvd ↦ hp <| Nat.eq_one_of_dvd_coprimes hcop
      (hdvd.trans (card_subgroup_dvd_card _)) hTp) hμ hμ' (c * c') fun x u u' hu hu' ↦ by
    rw [h x u ⟨ν x, hν x⟩ hu rfl, h' x _ u' rfl hu', mul_assoc]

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
    funext fun x ↦ by
      rw [Function.comp_apply, ← glaubermanStep_apply_coe V U η x, h]
      simp only [χ, f, MulEquiv.subgroupCongr_apply]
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
  exact restrict_eq_of_map_eq_mul_of_map_eq_mul φ (Fact.out : p.Prime).ne_one hcop hTp hμ hμ'
    (fun x ↦ isIntegral_apply_of_mem_irreducibleCharacters hη
      ⟨x, fixedPoints_subgroup_antitone S Γ hUT x.property⟩) _ _ hε'
    fun x u v hu hv ↦ map_eq_mul_of_sub_smul_eq_nsmul_character φ hW (g := x) hu hv

namespace GroupCompositionSeries

variable [Finite S] [Group.IsSolvable S] (s : GroupCompositionSeries S)

/-- If every term of a composition series is normal in the acting group, every stage of
Glauberman's construction is invariant under that group (Glauberman 1968, Lemma 5, p. 1477).
This includes the zero extension off the fixed subgroup of the corresponding term. -/
theorem glaubermanStage_smul (hnormal : ∀ i, (s i).Normal)
    (hcop : (Nat.card Γ).Coprime (Nat.card S))
    {θ : FixedPoints.subgroup S Γ → k}
    (hθ : θ ∈ irreducibleCharacters k (FixedPoints.subgroup S Γ))
    (i : Fin (s.length + 1)) (b : S) (x : Γ) :
    s.glaubermanStage θ i (b • x) = s.glaubermanStage θ i x := by
  induction i using Fin.reverseInduction generalizing b x with
  | last =>
    by_cases hx : x ∈ FixedPoints.subgroup S Γ
    · rw [(FixedPoints.mem_subgroup S Γ x).1 hx b]
    · have hbx : b • x ∉ FixedPoints.subgroup S Γ := by
        have hfixed := FixedPoints.smul_mem_subgroup_iff_of_normal
          (H := (⊤ : Subgroup S)) b x
        rw [FixedPoints.subgroup_top] at hfixed
        exact hfixed.not.2 hx
      rw [s.glaubermanStage_last_apply_of_notMem θ hx,
        s.glaubermanStage_last_apply_of_notMem θ hbx]
  | cast i ih =>
    have := s.isCyclic_quotient i
    rw [glaubermanStage_castSucc]
    exact glaubermanStep_smul_of_mem_normalizer (s.step i).lt.le
      (hcop.coprime_dvd_right (s i.succ).card_subgroup_dvd_card)
      (s.glaubermanStage_mem_irreducibleCharacters hcop hθ i.succ)
      (normalizer_eq_top_iff.2 (hnormal _) ▸ mem_top b)
      (normalizer_eq_top_iff.2 (hnormal _) ▸ mem_top b) (fun y _ => ih b y) x

/-- For a composition series all of whose terms are ambient-normal, Glauberman's lift is an
invariant irreducible character, rather than merely an irreducible character. -/
theorem glaubermanLift_mem_invariantIrreducibleCharacters (hnormal : ∀ i, (s i).Normal)
    (hcop : (Nat.card Γ).Coprime (Nat.card S))
    {θ : FixedPoints.subgroup S Γ → k}
    (hθ : θ ∈ irreducibleCharacters k (FixedPoints.subgroup S Γ)) :
    s.glaubermanLift θ ∈ invariantIrreducibleCharacters k S Γ := by
  refine mem_invariantIrreducibleCharacters_iff.2
    ⟨s.glaubermanLift_mem_irreducibleCharacters hcop hθ, ?_⟩
  rw [← glaubermanStage_zero]
  exact s.glaubermanStage_smul hnormal hcop hθ 0

/-- **Every invariant character is reached at every stage.** If every series term is normal in
`S`, a function vanishing off `C_Γ(S_i)` whose restriction to `C_Γ(S_i)` is an `S`-invariant
irreducible character is the stage `θ_i` of some irreducible character `θ` of `C_Γ(S)`. -/
private theorem exists_glaubermanStage_eq (hnormal : ∀ i, (s i).Normal)
    (hcop : (Nat.card Γ).Coprime (Nat.card S)) (i : Fin (s.length + 1)) {μ : Γ → k}
    (hμ : (fun x : FixedPoints.subgroup (s i) Γ ↦ μ x) ∈
      irreducibleCharacters k (FixedPoints.subgroup (s i) Γ))
    (hinv : ∀ (b : S), ∀ x ∈ FixedPoints.subgroup (s i) Γ, μ (b • x) = μ x)
    (hzero : ∀ x ∉ FixedPoints.subgroup (s i) Γ, μ x = 0) :
    ∃ θ ∈ irreducibleCharacters k (FixedPoints.subgroup S Γ), s.glaubermanStage θ i = μ := by
  induction i using Fin.reverseInduction generalizing μ with
  | last =>
    have hS : FixedPoints.subgroup (s (Fin.last s.length)) Γ = FixedPoints.subgroup S Γ := by
      rw [s.apply_last, FixedPoints.subgroup_top]
    refine ⟨fun x ↦ μ x, (restrict_mem_irreducibleCharacters_congr hS).1 hμ, funext fun x ↦ ?_⟩
    by_cases hx : x ∈ FixedPoints.subgroup S Γ
    · exact s.glaubermanStage_last_apply _ ⟨x, hx⟩
    · rw [s.glaubermanStage_last_apply_of_notMem _ hx, hzero x (by rwa [hS])]
  | cast i ih =>
    have := s.isCyclic_quotient i
    have hcopT := hcop.coprime_dvd_right (s i.succ).card_subgroup_dvd_card
    have hb (b : S) (j : Fin (s.length + 1)) : b ∈ normalizer (s j) :=
      normalizer_eq_top_iff.2 (hnormal j) ▸ mem_top b
    -- One step down: `μ` is the step of an `S`-invariant irreducible character `ν`.
    obtain ⟨ν, hν, hν0, hνμ⟩ :=
      exists_glaubermanStep_eq (s.step i).lt.le hcopT hμ (fun t _ ↦ hinv t) hzero
    obtain ⟨θ, hθ, hθν⟩ := ih hν (fun b x hx ↦ smul_eq_of_glaubermanStep_smul (s.step i).lt.le
      hcopT hν (hb b _) (hb b _) (fun y hy ↦ by rw [hνμ]; exact hinv b y hy) hx) hν0
    exact ⟨θ, hθ, by rw [glaubermanStage_castSucc, hθν, hνμ]⟩

/-- **Glauberman's construction is onto the invariant characters** (Glauberman 1968, Lemma 5,
p. 1477): if every term of the composition series is normal in `S`, every `S`-invariant
irreducible character of `Γ` is `Λ(θ)` for an irreducible character `θ` of `C_Γ(S)`. -/
theorem glaubermanLift_surjOn (hnormal : ∀ i, (s i).Normal)
    (hcop : (Nat.card Γ).Coprime (Nat.card S)) :
    Set.SurjOn (s.glaubermanLift (k := k) (Γ := Γ))
      (irreducibleCharacters k (FixedPoints.subgroup S Γ))
      (invariantIrreducibleCharacters k S Γ) := by
  intro χ hχ
  obtain ⟨hχirr, hχinv⟩ := mem_invariantIrreducibleCharacters_iff.1 hχ
  have h0 : FixedPoints.subgroup (s 0) Γ = ⊤ := by rw [s.apply_zero, FixedPoints.subgroup_bot]
  have hμ : (fun x : FixedPoints.subgroup (s 0) Γ ↦ χ x) ∈
      irreducibleCharacters k (FixedPoints.subgroup (s 0) Γ) := by
    rw [restrict_mem_irreducibleCharacters_congr h0]
    exact (topEquiv (G := Γ)).comp_mem_irreducibleCharacters_iff.2 hχirr
  obtain ⟨θ, hθ, hθχ⟩ := s.exists_glaubermanStage_eq hnormal hcop 0 hμ
    (fun b x _ ↦ hχinv b x) fun x hx ↦ (hx (by rw [h0]; exact mem_top x)).elim
  exact ⟨θ, hθ, by rw [← glaubermanStage_zero, hθχ]⟩

/-- **Glauberman's construction is a bijection** (Glauberman 1968, Lemma 5, p. 1477): if every
term of the composition series is normal in `S`, then `θ ↦ Λ(θ)` maps the irreducible characters
of `C_Γ(S)` bijectively onto the `S`-invariant irreducible characters of `Γ`. -/
theorem glaubermanLift_bijOn (hnormal : ∀ i, (s i).Normal)
    (hcop : (Nat.card Γ).Coprime (Nat.card S)) :
    Set.BijOn (s.glaubermanLift (k := k) (Γ := Γ))
      (irreducibleCharacters k (FixedPoints.subgroup S Γ))
      (invariantIrreducibleCharacters k S Γ) :=
  ⟨fun _ hθ ↦ s.glaubermanLift_mem_invariantIrreducibleCharacters hnormal hcop hθ,
    s.glaubermanLift_injOn hcop, s.glaubermanLift_surjOn hnormal hcop⟩

/-- **Invariant characters are counted by `C_Γ(S)`** (Glauberman 1968, Lemma 5): if `S` has a
composition series all of whose terms are normal in `S`, then `S` fixes as many irreducible
characters of `Γ` as `C_Γ(S)` has irreducible characters. -/
theorem natCard_invariantIrreducibleCharacters_eq_natCard_irreducibleCharacters
    (hnormal : ∀ i, (s i).Normal) (hcop : (Nat.card Γ).Coprime (Nat.card S)) :
    Nat.card (invariantIrreducibleCharacters k S Γ) =
      Nat.card (irreducibleCharacters k (FixedPoints.subgroup S Γ)) :=
  (Nat.card_congr ((s.glaubermanLift_bijOn hnormal hcop).equiv _)).symm

end GroupCompositionSeries

end TauCeti
