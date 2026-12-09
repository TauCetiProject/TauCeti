/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Cover.OddDegree
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.DoubleCover
public import TauCeti.Geometry.Symplectic.JHolomorphic.SignCharacter.Cover
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.GroupTheory.Index.DomRestrict

/-!
# The determinant signs of the finite covers of a torus

Let `C = ℂ ⧸ Λ` be a torus and `D = ∂bar + ν + μ conj` the normal Cauchy–Riemann operator of an
embedded pseudoholomorphic torus in a `Λ`-periodic unitary frame of its normal line. In Taubes's
count of pseudoholomorphic curves a square-zero torus `C` carries the determinant signs
`s χ = TauCeti.torusTwistSign` of `D` twisted by its sign characters `χ : Λ → ℤ/2`, and a torus
covering `C` with multiplicity carries those of the pulled-back operator on the cover. A full
sublattice `Λ' ≤ Λ` defines the cover `C' = ℂ ⧸ Λ'` of finite degree `[Λ : Λ']`, with signs `s' φ`
for the sign characters `φ : Λ' → ℤ/2`. The splitting of the flat bundle of `φ` along the cover
prescribes the signs

`s' φ = ∏ s χ`, over the sign characters `χ` of `Λ` restricting to `φ`

(`TauCeti.coverTwistSign`), the twists by these `χ` contributing `s χ` and the remaining summands,
which commute with a complex structure, contributing `+`.

This file proves this for every finite cover, at every sign character `φ` at which the twisted
operator of the cover is nondegenerate (`TauCeti.torusTwistSign_eq_coverTwistSign`).
Nondegeneracy is needed: a summand commuting with a complex structure contributes `+` only when it
is bijective, and `0` otherwise.

**The argument.** By strong induction on the degree.

* **Even degree.** A cover of even degree factors through a double cover `ℂ ⧸ ker ι → ℂ ⧸ Λ`, for
  a nonzero sign character `ι` of `Λ` vanishing on `Λ'`
  (`AddMonoidHom.exists_ne_zero_le_ker_zmod_of_dvd_index`), and `ℂ ⧸ Λ' → ℂ ⧸ ker ι` has half the
  degree. By induction, `s' φ` is the product of the signs `s₁ ψ` of the double cover over the sign
  characters `ψ` of `ker ι` restricting to `φ`; since `s' φ ≠ 0`, each of these is nonzero. For the
  double cover, a restriction `ψ = χ|ker ι` has `s₁ ψ = s χ * s (χ + ι)`
  (`TauCeti.torusTwistSign_comp_inclusion_of_eq_map_ker`), the product over the two sign characters
  restricting to `ψ`; any other `ψ` has `s₁ ψ ≠ -1`
  (`TauCeti.torusTwistSign_ne_neg_one_of_eq_map_ker`), so `s₁ ψ = 1`, the empty product.
  Regrouping the sign characters of `Λ` restricting to `φ` by their restrictions to `ker ι`
  (`TauCeti.finprod_mem_fiberwise`) gives the product over them.
* **Odd degree.** Restriction of sign characters to a subgroup of odd index is a bijection
  (`AddMonoidHom.domRestrictHom_zmod_bijective_of_coprime`), so `φ = χ|Λ'` for exactly one `χ`, and
  `s' φ = s χ` is the determinant comparison on covers of odd degree
  (`TauCeti.torusTwistSign_comp_inclusion_of_odd_relIndex`).

## Main results

* `TauCeti.torusTwistSign_eq_coverTwistSign`: on every finite cover, the twisted determinant signs
  are the cover signs at every nondegenerate twist.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  **44** (1996), 818–893.
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff ENNReal

namespace TauCeti

variable {Λ Λ' : AddSubgroup ℂ} [DiscreteTopology Λ] [DiscreteTopology Λ'] {p : ℝ≥0∞}
  [Fact (1 ≤ p)] {ν μ : ℂ ⧸ Λ → ℂ} {ν' μ' : ℂ ⧸ Λ' → ℂ}
  (A : FiniteBundleAtlas ℂ (ℂ ⧸ Λ) ℂ (Trivial (ℂ ⧸ Λ) ℂ))
  (A' : FiniteBundleAtlas ℂ (ℂ ⧸ Λ') ℂ (Trivial (ℂ ⧸ Λ') ℂ))
  (hν : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν) (hμ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ)
  (hν' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν') (hμ' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ')

include hν hμ in
/-- **The cover signs of a double cover.** Let `ι` be a nonzero sign character of a full lattice
`Λ` and `Λ' = ker ι`, with the coefficients on `ℂ ⧸ Λ'` pulled back from `ℂ ⧸ Λ`. At a sign
character `ψ` of `Λ'` at which the twisted operator of the double cover is nondegenerate, its
twisted determinant sign is the product of the twisted signs of `ℂ ⧸ Λ` over the sign characters
restricting to `ψ`. -/
private theorem torusTwistSign_eq_finprod_of_eq_map_ker [IsZLattice ℝ Λ.toIntSubmodule]
    [IsZLattice ℝ Λ'.toIntSubmodule] {ι : Λ →+ ZMod 2} (hΛ' : Λ' = ι.ker.map Λ.subtype)
    (hΛ : Λ' ≤ Λ) (hι : ι ≠ 0) (hν'_eq : ∀ z : ℂ, ν' z = ν z) (hμ'_eq : ∀ z : ℂ, μ' z = μ z)
    (hp : 1 < p) (hp_top : p ≠ ⊤) {ψ : Λ' →+ ZMod 2}
    (hψ : torusTwistSign A' hν' hμ' hp hp_top ψ ≠ 0) :
    torusTwistSign A' hν' hμ' hp hp_top ψ =
      ∏ᶠ χ ∈ {χ : Λ →+ ZMod 2 | χ.comp (AddSubgroup.inclusion hΛ) = ψ},
        torusTwistSign A hν hμ hp hp_top χ := by
  by_cases h : ∃ χ : Λ →+ ZMod 2, χ.comp (AddSubgroup.inclusion hΛ) = ψ
  · -- `ψ` is the restriction of `χ` and of `χ + ι`, and of no other sign character.
    obtain ⟨χ, rfl⟩ := h
    have hset : {χ' : Λ →+ ZMod 2 | χ'.comp (AddSubgroup.inclusion hΛ) =
        χ.comp (AddSubgroup.inclusion hΛ)} = {χ, χ + ι} := by
      ext χ'
      rw [Set.mem_ofPred_eq, ← sub_eq_zero, ← AddMonoidHom.sub_comp,
        AddMonoidHom.comp_inclusion_eq_zero_iff_of_eq_map hΛ' hΛ,
        AddMonoidHom.domRestrict_ker_eq_zero_iff_zmod_two hι, sub_eq_zero, sub_eq_iff_eq_add',
        Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [torusTwistSign_comp_inclusion_of_eq_map_ker A A' hν hμ hν' hμ' hΛ' hΛ hι hν'_eq hμ'_eq χ
      hp hp_top, hset, finprod_mem_pair (by simpa using hι)]
  · -- `ψ` is not a restriction: its sign is neither `-1` nor `0`, so it is the empty product `1`.
    simp only [not_exists] at h
    have hne := torusTwistSign_ne_neg_one_of_eq_map_ker A' hν hν' hμ' hΛ' hΛ hν'_eq hμ'_eq h hp
      hp_top
    rw [Set.eq_empty_of_forall_notMem
      (s := {χ : Λ →+ ZMod 2 | χ.comp (AddSubgroup.inclusion hΛ) = ψ}) h, finprod_mem_empty]
    revert hψ hne
    cases torusTwistSign A' hν' hμ' hp hp_top ψ <;> decide

include hν hμ in
/-- **The inductive step.** Let `Λ' ≤ K ≤ Λ`, with `K = ker ι` the double cover of `ℂ ⧸ Λ` cut out
by a nonzero sign character `ι`, and the coefficients on `ℂ ⧸ K` pulled back from `ℂ ⧸ Λ`. If at a
nondegenerate twist `φ` of `ℂ ⧸ Λ'` the twisted sign is the product of the twisted signs of `ℂ ⧸ K`
over the sign characters of `K` restricting to `φ`, it is the product of the twisted signs of
`ℂ ⧸ Λ` over the sign characters of `Λ` restricting to `φ`. -/
private theorem torusTwistSign_eq_finprod_of_le_map_ker [IsZLattice ℝ Λ.toIntSubmodule]
    [IsZLattice ℝ Λ'.toIntSubmodule] {K : AddSubgroup ℂ} [DiscreteTopology K]
    [IsZLattice ℝ K.toIntSubmodule] {ι : Λ →+ ZMod 2} (hK : K = ι.ker.map Λ.subtype)
    (hKΛ : K ≤ Λ) (hΛ'K : Λ' ≤ K) (hΛ : Λ' ≤ Λ) (hΛfin : Λ'.relIndex Λ ≠ 0) (hι : ι ≠ 0)
    {νK μK : ℂ ⧸ K → ℂ} (AK : FiniteBundleAtlas ℂ (ℂ ⧸ K) ℂ (Trivial (ℂ ⧸ K) ℂ))
    (hνK : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ νK) (hμK : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μK)
    (hνK_eq : ∀ z : ℂ, νK z = ν z) (hμK_eq : ∀ z : ℂ, μK z = μ z) (hp : 1 < p) (hp_top : p ≠ ⊤)
    {φ : Λ' →+ ZMod 2} (hφ : torusTwistSign A' hν' hμ' hp hp_top φ ≠ 0)
    (hφK : torusTwistSign A' hν' hμ' hp hp_top φ =
      ∏ᶠ ψ ∈ {ψ : K →+ ZMod 2 | ψ.comp (AddSubgroup.inclusion hΛ'K) = φ},
        torusTwistSign AK hνK hμK hp hp_top ψ) :
    torusTwistSign A' hν' hμ' hp hp_top φ =
      ∏ᶠ χ ∈ {χ : Λ →+ ZMod 2 | χ.comp (AddSubgroup.inclusion hΛ) = φ},
        torusTwistSign A hν hμ hp hp_top χ := by
  -- Finitely many sign characters of `K` restrict to `φ`, and since their product of signs is
  -- nonzero, so is each factor.
  set T := {ψ : K →+ ZMod 2 | ψ.comp (AddSubgroup.inclusion hΛ'K) = φ}
  have hT : T.Finite := by
    have : (AddSubgroup.inclusion hΛ'K).range.FiniteIndex := by
      rw [AddSubgroup.inclusion_range]
      have := AddSubgroup.relIndex_mul_relIndex Λ' K Λ hΛ'K hKΛ
      exact ⟨left_ne_zero_of_mul (this ▸ hΛfin)⟩
    exact AddMonoidHom.finite_setOf_comp_eq _ φ
  have hne : ∀ ψ ∈ T, torusTwistSign AK hνK hμK hp hp_top ψ ≠ 0 := by
    intro ψ hψ h0
    refine hφ (hφK.trans ?_)
    rw [finprod_mem_def]
    exact finprod_eq_zero _ ψ (by rw [Set.mulIndicator_of_mem hψ, h0])
      (hT.subset Set.mulSupport_mulIndicator_subset)
  -- Each factor is the product of the signs of `ℂ ⧸ Λ` over the sign characters restricting to it,
  -- and regrouping these by their restrictions to `K` gives the product over those restricting to
  -- `φ`.
  have hres (χ : Λ →+ ZMod 2) : (χ.comp (AddSubgroup.inclusion hKΛ)).comp
      (AddSubgroup.inclusion hΛ'K) = χ.comp (AddSubgroup.inclusion hΛ) :=
    AddMonoidHom.ext fun x ↦ congrArg χ (Subtype.ext (by simp only [AddSubgroup.coe_inclusion]))
  have : (AddSubgroup.inclusion hΛ).range.FiniteIndex := by
    rw [AddSubgroup.inclusion_range]
    exact ⟨hΛfin⟩
  rw [hφK, finprod_mem_congr rfl fun ψ hψ ↦ torusTwistSign_eq_finprod_of_eq_map_ker A AK hν hμ
    hνK hμK hK hKΛ hι hνK_eq hμK_eq hp hp_top (hne ψ hψ)]
  refine (finprod_mem_fiberwise (fun χ : Λ →+ ZMod 2 ↦ χ.comp (AddSubgroup.inclusion hKΛ)) T _
    ?_).trans (finprod_mem_congr (Set.ext fun χ ↦ ?_) fun _ _ ↦ rfl)
  · refine ((AddMonoidHom.finite_setOf_comp_eq (AddSubgroup.inclusion hΛ) φ).subset
      fun χ hχ ↦ ?_).inter_of_left _
    rwa [Set.mem_preimage, Set.mem_ofPred_eq, hres] at hχ
  · rw [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_ofPred_eq, hres]

include hν hμ in
/-- **The base case: covers of odd degree.** On a cover of odd degree, a sign character `φ` of `Λ'`
is the restriction of exactly one sign character `χ` of `Λ`, and at a nondegenerate twist the
twisted sign at `φ` is that of `χ`, the product over the singleton of sign characters restricting
to `φ`. -/
private theorem torusTwistSign_eq_finprod_of_odd_relIndex [IsZLattice ℝ Λ.toIntSubmodule]
    [IsZLattice ℝ Λ'.toIntSubmodule] (hΛ : Λ' ≤ Λ) (hodd : Odd (Λ'.relIndex Λ))
    (hν'_eq : ∀ z : ℂ, ν' z = ν z) (hμ'_eq : ∀ z : ℂ, μ' z = μ z) (hp : 1 < p) (hp_top : p ≠ ⊤)
    {φ : Λ' →+ ZMod 2} (hφ : torusTwistSign A' hν' hμ' hp hp_top φ ≠ 0) :
    torusTwistSign A' hν' hμ' hp hp_top φ =
      ∏ᶠ χ ∈ {χ : Λ →+ ZMod 2 | χ.comp (AddSubgroup.inclusion hΛ) = φ},
        torusTwistSign A hν hμ hp hp_top χ := by
  set e := (AddSubgroup.addSubgroupOfEquivOfLe hΛ).toAddMonoidHom
  have hres (χ : Λ →+ ZMod 2) :
      (χ.comp (AddSubgroup.inclusion hΛ)).comp e = χ.domRestrict (Λ'.addSubgroupOf Λ) :=
    AddMonoidHom.ext fun x ↦ congrArg χ (Subtype.ext rfl)
  -- `φ` is the restriction of a sign character `χ` of `Λ`, since restriction is bijective.
  obtain ⟨χ, hχ⟩ := (AddMonoidHom.domRestrictHom_zmod_bijective_of_coprime
    (Λ'.addSubgroupOf Λ) (Nat.coprime_two_right.2 hodd)).2 (φ.comp e)
  obtain rfl : χ.comp (AddSubgroup.inclusion hΛ) = φ := by
    refine AddMonoidHom.ext fun x ↦ ?_
    obtain ⟨y, rfl⟩ := (AddSubgroup.addSubgroupOfEquivOfLe hΛ).surjective x
    exact (DFunLike.congr_fun (hres χ) y).trans (DFunLike.congr_fun hχ y)
  calc torusTwistSign A' hν' hμ' hp hp_top (χ.comp (AddSubgroup.inclusion hΛ))
      = torusTwistSign A hν hμ hp hp_top χ :=
        torusTwistSign_comp_inclusion_of_odd_relIndex A A' hν hμ hν' hμ' hΛ hodd hν'_eq hμ'_eq hp
          hp_top hφ
    _ = coverTwistSign (Λ'.addSubgroupOf Λ) (torusTwistSign A hν hμ hp hp_top)
          ((χ.comp (AddSubgroup.inclusion hΛ)).comp e) := by
        rw [hres, coverTwistSign_domRestrict_of_odd_index hodd]
    _ = _ := coverTwistSign_addSubgroupOf hΛ _ _

include hν hμ in
/-- The product form of `TauCeti.torusTwistSign_eq_coverTwistSign`, proved by strong induction on
the degree: a cover of even degree factors through a double cover, and a cover of odd degree is the
base case `torusTwistSign_eq_finprod_of_odd_relIndex`. -/
private theorem torusTwistSign_eq_finprod [IsZLattice ℝ Λ.toIntSubmodule]
    [IsZLattice ℝ Λ'.toIntSubmodule] (hΛ : Λ' ≤ Λ) (hν'_eq : ∀ z : ℂ, ν' z = ν z)
    (hμ'_eq : ∀ z : ℂ, μ' z = μ z) (hp : 1 < p) (hp_top : p ≠ ⊤) {φ : Λ' →+ ZMod 2}
    (hφ : torusTwistSign A' hν' hμ' hp hp_top φ ≠ 0) :
    torusTwistSign A' hν' hμ' hp hp_top φ =
      ∏ᶠ χ ∈ {χ : Λ →+ ZMod 2 | χ.comp (AddSubgroup.inclusion hΛ) = φ},
        torusTwistSign A hν hμ hp hp_top χ := by
  obtain ⟨d, hd⟩ : ∃ d, Λ'.relIndex Λ = d := ⟨_, rfl⟩
  induction d using Nat.strong_induction_on generalizing Λ with
  | _ d ih =>
  have hd0 : Λ'.relIndex Λ ≠ 0 := by
    simpa using IsZLattice.relIndex_ne_zero_of_le (AddSubgroup.toIntSubmodule.monotone hΛ)
  rcases Nat.even_or_odd d with heven | hodd
  · -- `ℂ ⧸ Λ'` covers a double cover `ℂ ⧸ K`, `K = ker ι`, of `ℂ ⧸ Λ` with degree `d / 2`.
    obtain ⟨ι, hι, hΛ'K, hK2⟩ := AddMonoidHom.exists_ne_zero_le_map_ker_zmod_of_dvd_relIndex
      (p := 2) hΛ hd0 (hd ▸ heven.two_dvd)
    set K : AddSubgroup ℂ := ι.ker.map Λ.subtype
    have hKΛ : K ≤ Λ := AddSubgroup.map_subtype_le _
    have hdK : Λ'.relIndex K * 2 = d := by
      rw [← hK2, AddSubgroup.relIndex_mul_relIndex Λ' K Λ hΛ'K hKΛ, hd]
    have hK0 : K.relIndex Λ ≠ 0 := by rw [hK2]; norm_num
    have : DiscreteTopology K := .of_subset ‹DiscreteTopology Λ› hKΛ
    have : IsZLattice ℝ K.toIntSubmodule :=
      IsZLattice.of_relIndex_ne_zero (L₂ := Λ.toIntSubmodule) hK0
    -- The coefficients pulled back to `ℂ ⧸ K`, for any atlas of `ℂ ⧸ K`.
    let AK : FiniteBundleAtlas ℂ (ℂ ⧸ K) ℂ (Trivial (ℂ ⧸ K) ℂ) :=
      Classical.choice FiniteBundleAtlas.nonempty
    have hq := (AddSubgroup.isLocalDiffeomorph_quotientMapOfLE K hKΛ (I := 𝓘(ℝ, ℂ))
      (n := ∞)).contMDiff
    have hνK_eq (z : ℂ) : (ν ∘ AddSubgroup.quotientMapOfLE hKΛ) z = ν z := by
      rw [Function.comp_apply, AddSubgroup.quotientMapOfLE_apply_mk]
    have hμK_eq (z : ℂ) : (μ ∘ AddSubgroup.quotientMapOfLE hKΛ) z = μ z := by
      rw [Function.comp_apply, AddSubgroup.quotientMapOfLE_apply_mk]
    -- By induction, the sign at `φ` is the product of the signs of `ℂ ⧸ K` restricting to `φ`.
    exact torusTwistSign_eq_finprod_of_le_map_ker A A' hν hμ hν' hμ' rfl hKΛ hΛ'K hΛ hd0 hι AK
      (hν.comp hq) (hμ.comp hq) hνK_eq hμK_eq hp hp_top hφ
      (ih _ (by omega) (A := AK) (hν := hν.comp hq) (hμ := hμ.comp hq) (hΛ := hΛ'K)
        (hν'_eq := fun z ↦ (hν'_eq z).trans (hνK_eq z).symm)
        (hμ'_eq := fun z ↦ (hμ'_eq z).trans (hμK_eq z).symm) rfl)
  · -- On a cover of odd degree the sign is that of the unique sign character restricting to `φ`.
    exact torusTwistSign_eq_finprod_of_odd_relIndex A A' hν hμ hν' hμ' hΛ (hd ▸ hodd) hν'_eq
      hμ'_eq hp hp_top hφ

include hν hμ in
/-- **The determinant signs of the finite covers of a torus.** Let `Λ` be a full lattice and
`Λ' ≤ Λ` a full sublattice, so that `ℂ ⧸ Λ'` is a cover of the torus `ℂ ⧸ Λ` of finite degree, and
let the coefficients `ν'`, `μ'` on `ℂ ⧸ Λ'` be pulled back from `ν`, `μ` on `ℂ ⧸ Λ`, as for the
normal operator of a torus covered by `ℂ ⧸ Λ'`. For `1 < p < ∞` and a sign character `φ` of `Λ'`
at which the twisted operator of the cover is nondegenerate, its twisted determinant sign
(`TauCeti.torusTwistSign`) is the sign `TauCeti.coverTwistSign` prescribes from the twisted signs of
`ℂ ⧸ Λ`,

`s' φ = ∏ s χ`, over the sign characters `χ` of `Λ` restricting to `φ`,

with the sign characters of `Λ'` read as those of the subgroup `Λ'.addSubgroupOf Λ` of `Λ`. The
hypothesis `s' φ ≠ 0` is used: an intermediate twist that is not a restriction contributes `0`
rather than `+` when it is degenerate, so the statement may fail at a degenerate `φ`. -/
theorem torusTwistSign_eq_coverTwistSign [IsZLattice ℝ Λ.toIntSubmodule]
    [IsZLattice ℝ Λ'.toIntSubmodule] (hΛ : Λ' ≤ Λ) (hν'_eq : ∀ z : ℂ, ν' z = ν z)
    (hμ'_eq : ∀ z : ℂ, μ' z = μ z) (hp : 1 < p) (hp_top : p ≠ ⊤) {φ : Λ' →+ ZMod 2}
    (hφ : torusTwistSign A' hν' hμ' hp hp_top φ ≠ 0) :
    torusTwistSign A' hν' hμ' hp hp_top φ =
      coverTwistSign (Λ'.addSubgroupOf Λ) (torusTwistSign A hν hμ hp hp_top)
        (φ.comp (AddSubgroup.addSubgroupOfEquivOfLe hΛ).toAddMonoidHom) := by
  rw [coverTwistSign_addSubgroupOf]
  exact torusTwistSign_eq_finprod A A' hν hμ hν' hμ' hΛ hν'_eq hμ'_eq hp hp_top hφ

end TauCeti
