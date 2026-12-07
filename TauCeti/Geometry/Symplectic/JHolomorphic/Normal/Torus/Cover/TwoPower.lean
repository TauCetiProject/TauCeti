/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.TwistSign
public import TauCeti.Geometry.Symplectic.JHolomorphic.SignCharacter.Cover
import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.DoubleCover

/-!
# The determinant signs of the covers of a torus of degree a power of two

In Taubes's count of pseudoholomorphic curves, a square-zero torus `C = ℂ ⧸ Λ` may occur with
multiplicity, and its multiple covers enter through the determinant signs of the normal operator
`∂bar + ν + μ conj` pulled back to the unbranched covers `C' = ℂ ⧸ Λ'`, twisted by the sign
characters `φ : Λ' → ℤ/2` of the cover (`TauCeti.torusTwistSign`). The splitting of the flat
bundle of `φ` pushed forward to `C` prescribes these signs in terms of those of `C`: the sign of
`φ` should be `∏ s χ` over the sign characters `χ` of `Λ` restricting to `φ`
(`TauCeti.coverTwistSign`). For double covers the restricted twists are compared in
`TauCeti.torusTwistSign_comp_inclusion_map_ker`, and the other twists have no negative sign
(`TauCeti.detLineSign_torusCanonicalDetLineOrientation_ne_neg_one_of_eq_map_ker`).

This file proves the prescription for every cover of degree a power of two, at every
nondegenerate twist (`TauCeti.torusTwistSign_eq_coverTwistSign_of_relIndex_eq_two_pow`). Such a
cover factors through a double cover `ℂ ⧸ K` of `C`, `K` the kernel of a nonzero sign character
(`AddMonoidHom.exists_ne_zero_le_ker_zmod_of_dvd_index`), and `ℂ ⧸ Λ'` is a cover of `ℂ ⧸ K` of
half the degree. By induction on the degree, the sign of `φ` is the product of the signs on
`ℂ ⧸ K` of the sign characters `ψ` of `K` restricting to `φ`. None of these vanishes, since the
product does not; so each is the product of the signs of the sign characters of `Λ` restricting to
`ψ`, by the comparison on double covers. Grouping the sign characters of `Λ` restricting to `φ` by
their restrictions to `K` (`AddMonoidHom.finprod_mem_setOf_comp_eq_comp`) gives the prescribed
product. The nondegeneracy hypothesis enters because a twist of `ℂ ⧸ K` that is no restriction is
only known to have sign `1` or `0`; when it is degenerate, so are the twists of the cover
restricting it, while their prescribed sign can be `1`.

Covers of degree `2 ^ k` include the cover `ℂ ⧸ 2Λ` of degree four, whose untwisted sign
`TauCeti.detLineSign_torusCanonicalDetLineOrientation_of_eq_two_smul` computes without the
nondegeneracy hypothesis. Covers of odd degree do not factor through double covers, and are not
treated here.

## Main results

* `TauCeti.torusTwistSign_eq_coverTwistSign_of_relIndex_eq_two_pow`: the twisted determinant
  signs of a cover of degree `2 ^ k` are the signs that `TauCeti.coverTwistSign` prescribes, at
  every nondegenerate twist.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  **44** (1996), 818–893.
-/

public section

noncomputable section

open Bundle MeasureTheory Complex
open scoped Manifold ContDiff ENNReal Real

namespace TauCeti

variable {Λ Λ' : AddSubgroup ℂ} [DiscreteTopology Λ] [DiscreteTopology Λ'] {p : ℝ≥0∞}
  [Fact (1 ≤ p)] {ν μ : ℂ ⧸ Λ → ℂ} {ν' μ' : ℂ ⧸ Λ' → ℂ}
  (A : FiniteBundleAtlas ℂ (ℂ ⧸ Λ) ℂ (Trivial (ℂ ⧸ Λ) ℂ))
  (A' : FiniteBundleAtlas ℂ (ℂ ⧸ Λ') ℂ (Trivial (ℂ ⧸ Λ') ℂ))
  (hν : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν) (hμ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ)
  (hν' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν') (hμ' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ')

omit [DiscreteTopology Λ] [DiscreteTopology Λ'] in
/-- The signs that `TauCeti.coverTwistSign` prescribes to the cover `ℂ ⧸ Λ'` of `ℂ ⧸ Λ`, read on
the sign characters `φ` of `Λ'`: the sign of `φ` is the product of the signs of the sign
characters of `Λ` restricting to `φ`. -/
private theorem coverTwistSign_addSubgroupOf (hΛ : Λ' ≤ Λ) (s : (Λ →+ ZMod 2) → SignType)
    (φ : Λ' →+ ZMod 2) :
    coverTwistSign (Λ'.addSubgroupOf Λ) s
        (φ.comp (AddSubgroup.addSubgroupOfEquivOfLe hΛ).toAddMonoidHom) =
      ∏ᶠ χ ∈ {χ : Λ →+ ZMod 2 | χ.comp (AddSubgroup.inclusion hΛ) = φ}, s χ := by
  rw [coverTwistSign_def]
  refine finprod_mem_congr (Set.ext fun χ ↦ ?_) fun _ _ ↦ rfl
  -- Restriction to `Λ' ∩ Λ` is restriction to `Λ'`, read through `Λ' ∩ Λ ≃ Λ'`.
  have h : χ.domRestrict (Λ'.addSubgroupOf Λ) = (χ.comp (AddSubgroup.inclusion hΛ)).comp
      (AddSubgroup.addSubgroupOfEquivOfLe hΛ).toAddMonoidHom := AddMonoidHom.ext fun _ ↦ rfl
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, h, AddMonoidHom.cancel_right
    (f := (AddSubgroup.addSubgroupOfEquivOfLe hΛ).toAddMonoidHom)
    (AddSubgroup.addSubgroupOfEquivOfLe hΛ).surjective]

omit [DiscreteTopology Λ] in
/-- Restriction to the double cover `ℂ ⧸ ker ι` of `ℂ ⧸ Λ`, read through
`ker ι ≃ ι.ker.map Λ.subtype`, is restriction to `ker ι`. -/
private theorem comp_inclusion_map_ker_comp_equivMapOfInjective (ι χ : Λ →+ ZMod 2) :
    (χ.comp (AddSubgroup.inclusion (AddSubgroup.map_subtype_le ι.ker))).comp
        (ι.ker.equivMapOfInjective Λ.subtype Λ.subtype_injective).toAddMonoidHom =
      χ.domRestrict ι.ker :=
  AddMonoidHom.ext fun _ ↦ rfl

omit [DiscreteTopology Λ] in
/-- The sign characters of `Λ` restricting to the double cover `ℂ ⧸ ker ι` like `χ₀` are `χ₀` and
`χ₀ + ι`. -/
private theorem setOf_comp_inclusion_map_ker_eq {ι : Λ →+ ZMod 2} (hι : ι ≠ 0)
    (χ₀ : Λ →+ ZMod 2) :
    {χ : Λ →+ ZMod 2 | χ.comp (AddSubgroup.inclusion (AddSubgroup.map_subtype_le ι.ker)) =
      χ₀.comp (AddSubgroup.inclusion (AddSubgroup.map_subtype_le ι.ker))} = {χ₀, χ₀ + ι} := by
  ext χ
  rw [Set.mem_ofPred_eq, ← AddMonoidHom.cancel_right
      (f := (ι.ker.equivMapOfInjective Λ.subtype Λ.subtype_injective).toAddMonoidHom)
      (ι.ker.equivMapOfInjective Λ.subtype Λ.subtype_injective).surjective,
    comp_inclusion_map_ker_comp_equivMapOfInjective,
    comp_inclusion_map_ker_comp_equivMapOfInjective,
    AddMonoidHom.domRestrict_ker_eq_domRestrict_ker_iff_zmod_two hι, Set.mem_insert_iff,
    Set.mem_singleton_iff]

include hν hμ in
/-- **The double cover.** On the double cover `ℂ ⧸ ker ι` carrying the pulled-back operator, the
twisted determinant sign at every nondegenerate twist `ψ` is the product of the twisted signs of
the torus at the sign characters restricting to `ψ`: `s χ₀ * s (χ₀ + ι)` if `ψ` is the restriction
of `χ₀`, and `1` if it is no restriction. -/
private theorem torusTwistSign_eq_finprod_of_map_ker [IsZLattice ℝ Λ.toIntSubmodule]
    {ι : Λ →+ ZMod 2} (hι : ι ≠ 0) [DiscreteTopology (ι.ker.map Λ.subtype)]
    [IsZLattice ℝ (ι.ker.map Λ.subtype).toIntSubmodule]
    (A₁ : FiniteBundleAtlas ℂ (ℂ ⧸ ι.ker.map Λ.subtype) ℂ (Trivial (ℂ ⧸ ι.ker.map Λ.subtype) ℂ))
    (hν₁ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
      (ν ∘ AddSubgroup.quotientMapOfLE (AddSubgroup.map_subtype_le ι.ker)))
    (hμ₁ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
      (μ ∘ AddSubgroup.quotientMapOfLE (AddSubgroup.map_subtype_le ι.ker)))
    (hp : 1 < p) (hp_top : p ≠ ⊤) {ψ : ι.ker.map Λ.subtype →+ ZMod 2}
    (hψ : torusTwistSign A₁ hν₁ hμ₁ hp hp_top ψ ≠ 0) :
    torusTwistSign A₁ hν₁ hμ₁ hp hp_top ψ =
      ∏ᶠ χ ∈ {χ : Λ →+ ZMod 2 |
        χ.comp (AddSubgroup.inclusion (AddSubgroup.map_subtype_le ι.ker)) = ψ},
        torusTwistSign A hν hμ hp hp_top χ := by
  set e := ι.ker.equivMapOfInjective Λ.subtype Λ.subtype_injective
  by_cases hres :
      ∃ χ₀ : Λ →+ ZMod 2, χ₀.comp (AddSubgroup.inclusion (AddSubgroup.map_subtype_le ι.ker)) = ψ
  · -- `ψ` is the restriction of `χ₀` and of `χ₀ + ι` only.
    obtain ⟨χ₀, rfl⟩ := hres
    rw [torusTwistSign_comp_inclusion_map_ker A hν hμ hι A₁ hν₁ hμ₁ χ₀ hp hp_top,
      setOf_comp_inclusion_map_ker_eq hι, finprod_mem_pair (left_ne_add.2 hι)]
  -- `ψ` is no restriction, so its sign is not `-1`; it is not `0` either.
  rw [Set.eq_empty_of_forall_notMem (s := {χ : Λ →+ ZMod 2 |
    χ.comp (AddSubgroup.inclusion (AddSubgroup.map_subtype_le ι.ker)) = ψ})
    fun χ hχ ↦ hres ⟨χ, hχ⟩, finprod_mem_empty]
  have hψ₁ : torusTwistSign A₁ hν₁ hμ₁ hp hp_top ψ ≠ -1 := by
    rw [torusTwistSign_def]
    refine detLineSign_torusCanonicalDetLineOrientation_ne_neg_one_of_eq_map_ker A₁ hν _ _ rfl
      (φ := ψ.comp e.toAddMonoidHom) (fun χ hχ ↦ hres ⟨χ, ?_⟩) (signCharacterLift ψ)
      (fun g ↦ by
        have h := cexp_signCharacterLift ψ (e g)
        rw [AddSubgroup.coe_subtype, AddSubgroup.coe_equivMapOfInjective_apply] at h
        simpa using h)
      (fun z ↦ by rw [Function.comp_apply, AddSubgroup.quotientMapOfLE_apply_mk])
      (fun z ↦ by
        rw [Function.comp_apply, AddSubgroup.quotientMapOfLE_apply_mk, torusLinearPhase_mk])
      hp hp_top
    rwa [← AddMonoidHom.cancel_right (f := e.toAddMonoidHom) e.surjective,
      comp_inclusion_map_ker_comp_equivMapOfInjective]
  exact (by decide : ∀ a : SignType, a ≠ 0 → a ≠ -1 → a = 1) _ hψ hψ₁

include hν hμ in
/-- **The cover of degree one.** If `Λ'` has index one in `Λ`, the two tori and their operators
coincide, and so do their twisted determinant signs. -/
private theorem torusTwistSign_eq_finprod_of_relIndex_eq_one [IsZLattice ℝ Λ.toIntSubmodule]
    [IsZLattice ℝ Λ'.toIntSubmodule] (hΛ : Λ' ≤ Λ) (hk : Λ'.relIndex Λ = 1)
    (hν'_eq : ∀ z : ℂ, ν' z = ν z) (hμ'_eq : ∀ z : ℂ, μ' z = μ z) (hp : 1 < p) (hp_top : p ≠ ⊤)
    (φ : Λ' →+ ZMod 2) :
    torusTwistSign A' hν' hμ' hp hp_top φ =
      ∏ᶠ χ ∈ {χ : Λ →+ ZMod 2 | χ.comp (AddSubgroup.inclusion hΛ) = φ},
        torusTwistSign A hν hμ hp hp_top χ := by
  obtain rfl : Λ = Λ' := le_antisymm (AddSubgroup.relIndex_eq_one.1 hk) hΛ
  obtain rfl : ν = ν' := funext fun x ↦ by
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact (hν'_eq z).symm
  obtain rfl : μ = μ' := funext fun x ↦ by
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact (hμ'_eq z).symm
  have hset : {χ : Λ →+ ZMod 2 | χ.comp (AddSubgroup.inclusion hΛ) = φ} = {φ} := by
    ext χ
    rw [Set.mem_ofPred_eq, Set.mem_singleton_iff,
      show χ.comp (AddSubgroup.inclusion hΛ) = χ from AddMonoidHom.ext fun _ ↦ rfl]
  rw [hset, finprod_mem_singleton]
  exact congrFun (torusTwistSign_eq_of_atlas A hν hμ A' hp hp_top) φ

include hν hμ in
/-- The determinant signs of a cover of degree `2 ^ k`, as products over the sign characters of
`Λ`: `TauCeti.torusTwistSign_eq_coverTwistSign_of_relIndex_eq_two_pow` before these products are
read through `TauCeti.coverTwistSign`. The cover factors through a double cover `ℂ ⧸ K`; by
induction the sign of `φ` is the product of the signs on `ℂ ⧸ K` of the sign characters `ψ` of `K`
restricting to `φ`, none of which vanishes, and each of these is a product over the sign characters
of `Λ` restricting to `ψ`. -/
private theorem torusTwistSign_eq_finprod_of_relIndex_eq_two_pow
    [IsZLattice ℝ Λ.toIntSubmodule] [IsZLattice ℝ Λ'.toIntSubmodule] (hΛ : Λ' ≤ Λ) {k : ℕ}
    (hk : Λ'.relIndex Λ = 2 ^ k) (hν'_eq : ∀ z : ℂ, ν' z = ν z) (hμ'_eq : ∀ z : ℂ, μ' z = μ z)
    (hp : 1 < p) (hp_top : p ≠ ⊤) {φ : Λ' →+ ZMod 2}
    (hφ : torusTwistSign A' hν' hμ' hp hp_top φ ≠ 0) :
    torusTwistSign A' hν' hμ' hp hp_top φ =
      ∏ᶠ χ ∈ {χ : Λ →+ ZMod 2 | χ.comp (AddSubgroup.inclusion hΛ) = φ},
        torusTwistSign A hν hμ hp hp_top χ := by
  induction k generalizing Λ with
  | zero =>
    exact torusTwistSign_eq_finprod_of_relIndex_eq_one A A' hν hμ hν' hμ' hΛ (by simpa using hk)
      hν'_eq hμ'_eq hp hp_top φ
  | succ k ih =>
    obtain ⟨ι, hι, hΛ'K, hk₁, hKΛ⟩ :=
      AddMonoidHom.exists_ne_zero_le_map_ker_zmod_two_of_relIndex_eq_two_pow_succ hΛ hk
    have hK := AddSubgroup.map_subtype_le (H := Λ) ι.ker
    -- The double cover `ℂ ⧸ K`, `K = ker ι`, is a full lattice carrying the pulled-back operator.
    have : DiscreteTopology (ι.ker.map Λ.subtype) := .of_subset ‹DiscreteTopology Λ› hK
    have hKΛ₀ : (ι.ker.map Λ.subtype).relIndex Λ ≠ 0 := by
      rw [hKΛ]
      exact two_ne_zero
    have : IsZLattice ℝ (ι.ker.map Λ.subtype).toIntSubmodule :=
      IsZLattice.of_relIndex_ne_zero (L₂ := Λ.toIntSubmodule) hKΛ₀
    let A₁ : FiniteBundleAtlas ℂ (ℂ ⧸ ι.ker.map Λ.subtype) ℂ
        (Trivial (ℂ ⧸ ι.ker.map Λ.subtype) ℂ) := Classical.choice FiniteBundleAtlas.nonempty
    have hq := (AddSubgroup.isLocalDiffeomorph_quotientMapOfLE _ hK (I := 𝓘(ℝ, ℂ))
      (n := ∞)).contMDiff
    have hq_mk (f : ℂ ⧸ Λ → ℂ) (z : ℂ) : (f ∘ AddSubgroup.quotientMapOfLE hK) z = f z := by
      rw [Function.comp_apply, AddSubgroup.quotientMapOfLE_apply_mk]
    have hK₁ := ih A₁ (hν.comp hq) (hμ.comp hq) hΛ'K hk₁
      (fun z ↦ (hν'_eq z).trans (hq_mk ν z).symm) (fun z ↦ (hμ'_eq z).trans (hq_mk μ z).symm)
    -- Group the sign characters of `Λ` restricting to `φ` by their restrictions `ψ` to `K`.
    have : (ι.ker.map Λ.subtype).IsFiniteRelIndex Λ := ⟨hKΛ₀⟩
    have : Λ'.IsFiniteRelIndex (ι.ker.map Λ.subtype) := ⟨by rw [hk₁]; positivity⟩
    have : (AddSubgroup.inclusion hK).range.FiniteIndex := by
      rw [AddSubgroup.inclusion_range]
      infer_instance
    have : (AddSubgroup.inclusion hΛ'K).range.FiniteIndex := by
      rw [AddSubgroup.inclusion_range]
      infer_instance
    rw [hK₁, show AddSubgroup.inclusion hΛ =
        (AddSubgroup.inclusion hK).comp (AddSubgroup.inclusion hΛ'K) from rfl,
      ← AddMonoidHom.finprod_mem_setOf_comp_eq_comp]
    refine finprod_mem_congr rfl fun ψ hψ ↦
      torusTwistSign_eq_finprod_of_map_ker A hν hμ hι A₁ _ _ hp hp_top fun h0 ↦ hφ ?_
    -- A vanishing sign on `ℂ ⧸ K` would make the sign of `φ` vanish.
    have hfin := AddMonoidHom.finite_setOf_comp_eq (AddSubgroup.inclusion hΛ'K) φ
    rw [hK₁, finprod_mem_eq_finite_toFinset_prod _ hfin]
    exact Finset.prod_eq_zero (hfin.mem_toFinset.2 hψ) h0

include hν hμ in
/-- **The twisted determinant signs of a cover of degree a power of two.** Let `Λ' ≤ Λ` be full
lattices with `[Λ : Λ'] = 2 ^ k`, so that `ℂ ⧸ Λ'` is a cover of degree `2 ^ k` of the torus
`ℂ ⧸ Λ`, and let the coefficients `ν'`, `μ'` on `ℂ ⧸ Λ'` be pulled back from `ν`, `μ` on `ℂ ⧸ Λ`,
as for the normal operator `∂bar + ν + μ conj` of a torus covered by `ℂ ⧸ Λ'`. For `1 < p < ∞`,
at every sign character `φ` of `Λ'` at which the twisted operator of the cover is nondegenerate,
its twisted determinant sign (`TauCeti.torusTwistSign`) is the sign that
`TauCeti.coverTwistSign` prescribes from the twisted determinant signs `s` of the torus:

`s'(φ) = ∏ s(χ)`, over the sign characters `χ` of `Λ` restricting to `φ`,

the empty product being `1`. The sign characters of `Λ'` are read on `Λ'.addSubgroupOf Λ` through
`AddSubgroup.addSubgroupOfEquivOfLe`. At a degenerate twist the sign of the cover is `0`, while the
prescribed sign need not be. -/
theorem torusTwistSign_eq_coverTwistSign_of_relIndex_eq_two_pow
    [IsZLattice ℝ Λ.toIntSubmodule] [IsZLattice ℝ Λ'.toIntSubmodule] (hΛ : Λ' ≤ Λ) {k : ℕ}
    (hk : Λ'.relIndex Λ = 2 ^ k) (hν'_eq : ∀ z : ℂ, ν' z = ν z) (hμ'_eq : ∀ z : ℂ, μ' z = μ z)
    (hp : 1 < p) (hp_top : p ≠ ⊤) {φ : Λ' →+ ZMod 2}
    (hφ : torusTwistSign A' hν' hμ' hp hp_top φ ≠ 0) :
    torusTwistSign A' hν' hμ' hp hp_top φ =
      coverTwistSign (Λ'.addSubgroupOf Λ) (torusTwistSign A hν hμ hp hp_top)
        (φ.comp (AddSubgroup.addSubgroupOfEquivOfLe hΛ).toAddMonoidHom) := by
  rw [coverTwistSign_addSubgroupOf]
  exact torusTwistSign_eq_finprod_of_relIndex_eq_two_pow A A' hν hμ hν' hμ' hΛ hk hν'_eq hμ'_eq
    hp hp_top hφ

end TauCeti
