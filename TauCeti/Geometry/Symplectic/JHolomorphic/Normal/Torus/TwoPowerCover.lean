/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.DoubleCover
public import TauCeti.Geometry.Symplectic.JHolomorphic.SignCharacter.Cover
import TauCeti.Algebra.Module.ZLattice.Basic
import TauCeti.Geometry.Manifold.Algebra.Quotient
import TauCeti.GroupTheory.Index.DomRestrict
import TauCeti.LinearAlgebra.FreeModule.Int

/-!
# The twisted determinant signs of the covers of a torus of degree a power of two

Let `C = ℂ ⧸ Λ` be a torus and `D = ∂bar + ν + μ conj` the normal Cauchy–Riemann operator of an
embedded pseudoholomorphic torus in a `Λ`-periodic unitary frame of its normal line. In Taubes's
count of pseudoholomorphic curves a square-zero torus may occur with multiplicity, and its weight
is read off the labels of the tori covering it: the determinant signs of the normal operators of
the unbranched covers `C' = ℂ ⧸ Λ'`, `Λ' ⊆ Λ` of finite index, twisted by the sign characters of
`Λ'`. The splitting of the flat bundles along the cover prescribes these signs from the twisted
signs `s = TauCeti.torusTwistSign` of `C`: the sign of a sign character `φ` of `Λ'` should be
the product of the `s χ` over the sign characters `χ` of `Λ` restricting to `φ`
(`TauCeti.coverTwistSign`).

This file proves this for every cover whose degree `[Λ : Λ']` is a power of two: if the operator
of `C'` twisted by `φ` is nondegenerate, then its determinant sign is the prescribed one
(`TauCeti.torusTwistSign_eq_coverTwistSign_of_relIndex_eq_two_pow`),

`s'(φ) = ∏ s χ`, over the sign characters `χ` of `Λ` with `χ|Λ' = φ`.

The proof climbs a tower of double covers. A subgroup `Λ'` of index `2 ^ (k + 1)` lies in the
kernel `Λ₁` of a nonzero sign character `ι` of `Λ`
(`AddMonoidHom.exists_ne_zero_le_map_ker_zmod_of_dvd_relIndex`), and `Λ'` has index
`2 ^ k` in `Λ₁`. On the double cover `ℂ ⧸ Λ₁` defined by `ι`, every twisted sign at nondegenerate
data is the prescribed one: the twist by the restriction of `χ` has sign `s χ * s (χ + ι)`
(`TauCeti.torusTwistSign_comp_inclusion_map_ker`), and a twist by a sign character that is not a
restriction has sign `1` or `0`
(`TauCeti.detLineSign_torusCanonicalDetLineOrientation_ne_neg_one_of_eq_map_ker`), hence `1`, the
empty product, when it is nondegenerate. A twisted sign of `C'` that does not vanish is a product
of twisted signs of `ℂ ⧸ Λ₁` by induction, all of which are then nonzero, and the sign characters
of `Λ` restricting to `φ` are partitioned according to their restrictions to `Λ₁`
(`AddMonoidHom.finprod_mem_comp_inclusion_comp_inclusion`).

For the restricted characters of a double cover and for the untwisted operator of the cover by
`2Λ` of degree four, the comparison holds without nondegeneracy
(`TauCeti.detLineSign_torusCanonicalDetLineOrientation_of_eq_map_ker_of_domRestrict`,
`TauCeti.detLineSign_torusCanonicalDetLineOrientation_of_eq_two_smul`). The nondegeneracy enters
at the characters of the intermediate double covers that are not restrictions: they are prescribed
the sign `+`, and their determinant sign is known only to be `1` or `0`. Nondegeneracy at `φ`
forces every twisted sign of the tower that enters the product to be nonzero, whether or not `φ`
itself is a restriction. With the theorem, the label
`(s' 0, TauCeti.twistIndex s')` of a cover of degree a power of two on which every twist is
nondegenerate is computed by the cover lemmas of
`TauCeti.Geometry.Symplectic.JHolomorphic.SignCharacter.Cover`.

## Main results

* `TauCeti.torusTwistSign_eq_coverTwistSign_of_relIndex_eq_two_pow`: on a cover of degree a power
  of two, each nondegenerate twisted determinant sign is the sign prescribed by
  `TauCeti.coverTwistSign`.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  **44** (1996), 818–893.
-/

public section

noncomputable section

open Bundle Complex
open scoped Manifold ContDiff ENNReal Real

namespace TauCeti

section DeterminantSign

variable {Λ Λ' : AddSubgroup ℂ} [DiscreteTopology Λ] [DiscreteTopology Λ'] {p : ℝ≥0∞}
  [Fact (1 ≤ p)] {ν μ : ℂ ⧸ Λ → ℂ} {ν' μ' : ℂ ⧸ Λ' → ℂ}
  (A : FiniteBundleAtlas ℂ (ℂ ⧸ Λ) ℂ (Trivial (ℂ ⧸ Λ) ℂ))
  (A' : FiniteBundleAtlas ℂ (ℂ ⧸ Λ') ℂ (Trivial (ℂ ⧸ Λ') ℂ))
  (hν : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν) (hμ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ)
  (hν' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν') (hμ' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ')

include hν hμ in
/-- **Every nondegenerate twisted sign of a double cover.** For a nonzero sign character `ι` of a
full lattice `Λ` and the double cover `ℂ ⧸ ker ι` carrying the pulled-back operator, a twisted
determinant sign of the cover that does not vanish is the product of the twisted signs of the torus
at the sign characters of `Λ` restricting to its character: `s χ * s (χ + ι)` at the restriction of
`χ`, and the empty product `1` at a character that is not a restriction. -/
private theorem torusTwistSign_map_ker_eq_finprod [IsZLattice ℝ Λ.toIntSubmodule]
    {ι : Λ →+ ZMod 2} (hι : ι ≠ 0) [DiscreteTopology (ι.ker.map Λ.subtype)]
    [IsZLattice ℝ (ι.ker.map Λ.subtype).toIntSubmodule]
    (A₁ : FiniteBundleAtlas ℂ (ℂ ⧸ ι.ker.map Λ.subtype) ℂ (Trivial (ℂ ⧸ ι.ker.map Λ.subtype) ℂ))
    (hν₁ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
      (ν ∘ AddSubgroup.quotientMapOfLE (AddSubgroup.map_subtype_le ι.ker)))
    (hμ₁ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
      (μ ∘ AddSubgroup.quotientMapOfLE (AddSubgroup.map_subtype_le ι.ker)))
    (hp : 1 < p) (hp_top : p ≠ ⊤) (ψ : ι.ker.map Λ.subtype →+ ZMod 2)
    (hψ : torusTwistSign A₁ hν₁ hμ₁ hp hp_top ψ ≠ 0) :
    torusTwistSign A₁ hν₁ hμ₁ hp hp_top ψ =
      ∏ᶠ χ ∈ {χ : Λ →+ ZMod 2 |
        χ.comp (AddSubgroup.inclusion (AddSubgroup.map_subtype_le ι.ker)) = ψ},
        torusTwistSign A hν hμ hp hp_top χ := by
  have hΛ₁ : ι.ker.map Λ.subtype ≤ Λ := AddSubgroup.map_subtype_le _
  -- `e` identifies `ker ι` with the lattice `ker ι ⊆ ℂ` of the double cover.
  set e := ι.ker.equivMapOfInjective Λ.subtype Λ.subtype_injective
  have hcomp (χ : Λ →+ ZMod 2) (ψ : ι.ker.map Λ.subtype →+ ZMod 2) :
      χ.comp (AddSubgroup.inclusion hΛ₁) = ψ ↔ χ.domRestrict ι.ker = ψ.comp e.toAddMonoidHom := by
    rw [AddMonoidHom.ext_iff, AddMonoidHom.ext_iff, e.surjective.forall]
    -- Both sides evaluate `χ` at `g` itself: `inclusion hΛ₁ (e g)` and `g` have the same value.
    exact forall_congr' fun g ↦ Iff.rfl
  -- The product is the sign that the double cover `ker ι` prescribes, read through `e`.
  have hcover : ∏ᶠ χ ∈ {χ : Λ →+ ZMod 2 | χ.comp (AddSubgroup.inclusion hΛ₁) = ψ},
      torusTwistSign A hν hμ hp hp_top χ =
        coverTwistSign ι.ker (torusTwistSign A hν hμ hp hp_top) (ψ.comp e.toAddMonoidHom) := by
    rw [coverTwistSign_def]
    exact finprod_mem_congr (Set.ext fun χ ↦ hcomp χ ψ) fun _ _ ↦ rfl
  rw [hcover]
  by_cases h : ∃ χ₀ : Λ →+ ZMod 2, χ₀.comp (AddSubgroup.inclusion hΛ₁) = ψ
  · -- `ψ` is the restriction of `χ₀`, whose prescribed sign is `s χ₀ * s (χ₀ + ι)`.
    obtain ⟨χ₀, rfl⟩ := h
    rw [← (hcomp χ₀ _).1 rfl, coverTwistSign_ker_domRestrict hι]
    exact torusTwistSign_comp_inclusion_map_ker A hν hμ hι A₁ hν₁ hμ₁ χ₀ hp hp_top
  · -- `ψ` is not a restriction: it is prescribed the sign `+`, and its sign is not `-1`.
    rw [coverTwistSign_eq_one_of_forall_domRestrict_ne fun χ hχ ↦ h ⟨χ, (hcomp χ ψ).2 hχ⟩]
    have hne : torusTwistSign A₁ hν₁ hμ₁ hp hp_top ψ ≠ -1 := by
      rw [torusTwistSign_def]
      exact detLineSign_torusCanonicalDetLineOrientation_ne_neg_one_of_eq_map_ker A₁ hν _ _ rfl
        (φ := ψ.comp e.toAddMonoidHom) (μ := μ) (fun χ hχ ↦ h ⟨χ, (hcomp χ ψ).2 hχ⟩)
        (signCharacterLift ψ) (fun g ↦ cexp_signCharacterLift ψ (e g))
        (fun z ↦ by simp only [Function.comp_apply, AddSubgroup.quotientMapOfLE_apply_mk])
        (fun z ↦ by
          simp only [Function.comp_apply, AddSubgroup.quotientMapOfLE_apply_mk,
            torusLinearPhase_mk])
        hp hp_top
    generalize torusTwistSign A₁ hν₁ hμ₁ hp hp_top ψ = s at hψ hne ⊢
    cases s <;> simp_all

include hν hμ hν' hμ' in
/-- The base of the induction behind
`TauCeti.torusTwistSign_eq_coverTwistSign_of_relIndex_eq_two_pow`: a cover of degree one is the
torus itself, carrying the same operator, and the only sign character of `Λ` restricting to `φ` is
`φ`. -/
private theorem torusTwistSign_eq_finprod_of_relIndex_eq_one [IsZLattice ℝ Λ.toIntSubmodule]
    [IsZLattice ℝ Λ'.toIntSubmodule] (hΛ : Λ' ≤ Λ) (hk : Λ'.relIndex Λ = 1)
    (hν'_eq : ∀ z : ℂ, ν' z = ν z) (hμ'_eq : ∀ z : ℂ, μ' z = μ z) (hp : 1 < p) (hp_top : p ≠ ⊤)
    (φ : Λ' →+ ZMod 2) :
    torusTwistSign A' hν' hμ' hp hp_top φ =
      ∏ᶠ χ ∈ {χ : Λ →+ ZMod 2 | χ.comp (AddSubgroup.inclusion hΛ) = φ},
        torusTwistSign A hν hμ hp hp_top χ := by
  obtain rfl : Λ' = Λ := le_antisymm hΛ (AddSubgroup.relIndex_eq_one.1 hk)
  obtain rfl : ν' = ν := funext fun x ↦ by
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact hν'_eq z
  obtain rfl : μ' = μ := funext fun x ↦ by
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact hμ'_eq z
  have hset : {χ : Λ' →+ ZMod 2 | χ.comp (AddSubgroup.inclusion hΛ) = φ} = {φ} := by
    ext χ
    -- The inclusion of `Λ'` in itself is the identity.
    exact iff_of_eq (congrArg (· = φ) (by ext; rfl))
  rw [hset, finprod_mem_singleton, torusTwistSign_eq_of_atlas A hν hμ A' hp hp_top]

include hν' hμ' in
/-- The induction on the exponent behind
`TauCeti.torusTwistSign_eq_coverTwistSign_of_relIndex_eq_two_pow`, with the base lattice `Λ`, its
operator and the cover's position in it all varying. -/
private theorem torusTwistSign_eq_finprod_of_relIndex_eq_two_pow
    [IsZLattice ℝ Λ'.toIntSubmodule] (hp : 1 < p) (hp_top : p ≠ ⊤) (φ : Λ' →+ ZMod 2)
    (hφ : torusTwistSign A' hν' hμ' hp hp_top φ ≠ 0) (k : ℕ) :
    ∀ (Λ : AddSubgroup ℂ) [DiscreteTopology Λ] [IsZLattice ℝ Λ.toIntSubmodule] (hΛ : Λ' ≤ Λ),
      Λ'.relIndex Λ = 2 ^ k → ∀ {ν μ : ℂ ⧸ Λ → ℂ}
      (A : FiniteBundleAtlas ℂ (ℂ ⧸ Λ) ℂ (Trivial (ℂ ⧸ Λ) ℂ))
      (hν : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν) (hμ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ),
      (∀ z : ℂ, ν' z = ν z) → (∀ z : ℂ, μ' z = μ z) →
      torusTwistSign A' hν' hμ' hp hp_top φ =
        ∏ᶠ χ ∈ {χ : Λ →+ ZMod 2 | χ.comp (AddSubgroup.inclusion hΛ) = φ},
          torusTwistSign A hν hμ hp hp_top χ := by
  induction k with
  | zero =>
    intro Λ _ _ hΛ hk ν μ A hν hμ hν'_eq hμ'_eq
    exact torusTwistSign_eq_finprod_of_relIndex_eq_one A A' hν hμ hν' hμ' hΛ (by simpa using hk)
      hν'_eq hμ'_eq hp hp_top φ
  | succ k ih =>
    intro Λ _ _ hΛ hk ν μ A hν hμ hν'_eq hμ'_eq
    -- `Λ'` lies with index `2 ^ k` in the kernel `Λ₁` of a nonzero sign character `ι` of `Λ`.
    obtain ⟨ι, hι, hΛ'₁, hindex, hk₁⟩ :=
      AddMonoidHom.exists_ne_zero_le_map_ker_zmod_of_dvd_relIndex (p := 2) hΛ
        (hk ▸ pow_ne_zero _ two_ne_zero) (hk ▸ dvd_pow_self 2 k.succ_ne_zero)
    replace hk₁ : Λ'.relIndex (ι.ker.map Λ.subtype) = 2 ^ k := by
      rw [hk, pow_succ] at hk₁
      exact Nat.eq_of_mul_eq_mul_right two_pos hk₁
    have hΛ₁ : ι.ker.map Λ.subtype ≤ Λ := AddSubgroup.map_subtype_le _
    have : DiscreteTopology (ι.ker.map Λ.subtype) := .of_subset ‹DiscreteTopology Λ› hΛ₁
    have hindex₀ : (ι.ker.map Λ.subtype).relIndex Λ ≠ 0 := by
      rw [hindex]
      exact two_ne_zero
    have : IsZLattice ℝ (ι.ker.map Λ.subtype).toIntSubmodule :=
      IsZLattice.of_relIndex_ne_zero (L₂ := Λ.toIntSubmodule) hindex₀
    have : Module.Free ℤ Λ := inferInstanceAs (Module.Free ℤ Λ.toIntSubmodule)
    have : Module.Finite ℤ Λ := inferInstanceAs (Module.Finite ℤ Λ.toIntSubmodule)
    have : Module.Free ℤ (ι.ker.map Λ.subtype) :=
      inferInstanceAs (Module.Free ℤ (ι.ker.map Λ.subtype).toIntSubmodule)
    have : Module.Finite ℤ (ι.ker.map Λ.subtype) :=
      inferInstanceAs (Module.Finite ℤ (ι.ker.map Λ.subtype).toIntSubmodule)
    -- The operator pulled back to the double cover `ℂ ⧸ Λ₁`, for any atlas of `ℂ ⧸ Λ₁`.
    let A₁ : FiniteBundleAtlas ℂ (ℂ ⧸ ι.ker.map Λ.subtype) ℂ
        (Trivial (ℂ ⧸ ι.ker.map Λ.subtype) ℂ) :=
      Classical.choice FiniteBundleAtlas.nonempty
    have hq := (AddSubgroup.isLocalDiffeomorph_quotientMapOfLE _ hΛ₁ (I := 𝓘(ℝ, ℂ))
      (n := ∞)).contMDiff
    have hν₁ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (ν ∘ AddSubgroup.quotientMapOfLE hΛ₁) := hν.comp hq
    have hμ₁ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (μ ∘ AddSubgroup.quotientMapOfLE hΛ₁) := hμ.comp hq
    -- By induction the sign of `ℂ ⧸ Λ'` is a product of twisted signs of `ℂ ⧸ Λ₁`, all nonzero.
    have hIH := ih _ hΛ'₁ hk₁ A₁ hν₁ hμ₁
      (fun z ↦ by rw [hν'_eq, Function.comp_apply, AddSubgroup.quotientMapOfLE_apply_mk])
      (fun z ↦ by rw [hμ'_eq, Function.comp_apply, AddSubgroup.quotientMapOfLE_apply_mk])
    have hne (ψ : ι.ker.map Λ.subtype →+ ZMod 2)
        (hψ : ψ ∈ {ψ : ι.ker.map Λ.subtype →+ ZMod 2 |
          ψ.comp (AddSubgroup.inclusion hΛ'₁) = φ}) :
        torusTwistSign A₁ hν₁ hμ₁ hp hp_top ψ ≠ 0 := fun h0 ↦ hφ <| hIH.trans <| by
      rw [finprod_mem_eq_finite_toFinset_prod _ (Set.toFinite _)]
      exact Finset.prod_eq_zero ((Set.Finite.mem_toFinset _).2 hψ) h0
    -- Each of them is the product of the twisted signs of `ℂ ⧸ Λ` restricting to its character.
    rw [hIH, finprod_mem_congr rfl fun ψ hψ ↦
      torusTwistSign_map_ker_eq_finprod A hν hμ hι A₁ hν₁ hμ₁ hp hp_top ψ (hne ψ hψ)]
    exact AddMonoidHom.finprod_mem_comp_inclusion_comp_inclusion hΛ'₁ hΛ₁ _ φ

include hν hμ hν' hμ' in
/-- **The twisted determinant signs of a cover of degree a power of two.** Let `Λ' ⊆ Λ` be full
lattices with `[Λ : Λ'] = 2 ^ k`, so that `ℂ ⧸ Λ'` is a cover of the torus `ℂ ⧸ Λ` of degree
`2 ^ k`, and let the coefficients `ν'`, `μ'` on `ℂ ⧸ Λ'` be pulled back from `ν`, `μ` on `ℂ ⧸ Λ`,
as for the normal operator of a torus covered by `ℂ ⧸ Λ'`. For `1 < p < ∞` and a sign character
`φ` of `Λ'` at which the twisted operator of the cover is nondegenerate, its twisted determinant
sign (`TauCeti.torusTwistSign`) is the sign that `TauCeti.coverTwistSign` prescribes from the
twisted signs of `∂bar + ν + μ conj`:

`s'(φ) = ∏ s χ`, over the sign characters `χ` of `Λ` restricting to `φ`.

The hypothesis `hφ` is needed because, at the characters of the intermediate double covers that
are not restrictions, the determinant sign is known only to be `1` or `0`. -/
theorem torusTwistSign_eq_coverTwistSign_of_relIndex_eq_two_pow [IsZLattice ℝ Λ.toIntSubmodule]
    [IsZLattice ℝ Λ'.toIntSubmodule] (hΛ : Λ' ≤ Λ) {k : ℕ} (hk : Λ'.relIndex Λ = 2 ^ k)
    (hν'_eq : ∀ z : ℂ, ν' z = ν z) (hμ'_eq : ∀ z : ℂ, μ' z = μ z) (hp : 1 < p) (hp_top : p ≠ ⊤)
    (φ : Λ' →+ ZMod 2) (hφ : torusTwistSign A' hν' hμ' hp hp_top φ ≠ 0) :
    torusTwistSign A' hν' hμ' hp hp_top φ =
      coverTwistSign (Λ'.addSubgroupOf Λ) (torusTwistSign A hν hμ hp hp_top)
        (φ.comp (AddSubgroup.addSubgroupOfEquivOfLe hΛ).toAddMonoidHom) := by
  rw [coverTwistSign_addSubgroupOf]
  exact torusTwistSign_eq_finprod_of_relIndex_eq_two_pow A' hν' hμ' hp hp_top φ hφ k Λ hΛ hk A hν
    hμ hν'_eq hμ'_eq

end DeterminantSign

end TauCeti
