/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.GroupTheory.IndexNSmul
public import TauCeti.Geometry.Symplectic.JHolomorphic.SignCharacter.Basic
public import TauCeti.Geometry.Symplectic.JHolomorphic.TorusWeight
public import TauCeti.GroupTheory.Index.DomRestrict
public import TauCeti.LinearAlgebra.FreeModule.Int
public import TauCeti.LinearAlgebra.FreeModule.PID
import TauCeti.Algebra.CharP.Two

/-!
# The twist labels of the finite covers of a square-zero torus

In Taubes's count of embedded pseudoholomorphic curves, a square-zero torus `C` with
`Λ = H₁(C; ℤ)` carries the determinant signs `s χ` of its normal operator twisted by its sign
characters `χ : Λ → ℤ/2`, and from them the label `(σ, i) = (s 0, TauCeti.twistIndex s)` of its
local series `TauCeti.torusWeightSeries`. A finite connected cover `C'` of `C` is the torus with
`H₁(C'; ℤ) = H`, a subgroup of finite index of `Λ`, and the normal operator of `C'` is the
pullback of that of `C`. This file describes the signs and the label of `C'` in terms of those
of `C`.

**The signs of a cover.** The sections of the real line of a sign character `φ : H → ℤ/2` over
`C'` are, pushed forward to `C`, the sections of a flat real bundle of rank `[Λ : H]`, which
splits into the lines of the sign characters `χ` of `Λ` restricting to `φ` and into planes on
which the holonomy has nonreal eigenvalues. So the operator of `C'` twisted by `φ` splits as the
sum of the operators of `C` twisted by these `χ` and of operators commuting with a complex
structure, whose determinant sign is `+`. The signs that this splitting prescribes for `C'` are
therefore (`TauCeti.coverTwistSign`)

`s' φ = ∏ s χ`, over the sign characters `χ` of `Λ` with `χ|H = φ`,

which is `+` when `φ` is not a restriction
(`TauCeti.coverTwistSign_eq_one_of_forall_domRestrict_ne`). For the double cover defined by a
nonzero `ι` and a restriction `φ = χ|ker ι`, the oriented determinant sign of the twisted normal
operator of `C'` is this product `s χ * s (χ + ι)`
(`TauCeti.detLineSign_torusCanonicalDetLineOrientation_of_eq_map_ker_of_domRestrict`, matching
`TauCeti.coverTwistSign_ker_domRestrict`). For the characters of a double cover that are not
restrictions it is not `-1`, so it is the prescribed `+` at nondegenerate data
(`TauCeti.detLineSign_torusCanonicalDetLineOrientation_ne_neg_one_of_eq_map_ker`). For covers
whose degree is a power of two, every nondegenerate twisted determinant sign is the prescribed one
(`TauCeti.torusTwistSign_eq_coverTwistSign_of_relIndex_eq_two_pow`, read through
`TauCeti.coverTwistSign_addSubgroupOf` for a cover given by a sublattice); for the other covers the
identification is not proved here. At the level of kernels, the
splitting is proved for double covers in
`TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.DoubleCover`
(`TauCeti.finrank_ker_torusCauchyRiemannSobolevL_of_eq_map_ker_of_domRestrict`), and for covers of
every finite degree its consequence modulo `2`, for spaces of twisted maps, that the dimension for
a twist `φ` of the cover is the sum of those for the twists `χ` of `C` with `χ|H = φ`, in
`TauCeti.finrank_signTwisted_domRestrict_inf_modEq_finsum`. For the normal operator of the cover
twisted by any `φ`, in a phase frame, this is
`TauCeti.finrank_ker_torusCauchyRiemannSobolevL_modEq_finsum_of_eq_map`.

**The fibre of restriction.** The sign characters restricting to `H` like `χ` are the `χ + ψ`
for the sign characters `ψ` vanishing on `H`, so `s' (χ|H) = ∏ s (χ + ψ)` over these `ψ`
(`TauCeti.coverTwistSign_domRestrict`). The signs of a cover thus depend on `H` only through the
group of sign characters vanishing on it (`TauCeti.coverTwistSign_domRestrict_congr`,
`TauCeti.twistIndex_coverTwistSign_eq_of_le`); for a lattice this is the group of sign characters
vanishing on `H + 2Λ`. The signs are nonzero when those of `C` are
(`TauCeti.coverTwistSign_ne_zero`), and a cover of a cover receives the same signs from the first
cover as from `C` (`TauCeti.coverTwistSign_coverTwistSign`). On a torus, `Λ` has rank two and the
sign characters vanishing on `H` are `0` alone, `0` and one nonzero `ι`, or all four
(`TauCeti.domRestrictHom_injective_or_exists_or_forall_eq_zero`), which gives the signs and the
label of every finite cover in the three cases below.

**Restriction injective.** If only `0` vanishes on `H`, for instance if `[Λ : H]` is odd
(`AddMonoidHom.domRestrictHom_zmod_bijective_of_coprime`), then `s' (χ|H) = s χ`
(`TauCeti.coverTwistSign_domRestrict_of_injective`) and the cover has the label of `C`
(`TauCeti.twistIndex_coverTwistSign_of_injective`,
`TauCeti.twistIndex_coverTwistSign_of_odd_index`).

**One nonzero sign character vanishing.** If the sign characters vanishing on `H` are `0` and a
nonzero `ι`, as for `H = ker ι`, the characters restricting like `χ` are `χ` and `χ + ι`, so
`s' (χ|H) = s χ * s (χ + ι)`
(`TauCeti.coverTwistSign_domRestrict_of_forall_domRestrict_eq_zero_iff`,
`TauCeti.coverTwistSign_ker_domRestrict`); in particular the untwisted sign of the double cover
is `s 0 * s ι` (`TauCeti.coverTwistSign_ker_zero`), and changing the sign `s ι` changes only
this untwisted sign of the double cover (`TauCeti.coverTwistSign_ker_update`). On a torus the
only nonzero sign character of `ker ι` that is a restriction is `χ|H` for `χ ∉ {0, ι}`, so the
double cover has twist index `1` or `0` according as `s χ * s (χ + ι)` is `-1` or not
(`TauCeti.twistIndex_coverTwistSign_ker`), and so has every cover in this case
(`TauCeti.twistIndex_coverTwistSign_of_forall_domRestrict_eq_zero_iff`). When no sign vanishes
this is the parity of the twist index of `C` corrected by the sign of `ι`
(`TauCeti.twistIndex_coverTwistSign_ker_of_ne_zero`).

**Every sign character vanishing.** If every sign character vanishes on `H`, as for `H ≤ 2Λ`, the
untwisted sign of the cover is the product of all the signs of `C`
(`TauCeti.coverTwistSign_zero_of_forall_domRestrict_eq_zero`), the other signs are `+` and the
twist index is `0` (`TauCeti.twistIndex_coverTwistSign_of_forall_domRestrict_eq_zero`). When the
signs of `C` do not vanish, the cover has the label `(σ (-1) ^ i, 0)` for the label `(σ, i)` of
`C` (`TauCeti.coverTwistSign_zero_eq_mul_neg_one_pow_twistIndex`).

**Period doubling.** Along a generic path of almost complex structures a torus `C` undergoes
period doubling when the sign `s ι` of one of its twisted operators changes, and a torus in
twice the class of `C`, near the double cover of `C` defined by `ι`, appears on one side. Taubes's
weights are unchanged because of the identities `TauCeti.torusWeightSeries_castSucc` and
`TauCeti.torusWeightSeries_succ`. In terms of the signs they read
`f_(C) = f_(C after the flip) · f_(C')(t ^ 2)`, where `C'` is the double cover defined by `ι` with
the signs `s'` of `C` before the flip (`TauCeti.torusWeightSeries_eq_mul_expand_coverTwistSign`).
This identity of power series is consistent with the torus born in twice the class carrying the
label of this double cover. That it does carry it needs the cover signs to be the determinant
signs of the twisted normal operators of the new torus, which is not proved here. For the model
operator on the double cover with coefficients pulled back from `C`, the signs of the restricted
characters are the cover signs
(`TauCeti.detLineSign_torusCanonicalDetLineOrientation_of_eq_map_ker_of_domRestrict`), and the
signs of the other characters are not `-1`, so they are the sign `+` at nondegenerate data
(`TauCeti.detLineSign_torusCanonicalDetLineOrientation_ne_neg_one_of_eq_map_ker`); identifying
the new torus's operators with that model operator remains open. Since changing `s ι` reverses the
untwisted sign of the double cover (`TauCeti.coverTwistSign_ker_update`), the signs `s'` are those
of the double cover of `C` after the flip with the untwisted sign reversed.
The resulting invariance of the weighted count is
`TauCeti.Geometry.Symplectic.JHolomorphic.Bifurcation.TwistSign`.

## Main definitions

* `TauCeti.coverTwistSign`: the signs of the sign characters of a finite cover.

## Main results

* `TauCeti.coverTwistSign_domRestrict`: the sign of a restriction as a product over the sign
  characters vanishing on the cover.
* `TauCeti.coverTwistSign_coverTwistSign`: covers of covers.
* `TauCeti.finprod_mem_comp_inclusion_comp_inclusion`: products over the sign characters
  restricting along a tower of nested subgroups.
* `TauCeti.coverTwistSign_domRestrict_of_injective`,
  `TauCeti.twistIndex_coverTwistSign_of_injective`: covers on which restriction is injective,
  such as covers of odd degree, keep the signs and the twist index.
* `TauCeti.coverTwistSign_domRestrict_of_forall_domRestrict_eq_zero_iff`,
  `TauCeti.twistIndex_coverTwistSign_of_forall_domRestrict_eq_zero_iff`: the signs and the twist
  index of a cover on which exactly one nonzero sign character vanishes, such as a double cover.
* `TauCeti.coverTwistSign_zero_eq_mul_neg_one_pow_twistIndex`,
  `TauCeti.twistIndex_coverTwistSign_of_forall_domRestrict_eq_zero`: the label of a cover on
  which every sign character vanishes.
* `TauCeti.coverTwistSign_ker_update`: changing the sign of the character defining a double cover.
* `TauCeti.torusWeightSeries_eq_mul_expand_coverTwistSign`: period doubling in terms of the signs.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  **44** (1996), 818–893.
* D. McDuff, *Lectures on Gromov invariants for symplectic 4-manifolds*, arXiv:dg-ga/9606005.
-/

public section

open Module PowerSeries

namespace TauCeti

variable {Λ : Type*} [AddCommGroup Λ]

/-- The **signs of a finite cover**. For a subgroup `H` of `Λ = H₁(C; ℤ)`, the `H₁` of a finite
cover `C'` of the torus `C`, and signs `s` on the sign characters of `C`, the sign of a sign
character `φ : H → ℤ/2` of `C'` is the product of the signs `s χ` of the sign characters `χ` of
`C` restricting to `φ`. This is the determinant sign that the splitting of the operator of `C'`
twisted by `φ`, pushed forward to `C`, prescribes: the twists by the `χ` contribute `s χ`, and
the remaining summands commute with a complex structure and contribute `+`. -/
noncomputable def coverTwistSign (H : AddSubgroup Λ) (s : (Λ →+ ZMod 2) → SignType)
    (φ : H →+ ZMod 2) : SignType :=
  ∏ᶠ χ ∈ {χ : Λ →+ ZMod 2 | χ.domRestrict H = φ}, s χ

theorem coverTwistSign_def (H : AddSubgroup Λ) (s : (Λ →+ ZMod 2) → SignType)
    (φ : H →+ ZMod 2) :
    coverTwistSign H s φ = ∏ᶠ χ ∈ {χ : Λ →+ ZMod 2 | χ.domRestrict H = φ}, s χ := (rfl)

/-- **Covers given by nested subgroups.** When `H ≤ K` are subgroups of an ambient group, such as
the lattices of a torus `ℂ ⧸ K` and of its cover `ℂ ⧸ H`, the sign that `K` prescribes to a sign
character `φ` of `H`, read on `H.addSubgroupOf K`, is the product of the signs of the sign
characters of `K` whose composite with the inclusion `H → K` is `φ`. -/
theorem coverTwistSign_addSubgroupOf {H K : AddSubgroup Λ} (h : H ≤ K)
    (s : (K →+ ZMod 2) → SignType) (φ : H →+ ZMod 2) :
    coverTwistSign (H.addSubgroupOf K) s
        (φ.comp (AddSubgroup.addSubgroupOfEquivOfLe h).toAddMonoidHom) =
      ∏ᶠ χ ∈ {χ : K →+ ZMod 2 | χ.comp (AddSubgroup.inclusion h) = φ}, s χ := by
  rw [coverTwistSign_def]
  congr! 3 with χ
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, AddMonoidHom.ext_iff, AddMonoidHom.ext_iff,
    (AddSubgroup.addSubgroupOfEquivOfLe h).surjective.forall]
  exact forall_congr' fun x ↦ by simp [AddSubgroup.inclusion]

/-- **Restriction along a tower of subgroups.** For subgroups `H ≤ K ≤ L` of an ambient group,
such as the lattices of a torus and of two of its covers, the sign characters of `L` restricting to
a sign character `φ` of `H` are partitioned according to their restrictions to `K`. So a product
over them is a product, over the sign characters `ψ` of `K` restricting to `φ`, of the products
over the sign characters of `L` restricting to `ψ`. Read through
`TauCeti.coverTwistSign_addSubgroupOf`, this is `TauCeti.coverTwistSign_coverTwistSign` for nested
subgroups of one ambient group, with restriction written as composition with inclusions. -/
theorem finprod_mem_comp_inclusion_comp_inclusion {β : Type*} [CommMonoid β]
    {H K L : AddSubgroup Λ} (hHK : H ≤ K) (hKL : K ≤ L) [Finite (K →+ ZMod 2)]
    [Finite (L →+ ZMod 2)] (s : (L →+ ZMod 2) → β) (φ : H →+ ZMod 2) :
    ∏ᶠ ψ ∈ {ψ : K →+ ZMod 2 | ψ.comp (AddSubgroup.inclusion hHK) = φ},
        ∏ᶠ χ ∈ {χ : L →+ ZMod 2 | χ.comp (AddSubgroup.inclusion hKL) = ψ}, s χ =
      ∏ᶠ χ ∈ {χ : L →+ ZMod 2 | χ.comp (AddSubgroup.inclusion (hHK.trans hKL)) = φ}, s χ := by
  have hcomp : (AddSubgroup.inclusion hKL).comp (AddSubgroup.inclusion hHK) =
      AddSubgroup.inclusion (hHK.trans hKL) := by
    ext
    simp
  have hU : {χ : L →+ ZMod 2 | χ.comp (AddSubgroup.inclusion (hHK.trans hKL)) = φ} =
      ⋃ ψ ∈ {ψ : K →+ ZMod 2 | ψ.comp (AddSubgroup.inclusion hHK) = φ},
        {χ : L →+ ZMod 2 | χ.comp (AddSubgroup.inclusion hKL) = ψ} := by
    ext χ
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    refine ⟨fun h ↦ ⟨_, ?_, rfl⟩, fun ⟨ψ, hψ, hχ⟩ ↦ ?_⟩
    · rw [AddMonoidHom.comp_assoc, hcomp]
      exact h
    · rw [← hcomp, ← AddMonoidHom.comp_assoc, hχ, hψ]
  rw [hU, finprod_mem_biUnion (fun ψ _ ψ' _ hne ↦ Set.disjoint_left.2 fun _ h₁ h₂ ↦
    hne ((Eq.symm h₁).trans h₂)) (Set.toFinite _) fun _ _ ↦ Set.toFinite _]

/-- A sign character of the cover that is not the restriction of a sign character of `C` has sign
`+`. -/
theorem coverTwistSign_eq_one_of_forall_domRestrict_ne {H : AddSubgroup Λ} {φ : H →+ ZMod 2}
    (hφ : ∀ χ : Λ →+ ZMod 2, χ.domRestrict H ≠ φ) (s : (Λ →+ ZMod 2) → SignType) :
    coverTwistSign H s φ = 1 := by
  rw [coverTwistSign_def,
    Set.eq_empty_of_forall_notMem (s := {χ : Λ →+ ZMod 2 | χ.domRestrict H = φ}) hφ,
    finprod_mem_empty]

/-- **The fibre of restriction.** The sign characters of `C` restricting to `H` like `χ` are the
`χ + ψ` for the sign characters `ψ` vanishing on `H`, so the restriction of `χ` has the sign
`∏ s (χ + ψ)` over these `ψ`. -/
theorem coverTwistSign_domRestrict (H : AddSubgroup Λ) (s : (Λ →+ ZMod 2) → SignType)
    (χ : Λ →+ ZMod 2) :
    coverTwistSign H s (χ.domRestrict H) =
      ∏ᶠ ψ ∈ {ψ : Λ →+ ZMod 2 | ψ.domRestrict H = 0}, s (χ + ψ) := by
  have hset : {χ' : Λ →+ ZMod 2 | χ'.domRestrict H = χ.domRestrict H} =
      (χ + ·) '' {ψ : Λ →+ ZMod 2 | ψ.domRestrict H = 0} := by
    ext χ'
    refine ⟨fun (h : χ'.domRestrict H = χ.domRestrict H) ↦ ⟨χ' - χ, ?_, add_sub_cancel χ χ'⟩, ?_⟩
    · simpa using (AddMonoidHom.domRestrictHom H (ZMod 2)).sub_mem_ker_iff.2 (by simpa using h)
    · rintro ⟨ψ, hψ : ψ.domRestrict H = 0, rfl⟩
      simpa [hψ] using map_add (AddMonoidHom.domRestrictHom H (ZMod 2)) χ ψ
  rw [coverTwistSign_def, hset, finprod_mem_image (add_right_injective χ).injOn]

/-- Two covers with the same sign characters of `C` vanishing on their groups `H` and `K` give
the restriction of every sign character of `C` the same sign. -/
theorem coverTwistSign_domRestrict_congr {H K : AddSubgroup Λ}
    (h : ∀ ψ : Λ →+ ZMod 2, ψ.domRestrict H = 0 ↔ ψ.domRestrict K = 0)
    (s : (Λ →+ ZMod 2) → SignType) (χ : Λ →+ ZMod 2) :
    coverTwistSign H s (χ.domRestrict H) = coverTwistSign K s (χ.domRestrict K) := by
  simp_rw [coverTwistSign_domRestrict, h]

/-- If every sign character of `C` has a nonzero sign, so does every sign character of a cover:
its sign is a product of signs of `C`. -/
theorem coverTwistSign_ne_zero {s : (Λ →+ ZMod 2) → SignType} (hs : ∀ χ, s χ ≠ 0)
    (H : AddSubgroup Λ) (φ : H →+ ZMod 2) : coverTwistSign H s φ ≠ 0 :=
  finprod_mem_induction (· ≠ 0) one_ne_zero (fun _ _ ↦ mul_ne_zero) fun χ _ ↦ hs χ

/-- A sign character of a cover with sign `-1` is the restriction of a sign character of `C`. -/
theorem exists_domRestrict_eq_of_coverTwistSign_eq_neg_one {H : AddSubgroup Λ}
    {s : (Λ →+ ZMod 2) → SignType} {φ : H →+ ZMod 2} (hφ : coverTwistSign H s φ = -1) :
    ∃ χ : Λ →+ ZMod 2, χ.domRestrict H = φ := by
  by_contra! hne
  rw [coverTwistSign_eq_one_of_forall_domRestrict_ne hne] at hφ
  exact absurd hφ (by decide)

/-- **Covers with the same vanishing sign characters have the same twist index.** If `H ≤ K` and
every sign character of `C` vanishing on `H` vanishes on `K`, the covers with groups `H` and `K`
have the same twist index: restriction from `K` to `H` matches their sign characters of sign
`-1`. -/
theorem twistIndex_coverTwistSign_eq_of_le {H K : AddSubgroup Λ} (hHK : H ≤ K)
    (h : ∀ ψ : Λ →+ ZMod 2, ψ.domRestrict H = 0 → ψ.domRestrict K = 0)
    (s : (Λ →+ ZMod 2) → SignType) :
    twistIndex (coverTwistSign H s) = twistIndex (coverTwistSign K s) := by
  have hiff (ψ : Λ →+ ZMod 2) : ψ.domRestrict H = 0 ↔ ψ.domRestrict K = 0 :=
    ⟨h ψ, fun hψ ↦ AddMonoidHom.domRestrict_eq_zero_iff.2 fun x hx ↦
      AddMonoidHom.domRestrict_eq_zero_iff.1 hψ x (hHK hx)⟩
  have hres (χ : Λ →+ ZMod 2) :
      (χ.domRestrict K).comp (AddSubgroup.inclusion hHK) = χ.domRestrict H := by
    ext
    simp
  -- Restriction from `K` to `H` matches the sign characters of sign `-1` of the two covers.
  refine (twistIndex_eq_of_bijOn (f := fun φ ↦ φ.comp (AddSubgroup.inclusion hHK))
    ⟨fun φ hφ ↦ ?_, fun φ hφ φ' hφ' hφφ' ↦ ?_, fun φ hφ ↦ ?_⟩).symm
  · obtain ⟨χ, rfl⟩ := exists_domRestrict_eq_of_coverTwistSign_eq_neg_one hφ.2
    beta_reduce
    rw [Set.mem_ofPred_eq, hres, Ne, hiff, coverTwistSign_domRestrict_congr hiff]
    exact hφ
  · obtain ⟨χ, rfl⟩ := exists_domRestrict_eq_of_coverTwistSign_eq_neg_one hφ.2
    obtain ⟨χ', rfl⟩ := exists_domRestrict_eq_of_coverTwistSign_eq_neg_one hφ'.2
    -- `χ - χ'` vanishes on `H` by `hφφ'`, hence on `K` by `hiff`.
    have hH : (χ - χ').domRestrict H = 0 := by
      simpa using (AddMonoidHom.domRestrictHom H (ZMod 2)).sub_mem_ker_iff.2
        (by simpa [hres] using hφφ')
    simpa using (AddMonoidHom.domRestrictHom K (ZMod 2)).sub_mem_ker_iff.1
      (by simpa using (hiff _).1 hH)
  · obtain ⟨χ, rfl⟩ := exists_domRestrict_eq_of_coverTwistSign_eq_neg_one hφ.2
    refine ⟨χ.domRestrict K, ?_, hres χ⟩
    rw [Set.mem_ofPred_eq, Ne, ← hiff, ← coverTwistSign_domRestrict_congr hiff]
    exact hφ

/-- **Covers of covers.** Let `K` be the group of a cover of `C` and `H ≤ K` that of a further
cover, which is `H.map K.subtype` as a subgroup of `Λ`. The signs that the further cover receives
from the signs `TauCeti.coverTwistSign K s` of the first cover are the signs it receives directly
from the signs `s` of `C`, its sign characters being identified along
`H ≃ H.map K.subtype`. This needs finitely many sign characters of `C`, as for a lattice. -/
theorem coverTwistSign_coverTwistSign [Finite (Λ →+ ZMod 2)] (K : AddSubgroup Λ)
    (H : AddSubgroup K) (s : (Λ →+ ZMod 2) → SignType) (φ : H.map K.subtype →+ ZMod 2) :
    coverTwistSign H (coverTwistSign K s)
        (φ.comp (H.equivMapOfInjective K.subtype K.subtype_injective).toAddMonoidHom) =
      coverTwistSign (H.map K.subtype) s φ := by
  set e := H.equivMapOfInjective K.subtype K.subtype_injective
  set I := {ψ : K →+ ZMod 2 | ψ.domRestrict H = φ.comp e.toAddMonoidHom}
  set R := Set.range (AddMonoidHom.domRestrictHom K (ZMod 2))
  -- A sign character `χ` of `C` restricts to `φ` exactly when its restriction to `K` lies in `I`.
  have hiff (χ : Λ →+ ZMod 2) :
      χ.domRestrict (H.map K.subtype) = φ ↔ χ.domRestrict K ∈ I := by
    rw [Set.mem_ofPred_eq, AddMonoidHom.ext_iff, AddMonoidHom.ext_iff, e.surjective.forall]
    simp [e, AddSubgroup.coe_equivMapOfInjective_apply]
  -- The fibres of restriction to `K` over `I ∩ R` partition the sign characters restricting
  -- to `φ`.
  have hU : {χ : Λ →+ ZMod 2 | χ.domRestrict (H.map K.subtype) = φ} =
      ⋃ ψ ∈ I ∩ R, {χ : Λ →+ ZMod 2 | χ.domRestrict K = ψ} := by
    ext χ
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, exists_prop, hiff]
    exact ⟨fun hχ ↦ ⟨_, ⟨hχ, χ, rfl⟩, rfl⟩, fun ⟨_, ⟨hψI, _⟩, hχ⟩ ↦ hχ ▸ hψI⟩
  have hdisj : (I ∩ R).PairwiseDisjoint fun ψ ↦ {χ : Λ →+ ZMod 2 | χ.domRestrict K = ψ} :=
    fun ψ _ ψ' _ hne ↦ Set.disjoint_left.2 fun χ (h₁ : χ.domRestrict K = ψ)
      (h₂ : χ.domRestrict K = ψ') ↦ hne (h₁.symm.trans h₂)
  rw [coverTwistSign_def, coverTwistSign_def, hU, finprod_mem_biUnion hdisj
    ((Set.finite_range _).subset Set.inter_subset_right) fun _ _ ↦ Set.toFinite _]
  -- The sign characters of the first cover that are not restrictions have sign `1`, so only
  -- those in `I ∩ R` contribute.
  refine finprod_mem_inter_mulSupport_eq' _ I (I ∩ R) fun _ hψ ↦
    ⟨fun hψI ↦ ⟨hψI, ?_⟩, fun h ↦ h.1⟩
  by_contra hψR
  exact hψ (coverTwistSign_eq_one_of_forall_domRestrict_ne (fun χ hχ ↦ hψR ⟨χ, hχ⟩) s)

/-! ### Covers on which restriction is injective -/

section Injective

variable {H : AddSubgroup Λ}

/-- If no nonzero sign character of `C` vanishes on `H`, that is if restriction to `H` is
injective (for a lattice, `H + 2Λ = Λ`), the restriction of a sign character `χ` of `C` has the
sign of `χ`: it is the restriction of no other sign character. -/
theorem coverTwistSign_domRestrict_of_injective
    (hH : Function.Injective (AddMonoidHom.domRestrictHom H (ZMod 2)))
    (s : (Λ →+ ZMod 2) → SignType) (χ : Λ →+ ZMod 2) :
    coverTwistSign H s (χ.domRestrict H) = s χ := by
  have hset : {ψ : Λ →+ ZMod 2 | ψ.domRestrict H = 0} = {0} := by
    ext ψ
    rw [Set.mem_ofPred_eq, Set.mem_singleton_iff, ← AddMonoidHom.domRestrictHom_apply,
      map_eq_zero_iff _ hH]
  rw [coverTwistSign_domRestrict, hset, finprod_mem_singleton, add_zero]

/-- If restriction of sign characters to `H` is injective, the cover has the twist index of `C`. -/
theorem twistIndex_coverTwistSign_of_injective
    (hH : Function.Injective (AddMonoidHom.domRestrictHom H (ZMod 2)))
    (s : (Λ →+ ZMod 2) → SignType) : twistIndex (coverTwistSign H s) = twistIndex s := by
  refine (twistIndex_eq_of_bijOn (f := fun χ ↦ χ.domRestrict H)
    ⟨fun χ hχ ↦ ?_, fun χ _ χ' _ hχχ' ↦ hH hχχ', fun φ hφ ↦ ?_⟩).symm
  · beta_reduce
    rw [Set.mem_ofPred_eq, coverTwistSign_domRestrict_of_injective hH,
      ← AddMonoidHom.domRestrictHom_apply, Ne, map_eq_zero_iff _ hH]
    exact hχ
  · obtain ⟨χ, rfl⟩ := exists_domRestrict_eq_of_coverTwistSign_eq_neg_one hφ.2
    refine ⟨χ, ?_, rfl⟩
    rw [Set.mem_ofPred_eq, ← coverTwistSign_domRestrict_of_injective hH s χ,
      ← map_ne_zero_iff _ hH, AddMonoidHom.domRestrictHom_apply]
    exact hφ

/-- On a cover of odd degree, the restriction of a sign character `χ` of `C` has the sign of `χ`:
it is the restriction of no other sign character. -/
@[simp]
theorem coverTwistSign_domRestrict_of_odd_index (hH : Odd H.index)
    (s : (Λ →+ ZMod 2) → SignType) (χ : Λ →+ ZMod 2) :
    coverTwistSign H s (χ.domRestrict H) = s χ :=
  coverTwistSign_domRestrict_of_injective (AddMonoidHom.domRestrictHom_zmod_bijective_of_coprime H
    (Nat.coprime_two_right.2 hH)).1 s χ

/-- A cover of odd degree has the twist index of `C`. -/
@[simp]
theorem twistIndex_coverTwistSign_of_odd_index (hH : Odd H.index)
    (s : (Λ →+ ZMod 2) → SignType) : twistIndex (coverTwistSign H s) = twistIndex s :=
  twistIndex_coverTwistSign_of_injective (AddMonoidHom.domRestrictHom_zmod_bijective_of_coprime H
    (Nat.coprime_two_right.2 hH)).1 s

end Injective

/-! ### Double covers -/

section Double

variable {ι : Λ →+ ZMod 2}

/-- **Covers on which one nonzero sign character vanishes.** If the sign characters of `C`
vanishing on `H` are `0` and a nonzero `ι` (for a lattice, `H + 2Λ = ker ι`), the restriction of
a sign character `χ` of `C` has the sign `s χ * s (χ + ι)`: the sign characters restricting like
`χ` are `χ` and `χ + ι`. -/
theorem coverTwistSign_domRestrict_of_forall_domRestrict_eq_zero_iff {H : AddSubgroup Λ}
    (hι : ι ≠ 0) (hH : ∀ ψ : Λ →+ ZMod 2, ψ.domRestrict H = 0 ↔ ψ = 0 ∨ ψ = ι)
    (s : (Λ →+ ZMod 2) → SignType) (χ : Λ →+ ZMod 2) :
    coverTwistSign H s (χ.domRestrict H) = s χ * s (χ + ι) := by
  have hset : {ψ : Λ →+ ZMod 2 | ψ.domRestrict H = 0} = {0, ι} := by
    ext ψ
    rw [Set.mem_ofPred_eq, hH, Set.mem_insert_iff, Set.mem_singleton_iff]
  rw [coverTwistSign_domRestrict, hset, finprod_mem_pair hι.symm, add_zero]

/-- On the double cover defined by a nonzero sign character `ι`, the restriction of a sign
character `χ` of `C` has the sign `s χ * s (χ + ι)`: the sign characters restricting like `χ` are
`χ` and `χ + ι`. -/
theorem coverTwistSign_ker_domRestrict (hι : ι ≠ 0) (s : (Λ →+ ZMod 2) → SignType)
    (χ : Λ →+ ZMod 2) : coverTwistSign ι.ker s (χ.domRestrict ι.ker) = s χ * s (χ + ι) :=
  coverTwistSign_domRestrict_of_forall_domRestrict_eq_zero_iff hι
    (fun _ ↦ AddMonoidHom.domRestrict_ker_eq_zero_iff_zmod_two hι) s χ

/-- The untwisted sign of the double cover defined by a nonzero sign character `ι` is
`s 0 * s ι`. -/
@[simp]
theorem coverTwistSign_ker_zero (hι : ι ≠ 0) (s : (Λ →+ ZMod 2) → SignType) :
    coverTwistSign ι.ker s 0 = s 0 * s ι := by
  simpa [show (0 : Λ →+ ZMod 2).domRestrict ι.ker = 0 by ext; simp] using
    coverTwistSign_ker_domRestrict hι s 0

/-- **Changing the sign of the defining character.** Changing the sign of the nonzero sign
character `ι` of `C` to `a` changes, on the double cover defined by `ι`, only the untwisted sign,
to `s 0 * a`: `ι` restricts to the trivial sign character of the cover, and every other
restriction class avoids `ι`. In particular reversing `s ι` reverses the untwisted sign of the
double cover and keeps its twisted signs. -/
theorem coverTwistSign_ker_update [DecidableEq (Λ →+ ZMod 2)] [DecidableEq (ι.ker →+ ZMod 2)]
    (hι : ι ≠ 0)
    (s : (Λ →+ ZMod 2) → SignType) (a : SignType) :
    coverTwistSign ι.ker (Function.update s ι a) =
      Function.update (coverTwistSign ι.ker s) 0 (s 0 * a) := by
  ext φ
  rcases eq_or_ne φ 0 with rfl | hφ
  · rw [coverTwistSign_ker_zero hι, Function.update_self, Function.update_self,
      Function.update_of_ne hι.symm]
  · rw [Function.update_of_ne hφ, coverTwistSign_def, coverTwistSign_def]
    refine finprod_mem_congr rfl fun χ (hχ : χ.domRestrict ι.ker = φ) ↦ Function.update_of_ne ?_ _ _
    rintro rfl
    exact hφ (hχ.symm.trans
      ((AddMonoidHom.domRestrict_ker_eq_zero_iff_zmod_two hι).2 (Or.inr rfl)))

variable [Module.Free ℤ Λ] [Module.Finite ℤ Λ]

/-- **The twist index of a double cover of a torus.** On a lattice of rank two, let `ι` be a
nonzero sign character and `χ` one other than `0` and `ι`. The double cover defined by `ι` has
twist index `1` if `s χ * s (χ + ι) = -1` and `0` otherwise: its only nonzero sign character that
is a restriction is `χ|ker ι`, and the others have sign `+`. -/
theorem twistIndex_coverTwistSign_ker (h : finrank ℤ Λ = 2) (hι : ι ≠ 0) {χ : Λ →+ ZMod 2}
    (hχ₀ : χ ≠ 0) (hχι : χ ≠ ι) (s : (Λ →+ ZMod 2) → SignType) :
    twistIndex (coverTwistSign ι.ker s) = if s χ * s (χ + ι) = -1 then 1 else 0 := by
  have hχ : χ.domRestrict ι.ker ≠ 0 := by
    rw [Ne, AddMonoidHom.domRestrict_ker_eq_zero_iff_zmod_two hι]
    tauto
  have key (φ : ι.ker →+ ZMod 2) : φ ≠ 0 ∧ coverTwistSign ι.ker s φ = -1 ↔
      φ = χ.domRestrict ι.ker ∧ s χ * s (χ + ι) = -1 := by
    by_cases hφ : ∃ ψ : Λ →+ ZMod 2, ψ.domRestrict ι.ker = φ
    · obtain ⟨ψ, rfl⟩ := hφ
      by_cases hψ : ψ.domRestrict ι.ker = 0
      · rw [hψ]
        simp [hχ.symm]
      -- The sign characters not vanishing on `ker ι` are `χ` and `χ + ι`.
      have hmem : ψ ∈ ({χ, χ + ι} : Set (Λ →+ ZMod 2)) := by
        rw [← setOf_domRestrict_ker_ne_zero_eq_of_finrank_eq_two h hι hχ]
        exact hψ
      rcases hmem with rfl | rfl
      · simp [hψ, coverTwistSign_ker_domRestrict hι]
      · rw [AddMonoidHom.domRestrict_ker_add_self] at hψ ⊢
        simp [hψ, coverTwistSign_ker_domRestrict hι]
    · rw [not_exists] at hφ
      have hφχ : φ ≠ χ.domRestrict ι.ker := fun h' ↦ hφ χ h'.symm
      simp [coverTwistSign_eq_one_of_forall_domRestrict_ne hφ, hφχ]
  rw [twistIndex_def, Nat.card_congr (Equiv.subtypeEquivRight key)]
  split_ifs with hs
  · simp [hs]
  · simp [hs]

/-- **The twist index of a double cover, from the label of the torus.** On a lattice of rank two
whose nonzero sign characters have nonvanishing signs, the double cover defined by a nonzero sign
character `ι` has twist index `(i + [s ι = -1]) % 2`, where `i` is the twist index of `C`. -/
theorem twistIndex_coverTwistSign_ker_of_ne_zero (h : finrank ℤ Λ = 2) (hι : ι ≠ 0)
    {s : (Λ →+ ZMod 2) → SignType} (hs : ∀ χ ≠ 0, s χ ≠ 0) :
    twistIndex (coverTwistSign ι.ker s) = (twistIndex s + if s ι = -1 then 1 else 0) % 2 := by
  obtain ⟨χ, hχ₀, hχι⟩ := exists_ne_zero_ne_of_finrank_eq_two h ι
  rw [twistIndex_coverTwistSign_ker h hι hχ₀ hχι, twistIndex_eq_of_finrank_eq_two h hι hχ₀ hχι]
  -- A case check over the three nonzero signs `s ι`, `s χ` and `s (χ + ι)`.
  have hχι' : χ + ι ≠ 0 := by
    rwa [Ne, add_eq_zero_iff_eq_of_charTwo (ZMod 2)]
  exact (by decide : ∀ a b c : SignType, a ≠ 0 → b ≠ 0 → c ≠ 0 →
    (if b * c = -1 then 1 else 0) = ((if a = -1 then 1 else 0) + (if b = -1 then 1 else 0) +
      (if c = -1 then 1 else 0) + if a = -1 then 1 else 0) % 2)
    _ _ _ (hs ι hι) (hs χ hχ₀) (hs (χ + ι) hχι')

/-- **The twist index of a cover on which one nonzero sign character vanishes.** On a lattice of
rank two, let `H` be a subgroup on which the sign characters vanishing are `0` and a nonzero `ι`,
and let `χ` be a sign character other than `0` and `ι`. Then the cover with group `H` has the twist
index of the double cover defined by `ι`: `1` if `s χ * s (χ + ι) = -1` and `0` otherwise. -/
theorem twistIndex_coverTwistSign_of_forall_domRestrict_eq_zero_iff (h : finrank ℤ Λ = 2)
    {H : AddSubgroup Λ} (hι : ι ≠ 0)
    (hH : ∀ ψ : Λ →+ ZMod 2, ψ.domRestrict H = 0 ↔ ψ = 0 ∨ ψ = ι) {χ : Λ →+ ZMod 2}
    (hχ₀ : χ ≠ 0) (hχι : χ ≠ ι) (s : (Λ →+ ZMod 2) → SignType) :
    twistIndex (coverTwistSign H s) = if s χ * s (χ + ι) = -1 then 1 else 0 := by
  have hHι : H ≤ ι.ker := fun x hx ↦
    AddMonoidHom.domRestrict_eq_zero_iff.1 ((hH ι).2 (Or.inr rfl)) x hx
  rw [twistIndex_coverTwistSign_eq_of_le hHι (fun ψ hψ ↦
    (AddMonoidHom.domRestrict_ker_eq_zero_iff_zmod_two hι).2 ((hH ψ).1 hψ)) s,
    twistIndex_coverTwistSign_ker h hι hχ₀ hχι s]

end Double

/-! ### Covers trivializing every sign character -/

section Trivializing

variable {H : AddSubgroup Λ}

/-- If every sign character of `C` vanishes on `H` (for a lattice, `H ≤ 2Λ`), the untwisted sign
of the cover is the product of the signs of all the sign characters of `C`. -/
theorem coverTwistSign_zero_of_forall_domRestrict_eq_zero
    (hH : ∀ χ : Λ →+ ZMod 2, χ.domRestrict H = 0) (s : (Λ →+ ZMod 2) → SignType) :
    coverTwistSign H s 0 = ∏ᶠ χ, s χ := by
  have hset : {χ : Λ →+ ZMod 2 | χ.domRestrict H = 0} = Set.univ :=
    Set.eq_univ_of_forall hH
  rw [coverTwistSign_def, hset, finprod_mem_univ]

/-- If every sign character of `C` vanishes on `H`, every nonzero sign character of the cover has
sign `+`: it is not a restriction. -/
theorem coverTwistSign_eq_one_of_forall_domRestrict_eq_zero
    (hH : ∀ χ : Λ →+ ZMod 2, χ.domRestrict H = 0) {φ : H →+ ZMod 2} (hφ : φ ≠ 0)
    (s : (Λ →+ ZMod 2) → SignType) : coverTwistSign H s φ = 1 :=
  coverTwistSign_eq_one_of_forall_domRestrict_ne
    (fun χ hχ ↦ hφ (hχ.symm.trans (hH χ))) s

/-- If every sign character of `C` vanishes on `H`, the cover has twist index `0`. -/
theorem twistIndex_coverTwistSign_of_forall_domRestrict_eq_zero
    (hH : ∀ χ : Λ →+ ZMod 2, χ.domRestrict H = 0) (s : (Λ →+ ZMod 2) → SignType) :
    twistIndex (coverTwistSign H s) = 0 := by
  rw [twistIndex_def, Nat.card_eq_zero]
  refine Or.inl ⟨fun φ ↦ ?_⟩
  have hφ := φ.property.2
  rw [coverTwistSign_eq_one_of_forall_domRestrict_eq_zero hH φ.property.1] at hφ
  exact absurd hφ (by decide)

/-- **The label of a cover trivializing every sign character.** If there are finitely many sign
characters, the nonzero ones have nonzero signs and all of them vanish on `H`, the cover has the
label `(σ (-1) ^ i, 0)`, where `(σ, i)` is the label of `C`: its untwisted sign is
`s 0 * (-1) ^ twistIndex s`, and its twist index is `0`
(`TauCeti.twistIndex_coverTwistSign_of_forall_domRestrict_eq_zero`). -/
theorem coverTwistSign_zero_eq_mul_neg_one_pow_twistIndex [Finite (Λ →+ ZMod 2)]
    (hH : ∀ χ : Λ →+ ZMod 2, χ.domRestrict H = 0) {s : (Λ →+ ZMod 2) → SignType}
    (hs : ∀ χ ≠ 0, s χ ≠ 0) : coverTwistSign H s 0 = s 0 * (-1) ^ twistIndex s := by
  rw [coverTwistSign_zero_of_forall_domRestrict_eq_zero hH,
    finprod_eq_mul_neg_one_pow_twistIndex hs]

end Trivializing

/-! ### Period doubling -/

section PeriodDoubling

variable [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {ι : Λ →+ ZMod 2}

/-- **Period doubling in terms of the signs.** Let `C` be a torus with nonvanishing signs `s` on
its sign characters, and let `s'` be obtained from `s` by changing the sign of a nonzero sign
character `ι`. Then the local series of `C` before and after the change are related by

`f_(s 0, i(s)) = f_(s 0, i(s')) · f_(σ', i')(t ^ 2)`,

where `(σ', i')` is the label of the double cover of `C` defined by `ι`, computed from the signs
`s` before the change (`TauCeti.coverTwistSign`). This is `TauCeti.torusWeightSeries_castSucc` when
`s ι = +` and `TauCeti.torusWeightSeries_succ` when `s ι = -`. The identity is consistent with the
torus born in twice the class of `C` when `s ι` changes carrying the label of this double cover;
it would carry that label once the cover signs are identified with determinant signs. -/
theorem torusWeightSeries_eq_mul_expand_coverTwistSign [DecidableEq (Λ →+ ZMod 2)]
    (h : finrank ℤ Λ = 2)
    {s : (Λ →+ ZMod 2) → SignType} (hs : ∀ χ, s χ ≠ 0) (hι : ι ≠ 0) :
    torusWeightSeries (decide (s 0 = 1)) (twistLabel h s) =
      torusWeightSeries (decide (s 0 = 1)) (twistLabel h (Function.update s ι (-s ι))) *
        expand 2 two_ne_zero (torusWeightSeries (decide (coverTwistSign ι.ker s 0 = 1))
          (twistLabel ((AddSubgroup.finrank_eq_of_finiteIndex ι.ker).trans h)
            (coverTwistSign ι.ker s))) := by
  obtain ⟨χ, hχ₀, hχι⟩ := exists_ne_zero_ne_of_finrank_eq_two h ι
  have hχι' : χ + ι ≠ ι := by simpa using hχ₀
  -- The number of negative signs among `s χ` and `s (χ + ι)`, which `s ι` does not change.
  let j : Fin 3 := ⟨(if s χ = -1 then 1 else 0) + (if s (χ + ι) = -1 then 1 else 0), by
    split_ifs <;> simp⟩
  have hj : (j : ℕ) = (if s χ = -1 then 1 else 0) + (if s (χ + ι) = -1 then 1 else 0) := (rfl)
  have hlabel (t : (Λ →+ ZMod 2) → SignType) (ht : t χ = s χ) (ht' : t (χ + ι) = s (χ + ι)) :
      (twistLabel h t : ℕ) = (if t ι = -1 then 1 else 0) + j := by
    rw [val_twistLabel, twistIndex_eq_of_finrank_eq_two h hι hχ₀ hχι, ht, ht', hj, add_assoc]
  have hcover : twistLabel ((AddSubgroup.finrank_eq_of_finiteIndex ι.ker).trans h)
      (coverTwistSign ι.ker s) = (j % 2).castSucc := by
    refine Fin.ext ?_
    rw [val_twistLabel, twistIndex_coverTwistSign_ker h hι hχ₀ hχι, Fin.val_castSucc,
      Fin.val_mod, hj]
    -- A case check over the two nonzero signs `s χ` and `s (χ + ι)`.
    exact (by decide : ∀ b c : SignType, b ≠ 0 → c ≠ 0 → (if b * c = -1 then 1 else 0) =
      ((if b = -1 then 1 else 0) + (if c = -1 then 1 else 0)) % 2) _ _ (hs χ) (hs (χ + ι))
  have hs₀ := hs 0
  rw [hcover, coverTwistSign_ker_zero hι]
  rcases (by decide : ∀ a : SignType, a ≠ 0 → a = 1 ∨ a = -1) _ (hs ι) with hsι | hsι
  · -- `s ι = +`: the labels are `j` and `j + 1`.
    have h₁ : twistLabel h s = j.castSucc := Fin.ext <| by rw [hlabel s rfl rfl, hsι]; simp
    have h₂ : twistLabel h (Function.update s ι (-s ι)) = j.succ := Fin.ext <| by
      rw [hlabel _ (Function.update_of_ne hχι _ _) (Function.update_of_ne hχι' _ _)]
      simp [hsι, add_comm]
    rw [h₁, h₂, hsι, mul_one]
    exact torusWeightSeries_castSucc _ j
  · -- `s ι = -`: the labels are `j + 1` and `j`, and the double cover has the opposite sign.
    have h₁ : twistLabel h s = j.succ := Fin.ext <| by
      rw [hlabel s rfl rfl, hsι]
      simp [add_comm]
    have h₂ : twistLabel h (Function.update s ι (-s ι)) = j.castSucc := Fin.ext <| by
      rw [hlabel _ (Function.update_of_ne hχι _ _) (Function.update_of_ne hχι' _ _)]
      simp [hsι]
    have hσ : decide (s 0 * s ι = 1) = !decide (s 0 = 1) := by
      rw [hsι]
      generalize s 0 = a at hs₀
      revert a
      decide
    rw [h₁, h₂, hσ]
    exact torusWeightSeries_succ _ j

end PeriodDoubling

end TauCeti
