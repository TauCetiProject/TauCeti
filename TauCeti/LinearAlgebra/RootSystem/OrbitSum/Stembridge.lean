/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.BaseChange.Restrict.Base.Basic
public import TauCeti.LinearAlgebra.RootSystem.Chamber
public import TauCeti.LinearAlgebra.RootSystem.OrbitSum.Realization
public import TauCeti.LinearAlgebra.RootSystem.OrbitSum.Restrict
import TauCeti.LinearAlgebra.RootSystem.BaseChange.Balanced.Finite
import TauCeti.LinearAlgebra.RootSystem.BaseChange.Balanced.Hom
import TauCeti.LinearAlgebra.RootSystem.BaseChange.Restrict.Balanced
import TauCeti.LinearAlgebra.RootSystem.BaseChange.Restrict.Dominance
import TauCeti.LinearAlgebra.RootSystem.BaseChange.Restrict.Positive
import TauCeti.LinearAlgebra.RootSystem.OrbitSum.Chamber
import TauCeti.LinearAlgebra.RootSystem.OrbitSum.Fold
import TauCeti.LinearAlgebra.RootSystem.Stembridge

/-!
# The invariant Stembridge step by orbit sums

Let `b` be a base of a finite crystallographic root pairing `P` over a linearly ordered commutative
ring, and let `σ` be an automorphism of `P` permuting the simple roots. Stembridge's lemma
(`RootPairing.stembridge_step`) climbs from a dominant weight `λ` to a dominant weight `μ` above it
in the integral root order by a single positive root. When `λ` and `μ` are fixed by `σ`, one wants
a `σ`-fixed step. This file shows that the distinct orbit sum `β = ∑_{j ∈ O} αⱼ` of a suitably
chosen orbit `O` of positive roots works: `λ + β` is dominant and `μ - (λ + β)` is still a natural
combination of simple roots (`RootPairing.OrbitSumRealization.invariant_step`).

The orbit has to be chosen. In `D₄`, with central node `2` and triality permuting the outer nodes
`1, 3, 4`, take `λ = 2ρ` and `μ = λ + θ` for the highest root `θ = α₁ + 2α₂ + α₃ + α₄`. Each
translate of `α₁ + α₂` is a valid ordinary step from `λ` towards `μ`, but their orbit sum
`α₁ + 3α₂ + α₃ + α₄` is not below `θ` in the integral root order; the fixed root `θ` is a valid
invariant step.

The proof passes to the fold. For any orbit-sum realization `F` of `(P, b, σ)`, a fixed weight is
dominant for `b` exactly when it is dominant for `F.base`
(`RootPairing.OrbitSumRealization.coe_mem_dominantChamber_iff`), and a fixed vector lies in the
positive root monoid of `b` exactly when it lies in that of `F.base`
(`RootPairing.OrbitSumRealization.coe_mem_posRootCone_iff`). Stembridge's lemma in the folded root
pairing gives a positive folded root, and a positive folded root is the orbit sum of a positive
root of `P` (`RootPairing.OrbitSumRealization.isPos_iff_exists_isPos`). Every orbit-sum
realization therefore yields the step (`RootPairing.OrbitSumRealization.invariant_step`).

Over a linearly ordered field, a finite reduced crystallographic root system has an orbit-sum
realization, the general fold `RootPairing.orbitSumRealization`, so the step holds with no
realization given. The roots need not span: the weights may have central components outside the
root span. Projecting them to the root span along the common kernel of the coroots
(`RootPairing.rootSpanProj`) and applying the step in the fold of the restriction of `P` to its root
span gives a step from `λ` itself (`RootPairing.ambient_invariant_step`). Since an orbit sum is a
sum of roots, the step keeps the central component of `λ`, and `λ + β` stays in any additive
subgroup that contains `λ` and the roots (`RootPairing.orbitSum_mem`).

The step also holds in an abelian group `A`, possibly with torsion, given lifts of the roots to `A`
and an additive realization `A → M` injective on the subgroup the lifts generate
(`RootPairing.torsion_invariant_step`). Fixedness and the natural-sum condition are then required
and obtained in `A` itself, so the step keeps the torsion of the endpoints; this is the form needed
for coinvariant cocharacter lattices. Applied to the flipped root pairing and the flipped base,
these results give steps by sums of the coroots of an orbit of positive roots between fixed
coweights dominant for the flipped base (`RootPairing.ambient_coroot_step`,
`RootPairing.torsion_lattice_coroot_step`).

## Main results

* `RootPairing.OrbitSumRealization.invariant_step`: for any orbit-sum realization of `(P, b, σ)`,
  two distinct `σ`-fixed dominant weights `λ ≤ μ` admit a step `λ + β` by the orbit sum `β` of a
  positive root.
* `RootPairing.ambient_invariant_step`: the step for a finite reduced crystallographic root pairing
  over a linearly ordered field, for weights with central components.
* `RootPairing.torsion_invariant_step`: the step in an abelian group of lifts, keeping torsion.
* `RootPairing.ambient_coroot_step` and `RootPairing.torsion_lattice_coroot_step`: the same steps
  for coweights, by sums of the coroots of an orbit of positive roots.

## References

* M. Rapoport, *A positivity property of the Satake isomorphism*, Manuscripta Math. 101 (2000),
  153–166, Lemma 2.3.
* J. R. Stembridge, *Folding by automorphisms*, note of 20 August 2008, Claim 4.
* M. Kisin, R. Zhou, *Independence of ℓ for Frobenius conjugacy classes attached to abelian
  varieties*, Ann. of Math. 202 (2025), 1077–1156, proof of Proposition 5.2.3.
-/

public section

namespace RootPairing

open TauCeti

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]

/-- An element of the group generated by root lifts whose image under an injective realization is
a natural combination of simple roots is the same natural combination of the simple lifts. -/
private theorem mem_closure_image_support_of_injOn {R : Type*} [CommRing R] [Module R M]
    [Module R N] {P : RootPairing ι R M N} {b : P.Base} {A : Type*} [AddCommGroup A] {r : ι → A}
    {f : A →+ M} (hfr : ∀ i, f (r i) = P.root i)
    (hf : Set.InjOn f (AddSubgroup.closure (Set.range r))) {v : A}
    (hv : v ∈ AddSubgroup.closure (Set.range r)) (hfv : f v ∈ posRootCone P b) :
    v ∈ AddSubmonoid.closure (r '' b.support) := by
  obtain ⟨n, hn⟩ := (mem_posRootCone P b).mp hfv
  have hsum : ∑ j ∈ b.support, n j • r j ∈ AddSubgroup.closure (Set.range r) :=
    sum_mem fun j _ ↦ nsmul_mem (AddSubgroup.subset_closure (Set.mem_range_self j)) _
  rw [hf hv hsum (by simp [hn, hfr])]
  exact sum_mem fun j hj ↦ nsmul_mem (AddSubmonoid.subset_closure (Set.mem_image_of_mem r hj)) _

section Ordered

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] [Module R M] [Module R N]

namespace OrbitSumRealization

variable {P : RootPairing ι R M N} [Finite ι] [P.IsCrystallographic] {b : P.Base} {σ : P.Aut}

/-- **The invariant Stembridge step.** Let `F` be an orbit-sum realization of a based automorphism
`σ`, and let `lam ≠ mu` be `σ`-fixed dominant weights with `mu - lam` in the positive root monoid
`Q⁺`. Then there is a positive root whose distinct orbit sum `β` makes `lam + β` dominant with
`mu - (lam + β)` still in `Q⁺`.

The orbit sum `β` is nonzero and lies in `Q⁺` (`RootPairing.orbitSum_ne_zero`,
`RootPairing.orbitSum_mem_posRootCone`), so the step strictly increases `lam` in the integral root
order, and `lam + β` is again `σ`-fixed (`RootPairing.orbitSum_mem_fixedSubmodule`). Neither
endpoint needs integral simple-coroot values. -/
theorem invariant_step (F : P.OrbitSumRealization b σ)
    (hσ : ∀ j ∈ b.support, σ.indexEquiv j ∈ b.support) {lam mu : M}
    (hlamσ : lam ∈ LinearMap.fixedSubmodule σ.weightMap)
    (hmuσ : mu ∈ LinearMap.fixedSubmodule σ.weightMap)
    (hlam : lam ∈ dominantChamber P b) (hmu : mu ∈ dominantChamber P b) (hne : lam ≠ mu)
    (hle : mu - lam ∈ posRootCone P b) :
    ∃ i, b.IsPos i ∧ lam + P.orbitSum σ i ∈ dominantChamber P b ∧
      mu - (lam + P.orbitSum σ i) ∈ posRootCone P b := by
  -- Move the endpoints into the fold, where Stembridge's lemma applies.
  let x : LinearMap.fixedSubmodule σ.weightMap := ⟨lam, hlamσ⟩
  let y : LinearMap.fixedSubmodule σ.weightMap := ⟨mu, hmuσ⟩
  have hx : x ∈ dominantChamber F.pairing F.base := (F.coe_mem_dominantChamber_iff hσ x).mp hlam
  have hy : y ∈ dominantChamber F.pairing F.base := (F.coe_mem_dominantChamber_iff hσ y).mp hmu
  have hxy : x ≠ y := fun h ↦ hne (congrArg Subtype.val h)
  have hyx : y - x ∈ posRootCone F.pairing F.base := (F.coe_mem_posRootCone_iff hσ).mp hle
  obtain ⟨u, hu, hdom, hcone⟩ := stembridge_step F.pairing F.base hx hy hxy hyx
  -- The positive folded root is the orbit sum of a positive root of `P`.
  obtain ⟨i, hi, hiu⟩ := (F.isPos_iff_exists_isPos hσ u).mp hu
  have hcoe : ((x + F.pairing.root u : LinearMap.fixedSubmodule σ.weightMap) : M) =
      lam + P.orbitSum σ i := by
    rw [Submodule.coe_add, F.coe_root, ← hiu]
  refine ⟨i, hi, ?_, ?_⟩
  · rw [← hcoe]
    exact (F.coe_mem_dominantChamber_iff hσ _).mpr hdom
  · have h := (F.coe_mem_posRootCone_iff hσ).mpr hcone
    rwa [Submodule.coe_sub, hcoe] at h

end OrbitSumRealization

end Ordered

section Ambient

variable {L : Type*} [Field L] [LinearOrder L] [IsStrictOrderedRing L] [Module L M] [Module L N]
  {P : RootPairing ι L M N} [Finite ι] [P.IsCrystallographic] [P.IsReduced] {b : P.Base}
  {σ : P.Aut}

/-- **The invariant Stembridge step.** Let `P` be a finite reduced crystallographic root pairing
over a linearly ordered field, whose roots need not span, let `b` be a base and `σ` an automorphism
permuting the simple roots. If `lam ≠ mu` are `σ`-fixed dominant weights with `mu - lam` in `Q⁺`,
there is a positive root whose distinct orbit sum `β` is nonzero and in `Q⁺`, and makes `lam + β`
`σ`-fixed and dominant with `mu - (lam + β)` still in `Q⁺`. Thus `lam < lam + β ≤ mu` in the
integral root order. Neither endpoint needs integral simple-coroot values. The step is taken from
`lam` itself, not from its projection to the root span: since `β` lies in the root span,
`lam + β` has the central component of `lam`, and it lies in every additive subgroup containing
`lam` and the roots (`RootPairing.orbitSum_mem`). -/
theorem ambient_invariant_step (hσ : ∀ j ∈ b.support, σ.indexEquiv j ∈ b.support) {lam mu : M}
    (hlamσ : lam ∈ LinearMap.fixedSubmodule σ.weightMap)
    (hmuσ : mu ∈ LinearMap.fixedSubmodule σ.weightMap)
    (hlam : lam ∈ dominantChamber P b) (hmu : mu ∈ dominantChamber P b) (hne : lam ≠ mu)
    (hle : mu - lam ∈ posRootCone P b) :
    ∃ i, b.IsPos i ∧ P.orbitSum σ i ≠ 0 ∧ P.orbitSum σ i ∈ posRootCone P b ∧
      lam + P.orbitSum σ i ∈ LinearMap.fixedSubmodule σ.weightMap ∧
      lam + P.orbitSum σ i ∈ dominantChamber P b ∧
      mu - (lam + P.orbitSum σ i) ∈ posRootCone P b := by
  have hsub : mu - lam ∈ P.rootSpan L :=
    P.sub_mem_rootSpan_of_rootLE b ((rootLE_iff_sub_mem_posRootCone P b).mpr hle)
  -- The root-span projection of a `σ`-fixed weight is fixed by the restriction of `σ`.
  have hfix {z : M} (hz : z ∈ LinearMap.fixedSubmodule σ.weightMap) :
      P.rootSpanProj z ∈ LinearMap.fixedSubmodule (σ.restrictScalars' L).weightMap := by
    rw [LinearMap.mem_fixedSubmodule_iff] at hz ⊢
    refine Subtype.ext ?_
    rw [Equiv.toHom_restrictScalars', Hom.coe_weightMap_restrictScalars',
      ← Hom.coe_rootSpanProj_weightMap, hz]
  have hσ' : ∀ j ∈ (b.restrictScalars' L).support,
      (σ.restrictScalars' L).indexEquiv j ∈ (b.restrictScalars' L).support := by
    simpa only [Base.support_restrictScalars', Equiv.indexEquiv_restrictScalars'] using hσ
  have hne' : P.rootSpanProj lam ≠ P.rootSpanProj mu :=
    (P.rootSpanProj_inj_of_sub_mem hsub).not.mpr hne
  have hle' : P.rootSpanProj mu - P.rootSpanProj lam ∈
      posRootCone (P.restrictScalars' L) (b.restrictScalars' L) := by
    rwa [mem_posRootCone_restrictScalars'_iff, P.coe_sub_rootSpanProj_eq_sub_of_sub_mem hsub]
  -- The step in the fold of the restriction of `P` to its root span.
  obtain ⟨i, hi, hidom, hicone⟩ :=
    ((P.restrictScalars' L).orbitSumRealization (b.restrictScalars' L) (σ.restrictScalars' L)
      hσ').invariant_step hσ' (hfix hlamσ) (hfix hmuσ)
      ((P.rootSpanProj_mem_dominantChamber_iff b).mpr hlam)
      ((P.rootSpanProj_mem_dominantChamber_iff b).mpr hmu) hne' hle'
  -- Projecting `lam + β` to the root span gives the projection of `lam` plus the folded orbit sum.
  rw [← P.rootSpanProj_orbitSum, ← map_add] at hidom hicone
  have hsub' : mu - (lam + P.orbitSum σ i) ∈ P.rootSpan L := by
    rw [← sub_sub]
    exact sub_mem hsub (orbitSum_mem fun j ↦ Submodule.subset_span (Set.mem_range_self j))
  have hi' : b.IsPos i := (b.isPos_restrictScalars'_iff L i).mp hi
  refine ⟨i, hi', orbitSum_ne_zero hσ i, orbitSum_mem_posRootCone hσ hi',
    add_mem hlamσ (orbitSum_mem_fixedSubmodule P σ i),
    (P.rootSpanProj_mem_dominantChamber_iff b).mp hidom, ?_⟩
  rwa [mem_posRootCone_restrictScalars'_iff, P.coe_sub_rootSpanProj_eq_sub_of_sub_mem hsub']
    at hicone

/-- **The invariant Stembridge step in an abelian group with torsion.** Let `P` be a finite
reduced crystallographic root pairing over a linearly ordered field, whose roots need not span, and
`σ` an automorphism permuting the simple roots of a base `b`. Let `A` be an abelian group, possibly
with torsion, with lifts `r i ∈ A` of the roots under an additive realization `f : A →+ M` that is
injective on the subgroup generated by the lifts, and an additive endomorphism `τ` of `A`, for
instance an automorphism, compatible with `σ` on `f` and on the lifts. Let `lam ≠ mu` be `τ`-fixed
elements of `A` with dominant images such that `mu - lam` is a natural combination of the lifts of
the simple roots. Then for some positive root, the sum `β` of the lifts of its distinct `σ`-orbit
is nonzero, `lam + β` is `τ`-fixed with dominant image, and `β` and `mu - (lam + β)` are natural
combinations of the lifts of the simple roots.

Fixedness and the comparison hold in `A` itself, not only after realization, so the step keeps the
torsion of `lam` and `mu`. Fixedness of the image of `lam` alone would not suffice: a `τ` acting
trivially on `M` can move a torsion class. -/
theorem torsion_invariant_step {A : Type*} [AddCommGroup A]
    (hσ : ∀ j ∈ b.support, σ.indexEquiv j ∈ b.support) {r : ι → A} {f : A →+ M}
    (hfr : ∀ i, f (r i) = P.root i) (hf : Set.InjOn f (AddSubgroup.closure (Set.range r)))
    {τ : A →+ A} (hτf : ∀ x, f (τ x) = σ.weightMap (f x))
    (hτr : ∀ i, τ (r i) = r (σ.indexEquiv i)) {lam mu : A} (hlamτ : τ lam = lam)
    (hmuτ : τ mu = mu) (hlam : f lam ∈ dominantChamber P b) (hmu : f mu ∈ dominantChamber P b)
    (hne : lam ≠ mu) (hle : mu - lam ∈ AddSubmonoid.closure (r '' b.support)) :
    ∃ i, b.IsPos i ∧ ∑ j ∈ P.orbitIndices σ i, r j ≠ 0 ∧
      τ (lam + ∑ j ∈ P.orbitIndices σ i, r j) = lam + ∑ j ∈ P.orbitIndices σ i, r j ∧
      f (lam + ∑ j ∈ P.orbitIndices σ i, r j) ∈ dominantChamber P b ∧
      ∑ j ∈ P.orbitIndices σ i, r j ∈ AddSubmonoid.closure (r '' b.support) ∧
      mu - (lam + ∑ j ∈ P.orbitIndices σ i, r j) ∈ AddSubmonoid.closure (r '' b.support) := by
  have hcl : AddSubmonoid.closure (r '' b.support) ≤
      (AddSubgroup.closure (Set.range r)).toAddSubmonoid :=
    AddSubmonoid.closure_le.mpr fun _ ⟨j, _, hj⟩ ↦ AddSubgroup.subset_closure ⟨j, hj⟩
  have hmap : (AddSubmonoid.closure (r '' b.support)).map f = posRootCone P b := by
    rw [AddMonoidHom.map_mclosure, Set.image_image, posRootCone_def]
    simp only [hfr]
  have hsub : mu - lam ∈ AddSubgroup.closure (Set.range r) := hcl hle
  have hfix {z : A} (hz : τ z = z) : f z ∈ LinearMap.fixedSubmodule σ.weightMap := by
    rw [LinearMap.mem_fixedSubmodule_iff, ← hτf, hz]
  have hfne : f lam ≠ f mu := by
    intro h
    refine hne (sub_eq_zero.mp (hf hsub (zero_mem _) ?_)).symm
    rw [map_sub, h, sub_self, map_zero]
  have hfle : f mu - f lam ∈ posRootCone P b := by
    rw [← map_sub, ← hmap]
    exact AddSubmonoid.mem_map_of_mem f hle
  obtain ⟨i, hi, hne0, hβcone, -, hdom, hcone⟩ :=
    ambient_invariant_step hσ (hfix hlamτ) (hfix hmuτ) hlam hmu hfne hfle
  -- The sum of the lifts of the orbit realizes the orbit sum and is fixed by `τ`.
  have hfβ : f (∑ j ∈ P.orbitIndices σ i, r j) = P.orbitSum σ i := by
    simp only [map_sum, hfr, orbitSum_def]
  have hτβ : τ (∑ j ∈ P.orbitIndices σ i, r j) = ∑ j ∈ P.orbitIndices σ i, r j := by
    rw [map_sum]
    exact Finset.sum_equiv σ.indexEquiv (fun _ ↦ indexEquiv_mem_orbitIndices_iff.symm)
      fun j _ ↦ hτr j
  have hβ : ∑ j ∈ P.orbitIndices σ i, r j ∈ AddSubgroup.closure (Set.range r) :=
    sum_mem fun j _ ↦ AddSubgroup.subset_closure (Set.mem_range_self j)
  refine ⟨i, hi, fun h ↦ hne0 (by rw [← hfβ, h, map_zero]), by rw [map_add, hlamτ, hτβ],
    by rwa [map_add, hfβ], ?_, ?_⟩
  · refine mem_closure_image_support_of_injOn hfr hf hβ ?_
    rwa [hfβ]
  · refine mem_closure_image_support_of_injOn hfr hf ?_ ?_
    · rw [← sub_sub]
      exact sub_mem hsub hβ
    · rwa [map_sub, map_add, hfβ]

/-! ### Coroot steps

Coweights, the weights of the flipped pairing `P.flip`, are dominant for the flipped base `b.flip`
when every simple root is nonnegative on them, and are compared through natural sums of simple
coroots, the positive root monoid of `b.flip`. An automorphism `σ` of `P` acts on them through
`RootPairing.Equiv.autFlip P σ`, the inverse of its coweight-space map, which permutes the coroots
as `σ` permutes the roots. -/

/-- **The invariant Stembridge step for coweights.** Let `P` be a finite reduced crystallographic
root pairing over a linearly ordered field, whose coroots need not span, and `σ` an automorphism
permuting the simple roots of a base `b`. If `lam ≠ mu` are coweights fixed by the coweight-space
map of `σ`, dominant for the flipped base, with `mu - lam` a natural sum of simple coroots, then
there is a positive root `αᵢ` such that the sum `β` of the distinct coroots of its `σ`-orbit is
nonzero and a natural sum of simple coroots, and makes `lam + β` fixed and dominant with
`mu - (lam + β)` still a natural sum of simple coroots.

Since `β` is a sum of coroots, `lam + β` keeps the component of `lam` on which every root vanishes,
and lies in every additive subgroup containing `lam` and the coroots, such as a cocharacter
lattice. -/
theorem ambient_coroot_step (hσ : ∀ j ∈ b.support, σ.indexEquiv j ∈ b.support) {lam mu : N}
    (hlamσ : lam ∈ LinearMap.fixedSubmodule σ.coweightMap)
    (hmuσ : mu ∈ LinearMap.fixedSubmodule σ.coweightMap)
    (hlam : lam ∈ dominantChamber P.flip b.flip) (hmu : mu ∈ dominantChamber P.flip b.flip)
    (hne : lam ≠ mu) (hle : mu - lam ∈ posRootCone P.flip b.flip) :
    ∃ i, b.IsPos i ∧ ∑ j ∈ P.orbitIndices σ i, P.coroot j ≠ 0 ∧
      ∑ j ∈ P.orbitIndices σ i, P.coroot j ∈ posRootCone P.flip b.flip ∧
      lam + ∑ j ∈ P.orbitIndices σ i, P.coroot j ∈ LinearMap.fixedSubmodule σ.coweightMap ∧
      lam + ∑ j ∈ P.orbitIndices σ i, P.coroot j ∈ dominantChamber P.flip b.flip ∧
      mu - (lam + ∑ j ∈ P.orbitIndices σ i, P.coroot j) ∈ posRootCone P.flip b.flip := by
  rw [← Equiv.fixedSubmodule_weightMap_autFlip] at hlamσ hmuσ
  obtain ⟨i, hi, h⟩ := ambient_invariant_step (σ := Equiv.autFlip P σ)
    (by simpa only [Base.flip_support, Equiv.indexEquiv_autFlip] using hσ) hlamσ hmuσ hlam hmu
    hne hle
  rw [orbitSum_autFlip, Equiv.fixedSubmodule_weightMap_autFlip] at h
  exact ⟨i, (Base.isPos_flip_iff P b i).mp hi, h⟩

/-- **The invariant Stembridge step for coweights in an abelian group with torsion.** Let `P` be a
finite reduced crystallographic root pairing over a linearly ordered field, whose coroots need not
span, and `σ` an automorphism permuting the simple roots of a base `b`. Let `A` be an abelian group,
possibly with torsion, such as a group of coinvariants of a cocharacter lattice, with lifts
`r i ∈ A` of the coroots under an additive realization `f : A →+ N` that is injective on the
subgroup generated by the lifts, and an additive endomorphism `τ` of `A` lifting the inverse of the
coweight-space map of `σ` and permuting the lifts as `σ` permutes the roots. Let `lam ≠ mu` be
`τ`-fixed elements of `A` whose images are dominant for the flipped base, such that `mu - lam` is a
natural combination of the lifts of the simple coroots. Then for some positive root, the sum `β` of
the lifts of the coroots of its distinct `σ`-orbit is nonzero, `lam + β` is `τ`-fixed with
dominant image, and `β` and `mu - (lam + β)` are natural combinations of the lifts of the simple
coroots. As in `RootPairing.torsion_invariant_step`, the step keeps the torsion of `lam` and
`mu`. -/
theorem torsion_lattice_coroot_step {A : Type*} [AddCommGroup A]
    (hσ : ∀ j ∈ b.support, σ.indexEquiv j ∈ b.support) {r : ι → A} {f : A →+ N}
    (hfr : ∀ i, f (r i) = P.coroot i) (hf : Set.InjOn f (AddSubgroup.closure (Set.range r)))
    {τ : A →+ A} (hτf : ∀ x, σ.coweightMap (f (τ x)) = f x)
    (hτr : ∀ i, τ (r i) = r (σ.indexEquiv i)) {lam mu : A} (hlamτ : τ lam = lam)
    (hmuτ : τ mu = mu) (hlam : f lam ∈ dominantChamber P.flip b.flip)
    (hmu : f mu ∈ dominantChamber P.flip b.flip) (hne : lam ≠ mu)
    (hle : mu - lam ∈ AddSubmonoid.closure (r '' b.support)) :
    ∃ i, b.IsPos i ∧ ∑ j ∈ P.orbitIndices σ i, r j ≠ 0 ∧
      τ (lam + ∑ j ∈ P.orbitIndices σ i, r j) = lam + ∑ j ∈ P.orbitIndices σ i, r j ∧
      f (lam + ∑ j ∈ P.orbitIndices σ i, r j) ∈ dominantChamber P.flip b.flip ∧
      ∑ j ∈ P.orbitIndices σ i, r j ∈ AddSubmonoid.closure (r '' b.support) ∧
      mu - (lam + ∑ j ∈ P.orbitIndices σ i, r j) ∈ AddSubmonoid.closure (r '' b.support) := by
  have hτf' (x : A) : f (τ x) = (Equiv.autFlip P σ).weightMap (f x) := by
    rw [← Equiv.weightEquiv_apply, Equiv.weightEquiv_autFlip, LinearEquiv.eq_symm_apply,
      Equiv.coweightEquiv_apply, hτf]
  obtain ⟨i, hi, h⟩ := torsion_invariant_step (P := P.flip) (b := b.flip)
    (σ := Equiv.autFlip P σ)
    (by simpa only [Base.flip_support, Equiv.indexEquiv_autFlip] using hσ) hfr hf hτf'
    (by simpa only [Equiv.indexEquiv_autFlip] using hτr) hlamτ hmuτ hlam hmu hne
    (by rwa [Base.flip_support])
  rw [orbitIndices_autFlip, Base.flip_support] at h
  exact ⟨i, (Base.isPos_flip_iff P b i).mp hi, h⟩

end Ambient

end RootPairing
