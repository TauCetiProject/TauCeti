/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.Restriction
public import TauCeti.LinearAlgebra.RootSystem.CoweightLattice.Basis
public import TauCeti.LinearAlgebra.RootSystem.CoweightLattice.Coinvariants
public import TauCeti.LinearAlgebra.RootSystem.Coxeter.Presentation
public import TauCeti.LinearAlgebra.RootSystem.Dominance.LeastDominant
public import TauCeti.LinearAlgebra.RootSystem.HodgeInvariants
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Vector
import TauCeti.LinearAlgebra.RootSystem.Dominance.Majorant
import TauCeti.LinearAlgebra.RootSystem.Flip

/-!
# The double-flat coweight

Let `P` be a finite reduced crystallographic root pairing with coweight space `N`, let `b` be a
base, and let `σ` be an automorphism of `P` preserving `b`, such as the action of Frobenius on the
root system of a quasi-split group. An element `w = x t^λ y` of the Iwahori–Weyl group, with `λ`
dominant and `t^λ y` minimal in its coset `W₀ t^λ y`, has an auxiliary dominant coweight

`λ_w^♭♭ = λ -_dom (ρ_J^∨ + η_J^∨)`,

where `J = {s : s y < y}` is the left descent set of `y`, `ρ_J^∨` is the sum of the fundamental
coweights of `J`, `η_J^∨` is the dominant representative of `-σ⁻¹(ρ_J^∨)`, and `-_dom` is dominant
subtraction (`RootPairing.leastDominant`). It is the lower bound in He's reduction of an element `w`
of the shrunken Weyl chambers to an element `a t^γ` with `a` in the finite Weyl group: there `γ` is
dominant with `γ ≥ λ_w^♭♭`.

The construction makes sense for every coweight `r` in place of `ρ_J^∨`, and most of its properties
do not depend on the choice. So this file defines `η` and `λ^♭♭` for a general `r`
(`RootPairing.Base.twistedDual`, `RootPairing.Base.doubleFlat`), and then takes `r = ρ_J^∨`
(`RootPairing.Base.doubleFlatOfWeyl`). For `r` in the coweight lattice `P^∨`:

* `λ^♭♭` is the least dominant coweight above `λ - r - η`;
* `λ^♭♭ - λ` is congruent to `σ⁻¹ r - r` modulo the coroot lattice `Q^∨`, so `λ^♭♭` and `λ` have the
  same image in the `σ`-coinvariants of `P^∨ / Q^∨`;
* if `λ` and `r` are dominant and `r + η` lies in `Q^∨`, equivalently if `σ⁻¹ r - r` does, then
  `λ^♭♭ ≤ λ`.
  This holds when `σ` is trivial. It can fail otherwise: for the unitary form of `A₂`, `λ = ρ^∨`
  and `J = {s₁}`, the coweight `λ^♭♭` is `ϖ₁` and `λ - λ^♭♭ = ϖ₂` is not in `Q^∨`.

The coweight `λ^♭♭` lies in `P^∨`, and need not be a cocharacter of the original group. If a lattice
contains the coroots and `λ - r - η`, it also contains `λ^♭♭`
(`RootPairing.Base.doubleFlat_mem`).

An automorphism `σ` of `P` acts on `N` by `σ.coweightEquiv.symm`, so `σ⁻¹ r` is
`σ.coweightEquiv r`. The definitions make sense for every automorphism `σ`, and only the formula
`RootPairing.Base.root'_twistedDual` assumes that it preserves `b`. Dominance and integral root
dominance of coweights are those of the flipped pairing `P.flip` and base `b.flip`.

## Main definitions

* `RootPairing.Base.twistedDual`: the dominant representative `η` of `-σ⁻¹ r`.
* `RootPairing.Base.doubleFlat`: the coweight `λ^♭♭ = λ -_dom (r + η)`.
* `RootPairing.Base.doubleFlatOfWeyl`: the coweight `λ_w^♭♭` of `w = x t^λ y`, for
  `r = ρ_J^∨` and `J` the left descent set of `y` (`CoxeterSystem.leftDescents`).

## Main results

* `RootPairing.Base.twistedDual_basedPart`: `η` depends only on the based part of `σ`.
* `RootPairing.Base.doubleFlat_rootLE_iff`: the universal property of `λ^♭♭`.
* `RootPairing.Base.doubleFlat_rootLE_dominantRepresentative`: `λ^♭♭` lies below the dominant
  representative of `λ - r + u σ⁻¹ r` for every `u` in the Weyl group, for `λ` and `r` in `P^∨`.
* `RootPairing.Base.doubleFlat_sub_mem_corootSpan`: for `r` in `P^∨`, `λ^♭♭` is
  `λ + σ⁻¹ r - r` modulo `Q^∨`.
* `RootPairing.Base.coweightCoinvariantsMk_doubleFlat` and
  `RootPairing.Base.hodgeSharp_doubleFlat`: `λ^♭♭` and `λ` have the same class in the
  coinvariants.
* `RootPairing.Base.doubleFlat_rootLE_self_iff`: `λ^♭♭ ≤ λ` exactly when `r + η` is a natural
  combination of simple coroots, for `λ` dominant; `RootPairing.Base.doubleFlat_rootLE_self` is the
  case of `r` dominant and `r + η` in `Q^∨`.
* `RootPairing.Base.rootConeLE_sub_twoWeylVector_doubleFlatOfWeyl`: `λ - 2ρ^∨ ≤ λ_w^♭♭` in cone
  dominance.

## References

* X. He, *Cordial elements and dimensions of affine Deligne–Lusztig varieties*, Forum Math. Pi 9
  (2021), e9, §5.2 (the definition), Theorem 5.5 (the reduction) and §6.4.
-/

public section

open TauCeti

namespace RootPairing.Base

variable {ι R M N : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : RootPairing ι R M N} [Finite ι] [P.IsCrystallographic] [P.flip.IsReduced]
  (b : P.Base) (σ : P.Aut)

/-! ### The twisted dual of a coweight -/

/-- **The twisted dual** `η` of a coweight `r`: the dominant representative of `-σ⁻¹ r`. For
`r = ρ_J^∨` this is He's `η_J^∨`. -/
noncomputable def twistedDual (r : N) : N :=
  P.flip.dominantRepresentative b.flip (-σ.coweightEquiv r)

/-- The twisted dual is the dominant representative of `-σ⁻¹ r`, by definition. -/
theorem twistedDual_def (r : N) :
    b.twistedDual σ r = P.flip.dominantRepresentative b.flip (-σ.coweightEquiv r) :=
  (rfl)

/-- The twisted dual is dominant. -/
theorem twistedDual_mem_dominantChamber (r : N) :
    b.twistedDual σ r ∈ dominantChamber P.flip b.flip :=
  P.flip.dominantRepresentative_mem_dominantChamber b.flip _

@[simp]
theorem twistedDual_zero : b.twistedDual σ 0 = 0 := by
  rw [twistedDual_def, map_zero, neg_zero, dominantRepresentative_zero]

variable {b σ} in
/-- For a dominant coweight `r` and an automorphism `σ` preserving the base, the twisted dual is
`-w₀ σ⁻¹ r`: the root `αᵢ` takes at it the value of `σ (-w₀ αᵢ)` at `r`. -/
theorem root'_twistedDual (hσ : σ ∈ b.basedAut) {r : N}
    (hr : r ∈ dominantChamber P.flip b.flip) (i : ι) :
    P.root' i (b.twistedDual σ r) = P.root' (σ.indexEquiv (opposition P.flip b.flip i)) r := by
  have hσr : σ.coweightEquiv r ∈ dominantChamber P.flip b.flip := by
    -- The based automorphism of `P.flip` given by `σ` carries `σ⁻¹ r` to `r`.
    refine (smul_mem_dominantChamber_iff_of_mem_basedAut
      (autFlip_mem_basedAut_flip_iff.mpr hσ)).mp ?_
    rwa [Equiv.autFlip_smul_coweight, LinearEquiv.symm_apply_apply]
  rw [twistedDual_def, dominantRepresentative_neg, dominantRepresentative_eq_self_iff.mpr hσr,
    ← flip_coroot', coroot'_oppositionAut_smul, flip_coroot', σ.root'_coweightEquiv_apply]

/-- The twisted dual depends on `σ` only through its based part. -/
@[simp]
theorem twistedDual_basedPart [P.IsReduced] (r : N) :
    b.twistedDual (b.basedPart σ) r = b.twistedDual σ r := by
  -- Multiplying `σ` by an element of the Weyl group moves `-σ⁻¹ r` in its Weyl orbit.
  obtain ⟨w, hw, h⟩ := b.exists_weylGroup_mul_eq_basedPart σ
  have hsmul (g : P.Aut) : -g.coweightEquiv r = Equiv.autFlip P g⁻¹ • -r := by
    rw [map_inv, eq_inv_smul_iff]
    simp [Equiv.autFlip_smul_coweight]
  rw [twistedDual_def, twistedDual_def, dominantRepresentative_eq_iff, ← h, hsmul, hsmul]
  refine ⟨⟨Equiv.autFlip P (σ⁻¹ * w⁻¹ * σ), Equiv.autFlip_mem_weylGroup ?_⟩, ?_⟩
  · simpa using P.weylGroup_normal.conj_mem w⁻¹ (inv_mem hw) σ⁻¹
  · dsimp only
    rw [Subgroup.mk_smul, ← mul_smul, ← map_mul, mul_inv_rev, mul_inv_cancel_right]

/-- The twisted dual of an element of the coweight lattice is congruent to `-σ⁻¹ r` modulo the
coroot lattice. -/
theorem twistedDual_add_coweightEquiv_mem_corootSpan {r : N} (hr : r ∈ P.coweightLattice) :
    b.twistedDual σ r + σ.coweightEquiv r ∈ P.corootSpan ℤ := by
  rw [twistedDual_def, ← sub_neg_eq_add]
  -- The root span of `P.flip` is the coroot span of `P`, and `P.flip.flip` is `P`, by definition.
  exact dominantRepresentative_sub_self_mem_rootSpan b.flip
    (neg_mem (σ.coweightEquiv_apply_mem_coweightLattice hr))

/-- The twisted dual of an element of the coweight lattice lies in the coweight lattice. -/
theorem twistedDual_mem_coweightLattice {r : N} (hr : r ∈ P.coweightLattice) :
    b.twistedDual σ r ∈ P.coweightLattice :=
  (add_mem_cancel_right (σ.coweightEquiv_apply_mem_coweightLattice hr)).mp
    (P.corootSpan_le_coweightLattice (b.twistedDual_add_coweightEquiv_mem_corootSpan σ hr))

/-- The total correction `r + η` lies in the coroot lattice exactly when `σ` fixes the class of `r`
in `P^∨ / Q^∨`. -/
theorem add_twistedDual_mem_corootSpan_iff {r : N} (hr : r ∈ P.coweightLattice) :
    r + b.twistedDual σ r ∈ P.corootSpan ℤ ↔ σ.coweightEquiv r - r ∈ P.corootSpan ℤ := by
  rw [← Submodule.sub_mem_iff_right _ (b.twistedDual_add_coweightEquiv_mem_corootSpan σ hr),
    show b.twistedDual σ r + σ.coweightEquiv r - (r + b.twistedDual σ r) =
      σ.coweightEquiv r - r by abel]

/-! ### The double-flat coweight -/

variable [Archimedean R]

/-- **The double-flat coweight** `λ^♭♭ = λ -_dom (r + η)`: the least dominant coweight above
`λ - r - η`, for `η` the twisted dual of `r`. He's `λ_w^♭♭` is the case `r = ρ_J^∨`
(`RootPairing.Base.doubleFlatOfWeyl`). -/
noncomputable def doubleFlat (lam r : N) : N :=
  P.flip.leastDominant b.flip (lam - r - b.twistedDual σ r)

/-- The double-flat coweight is the dominant subtraction of `η` from `λ - r`, by definition. -/
theorem doubleFlat_def (lam r : N) :
    b.doubleFlat σ lam r = P.flip.leastDominant b.flip (lam - r - b.twistedDual σ r) :=
  (rfl)

/-- The double-flat coweight is the dominant subtraction of `r + η` from `λ`. -/
theorem doubleFlat_eq_leastDominant_sub_add (lam r : N) :
    b.doubleFlat σ lam r = P.flip.leastDominant b.flip (lam - (r + b.twistedDual σ r)) := by
  rw [doubleFlat_def, sub_sub]

/-- The double-flat coweight is the iterated dominant subtraction `(λ -_dom r) -_dom η`. -/
theorem doubleFlat_eq_leastDominant_leastDominant_sub (lam r : N) :
    b.doubleFlat σ lam r =
      P.flip.leastDominant b.flip (P.flip.leastDominant b.flip (lam - r) - b.twistedDual σ r) := by
  rw [leastDominant_leastDominant_sub (b.twistedDual_mem_dominantChamber σ r), doubleFlat_def]

/-- The double-flat coweight is dominant. -/
theorem doubleFlat_mem_dominantChamber (lam r : N) :
    b.doubleFlat σ lam r ∈ dominantChamber P.flip b.flip :=
  P.flip.leastDominant_mem_dominantChamber b.flip _

/-- The double-flat coweight lies above `λ - r - η`. -/
@[simp]
theorem sub_sub_twistedDual_rootLE_doubleFlat (lam r : N) :
    P.flip.rootLE b.flip (lam - r - b.twistedDual σ r) (b.doubleFlat σ lam r) :=
  P.flip.rootLE_leastDominant b.flip _

variable {b σ} in
/-- **The universal property of the double-flat coweight**: a dominant coweight `z` lies above
`λ^♭♭` exactly when `λ ≤ z + (r + η)`. -/
theorem doubleFlat_rootLE_iff {lam r z : N} (hz : z ∈ dominantChamber P.flip b.flip) :
    P.flip.rootLE b.flip (b.doubleFlat σ lam r) z ↔
      P.flip.rootLE b.flip lam (z + (r + b.twistedDual σ r)) := by
  rw [doubleFlat_eq_leastDominant_sub_add, leastDominant_sub_rootLE_iff hz]

/-- For `r = 0` there is no correction: `λ^♭♭` is the least dominant coweight above `λ`, which is
`λ` itself when `λ` is dominant. -/
@[simp]
theorem doubleFlat_zero (lam : N) : b.doubleFlat σ lam 0 = P.flip.leastDominant b.flip lam := by
  rw [doubleFlat_def, twistedDual_zero, sub_zero, sub_zero]

/-- If `λ` is the total correction `r + η`, then `λ^♭♭` is zero. -/
@[simp]
theorem doubleFlat_add_twistedDual (r : N) :
    b.doubleFlat σ (r + b.twistedDual σ r) r = 0 := by
  rw [doubleFlat_eq_leastDominant_sub_add, sub_self,
    leastDominant_eq_self (zero_mem_dominantChamber _ _)]

variable {b σ} in
/-- **Lattices containing the double-flat coweight**: if a lattice contains the simple coroots and
`λ - r - η`, it contains `λ^♭♭`. For the cocharacter lattice of the original group the second
condition is a genuine restriction, as `r` and `η` need not be cocharacters. -/
theorem doubleFlat_mem {S : Type*} [SetLike S N] [AddSubmonoidClass S N] {L : S}
    (hL : ∀ i ∈ b.support, P.coroot i ∈ L) {lam r : N} (h : lam - r - b.twistedDual σ r ∈ L) :
    b.doubleFlat σ lam r ∈ L :=
  -- `P.flip.root` is `P.coroot` and `b.flip.support` is `b.support`, by definition.
  leastDominant_mem (P := P.flip) (b := b.flip) hL h

/-- The double-flat coweight of elements of the coweight lattice lies in the coweight lattice. -/
theorem doubleFlat_mem_coweightLattice {lam r : N} (hlam : lam ∈ P.coweightLattice)
    (hr : r ∈ P.coweightLattice) : b.doubleFlat σ lam r ∈ P.coweightLattice :=
  doubleFlat_mem (fun i _ ↦ P.coroot_mem_coweightLattice i)
    (sub_mem (sub_mem hlam hr) (b.twistedDual_mem_coweightLattice σ hr))

/-- **The class of the double-flat coweight**: for `r` in the coweight lattice and every `λ`, the
coweight `λ^♭♭` is `λ + σ⁻¹ r - r` modulo the coroot lattice. -/
theorem doubleFlat_sub_mem_corootSpan (lam : N) {r : N} (hr : r ∈ P.coweightLattice) :
    b.doubleFlat σ lam r - (lam + (σ.coweightEquiv r - r)) ∈ P.corootSpan ℤ := by
  -- The root span of `P.flip` is the coroot span of `P` by definition.
  have h := sub_mem (P.flip.leastDominant_sub_self_mem_rootSpan b.flip
    (lam - r - b.twistedDual σ r)) (b.twistedDual_add_coweightEquiv_mem_corootSpan σ hr)
  rw [← doubleFlat_def] at h
  rwa [show b.doubleFlat σ lam r - (lam + (σ.coweightEquiv r - r)) =
    b.doubleFlat σ lam r - (lam - r - b.twistedDual σ r) -
      (b.twistedDual σ r + σ.coweightEquiv r) by abel]

variable {σ} in
/-- **The double-flat coweight and `λ` have the same image in the coinvariants of `P^∨ / Q^∨`**
under every action `μ` of a monoid `Γ` such that `σ` is the action of an element of `Γ`. For the
`σ`-coinvariants take the inclusion of `Subgroup.zpowers σ`. -/
@[simp]
theorem coweightCoinvariantsMk_doubleFlat {Γ : Type*} [Monoid Γ] {μ : Γ →* P.Aut}
    (hσ : σ ∈ MonoidHom.mrange μ) {lam r : N} (hlam : lam ∈ P.coweightLattice)
    (hr : r ∈ P.coweightLattice) :
    P.coweightCoinvariantsMk μ
        ⟨b.doubleFlat σ lam r, b.doubleFlat_mem_coweightLattice σ hlam hr⟩ =
      P.coweightCoinvariantsMk μ ⟨lam, hlam⟩ := by
  let r' : P.coweightLattice := ⟨_, σ.coweightEquiv_apply_mem_coweightLattice hr⟩
  -- The class of `σ⁻¹ r` is that of `r`.
  have hr' : P.coweightCoinvariantsMk μ r' = P.coweightCoinvariantsMk μ ⟨r, hr⟩ := by
    rw [← P.coweightCoinvariantsMk_coweightLatticeHom hσ r']
    exact congrArg _ (Subtype.ext (by simp [r']))
  have h := coweightCoinvariantsMk_eq_zero_of_mem_corootSpan μ
    (x := ⟨_, b.doubleFlat_mem_coweightLattice σ hlam hr⟩ - (⟨lam, hlam⟩ + (r' - ⟨r, hr⟩)))
    (by simpa [r'] using b.doubleFlat_sub_mem_corootSpan σ lam hr)
  rwa [map_sub, map_add, map_sub, hr', sub_self, add_zero, sub_eq_zero] at h

variable {b σ} in
/-- **The double-flat coweight lies below a dominant `λ` exactly when the correction `r + η` is a
natural combination of simple coroots.** -/
theorem doubleFlat_rootLE_self_iff {lam r : N} (hlam : lam ∈ dominantChamber P.flip b.flip) :
    P.flip.rootLE b.flip (b.doubleFlat σ lam r) lam ↔
      r + b.twistedDual σ r ∈ posRootCone P.flip b.flip := by
  rw [doubleFlat_eq_leastDominant_sub_add, leastDominant_sub_rootLE_self_iff hlam]

/-- **The double-flat coweight lies below `λ` if the correction `r + η` lies in the coroot
lattice**, for `λ` and `r` dominant. -/
theorem doubleFlat_rootLE_self {lam r : N}
    (hlam : lam ∈ dominantChamber P.flip b.flip) (hr : r ∈ dominantChamber P.flip b.flip)
    (h : r + b.twistedDual σ r ∈ P.corootSpan ℤ) :
    P.flip.rootLE b.flip (b.doubleFlat σ lam r) lam :=
  -- The root span of `P.flip` is the coroot span of `P` by definition.
  (doubleFlat_rootLE_self_iff hlam).mpr (mem_posRootCone_of_mem_dominantChamber_of_mem_rootSpan _ _
    (add_mem_dominantChamber _ _ hr (b.twistedDual_mem_dominantChamber σ r)) h)

/-- **For trivial `σ` the double-flat coweight lies below `λ`**, for `λ` dominant and `r` in the
coweight lattice. Here `r` need not be dominant, because `-r ≤ η`. -/
theorem doubleFlat_one_rootLE_self {lam r : N} (hlam : lam ∈ dominantChamber P.flip b.flip)
    (hr : r ∈ P.coweightLattice) : P.flip.rootLE b.flip (b.doubleFlat 1 lam r) lam := by
  -- `P.flip.flip` is `P` by definition.
  have h := rootLE_dominantRepresentative b.flip
    (neg_mem ((1 : P.Aut).coweightEquiv_apply_mem_coweightLattice hr))
  rw [← twistedDual_def, rootLE_iff_sub_mem_posRootCone] at h
  rw [doubleFlat_rootLE_self_iff hlam, add_comm]
  simpa using h

/-- **The double-flat coweight is bounded by Weyl translates**: for `λ` and `r` in the coweight
lattice, `λ^♭♭` lies below the dominant representative of `λ - r + u σ⁻¹ r` for every `u` in the
Weyl group. -/
theorem doubleFlat_rootLE_dominantRepresentative {lam r : N} (hlam : lam ∈ P.coweightLattice)
    (hr : r ∈ P.coweightLattice) (u : P.flip.weylGroup) :
    P.flip.rootLE b.flip (b.doubleFlat σ lam r)
      (P.flip.dominantRepresentative b.flip (lam - r + u • σ.coweightEquiv r)) := by
  obtain ⟨v, hv : v • (-σ.coweightEquiv r) = b.twistedDual σ r⟩ :=
    P.flip.dominantRepresentative_mem_orbit b.flip (-σ.coweightEquiv r)
  -- `P.flip.flip` is `P` by definition.
  have h := leastDominant_sub_rootLE_dominantRepresentative (P := P.flip) (b := b.flip)
    (b.twistedDual_mem_dominantChamber σ r) (P.flip.rootLE_refl b.flip _) (sub_mem hlam hr)
    (b.twistedDual_mem_coweightLattice σ hr) (u * v⁻¹)
  rwa [← doubleFlat_def, ← hv, mul_smul, inv_smul_smul, smul_neg, sub_neg_eq_add] at h

/-! ### The double-flat coweight of an element `x t^λ y` -/

section Weyl

variable [P.IsRootSystem] [P.IsReduced] (y : P.weylGroup)

/-- **The double-flat coweight** `λ_w^♭♭` of an element `w = x t^λ y`: the double-flat coweight for
`r = ρ_J^∨`, the sum of the fundamental coweights of the left descent set `J` of `y`. It does not
depend on `x`. -/
noncomputable def doubleFlatOfWeyl (lam : N) : N :=
  b.doubleFlat σ lam (b.fundamentalCoweightSum ((weylCoxeterSystem P b).leftDescents y))

/-- The double-flat coweight of `x t^λ y` is the one for `r = ρ_J^∨`, by definition. The general
lemmas on `RootPairing.Base.doubleFlat` apply after rewriting with this. -/
theorem doubleFlatOfWeyl_def (lam : N) :
    b.doubleFlatOfWeyl σ y lam =
      b.doubleFlat σ lam (b.fundamentalCoweightSum ((weylCoxeterSystem P b).leftDescents y)) :=
  (rfl)

/-- For `y = 1` there is no correction: `λ_w^♭♭` is the least dominant coweight above `λ`, which is
`λ` itself when `λ` is dominant (`RootPairing.leastDominant_eq_self`). -/
@[simp]
theorem doubleFlatOfWeyl_weylGroup_one (lam : N) :
    b.doubleFlatOfWeyl σ 1 lam = P.flip.leastDominant b.flip lam := by
  rw [doubleFlatOfWeyl_def, CoxeterSystem.leftDescents_one, fundamentalCoweightSum_empty,
    doubleFlat_zero]

/-- The coweight `λ_w^♭♭` is dominant. -/
theorem doubleFlatOfWeyl_mem_dominantChamber (lam : N) :
    b.doubleFlatOfWeyl σ y lam ∈ dominantChamber P.flip b.flip :=
  b.doubleFlat_mem_dominantChamber σ _ _

/-- The coweight `λ_w^♭♭` lies in the coweight lattice if `λ` does. -/
theorem doubleFlatOfWeyl_mem_coweightLattice {lam : N} (hlam : lam ∈ P.coweightLattice) :
    b.doubleFlatOfWeyl σ y lam ∈ P.coweightLattice :=
  b.doubleFlat_mem_coweightLattice σ hlam (b.fundamentalCoweightSum_mem_coweightLattice _)

variable {σ} in
/-- **`λ_w^♭♭` and `λ` have the same image in the coinvariants of `P^∨ / Q^∨`** under every action
`μ` of a monoid `Γ` such that `σ` is the action of an element of `Γ`. For the `σ`-coinvariants take
the inclusion of `Subgroup.zpowers σ`. -/
@[simp]
theorem coweightCoinvariantsMk_doubleFlatOfWeyl {Γ : Type*} [Monoid Γ] {μ : Γ →* P.Aut}
    (hσ : σ ∈ MonoidHom.mrange μ) {lam : N} (hlam : lam ∈ P.coweightLattice) :
    P.coweightCoinvariantsMk μ
        ⟨b.doubleFlatOfWeyl σ y lam, b.doubleFlatOfWeyl_mem_coweightLattice σ y hlam⟩ =
      P.coweightCoinvariantsMk μ ⟨lam, hlam⟩ :=
  b.coweightCoinvariantsMk_doubleFlat hσ hlam (b.fundamentalCoweightSum_mem_coweightLattice _)

/-- The coweight `λ_w^♭♭` lies above `λ - ρ_J^∨ - η_J^∨`. -/
@[simp]
theorem sub_sub_twistedDual_rootLE_doubleFlatOfWeyl (lam : N) :
    P.flip.rootLE b.flip (lam - b.fundamentalCoweightSum ((weylCoxeterSystem P b).leftDescents y) -
      b.twistedDual σ (b.fundamentalCoweightSum ((weylCoxeterSystem P b).leftDescents y)))
      (b.doubleFlatOfWeyl σ y lam) :=
  b.sub_sub_twistedDual_rootLE_doubleFlat σ _ _

/-- **`λ - 2ρ^∨ ≤ λ_w^♭♭` in cone dominance**, for every coweight `λ`. -/
theorem rootConeLE_sub_twoWeylVector_doubleFlatOfWeyl (lam : N) :
    P.flip.rootConeLE b.flip (lam - twoWeylVector P.flip b.flip) (b.doubleFlatOfWeyl σ y lam) := by
  classical
  let r := b.fundamentalCoweightSum ((weylCoxeterSystem P b).leftDescents y)
  -- The correction `r + η` takes a value at most `2` on each simple root, and `2ρ^∨` takes the
  -- value `2`.
  have hdom : twoWeylVector P.flip b.flip - (r + b.twistedDual σ r) ∈
      dominantChamber P.flip b.flip := by
    have hr {i : ι} (hi : i ∈ b.support) : P.root' i r ≤ 1 := by
      rw [b.root'_fundamentalCoweightSum _ ⟨i, hi⟩]
      split_ifs <;> simp
    refine (mem_dominantChamber_flip_iff P b _).mpr fun i hi ↦ ?_
    have h2 : P.root' i (twoWeylVector P.flip b.flip) = 2 := by
      rw [← flip_coroot']
      exact coroot'_twoWeylVector P.flip b.flip (by rwa [flip_support])
    have hi' := mem_basedAut_iff_forall_mem_support.mp (b.basedPart σ).property _
      (b.flip_support ▸ opposition_mem_support P.flip b.flip (by rwa [flip_support]))
    rw [map_sub, map_add, h2, ← twistedDual_basedPart,
      root'_twistedDual (b.basedPart σ).property (b.fundamentalCoweightSum_mem_dominantChamber _)]
    linarith [hr hi, hr hi']
  refine P.flip.rootConeLE_trans b.flip ?_ (P.flip.rootConeLE_of_rootLE b.flip
    (b.sub_sub_twistedDual_rootLE_doubleFlatOfWeyl σ y lam))
  have h0 := rootConeLE_zero_of_mem_dominantChamber hdom (by simp)
  rw [rootConeLE_iff_sub_mem_hull] at h0 ⊢
  convert h0 using 1
  abel

variable {b σ y} in
/-- **The universal property of `λ_w^♭♭`**: a dominant coweight `z` lies above `λ_w^♭♭` exactly when
`λ ≤ z + (ρ_J^∨ + η_J^∨)`. -/
theorem doubleFlatOfWeyl_rootLE_iff {lam z : N} (hz : z ∈ dominantChamber P.flip b.flip) :
    P.flip.rootLE b.flip (b.doubleFlatOfWeyl σ y lam) z ↔
      P.flip.rootLE b.flip lam
        (z + (b.fundamentalCoweightSum ((weylCoxeterSystem P b).leftDescents y) +
          b.twistedDual σ (b.fundamentalCoweightSum ((weylCoxeterSystem P b).leftDescents y)))) :=
  doubleFlat_rootLE_iff hz

variable {b σ y} in
/-- **`λ_w^♭♭` lies below a dominant `λ` exactly when `ρ_J^∨ + η_J^∨` is a natural combination of
simple coroots.** -/
theorem doubleFlatOfWeyl_rootLE_self_iff {lam : N} (hlam : lam ∈ dominantChamber P.flip b.flip) :
    P.flip.rootLE b.flip (b.doubleFlatOfWeyl σ y lam) lam ↔
      b.fundamentalCoweightSum ((weylCoxeterSystem P b).leftDescents y) +
        b.twistedDual σ (b.fundamentalCoweightSum ((weylCoxeterSystem P b).leftDescents y)) ∈
          posRootCone P.flip b.flip :=
  doubleFlat_rootLE_self_iff hlam

/-- **`λ_w^♭♭ ≤ λ` if `ρ_J^∨ + η_J^∨` lies in the coroot lattice**, for `λ` dominant. -/
theorem doubleFlatOfWeyl_rootLE_self {lam : N} (hlam : lam ∈ dominantChamber P.flip b.flip)
    (h : b.fundamentalCoweightSum ((weylCoxeterSystem P b).leftDescents y) +
      b.twistedDual σ (b.fundamentalCoweightSum ((weylCoxeterSystem P b).leftDescents y)) ∈
        P.corootSpan ℤ) :
    P.flip.rootLE b.flip (b.doubleFlatOfWeyl σ y lam) lam :=
  b.doubleFlat_rootLE_self σ hlam (b.fundamentalCoweightSum_mem_dominantChamber _) h

/-- **For trivial `σ`, `λ_w^♭♭ ≤ λ`**, for `λ` dominant. -/
theorem doubleFlatOfWeyl_one_rootLE_self {lam : N}
    (hlam : lam ∈ dominantChamber P.flip b.flip) :
    P.flip.rootLE b.flip (b.doubleFlatOfWeyl 1 y lam) lam :=
  b.doubleFlat_one_rootLE_self hlam (b.fundamentalCoweightSum_mem_coweightLattice _)

/-- **`λ_w^♭♭` is bounded by Weyl translates**: for `λ` in the coweight lattice, it lies below the
dominant representative of `λ - ρ_J^∨ + u σ⁻¹ ρ_J^∨` for every `u` in the Weyl group. -/
theorem doubleFlatOfWeyl_rootLE_dominantRepresentative {lam : N} (hlam : lam ∈ P.coweightLattice)
    (u : P.flip.weylGroup) :
    P.flip.rootLE b.flip (b.doubleFlatOfWeyl σ y lam)
      (P.flip.dominantRepresentative b.flip
        (lam - b.fundamentalCoweightSum ((weylCoxeterSystem P b).leftDescents y) +
          u • σ.coweightEquiv
            (b.fundamentalCoweightSum ((weylCoxeterSystem P b).leftDescents y)))) :=
  b.doubleFlat_rootLE_dominantRepresentative σ hlam
    (b.fundamentalCoweightSum_mem_coweightLattice _) u

end Weyl

/-! ### The class in the coinvariants of the fundamental group -/

/-- **The double-flat coweight and `λ` have the same integral Hodge invariant** over a root datum
with an action `μ` of `Γ`, when `σ` is the action of an element of `Γ`. The coweight lattice of an
integral pairing is all of `N`, so there is no integrality condition. -/
@[simp]
theorem hodgeSharp_doubleFlat {Γ X Y : Type*} [Monoid Γ] [AddCommGroup X] [AddCommGroup Y]
    {P : RootPairing ι ℤ X Y} [P.flip.IsReduced] (b : P.Base) {μ : Γ →* P.Aut} {σ : P.Aut}
    (hσ : σ ∈ MonoidHom.mrange μ) (lam r : Y) :
    P.hodgeSharp μ (b.doubleFlat σ lam r) = P.hodgeSharp μ lam := by
  obtain ⟨γ, rfl⟩ := hσ
  have h := b.doubleFlat_sub_mem_corootSpan (μ γ) lam (r := r) (by simp)
  have hzero {z : Y} (hz : z ∈ P.corootSpan ℤ) : P.hodgeSharp μ z = 0 := by
    rw [hodgeSharp_apply, (Submodule.Quotient.mk_eq_zero _).mpr hz, map_zero]
  have hσ : P.hodgeSharp μ ((μ γ).coweightEquiv r) = P.hodgeSharp μ r := by
    have h' := P.hodgeSharp_dualGaloisRepresentation μ γ ((μ γ).coweightEquiv r)
    rwa [dualGaloisRepresentation_apply, dualGaloisAction_apply, Equiv.autFlip_smul_coweight,
      LinearEquiv.symm_apply_apply, eq_comm] at h'
  have := hzero h
  rwa [map_sub, map_add, map_sub, hσ, sub_self, add_zero, sub_eq_zero] at this

end RootPairing.Base
