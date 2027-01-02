/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.BaseChange.Chamber
public import TauCeti.LinearAlgebra.RootSystem.DualAction.BaseChange
public import TauCeti.LinearAlgebra.RootSystem.DualAction.Smooth
public import TauCeti.LinearAlgebra.RootSystem.OrbitSum.Integrality
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Orbit.DominantRepresentative
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Vector.Parity
public import TauCeti.RepresentationTheory.Coinvariants.Restriction
public import TauCeti.RepresentationTheory.Smooth.Averaging.BaseChange
import TauCeti.GroupTheory.Perm.Basic
import TauCeti.LinearAlgebra.RootSystem.Dominance.Rational
import TauCeti.LinearAlgebra.RootSystem.Dominance.SmoothAverage
import TauCeti.LinearAlgebra.RootSystem.DualAction.LeviKernel
import TauCeti.LinearAlgebra.RootSystem.Indivisible
import TauCeti.LinearAlgebra.RootSystem.Weyl.Vector.BaseChange
import TauCeti.RepresentationTheory.Coinvariants.Quotient

/-!
# The Hodge invariants of a cocharacter

Let `P` be an integral root datum with cocharacter lattice `N` and base `b`, and let a group `Γ` act
on it by `μ : Γ →* P.Aut`, preserving `b`. The case of interest is the absolute Galois group of a
field acting on the based root datum of a reductive group `G`. The algebraic fundamental group of
`G` is `π₁ = N ⧸ ℤΦ^∨`, and a Weyl orbit in `N` is a geometric conjugacy class of cocharacters of
`G`. This file attaches to a cocharacter `x` its two **Hodge invariants**, which bound the
isocrystals with `G`-structure of type `{x}`:

* the integral invariant `x^♯`, the class of `x` in the coinvariants `(π₁)_Γ`, torsion included;
* the rational invariant `x^◇`, the average `|Γ x*|⁻¹ ∑_{y ∈ Γ x*} y` in `ℚ ⊗ N` of the
  `Γ`-orbit of the dominant representative `x*` of `x`.

Both depend only on the Weyl orbit of `x`. The rational invariant is dominant and fixed by `Γ`. The
two are related through `δ : ℚ ⊗ N → ℚ ⊗ π₁`: the image `δ (x^◇)` is the rational average of `x^♯`.
Rational averaging is an isomorphism `(ℚ ⊗ π₁)_Γ ≃ (ℚ ⊗ π₁)^Γ`
(`Representation.coinvariantsEquivInvariants`), but on the integral coinvariants it kills exactly
the torsion. So `x^♯` is not determined by `x^◇`: for the norm-one torus of a quadratic extension
and `x = 1`, the rational invariant vanishes and the integral one is the nonzero element of `ℤ/2`.

## Implementation notes

The dominance statements use the coweight side of the root system, that is, the flipped pairing
`P.flip` and base `b.flip`, whose weights are the cocharacters. Its reducedness is the assumption
`[P.flip.IsReduced]`; it follows from that of `P` (`RootPairing.flip_isReduced`).

The group `Γ` is a compact topological group whose action on cocharacters is smooth
(`Representation.IsSmooth`). This covers finite groups with the discrete topology, and Galois groups
acting through a finite quotient (`RootPairing.isSmooth_dualGaloisRepresentation_of_isOpen_ker`),
without choosing the quotient. The average is `Representation.smoothAverage`.

The action on `π₁`, and so the integral invariant, only depends on the action on the root datum up
to the Weyl group (`RootPairing.fundamentalGroupRepresentation_eq_of_forall_mul_inv_mem`). For the
rational invariant of a group that is not quasi-split, `μ` should be the action on the based root
datum, that is, the action for the quasi-split inner form.

## Main definitions

* `RootPairing.hodgeSharp P μ`: the integral invariant `x ↦ x^♯`, a linear map.
* `RootPairing.fundamentalGroupCoinvariantsRepresentation P μ I`: the action of `Γ` on the
  coinvariants `(π₁)_I`, for a normal subgroup `I`.
* `RootPairing.Base.hodgeDiamond b μ`: the rational invariant `x ↦ x^◇`.

## Main results

* `RootPairing.ker_hodgeSharp`: `x^♯ = 0` exactly when `x` lies in `ℤΦ^∨` plus the span of the
  differences `σ y - y`.
* `RootPairing.hodgeSharp_eq_hodgeSharp_iff_of_forall_mem_zpowers`: if `Γ` acts through the powers
  of `φ`, then `x^♯ = y^♯` exactly when the classes of `x` and `y` in `π₁` differ by some
  `φ z - z`. `RootPairing.hodgeSharp_eq_hodgeSharp_iff_exists_mem_corootSpan` is the same criterion
  for representatives in `N`.
* `RootPairing.one_tmul_sub_one_tmul_mem_displacementSubgroup`: in that case, if `x^♯ = y^♯`, then
  `x` and `y` agree modulo `ℤΦ^∨ + (1 - φ) V` in `V = S ⊗ N`.
* `RootPairing.Base.exists_sub_mem_span_coroot_of_hodgeSharp_eq`: a criterion for `x` and `y` with
  `x^♯ = y^♯` to have the same invariant for a standard Levi subgroup.
* `RootPairing.coweightParity_eq_of_hodgeSharp_eq`: `x^♯` determines the parity of `⟨2ρ, x⟩`, for
  the sum `2ρ` of the positive roots.
* `RootPairing.hodgeSharp_weylGroup_smul`, `RootPairing.Base.hodgeDiamond_weylGroup_smul`: both
  invariants depend only on the Weyl orbit.
* `RootPairing.Base.hodgeDiamond_eq_finsum_orbit`,
  `RootPairing.Base.hodgeDiamond_eq_finsum_quotient`: the rational invariant as an average over an
  orbit, and over the cosets of an open subgroup, with the index as the explicit normalization.
* `RootPairing.Base.hodgeDiamond_mem_invariants`,
  `RootPairing.Base.hodgeDiamond_mem_dominantChamber`: the rational invariant is fixed by `Γ` and
  dominant.
* `RootPairing.Base.baseChangeHom_autFlip_smul_hodgeDiamond_eq_self`: the same invariance for the
  automorphisms of the extended dual root pairing.
* `RootPairing.Base.rootConeLE_smoothAverage_one_tmul_hodgeDiamond`: `x^◇` dominates the average of
  the `Γ`-orbit of `x`, for an action preserving the base.
* `RootPairing.Base.toLinearMap_twoWeylVector_hodgeDiamond`: `⟨2ρ, x^◇⟩ = ⟨2ρ, x*⟩`, for the sum
  `2ρ` of the positive roots.
* `RootPairing.Base.root'_dominantRepresentative_eq_zero_of_root'_hodgeDiamond_eq_zero`: the roots
  which vanish on `x^◇` vanish on `x*`.
* `RootPairing.Base.baseChange_mkQ_hodgeDiamond`: `δ (x^◇)` is the average of `x^♯`, and
  `RootPairing.Base.isOfFinAddOrder_hodgeSharp_iff`: `x^♯` is torsion exactly when `δ (x^◇) = 0`.
* `RootPairing.Hom.coinvariantsMap_fundamentalGroupIntertwiningMap_hodgeSharp` and
  `RootPairing.Hom.baseChange_coweightMap_hodgeDiamond`: functoriality of the two invariants for a
  morphism of root data with equivariant coweight map, which for `x^◇` also carries simple roots to
  simple roots. For example, this applies to a central extension of reductive groups or the
  projection to the adjoint group. The coweight map need be neither injective nor surjective.
* `RootPairing.Base.hodgeDiamond_map`: transport of `x^◇` along an equivalence of root pairings.
* `RootPairing.compMap_hodgeSharp_comp`,
  `RootPairing.Base.smoothAverage_hodgeDiamond_comp_subtype`: the behaviour of the two invariants
  under restriction of `Γ`.
* `RootPairing.fundamentalGroupCoinvariantsRepresentation_hodgeSharp`: the integral invariant for a
  normal subgroup `I` of `Γ`, with values in `(π₁)_I`, is equivariant for `Γ`.
* `RootPairing.Base.hodgeDiamond_neg`: `(-x)^◇ = -w₀ (x^◇)`.
* `RootPairing.Base.rootConeLE_dominantRepresentative_smoothAverage_hodgeDiamond`: if `Γ` preserves
  the base, the dominant representative of the `Γ`-average of a cocharacter `x` is at most `x^◇`.
  This is a case of `RootPairing.rootConeLE_dominantRepresentative_smoothAverage`.

## References

* M. Kisin, K. Madapusi Pera, S. W. Shin, *Honda–Tate theory for Shimura varieties*, Duke Math. J.
  171 (2022), §1.1.5.
* M. Borovoi, *Abelian Galois cohomology of reductive groups*, Mem. Amer. Math. Soc. 626 (1998),
  §1, for the algebraic fundamental group, its Galois action and its functoriality.
* R. Kottwitz, *Isocrystals with additional structure. II*, Compositio Math. 109 (1997), §6.5, for
  the passage to the adjoint group.
-/

public section

open MulAction Representation TauCeti TensorProduct

namespace RootPairing

variable {ι M N Γ : Type*} [AddCommGroup M] [AddCommGroup N]

/-! ### The integral invariant `μ^♯` -/

section Sharp

variable [Monoid Γ] (P : RootPairing ι ℤ M N) (μ : Γ →* P.Aut)

/-- **The integral Hodge invariant** `x^♯` of a cocharacter `x`: its class in the coinvariants
`π₁_Γ` of the algebraic fundamental group `π₁ = N ⧸ ℤΦ^∨`. Torsion is retained. It depends only on
the Weyl orbit of `x`, so it is the class of the dominant representative
(`RootPairing.hodgeSharp_dominantRepresentative`). -/
noncomputable def hodgeSharp : N →ₗ[ℤ] Coinvariants (P.fundamentalGroupRepresentation μ) :=
  Coinvariants.mk _ ∘ₗ (P.corootSpan ℤ).mkQ

/-- The integral Hodge invariant is the coinvariant class of the class modulo coroots. -/
theorem hodgeSharp_apply (x : N) :
    P.hodgeSharp μ x =
      Coinvariants.mk (P.fundamentalGroupRepresentation μ) (Submodule.Quotient.mk x) :=
  (rfl)

/-- Cocharacters which agree modulo the span of the coroots have the same integral Hodge
invariant. -/
theorem hodgeSharp_eq_of_sub_mem_corootSpan {x y : N} (h : x - y ∈ P.corootSpan ℤ) :
    P.hodgeSharp μ x = P.hodgeSharp μ y := by
  rw [hodgeSharp_apply, hodgeSharp_apply, (Submodule.Quotient.eq _).mpr h]

section Hom

variable {ι₂ M₂ N₂ : Type*} [AddCommGroup M₂] [AddCommGroup N₂] {P} {Q : RootPairing ι₂ ℤ M₂ N₂}
  {μ} {μ' : Γ →* Q.Aut} (f : P.Hom Q) (hf : ∀ γ, f.coweightMap ∘ₗ Q.dualGaloisRepresentation μ' γ =
    P.dualGaloisRepresentation μ γ ∘ₗ f.coweightMap)

/-- **Functoriality of the integral Hodge invariant**: the map `π₁(Q)_Γ → π₁(P)_Γ` induced by a
morphism `f` with equivariant coweight map sends `y^♯` to `f(y)^♯`. -/
@[simp]
theorem Hom.coinvariantsMap_fundamentalGroupIntertwiningMap_hodgeSharp (y : N₂) :
    Coinvariants.map _ _ (f.fundamentalGroupIntertwiningMap hf) (Q.hodgeSharp μ' y) =
      P.hodgeSharp μ (f.coweightMap y) := by
  rw [hodgeSharp_apply, Coinvariants.map_mk, fundamentalGroupIntertwiningMap_mk, hodgeSharp_apply]

include hf in
/-- Cocharacters with the same integral Hodge invariant have images with the same integral Hodge
invariant, if the coweight map is equivariant for the actions of `Γ`. -/
theorem Hom.hodgeSharp_coweightMap_eq_of_hodgeSharp_eq {x y : N₂}
    (h : Q.hodgeSharp μ' x = Q.hodgeSharp μ' y) :
    P.hodgeSharp μ (f.coweightMap x) = P.hodgeSharp μ (f.coweightMap y) := by
  simpa using congrArg (Coinvariants.map _ _ (f.fundamentalGroupIntertwiningMap hf)) h

end Hom

/-- Every coinvariant class of the algebraic fundamental group is `x^♯` for a cocharacter `x`. -/
theorem hodgeSharp_surjective : Function.Surjective (P.hodgeSharp μ) := by
  intro c
  obtain ⟨y, rfl⟩ := Coinvariants.mk_surjective _ c
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  exact ⟨x, P.hodgeSharp_apply μ x⟩

/-- The integral Hodge invariant is unchanged under the Weyl group. -/
@[simp]
theorem hodgeSharp_weylGroup_smul (w : P.flip.weylGroup) (x : N) :
    P.hodgeSharp μ (w • x) = P.hodgeSharp μ x := by
  rw [hodgeSharp_apply, hodgeSharp_apply]
  -- The coroot span of `P` is the root span of `P.flip` by definition.
  exact congrArg _ (weylGroup.mk_rootSpan_smul w x)

/-- The integral Hodge invariant depends only on the orbit under the group generated by the
coreflections. -/
theorem hodgeSharp_eq_of_mem_orbit {x y : N}
    (h : y ∈ orbit (Subgroup.closure (Set.range P.coreflection)) x) :
    P.hodgeSharp μ y = P.hodgeSharp μ x := by
  rw [P.orbit_closure_range_coreflection] at h
  obtain ⟨w, rfl⟩ := h
  exact P.hodgeSharp_weylGroup_smul μ w x

/-- The integral Hodge invariant is unchanged under the action of `Γ`. As a `simp` lemma it applies
before the action is unfolded. -/
@[simp↓]
theorem hodgeSharp_dualGaloisRepresentation (σ : Γ) (x : N) :
    P.hodgeSharp μ (P.dualGaloisRepresentation μ σ x) = P.hodgeSharp μ x := by
  rw [hodgeSharp_apply, ← fundamentalGroupRepresentation_mk, Coinvariants.mk_self_apply,
    hodgeSharp_apply]

/-- **The fibres of the integral Hodge invariant**: `x^♯ = 0` exactly when `x` is the sum of an
element of the coroot lattice and of differences `σ y - y`. -/
theorem ker_hodgeSharp :
    LinearMap.ker (P.hodgeSharp μ) =
      P.corootSpan ℤ ⊔ Coinvariants.ker (P.dualGaloisRepresentation μ) := by
  have h := (P.fundamentalGroupMk μ).ker_coinvariantsMk_comp_of_surjective
    (P.fundamentalGroupMk_surjective μ)
  rw [toLinearMap_fundamentalGroupMk, Submodule.ker_mkQ] at h
  ext x
  rw [← h, LinearMap.mem_ker, LinearMap.mem_ker, hodgeSharp_apply, LinearMap.comp_apply,
    Submodule.mkQ_apply]

/-- **Equality of integral Hodge invariants for a cyclic action.** If `Γ` acts through the powers of
`φ`, then `x^♯ = y^♯` exactly when the classes of `x` and `y` in `N ⧸ ℤΦ^∨` differ by `φ z - z` for
some `z`. -/
theorem hodgeSharp_eq_hodgeSharp_iff_of_forall_mem_zpowers {φ : Γ}
    (hφ : ∀ γ, μ γ ∈ Subgroup.zpowers (μ φ)) {x y : N} :
    P.hodgeSharp μ x = P.hodgeSharp μ y ↔ ∃ z : N ⧸ P.corootSpan ℤ,
      P.fundamentalGroupRepresentation μ φ z - z =
        Submodule.Quotient.mk x - Submodule.Quotient.mk y := by
  rw [hodgeSharp_apply, hodgeSharp_apply, Coinvariants.mk_eq_iff,
    coinvariantsKer_eq_range_of_forall_map_mem_zpowers
      (P.fundamentalGroupRepresentation (MonoidHom.id P.Aut)) μ
      (by rw [← fundamentalGroupRepresentation_comp, MonoidHom.id_comp]) hφ]
  simp only [LinearMap.mem_range, LinearMap.sub_apply, LinearMap.id_apply]

/-- **Equality of integral Hodge invariants on the cocharacter lattice.** If `Γ` acts through the
powers of `φ`, then `x^♯ = y^♯` exactly when `x - y` differs from some `φ z - z` by an element of
the coroot lattice. -/
theorem hodgeSharp_eq_hodgeSharp_iff_exists_mem_corootSpan {φ : Γ}
    (hφ : ∀ γ, μ γ ∈ Subgroup.zpowers (μ φ)) {x y : N} :
    P.hodgeSharp μ x = P.hodgeSharp μ y ↔
      ∃ z, x - y - ((μ φ).coweightEquiv.symm z - z) ∈ P.corootSpan ℤ := by
  rw [P.hodgeSharp_eq_hodgeSharp_iff_of_forall_mem_zpowers μ hφ,
    (Submodule.Quotient.mk_surjective _).exists]
  refine exists_congr fun z ↦ ?_
  rw [fundamentalGroupRepresentation_mk, dualGaloisRepresentation_apply_eq_coweightEquiv_symm,
    ← Submodule.Quotient.mk_sub, ← Submodule.Quotient.mk_sub, eq_comm, Submodule.Quotient.eq]

variable {P μ} in
/-- **Descent of the Kottwitz class to a Levi subgroup.** Let `Γ` act through the powers of a based
automorphism `δ = μ φ` of finite order, and let `J` be a `δ`-stable set of simple roots. If `x` and
`y` have the same class in `(N ⧸ ℤΦ^∨)_Γ` and, for some `n ≠ 0`, the sum of the translates
`δⁱ (x - y)` for `i < n` lies in the span of the simple coroots of `J`, then `x - y` lies in this
span up to a difference `δ z - z`. This holds because the kernel of the map from the coinvariants
for the Levi subgroup is torsion-free
(`RootPairing.Base.hasUniqueDiv_ker_coinvariantsMap_leviFundamentalGroupMap`). -/
theorem Base.exists_sub_mem_span_coroot_of_hodgeSharp_eq {b : P.Base} {φ : Γ}
    (hφ : ∀ γ, μ γ ∈ Subgroup.zpowers (μ φ)) (hb : μ φ ∈ b.basedAut) (hfin : IsOfFinOrder (μ φ))
    {n : ℕ} (hn : n ≠ 0) {J : Set b.support}
    (hJ : ∀ j, b.basedAutSupportPerm ⟨μ φ, hb⟩ j ∈ J ↔ j ∈ J) {x y : N}
    (h : P.hodgeSharp μ x = P.hodgeSharp μ y)
    (hxy : ∑ i ∈ Finset.range n, (((μ φ).coweightEquiv.symm : N →ₗ[ℤ] N) ^ i) (x - y) ∈
      Submodule.span ℤ (P.coroot '' (Subtype.val '' J))) :
    ∃ z, x - y - ((μ φ).coweightEquiv.symm z - z) ∈
      Submodule.span ℤ (P.coroot '' (Subtype.val '' J)) := by
  rw [Set.image_image] at hxy ⊢
  -- Let `ℤ` act through the powers of `δ`.
  let ψ : Multiplicative ℤ →* b.basedAut := zpowersHom _ ⟨μ φ, hb⟩
  have hψ : b.basedAut.subtype.comp ψ (.ofAdd 1) = μ φ := by simp [ψ]
  have hψz (γ) : b.basedAut.subtype.comp ψ γ ∈
      Subgroup.zpowers (b.basedAut.subtype.comp ψ (.ofAdd 1)) := ⟨γ.toAdd, by simp [ψ]⟩
  have hJψ (γ) : Set.MapsTo (b.basedAutSupportPerm (ψ γ)) J J := fun j hj ↦ by
    simpa [ψ] using (_root_.Equiv.Perm.zpow_apply_iff_of_apply_iff _ hJ γ.toAdd j).mpr hj
  have : Finite ψ.range := by
    rw [Subgroup.range_zpowersHom]
    exact finite_zpowers.mpr (Submonoid.isOfFinOrder_coe.mp hfin)
  have : ψ.ker.FiniteIndex := Subgroup.finiteIndex_ker ψ
  set ρ := (b.leviCorootSubrepresentation ψ J hJψ).quotient
  have hρ (u : N) (i : ℕ) : ρ (.ofAdd 1 ^ i) (Submodule.Quotient.mk u) =
      Submodule.Quotient.mk ((((μ φ).coweightEquiv.symm : N →ₗ[ℤ] N) ^ i) u) := by
    have hδ : P.dualGaloisRepresentation (b.basedAut.subtype.comp ψ) (.ofAdd 1) =
        (μ φ).coweightEquiv.symm := LinearMap.ext fun v ↦ by
      rw [dualGaloisRepresentation_apply_eq_coweightEquiv_symm, hψ, LinearEquiv.coe_toLinearMap]
    rw [Subrepresentation.quotient_apply_quotientMk, map_pow, hδ]
  -- The class of `x - y` for the Levi subgroup is a torsion element of the kernel, hence zero.
  have hker : Coinvariants.mk ρ (Submodule.Quotient.mk (x - y)) ∈
      LinearMap.ker (Coinvariants.map _ _ (b.leviFundamentalGroupMap ψ J hJψ)) := by
    rw [LinearMap.mem_ker, Coinvariants.map_mk, leviFundamentalGroupMap_mk, ← hodgeSharp_apply,
      map_sub, sub_eq_zero, hodgeSharp_eq_hodgeSharp_iff_exists_mem_corootSpan _ _ hψz, hψ]
    exact (P.hodgeSharp_eq_hodgeSharp_iff_exists_mem_corootSpan μ hφ).mp h
  have htors := sum_apply_sub_card_nsmul_mem_coinvariantsKer ρ (Finset.range n) (.ofAdd 1 ^ ·)
    (Submodule.Quotient.mk (x - y))
  simp_rw [hρ, ← Submodule.mkQ_apply, ← map_sum] at htors
  rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr (by simpa using hxy), zero_sub,
    neg_mem_iff, Finset.card_range, ← Coinvariants.mk_eq_zero, map_nsmul] at htors
  have := b.hasUniqueDiv_ker_coinvariantsMap_leviFundamentalGroupMap ψ J hJψ
  have hzero := congrArg Subtype.val <| nsmul_right_injective hn (a₁ := ⟨_, hker⟩) (a₂ := 0) <|
    Subtype.ext (by simpa using htors)
  rw [Submodule.coe_zero, Coinvariants.mk_eq_zero, coinvariantsKer_eq_range_of_forall_mem_zpowers ρ
    (.ofAdd 1) fun γ ↦ ⟨γ.toAdd, Multiplicative.toAdd.injective (by simp)⟩] at hzero
  obtain ⟨z, hz⟩ := hzero
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  have hz' := hρ z 1
  rw [pow_one, pow_one] at hz'
  rw [LinearMap.sub_apply, LinearMap.id_apply, hz', ← Submodule.Quotient.mk_sub, eq_comm,
    Submodule.Quotient.eq] at hz
  exact ⟨z, by simpa using hz⟩

/-- **Cocharacters with the same integral Hodge invariant agree modulo the displacement subgroup.**
If `Γ` acts through the powers of `φ` and `x^♯ = y^♯`, then `1 ⊗ x - 1 ⊗ y` lies in
`ℤΦ^∨ + (1 - φ) (S ⊗ N) + ∑_{j ∈ J} S αⱼ^∨`, for every set `J` of roots. -/
theorem one_tmul_sub_one_tmul_mem_displacementSubgroup (S : Type*) [CommRing S] [FaithfulSMul ℤ S]
    [Module.Free ℤ M] [Module.Finite ℤ M] {φ : Γ} (hφ : ∀ γ, μ γ ∈ Subgroup.zpowers (μ φ))
    (J : Set ι) {x y : N} (hxy : P.hodgeSharp μ x = P.hodgeSharp μ y) :
    (1 : S) ⊗ₜ[ℤ] x - (1 : S) ⊗ₜ[ℤ] y ∈ (P.flip.baseChange S).displacementSubgroup
      (Equiv.baseChangeHom P.flip S (Equiv.autFlip P (μ φ))) J := by
  obtain ⟨z, hz⟩ := (P.hodgeSharp_eq_hodgeSharp_iff_exists_mem_corootSpan μ hφ).mp hxy
  have h₁ : (1 : S) ⊗ₜ[ℤ] _ ∈ (P.flip.baseChange S).displacementSubgroup
      (Equiv.baseChangeHom P.flip S (Equiv.autFlip P (μ φ))) J :=
    mem_displacementSubgroup_of_mem_rootSpan (mem_rootSpan_baseChange_iff.mpr ⟨_, hz, rfl⟩)
  have h₂ := sub_smul_mem_displacementSubgroup (P := P.flip.baseChange S)
    (σ := Equiv.baseChangeHom P.flip S (Equiv.autFlip P (μ φ))) (J := J) ((1 : S) ⊗ₜ[ℤ] z)
  rw [Equiv.baseChangeHom_smul_tmul, Equiv.autFlip_smul_coweight] at h₂
  convert sub_mem h₁ h₂ using 1
  simp only [tmul_sub]
  abel

/-- **Restricting the action**: the integral Hodge invariant for `Γ` is the image of the one for a
subgroup, or more generally for a group mapping to `Γ`, in the smaller coinvariants. -/
@[simp]
theorem compMap_hodgeSharp_comp {Γ' : Type*} [Monoid Γ'] (f : Γ' →* Γ) (x : N) :
    Coinvariants.compMap (P.fundamentalGroupRepresentation μ) f
      (P.fundamentalGroupRepresentation_comp μ f) (P.hodgeSharp (μ.comp f) x) =
      P.hodgeSharp μ x := by
  rw [hodgeSharp_apply, Coinvariants.compMap_mk, hodgeSharp_apply]

/-- The integral Hodge invariant of `x` is the class of the dominant representative of its Weyl
orbit. -/
@[simp]
theorem hodgeSharp_dominantRepresentative [Finite ι] [P.flip.IsReduced] (b : P.Base) (x : N) :
    P.hodgeSharp μ (P.flip.dominantRepresentative b.flip x) = P.hodgeSharp μ x := by
  obtain ⟨w, hw⟩ := P.flip.dominantRepresentative_mem_orbit b.flip x
  rw [← hw, hodgeSharp_weylGroup_smul]

/-- **The integral Hodge invariant determines the parity** `⟨2ρ, x⟩ mod 2` of `x`, for the sum `2ρ`
of the positive roots. -/
theorem coweightParity_eq_of_hodgeSharp_eq [Finite ι] (b : P.Base) {x y : N}
    (h : P.hodgeSharp μ x = P.hodgeSharp μ y) :
    P.coweightParity b x = P.coweightParity b y := by
  have := b.isReduced
  have hle : LinearMap.ker (P.hodgeSharp μ) ≤
      LinearMap.ker (P.coweightParity b).toIntLinearMap := by
    rw [ker_hodgeSharp]
    refine sup_le (fun z hz ↦ ?_) (Submodule.span_le.mpr ?_)
    · rw [LinearMap.mem_ker, AddMonoidHom.coe_toIntLinearMap]
      exact P.coweightParity_eq_zero_of_mem_corootSpan b hz
    rintro _ ⟨⟨γ, z⟩, rfl⟩
    have hz := P.coweightParity_coweightMap b (μ γ) ((μ γ).coweightEquiv.symm z)
    rw [Equiv.coweightMap_coweightEquiv_symm] at hz
    simp [hz]
  have hxy := hle (LinearMap.sub_mem_ker_iff.mpr h)
  rwa [LinearMap.mem_ker, AddMonoidHom.coe_toIntLinearMap, map_sub, sub_eq_zero] at hxy

end Sharp

/-! ### The action on the coinvariants of a normal subgroup -/

section Normal

variable [Group Γ] (P : RootPairing ι ℤ M N) (μ : Γ →* P.Aut) (I : Subgroup Γ) [I.Normal]

/-- **The action of `Γ` on the coinvariants `(π₁)_I`** of the algebraic fundamental group under a
normal subgroup `I`. For the inertia subgroup `I` of a Galois group, this includes the action of
Frobenius. -/
noncomputable abbrev fundamentalGroupCoinvariantsRepresentation :
    Representation ℤ Γ (Coinvariants (P.fundamentalGroupRepresentation (μ.comp I.subtype))) :=
  (P.fundamentalGroupRepresentation μ).toCoinvariantsOfEq I
    (P.fundamentalGroupRepresentation_comp μ I.subtype)

/-- The class `x_I` of a cocharacter `x` in `(π₁)_I` is equivariant in `x`. -/
@[simp]
theorem fundamentalGroupCoinvariantsRepresentation_hodgeSharp (γ : Γ) (x : N) :
    P.fundamentalGroupCoinvariantsRepresentation μ I γ (P.hodgeSharp (μ.comp I.subtype) x) =
      P.hodgeSharp (μ.comp I.subtype) (P.dualGaloisRepresentation μ γ x) := by
  rw [hodgeSharp_apply, hodgeSharp_apply, ← fundamentalGroupRepresentation_mk]
  exact toCoinvariantsOfEq_mk _ I _ γ _

end Normal

/-! ### The rational invariant `μ^◇` -/

namespace Base

variable [Group Γ] [TopologicalSpace Γ] [SeparatelyContinuousMul Γ] [CompactSpace Γ]
  [Finite ι] {P : RootPairing ι ℤ M N} [P.flip.IsReduced] (b : P.Base) (μ : Γ →* P.Aut)
  [IsSmooth (P.dualGaloisRepresentation μ)]

/-- **The rational Hodge invariant** `x^◇` of a cocharacter `x`: the average in `ℚ ⊗ N` of the
`Γ`-orbit of the dominant representative of `x`. The orbit is finite, since the action is smooth and
`Γ` is compact. -/
noncomputable def hodgeDiamond (x : N) : ℚ ⊗[ℤ] N :=
  ((P.dualGaloisRepresentation μ).baseChange ℚ).smoothAverage (hasUnitProOrder_of_algebra ℚ)
    (1 ⊗ₜ P.flip.dominantRepresentative b.flip x)

/-- The rational Hodge invariant of a dominant cocharacter is the average of its orbit. -/
theorem hodgeDiamond_of_mem_dominantChamber {x : N} (hx : x ∈ dominantChamber P.flip b.flip) :
    b.hodgeDiamond μ x = ((P.dualGaloisRepresentation μ).baseChange ℚ).smoothAverage
      (hasUnitProOrder_of_algebra ℚ) (1 ⊗ₜ x) := by
  rw [hodgeDiamond, dominantRepresentative_eq_self_iff.mpr hx]

/-- The rational Hodge invariant is that of the dominant representative. -/
@[simp]
theorem hodgeDiamond_dominantRepresentative (x : N) :
    b.hodgeDiamond μ (P.flip.dominantRepresentative b.flip x) = b.hodgeDiamond μ x := by
  rw [hodgeDiamond, dominantRepresentative_dominantRepresentative, hodgeDiamond]

/-- **The orbit average.** The rational Hodge invariant is `|Γ x*|⁻¹ ∑_{y ∈ Γ x*} y` for the
dominant representative `x*` of `x`. -/
theorem hodgeDiamond_eq_finsum_orbit (x : N) :
    b.hodgeDiamond μ x =
      (Nat.card (Set.range fun σ : Γ ↦
        P.dualGaloisRepresentation μ σ (P.flip.dominantRepresentative b.flip x)) : ℚ)⁻¹ •
        ∑ᶠ y ∈ Set.range fun σ : Γ ↦
          P.dualGaloisRepresentation μ σ (P.flip.dominantRepresentative b.flip x),
          (1 : ℚ) ⊗ₜ[ℤ] y := by
  have hinj := P.flip.tensorProduct_mk_injective ℚ
  have hrange : (Set.range fun σ : Γ ↦ (P.dualGaloisRepresentation μ).baseChange ℚ σ
      ((1 : ℚ) ⊗ₜ[ℤ] P.flip.dominantRepresentative b.flip x)) =
      TensorProduct.mk ℤ ℚ N 1 '' Set.range fun σ : Γ ↦
        P.dualGaloisRepresentation μ σ (P.flip.dominantRepresentative b.flip x) := by
    rw [← Set.range_comp]
    simp [Function.comp_def]
  rw [hodgeDiamond, smoothAverage_apply, hrange, Nat.card_image_of_injective hinj,
    finsum_mem_image hinj.injOn, Ring.inverse_eq_inv']
  simp only [TensorProduct.mk_apply]

/-- **The average over a finite quotient.** For an open subgroup `H` fixing the dominant
representative `x*` of `x`, such as the Galois group of a splitting field, the rational Hodge
invariant is `[Γ : H]⁻¹ ∑_{q ∈ Γ ⧸ H} q x*`. -/
theorem hodgeDiamond_eq_finsum_quotient (x : N) {H : Subgroup Γ} (hH : IsOpen (H : Set Γ))
    (hx : H ≤ (P.dualGaloisRepresentation μ).stabilizer (P.flip.dominantRepresentative b.flip x)) :
    b.hodgeDiamond μ x = (H.index : ℚ)⁻¹ • ∑ᶠ q : Γ ⧸ H, (1 : ℚ) ⊗ₜ[ℤ]
      P.dualGaloisRepresentation μ q.out (P.flip.dominantRepresentative b.flip x) := by
  rw [hodgeDiamond, smoothAverage_apply_of_le _ _ hH
    (hx.trans (stabilizer_le_stabilizer_baseChange_tmul _ _)), Ring.inverse_eq_inv']
  simp only [baseChange_apply, LinearMap.baseChange_tmul]

/-- The rational Hodge invariant depends only on the Weyl orbit. -/
@[simp]
theorem hodgeDiamond_weylGroup_smul (w : P.flip.weylGroup) (x : N) :
    b.hodgeDiamond μ (w • x) = b.hodgeDiamond μ x := by
  rw [hodgeDiamond, dominantRepresentative_weylGroup_smul, hodgeDiamond]

/-- The rational Hodge invariant depends only on the orbit under the group generated by the
coreflections. -/
theorem hodgeDiamond_eq_of_mem_orbit {x y : N}
    (h : y ∈ orbit (Subgroup.closure (Set.range P.coreflection)) x) :
    b.hodgeDiamond μ y = b.hodgeDiamond μ x := by
  rw [P.orbit_closure_range_coreflection] at h
  obtain ⟨w, rfl⟩ := h
  exact b.hodgeDiamond_weylGroup_smul μ w x

/-- The rational Hodge invariant of the zero cocharacter is zero. -/
@[simp]
theorem hodgeDiamond_zero : b.hodgeDiamond μ 0 = 0 := by
  rw [hodgeDiamond, dominantRepresentative_zero, tmul_zero, map_zero]

/-- The rational Hodge invariant is additive on dominant cocharacters. -/
theorem hodgeDiamond_add {x y : N} (hx : x ∈ dominantChamber P.flip b.flip)
    (hy : y ∈ dominantChamber P.flip b.flip) :
    b.hodgeDiamond μ (x + y) = b.hodgeDiamond μ x + b.hodgeDiamond μ y := by
  rw [b.hodgeDiamond_of_mem_dominantChamber μ hx, b.hodgeDiamond_of_mem_dominantChamber μ hy,
    b.hodgeDiamond_of_mem_dominantChamber μ (add_mem_dominantChamber _ _ hx hy), tmul_add, map_add]

/-- The rational Hodge invariant commutes with natural multiples. -/
@[simp]
theorem hodgeDiamond_nsmul (n : ℕ) (x : N) :
    b.hodgeDiamond μ (n • x) = n • b.hodgeDiamond μ x := by
  have h : P.flip.dominantRepresentative b.flip (n • x) =
      n • P.flip.dominantRepresentative b.flip x := by
    simpa only [natCast_zsmul] using
      P.flip.dominantRepresentative_smul_of_nonneg b.flip (Nat.cast_nonneg (α := ℤ) n) x
  simp only [hodgeDiamond, h, tmul_smul, map_nsmul]

/-- **The rational Hodge invariant is fixed by `Γ`.** -/
theorem hodgeDiamond_mem_invariants (x : N) :
    b.hodgeDiamond μ x ∈ ((P.dualGaloisRepresentation μ).baseChange ℚ).invariants := by
  rw [hodgeDiamond]
  exact smoothAverage_apply_mem_invariants _ _ _

/-- The rational Hodge invariant is fixed by the automorphism of `ℚ ⊗ N` attached to an element of
`Γ`. This is `RootPairing.Base.hodgeDiamond_mem_invariants` for the action of the automorphism group
of the extended dual root pairing. -/
@[simp]
theorem baseChangeHom_autFlip_smul_hodgeDiamond_eq_self [Module.Free ℤ M] [Module.Finite ℤ M]
    (γ : Γ) (x : N) :
    Equiv.baseChangeHom P.flip ℚ (Equiv.autFlip P (μ γ)) • b.hodgeDiamond μ x =
      b.hodgeDiamond μ x := by
  rw [← dualGaloisAction_apply, baseChangeHom_dualGaloisAction_smul]
  exact (mem_invariants _ _).mp (b.hodgeDiamond_mem_invariants μ x) γ

/-- If the dominant representative is fixed by `Γ`, it is the rational Hodge invariant. -/
theorem hodgeDiamond_of_dominantRepresentative_mem_invariants {x : N}
    (hx : P.flip.dominantRepresentative b.flip x ∈ (P.dualGaloisRepresentation μ).invariants) :
    b.hodgeDiamond μ x = 1 ⊗ₜ P.flip.dominantRepresentative b.flip x := by
  rw [hodgeDiamond]
  exact smoothAverage_apply_of_mem_invariants _ _ <| (mem_invariants _ _).mpr fun σ ↦ by
    rw [baseChange_apply, LinearMap.baseChange_tmul, (mem_invariants _ _).mp hx σ]

/-- If the action is trivial, as for a split group, the rational Hodge invariant is the dominant
representative. -/
@[simp]
theorem hodgeDiamond_one (x : N) :
    b.hodgeDiamond (1 : Γ →* P.Aut) x = 1 ⊗ₜ P.flip.dominantRepresentative b.flip x :=
  b.hodgeDiamond_of_dominantRepresentative_mem_invariants 1 <|
    (mem_invariants _ _).mpr fun σ ↦ isTrivial_apply _ σ _

/-- **Compatibility of the two invariants**: the image of `x^◇` in `ℚ ⊗ π₁` is the average of
`x^♯ ⊗ 1`. -/
theorem baseChange_mkQ_hodgeDiamond (x : N) :
    (P.corootSpan ℤ).mkQ.baseChange ℚ (b.hodgeDiamond μ x) =
      (P.fundamentalGroupRepresentation μ).coinvariantsAverage
        (hasUnitProOrder_of_algebra ℚ) (P.hodgeSharp μ x) := by
  rw [← P.hodgeSharp_dominantRepresentative μ b]
  simpa only [Coinvariants.map_mk, coinvariantsAverage_mk, fundamentalGroupMk_apply,
    toLinearMap_fundamentalGroupMk, ← hodgeSharp_apply, hodgeDiamond] using
    ((P.dualGaloisRepresentation μ).coinvariantsAverage_map (hasUnitProOrder_of_algebra (A := ℚ) ℚ)
      (P.fundamentalGroupMk μ) (Coinvariants.mk _ (P.flip.dominantRepresentative b.flip x))).symm

/-- **What the rational invariant forgets**: the integral invariant `x^♯` is torsion exactly when
`x^◇` vanishes in `ℚ ⊗ π₁`. -/
theorem isOfFinAddOrder_hodgeSharp_iff (x : N) :
    IsOfFinAddOrder (P.hodgeSharp μ x) ↔
      (P.corootSpan ℤ).mkQ.baseChange ℚ (b.hodgeDiamond μ x) = 0 := by
  rw [baseChange_mkQ_hodgeDiamond, coinvariantsAverage_eq_zero_iff]

/-- **Restricting the action**: averaging the rational Hodge invariant for a compact subgroup `Γ'`
over `Γ` gives the rational Hodge invariant for `Γ`. -/
@[simp]
theorem smoothAverage_hodgeDiamond_comp_subtype (Γ' : Subgroup Γ) [CompactSpace Γ']
    (x : N) :
    ((P.dualGaloisRepresentation μ).baseChange ℚ).smoothAverage (hasUnitProOrder_of_algebra ℚ)
      (b.hodgeDiamond (μ.comp Γ'.subtype) x) = b.hodgeDiamond μ x := by
  simp only [hodgeDiamond, dualGaloisRepresentation_comp, baseChange_comp]
  exact smoothAverage_smoothAverage_comp_hom _ _ Γ'.subtype (hasUnitProOrder_of_algebra ℚ) _

variable {μ}

/-- **Functoriality of the rational Hodge invariant**: the extension to `ℚ` of the coweight map of a
morphism `f` of root data sends `y^◇` to `f(y)^◇`, if the coweight map is equivariant for the
actions of `Γ` and `f` carries simple roots to simple roots. -/
theorem _root_.RootPairing.Hom.baseChange_coweightMap_hodgeDiamond {ι₂ M₂ N₂ : Type*} [Finite ι₂]
    [AddCommGroup M₂] [AddCommGroup N₂] {Q : RootPairing ι₂ ℤ M₂ N₂} [Q.flip.IsReduced]
    {μ' : Γ →* Q.Aut} [IsSmooth (Q.dualGaloisRepresentation μ')] (f : P.Hom Q)
    (hf : ∀ γ, f.coweightMap ∘ₗ Q.dualGaloisRepresentation μ' γ =
      P.dualGaloisRepresentation μ γ ∘ₗ f.coweightMap)
    {b : P.Base} {c : Q.Base} (hbase : ∀ i ∈ b.support, f.indexEquiv i ∈ c.support) (y : N₂) :
    f.coweightMap.baseChange ℚ (c.hodgeDiamond μ' y) = b.hodgeDiamond μ (f.coweightMap y) := by
  let F : (Q.dualGaloisRepresentation μ').IntertwiningMap (P.dualGaloisRepresentation μ) :=
    ⟨f.coweightMap, hf⟩
  have h := IntertwiningMap.map_smoothAverage ((Q.dualGaloisRepresentation μ').baseChange ℚ)
    (hasUnitProOrder_of_algebra ℚ) (F.baseChange ℚ) (1 ⊗ₜ Q.flip.dominantRepresentative c.flip y)
  rw [IntertwiningMap.baseChange_tmul, ← IntertwiningMap.coe_toLinearMap,
    IntertwiningMap.toLinearMap_baseChange] at h
  have hdom := f.flip.weightMap_dominantRepresentative (b := c.flip) (c := b.flip)
    (by simpa using hbase) y
  rw [Hom.flip_weightMap] at hdom
  rw [hodgeDiamond, hodgeDiamond, ← hdom]
  exact h

/-- **Transport of structure**: an equivalence `e` of root pairings which intertwines the actions of
`Γ` carries the rational Hodge invariant for the base `b` to the one for the transported base
`b.map e`. -/
theorem hodgeDiamond_map {ι₂ M₂ N₂ : Type*} [Finite ι₂] [AddCommGroup M₂] [AddCommGroup N₂]
    {Q : RootPairing ι₂ ℤ M₂ N₂} [Q.flip.IsReduced] {ν : Γ →* Q.Aut}
    [IsSmooth (Q.dualGaloisRepresentation ν)] (e : P.Equiv Q)
    (h : ∀ γ, e.autCongr (μ γ) = ν γ) (x : N) :
    (b.map e).hodgeDiamond ν (e.coweightEquiv.symm x) =
      e.coweightEquiv.symm.toLinearMap.baseChange ℚ (b.hodgeDiamond μ x) := by
  classical
  have key := (Equiv.symm P Q e).toHom.baseChange_coweightMap_hodgeDiamond (μ := ν) (μ' := μ)
    (b := b.map e) (c := b) (fun γ ↦ LinearMap.ext fun y ↦ ?_) (fun i hi ↦ ?_) x
  · rw [Equiv.inv_coweightMap] at key
    exact key.symm
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, Equiv.inv_coweightMap,
      LinearEquiv.coe_toLinearMap, dualGaloisRepresentation_apply_eq_coweightEquiv_symm,
      dualGaloisRepresentation_apply_eq_coweightEquiv_symm, ← h]
    simp [Equiv.autCongr_apply]
  · obtain ⟨i, hib, rfl⟩ := Finset.mem_image.mp (b.support_map_eq e ▸ hi)
    simpa using hib

/-- The rational Hodge invariant is unchanged under the action of an element of `Γ` which preserves
the base. -/
theorem hodgeDiamond_dualGaloisRepresentation {σ : Γ} (hσ : μ σ ∈ b.basedAut) (x : N) :
    b.hodgeDiamond μ (P.dualGaloisRepresentation μ σ x) = b.hodgeDiamond μ x := by
  have h : (1 : ℚ) ⊗ₜ[ℤ] P.flip.dominantRepresentative b.flip (P.dualGaloisRepresentation μ σ x) =
      (P.dualGaloisRepresentation μ).baseChange ℚ σ
        (1 ⊗ₜ P.flip.dominantRepresentative b.flip x) := by
    simp only [baseChange_apply, LinearMap.baseChange_tmul, dualGaloisRepresentation_apply,
      dualGaloisAction_apply,
      dominantRepresentative_smul_of_mem_basedAut _ _ (autFlip_mem_basedAut_flip_iff.mpr hσ)]
  rw [hodgeDiamond, hodgeDiamond, h, smoothAverage_apply_apply]

section Based

variable (hμ : ∀ σ, μ σ ∈ b.basedAut)
include hμ

/-- **The rational Hodge invariant is dominant** for an action preserving the base. -/
theorem hodgeDiamond_mem_dominantChamber [Module.Free ℤ M] [Module.Finite ℤ M] (x : N) :
    b.hodgeDiamond μ x ∈ dominantChamber (P.flip.baseChange ℚ) (b.flip.baseChange ℚ) := by
  rw [hodgeDiamond]
  refine (convex_dominantChamber _ _).smoothAverage_mem _ fun σ ↦ ?_
  rw [baseChange_apply, LinearMap.baseChange_tmul,
    tmul_mem_dominantChamber_baseChange_iff _ _ one_pos, dualGaloisRepresentation_apply,
    ← dominantRepresentative_smul_of_mem_basedAut _ _ (dualGaloisAction_preserves_dualBase hμ σ)]
  exact dominantRepresentative_mem_dominantChamber _ _ _

/-- **The rational Hodge invariant dominates the average of the orbit** of `x`, for an action
preserving the base. For dominant `x` the two agree
(`RootPairing.Base.hodgeDiamond_of_mem_dominantChamber`). -/
theorem rootConeLE_smoothAverage_one_tmul_hodgeDiamond [Module.Free ℤ M] [Module.Finite ℤ M]
    (x : N) :
    (P.flip.baseChange ℚ).rootConeLE (b.flip.baseChange ℚ)
      (((P.dualGaloisRepresentation μ).baseChange ℚ).smoothAverage (hasUnitProOrder_of_algebra ℚ)
        (1 ⊗ₜ x)) (b.hodgeDiamond μ x) := by
  rw [hodgeDiamond]
  exact rootConeLE_smoothAverage_baseChange _ hμ (b.flip.rootConeLE_baseChange_one_tmul_iff.mpr
    (ratLE_of_rootLE _ (rootLE_dominantRepresentative b.flip
      (P.flip.flip.coweightLattice_eq_top ▸ Submodule.mem_top))))

section WeylVector

variable [Module.Free ℤ N] [Module.Finite ℤ N]

/-- **The height of the rational Hodge invariant** is that of the dominant representative `x*`:
`⟨2ρ, x^◇⟩ = ⟨2ρ, x*⟩` for the sum `2ρ` of the positive roots, for an action preserving the
base. -/
theorem toLinearMap_twoWeylVector_hodgeDiamond (x : N) :
    (P.baseChange ℚ).toLinearMap (twoWeylVector (P.baseChange ℚ) (b.baseChange ℚ))
      (b.hodgeDiamond μ x) =
        P.toLinearMap (twoWeylVector P b) (P.flip.dominantRepresentative b.flip x) := by
  rw [hodgeDiamond, map_smoothAverage_of_forall_apply_eq _ _
    ((P.baseChange ℚ).toLinearMap (twoWeylVector (P.baseChange ℚ) (b.baseChange ℚ)))]
  · simp [twoWeylVector_baseChange]
  · intro γ
    have h := P.toLinearMap_weightRepresentation_dualGaloisRepresentation μ γ (twoWeylVector P b)
      (P.flip.dominantRepresentative b.flip x)
    rw [weightRepresentation_apply, smul_twoWeylVector_of_mem_basedAut (hμ γ)] at h
    simp [twoWeylVector_baseChange, h, -dualGaloisRepresentation_apply]

/-- **The roots which vanish on the rational Hodge invariant vanish on the dominant
representative** `x*` of `x`, for an action preserving the base. In other words, `x*` is central in
the Levi subgroup which centralizes `x^◇`. -/
theorem root'_dominantRepresentative_eq_zero_of_root'_hodgeDiamond_eq_zero {x : N} {j : ι}
    (h : (P.baseChange ℚ).root' j (b.hodgeDiamond μ x) = 0) :
    P.root' j (P.flip.dominantRepresentative b.flip x) = 0 := by
  have := b.isReduced
  have := b.flip.flip.isReduced
  wlog hj : b.IsPos j generalizing j
  · simpa using this (j := P.reflectionPerm j j) (by simpa using h) (by simpa using hj)
  set y := P.flip.dominantRepresentative b.flip x
  -- A positive root is nonnegative on the orbit of `y`.
  have hpos (γ : Γ) : 0 ≤ P.root' j (P.dualGaloisRepresentation μ γ y) := by
    rw [← P.flip_coroot']
    refine P.flip.coroot'_nonneg_of_mem_posRoots b.flip ?_ (by simpa using hj)
    rw [dualGaloisRepresentation_apply,
      ← dominantRepresentative_smul_of_mem_basedAut _ _ (dualGaloisAction_preserves_dualBase hμ γ)]
    exact dominantRepresentative_mem_dominantChamber _ _ _
  rw [hodgeDiamond] at h
  have hy := apply_eq_zero_of_apply_smoothAverage_eq_zero (v := 1 ⊗ₜ y) _
    (fun γ ↦ by simpa [-dualGaloisRepresentation_apply] using hpos γ) h
  simpa using hy

end WeylVector

/-- **The rational Hodge invariant of the inverse cocharacter**: `(-x)^◇ = -w₀ x^◇`. -/
theorem hodgeDiamond_neg (x : N) :
    b.hodgeDiamond μ (-x) =
      (DistribSMul.toLinearMap ℤ N (oppositionAut P.flip b.flip)).baseChange ℚ
        (b.hodgeDiamond μ x) := by
  have hcomm (σ : Γ) : Commute
      ((DistribSMul.toLinearMap ℤ N (oppositionAut P.flip b.flip)).baseChange ℚ)
      ((P.dualGaloisRepresentation μ).baseChange ℚ σ) := by
    have hσ : P.dualGaloisRepresentation μ σ =
        Representation.ofDistribMulAction ℤ P.flip.Aut N (dualGaloisAction μ σ) :=
      LinearMap.ext (P.dualGaloisRepresentation_apply μ σ)
    rw [baseChange_apply, hσ]
    exact ((commute_oppositionAut_of_mem_basedAut (dualGaloisAction_preserves_dualBase hμ σ)).map
      (Representation.ofDistribMulAction ℤ P.flip.Aut N)).map (Module.End.baseChangeHom ℤ ℚ N)
  have h := congr($((commute_smoothAverage _ (hasUnitProOrder_of_algebra ℚ) hcomm).eq)
    (1 ⊗ₜ P.flip.dominantRepresentative b.flip x))
  rw [mul_apply_eq_comp, mul_apply_eq_comp, LinearMap.baseChange_tmul,
    DistribSMul.toLinearMap_apply, ← dominantRepresentative_neg] at h
  rw [hodgeDiamond, hodgeDiamond]
  exact h.symm

/-- **The average of a cocharacter and its rational Hodge invariant**, for an action preserving the
base: the dominant representative of the `Γ`-average of `x` is at most the `Γ`-average `x^◇` of the
dominant representative of `x`. -/
theorem rootConeLE_dominantRepresentative_smoothAverage_hodgeDiamond [Module.Free ℤ M]
    [Module.Finite ℤ M] (x : N) :
    (P.flip.baseChange ℚ).rootConeLE (b.flip.baseChange ℚ)
      ((P.flip.baseChange ℚ).dominantRepresentative (b.flip.baseChange ℚ)
        (((P.dualGaloisRepresentation μ).baseChange ℚ).smoothAverage (hasUnitProOrder_of_algebra ℚ)
          (1 ⊗ₜ x))) (b.hodgeDiamond μ x) := by
  -- The representation on `ℚ ⊗ N` is that of the action on the extended dual root pairing.
  let ν : Γ →* (P.flip.baseChange ℚ).Aut :=
    (Equiv.baseChangeHom P.flip ℚ).comp (dualGaloisAction μ)
  have hρ : (P.flip.baseChange ℚ).weightRepresentation ν =
      (P.dualGaloisRepresentation μ).baseChange ℚ :=
    MonoidHom.ext fun γ ↦ LinearMap.ext fun v ↦ by
      rw [weightRepresentation_apply, MonoidHom.comp_apply, baseChangeHom_dualGaloisAction_smul]
  have : IsSmooth ((P.flip.baseChange ℚ).weightRepresentation ν) := by
    rw [hρ]
    infer_instance
  have h := rootConeLE_dominantRepresentative_smoothAverage (b := b.flip.baseChange ℚ) (μ := ν)
    (hasUnitProOrder_of_algebra ℚ) (fun γ ↦ (baseChangeHom_mem_basedAut_iff ℚ).mpr
      (dualGaloisAction_preserves_dualBase hμ γ)) (1 ⊗ₜ x)
  rw [hodgeDiamond, ← dominantRepresentative_baseChange_tmul _ _ zero_le_one]
  simpa only [hρ] using h

end Based

end Base

end RootPairing
