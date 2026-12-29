/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Invariants
public import TauCeti.LinearAlgebra.End.Coinvariants
public import TauCeti.RepresentationTheory.LinearCharacter.Basic
public import TauCeti.RepresentationTheory.Semisimplification
public import TauCeti.RepresentationTheory.WeightSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.InvariantBasisNumber
import TauCeti.RepresentationTheory.Invariants
import TauCeti.RepresentationTheory.LinearCharacter.Semisimplification
import TauCeti.RepresentationTheory.LinearCharacter.WeightSpace
import TauCeti.RepresentationTheory.Quotient

/-!
# Residual and image hypotheses of the cyclotomic main conjectures

The theorems of Skinner–Urban, Fouquet–Wan and Burungale–Castella–Skinner on the Iwasawa main
conjecture of a modular form are proved under explicit hypotheses on its Galois representation.
Some concern the residual representation `ρ₀ : G_ℚ → GL(W)` over a finite field, read on a
decomposition group `D_ℓ` and its inertia subgroup `I_ℓ`; one, the image condition, concerns an
integral lattice `T` lifting `ρ₀`. This file states these hypotheses for a representation of an
abstract group `G`, with the decomposition and inertia groups given as subgroups, so that they
apply to any model of the Galois groups.

* `Representation.HasRankOneImage ρ H`, the image condition (Im): some `σ ∈ H` acts on `T` with
  free rank-one coinvariants `T ⧸ (σ - 1) T ≃ O` (Burungale–Castella–Skinner, Theorem 1.1.2(b),
  with `H` the absolute Galois group of `ℚ(μ_{p^∞})`). It fails on any subgroup acting trivially
  on a module whose rank is not one (`Representation.not_hasRankOneImage_of_le_ker`), in
  particular on the identity subgroup and for the trivial representation, and holds for the natural
  representation of the full automorphism group of a free rank-two module, witnessed by a
  unipotent (`Representation.hasRankOneImage_unitsCoeHom`). On a free rank-two module over a
  commutative local ring it holds on every subgroup containing an element `σ` with
  `(σ - 1) ^ 2 = 0` that acts nontrivially modulo the maximal ideal
  (`Representation.hasRankOneImage_of_unipotent`).
* `Representation.FWAuxiliaryCondition ρ D I`, the auxiliary local condition of Fouquet–Wan at a
  prime `ℓ ≠ p` (in their cohomological normalisation): the `I`-invariants of `ρ₀` form a line
  and the `D`-invariants vanish. It forces `I` to act nontrivially on a representation whose
  dimension is not one (`Representation.FWAuxiliaryCondition.not_le_ker`), which is the
  local part of the Skinner–Urban condition that `ρ₀` be ramified at an auxiliary prime. On the
  sum of the lines of two characters it holds exactly when exactly one of the two characters is
  trivial on `I` and neither is trivial on `D`
  (`Representation.fwAuxiliaryCondition_prod_ofLinearCharacter_iff`), as for the two coordinate
  characters of `kˣ × kˣ` with `I` the kernel of the first
  (`Representation.fwAuxiliaryCondition_fst_snd`).
* `Representation.FWExplicitCondition ρ I ω m μ`, the explicit local condition of Fouquet–Wan at a
  prime `ℓ ≠ p`, for a representation `ρ` of a decomposition group with inertia subgroup `I`: `ρ`
  is an extension `0 → μ ω ^ (1 - m) → ρ → μ ω ^ (-m) → 0`, for a form of weight `2 m`, a mod `p`
  cyclotomic character `ω` unramified at `ℓ` and an unramified twist `μ` that is quadratic or
  trivial, on which `I` acts nontrivially. Such an extension is nonsplit
  (`Representation.FWExplicitCondition.isEmpty_equiv_prod_ofLinearCharacter`), its inertia
  invariants are the line of the sub-character
  (`Representation.FWExplicitCondition.invariants_comp_subtype_eq_span`), and it satisfies the
  auxiliary condition exactly when `μ ω ^ (1 - m)` is nontrivial
  (`Representation.FWExplicitCondition.fwAuxiliaryCondition_top_iff`); in weight two, exactly when
  the twist `μ` is nontrivial
  (`Representation.FWExplicitCondition.fwAuxiliaryCondition_top_iff_ne_one`). The auxiliary
  condition of a global representation on `D ⊇ I` is that of its restriction to `D`
  (`Representation.fwAuxiliaryCondition_comp_subtype_iff`).
* `MonoidHom.LocalExclusion χ₁ χ₂ ω`, the local exclusion condition at `p` for a reducible local
  representation with Jordan–Hölder characters `χ₁, χ₂` and `ω` the mod `p` cyclotomic
  character: the pair `{χ₁, χ₂}` is not of the form `{χ, χ ω}`
  (`MonoidHom.localExclusion_iff_not_exists`). For `ω = 1` it is the distinctness `χ₁ ≠ χ₂` of
  the two characters (`MonoidHom.localExclusion_one_iff`).
* `Representation.DistinctCharacters ρ`, the condition (dist) of Skinner–Urban at `p`: the
  semisimplification of `ρ` is the sum of the lines of two different linear characters. For a
  two-dimensional representation with a stable line on which the group acts through `χ₁`, with
  quotient `χ₂`, it says `χ₁ ≠ χ₂` (`Representation.distinctCharacters_iff_ne_of_finrank_eq_two`);
  the pair of characters is determined by `ρ`, so this does not depend on the chosen line. Both
  (dist) and scalar exclusion, below, depend only on the semisimplification of `ρ`
  (`Representation.distinctCharacters_congr`, `Representation.scalarExclusion_congr`).
* `Representation.ScalarExclusion ρ`, the scalar exclusion condition at `p`: the
  semisimplification of `ρ` is not `χ ⊕ χ` for a linear character `χ`. It holds for every
  irreducible `ρ` (`Representation.scalarExclusion_of_isIrreducible`), and (dist) is the same as
  scalar exclusion for a representation whose semisimplification is a sum of two lines
  (`Representation.distinctCharacters_iff_exists_and_scalarExclusion`). For `ω ≠ 1` the pair
  `(1, ω)` satisfies it (`Representation.scalarExclusion_prod_ofLinearCharacter_iff`) but fails
  local exclusion relative to `ω` (`MonoidHom.not_localExclusion_mul`).

Irreducibility of `ρ₀` is Mathlib's `Representation.IsIrreducible`, and ramification of a global
Galois representation at a finite place is the negation of
`TauCeti.ContinuousRep.IsUnramifiedAt`; neither is restated here.

## References

* C. Skinner and E. Urban, *The Iwasawa main conjectures for GL₂*, Invent. Math. 195 (2014),
  Theorem 1 and Theorem 3.6.4.
* O. Fouquet and X. Wan, *The Iwasawa main conjecture for universal families of modular motives*,
  arXiv:2107.13726, Theorems 1.1, 1.6 and 1.7, Assumption 2.1 and Theorem 5.1.
* A. Burungale, F. Castella and C. Skinner, *Base change and Iwasawa main conjectures for GL₂*,
  arXiv:2405.00270, Theorem 1.1.2.
-/

public section

open Module

namespace Representation

section RankOneImage

variable {O G T : Type*} [Group G] [AddCommGroup T]

section Ring

variable [Ring O] [Module O T]

/-- A representation `ρ` of `G` on an `O`-module `T` satisfies the **image condition** on a
subgroup `H` if some `σ ∈ H` acts with free rank-one coinvariants, `T ⧸ (ρ σ - 1) T ≃ O`. This
is an integral condition: a quotient that is free of rank one only after inverting a uniformiser
is not a witness. -/
def HasRankOneImage (ρ : Representation O G T) (H : Subgroup G) : Prop :=
  ∃ σ ∈ H, Module.End.HasRankOneCoinvariants (ρ σ)

theorem hasRankOneImage_iff {ρ : Representation O G T} {H : Subgroup G} :
    ρ.HasRankOneImage H ↔ ∃ σ ∈ H, Module.End.HasRankOneCoinvariants (ρ σ) :=
  Iff.rfl

/-- The image condition passes to larger subgroups. -/
theorem HasRankOneImage.mono {ρ : Representation O G T} {H K : Subgroup G}
    (h : ρ.HasRankOneImage H) (hHK : H ≤ K) : ρ.HasRankOneImage K := by
  obtain ⟨σ, hσ, hσ'⟩ := h
  exact ⟨σ, hHK hσ, hσ'⟩

/-- A subgroup acting trivially on a module whose rank is not one does not satisfy the image
condition, since the coinvariants of the identity are the whole module. -/
theorem not_hasRankOneImage_of_le_ker [StrongRankCondition O] (ρ : Representation O G T)
    {H : Subgroup G} (hH : H ≤ ρ.ker) (hrank : finrank O T ≠ 1) : ¬ ρ.HasRankOneImage H := by
  rintro ⟨σ, hσ, h⟩
  rw [MonoidHom.mem_ker.mp (hH hσ)] at h
  exact Module.End.not_hasRankOneCoinvariants_one hrank h

/-- The identity subgroup never satisfies the image condition on a module whose rank is not
one. -/
theorem not_hasRankOneImage_bot [StrongRankCondition O] (ρ : Representation O G T)
    (hrank : finrank O T ≠ 1) : ¬ ρ.HasRankOneImage ⊥ :=
  ρ.not_hasRankOneImage_of_le_ker bot_le hrank

/-- The trivial representation on a module whose rank is not one satisfies the image condition
on no subgroup. -/
theorem not_hasRankOneImage_trivial [StrongRankCondition O] (H : Subgroup G)
    (hrank : finrank O T ≠ 1) :
    ¬ (trivial O G T).HasRankOneImage H :=
  (trivial O G T).not_hasRankOneImage_of_le_ker (by rw [ker_trivial]; exact le_top) hrank

end Ring

variable [CommRing O] [Module O T]

/-- **A residually nontrivial unipotent gives the image condition.** Let `T` be free of rank two
over a commutative local ring with maximal ideal `𝔪`. If an element `σ` of a subgroup `H` acts on
`T` with `(σ - 1) ^ 2 = 0`, and acts nontrivially on `T / 𝔪 T`, then the image condition holds on
`H`. This applies to a suitable `σ` in the inertia group at a prime `q ≠ p` at which the
representation is an unramified twist of Steinberg and residually ramified, and to `H` the absolute
Galois group of `ℚ(μ_{p^∞})`, an extension unramified at `q`. -/
theorem hasRankOneImage_of_unipotent [IsLocalRing O] [Free O T] {ρ : Representation O G T}
    {H : Subgroup G} {σ : G} (hσ : σ ∈ H) (hrank : finrank O T = 2) (hsq : (ρ σ - 1) ^ 2 = 0)
    (hres : ¬ LinearMap.range (ρ σ - 1) ≤ IsLocalRing.maximalIdeal O • ⊤) :
    ρ.HasRankOneImage H :=
  ⟨σ, hσ, Module.End.hasRankOneCoinvariants_of_primitive_unipotent hrank hsq hres⟩

/-- **The full automorphism group satisfies the image condition.** On a free module `T` of rank
two over a commutative ring, the natural representation of the unit group of `End O T` satisfies
the image condition on the whole group: the unipotent automorphism `1 + n`, with `n` sending the
second vector of a basis to the first and killing the first, has coinvariants `O`. -/
theorem hasRankOneImage_unitsCoeHom [Free O T] (hrank : finrank O T = 2) :
    HasRankOneImage (Units.coeHom (Module.End O T) : Representation O (Module.End O T)ˣ T) ⊤ := by
  -- `T` has positive rank, so `O` is nontrivial and has the strong rank condition.
  have : Nontrivial O := by
    by_contra hO
    rw [not_nontrivial_iff_subsingleton] at hO
    have := Module.subsingleton O T
    simp at hrank
  have : Module.Finite O T := Module.finite_of_finrank_eq_succ hrank
  let b := Module.finBasisOfFinrankEq O T hrank
  let n : Module.End O T := (b.coord 1).smulRight (b 0)
  have hn : n * n = 0 := by
    ext x
    simp [n]
  have hunit : IsUnit (1 + n) := IsNilpotent.isUnit_one_add ⟨2, by rw [sq, hn]⟩
  let u : (Module.End O T)ˣ := hunit.unit
  have hu : (u : Module.End O T) - 1 = n := by rw [hunit.unit_spec, add_sub_cancel_left]
  refine ⟨u, Subgroup.mem_top u, ?_⟩
  refine Module.End.hasRankOneCoinvariants_of_sq_eq_zero_of_isUnimodular hrank (x := b 1) ?_ ?_
  · rw [Units.coeHom_apply, hu, sq, hn]
  · rw [Units.coeHom_apply, hu]
    exact isUnimodular_of_apply_eq_one (f := b.coord 0) (by simp [n])

end RankOneImage

section FWAuxiliary

variable {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]

/-- The **auxiliary local condition of Fouquet–Wan** for a representation `ρ` of `G`, read on
subgroups `D` and `I` (a decomposition group at a prime `ℓ ≠ p` and its inertia subgroup): the
`I`-invariants of `ρ` form a line and there are no nonzero `D`-invariants. For the residual
representation of a modular form of weight `k` it is to be applied in Fouquet–Wan's
cohomological normalisation, whose determinant is the `(1 - k)`-th power of the mod `p`
cyclotomic character; in the homological normalisation the inertia-invariant line carries a
different character, and the condition singles out different forms. The vanishing is stated
for the invariant submodule rather than for its dimension, so that it is not satisfied
vacuously by infinite-dimensional invariants. -/
def FWAuxiliaryCondition (ρ : Representation k G V) (D I : Subgroup G) : Prop :=
  finrank k (invariants (ρ.comp I.subtype)) = 1 ∧ invariants (ρ.comp D.subtype) = ⊥

theorem fwAuxiliaryCondition_iff {ρ : Representation k G V} {D I : Subgroup G} :
    ρ.FWAuxiliaryCondition D I ↔
      finrank k (invariants (ρ.comp I.subtype)) = 1 ∧ invariants (ρ.comp D.subtype) = ⊥ :=
  Iff.rfl

/-- **The auxiliary condition on a decomposition group.** For `I ≤ D`, the auxiliary condition of
Fouquet–Wan for `ρ` on `D` and `I` is the auxiliary condition for the restriction of `ρ` to `D`
on the whole of `D` and `I`, viewed as a subgroup of `D`. This lets a condition on a local
representation of `D` be read on a representation of a larger group. -/
theorem fwAuxiliaryCondition_comp_subtype_iff {ρ : Representation k G V} {D I : Subgroup G}
    (hID : I ≤ D) :
    FWAuxiliaryCondition (ρ.comp D.subtype) ⊤ (I.subgroupOf D) ↔ ρ.FWAuxiliaryCondition D I := by
  rw [fwAuxiliaryCondition_iff, fwAuxiliaryCondition_iff, ← Subgroup.subgroupOf_self,
    invariants_comp_subtype_subgroupOf ρ hID, invariants_comp_subtype_subgroupOf ρ le_rfl]

/-- **The auxiliary condition forces ramification.** If `ρ` satisfies the auxiliary condition of
Fouquet–Wan on `D` and `I`, and `V` does not have rank one (for instance `V` is two-dimensional),
then `I` acts nontrivially: the invariants of a trivially acting `I` would be all of `V`. -/
theorem FWAuxiliaryCondition.not_le_ker {ρ : Representation k G V} {D I : Subgroup G}
    (h : ρ.FWAuxiliaryCondition D I) (hrank : finrank k V ≠ 1) : ¬ I ≤ ρ.ker := by
  intro hI
  have : IsTrivial (ρ.comp I.subtype) := ⟨fun g ↦ MonoidHom.mem_ker.mp (hI g.property)⟩
  apply hrank
  rw [← finrank_top k V, ← invariants_eq_top (ρ.comp I.subtype)]
  exact h.1

/-- A representation whose rank is not one, in particular a two-dimensional one, with trivial
inertia fails the auxiliary condition of Fouquet–Wan for every decomposition subgroup. -/
theorem not_fwAuxiliaryCondition_bot (ρ : Representation k G V) (D : Subgroup G)
    (hrank : finrank k V ≠ 1) : ¬ ρ.FWAuxiliaryCondition D ⊥ :=
  fun h ↦ h.not_le_ker hrank bot_le

/-- **The auxiliary condition on a sum of two characters.** Over a domain, the direct sum of the
lines of two linear characters `χ₁` and `χ₂` satisfies the auxiliary condition of Fouquet–Wan on
`D` and `I` exactly when exactly one of the characters is trivial on `I` and neither is trivial
on `D`. -/
theorem fwAuxiliaryCondition_prod_ofLinearCharacter_iff [IsDomain k]
    (χ₁ χ₂ : G →* kˣ) (D I : Subgroup G) :
    ((ofLinearCharacter χ₁).prod (ofLinearCharacter χ₂)).FWAuxiliaryCondition D I ↔
      Xor (I ≤ χ₁.ker) (I ≤ χ₂.ker) ∧ ¬ D ≤ χ₁.ker ∧ ¬ D ≤ χ₂.ker := by
  classical
  -- Each invariant line is the whole line or zero, so it is free and finite.
  have hfree (χ : G →* kˣ) : Module.Free k (invariants ((ofLinearCharacter χ).comp I.subtype)) ∧
      Module.Finite k (invariants ((ofLinearCharacter χ).comp I.subtype)) := by
    by_cases h : I ≤ χ.ker
    · rw [invariants_ofLinearCharacter_comp_subtype_eq_top χ h]
      exact ⟨.of_equiv Submodule.topEquiv.symm, inferInstance⟩
    · rw [(invariants_ofLinearCharacter_comp_subtype_eq_bot_iff χ).2 h]
      exact ⟨inferInstance, inferInstance⟩
  obtain ⟨_, _⟩ := hfree χ₁
  obtain ⟨_, _⟩ := hfree χ₂
  -- The dimension of the `I`-invariants of the sum is the sum of the dimensions; this is a
  -- rewrite inside the type argument of `finrank`, which `simp` does not reach.
  have hI : finrank k (invariants (((ofLinearCharacter χ₁).prod (ofLinearCharacter χ₂)).comp
      I.subtype)) = finrank k (invariants ((ofLinearCharacter χ₁).comp I.subtype)) +
        finrank k (invariants ((ofLinearCharacter χ₂).comp I.subtype)) := by
    rw [prod_comp, invariants_prod, (Submodule.prodEquiv _ _).finrank_eq, Module.finrank_prod]
  simp only [fwAuxiliaryCondition_iff, hI, prod_comp, invariants_prod, Submodule.prod_eq_bot_iff,
    invariants_ofLinearCharacter_comp_subtype_eq_bot_iff,
    finrank_invariants_ofLinearCharacter_comp_subtype]
  by_cases h₁ : I ≤ χ₁.ker <;> by_cases h₂ : I ≤ χ₂.ker <;> simp [h₁, h₂, Xor]

/-- **A witness for the auxiliary condition.** Let `kˣ × kˣ` act on `k²` through its two
coordinate characters, and let `I` be the kernel of the first one. If `k` has a unit other than
`1` (for instance `k = 𝔽₇`), the `I`-invariants are the first coordinate line and there are no
nonzero invariants of the whole group. -/
theorem fwAuxiliaryCondition_fst_snd [IsDomain k] [Nontrivial kˣ] :
    ((ofLinearCharacter (MonoidHom.fst kˣ kˣ)).prod
      (ofLinearCharacter (MonoidHom.snd kˣ kˣ))).FWAuxiliaryCondition ⊤
      (MonoidHom.fst kˣ kˣ).ker := by
  obtain ⟨a, ha⟩ := exists_ne (1 : kˣ)
  have hmem : ((1 : kˣ), a) ∈ (MonoidHom.fst kˣ kˣ).ker := MonoidHom.mem_ker.mpr rfl
  have h₂ : ¬ (MonoidHom.fst kˣ kˣ).ker ≤ (MonoidHom.snd kˣ kˣ).ker := fun h ↦
    ha (MonoidHom.mem_ker.mp (h hmem))
  exact (fwAuxiliaryCondition_prod_ofLinearCharacter_iff _ _ _ _).2
    ⟨Or.inl ⟨le_rfl, h₂⟩, fun h ↦ ha (MonoidHom.mem_ker.mp (h (Subgroup.mem_top (a, 1)))),
      fun h ↦ h₂ (le_top.trans h)⟩

end FWAuxiliary

section FWExplicit

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
  {ρ : Representation k G V} {I : Subgroup G} {ω μ : G →* kˣ} {m : ℤ}

/-- The **explicit local condition of Fouquet–Wan** at a prime `ℓ ≠ p` for a representation `ρ`
of `G` over a field (in the application, the residual representation of a modular form of weight
`2 m` restricted to a decomposition group at `ℓ`, with inertia subgroup `I` and mod `p`
cyclotomic character `ω`, in Fouquet–Wan's cohomological normalisation): `ρ` is an extension
`0 → μ ω ^ (1 - m) → ρ → μ ω ^ (-m) → 0` of two linear characters, where the twist `μ` is
unramified (trivial on `I`) and quadratic or trivial, and `I` acts nontrivially. The cyclotomic
character is unramified at `ℓ`, so the extension is nonsplit
(`Representation.FWExplicitCondition.isEmpty_equiv_prod_ofLinearCharacter`). The extension is
recorded by a nonzero vector `v` of weight `μ ω ^ (1 - m)` such that `G` acts on the quotient by
the line through `v` through `μ ω ^ (-m)`. -/
structure FWExplicitCondition (ρ : Representation k G V) (I : Subgroup G) (ω : G →* kˣ) (m : ℤ)
    (μ : G →* kˣ) : Prop where
  /-- The cyclotomic character is unramified: `ℓ ≠ p`. -/
  le_ker_cyclotomic : I ≤ ω.ker
  /-- The twist is unramified. -/
  le_ker_twist : I ≤ μ.ker
  /-- The twist is quadratic or trivial. -/
  twist_sq : μ ^ 2 = 1
  /-- `ρ` is two-dimensional. -/
  finrank_eq_two : finrank k V = 2
  /-- `ρ` is an extension of the line of `μ ω ^ (-m)` by the line of `μ ω ^ (1 - m)`. -/
  exists_extension : ∃ v : V, v ≠ 0 ∧ v ∈ ρ.weightSpace ((Units.coeHom k).comp (μ * ω ^ (1 - m))) ∧
    ∀ g x, ρ g x - ((μ * ω ^ (-m)) g : k) • x ∈ k ∙ v
  /-- The inertia subgroup acts nontrivially. -/
  not_le_ker : ¬ I ≤ ρ.ker

namespace FWExplicitCondition

/-- Both Jordan–Hölder characters `μ ω ^ n` of the explicit condition are unramified. -/
theorem le_ker_twist_mul_zpow (h : ρ.FWExplicitCondition I ω m μ) (n : ℤ) :
    I ≤ (μ * ω ^ n).ker := fun g hg ↦ by
  simp [MonoidHom.mem_ker.mp (h.le_ker_twist hg), MonoidHom.mem_ker.mp (h.le_ker_cyclotomic hg)]

/-- **The inertia invariants are the line of the sub-character.** Under the explicit condition of
Fouquet–Wan, the `I`-invariants of `ρ` are the line through any nonzero vector `v` of weight
`μ ω ^ (1 - m)`, such as the one given by `Representation.FWExplicitCondition.exists_extension`. -/
theorem invariants_comp_subtype_eq_span (h : ρ.FWExplicitCondition I ω m μ) {v : V}
    (hv : v ≠ 0) (hv₁ : v ∈ ρ.weightSpace ((Units.coeHom k).comp (μ * ω ^ (1 - m)))) :
    invariants (ρ.comp I.subtype) = k ∙ v := by
  have : FiniteDimensional k V := Module.finite_of_finrank_eq_succ h.finrank_eq_two
  have hle : k ∙ v ≤ invariants (ρ.comp I.subtype) := by
    rw [Submodule.span_singleton_le_iff_mem, mem_invariants]
    intro g
    simp [mem_weightSpace.mp hv₁ g, MonoidHom.mem_ker.mp (h.le_ker_twist g.property),
      MonoidHom.mem_ker.mp (h.le_ker_cyclotomic g.property)]
  have hne : invariants (ρ.comp I.subtype) ≠ ⊤ := fun htop ↦ h.not_le_ker fun g hg ↦ by
    simpa [Module.End.one_eq_id] using ((invariants_eq_top_iff _).mp htop).out ⟨g, hg⟩
  have hlt := Submodule.finrank_lt hne
  have hmono := Submodule.finrank_mono hle
  rw [finrank_span_singleton hv] at hmono
  rw [h.finrank_eq_two] at hlt
  exact (Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_span_singleton hv]; omega)).symm

/-- **The inertia invariants are a line.** Under the explicit condition of Fouquet–Wan, the
`I`-invariants of `ρ` are one-dimensional: they are the line of the sub-character
`μ ω ^ (1 - m)` (`Representation.FWExplicitCondition.invariants_comp_subtype_eq_span`). -/
theorem finrank_invariants_comp_subtype (h : ρ.FWExplicitCondition I ω m μ) :
    finrank k (invariants (ρ.comp I.subtype)) = 1 := by
  obtain ⟨v, hv, hv₁, -⟩ := h.exists_extension
  rw [h.invariants_comp_subtype_eq_span hv hv₁, finrank_span_singleton hv]

/-- **The invariants under the explicit condition.** Under the explicit condition of Fouquet–Wan,
`ρ` has no nonzero invariants exactly when the sub-character `μ ω ^ (1 - m)` is nontrivial. -/
theorem invariants_eq_bot_iff (h : ρ.FWExplicitCondition I ω m μ) :
    invariants ρ = ⊥ ↔ μ * ω ^ (1 - m) ≠ 1 := by
  obtain ⟨v, hv, hv₁, -⟩ := h.exists_extension
  refine ⟨fun hbot h1 ↦ hv ?_, fun h1 ↦ ?_⟩
  · rw [← Submodule.mem_bot k, ← hbot, mem_invariants]
    intro g
    simp [mem_weightSpace.mp hv₁ g, h1]
  · obtain ⟨g, hg⟩ : ∃ g, (μ * ω ^ (1 - m)) g ≠ 1 := by
      by_contra! hall
      exact h1 (MonoidHom.ext hall)
    rw [Submodule.eq_bot_iff]
    intro x hx
    -- An invariant vector is fixed by `I`, so it lies on the line through `v`.
    have hxI : x ∈ invariants (ρ.comp I.subtype) := (mem_invariants _ x).mpr fun i ↦
      (mem_invariants ρ x).mp hx i
    rw [h.invariants_comp_subtype_eq_span hv hv₁] at hxI
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hxI
    by_contra hc
    exact hg (linearCharacter_eq_one_of_apply_eq_self hc
      (mem_weightSpace.mp (Submodule.smul_mem _ c hv₁) g) ((mem_invariants ρ _).mp hx g))

/-- **The auxiliary condition of Fouquet–Wan under the explicit condition.** If `ρ` satisfies the
explicit condition of Fouquet–Wan relative to `I`, then it satisfies their auxiliary condition on
the whole group and `I` exactly when the sub-character `μ ω ^ (1 - m)` is nontrivial. -/
theorem fwAuxiliaryCondition_top_iff (h : ρ.FWExplicitCondition I ω m μ) :
    ρ.FWAuxiliaryCondition ⊤ I ↔ μ * ω ^ (1 - m) ≠ 1 := by
  have htop : invariants (ρ.comp (⊤ : Subgroup G).subtype) = invariants ρ :=
    invariants_comp_of_surjective ρ _ fun g ↦ ⟨⟨g, Subgroup.mem_top g⟩, rfl⟩
  rw [fwAuxiliaryCondition_iff, htop, h.invariants_eq_bot_iff, and_iff_right
    h.finrank_invariants_comp_subtype]

/-- **The auxiliary condition in weight two.** For a form of weight two (`m = 1`), the explicit
condition of Fouquet–Wan gives their auxiliary condition exactly when the twist `μ` is
nontrivial. -/
theorem fwAuxiliaryCondition_top_iff_ne_one (h : ρ.FWExplicitCondition I ω 1 μ) :
    ρ.FWAuxiliaryCondition ⊤ I ↔ μ ≠ 1 := by
  have hμ : μ * ω ^ (1 - 1 : ℤ) = μ := by
    ext
    simp
  rw [h.fwAuxiliaryCondition_top_iff, hμ]

/-- **The extension is nonsplit.** A representation satisfying the explicit condition of
Fouquet–Wan is not equivalent to a direct sum of the lines of two linear characters. -/
theorem isEmpty_equiv_prod_ofLinearCharacter (h : ρ.FWExplicitCondition I ω m μ)
    (ψ₁ ψ₂ : G →* kˣ) : IsEmpty (ρ.Equiv ((ofLinearCharacter ψ₁).prod (ofLinearCharacter ψ₂))) := by
  have : FiniteDimensional k V := Module.finite_of_finrank_eq_succ h.finrank_eq_two
  refine ⟨fun e ↦ h.not_le_ker ?_⟩
  obtain ⟨v, hv, hv₁, h₂⟩ := h.exists_extension
  -- The Jordan–Hölder characters of `ρ` are `ψ₁, ψ₂`, so these are unramified.
  obtain ⟨e₁⟩ := nonempty_equiv_semisimplification_of_equiv e
  obtain ⟨e₂⟩ :=
    nonempty_semisimplification_prod_ofLinearCharacter_equiv_prod_ofLinearCharacter_iff.mpr
      (.inl ⟨rfl, rfl⟩ : ψ₁ = ψ₁ ∧ ψ₂ = ψ₂ ∨ ψ₁ = ψ₂ ∧ ψ₂ = ψ₁)
  have hψ := (nonempty_equiv_semisimplification_prod_ofLinearCharacter_iff
    (nonempty_equiv_semisimplification_prod_ofLinearCharacter_of_finrank_eq_two h.finrank_eq_two
      hv hv₁ h₂)).mp ⟨e₁.trans e₂⟩
  have hI : I ≤ ψ₁.ker ⊓ ψ₂.ker := by
    rcases hψ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact le_inf (h.le_ker_twist_mul_zpow _) (h.le_ker_twist_mul_zpow _)
  -- So `I` acts trivially on the sum of their lines, hence on `ρ`.
  rw [e.ker_eq, ker_prod, ker_ofLinearCharacter, ker_ofLinearCharacter]
  exact hI

/-- A direct sum of the lines of two linear characters never satisfies the explicit condition of
Fouquet–Wan, even when the twist `μ` is nontrivial: the condition asks for a nonsplit
extension. -/
theorem _root_.Representation.not_fwExplicitCondition_prod_ofLinearCharacter (ψ₁ ψ₂ : G →* kˣ) :
    ¬ ((ofLinearCharacter ψ₁).prod (ofLinearCharacter ψ₂)).FWExplicitCondition I ω m μ :=
  fun h ↦ (h.isEmpty_equiv_prod_ofLinearCharacter ψ₁ ψ₂).false (Equiv.refl _)

end FWExplicitCondition

/-- An equivalence of representations carries the explicit condition of Fouquet–Wan to the
target. -/
private theorem FWExplicitCondition.of_equiv {W : Type*} [AddCommGroup W] [Module k W]
    {σ : Representation k G W} (e : ρ.Equiv σ) (h : ρ.FWExplicitCondition I ω m μ) :
    σ.FWExplicitCondition I ω m μ := by
  obtain ⟨v, hv, hv₁, h₂⟩ := h.exists_extension
  refine ⟨h.le_ker_cyclotomic, h.le_ker_twist, h.twist_sq,
    e.toLinearEquiv.finrank_eq ▸ h.finrank_eq_two,
    ⟨e v, by simpa using hv, e.apply_mem_weightSpace_iff.mpr hv₁, fun g y ↦ ?_⟩,
    e.ker_eq ▸ h.not_le_ker⟩
  obtain ⟨x, rfl⟩ := EquivLike.surjective e y
  have he : σ g (e x) = e (ρ g x) :=
    (IntertwiningMap.isIntertwining ρ σ e.toIntertwiningMap g x).symm
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (h₂ g x)
  exact Submodule.mem_span_singleton.mpr ⟨a, by simp only [he, ← map_smul, ← map_sub, ha]⟩

/-- Equivalent representations satisfy the explicit condition of Fouquet–Wan together. -/
theorem Equiv.fwExplicitCondition_iff {W : Type*} [AddCommGroup W] [Module k W]
    {σ : Representation k G W} (e : ρ.Equiv σ) :
    ρ.FWExplicitCondition I ω m μ ↔ σ.FWExplicitCondition I ω m μ :=
  ⟨.of_equiv e, .of_equiv e.symm⟩

end FWExplicit

section ScalarExclusion

variable {k G V : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  {ρ : Representation k G V} {χ₁ χ₂ : G →* kˣ}

/-- The **scalar exclusion** condition on a finite-dimensional representation `ρ` (in the
application, the residual representation restricted to a decomposition group at `p`): the
semisimplification of `ρ` is not the sum `χ ⊕ χ` of two copies of the line of one linear character
`χ`. It holds for every irreducible `ρ` (`Representation.scalarExclusion_of_isIrreducible`), and
when the semisimplification of `ρ` is `χ₁ ⊕ χ₂` it says that `χ₁ ≠ χ₂`
(`Representation.scalarExclusion_iff_ne`). -/
def ScalarExclusion (ρ : Representation k G V) : Prop :=
  ∀ χ : G →* kˣ,
    IsEmpty (ρ.semisimplification.Equiv ((ofLinearCharacter χ).prod (ofLinearCharacter χ)))

theorem scalarExclusion_iff : ρ.ScalarExclusion ↔ ∀ χ : G →* kˣ,
    IsEmpty (ρ.semisimplification.Equiv ((ofLinearCharacter χ).prod (ofLinearCharacter χ))) :=
  Iff.rfl

/-- The **distinct characters** condition (dist) of Skinner–Urban on a finite-dimensional
representation `ρ` (in the application, the residual representation restricted to a decomposition
group at `p`): the semisimplification of `ρ` is the sum `χ₁ ⊕ χ₂` of the lines of two different
linear characters. The pair `{χ₁, χ₂}` is determined by `ρ`
(`Representation.nonempty_equiv_semisimplification_prod_ofLinearCharacter_iff`); for a
two-dimensional `ρ` with a stable line on which `G` acts through `χ₁`, with quotient `χ₂`, the
condition says that `χ₁ ≠ χ₂` (`Representation.distinctCharacters_iff_ne_of_finrank_eq_two`). -/
def DistinctCharacters (ρ : Representation k G V) : Prop :=
  ∃ χ₁ χ₂ : G →* kˣ, χ₁ ≠ χ₂ ∧
    Nonempty (ρ.semisimplification.Equiv ((ofLinearCharacter χ₁).prod (ofLinearCharacter χ₂)))

theorem distinctCharacters_iff : ρ.DistinctCharacters ↔ ∃ χ₁ χ₂ : G →* kˣ, χ₁ ≠ χ₂ ∧
    Nonempty (ρ.semisimplification.Equiv ((ofLinearCharacter χ₁).prod (ofLinearCharacter χ₂))) :=
  Iff.rfl

section Congr

variable {W : Type*} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
  {σ : Representation k G W}

/-- Scalar exclusion depends only on the semisimplification: it holds for both or neither of two
representations with equivalent semisimplifications, such as the reductions of two stable
lattices. -/
theorem scalarExclusion_congr (h : Nonempty (ρ.semisimplification.Equiv σ.semisimplification)) :
    ρ.ScalarExclusion ↔ σ.ScalarExclusion :=
  let ⟨e⟩ := h
  forall_congr' fun _ ↦ ⟨fun H ↦ ⟨fun e' ↦ H.false (e.trans e')⟩,
    fun H ↦ ⟨fun e' ↦ H.false (e.symm.trans e')⟩⟩

/-- The condition (dist) depends only on the semisimplification: it holds for both or neither of
two representations with equivalent semisimplifications, such as the reductions of two stable
lattices. -/
theorem distinctCharacters_congr (h : Nonempty (ρ.semisimplification.Equiv σ.semisimplification)) :
    ρ.DistinctCharacters ↔ σ.DistinctCharacters :=
  let ⟨e⟩ := h
  exists₂_congr fun _ _ ↦ and_congr_right fun _ ↦
    ⟨fun ⟨e'⟩ ↦ ⟨e.symm.trans e'⟩, fun ⟨e'⟩ ↦ ⟨e.trans e'⟩⟩

/-- Equivalent representations satisfy scalar exclusion together. -/
theorem Equiv.scalarExclusion_iff (e : ρ.Equiv σ) : ρ.ScalarExclusion ↔ σ.ScalarExclusion :=
  scalarExclusion_congr (nonempty_equiv_semisimplification_of_equiv e)

/-- Equivalent representations satisfy (dist) together. -/
theorem Equiv.distinctCharacters_iff (e : ρ.Equiv σ) :
    ρ.DistinctCharacters ↔ σ.DistinctCharacters :=
  distinctCharacters_congr (nonempty_equiv_semisimplification_of_equiv e)

end Congr

/-- If the semisimplification of `ρ` is `χ₁ ⊕ χ₂`, scalar exclusion says that `χ₁ ≠ χ₂`. -/
theorem scalarExclusion_iff_ne
    (h : Nonempty (ρ.semisimplification.Equiv
      ((ofLinearCharacter χ₁).prod (ofLinearCharacter χ₂)))) :
    ρ.ScalarExclusion ↔ χ₁ ≠ χ₂ := by
  simp only [scalarExclusion_iff, ← not_nonempty_iff,
    nonempty_equiv_semisimplification_prod_ofLinearCharacter_iff h]
  refine ⟨fun H heq ↦ H χ₁ (Or.inl ⟨rfl, heq.symm⟩), ?_⟩
  rintro hne χ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact hne rfl

/-- If the semisimplification of `ρ` is `χ₁ ⊕ χ₂`, the condition (dist) says that `χ₁ ≠ χ₂`. -/
theorem distinctCharacters_iff_ne
    (h : Nonempty (ρ.semisimplification.Equiv
      ((ofLinearCharacter χ₁).prod (ofLinearCharacter χ₂)))) :
    ρ.DistinctCharacters ↔ χ₁ ≠ χ₂ := by
  refine ⟨fun ⟨ψ₁, ψ₂, hne, h'⟩ ↦ ?_, fun hne ↦ ⟨χ₁, χ₂, hne, h⟩⟩
  rcases (nonempty_equiv_semisimplification_prod_ofLinearCharacter_iff h).1 h' with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [hne, hne.symm]

/-- **(dist) is scalar exclusion for a representation with two Jordan–Hölder characters**: `ρ` has
distinct characters exactly when its semisimplification is a sum of the lines of two linear
characters and `ρ` satisfies scalar exclusion. -/
theorem distinctCharacters_iff_exists_and_scalarExclusion :
    ρ.DistinctCharacters ↔ (∃ χ₁ χ₂ : G →* kˣ, Nonempty (ρ.semisimplification.Equiv
      ((ofLinearCharacter χ₁).prod (ofLinearCharacter χ₂)))) ∧ ρ.ScalarExclusion := by
  refine ⟨fun ⟨χ₁, χ₂, hne, h⟩ ↦ ⟨⟨χ₁, χ₂, h⟩, (scalarExclusion_iff_ne h).2 hne⟩, ?_⟩
  rintro ⟨⟨χ₁, χ₂, h⟩, hs⟩
  exact ⟨χ₁, χ₂, (scalarExclusion_iff_ne h).1 hs, h⟩

/-- A representation with distinct characters satisfies scalar exclusion. -/
theorem DistinctCharacters.scalarExclusion (h : ρ.DistinctCharacters) : ρ.ScalarExclusion :=
  (distinctCharacters_iff_exists_and_scalarExclusion.1 h).2

/-- **An irreducible representation satisfies scalar exclusion**: if `ρ` is irreducible, its
semisimplification is not `χ ⊕ χ` for any linear character `χ`. -/
theorem scalarExclusion_of_isIrreducible [ρ.IsIrreducible] : ρ.ScalarExclusion :=
  fun χ ↦ isEmpty_equiv_semisimplification_prod_ofLinearCharacter_of_isIrreducible χ χ

/-- An irreducible representation does not have distinct characters. So scalar exclusion does not
imply (dist). -/
theorem not_distinctCharacters_of_isIrreducible [ρ.IsIrreducible] : ¬ ρ.DistinctCharacters :=
  fun ⟨χ₁, χ₂, _, ⟨e⟩⟩ ↦
    (isEmpty_equiv_semisimplification_prod_ofLinearCharacter_of_isIrreducible χ₁ χ₂).false e

/-- **(dist) for a two-dimensional representation with a stable line.** If `ρ` is two-dimensional
with a nonzero vector `v` of weight `χ₁` such that `G` acts on the quotient by the line through
`v` through `χ₂`, then `ρ` has distinct characters exactly when `χ₁ ≠ χ₂`. -/
theorem distinctCharacters_iff_ne_of_finrank_eq_two (hV : finrank k V = 2) {v : V} (hv : v ≠ 0)
    (hv₁ : v ∈ ρ.weightSpace ((Units.coeHom k).comp χ₁))
    (h₂ : ∀ g x, ρ g x - (χ₂ g : k) • x ∈ k ∙ v) :
    ρ.DistinctCharacters ↔ χ₁ ≠ χ₂ :=
  distinctCharacters_iff_ne
    (nonempty_equiv_semisimplification_prod_ofLinearCharacter_of_finrank_eq_two hV hv hv₁ h₂)

/-- **Scalar exclusion for a two-dimensional representation with a stable line.** If `ρ` is
two-dimensional with a nonzero vector `v` of weight `χ₁` such that `G` acts on the quotient by the
line through `v` through `χ₂`, then `ρ` satisfies scalar exclusion exactly when `χ₁ ≠ χ₂`. -/
theorem scalarExclusion_iff_ne_of_finrank_eq_two (hV : finrank k V = 2) {v : V} (hv : v ≠ 0)
    (hv₁ : v ∈ ρ.weightSpace ((Units.coeHom k).comp χ₁))
    (h₂ : ∀ g x, ρ g x - (χ₂ g : k) • x ∈ k ∙ v) :
    ρ.ScalarExclusion ↔ χ₁ ≠ χ₂ :=
  scalarExclusion_iff_ne
    (nonempty_equiv_semisimplification_prod_ofLinearCharacter_of_finrank_eq_two hV hv hv₁ h₂)

/-- The sum of the lines of `χ₁` and `χ₂` satisfies scalar exclusion exactly when `χ₁ ≠ χ₂`. In
particular the scalar pair `(1, 1)` fails it, while the pair `(1, ω)` passes it for every
`ω ≠ 1`, although it fails local exclusion relative to `ω`
(`MonoidHom.not_localExclusion_mul`). -/
@[simp]
theorem scalarExclusion_prod_ofLinearCharacter_iff :
    ((ofLinearCharacter χ₁).prod (ofLinearCharacter χ₂)).ScalarExclusion ↔ χ₁ ≠ χ₂ :=
  scalarExclusion_iff_ne
    (nonempty_semisimplification_prod_ofLinearCharacter_equiv_prod_ofLinearCharacter_iff.2
      (.inl ⟨rfl, rfl⟩))

/-- The sum of the lines of `χ₁` and `χ₂` has distinct characters exactly when `χ₁ ≠ χ₂`; in
particular the condition does not depend on the order of the two characters. -/
@[simp]
theorem distinctCharacters_prod_ofLinearCharacter_iff :
    ((ofLinearCharacter χ₁).prod (ofLinearCharacter χ₂)).DistinctCharacters ↔ χ₁ ≠ χ₂ :=
  distinctCharacters_iff_ne
    (nonempty_semisimplification_prod_ofLinearCharacter_equiv_prod_ofLinearCharacter_iff.2
      (.inl ⟨rfl, rfl⟩))

/-- **A witness for (dist).** Let `kˣ` act on `k²` through its trivial and its tautological
character. If `k` has a unit other than `1` (for instance `k = 𝔽₇`), this representation has
distinct characters. -/
theorem distinctCharacters_prod_one_id [Nontrivial kˣ] :
    ((ofLinearCharacter (1 : kˣ →* kˣ)).prod
      (ofLinearCharacter (MonoidHom.id kˣ))).DistinctCharacters := by
  obtain ⟨a, ha⟩ := exists_ne (1 : kˣ)
  exact distinctCharacters_prod_ofLinearCharacter_iff.2 fun h ↦ ha (DFunLike.congr_fun h a).symm

end ScalarExclusion

end Representation

namespace MonoidHom

section LocalExclusion

variable {D M : Type*} [MulOneClass D]

section CommMonoid

variable [CommMonoid M]

/-- The **local exclusion** condition on two characters `χ₁, χ₂` of a group `D`,
relative to a character `ω` (in the application, the Jordan–Hölder characters of the residual
representation restricted to a decomposition group at `p`, and the mod `p` cyclotomic character):
the unordered pair `{χ₁, χ₂}` is not of the form `{χ, χ ω}`. -/
def LocalExclusion (χ₁ χ₂ ω : D →* M) : Prop :=
  χ₂ ≠ χ₁ * ω ∧ χ₁ ≠ χ₂ * ω

theorem localExclusion_iff {χ₁ χ₂ ω : D →* M} :
    χ₁.LocalExclusion χ₂ ω ↔ χ₂ ≠ χ₁ * ω ∧ χ₁ ≠ χ₂ * ω :=
  Iff.rfl

/-- Local exclusion says that no character `χ` makes `{χ₁, χ₂}` the pair `{χ, χ ω}`. -/
theorem localExclusion_iff_not_exists {χ₁ χ₂ ω : D →* M} :
    χ₁.LocalExclusion χ₂ ω ↔ ¬ ∃ χ, (χ₁ = χ ∧ χ₂ = χ * ω) ∨ (χ₂ = χ ∧ χ₁ = χ * ω) := by
  simp only [LocalExclusion, ne_eq, not_exists, not_or, not_and]
  exact ⟨fun h χ ↦ ⟨fun h₁ h₂ ↦ h.1 (h₁ ▸ h₂), fun h₁ h₂ ↦ h.2 (h₁ ▸ h₂)⟩,
    fun h ↦ ⟨(h χ₁).1 rfl, (h χ₂).2 rfl⟩⟩

/-- Local exclusion depends only on the unordered pair of characters. -/
theorem localExclusion_comm {χ₁ χ₂ ω : D →* M} :
    χ₁.LocalExclusion χ₂ ω ↔ χ₂.LocalExclusion χ₁ ω :=
  and_comm

/-- For the trivial character `ω = 1`, local exclusion is the distinctness of the two
characters. -/
@[simp]
theorem localExclusion_one_iff {χ₁ χ₂ : D →* M} : χ₁.LocalExclusion χ₂ 1 ↔ χ₁ ≠ χ₂ := by
  rw [localExclusion_iff, mul_one, mul_one, ne_comm, and_self]

/-- The pair `{χ, χ ω}` fails local exclusion. -/
theorem not_localExclusion_mul (χ ω : D →* M) : ¬ χ.LocalExclusion (χ * ω) ω :=
  fun h ↦ h.1 rfl

end CommMonoid

/-- The pair `{1, ω²}` satisfies local exclusion relative to `ω` exactly when `ω` has order
neither one nor three; for instance for the tautological character of `𝔽₇ˣ`, of order six. -/
theorem localExclusion_one_pow_two_iff [CommGroup M] (ω : D →* M) :
    (1 : D →* M).LocalExclusion (ω ^ 2) ω ↔ ω ≠ 1 ∧ ω ^ 3 ≠ 1 := by
  -- `ω² = ω` exactly when `ω = 1`, and `ω² ω = ω³`.
  have h₁ : ω ^ 2 = ω ↔ ω = 1 := by rw [pow_two, mul_eq_left]
  have h₂ : ω ^ 2 * ω = ω ^ 3 := (pow_succ ω 2).symm
  simp only [localExclusion_iff, one_mul, ne_eq, h₁, h₂, eq_comm (a := (1 : D →* M))]

end LocalExclusion

end MonoidHom
