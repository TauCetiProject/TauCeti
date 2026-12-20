/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.PositiveMonoid.Exponent
public import TauCeti.NumberTheory.HeckeRing.Algebra
public import TauCeti.NumberTheory.HeckeRing.GLn.PositiveParahoric
import Mathlib.Algebra.MonoidAlgebra.Module
import TauCeti.NumberTheory.HeckeRing.LinearExtension

/-!
# The Hecke ring of the positive parahoric monoid as a monoid algebra

Let `O` be a discrete valuation ring with fraction field `L`, `ϖ` the image of a uniformizer `π`,
`b : I → β` a ranking of the indices into blocks and `K` an ideal of `O` in its maximal ideal, so
that `𝒬 = P_b(⊤, K)` is the parahoric of integral matrices that are block upper triangular modulo
`K` and `Δ = TauCeti.positiveParahoricMonoid b K ϖ` is the monoid of the double cosets
`𝒬 ν_a(ϖ) 𝒬` of the antitone block-central cocharacters `a`. Suppose that `(Δ, 𝒬)` is a Hecke pair
and let `R` be a commutative semiring.

The exponent map `e : Δ → I → ℤ` (`TauCeti.positiveParahoricExponent`) is constant on the double
cosets of `𝒬` and separates them. Sending the double coset `𝒬 g 𝒬` to the monomial `X^{e(g)}` of
the group algebra `R[ℤ^I]` therefore extends linearly to an injective map

`𝕋(Δ, 𝒬) → R[ℤ^I]`, `T_a = [𝒬 ν_a(ϖ) 𝒬] ↦ X^{a ∘ b}`,

and the identity `T_a * T_{a'} = T_{a + a'}` (`TauCeti.positiveParahoricHeckeElem_mul`) makes it an
`R`-algebra homomorphism (`TauCeti.positiveParahoricHeckeAlgHom`). Its image is spanned by the
monomials `X^{a ∘ b}` with `a` antitone, so the Hecke ring is isomorphic to the monoid algebra of
the cone of positive block-central cocharacters, with `T_a` corresponding to the monomial of `a`.

Caraiani and Newton compare this Hecke ring with that of the Levi factor `M` of the parabolic
attached to `b`, at the level `M ∩ 𝒬` (their Lemma 2.1.15(3)). There `ν_a(ϖ)` is central, so each
double coset is the single coset `ν_a(ϖ) (M ∩ 𝒬)` and the classes multiply by adding the `a`. On
the side of `(Δ, 𝒬)` treated here, a double coset is a union of many left cosets, and that the
classes still multiply by adding the `a` is the multiplicity-one computation behind
`TauCeti.positiveParahoricHeckeElem_mul`. The Levi side is not formalized here.

## Main definitions

* `TauCeti.positiveParahoricHeckeAlgHom R`: the `R`-algebra homomorphism `𝕋(Δ, 𝒬) → R[ℤ^I]`
  sending `[𝒬 g 𝒬]` to `X^{e(g)}`.

## Main results

* `TauCeti.positiveParahoricHeckeAlgHom_single_mk`: the image of `c [𝒬 g 𝒬]` is `c X^{e(g)}`.
* `TauCeti.positiveParahoricHeckeAlgHom_positiveParahoricHeckeElem`: the image of `T_a` is
  `X^{a ∘ b}`.
* `TauCeti.positiveParahoricHeckeAlgHom_injective`: the homomorphism is injective.
* `TauCeti.range_positiveParahoricHeckeAlgHom`: its image consists of the elements of `R[ℤ^I]`
  supported on the exponents `a ∘ b` of the antitone `a`.

## References

* A. Caraiani and J. Newton, *On the modularity of elliptic curves over imaginary quadratic
  fields*, §2.1.13 and Lemma 2.1.15 (the monoid `Δ^Q`, with a tilde, and its Hecke algebra).
* [G. Shimura, *Introduction to the arithmetic theory of automorphic functions*][shimura1971],
  §3.1, for the Hecke ring of a Hecke pair as the free module on the double cosets.
-/

public section

open Matrix DoubleCoset HeckeCosetModule

namespace TauCeti

variable {O L I β : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field L]
  [Algebra O L] [IsFractionRing O L] [Fintype I] [DecidableEq I] [LinearOrder β] {b : I → β}
  {K : Ideal O} {π : O} {ϖ : Lˣ}

variable (hK : K ≤ Ring.jacobson O) (hπ : Irreducible π) (hϖ : algebraMap O L π = ϖ)

/-! ### The exponent of a double coset -/

variable (b K) in
/-- The exponent `e(g)` of any element `g` of a double coset `𝒬 g 𝒬 ⊆ Δ`. -/
private noncomputable def heckeCosetExponent
    (D : HeckeCoset (positiveParahoricMonoid b K ϖ)
      ((blockCongruenceSubgroup b ⊤ K).map (GeneralLinearGroup.map (algebraMap O L)))
      ((blockCongruenceSubgroup b ⊤ K).map (GeneralLinearGroup.map (algebraMap O L)))) :
    I → ℤ :=
  (positiveParahoricExponent b K hK hπ hϖ D.rep).toAdd

private theorem heckeCosetExponent_mk (g : positiveParahoricMonoid b K ϖ) :
    heckeCosetExponent b K hK hπ hϖ (HeckeCoset.mk _ _ g) =
      (positiveParahoricExponent b K hK hπ hϖ g).toAdd :=
  congrArg Multiplicative.toAdd <|
    positiveParahoricExponent_eq_of_mem_doubleCoset hK hπ hϖ (HeckeCoset.rep_mk_mem_doubleCoset g)

omit [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O L] in
include hK hϖ in
/-- Every double coset of `Δ` is the double coset of `ν_a(ϖ)` for some antitone `a`. -/
private theorem exists_eq_mk_blockCocharacter
    (D : HeckeCoset (positiveParahoricMonoid b K ϖ)
      ((blockCongruenceSubgroup b ⊤ K).map (GeneralLinearGroup.map (algebraMap O L)))
      ((blockCongruenceSubgroup b ⊤ K).map (GeneralLinearGroup.map (algebraMap O L)))) :
    ∃ a : β → ℤ, ∃ ha : Antitone a,
      D = HeckeCoset.mk _ _
        ⟨blockCocharacter b ϖ a, blockCocharacter_mem_positiveParahoricMonoid ϖ ha⟩ := by
  obtain ⟨q₁, hq₁, q₂, hq₂, a, ha, hg⟩ :=
    (mem_positiveParahoricMonoid_iff hK hϖ).mp D.rep.property
  exact ⟨a, ha, (HeckeCoset.mk_rep D).symm.trans <| HeckeCoset.mk_eq_mk_of_mem <|
    mem_doubleCoset.mpr ⟨_, Subgroup.mem_map_of_mem _ hq₁, _, Subgroup.mem_map_of_mem _ hq₂,
      hg.symm⟩⟩

/-- Distinct double cosets of `Δ` have distinct exponents. -/
private theorem heckeCosetExponent_injective :
    Function.Injective (heckeCosetExponent b K hK hπ hϖ) := by
  intro D D' h
  obtain ⟨a, ha, rfl⟩ := exists_eq_mk_blockCocharacter hK hϖ D
  rw [heckeCosetExponent_mk, positiveParahoricExponent_blockCocharacter hK hπ hϖ ha,
    toAdd_ofAdd] at h
  have h' : positiveParahoricExponent b K hK hπ hϖ D'.rep = .ofAdd (a ∘ b) := by
    rw [h, heckeCosetExponent, ofAdd_toAdd]
  obtain ⟨q₁, hq₁, q₂, hq₂, hg⟩ := (positiveParahoricExponent_eq_ofAdd_iff hK hπ hϖ ha).mp h'
  refine (HeckeCoset.mk_eq_mk_of_mem ?_).symm.trans (HeckeCoset.mk_rep D')
  exact mem_doubleCoset.mpr ⟨_, Subgroup.mem_map_of_mem _ hq₁, _, Subgroup.mem_map_of_mem _ hq₂,
    hg.symm⟩

/-! ### The algebra homomorphism -/

variable (R : Type*) [CommSemiring R]

variable (b K) in
/-- The `R`-linear map sending the double coset `𝒬 g 𝒬` to the monomial `X^{e(g)}`. -/
private noncomputable def heckeLinearMap :
    HeckeRing (positiveParahoricMonoid b K ϖ)
      ((blockCongruenceSubgroup b ⊤ K).map (GeneralLinearGroup.map (algebraMap O L))) R →ₗ[R]
      AddMonoidAlgebra R (I → ℤ) :=
  Finsupp.linearCombination R fun D ↦
    AddMonoidAlgebra.single (heckeCosetExponent b K hK hπ hϖ D) 1

private theorem heckeLinearMap_single (D : HeckeCoset (positiveParahoricMonoid b K ϖ)
      ((blockCongruenceSubgroup b ⊤ K).map (GeneralLinearGroup.map (algebraMap O L)))
      ((blockCongruenceSubgroup b ⊤ K).map (GeneralLinearGroup.map (algebraMap O L))))
    (c : R) :
    heckeLinearMap b K hK hπ hϖ R (single R D c) =
      AddMonoidAlgebra.single (heckeCosetExponent b K hK hπ hϖ D) c := by
  refine (sum_single_index R (zero_smul R _)).trans ?_
  simp

private theorem heckeLinearMap_positiveParahoricHeckeElem {a : β → ℤ} (ha : Antitone a) :
    heckeLinearMap b K hK hπ hϖ R (positiveParahoricHeckeElem b K R ϖ ha) =
      AddMonoidAlgebra.single (a ∘ b) 1 := by
  rw [positiveParahoricHeckeElem_def, heckeLinearMap_single, heckeCosetExponent_mk,
    positiveParahoricExponent_blockCocharacter hK hπ hϖ ha, toAdd_ofAdd]

variable [IsHeckeTriple (positiveParahoricMonoid b K ϖ)
  ((blockCongruenceSubgroup b ⊤ K).map (GeneralLinearGroup.map (algebraMap O L)))
  ((blockCongruenceSubgroup b ⊤ K).map (GeneralLinearGroup.map (algebraMap O L)))]

variable (b K) in
/-- The **Hecke ring of the positive parahoric monoid as a monoid algebra**: the `R`-algebra
homomorphism from the Hecke ring of `(Δ, 𝒬)` to the group algebra `R[ℤ^I]` sending the double
coset `𝒬 g 𝒬` to the monomial `X^{e(g)}` of the exponent of `g`, so that `T_a = [𝒬 ν_a(ϖ) 𝒬]`
goes to `X^{a ∘ b}`. It is injective (`TauCeti.positiveParahoricHeckeAlgHom_injective`), with image
spanned by the monomials `X^{a ∘ b}` of the antitone `a`
(`TauCeti.range_positiveParahoricHeckeAlgHom`). -/
noncomputable def positiveParahoricHeckeAlgHom :
    HeckeRing (positiveParahoricMonoid b K ϖ)
      ((blockCongruenceSubgroup b ⊤ K).map (GeneralLinearGroup.map (algebraMap O L))) R →ₐ[R]
      AddMonoidAlgebra R (I → ℤ) :=
  AlgHom.ofLinearMap (heckeLinearMap b K hK hπ hϖ R)
    (by
      rw [one_def, heckeLinearMap_single, HeckeCoset.one_def, heckeCosetExponent_mk,
        (Submonoid.mk_eq_one _).mpr rfl, map_one, toAdd_one, AddMonoidAlgebra.one_def])
    (LinearMap.map_mul_of_basis _ fun D₁ D₂ ↦ by
      obtain ⟨a₁, ha₁, rfl⟩ := exists_eq_mk_blockCocharacter hK hϖ D₁
      obtain ⟨a₂, ha₂, rfl⟩ := exists_eq_mk_blockCocharacter hK hϖ D₂
      rw [← positiveParahoricHeckeElem_def R ϖ ha₁, ← positiveParahoricHeckeElem_def R ϖ ha₂,
        positiveParahoricHeckeElem_mul R ϖ hK (IsFractionRing.injective O L) hϖ ha₁ ha₂,
        heckeLinearMap_positiveParahoricHeckeElem hK hπ hϖ R ha₁,
        heckeLinearMap_positiveParahoricHeckeElem hK hπ hϖ R ha₂,
        heckeLinearMap_positiveParahoricHeckeElem hK hπ hϖ R (a := a₁ + a₂) (ha₁.add ha₂),
        AddMonoidAlgebra.single_mul_single, _root_.mul_one, Pi.add_comp])

/-- The image of `c [𝒬 g 𝒬]` is the monomial `c X^{e(g)}` of the exponent of `g`. -/
@[simp]
theorem positiveParahoricHeckeAlgHom_single_mk (g : positiveParahoricMonoid b K ϖ) (c : R) :
    positiveParahoricHeckeAlgHom b K hK hπ hϖ R (single R (HeckeCoset.mk _ _ g) c) =
      AddMonoidAlgebra.single (positiveParahoricExponent b K hK hπ hϖ g).toAdd c :=
  (heckeLinearMap_single hK hπ hϖ R _ c).trans (by rw [heckeCosetExponent_mk])

/-- The image of `T_a = [𝒬 ν_a(ϖ) 𝒬]`, for antitone `a`, is the monomial `X^{a ∘ b}`. -/
@[simp]
theorem positiveParahoricHeckeAlgHom_positiveParahoricHeckeElem {a : β → ℤ} (ha : Antitone a) :
    positiveParahoricHeckeAlgHom b K hK hπ hϖ R (positiveParahoricHeckeElem b K R ϖ ha) =
      AddMonoidAlgebra.single (a ∘ b) 1 :=
  heckeLinearMap_positiveParahoricHeckeElem hK hπ hϖ R ha

/-- **The Hecke ring embeds in the monoid algebra of the exponents**: distinct double cosets
`𝒬 g 𝒬` have distinct exponents, so their monomials are linearly independent. -/
theorem positiveParahoricHeckeAlgHom_injective :
    Function.Injective (positiveParahoricHeckeAlgHom b K hK hπ hϖ R) :=
  ((AddMonoidAlgebra.basis (I → ℤ) R).linearIndependent.comp _
    (heckeCosetExponent_injective hK hπ hϖ)).finsuppLinearCombination_injective

/-- **The image of the Hecke ring** consists of the elements of `R[ℤ^I]` supported on the exponents
`a ∘ b` of the antitone `a`: it is the monoid algebra of the cone of positive block-central
cocharacters. -/
theorem range_positiveParahoricHeckeAlgHom :
    Subalgebra.toSubmodule (positiveParahoricHeckeAlgHom b K hK hπ hϖ R).range =
      AddMonoidAlgebra.supported R R {e | ∃ a : β → ℤ, Antitone a ∧ a ∘ b = e} := by
  have hrange : Subalgebra.toSubmodule (positiveParahoricHeckeAlgHom b K hK hπ hϖ R).range =
      LinearMap.range (positiveParahoricHeckeAlgHom b K hK hπ hϖ R).toLinearMap := by
    ext; simp
  rw [hrange, LinearMap.range_eq_map,
    ← span_range_positiveParahoricHeckeElem R ϖ hK hϖ, Submodule.map_span,
    AddMonoidAlgebra.supported_eq_span_single, ← Set.range_comp]
  congr 1
  ext x
  simp only [Set.mem_range, Function.comp_apply, Set.mem_image, Set.mem_ofPred_eq, Subtype.exists]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a ∘ b, ⟨a, ha, rfl⟩,
      (positiveParahoricHeckeAlgHom_positiveParahoricHeckeElem hK hπ hϖ R ha).symm⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨a, ha, positiveParahoricHeckeAlgHom_positiveParahoricHeckeElem hK hπ hϖ R ha⟩

end TauCeti
