/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Matrix
public import TauCeti.NumberTheory.Padics.GeneralLinearGroup.Iwahori.Character
public import TauCeti.NumberTheory.Padics.GeneralLinearGroup.Iwahori.Representation
public import TauCeti.RepresentationTheory.LinearCharacter.Basic
public import TauCeti.RepresentationTheory.Smooth.Basic
public import TauCeti.Topology.Algebra.Group.SmoothCharacter
import Mathlib.NumberTheory.Padics.ProperSpace
import TauCeti.NumberTheory.Padics.PrimitiveRootModEq
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.RepresentationTheory.Intertwining
import TauCeti.RepresentationTheory.Irreducible.CentralElement
import TauCeti.RepresentationTheory.Irreducible.PairwiseCommute
import TauCeti.RepresentationTheory.Smooth.Character
import TauCeti.RepresentationTheory.Smooth.ProP
import TauCeti.Topology.Algebra.Group.Profinite.ProP.Iwahori
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Basic
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Iwahori
import TauCeti.Topology.Algebra.Ring.Compact

/-!
# Irreducible smooth representations of `U₀(ℓ)` and its normaliser in characteristic `ℓ`

Let `ℓ` be a prime, `k` a field of characteristic `ℓ` and `U₀(ℓ)` the Iwahori subgroup of
`GL₂(ℤ_ℓ)`. This file proves that the Iwahori characters
`χ_{m₁,m₂} : !![a, b; c, d] ↦ r(a) ^ m₁ * r(d) ^ m₂` (`TauCeti.iwahoriCharacter`) are all the
irreducible smooth representations of `U₀(ℓ)` over `k` (BCDT, §1.3). No assumption that `k` is
algebraically closed is needed: the pro-`ℓ` Iwahori subgroup acts trivially on an irreducible smooth
representation, which therefore factors through `(𝔽_ℓ^×)²`, a group of exponent `ℓ - 1`, and `k`
contains the `(ℓ - 1)`-st roots of unity.

Consequently every nonzero smooth representation of `U₀(ℓ)` over `k`, for instance the restriction
of a smooth representation of `GL₂(ℤ_ℓ)` or `GL₂(ℚ_ℓ)`, contains an eigenvector.

Over an algebraically closed `k`, the irreducible smooth representations of the normaliser
`N(U₀(ℓ))` of `U₀(ℓ)` in `GL₂(ℚ_ℓ)` follow by Clifford theory. Such a representation contains an
eigenvector `v` of `U₀(ℓ)` with eigencharacter `χ_{m₁,m₂}`, and `w_ℓ v` is an eigenvector with
eigencharacter `χ_{m₂,m₁}`. The vectors `v` and `w_ℓ v` generate the representation over the powers
of the central element `w_ℓ² = -ℓ`, which therefore acts by a scalar `a`
(`Representation.IsIrreducible.exists_forall_apply_eq_smul_of_mem_center_of_span_zpow`); `k` need
not be uncountable, so this replaces the usual form of Schur's lemma for smooth representations.
For `m₁ ≢ m₂` modulo `ℓ - 1` the representation is `TauCeti.GL2Iwahori.normalizerRep ℓ k m₁ m₂ a`;
otherwise some combination of `v` and `w_ℓ v` is an eigenvector of `w_ℓ`, and the representation is
the extension `TauCeti.GL2Iwahori.normalizerCharacter` of `χ_{m₁,m₁}`. Both families are smooth,
and their isomorphism classes are determined in
`TauCeti.NumberTheory.Padics.GeneralLinearGroup.Iwahori.Representation`.

## Main results

* `TauCeti.isSmoothCharacter_iwahoriCharacter`: Iwahori characters are smooth.
* `Representation.IsIrreducible.exists_nonempty_equiv_ofLinearCharacter_iwahoriCharacter`: every
  irreducible smooth representation of `U₀(ℓ)` in characteristic `ℓ` is an Iwahori character.
* `Representation.exists_ne_zero_forall_apply_eq_iwahoriCharacter_smul`: every nonzero smooth
  representation of `U₀(ℓ)` in characteristic `ℓ` has an eigenvector.
* `Representation.IsIrreducible.exists_nonempty_equiv_normalizerCharacter_or_normalizerRep`: over
  an algebraically closed field of characteristic `ℓ`, every irreducible smooth representation of
  `N(U₀(ℓ))` is isomorphic to the extension `normalizerCharacter ℓ k m a` of some `χ_{m,m}`, or to
  some `normalizerRep ℓ k m₁ m₂ a` with `m₁ ≢ m₂` modulo `ℓ - 1`.
* `TauCeti.GL2Iwahori.continuous_inclusion_comp_mulEquiv`: `U₀(ℓ) → N(U₀(ℓ))` is continuous, so
  smooth representations of `N(U₀(ℓ))` restrict to smooth representations of `U₀(ℓ)`.
* `TauCeti.GL2Iwahori.isSmooth_ofLinearCharacter_normalizerCharacter`,
  `TauCeti.GL2Iwahori.isSmooth_ofGL_normalizerRep`: these representations are smooth.

## References

* C. Breuil, B. Conrad, F. Diamond and R. Taylor, *On the modularity of elliptic curves over `ℚ`:
  wild 3-adic exercises*, J. Amer. Math. Soc. 14 (2001), §1.3, p. 854: the irreducible
  representations of `U₀(ℓ)` and of its normaliser.
-/

public section

open Matrix IsLocalRing

namespace TauCeti

variable {ℓ : ℕ} [Fact ℓ.Prime] {k : Type*} [Field k] [CharP k ℓ]

/-- **Iwahori characters are smooth**: they are trivial on the pro-`ℓ` Iwahori subgroup, which is
open. -/
theorem isSmoothCharacter_iwahoriCharacter (m₁ m₂ : ℤ) :
    IsSmoothCharacter (iwahoriCharacter ℓ k m₁ m₂) :=
  isSmoothCharacter_iff.mpr <|
    Subgroup.isOpen_mono (H₁ := (iwahoriOne (Fin 2) ℤ_[ℓ]).subgroupOf (iwahori (Fin 2) ℤ_[ℓ]))
      (fun _ hg ↦ iwahoriCharacter_apply_of_mem_iwahoriOne (Subgroup.mem_subgroupOf.mp hg))
      ((isOpen_iwahoriOne (isOpen_maximalIdeal ℤ_[ℓ])).preimage continuous_subtypeVal)

/-- The one-dimensional representation of `U₀(ℓ)` given by an Iwahori character is smooth. -/
instance isSmooth_ofLinearCharacter_iwahoriCharacter (m₁ m₂ : ℤ) :
    (Representation.ofLinearCharacter (iwahoriCharacter ℓ k m₁ m₂)).IsSmooth :=
  isSmooth_ofLinearCharacter_iff.mpr (isSmoothCharacter_iwahoriCharacter m₁ m₂)

/-- The pro-`ℓ` Iwahori subgroup acts trivially on the irreducible smooth representations of
`U₀(ℓ)` in characteristic `ℓ`. -/
private theorem apply_eq_one_of_mem_iwahoriOne {V : Type*} [AddCommGroup V] [Module k V]
    {ρ : Representation k (iwahori (Fin 2) ℤ_[ℓ]) V} [ρ.IsSmooth] (hρ : ρ.IsIrreducible)
    (g : iwahori (Fin 2) ℤ_[ℓ]) (hg : (g : GL (Fin 2) ℤ_[ℓ]) ∈ iwahoriOne (Fin 2) ℤ_[ℓ]) :
    ρ g = 1 := by
  have hopen := isOpen_maximalIdeal ℤ_[ℓ]
  have : CompactSpace ((iwahoriOne (Fin 2) ℤ_[ℓ]).subgroupOf (iwahori (Fin 2) ℤ_[ℓ])) :=
    isCompact_iff_compactSpace.mp <| (Topology.IsInducing.subtypeVal.isCompact_preimage_iff
      (Subtype.range_coe.symm ▸ SetLike.coe_subset_coe.mpr iwahoriOne_le_iwahori)).mpr
        (isCompact_iwahoriOne hopen)
  exact hρ.apply_eq_one_of_isProP _ ((Subgroup.isProP_subgroupOf_iff iwahoriOne_le_iwahori).mpr
    (isProP_iwahoriOne (isAdic_maximalIdeal ℤ_[ℓ]) ℓ)) (Subgroup.mem_subgroupOf.mpr hg)

/-- **The irreducible smooth representations of `U₀(ℓ)` in characteristic `ℓ` are the Iwahori
characters.** Every irreducible smooth representation of the Iwahori subgroup `U₀(ℓ)` of
`GL₂(ℤ_ℓ)` over a field of characteristic `ℓ` is one-dimensional, with `U₀(ℓ)` acting by some
`χ_{m₁,m₂}`. The exponents are unique modulo `ℓ - 1`
(`TauCeti.iwahoriCharacter_eq_iwahoriCharacter_iff`). Conversely, every `χ_{m₁,m₂}` is smooth
(`TauCeti.isSmoothCharacter_iwahoriCharacter`). -/
theorem _root_.Representation.IsIrreducible.exists_nonempty_equiv_ofLinearCharacter_iwahoriCharacter
    {V : Type*} [AddCommGroup V] [Module k V] {ρ : Representation k (iwahori (Fin 2) ℤ_[ℓ]) V}
    [ρ.IsSmooth] (hρ : ρ.IsIrreducible) :
    ∃ m₁ m₂ : ℤ, Nonempty (ρ.Equiv
      (Representation.ofLinearCharacter (iwahoriCharacter ℓ k m₁ m₂))) := by
  have := hρ.nontrivial
  have htriv := apply_eq_one_of_mem_iwahoriOne hρ
  -- `ρ` factors through the finite abelian quotient `(𝔽_ℓ^×)²`, of exponent `ℓ - 1`.
  have hcomm (g h : iwahori (Fin 2) ℤ_[ℓ]) : Commute (ρ g) (ρ h) := by
    rw [commute_iff_eq, ← map_mul, ← map_mul]
    exact apply_eq_of_iwahoriDiag_eq htriv (by rw [map_mul, map_mul, mul_comm])
  have hpow (g : iwahori (Fin 2) ℤ_[ℓ]) : ρ g ^ (ℓ - 1) = 1 := by
    rw [← map_pow, ← map_one ρ]
    refine apply_eq_of_iwahoriDiag_eq htriv (funext fun i ↦ ?_)
    have h := pow_card_eq_one' (x := iwahoriDiag (Fin 2) ℤ_[ℓ] g i)
    rw [Nat.card_units, PadicInt.card_residueField] at h
    rw [map_pow, map_one, Pi.pow_apply, Pi.one_apply, h]
  obtain ⟨u, hu⟩ := PadicInt.exists_unit_isPrimitiveRoot_toZMod ℓ
  have hpos : NeZero (ℓ - 1) := ⟨(Nat.sub_pos_of_lt (Fact.out : ℓ.Prime).one_lt).ne'⟩
  obtain ⟨χ, hχ⟩ := hρ.exists_nonempty_equiv_ofLinearCharacter_of_pow_eq_one
    (fun g h _ ↦ hcomm g h) (hu.map_of_injective (ZMod.castHom dvd_rfl k).injective) hpow
  obtain ⟨m₁, m₂, rfl⟩ := exists_eq_iwahoriCharacter (χ := χ) fun g hg ↦ by
    rw [← MonoidHom.mem_ker, ← Representation.ker_ofLinearCharacter, ← hχ.some.ker_eq]
    exact htriv g hg
  exact ⟨m₁, m₂, hχ⟩

/-- **A nonzero smooth representation of `U₀(ℓ)` in characteristic `ℓ` contains an Iwahori
character**: some nonzero vector is an eigenvector of `U₀(ℓ)` with eigencharacter `χ_{m₁,m₂}`. No
finiteness of the representation is assumed. -/
theorem _root_.Representation.exists_ne_zero_forall_apply_eq_iwahoriCharacter_smul {V : Type*}
    [AddCommGroup V] [Module k V] [Nontrivial V]
    (ρ : Representation k (iwahori (Fin 2) ℤ_[ℓ]) V) [ρ.IsSmooth] :
    ∃ m₁ m₂ : ℤ, ∃ v : V, v ≠ 0 ∧ ∀ g, ρ g v = (iwahoriCharacter ℓ k m₁ m₂ g : k) • v := by
  have : CompactSpace (iwahori (Fin 2) ℤ_[ℓ]) :=
    isCompact_iff_compactSpace.mp (isCompact_iwahori (isOpen_maximalIdeal ℤ_[ℓ]))
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hfin : ρ.IsGFinite v := (ρ.isGFinite_iff v).mpr <| FiniteDimensional.span_of_finite k <| by
    simpa only [← funext (ρ.orbitLocallyConstant_apply v)] using
      (ρ.orbitLocallyConstant v).range_finite
  obtain ⟨σ, -, hσ⟩ := Representation.exists_isIrreducible_subrepresentation_of_isGFinite hfin hv
  obtain ⟨m₁, m₂, h⟩ := hσ.exists_nonempty_equiv_ofLinearCharacter_iwahoriCharacter
  have := hσ.nontrivial
  obtain ⟨w, hw⟩ := exists_ne (0 : σ.toSubmodule)
  refine ⟨m₁, m₂, w, fun h0 ↦ hw (Subtype.ext h0), fun g ↦ ?_⟩
  exact congrArg Subtype.val
    (LinearMap.congr_fun ((hσ.nonempty_equiv_ofLinearCharacter_iff _).mp h g) w)

namespace GL2Iwahori

/-! ### The normaliser of the Iwahori subgroup -/

variable {V : Type*} [AddCommGroup V] [Module k V]
  {ρ : Representation k (GL2IwahoriNormalizer ℓ) V}

/-- **Conjugation by `w_ℓ` exchanges the Iwahori eigencharacters**: if `U₀(ℓ)` acts on `v` by
`χ_{m₁,m₂}`, it acts on `w_ℓ v` by `χ_{m₂,m₁}`. -/
private theorem apply_inclusion_apply_atkinLehner {m₁ m₂ : ℤ} {v : V}
    (hv : ∀ u : GL2Iwahori ℓ, ρ (Subgroup.inclusion Subgroup.le_normalizer u) v =
      (iwahoriCharacter ℓ k m₁ m₂ ((mulEquiv ℓ).symm u) : k) • v)
    (u : GL2Iwahori ℓ) :
    ρ (Subgroup.inclusion Subgroup.le_normalizer u)
        (ρ ⟨atkinLehner ℓ, atkinLehner_mem_normalizer ℓ⟩ v) =
      (iwahoriCharacter ℓ k m₂ m₁ ((mulEquiv ℓ).symm u) : k) •
        ρ ⟨atkinLehner ℓ, atkinLehner_mem_normalizer ℓ⟩ v := by
  set w : GL2IwahoriNormalizer ℓ := ⟨atkinLehner ℓ, atkinLehner_mem_normalizer ℓ⟩
  -- Write `u = w_ℓ u' w_ℓ⁻¹` with `u' ∈ U₀(ℓ)`.
  have hmem : (atkinLehner ℓ)⁻¹ * u * atkinLehner ℓ ∈ GL2Iwahori ℓ :=
    (Subgroup.mem_normalizer_iff.mp (atkinLehner_mem_normalizer ℓ) _).mpr
      (by convert u.property using 1; group)
  set u' : GL2Iwahori ℓ := ⟨_, hmem⟩
  have hu : Subgroup.inclusion Subgroup.le_normalizer u * w =
      w * Subgroup.inclusion Subgroup.le_normalizer u' :=
    Subtype.ext (by simp only [Subgroup.coe_mul, Subgroup.coe_inclusion, u', w]; group)
  have hconj : (⟨atkinLehner ℓ * u' * (atkinLehner ℓ)⁻¹,
      atkinLehner_mul_mul_inv_mem u'.property⟩ : GL2Iwahori ℓ) = u :=
    Subtype.ext (by simp only [u']; group)
  have hρu : ρ (Subgroup.inclusion Subgroup.le_normalizer u) (ρ w v) =
      ρ w (ρ (Subgroup.inclusion Subgroup.le_normalizer u') v) := by
    simpa only [map_mul, mul_apply_eq_comp] using congr(ρ $hu v)
  rw [hρu, hv, map_smul, ← hconj, iwahoriCharacter_mulEquiv_symm_atkinLehner_conj]

variable (ρ) in
/-- The span of the vectors `w_ℓ²ⁿ v` and `w_ℓ²ⁿ w_ℓ v` for `n ∈ ℤ`. For an Iwahori eigenvector `v`
it is stable under `N(U₀(ℓ))`. -/
private noncomputable def atkinLehnerSpan (v : V) : Submodule k V :=
  Submodule.span k (⋃ n : ℤ,
    ρ ((⟨atkinLehner ℓ, atkinLehner_mem_normalizer ℓ⟩ ^ 2) ^ n) ''
      {v, ρ ⟨atkinLehner ℓ, atkinLehner_mem_normalizer ℓ⟩ v})

omit [CharP k ℓ] in
private theorem apply_mem_atkinLehnerSpan {v y : V} (n : ℤ)
    (hy : y = v ∨ y = ρ ⟨atkinLehner ℓ, atkinLehner_mem_normalizer ℓ⟩ v) :
    ρ ((⟨atkinLehner ℓ, atkinLehner_mem_normalizer ℓ⟩ ^ 2) ^ n) y ∈ atkinLehnerSpan ρ v :=
  Submodule.subset_span (Set.mem_iUnion.mpr ⟨n, y, hy, rfl⟩)

omit [CharP k ℓ] in
/-- A linear map sending the spanning vectors of `atkinLehnerSpan ρ v` into it preserves it. -/
private theorem apply_mem_atkinLehnerSpan_of_forall {v : V} (f : Module.End k V)
    (hf : ∀ n : ℤ,
      f (ρ ((⟨atkinLehner ℓ, atkinLehner_mem_normalizer ℓ⟩ ^ 2) ^ n) v) ∈ atkinLehnerSpan ρ v ∧
      f (ρ ((⟨atkinLehner ℓ, atkinLehner_mem_normalizer ℓ⟩ ^ 2) ^ n)
        (ρ ⟨atkinLehner ℓ, atkinLehner_mem_normalizer ℓ⟩ v)) ∈ atkinLehnerSpan ρ v)
    {x : V} (hx : x ∈ atkinLehnerSpan ρ v) : f x ∈ atkinLehnerSpan ρ v := by
  suffices atkinLehnerSpan ρ v ≤ (atkinLehnerSpan ρ v).comap f from this hx
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨_, ⟨n, rfl⟩, y, hy, rfl⟩
  rcases hy with rfl | rfl
  exacts [(hf n).1, (hf n).2]

/-- `U₀(ℓ)` preserves `atkinLehnerSpan ρ v` for an Iwahori eigenvector `v`: it acts on both
spanning vectors by scalars, since `w_ℓ²` is central. -/
private theorem apply_inclusion_mem_atkinLehnerSpan {m₁ m₂ : ℤ} {v : V}
    (hv : ∀ u : GL2Iwahori ℓ, ρ (Subgroup.inclusion Subgroup.le_normalizer u) v =
      (iwahoriCharacter ℓ k m₁ m₂ ((mulEquiv ℓ).symm u) : k) • v)
    (u : GL2Iwahori ℓ) {x : V} (hx : x ∈ atkinLehnerSpan ρ v) :
    ρ (Subgroup.inclusion Subgroup.le_normalizer u) x ∈ atkinLehnerSpan ρ v := by
  refine apply_mem_atkinLehnerSpan_of_forall _ (fun n ↦ ?_) hx
  -- `w_ℓ²ⁿ` is central, so it commutes with `u`.
  have hcomm (y : V) : ρ (Subgroup.inclusion Subgroup.le_normalizer u)
      (ρ ((⟨atkinLehner ℓ, atkinLehner_mem_normalizer ℓ⟩ ^ 2) ^ n) y) =
        ρ ((⟨atkinLehner ℓ, atkinLehner_mem_normalizer ℓ⟩ ^ 2) ^ n)
          (ρ (Subgroup.inclusion Subgroup.le_normalizer u) y) := by
    simpa only [map_mul, mul_apply_eq_comp] using congr(ρ $(Subgroup.mem_center_iff.mp
      (Subgroup.zpow_mem _ (atkinLehner_sq_mem_center ℓ) n) _) y)
  rw [hcomm, hcomm, hv, apply_inclusion_apply_atkinLehner hv, map_smul, map_smul]
  exact ⟨Submodule.smul_mem _ _ (apply_mem_atkinLehnerSpan n (.inl rfl)),
    Submodule.smul_mem _ _ (apply_mem_atkinLehnerSpan n (.inr rfl))⟩

omit [CharP k ℓ] in
/-- `ρ g (w_ℓ²ⁿ (ρ h v))` lies in `atkinLehnerSpan ρ v` when `g w_ℓ²ⁿ h = w_ℓ²ᵐ h'` in `N(U₀(ℓ))`
for `h' = 1` or `h' = w_ℓ`. -/
private theorem apply_apply_mem_atkinLehnerSpan {v : V} (g h h' : GL2IwahoriNormalizer ℓ)
    (n m : ℤ) (hh' : h' = 1 ∨ h' = ⟨atkinLehner ℓ, atkinLehner_mem_normalizer ℓ⟩)
    (hg : g * (⟨atkinLehner ℓ, atkinLehner_mem_normalizer ℓ⟩ ^ 2) ^ n * h =
      (⟨atkinLehner ℓ, atkinLehner_mem_normalizer ℓ⟩ ^ 2) ^ m * h') :
    ρ g (ρ ((⟨atkinLehner ℓ, atkinLehner_mem_normalizer ℓ⟩ ^ 2) ^ n) (ρ h v)) ∈
      atkinLehnerSpan ρ v := by
  have : ρ g (ρ ((⟨atkinLehner ℓ, atkinLehner_mem_normalizer ℓ⟩ ^ 2) ^ n) (ρ h v)) =
      ρ ((⟨atkinLehner ℓ, atkinLehner_mem_normalizer ℓ⟩ ^ 2) ^ m) (ρ h' v) := by
    simpa only [map_mul, mul_apply_eq_comp] using congr(ρ $hg v)
  rw [this]
  exact apply_mem_atkinLehnerSpan m (by rcases hh' with rfl | rfl <;> simp)

omit [CharP k ℓ] in
/-- `w_ℓ` permutes the spanning vectors of `atkinLehnerSpan ρ v`. -/
private theorem apply_atkinLehner_mem_atkinLehnerSpan {v x : V} (hx : x ∈ atkinLehnerSpan ρ v) :
    ρ ⟨atkinLehner ℓ, atkinLehner_mem_normalizer ℓ⟩ x ∈ atkinLehnerSpan ρ v := by
  refine apply_mem_atkinLehnerSpan_of_forall _ (fun n ↦ ⟨?_, ?_⟩) hx
  · simpa using apply_apply_mem_atkinLehnerSpan (ρ := ρ) (v := v) _ 1 _ n n (.inr rfl) (by group)
  · exact apply_apply_mem_atkinLehnerSpan _ _ 1 n (n + 1) (.inl rfl) (by group)

omit [CharP k ℓ] in
/-- `w_ℓ⁻¹` permutes the spanning vectors of `atkinLehnerSpan ρ v`. -/
private theorem apply_atkinLehner_inv_mem_atkinLehnerSpan {v x : V}
    (hx : x ∈ atkinLehnerSpan ρ v) :
    ρ ⟨atkinLehner ℓ, atkinLehner_mem_normalizer ℓ⟩⁻¹ x ∈ atkinLehnerSpan ρ v := by
  refine apply_mem_atkinLehnerSpan_of_forall _ (fun n ↦ ⟨?_, ?_⟩) hx
  · simpa using
      apply_apply_mem_atkinLehnerSpan (ρ := ρ) (v := v) _ 1 _ n (n - 1) (.inr rfl) (by group)
  · exact apply_apply_mem_atkinLehnerSpan _ _ 1 n n (.inl rfl) (by group)

/-- For an Iwahori eigenvector `v` in an irreducible representation of `N(U₀(ℓ))`, the vectors
`w_ℓ²ⁿ v` and `w_ℓ²ⁿ w_ℓ v` span everything: their span is a nonzero subrepresentation. -/
private theorem span_iUnion_apply_atkinLehner_sq_zpow_eq_top (hρ : ρ.IsIrreducible) {m₁ m₂ : ℤ}
    {v : V} (hv0 : v ≠ 0)
    (hv : ∀ u : GL2Iwahori ℓ, ρ (Subgroup.inclusion Subgroup.le_normalizer u) v =
      (iwahoriCharacter ℓ k m₁ m₂ ((mulEquiv ℓ).symm u) : k) • v) :
    Submodule.span k (⋃ n : ℤ,
      ρ ((⟨atkinLehner ℓ, atkinLehner_mem_normalizer ℓ⟩ ^ 2) ^ n) ''
        {v, ρ ⟨atkinLehner ℓ, atkinLehner_mem_normalizer ℓ⟩ v}) = ⊤ := by
  let σ : Subrepresentation ρ :=
    { toSubmodule := atkinLehnerSpan ρ v
      apply_mem_toSubmodule := fun g ↦ by
        induction (closure_insert_atkinLehner_range_inclusion_eq_top ℓ).ge (Subgroup.mem_top g)
          using Subgroup.closure_induction'' with
        | mem g hg =>
          rcases hg with rfl | ⟨u, rfl⟩
          · exact fun x hx ↦ apply_atkinLehner_mem_atkinLehnerSpan hx
          · exact fun x hx ↦ apply_inclusion_mem_atkinLehnerSpan hv u hx
        | inv_mem g hg =>
          rcases hg with rfl | ⟨u, rfl⟩
          · exact fun x hx ↦ apply_atkinLehner_inv_mem_atkinLehnerSpan hx
          · rw [← map_inv]
            exact fun x hx ↦ apply_inclusion_mem_atkinLehnerSpan hv u⁻¹ hx
        | one => simp
        | mul g h _ _ hg hh =>
          intro x hx
          rw [map_mul, mul_apply_eq_comp]
          exact hg (hh hx) }
  have hvσ : v ∈ atkinLehnerSpan ρ v := by
    simpa using apply_mem_atkinLehnerSpan (ρ := ρ) 0 (.inl rfl)
  have hσ : σ ≠ ⊥ := fun h ↦ hv0 <| by
    have : v ∈ σ.toSubmodule := hvσ
    rw [h] at this
    simpa using this
  have : atkinLehnerSpan ρ v = ⊤ :=
    congrArg Subrepresentation.toSubmodule ((hρ.eq_bot_or_eq_top σ).resolve_left hσ)
  rwa [atkinLehnerSpan] at this

omit [CharP k ℓ] in
/-- An eigenvector of `U₀(ℓ)` and of `w_ℓ` whose eigenvalues are those of a character `χ` of
`N(U₀(ℓ))` spans a copy of the line of `χ`, which is everything in an irreducible representation. -/
private theorem nonempty_equiv_ofLinearCharacter_of_apply_eq_smul (hρ : ρ.IsIrreducible)
    (χ : GL2IwahoriNormalizer ℓ →* kˣ) {x : V} (hx : x ≠ 0)
    (hu : ∀ u : GL2Iwahori ℓ, ρ (Subgroup.inclusion Subgroup.le_normalizer u) x =
      (χ (Subgroup.inclusion Subgroup.le_normalizer u) : k) • x)
    (hw : ρ ⟨atkinLehner ℓ, atkinLehner_mem_normalizer ℓ⟩ x =
      (χ ⟨atkinLehner ℓ, atkinLehner_mem_normalizer ℓ⟩ : k) • x) :
    Nonempty (ρ.Equiv (Representation.ofLinearCharacter χ)) := by
  have := hρ
  have hf : Representation.IsIntertwiningMap (Representation.ofLinearCharacter χ) ρ
      (LinearMap.toSpanSingleton k V x) := by
    rw [Representation.isIntertwiningMap_iff_of_closure_eq_top _ _
      (closure_insert_atkinLehner_range_inclusion_eq_top ℓ)]
    rintro _ (rfl | ⟨u, rfl⟩) c
    · simp [Representation.ofLinearCharacter_apply, hw, smul_smul, mul_comm]
    · simp [Representation.ofLinearCharacter_apply, hu, smul_smul, mul_comm]
  let f := (LinearMap.toSpanSingleton k V x).intertwiningMap_of_isIntertwiningMap _ _
    hf.isIntertwining
  have hf0 : f ≠ 0 := fun h ↦ hx (by simpa [f] using DFunLike.congr_fun h 1)
  exact (Representation.IsIrreducible.nonempty_equiv_of_ne_zero f hf0).map (·.symm)

/-- An eigenvector `v` of `U₀(ℓ)` with eigencharacter `χ_{m₁,m₂}`, in a representation on which
`w_ℓ² = -ℓ` acts by `a`, spans with `w_ℓ v` a quotient of `normalizerRep ℓ k m₁ m₂ a`, which is
everything when this representation is irreducible. -/
private theorem nonempty_equiv_ofGL_normalizerRep_of_apply_eq_smul (hρ : ρ.IsIrreducible)
    {m₁ m₂ : ℤ} (h : ¬m₁ ≡ m₂ [ZMOD (ℓ - 1 : ℕ)]) (a : kˣ) {v : V} (hv0 : v ≠ 0)
    (hv : ∀ u : GL2Iwahori ℓ, ρ (Subgroup.inclusion Subgroup.le_normalizer u) v =
      (iwahoriCharacter ℓ k m₁ m₂ ((mulEquiv ℓ).symm u) : k) • v)
    (ha : ∀ x, ρ (⟨atkinLehner ℓ, atkinLehner_mem_normalizer ℓ⟩ ^ 2) x = (a : k) • x) :
    Nonempty (ρ.Equiv (Representation.ofGL (normalizerRep ℓ k m₁ m₂ a))) := by
  have := hρ
  have := isIrreducible_ofGL_normalizerRep h a
  set w : GL2IwahoriNormalizer ℓ := ⟨atkinLehner ℓ, atkinLehner_mem_normalizer ℓ⟩
  have hww : ρ w (ρ w v) = (a : k) • v := by rw [← ha, sq, map_mul, mul_apply_eq_comp]
  have hwv : ∀ u : GL2Iwahori ℓ, ρ (Subgroup.inclusion Subgroup.le_normalizer u) (ρ w v) =
      (iwahoriCharacter ℓ k m₂ m₁ ((mulEquiv ℓ).symm u) : k) • ρ w v :=
    apply_inclusion_apply_atkinLehner hv
  have hf : Representation.IsIntertwiningMap (Representation.ofGL (normalizerRep ℓ k m₁ m₂ a)) ρ
      (Fintype.linearCombination k ![v, ρ w v]) := by
    rw [Representation.isIntertwiningMap_iff_of_closure_eq_top _ _
      (closure_insert_atkinLehner_range_inclusion_eq_top ℓ)]
    rintro _ (rfl | ⟨u, rfl⟩) e
    · have hM : Matrix.toLin' (normalizerRep ℓ k m₁ m₂ a w : Matrix (Fin 2) (Fin 2) k) e =
          ![(a : k) * e 1, e 0] := by
        rw [coe_normalizerRep_atkinLehner]
        ext i
        fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [Representation.ofGL_apply, hM]
      simp only [Fintype.linearCombination_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, map_add, map_smul]
      have hww' : ρ ⟨atkinLehner ℓ, atkinLehner_mem_normalizer ℓ⟩ (ρ w v) = (a : k) • v := hww
      rw [hww', smul_smul, mul_comm, add_comm]
    · have hM : Matrix.toLin'
          (normalizerRep ℓ k m₁ m₂ a (Subgroup.inclusion Subgroup.le_normalizer u) :
            Matrix (Fin 2) (Fin 2) k) e =
          ![(iwahoriCharacter ℓ k m₁ m₂ ((mulEquiv ℓ).symm u) : k) * e 0,
            (iwahoriCharacter ℓ k m₂ m₁ ((mulEquiv ℓ).symm u) : k) * e 1] := by
        rw [coe_normalizerRep_inclusion]
        ext i
        fin_cases i <;> simp [Matrix.mulVec_diagonal]
      rw [Representation.ofGL_apply, hM]
      simp only [Fintype.linearCombination_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, map_add, map_smul, hv, hwv, smul_smul,
        mul_comm]
  let f := (Fintype.linearCombination k ![v, ρ w v]).intertwiningMap_of_isIntertwiningMap _ _
    hf.isIntertwining
  have hf0 : f ≠ 0 := fun h0 ↦ hv0 <| by
    simpa [f, Fintype.linearCombination_apply, Fin.sum_univ_two] using
      DFunLike.congr_fun h0 (Pi.single 0 1)
  exact (Representation.IsIrreducible.nonempty_equiv_of_ne_zero f hf0).map (·.symm)

/-- For `m₁ ≡ m₂` modulo `ℓ - 1`, an eigenvector `v` of `U₀(ℓ)` with eigencharacter `χ_{m₁,m₂}`,
in a representation on which `w_ℓ²` acts by `a`, yields an eigenvector of `w_ℓ` with the same
eigencharacter: `v` itself or `w_ℓ v + b v`, for a square root `b` of `a`. -/
private theorem exists_apply_atkinLehner_eq_smul [IsAlgClosed k] {m₁ m₂ : ℤ}
    (h : m₁ ≡ m₂ [ZMOD (ℓ - 1 : ℕ)]) {a : k}
    (ha : ∀ x, ρ (⟨atkinLehner ℓ, atkinLehner_mem_normalizer ℓ⟩ ^ 2) x = a • x) {v : V}
    (hv0 : v ≠ 0)
    (hv : ∀ u : GL2Iwahori ℓ, ρ (Subgroup.inclusion Subgroup.le_normalizer u) v =
      (iwahoriCharacter ℓ k m₁ m₂ ((mulEquiv ℓ).symm u) : k) • v) :
    ∃ x ≠ 0, ∃ β : k, β ≠ 0 ∧ ρ ⟨atkinLehner ℓ, atkinLehner_mem_normalizer ℓ⟩ x = β • x ∧
      ∀ u : GL2Iwahori ℓ, ρ (Subgroup.inclusion Subgroup.le_normalizer u) x =
        (iwahoriCharacter ℓ k m₁ m₂ ((mulEquiv ℓ).symm u) : k) • x := by
  set w : GL2IwahoriNormalizer ℓ := ⟨atkinLehner ℓ, atkinLehner_mem_normalizer ℓ⟩
  -- `a ≠ 0`, as `w_ℓ²` is invertible and `v ≠ 0`.
  have ha0 : a ≠ 0 := fun h0 ↦ hv0 <| by
    rw [← ρ.inv_self_apply (w ^ 2) v, ha, h0, zero_smul, map_zero]
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq a two_pos
  have hb0 : b ≠ 0 := by rintro rfl; exact ha0 (by simp [← hb])
  have hww : ρ w (ρ w v) = a • v := by rw [← ha, sq, map_mul, mul_apply_eq_comp]
  -- `U₀(ℓ)` acts on `w_ℓ v` by `χ_{m₂,m₁} = χ_{m₁,m₂}`.
  have hwv : ∀ u : GL2Iwahori ℓ, ρ (Subgroup.inclusion Subgroup.le_normalizer u) (ρ w v) =
      (iwahoriCharacter ℓ k m₁ m₂ ((mulEquiv ℓ).symm u) : k) • ρ w v := by
    rw [iwahoriCharacter_eq_iwahoriCharacter_swap_iff.mpr h]
    exact apply_inclusion_apply_atkinLehner hv
  by_cases hx : ρ w v + b • v = 0
  · refine ⟨v, hv0, -b, neg_ne_zero.mpr hb0, ?_, hv⟩
    rw [neg_smul, ← sub_eq_zero, sub_neg_eq_add, hx]
  · refine ⟨ρ w v + b • v, hx, b, hb0, ?_, fun u ↦ ?_⟩
    · rw [map_add, map_smul, hww, ← hb, smul_add, smul_smul, sq, add_comm]
    · rw [map_add, map_smul, hv, hwv, smul_add, smul_comm b]

/-- The inclusion of the Iwahori subgroup of `GL₂(ℤ_ℓ)` into `N(U₀(ℓ))` is continuous. Hence a
smooth representation of `N(U₀(ℓ))` restricts to a smooth representation of `U₀(ℓ)`. -/
theorem continuous_inclusion_comp_mulEquiv :
    Continuous ((Subgroup.inclusion Subgroup.le_normalizer).comp (mulEquiv ℓ).toMonoidHom :
      iwahori (Fin 2) ℤ_[ℓ] →* GL2IwahoriNormalizer ℓ) :=
  continuous_induced_rng.mpr <|
    ((Continuous.generalLinearGroup_map (f := PadicInt.Coe.ringHom (p := ℓ))
      continuous_subtypeVal).comp continuous_subtypeVal).congr fun _ ↦ by simp

/-- The image in `N(U₀(ℓ))` of the pro-`ℓ` Iwahori subgroup is open: it is an open subgroup on which
every Iwahori character is trivial. -/
private theorem exists_isOpen_forall_mem_eq_inclusion_mulEquiv :
    ∃ N : Subgroup (GL2IwahoriNormalizer ℓ), IsOpen (N : Set (GL2IwahoriNormalizer ℓ)) ∧
      ∀ g ∈ N, ∃ γ : iwahori (Fin 2) ℤ_[ℓ], (γ : GL (Fin 2) ℤ_[ℓ]) ∈ iwahoriOne (Fin 2) ℤ_[ℓ] ∧
        g = Subgroup.inclusion Subgroup.le_normalizer (mulEquiv ℓ γ) := by
  refine ⟨((iwahoriOne (Fin 2) ℤ_[ℓ]).map (GeneralLinearGroup.map PadicInt.Coe.ringHom)).comap
    (GL2IwahoriNormalizer ℓ).subtype, ?_, fun g hg ↦ ?_⟩
  · have hopen : IsOpen (iwahoriOne (Fin 2) ℤ_[ℓ] : Set (GL (Fin 2) ℤ_[ℓ])) :=
      isOpen_iwahoriOne (isOpen_maximalIdeal ℤ_[ℓ])
    have hemb : Topology.IsOpenEmbedding
        (GeneralLinearGroup.map (n := Fin 2) (PadicInt.Coe.ringHom (p := ℓ))) :=
      Topology.IsOpenEmbedding.generalLinearGroup_map PadicInt.isOpenEmbedding_coe
    rw [Subgroup.coe_comap, Subgroup.coe_map]
    exact (hemb.isOpenMap _ hopen).preimage continuous_subtypeVal
  · obtain ⟨γ, hγ, hg⟩ := Subgroup.mem_map.mp (Subgroup.mem_comap.mp hg)
    exact ⟨⟨γ, iwahoriOne_le_iwahori hγ⟩, hγ, Subtype.ext (by simp [hg])⟩

/-- The extension of `χ_{m,m}` to `N(U₀(ℓ))` with `w_ℓ ↦ a` is smooth. -/
instance isSmooth_ofLinearCharacter_normalizerCharacter (m : ℤ) (a : kˣ) :
    (Representation.ofLinearCharacter (normalizerCharacter ℓ k m a)).IsSmooth := by
  obtain ⟨N, hN, h⟩ := exists_isOpen_forall_mem_eq_inclusion_mulEquiv (ℓ := ℓ)
  refine Representation.isSmooth_of_isOpen_of_forall_apply_eq hN fun g hg x ↦ ?_
  obtain ⟨γ, hγ, rfl⟩ := h g hg
  simp [Representation.ofLinearCharacter_apply, iwahoriCharacter_apply_of_mem_iwahoriOne hγ]

/-- The representation `normalizerRep ℓ k m₁ m₂ a` of `N(U₀(ℓ))` on `k²` is smooth. -/
instance isSmooth_ofGL_normalizerRep (m₁ m₂ : ℤ) (a : kˣ) :
    (Representation.ofGL (normalizerRep ℓ k m₁ m₂ a)).IsSmooth := by
  obtain ⟨N, hN, h⟩ := exists_isOpen_forall_mem_eq_inclusion_mulEquiv (ℓ := ℓ)
  refine Representation.isSmooth_of_isOpen_of_forall_apply_eq hN fun g hg x ↦ ?_
  obtain ⟨γ, hγ, rfl⟩ := h g hg
  ext i
  fin_cases i <;> simp [Matrix.toLin'_apply', mulVec_diagonal,
    iwahoriCharacter_apply_of_mem_iwahoriOne hγ]

end GL2Iwahori

end TauCeti

namespace Representation.IsIrreducible

open TauCeti TauCeti.GL2Iwahori

variable {ℓ : ℕ} [Fact ℓ.Prime] {k : Type*} [Field k] [CharP k ℓ]

/-- **The irreducible smooth representations of `N(U₀(ℓ))` over an algebraically closed field of
characteristic `ℓ`.** Every irreducible smooth representation of the normaliser `N(U₀(ℓ))` of the
Iwahori subgroup of `GL₂(ℚ_ℓ)` is either the extension of `χ_{m,m}` sending `w_ℓ` to some
`a ∈ kˣ` (`TauCeti.GL2Iwahori.normalizerCharacter`), or the two-dimensional representation
`TauCeti.GL2Iwahori.normalizerRep ℓ k m₁ m₂ a` with `m₁ ≢ m₂` modulo `ℓ - 1`, on which
`-ℓ = w_ℓ²` acts by `a`. No finiteness of the representation is assumed, and no condition is imposed
on the action of the noncompact centre. -/
theorem exists_nonempty_equiv_normalizerCharacter_or_normalizerRep
    [IsAlgClosed k] {V : Type*} [AddCommGroup V] [Module k V]
    {ρ : Representation k (GL2IwahoriNormalizer ℓ) V} [ρ.IsSmooth] (hρ : ρ.IsIrreducible) :
    (∃ m : ℤ, ∃ a : kˣ,
      Nonempty (ρ.Equiv (Representation.ofLinearCharacter (normalizerCharacter ℓ k m a)))) ∨
    ∃ m₁ m₂ : ℤ, ¬m₁ ≡ m₂ [ZMOD (ℓ - 1 : ℕ)] ∧ ∃ a : kˣ,
      Nonempty (ρ.Equiv (Representation.ofGL (normalizerRep ℓ k m₁ m₂ a))) := by
  have := hρ.nontrivial
  set w : GL2IwahoriNormalizer ℓ := ⟨atkinLehner ℓ, atkinLehner_mem_normalizer ℓ⟩
  -- An eigenvector `v` of `U₀(ℓ)`, with eigencharacter `χ_{m₁,m₂}`.
  have : Representation.IsSmooth (ρ.comp ((Subgroup.inclusion Subgroup.le_normalizer).comp
      (mulEquiv ℓ).toMonoidHom)) := Representation.IsSmooth.comp
    continuous_inclusion_comp_mulEquiv
  obtain ⟨m₁, m₂, v, hv0, hv⟩ := Representation.exists_ne_zero_forall_apply_eq_iwahoriCharacter_smul
    (ρ.comp ((Subgroup.inclusion Subgroup.le_normalizer).comp (mulEquiv ℓ).toMonoidHom))
  replace hv (u : GL2Iwahori ℓ) : ρ (Subgroup.inclusion Subgroup.le_normalizer u) v =
      (iwahoriCharacter ℓ k m₁ m₂ ((mulEquiv ℓ).symm u) : k) • v := by
    simpa using hv ((mulEquiv ℓ).symm u)
  -- The central element `w_ℓ² = -ℓ` acts by a scalar `a`, which is nonzero.
  obtain ⟨a, ha⟩ := hρ.exists_forall_apply_eq_smul_of_mem_center_of_span_zpow
    (Submonoid.mem_center_iff.mpr (Subgroup.mem_center_iff.mp (atkinLehner_sq_mem_center ℓ)))
    (Set.toFinite {v, ρ w v})
    (span_iUnion_apply_atkinLehner_sq_zpow_eq_top hρ hv0 hv)
  have ha0 : a ≠ 0 := fun h0 ↦ hv0 <| by
    rw [← ρ.inv_self_apply (w ^ 2) v, ha, h0, zero_smul, map_zero]
  by_cases h : m₁ ≡ m₂ [ZMOD (ℓ - 1 : ℕ)]
  · -- Equal exponents: `U₀(ℓ)` acts by `χ_{m₁,m₁}` on `v` and `w_ℓ v`, and a suitable
    -- combination of them is an eigenvector of `w_ℓ`.
    left
    have hχ₁ : iwahoriCharacter ℓ k m₁ m₂ = iwahoriCharacter ℓ k m₁ m₁ :=
      iwahoriCharacter_eq_of_modEq rfl h.symm
    obtain ⟨x, hx0, β, hβ0, hwx, hux⟩ :=
      exists_apply_atkinLehner_eq_smul h (by simpa using ha) hv0 hv
    refine ⟨m₁, Units.mk0 β hβ0, nonempty_equiv_ofLinearCharacter_of_apply_eq_smul hρ _ hx0
      (fun u ↦ ?_) ?_⟩
    · rw [hux, normalizerCharacter_inclusion, hχ₁]
    · rw [hwx, normalizerCharacter_atkinLehner, Units.val_mk0]
  · -- Distinct exponents: `v` and `w_ℓ v` span a copy of `normalizerRep ℓ k m₁ m₂ a`.
    exact .inr ⟨m₁, m₂, h, Units.mk0 a ha0,
      nonempty_equiv_ofGL_normalizerRep_of_apply_eq_smul hρ h _ hv0 hv (by simpa using ha)⟩

end Representation.IsIrreducible
