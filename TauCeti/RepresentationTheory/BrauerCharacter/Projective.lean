/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.BrauerCharacter.Basic
public import TauCeti.RepresentationTheory.GrothendieckGroup.CartanMatrix
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.RepresentationTheory.Intertwining
import TauCeti.RepresentationTheory.OfModule
import TauCeti.RepresentationTheory.Subrepresentation
import TauCeti.RingTheory.CompositionSeries.Additivity

/-!
# Projective characters

Let `k` be an algebraically closed field of characteristic `p`, `G` a finite group, and `τ` an
identification of the prime-to-`p` roots of unity of `k` with those of a field `L` of
characteristic zero. The **projective character** of a projective `k[G]`-module is its Brauer
character: for the projective cover `P_φ` of a simple module `S_φ` this is the function `Φ_φ`
of Webb's §9.5 and §10.2 — under the admissibility condition of
`ModularCharactersAndBlocks` §2.1, that the order of every `p`-regular element divides `m`.
Under that condition the ordinary character of a lift of `P_φ` to a `p`-modular system agrees
with the Brauer character of `P_φ` on the `p`-regular elements
(`Representation.brauerCharacter_baseChange_eq_character`) and both vanish off them
(`TauCeti.projectiveCharacter_eq_sum_rootsOfUnity` records the no-truncation content of the
condition). For inadmissible `m` the same formula still defines a function, but eigenvalues
outside the `m`-th roots of unity are truncated by the lift along `τ`, and the identification
with ordinary characters of lifts can fail.

The main result is the expansion of a Brauer character in the irreducible Brauer characters by
Jordan–Hölder multiplicities: for every finite-dimensional representation `ρ`,

`ρ.brauerCharacter p τ = ∑ i, [ρ : S i] • (σ i).brauerCharacter p τ`,

the character-theoretic form of the equality of classes `[ρ] = ∑ i, [ρ : S i] [S i]` in
`G₀(k[G])`. Applied to a projective cover it gives `Φ_φ = ∑_ψ C_{ψφ} φ_ψ`, the expansion of the
projective characters in the irreducible Brauer characters by the entries of the Cartan matrix.
This is the `p`-regular shadow of the identity `Φ_φ = ∑_χ d_{χφ} χ` over a `p`-modular system:
restricting it to the `p`-regular elements and expanding each ordinary character there gives the
Cartan entries `∑_χ d_{χφ} d_{χψ} = (Dᵀ D)_{ψφ}`.

## Main definitions

* `TauCeti.projectiveCharacter`: the projective character `Φ` of a finite projective
  `k[G]`-module, as a function `G → L`.

## Main results

* `Representation.brauerCharacter_eq_sum_jordanHolderMultiplicity`: the expansion of a Brauer
  character in the irreducible Brauer characters by Jordan–Hölder multiplicities.
* `TauCeti.projectiveCharacter_eq_sum_cartanMatrix_mul`: the expansion `Φ j = ∑ i, C i j • φ i`
  of a projective character in the irreducible Brauer characters.
* `TauCeti.projectiveCharacter_of_not_coprime`: a projective character vanishes at the
  `p`-singular elements.

## References

* P. Webb, *A Course in Finite Group Representation Theory*, Cambridge Studies in Advanced
  Mathematics 161, Cambridge University Press, 2016, §9.5, pp. 157–160, and §10.2, pp. 174–178.
* J. M. Martínez, *Modular representation theory of finite groups*, course notes, Firenze 2024,
  Lecture 1, Proposition 1.12, p. 5.
-/

public section

open MonoidAlgebra Module

namespace Representation

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V]
variable {W : Type*} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
  {ρ : Representation k G V} {σ : Representation k G W}

/-- An equivalence of representations assembles into a linear equivalence of the underlying
group-algebra modules. -/
noncomputable def Equiv.toAsModuleEquiv (φ : ρ.Equiv σ) :
    ρ.asModule ≃ₗ[MonoidAlgebra k G] σ.asModule :=
  LinearEquiv.ofBijective
    (Representation.IntertwiningMap.equivLinearMapAsModule ρ σ φ.toIntertwiningMap)
    ⟨fun _x _y h ↦ φ.toLinearEquiv.injective h,
     fun y ↦ ⟨ρ.asModuleEquiv.symm (φ.toLinearEquiv.symm (σ.asModuleEquiv y)),
        φ.toLinearEquiv.apply_symm_apply _⟩⟩

/-- A linear equivalence of the underlying group-algebra modules of two representations
assembles into an equivalence of the representations. -/
noncomputable def Equiv.ofAsModuleEquiv
    (e : ρ.asModule ≃ₗ[MonoidAlgebra k G] σ.asModule) : ρ.Equiv σ :=
  Equiv.mk (ρ.asModuleEquiv.symm.trans ((e.restrictScalars k).trans σ.asModuleEquiv)) (fun g ↦ by
    ext v
    have h := e.map_smul (MonoidAlgebra.single g (1 : k)) (ρ.asModuleEquiv.symm v)
    rw [Representation.single_smul, Representation.single_smul, one_smul, one_smul] at h
    exact h)

end Representation

namespace Subrepresentation

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V] {ρ : Representation k G V} (σ : Subrepresentation ρ)

/-- The quotient projection, as an intertwining map from a representation onto its
quotient by a subrepresentation. -/
def quotientMkIntertwiningMap : Representation.IntertwiningMap ρ σ.quotient :=
  LinearMap.intertwiningMap_of_isIntertwiningMap ρ σ.quotient (Submodule.mkQ σ.toSubmodule)
    (fun g v ↦ (Subrepresentation.quotient_apply_mk σ g v).symm)

omit [FiniteDimensional k V] in
/-- The quotient intertwining map sends an element to its class in the quotient. -/
@[simp]
theorem quotientMkIntertwiningMap_apply (v : V) :
    σ.quotientMkIntertwiningMap v = Submodule.Quotient.mk v := by
  simp [quotientMkIntertwiningMap, LinearMap.toIntertwiningMap, Submodule.mkQ]

end Subrepresentation

namespace Representation

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V] {ρ : Representation k G V} (σ : Subrepresentation ρ)
  [IsNoetherian (MonoidAlgebra k G) ρ.asModule]
  [IsArtinian (MonoidAlgebra k G) ρ.asModule]
  {S : Type*} [AddCommGroup S] [Module (MonoidAlgebra k G) S]

/-- The Jordan–Hölder multiplicity of the module carried by a subrepresentation is the
multiplicity of the associated submodule. -/
theorem Subrepresentation.jordanHolderMultiplicity_toRepresentation :
    TauCeti.jordanHolderMultiplicity (MonoidAlgebra k G) σ.toRepresentation.asModule S =
      TauCeti.jordanHolderMultiplicity (MonoidAlgebra k G) σ.asSubmodule S :=
  TauCeti.jordanHolderMultiplicity_eq_of_linearEquiv σ.asModuleEquivAsSubmodule S

/-- The Jordan–Hölder multiplicity of `ρ.asModule` is the sum of the multiplicities of the
module carried by a subrepresentation and of the module carried by the quotient
representation. -/
theorem Subrepresentation.jordanHolderMultiplicity_eq_add_toRepresentation_quotient :
    TauCeti.jordanHolderMultiplicity (MonoidAlgebra k G) ρ.asModule S =
      TauCeti.jordanHolderMultiplicity (MonoidAlgebra k G) σ.toRepresentation.asModule S +
        TauCeti.jordanHolderMultiplicity (MonoidAlgebra k G) σ.quotient.asModule S := by
  have hker : LinearMap.ker (Representation.IntertwiningMap.equivLinearMapAsModule ρ
      σ.quotient σ.quotientMkIntertwiningMap) = σ.asSubmodule := by
    ext x
    -- The transported quotient projection sends `x` to its class in `V ⧸ σ.toSubmodule`,
    -- by the definition of the intertwining-map transport; restate the goal in that form.
    change (Submodule.Quotient.mk (x : V) : V ⧸ σ.toSubmodule) = 0 ↔ x ∈ σ.asSubmodule
    exact Submodule.Quotient.mk_eq_zero σ.toSubmodule
  have hsurj : Function.Surjective (Representation.IntertwiningMap.equivLinearMapAsModule ρ
      σ.quotient σ.quotientMkIntertwiningMap) := by
    intro y
    induction y using Submodule.Quotient.induction_on with
    | H v =>
      exact ⟨v, rfl⟩
  have hex := TauCeti.jordanHolderMultiplicity_eq_add_of_exact
    (Submodule.subtype σ.asSubmodule)
    (Representation.IntertwiningMap.equivLinearMapAsModule ρ σ.quotient
      σ.quotientMkIntertwiningMap)
    (Submodule.injective_subtype σ.asSubmodule) hsurj
    (LinearMap.exact_iff.mpr (by rw [hker, Submodule.range_subtype]))
    (S := S)
  rwa [← Subrepresentation.jordanHolderMultiplicity_toRepresentation σ] at hex

omit [IsNoetherian (MonoidAlgebra k G) ρ.asModule] [IsArtinian (MonoidAlgebra k G) ρ.asModule] in
/-- If the submodule carried by a subrepresentation is nonzero, the underlying space of the
subrepresentation has positive finite rank. -/
theorem Subrepresentation.finrank_toSubmodule_pos
    (hbot : (⊥ : Submodule (MonoidAlgebra k G) ρ.asModule) < σ.asSubmodule) :
    0 < Module.finrank k σ.toSubmodule := by
  obtain ⟨x, hxU, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (ne_bot_of_gt hbot)
  rw [Nat.pos_iff_ne_zero, Ne, Module.finrank_zero_iff]
  intro hsub
  have hx' : (x : V) ∈ σ.toSubmodule := Subrepresentation.mem_asSubmodule_iff.mp hxU
  exact hx0 (Subtype.ext_iff.mp
    (@Subsingleton.elim _ hsub ⟨(x : V), hx'⟩ 0))

omit [FiniteDimensional k V] [IsNoetherian (MonoidAlgebra k G) ρ.asModule]
  [IsArtinian (MonoidAlgebra k G) ρ.asModule] in
/-- If the submodule carried by a subrepresentation is not the top submodule, neither is
the underlying submodule of the ambient space. -/
theorem Subrepresentation.toSubmodule_lt_top
    (htop : σ.asSubmodule < ⊤) : σ.toSubmodule < ⊤ := by
  refine lt_of_le_of_ne le_top (fun htop' ↦ ?_)
  apply htop.ne
  ext z
  constructor
  · intro _
    exact Submodule.mem_top
  · intro _
    -- Membership in `σ.asSubmodule` is, by its definition, membership of `z` in
    -- `σ.toSubmodule`; restate the goal in that form.
    change (z : V) ∈ σ.toSubmodule
    rw [htop']
    trivial

omit [IsNoetherian (MonoidAlgebra k G) ρ.asModule] [IsArtinian (MonoidAlgebra k G) ρ.asModule] in
/-- The Brauer character of a representation is the sum of the Brauer character of the
representation on a subrepresentation and the Brauer character of the quotient
representation. -/
theorem Subrepresentation.brauerCharacter_eq_toRepresentation_add_quotient
    {L : Type*} [CommRing L] {m : ℕ} [NeZero m] (p : ℕ)
    (τ : rootsOfUnity m k ≃* rootsOfUnity m L) (g : G) :
    ρ.brauerCharacter p τ g =
      σ.toRepresentation.brauerCharacter p τ g + σ.quotient.brauerCharacter p τ g := by
  -- The subrepresentation of `ρ` on `σ.toSubmodule` is `σ.toRepresentation`, and the
  -- quotient of `ρ` by it is `σ.quotient`, by the definitions of the two constructions.
  have h1 : ρ.subrepresentation σ.toSubmodule (fun g' _ hw ↦
      σ.apply_mem_toSubmodule g' hw) = σ.toRepresentation := rfl
  have h2 : ρ.quotient σ.toSubmodule (fun g' _ hw ↦
      σ.apply_mem_toSubmodule g' hw) = σ.quotient := rfl
  rw [← h1, ← h2]
  exact brauerCharacter_eq_subrepresentation_add_quotient p τ ρ _ _ g

end Representation

namespace Representation

universe u_1 u_2

section Expansion

variable {k L : Type*} [Field k] [CommRing L] {m : ℕ} [NeZero m] {G : Type*} [Group G]
  [Finite G] (p : ℕ) (τ : rootsOfUnity m k ≃* rootsOfUnity m L)
  {V : Type u_1} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  {ρ : Representation k G V} {I : Type*} [Fintype I] {W : I → Type u_2}
  [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)] [∀ i, FiniteDimensional k (W i)]
  {σ : ∀ i, Representation k G (W i)} [∀ i, (σ i).IsIrreducible]

omit [Finite G] [∀ (i : I), (σ i).IsIrreducible] in
/-- The expansion holds when the underlying space is a subsingleton: the Brauer character
vanishes because the representation is zero, and every term of the sum vanishes because
every Jordan–Hölder multiplicity is zero. -/
private theorem brauerCharacter_eq_sum_of_subsingleton [hsubV : Subsingleton V]
    [hsubM : Subsingleton ρ.asModule] (g : G) :
    ρ.brauerCharacter p τ g =
      ∑ i, (TauCeti.jordanHolderMultiplicity (MonoidAlgebra k G) ρ.asModule
        (σ i).asModule : L) * (σ i).brauerCharacter p τ g := by
  have h0 : Module.finrank k V = 0 := Module.finrank_zero_iff.mpr hsubV
  have hρ : ρ g = 0 := by
    ext v
    simp [Subsingleton.elim v 0]
  have hsum0 : (∑ i, (TauCeti.jordanHolderMultiplicity (MonoidAlgebra k G) ρ.asModule
      (σ i).asModule : L) * (σ i).brauerCharacter p τ g) = 0 := by
    simp [TauCeti.jordanHolderMultiplicity_eq_zero_of_subsingleton]
  rw [hsum0]
  by_cases hg : p.Coprime (orderOf g)
  · rw [Representation.brauerCharacter_of_coprime p τ ρ hg, hρ]
    simp [LinearMap.charpoly_zero, h0]
  · exact Representation.brauerCharacter_of_not_coprime p τ ρ hg

omit [Finite G] [∀ (i : I), (σ i).IsIrreducible] in
/-- The expansion holds when `ρ.asModule` is simple: completeness supplies an equivalent
irreducible `σ i₀`, the multiplicity is one at `i₀` and zero elsewhere, and the Brauer
characters of equivalent representations agree. -/
private theorem brauerCharacter_eq_sum_of_isSimpleModule
    (hpair : Pairwise fun i j ↦ IsEmpty ((σ i).Equiv (σ j)))
    (hcomp : ∀ (W' : Type u_1) [AddCommGroup W'] [Module k W'] [FiniteDimensional k W']
      (τ' : Representation k G W'), τ'.IsIrreducible → ∃ i, Nonempty (τ'.Equiv (σ i)))
    [hsimple : IsSimpleModule (MonoidAlgebra k G) ρ.asModule] (g : G) :
    ρ.brauerCharacter p τ g =
      ∑ i, (TauCeti.jordanHolderMultiplicity (MonoidAlgebra k G) ρ.asModule
        (σ i).asModule : L) * (σ i).brauerCharacter p τ g := by
  classical
  obtain ⟨i₀, ⟨φ⟩⟩ := hcomp V ρ
    ((Representation.irreducible_iff_isSimpleModule_asModule ρ).mpr hsimple)
  have hφ : ρ.asModule ≃ₗ[MonoidAlgebra k G] (σ i₀).asModule := φ.toAsModuleEquiv
  have hchar : ρ.brauerCharacter p τ g =
      (σ i₀).brauerCharacter p τ g := congrFun (φ.brauerCharacter_eq p τ) g
  have hmult : ∀ i, TauCeti.jordanHolderMultiplicity (MonoidAlgebra k G) ρ.asModule
      (σ i).asModule = if i = i₀ then 1 else 0 := by
    intro i
    by_cases hi : i = i₀
    · subst hi
      simp only [ite_true]
      exact TauCeti.jordanHolderMultiplicity_eq_one_of_isSimpleModule_of_linearEquiv _ hφ
    · simp only [hi, ite_false]
      exact TauCeti.jordanHolderMultiplicity_eq_zero_of_isEmpty_linearEquiv_of_isSimpleModule
        _ ⟨fun e ↦ (hpair hi).elim
          (Equiv.ofAsModuleEquiv (e.symm.trans hφ))⟩
  rw [hchar, Finset.sum_eq_single i₀]
  · simp [hmult]
  · intro i _ hi
    simp [hmult, hi]
  · simp

omit [Finite G] [FiniteDimensional k V] in
/-- A composition series of `ρ.asModule` does not have length zero when the underlying
space is not a subsingleton. -/
private theorem compositionSeries_length_ne_zero_of_not_subsingleton
    (hsub : ¬ Subsingleton V) (s : CompositionSeries (Submodule (MonoidAlgebra k G) ρ.asModule))
    (hbot : RelSeries.head s = ⊥) (htop : RelSeries.last s = ⊤) : s.length ≠ 0 := by
  intro h
  apply hsub
  have hbot' : s 0 = ⊥ := s.apply_zero.trans hbot
  have htop' : s (Fin.last s.length) = ⊤ := s.apply_last.trans htop
  have h01 : (⊥ : Submodule (MonoidAlgebra k G) ρ.asModule) = ⊤ := by
    rw [← hbot', ← htop']
    congr 1
    ext
    simp [h]
  exact ⟨fun x y ↦ by
    have hx : ρ.asModuleEquiv.symm x ∈ (⊥ : Submodule (MonoidAlgebra k G) ρ.asModule) :=
      h01.symm ▸ Submodule.mem_top
    have hy : ρ.asModuleEquiv.symm y ∈ (⊥ : Submodule (MonoidAlgebra k G) ρ.asModule) :=
      h01.symm ▸ Submodule.mem_top
    rw [Submodule.mem_bot] at hx hy
    have hxy : ρ.asModuleEquiv.symm x = ρ.asModuleEquiv.symm y := by rw [hx, hy]
    exact ρ.asModuleEquiv.symm.injective hxy⟩

omit [Finite G] [FiniteDimensional k V] in
/-- A composition series of `ρ.asModule` does not have length one when `ρ.asModule` is not
simple. -/
private theorem compositionSeries_length_ne_one_of_not_isSimpleModule
    (hsimple : ¬ IsSimpleModule (MonoidAlgebra k G) ρ.asModule)
    (s : CompositionSeries (Submodule (MonoidAlgebra k G) ρ.asModule))
    (hbot : RelSeries.head s = ⊥) (htop : RelSeries.last s = ⊤) : s.length ≠ 1 := by
  intro h
  apply hsimple
  have hbot' : s 0 = ⊥ := s.apply_zero.trans hbot
  have htop' : s (Fin.last s.length) = ⊤ := s.apply_last.trans htop
  have h0 : s (⟨0, by omega⟩ : Fin s.length).castSucc = ⊥ := by
    rw [← hbot']
    exact congrArg s (Fin.ext (by simp))
  have h1 : s (⟨0, by omega⟩ : Fin s.length).succ = ⊤ := by
    rw [← htop']
    exact congrArg s (Fin.ext (by simp [h]))
  obtain ⟨e⟩ := TauCeti.nonempty_linearEquiv_subquotient_of_eq_bot_of_eq_top h0 h1
  exact e.isSimpleModule_iff.mp inferInstance

omit [Finite G] [FiniteDimensional k V] in
/-- The penultimate term of a composition series of `ρ.asModule` of length at least two is
a submodule strictly between `⊥` and `⊤`. -/
private theorem compositionSeries_penultimate
    (s : CompositionSeries (Submodule (MonoidAlgebra k G) ρ.asModule))
    (hbot : RelSeries.head s = ⊥) (htop : RelSeries.last s = ⊤)
    (hlen : s.length ≠ 0) (hlen1 : s.length ≠ 1) :
    ∃ U : Submodule (MonoidAlgebra k G) ρ.asModule, ⊥ < U ∧ U < ⊤ := by
  -- The two index comparisons below are the strict-monotonicity inputs at the endpoints
  -- of the series: `0 < length - 1` and `length - 1 < length` as elements of `Fin (length + 1)`.
  refine ⟨s ⟨s.length - 1, by omega⟩, ?_, ?_⟩
  · have hlt := s.strictMono (show (0 : Fin (s.length + 1)) <
        ⟨s.length - 1, by omega⟩ from by
      simp only [Fin.lt_def, Fin.val_zero]
      omega)
    rwa [RelSeries.apply_zero, hbot] at hlt
  · have hlt := s.strictMono (show (⟨s.length - 1, by omega⟩ : Fin (s.length + 1)) <
        Fin.last s.length from by
      simp only [Fin.lt_def, Fin.val_last]
      omega)
    rwa [RelSeries.apply_last, htop] at hlt

omit [Finite G] [∀ (i : I), (σ i).IsIrreducible] in
/-- The expansion holds in the remaining case of the induction: `ρ.asModule` is neither a
subsingleton nor simple, so a composition series supplies a penultimate term, and the
expansion for `ρ` assembles from the expansions of the subrepresentation on the penultimate
term and of the quotient representation. -/
private theorem brauerCharacter_eq_sum_of_compositionSeries (n : ℕ) (g : G)
    (ih : ∀ {V' : Type u_1} [AddCommGroup V'] [Module k V'] [FiniteDimensional k V']
      {ρ' : Representation k G V'}, Module.finrank k V' ≤ n →
      ρ'.brauerCharacter p τ g =
        ∑ i, (TauCeti.jordanHolderMultiplicity (MonoidAlgebra k G) ρ'.asModule
          (σ i).asModule : L) * (σ i).brauerCharacter p τ g)
    (hfin : Module.finrank k V ≤ n + 1) (hsub : ¬ Subsingleton V)
    (hsimple : ¬ IsSimpleModule (MonoidAlgebra k G) ρ.asModule) :
    ρ.brauerCharacter p τ g =
      ∑ i, (TauCeti.jordanHolderMultiplicity (MonoidAlgebra k G) ρ.asModule
        (σ i).asModule : L) * (σ i).brauerCharacter p τ g := by
  obtain ⟨s, hbot, htop⟩ := exists_compositionSeries_of_isNoetherian_isArtinian
    (MonoidAlgebra k G) ρ.asModule
  have hlen := compositionSeries_length_ne_zero_of_not_subsingleton hsub s hbot htop
  have hlen1 := compositionSeries_length_ne_one_of_not_isSimpleModule hsimple s hbot htop
  obtain ⟨U, hbotlt, hUlt⟩ := compositionSeries_penultimate s hbot htop hlen hlen1
  set σ' : Subrepresentation ρ := Subrepresentation.ofSubmodule' U
  -- The submodule carried by `ofSubmodule' U` is `U` itself: the two membership
  -- predicates agree by the definition of `asSubmodule`.
  have hasSub : σ'.asSubmodule = U := Submodule.ext fun x ↦ Iff.rfl
  have hchar : ρ.brauerCharacter p τ g =
      σ'.toRepresentation.brauerCharacter p τ g +
        σ'.quotient.brauerCharacter p τ g :=
    Subrepresentation.brauerCharacter_eq_toRepresentation_add_quotient (σ := σ') p τ g
  have hsumV := Submodule.finrank_quotient_add_finrank σ'.toSubmodule
  have hbotA : (⊥ : Submodule (MonoidAlgebra k G) ρ.asModule) < σ'.asSubmodule := by
    rw [hasSub]; exact hbotlt
  have htopA : σ'.asSubmodule < ⊤ := by
    rw [hasSub]; exact hUlt
  have hpos_sub : 0 < Module.finrank k σ'.toSubmodule :=
    Subrepresentation.finrank_toSubmodule_pos σ' hbotA
  have hUltσ : σ'.toSubmodule < ⊤ := Subrepresentation.toSubmodule_lt_top σ' htopA
  have hpos_quot : 0 < Module.finrank k (V ⧸ σ'.toSubmodule) := by
    have hlt' : Module.finrank k σ'.toSubmodule < Module.finrank k V := by
      have h2 := Submodule.finrank_lt_finrank_of_lt hUltσ
      rwa [Submodule.topEquiv.finrank_eq] at h2
    omega
  have hfin_sub : Module.finrank k σ'.toRepresentation.asModule ≤ n := by
    have h3 : Module.finrank k σ'.toRepresentation.asModule =
        Module.finrank k σ'.toSubmodule :=
      σ'.toRepresentation.asModuleEquiv.finrank_eq
    omega
  have hfin_quot : Module.finrank k σ'.quotient.asModule ≤ n := by
    have h4 : Module.finrank k σ'.quotient.asModule =
        Module.finrank k (V ⧸ σ'.toSubmodule) :=
      σ'.quotient.asModuleEquiv.finrank_eq
    omega
  have ih1 := ih (ρ' := σ'.toRepresentation) hfin_sub
  have ih2 := ih (ρ' := σ'.quotient) hfin_quot
  have hadd : ∀ i, TauCeti.jordanHolderMultiplicity (MonoidAlgebra k G) ρ.asModule
      (σ i).asModule =
      TauCeti.jordanHolderMultiplicity (MonoidAlgebra k G) σ'.toRepresentation.asModule
        (σ i).asModule +
      TauCeti.jordanHolderMultiplicity (MonoidAlgebra k G) σ'.quotient.asModule
        (σ i).asModule := fun i ↦
    Subrepresentation.jordanHolderMultiplicity_eq_add_toRepresentation_quotient (σ := σ')
  rw [hchar, ih1, ih2, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [hadd i]
  push_cast
  ring

omit [Finite G] [∀ (i : I), (σ i).IsIrreducible] in
/-- Auxiliary form of `brauerCharacter_eq_sum_jordanHolderMultiplicity`: the Brauer character
of any representation whose underlying space has finite rank at most `n`, expanded in the
irreducible Brauer characters by Jordan–Hölder multiplicities. -/
private theorem brauerCharacter_eq_sum_jordanHolderMultiplicity_aux
    (hpair : Pairwise fun i j ↦ IsEmpty ((σ i).Equiv (σ j)))
    (hcomp : ∀ (W' : Type u_1) [AddCommGroup W'] [Module k W'] [FiniteDimensional k W']
      (τ' : Representation k G W'), τ'.IsIrreducible → ∃ i, Nonempty (τ'.Equiv (σ i)))
    (n : ℕ) (hfin : Module.finrank k V ≤ n) (g : G) :
    ρ.brauerCharacter p τ g =
      ∑ i, (TauCeti.jordanHolderMultiplicity (MonoidAlgebra k G) ρ.asModule
        (σ i).asModule : L) * (σ i).brauerCharacter p τ g := by
  classical
  induction n generalizing V ρ with
  | zero =>
    have hsub : Subsingleton V := Module.finrank_zero_iff.mp (Nat.eq_zero_of_le_zero hfin)
    exact brauerCharacter_eq_sum_of_subsingleton p τ (hsubV := hsub) (hsubM := hsub) g
  | succ n ih =>
    by_cases hsub : Subsingleton V
    · exact brauerCharacter_eq_sum_of_subsingleton p τ (hsubV := hsub) (hsubM := hsub) g
    by_cases hsimple : IsSimpleModule (MonoidAlgebra k G) ρ.asModule
    · exact brauerCharacter_eq_sum_of_isSimpleModule p τ hpair hcomp (hsimple := hsimple) g
    · exact brauerCharacter_eq_sum_of_compositionSeries p τ n g ih hfin hsub hsimple

omit [Finite G] [∀ (i : I), (σ i).IsIrreducible] in
/-- **Expansion of a Brauer character in the irreducible Brauer characters.** For every
finite-dimensional representation `ρ`, the Brauer character of `ρ` is the sum over the
irreducible representations `σ i` of the Jordan–Hölder multiplicity of `(σ i).asModule` in
`ρ.asModule`, times the Brauer character of `σ i`. This is the character-theoretic form of the
equality of classes `[ρ] = ∑ i, [ρ : S i] [S i]` in `G₀(k[G])`. -/
theorem brauerCharacter_eq_sum_jordanHolderMultiplicity
    (hpair : Pairwise fun i j ↦ IsEmpty ((σ i).Equiv (σ j)))
    (hcomp : ∀ (W' : Type u_1) [AddCommGroup W'] [Module k W'] [FiniteDimensional k W']
      (τ' : Representation k G W'), τ'.IsIrreducible → ∃ i, Nonempty (τ'.Equiv (σ i)))
    (g : G) :
    ρ.brauerCharacter p τ g =
      ∑ i, (TauCeti.jordanHolderMultiplicity (MonoidAlgebra k G) ρ.asModule
        (σ i).asModule : L) * (σ i).brauerCharacter p τ g :=
  brauerCharacter_eq_sum_jordanHolderMultiplicity_aux p τ hpair hcomp (Module.finrank k V)
    le_rfl g

end Expansion

end Representation

namespace TauCeti

open CategoryTheory

universe u

section ProjectiveCharacter

variable {k : Type u} [Field k] [IsAlgClosed k] {p : ℕ} [Fact p.Prime] [CharP k p]
  {L : Type u} [CommRing L] {m : ℕ} [NeZero m] (τ : rootsOfUnity m k ≃* rootsOfUnity m L)
  {G : Type u} [Group G] [Fintype G] {I : Type u} [Fintype I]
  (P : I → (finiteProjectiveModules (MonoidAlgebra k G)).FullSubcategory)
  (S : I → FGModuleCat.{u} (MonoidAlgebra k G))
  [∀ i, IsSimpleModule (MonoidAlgebra k G) (S i)]
  [IsArtinianRing (MonoidAlgebra k G)]
  [∀ i, Module k ↥(P i).obj] [∀ i, Module k ↥(S i).obj]
  [∀ i, IsScalarTower k (MonoidAlgebra k G) ↥(P i).obj]
  [∀ i, IsScalarTower k (MonoidAlgebra k G) ↥(S i).obj]
  [∀ i, FiniteDimensional k ↥(P i).obj] [∀ i, FiniteDimensional k ↥(S i).obj]

/-- The representation of `G` on a finite projective `k[G]`-module, through the
identification of `k[G]`-modules with representations. -/
noncomputable def projectiveRep (i : I) : _root_.Representation k G ↥(P i).obj :=
  _root_.Representation.ofModule' ↥(P i).obj

/-- The representation of `G` on a simple `k[G]`-module. -/
noncomputable def simpleRep (i : I) : _root_.Representation k G ↥(S i).obj :=
  _root_.Representation.ofModule' ↥(S i).obj

/-- **The projective character `Φ`.** The projective character of the finite projective
`k[G]`-module `P i` is its Brauer character: the function `G → L` recording the eigenvalue
data of the group elements, through the fixed identification `τ` of the prime-to-`p` roots of
unity. For the projective cover of a simple module this is the function `Φ_φ` of Webb's §9.5
and §10.2: under the admissibility condition of §2.1 (the order of every `p`-regular element
divides `m`) it is the restriction to the `p`-regular elements of the ordinary character of
any lift of `P i` to a `p`-modular system; for inadmissible `m` the eigenvalues outside the
`m`-th roots of unity are truncated by the lift along `τ`. -/
noncomputable def projectiveCharacter (i : I) : G → L :=
  (projectiveRep P i).brauerCharacter p τ

omit [IsAlgClosed k] [Fact (Nat.Prime p)] [CharP k p] [Fintype G] [Fintype I]
  [IsArtinianRing (MonoidAlgebra k G)] in
/-- The projective character is the Brauer character of the projective module. -/
theorem projectiveCharacter_def (i : I) :
    projectiveCharacter (p := p) τ P i = (projectiveRep P i).brauerCharacter p τ := by
  simp [projectiveCharacter]

omit [IsAlgClosed k] [Fact (Nat.Prime p)] [CharP k p] [Fintype G] [Fintype I]
  [IsArtinianRing (MonoidAlgebra k G)] in
/-- A projective character vanishes at the `p`-singular elements. -/
theorem projectiveCharacter_of_not_coprime (i : I) {g : G} (hg : ¬ p.Coprime (orderOf g)) :
    projectiveCharacter (p := p) τ P i g = 0 :=
  _root_.Representation.brauerCharacter_of_not_coprime p τ _ hg

omit [IsAlgClosed k] [Fact (Nat.Prime p)] [CharP k p] [Fintype G] [Fintype I]
  [IsArtinianRing (MonoidAlgebra k G)] in
/-- The value of a projective character at the identity is the `k`-dimension of the projective
module. -/
theorem projectiveCharacter_one (i : I) :
    projectiveCharacter (p := p) τ P i 1 = (Module.finrank k ↥(P i).obj : L) :=
  _root_.Representation.brauerCharacter_one p τ _

omit [IsAlgClosed k] [Fact (Nat.Prime p)] [CharP k p] [Fintype G] [Fintype I]
  [IsArtinianRing (MonoidAlgebra k G)] in
/-- **Values are sums of roots of unity.** Under the admissibility condition of §2.1 — the
order of every `p`-regular element divides `m` — and when `k` contains a primitive `m`-th
root of unity, the value of a projective character at a `p`-regular element is a sum of
`m`-th roots of unity of `L`, one for each dimension of the projective module: no eigenvalue
of a `p`-regular element is truncated by the lift along `τ`. It is under this condition that
the projective character agrees with the ordinary character of a lift of the projective
module to a `p`-modular system, through
`Representation.brauerCharacter_baseChange_eq_character`. -/
theorem projectiveCharacter_eq_sum_rootsOfUnity [HasEnoughRootsOfUnity k m]
    (hdvd : ∀ g : G, p.Coprime (orderOf g) → orderOf g ∣ m) (i : I) {g : G}
    (hg : p.Coprime (orderOf g)) :
    ∃ ζ : Fin (Module.finrank k ↥(P i).obj) → rootsOfUnity m L,
      projectiveCharacter (p := p) τ P i g = ∑ j, ((ζ j : Lˣ) : L) :=
  _root_.Representation.exists_brauerCharacter_eq_sum p τ _ hg (hdvd g hg)

omit [IsAlgClosed k] [Fact (Nat.Prime p)] [CharP k p] [Fintype G] in
/-- **Expansion of a projective character in the irreducible Brauer characters.** The projective
character of the projective cover `P j` is the sum over the simple modules `S i` of the Cartan
matrix entry `C i j`, times the irreducible Brauer character of `S i`. This is the `p`-regular
shadow of the identity `Φ j = ∑ χ, d χ j • χ` over a `p`-modular system (under the
admissibility condition of §2.1, as in `TauCeti.projectiveCharacter_eq_sum_rootsOfUnity`):
expanding each ordinary
character `χ` on the `p`-regular elements in the irreducible Brauer characters turns the
decomposition numbers `d χ j` into the Cartan entries `∑ χ, d χ i • d χ j = (Dᵀ D) i j`. -/
theorem projectiveCharacter_eq_sum_cartanMatrix_mul [Finite G]
    (hind : ∀ i, IsIndecomposableModule (MonoidAlgebra k G) (P i).obj)
    (hPnoniso : Pairwise fun i j ↦ IsEmpty (↥(P i).obj ≃ₗ[MonoidAlgebra k G] ↥(P j).obj))
    (hPexhaustive : IsExhaustiveIndecomposableProjectiveFamily P)
    (hSnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[MonoidAlgebra k G] (S j : Type u)))
    (hSexhaustive : IsExhaustiveSimpleFamily S) (j : I) (g : G) :
    projectiveCharacter (p := p) τ P j g =
      ∑ i, (cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive i j : L) *
        (simpleRep S i).brauerCharacter p τ g := by
  have hpair : Pairwise fun i j ↦ IsEmpty ((simpleRep S i).Equiv (simpleRep S j)) := by
    intro i j hij
    exact ⟨fun φ ↦ (hSnoniso hij).elim
      ((TauCeti.Representation.ofModule'AsModuleEquiv ↥(S i).obj).symm.trans
        (φ.toAsModuleEquiv.trans
          (TauCeti.Representation.ofModule'AsModuleEquiv ↥(S j).obj)))⟩
  have hcomp : ∀ (W' : Type u) [AddCommGroup W'] [Module k W'] [FiniteDimensional k W']
      (τ' : _root_.Representation k G W'), τ'.IsIrreducible →
        ∃ i, Nonempty (τ'.Equiv (simpleRep S i)) := by
    intro W' _ _ _ τ' hτ'
    have hsimple : IsSimpleModule (MonoidAlgebra k G) τ'.asModule :=
      (_root_.Representation.irreducible_iff_isSimpleModule_asModule τ').mp hτ'
    obtain ⟨i, ⟨e⟩⟩ := (TauCeti.isExhaustiveSimpleFamily_iff S).mp hSexhaustive
      (@FGModuleCat.of (MonoidAlgebra k G) _ τ'.asModule _ _
        (Module.Finite.of_restrictScalars_finite k (MonoidAlgebra k G) τ'.asModule)) hsimple
    exact ⟨i, ⟨_root_.Representation.Equiv.ofAsModuleEquiv
      (e.trans (TauCeti.Representation.ofModule'AsModuleEquiv ↥(S i).obj).symm)⟩⟩
  have hterm : ∀ i, (TauCeti.jordanHolderMultiplicity (MonoidAlgebra k G)
      (projectiveRep P j).asModule (simpleRep S i).asModule : ℤ) =
      TauCeti.cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive i j := by
    intro i
    rw [TauCeti.cartanMatrix_apply]
    exact_mod_cast (TauCeti.jordanHolderMultiplicity_eq_of_linearEquiv
      (TauCeti.Representation.ofModule'AsModuleEquiv ↥(P j).obj) _).trans
      (TauCeti.jordanHolderMultiplicity_congr (R := MonoidAlgebra k G) (M := ↥(P j).obj)
        (TauCeti.Representation.ofModule'AsModuleEquiv ↥(S i).obj))
  have key := _root_.Representation.brauerCharacter_eq_sum_jordanHolderMultiplicity
    p τ hpair hcomp g (ρ := projectiveRep P j) (σ := simpleRep S)
  -- Unfold `projectiveCharacter` (by `projectiveCharacter_def`) to the Brauer character
  -- of `projectiveRep P j`, the form in which the expansion applies.
  change (projectiveRep P j).brauerCharacter p τ g = _
  rw [key]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  rw [← hterm i]
  push_cast
  rfl

end ProjectiveCharacter

end TauCeti
