/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import TauCeti.Algebra.Module.ProjectiveCover.Basic
public import TauCeti.Algebra.MonoidAlgebra.TotalQuotient
public import TauCeti.RepresentationTheory.BrauerCharacter.GeneralizedDecomposition.Basic
public import TauCeti.RepresentationTheory.GrothendieckGroup.Cartan.Basic
public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.SimpleBasis
public import TauCeti.RepresentationTheory.OfModule
import TauCeti.Algebra.Module.ProjectiveCover.Multiplicity
import TauCeti.Algebra.Module.ProjectiveCover.Semiperfect
import TauCeti.RepresentationTheory.AsModule
import TauCeti.RepresentationTheory.BrauerCharacter.Conj
import TauCeti.RepresentationTheory.BrauerCharacter.Projective.Pairing
import TauCeti.RepresentationTheory.CharacterTable.Completeness
import TauCeti.RepresentationTheory.CharacterTable.Values
import TauCeti.RepresentationTheory.GroupAlgebra.Split.EnoughRootsOfUnity
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RingTheory.Jacobson.Semiperfect

/-!
# Orthogonality of the generalized decomposition numbers

Let `G` be a finite group, and let `u` and `v` be elements of `p`-power order. Write `d^u_{χφ}` for
the generalized decomposition numbers of the irreducible complex characters `χ` of `G`
(`TauCeti.generalizedDecompositionNumber`), where `φ` runs over the irreducible Brauer characters of
`C_G(u)`. Then

* `∑ χ, d^u_{χφ} * conj d^u_{χψ}` is the Cartan invariant `c^u_{φψ}` of `k[C_G(u)]`, the
  multiplicity of the simple module of `φ` in the projective cover of that of `ψ`;
* `∑ χ, d^u_{χφ} * conj d^v_{χψ} = 0` if `u` and `v` are not conjugate.

At `u = v = 1` this is Brauer's `C = Dᵀ D`. The complex conjugation cannot be omitted, because the
generalized decomposition numbers are in general not real.

For `u = v` the proof reads the generalized decomposition numbers off the projective characters
`Φ_φ` of `C_G(u)`, by their duality with the irreducible Brauer characters:
`|C_G(u)| * d^u_{χφ} = ∑ c ∈ C_G(u), Φ_φ c⁻¹ * χ (u * c)`. Column orthogonality for `G` then turns
`∑ χ, χ (u * a) * conj (χ (u * b))` into the number of elements conjugating `u * a` to `u * b`. For
`p`-regular `a` and `b` these are the elements of `C_G(u)` that conjugate `a` to `b`. In the duality
and in this relation, `k` is the residue field of a complete discrete valuation ring of
characteristic zero, over which projective modules are lifted.

The relation for nonconjugate `u` and `v` holds over any field `k` of characteristic `p` with enough
roots of unity, and its proof uses no projective characters. For `p`-regular `a ∈ C_G(u)` and
`b ∈ C_G(v)` the products `u * a` and `v * b` are not conjugate. So by column orthogonality the
class function `∑ χ, conj (χ (u * a)) • χ` vanishes at the products `v * b`, and its generalized
decomposition numbers at `v` are zero. The same argument with the resulting linear combinations of
the `χ` at the products `u * a` gives the relation.

## Main results

* `TauCeti.natCard_mul_generalizedDecompositionNumber`: the generalized decomposition numbers as
  inner products with projective characters.
* `TauCeti.sum_generalizedDecompositionNumber_mul_conj_eq_jordanHolderMultiplicity`,
  `TauCeti.sum_generalizedDecompositionNumber_mul_conj_eq_cartanMatrix`: the orthogonality relation
  for one element `u`, with the Cartan invariant as a multiplicity and as an entry of
  `TauCeti.cartanMatrix`.
* `TauCeti.sum_generalizedDecompositionNumber_mul_conj_eq_zero`: the orthogonality relation for
  nonconjugate elements.

## References

* B. Sambale, *Blocks of Finite Groups and Their Invariants*, Lecture Notes in Mathematics 2127,
  Theorem 1.14, p. 16, for the relations block by block, whose sum over the blocks is given here.
-/

public section

open IsLocalRing Module Subgroup
open scoped MonoidAlgebra

namespace TauCeti

universe u v w

variable {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (maximalIdeal O) O] [CharZero O] {G : Type v} [Group G] [Finite G]
  (p : ℕ) [Fact p.Prime] [CharP (ResidueField O) p] {m : ℕ} [NeZero m]
  [HasEnoughRootsOfUnity (ResidueField O) m]

/-! ### Generalized decomposition numbers and projective characters -/

section Pairing

variable {L : Type*} [Field L] [CharZero L]
  (τ : rootsOfUnity m (ResidueField O) ≃* rootsOfUnity m L) {u : G}
  (hdvd : ∀ c : centralizer {u}, p.Coprime (orderOf c) → orderOf c ∣ m)
  {ι : Type*} {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module (ResidueField O) (V i)]
  [∀ i, FiniteDimensional (ResidueField O) (V i)]
  (σ : ∀ i, Representation (ResidueField O) (centralizer {u}) (V i))
  [∀ i, (σ i).IsIrreducible] (h : Pairwise fun i j ↦ IsEmpty ((σ i).Equiv (σ j)))
  (hcomp : ∀ (W : Type (max u v)) [AddCommGroup W] [Module (ResidueField O) W]
    [FiniteDimensional (ResidueField O) W]
    (σ' : Representation (ResidueField O) (centralizer {u}) W), σ'.IsIrreducible →
      ∃ i, Nonempty (σ'.Equiv (σ i)))
  {P : Type*} [AddCommGroup P] [Module (ResidueField O) P]
  [Module (ResidueField O)[centralizer {u}] P]
  [IsScalarTower (ResidueField O) (ResidueField O)[centralizer {u}] P]
  [FiniteDimensional (ResidueField O) P]

/-- **The generalized decomposition numbers are inner products with projective characters.** If
`P` is a projective cover of the simple module of `σ i`, with Brauer character `Φ`, then
`|C_G(u)| * d^u_i = ∑ c ∈ C_G(u), Φ c⁻¹ * χ (u * c)` for every class function `χ` of `G`. -/
theorem natCard_mul_generalizedDecompositionNumber [Fintype (centralizer {u})] {i : ι}
    {f : P →ₗ[(ResidueField O)[centralizer {u}]] (σ i).asModule} (hf : IsProjectiveCover f)
    (χ : ClassFunction L G) :
    Nat.card (centralizer {u}) * generalizedDecompositionNumber p τ hdvd σ h hcomp χ i =
      ∑ c : centralizer {u}, (Representation.ofModule' (k := ResidueField O)
        (G := centralizer {u}) P).brauerCharacter p τ c⁻¹ * χ.val (u * c) := by
  classical
  have := Module.Finite.finite_basis (brauerCharacterBasis p τ hdvd σ h hcomp)
  let := Fintype.ofFinite ι
  let Φ := (Representation.ofModule' (k := ResidueField O) (G := centralizer {u})
    P).brauerCharacter p τ
  have hsimple (j : ι) : IsSimpleModule (ResidueField O)[centralizer {u}] (σ j).asModule :=
    (Representation.irreducible_iff_isSimpleModule_asModule _).1 inferInstance
  have hσ (j : ι) : (Representation.ofModule' (k := ResidueField O) (G := centralizer {u})
      (σ j).asModule).brauerCharacter p τ = (σ j).brauerCharacter p τ :=
    (Representation.equivOfAsModuleLinearEquiv
      (Representation.ofModule'AsModuleEquiv (σ j).asModule)).brauerCharacter_eq p τ
  have hpair (j : ι) : ∑ c, Φ c⁻¹ * (σ j).brauerCharacter p τ c =
      if i = j then (Nat.card (centralizer {u}) : L) else 0 := by
    rw [← hσ]
    split_ifs with hij
    · subst hij
      exact Representation.sum_brauerCharacter_inv_mul_brauerCharacter_eq_card p τ hdvd hf
    · exact Representation.sum_brauerCharacter_inv_mul_brauerCharacter_eq_zero p τ hdvd hf
        ⟨fun e ↦ (h hij).elim (Representation.equivOfAsModuleLinearEquiv e).symm⟩
  have hterm (c : centralizer {u}) : Φ c⁻¹ * χ.val (u * c) =
      ∑ j, generalizedDecompositionNumber p τ hdvd σ h hcomp χ j *
        (Φ c⁻¹ * (σ j).brauerCharacter p τ c) := by
    by_cases hc : p.Coprime (orderOf c)
    · rw [apply_mul_eq_sum_generalizedDecompositionNumber_mul p τ hdvd σ h hcomp χ hc,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ mul_left_comm _ _ _
    · simp [Φ, Representation.brauerCharacter_of_not_coprime p τ _
        (show ¬p.Coprime (orderOf c⁻¹) by rwa [orderOf_inv])]
  rw [Finset.sum_congr rfl fun c _ ↦ hterm c, Finset.sum_comm]
  simp only [← Finset.mul_sum, hpair]
  simp [mul_comm]

end Pairing

/-! ### The orthogonality relations -/

section Orthogonality

variable (τ : rootsOfUnity m (ResidueField O) ≃* rootsOfUnity m ℂ)
  {κ : Type*} [Fintype κ] {M : κ → Type*} [∀ c, AddCommGroup (M c)] [∀ c, Module ℂ (M c)]
  (ρ : ∀ c, Representation ℂ G (M c)) [∀ c, (ρ c).IsIrreducible]
  (hρ : Pairwise fun c d ↦ IsEmpty ((ρ c).Equiv (ρ d)))
  (hcard : Nat.card κ = Nat.card (ConjClasses G))

include hρ hcard in
/-- The sum over the irreducible characters of the products of two functions given by pairings with
the values at the products `u * a`, in terms of counts of conjugators. -/
private theorem natCard_mul_natCard_mul_sum {u : G} [Fintype (centralizer {u})] {d d' : κ → ℂ}
    {Φ Ψ : centralizer {u} → ℂ} (hΨ : ∀ b, (starRingEnd ℂ) (Ψ b⁻¹) = Ψ b)
    (hd : ∀ c, Nat.card (centralizer {u}) * d c = ∑ a, Φ a⁻¹ * (ρ c).character (u * a))
    (hd' : ∀ c, Nat.card (centralizer {u}) * d' c = ∑ b, Ψ b⁻¹ * (ρ c).character (u * b)) :
    (Nat.card (centralizer {u}) * Nat.card (centralizer {u}) : ℂ) *
        ∑ c, d c * (starRingEnd ℂ) (d' c) =
      ∑ a, ∑ b, Φ a⁻¹ * Ψ b *
        Nat.card {x : G // x * (u * (a : G)) * x⁻¹ = u * (b : G)} := by
  let : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (Nat.cast_ne_zero.2 Nat.card_pos.ne')
  have (c : κ) : FiniteDimensional ℂ (M c) :=
    Representation.IsIrreducible.finiteDimensional_of_finite_range (ρ := ρ c) inferInstance
      (Set.toFinite _)
  have hconj (c : κ) : Nat.card (centralizer {u}) * (starRingEnd ℂ) (d' c) =
      ∑ b, Ψ b * (ρ c).character (u * b)⁻¹ := by
    have := congrArg (starRingEnd ℂ) (hd' c)
    simpa only [map_mul, map_sum, map_natCast, hΨ, Representation.conj_char] using this
  simp only [← ClassFunction.sum_char_mul_char_inv_eq_natCard ρ hρ hcard]
  calc _ = ∑ c, (Nat.card (centralizer {u}) * d c) *
        (Nat.card (centralizer {u}) * (starRingEnd ℂ) (d' c)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ ↦ by ring
    _ = ∑ c, ∑ a, ∑ b, Φ a⁻¹ * Ψ b *
        ((ρ c).character (u * a) * (ρ c).character (u * b)⁻¹) := by
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [hd, hconj, Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b _ ↦ (Finset.mul_sum _ _ _).symm

section Same

variable {u : G} (hdvd : ∀ c : centralizer {u}, p.Coprime (orderOf c) → orderOf c ∣ m)
  {ι : Type*} {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module (ResidueField O) (V i)]
  [∀ i, FiniteDimensional (ResidueField O) (V i)]
  (σ : ∀ i, Representation (ResidueField O) (centralizer {u}) (V i))
  [∀ i, (σ i).IsIrreducible] (h : Pairwise fun i j ↦ IsEmpty ((σ i).Equiv (σ j)))
  (hcomp : ∀ (W : Type (max u v)) [AddCommGroup W] [Module (ResidueField O) W]
    [FiniteDimensional (ResidueField O) W]
    (σ' : Representation (ResidueField O) (centralizer {u}) W), σ'.IsIrreducible →
      ∃ i, Nonempty (σ'.Equiv (σ i)))

include hρ hcard in
/-- The orthogonality relation at one element, for projective covers `P` and `Q` of the simple
modules `σ i` and `σ j`, with the dimension of `Hom (P, Q)` in place of the Cartan invariant. -/
private theorem sum_generalizedDecompositionNumber_mul_conj_eq_finrank {n : ℕ}
    (hu : orderOf u = p ^ n) {i j : ι} {P Q : Type*} [AddCommGroup P] [Module (ResidueField O) P]
    [Module (ResidueField O)[centralizer {u}] P]
    [IsScalarTower (ResidueField O) (ResidueField O)[centralizer {u}] P]
    [FiniteDimensional (ResidueField O) P] [AddCommGroup Q] [Module (ResidueField O) Q]
    [Module (ResidueField O)[centralizer {u}] Q]
    [IsScalarTower (ResidueField O) (ResidueField O)[centralizer {u}] Q]
    [FiniteDimensional (ResidueField O) Q]
    {f : P →ₗ[(ResidueField O)[centralizer {u}]] (σ i).asModule} (hf : IsProjectiveCover f)
    {f' : Q →ₗ[(ResidueField O)[centralizer {u}]] (σ j).asModule} (hf' : IsProjectiveCover f') :
    ∑ c, generalizedDecompositionNumber p τ hdvd σ h hcomp (ClassFunction.ofCharacter (ρ c)) i *
        (starRingEnd ℂ)
          (generalizedDecompositionNumber p τ hdvd σ h hcomp (ClassFunction.ofCharacter (ρ c)) j) =
      finrank (ResidueField O) (P →ₗ[(ResidueField O)[centralizer {u}]] Q) := by
  let := Fintype.ofFinite (centralizer {u})
  let Φ := (Representation.ofModule' (k := ResidueField O) (G := centralizer {u})
    P).brauerCharacter p τ
  let Ψ := (Representation.ofModule' (k := ResidueField O) (G := centralizer {u})
    Q).brauerCharacter p τ
  have hN : (Nat.card (centralizer {u}) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  refine mul_left_cancel₀ (mul_ne_zero hN hN) ?_
  have hd (c : κ) := natCard_mul_generalizedDecompositionNumber p τ hdvd σ h hcomp hf
    (ClassFunction.ofCharacter (ρ c))
  have hd' (c : κ) := natCard_mul_generalizedDecompositionNumber p τ hdvd σ h hcomp hf'
    (ClassFunction.ofCharacter (ρ c))
  simp only [ClassFunction.ofCharacter_apply] at hd hd'
  rw [natCard_mul_natCard_mul_sum ρ hρ hcard (Φ := Φ) (Ψ := Ψ) (fun b ↦ by simp [Ψ]) hd hd']
  have hcomm (c : centralizer {u}) : u * (c : G) = c * u :=
    (mem_centralizer_singleton_iff.1 c.property).eq.symm
  -- Only `p`-regular elements contribute, and for them the conjugators lie in the centralizer.
  have hterm (a b : centralizer {u}) :
      Φ a⁻¹ * Ψ b * Nat.card {x : G // x * (u * (a : G)) * x⁻¹ = u * (b : G)} =
        Φ a⁻¹ * (Ψ b * Nat.card {c : centralizer {u} // c * a * c⁻¹ = b}) := by
    by_cases ha : p.Coprime (orderOf a)
    · by_cases hb : p.Coprime (orderOf b)
      · rw [hcomm a, hcomm b,
          natCard_conj_mul_eq_natCard_conj Fact.out hu ha.symm hb.symm, mul_assoc]
      · simp [Ψ, Representation.brauerCharacter_of_not_coprime p τ _ hb]
    · simp [Φ, Representation.brauerCharacter_of_not_coprime p τ _
        (show ¬p.Coprime (orderOf a⁻¹) by rwa [orderOf_inv])]
  have hsum (a : centralizer {u}) :
      ∑ b, Φ a⁻¹ * (Ψ b * Nat.card {c : centralizer {u} // c * a * c⁻¹ = b}) =
        Nat.card (centralizer {u}) * (Φ a⁻¹ * Ψ a) := by
    have hcount : ∑ b, Ψ b * Nat.card {c : centralizer {u} // c * a * c⁻¹ = b} =
        Nat.card (centralizer {u}) * Ψ a :=
      ClassFunction.sum_mul_natCard_conj
        ⟨Ψ, Representation.brauerCharacter_mem_classFunction p τ _⟩ a
    rw [← Finset.mul_sum, hcount, mul_left_comm]
  simp only [hterm, hsum, ← Finset.mul_sum]
  have := hf.projective
  rw [Representation.sum_brauerCharacter_ofModule'_inv_mul_brauerCharacter_eq_card_mul_finrank p τ
    hdvd, mul_assoc]

include hρ hcard in
/-- **Orthogonality of the generalized decomposition numbers at one element.** Let `ρ` be a complete
family of irreducible complex representations of `G`, with characters `χ c`, let `u ∈ G` have
`p`-power order, and let `P` be a projective cover of the simple `k[C_G(u)]`-module `σ j`. Then
`∑ c, d^u_{c i} * conj d^u_{c j}` is the Cartan invariant of `k[C_G(u)]` at `(i, j)`: the
multiplicity of `σ i` in `P`. -/
theorem sum_generalizedDecompositionNumber_mul_conj_eq_jordanHolderMultiplicity {n : ℕ}
    (hu : orderOf u = p ^ n) (i : ι) {j : ι} {P : Type*} [AddCommGroup P]
    [Module (ResidueField O)[centralizer {u}] P]
    [Module.Finite (ResidueField O)[centralizer {u}] P]
    {f : P →ₗ[(ResidueField O)[centralizer {u}]] (σ j).asModule} (hf : IsProjectiveCover f) :
    ∑ c, generalizedDecompositionNumber p τ hdvd σ h hcomp (ClassFunction.ofCharacter (ρ c)) i *
        (starRingEnd ℂ)
          (generalizedDecompositionNumber p τ hdvd σ h hcomp (ClassFunction.ofCharacter (ρ c)) j) =
      jordanHolderMultiplicity (ResidueField O)[centralizer {u}] P (σ i).asModule := by
  let : Module (ResidueField O) P :=
    .compHom _ (algebraMap (ResidueField O) (ResidueField O)[centralizer {u}])
  have : IsScalarTower (ResidueField O) (ResidueField O)[centralizer {u}] P :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  have : FiniteDimensional (ResidueField O) P :=
    Module.Finite.trans (ResidueField O)[centralizer {u}] _
  have : IsSimpleModule (ResidueField O)[centralizer {u}] (σ i).asModule :=
    (Representation.irreducible_iff_isSimpleModule_asModule _).1 inferInstance
  -- The pairing formula for `d^u_{c i}` uses a projective cover `P'` of `σ i`, which exists.
  obtain ⟨P', _, _, _, hP'⟩ :=
    exists_isProjectiveCover_of_isSimpleModule_of_isSemiperfectRing
      (R := (ResidueField O)[centralizer {u}]) (σ i).asModule
  have := hP'.finite
  let : Module (ResidueField O) P' :=
    .compHom _ (algebraMap (ResidueField O) (ResidueField O)[centralizer {u}])
  have : IsScalarTower (ResidueField O) (ResidueField O)[centralizer {u}] P' :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  have : FiniteDimensional (ResidueField O) P' :=
    Module.Finite.trans (ResidueField O)[centralizer {u}] _
  rw [sum_generalizedDecompositionNumber_mul_conj_eq_finrank p τ ρ hρ hcard hdvd σ h hcomp hu hP'
    hf, hP'.finrank_linearMap_eq_jordanHolderMultiplicity
      (finrank_end_eq_one_of_charP_of_hasEnoughRootsOfUnity p hdvd _)]

end Same

end Orthogonality

section Cartan

open CategoryTheory

variable (τ : rootsOfUnity m (ResidueField O) ≃* rootsOfUnity m ℂ)
  {κ : Type*} [Fintype κ] {M : κ → Type*} [∀ c, AddCommGroup (M c)] [∀ c, Module ℂ (M c)]
  (ρ : ∀ c, Representation ℂ G (M c))
  [∀ c, (ρ c).IsIrreducible] (hρ : Pairwise fun c d ↦ IsEmpty ((ρ c).Equiv (ρ d)))
  (hcard : Nat.card κ = Nat.card (ConjClasses G)) {u : G}
  (hdvd : ∀ c : centralizer {u}, p.Coprime (orderOf c) → orderOf c ∣ m)
  {ι : Type w} [Fintype ι]
  (P : ι → (finiteProjectiveModules (ResidueField O)[centralizer {u}]).FullSubcategory)
  (S : ι → FGModuleCat.{max u v} (ResidueField O)[centralizer {u}])
  [∀ i, IsSimpleModule (ResidueField O)[centralizer {u}] (S i)]
  [∀ i, Module (ResidueField O) (S i).obj]
  [∀ i, IsScalarTower (ResidueField O) (ResidueField O)[centralizer {u}] (S i).obj]
  [∀ i, FiniteDimensional (ResidueField O) (S i).obj]
  (hind : ∀ i, IsIndecomposableModule (ResidueField O)[centralizer {u}] (P i).obj)
  (hPnoniso : Pairwise fun i j ↦
    IsEmpty (↥(P i).obj ≃ₗ[(ResidueField O)[centralizer {u}]] ↥(P j).obj))
  (hPexhaustive : IsExhaustiveIndecomposableProjectiveFamily P)
  (hSnoniso : Pairwise fun i j ↦
    IsEmpty ((S i : Type (max u v)) ≃ₗ[(ResidueField O)[centralizer {u}]] S j))
  (hSexhaustive : IsExhaustiveSimpleFamily S)

include hρ hcard in
/-- **Orthogonality of the generalized decomposition numbers at one element, by the Cartan matrix.**
Let `(P i)` and `(S i)` be complete families of indecomposable projective and of simple
`k[C_G(u)]`-modules, for `u` of `p`-power order, and let `P j` be a projective cover of `S j`. Take
the generalized decomposition numbers at `u` with respect to the Brauer characters of the `S i`.
Then `∑ c, d^u_{c i} * conj d^u_{c j}`, over the irreducible complex characters of `G`, is the entry
at `(i, j)` of the Cartan matrix of `k[C_G(u)]`. -/
theorem sum_generalizedDecompositionNumber_mul_conj_eq_cartanMatrix {n : ℕ}
    (hu : orderOf u = p ^ n) (i : ι) {j : ι}
    {f : (P j).obj →ₗ[(ResidueField O)[centralizer {u}]] (S j).obj} (hf : IsProjectiveCover f) :
    ∑ c, generalizedDecompositionNumber p τ hdvd
          (fun i ↦ Representation.ofModule' (k := ResidueField O) (S i).obj)
          (Representation.pairwise_isEmpty_equiv_ofModule' hSnoniso)
          hSexhaustive.exists_equiv_ofModule'
          (ClassFunction.ofCharacter (ρ c)) i *
        (starRingEnd ℂ) (generalizedDecompositionNumber p τ hdvd
          (fun i ↦ Representation.ofModule' (k := ResidueField O) (S i).obj)
          (Representation.pairwise_isEmpty_equiv_ofModule' hSnoniso)
          hSexhaustive.exists_equiv_ofModule'
          (ClassFunction.ofCharacter (ρ c)) j) =
      cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive i j := by
  rw [sum_generalizedDecompositionNumber_mul_conj_eq_jordanHolderMultiplicity p τ ρ hρ hcard hdvd
    _ _ _ hu i (hf.comp (Representation.ofModule'AsModuleEquiv (S j).obj).symm.surjective
      (by simp)),
    cartanMatrix_apply, Int.cast_natCast]
  exact congrArg Nat.cast
    (jordanHolderMultiplicity_congr (Representation.ofModule'AsModuleEquiv (S i).obj))

end Cartan

/-! ### Nonconjugate elements -/

section Distinct

variable {k : Type u} [Field k] [CharP k p] [HasEnoughRootsOfUnity k m]
  (τ : rootsOfUnity m k ≃* rootsOfUnity m ℂ)
  {κ : Type*} [Fintype κ] {M : κ → Type*} [∀ c, AddCommGroup (M c)] [∀ c, Module ℂ (M c)]
  (ρ : ∀ c, Representation ℂ G (M c)) [∀ c, (ρ c).IsIrreducible]
  (hρ : Pairwise fun c d ↦ IsEmpty ((ρ c).Equiv (ρ d)))
  (hcard : Nat.card κ = Nat.card (ConjClasses G)) {u v : G}
  (hdvd : ∀ c : centralizer {u}, p.Coprime (orderOf c) → orderOf c ∣ m)
  (hdvd' : ∀ c : centralizer {v}, p.Coprime (orderOf c) → orderOf c ∣ m)
  {ι ι' : Type*} {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  [∀ i, FiniteDimensional k (V i)] (σ : ∀ i, Representation k (centralizer {u}) (V i))
  [∀ i, (σ i).IsIrreducible] (h : Pairwise fun i j ↦ IsEmpty ((σ i).Equiv (σ j)))
  (hcomp : ∀ (W : Type (max u v)) [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (π : Representation k (centralizer {u}) W), π.IsIrreducible → ∃ i, Nonempty (π.Equiv (σ i)))
  {V' : ι' → Type*} [∀ i, AddCommGroup (V' i)] [∀ i, Module k (V' i)]
  [∀ i, FiniteDimensional k (V' i)] (σ' : ∀ i, Representation k (centralizer {v}) (V' i))
  [∀ i, (σ' i).IsIrreducible] (h' : Pairwise fun i j ↦ IsEmpty ((σ' i).Equiv (σ' j)))
  (hcomp' : ∀ (W : Type (max u v)) [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (π : Representation k (centralizer {v}) W), π.IsIrreducible → ∃ i, Nonempty (π.Equiv (σ' i)))

include hρ hcard in
/-- **Orthogonality of the generalized decomposition numbers at nonconjugate elements.** Let `ρ` be
a complete family of irreducible complex representations of `G`, with characters `χ c`, and let `u`
and `v` be elements of `p`-power order that are not conjugate in `G`. Then
`∑ c, d^u_{c i} * conj d^v_{c j} = 0` for all `i` and `j`. -/
theorem sum_generalizedDecompositionNumber_mul_conj_eq_zero {n n' : ℕ} (hu : orderOf u = p ^ n)
    (hv : orderOf v = p ^ n') (huv : ¬IsConj u v) (i : ι) (j : ι') :
    ∑ c, generalizedDecompositionNumber p τ hdvd σ h hcomp (ClassFunction.ofCharacter (ρ c)) i *
        (starRingEnd ℂ) (generalizedDecompositionNumber p τ hdvd' σ' h' hcomp'
          (ClassFunction.ofCharacter (ρ c)) j) = 0 := by
  let : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (Nat.cast_ne_zero.2 Nat.card_pos.ne')
  have (c : κ) : FiniteDimensional ℂ (M c) :=
    Representation.IsIrreducible.finiteDimensional_of_finite_range (ρ := ρ c) inferInstance
      (Set.toFinite _)
  let d (c : κ) := generalizedDecompositionNumber p τ hdvd' σ' h' hcomp'
    (ClassFunction.ofCharacter (ρ c)) j
  -- The products of `u` and `v` with `p`-regular elements of their centralizers are not conjugate.
  have hpPart {w : G} {l : ℕ} (hw : orderOf w = p ^ l) {a : centralizer {w}}
      (ha : p.Coprime (orderOf a)) : pPart p (w * a) = w := by
    rw [← (mem_centralizer_singleton_iff.1 a.property).eq]
    exact pPart_mul_of_mem_centralizer Fact.out hw a.property
      (by rw [Subgroup.orderOf_coe]; exact ha.symm)
  have hne {a : centralizer {u}} (ha : p.Coprime (orderOf a)) {b : centralizer {v}}
      (hb : p.Coprime (orderOf b)) : ¬IsConj (v * (b : G)) (u * (a : G)) := fun hab ↦ by
    obtain ⟨x, hx⟩ := isConj_iff.1 hab
    refine huv (isConj_iff.2 ⟨x, ?_⟩).symm
    rw [← hpPart hu ha, ← hx, pPart_conj, hpPart hv hb]
  -- So the column of the character table at `u * a` is orthogonal to the numbers `d` at `v`.
  have hcol {a : centralizer {u}} (ha : p.Coprime (orderOf a)) :
      ∑ c, (ρ c).character (u * a)⁻¹ * d c = 0 := by
    have hzero := generalizedDecompositionNumber_eq_zero p τ hdvd' σ' h' hcomp'
      (χ := ∑ c, (ρ c).character (u * a)⁻¹ • ClassFunction.ofCharacter (ρ c)) fun b hb ↦ by
        have := ClassFunction.sum_char_mul_char_inv ρ hρ hcard (v * b) (u * a)
        rw [ite_eq_right (hne ha hb)] at this
        simpa [mul_comm] using this
    simpa [d] using DFunLike.congr_fun hzero j
  have hzero := generalizedDecompositionNumber_eq_zero p τ hdvd σ h hcomp
    (χ := ∑ c, (starRingEnd ℂ) (d c) • ClassFunction.ofCharacter (ρ c)) fun a ha ↦ by
      have := congrArg (starRingEnd ℂ) (hcol ha)
      simp only [map_sum, map_mul, map_zero, Representation.conj_char, inv_inv] at this
      simpa [mul_comm] using this
  simpa [d, mul_comm] using DFunLike.congr_fun hzero i

end Distinct

end TauCeti
