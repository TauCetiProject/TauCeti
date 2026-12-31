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
public import TauCeti.RepresentationTheory.BrauerCharacter.GeneralizedDecomposition.Basic
public import TauCeti.RepresentationTheory.BrauerCharacter.Projective.Basic
public import TauCeti.RepresentationTheory.GrothendieckGroup.Cartan.Basic
import TauCeti.Algebra.Module.ProjectiveCover.Multiplicity
import TauCeti.RepresentationTheory.AsModule
import TauCeti.RepresentationTheory.BrauerCharacter.Conj
import TauCeti.RepresentationTheory.BrauerCharacter.Projective.Pairing
import TauCeti.RepresentationTheory.CharacterTable.ColumnOrthogonality
import TauCeti.RepresentationTheory.CharacterTable.Values
import TauCeti.RepresentationTheory.GroupAlgebra.Split.EnoughRootsOfUnity
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.OfModule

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

The proof reads the generalized decomposition numbers off the projective characters `Φ_φ` of
`C_G(u)`, by their duality with the irreducible Brauer characters:
`|C_G(u)| * d^u_{χφ} = ∑ c ∈ C_G(u), Φ_φ c⁻¹ * χ (u * c)`. Column orthogonality for `G` then turns
`∑ χ, χ (u * a) * conj (χ (v * b))` into the number of elements conjugating `u * a` to `v * b`. For
`p`-regular `a` and `b` there are none unless `u` and `v` are conjugate, and for `u = v` they are
the elements of `C_G(u)` that conjugate `a` to `b`.

The field `k` is the residue field of a complete discrete valuation ring of characteristic zero;
this is where projective modules are lifted for the duality relations.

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
  {P : ι → Type*} [∀ i, AddCommGroup (P i)] [∀ i, Module (ResidueField O) (P i)]
  [∀ i, Module (ResidueField O)[centralizer {u}] (P i)]
  [∀ i, IsScalarTower (ResidueField O) (ResidueField O)[centralizer {u}] (P i)]
  [∀ i, FiniteDimensional (ResidueField O) (P i)]
  {f : ∀ i, P i →ₗ[(ResidueField O)[centralizer {u}]] (σ i).asModule}

/-- **The generalized decomposition numbers are inner products with projective characters.** If
`P i` is a projective cover of the simple module of `σ i`, with Brauer character `Φ`, then
`|C_G(u)| * d^u_i = ∑ c ∈ C_G(u), Φ c⁻¹ * χ (u * c)` for every class function `χ` of `G`. -/
theorem natCard_mul_generalizedDecompositionNumber [Fintype (centralizer {u})]
    (hf : ∀ i, IsProjectiveCover (f i)) (χ : ClassFunction L G) (i : ι) :
    Nat.card (centralizer {u}) * generalizedDecompositionNumber p τ hdvd σ h hcomp χ i =
      ∑ c : centralizer {u}, (Representation.ofModule' (k := ResidueField O)
        (G := centralizer {u}) (P i)).brauerCharacter p τ c⁻¹ * χ.val (u * c) := by
  classical
  have := Module.Finite.finite_basis (brauerCharacterBasis p τ hdvd σ h hcomp)
  let := Fintype.ofFinite ι
  have hsimple (j : ι) : IsSimpleModule (ResidueField O)[centralizer {u}] (σ j).asModule :=
    (Representation.irreducible_iff_isSimpleModule_asModule _).1 inferInstance
  have hσ (j : ι) : (Representation.ofModule' (k := ResidueField O) (G := centralizer {u})
      (σ j).asModule).brauerCharacter p τ = (σ j).brauerCharacter p τ :=
    (Representation.equivOfAsModuleLinearEquiv
      (Representation.ofModule'AsModuleEquiv (σ j).asModule)).brauerCharacter_eq p τ
  have hpair := Representation.sum_brauerCharacter_inv_mul_brauerCharacter_eq_ite p τ hdvd P
    (fun j ↦ (σ j).asModule) f hf (fun j j' ⟨e⟩ ↦ by_contra fun hj ↦
      (h hj).elim (Representation.equivOfAsModuleLinearEquiv e)) i
  have hterm (c : centralizer {u}) : (Representation.ofModule' (k := ResidueField O)
      (G := centralizer {u}) (P i)).brauerCharacter p τ c⁻¹ * χ.val (u * c) =
      ∑ j, generalizedDecompositionNumber p τ hdvd σ h hcomp χ j *
        ((Representation.ofModule' (k := ResidueField O) (G := centralizer {u})
          (P i)).brauerCharacter p τ c⁻¹ * (σ j).brauerCharacter p τ c) := by
    by_cases hc : p.Coprime (orderOf c)
    · rw [apply_mul_eq_sum_generalizedDecompositionNumber_mul p τ hdvd σ h hcomp χ hc,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ mul_left_comm _ _ _
    · simp [Representation.brauerCharacter_of_not_coprime p τ _
        (show ¬p.Coprime (orderOf c⁻¹) by rwa [orderOf_inv])]
  simp only [hterm]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, ← hσ, hpair]
  simp [mul_comm]

end Pairing

/-! ### The orthogonality relations -/

section Orthogonality

variable (τ : rootsOfUnity m (ResidueField O) ≃* rootsOfUnity m ℂ)
  {κ : Type*} [Fintype κ] {M : κ → Type*} [∀ c, AddCommGroup (M c)] [∀ c, Module ℂ (M c)]
  (ρ : ∀ c, Representation ℂ G (M c)) [∀ c, (ρ c).IsIrreducible]
  (hρ : Pairwise fun c d ↦ IsEmpty ((ρ c).Equiv (ρ d)))
  (hcard : Nat.card κ = Nat.card (ConjClasses G))

omit [Finite G] in
/-- The number of elements conjugating `u * a` to `u * b` in `G`, for `p`-regular `a` and `b` in
`C_G(u)`, is the number of elements conjugating `a` to `b` in `C_G(u)`. -/
private theorem natCard_conj_mul_eq {u : G} {n : ℕ} (hu : orderOf u = p ^ n)
    {a b : centralizer {u}} (ha : p.Coprime (orderOf a)) (hb : p.Coprime (orderOf b)) :
    Nat.card {x : G // x * (u * a) * x⁻¹ = u * b} =
      Nat.card {c : centralizer {u} // c * a * c⁻¹ = b} := by
  have hcomm (c : centralizer {u}) : u * (c : G) = c * u :=
    (mem_centralizer_singleton_iff.1 c.property).eq.symm
  have hiff (x : G) : x * (u * a) * x⁻¹ = u * b ↔
      ∃ hx : x ∈ centralizer {u}, (⟨x, hx⟩ : centralizer {u}) * a * ⟨x, hx⟩⁻¹ = b := by
    rw [hcomm, hcomm, conj_mul_eq_mul_iff_of_mem_centralizer Fact.out hu a.property
      (by rw [Subgroup.orderOf_coe]; exact ha.symm) b.property
      (by rw [Subgroup.orderOf_coe]; exact hb.symm), ← exists_prop]
    simp [Subtype.ext_iff]
  rw [Nat.card_congr (Equiv.subtypeEquivRight hiff)]
  exact Nat.card_congr
    ⟨fun x ↦ ⟨⟨x, x.property.fst⟩, x.property.snd⟩, fun c ↦ ⟨c.val, c.val.property, c.property⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Summing a class function against the number of conjugators from a fixed element `a`. -/
private theorem sum_mul_natCard_conj {C : Type*} [Group C] [Fintype C] {R : Type*} [CommSemiring R]
    {F : C → R} (hF : F ∈ ClassFunction R C) (a : C) :
    ∑ b, F b * Nat.card {c : C // c * a * c⁻¹ = b} = Nat.card C * F a := by
  classical
  have hcount (b : C) : F b * Nat.card {c : C // c * a * c⁻¹ = b} =
      ∑ c : C, if c * a * c⁻¹ = b then F b else 0 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.sum_filter, Finset.sum_const,
      nsmul_eq_mul, mul_comm]
  simp only [hcount]
  rw [Finset.sum_comm]
  simp [ClassFunction.mem_iff.1 hF, Nat.card_eq_fintype_card]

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
  {P : ι → Type*} [∀ i, AddCommGroup (P i)] [∀ i, Module (ResidueField O) (P i)]
  [∀ i, Module (ResidueField O)[centralizer {u}] (P i)]
  [∀ i, IsScalarTower (ResidueField O) (ResidueField O)[centralizer {u}] (P i)]
  [∀ i, FiniteDimensional (ResidueField O) (P i)]
  [∀ i, IsNoetherian (ResidueField O)[centralizer {u}] (P i)]
  [∀ i, IsArtinian (ResidueField O)[centralizer {u}] (P i)]
  {f : ∀ i, P i →ₗ[(ResidueField O)[centralizer {u}]] (σ i).asModule}

include hρ hcard in
/-- **Orthogonality of the generalized decomposition numbers at one element.** Let `ρ` be a complete
family of irreducible complex representations of `G`, with characters `χ c`, let `u ∈ G` have
`p`-power order, and let `P i` be projective covers of the simple `k[C_G(u)]`-modules `σ i`. Then
`∑ c, d^u_{c i} * conj d^u_{c j}` is the Cartan invariant of `k[C_G(u)]` at `(i, j)`: the
multiplicity of `σ i` in `P j`. -/
theorem sum_generalizedDecompositionNumber_mul_conj_eq_jordanHolderMultiplicity {n : ℕ}
    (hu : orderOf u = p ^ n) (hf : ∀ i, IsProjectiveCover (f i)) (i j : ι) :
    ∑ c, generalizedDecompositionNumber p τ hdvd σ h hcomp (ClassFunction.ofCharacter (ρ c)) i *
        (starRingEnd ℂ)
          (generalizedDecompositionNumber p τ hdvd σ h hcomp (ClassFunction.ofCharacter (ρ c)) j) =
      jordanHolderMultiplicity (ResidueField O)[centralizer {u}] (P j) (σ i).asModule := by
  let := Fintype.ofFinite (centralizer {u})
  let Φ (i : ι) := (Representation.ofModule' (k := ResidueField O) (G := centralizer {u})
    (P i)).brauerCharacter p τ
  have hsimple (j : ι) : IsSimpleModule (ResidueField O)[centralizer {u}] (σ j).asModule :=
    (Representation.irreducible_iff_isSimpleModule_asModule _).1 inferInstance
  have hzero (i : ι) {c : centralizer {u}} (hc : ¬p.Coprime (orderOf c)) : Φ i c = 0 :=
    Representation.brauerCharacter_of_not_coprime p τ _ hc
  have hconj (i : ι) (b : centralizer {u}) : (starRingEnd ℂ) (Φ i b⁻¹) = Φ i b := by
    rw [Representation.conj_brauerCharacter, inv_inv]
  have hN : (Nat.card (centralizer {u}) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  refine mul_left_cancel₀ (mul_ne_zero hN hN) ?_
  have hd (i : ι) (c : κ) : Nat.card (centralizer {u}) * generalizedDecompositionNumber p τ hdvd σ h
      hcomp (ClassFunction.ofCharacter (ρ c)) i =
        ∑ a : centralizer {u}, Φ i a⁻¹ * (ρ c).character (u * a) := by
    simpa only [ClassFunction.ofCharacter_apply] using
      natCard_mul_generalizedDecompositionNumber p τ hdvd σ h hcomp hf
        (ClassFunction.ofCharacter (ρ c)) i
  rw [natCard_mul_natCard_mul_sum ρ hρ hcard (hconj j) (hd i) (hd j)]
  -- Only `p`-regular elements contribute, and for them the conjugators lie in the centralizer.
  have hterm (a b : centralizer {u}) :
      Φ i a⁻¹ * Φ j b * Nat.card {x : G // x * (u * (a : G)) * x⁻¹ = u * (b : G)} =
        Φ i a⁻¹ * (Φ j b * Nat.card {c : centralizer {u} // c * a * c⁻¹ = b}) := by
    by_cases ha : p.Coprime (orderOf a)
    · by_cases hb : p.Coprime (orderOf b)
      · rw [natCard_conj_mul_eq p hu ha hb, mul_assoc]
      · simp [hzero j hb]
    · simp [hzero i (c := a⁻¹) (by rwa [orderOf_inv])]
  have hsum (a : centralizer {u}) :
      ∑ b, Φ i a⁻¹ * (Φ j b * Nat.card {c : centralizer {u} // c * a * c⁻¹ = b}) =
        Nat.card (centralizer {u}) * (Φ i a⁻¹ * Φ j a) := by
    rw [← Finset.mul_sum, sum_mul_natCard_conj
      (Representation.brauerCharacter_mem_classFunction p τ _), mul_left_comm]
  simp only [hterm, hsum, ← Finset.mul_sum]
  have := (hf i).projective
  rw [Representation.sum_brauerCharacter_ofModule'_inv_mul_brauerCharacter_eq_card_mul_finrank p τ
    hdvd, (hf i).finrank_linearMap_eq_jordanHolderMultiplicity
      (finrank_end_eq_one_of_charP_of_hasEnoughRootsOfUnity p hdvd _), mul_assoc]

end Same

end Orthogonality

section Cartan

open CategoryTheory

variable {G : Type u} [Group G] [Finite G]
  (τ : rootsOfUnity m (ResidueField O) ≃* rootsOfUnity m ℂ) {κ : Type*} [Fintype κ] {M : κ → Type*}
  [∀ c, AddCommGroup (M c)] [∀ c, Module ℂ (M c)] (ρ : ∀ c, Representation ℂ G (M c))
  [∀ c, (ρ c).IsIrreducible] (hρ : Pairwise fun c d ↦ IsEmpty ((ρ c).Equiv (ρ d)))
  (hcard : Nat.card κ = Nat.card (ConjClasses G)) {u : G}
  (hdvd : ∀ c : centralizer {u}, p.Coprime (orderOf c) → orderOf c ∣ m)
  [IsArtinianRing (ResidueField O)[centralizer {u}]] {ι : Type w} [Fintype ι]
  (P : ι → (finiteProjectiveModules (ResidueField O)[centralizer {u}]).FullSubcategory)
  (S : ι → FGModuleCat.{u} (ResidueField O)[centralizer {u}])
  [∀ i, IsSimpleModule (ResidueField O)[centralizer {u}] (S i)]
  [∀ i, Module (ResidueField O) (P i).obj] [∀ i, Module (ResidueField O) (S i).obj]
  [∀ i, IsScalarTower (ResidueField O) (ResidueField O)[centralizer {u}] (P i).obj]
  [∀ i, IsScalarTower (ResidueField O) (ResidueField O)[centralizer {u}] (S i).obj]
  [∀ i, FiniteDimensional (ResidueField O) (P i).obj]
  [∀ i, FiniteDimensional (ResidueField O) (S i).obj]
  (hind : ∀ i, IsIndecomposableModule (ResidueField O)[centralizer {u}] (P i).obj)
  (hPnoniso : Pairwise fun i j ↦
    IsEmpty (↥(P i).obj ≃ₗ[(ResidueField O)[centralizer {u}]] ↥(P j).obj))
  (hPexhaustive : IsExhaustiveIndecomposableProjectiveFamily P)
  (hSnoniso : Pairwise fun i j ↦
    IsEmpty ((S i : Type u) ≃ₗ[(ResidueField O)[centralizer {u}]] S j))
  (hSexhaustive : IsExhaustiveSimpleFamily S)

include hρ hcard in
/-- **Orthogonality of the generalized decomposition numbers at one element, by the Cartan matrix.**
Let `P i` be the projective covers of the simple `k[C_G(u)]`-modules `S i`, for `u` of `p`-power
order, and take the generalized decomposition numbers at `u` with respect to the Brauer characters
of the `S i`. Then `∑ c, d^u_{c i} * conj d^u_{c j}`, over the irreducible complex characters of
`G`, is the entry at `(i, j)` of the Cartan matrix of `k[C_G(u)]`. -/
theorem sum_generalizedDecompositionNumber_mul_conj_eq_cartanMatrix {n : ℕ}
    (hu : orderOf u = p ^ n)
    {f : ∀ i, (P i).obj →ₗ[(ResidueField O)[centralizer {u}]] (S i).obj}
    (hf : ∀ i, IsProjectiveCover (f i)) (i j : ι) :
    ∑ c, generalizedDecompositionNumber p τ hdvd
          (fun i ↦ Representation.ofModule' (k := ResidueField O) (S i).obj)
          (pairwise_isEmpty_equiv_ofModule' hSnoniso) hSexhaustive.exists_equiv_ofModule'
          (ClassFunction.ofCharacter (ρ c)) i *
        (starRingEnd ℂ) (generalizedDecompositionNumber p τ hdvd
          (fun i ↦ Representation.ofModule' (k := ResidueField O) (S i).obj)
          (pairwise_isEmpty_equiv_ofModule' hSnoniso) hSexhaustive.exists_equiv_ofModule'
          (ClassFunction.ofCharacter (ρ c)) j) =
      cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive i j := by
  have (i : ι) : Module.Finite (ResidueField O)[centralizer {u}] (P i).obj :=
    .of_restrictScalars_finite (ResidueField O) _ _
  rw [sum_generalizedDecompositionNumber_mul_conj_eq_jordanHolderMultiplicity p τ ρ hρ hcard hdvd
    _ _ _ hu (fun i ↦ (hf i).comp (Representation.ofModule'AsModuleEquiv (S i).obj).symm.surjective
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
