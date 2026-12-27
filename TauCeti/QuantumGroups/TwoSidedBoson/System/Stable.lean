/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.TwoSidedBoson.StringFamily
public import TauCeti.QuantumGroups.TwoSidedBoson.System.Basic
import TauCeti.RingTheory.LocalRing.MaximalIdeal.FiniteOrder

/-!
# Stable lattices of a two-sided boson system along one index

Let `S` be a `TauCeti.BosonSystem` and let `A` be a ring that acts on its vector space. The lattice
of degree `β` is called stable (`TauCeti.BosonSystem.IsStable`) if the words in the operators `Fᵢ`
and the words in the operators `Fᵢ'` span the same lattice, and if every `Eᵢ` and every `Eᵢ'` maps
it into the lattice one degree lower.

Suppose that the lattices of all degrees at most `β` are stable. For one index `i`, those of the
degrees `β - βᵢ αᵢ + j αᵢ`, `j ≤ βᵢ`, form a string family in the sense of
`TauCeti.TwoSidedBoson.IsStringFamily`. This file translates the results on string families to the
lattices of the system. They are used in the induction on the degree that proves the stability of
all lattices.

## Main results

* `TauCeti.BosonSystem.isStringFamily_lattice`: the string family at an index.
* `TauCeti.BosonSystem.stringLattice_le_lattice`: the lattices contain the string lattices of the
  primitive vectors in them.
* `TauCeti.BosonSystem.exists_isPrimitive_sub_mem`: a vector that `Eᵢ` and `Eᵢ'` kill modulo the
  maximal ideal is congruent to a primitive vector.
-/

public section

noncomputable section

namespace TauCeti

namespace BosonSystem

open Finsupp _root_.IsLocalRing TwoSidedBoson

variable {I K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The lattice of degree `β` is the same for the words on the two sides, and the raising operators
of both sides map it into the lattices one degree lower. -/
structure IsStable (S : BosonSystem I K V) (A : Type*) [Semiring A] [Module A V] (β : I →₀ ℕ) :
    Prop where
  /-- The words in the operators on the right span the same lattice. -/
  lattice_flip : S.flip.lattice A β = S.lattice A β
  /-- `Eᵢ` maps the lattice into the lattice one degree lower. -/
  E_mem {i : I} {γ : I →₀ ℕ} {x : V} (h : β = γ + single i 1) (hx : x ∈ S.lattice A β) :
    S.E i x ∈ S.lattice A γ
  /-- `Eᵢ'` maps the lattice into the lattice one degree lower. -/
  flipE_mem {i : I} {γ : I →₀ ℕ} {x : V} (h : β = γ + single i 1) (hx : x ∈ S.lattice A β) :
    S.flipE i x ∈ S.lattice A γ

variable {S : BosonSystem I K V}

section Semiring

variable {A : Type*} [Semiring A] [Module A V]

/-- If the lattices of all degrees at most `β` are stable, then that of degree `β` is stable for the
system with the two sides exchanged. -/
theorem IsStable.flip {β : I →₀ ℕ} (hst : ∀ γ ≤ β, IsStable S A γ) : IsStable S.flip A β where
  lattice_flip := by rw [flip_flip, (hst β le_rfl).lattice_flip]
  E_mem {i γ x} h hx := by
    rw [(hst β le_rfl).lattice_flip] at hx
    rw [(hst γ (h ▸ le_self_add)).lattice_flip, flip_E]
    exact (hst β le_rfl).flipE_mem h hx
  flipE_mem {i γ x} h hx := by
    rw [(hst β le_rfl).lattice_flip] at hx
    rw [(hst γ (h ▸ le_self_add)).lattice_flip, flip_flipE]
    exact (hst β le_rfl).E_mem h hx

/-- If the lattices of the degrees `γ` and `γ + αᵢ` are stable, then `Fᵢ'` maps the first into the
second. -/
theorem IsStable.flipF_mem [LinearMap.CompatibleSMul V V A K] {β γ : I →₀ ℕ} {i : I}
    (hsβ : IsStable S A β) (hsγ : IsStable S A γ) (hβ : β = γ + single i 1) {x : V}
    (hx : x ∈ S.lattice A γ) : S.flipF i x ∈ S.lattice A β := by
  rw [← hsγ.lattice_flip] at hx
  rw [← hsβ.lattice_flip, hβ]
  exact flipF_mem_lattice_flip i hx

/-- **The string family at an index.** If the lattices of all degrees at most `β` are stable, then
those of the degrees `β - βᵢ αᵢ + j αᵢ`, `j ≤ βᵢ`, form a string family for the operators at `i`. -/
theorem isStringFamily_lattice [SMul A K] [IsScalarTower A K V] [LinearMap.CompatibleSMul V V A K]
    {β : I →₀ ℕ} (hst : ∀ γ ≤ β, IsStable S A γ) (i : I) :
    IsStringFamily (S.boson i) (S.F i) (S.E i) (S.flipF i) (S.flipE i)
      (fun j => S.lattice A (β.erase i + single i j)) (S.wt i (β.erase i)) (β i) := by
  have hle {j : ℕ} (hj : j ≤ β i) : β.erase i + single i j ≤ β := by
    conv_rhs => rw [← β.erase_add_single i]
    exact add_le_add_right (Finsupp.single_le_single.2 hj) _
  have hsucc (j : ℕ) : β.erase i + single i (j + 1) = β.erase i + single i j + single i 1 := by
    rw [single_add, add_assoc]
  have hi (j : ℕ) : (β.erase i + single i j : I →₀ ℕ) i = j := by simp
  exact {
    scale_eq := fun {j} _ x hx => by
      rw [S.scale_eq (mem_piece_of_mem_lattice hx), wt_add_single_nat]
    removeRight_pow := fun {j} _ x hx => by
      simpa only [hi] using S.removeRight_pow (i := i) (mem_piece_of_mem_lattice hx)
    F_mem := fun {j} _ x hx => by
      rw [hsucc]
      exact F_mem_lattice i hx
    flipF_mem := fun {j} hj x hx => (hst _ (hle hj)).flipF_mem (hst _ (hle hj.le)) (hsucc j) hx
    E_mem := fun {j} hj x hx => (hst _ (hle hj)).E_mem (hsucc j) hx
    flipE_mem := fun {j} hj x hx => (hst _ (hle hj)).flipE_mem (hsucc j) hx
    E_eq_zero := fun {x} hx => E_eq_zero_of_apply_eq_zero (hi 0) (mem_piece_of_mem_lattice hx) }

/-- If the lattices of all degrees at most `β` are stable, then `Eᵢ Fᵢ = 1` on the lattice of
degree `β`. -/
theorem E_F_eq_self_of_isStable [SMul A K] [IsScalarTower A K V] [LinearMap.CompatibleSMul V V A K]
    {β : I →₀ ℕ} (hst : ∀ γ ≤ β, IsStable S A γ) (i : I) {x : V} (hx : x ∈ S.lattice A β) :
    S.E i (S.F i x) = x :=
  (isStringFamily_lattice hst i).E_F_eq_self (S.isStringOperators i) (j := β i) le_rfl
    (by simpa only [Finsupp.erase_add_single] using hx)

end Semiring

section LocalRing

variable {A : Type*} [CommRing A] [IsLocalRing A] [Algebra A K] {i : I}
  (hpA : S.param i ∈ IsLocalization.coeSubmodule K (maximalIdeal A))
include hpA

/-- Let the parameter of `i` be the image of an element of the maximal ideal of a local ring. For a
primitive vector of weight `m ≥ 0` at `i`, the vector `κ_(m+1)` vanishes. -/
theorem adString_eq_zero {m : ℕ} {c : V} (hc : (S.boson i).IsPrimitive m c) :
    (S.boson i).adString c (m + 1) = 0 :=
  (S.isAdLocallyNilpotentOnKer i).adString_eq_zero
    (IsLocalRing.not_isOfFinOrder_of_mem_coeSubmodule_maximalIdeal hpA) hc

/-- Let the parameter of `i` be the image of an element of the maximal ideal of a local ring. In a
degree that does not contain `i` every vector is primitive for `i`, of some weight `m ≥ 0`. -/
theorem exists_isPrimitive_of_apply_eq_zero {β : I →₀ ℕ} (hβ : β i = 0) {x : V}
    (hx : x ∈ S.piece β) : ∃ m : ℕ, (S.boson i).IsPrimitive m x := by
  have hprim : (S.boson i).IsPrimitive (S.wt i β) x :=
    ⟨by simpa [hβ] using S.removeLeft_pow (i := i) hx,
      by simpa [hβ] using S.removeRight_pow (i := i) hx, S.scale_eq hx⟩
  rcases lt_or_ge (S.wt i β) 0 with h | h
  · rw [(S.isAdLocallyNilpotentOnKer i).eq_zero_of_isPrimitive
      (IsLocalRing.not_isOfFinOrder_of_mem_coeSubmodule_maximalIdeal hpA) h hprim]
    exact ⟨0, isPrimitive_zero _ _⟩
  · exact ⟨(S.wt i β).toNat, by rwa [Int.toNat_of_nonneg h]⟩

variable [Module A V] [IsScalarTower A K V] {β γ : I →₀ ℕ}

/-- Let the lattices of all degrees at most `β = γ + n αᵢ` be stable, and let the parameter of `i`
be the image of an element of the maximal ideal of `A`. If the lattice of degree `γ` contains a
primitive vector `c` of weight `m ≥ 0` at `i`, then that of degree `β` contains the string lattice
`Λ_n` of `c`. -/
theorem stringLattice_le_lattice (hst : ∀ γ ≤ β, IsStable S A γ) {n m : ℕ} {c : V}
    (hβ : β = γ + single i n) (hc : c ∈ S.lattice A γ) (hprim : (S.boson i).IsPrimitive m c) :
    stringLattice A (S.boson i) m c n ≤ S.lattice A β := by
  have hγ : β.erase i + single i (γ i) = γ := by
    rw [hβ, Finsupp.erase_add, Finsupp.erase_single, add_zero, Finsupp.erase_add_single]
  have hi : γ i + n = β i := by simp [hβ]
  have h := (isStringFamily_lattice hst i).stringLattice_le hpA (S.isStringOperators i)
    (S.flip_isStringOperators i) (i := γ i) (n := n) hprim (adString_eq_zero hpA hprim)
    (by simpa only [hγ] using hc) hi.le
  simpa only [hi, Finsupp.erase_add_single] using h

/-- Let the lattices of all degrees at most `β` be stable, and let the parameter of `i` be the image
of an element of the maximal ideal of `A`. Then `Eᵢ Fᵢ'` preserves the lattice of degree `β`. -/
theorem E_flipF_mem_lattice_of_isStable (hst : ∀ γ ≤ β, IsStable S A γ) {x : V}
    (hx : x ∈ S.lattice A β) : S.E i (S.flipF i x) ∈ S.lattice A β := by
  have h := (isStringFamily_lattice hst i).E_flipF_mem hpA (S.isStringOperators i)
    (S.flip_isStringOperators i) (S.isAdLocallyNilpotentOnKer i) (j := β i) le_rfl (x := x)
    (by simpa only [Finsupp.erase_add_single] using hx)
  simpa only [Finsupp.erase_add_single] using h

/-- Let the lattices of all degrees at most `β = γ + αᵢ` be stable, and let the parameter of `i` be
the image of an element of the maximal ideal `𝔪` of `A`. If `Eᵢ` and `Eᵢ'` map a vector `x` of the
lattice of degree `β` into `𝔪` times the lattice of degree `γ`, then `x` is congruent modulo `𝔪` to
a primitive vector of the lattice. -/
theorem exists_isPrimitive_sub_mem (hst : ∀ γ ≤ β, IsStable S A γ) (hβ : β = γ + single i 1)
    {x : V} (hx : x ∈ S.lattice A β) (hE : S.E i x ∈ maximalIdeal A • S.lattice A γ)
    (hE' : S.flipE i x ∈ maximalIdeal A • S.lattice A γ) :
    ∃ (m : ℕ) (c : V), (S.boson i).IsPrimitive m c ∧ c ∈ S.lattice A β ∧
      x - c ∈ maximalIdeal A • S.lattice A β := by
  have hγ : β.erase i + single i (γ i) = γ := by
    rw [hβ, Finsupp.erase_add, Finsupp.erase_single, add_zero, Finsupp.erase_add_single]
  have hi : γ i + 1 = β i := by simp [hβ]
  have h := (isStringFamily_lattice hst i).exists_isPrimitive_sub_mem hpA (S.isStringOperators i)
    (S.flip_isStringOperators i) (S.isAdLocallyNilpotentOnKer i) (j := γ i) hi.le (x := x)
    (by simpa only [hi, Finsupp.erase_add_single] using hx) (by simpa only [hγ] using hE)
    (by simpa only [hγ] using hE')
  simpa only [hi, Finsupp.erase_add_single] using h

/-- Let the parameter of `i` be the image of an element of the maximal ideal of `A`, and let the
lattices of degree `γ` for the two sides agree and contain the string lattice `Λ_n` of a primitive
vector `c` of weight `m ≥ 0` at `i`. Then `Λ_(n+1)` is contained in the sum of the lattices of
degree `γ + αᵢ` of the two sides. -/
theorem stringLattice_succ_le_sup (hβ : β = γ + single i 1)
    (hγ : S.flip.lattice A γ = S.lattice A γ) {n m : ℕ} {c : V}
    (hprim : (S.boson i).IsPrimitive m c)
    (h : stringLattice A (S.boson i) m c n ≤ S.lattice A γ) :
    stringLattice A (S.boson i) m c (n + 1) ≤ S.lattice A β ⊔ S.flip.lattice A β := by
  refine ((S.isStringOperators i).stringLattice_succ_le hpA hprim (adString_eq_zero hpA hprim)
    (S.flip_isStringOperators i) n).trans (sup_le_sup ?_ ?_) <;>
    refine Submodule.map_le_iff_le_comap.2 fun x hx => ?_ <;>
    rw [Submodule.mem_comap, LinearMap.restrictScalars_apply, hβ]
  · exact F_mem_lattice i (h hx)
  · exact flipF_mem_lattice_flip i (hγ ▸ h hx)

end LocalRing

end BosonSystem

end TauCeti
