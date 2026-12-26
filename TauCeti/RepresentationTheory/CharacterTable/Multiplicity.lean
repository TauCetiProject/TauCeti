/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.Table
import TauCeti.RepresentationTheory.AsModule
import TauCeti.RepresentationTheory.CharacterTable.IrreducibleClassification
import TauCeti.RepresentationTheory.FDRep.Basic
import TauCeti.RepresentationTheory.Intertwining
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Rep.DirectSum.Basic
import TauCeti.RingTheory.Semisimple.Multiplicity
import TauCeti.RepresentationTheory.Maschke
import Mathlib.RepresentationTheory.Equiv
import TauCeti.SetTheory.Cardinal.Finite

/-!
# Intrinsic multiplicities of the irreducible representations

Let `G` be a finite group and `k` an algebraically closed field in which `|G|` is invertible, and
let `Zᵢ = TauCeti.irreducibleRepresentation k i` be the chosen irreducible representations, one for
each row `i` of the character table. For a representation `ρ` of `G` over `k`, the
**intrinsic multiplicity** of `Zᵢ` in `ρ` is the dimension of the space of intertwining maps from
`Zᵢ` to `ρ`:

`m_ρ(i) = dim_k Hom_G(Zᵢ, ρ)` (`Representation.intrinsicMultiplicity`).

It needs no decomposition of `ρ` to be defined, and a finite-dimensional `ρ` admits a
decomposition with exactly `m_ρ(i)` copies of each `Zᵢ`: it regroups, as a `k[G]`-module, into
`Π₀ i, Fin (m_ρ(i)) → Zᵢ` (`Representation.nonempty_regrouping`). The carrier of `ρ`
may live in any universe, in particular in one other than that of `k`, where the models `Zᵢ` live.

The regrouping decomposes `ρ` into simple submodules (Maschke's theorem makes `k[G]` semisimple)
and identifies each summand with one of the models; this lookup of a simple `k[G]`-module in any
universe is `TauCeti.existsUnique_nonempty_linearEquiv_irreducibleRepresentation`. It then counts
the summands of each class by the multiplicity theorem for semisimple modules, a consequence of
Schur's lemma (`TauCeti.finrank_linearMap_eq_natCard_of_linearEquiv_pi`), the models being pairwise
non-isomorphic.

## Main definitions

* `Representation.intrinsicMultiplicity ρ i`: the dimension of `Hom_G(Zᵢ, ρ)`.

## Main results

* `Representation.characterPairing_ofCharacter_irreducibleRepresentation_eq_intrinsicMultiplicity`:
  for finite-dimensional `ρ`, the pairing of the character of `ρ` with the `i`-th irreducible
  character is `(m_ρ(i) : k)`. The equality holds in `k`, so in characteristic `p` it determines
  `m_ρ(i)` only modulo `p`; this is why the multiplicity is defined as a Hom dimension rather
  than as a pairing.
* `FDRep.intrinsicMultiplicity_ρ_eq_finrank_hom`: in `FDRep`, `m_V(i)` is the dimension of the
  space of morphisms `Zᵢ ⟶ V`.
* `FDRep.finsum_character_mul_inv_ne_zero_iff_exists_eq_add`: in characteristic zero, an
  irreducible character `θ` pairs to a nonzero number with the character of `V` exactly when that
  character is `θ` plus a character.
* `Representation.intrinsicMultiplicity_congr`: the multiplicities are invariant under
  equivalences of representations, across carriers in different universes.
* `Representation.intrinsicMultiplicity_prod`, `Representation.intrinsicMultiplicity_directSum`:
  they are additive on binary products (`Representation.prod`) and on finite direct sums
  (`Representation.directSum`) of finite-dimensional representations.
* `Representation.intrinsicMultiplicity_of_subsingleton`: they vanish on the zero representation.
* `Representation.intrinsicMultiplicity_of_isIrreducible`: an irreducible representation has
  multiplicity `1` at its own class and `0` at every other, and in particular
  `TauCeti.intrinsicMultiplicity_irreducibleRepresentation`: `m_{Zⱼ}(i) = δᵢⱼ`.
* `Representation.nonempty_regrouping`: **the regrouping**. A finite-dimensional `ρ` is, as a
  `k[G]`-module, the direct sum of `m_ρ(i)` copies of each `Zᵢ`.
* `Representation.nonempty_equiv_iff_intrinsicMultiplicity_eq`: two finite-dimensional
  representations are equivalent exactly when their intrinsic multiplicities agree.
* `Representation.finrank_eq_sum_intrinsicMultiplicity_mul_characterDegree`: the dimension of
  `ρ` is `∑ᵢ m_ρ(i) · deg Zᵢ`.
* `Representation.character_eq_sum_intrinsicMultiplicity_nsmul`: the character of `ρ` is
  `∑ᵢ m_ρ(i) • χᵢ`.
* `Representation.character_eq_iff_forall_intrinsicMultiplicity_modEq`: in characteristic `p`,
  two finite-dimensional representations have the same character exactly when their
  multiplicities are congruent modulo `p`; in characteristic zero,
  `Representation.intrinsicMultiplicity_eq_iff_character_eq`, exactly when their multiplicities
  agree.
* `Representation.intrinsicMultiplicity_leftRegular`: `Zᵢ` occurs in the left regular
  representation with multiplicity its degree.

## References

* W. Fulton and J. Harris, *Representation Theory: A First Course*, GTM 129, Corollaries 2.14–2.18
  and §2.4, formula (2.31).
-/

public section

open Module
open scoped MonoidAlgebra

universe u v w w'

namespace Representation

open TauCeti

variable {k : Type u} {G : Type v} [Field k] [IsAlgClosed k] [Group G]
  [Invertible (Nat.card G : k)]
variable {V : Type w} [AddCommGroup V] [Module k V] (ρ : Representation k G V)

/-- **The intrinsic multiplicity** of the `i`-th irreducible model `Zᵢ` in a representation `ρ`:
the dimension of the space `Hom_G(Zᵢ, ρ)` of intertwining maps from `Zᵢ` to `ρ`. For
finite-dimensional `ρ` it is the number of copies of `Zᵢ` in `ρ`
(`Representation.nonempty_regrouping`). -/
noncomputable def intrinsicMultiplicity (i : Fin (Nat.card (ConjClasses G))) : ℕ :=
  finrank k (IntertwiningMap (irreducibleRepresentation k i) ρ)

/-- The intrinsic multiplicity is the dimension of the space of intertwining maps from the model. -/
theorem intrinsicMultiplicity_def (i : Fin (Nat.card (ConjClasses G))) :
    ρ.intrinsicMultiplicity i = finrank k (IntertwiningMap (irreducibleRepresentation k i) ρ) :=
  (rfl)

/-- **The character pairing computes the intrinsic multiplicity**: for finite-dimensional `ρ`,
`⟨χ_ρ, χᵢ⟩ = (m_ρ(i) : k)`.
The equality holds in `k`, so in characteristic `p` the pairing determines `m_ρ(i)` only modulo
`p`. -/
theorem characterPairing_ofCharacter_irreducibleRepresentation_eq_intrinsicMultiplicity
    [Fintype G] [FiniteDimensional k V] (i : Fin (Nat.card (ConjClasses G))) :
    ClassFunction.characterPairing (ClassFunction.ofCharacter ρ)
        (ClassFunction.ofCharacter (irreducibleRepresentation k i)) =
      ρ.intrinsicMultiplicity i :=
  ClassFunction.characterPairing_ofCharacter_eq_finrank _ _

/-- **The intrinsic multiplicity counts morphisms of `FDRep`**: for `V : FDRep k G` it is the
dimension of the space of morphisms from the model `Zᵢ` to `V`. -/
theorem _root_.FDRep.intrinsicMultiplicity_ρ_eq_finrank_hom (V : FDRep k G)
    (i : Fin (Nat.card (ConjClasses G))) :
    intrinsicMultiplicity V.ρ i = finrank k (FDRep.of (irreducibleRepresentation k i) ⟶ V) := by
  rw [← ((invariantsEquivIntertwiningMap _ _).symm.trans
    (linHom.invariantsEquivFDRepHom (FDRep.of (irreducibleRepresentation k i)) V)).finrank_eq,
    FDRep.of_ρ', intrinsicMultiplicity_def]

/-- **The zero representation has no multiplicities**: on a subsingleton carrier there are no
nonzero intertwining maps from the models. -/
@[simp, nontriviality]
theorem intrinsicMultiplicity_of_subsingleton [Subsingleton V]
    (i : Fin (Nat.card (ConjClasses G))) : ρ.intrinsicMultiplicity i = 0 := by
  have : Subsingleton (IntertwiningMap (irreducibleRepresentation k i) ρ) :=
    ⟨fun _ _ ↦ IntertwiningMap.ext (Subsingleton.elim _ _)⟩
  rw [intrinsicMultiplicity_def, finrank_zero_of_subsingleton]

variable {ρ} in
/-- **The intrinsic multiplicities are invariant under equivalence**, including transport to a
carrier in another universe: composing with `e` identifies `Hom_G(Zᵢ, ρ)` with `Hom_G(Zᵢ, σ)`. -/
theorem intrinsicMultiplicity_congr {W : Type w'} [AddCommGroup W] [Module k W]
    {σ : Representation k G W} (e : ρ.Equiv σ) :
    ρ.intrinsicMultiplicity = σ.intrinsicMultiplicity := by
  funext i
  exact (IntertwiningMap.equivLinearMapAsModule _ ρ ≪≫ₗ
    LinearEquiv.homCongrRight k (TauCeti.Representation.asModuleLinearEquivOfEquiv e) ≪≫ₗ
    (IntertwiningMap.equivLinearMapAsModule _ σ).symm).finrank_eq

/-- **The intrinsic multiplicities are additive on binary products** (`Representation.prod`) of
finite-dimensional representations. -/
@[simp]
theorem intrinsicMultiplicity_prod [FiniteDimensional k V] {W : Type w'} [AddCommGroup W]
    [Module k W] [FiniteDimensional k W] (σ : Representation k G W)
    (i : Fin (Nat.card (ConjClasses G))) :
    (ρ.prod σ).intrinsicMultiplicity i =
      ρ.intrinsicMultiplicity i + σ.intrinsicMultiplicity i := by
  rw [intrinsicMultiplicity_def, intrinsicMultiplicity_def, intrinsicMultiplicity_def,
    ← finrank_prod]
  -- `Hom(Zᵢ, ρ × σ)` is `Hom(Zᵢ, ρ) × Hom(Zᵢ, σ)`.
  exact IntertwiningMap.prodEquiv.symm.finrank_eq

/-- **The intrinsic multiplicities are additive on finite direct sums**
(`Representation.directSum`) of finite-dimensional representations: an intertwining map into the
direct sum is the family of its components. -/
@[simp]
theorem intrinsicMultiplicity_directSum {ι : Type*} [Fintype ι] {W : ι → Type w'}
    [∀ j, AddCommGroup (W j)] [∀ j, Module k (W j)] [∀ j, FiniteDimensional k (W j)]
    (σ : ∀ j, Representation k G (W j)) (i : Fin (Nat.card (ConjClasses G))) :
    (directSum σ).intrinsicMultiplicity i = ∑ j, (σ j).intrinsicMultiplicity i := by
  simp only [intrinsicMultiplicity_def, ← finrank_pi_fintype]
  exact (IntertwiningMap.directSumLinearEquiv _ σ).finrank_eq

open Classical in
/-- **The cross-universe Hom-dimension formula**: an irreducible representation, with carrier in
any universe, has intrinsic multiplicity `1` at the row of the model it is equivalent to and `0` at
every other row. -/
theorem intrinsicMultiplicity_of_isIrreducible [ρ.IsIrreducible]
    (i : Fin (Nat.card (ConjClasses G))) :
    ρ.intrinsicMultiplicity i =
      if Nonempty (ρ.Equiv (irreducibleRepresentation k i)) then 1 else 0 := by
  split_ifs with h
  · rw [intrinsicMultiplicity_congr h.some, intrinsicMultiplicity_def,
      IsIrreducible.finrank_intertwiningMap_self]
  · have : IsEmpty ((irreducibleRepresentation k i).Equiv ρ) := ⟨fun e ↦ h ⟨e.symm⟩⟩
    rw [intrinsicMultiplicity_def, finrank_zero_of_subsingleton]

/-- **The multiplicities of the models are a Kronecker delta**: `m_{Zⱼ}(i) = δᵢⱼ`. -/
@[simp]
theorem _root_.TauCeti.intrinsicMultiplicity_irreducibleRepresentation
    (i j : Fin (Nat.card (ConjClasses G))) :
    (irreducibleRepresentation k j).intrinsicMultiplicity i = if i = j then 1 else 0 := by
  classical
  rw [intrinsicMultiplicity_of_isIrreducible]
  exact if_congr ((TauCeti.Representation.nonempty_equiv_iff_eq _
    (pairwise_isEmpty_equiv_irreducibleRepresentation k)).trans eq_comm) rfl rfl

/-- **The regrouping.** A finite-dimensional representation `ρ` is, as a `k[G]`-module, the direct
sum of `m_ρ(i)` copies of the model `Zᵢ` over the rows `i` of the character table. The carrier of
`ρ` may lie in any universe. Choosing such an equivalence amounts to choosing bases of the
multiplicity spaces, so only its existence is intrinsic. -/
theorem nonempty_regrouping [FiniteDimensional k V] :
    Nonempty (ρ.asModule ≃ₗ[k[G]]
      Π₀ i, Fin (ρ.intrinsicMultiplicity i) → (irreducibleRepresentation k i).asModule) := by
  classical
  have : NeZero (Nat.card G : k) := ⟨Invertible.ne_zero _⟩
  have := finite_of_natCast_card_ne_zero (Invertible.ne_zero (Nat.card G : k))
  have : Module.Finite k[G] ρ.asModule := .of_restrictScalars_finite k k[G] ρ.asModule
  -- Decompose `ρ` into simple submodules and identify each with a model.
  obtain ⟨n, S, e, hS⟩ := IsSemisimpleModule.exists_linearEquiv_fin_dfinsupp k[G] ρ.asModule
  choose c f using fun j ↦
    have := hS j
    (existsUnique_nonempty_linearEquiv_irreducibleRepresentation k G (S j)).exists
  let E : ρ.asModule ≃ₗ[k[G]] Π j, (irreducibleRepresentation k (c j)).asModule :=
    e ≪≫ₗ DFinsupp.mapRange.linearEquiv (fun j ↦ (f j).some) ≪≫ₗ
      DFinsupp.linearEquivFunOnFintype
  -- Count the summands in each class by the multiplicity theorem.
  have hcount (i) : Fintype.card {j // c j = i} = ρ.intrinsicMultiplicity i := by
    rw [intrinsicMultiplicity_def, (IntertwiningMap.equivLinearMapAsModule _ _).finrank_eq,
      finrank_linearMap_eq_natCard_of_linearEquiv_pi (k := k) E, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun j ↦ ?_)
    rw [← TauCeti.Representation.nonempty_equiv_iff,
      TauCeti.Representation.nonempty_equiv_iff_eq _
        (pairwise_isEmpty_equiv_irreducibleRepresentation k), eq_comm]
  -- Regroup the summands by class.
  exact ⟨E ≪≫ₗ LinearEquiv.piCongrLeft k[G] (fun s ↦ (irreducibleRepresentation k s.1).asModule)
      (Equiv.sigmaFiberEquiv c).symm ≪≫ₗ
    LinearEquiv.piCurry k[G] (fun i _ ↦ (irreducibleRepresentation k i).asModule) ≪≫ₗ
    LinearEquiv.piCongrRight (fun i ↦ LinearEquiv.funCongrLeft k[G] _
      (Fintype.equivFinOfCardEq (hcount i)).symm) ≪≫ₗ
    DFinsupp.linearEquivFunOnFintype.symm⟩

variable {ρ} in
/-- **Finite-dimensional representations are classified by their intrinsic multiplicities**,
in every characteristic not dividing `|G|` and across carrier universes: `ρ` and `σ` are
equivalent exactly when `m_ρ(i) = m_σ(i)` for every row `i`. -/
theorem nonempty_equiv_iff_intrinsicMultiplicity_eq [FiniteDimensional k V] {W : Type w'}
    [AddCommGroup W] [Module k W] [FiniteDimensional k W] {σ : Representation k G W} :
    Nonempty (ρ.Equiv σ) ↔ ρ.intrinsicMultiplicity = σ.intrinsicMultiplicity := by
  refine ⟨fun ⟨e⟩ ↦ intrinsicMultiplicity_congr e, fun h ↦ ?_⟩
  obtain ⟨eρ⟩ := ρ.nonempty_regrouping
  obtain ⟨eσ⟩ := σ.nonempty_regrouping
  rw [h] at eρ
  exact TauCeti.Representation.nonempty_equiv_iff.mpr ⟨eρ ≪≫ₗ eσ.symm⟩

/-- **The dimension formula**: a finite-dimensional representation has dimension
`∑ᵢ m_ρ(i) · deg Zᵢ`. -/
theorem finrank_eq_sum_intrinsicMultiplicity_mul_characterDegree [FiniteDimensional k V] :
    finrank k V = ∑ i, ρ.intrinsicMultiplicity i * characterDegree k i := by
  classical
  obtain ⟨e⟩ := ρ.nonempty_regrouping
  rw [← ρ.asModuleEquiv.finrank_eq, (e.restrictScalars k).finrank_eq,
    (DFinsupp.linearEquivFunOnFintype (R := k)).finrank_eq, finrank_pi_fintype]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    (irreducibleRepresentation k i).asModuleEquiv.finrank_eq, finrank_fin_fun]

/-- **The character expansion**: the character of a finite-dimensional representation is
`∑ᵢ m_ρ(i) • χᵢ`. This is `TauCeti.character_eq_sum_nsmul_irreducibleCharacter` with the
coefficients written as intrinsic multiplicities, for carriers in any universe. -/
theorem character_eq_sum_intrinsicMultiplicity_nsmul [FiniteDimensional k V] :
    ρ.character = ∑ i, ρ.intrinsicMultiplicity i • irreducibleCharacter k i := by
  have := finite_of_natCast_card_ne_zero (Invertible.ne_zero (Nat.card G : k))
  have : Fintype G := Fintype.ofFinite G
  funext g
  have h := ClassFunction.apply_eq_sum_characterPairing_mul_character
    (irreducibleRepresentation k) (pairwise_isEmpty_equiv_irreducibleRepresentation k)
    (by simp) (ClassFunction.ofCharacter ρ) g
  rw [ClassFunction.ofCharacter_apply] at h
  rw [h, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ClassFunction.characterPairing_symm,
    characterPairing_ofCharacter_irreducibleRepresentation_eq_intrinsicMultiplicity,
    Pi.smul_apply, nsmul_eq_mul, character_irreducibleRepresentation]

/-- **Characters determine multiplicities modulo the characteristic.** In characteristic `p`
(not dividing `|G|`), two finite-dimensional representations have the same character exactly when
their intrinsic multiplicities are congruent modulo `p`. For `p = 0` this says that the character
determines the multiplicities; for `p > 0` the congruence cannot be sharpened to equality, since
`p` copies of a representation have the zero character. -/
theorem character_eq_iff_forall_intrinsicMultiplicity_modEq (p : ℕ) [CharP k p]
    [FiniteDimensional k V] {W : Type w'} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (σ : Representation k G W) :
    ρ.character = σ.character ↔
      ∀ i, ρ.intrinsicMultiplicity i ≡ σ.intrinsicMultiplicity i [MOD p] := by
  have := finite_of_natCast_card_ne_zero (Invertible.ne_zero (Nat.card G : k))
  have : Fintype G := Fintype.ofFinite G
  refine ⟨fun h i ↦ ?_, fun h ↦ ?_⟩
  · rw [← CharP.natCast_eq_natCast k p,
      ← characterPairing_ofCharacter_irreducibleRepresentation_eq_intrinsicMultiplicity,
      ← characterPairing_ofCharacter_irreducibleRepresentation_eq_intrinsicMultiplicity]
    exact congrArg (ClassFunction.characterPairing · _)
      (Subtype.ext (funext fun g ↦ by simpa using congrFun h g))
  · rw [character_eq_sum_intrinsicMultiplicity_nsmul, character_eq_sum_intrinsicMultiplicity_nsmul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Nat.cast_smul_eq_nsmul k, ← Nat.cast_smul_eq_nsmul k,
      (CharP.natCast_eq_natCast k p).mpr (h i)]

variable {ρ} in
/-- **In characteristic zero the character determines the multiplicities**: two
finite-dimensional representations have the same intrinsic multiplicities exactly when they have
the same character. This is the case `p = 0` of
`Representation.character_eq_iff_forall_intrinsicMultiplicity_modEq`. -/
theorem intrinsicMultiplicity_eq_iff_character_eq [CharZero k] [FiniteDimensional k V]
    {W : Type w'} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    {σ : Representation k G W} :
    ρ.intrinsicMultiplicity = σ.intrinsicMultiplicity ↔ ρ.character = σ.character := by
  rw [ρ.character_eq_iff_forall_intrinsicMultiplicity_modEq 0 σ, funext_iff]
  simp only [Nat.modEq_zero_iff]

/-- **The regular multiplicity**: the `i`-th irreducible representation occurs in the left regular
representation `k[G]` with multiplicity its degree, in every characteristic not dividing `|G|`. -/
@[simp]
theorem intrinsicMultiplicity_leftRegular (i : Fin (Nat.card (ConjClasses G))) :
    (leftRegular k G).intrinsicMultiplicity i = characterDegree k i := by
  have : NeZero (Nat.card G : k) := ⟨Invertible.ne_zero _⟩
  have := finite_of_natCast_card_ne_zero (Invertible.ne_zero (Nat.card G : k))
  rw [intrinsicMultiplicity_def, finrank_intertwiningMap_comm,
    (leftRegularMapEquiv (irreducibleRepresentation k i)).finrank_eq, finrank_fin_fun]

end Representation

namespace FDRep

open TauCeti _root_.Representation

variable {k G : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Finite G]

open scoped Classical in
/-- An integer-coefficient irreducible remainder formula gives a corresponding formula for
every irreducible multiplicity `m`, with a nonnegative integer remainder coefficient `n`.
The distinguished coefficient contributes only at the specified irreducible character. -/
theorem exists_pairing_eq_ite_add_mul (V W : FDRep k G) {θ : G → k}
    (hθ : θ ∈ irreducibleCharacters k G) (a : ℤ) (d : ℕ)
    (h : V.character - (a : k) • θ = d • W.character) :
    ∀ μ ∈ irreducibleCharacters k G, ∃ m n : ℕ,
      (Nat.card G : k)⁻¹ * ∑ᶠ t : G, V.character t * μ t⁻¹ = m ∧
      (m : ℤ) = (if μ = θ then a else 0) + d * n := by
  classical
  let : Fintype G := Fintype.ofFinite G
  let : Invertible (Nat.card G : k) :=
    invertibleOfNonzero (Nat.cast_ne_zero.2 Nat.card_pos.ne')
  obtain ⟨i, hi⟩ := exists_irreducibleCharacter_eq k hθ
  have hCF : ClassFunction.ofFDRep V -
      (a : k) • ClassFunction.ofCharacter (irreducibleRepresentation k i) =
      (d : k) • ClassFunction.ofFDRep W := by
    apply Subtype.ext
    funext x
    simp only [Submodule.coe_sub, Submodule.coe_smul, Pi.sub_apply, Pi.smul_apply,
      ClassFunction.ofFDRep_apply, coe_ofCharacter_irreducibleRepresentation, hi]
    simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul] using congrFun h x
  intro μ hμ
  obtain ⟨j, rfl⟩ := exists_irreducibleCharacter_eq k hμ
  have hm := characterPairing_ofCharacter_irreducibleRepresentation_eq_intrinsicMultiplicity
    V.ρ j
  have hn := characterPairing_ofCharacter_irreducibleRepresentation_eq_intrinsicMultiplicity
    W.ρ j
  rw [← ClassFunction.ofFDRep_eq_ofCharacter] at hm hn
  refine ⟨intrinsicMultiplicity V.ρ j,
    intrinsicMultiplicity W.ρ j, ?_, ?_⟩
  · simpa only [ClassFunction.characterPairing_apply, ClassFunction.ofFDRep_apply,
      coe_ofCharacter_irreducibleRepresentation, finsum_eq_sum_of_fintype] using hm
  · have hpair := congrArg (fun f ↦ ClassFunction.characterPairing f
      (ClassFunction.ofCharacter (irreducibleRepresentation k j))) hCF
    simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, hm, hn,
      characterPairing_ofCharacter_irreducibleRepresentation_orthonormal, smul_eq_mul] at hpair
    have hij : (irreducibleCharacter k j = θ) ↔ i = j := by
      rw [← hi, (irreducibleCharacter_injective (k := k)).eq_iff, eq_comm]
    rw [hij]
    split_ifs with h <;> simp_all only [↓reduceIte, mul_one, mul_zero, sub_zero]
    all_goals exact Int.cast_injective (α := k) (by push_cast; linear_combination hpair)

section Splitting

variable {k G : Type*} [Field k] [CharZero k] [Group G] [Finite G]

/-- **Splitting off an irreducible constituent**: over any field of characteristic zero, an
irreducible character `θ` pairs to a nonzero number with the character of `V` exactly when `χ_V`
is `θ` plus a character (which may be zero). -/
theorem finsum_character_mul_inv_ne_zero_iff_exists_eq_add (V : FDRep k G) {θ : G → k}
    (hθ : θ ∈ irreducibleCharacters k G) :
    ∑ᶠ t : G, V.character t * θ t⁻¹ ≠ 0 ↔
      ∃ W : FDRep k G, V.character = θ + W.character := by
  let : Fintype G := Fintype.ofFinite G
  have hG : (Nat.card G : k) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have : NeZero (Nat.card G : k) := ⟨hG⟩
  let : Invertible (Nat.card G : k) := invertibleOfNonzero hG
  obtain ⟨n, σ, hσ, rfl⟩ := mem_irreducibleCharacters_iff.1 hθ
  -- The sum is `|G|` times the dimension of the space of intertwining maps.
  have hpair (U : FDRep k G) : ∑ t : G, U.character t * σ.character t⁻¹ =
      (Nat.card G : k) * finrank k (IntertwiningMap σ U.ρ) := by
    rw [← card_inv_mul_sum_char_mul_char_eq_finrank σ U.ρ, mul_inv_cancel_left₀ hG]
    simp only [FDRep.character_ρ]
  rw [finsum_eq_sum_of_fintype]
  constructor
  · intro h
    rw [hpair] at h
    -- A nonzero intertwining map from `σ` is injective, and its image has a complement.
    have : Nontrivial (IntertwiningMap σ V.ρ) :=
      nontrivial_of_finrank_pos (Nat.pos_of_ne_zero (Nat.cast_ne_zero.1 (right_ne_zero_of_mul h)))
    obtain ⟨φ, hφ⟩ := exists_ne (0 : IntertwiningMap σ V.ρ)
    have hinj : Function.Injective φ := (IsIrreducible.injective_or_eq_zero φ).resolve_right hφ
    obtain ⟨C, hC⟩ := exists_isCompl φ.range
    refine ⟨FDRep.of C.toRepresentation, funext fun g ↦ ?_⟩
    rw [← V.character_ρ, ← Subrepresentation.char_add_eq_of_isCompl hC,
      ← Representation.char_iso (φ.equivOfRange hinj (P := φ.range) rfl), FDRep.character_of]
  · rintro ⟨W, hW⟩
    have hσσ := hpair (FDRep.of σ)
    rw [FDRep.character_of, FDRep.of_ρ'] at hσσ
    have : Nontrivial (IntertwiningMap σ σ) := by
      have := hσ.nontrivial
      obtain ⟨v, hv⟩ := exists_ne (0 : Fin n → k)
      exact ⟨.id σ, 0, fun h ↦ hv (by simpa using congrArg (fun f : IntertwiningMap σ σ ↦ f v) h)⟩
    simp only [hW, Pi.add_apply, add_mul, Finset.sum_add_distrib, hσσ, hpair W]
    rw [← mul_add]
    exact mul_ne_zero hG (by exact_mod_cast (Nat.add_pos_left finrank_pos _).ne')

end Splitting

end FDRep
