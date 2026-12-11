/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.IsLocalGaloisGroup
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
public import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.RingTheory.Invariant.Profinite
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import TauCeti.NumberTheory.ClassFieldTheory.Global.Cyclotomic.Input
import TauCeti.NumberTheory.Cyclotomic.ModularCharacter
import TauCeti.NumberTheory.Cyclotomic.PlaceFrobenius
import TauCeti.RingTheory.Invariant.Profinite.Frobenius

/-!
# Frobenius elements, inertia and unramified characters of henselian local field data

Let `Γ` act on `Ω` as the Galois group of `Ω / K` for a henselian local field datum
(`TauCeti.IsLocalGaloisGroup Γ K A`), and let `q = residueCard K A` be the order of the residue
field of `A ∩ K`. Then `Γ` acts on `A` by ring automorphisms with ring of invariants `A ∩ K`, and
the profinite Frobenius results of `TauCeti/RingTheory/Invariant/Profinite/Frobenius.lean`, read at
the maximal ideal of `A`, give the existence of arithmetic Frobenius elements and the generation of
`Γ` by a Frobenius element and inertia. The unramified characters are built from the mod `N`
cyclotomic character for `N = q ^ m - 1`, on which a Frobenius element acts by `q`
(`TauCeti/NumberTheory/Cyclotomic/PlaceFrobenius.lean`), followed by a character of `(ℤ ⧸ N)ˣ`
taking `q` to `1 / m`.

Characters `Γ → ℚ ⧸ ℤ` are additive homomorphisms `Additive Γ →+ AddCircle (1 : ℚ)` with open
kernel, that is continuous for the discrete topology on `ℚ ⧸ ℤ`.

## Main results

* `TauCeti.IsLocalGaloisGroup.exists_isFrob`: an arithmetic Frobenius element exists.
* `TauCeti.IsLocalGaloisGroup.denseRange_pow_mul_inertiaGroup`: for an arithmetic Frobenius
  element `φ`, the products `φ ^ n * i` (`n : ℕ`, `i` in the inertia group) are dense in `Γ`.
* `TauCeti.IsLocalGaloisGroup.isIntegral_comap`: `A` is integral over `A ∩ K`.
* `TauCeti.IsLocalGaloisGroup.existsUnique_unramifiedChar`: for every `r ∈ ℚ ⧸ ℤ` there is exactly
  one character of `Γ` trivial on inertia with value `r` at an arithmetic Frobenius element.

## Provenance

Adapted from `New.IsLocalGalois.frobenius_spec`, `New.IsLocalGalois.exists_isFrob`,
`New.IsLocalGalois.denseRange_frob_pow_mul_inertia`, `New.IsLocalGalois.isIntegral_valRingBelow`,
`New.valuation_residueCard_lt_one` and `New.existsUnique_unramified_char` in
`grh/src/Lib/ClassField/Places/LocalFields.lean` of grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC), here proved from the prime-level profinite Frobenius
results of `TauCeti/RingTheory/Invariant/Profinite/Frobenius.lean` and Tau Ceti's mod `N`
cyclotomic character at a place.
-/

public section

open MulAction IsLocalRing
open scoped Pointwise

namespace TauCeti.IsLocalGaloisGroup

variable {Γ K Ω : Type*} [Group Γ] [TopologicalSpace Γ] [Field K] [Field Ω] [Algebra K Ω]
  [MulSemiringAction Γ Ω] {A : ValuationSubring Ω} [L : IsLocalGaloisGroup Γ K A]

include L in
/-- The order `q` of the residue field of `A ∩ K` is a nonunit of `A`. -/
private theorem natCast_residueCard_mem_nonunits : (residueCard K A : Ω) ∈ A.nonunits := by
  have : Fintype (ResidueField (A.comap (algebraMap K Ω))) := .ofFinite _
  rw [← map_natCast (algebraMap K Ω), ← ValuationSubring.mem_nonunits_comap]
  have h := (ValuationSubring.coe_mem_nonunits_iff (a := (residueCard K A :
    A.comap (algebraMap K Ω)))).2 (by
      rw [← residue_eq_zero_iff, map_natCast, residueCard_def, Nat.card_eq_fintype_card]
      exact FiniteField.cast_card_eq_zero _)
  simpa using h

include L in
/-- The prime-level picture behind `exists_isFrob`, `denseRange_pow_mul_inertiaGroup` and
`isIntegral_comap`: a Frobenius element exists, every element of `Γ` is `s * i` with `s` in the
closure of the powers of a Frobenius element and `i` in the inertia group, and `A` is integral
over `A ∩ K`. -/
private theorem frobenius_aux :
    (∃ φ : Γ, A.IsFrob Γ (residueCard K A) φ) ∧
    (∀ φ : Γ, A.IsFrob Γ (residueCard K A) φ → ∀ g : Γ,
      g ∈ closure (Subgroup.zpowers φ : Set Γ) * (A.inertiaGroup Γ : Set Γ)) ∧
    ∀ x ∈ A, IsIntegral (A.comap (algebraMap K Ω)) x := by
  -- `Γ` acts on `A` by ring automorphisms, continuously for the discrete topology on `A`, with
  -- invariants `R = A ∩ K`; the prime-level results are applied at the maximal ideal of `A`.
  set R := A.comap (algebraMap K Ω)
  have : IsInvariantSubring Γ A.toSubring :=
    ⟨fun g _ hx ↦ A.smul_mem_of_mem_decompositionGroup Γ (L.mem_decompositionGroup g) hx⟩
  let : MulSemiringAction Γ A := IsInvariantSubring.toMulSemiringAction Γ A.toSubring
  let : Algebra R A :=
    (((algebraMap K Ω).comp R.subtype).codRestrict A fun x ↦ x.property).toAlgebra
  have : SMulCommClass Γ R A := ⟨fun g r x ↦ Subtype.ext <| by
    -- both actions on `A` are restrictions of those on `Ω`
    change g • (algebraMap K Ω r * x) = algebraMap K Ω r * g • (x : Ω)
    rw [smul_mul', smul_algebraMap]⟩
  have : Algebra.IsInvariant R A Γ := ⟨fun x hx ↦ by
    obtain ⟨y, hy⟩ := Algebra.IsInvariant.isInvariant (A := K) (G := Γ) (x : Ω)
      fun g ↦ congrArg Subtype.val (hx g)
    exact ⟨⟨y, show algebraMap K Ω y ∈ A from hy ▸ x.property⟩, Subtype.ext hy⟩⟩
  let : TopologicalSpace A := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  have : ContinuousSMul Γ A := continuousSMul_iff_stabilizer_isOpen.mpr fun x ↦
    Subgroup.isOpen_mono (fun g hg ↦ Subtype.ext hg) (L.isOpen_stabilizer (x : Ω))
  set Q := maximalIdeal A
  have hQ : Q.under R = maximalIdeal R := Ideal.ext fun x ↦ by
    rw [Ideal.mem_comap, ← ValuationSubring.coe_mem_nonunits_iff,
      ← ValuationSubring.coe_mem_nonunits_iff]
    exact ValuationSubring.mem_nonunits_comap.symm
  have : Finite (R ⧸ Q.under R) := hQ ▸ (L.finite_residueField : Finite (R ⧸ maximalIdeal R))
  have hfrob (σ : Γ) : IsArithFrobAt R σ Q ↔ A.IsFrob Γ (residueCard K A) σ := by
    rw [isFrob_iff K, show residueCard K A = Nat.card (R ⧸ Q.under R) by
      rw [hQ]; exact residueCard_def K A]
    exact ⟨fun h x hx ↦ ValuationSubring.coe_mem_nonunits_iff.2 (h ⟨x, hx⟩),
      fun h x ↦ ValuationSubring.coe_mem_nonunits_iff.1 (h x x.property)⟩
  refine ⟨?_, fun φ hφ g ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant_of_profinite R Γ Q
    exact ⟨σ, (hfrob σ).1 hσ⟩
  · have hg : g ∈ stabilizer Γ Q := by
      rw [mem_stabilizer_iff, Ideal.pointwise_smul_eq_comap]
      exact eq_maximalIdeal (Ideal.comap_isMaximal_of_equiv _)
    rw [← SetLike.mem_coe,
      ← Ideal.topologicalClosure_zpowers_mul_inertia_eq_stabilizer_of_isArithFrobAt Q
        ((hfrob φ).2 hφ), Subgroup.topologicalClosure_coe] at hg
    obtain ⟨s, hs, i, hi, rfl⟩ := hg
    refine Set.mul_mem_mul hs ?_
    rw [SetLike.mem_coe, ValuationSubring.mem_inertiaGroup_iff, isFrob_iff K]
    exact fun x hx ↦ by rw [pow_one]; exact ValuationSubring.coe_mem_nonunits_iff.2 (hi ⟨x, hx⟩)
  · obtain ⟨p, hp, hpx⟩ := (Algebra.IsInvariant.isIntegral_of_profinite (A := R) (B := A)
      (G := Γ)).isIntegral ⟨x, hx⟩
    refine ⟨p, hp, ?_⟩
    have he : A.subtype.comp (algebraMap R A) = algebraMap R Ω := RingHom.ext fun _ ↦ rfl
    simpa [Polynomial.hom_eval₂, he] using congrArg A.subtype hpx

include L in
/-- Existence half of `existsUnique_unramifiedChar`. -/
private theorem exists_unramifiedChar {φ : Γ} (hφ : A.IsFrob Γ (residueCard K A) φ)
    (r : AddCircle (1 : ℚ)) :
    ∃ χ : Additive Γ →+ AddCircle (1 : ℚ), IsOpen (χ.ker : Set (Additive Γ)) ∧
      (∀ g ∈ A.inertiaGroup Γ, χ (.ofMul g) = 0) ∧ χ (.ofMul φ) = r := by
  -- Write `r = a / m` and take `e ∘ χ_N` for `N = q ^ m - 1`, where `χ_N` is the mod `N`
  -- cyclotomic character, trivial on inertia with `χ_N(φ) = q`, and `e(q) = a / m`.
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective r
  have hq := one_lt_residueCard K A
  set m := x.den
  have h1 : 1 ≤ residueCard K A ^ m := Nat.one_le_pow _ _ (by omega)
  set N := residueCard K A ^ m - 1
  have : NeZero N := ⟨(Nat.sub_pos_of_lt (Nat.one_lt_pow x.den_ne_zero hq)).ne'⟩
  have hNv : A.valuation N = 1 := by
    rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one, Valuation.map_sub_swap,
      Valuation.map_sub_eq_of_lt_left, map_one]
    rw [map_one, map_pow]
    exact pow_lt_one₀ zero_le
      (A.mem_nonunits_iff.1 (natCast_residueCard_mem_nonunits (Γ := Γ))) x.den_ne_zero
  have hn : Nat.card (rootsOfUnity N Ω) = N := HasEnoughRootsOfUnity.natCard_rootsOfUnity Ω N
  let ψ : Γ →* (ZMod N)ˣ :=
    (modularCyclotomicCharacter Ω hn).comp (MulSemiringAction.toRingAut Γ Ω)
  have hψ : Continuous ψ := (modularCyclotomicCharacter.continuous (K := K) hn).comp
    (IsProfiniteGaloisGroup.continuous_toAlgAut Γ K Ω)
  obtain ⟨e, he⟩ := CharacterModule.exists_apply_unitOfCoprime_pow_sub_one _ m hq x.den_ne_zero
  let e' : Additive (ZMod N)ˣ →+ AddCircle (1 : ℚ) := x.num • e
  refine ⟨e'.comp ψ.toAdditive, ?_, fun g hg ↦ ?_, ?_⟩
  · have ho : IsOpen ((ψ ∘ Additive.toMul) ⁻¹' {1} : Set (Additive Γ)) :=
      (isOpen_discrete _).preimage (hψ.comp continuous_toMul)
    refine AddSubgroup.isOpen_of_mem_nhds _ (g := 0)
      (Filter.mem_of_superset (ho.mem_nhds (by simp)) fun g hg ↦ ?_)
    simp_all [AddMonoidHom.mem_ker]
  · have h := ValuationSubring.modularCyclotomicCharacter_eq_one_of_mem_inertiaGroup hg hn hNv
    -- `(e'.comp ψ.toAdditive) (ofMul g)` is `e' (ofMul (ψ g))` by definition
    change e' (.ofMul (ψ g)) = 0
    rw [show ψ g = 1 from h, ofMul_one, map_zero]
  · have hφ' : ψ φ = ZMod.unitOfCoprime _
        (Nat.coprime_pow_sub_one (Nat.ne_zero_of_lt hq) x.den_ne_zero) :=
      Units.ext (hφ.coe_modularCyclotomicCharacter_eq hn hNv)
    -- unfold the composite and the scalar multiple `e' = x.num • e`, a `let`
    change x.num • e (.ofMul (ψ φ)) = _
    rw [hφ', he, ← AddCircle.coe_zsmul, zsmul_eq_mul, mul_one_div, Rat.num_div_den]

variable (K) in
/-- **Arithmetic Frobenius elements exist.** For a henselian local field datum, some `φ : Γ` is a
Frobenius element for the order `q` of the residue field of `A ∩ K`: `φ • x - x ^ q` lies in the
maximal ideal of `A` for every `x ∈ A`. -/
theorem exists_isFrob : ∃ φ : Γ, A.IsFrob Γ (residueCard K A) φ :=
  frobenius_aux.1

/-- **A Frobenius element and inertia are dense.** For an arithmetic Frobenius element `φ`, the
products `φ ^ n * i` with `n : ℕ` and `i` in the inertia group of `A` are dense in `Γ`. -/
theorem denseRange_pow_mul_inertiaGroup {φ : Γ} (hφ : A.IsFrob Γ (residueCard K A) φ) :
    DenseRange fun p : ℕ × A.inertiaGroup Γ ↦ φ ^ p.1 * (p.2 : Γ) := by
  intro g
  obtain ⟨s, hs, i, hi, rfl⟩ := frobenius_aux.2.1 φ hφ g
  rw [Subgroup.coe_zpowers, closure_range_zpow_eq_pow] at hs
  exact closure_mono (Set.range_subset_iff.2 fun n ↦ Set.mem_range.2 ⟨(n, ⟨i, hi⟩), rfl⟩)
    (map_mem_closure (f := (· * i)) (t := Set.range fun n : ℕ ↦ φ ^ n * i)
      (continuous_mul_const i) hs (Set.forall_mem_range.2 fun n ↦ Set.mem_range_self n))

variable (Γ) in
include L in
/-- **`A` is integral over `A ∩ K`.** For a henselian local field datum, every element of `A` is
integral over the valuation subring `A ∩ K = A.comap (algebraMap K Ω)` of `K`. -/
theorem isIntegral_comap {x : Ω} (hx : x ∈ A) : IsIntegral (A.comap (algebraMap K Ω)) x :=
  frobenius_aux (Γ := Γ).2.2 x hx

/-- **Unramified characters.** For an arithmetic Frobenius element `φ` and `r ∈ ℚ ⧸ ℤ`, there is
exactly one character `χ : Γ → ℚ ⧸ ℤ` with open kernel (a continuous character for the discrete
topology on `ℚ ⧸ ℤ`) that vanishes on the inertia group of `A` and takes the value `r` at `φ`. -/
theorem existsUnique_unramifiedChar {φ : Γ} (hφ : A.IsFrob Γ (residueCard K A) φ)
    (r : AddCircle (1 : ℚ)) :
    ∃! χ : Additive Γ →+ AddCircle (1 : ℚ), IsOpen (χ.ker : Set (Additive Γ)) ∧
      (∀ g ∈ A.inertiaGroup Γ, χ (.ofMul g) = 0) ∧ χ (.ofMul φ) = r := by
  refine existsUnique_of_exists_of_unique (exists_unramifiedChar hφ r) ?_
  rintro χ ψ ⟨hχ, hχI, hχφ⟩ ⟨hψ, hψI, hψφ⟩
  -- `χ - ψ` has open, hence closed, kernel, which contains the dense set of the `φ ^ n * i`.
  have ho : IsOpen ((χ - ψ).ker : Set (Additive Γ)) :=
    AddSubgroup.isOpen_mono (H₁ := χ.ker ⊓ ψ.ker) (fun g hg ↦ by
      simp_all [AddMonoidHom.mem_ker]) (hχ.inter hψ)
  have hS : IsClosed {g : Γ | Additive.ofMul g ∈ (χ - ψ).ker} :=
    (AddSubgroup.isClosed_of_isOpen _ ho).preimage continuous_ofMul
  have hsub : Set.range (fun p : ℕ × A.inertiaGroup Γ ↦ φ ^ p.1 * (p.2 : Γ)) ⊆
      {g : Γ | Additive.ofMul g ∈ (χ - ψ).ker} := by
    rintro _ ⟨⟨n, i, hi⟩, rfl⟩
    simp [AddMonoidHom.mem_ker, ofMul_mul, ofMul_pow, hχI i hi, hψI i hi, hχφ, hψφ]
  refine AddMonoidHom.ext fun g ↦ sub_eq_zero.1 ?_
  exact closure_minimal hsub hS (denseRange_pow_mul_inertiaGroup hφ (Additive.toMul g))

end TauCeti.IsLocalGaloisGroup
