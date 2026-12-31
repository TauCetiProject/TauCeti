/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Int
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Site.Zariski.FlatEpi
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Localization.Away.AdjoinRoot
import Mathlib.RingTheory.Localization.FractionRing
import TauCeti.RingTheory.RingHom.FaithfullyFlat

/-!
# Examples of fpqc covers and non-covers of `ℤ`

Two families of localizations of `ℤ` test the hypotheses in the definitions of the algebraic
fpqc and Zariski topologies.

The localization `ℤ → ℚ` is flat, but it does not cover `Spec ℤ` in the algebraic fpqc topology:
a single map that covers is surjective on prime spectra
(`TauCeti.CommAlgCat.comap_surjective_of_generate_singleton_mem_fpqcTopology`), and no prime of
`ℚ` lies over the prime `(2)` of `ℤ`, since `2` is a unit in `ℚ`. In particular `ℤ → ℚ` is not
faithfully flat. So flatness alone does not make a map an fpqc cover: surjectivity on prime
spectra is needed as well.

For a prime number `p`, the two localizations `ℤ → ℤ[1/p]` and `ℤ → ℤ_(p)` are flat ring
epimorphisms whose product `ℤ → ℤ[1/p] × ℤ_(p)` is faithfully flat, so together they form an
fpqc cover. They do not form a Zariski cover: a Zariski cover contains a localization `ℤ → ℤ[1/a]`
with `p ∤ a`, and neither `ℤ[1/p]` nor `ℤ_(p)` admits a ring map to such a ring, since each
inverts a prime number not dividing `a`. Since the finitely presented flat epimorphisms with
faithfully flat product generate the Zariski topology
(`TauCeti.CommAlgCat.flatEpiPrecoverage_toGrothendieck`), it follows that `ℤ → ℤ_(p)` is not of
finite presentation: finite presentation cannot be dropped from that description.

## Main declarations

* `TauCeti.CommAlgCat.intToRat`: the algebra map `ℤ ⟶ ℚ` in `CommAlgCat ℤ`, with
  `TauCeti.CommAlgCat.intToRat_hom_toRingHom`.
* `TauCeti.CommAlgCat.generate_singleton_intToRat_op_notMem_fpqcTopology`: `ℤ → ℚ` is not an
  fpqc cover.
* `TauCeti.CommAlgCat.not_faithfullyFlat_intToRat`: `ℤ → ℚ` is not faithfully flat.
* `TauCeti.CommAlgCat.intLocalizationPair`, `TauCeti.CommAlgCat.intToLocalizationPair`: the
  family `ℤ → ℤ[1/p]`, `ℤ → ℤ_(p)`, indexed by `Bool`.
* `TauCeti.CommAlgCat.flat_intToLocalizationPair`,
  `TauCeti.CommAlgCat.epi_intToLocalizationPair`: its members are flat ring epimorphisms.
* `TauCeti.CommAlgCat.faithfullyFlat_pi_intToLocalizationPair`: their product is faithfully flat.
* `TauCeti.CommAlgCat.ofArrows_intToLocalizationPair_mem_fpqcTopology`: the family is an fpqc
  cover, but not a Zariski cover
  (`TauCeti.CommAlgCat.ofArrows_intToLocalizationPair_notMem_zariskiTopology`).
* `TauCeti.CommAlgCat.not_finitePresentation_algebraMap_int_atPrime_span`: `ℤ → ℤ_(p)` is not
  of finite presentation.
-/

public section

open CategoryTheory Opposite

namespace TauCeti.CommAlgCat

/-- The algebra map `ℤ ⟶ ℚ` in `CommAlgCat ℤ`. -/
noncomputable abbrev intToRat : _root_.CommAlgCat.of ℤ ℤ ⟶ _root_.CommAlgCat.of ℤ ℚ :=
  _root_.CommAlgCat.ofHom (Algebra.ofId ℤ ℚ)

/-- As a ring map, `intToRat` is the algebra map `ℤ → ℚ`. -/
theorem intToRat_hom_toRingHom : intToRat.hom.toRingHom = algebraMap ℤ ℚ := by
  rw [_root_.CommAlgCat.hom_ofHom, AlgHom.toRingHom_eq_coe, Algebra.toRingHom_ofId]

/-- The map `ℤ → ℚ` is flat, being a localization. -/
example : intToRat.hom.toRingHom.Flat := by
  rw [intToRat_hom_toRingHom]
  exact RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat ℚ (nonZeroDivisors ℤ))

/-- **`ℤ → ℚ` is not an fpqc cover.** No prime of `ℚ` lies over the prime `(2)` of `ℤ`. -/
theorem generate_singleton_intToRat_op_notMem_fpqcTopology :
    Sieve.generate (Presieve.singleton intToRat.op) ∉ fpqcTopology ℤ (op (.of ℤ ℤ)) := by
  intro h
  let p : PrimeSpectrum ℤ :=
    ⟨Ideal.span {2}, (Ideal.span_singleton_prime two_ne_zero).mpr Int.prime_two⟩
  obtain ⟨q, hq⟩ := comap_surjective_of_generate_singleton_mem_fpqcTopology intToRat h p
  have h2 : (2 : ℤ) ∈ (q.comap intToRat.hom.toRingHom).asIdeal := hq ▸ Ideal.subset_span rfl
  rw [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, intToRat_hom_toRingHom] at h2
  exact q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h2 (by simp))

/-- The map `ℤ → ℚ` is not faithfully flat. -/
theorem not_faithfullyFlat_intToRat : ¬ intToRat.hom.toRingHom.FaithfullyFlat := fun h ↦
  generate_singleton_intToRat_op_notMem_fpqcTopology 
    (generate_singleton_op_mem_fpqcTopology _ h)

/-! ### `ℤ[1/p]` and `ℤ_(p)` cover `ℤ` for fpqc but not for Zariski -/

section LocalizationPair

variable (p : ℕ) [Fact p.Prime]

/-- The two localizations `ℤ[1/p]` (at `true`) and `ℤ_(p)` (at `false`) of `ℤ` as objects of
`CommAlgCat ℤ`. -/
noncomputable abbrev intLocalizationPair : Bool → _root_.CommAlgCat.{0} ℤ
  | true => .of ℤ (Localization.Away (p : ℤ))
  | false => .of ℤ (Localization.AtPrime (Ideal.span {(p : ℤ)}))

/-- The structure maps `ℤ ⟶ ℤ[1/p]` and `ℤ ⟶ ℤ_(p)` in `CommAlgCat ℤ`. -/
noncomputable abbrev intToLocalizationPair (b : Bool) :
    _root_.CommAlgCat.of ℤ ℤ ⟶ intLocalizationPair p b :=
  _root_.CommAlgCat.ofHom (Algebra.ofId ℤ _)

/-- As ring maps, the maps `intToLocalizationPair p b` are the algebra maps. -/
theorem intToLocalizationPair_hom_toRingHom (b : Bool) :
    (intToLocalizationPair p b).hom.toRingHom = algebraMap ℤ (intLocalizationPair p b) := by
  rw [_root_.CommAlgCat.hom_ofHom, AlgHom.toRingHom_eq_coe, Algebra.toRingHom_ofId]

/-- Both members of the pair are localizations of `ℤ`. -/
private theorem exists_isLocalization_intLocalizationPair (b : Bool) :
    ∃ M : Submonoid ℤ, IsLocalization M (intLocalizationPair p b) := by
  cases b
  · exact ⟨_, Localization.isLocalization⟩
  · exact ⟨_, Localization.isLocalization⟩

/-- The maps `ℤ → ℤ[1/p]` and `ℤ → ℤ_(p)` are flat, being localizations. -/
theorem flat_intToLocalizationPair (b : Bool) :
    (intToLocalizationPair p b).hom.toRingHom.Flat := by
  obtain ⟨M, _⟩ := exists_isLocalization_intLocalizationPair p b
  rw [intToLocalizationPair_hom_toRingHom]
  exact RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat _ M)

/-- The maps `ℤ → ℤ[1/p]` and `ℤ → ℤ_(p)` are epimorphisms of commutative rings, being
localizations. -/
theorem epi_intToLocalizationPair (b : Bool) :
    Epi (CommRingCat.ofHom (intToLocalizationPair p b).hom.toRingHom) := by
  obtain ⟨M, _⟩ := exists_isLocalization_intLocalizationPair p b
  rw [intToLocalizationPair_hom_toRingHom]
  exact IsLocalization.epi M _

/-- Every prime of `ℤ` lies under a prime of `ℤ[1/p]` or of `ℤ_(p)`. -/
theorem exists_comap_intToLocalizationPair_eq (P : PrimeSpectrum ℤ) :
    ∃ b, ∃ q : PrimeSpectrum (intLocalizationPair p b),
      q.comap (intToLocalizationPair p b).hom.toRingHom = P := by
  simp_rw [intToLocalizationPair_hom_toRingHom]
  by_cases hp : (p : ℤ) ∈ P.asIdeal
  · -- The only prime containing `p` is `(p)`, which lies under the maximal ideal of `ℤ_(p)`.
    have hP := (Int.ideal_span_isMaximal_of_prime p).eq_of_le P.isPrime.ne_top
      ((Ideal.span_singleton_le_iff_mem _).mpr hp)
    refine ⟨false, ?_⟩
    rw [← Set.mem_range, PrimeSpectrum.localization_comap_range _
      (Ideal.span {(p : ℤ)}).primeCompl, Set.mem_ofPred_eq, ← hP]
    exact Set.disjoint_left.mpr fun _ hx ↦ Ideal.mem_primeCompl_iff.mp hx
  · -- A prime not containing `p` survives in `ℤ[1/p]`.
    refine ⟨true, ?_⟩
    rw [← Set.mem_range, PrimeSpectrum.localization_away_comap_range _ (p : ℤ)]
    exact (PrimeSpectrum.mem_basicOpen _ _).mpr hp

/-- **`ℤ[1/p]` and `ℤ_(p)` jointly cover `ℤ` faithfully flatly.** The map
`ℤ → ℤ[1/p] × ℤ_(p)` is faithfully flat. -/
theorem faithfullyFlat_pi_intToLocalizationPair :
    (RingHom.pi fun b ↦ (intToLocalizationPair p b).hom.toRingHom).FaithfullyFlat :=
  (TauCeti.faithfullyFlat_pi_iff _).mpr
    ⟨flat_intToLocalizationPair p, exists_comap_intToLocalizationPair_eq p⟩

/-- **`{ℤ → ℤ[1/p], ℤ → ℤ_(p)}` is an fpqc cover.** -/
theorem ofArrows_intToLocalizationPair_mem_fpqcTopology :
    Sieve.ofArrows (fun b ↦ op (intLocalizationPair p b))
        (fun b ↦ (intToLocalizationPair p b).op) ∈ fpqcTopology ℤ (op (.of ℤ ℤ)) :=
  generate_ofArrows_mem_fpqcTopology _ (faithfullyFlat_pi_intToLocalizationPair p)

/-- If `p` does not divide `a`, then there is no ring map from `ℤ[1/p]` or from `ℤ_(p)` to
`ℤ[1/a]`. -/
private theorem isEmpty_intLocalizationPair_ringHom_away {a : ℤ} (ha : ¬ (p : ℤ) ∣ a)
    (b : Bool) : IsEmpty (intLocalizationPair p b →+* Localization.Away a) := by
  have hp := (Fact.out : p.Prime)
  -- A prime number `ℓ ∤ a` which is a unit in the `b`-th member.
  obtain ⟨ℓ, hℓ, hℓa, hunit⟩ : ∃ ℓ : ℤ, Prime ℓ ∧ ¬ ℓ ∣ a ∧
      IsUnit (algebraMap ℤ (intLocalizationPair p b) ℓ) := by
    cases b
    · -- Any prime number `ℓ ≠ p` with `ℓ ∤ a` is a unit in `ℤ_(p)`; `a ≠ 0` as `p ∤ a`.
      have ha0 : a ≠ 0 := by rintro rfl; exact ha (dvd_zero _)
      obtain ⟨ℓ, hle, hℓ⟩ := Nat.exists_infinite_primes (p + a.natAbs + 1)
      refine ⟨ℓ, Nat.prime_iff_prime_int.mp hℓ, fun h ↦ ?_, ?_⟩
      · have := Nat.le_of_dvd (Int.natAbs_pos.mpr ha0) (Int.natCast_dvd.mp h)
        omega
      · rw [IsLocalization.AtPrime.isUnit_to_map_iff _ (Ideal.span {(p : ℤ)}),
          Ideal.mem_primeCompl_iff, Ideal.mem_span_singleton, Int.natCast_dvd_natCast,
          Nat.prime_dvd_prime_iff_eq hp hℓ]
        omega
    · exact ⟨p, Nat.prime_iff_prime_int.mp hp, ha,
        IsLocalization.Away.algebraMap_isUnit (p : ℤ)⟩
  -- Its image `ℓ` in `ℤ[1/a]` would be a unit, so `ℓ` would divide a power of `a`.
  refine ⟨fun φ ↦ ?_⟩
  have hφ : IsUnit (algebraMap ℤ (Localization.Away a) ℓ) := by
    simpa only [eq_intCast, map_intCast] using hunit.map φ
  obtain ⟨_, ⟨k, rfl⟩, hk⟩ := (IsLocalization.algebraMap_isUnit_iff (Submonoid.powers a)).mp hφ
  exact hℓa (hℓ.dvd_of_dvd_pow hk)

/-- **`{ℤ → ℤ[1/p], ℤ → ℤ_(p)}` is not a Zariski cover**, although it is an fpqc cover of `ℤ`
by flat ring epimorphisms. -/
theorem ofArrows_intToLocalizationPair_notMem_zariskiTopology :
    Sieve.ofArrows (fun b ↦ op (intLocalizationPair p b))
        (fun b ↦ (intToLocalizationPair p b).op) ∉ zariskiTopology ℤ (op (.of ℤ ℤ)) := by
  -- A Zariski cover of `ℤ` contains some `ℤ → ℤ[1/a]` with `p ∤ a`, and that localization
  -- would factor through `ℤ[1/p]` or `ℤ_(p)`.
  intro h
  obtain ⟨a, ha, hS⟩ := mem_zariskiTopology_iff_forall_isMaximal.mp h
    (Ideal.span {(p : ℤ)}) inferInstance
  obtain ⟨b, g, -⟩ := Sieve.ofArrows.exists hS
  rw [Ideal.mem_span_singleton] at ha
  exact (isEmpty_intLocalizationPair_ringHom_away p ha b).false g.unop.hom.toRingHom

/-- **`ℤ → ℤ_(p)` is not of finite presentation.** So finite presentation cannot be dropped from
the description of the Zariski topology by flat epimorphisms
(`TauCeti.CommAlgCat.flatEpiPrecoverage_toGrothendieck`). -/
theorem not_finitePresentation_algebraMap_int_atPrime_span :
    ¬ (algebraMap ℤ (Localization.AtPrime (Ideal.span {(p : ℤ)}))).FinitePresentation := by
  -- Otherwise `ℤ[1/p]` and `ℤ_(p)` would form a jointly surjective family of finitely presented
  -- flat epimorphisms, hence a Zariski cover.
  intro hfp
  refine ofArrows_intToLocalizationPair_notMem_zariskiTopology p
    ((ofArrows_mem_zariskiTopology_iff_of_flat_epi _ (flat_intToLocalizationPair p) ?_
      (epi_intToLocalizationPair p)).mpr (exists_comap_intToLocalizationPair_eq p))
  intro b
  rw [intToLocalizationPair_hom_toRingHom]
  cases b
  · exact hfp
  · exact RingHom.finitePresentation_algebraMap.mpr
      (IsLocalization.Away.finitePresentation (p : ℤ))

end LocalizationPair

end TauCeti.CommAlgCat
