/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Site.Fpqc.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Localization.FractionRing

/-!
# `ℤ → ℚ` is flat but not an fpqc cover

The localization `ℤ → ℚ` is flat, but it does not cover `Spec ℤ` in the algebraic fpqc topology:
a single map that covers is surjective on prime spectra
(`TauCeti.CommAlgCat.comap_surjective_of_generate_singleton_mem_fpqcTopology`), and no prime of
`ℚ` lies over the prime `(2)` of `ℤ`, since `2` is a unit in `ℚ`. In particular `ℤ → ℚ` is not
faithfully flat. So flatness alone does not make a map an fpqc cover: surjectivity on prime
spectra is needed as well.

## Main declarations

* `TauCeti.CommAlgCat.intToRat`: the algebra map `ℤ ⟶ ℚ` in `CommAlgCat ℤ`, with
  `TauCeti.CommAlgCat.intToRat_hom_toRingHom`.
* `TauCeti.CommAlgCat.generate_singleton_intToRat_op_notMem_fpqcTopology`: `ℤ → ℚ` is not an
  fpqc cover.
* `TauCeti.CommAlgCat.not_faithfullyFlat_intToRat`: `ℤ → ℚ` is not faithfully flat.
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

end TauCeti.CommAlgCat
