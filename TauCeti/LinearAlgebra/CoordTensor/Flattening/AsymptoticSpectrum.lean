/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Order.AsymptoticSpectrum.Spectrum
public import TauCeti.LinearAlgebra.CoordTensor.Flattening.Basic
import TauCeti.LinearAlgebra.CoordTensor.BlockFamily
import TauCeti.LinearAlgebra.CoordTensor.Flattening.TwoParties

/-!
# Flattening ranks in the asymptotic spectrum of tensors

Coordinate tensors over a field are added by the direct sum, multiplied by the Kronecker product and
compared by restriction. For a set `S` of parties that is neither empty nor everything, the
flattening rank at `S` is additive, multiplicative, monotone under restriction, and equal to `1` at
the unit tensor, so it is a point of the asymptotic spectrum of restriction. By Strassen's duality
theorem, the points of the spectrum together characterise asymptotic restriction.

With two parties, where tensors are matrices, every tensor is equivalent to the unit tensor whose
dimension is its rank. A spectral point is determined by its values on unit tensors, so the matrix
rank is the only one.

## Main results

* `TauCeti.CoordTensor.flatRank_mem_asymptoticSpectrum`: flattening ranks at nontrivial cuts are
  points of the asymptotic spectrum of restriction.
* `TauCeti.CoordTensor.asymptoticSpectrum_restrictLE_eq_singleton`: with two parties, the matrix
  rank is the only point of the asymptotic spectrum.

## References

* V. Strassen, *The asymptotic spectrum of tensors*, J. Reine Angew. Math. 384 (1988), 102–152.
* A. Wigderson and J. Zuiddam, *Asymptotic spectra: theory, applications and extensions*, 2022,
  Examples 2.17, 3.37 and 3.38.
-/

public section

namespace TauCeti.CoordTensor

variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]

/-- **Strassen.** Over a field, if the set `S` of parties is neither empty nor everything, the
flattening rank at `S` is a point of the asymptotic spectrum of tensors: it is additive under the
direct sum, multiplicative under the Kronecker product, monotone under restriction, and equal to `1`
at the unit tensor. -/
theorem flatRank_mem_asymptoticSpectrum {S : Finset ι} [DecidablePred (· ∈ S)]
    (hS : S.Nonempty) (hS' : S ≠ Finset.univ) :
    (fun t : CoordTensor F ι => (t.flatRank S : ℝ)) ∈ asymptoticSpectrum restrictLE := by
  obtain ⟨a, ha⟩ := hS
  obtain ⟨b, hb⟩ := not_forall.1 (mt Finset.eq_univ_iff_forall.2 hS')
  refine mem_asymptoticSpectrum_iff.2 ⟨fun s t => ?_, fun s t => ?_, ?_, fun s t h => ?_⟩
  · exact_mod_cast flatRank_add ha hb s t
  · exact_mod_cast flatRank_mul S s t
  · exact_mod_cast flatRank_one S
  · exact_mod_cast restrictLE.flatRank_le S h

/-- **The asymptotic spectrum of matrices.** Over a field and with exactly two parties, the
asymptotic spectrum of tensors has a single point, the flattening rank at a party `p`, which is the
matrix rank. -/
theorem asymptoticSpectrum_restrictLE_eq_singleton (hι : Fintype.card ι = 2) (p : ι) :
    asymptoticSpectrum (restrictLE : CoordTensor F ι → CoordTensor F ι → Prop) =
      {fun t => (t.flatRank {p} : ℝ)} := by
  have h₀ : AntisymmRel restrictLE (0 + 0 : CoordTensor F ι) 0 := antisymmRel_restrictLE_zero_add 0
  have hp : (fun t : CoordTensor F ι => (t.flatRank {p} : ℝ)) ∈ asymptoticSpectrum restrictLE :=
    flatRank_mem_asymptoticSpectrum (Finset.singleton_nonempty p) fun h => by
      simpa [hι] using congrArg Finset.card h
  refine Set.eq_singleton_iff_unique_mem.2 ⟨hp, fun φ hφ => funext fun t => ?_⟩
  -- `t` is equivalent to the unit tensor of dimension its rank, as the two have the same rank.
  have hr : (Nat.unaryCast (t.flatRank {p}) : CoordTensor F ι).flatRank {p} = t.flatRank {p} := by
    exact_mod_cast AsymptoticSpectrum.map_unaryCast hp h₀ (t.flatRank {p})
  have ht : AntisymmRel restrictLE t (Nat.unaryCast (t.flatRank {p})) :=
    ⟨(restrictLE_iff_flatRank_singleton_le hι p).2 hr.ge,
      (restrictLE_iff_flatRank_singleton_le hι p).2 hr.le⟩
  rw [AsymptoticSpectrum.map_eq_of_antisymmRel hφ ht, AsymptoticSpectrum.map_unaryCast hφ h₀]

end TauCeti.CoordTensor
