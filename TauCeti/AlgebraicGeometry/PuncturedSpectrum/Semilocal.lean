/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import TauCeti.AlgebraicGeometry.PuncturedSpectrum
public import TauCeti.RingTheory.Jacobson.Semilocal
import Mathlib.RingTheory.Ideal.GoingUp

/-!
# Punctured spectrum of a semilocal ring

The open complement of the Jacobson zero locus consists of the nonmaximal primes when the ring
is semilocal. It is the open $U_R$ used in semilocal purity and cohomology with supports.
For a local ring the Jacobson radical is the maximal ideal, whose zero locus is the singleton
closed point, so this open is `TauCeti.IsLocalRing.puncturedSpectrum`.

## Main definitions

* `TauCeti.jacobsonOpen`: the complement of the Jacobson zero locus in the affine spectrum.

## Main results

* `PrimeSpectrum.mem_jacobsonOpen_iff`: the primes in the open do not contain the Jacobson radical.
* `PrimeSpectrum.mem_jacobsonOpen_iff_not_isMaximal`: over a semilocal ring these are exactly
  the nonmaximal primes, by `TauCeti.jacobson_le_iff_isMaximal_of_isPrime`.
* `TauCeti.jacobsonOpen_eq_puncturedSpectrum`: for a local ring the open is the punctured spectrum.
* `TauCeti.isRetrocompact_jacobsonOpen`, `TauCeti.isCompact_jacobsonOpen` and
  `TauCeti.quasiCompact_jacobsonOpen_ι`: when the Jacobson radical is finitely generated, for
  instance for a Noetherian ring, the open is quasi-compact and its inclusion into `Spec R` is a
  quasi-compact open immersion.
* `TauCeti.nonempty_jacobsonOpen_iff` and `TauCeti.jacobsonOpen_eq_bot_iff`: over a semilocal ring
  the open is nonempty exactly in positive Krull dimension, and for a nonzero ring it is empty
  exactly in Krull dimension zero.
* `TauCeti.comap_jacobsonOpen`: for an integral algebra `S` over a semilocal ring `R`, for instance
  a finite one, the open of `S` is the preimage of the open of `R`.

## References

* K. Česnavičius, *Purity for the Brauer group*, Duke Math. J. 168 (2019), §1.5.
-/

public section

namespace TauCeti

universe u v

/-- The open complement of the vanishing locus of `Ring.jacobson R` in `Spec R`. -/
def jacobsonOpen (R : Type u) [CommRing R] : TopologicalSpace.Opens (PrimeSpectrum R) where
  carrier := (PrimeSpectrum.zeroLocus (Ring.jacobson R : Set R))ᶜ
  is_open' := (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl

/-- The underlying set of `jacobsonOpen R` is the complement of the Jacobson zero locus. -/
@[simp]
theorem coe_jacobsonOpen (R : Type u) [CommRing R] :
    (SetLike.coe (jacobsonOpen R) : Set (PrimeSpectrum R)) =
      (PrimeSpectrum.zeroLocus (Ring.jacobson R : Set R))ᶜ := by
  rfl

/-- A point belongs to `jacobsonOpen R` exactly when its prime does not contain
`Ring.jacobson R`. -/
@[simp]
theorem _root_.PrimeSpectrum.mem_jacobsonOpen_iff {R : Type u} [CommRing R] (x : PrimeSpectrum R) :
    x ∈ jacobsonOpen R ↔ ¬ Ring.jacobson R ≤ x.asIdeal := by
  rw [← SetLike.mem_coe (p := jacobsonOpen R) (x := x)]
  simp only [coe_jacobsonOpen, Set.mem_compl_iff, PrimeSpectrum.mem_zeroLocus,
    SetLike.coe_subset_coe]

/-- For a semilocal ring, a point belongs to `jacobsonOpen R` exactly when its prime ideal
is not maximal. -/
@[simp high]
theorem _root_.PrimeSpectrum.mem_jacobsonOpen_iff_not_isMaximal {R : Type u} [CommRing R]
    [IsSemilocalRing R] (x : PrimeSpectrum R) :
    x ∈ jacobsonOpen R ↔ ¬ x.asIdeal.IsMaximal :=
  x.mem_jacobsonOpen_iff.trans (not_congr (jacobson_le_iff_isMaximal_of_isPrime R x.asIdeal))

/-- For a local ring, `jacobsonOpen R` is the punctured spectrum
`TauCeti.IsLocalRing.puncturedSpectrum R`. -/
theorem jacobsonOpen_eq_puncturedSpectrum (R : Type u) [CommRing R] [IsLocalRing R] :
    jacobsonOpen R = IsLocalRing.puncturedSpectrum R := by
  -- `Spec (.of R)` has `PrimeSpectrum R` as its underlying space by definition, so the two opens
  -- have the same type; `exact` lets the two membership statements meet across that unfolding.
  ext x
  exact x.mem_jacobsonOpen_iff_not_isMaximal.trans <| (not_congr
    ⟨fun h ↦ PrimeSpectrum.ext (IsLocalRing.eq_maximalIdeal h),
      fun h ↦ h ▸ IsLocalRing.maximalIdeal.isMaximal R⟩).trans
    (IsLocalRing.mem_puncturedSpectrum_iff R x).symm

section Compact

variable {R : Type u} [CommRing R]

/-- `jacobsonOpen R` is retrocompact when the Jacobson radical is finitely generated, for instance
when `R` is Noetherian: it is then a finite union of basic opens. -/
theorem isRetrocompact_jacobsonOpen (h : (Ring.jacobson R).FG) :
    IsRetrocompact (SetLike.coe (jacobsonOpen R) : Set (PrimeSpectrum R)) :=
  PrimeSpectrum.isRetrocompact_zeroLocus_compl_of_fg h

/-- `jacobsonOpen R` is quasi-compact when the Jacobson radical is finitely generated. -/
theorem isCompact_jacobsonOpen (h : (Ring.jacobson R).FG) :
    IsCompact (SetLike.coe (jacobsonOpen R) : Set (PrimeSpectrum R)) :=
  (isRetrocompact_jacobsonOpen h).isCompact

open AlgebraicGeometry in
/-- The inclusion of `jacobsonOpen R` into `Spec R` is a quasi-compact open immersion when the
Jacobson radical is finitely generated. -/
theorem quasiCompact_jacobsonOpen_ι (h : (Ring.jacobson R).FG) :
    QuasiCompact (Scheme.Opens.ι (X := Spec (.of R)) (jacobsonOpen R)) := by
  rw [quasiCompact_iff_isSpectralMap]
  exact IsRetrocompact_iff_isSpectralMap_subtypeVal.mp (isRetrocompact_jacobsonOpen h)

end Compact

section Dimension

variable (R : Type u) [CommRing R] [IsSemilocalRing R]

/-- For a semilocal ring, `jacobsonOpen R` is nonempty exactly when `R` has positive Krull
dimension. -/
theorem nonempty_jacobsonOpen_iff : Nonempty (jacobsonOpen R) ↔ 0 < ringKrullDim R := by
  rw [← not_le, ← Nat.cast_zero, ← Ring.krullDimLE_iff, Ring.krullDimLE_zero_iff]
  simp only [not_forall, exists_prop]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨x.asIdeal, x.isPrime, (x.mem_jacobsonOpen_iff_not_isMaximal).mp hx⟩,
    fun ⟨I, hI, hmax⟩ ↦ ⟨⟨⟨I, hI⟩, (PrimeSpectrum.mem_jacobsonOpen_iff_not_isMaximal _).mpr hmax⟩⟩⟩

/-- For a nonzero semilocal ring, `jacobsonOpen R` is empty exactly when `R` has Krull dimension
zero. -/
theorem jacobsonOpen_eq_bot_iff [Nontrivial R] : jacobsonOpen R = ⊥ ↔ ringKrullDim R = 0 := by
  rw [← not_iff_not, ← Ne, TopologicalSpace.Opens.ne_bot_iff_nonempty,
    ← TopologicalSpace.Opens.nonempty_coeSort, nonempty_jacobsonOpen_iff]
  exact ringKrullDim_nonneg_of_nontrivial.lt_iff_ne'

end Dimension

section Integral

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S] [IsSemilocalRing R]
  [Algebra.IsIntegral R S]

/-- For an integral algebra `S` over a semilocal ring `R`, the open `jacobsonOpen S` is the preimage
of `jacobsonOpen R`: both consist of the nonmaximal primes. This applies to a finite algebra `S`,
which is then itself semilocal (`TauCeti.finite_maximalSpectrum_of_isIntegral_of_quasiFinite`);
`S` need not be semilocal here. -/
theorem comap_jacobsonOpen :
    TopologicalSpace.Opens.comap ⟨PrimeSpectrum.comap (algebraMap R S),
      PrimeSpectrum.continuous_comap _⟩ (jacobsonOpen R) = jacobsonOpen S := by
  ext Q
  rw [SetLike.mem_coe, SetLike.mem_coe, TopologicalSpace.Opens.mem_comap, ContinuousMap.coe_mk,
    PrimeSpectrum.mem_jacobsonOpen_iff_not_isMaximal, PrimeSpectrum.mem_jacobsonOpen_iff,
    PrimeSpectrum.comap_asIdeal, jacobson_le_iff_isMaximal_of_isIntegral R]
  exact not_congr ⟨fun h ↦ Ideal.isMaximal_of_isIntegral_of_isMaximal_under _ h,
    fun h ↦ haveI := h; Ideal.IsMaximal.under R Q.asIdeal⟩

end Integral

end TauCeti
