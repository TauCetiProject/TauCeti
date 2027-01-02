/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.FiniteJet.Dimension
public import Mathlib.RingTheory.Smooth.Locus
public import TauCeti.RingTheory.CohenMacaulay.Ring
public import TauCeti.RingTheory.Syntomic.StandardSyntomic
import TauCeti.Algebra.CharP.Lemmas
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.FiniteJet.Smooth
import TauCeti.LinearAlgebra.Matrix.Adjugate.Kernel
import TauCeti.RingTheory.SerreCondition.Normal
import TauCeti.RingTheory.Smooth.Regular
import TauCeti.RingTheory.Syntomic.CohenMacaulay
import TauCeti.RingTheory.WittVector.Truncated.Units

/-!
# The truncated determinant locus is a normal complete intersection

Let `k` be a field of characteristic `p`, let `N < h`, and let `n` be the cardinality of `ι`. The
truncated determinant locus is the space of `n × n` matrices over `W_h` whose determinant has
vanishing Witt coordinates below `N` and invertible `N`-th Witt coordinate. It is an affine scheme
of finite type over `k`, with coordinate algebra
`TauCeti.AffineGrassmannian.DetLocusModel p k ι hNh`. This file shows that it is a complete
intersection of relative dimension `n² h - N`, hence Cohen–Macaulay, and that it is normal. Its
Krull dimension is `n² h - N` if it is nonempty, which holds for `n ≥ 1`; for `n = 0` and `N ≥ 1` it
is empty.

The coordinate algebra has `n² h` generators, one for each Witt coordinate of each entry, and the
`N` relations `det₀ = ⋯ = det_{N-1} = 0`; inverting `det_N` takes one more of each. Since its
dimension is at most `n² h - N` (`TauCeti.AffineGrassmannian.ringKrullDim_detLocusModel_le`), it is
a complete intersection, so it satisfies Serre's condition `(S₂)`. By base change from `𝔽_p` it is a
relative complete intersection over any base ring of characteristic `p`. For `n ≥ 1`, at a prime of
residue characteristic `p` where the reduction of the universal matrix has corank at most one, some
entry of its adjugate is invertible, so the locus is smooth there, and its local ring is regular if
the base is. For `n = 0` the locus is empty or `N = 0`, and then it is smooth everywhere. Over a
field, the primes of corank `c ≥ 2` have codimension at least `c (c - 1) ≥ 2`. So `(R₁)` holds too,
and the locus is normal by Serre's criterion.

## Main results

* `TauCeti.AffineGrassmannian.isStandardSyntomicOfRelativeDimension_detLocusModel`: the coordinate
  algebra is a relative global complete intersection of relative dimension `n² h - N`, over any base
  ring of characteristic `p`.
* `TauCeti.AffineGrassmannian.ringKrullDim_detLocusModel`: if it is nontrivial, its Krull dimension
  is `n² h - N`.
* `TauCeti.AffineGrassmannian.isCohenMacaulay_detLocusModel`: it is Cohen–Macaulay, over any
  Cohen–Macaulay base ring of characteristic `p`.
* `TauCeti.AffineGrassmannian.isSmoothAt_detLocusModel`,
  `TauCeti.AffineGrassmannian.isRegularLocalRing_localization_detLocusModel`: over any base ring, it
  is smooth at the primes of residue characteristic `p` where the reduction of the universal matrix
  has corank at most one, and regular there if the base is regular at the prime below.
* `TauCeti.AffineGrassmannian.isDomain_and_isIntegrallyClosed_localization_detLocusModel`: it is
  normal.

## References

* X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*, Ann. of Math.
  185 (2017), Appendix B.4, pp. 484–485, which proves normality by a codimension estimate and
  Serre's criterion.
-/

public section

open Matrix

namespace TauCeti.AffineGrassmannian

variable (p : ℕ) [Fact p.Prime] (k : Type*) {N h : ℕ} (ι : Type*) [Fintype ι] [DecidableEq ι]
  (hNh : N < h)

/-- The presentation of the coordinate algebra of the truncated determinant locus by the Witt
coordinates of the entries and the inverse of `det_N`, with the relations
`det₀ = ⋯ = det_{N-1} = 0` and the one that defines the inverse. -/
private noncomputable def detLocusModelPresentation [CommRing k] :
    Algebra.Presentation k (DetLocusModel p k ι hNh) (Unit ⊕ (ι × ι) × Fin h) (Unit ⊕ Fin N) :=
  let P := (Algebra.Presentation.naive (R := k) (v := fun m : Fin N ↦
    (TruncatedWittVector.genericMatrix p h k ι ι id).det.coeff (m.castLE hNh.le))).ofAlgEquiv
      (Ideal.quotientEquivAlgOfEq k (J := detLocusIdeal p k ι N h) (by
        rw [detLocusIdeal_def, ← Fin.range_castLE hNh.le, ← Set.range_comp,
          Function.comp_def]))
  (Algebra.Presentation.localizationAway (DetLocusModel p k ι hNh)
    (Ideal.Quotient.mk (detLocusIdeal p k ι N h)
      ((TruncatedWittVector.genericMatrix p h k ι ι id).det.coeff ⟨N, hNh⟩))).comp P

section Smooth

variable [CommRing k] (q : Ideal (DetLocusModel p k ι hNh)) [q.IsPrime] [CharP q.ResidueField p]

/-- The truncated determinant locus over a commutative ring `k` is smooth over `k` at every prime of
residue characteristic `p` where the reduction of the universal matrix has corank at most one. -/
theorem isSmoothAt_detLocusModel
    (hq : Fintype.card ι ≤ (detLocusResidueMatrix p k ι hNh q).rank + 1) :
    Algebra.IsSmoothAt k q := by
  have : Algebra.FormallySmooth (DetLocusModel p k ι hNh) (Localization.AtPrime q) :=
    .of_isLocalization q.primeCompl
  have := (algebraMap (DetLocusModel p k ι hNh) q.ResidueField).domain_nontrivial
  refine formallySmooth_of_exists_isUnit_adjugate_detLocusMatrix_apply p k ι hNh _ ?_
  rcases isEmpty_or_nonempty ι with _ | _
  · left
    simpa using le_card_sq_mul_of_nontrivial_detLocusModel p k ι hNh
  right
  obtain ⟨i, j, hij⟩ : ∃ i j, (detLocusResidueMatrix p k ι hNh q).adjugate i j ≠ 0 := by
    by_contra! H
    exact adjugate_ne_zero_of_card_le_rank_add_one hq (ext H)
  refine ⟨i, j, ?_⟩
  -- Units of `W_h` are detected by their zeroth coordinates in the residue field.
  have : NeZero h := ⟨(N.zero_le.trans_lt hNh).ne'⟩
  let ρ := IsLocalRing.residue (Localization.AtPrime q)
  let φ : TruncatedWittVector p h (Localization.AtPrime q) →+* q.ResidueField :=
    TruncatedWittVector.constantCoeff.comp (TruncatedWittVector.map h ρ)
  have hmap : detLocusResidueMatrix p k ι hNh q =
      φ.mapMatrix ((detLocusMatrix p k ι hNh).map (TruncatedWittVector.map h
        (algebraMap (DetLocusModel p k ι hNh) (Localization.AtPrime q)))) := by
    ext a b
    simp only [φ, ρ, detLocusResidueMatrix_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
      RingHom.comp_apply, TruncatedWittVector.constantCoeff_apply, TruncatedWittVector.map_coeff,
      Fin.mk_zero']
    rw [IsScalarTower.algebraMap_apply _ (Localization.AtPrime q) q.ResidueField,
      IsLocalRing.ResidueField.algebraMap_eq]
  rw [hmap, ← RingHom.map_adjugate, RingHom.mapMatrix_apply, Matrix.map_apply] at hij
  refine isUnit_of_map_unit (TruncatedWittVector.map h ρ) _ ?_
  rw [TruncatedWittVector.isUnit_iff_isUnit_coeff_zero, ← TruncatedWittVector.constantCoeff_apply,
    ← RingHom.comp_apply]
  exact hij.isUnit

/-- The truncated determinant locus over a commutative ring `k` is regular at every prime of residue
characteristic `p` that lies over a regular point of `k` and where the reduction of the universal
matrix has corank at most one. -/
theorem isRegularLocalRing_localization_detLocusModel
    [IsRegularLocalRing (Localization.AtPrime (q.under k))]
    (hq : Fintype.card ι ≤ (detLocusResidueMatrix p k ι hNh q).rank + 1) :
    IsRegularLocalRing (Localization.AtPrime q) :=
  Excellence.mem_regularLocus.1 <| Excellence.mem_regularLocus_of_mem_smoothLocus (R := k)
    (q := ⟨q, ‹_›⟩) (Excellence.mem_regularLocus.2 ‹_›) (isSmoothAt_detLocusModel p k ι hNh q hq)

end Smooth

/-- The complete intersection theorem over a field. -/
private theorem isStandardSyntomicOfRelativeDimension_detLocusModel_of_field [Field k] [CharP k p] :
    Algebra.IsStandardSyntomicOfRelativeDimension (Fintype.card ι ^ 2 * h - N) k
      (DetLocusModel p k ι hNh) := by
  cases subsingleton_or_nontrivial (DetLocusModel p k ι hNh)
  · exact .of_subsingleton _ k _
  have hN := le_card_sq_mul_of_nontrivial_detLocusModel p k ι hNh
  refine (detLocusModelPresentation p k ι hNh
    ).isStandardSyntomicOfRelativeDimension_of_ringKrullDim_le ?_
      (ringKrullDim_detLocusModel_le p k ι hNh)
  simp [← sq]
  omega

/-- **The truncated determinant locus is a complete intersection.** Over a commutative ring of
characteristic `p`, the coordinate algebra of the truncated determinant locus is a relative global
complete intersection of relative dimension `n² h - N`; in particular it is flat. It is the zero
ring if `n = 0` and `N ≥ 1`. -/
theorem isStandardSyntomicOfRelativeDimension_detLocusModel [CommRing k] [CharP k p] :
    Algebra.IsStandardSyntomicOfRelativeDimension (Fintype.card ι ^ 2 * h - N) k
      (DetLocusModel p k ι hNh) :=
  let := ZMod.algebra k p
  have := isStandardSyntomicOfRelativeDimension_detLocusModel_of_field p (ZMod p) ι hNh
  .of_algEquiv (detLocusModelBaseChangeEquiv p k ι hNh (ZMod p))

/-- The truncated determinant locus over a Cohen–Macaulay ring of characteristic `p`, for instance a
field, is Cohen–Macaulay. -/
theorem isCohenMacaulay_detLocusModel [CommRing k] [Ring.IsCohenMacaulay k] [CharP k p] :
    Ring.IsCohenMacaulay (DetLocusModel p k ι hNh) :=
  have := isStandardSyntomicOfRelativeDimension_detLocusModel p k ι hNh
  Algebra.IsStandardSyntomicOfRelativeDimension.isCohenMacaulay (R := k)
    (n := Fintype.card ι ^ 2 * h - N)

variable [Field k] [CharP k p]

/-- Over a field of characteristic `p`, the truncated determinant locus has dimension `n² h - N`, if
it is nonempty. -/
theorem ringKrullDim_detLocusModel [Nontrivial (DetLocusModel p k ι hNh)] :
    ringKrullDim (DetLocusModel p k ι hNh) = (Fintype.card ι ^ 2 * h - N : ℕ) :=
  have := isStandardSyntomicOfRelativeDimension_detLocusModel p k ι hNh
  Algebra.IsStandardSyntomicOfRelativeDimension.ringKrullDim_of_field _ k _

/-- The primes of height at most one of the coordinate algebra of the truncated determinant locus
have corank at most one: the primes of corank `c` have height at least `c (c - 1)`. -/
private theorem card_le_rank_add_one_of_height_le_one (q : Ideal (DetLocusModel p k ι hNh))
    [q.IsPrime] (hq : q.height ≤ 1) :
    Fintype.card ι ≤ (detLocusResidueMatrix p k ι hNh q).rank + 1 := by
  by_contra! hr
  have htrdeg := toNat_trdeg_residueField_add_le_detLocusModel p k ι hNh q
  have := isStandardSyntomicOfRelativeDimension_detLocusModel p k ι hNh
  have hheight := (Algebra.IsStandardSyntomicOfRelativeDimension.isPureDimensional_primeSpectrum
    (Fintype.card ι ^ 2 * h - N) k
      (DetLocusModel p k ι hNh)).height_add_toNat_trdeg_residueField k q
  obtain ⟨m, hm, hm1⟩ := ENat.le_natCast_iff.1 (by simpa using hq : q.height ≤ (1 : ℕ))
  rw [hm] at hheight
  have hsum : m + (Algebra.trdeg k q.ResidueField).toNat = Fintype.card ι ^ 2 * h - N := by
    exact_mod_cast hheight
  have hc : 2 * 1 ≤ (Fintype.card ι - (detLocusResidueMatrix p k ι hNh q).rank) *
      (Fintype.card ι - (detLocusResidueMatrix p k ι hNh q).rank - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  omega

/-- **The truncated determinant locus is normal.** Over a field of characteristic `p`, every
localization of its coordinate algebra at a prime is an integrally closed domain. -/
theorem isDomain_and_isIntegrallyClosed_localization_detLocusModel
    (q : Ideal (DetLocusModel p k ι hNh)) [q.IsPrime] :
    IsDomain (Localization.AtPrime q) ∧ IsIntegrallyClosed (Localization.AtPrime q) := by
  have : IsNoetherianRing (DetLocusModel p k ι hNh) := Algebra.FiniteType.isNoetherianRing k _
  refine forall_isDomain_and_isIntegrallyClosed_iff_satisfiesSerreR_one_and_satisfiesSerreS_two.2
    ⟨Ring.satisfiesSerreR_iff.2 fun q _ hq ↦ ?_, ?_⟩ q
  · have : CharP q.ResidueField p := TauCeti.charP_of_ringHom_of_prime (algebraMap k _) p
    exact isRegularLocalRing_localization_detLocusModel p k ι hNh q
      (card_le_rank_add_one_of_height_le_one p k ι hNh q (by simpa using hq))
  · exact Ring.isCohenMacaulay_iff_forall_satisfiesSerreS.1
      (isCohenMacaulay_detLocusModel p k ι hNh) 2

end TauCeti.AffineGrassmannian
