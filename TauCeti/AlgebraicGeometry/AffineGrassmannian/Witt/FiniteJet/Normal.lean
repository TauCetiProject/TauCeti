/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.FiniteJet.Dimension
public import TauCeti.RingTheory.CohenMacaulay.Ring
public import TauCeti.RingTheory.RegularLocalRing.Basic
public import TauCeti.RingTheory.Syntomic.StandardSyntomic
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.FiniteJet.Smooth
import TauCeti.LinearAlgebra.Matrix.Adjugate.Kernel
import TauCeti.RingTheory.SerreCondition.Normal
import TauCeti.RingTheory.Smooth.Regular
import TauCeti.RingTheory.Syntomic.CohenMacaulay
import TauCeti.RingTheory.Syntomic.Hypersurface
import TauCeti.RingTheory.WittVector.Truncated.Units

/-!
# The truncated determinant locus is a normal complete intersection

Let `k` be a field of characteristic `p`, let `N < h`, and let `n` be the cardinality of `ι`. The
truncated determinant locus is the space of `n × n` matrices over `W_h` whose determinant has
vanishing Witt coordinates below `N` and invertible `N`-th Witt coordinate. It is an affine scheme
of finite type over `k`, with coordinate algebra
`TauCeti.AffineGrassmannian.DetLocusModel p k ι hNh`. This file shows that it is a complete
intersection of dimension `n² h - N`, hence Cohen–Macaulay, and that it is normal.

The coordinate algebra has `n² h` generators, one for each Witt coordinate of each entry, and the
`N` relations `det₀ = ⋯ = det_{N-1} = 0`; inverting `det_N` takes one more of each. Since its
dimension is at most `n² h - N` (`TauCeti.AffineGrassmannian.ringKrullDim_detLocusModel_le`), it is
a complete intersection, so it satisfies Serre's condition `(S₂)`. At a prime where the reduction of
the universal matrix has corank at most one, some entry of its adjugate is invertible, so the locus
is smooth there, and its local ring is regular. The primes of corank `c ≥ 2` have codimension at
least `c (c - 1) ≥ 2`. So `(R₁)` holds too, and the locus is normal by Serre's criterion.

## Main results

* `TauCeti.AffineGrassmannian.nontrivial_detLocusModel`: the locus is nonempty for `n ≠ 0`.
* `TauCeti.AffineGrassmannian.isStandardSyntomicOfRelativeDimension_detLocusModel`,
  `TauCeti.AffineGrassmannian.ringKrullDim_detLocusModel`: the coordinate algebra is a global
  complete intersection of dimension `n² h - N`.
* `TauCeti.AffineGrassmannian.isCohenMacaulay_detLocusModel`: it is Cohen–Macaulay.
* `TauCeti.AffineGrassmannian.isRegularLocalRing_localization_detLocusModel`: it is regular at the
  primes where the reduction of the universal matrix has corank at most one.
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

/-- The truncated determinant locus over a nontrivial ring is nonempty for matrices of nonzero size:
it contains a diagonal matrix with entries `V^N(1), 1, …, 1`. -/
theorem nontrivial_detLocusModel [CommRing k] [Nontrivial k] [Nonempty ι] :
    Nontrivial (DetLocusModel p k ι hNh) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  let x : TruncatedWittVector p h k := WittVector.truncate h (WittVector.verschiebung^[N] 1)
  have hx : (diagonal (Function.update 1 i x)).det = x := by
    simp [det_diagonal, Finset.prod_update_of_mem]
  let g := (detLocusModelAlgHomEquiv p k ι hNh k).symm ⟨diagonal (Function.update 1 i x), by
    rw [hx]
    refine ⟨fun m hm ↦ ?_, ?_⟩
    · simpa [x] using WittVector.iterate_verschiebung_coeff_eq_zero _ hm
    · simp [x, WittVector.iterate_verschiebung_coeff_self]⟩
  exact (g : DetLocusModel p k ι hNh →+* k).domain_nontrivial

/-- The presentation of the coordinate algebra of the truncated determinant locus by the Witt
coordinates of the entries and the inverse of `det_N`, with the relations
`det₀ = ⋯ = det_{N-1} = 0` and the one that defines the inverse. -/
private noncomputable def detLocusModelPresentation [CommRing k] :
    Algebra.Presentation k (DetLocusModel p k ι hNh) (Unit ⊕ (ι × ι) × Fin h) (Unit ⊕ Fin N) :=
  let P := (Algebra.Presentation.naive (R := k) (v := fun m : Fin N ↦
    (TruncatedWittVector.genericMatrix p h k ι ι id).det.coeff (m.castLE hNh.le))).ofAlgEquiv
      (Ideal.quotientEquivAlgOfEq k (J := detLocusIdeal p k ι N h) (by
        rw [detLocusIdeal_def]
        congr 1
        ext x
        exact ⟨fun ⟨m, hm⟩ ↦ ⟨_, m.isLt, hm⟩, fun ⟨m, hm, hx⟩ ↦ ⟨⟨m, hm⟩, hx⟩⟩))
  (Algebra.Presentation.localizationAway (DetLocusModel p k ι hNh)
    (Ideal.Quotient.mk (detLocusIdeal p k ι N h)
      ((TruncatedWittVector.genericMatrix p h k ι ι id).det.coeff ⟨N, hNh⟩))).comp P

private theorem dimension_detLocusModelPresentation [CommRing k] :
    (detLocusModelPresentation p k ι hNh).dimension = Fintype.card ι ^ 2 * h - N := by
  simp [Algebra.Presentation.dimension, sq]
  omega

variable [Field k] [CharP k p]

/-- **The truncated determinant locus is a complete intersection.** Over a field of characteristic
`p`, the coordinate algebra of the truncated determinant locus is a global complete intersection of
dimension `n² h - N`. -/
theorem isStandardSyntomicOfRelativeDimension_detLocusModel :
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

/-- Over a field of characteristic `p`, the truncated determinant locus has dimension `n² h - N`, if
it is nonempty. -/
theorem ringKrullDim_detLocusModel [Nontrivial (DetLocusModel p k ι hNh)] :
    ringKrullDim (DetLocusModel p k ι hNh) = (Fintype.card ι ^ 2 * h - N : ℕ) :=
  have := isStandardSyntomicOfRelativeDimension_detLocusModel p k ι hNh
  Algebra.IsStandardSyntomicOfRelativeDimension.ringKrullDim_of_field _ k _

/-- The truncated determinant locus over a field of characteristic `p` is Cohen–Macaulay. -/
theorem isCohenMacaulay_detLocusModel : Ring.IsCohenMacaulay (DetLocusModel p k ι hNh) := by
  have : IsNoetherianRing (DetLocusModel p k ι hNh) := Algebra.FiniteType.isNoetherianRing k _
  refine Ring.isCohenMacaulay_iff_forall_localization.2 fun q _ ↦ ?_
  exact Algebra.IsStandardSyntomicOfRelativeDimension.isCohenMacaulay_localization
    (hA := isStandardSyntomicOfRelativeDimension_detLocusModel p k ι hNh) q

/-- The truncated determinant locus over a field of characteristic `p` is regular at every prime
where the reduction of the universal matrix has corank at most one. -/
theorem isRegularLocalRing_localization_detLocusModel (q : Ideal (DetLocusModel p k ι hNh))
    [q.IsPrime] (hq : Fintype.card ι ≤ (detLocusResidueMatrix p k ι hNh q).rank + 1) :
    IsRegularLocalRing (Localization.AtPrime q) := by
  have : Algebra.FormallySmooth (DetLocusModel p k ι hNh) (Localization.AtPrime q) :=
    .of_isLocalization q.primeCompl
  have : Algebra.EssFiniteType k (Localization.AtPrime q) := .comp k (DetLocusModel p k ι hNh) _
  have := (algebraMap (DetLocusModel p k ι hNh) q.ResidueField).domain_nontrivial
  suffices Algebra.FormallySmooth k (Localization.AtPrime q) from
    TauCeti.IsRegularLocalRing.of_formallySmooth (R := k)
  refine formallySmooth_of_isUnit_adjugate_detLocusMatrix p k ι hNh _ ?_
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
  have : CharP q.ResidueField p := charP_of_injective_algebraMap (algebraMap k _).injective p
  let ρ := IsLocalRing.residue (Localization.AtPrime q)
  let φ : TruncatedWittVector p h (Localization.AtPrime q) →+* q.ResidueField :=
    TruncatedWittVector.constantCoeff.comp (TruncatedWittVector.map h ρ)
  have hmap : detLocusResidueMatrix p k ι hNh q =
      φ.mapMatrix ((detLocusMatrix p k ι hNh).map (TruncatedWittVector.map h
        (algebraMap (DetLocusModel p k ι hNh) (Localization.AtPrime q)))) := by
    ext a b
    simp only [φ, detLocusResidueMatrix_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
      RingHom.comp_apply, TruncatedWittVector.constantCoeff_apply, TruncatedWittVector.map_coeff]
    exact IsScalarTower.algebraMap_apply _ (Localization.AtPrime q) q.ResidueField _
  rw [hmap, ← RingHom.map_adjugate] at hij
  refine isUnit_of_map_unit (TruncatedWittVector.map h ρ) _ ?_
  rw [TruncatedWittVector.isUnit_iff_isUnit_coeff_zero, ← TruncatedWittVector.constantCoeff_apply]
  exact hij.isUnit

/-- The primes of height at most one of the coordinate algebra of the truncated determinant locus
have corank at most one: the primes of corank `c` have height at least `c (c - 1)`. -/
private theorem card_le_rank_add_one_of_height_le_one (q : Ideal (DetLocusModel p k ι hNh))
    [q.IsPrime] (hq : q.height ≤ 1) :
    Fintype.card ι ≤ (detLocusResidueMatrix p k ι hNh q).rank + 1 := by
  by_contra! hr
  have hdim := dimension_detLocusModelPresentation p k ι hNh
  have htrdeg := toNat_trdeg_residueField_add_le p k ι hNh q
  have hheight := (detLocusModelPresentation p k ι hNh).height_add_toNat_trdeg_residueField
    (by rw [hdim]; exact ringKrullDim_detLocusModel_le p k ι hNh) q
  obtain ⟨m, hm, hm1⟩ := ENat.le_natCast_iff.1 (by simpa using hq : q.height ≤ (1 : ℕ))
  rw [hdim, hm] at hheight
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
  · exact isRegularLocalRing_localization_detLocusModel p k ι hNh q
      (card_le_rank_add_one_of_height_le_one p k ι hNh q (by simpa using hq))
  · exact Ring.isCohenMacaulay_iff_forall_satisfiesSerreS.1
      (isCohenMacaulay_detLocusModel p k ι hNh) 2

end TauCeti.AffineGrassmannian
