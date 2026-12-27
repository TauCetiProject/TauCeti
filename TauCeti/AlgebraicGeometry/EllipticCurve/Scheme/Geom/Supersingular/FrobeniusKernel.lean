/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.DrinfeldBasis.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Frobenius.Iterate
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Supersingular.Basic
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.Curve
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.ExactOrder.Subgroup
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Torsion.Etale.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced

/-!
# Finite subgroup schemes of a supersingular elliptic curve

Let `E` be an elliptic curve over a field `K` such that `E[N]` is connected, with `N ≠ 0`. Then
`E[N]` is supported at the origin, a rational point of the smooth curve `E`, so every closed
subscheme of `E[N]` is a multiple `m [0]` of the origin, where `m` is its rank over `K`. In
particular `E[N] = N ^ 2 [0]`. A finite subgroup scheme of `E` of order `N` is killed by `N`, by
Deligne's theorem, so it is contained in `E[N]` and equal to `N [0]`. If moreover `N ≠ 1`, then `N`
is a power of the characteristic of `K`, since the part of `E[N]` of order prime to the
characteristic is étale; this makes `N [0]` the kernel of an iterated relative Frobenius. It follows
that each of the three basic kinds of Drinfeld structure of level `N` on `E` exists and is unique:
the only Drinfeld basis of `E[N]` is the zero homomorphism, the only point of exact order `N` is
zero, and the only cyclic subgroup of order `N` is `N [0]`. The field `K` need not be perfect.

Suppose now that `E[p]` is connected for a prime `p`, that is, that `E` is supersingular at `p`.
Then `K` has characteristic `p`, every `E[p ^ n]` is connected, and `p ^ n [0]` is the kernel of
the `n`-fold relative Frobenius `F^n` of `E`. Hence this kernel is the unique finite subgroup scheme
of `E` of order `p ^ n`, and `E[p ^ n]` is the kernel of `F^{2n}`.

An ordinary elliptic curve over an algebraically closed field of characteristic `p` has a second
subgroup scheme of order `p`, which is étale, so supersingularity cannot be omitted.

## Main results

* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.IsSupersingular.eq_ker_zero_pow_finrank`: a closed
  subscheme of a connected `E[N]` is a multiple of the origin.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.IsSupersingular.eq_ker_zero_pow`: a finite subgroup
  scheme of order `N` is `N [0]` if `E[N]` is connected.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.IsSupersingular.charP`: a field over which some
  elliptic curve is supersingular at a prime `p` has characteristic `p`.
* `EllipticCurveGeom.IsSupersingular.exists_grpObj_isMonHom_and_isFinite_and_finrank_eq_iff`:
  the kernel of `F^n` is the unique finite subgroup scheme of order `p ^ n`.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.IsSupersingular.ker_torsionι_left_prime_pow`:
  `E[p ^ n]` is the kernel of `F^{2n}`.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.IsSupersingular.exists_prime_pow_eq`: if `E[N]` is
  connected and `N` is neither `0` nor `1`, then `N` is a power of the characteristic.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.IsSupersingular.isDrinfeldBasis_iff`,
  `TauCeti.AlgebraicGeometry.EllipticCurveGeom.IsSupersingular.isOfExactOrder_iff` and
  `TauCeti.AlgebraicGeometry.EllipticCurveGeom.IsSupersingular.isCyclicSubgroup_iff`: the
  Drinfeld bases, points of exact order `N` and cyclic subgroups of order `N` if `E[N]` is
  connected.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  108, Princeton University Press, 1985, 5.3.1.
-/

public section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry MonObj

universe u

namespace TauCeti.AlgebraicGeometry.EllipticCurveGeom

variable {K : Type u} [Field K] {E : EllipticCurveGeom (Spec (.of K))}

namespace IsSupersingular

/-! ### Finite subschemes and level structures when `E[N]` is connected -/

section Connected

variable {N : ℕ} [NeZero N] {I : E.carrier.IdealSheafData}

/-- If `E[N]` is connected and `N ≠ 0`, then `E[N]` has at most one point: it is finite over the
field, hence discrete. -/
theorem subsingleton_torsion (h : E.IsSupersingular N) : Subsingleton (E.torsion N).X.left :=
  have : ConnectedSpace (E.torsion N).X.left := isSupersingular_iff.mp h
  have : IsLocallyArtinian (E.torsion N).X.left := .of_locallyQuasiFinite (E.torsion N).X.hom
  subsingleton_of_preconnected_totallyDisconnected

/-- If `E[N]` is connected and `N ≠ 0`, then zero is the only `K`-point of `E` killed by `N`. -/
theorem eq_one_of_pow_eq_one (h : E.IsSupersingular N)
    {x : 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk E.structureMap} (hx : x ^ N = 1) : x = 1 := by
  have := h.subsingleton_torsion
  have hy := (E.comp_mulBy x N).trans ((zpow_natCast x N).trans hx)
  let p : Spec (.of K) := default
  refine (left_apply_eq_iff_eq x 1 p).mp ?_
  have := congrArg (E.torsionι N).left (Subsingleton.elim ((torsionLift x hy).left p)
    ((1 : 𝟙_ (Over (Spec (.of K))) ⟶ (E.torsion N).X).left p))
  simpa only [← Scheme.Hom.comp_apply, ← Over.comp_left, torsionLift_torsionι, one_comp] using this

/-- If `E[N]` is connected and `N ≠ 0`, then `E[N]` is supported at the origin of `E`. -/
theorem coe_support_ker_torsionι_left (h : E.IsSupersingular N) :
    ((Scheme.Hom.ker (Y := E.carrier) (E.torsionι N).left).support : Set E.carrier) =
      Set.range E.zero := by
  have := h.subsingleton_torsion
  have h1 : (1 : 𝟙_ (Over (Spec (.of K))) ⟶ (E.torsion N).X).left ≫ (E.torsionι N).left =
      E.zero := by
    rw [← Over.comp_left, one_comp, hom_one_left]
    simp
  rw [Scheme.Hom.support_ker, (E.torsionι N).left.isClosedEmbedding.isClosed_range.closure_eq]
  refine Set.Subset.antisymm ?_ ?_ <;> rintro _ ⟨q, rfl⟩
  · exact ⟨default, by rw [← h1, Scheme.Hom.comp_apply]; exact congrArg _ (Subsingleton.elim _ _)⟩
  · exact ⟨(1 : 𝟙_ (Over (Spec (.of K))) ⟶ (E.torsion N).X).left q, by
      rw [← Scheme.Hom.comp_apply, h1]⟩

omit [NeZero N] in
/-- **If `E[N]` is connected and `N ≠ 1`, then `N = 0` in the field.** Otherwise `E[N]` is étale,
hence reduced, and being supported at the origin it is the origin, of rank one instead of
`N ^ 2`. -/
theorem natCast_eq_zero (h : E.IsSupersingular N) (hN : N ≠ 1) : (N : K) = 0 := by
  by_contra hK
  have : NeZero N := ⟨by rintro rfl; simp at hK⟩
  have : Etale (E.torsion N).X.hom := E.etale_torsion_hom (by exact_mod_cast hK)
  have : IsReduced (E.torsion N).X.left := (E.torsion N).X.hom.isReduced_of_smooth
  have hsupp := h.coe_support_ker_torsionι_left
  rw [Scheme.Hom.support_ker] at hsupp
  have hker : (E.torsionι N).left.ker = E.zero.ker := by
    rw [Scheme.Hom.ker_eq_vanishingIdeal_closure_range,
      Scheme.Hom.ker_eq_vanishingIdeal_closure_range E.zero]
    refine congrArg _ (TopologicalSpace.Closeds.ext (hsupp.trans ?_))
    exact E.zero.isClosedEmbedding.isClosed_range.closure_eq.symm
  have hr := finrank_torsion_hom E (n := N) (by exact_mod_cast NeZero.ne N) default
  have hr' : ((E.torsionι N).left.ker.subschemeι ≫ E.structureMap).finrank default = 1 := by
    rw [hker, Scheme.Hom.finrank_ker_comp_eq_one_of_comp_eq_id E.zero E.zero_comp, Pi.one_apply]
  rw [subschemeι_ker_torsionι_left_structureMap, Scheme.Hom.finrank_comp_left_of_isIso, hr,
    Int.natAbs_natCast] at hr'
  exact hN (by simpa using hr')

/-- **A closed subscheme of a connected `E[N]` is a multiple of the origin**: its ideal sheaf is
the power of that of the zero section whose exponent is the rank of the subscheme over the field.
The order on ideal sheaves reverses containment, so `hI` says that `I` cuts out a closed subscheme
of `E[N]`. -/
theorem eq_ker_zero_pow_finrank (h : E.IsSupersingular N) (hI : (E.torsionι N).left.ker ≤ I)
    (s : Spec (.of K)) : I = E.zero.ker ^ (I.subschemeι ≫ E.structureMap).finrank s := by
  refine Scheme.IdealSheafData.eq_ker_pow_finrank_of_support_subset_range E.zero_comp ?_ s
  rw [← h.coe_support_ker_torsionι_left]
  exact Scheme.IdealSheafData.support_antitone hI

/-- **A connected `E[N]` is `N ^ 2 [0]`**, as a closed subscheme of `E`. -/
theorem ker_torsionι_left (h : E.IsSupersingular N) :
    (E.torsionι N).left.ker = E.zero.ker ^ N ^ 2 := by
  have hr := finrank_torsion_hom E (n := N) (by exact_mod_cast NeZero.ne N) default
  rw [h.eq_ker_zero_pow_finrank le_rfl default, subschemeι_ker_torsionι_left_structureMap,
    Scheme.Hom.finrank_comp_left_of_isIso, hr, Int.natAbs_natCast]

omit [NeZero N] in
/-- **If `E[N]` is connected, a finite subgroup scheme of order `N` is `N [0]`.** It is killed by
`N`, hence contained in `E[N]`. -/
theorem eq_ker_zero_pow (h : E.IsSupersingular N)
    (hgrp : ∃ _ : GrpObj (Over.mk (I.subschemeι ≫ E.structureMap)),
      IsMonHom (Over.homMk I.subschemeι :
        Over.mk (I.subschemeι ≫ E.structureMap) ⟶ Over.mk E.structureMap))
    (hfinite : IsFinite (I.subschemeι ≫ E.structureMap))
    (hN : ∀ s, (I.subschemeι ≫ E.structureMap).finrank s = N) : I = E.zero.ker ^ N := by
  have ⟨_, _⟩ := hgrp
  have : NeZero N := ⟨by
    have := Scheme.Hom.one_le_finrank_map (I.subschemeι ≫ E.structureMap)
      ((η[Over.mk (I.subschemeι ≫ E.structureMap)]).left (default : Spec (.of K)))
    rw [hN] at this
    omega⟩
  have := h.eq_ker_zero_pow_finrank (ker_torsionι_le_of_subschemeι_comp_mulBy
    (subschemeι_comp_mulBy_of_finrank hgrp hfinite inferInstance hN)) default
  rwa [hN] at this

/-- **The only Drinfeld basis of a connected `E[N]` is the zero homomorphism.** It is a Drinfeld
basis because `E[N]` is the origin counted `N ^ 2` times. -/
theorem isDrinfeldBasis_iff (h : E.IsSupersingular N)
    {φ : Multiplicative (ZMod N × ZMod N) →*
      (𝟙_ (Over (Spec (.of K))) ⟶ Over.mk E.structureMap)} :
    E.IsDrinfeldBasis N φ ↔ φ = 1 := by
  refine ⟨fun _ ↦ MonoidHom.ext fun a ↦ h.eq_one_of_pow_eq_one ?_, ?_⟩
  · simpa using (range_le_ker_mulBy φ) ⟨a, rfl⟩
  · rintro rfl
    rw [EllipticCurveGeom.isDrinfeldBasis_iff, ← E.ker_torsionι_left, h.ker_torsionι_left]
    simp [pointsDivisor_def, hom_one_left, sq]

omit [NeZero N] in
/-- **If `E[N]` is connected and `N` is neither `0` nor `1`, then `N` is a power of the
characteristic of the field**, which is therefore positive. -/
theorem exists_prime_pow_eq (h : E.IsSupersingular N) (h0 : N ≠ 0) (h1 : N ≠ 1) :
    ∃ p n : ℕ, p.Prime ∧ CharP K p ∧ p ^ n = N := by
  obtain ⟨p, _⟩ := CharP.exists K
  have hp : p.Prime := (CharP.char_is_prime_or_zero K p).resolve_right fun hp ↦
    h0 (zero_dvd_iff.mp (hp ▸ (CharP.cast_eq_zero_iff K p N).mp (h.natCast_eq_zero h1)))
  obtain ⟨n, m, hm, hN⟩ := Nat.exists_eq_pow_mul_and_not_dvd h0 p hp.ne_one
  -- the part `m` of `N` prime to `p` is `1`, as `E[m]` is connected and `m` is nonzero in `K`
  have hm1 : m = 1 := by
    by_contra hm1
    exact hm ((CharP.cast_eq_zero_iff K p m).mp
      ((h.of_dvd h0 (hN ▸ dvd_mul_left m _)).natCast_eq_zero hm1))
  exact ⟨p, n, hp, ‹_›, by simpa [hm1] using hN.symm⟩

/-- **The only rational point of exact order `N` is zero** if `E[N]` is connected. -/
theorem isOfExactOrder_iff (h : E.IsSupersingular N)
    {P : 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk E.structureMap} :
    E.IsOfExactOrder P N ↔ P = 1 := by
  refine ⟨fun hP ↦ h.eq_one_of_pow_eq_one hP.pow_eq_one, ?_⟩
  rintro rfl
  rcases eq_or_ne N 1 with rfl | h1
  · exact isOfExactOrder_one_iff.mpr rfl
  · obtain ⟨p, n, hp, _, rfl⟩ := h.exists_prime_pow_eq (NeZero.ne N) h1
    have : Fact p.Prime := ⟨hp⟩
    exact E.isOfExactOrder_one_prime_pow p (Scheme.natCast_spec_eq_zero (.of K)) n

/-- **The only cyclic subgroup of order `N` is `N [0]`** if `E[N]` is connected. -/
theorem isCyclicSubgroup_iff (h : E.IsSupersingular N) :
    E.IsCyclicSubgroup I N ↔ I = E.zero.ker ^ N := by
  refine ⟨fun hI ↦ h.eq_ker_zero_pow hI.exists_grpObj_isMonHom hI.isFinite hI.finrank_eq, ?_⟩
  rintro rfl
  simpa using (h.isOfExactOrder_iff.mpr rfl).isCyclicSubgroup_multiplesDivisor

end Connected

/-! ### Characteristic `p` -/

section Frobenius

variable {p : ℕ} [Fact p.Prime] {I : E.carrier.IdealSheafData}

/-- **A field over which an elliptic curve is supersingular at a prime `p` has characteristic
`p`.** -/
theorem charP (h : E.IsSupersingular p) : CharP K p :=
  (CharP.charP_iff_prime_eq_zero Fact.out).mpr (h.natCast_eq_zero (Fact.out : p.Prime).ne_one)

variable (hp : (p : Γ(Spec (.of K), ⊤)) = 0) (n : ℕ)

/-- **Uniqueness of the Frobenius kernel.** On a supersingular elliptic curve over a field of
characteristic `p`, a closed subscheme is a finite subgroup scheme of order `p ^ n` if and only if
it is the kernel of the `n`-fold relative Frobenius. -/
theorem exists_grpObj_isMonHom_and_isFinite_and_finrank_eq_iff (h : E.IsSupersingular p) :
    ((∃ _ : GrpObj (Over.mk (I.subschemeι ≫ E.structureMap)),
        IsMonHom (Over.homMk I.subschemeι :
          Over.mk (I.subschemeι ≫ E.structureMap) ⟶ Over.mk E.structureMap)) ∧
      IsFinite (I.subschemeι ≫ E.structureMap) ∧
      ∀ s, (I.subschemeι ≫ E.structureMap).finrank s = p ^ n) ↔
    I = (kernel.ι ((CommGrp.forget₂Grp (Over (Spec (.of K)))).map
      (E.iterateRelativeFrobenius p hp n))).hom.hom.left.ker := by
  rw [ker_kernel_ι_iterateRelativeFrobenius]
  refine ⟨fun ⟨hgrp, hfinite, hN⟩ ↦ (h.pow n).eq_ker_zero_pow hgrp hfinite hN, ?_⟩
  rintro rfl
  have hc := E.isCyclicSubgroup_ker_zero_pow p hp n
  exact ⟨hc.exists_grpObj_isMonHom, hc.isFinite, hc.finrank_eq⟩

/-- **`E[p ^ n]` is the kernel of `F^{2n}`** for a supersingular elliptic curve. -/
theorem ker_torsionι_left_prime_pow (h : E.IsSupersingular p) :
    (E.torsionι (p ^ n : ℕ)).left.ker =
      (kernel.ι ((CommGrp.forget₂Grp (Over (Spec (.of K)))).map
        (E.iterateRelativeFrobenius p hp (2 * n)))).hom.hom.left.ker := by
  rw [ker_kernel_ι_iterateRelativeFrobenius, (h.pow n).ker_torsionι_left, ← pow_mul, mul_comm]

end Frobenius

end IsSupersingular

end TauCeti.AlgebraicGeometry.EllipticCurveGeom
