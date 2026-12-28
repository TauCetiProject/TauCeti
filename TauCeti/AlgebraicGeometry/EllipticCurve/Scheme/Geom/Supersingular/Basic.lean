/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.FieldPoints.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Supersingular
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Section
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.MulBy.Finite
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.MulBy.Rank
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Torsion.Etale.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Geometrically.Reduced
import TauCeti.AlgebraicGeometry.RationalPoint.Geometric

/-!
# Supersingular elliptic curves over a field

An elliptic curve `E` over a field `K` is **supersingular at `p`** when the finite group scheme
`E[p]` is connected (`EllipticCurveGeom.IsSupersingular`). For `p` the characteristic of `K` this
is the connected case of the connected–étale dichotomy of `E[p]`: the curve is supersingular when
`E[p]` is infinitesimal, and ordinary otherwise. The definition is intrinsic to the group scheme
and uses no Weierstrass equation.

`E[p]` is finite over `K` for `p ≠ 0`, with the rational point `0`. Such a scheme is connected
exactly when it has a single point, and then that point is `0`, whose residue field is `K`; so
`E[p]` is connected exactly when it has no point with values in an algebraically closed field
other than `0` (`EllipticCurveGeom.isSupersingular_iff_of_isPullback`). These points are read on
any elliptic curve `E'` over an algebraically closed field `Ω` which is a base change of `E`.

For the curve of an elliptic Weierstrass equation `W`, the base change of its projective model to
the algebraic closure of `K` is the projective model of `W` there, and the points of `E[p]` with
values in it are the `p`-torsion points of `W` over the algebraic closure. Hence `E[p]` is connected
exactly when `W` is supersingular at `p` in the sense of `WeierstrassCurve.IsSupersingular`
(`WeierstrassCurve.isSupersingular_toEllipticCurveGeom_iff`). The comparison holds over imperfect
fields too: both sides read the points over an algebraic closure, as they must. Over `𝔽₂(t)` the
curve `y² + xy = x³ + t` is ordinary, and its point `(0, √t)` of order two is defined only over
the purely inseparable extension `𝔽₂(√t)`; there `E[2]` has two points, so it is not connected.

For `p = 0` the definition is the connectedness of `E[0] = E`, which holds, while no curve is
supersingular at `0` in the sense of `WeierstrassCurve.IsSupersingular`; the comparison needs
`p ≠ 0`.

## Main definitions

* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.IsSupersingular`: `E[p]` is connected.

## Main results

* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.isSupersingular_iff_of_isPullback`: for `p ≠ 0`,
  `E` is supersingular at `p` if and only if `E'[p]` has no point with values in `Ω` other than
  zero, for a base change `E'` of `E` to an algebraically closed field `Ω`.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.isSupersingular_iff_of_isAlgClosed`: the case
  where `K` itself is algebraically closed.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.isSupersingular_pow_iff`: for `n ≠ 0`, `E[p ^ n]` is
  connected if and only if `E[p]` is.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.IsSupersingular.coe_support_ker_torsionι_left`: for
  `N ≠ 0`, a connected `E[N]` is supported at the origin of `E`.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.IsSupersingular.exists_prime_pow_eq`: if `E[N]` is
  connected and `N` is neither `0` nor `1`, then `N` is a power of the characteristic.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.IsSupersingular.charP`: a field over which some
  elliptic curve is supersingular at a prime `p` has characteristic `p`.
* `WeierstrassCurve.isSupersingular_toEllipticCurveGeom_iff`: for `p ≠ 0`, the elliptic curve of
  an elliptic Weierstrass equation `W` is supersingular at `p` if and only if `W` is.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], V.3.1.
-/

public section

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory MonObj

universe u

namespace TauCeti.AlgebraicGeometry.EllipticCurveGeom

variable {K : Type u} [Field K]

/-- **A supersingular elliptic curve over a field.** An elliptic curve `E` over a field `K` is
supersingular at `p` when the finite group scheme `E[p]` is connected. For `p` the characteristic
of `K` this says that `E[p]` is infinitesimal. For `p ≠ 0` it says that `E[p]` has no nonzero point
over an algebraically closed field (`isSupersingular_iff_of_isPullback`); for the curve of a
Weierstrass equation it is supersingularity in the sense of `WeierstrassCurve.IsSupersingular`
(`WeierstrassCurve.isSupersingular_toEllipticCurveGeom_iff`). -/
def IsSupersingular (p : ℕ) (E : EllipticCurveGeom (Spec (.of K))) : Prop :=
  ConnectedSpace (E.torsion p).X.left

/-- An elliptic curve `E` over a field is supersingular at `p` exactly when `E[p]` is connected. -/
theorem isSupersingular_iff {p : ℕ} {E : EllipticCurveGeom (Spec (.of K))} :
    E.IsSupersingular p ↔ ConnectedSpace (E.torsion p).X.left :=
  Iff.rfl

variable {Ω : Type u} [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] {E : EllipticCurveGeom (Spec (.of K))}
  {E' : EllipticCurveGeom (Spec (.of Ω))} {g : E'.carrier ⟶ E.carrier}

/-- **Supersingularity is read on geometric points.** Let `E'` be the base change of an elliptic
curve `E` over `K` to an algebraically closed field `Ω` over `K`, through a morphism `g : E' ⟶ E`
forming a pullback square over `Spec Ω ⟶ Spec K` and carrying zero to zero. For `p ≠ 0`, `E` is
supersingular at `p` if and only if the only point of `E'[p]` with values in `Ω` is zero. -/
theorem isSupersingular_iff_of_isPullback
    (hg : IsPullback g E'.structureMap E.structureMap
      (Spec.map (CommRingCat.ofHom (algebraMap K Ω))))
    (h0 : E'.zero ≫ g = Spec.map (CommRingCat.ofHom (algebraMap K Ω)) ≫ E.zero) {p : ℕ}
    (hp : p ≠ 0) :
    E.IsSupersingular p ↔ ∀ y : 𝟙_ (Over (Spec (.of Ω))) ⟶ (E'.torsion p).X, y = 1 := by
  have : IsFinite (E.torsion p).X.hom := E.isFinite_torsion_hom (by exact_mod_cast hp)
  have hs : (1 : 𝟙_ (Over (Spec (.of K))) ⟶ (E.torsion p).X).left ≫ (E.torsion p).X.hom = 𝟙 _ :=
    Over.w _
  rw [isSupersingular_iff,
    Scheme.Hom.connectedSpace_iff_forall_eq_comp_of_isAlgClosed (Ω := Ω) _ hs]
  set q := Spec.map (CommRingCat.ofHom (algebraMap K Ω))
  -- `E'[p]` is the base change of `E[p]` along `q`, through `t`
  set t := torsionMap p hg h0
  have ht : IsPullback t (E'.torsion p).X.hom (E.torsion p).X.hom q := isPullback_torsionMap p hg h0
  -- `t` carries the zero point of `E'[p]` to the zero point of `E[p]`
  have h1 := one_left_torsionMap (p : ℤ) hg h0
  refine ⟨fun h y ↦ Over.OverMorphism.ext (ht.hom_ext ?_ ?_), fun h a ha ↦ ?_⟩
  · rw [h1]
    exact h _ (by rw [Category.assoc, ht.w, ← Category.assoc, Over.w y]; simp)
  · simp only [Over.w]
  · -- `a` is the image under `t` of the point of `E'[p]` it defines, which is zero
    have hy := h (Over.homMk (ht.lift a (𝟙 _) (by simpa using ha)) (by simp))
    rw [← h1, ← ht.lift_fst a (𝟙 _) (by simpa using ha), ← hy]
    simp [t]

/-- **Supersingularity over an algebraically closed field.** For `p ≠ 0`, an elliptic curve `E`
over an algebraically closed field `K` is supersingular at `p` if and only if the only point of
`E[p]` with values in `K` is zero. -/
theorem isSupersingular_iff_of_isAlgClosed [IsAlgClosed K] {p : ℕ} (hp : p ≠ 0) :
    E.IsSupersingular p ↔ ∀ y : 𝟙_ (Over (Spec (.of K))) ⟶ (E.torsion p).X, y = 1 := by
  exact isSupersingular_iff_of_isPullback (g := 𝟙 _)
    (by rw [Spec.map_algebraMap_self]; exact IsPullback.of_id_fst) (by simp) hp

section Dvd

/-- **Supersingularity in terms of points of `E`.** For `p ≠ 0`, `E` is supersingular at `p` if and
only if zero is the only point of `E` killed by `p` with values in an algebraic closure of `K`. -/
theorem isSupersingular_iff_forall_pow_eq_one {p : ℕ} (hp : p ≠ 0) :
    E.IsSupersingular p ↔ ∀ x : 𝟙_ (Over (Spec (.of (AlgebraicClosure K)))) ⟶
      Over.mk (E.baseChange
        (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))).structureMap,
        x ^ p = 1 → x = 1 := by
  rw [isSupersingular_iff_of_isPullback (Ω := AlgebraicClosure K) (E.isPullback_baseChange _)
    (by simp) hp, forall_torsion_eq_one_iff]
  simp only [zpow_natCast]

/-- **`E[p ^ n]` is connected when `E[p]` is.** For a supersingular elliptic curve every `E[p ^ n]`
is connected. The case `n = 0` is included, `E[1]` being the zero section. -/
theorem IsSupersingular.pow {p : ℕ} (h : E.IsSupersingular p) (n : ℕ) :
    E.IsSupersingular (p ^ n) := by
  rcases eq_or_ne p 0 with rfl | hp
  · rcases eq_or_ne n 0 with rfl | hn
    · rw [pow_zero]
      exact (isSupersingular_iff_forall_pow_eq_one one_ne_zero).mpr fun x hx ↦ by simpa using hx
    · rwa [zero_pow hn]
  · rw [isSupersingular_iff_forall_pow_eq_one (pow_ne_zero n hp)]
    rw [isSupersingular_iff_forall_pow_eq_one hp] at h
    induction n with
    | zero => simp
    | succ n ih => exact fun x hx ↦ ih x (h _ (by rwa [← pow_mul, ← pow_succ]))

/-- If `E[n]` is connected and `n ≠ 0`, then `E[m]` is connected for every divisor `m` of `n`. -/
theorem IsSupersingular.of_dvd {m n : ℕ} (h : E.IsSupersingular n) (hn : n ≠ 0) (hmn : m ∣ n) :
    E.IsSupersingular m := by
  rw [isSupersingular_iff_forall_pow_eq_one hn] at h
  exact (isSupersingular_iff_forall_pow_eq_one (ne_zero_of_dvd_ne_zero hn hmn)).mpr fun x hx ↦
    h x (orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_of_pow_eq_one hx).trans hmn))

/-- For `n ≠ 0`, `E[p ^ n]` is connected exactly when `E[p]` is. -/
@[simp]
theorem isSupersingular_pow_iff {p n : ℕ} (hn : n ≠ 0) :
    E.IsSupersingular (p ^ n) ↔ E.IsSupersingular p := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.pow n⟩
  rcases eq_or_ne p 0 with rfl | hp
  · rwa [zero_pow hn] at h
  · exact h.of_dvd (pow_ne_zero n hp) (dvd_pow_self p hn)

end Dvd

/-! ### The support of a connected `E[N]` and the characteristic of the field -/

namespace IsSupersingular

variable {N : ℕ} [NeZero N]

/-- If `E[N]` is connected and `N ≠ 0`, then the scheme `E[N]` has at most one point. -/
theorem subsingleton_torsion (h : E.IsSupersingular N) : Subsingleton (E.torsion N).X.left :=
  -- `E[N]` is finite over the field, hence discrete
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
/-- **If `E[N]` is connected and `N ≠ 1`, then `N = 0` in the field.** For `N ≠ 0` this says that
the characteristic of the field is positive and divides `N`. -/
theorem natCast_eq_zero (h : E.IsSupersingular N) (hN : N ≠ 1) : (N : K) = 0 := by
  -- otherwise `E[N]` is étale, hence reduced, and being supported at the origin it is the origin,
  -- of rank one instead of `N ^ 2`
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
  have hr := E.finrank_ker_torsionι_left (n := N) (by exact_mod_cast NeZero.ne N) default
  rw [hker, Scheme.Hom.finrank_ker_comp_eq_one_of_comp_eq_id E.zero E.zero_comp, Pi.one_apply,
    Int.natAbs_natCast] at hr
  exact hN (by simpa using hr.symm)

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

/-- **A field over which an elliptic curve is supersingular at a prime `p` has characteristic
`p`.** -/
theorem charP {p : ℕ} [Fact p.Prime] (h : E.IsSupersingular p) : CharP K p :=
  (CharP.charP_iff_prime_eq_zero Fact.out).mpr (h.natCast_eq_zero (Fact.out : p.Prime).ne_one)

end IsSupersingular

end TauCeti.AlgebraicGeometry.EllipticCurveGeom

namespace WeierstrassCurve

open TauCeti.AlgebraicGeometry

variable {K : Type u} [Field K] (W : WeierstrassCurve K) [W.IsElliptic]

/-- **The comparison of the two notions of supersingularity.** For an elliptic Weierstrass curve
`W` over a field `K` and `p ≠ 0`, the elliptic curve of the projective model of `W` is
supersingular at `p`, that is `E[p]` is connected, if and only if `W` is supersingular at `p`, that
is `W` has no nonzero `p`-torsion point over the algebraic closure of `K`. -/
theorem isSupersingular_toEllipticCurveGeom_iff {p : ℕ} (hp : p ≠ 0) :
    (toEllipticCurveGeom W).IsSupersingular p ↔ W.IsSupersingular p := by
  classical
  let φ := algebraMap K (AlgebraicClosure K)
  rw [EllipticCurveGeom.isSupersingular_iff_of_isPullback
    (W.isPullback_toEllipticCurveGeomIso_hom_projModelBaseChange φ)
    (W.zero_toEllipticCurveGeomIso_hom_projModelBaseChange φ) hp, isSupersingular_iff_forall]
  -- the points of `E[p]` over the algebraic closure are the `p`-torsion points of `W` there
  let e := (W.map φ).toEllipticCurveGeomTorsionPointsMulEquiv p
  refine ⟨fun h P hP ↦ ?_, fun h y ↦ e.injective ?_⟩
  · have := congrArg (fun y ↦ (e y).toAdd.val)
      (h (e.symm (.ofAdd ⟨P, AddSubgroup.torsionBy.nsmul_iff.mpr hP⟩)))
    simp only [MulEquiv.apply_symm_apply, toAdd_ofAdd, map_one, toAdd_one,
      ZeroMemClass.coe_zero] at this
    exact this
  · rw [map_one]
    exact Multiplicative.toAdd.injective
      (Subtype.ext (h _ (AddSubgroup.torsionBy.nsmul_iff.mp (e y).toAdd.property)))

end WeierstrassCurve
