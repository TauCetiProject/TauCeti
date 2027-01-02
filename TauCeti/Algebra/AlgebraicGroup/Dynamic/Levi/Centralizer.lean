/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Representability
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Centralizer.Basic
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Order
import TauCeti.Algebra.Polynomial.Laurent.Detection

/-!
# Dynamic Levi subgroups are cocharacter centralizers

The dynamic Levi of a cocharacter is the scheme-theoretic centralizer of that cocharacter.
Its defining Hopf ideal, obtained by intersecting the two opposite dynamic parabolics,
agrees with the coefficient ideal defining the centralizer of the multiplicative group.
The equality retains the full closed subgroup scheme structure, including infinitesimals.

The comparison uses all commutative value algebras, including nonreduced ones, and requires
neither an injective cocharacter nor smoothness or finite type. Centralizer calculations can
therefore be used for the represented dynamic Levi without comparing their defining equations
again. For points with values in a domain it is enough to commute with the values of the cocharacter
at infinitely many units (`BialgHom.mem_levi_of_infinite_commute_pointsHom`). In particular the
Levi consists of the points that commute with one value `l(c)`, if `c` has infinite order, and
multiplying `l(c)` by a central point does not change this
(`BialgHom.commute_iff_mem_levi_of_isCentralPoint`).

Every dynamic Levi contains the center (`BialgHom.mem_levi_of_isCentralPoint`), and it is the
whole group exactly when the cocharacter is central
(`BialgHom.leviDefiningHopfIdeal_eq_bot_iff_isCentralPoint`). In that case the dynamic parabolic is
also the whole group (`BialgHom.parabolicDefiningHopfIdeal_eq_bot_of_isCentralPoint`).

If a cocharacter factors through a commutative closed subgroup, then its dynamic Levi contains this
subgroup (`BialgHom.leviDefiningHopfIdeal_le_ker_of_isCocomm`). So two cocharacters that factor
through a commutative closed subgroup commute: each factors through the dynamic Levi of the other.
Two commuting cocharacters with commutative dynamic Levis have the same dynamic Levi
(`BialgHom.leviDefiningHopfIdeal_eq_of_isCocomm`).

In particular the cocharacter takes its values in its own dynamic Levi
(`BialgHom.leviCocharacter`), and they are central there
(`BialgHom.isCentralPoint_pointsHom_leviCocharacter`).

The Laurent and group-algebra presentations of the multiplicative group are identified by
Mathlib's `AddMonoidAlgebra.toMultiplicativeBialgEquiv`. The two central inputs are the
universal-point criterion for the centralizer and the generic-conjugation definition of
the dynamic Levi.

## References

* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, §2.1.
* J. S. Milne, *Algebraic Groups* (2017), Chapter 13.
-/

public section

open WithConv

namespace BialgHom

open TauCeti TauCeti.Cocharacter

universe u v w

variable {R : Type u} {H : Type v} {A : Type w} [CommRing R] [CommRing H] [HopfAlgebra R H]
  [CommRing A] [Algebra R A]

/-- Killing the scheme-theoretic centralizer ideal of a cocharacter is equivalent to
membership in its dynamic Levi, including over nonreduced value algebras. -/
theorem centralizerHopfIdeal_toMultiplicative_comp_le_ker_iff
    (l : H →ₐc[R] LaurentPolynomial R) (g : WithConv (H →ₐ[R] A)) :
    (centralizerHopfIdeal
        ((AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).toBialgHom.comp l)).toIdeal ≤
        RingHom.ker (g.ofConv : H →+* A) ↔ g ∈ levi A l := by
  let e := AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ
  constructor
  · intro hg
    let t : WithConv (MonoidAlgebra R (Multiplicative ℤ) →ₐ[R] LaurentPolynomial A) :=
      toConv ((laurentEval (R := R) (LaurentPolynomial.genericUnit A)).comp
        e.symm.toAlgEquiv.toAlgHom)
    have ht : mapDomain (e.toBialgHom.comp l) t = genericPoint A l := by
      rw [genericPoint_eq_pointsHom, pointsHom_apply]
      ext h
      simp [t, mapDomain_apply]
    have hc := commute_mapValue_mapDomain_of_centralizerHopfIdeal_le_ker
      (e.toBialgHom.comp l) hg
      (IsScalarTower.toAlgHom R A (LaurentPolynomial A)) t
    have hconst : AlgHom.mapValue (IsScalarTower.toAlgHom R A (LaurentPolynomial A)) g =
        Cocharacter.constPoint A g := by
      rw [constPoint_apply, AlgHom.mapValue_apply]
    rw [ht, hconst] at hc
    rw [mem_levi_iff, conjugate_apply]
    exact (mul_inv_eq_iff_eq_mul).mpr hc.symm.eq
  · intro hg
    rw [centralizerHopfIdeal_le_ker_iff]
    intro B _ _ φ t
    have hvalue : mapDomain (e.toBialgHom.comp l) t =
        pointsHom B l (laurentEvalEquiv.symm (t.ofConv.comp e.toAlgEquiv.toAlgHom)) := by
      rw [pointsHom_apply, laurentEval_laurentEvalEquiv_symm]
      ext h
      simp [mapDomain_apply]
    rw [hvalue]
    exact commute_pointsHom_of_mem_levi l (levi_le_comap φ hg) _

/-- A point with values in a domain `A` lies in the dynamic Levi of a cocharacter as soon as it
commutes with the values of the cocharacter at infinitely many units of `A`. -/
theorem mem_levi_of_infinite_commute_pointsHom [IsDomain A]
    (l : H →ₐc[R] LaurentPolynomial R) {g : WithConv (H →ₐ[R] A)}
    (h : {t : Aˣ | Commute g (pointsHom A l t)}.Infinite) : g ∈ levi A l := by
  refine mem_levi_iff.mpr (WithConv.ext (AlgHom.ext fun a ↦ ?_))
  -- Both sides are Laurent polynomials over `A`; compare their values at the given units.
  refine RingHom.laurent_eval₂_family_injective (RingHom.id A) Function.injective_id
    (Subtype.val : {t : Aˣ | Commute g (pointsHom A l t)} → Aˣ) (by rwa [Subtype.range_coe])
    (funext fun ⟨t, ht⟩ ↦ ?_)
  have ha : laurentEval (R := A) t ((conjugate A l g).ofConv a) = g.ofConv a := by
    rw [← l.ofConv_pointsHom_mul_mul_inv_apply, ht.symm.eq, mul_inv_cancel_right]
  rw [laurentEval_eq_eval₂] at ha
  simpa [constPoint_apply] using ha

/-- **The centralizer of a value of a cocharacter, up to a central point.** Let the point `s` agree
with `l(c)` up to a central point, where `c` has infinite order. Then a point with values in the
same domain commutes with `s` exactly when it lies in the dynamic Levi of `l`. -/
theorem commute_iff_mem_levi_of_isCentralPoint [IsDomain A] (l : H →ₐc[R] LaurentPolynomial R)
    {s g : WithConv (H →ₐ[R] A)} {c : Aˣ} (hc : ¬IsOfFinOrder c)
    (hs : HopfAlgebra.IsCentralPoint (s * (pointsHom A l c)⁻¹)) :
    Commute g s ↔ g ∈ levi A l := by
  have key : Commute g s ↔ Commute g (pointsHom A l c) := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · simpa using ((hs.commute g).symm.inv_right).mul_right h
    · simpa using (hs.commute g).symm.mul_right h
  rw [key]
  refine ⟨fun h ↦ ?_, fun h ↦ l.commute_pointsHom_of_mem_levi h c⟩
  refine l.mem_levi_of_infinite_commute_pointsHom (Set.infinite_range_of_injective
    (injective_zpow_iff_not_isOfFinOrder.mpr hc) |>.mono ?_)
  rintro _ ⟨n, rfl⟩
  simpa using h.zpow_right n

/-- **Dynamic Levi subgroups are scheme-theoretic centralizers.** The intersection of the
opposite dynamic parabolics is cut out by the centralizer ideal of the cocharacter.
No injectivity, finite-type or smoothness hypothesis on the cocharacter or group is needed. -/
theorem leviDefiningHopfIdeal_eq_centralizerHopfIdeal
    (l : H →ₐc[R] LaurentPolynomial R) :
    leviDefiningHopfIdeal l = centralizerHopfIdeal
      ((AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).toBialgHom.comp l) := by
  apply HopfIdeal.eq_of_forall_quotientPointsSubgroup_eq
    (H := _root_.CommHopfAlgCat.of R H)
  intro A
  ext g
  rw [quotientPointsSubgroup_leviDefiningHopfIdeal,
    CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
  rw [← centralizerHopfIdeal_toMultiplicative_comp_le_ker_iff]
  exact ⟨fun h x hx ↦ h (HopfIdeal.mem_toIdeal.mp hx),
    fun h x hx ↦ h x (HopfIdeal.mem_toIdeal.mpr hx)⟩

/-- **A cocharacter is central exactly when its dynamic Levi is the whole group.** -/
theorem leviDefiningHopfIdeal_eq_bot_iff_isCentralPoint (l : H →ₐc[R] LaurentPolynomial R) :
    leviDefiningHopfIdeal l = ⊥ ↔ HopfAlgebra.IsCentralPoint (toConv l.toAlgHom) := by
  rw [l.leviDefiningHopfIdeal_eq_centralizerHopfIdeal,
    centralizerHopfIdeal_eq_bot_iff_isCentralPoint, HopfAlgebra.isCentralPoint_bialgEquiv_comp_iff]

/-- The dynamic parabolic subgroup of a central cocharacter is the whole group. -/
theorem parabolicDefiningHopfIdeal_eq_bot_of_isCentralPoint {l : H →ₐc[R] LaurentPolynomial R}
    (hl : HopfAlgebra.IsCentralPoint (toConv l.toAlgHom)) : parabolicDefiningHopfIdeal l = ⊥ :=
  le_bot_iff.mp <| (parabolicDefiningHopfIdeal_le_leviDefiningHopfIdeal l).trans
    (l.leviDefiningHopfIdeal_eq_bot_iff_isCentralPoint.mpr hl).le

/-- Every dynamic Levi contains the center: a central point lies in `Z(l)`. -/
theorem mem_levi_of_isCentralPoint (l : H →ₐc[R] LaurentPolynomial R) {g : WithConv (H →ₐ[R] A)}
    (hg : HopfAlgebra.IsCentralPoint g) : g ∈ levi A l := by
  have h := (hg.commute_mapValue (IsScalarTower.toAlgHom R A (LaurentPolynomial A))
    (genericPoint A l)).eq
  rw [AlgHom.mapValue_apply, ← constPoint_apply] at h
  rw [mem_levi_iff, conjugate_apply, mul_inv_eq_iff_eq_mul]
  exact h.symm

/-- **A commutative closed subgroup centralizes the cocharacters through it**: if the cocharacter
`l` and the point `m` of `G` factor through the commutative closed subgroup cut out by `I`, then `m`
factors through the dynamic Levi `Z(l)`. For a second cocharacter `m`, regarded as a point with
values in the Laurent polynomials, this says that `l` and `m` commute. -/
theorem leviDefiningHopfIdeal_le_ker_of_isCocomm {I : HopfIdeal R H}
    [Coalgebra.IsCocomm R (H ⧸ I.toIdeal)] {l : H →ₐc[R] LaurentPolynomial R} {m : H →ₐ[R] A}
    (hl : I.toIdeal ≤ RingHom.ker l.toAlgHom.toRingHom)
    (hm : I.toIdeal ≤ RingHom.ker m.toRingHom) :
    (leviDefiningHopfIdeal l).toIdeal ≤ RingHom.ker m.toRingHom := by
  obtain ⟨y, hy⟩ := (HopfIdeal.mem_range_mapDomain_mkBialgHom_iff (g := toConv m) I).mpr hm
  -- In the coordinate ring of the subgroup, every point commutes with `l`.
  have h := (mem_levi_iff_of_surjective (Bialgebra.Quotient.mkBialgHom I.toIdeal)
    Ideal.Quotient.mk_surjective (Bialgebra.Quotient.liftBialgHom I.toIdeal l hl) y).mp
      (levi_eq_top.ge (Subgroup.mem_top _))
  rwa [hy, Bialgebra.Quotient.liftBialgHom_comp_mkBialgHom, mem_levi_iff_toIdeal_le_ker] at h

/-- **Commuting cocharacters with commutative dynamic Levis have the same dynamic Levi.** The
hypothesis `h` says that `m` factors through `Z(l)`, that is, that `l` and `m` commute. -/
theorem leviDefiningHopfIdeal_eq_of_isCocomm {l m : H →ₐc[R] LaurentPolynomial R}
    [Coalgebra.IsCocomm R (H ⧸ (leviDefiningHopfIdeal l).toIdeal)]
    [Coalgebra.IsCocomm R (H ⧸ (leviDefiningHopfIdeal m).toIdeal)]
    (h : (leviDefiningHopfIdeal l).toIdeal ≤ RingHom.ker m.toAlgHom.toRingHom) :
    leviDefiningHopfIdeal m = leviDefiningHopfIdeal l := by
  -- The projection to the coordinate ring of `Z(l)` is a point of `G` through `Z(l)`.
  have key {l m : H →ₐc[R] LaurentPolynomial R}
      [Coalgebra.IsCocomm R (H ⧸ (leviDefiningHopfIdeal l).toIdeal)]
      (h : (leviDefiningHopfIdeal l).toIdeal ≤ RingHom.ker m.toAlgHom.toRingHom) :
      (leviDefiningHopfIdeal m).toIdeal ≤ (leviDefiningHopfIdeal l).toIdeal := by
    have hker := Bialgebra.Quotient.ker_mkBialgHom (R := R) (leviDefiningHopfIdeal l).toIdeal
    exact (leviDefiningHopfIdeal_le_ker_of_isCocomm h hker.ge).trans hker.le
  exact le_antisymm (key h) (key (leviDefiningHopfIdeal_le_ker_symm h))

/-- The cocharacter `l` as a cocharacter of its dynamic Levi `Z(l)`. -/
noncomputable def leviCocharacter (l : H →ₐc[R] LaurentPolynomial R) :
    H ⧸ (leviDefiningHopfIdeal l).toIdeal →ₐc[R] LaurentPolynomial R :=
  Bialgebra.Quotient.liftBialgHom (leviDefiningHopfIdeal l).toIdeal l l.leviDefiningHopfIdeal_le_ker

/-- Composing `l.leviCocharacter` with the inclusion `Z(l) → G` gives back `l`. -/
@[simp]
theorem leviCocharacter_comp_mkBialgHom (l : H →ₐc[R] LaurentPolynomial R) :
    l.leviCocharacter.comp (Bialgebra.Quotient.mkBialgHom (leviDefiningHopfIdeal l).toIdeal) = l :=
  Bialgebra.Quotient.liftBialgHom_comp_mkBialgHom _ l l.leviDefiningHopfIdeal_le_ker

/-- On the class of `h`, the cocharacter `l.leviCocharacter` takes the value `l h`. -/
@[simp]
theorem leviCocharacter_mk (l : H →ₐc[R] LaurentPolynomial R) (h : H) :
    l.leviCocharacter (Ideal.Quotient.mk (leviDefiningHopfIdeal l).toIdeal h) = l h :=
  Bialgebra.Quotient.liftBialgHom_mk _ l l.leviDefiningHopfIdeal_le_ker h

-- This is not a `simp` lemma: `BialgHom.mapDomain_apply` rewrites the left-hand side first.
/-- The points of `Z(l)` given by `l.leviCocharacter` are the values of `l`. -/
theorem mapDomain_mkBialgHom_pointsHom_leviCocharacter (l : H →ₐc[R] LaurentPolynomial R)
    (t : Aˣ) : mapDomain (Bialgebra.Quotient.mkBialgHom (leviDefiningHopfIdeal l).toIdeal)
      (pointsHom A l.leviCocharacter t) = pointsHom A l t := by
  rw [pointsHom_apply, pointsHom_apply, ← MonoidHom.comp_apply, ← mapDomain_comp,
    leviCocharacter_comp_mkBialgHom]

/-- **A cocharacter is central in its dynamic Levi**: its values over every algebra are central
points of `Z(l)`. -/
theorem isCentralPoint_pointsHom_leviCocharacter (l : H →ₐc[R] LaurentPolynomial R) (t : Aˣ) :
    HopfAlgebra.IsCentralPoint (pointsHom A l.leviCocharacter t) := by
  refine (HopfAlgebra.isCentralPoint_def _).mpr fun B _ _ φ h ↦ ?_
  let π := Bialgebra.Quotient.mkBialgHom (R := R) (leviDefiningHopfIdeal l).toIdeal
  -- The inclusion of `Z(l)(B)` in `G(B)` is injective, and its values are points of the Levi.
  refine (commute_map_iff (mapDomain_injective_of_surjective (A := B) π
    Ideal.Quotient.mk_surjective)).mp ?_
  have hmem : mapDomain π h ∈ levi B l := by
    rw [← quotientPointsSubgroup_leviDefiningHopfIdeal l (.of R B),
      CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
    exact (HopfIdeal.mem_range_mapDomain_mkBialgHom_iff _).mp ⟨h, rfl⟩
  rw [mapValue_pointsHom, l.mapDomain_mkBialgHom_pointsHom_leviCocharacter]
  exact (l.commute_pointsHom_of_mem_levi hmem _).symm

end BialgHom
