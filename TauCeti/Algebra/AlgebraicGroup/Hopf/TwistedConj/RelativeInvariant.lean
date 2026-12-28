/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.TwistedCentralizer
public import TauCeti.Algebra.AlgebraicGroup.Hopf.TwistedConj
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.PointCentralizer
import TauCeti.Algebra.Group.Conj
import TauCeti.GroupTheory.FixedSubgroup.Orbit.Fiber

/-!
# The relative invariant of an element of a twisted centralizer

Let `G = Spec H` be an affine group over a commutative ring `R`, let `A` be a commutative
`R`-algebra with an endomorphism `σ`, and let `b` be an element of `G(A)`. The twisted centralizer
`J_b` is the group of the elements `x` of `G(A)` with `x * b = b * σ(x)`.

Let `g` be an element of `G(R)` with centralizer `Z`, and let `x = y * g * y⁻¹` be a conjugate of
`g` in `G(A)` that lies in `J_b`. Then `y⁻¹ * b * σ(y)` lies in `Z(A)`. Its `σ`-conjugacy class does
not depend on `y`. It is the *relative invariant* of `x`, an element of the set of `σ`-conjugacy
classes of `Z(A)` that maps to the class of `b` in the set of `σ`-conjugacy classes of `G(A)`. Two
elements have the same relative invariant exactly when they are conjugate in `J_b`, and every class
of `Z(A)` over the class of `b` occurs.

This is the case of points of affine groups of the statement
`MonoidHom.TwistedConjClasses.conjClassesFiberEquiv` for abstract groups.

## Main definitions

* `AlgHom.relativeInvariantEquiv`: the bijection from the conjugacy classes of `J_b` in the
  conjugacy class of `g` to the fibre over the class of `b`.
* `AlgHom.relativeInvariant`: the relative invariant of an element of `J_b`.

## Main results

* `AlgHom.relativeInvariant_eq_mk`: its value, for every conjugator `y`.
* `AlgHom.mapDomain_relativeInvariant`: it maps to the class of `b`.
* `AlgHom.relativeInvariant_eq_relativeInvariant_iff`: it separates the conjugacy classes of `J_b`.
* `AlgHom.exists_relativeInvariant_eq`: every element of the fibre is a relative invariant.
* `AlgHom.relativeInvariant_twistedCentralizerCongr`: its invariance under a change of `b` in its
  class.
* `AlgHom.relativeInvariant_eq_mk_one`: for `b = 1` the relative invariant of `g` is trivial.

## References

* D. Hansen, T. Kaletha, J. Weinstein, *On the Kottwitz conjecture for local shtuka spaces*,
  Forum Math. Pi 10 (2022), Definition 3.2.2, Fact 3.2.3 and Remark 3.2.5.
* C. Fu, *Stability of elliptic Fargues–Scholze L-packets*, arXiv:2501.00652, Lemma 4.2.7.
-/

public section

open TauCeti TauCeti.HopfIdeal WithConv

namespace AlgHom

variable {R H A : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H] [CommRing A] [Algebra R A]
  (σ : A →ₐ[R] A) (g : WithConv (H →ₐ[R] R)) (b : WithConv (H →ₐ[R] A))

private theorem range_mapDomain_mkPointCentralizer_singleton :
    (BialgHom.mapDomain (A := A) (mkPointCentralizer {g})).range =
      Subgroup.centralizer {mapValue (H := H) (Algebra.ofId R A) g} := by
  rw [range_mapDomain_mkPointCentralizer, Set.image_singleton]

private theorem twistedCentralizer_eq :
    twistedCentralizer σ b = fixedSubgroup
      ((MulAut.conj b).toMonoidHom.comp (mapValue σ) : WithConv (H →ₐ[R] A) →* _) :=
  twistedCentralizer_eq_fixedSubgroup σ b

/-- **Relative invariants as a bijection.** The conjugacy classes of the twisted centralizer of `b`
that lie in the conjugacy class of `g` in `G(A)` correspond to the `σ`-conjugacy classes of the
points of the centralizer of `g` that map to the class of `b`. The class of `y * g * y⁻¹`
corresponds to the class of `y⁻¹ * b * σ(y)`. -/
noncomputable def relativeInvariantEquiv :
    {q : ConjClasses (twistedCentralizer σ b) //
      ConjClasses.map (twistedCentralizer σ b).subtype q =
        ConjClasses.mk (mapValue (Algebra.ofId R A) g)} ≃
    {c : σ.TwistedConjClasses (CommHopfAlgCat.quotient (.of R H) (pointCentralizer {g})) //
      TwistedConjClasses.mapDomain σ (mkPointCentralizer {g}) c = .mk (mapValue σ) b} :=
  ((MulEquiv.subgroupCongr (twistedCentralizer_eq σ b)).conjClassesEquiv.subtypeEquiv
    fun q ↦ by
      obtain ⟨x, rfl⟩ := ConjClasses.exists_rep q
      rw [MulEquiv.conjClassesEquiv_mk, ConjClasses.map_mk, ConjClasses.map_mk,
        Subgroup.subtype_apply, Subgroup.subtype_apply, MulEquiv.subgroupCongr_apply]).trans <|
  (MonoidHom.TwistedConjClasses.conjClassesFiberEquiv (G := WithConv (H →ₐ[R] A))
    (σ := mapValue σ) (mapValue_mapValue_ofId σ g)
    (BialgHom.mapValue_mapDomain (mkPointCentralizer {g}) σ)
    (mapDomain_mkPointCentralizer_injective {g} A)
    (range_mapDomain_mkPointCentralizer_singleton g) b).trans <|
  Equiv.subtypeEquivRight fun c ↦ by rw [TwistedConjClasses.mapDomain_eq_map]

variable {σ g b} {x x' : twistedCentralizer σ b}

/-- If `y * g * y⁻¹` lies in the twisted centralizer of `b`, then `y⁻¹ * b * σ(y)` is a point of the
centralizer of `g`. -/
theorem exists_mapDomain_mkPointCentralizer_eq {y : WithConv (H →ₐ[R] A)}
    (hy : y * mapValue (Algebra.ofId R A) g * y⁻¹ = x) :
    ∃ t, BialgHom.mapDomain (A := A) (mkPointCentralizer {g}) t = y⁻¹ * b * mapValue σ y := by
  rw [← MonoidHom.mem_range, range_mapDomain_mkPointCentralizer_singleton,
    ← MonoidHom.conj_mem_fixedSubgroup_conj_comp_iff (G := WithConv (H →ₐ[R] A)) (F := mapValue σ)
      (mapValue_mapValue_ofId σ g) b y, hy, ← twistedCentralizer_eq_fixedSubgroup]
  exact x.property

/-- The bijection `relativeInvariantEquiv` sends the class of `y * g * y⁻¹` to the class of
`y⁻¹ * b * σ(y)`, for every conjugator `y`. -/
theorem coe_relativeInvariantEquiv_mk {y : WithConv (H →ₐ[R] A)}
    (hy : y * mapValue (Algebra.ofId R A) g * y⁻¹ = x)
    {t : WithConv (CommHopfAlgCat.quotient (.of R H) (pointCentralizer {g}) →ₐ[R] A)}
    (ht : BialgHom.mapDomain (mkPointCentralizer {g}) t = y⁻¹ * b * mapValue σ y)
    (h : ConjClasses.map (twistedCentralizer σ b).subtype (.mk x) =
      .mk (mapValue (Algebra.ofId R A) g)) :
    (relativeInvariantEquiv σ g b ⟨.mk x, h⟩ : σ.TwistedConjClasses _) =
      .mk (mapValue σ) t := by
  let x' := MulEquiv.subgroupCongr (twistedCentralizer_eq σ b) x
  have hx' : (x' : WithConv (H →ₐ[R] A)) = y * mapValue (Algebra.ofId R A) g * y⁻¹ := by
    rw [MulEquiv.subgroupCongr_apply, hy]
  have h' : ConjClasses.map (Subgroup.subtype _) (.mk x') =
      .mk (mapValue (Algebra.ofId R A) g) := by
    rw [ConjClasses.map_mk, Subgroup.subtype_apply, hx']
    exact ConjClasses.mk_eq_mk_iff_isConj.2 (isConj_iff.2 ⟨y, rfl⟩).symm
  have he : (MulEquiv.subgroupCongr (twistedCentralizer_eq σ b)).conjClassesEquiv
      (.mk x) = .mk x' := MulEquiv.conjClassesEquiv_mk _ x
  refine Eq.trans ?_ (MonoidHom.TwistedConjClasses.coe_conjClassesFiberEquiv_mk
    (G := WithConv (H →ₐ[R] A)) (σ := mapValue σ) (mapValue_mapValue_ofId σ g)
    (BialgHom.mapValue_mapDomain (mkPointCentralizer {g}) σ)
    (mapDomain_mkPointCentralizer_injective {g} A)
    (range_mapDomain_mkPointCentralizer_singleton g) hx' ht h')
  rw [relativeInvariantEquiv, Equiv.trans_apply, Equiv.trans_apply,
    Equiv.subtypeEquivRight_apply_coe]
  exact congrArg (fun q ↦ (MonoidHom.TwistedConjClasses.conjClassesFiberEquiv _ _ _ _ b q).val)
    (Subtype.ext he)

private theorem map_subtype_mk_eq (hx : IsConj (mapValue (Algebra.ofId R A) g) x) :
    ConjClasses.map (twistedCentralizer σ b).subtype (.mk x) =
      .mk (mapValue (Algebra.ofId R A) g) :=
  ConjClasses.mk_eq_mk_iff_isConj.2 hx.symm

/-- **The relative invariant** of an element `x` of the twisted centralizer of `b` that is conjugate
to `g` in `G(A)`: the `σ`-conjugacy class of `y⁻¹ * b * σ(y)` in the points of the centralizer of
`g`, for any `y` with `y * g * y⁻¹ = x`. -/
noncomputable def relativeInvariant (x : twistedCentralizer σ b)
    (hx : IsConj (mapValue (Algebra.ofId R A) g) x) :
    σ.TwistedConjClasses (CommHopfAlgCat.quotient (.of R H) (pointCentralizer {g})) :=
  (relativeInvariantEquiv σ g b ⟨.mk x, map_subtype_mk_eq hx⟩).val

/-- The relative invariant is the value of the bijection `relativeInvariantEquiv`. -/
theorem relativeInvariant_def (hx : IsConj (mapValue (Algebra.ofId R A) g) x)
    (h : ConjClasses.map (twistedCentralizer σ b).subtype (.mk x) =
      .mk (mapValue (Algebra.ofId R A) g)) :
    relativeInvariant x hx = (relativeInvariantEquiv σ g b ⟨.mk x, h⟩).val :=
  (rfl)

/-- The relative invariant of `y * g * y⁻¹` is the class of `y⁻¹ * b * σ(y)`, for every
conjugator `y`. -/
theorem relativeInvariant_eq_mk (hx : IsConj (mapValue (Algebra.ofId R A) g) x)
    {y : WithConv (H →ₐ[R] A)} (hy : y * mapValue (Algebra.ofId R A) g * y⁻¹ = x)
    {t : WithConv (CommHopfAlgCat.quotient (.of R H) (pointCentralizer {g}) →ₐ[R] A)}
    (ht : BialgHom.mapDomain (mkPointCentralizer {g}) t = y⁻¹ * b * mapValue σ y) :
    relativeInvariant x hx = .mk (mapValue σ) t :=
  coe_relativeInvariantEquiv_mk hy ht _

/-- The relative invariant maps to the class of `b`. -/
theorem mapDomain_relativeInvariant (hx : IsConj (mapValue (Algebra.ofId R A) g) x) :
    TwistedConjClasses.mapDomain σ (mkPointCentralizer {g}) (relativeInvariant x hx) =
      .mk (mapValue σ) b :=
  (relativeInvariantEquiv σ g b ⟨.mk x, map_subtype_mk_eq hx⟩).property

/-- **Relative invariants separate conjugacy classes.** Two elements have the same relative
invariant exactly when they are conjugate in the twisted centralizer of `b`. -/
theorem relativeInvariant_eq_relativeInvariant_iff
    (hx : IsConj (mapValue (Algebra.ofId R A) g) x)
    (hx' : IsConj (mapValue (Algebra.ofId R A) g) x') :
    relativeInvariant x hx = relativeInvariant x' hx' ↔ IsConj x x' := by
  rw [relativeInvariant, relativeInvariant, Subtype.val_inj, Equiv.apply_eq_iff_eq,
    Subtype.mk.injEq, ConjClasses.mk_eq_mk_iff_isConj]

/-- Every class over the class of `b` is a relative invariant. -/
theorem exists_relativeInvariant_eq
    {c : σ.TwistedConjClasses (CommHopfAlgCat.quotient (.of R H) (pointCentralizer {g}))}
    (hc : TwistedConjClasses.mapDomain σ (mkPointCentralizer {g}) c = .mk (mapValue σ) b) :
    ∃ (x : twistedCentralizer σ b) (hx : IsConj (mapValue (Algebra.ofId R A) g) x),
      relativeInvariant x hx = c := by
  obtain ⟨⟨q, hq⟩, h⟩ := (relativeInvariantEquiv σ g b).surjective ⟨c, hc⟩
  obtain ⟨x, rfl⟩ := ConjClasses.exists_rep q
  exact ⟨x, (ConjClasses.mk_eq_mk_iff_isConj.1 hq).symm, congrArg Subtype.val h⟩

/-- **Change of `b`.** If `b' = h * b * σ(h)⁻¹`, conjugation by `h` carries the twisted centralizer
of `b` to that of `b'` and preserves relative invariants. -/
theorem relativeInvariant_twistedCentralizerCongr {b' : WithConv (H →ₐ[R] A)}
    (hx : IsConj (mapValue (Algebra.ofId R A) g) x) (h : WithConv (H →ₐ[R] A))
    (hb : h * b * (mapValue σ h)⁻¹ = b')
    (hx' : IsConj (mapValue (Algebra.ofId R A) g) (twistedCentralizerCongr σ h hb x)) :
    relativeInvariant (twistedCentralizerCongr σ h hb x) hx' = relativeInvariant x hx := by
  obtain ⟨y, hy⟩ := isConj_iff.1 hx
  obtain ⟨t, ht⟩ := exists_mapDomain_mkPointCentralizer_eq hy
  rw [relativeInvariant_eq_mk hx hy ht]
  refine relativeInvariant_eq_mk hx' (y := h * y) ?_ (ht.trans ?_)
  · rw [coe_twistedCentralizerCongr_apply, ← hy]
    group
  · rw [← hb, map_mul]
    group

/-- For `b = 1`, the relative invariant of `g` itself is the trivial class. -/
theorem relativeInvariant_eq_mk_one {x : twistedCentralizer σ (1 : WithConv (H →ₐ[R] A))}
    (hx : IsConj (mapValue (Algebra.ofId R A) g) x) (h : x = mapValue (Algebra.ofId R A) g) :
    relativeInvariant x hx = .mk (mapValue σ)
      (1 : WithConv (CommHopfAlgCat.quotient (.of R H) (pointCentralizer {g}) →ₐ[R] A)) :=
  relativeInvariant_eq_mk hx (y := 1) (by rw [h]; group) (by
    rw [map_one, map_one, inv_one, one_mul, one_mul])

end AlgHom
