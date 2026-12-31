/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.AbsoluteValue.Equivalence
public import Mathlib.RingTheory.Algebraic.Defs
public import TauCeti.Analysis.AbsoluteValue.Rpow
public import TauCeti.Analysis.AbsoluteValue.ValuationSubring

import TauCeti.Analysis.AbsoluteValue.FiniteOrder
import TauCeti.Analysis.AbsoluteValue.Nonarchimedean

/-!
# The places of a field

A *place* of a field `K` is an equivalence class of nontrivial real absolute values on `K`, for
Mathlib's equivalence `AbsoluteValue.IsEquiv`: two absolute values are equivalent when they
define the same order on values, equivalently when one is a positive real power of the other
(`AbsoluteValue.isEquiv_iff_exists_rpow_eq`). The type `TauCeti.Field.Place K` is defined for
every field, with no choice of base field, ring of integers or normalization, so that it can index
the product formula, the completions and the adele ring of a global field uniformly. It differs
from Tau Ceti's `AbsoluteValue.Place L`, which is defined only in characteristic zero and consists
of the absolute values normalized on `ℚ`, and from the place types of number fields and function
fields (`NumberField.InfinitePlace`, `IsDedekindDomain.HeightOneSpectrum`, `TauCeti.Place`), each
of which describes some of the places of a particular kind of field by a chosen normalization.

A place is not the set of all positive powers of one of its members: on `ℚ` the function
`|·| ^ 2` is not an absolute value, since `|1 + 1| ^ 2 = 4 > 2`. It does contain every power
`v ^ c` with `0 < c` that is an absolute value (`TauCeti.Field.Place.mk_rpow`), in particular
every power with `0 < c ≤ 1` (`AbsoluteValue.rpow_add_le_of_le_one`).

## Main definitions

* `TauCeti.Field.placeSetoid K`: equivalence of nontrivial real absolute values on `K`.
* `TauCeti.Field.Place K`: the places of `K`, the quotient by `TauCeti.Field.placeSetoid K`.
* `TauCeti.Field.Place.mk`: the place of a nontrivial absolute value, and
  `TauCeti.Field.Place.rep`, a chosen representative of a place.
* `TauCeti.Field.Place.IsArchimedean`: a place whose absolute values are archimedean.
* `TauCeti.Field.Place.valuationSubring`: the valuation subring `{x | v x ≤ 1}` of a
  nonarchimedean place, which does not depend on the representative.
* `TauCeti.Field.Place.comap`: the restriction of a place along a field homomorphism on whose
  image it is nontrivial, and `TauCeti.Field.Place.under`, the restriction of a place of an
  algebraic extension, which is always defined.
* `TauCeti.Field.Place.IsTrivialOn`: a place whose absolute values are `1` on the nonzero elements
  of a subring, such as a field of constants.

## Main results

* `TauCeti.Field.Place.mk_eq_mk`: two absolute values define the same place if and only if they
  are equivalent.
* `TauCeti.Field.Place.mk_rpow`: a positive power of an absolute value that is again an absolute
  value defines the same place.
* `TauCeti.Field.Place.isArchimedean_mk_iff`: archimedean places are those of archimedean absolute
  values, for every representative.
* `TauCeti.Field.Place.isArchimedean_iff_not_bddAbove`: a place is archimedean if and only if its
  absolute values are unbounded on the natural numbers, and
  `TauCeti.Field.Place.charZero_of_isArchimedean`: a field with an archimedean place has
  characteristic zero.
* `TauCeti.Field.Place.eq_of_valuationSubring_eq`: a nonarchimedean place is determined by its
  valuation subring.
* `TauCeti.Field.Place.isEmpty_of_finite`: a finite field has no places.
* `TauCeti.Field.Place.isTrivialOn_of_finite`: every place is trivial on a finite subfield, and
  `TauCeti.Field.Place.IsTrivialOn.not_isArchimedean`: a place trivial on a subring is
  nonarchimedean.

## References

* J. W. S. Cassels, *Global fields*, in J. W. S. Cassels and A. Fröhlich (eds.), *Algebraic Number
  Theory*, Academic Press, 1967, Chapter II, §§1 to 4.
* E. Artin, *Algebraic Numbers and Algebraic Functions*, Gordon and Breach, 1967, Chapter 1.
-/

public section

namespace TauCeti.Field

variable (K : Type*) [Field K]

/-- Equivalence of nontrivial real absolute values on a field: Mathlib's setoid of
`AbsoluteValue.IsEquiv`, restricted to the nontrivial absolute values. -/
def placeSetoid : Setoid {v : AbsoluteValue K ℝ // v.IsNontrivial} :=
  Setoid.comap Subtype.val inferInstance

/-- Two nontrivial absolute values are related by `TauCeti.Field.placeSetoid` if and only if they
are equivalent. -/
theorem placeSetoid_r_iff {v w : {v : AbsoluteValue K ℝ // v.IsNontrivial}} :
    placeSetoid K v w ↔ v.val.IsEquiv w.val :=
  Iff.rfl

/-- The **places** of a field `K`: the classes of nontrivial real absolute values on `K` for the
equivalence `AbsoluteValue.IsEquiv`. -/
def Place : Type _ :=
  Quotient (placeSetoid K)

namespace Place

variable {K}

/-- The place of a nontrivial absolute value. -/
def mk (v : AbsoluteValue K ℝ) (hv : v.IsNontrivial) : Place K :=
  Quotient.mk (placeSetoid K) ⟨v, hv⟩

/-- A chosen representative of a place. Statements about places should not depend on the choice:
`TauCeti.Field.Place.isEquiv_rep_mk` says that the representative of `mk v hv` is equivalent to
`v`. -/
noncomputable def rep (v : Place K) : AbsoluteValue K ℝ :=
  (Quotient.out v).val

/-- The representative of a place is nontrivial. -/
theorem isNontrivial_rep (v : Place K) : v.rep.IsNontrivial :=
  (Quotient.out v).property

/-- Every place is the place of its representative. -/
@[simp]
theorem mk_rep (v : Place K) : mk v.rep v.isNontrivial_rep = v :=
  Quotient.out_eq v

/-- Two nontrivial absolute values define the same place if and only if they are equivalent. -/
@[simp]
theorem mk_eq_mk {v w : AbsoluteValue K ℝ} {hv : v.IsNontrivial} {hw : w.IsNontrivial} :
    mk v hv = mk w hw ↔ v.IsEquiv w :=
  Quotient.eq

/-- The representative of the place of `v` is equivalent to `v`. -/
theorem isEquiv_rep_mk (v : AbsoluteValue K ℝ) (hv : v.IsNontrivial) : (mk v hv).rep.IsEquiv v :=
  mk_eq_mk.1 (mk_rep (mk v hv))

/-- The place of `v` is `w` if and only if `v` is equivalent to the representative of `w`. -/
theorem mk_eq_iff {v : AbsoluteValue K ℝ} {hv : v.IsNontrivial} {w : Place K} :
    mk v hv = w ↔ v.IsEquiv w.rep := by
  conv_lhs => rw [← mk_rep w]
  exact mk_eq_mk

/-- Two places are equal if and only if their representatives are equivalent. -/
theorem eq_iff_isEquiv_rep {v w : Place K} : v = w ↔ v.rep.IsEquiv w.rep := by
  conv_lhs => rw [← mk_rep v]
  exact mk_eq_iff

/-- Every place is the place of some nontrivial absolute value. -/
theorem exists_mk_eq (v : Place K) : ∃ (w : AbsoluteValue K ℝ) (hw : w.IsNontrivial), mk w hw = v :=
  ⟨v.rep, v.isNontrivial_rep, mk_rep v⟩

/-- **Induction on places**: to prove a statement for every place it suffices to prove it for the
place of every nontrivial absolute value. -/
@[elab_as_elim]
theorem induction {motive : Place K → Prop} (h : ∀ v hv, motive (mk v hv)) (w : Place K) :
    motive w :=
  Quotient.ind (fun v ↦ h v.val v.property) w

/-- A positive real power `x ↦ v x ^ t` of a nontrivial absolute value, when it is an absolute
value, defines the same place as `v`. It is one when `t ≤ 1`, by
`AbsoluteValue.rpow_add_le_of_le_one`. -/
theorem mk_rpow (v : AbsoluteValue K ℝ) (hv : v.IsNontrivial) {t : ℝ} (ht : 0 < t)
    (hadd : ∀ x y, v (x + y) ^ t ≤ v x ^ t + v y ^ t) :
    mk (v.rpow ht hadd) ((v.isEquiv_rpow ht hadd).isNontrivial hv) = mk v hv :=
  mk_eq_mk.2 (v.isEquiv_rpow ht hadd).symm

/-! ### Archimedean places -/

/-- A place is **archimedean** when its absolute values are archimedean, that is, not
nonarchimedean. This does not depend on the representative
(`TauCeti.Field.Place.isArchimedean_mk_iff`). -/
def IsArchimedean (v : Place K) : Prop :=
  ¬ IsNonarchimedean v.rep

/-- A place is archimedean if and only if its representative is not nonarchimedean. -/
theorem isArchimedean_iff {v : Place K} : v.IsArchimedean ↔ ¬ IsNonarchimedean v.rep :=
  Iff.rfl

/-- The place of `v` is archimedean if and only if `v` is archimedean. -/
@[simp]
theorem isArchimedean_mk_iff {v : AbsoluteValue K ℝ} {hv : v.IsNontrivial} :
    (mk v hv).IsArchimedean ↔ ¬ IsNonarchimedean v :=
  (isEquiv_rep_mk v hv).isNonarchimedean_iff.not

/-- A place is archimedean if and only if its chosen representative `v.rep` is unbounded on the
natural numbers. -/
theorem isArchimedean_iff_not_bddAbove {v : Place K} :
    v.IsArchimedean ↔ ¬ BddAbove (Set.range fun n : ℕ ↦ v.rep n) :=
  isArchimedean_iff.trans AbsoluteValue.isNonarchimedean_iff_bddAbove_range_natCast.not

/-- A field with an archimedean place has characteristic zero. -/
theorem charZero_of_isArchimedean {v : Place K} (hv : v.IsArchimedean) : CharZero K :=
  AbsoluteValue.charZero_of_not_isNonarchimedean (isArchimedean_iff.1 hv)

/-- In positive characteristic no place is archimedean. -/
theorem not_isArchimedean_of_charP (p : ℕ) [CharP K p] [NeZero p] (v : Place K) :
    ¬ v.IsArchimedean :=
  isArchimedean_iff.not.2 (not_not.2 (AbsoluteValue.isNonarchimedean_of_charP p v.rep))

/-! ### The valuation subring of a nonarchimedean place -/

/-- The **valuation subring** `{x | v x ≤ 1}` of a nonarchimedean place, for any representative
`v` (`TauCeti.Field.Place.mem_valuationSubring_mk_iff`). Its nonunits form the maximal ideal
`{x | v x < 1}` (`TauCeti.Field.Place.mem_nonunits_valuationSubring_iff`). -/
noncomputable def valuationSubring (v : Place K) (hv : ¬ v.IsArchimedean) : ValuationSubring K :=
  v.rep.valuationSubring (not_not.1 (isArchimedean_iff.not.1 hv))

/-- An element lies in the valuation subring of a place if and only if the representative is at
most `1` there. -/
theorem mem_valuationSubring_iff {v : Place K} (hv : ¬ v.IsArchimedean) {x : K} :
    x ∈ v.valuationSubring hv ↔ v.rep x ≤ 1 :=
  AbsoluteValue.mem_valuationSubring_iff _

/-- The valuation subring of the place of a nonarchimedean absolute value `v` is the valuation
subring of `v`. -/
theorem valuationSubring_mk {v : AbsoluteValue K ℝ} {hv : v.IsNontrivial}
    (h : ¬ (mk v hv).IsArchimedean) :
    (mk v hv).valuationSubring h = v.valuationSubring (not_not.1 (isArchimedean_mk_iff.not.1 h)) :=
  (isEquiv_rep_mk v hv).valuationSubring_eq _ _

/-- An element lies in the valuation subring of the place of `v` if and only if `v x ≤ 1`. -/
@[simp]
theorem mem_valuationSubring_mk_iff {v : AbsoluteValue K ℝ} {hv : v.IsNontrivial}
    (h : ¬ (mk v hv).IsArchimedean) {x : K} :
    x ∈ (mk v hv).valuationSubring h ↔ v x ≤ 1 := by
  rw [valuationSubring_mk, AbsoluteValue.mem_valuationSubring_iff]

/-- The nonunits of the valuation subring of a place are the elements at which the representative
is less than `1`. -/
theorem mem_nonunits_valuationSubring_iff {v : Place K} (hv : ¬ v.IsArchimedean) {x : K} :
    x ∈ (v.valuationSubring hv).nonunits ↔ v.rep x < 1 :=
  AbsoluteValue.mem_nonunits_valuationSubring_iff _

/-- The nonunits of the valuation subring of the place of `v` are the elements with `v x < 1`. -/
@[simp]
theorem mem_nonunits_valuationSubring_mk_iff {v : AbsoluteValue K ℝ} {hv : v.IsNontrivial}
    (h : ¬ (mk v hv).IsArchimedean) {x : K} :
    x ∈ ((mk v hv).valuationSubring h).nonunits ↔ v x < 1 := by
  rw [valuationSubring_mk, AbsoluteValue.mem_nonunits_valuationSubring_iff]

/-- The valuation subring of a place is not the whole field. -/
theorem valuationSubring_ne_top {v : Place K} (hv : ¬ v.IsArchimedean) :
    v.valuationSubring hv ≠ ⊤ :=
  fun h ↦ (AbsoluteValue.valuationSubring_eq_top_iff _).1 h v.isNontrivial_rep

/-- A nonarchimedean place is determined by its valuation subring. -/
theorem eq_of_valuationSubring_eq {v w : Place K} (hv : ¬ v.IsArchimedean)
    (hw : ¬ w.IsArchimedean) (h : v.valuationSubring hv = w.valuationSubring hw) : v = w :=
  eq_iff_isEquiv_rep.2 <| (AbsoluteValue.isEquiv_iff_valuationSubring _ _).2 h

/-! ### Fields without places -/

/-- A field in which every nonzero element has finite multiplicative order has no places: every
absolute value takes the value `1` at every nonzero element. -/
theorem isEmpty_of_forall_isOfFinOrder (h : ∀ x : K, x ≠ 0 → IsOfFinOrder x) : IsEmpty (Place K) :=
  ⟨fun v ↦ by
    obtain ⟨x, hx, hvx⟩ := v.isNontrivial_rep
    exact hvx (v.rep.map_eq_one_of_isOfFinOrder (h x hx))⟩

/-- A finite field has no places. -/
theorem isEmpty_of_finite [Finite K] : IsEmpty (Place K) :=
  isEmpty_of_forall_isOfFinOrder fun _ hx ↦ hx.isUnit.isOfFinOrder

/-! ### Places trivial on a subring -/

section IsTrivialOn

/-- A place of `K` is **trivial on** an algebra `A` over which `K` lies when its absolute values
take the value `1` at the image of every nonzero element of `A`. This does not depend on the
representative (`TauCeti.Field.Place.isTrivialOn_mk_iff`); it is the analogue for places of
Mathlib's `Valuation.IsTrivialOn`. For a field `k`, the places of `K` trivial on `k` are those that
do not restrict to a place of `k` (`TauCeti.Field.Place.isTrivialOn_iff_not_isNontrivial_comp`). -/
def IsTrivialOn (A : Type*) [CommSemiring A] [Algebra A K] (v : Place K) : Prop :=
  ∀ a : A, a ≠ 0 → v.rep (algebraMap A K a) = 1

variable {A : Type*} [CommSemiring A] [Algebra A K]

/-- A place is trivial on `A` when its representative takes the value `1` at the image of every
nonzero element of `A`. -/
theorem isTrivialOn_def {v : Place K} :
    v.IsTrivialOn A ↔ ∀ a : A, a ≠ 0 → v.rep (algebraMap A K a) = 1 :=
  Iff.rfl

/-- The place of `w` is trivial on `A` exactly when `w` takes the value `1` at the image of every
nonzero element of `A`. -/
@[simp]
theorem isTrivialOn_mk_iff {w : AbsoluteValue K ℝ} {hw : w.IsNontrivial} :
    (mk w hw).IsTrivialOn A ↔ ∀ a : A, a ≠ 0 → w (algebraMap A K a) = 1 :=
  forall₂_congr fun _ _ ↦ (isEquiv_rep_mk w hw).eq_one_iff

/-- A place trivial on some algebra is nonarchimedean: its absolute values are at most `1` on the
natural numbers, which are images of elements of the algebra. -/
theorem IsTrivialOn.not_isArchimedean {v : Place K} (h : v.IsTrivialOn A) :
    ¬ v.IsArchimedean :=
  isArchimedean_iff_not_bddAbove.not.2 <| not_not.2 ⟨1, by
    rintro _ ⟨n, rfl⟩
    dsimp only
    rw [← map_natCast (algebraMap A K) n]
    rcases eq_or_ne (n : A) 0 with hn | hn
    · simp [hn]
    · exact (h _ hn).le⟩

variable {k : Type*} [Field k] [Algebra k K]

/-- A place is trivial on a field `k` exactly when its absolute values are at most `1` on `k`. -/
theorem isTrivialOn_iff_forall_le_one {v : Place K} :
    v.IsTrivialOn k ↔ ∀ c : k, v.rep (algebraMap k K c) ≤ 1 := by
  refine ⟨fun h c ↦ ?_, fun h c hc ↦ le_antisymm (h c) ?_⟩
  · rcases eq_or_ne c 0 with rfl | hc
    · simp
    · exact (h c hc).le
  · have hpos : 0 < v.rep (algebraMap k K c) :=
      v.rep.pos ((map_ne_zero (algebraMap k K)).2 hc)
    simpa only [map_inv₀, inv_le_one₀ hpos] using h c⁻¹

/-- A place is trivial on a field `k` exactly when its absolute values are not nontrivial on `k`,
that is, when it has no restriction to `k` (`TauCeti.Field.Place.comap`). -/
theorem isTrivialOn_iff_not_isNontrivial_comp {v : Place K} :
    v.IsTrivialOn k ↔ ¬ (v.rep.comp (algebraMap k K).injective).IsNontrivial := by
  simp [AbsoluteValue.IsNontrivial, isTrivialOn_def]

/-- Every place is trivial on a finite field, whose nonzero elements have finite order. -/
theorem isTrivialOn_of_finite [Finite k] (v : Place K) : v.IsTrivialOn k := fun c hc ↦ by
  obtain ⟨n, hn, hcn⟩ := hc.isUnit.isOfFinOrder.exists_pow_eq_one
  exact v.rep.map_eq_one_of_isOfFinOrder
    (isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, by rw [← map_pow, hcn, map_one]⟩)

end IsTrivialOn

/-! ### Restriction of places -/

section Comap

variable {L : Type*} [Field L]

/-- The representative of a place of `L` is nontrivial on the image of a field homomorphism
`σ : K →+* L` if and only if a given absolute value of that place is: nontriviality on `σ(K)` does
not depend on the representative. -/
theorem isNontrivial_comp_rep_mk_iff {w : AbsoluteValue L ℝ} {hw : w.IsNontrivial}
    (σ : K →+* L) :
    ((mk w hw).rep.comp σ.injective).IsNontrivial ↔ (w.comp σ.injective).IsNontrivial :=
  AbsoluteValue.IsEquiv.isNontrivial_congr fun x y ↦ isEquiv_rep_mk w hw (σ x) (σ y)

/-- The **restriction** `w ∘ σ` of a place `w` of `L` along a field homomorphism `σ : K →+* L`,
when the absolute values of `w` are nontrivial on the image of `σ`. -/
noncomputable def comap (w : Place L) (σ : K →+* L) (h : (w.rep.comp σ.injective).IsNontrivial) :
    Place K :=
  mk (w.rep.comp σ.injective) h

/-- A place restricts to `v` exactly when the restriction of its representative is
equivalent to the representative of `v`. -/
theorem comap_eq_iff {w : Place L} {v : Place K} {σ : K →+* L}
    {h : (w.rep.comp σ.injective).IsNontrivial} :
    w.comap σ h = v ↔ (w.rep.comp σ.injective).IsEquiv v.rep :=
  mk_eq_iff

/-- A place is nontrivial on the image of a composite exactly when its restriction
along the outer map is nontrivial on the image of the inner map. -/
theorem isNontrivial_comp_comp_iff {M : Type*} [Field M] {u : Place M} {w : Place L}
    {τ : L →+* M} {hτ : (u.rep.comp τ.injective).IsNontrivial} (h : u.comap τ hτ = w)
    (σ : K →+* L) :
    (u.rep.comp (τ.comp σ).injective).IsNontrivial ↔ (w.rep.comp σ.injective).IsNontrivial :=
  AbsoluteValue.IsEquiv.isNontrivial_congr fun x y ↦ by
    simpa only [AbsoluteValue.comp_apply, RingHom.comp_apply] using
      (comap_eq_iff.mp h).le_iff_le (x := σ x) (y := σ y)

/-- The restriction of the place of `w` is the place of the restriction of `w`. -/
theorem comap_mk {w : AbsoluteValue L ℝ} {hw : w.IsNontrivial} (σ : K →+* L)
    (h : ((mk w hw).rep.comp σ.injective).IsNontrivial) :
    (mk w hw).comap σ h = mk (w.comp σ.injective) ((isNontrivial_comp_rep_mk_iff σ).1 h) :=
  mk_eq_mk.2 fun x y ↦ isEquiv_rep_mk w hw (σ x) (σ y)

/-- The restriction of a place along the identity is the place itself. -/
@[simp]
theorem comap_id (w : Place L) (h : (w.rep.comp (RingHom.id L).injective).IsNontrivial) :
    w.comap (RingHom.id L) h = w :=
  mk_eq_iff.2 fun _ _ ↦ by simp only [AbsoluteValue.comp_apply, RingHom.id_apply]

/-- Restriction along a composite is the composite of the restrictions. -/
theorem comap_comap {M : Type*} [Field M] (w : Place L) (σ : K →+* L) (τ : M →+* K)
    (h : (w.rep.comp σ.injective).IsNontrivial)
    (h' : ((w.comap σ h).rep.comp τ.injective).IsNontrivial)
    (h'' : (w.rep.comp (σ.comp τ).injective).IsNontrivial) :
    (w.comap σ h).comap τ h' = w.comap (σ.comp τ) h'' :=
  (comap_mk τ h').trans
    (mk_eq_mk.2 fun _ _ ↦ by simp only [AbsoluteValue.comp_apply, RingHom.comp_apply])

/-- If `u` restricts to `w` and `w` to `v`, then `u` restricts to `v` along the composite. -/
theorem comap_comp_eq {M : Type*} [Field M] {u : Place M} {w : Place L} {v : Place K}
    {τ : L →+* M} {σ : K →+* L} {hτ : (u.rep.comp τ.injective).IsNontrivial}
    {hσ : (w.rep.comp σ.injective).IsNontrivial} (h' : u.comap τ hτ = w) (h : w.comap σ hσ = v) :
    u.comap (τ.comp σ) ((isNontrivial_comp_comp_iff h' σ).mpr hσ) = v := by
  subst w
  rw [← comap_comap _ _ _ hτ hσ]
  exact h

end Comap

section Under

variable (K) {L : Type*} [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]

/-- The **restriction** of a place of an algebraic extension `L` of `K` to `K`. It is always
defined, because an absolute value on `L` that is trivial on `K` is trivial on `L`. -/
noncomputable def under (w : Place L) : Place K :=
  mk (w.rep.under K) ((AbsoluteValue.isNontrivial_iff_of_liesOver w.rep _).1 w.isNontrivial_rep)

/-- The representative of the restriction of `w` is equivalent to the restriction of the
representative of `w`. -/
theorem isEquiv_rep_under (w : Place L) : (w.under K).rep.IsEquiv (w.rep.under K) :=
  isEquiv_rep_mk _ _

/-- The restriction to `K` of the place of an absolute value `w` on `L` is the place of the
restriction of `w`. -/
@[simp]
theorem under_mk (w : AbsoluteValue L ℝ) (hw : w.IsNontrivial) :
    (mk w hw).under K = mk (w.under K) ((AbsoluteValue.isNontrivial_iff_of_liesOver w _).1 hw) :=
  mk_eq_mk.2 fun x y ↦ isEquiv_rep_mk w hw (algebraMap K L x) (algebraMap K L y)

/-- The restriction of a place is its restriction along the algebra map. -/
theorem under_eq_comap (w : Place L) :
    w.under K = w.comap (algebraMap K L)
      ((AbsoluteValue.isNontrivial_iff_of_liesOver w.rep (w.rep.under K)).1
        w.isNontrivial_rep) := by
  simp only [under, comap, AbsoluteValue.under_def]

/-- The restriction of a place to the field itself is the place. -/
@[simp]
theorem under_self (w : Place K) : w.under K = w :=
  mk_eq_iff.2 fun x y ↦ by simp

/-- A place of `L` is archimedean if and only if its restriction to `K` is. -/
@[simp]
theorem isArchimedean_under_iff {w : Place L} : (w.under K).IsArchimedean ↔ w.IsArchimedean := by
  rw [under, isArchimedean_mk_iff, ← AbsoluteValue.isNonarchimedean_iff_of_liesOver w.rep,
    isArchimedean_iff]

/-- Restriction is transitive in a tower of algebraic extensions. -/
theorem under_under (M : Type*) [Field M] [Algebra K M] [Algebra M L] [IsScalarTower K M L]
    [Algebra.IsAlgebraic K M] [Algebra.IsAlgebraic M L] (w : Place L) :
    (w.under M).under K = w.under K := by
  induction w using induction with
  | h w hw => simp only [under_mk, AbsoluteValue.under_under K M w]

end Under

end Place

end TauCeti.Field
