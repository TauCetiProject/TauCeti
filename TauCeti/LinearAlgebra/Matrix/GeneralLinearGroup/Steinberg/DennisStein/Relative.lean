/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Steinberg.DennisStein.GeneratorMap
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Steinberg.IdealK2
public import TauCeti.RingTheory.DennisStein.Relative
public import TauCeti.RingTheory.Jacobson.Basic

import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Steinberg.DennisStein.Relations

/-!
# Relative Dennis–Stein symbols

Let `I` be a two-sided ideal of a ring `R`, and let `B = R ⊕ I` be the double, with projection
`pr : B → R` and addition map `add : B → R`. The relative group `K₂(R, I)` is the kernel
`K₂'(R, I)` of `K₂(pr) : K₂(B) → K₂(R)` modulo the cross commutators
(`TauCeti.idealAlgebraicK2.quotientEquiv`). This file constructs the **relative Dennis–Stein
symbols** `⟨r, s⟩ ∈ K₂(R, I)`, for commuting `r, s` with `r ∈ I` or `s ∈ I` and `1 - r s` a unit,
and the generator map from the relative presentation group `D(R, I)` to `K₂(R, I)`.

For `s ∈ I` the symbol is the class of the Dennis–Stein symbol `⟨(r, 0), (0, s)⟩` of `B`, and for
`r ∈ I` the class of `⟨(0, r), (s, 0)⟩`; both lie in `K₂'(R, I)` because `pr` kills an entry. When
`r` and `s` both lie in `I` the two classes agree. Indeed `(r, 0) = (0, r) + (r, -r)`, and the
elements `(0, u)` and `(v, -v)` multiply to zero, so D1 and D2 in `B` show that the two lifts
differ by the symbols `⟨(0, u), (v, -v)⟩` with `u, v ∈ I`. For a product-zero pair the
Dennis–Stein word is a commutator
(`TauCeti.IndexedSteinbergGroup.dennisStein_eq_commutatorElement_of_mul_eq_zero`), and these
symbols are inverses of cross commutators, so they vanish in `K₂(R, I)`.

The relative symbols satisfy the guarded relations of `D(R, I)`
(`TauCeti.RelativeDennisSteinGroup`): D1 for every relative pair, D2 when `r ∈ I` or `s, t ∈ I`,
and D3 when one of `r, s, t` lies in `I`. In each case the relation lifts to the Dennis–Stein
relation in `B` for suitable lifts of `r`, `s` and `t`, exactly or up to a cross class. Hence, when
`R` is commutative and `I` lies in its Jacobson radical, so that `1 - r s` is a unit for every
relative pair, the relative symbols define the generator map `D(R, I) →+ K₂(R, I)`. Keune's theorem
asserts that it is an isomorphism; this file does not prove that.

## Main definitions

* `TauCeti.idealAlgebraicK2.dennisSteinSymbol I r s`: the relative Dennis–Stein symbol
  `⟨r, s⟩ ∈ K₂(R, I)`.
* `TauCeti.RelativeDennisSteinGroup.toIdealAlgebraicK2`: the generator map `D(R, I) →+ K₂(R, I)`
  for an ideal `I` in the Jacobson radical of a commutative ring `R`.
* `TauCeti.RelativeDennisSteinGroup.toKerMap`: for a ring homomorphism `f : R → S` that kills `I`,
  the generator map `D(R, I) →+ ker (K₂(R) → K₂(S))`.

## Main results

* `TauCeti.idealAlgebraicK2.dennisSteinSymbol_eq_ofKerFst_doubleDiag_doubleInr`,
  `TauCeti.idealAlgebraicK2.dennisSteinSymbol_eq_ofKerFst_doubleInr_doubleDiag`: the relative
  symbol is the class of either lift to the double.
* `TauCeti.idealAlgebraicK2.ofKerFst_dennisSteinSymbol_doubleInr_doubleInl_eq_one`: the cross
  symbols `⟨(0, u), (v, -v)⟩` of the double, for `u, v ∈ I`, have trivial class in `K₂(R, I)`.
* `TauCeti.idealAlgebraicK2.ker_ofKerFst_eq_closure_dennisSteinSymbol`: these symbols generate the
  kernel of `K₂'(R, I) → K₂(R, I)`.
* `TauCeti.idealAlgebraicK2.toAlgebraicK2_dennisSteinSymbol`: the forgetful map
  `K₂(R, I) → K₂(R)` sends `⟨r, s⟩` to the Dennis–Stein symbol `⟨r, s⟩`.
* `TauCeti.idealAlgebraicK2.ofKerFst_dennisSteinSymbol`: the class of any Dennis–Stein symbol
  `⟨a, b⟩` of the double, with `a` or `b` killed by the projection, is a relative symbol.
* `TauCeti.idealAlgebraicK2.map_dennisSteinSymbol`: naturality in morphisms of pairs.
* `TauCeti.idealAlgebraicK2.dennisSteinSymbol_inv`,
  `TauCeti.idealAlgebraicK2.dennisSteinSymbol_mul_dennisSteinSymbol`,
  `TauCeti.idealAlgebraicK2.dennisSteinSymbol_mul_right`: the guarded relations D1–D3.
* `TauCeti.RelativeDennisSteinGroup.toAlgebraicK2_comp_toIdealAlgebraicK2`: the relative generator
  map is compatible with the absolute one `D(R) →+ K₂(R)`.
* `TauCeti.RelativeDennisSteinGroup.map_toAlgebraicK2_toDennisSteinGroup_eq_one_of_le_ker`: a ring
  homomorphism `R → S` that kills `I` kills the image of `D(R, I)` in `K₂(R)`.
* `TauCeti.RelativeDennisSteinGroup.map_toIdealAlgebraicK2`: the relative generator map is natural
  in morphisms of pairs.

## References

* F. Keune, *The relativization of K₂*, J. Algebra 54 (1978), 159–177.
* R. K. Dennis, M. R. Stein, *K₂ of radical ideals and semi-local rings*, in *Algebraic K-theory
  II*, Lecture Notes in Math. 342 (1973), §1.
* C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, Graduate Studies in
  Mathematics 145 (2013), Chapter III, 5.7 and 5.11.
-/

public section

noncomputable section

namespace TauCeti

namespace idealAlgebraicK2

open TwoSidedIdeal

universe u

variable {R : Type u} [Ring R] {I : TwoSidedIdeal R}

/-- A Dennis–Stein symbol `⟨a, b⟩ ∈ K₂(R ⊕ I)` of the double one of whose entries is killed by the
projection `pr : R ⊕ I → R` lies in `K₂'(R, I)`, since `pr` sends it to `⟨0, pr b⟩ = 1` or
`⟨pr a, 0⟩ = 1`. -/
theorem dennisSteinSymbol_mem_kerFst {a b : I.double} (hab : Commute a b)
    (hu : IsUnit (1 - a * b)) (h : I.doubleFst a = 0 ∨ I.doubleFst b = 0) :
    TauCeti.dennisSteinSymbol a b hab hu ∈ kerFst I := by
  rw [mem_kerFst_iff, AlgebraicK2.map_dennisSteinSymbol]
  rcases h with h | h <;> simp [h]

open scoped Classical in
/-- The class in `K₂(R, I)` of the Dennis–Stein symbol `⟨a, b⟩ ∈ K₂(R ⊕ I)`, when it is defined
and one of `a`, `b` is killed by the projection; `1` otherwise. -/
private def ofDouble (a b : I.double) : idealAlgebraicK2 I :=
  if h : Commute a b ∧ IsUnit (1 - a * b) ∧ (I.doubleFst a = 0 ∨ I.doubleFst b = 0) then
    ofKerFst I ⟨_, dennisSteinSymbol_mem_kerFst h.1 h.2.1 h.2.2⟩
  else 1

private theorem ofDouble_eq {a b : I.double} (hab : Commute a b) (hu : IsUnit (1 - a * b))
    (h : I.doubleFst a = 0 ∨ I.doubleFst b = 0) :
    ofDouble a b = ofKerFst I ⟨_, dennisSteinSymbol_mem_kerFst hab hu h⟩ :=
  dite_eq_left ⟨hab, hu, h⟩

private theorem ofDouble_inv {a b : I.double} (hab : Commute a b) (hu : IsUnit (1 - a * b))
    (h : I.doubleFst a = 0 ∨ I.doubleFst b = 0) : (ofDouble a b)⁻¹ = ofDouble b a := by
  rw [ofDouble_eq hab hu h, ofDouble_eq hab.symm (hab.eq ▸ hu) h.symm, ← map_inv]
  congr 1
  exact Subtype.ext (TauCeti.dennisSteinSymbol_inv hab hu)

private theorem ofDouble_mul_ofDouble {a b c : I.double} (hab : Commute a b) (hac : Commute a c)
    (hb : IsUnit (1 - a * b)) (hc : IsUnit (1 - a * c))
    (h : I.doubleFst a = 0 ∨ I.doubleFst b = 0 ∧ I.doubleFst c = 0) :
    ofDouble a b * ofDouble a c = ofDouble a (b + c - a * b * c) := by
  have hbc : IsUnit (1 - a * (b + c - a * b * c)) := by
    rw [hab.one_sub_mul_add_sub]
    exact hb.mul hc
  rw [ofDouble_eq hab hb (h.imp_right And.left), ofDouble_eq hac hc (h.imp_right And.right),
    ofDouble_eq ((hab.add_right hac).sub_right (((Commute.refl a).mul_right hab).mul_right hac))
      hbc (h.imp_right fun h ↦ by
      rw [map_sub, map_add, map_mul, map_mul, h.1, h.2, add_zero, mul_zero, sub_zero]),
    ← map_mul]
  congr 1
  exact Subtype.ext (TauCeti.dennisSteinSymbol_mul_dennisSteinSymbol hab hac hb hc)

private theorem ofDouble_mul_right {a b c : I.double} (hr : Commute a (b * c))
    (ht : Commute (a * b) c) (hu : IsUnit (1 - a * (b * c)))
    (h : I.doubleFst a = 0 ∨ I.doubleFst (b * c) = 0)
    (h₁ : I.doubleFst (a * b) = 0 ∨ I.doubleFst c = 0)
    (h₂ : I.doubleFst (c * a) = 0 ∨ I.doubleFst b = 0) :
    ofDouble a (b * c) = ofDouble (a * b) c * ofDouble (c * a) b := by
  have key := TauCeti.dennisSteinSymbol_mul_right hr ht hu
  rw [ofDouble_eq hr hu h, ofDouble_eq ht (by rwa [mul_assoc]) h₁,
    ofDouble_eq (by rw [commute_iff_eq, mul_assoc, ← ht.eq, mul_assoc, hr.eq, mul_assoc])
      (by rwa [mul_assoc, ← ht.eq, mul_assoc]) h₂, ← map_mul]
  congr 1
  exact Subtype.ext key

/-- **Cross classes vanish**: for `u, v ∈ I` the Dennis–Stein symbol `⟨(0, u), (v, -v)⟩` of the
double lies in `K₂'(R, I)` and its class in `K₂(R, I)` is trivial. As `(0, u) (v, -v) = 0`, the
symbol is the inverse of a cross commutator. -/
theorem ofKerFst_dennisSteinSymbol_doubleInr_doubleInl_eq_one {u v : R} (hu : u ∈ I) (hv : v ∈ I)
    (hab : Commute (doubleInr hu) (doubleInl hv)) (h1 : IsUnit (1 - doubleInr hu * doubleInl hv)) :
    ofKerFst I ⟨_, dennisSteinSymbol_mem_kerFst hab h1 (.inl (doubleFst_doubleInr hu))⟩ = 1 := by
  rw [← MonoidHom.mem_ker, ker_ofKerFst, Subgroup.mem_comap]
  simp only [MonoidHom.coe_comp, Subgroup.coe_subtype, Function.comp_apply]
  rw [coe_dennisSteinSymbol hab _ zero_ne_one,
    IndexedSteinbergGroup.dennisStein_eq_commutatorElement_of_mul_eq_zero _
      (doubleInr_mul_doubleInl hu hv),
    ← commutatorElement_inv]
  rw [neg_doubleInr, neg_doubleInl]
  exact Subgroup.inv_mem _ (IdealSteinbergGroup.commutatorElement_mem_cross I _ _ _ _)

variable (I) in
/-- **The cross commutators are Dennis–Stein symbols**: the kernel of `K₂'(R, I) →* K₂(R, I)` is
generated by the symbols `⟨(0, u), (v, -v)⟩` with `u, v ∈ I`. Among the cross commutators
`⁅x_{ij}(0, u), x_{kl}(v, -v)⁆`, those with `(k, l) ≠ (j, i)` are trivial, and the others are
inverses of such symbols. -/
theorem ker_ofKerFst_eq_closure_dennisSteinSymbol :
    (ofKerFst I).ker = Subgroup.closure {z | ∃ (u v : R) (hu : u ∈ I) (hv : v ∈ I),
      (⟨TauCeti.dennisSteinSymbol (doubleInr hu) (doubleInl hv) (commute_doubleInr_doubleInl hu hv)
        (by simp), dennisSteinSymbol_mem_kerFst _ _ (.inl (doubleFst_doubleInr hu))⟩ :
          kerFst I) = z} := by
  refine le_antisymm (fun z hz ↦ ?_) ((Subgroup.closure_le _).2 ?_)
  · let φ : kerFst I →* SteinbergGroup I.double :=
      (SteinbergGroup.toStableGL I.double).ker.subtype.comp (kerFst I).subtype
    have hφ : Function.Injective φ :=
      (Subgroup.subtype_injective _).comp (Subgroup.subtype_injective _)
    rw [ker_ofKerFst, Subgroup.mem_comap] at hz
    refine (Subgroup.mem_map_iff_mem hφ).1 ((IdealSteinbergGroup.cross_le_iff I).2 ?_ hz)
    intro i j k l hij hkl u v hu hv
    by_cases h : j = k ∧ l = i
    · obtain ⟨rfl, rfl⟩ := h
      -- `⁅x_{ij}(0, u), x_{ji}(v, -v)⁆` is the inverse of `⟨(0, -u), (-v, v)⟩`.
      have hu' := I.neg_mem hu
      have hv' := I.neg_mem hv
      refine ⟨_, Subgroup.inv_mem _ (Subgroup.subset_closure ⟨-u, -v, hu', hv', rfl⟩), ?_⟩
      simp only [φ, map_inv, MonoidHom.coe_comp, Subgroup.coe_subtype, Function.comp_apply]
      rw [coe_dennisSteinSymbol _ _ hij,
        IndexedSteinbergGroup.dennisStein_eq_commutatorElement_of_mul_eq_zero _
          (doubleInr_mul_doubleInl hu' hv'), commutatorElement_inv, neg_doubleInr, neg_doubleInl]
      simp only [neg_neg]
    · rw [commutatorElement_eq_one_iff_commute.2 (IndexedSteinbergGroup.commute_x_of_mul_eq_zero
        hij hkl h (doubleInr_mul_doubleInl hu hv) (doubleInl_mul_doubleInr hu hv))]
      exact one_mem _
  · rintro _ ⟨u, v, hu, hv, rfl⟩
    exact ofKerFst_dennisSteinSymbol_doubleInr_doubleInl_eq_one hu hv _ _

/-- The class of `⟨(0, u), (v, -v)⟩` is trivial, for `u, v ∈ I`. -/
private theorem ofDouble_doubleInr_doubleInl_eq_one {u v : R} (hu : u ∈ I) (hv : v ∈ I) :
    ofDouble (doubleInr hu) (doubleInl hv) = 1 := by
  have hab := commute_doubleInr_doubleInl hu hv
  rw [ofDouble_eq hab (by simp) (.inl (doubleFst_doubleInr hu))]
  exact ofKerFst_dennisSteinSymbol_doubleInr_doubleInl_eq_one hu hv hab _

/-- The class of `⟨(0, u), b + (v, -v)⟩` is that of `⟨(0, u), b⟩`, for `u, v ∈ I`. -/
private theorem ofDouble_add_doubleInl {u v : R} (hu : u ∈ I) (hv : v ∈ I) {b : I.double}
    (hb : Commute (doubleInr hu) b) (h1 : IsUnit (1 - doubleInr hu * b)) :
    ofDouble (doubleInr hu) (b + doubleInl hv) = ofDouble (doubleInr hu) b := by
  have hc := commute_doubleInr_doubleInl hu hv
  have hk : I.doubleFst (doubleInr hu) = 0 := doubleFst_doubleInr hu
  rw [← mul_one (ofDouble (doubleInr hu) b), ← ofDouble_doubleInr_doubleInl_eq_one hu hv,
    ofDouble_mul_ofDouble hb hc h1 (by simp) (.inl hk)]
  congr 1
  rw [hb.eq, mul_assoc, doubleInr_mul_doubleInl, mul_zero, sub_zero]

variable (I) in
/-- The **relative Dennis–Stein symbol** `⟨r, s⟩ ∈ K₂(R, I)` of commuting elements `r, s` of `R`
with `r ∈ I` or `s ∈ I` and `1 - r s` a unit. For `s ∈ I` it is the class of the Dennis–Stein
symbol `⟨(r, 0), (0, s)⟩` of the double `R ⊕ I`
(`TauCeti.idealAlgebraicK2.dennisSteinSymbol_eq_ofKerFst_doubleDiag_doubleInr`), and for `r ∈ I`
it is the class of `⟨(0, r), (s, 0)⟩`
(`TauCeti.idealAlgebraicK2.dennisSteinSymbol_eq_ofKerFst_doubleInr_doubleDiag`); when both lie in
`I` these classes agree. The forgetful map sends it to the Dennis–Stein symbol `⟨r, s⟩ ∈ K₂(R)`
(`TauCeti.idealAlgebraicK2.toAlgebraicK2_dennisSteinSymbol`). -/
def dennisSteinSymbol (r s : R) (h : r ∈ I ∨ s ∈ I) (hrs : Commute r s)
    (hu : IsUnit (1 - r * s)) : idealAlgebraicK2 I :=
  open scoped Classical in
  if hs : s ∈ I then
    ofKerFst I ⟨_, dennisSteinSymbol_mem_kerFst ((commute_doubleDiag_doubleInr_iff hs).2 hrs)
      (by simpa using hu) (.inr (doubleFst_doubleInr hs))⟩
  else
    ofKerFst I ⟨_, dennisSteinSymbol_mem_kerFst
      ((commute_doubleInr_doubleDiag_iff (h.resolve_right hs)).2 hrs)
      (by simpa using hu) (.inl (doubleFst_doubleInr _))⟩

private theorem dennisSteinSymbol_eq_ofDouble_right {r s : R} (hs : s ∈ I) (h : r ∈ I ∨ s ∈ I)
    (hrs : Commute r s) (hu : IsUnit (1 - r * s)) :
    dennisSteinSymbol I r s h hrs hu = ofDouble (I.doubleDiag r) (doubleInr hs) := by
  rw [dennisSteinSymbol, dite_eq_left hs, ofDouble_eq ((commute_doubleDiag_doubleInr_iff hs).2 hrs)
    (by simpa using hu) (.inr (doubleFst_doubleInr hs))]

/-- The two lifts of a relative pair with both entries in `I` have the same class. -/
private theorem ofDouble_doubleDiag_doubleInr {r s : R} (hr : r ∈ I) (hs : s ∈ I)
    (hrs : Commute r s) (hu : IsUnit (1 - r * s)) :
    ofDouble (I.doubleDiag r) (doubleInr hs) = ofDouble (doubleInr hr) (I.doubleDiag s) := by
  -- `(r, 0) = (0, r) + (r, -r)` and `(s, 0) = (0, s) + (s, -s)`, and the cross classes vanish.
  have hu' : IsUnit (1 - s * r) := hrs.eq ▸ hu
  rw [← ofDouble_inv ((commute_doubleInr_doubleDiag_iff hs).2 hrs.symm)
      (by simpa using hu') (.inl (doubleFst_doubleInr hs)),
    ← doubleInr_add_doubleInl hr,
    ofDouble_add_doubleInl hs hr ((commute_doubleInr_doubleInr_iff hs hr).2 hrs.symm)
      (by simpa using hu'),
    ofDouble_inv ((commute_doubleInr_doubleInr_iff hs hr).2 hrs.symm)
      (by simpa using hu') (.inl (doubleFst_doubleInr hs)),
    ← doubleInr_add_doubleInl hs,
    ofDouble_add_doubleInl hr hs ((commute_doubleInr_doubleInr_iff hr hs).2 hrs)
      (by simpa using hu)]

private theorem dennisSteinSymbol_eq_ofDouble_left {r s : R} (hr : r ∈ I) (h : r ∈ I ∨ s ∈ I)
    (hrs : Commute r s) (hu : IsUnit (1 - r * s)) :
    dennisSteinSymbol I r s h hrs hu = ofDouble (doubleInr hr) (I.doubleDiag s) := by
  by_cases hs : s ∈ I
  · rw [dennisSteinSymbol_eq_ofDouble_right hs, ofDouble_doubleDiag_doubleInr hr hs hrs hu]
  · rw [dennisSteinSymbol, dite_eq_right hs,
      ofDouble_eq ((commute_doubleInr_doubleDiag_iff hr).2 hrs) (by simpa using hu)
        (.inl (doubleFst_doubleInr hr))]

private theorem ofDouble_zero_right (a : I.double) : ofDouble a 0 = 1 := by
  rw [ofDouble_eq (Commute.zero_right a) (by simp) (.inr (map_zero _)), ← map_one (ofKerFst I)]
  congr 1
  exact Subtype.ext (TauCeti.dennisSteinSymbol_zero_right _ _ _)

private theorem ofDouble_zero_left (b : I.double) : ofDouble 0 b = 1 := by
  rw [ofDouble_eq (Commute.zero_left b) (by simp) (.inl (map_zero _)), ← map_one (ofKerFst I)]
  congr 1
  exact Subtype.ext (TauCeti.dennisSteinSymbol_zero_left _ _ _)

private theorem toAlgebraicK2_ofDouble {a b : I.double} (hab : Commute a b)
    (hu : IsUnit (1 - a * b)) (h : I.doubleFst a = 0 ∨ I.doubleFst b = 0) :
    toAlgebraicK2 I (ofDouble a b) = TauCeti.dennisSteinSymbol (I.doubleSnd a) (I.doubleSnd b)
      (hab.map _) (by simpa using hu.map I.doubleSnd) := by
  rw [ofDouble_eq hab hu h, ← quotientEquiv_mk, toAlgebraicK2_quotientEquiv_mk,
    AlgebraicK2.map_dennisSteinSymbol]

/-- For `s ∈ I`, the relative symbol `⟨r, s⟩` is the class of the Dennis–Stein symbol
`⟨(r, 0), (0, s)⟩ ∈ K₂'(R, I) ⊆ K₂(R ⊕ I)`. In the fibre product model of the double, `(r, 0)` is
`TwoSidedIdeal.doubleDiag I r` and `(0, s)` is `TwoSidedIdeal.doubleInr`. -/
theorem dennisSteinSymbol_eq_ofKerFst_doubleDiag_doubleInr {r s : R} (hs : s ∈ I)
    (h : r ∈ I ∨ s ∈ I) (hrs : Commute r s) (hu : IsUnit (1 - r * s))
    (hab : Commute (I.doubleDiag r) (doubleInr hs))
    (hu' : IsUnit (1 - I.doubleDiag r * doubleInr hs)) :
    dennisSteinSymbol I r s h hrs hu =
      ofKerFst I ⟨_, dennisSteinSymbol_mem_kerFst hab hu' (.inr (doubleFst_doubleInr hs))⟩ := by
  rw [dennisSteinSymbol_eq_ofDouble_right hs, ofDouble_eq hab hu' (.inr (doubleFst_doubleInr hs))]

/-- For `r ∈ I`, the relative symbol `⟨r, s⟩` is the class of the Dennis–Stein symbol
`⟨(0, r), (s, 0)⟩ ∈ K₂'(R, I) ⊆ K₂(R ⊕ I)`. When `s` lies in `I` as well, this is the class of
`⟨(r, 0), (0, s)⟩` of
`TauCeti.idealAlgebraicK2.dennisSteinSymbol_eq_ofKerFst_doubleDiag_doubleInr`: the two lifts of
`⟨r, s⟩` to the double differ by cross classes. -/
theorem dennisSteinSymbol_eq_ofKerFst_doubleInr_doubleDiag {r s : R} (hr : r ∈ I)
    (h : r ∈ I ∨ s ∈ I) (hrs : Commute r s) (hu : IsUnit (1 - r * s))
    (hab : Commute (doubleInr hr) (I.doubleDiag s))
    (hu' : IsUnit (1 - doubleInr hr * I.doubleDiag s)) :
    dennisSteinSymbol I r s h hrs hu =
      ofKerFst I ⟨_, dennisSteinSymbol_mem_kerFst hab hu' (.inl (doubleFst_doubleInr hr))⟩ := by
  rw [dennisSteinSymbol_eq_ofDouble_left hr, ofDouble_eq hab hu' (.inl (doubleFst_doubleInr hr))]

/-- The relative symbol `⟨r, 0⟩` is trivial. -/
@[simp]
theorem dennisSteinSymbol_zero_right (r : R) (h : r ∈ I ∨ (0 : R) ∈ I) (hrs : Commute r 0)
    (hu : IsUnit (1 - r * 0)) : dennisSteinSymbol I r 0 h hrs hu = 1 := by
  rw [dennisSteinSymbol_eq_ofDouble_right I.zero_mem,
    show doubleInr I.zero_mem = 0 from Subtype.ext (by ext <;> simp), ofDouble_zero_right]

/-- The relative symbol `⟨0, s⟩` is trivial. -/
@[simp]
theorem dennisSteinSymbol_zero_left (s : R) (h : (0 : R) ∈ I ∨ s ∈ I) (hrs : Commute 0 s)
    (hu : IsUnit (1 - 0 * s)) : dennisSteinSymbol I 0 s h hrs hu = 1 := by
  rw [dennisSteinSymbol_eq_ofDouble_left I.zero_mem,
    show doubleInr I.zero_mem = 0 from Subtype.ext (by ext <;> simp), ofDouble_zero_left]

/-- **The forgetful map `K₂(R, I) → K₂(R)` sends the relative symbol `⟨r, s⟩` to the Dennis–Stein
symbol `⟨r, s⟩`.** -/
@[simp]
theorem toAlgebraicK2_dennisSteinSymbol {r s : R} (h : r ∈ I ∨ s ∈ I) (hrs : Commute r s)
    (hu : IsUnit (1 - r * s)) :
    toAlgebraicK2 I (dennisSteinSymbol I r s h hrs hu) = TauCeti.dennisSteinSymbol r s hrs hu := by
  by_cases hs : s ∈ I
  · rw [dennisSteinSymbol_eq_ofDouble_right hs,
      toAlgebraicK2_ofDouble ((commute_doubleDiag_doubleInr_iff hs).2 hrs)
        (by simpa using hu) (.inr (doubleFst_doubleInr hs))]
    simp
  · have hr := h.resolve_right hs
    rw [dennisSteinSymbol_eq_ofDouble_left hr,
      toAlgebraicK2_ofDouble ((commute_doubleInr_doubleDiag_iff hr).2 hrs)
        (by simpa using hu) (.inl (doubleFst_doubleInr hr))]
    simp

/-- **The relation D1 for relative symbols**: `⟨r, s⟩⁻¹ = ⟨s, r⟩`. -/
@[simp]
theorem dennisSteinSymbol_inv {r s : R} (h : r ∈ I ∨ s ∈ I) (hrs : Commute r s)
    (hu : IsUnit (1 - r * s)) :
    (dennisSteinSymbol I r s h hrs hu)⁻¹ =
      dennisSteinSymbol I s r h.symm hrs.symm (hrs.eq ▸ hu) := by
  by_cases hs : s ∈ I
  · rw [dennisSteinSymbol_eq_ofDouble_right hs, dennisSteinSymbol_eq_ofDouble_left hs,
      ofDouble_inv ((commute_doubleDiag_doubleInr_iff hs).2 hrs)
        (by simpa using hu) (.inr (doubleFst_doubleInr hs))]
  · have hr := h.resolve_right hs
    rw [dennisSteinSymbol_eq_ofDouble_right hr, dennisSteinSymbol_eq_ofDouble_left hr,
      ofDouble_inv ((commute_doubleInr_doubleDiag_iff hr).2 hrs)
        (by simpa using hu) (.inl (doubleFst_doubleInr hr))]

/-- **Every admissible Dennis–Stein symbol of `K₂'(R, I)` gives a relative symbol.** If one of
`a, b ∈ R ⊕ I` is killed by the projection `pr`, then the class in `K₂(R, I)` of the Dennis–Stein
symbol `⟨a, b⟩ ∈ K₂(R ⊕ I)` is the relative symbol `⟨add a, add b⟩` of the images of `a` and `b`
under the addition map. In particular it does not depend on the other coordinates. -/
theorem ofKerFst_dennisSteinSymbol {a b : I.double} (hab : Commute a b) (hu : IsUnit (1 - a * b))
    (h : I.doubleFst a = 0 ∨ I.doubleFst b = 0) :
    ofKerFst I ⟨_, dennisSteinSymbol_mem_kerFst hab hu h⟩ =
      dennisSteinSymbol I (I.doubleSnd a) (I.doubleSnd b)
        (h.imp (fun h ↦ by simpa [h] using I.doubleSnd_sub_doubleFst_mem a)
          (fun h ↦ by simpa [h] using I.doubleSnd_sub_doubleFst_mem b))
        (hab.map _) (by simpa using hu.map I.doubleSnd) := by
  -- If `pr a = 0`, then `a = (0, r)` and `b = (s, 0) + (v, -v)`, and the cross classes vanish.
  have key {a b : I.double} (hab : Commute a b) (hu : IsUnit (1 - a * b))
      (h : I.doubleFst a = 0) (h' : I.doubleSnd a ∈ I ∨ I.doubleSnd b ∈ I) :
      ofDouble a b = dennisSteinSymbol I (I.doubleSnd a) (I.doubleSnd b) h' (hab.map _)
        (by simpa using hu.map I.doubleSnd) := by
    have ha : I.doubleSnd a ∈ I := by simpa [h] using I.doubleSnd_sub_doubleFst_mem a
    have hb : I.doubleFst b - I.doubleSnd b ∈ I := by simpa using mem_double_iff.1 b.property
    have ea : a = doubleInr ha := Subtype.ext (Prod.ext (by simpa using h) (by simp))
    have eb : b = I.doubleDiag (I.doubleSnd b) + doubleInl hb :=
      Subtype.ext (by ext <;> simp)
    have hab' := hab.map I.doubleSnd
    have hu' : IsUnit (1 - I.doubleSnd a * I.doubleSnd b) := by simpa using hu.map I.doubleSnd
    rw [dennisSteinSymbol_eq_ofDouble_left ha, ← ofDouble_add_doubleInl ha hb
      ((commute_doubleInr_doubleDiag_iff ha).2 hab') (by simpa using hu'), ← ea, ← eb]
  rw [← ofDouble_eq hab hu h]
  rcases h with h | h
  · exact key hab hu h _
  · rw [← ofDouble_inv hab.symm (hab.eq ▸ hu) (.inl h), key hab.symm (hab.eq ▸ hu) h
      (.inl (by simpa [h] using I.doubleSnd_sub_doubleFst_mem b)), dennisSteinSymbol_inv]

/-- The relation D1 for relative symbols as a product: `⟨r, s⟩ ⟨s, r⟩ = 1`. -/
theorem dennisSteinSymbol_mul_swap {r s : R} (h : r ∈ I ∨ s ∈ I) (hrs : Commute r s)
    (hu : IsUnit (1 - r * s)) :
    dennisSteinSymbol I r s h hrs hu *
      dennisSteinSymbol I s r h.symm hrs.symm (hrs.eq ▸ hu) = 1 := by
  rw [← dennisSteinSymbol_inv h hrs hu, mul_inv_cancel]

/-- **The relation D2 for relative symbols**: `⟨r, s⟩ ⟨r, t⟩ = ⟨r, s + t - r s t⟩` when `r ∈ I`,
or `s ∈ I` and `t ∈ I`, with `r` commuting with `s` and `t` and `1 - r s`, `1 - r t` units. -/
theorem dennisSteinSymbol_mul_dennisSteinSymbol {r s t : R} (h : r ∈ I ∨ s ∈ I ∧ t ∈ I)
    (hrs : Commute r s) (hrt : Commute r t) (hs : IsUnit (1 - r * s)) (ht : IsUnit (1 - r * t)) :
    dennisSteinSymbol I r s (h.imp_right And.left) hrs hs *
        dennisSteinSymbol I r t (h.imp_right And.right) hrt ht =
      dennisSteinSymbol I r (s + t - r * s * t)
        (h.imp_right fun h ↦ I.sub_mem (I.add_mem h.1 h.2)
          (I.mul_mem_right _ _ (I.mul_mem_left _ _ h.1)))
        ((hrs.add_right hrt).sub_right (((Commute.refl r).mul_right hrs).mul_right hrt))
        (by rw [hrs.one_sub_mul_add_sub]; exact hs.mul ht) := by
  have hst : Commute r (s + t - r * s * t) :=
    (hrs.add_right hrt).sub_right (((Commute.refl r).mul_right hrs).mul_right hrt)
  have hu : IsUnit (1 - r * (s + t - r * s * t)) := by
    rw [hrs.one_sub_mul_add_sub]
    exact hs.mul ht
  rcases h with hr | ⟨hs', ht'⟩
  · -- Lift to `(0, r)`, `(s, 0)` and `(t, 0)`: the relation D2 of the double holds up to the
    -- element `(r s t, -r s t)` of the kernel of the addition map, which is a cross class.
    have hk : r * s * t ∈ I := I.mul_mem_right _ _ (I.mul_mem_right _ _ hr)
    rw [dennisSteinSymbol_eq_ofDouble_left hr, dennisSteinSymbol_eq_ofDouble_left hr,
      dennisSteinSymbol_eq_ofDouble_left hr,
      ofDouble_mul_ofDouble ((commute_doubleInr_doubleDiag_iff hr).2 hrs)
        ((commute_doubleInr_doubleDiag_iff hr).2 hrt) (by simpa using hs)
        (by simpa using ht) (.inl (doubleFst_doubleInr hr)),
      show I.doubleDiag s + I.doubleDiag t - doubleInr hr * I.doubleDiag s * I.doubleDiag t =
        I.doubleDiag (s + t - r * s * t) + doubleInl hk from Subtype.ext (by ext <;> simp),
      ofDouble_add_doubleInl hr hk ((commute_doubleInr_doubleDiag_iff hr).2 hst)
        (by rwa [doubleInr_mul_doubleDiag, isUnit_one_sub_doubleInr_iff])]
  · -- Lift to `(r, 0)`, `(0, s)` and `(0, t)`, where the relation D2 of the double holds exactly.
    have hst' : s + t - r * s * t ∈ I :=
      I.sub_mem (I.add_mem hs' ht') (I.mul_mem_right _ _ (I.mul_mem_left _ _ hs'))
    rw [dennisSteinSymbol_eq_ofDouble_right hs', dennisSteinSymbol_eq_ofDouble_right ht',
      dennisSteinSymbol_eq_ofDouble_right hst',
      ofDouble_mul_ofDouble ((commute_doubleDiag_doubleInr_iff hs').2 hrs)
        ((commute_doubleDiag_doubleInr_iff ht').2 hrt) (by simpa using hs)
        (by simpa using ht) (.inr ⟨doubleFst_doubleInr hs', doubleFst_doubleInr ht'⟩)]
    congr 1
    exact Subtype.ext (by ext <;> simp)

/-- **The relation D3 for relative symbols**: `⟨r, s t⟩ = ⟨r s, t⟩ ⟨t r, s⟩` when `r ∈ I`, `s ∈ I`
or `t ∈ I`, with `1 - r s t` a unit and `r s t = s t r = t r s`. -/
theorem dennisSteinSymbol_mul_right {r s t : R} (h : r ∈ I ∨ s ∈ I ∨ t ∈ I)
    (hr : Commute r (s * t)) (ht : Commute (r * s) t) (hu : IsUnit (1 - r * (s * t))) :
    dennisSteinSymbol I r (s * t)
        (h.imp_right (Or.rec (I.mul_mem_right _ _) (I.mul_mem_left _ _))) hr hu =
      dennisSteinSymbol I (r * s) t
          (h.elim (fun h ↦ .inl (I.mul_mem_right _ _ h))
            (Or.rec (fun h ↦ .inl (I.mul_mem_left _ _ h)) .inr)) ht (by rwa [mul_assoc]) *
        dennisSteinSymbol I (t * r) s
          (h.elim (fun h ↦ .inl (I.mul_mem_left _ _ h))
            (Or.rec .inr (fun h ↦ .inl (I.mul_mem_right _ _ h))))
          (by rw [commute_iff_eq, mul_assoc, ← ht.eq, mul_assoc, hr.eq, mul_assoc])
          (by rwa [mul_assoc, ← ht.eq, mul_assoc]) := by
  -- In each case the relation D3 of the double, for lifts of `r`, `s` and `t` one of which is
  -- `(0, -)`, gives the relation exactly.
  rcases h with h | h | h
  · rw [dennisSteinSymbol_eq_ofDouble_left h,
      dennisSteinSymbol_eq_ofDouble_left (I.mul_mem_right _ _ h),
      dennisSteinSymbol_eq_ofDouble_left (I.mul_mem_left _ _ h), map_mul,
      ← doubleInr_mul_doubleDiag h s, ← doubleDiag_mul_doubleInr t h]
    exact ofDouble_mul_right (by simpa [← map_mul] using hr) (by simpa using ht)
      (by simpa [← map_mul] using hu) (by simp) (by simp) (by simp)
  · rw [dennisSteinSymbol_eq_ofDouble_right (I.mul_mem_right _ _ h),
      dennisSteinSymbol_eq_ofDouble_left (I.mul_mem_left _ _ h),
      dennisSteinSymbol_eq_ofDouble_right h, ← doubleInr_mul_doubleDiag h t,
      ← doubleDiag_mul_doubleInr r h, map_mul]
    exact ofDouble_mul_right (by simpa using hr) (by simpa using ht) (by simpa using hu)
      (by simp) (by simp) (by simp)
  · rw [dennisSteinSymbol_eq_ofDouble_right (I.mul_mem_left _ _ h),
      dennisSteinSymbol_eq_ofDouble_right h,
      dennisSteinSymbol_eq_ofDouble_left (I.mul_mem_right _ _ h), ← doubleDiag_mul_doubleInr s h,
      map_mul, ← doubleInr_mul_doubleDiag h r]
    exact ofDouble_mul_right (by simpa using hr) (by simpa [← map_mul] using ht)
      (by simpa using hu) (by simp) (by simp) (by simp)

section Map

variable {S : Type*} [Ring S] {J : TwoSidedIdeal S}

private theorem map_ofDouble (f : R →+* S) (hf : I ≤ comap f J) {a b : I.double}
    (hab : Commute a b) (hu : IsUnit (1 - a * b)) (h : I.doubleFst a = 0 ∨ I.doubleFst b = 0) :
    map f hf (ofDouble a b) = ofDouble (doubleMap f hf a) (doubleMap f hf b) := by
  have h' : J.doubleFst (doubleMap f hf a) = 0 ∨ J.doubleFst (doubleMap f hf b) = 0 := by
    simp only [← RingHom.comp_apply, doubleFst_comp_doubleMap]
    rcases h with h | h <;> simp [h]
  rw [ofDouble_eq hab hu h, ofDouble_eq (hab.map _) (by simpa using hu.map (doubleMap f hf)) h']
  refine Subtype.ext ?_
  simp only [coe_map_apply, coe_ofKerFst_apply, IdealSteinbergGroup.map_mk]
  congr 2
  rw [← AlgebraicK2.coe_map_apply, AlgebraicK2.map_dennisSteinSymbol]

/-- **Naturality of relative symbols**: the homomorphism `K₂(R, I) →* K₂(S, J)` induced by a ring
homomorphism `f` carrying `I` into `J` sends `⟨r, s⟩` to `⟨f r, f s⟩`. -/
@[simp]
theorem map_dennisSteinSymbol (f : R →+* S) (hf : I ≤ comap f J) {r s : R} (h : r ∈ I ∨ s ∈ I)
    (hrs : Commute r s) (hu : IsUnit (1 - r * s)) :
    map f hf (dennisSteinSymbol I r s h hrs hu) =
      dennisSteinSymbol J (f r) (f s)
        (h.imp (fun h ↦ (mem_comap f).1 (hf h)) (fun h ↦ (mem_comap f).1 (hf h))) (hrs.map f)
        (by simpa using hu.map f) := by
  by_cases hs : s ∈ I
  · rw [dennisSteinSymbol_eq_ofDouble_right hs,
      dennisSteinSymbol_eq_ofDouble_right ((mem_comap f).1 (hf hs)),
      map_ofDouble f hf ((commute_doubleDiag_doubleInr_iff hs).2 hrs)
        (by simpa using hu) (.inr (doubleFst_doubleInr hs)),
      doubleMap_doubleDiag, doubleMap_doubleInr]
  · have hr := h.resolve_right hs
    rw [dennisSteinSymbol_eq_ofDouble_left hr,
      dennisSteinSymbol_eq_ofDouble_left ((mem_comap f).1 (hf hr)),
      map_ofDouble f hf ((commute_doubleInr_doubleDiag_iff hr).2 hrs)
        (by simpa using hu) (.inl (doubleFst_doubleInr hr)),
      doubleMap_doubleDiag, doubleMap_doubleInr]

end Map

end idealAlgebraicK2

/-! ### The relative generator map -/

namespace RelativeDennisSteinGroup

universe u

variable {R : Type u} [CommRing R] {I : Ideal R}

open scoped Classical in
/-- The **relative Dennis–Stein generator map** `D(R, I) →+ K₂(R, I)` of an ideal `I` contained in
the Jacobson radical of a commutative ring `R`, written additively: it sends each relative symbol
`⟨r, s⟩` to the relative Dennis–Stein symbol `⟨r, s⟩`, which is defined because `r s` lies in the
Jacobson radical. It is well defined because the relative symbols satisfy the guarded relations
D1–D3 that present `D(R, I)`. -/
def toIdealAlgebraicK2 (hI : I ≤ Ring.jacobson R) :
    RelativeDennisSteinGroup I →+ Additive (idealAlgebraicK2 I.toTwoSided) :=
  lift (fun r s ↦ if h : r ∈ I ∨ s ∈ I then
      .ofMul (idealAlgebraicK2.dennisSteinSymbol I.toTwoSided r s (by simpa using h) (.all r s)
        (Ideal.isUnit_one_sub_mul_of_le_jacobson hI h))
    else 0)
    (fun r s h ↦ by
      rw [dite_eq_left h, dite_eq_left h.symm, ← ofMul_mul,
        idealAlgebraicK2.dennisSteinSymbol_mul_swap, ofMul_one])
    (fun r s t h ↦ by
      have hst : r ∈ I ∨ s + t - r * s * t ∈ I := h.imp_right fun h ↦
        I.sub_mem (I.add_mem h.1 h.2) (I.mul_mem_right t (I.mul_mem_left r h.1))
      rw [dite_eq_left (h.imp_right And.left), dite_eq_left (h.imp_right And.right),
        dite_eq_left hst, ← ofMul_mul,
        idealAlgebraicK2.dennisSteinSymbol_mul_dennisSteinSymbol (by simpa using h) (.all r s)
          (.all r t) (Ideal.isUnit_one_sub_mul_of_le_jacobson hI (h.imp_right And.left))
          (Ideal.isUnit_one_sub_mul_of_le_jacobson hI (h.imp_right And.right))])
    (fun r s t h ↦ by
      rw [dite_eq_left (.inl h), dite_eq_left (.inl (I.mul_mem_right s h)),
        dite_eq_left (.inl (I.mul_mem_right t h)), ← ofMul_mul,
        idealAlgebraicK2.dennisSteinSymbol_mul_right (.inl (by simpa using h)) (.all _ _) (.all _ _)
          (Ideal.isUnit_one_sub_mul_of_le_jacobson hI (.inl h))]
      simp only [mul_comm t r])

/-- The relative generator map sends the relative symbol `⟨r, s⟩` of `D(R, I)` to the relative
Dennis–Stein symbol `⟨r, s⟩ ∈ K₂(R, I)`. -/
@[simp]
theorem toIdealAlgebraicK2_symbol (hI : I ≤ Ring.jacobson R) {r s : R} (h : r ∈ I ∨ s ∈ I) :
    toIdealAlgebraicK2 hI (symbol I r s) =
      .ofMul (idealAlgebraicK2.dennisSteinSymbol I.toTwoSided r s (by simpa using h) (.all r s)
        (Ideal.isUnit_one_sub_mul_of_le_jacobson hI h)) := by
  rw [toIdealAlgebraicK2, lift_symbol _ _ _ _ h, dite_eq_left h]

/-- The relative generator map is compatible with the absolute one: composing it with the forgetful
map `K₂(R, I) → K₂(R)` gives the generator map `D(R) → K₂(R)` composed with `D(R, I) → D(R)`. -/
theorem toAlgebraicK2_comp_toIdealAlgebraicK2 (hI : I ≤ Ring.jacobson R) :
    (idealAlgebraicK2.toAlgebraicK2 I.toTwoSided).toAdditive.comp (toIdealAlgebraicK2 hI) =
      (DennisSteinGroup.toAlgebraicK2 R).comp (toDennisSteinGroup hI) := by
  ext r s h
  simp [toIdealAlgebraicK2_symbol hI h, toDennisSteinGroup_symbol hI h,
    Ideal.isUnit_one_sub_mul_of_le_jacobson hI h]

/-- For a ring homomorphism `f : R →+* S` killing `I`, the composite
`D(R, I) →+ D(R) →+ K₂(R) → K₂(S)` is trivial. -/
@[simp]
theorem map_toAlgebraicK2_toDennisSteinGroup_eq_one_of_le_ker {S : Type*} [Ring S] {f : R →+* S}
    (hf : I ≤ RingHom.ker f) (hI : I ≤ Ring.jacobson R) (x : RelativeDennisSteinGroup I) :
    AlgebraicK2.map f (DennisSteinGroup.toAlgebraicK2 R (toDennisSteinGroup hI x)).toMul = 1 := by
  have hf' : I.toTwoSided ≤ TwoSidedIdeal.ker f := fun r hr ↦
    (TwoSidedIdeal.mem_ker f).2 (RingHom.mem_ker.1 (hf (Ideal.mem_toTwoSided.1 hr)))
  rw [← AddMonoidHom.comp_apply, ← toAlgebraicK2_comp_toIdealAlgebraicK2, AddMonoidHom.comp_apply,
    MonoidHom.toAdditive_apply_apply, toMul_ofMul,
    idealAlgebraicK2.map_toAlgebraicK2_eq_one_of_le_ker hf']

/-- For an ideal `I` in the Jacobson radical of `R` and a ring homomorphism `f : R →+* S` killing
`I`, the **generator map into the kernel** `D(R, I) →+ ker (K₂(R) → K₂(S))`, written additively: it
sends `⟨r, s⟩` to the Dennis–Stein symbol `⟨r, s⟩ ∈ K₂(R)`. For `f` the quotient map by `I` this is
the generator map of the pair `(R, I)` into `ker (K₂(R) → K₂(R/I))`. -/
def toKerMap {S : Type*} [Ring S] {f : R →+* S} (hf : I ≤ RingHom.ker f)
    (hI : I ≤ Ring.jacobson R) :
    RelativeDennisSteinGroup I →+ Additive (AlgebraicK2.map f).ker :=
  (((DennisSteinGroup.toAlgebraicK2 R).comp
    (toDennisSteinGroup hI)).toMultiplicativeLeft.codRestrict _ fun x ↦ by
      rw [AddMonoidHom.toMultiplicativeLeft_apply_apply, AddMonoidHom.comp_apply, MonoidHom.mem_ker]
      exact map_toAlgebraicK2_toDennisSteinGroup_eq_one_of_le_ker hf hI _).toAdditiveRight

/-- The generator map into the kernel of `K₂(R) → K₂(S)` is the map `D(R, I) →+ D(R)` followed by
the absolute generator map. -/
theorem coe_toKerMap {S : Type*} [Ring S] {f : R →+* S} (hf : I ≤ RingHom.ker f)
    (hI : I ≤ Ring.jacobson R) (x : RelativeDennisSteinGroup I) :
    ((toKerMap hf hI x).toMul : AlgebraicK2 R) =
      (DennisSteinGroup.toAlgebraicK2 R (toDennisSteinGroup hI x)).toMul :=
  (rfl)

/-- The generator map into the kernel of `K₂(R) → K₂(S)` sends the relative symbol `⟨r, s⟩` to the
Dennis–Stein symbol `⟨r, s⟩ ∈ K₂(R)`. -/
@[simp]
theorem coe_toKerMap_symbol {S : Type*} [Ring S] {f : R →+* S} (hf : I ≤ RingHom.ker f)
    (hI : I ≤ Ring.jacobson R) {r s : R} (h : r ∈ I ∨ s ∈ I) :
    ((toKerMap hf hI (symbol I r s)).toMul : AlgebraicK2 R) =
      dennisSteinSymbol r s (.all r s) (Ideal.isUnit_one_sub_mul_of_le_jacobson hI h) := by
  rw [coe_toKerMap, toDennisSteinGroup_symbol hI h,
    DennisSteinGroup.toAlgebraicK2_symbol (Ideal.isUnit_one_sub_mul_of_le_jacobson hI h),
    toMul_ofMul]

/-- The relative generator maps are natural in morphisms of pairs. -/
theorem map_toIdealAlgebraicK2 {S : Type*} [CommRing S] {J : Ideal S} (f : R →+* S)
    (hf : I ≤ J.comap f) (hI : I ≤ Ring.jacobson R) (hJ : J ≤ Ring.jacobson S)
    (x : RelativeDennisSteinGroup I) :
    Additive.ofMul (idealAlgebraicK2.map f (Ideal.toTwoSided_le_comap_toTwoSided_iff.2 hf)
        (toIdealAlgebraicK2 hI x).toMul) = toIdealAlgebraicK2 hJ (map f hf x) := by
  suffices h : (idealAlgebraicK2.map f
      (Ideal.toTwoSided_le_comap_toTwoSided_iff.2 hf)).toAdditive.comp
        (toIdealAlgebraicK2 hI) = (toIdealAlgebraicK2 hJ).comp (map f hf) from
    DFunLike.congr_fun h x
  ext r s h
  have h' : f r ∈ J ∨ f s ∈ J := h.imp (@hf r) (@hf s)
  simp [h, h']

end RelativeDennisSteinGroup

end TauCeti
