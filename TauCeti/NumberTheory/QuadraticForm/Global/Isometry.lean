/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.QuadraticForm.Global.Predicates
import TauCeti.LinearAlgebra.QuadraticForm.Witt.TotallyIsotropic
import TauCeti.NumberTheory.QuadraticForm.Global.Isotropy

/-!
# The Hasse–Minkowski theorem for representation and isometry of forms

Let `Q` and `R` be quadratic forms over a number field `K`, with `R` defined on a finite-dimensional
vector space `W`. This file proves that `Q` admits an injective isometry into `R` if and only if it
does so at every finite and every real place of `K` (`QuadraticForm.LocallyRepresents`), and that
`Q` and `R` are isometric if and only if they are isometric at every finite and every real place
(`QuadraticForm.LocallyEquivalent`). Neither theorem assumes nondegeneracy of `Q` or `R`, and
finite-dimensionality of the domain `V` of `Q` is deduced from local representation or local
equivalence.

For regular forms `Q` and `R`, the representation theorem is proved by induction on the rank of
`Q`: a regular form of positive rank has a nonzero value `c`; the line `⟨c⟩` is then represented
by `Q` and, by the Hasse–Minkowski theorem for scalars, by `R`. Splitting it off gives
`Q ≅ ⟨c⟩ ⊥ Q'` and `R ≅ ⟨c⟩ ⊥ R'` with `Q'` and `R'` regular, and local Witt cancellation for
representation (`QuadraticForm.locallyRepresents_of_locallyRepresents_prod`) shows that `Q'` is
locally represented by `R'`.

For arbitrary (possibly degenerate) forms `Q` and `R`, splitting off their radicals gives
`Q ≅ Q.radical ⊥ Q₁` and `R ≅ R.radical ⊥ R₂` with `Q₁` and `R₂` regular. A zero orthogonal
summand of `R` does not help to represent the regular form `Q₁`, so `Q₁` embeds into `R₂` with a
regular orthogonal complement `S`. Cancelling `Q₁` locally shows that `0_{Q.radical}` is locally
represented by `0_{R.radical} ⊥ S`; the excess zero dimension embeds into `S` by induction on the
dimension of the zero form, splitting off a hyperbolic plane at each step via isotropy. The isometry
theorem follows from the representation theorem because local equivalence forces `Q` and `R` to have
the same dimension (`QuadraticForm.LocallyEquivalent.finrank_eq`).

## Main results

* `QuadraticForm.locallyRepresents_of_locallyRepresents_prod`: a regular finite-dimensional summand
  cancels from a local representation of orthogonal sums.
* `QuadraticForm.LocallyRepresents.isRepresentedBy`,
  `QuadraticForm.isRepresentedBy_iff_locallyRepresents`: the Hasse–Minkowski theorem for
  representation of quadratic forms, without nondegeneracy hypotheses.
* `QuadraticForm.LocallyEquivalent.equivalent`, `QuadraticForm.equivalent_iff_locallyEquivalent`:
  the Hasse–Minkowski theorem for isometry of quadratic forms, without nondegeneracy hypotheses.

## References

* O. T. O'Meara, *Introduction to Quadratic Forms*, Springer (1963), 66:3 and 66:4.
* J.-P. Serre, *A Course in Arithmetic*, Springer (1973), Chapter IV, §3.3, Theorem 9.
* J. S. Milne, *Class Field Theory*, v4.03, Chapter VIII, Proposition 3.7 and Theorem 6.3.
-/

public section

open IsDedekindDomain NumberField NumberField.InfinitePlace QuadraticMap TauCeti

universe u v w v₀

namespace QuadraticForm

variable {K : Type u} [Field K] [NumberField K]
variable {V : Type v} [AddCommGroup V] [Module K V]
variable {W : Type w} [AddCommGroup W] [Module K W] [FiniteDimensional K W]

omit [FiniteDimensional K W] in
/-- **Local Witt cancellation for representation.** A regular finite-dimensional summand cancels
from a local representation of orthogonal sums over a number field: if `Q₀ ⊥ Q` is represented by
`Q₀ ⊥ R` at every finite and every real place, then so is `Q` by `R`. -/
theorem locallyRepresents_of_locallyRepresents_prod {V₀ : Type v₀} [AddCommGroup V₀] [Module K V₀]
    [FiniteDimensional K V₀] {Q₀ : _root_.QuadraticForm K V₀} {Q : _root_.QuadraticForm K V}
    {R : _root_.QuadraticForm K W} (hQ₀ : Q₀.Nondegenerate)
    (h : LocallyRepresents (Q₀.prod Q) (Q₀.prod R)) : Q.LocallyRepresents R := by
  rw [locallyRepresents_iff] at h ⊢
  refine ⟨fun v ↦ ?_, fun w ↦ ?_⟩
  · let : Invertible (2 : v.adicCompletion K) :=
      (Invertible.map (algebraMap K (v.adicCompletion K)) 2).copy 2 (map_ofNat _ _).symm
    exact isRepresentedBy_of_isRepresentedBy_prod (Nondegenerate.atFinitePlace hQ₀ v)
      ((Equivalent.isRepresentedBy_congr ⟨atFinitePlaceProd Q₀ Q v⟩
        ⟨atFinitePlaceProd Q₀ R v⟩).mp (h.1 v))
  · let : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
    exact isRepresentedBy_of_isRepresentedBy_prod (Nondegenerate.atRealPlace hQ₀ w)
      ((Equivalent.isRepresentedBy_congr ⟨atRealPlaceProd Q₀ Q w⟩
        ⟨atRealPlaceProd Q₀ R w⟩).mp (h.2 w))

/-- The Hasse–Minkowski theorem for representation of a regular form by a regular form, by
induction on the rank of the represented form. -/
private theorem isRepresentedBy_of_locallyRepresents_of_nondegenerate [FiniteDimensional K V]
    {Q : _root_.QuadraticForm K V} {R : _root_.QuadraticForm K W} (hQ : Q.Nondegenerate)
    (hR : R.Nondegenerate) (h : Q.LocallyRepresents R) : Q.IsRepresentedBy R := by
  let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  induction hn : Module.finrank K V generalizing V W with
  | zero =>
    have : Subsingleton V := Module.finrank_zero_iff.mp hn
    exact (isRepresentedBy_iff Q R).mpr
      ⟨0, Function.injective_of_subsingleton _, fun x ↦ by simp [Subsingleton.elim x 0]⟩
  | succ n ih =>
    -- A regular form on a nonzero space has a nonzero value `c = Q x`.
    have : Nontrivial V := Module.nontrivial_of_finrank_eq_succ hn
    obtain ⟨x, hx⟩ : ∃ x, Q x ≠ 0 := hQ.exists_isUnit.imp fun _ ↦ IsUnit.ne_zero
    set L : _root_.QuadraticForm K K := Q x • QuadraticMap.sq
    have hL : L.Nondegenerate := QuadraticMap.nondegenerate_smul_sq hx
    -- The line `⟨c⟩` is represented by `Q`, and, by Hasse–Minkowski for scalars, by `R`.
    have hLQ : L.IsRepresentedBy Q := (isRepresentedBy_smul_sq_iff Q hx).mpr
      ((represents_iff Q _).mpr ⟨x, rfl⟩)
    have hLR : L.IsRepresentedBy R := (isRepresentedBy_smul_sq_iff R hx).mpr
      ((represents_iff_locallyRepresentsScalar R _).mpr
        (h.locallyRepresentsScalar (LocallyRepresentsScalar.of_represents
          ((represents_iff Q _).mpr ⟨x, rfl⟩))))
    -- Split the line off both forms and cancel it at every finite and every real place.
    obtain ⟨P, hP, hQP⟩ := hLQ.exists_equivalent_prod hL hQ
    obtain ⟨S, hS, hRS⟩ := hLR.exists_equivalent_prod hL hR
    have hloc := locallyRepresents_of_locallyRepresents_prod hL
      ((QuadraticMap.Equivalent.locallyRepresents_congr hQP hRS).mp h)
    have hPn : Module.finrank K P = n := by
      obtain ⟨e⟩ := hQP
      have := e.toLinearEquiv.finrank_eq
      rw [Module.finrank_prod, Module.finrank_self] at this
      omega
    exact (hQP.isRepresentedBy_congr hRS).mpr
      ((IsRepresentedBy.refl L).prod (ih hP hS hloc hPn))

/-- A zero form on `Fin k → K` that is locally represented by a diagonal regular form is globally
represented by it, proved by induction on `k` via isotropy and hyperbolic-plane splitting. -/
private theorem zero_fin_isRepresentedBy_presentedForm :
    ∀ k : ℕ, ∀ (p : RegularFormPresentation K),
      LocallyRepresents (0 : _root_.QuadraticForm K (Fin k → K)) (presentedForm p) →
      (0 : _root_.QuadraticForm K (Fin k → K)).IsRepresentedBy (presentedForm p) := by
  intro k
  induction k with
  | zero =>
    intro p _
    exact (isRepresentedBy_iff _ _).mpr
      ⟨0, Function.injective_of_subsingleton _, fun x ↦ by simp [Subsingleton.elim x 0]⟩
  | succ k ih =>
    intro p hloc
    let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
    -- A nonzero zero form is locally isotropic, hence `presentedForm p` is globally isotropic.
    have hzero_iso : ¬(0 : _root_.QuadraticForm K (Fin (k + 1) → K)).Anisotropic := by
      rw [not_anisotropic_iff_exists]
      refine ⟨Pi.single 0 1, fun h0 ↦ ?_, rfl⟩
      have h1 := congrFun h0 0
      simp at h1
    have hp_iso : ¬(presentedForm p).Anisotropic :=
      not_anisotropic_of_isLocallyIsotropic
        (hloc.isLocallyIsotropic (isLocallyIsotropic_of_not_anisotropic _ hzero_iso))
    obtain ⟨q, hq⟩ := exists_hyperbolicPlane_prod_equivalent
      (presentedForm p) (nondegenerate_presentedForm p) hp_iso
    -- Cancel the split hyperbolic plane locally and embed one zero line into it directly.
    have hprod_loc : LocallyRepresents (0 : _root_.QuadraticForm K (Fin (k + 1) → K))
        ((hyperbolicPlane K).prod (presentedForm q)) :=
      (QuadraticMap.Equivalent.locallyRepresents_congr (.refl _) hq).mp hloc
    have hq_loc : LocallyRepresents (0 : _root_.QuadraticForm K (Fin k → K)) (presentedForm q) :=
      hprod_loc.of_baseChange fun L _ _ h ↦
        zero_baseChange_isRepresentedBy_of_hyperbolicPlane_prod h (by simp)
    have hline_rep : (0 : _root_.QuadraticForm K K).IsRepresentedBy (hyperbolicPlane K) :=
      (isRepresentedBy_iff _ _).mpr
        ⟨LinearMap.toSpanSingleton K (Fin 2 → K) ![1, 1],
          fun _ _ h ↦ smul_left_injective K (fun h0 ↦ by simpa using congrFun h0 0) h,
          fun t ↦ by simp [hyperbolicPlane_apply]⟩
    have hprod_rep : ((0 : _root_.QuadraticForm K K).prod
        (0 : _root_.QuadraticForm K (Fin k → K))).IsRepresentedBy
        ((hyperbolicPlane K).prod (presentedForm q)) :=
      hline_rep.prod (ih q hq_loc)
    have hzero_split : (0 : _root_.QuadraticForm K (Fin (k + 1) → K)).Equivalent
        ((0 : _root_.QuadraticForm K K).prod (0 : _root_.QuadraticForm K (Fin k → K))) := by
      rw [zero_prod_zero]
      exact zero_equivalent_zero_of_finrank_eq (by simp [Module.finrank_prod]; omega)
    exact (hzero_split.isRepresentedBy_congr hq).mpr hprod_rep

/-- A zero form locally represented by `0_Z ⊥ T` (with `T` regular) is globally represented by
`0_Z ⊥ T`. -/
private theorem zero_isRepresentedBy_zero_prod_of_locallyRepresents
    {U : Type v} [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    {Z : Type w} [AddCommGroup Z] [Module K Z] [FiniteDimensional K Z]
    {M : Type w} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    {T : _root_.QuadraticForm K M} (hT : T.Nondegenerate)
    (hloc : LocallyRepresents (0 : _root_.QuadraticForm K U)
      ((0 : _root_.QuadraticForm K Z).prod T)) :
    (0 : _root_.QuadraticForm K U).IsRepresentedBy ((0 : _root_.QuadraticForm K Z).prod T) := by
  let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  by_cases hle : Module.finrank K U ≤ Module.finrank K Z
  · exact (zero_isRepresentedBy_zero_of_finrank_le hle).trans (isRepresentedBy_prod_left _ T)
  · set k := Module.finrank K U - Module.finrank K Z
    have hk : k + Module.finrank K Z = Module.finrank K U := Nat.sub_add_cancel (by omega)
    have hT_loc : LocallyRepresents (0 : _root_.QuadraticForm K (Fin k → K)) T :=
      hloc.of_baseChange fun L _ _ h ↦
        zero_baseChange_isRepresentedBy_of_zero_prod h (by simp [hk])
    obtain ⟨p, hp⟩ := exists_presentedForm_equivalent T hT
    have hp_loc : LocallyRepresents (0 : _root_.QuadraticForm K (Fin k → K)) (presentedForm p) :=
      (QuadraticMap.Equivalent.locallyRepresents_congr (.refl _) hp).mp hT_loc
    have hT_rep : (0 : _root_.QuadraticForm K (Fin k → K)).IsRepresentedBy T :=
      (zero_fin_isRepresentedBy_presentedForm k p hp_loc).trans hp.symm.isRepresentedBy
    have hsplit : (0 : _root_.QuadraticForm K U).Equivalent
        ((0 : _root_.QuadraticForm K Z).prod (0 : _root_.QuadraticForm K (Fin k → K))) := by
      rw [zero_prod_zero]
      exact zero_equivalent_zero_of_finrank_eq (by simp [Module.finrank_prod]; omega)
    exact hsplit.isRepresentedBy.trans ((IsRepresentedBy.refl _).prod hT_rep)

/-- **The Hasse–Minkowski theorem for representation of forms** (O'Meara 66:3). A quadratic form
`Q` over a number field `K` that is represented by a form `R` on a finite-dimensional space at
every finite and every real place is represented by `R` over `K`. Neither `Q` nor `R` need be
nondegenerate, and finite-dimensionality of `V` follows from local representation. -/
theorem LocallyRepresents.isRepresentedBy {Q : _root_.QuadraticForm K V}
    {R : _root_.QuadraticForm K W} (h : Q.LocallyRepresents R) :
    Q.IsRepresentedBy R := by
  have : FiniteDimensional K V := h.finiteDimensional
  let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  obtain ⟨C₁, -, hC₁, hQe⟩ := Q.exists_equivalent_zero_radical_prod
  obtain ⟨C₂, -, hC₂, hRe⟩ := R.exists_equivalent_zero_radical_prod
  let Q₁ : _root_.QuadraticForm K C₁ := Q.restrict C₁
  let R₂ : _root_.QuadraticForm K C₂ := R.restrict C₂
  -- Step 1: embed the regular part `Q₁` of `Q` into the regular part `R₂` of `R`.
  have hQ₁R₂_loc : Q₁.LocallyRepresents R₂ := by
    have hQ₁R : Q₁.LocallyRepresents R :=
      (LocallyRepresents.of_isRepresentedBy (restrict_isRepresentedBy Q C₁)).trans h
    exact ((QuadraticMap.Equivalent.locallyRepresents_congr (.refl Q₁)
      (hRe.trans ⟨IsometryEquiv.prodComm _ R₂⟩)).mp hQ₁R).of_prod_zero hC₁
  have hQ₁R₂ : Q₁.IsRepresentedBy R₂ :=
    isRepresentedBy_of_locallyRepresents_of_nondegenerate hC₁ hC₂ hQ₁R₂_loc
  -- Step 2: split `Q₁` off `R₂`, cancel `Q₁` locally, and embed `Q.radical` into `R.radical ⊥ S`.
  obtain ⟨S, hS, hR₂S⟩ := hQ₁R₂.exists_equivalent_prod hC₁ hC₂
  let R_S : _root_.QuadraticForm K S := R₂.restrict S
  have hQ_split : Q.Equivalent (Q₁.prod (0 : _root_.QuadraticForm K Q.radical)) :=
    hQe.trans ⟨IsometryEquiv.prodComm _ Q₁⟩
  have hR_split : R.Equivalent (Q₁.prod ((0 : _root_.QuadraticForm K R.radical).prod R_S)) :=
    hRe.trans <| ((Equivalent.refl _).prod hR₂S).trans <|
      ⟨(IsometryEquiv.prodAssoc _ Q₁ R_S).symm.trans <|
        ((IsometryEquiv.prodComm _ Q₁).prod (.refl R_S)).trans <|
          IsometryEquiv.prodAssoc Q₁ _ R_S⟩
  have hrad_loc : LocallyRepresents (0 : _root_.QuadraticForm K Q.radical)
      ((0 : _root_.QuadraticForm K R.radical).prod R_S) :=
    locallyRepresents_of_locallyRepresents_prod hC₁
      ((QuadraticMap.Equivalent.locallyRepresents_congr hQ_split hR_split).mp h)
  have hprod_rep : (Q₁.prod (0 : _root_.QuadraticForm K Q.radical)).IsRepresentedBy
      (Q₁.prod ((0 : _root_.QuadraticForm K R.radical).prod R_S)) :=
    (IsRepresentedBy.refl Q₁).prod (zero_isRepresentedBy_zero_prod_of_locallyRepresents hS hrad_loc)
  exact (hQ_split.isRepresentedBy_congr hR_split).mpr hprod_rep

/-- **The Hasse–Minkowski theorem for representation of forms** (O'Meara 66:3). A quadratic form
over a number field `K` is represented over `K` by a form on a finite-dimensional space if and only
if it is represented by it at every finite and every real place. -/
theorem isRepresentedBy_iff_locallyRepresents (Q : _root_.QuadraticForm K V)
    (R : _root_.QuadraticForm K W) :
    Q.IsRepresentedBy R ↔ Q.LocallyRepresents R :=
  ⟨LocallyRepresents.of_isRepresentedBy, LocallyRepresents.isRepresentedBy⟩

/-- **The Hasse–Minkowski theorem for isometry** (O'Meara 66:4; Milne, Chapter VIII, Theorem 6.3).
A quadratic form over a number field `K` that is isometric to a form `R` on a finite-dimensional
space at every finite and every real place is isometric to `R` over `K`. Neither form need be
nondegenerate, and finite-dimensionality of `V` follows from local equivalence. -/
theorem LocallyEquivalent.equivalent {Q : _root_.QuadraticForm K V}
    {R : _root_.QuadraticForm K W} (h : Q.LocallyEquivalent R) : Q.Equivalent R := by
  have : FiniteDimensional K V := h.locallyRepresents.finiteDimensional
  obtain ⟨f, hf, hfQ⟩ := (isRepresentedBy_iff Q R).mp h.locallyRepresents.isRepresentedBy
  have hbij : Function.Bijective f :=
    ⟨hf, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h.finrank_eq).mp hf⟩
  exact ⟨{ toLinearEquiv := LinearEquiv.ofBijective f hbij
           map_app' x := by
             simpa only [LinearEquiv.coe_toLinearMap, LinearMap.toFun_eq_coe,
               LinearEquiv.ofBijective_apply] using hfQ x }⟩

/-- **The Hasse–Minkowski theorem for isometry** (O'Meara 66:4; Milne, Chapter VIII, Theorem 6.3).
A quadratic form over a number field `K` is isometric over `K` to a form on a finite-dimensional
space if and only if the two forms are isometric at every finite and every real place. -/
theorem equivalent_iff_locallyEquivalent (Q : _root_.QuadraticForm K V)
    (R : _root_.QuadraticForm K W) :
    Q.Equivalent R ↔ Q.LocallyEquivalent R :=
  ⟨LocallyEquivalent.of_equivalent, LocallyEquivalent.equivalent⟩

end QuadraticForm
