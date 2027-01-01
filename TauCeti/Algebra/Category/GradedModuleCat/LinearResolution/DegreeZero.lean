/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.Idempotent.Head
public import TauCeti.Algebra.Category.GradedModuleCat.Idempotent.MinimalResolution

/-!
# The degree-zero Ext criterion for linear resolutions

Over a nonnegatively graded algebra with semisimple degree-zero part, a bounded-below minimal
graded projective resolution is linear exactly when Ext against shifts of `A / A₊` vanishes off
the diagonal. Here `A / A₊` is the existing regular head `gradedPositiveMulQuotient` at `1`.
A bounded-below module admits a minimal resolution with the same lower bound, so the criterion
also detects the existence of a linear resolution without first choosing one. No finite-generation,
field, or finite-dimensionality hypothesis is needed.

Minimality identifies Ext with graded maps from each term. The regular module of the semisimple
degree-zero algebra detects every nonzero degree quotient of a term; graded Nakayama then
recovers generation in the homological degree.

## References

* A. Beilinson, V. Ginzburg and W. Soergel, *Koszul duality patterns in representation theory*,
  Section 1.2, for the degree-zero Ext criterion.
* C. Năstăsescu and F. Van Oystaeyen, *Methods of Graded Rings*, Section 2.3, for graded Nakayama.
-/

public section

namespace TauCeti.GradedProjectiveResolution

open CategoryTheory CategoryTheory.Abelian

universe w uk uA

variable {k : Type uk} [CommRing k] {A : Type uA} [Ring A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜]
  {M : GradedModuleCat.{uA} 𝒜}
  {r : GradedProjectiveResolution.{uk, uA, uA, uA} 𝒜 M.grading}
  [HasExt.{w} (GradedModuleCat.{uA} 𝒜)]

/-- **The degree-zero quotient detects linearity of a minimal resolution.** If the algebra is
nonnegatively graded with semisimple degree-zero part and the resolution terms are bounded
below, linearity is equivalent to off-diagonal Ext vanishing against shifts of `A / A₊`.
The quotient is the head of the regular module, with its existing public carrier. -/
theorem IsMinimal.isLinear_iff_subsingleton_ext_gradedPositiveMulQuotient
    [IsSemisimpleRing (𝒜 0)] (hr : r.IsMinimal)
    (hneg : ∀ i < 0, 𝒜 i = ⊥) (b : ℕ → ℤ)
    (hbelow : ∀ n p, p < b n → (r.grading n).piece p = ⊥) :
    r.IsLinear ↔ ∀ (n : ℕ) (p : ℤ), (n : ℤ) ≠ p →
      Subsingleton (Ext.{w} M
        ((gradedPositiveMulQuotient 𝒜 (SetLike.one_mem_graded 𝒜)).shiftObj p) n) := by
  let H := gradedPositiveMulQuotient 𝒜 (SetLike.one_mem_graded 𝒜)
  have hH : ∀ p q, q ≠ p → (H.shiftObj p).grading.piece q = ⊥ := by
    intro p q hqp
    simpa only [GradedModuleCat.shiftObj, InternalGrading.shift_piece] using
      (gradedPositiveMulQuotient_piece_eq_bot hneg IsIdempotentElem.one
        (SetLike.one_mem_graded 𝒜) (p := q + -p) (by omega))
  constructor
  · intro hlinear n p hnp
    exact hlinear.subsingleton_ext_of_ne p (hH p) n hnp
  · intro hExt
    apply (isLinear_iff_piece_le_positive_smul_top hneg b hbelow).2
    intro n p hpn
    let Q := (r.termObj n).degreeQuotient p
    have hQ : ∀ q, q ≠ p → Q.grading.piece q = ⊥ :=
      fun q hq => (r.termObj n).degreeQuotient_piece_eq_bot hq
    have hHom : Subsingleton (r.termObj n ⟶ H.shiftObj p) :=
      (hr.subsingleton_ext_iff
        ((H.shiftObj p).positive_smul_top_eq_bot_of_concentrated p (hH p)) n).1
        (hExt n p hpn.symm)
    have hQzero : Subsingleton Q :=
      GradedModuleCat.subsingleton_of_subsingleton_hom_gradedPositiveMulQuotient hneg p hQ
        (subsingleton_of_forall_eq 0 fun f => (cancel_epi ((r.termObj n).degreeQuotientπ p)).1
          (by simpa only [Limits.comp_zero] using
            (hHom.elim ((r.termObj n).degreeQuotientπ p ≫ f) 0)))
    exact (r.termObj n).piece_le_positive_smul_top_of_subsingleton_hom hneg p
      (subsingleton_of_forall_eq 0 fun f => GradedModuleCat.hom_ext
        (LinearMap.ext fun x => hQzero.elim _ _))

/-- Over a nonnegatively graded algebra with semisimple degree zero, a bounded-below
module admits a linear projective resolution if and only if its Ext groups against
the shifted regular head vanish off the diagonal. -/
theorem exists_isLinear_iff_subsingleton_ext_gradedPositiveMulQuotient
    [IsSemisimpleRing (𝒜 0)] (hneg : ∀ i < 0, 𝒜 i = ⊥)
    (M : GradedModuleCat.{uA} 𝒜) (b : ℤ) (hb : ∀ p < b, M.grading.piece p = ⊥) :
    (∃ r : GradedProjectiveResolution.{uk, uA, uA, uA} 𝒜 M.grading, r.IsLinear) ↔
      ∀ (n : ℕ) (p : ℤ), (n : ℤ) ≠ p →
        Subsingleton (Ext.{w} M
          ((gradedPositiveMulQuotient 𝒜 (SetLike.one_mem_graded 𝒜)).shiftObj p) n) := by
  constructor
  · rintro ⟨r, hr⟩
    exact hr.subsingleton_ext_shiftObj_of_ne fun _ =>
      gradedPositiveMulQuotient_piece_eq_bot hneg IsIdempotentElem.one
        (SetLike.one_mem_graded 𝒜)
  · intro hExt
    obtain ⟨r, hr, hbelow⟩ := exists_isMinimal hneg M b hb
    exact ⟨r, (hr.isLinear_iff_subsingleton_ext_gradedPositiveMulQuotient
      hneg (fun _ => b) hbelow).mpr hExt⟩

end TauCeti.GradedProjectiveResolution
