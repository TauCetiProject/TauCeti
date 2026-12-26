/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.Descent.PadicLift.Effective
public import TauCeti.Algebra.Category.Ring.PerfAlg
public import TauCeti.Algebra.Category.Ring.WittVector
import Mathlib.RingTheory.WittVector.Complete
import TauCeti.Algebra.Category.Ring.Perfect
import TauCeti.Algebra.CharP.Lemmas
import TauCeti.RingTheory.AdicCompletion.Nilpotent
import TauCeti.RingTheory.WittVector.Defs
import TauCeti.RingTheory.WittVector.Frobenius.Basic
import TauCeti.RingTheory.WittVector.Quotient
import TauCeti.RingTheory.WittVector.Teichmuller.Coeff
import TauCeti.RingTheory.WittVector.Truncated.Basic

/-!
# Effective descent for Witt vectors from descent over the base

For a family of maps `A → B i` of perfect rings of characteristic `p`, suppose that ideals
generating the unit ideal in every `B i` already generate the unit ideal in `A`. If finite
projective modules satisfy effective descent along this family, so do finite projective
modules over `W(A)` and `W_m(A)`. For nonzero lengths the proof applies the lifting theorem
to the zeroth Witt coordinate. At length zero all modules are trivial.

## Main results

* `TauCeti.PerfAlg.isEquivalence_toDescentData_wittPresheaf_of_structurePresheaf`
* `TauCeti.PerfAlg.isEquivalence_toDescentData_truncatedWittPresheaf_of_structurePresheaf`

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Theorem 4.1 (ii).
-/

public section

open CategoryTheory Opposite
open TauCeti.finiteProjectiveOver

universe u

namespace TauCeti

namespace PerfAlg

variable (p : ℕ)

/-- The presheaf of rings `Spec A ↦ A` on perfect affine schemes. -/
abbrev structurePresheaf : (PerfAlg.{u} p)ᵒᵖᵒᵖ ⥤ CommRingCat.{u} :=
  unopUnop _ ⋙ (isPerfectFpAlgebra p).ι

variable [Fact p.Prime]

/-- The presheaf of rings `Spec A ↦ W(A)` on perfect affine schemes. -/
noncomputable abbrev wittPresheaf : (PerfAlg.{u} p)ᵒᵖᵒᵖ ⥤ CommRingCat.{u} :=
  structurePresheaf p ⋙ CommRingCat.wittVector p

/-- The presheaf of rings `Spec A ↦ W_m(A)` on perfect affine schemes. -/
noncomputable abbrev truncatedWittPresheaf (m : ℕ) : (PerfAlg.{u} p)ᵒᵖᵒᵖ ⥤ CommRingCat.{u} :=
  structurePresheaf p ⋙ CommRingCat.truncatedWittVector p m

/-- The reduction `W(A) → A`, the zeroth coordinate, as a morphism of presheaves of rings. -/
-- The body is exposed so that the components are seen to be the zeroth coordinates.
@[expose]
noncomputable def wittReduction : wittPresheaf.{u} p ⟶ structurePresheaf p where
  app _ := CommRingCat.ofHom WittVector.constantCoeff
  naturality _ _ f := by
    ext x
    exact WittVector.map_coeff ((structurePresheaf p).map f).hom x 0

/-- The reduction `W_m(A) → A`, the zeroth coordinate, as a morphism of presheaves of rings. -/
-- The body is exposed so that the components are seen to be the zeroth coordinates.
@[expose]
noncomputable def truncatedWittReduction (m : ℕ) [NeZero m] :
    truncatedWittPresheaf.{u} p m ⟶ structurePresheaf p where
  app _ := CommRingCat.ofHom TruncatedWittVector.constantCoeff
  naturality _ _ f := by
    ext x
    exact TruncatedWittVector.constantCoeff_map ((structurePresheaf p).map f).hom x

/-! ### The reductions are `p`-adic lifts -/

/-- The reduction `W(A) → A` of Witt vectors of perfect rings of characteristic `p` is a `p`-adic
lift. -/
theorem isPadicLift_wittReduction : IsPadicLift (wittReduction.{u} p) p where
  surjective _ := WittVector.constantCoeff_surjective p
  dvd Y a h := by
    change WittVector p Y.unop.obj at a
    change (p : WittVector p Y.unop.obj) ∣ a
    apply Ideal.mem_span_singleton.mp
    rw [← WittVector.ker_constantCoeff_of_natCast_eq_zero Y.unop.natCast_eq_zero]
    exact h
  natCast_eq_zero Y := Y.unop.natCast_eq_zero
  isAdicComplete Y := by
    change IsAdicComplete (Ideal.span {(p : WittVector p Y.unop.obj)}) (WittVector p Y.unop.obj)
    rcases subsingleton_or_charP_of_natCast_eq_zero Fact.out Y.unop.natCast_eq_zero with _ | _ <;>
      infer_instance
  pow_eq_zero_or_dvd k := by
    refine .inr fun Y a h ↦ ?_
    change (p : WittVector p Y.unop.obj) ∣ a
    rcases subsingleton_or_charP_of_natCast_eq_zero Fact.out Y.unop.natCast_eq_zero with _ | _
    · exact ⟨0, Subsingleton.elim _ _⟩
    have ha : a = 0 := (WittVector.isRegular_natCast (p := p) (R := Y.unop.obj)).left.pow k
      (h.trans (mul_zero _).symm)
    exact ha ▸ dvd_zero _

/-- The reduction `W_m(A) → A` of truncated Witt vectors of length `m ≠ 0` of perfect rings of
characteristic `p` is a `p`-adic lift. -/
theorem isPadicLift_truncatedWittReduction (m : ℕ) [NeZero m] :
    IsPadicLift (truncatedWittReduction.{u} p m) p where
  surjective _ := TruncatedWittVector.constantCoeff_surjective
  dvd Y a h := by
    change TruncatedWittVector p m Y.unop.obj at a
    change (p : TruncatedWittVector p m Y.unop.obj) ∣ a
    rcases subsingleton_or_charP_of_natCast_eq_zero Fact.out Y.unop.natCast_eq_zero with _ | _
    · exact ⟨0, Subsingleton.elim _ _⟩
    rw [← Ideal.mem_span_singleton, ← TruncatedWittVector.ker_constantCoeff]
    exact h
  natCast_eq_zero Y := Y.unop.natCast_eq_zero
  isAdicComplete Y := by
    change IsAdicComplete (Ideal.span {(p : TruncatedWittVector p m Y.unop.obj)})
      (TruncatedWittVector p m Y.unop.obj)
    apply isAdicComplete_of_pow_smul_eq_bot (k := m)
    rw [Ideal.span_singleton_pow, TruncatedWittVector.natCast_pow_eq_zero Y.unop.natCast_eq_zero]
    simp
  pow_eq_zero_or_dvd k := by
    rcases lt_or_ge k m with hk | hk
    · refine .inr fun Y a h ↦ ?_
      change TruncatedWittVector p m Y.unop.obj at a
      change (p : TruncatedWittVector p m Y.unop.obj) ∣ a
      change (p : TruncatedWittVector p m Y.unop.obj) ^ k * a = 0 at h
      rcases subsingleton_or_charP_of_natCast_eq_zero Fact.out Y.unop.natCast_eq_zero with _ | _
      · exact ⟨0, Subsingleton.elim _ _⟩
      obtain ⟨a, rfl⟩ := WittVector.truncate_surjective p m Y.unop.obj a
      have h1 : (p : WittVector p Y.unop.obj) ^ k * a ∈
          RingHom.ker (WittVector.truncate (p := p) (R := Y.unop.obj) m) := by
        rw [RingHom.mem_ker, map_mul, map_pow, map_natCast, h]
      rw [WittVector.ker_truncate, Ideal.mem_span_singleton] at h1
      obtain ⟨c, hc⟩ := h1
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hk
      have h2 : a = p * (p ^ n * c) :=
        (WittVector.isRegular_natCast (p := p) (R := Y.unop.obj)).left.pow k
          (by linear_combination hc)
      exact ⟨WittVector.truncate _ ((p : WittVector p Y.unop.obj) ^ n * c),
        by rw [h2, map_mul, map_natCast]⟩
    · exact .inl fun Y ↦ pow_eq_zero_of_le hk
        (TruncatedWittVector.natCast_pow_eq_zero Y.unop.natCast_eq_zero m)

section Descent

variable {p} {κ : Type*} {A : PerfAlg.{u} p} {B : κ → PerfAlg.{u} p} {f : ∀ i, A ⟶ B i}
  [((finiteProjectiveOver (structurePresheaf p)).toDescentData fun i ↦ (f i).op).IsEquivalence]

/-- Effective descent of finite projective modules over a perfect base lifts to Witt vectors
along any family which detects the unit ideal. -/
theorem isEquivalence_toDescentData_wittPresheaf_of_structurePresheaf
    (hI : ∀ I : Ideal A.obj, (∀ i, I.map (f i).hom.hom = ⊤) → I = ⊤) :
    ((finiteProjectiveOver (wittPresheaf p)).toDescentData fun i ↦ (f i).op).IsEquivalence :=
  (isPadicLift_wittReduction p).isEquivalence_toDescentData hI

/-- Effective descent of finite projective modules over a perfect base lifts to truncated Witt
vectors of any length along any family which detects the unit ideal. -/
theorem isEquivalence_toDescentData_truncatedWittPresheaf_of_structurePresheaf (m : ℕ)
    (hI : ∀ I : Ideal A.obj, (∀ i, I.map (f i).hom.hom = ⊤) → I = ⊤) :
    ((finiteProjectiveOver (truncatedWittPresheaf p m)).toDescentData
      fun i ↦ (f i).op).IsEquivalence := by
  obtain rfl | _ := eq_zero_or_neZero m
  · have : Subsingleton ((truncatedWittPresheaf p 0).obj (op (op A))) :=
      ⟨fun x y ↦ TruncatedWittVector.ext (p := p) (n := 0) fun i ↦ i.elim0⟩
    exact isEquivalence_toDescentData_of_subsingleton
  exact (isPadicLift_truncatedWittReduction p m).isEquivalence_toDescentData hI

end Descent

end PerfAlg

end TauCeti
