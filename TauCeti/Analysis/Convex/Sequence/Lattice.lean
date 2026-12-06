/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Sequence.Envelope
import Mathlib.Order.ConditionallyCompleteLattice.Indexed

/-!
# The lattice of convex polygons

A convex polygon is a convex height sequence `ℕ → WithTop ℝ`, with the value `⊤` outside its
finite domain. The type `TauCeti.ConvexSeq` bundles a height sequence with a proof of
`TauCeti.IsConvexSeq`. It carries no coefficient sequence and no choice of vertices, so two
polygons are equal exactly when their heights are, whatever the subdivision used to produce them.
This is the common carrier for polygons coming from different constructions: lower convex
envelopes of coefficient heights (Newton polygons) and heights of slope presentations.

Polygons are ordered by the pointwise order of heights, including the value `⊤` outside the finite
domains, so a smaller polygon has a larger finite domain. In this order:

* the supremum of two polygons, and of any nonempty family, is the pointwise supremum;
* the infimum of two polygons, and of any family bounded below, is the lower convex envelope of
  the pointwise infimum. The pointwise minimum of two polygons is admissible but in general not
  convex, so the infimum can lie strictly below it;
* the all-infinite sequence, the empty polygon, is the greatest element. No polygon is
  minimal: a polygon lies above some affine function, and that function minus one is a strictly
  smaller polygon.

Together these make `TauCeti.ConvexSeq` a conditionally complete lattice with a top element.
For an admissible height sequence `a`, the bundled envelope `TauCeti.ConvexSeq.envelope a` is the
greatest polygon below `a`, and the envelope is monotone on admissible sequences.

## Main definitions

* `TauCeti.ConvexSeq`: convex height sequences on `ℕ`.
* `TauCeti.ConvexSeq.envelope`: the lower convex envelope of a height sequence, as a polygon.

## Main results

* `TauCeti.ConvexSeq.coe_sup`, `TauCeti.ConvexSeq.iSup_apply`: suprema are pointwise.
* `TauCeti.ConvexSeq.coe_inf`, `TauCeti.ConvexSeq.coe_iInf`: infima are envelopes of pointwise
  infima.
* `ConditionallyCompleteLattice TauCeti.ConvexSeq`: nonempty sets have least upper bounds
  (`isLUB_csSup`) and nonempty sets bounded below have greatest lower bounds (`isGLB_csInf`).
* `TauCeti.ConvexSeq.sInf_empty`: the infimum of the empty set is the empty polygon.
* `TauCeti.ConvexSeq.isGreatest_envelope`: for admissible `a`, the envelope of `a` is the
  greatest polygon below `a`.
* `TauCeti.ConvexSeq.monotoneOn_envelope`: the envelope is monotone on admissible sequences.

## References

* N. Koblitz, *p-adic Numbers, p-adic Analysis, and Zeta-Functions*, second edition, Graduate
  Texts in Mathematics 58, Springer, 1984, Chapter IV §§3–4.
* M. Lazard, *Les zéros d'une fonction analytique d'une variable sur un corps valué complet*,
  Publications Mathématiques de l'IHÉS 14 (1962), §1.
-/

public section

open Set

namespace TauCeti

/-- A convex polygon: a height sequence `ℕ → WithTop ℝ` that is convex in the sense of
`IsConvexSeq`. It is determined by its heights (`ConvexSeq.ext`) and carries no coefficient data
or vertex list. -/
structure ConvexSeq where
  /-- The heights of a convex polygon. Use the coercion `⇑P` instead. -/
  toFun : ℕ → WithTop ℝ
  /-- The heights are convex. Use `ConvexSeq.isConvexSeq` instead. -/
  isConvexSeq' : IsConvexSeq toFun

namespace ConvexSeq

instance : FunLike ConvexSeq ℕ (WithTop ℝ) where
  coe := toFun
  coe_injective P Q h := by
    cases P
    cases Q
    congr

variable {P Q R : ConvexSeq} {S : Set ConvexSeq} {a b : ℕ → WithTop ℝ}

/-- The heights of a polygon are convex. -/
theorem isConvexSeq (P : ConvexSeq) : IsConvexSeq P :=
  P.isConvexSeq'

/-- The heights of a polygon built from convex heights `h` are `h`. -/
@[simp]
theorem coe_mk (h : ℕ → WithTop ℝ) (hh : IsConvexSeq h) : ⇑(⟨h, hh⟩ : ConvexSeq) = h :=
  (rfl)

/-- Rebundling the heights of a polygon gives the same polygon. -/
@[simp]
theorem mk_coe (P : ConvexSeq) (hP : IsConvexSeq P) : (⟨P, hP⟩ : ConvexSeq) = P :=
  (rfl)

/-- A polygon is determined by its heights. -/
theorem coe_injective : Function.Injective ((⇑) : ConvexSeq → ℕ → WithTop ℝ) :=
  DFunLike.coe_injective

/-- Two polygons with the same heights are equal. -/
@[ext]
theorem ext (h : ∀ n, P n = Q n) : P = Q :=
  DFunLike.ext _ _ h

/-! ### Order -/

/-- Polygons are ordered by the pointwise order of their heights. -/
instance : PartialOrder ConvexSeq :=
  PartialOrder.lift (⇑) coe_injective

/-- The order on polygons is the pointwise order of heights. -/
@[simp, norm_cast]
theorem coe_le_coe : ⇑P ≤ ⇑Q ↔ P ≤ Q :=
  Iff.rfl

/-- The strict order on polygons is the strict pointwise order of heights. -/
@[simp, norm_cast]
theorem coe_lt_coe : ⇑P < ⇑Q ↔ P < Q :=
  Iff.rfl

/-- A polygon lies below another exactly when it does at every index. -/
protected theorem le_def : P ≤ Q ↔ ∀ n, P n ≤ Q n :=
  Iff.rfl

/-- The empty polygon, with every height infinite. -/
instance : Top ConvexSeq :=
  ⟨⟨⊤, isConvexSeq_top⟩⟩

/-- The empty polygon has every height infinite. -/
@[simp, norm_cast]
theorem coe_top : ⇑(⊤ : ConvexSeq) = ⊤ :=
  (rfl)

instance : OrderTop ConvexSeq where
  le_top _ := coe_le_coe.mp le_top

/-- No polygon is minimal: lowering an affine minorant of a polygon by one gives a polygon strictly
below it. -/
instance : NoMinOrder ConvexSeq where
  exists_lt P := by
    obtain ⟨c, m, hcm⟩ := isAdmissible_iff.mp P.isConvexSeq.isAdmissible
    refine ⟨⟨fun n => ((c - 1 + m * n : ℝ) : WithTop ℝ), isConvexSeq_affine _ _⟩,
      lt_of_le_not_ge (ConvexSeq.le_def.mpr fun n => ?_) fun hle => ?_⟩
    · exact (WithTop.coe_le_coe.mpr (by linarith)).trans (hcm n)
    · have h0 := WithTop.coe_le_coe.mp ((hcm 0).trans (ConvexSeq.le_def.mp hle 0))
      linarith

/-! ### Lower convex envelopes -/

/-- The lower convex envelope of a height sequence, as a polygon. For an admissible `a` it is the
greatest polygon below `a` (`isGreatest_envelope`); otherwise it is the empty polygon
(`envelope_of_not_isAdmissible`), which does not lie below `a`. -/
noncomputable def envelope (a : ℕ → WithTop ℝ) : ConvexSeq :=
  ⟨lowerConvexEnvelope a, isConvexSeq_lowerConvexEnvelope a⟩

/-- The heights of the bundled envelope are the lower convex envelope. -/
@[simp]
theorem coe_envelope (a : ℕ → WithTop ℝ) : ⇑(envelope a) = lowerConvexEnvelope a :=
  (rfl)

/-- A polygon below `a` lies below the envelope of `a`. No admissibility is needed. -/
theorem le_envelope (hP : ⇑P ≤ a) : P ≤ envelope a :=
  le_lowerConvexEnvelope P.isConvexSeq hP

/-- For an admissible `a`, a polygon lies below the envelope of `a` exactly when it lies
below `a`. -/
theorem le_envelope_iff (ha : IsAdmissible a) : P ≤ envelope a ↔ ⇑P ≤ a :=
  le_lowerConvexEnvelope_iff ha P.isConvexSeq

/-- For an admissible `a`, the envelope of `a` is the greatest polygon below `a`. -/
theorem isGreatest_envelope (ha : IsAdmissible a) :
    IsGreatest {P : ConvexSeq | ⇑P ≤ a} (envelope a) :=
  ⟨lowerConvexEnvelope_le ha, fun _ => le_envelope⟩

/-- The envelope is monotone on admissible sequences. -/
theorem monotoneOn_envelope : MonotoneOn envelope {a | IsAdmissible a} :=
  fun _ hb _ _ hba => coe_le_coe.mp (lowerConvexEnvelope_mono hb hba)

/-- A polygon is its own envelope. -/
@[simp]
theorem envelope_coe (P : ConvexSeq) : envelope ⇑P = P :=
  coe_injective P.isConvexSeq.lowerConvexEnvelope_eq

/-- The envelope of a sequence with no affine lower bound is the empty polygon. -/
theorem envelope_of_not_isAdmissible (ha : ¬IsAdmissible a) : envelope a = ⊤ :=
  coe_injective (lowerConvexEnvelope_of_not_isAdmissible ha)

/-! ### Suprema -/

/-- The supremum of two polygons is their pointwise maximum. -/
instance : Max ConvexSeq :=
  ⟨fun P Q => ⟨P ⊔ Q, P.isConvexSeq.sup Q.isConvexSeq⟩⟩

/-- The supremum of two polygons is their pointwise maximum. -/
@[simp, norm_cast]
theorem coe_sup (P Q : ConvexSeq) : ⇑(P ⊔ Q) = ⇑P ⊔ ⇑Q :=
  (rfl)

/-- The supremum of a set of polygons is the pointwise supremum. For the empty set this is the
junk value of `sSup ∅` in `WithTop ℝ` at every index. -/
noncomputable instance : SupSet ConvexSeq :=
  ⟨fun S => ⟨fun n => ⨆ P : S, (P : ConvexSeq) n, IsConvexSeq.iSup fun P => P.val.isConvexSeq⟩⟩

/-- The heights of the supremum of a set of polygons are the pointwise suprema. -/
@[simp]
protected theorem sSup_apply (S : Set ConvexSeq) (n : ℕ) : sSup S n = ⨆ P : S, (P : ConvexSeq) n :=
  (rfl)

/-- The heights of the supremum of a family of polygons are the pointwise suprema. -/
@[simp]
protected theorem iSup_apply {ι : Sort*} (f : ι → ConvexSeq) (n : ℕ) : (⨆ i, f i) n = ⨆ i, f i n :=
  iSup_range' (fun P : ConvexSeq => P n) f

/-! ### Infima -/

/-- The infimum of two polygons is the lower convex envelope of their pointwise minimum. -/
noncomputable instance : Min ConvexSeq :=
  ⟨fun P Q => envelope (⇑P ⊓ ⇑Q)⟩

/-- The infimum of two polygons is the lower convex envelope of their pointwise minimum. It is in
general strictly below the pointwise minimum, which need not be convex. -/
@[simp]
theorem coe_inf (P Q : ConvexSeq) : ⇑(P ⊓ Q) = lowerConvexEnvelope (⇑P ⊓ ⇑Q) :=
  (rfl)

/-- The pointwise minimum of two polygons is admissible. -/
private theorem isAdmissible_inf (P Q : ConvexSeq) : IsAdmissible (⇑P ⊓ ⇑Q) :=
  P.isConvexSeq.isAdmissible.inf Q.isConvexSeq.isAdmissible

noncomputable instance : Lattice ConvexSeq where
  __ := (inferInstance : PartialOrder ConvexSeq)
  sup := max
  inf := min
  le_sup_left P Q := coe_le_coe.mp le_sup_left
  le_sup_right P Q := coe_le_coe.mp le_sup_right
  sup_le P Q R hPR hQR := coe_le_coe.mp (sup_le (coe_le_coe.mpr hPR) (coe_le_coe.mpr hQR))
  inf_le_left P Q := by
    rw [← coe_le_coe, coe_inf]
    exact (lowerConvexEnvelope_le (isAdmissible_inf P Q)).trans inf_le_left
  inf_le_right P Q := by
    rw [← coe_le_coe, coe_inf]
    exact (lowerConvexEnvelope_le (isAdmissible_inf P Q)).trans inf_le_right
  le_inf P Q R hPQ hPR := le_envelope (le_inf (coe_le_coe.mpr hPQ) (coe_le_coe.mpr hPR))

/-- The infimum of a set of polygons is the lower convex envelope of the pointwise infimum. For
the empty set this is the empty polygon (`ConvexSeq.sInf_empty`). It is the greatest lower bound
for nonempty sets bounded below (`isGLB_csInf`); for other nonempty sets it is a junk value. -/
noncomputable instance : InfSet ConvexSeq :=
  ⟨fun S => envelope fun n => ⨅ P : S, (P : ConvexSeq) n⟩

/-- The infimum of a set of polygons is the lower convex envelope of the pointwise infimum. -/
@[simp]
theorem coe_sInf (S : Set ConvexSeq) :
    ⇑(sInf S) = lowerConvexEnvelope fun n => ⨅ P : S, (P : ConvexSeq) n :=
  (rfl)

/-- The infimum of a family of polygons is the lower convex envelope of the pointwise infimum. -/
@[simp]
theorem coe_iInf {ι : Sort*} (f : ι → ConvexSeq) :
    ⇑(⨅ i, f i) = lowerConvexEnvelope fun n => ⨅ i, f i n := by
  rw [iInf, coe_sInf]
  congr 1
  funext n
  exact iInf_range' (fun P : ConvexSeq => P n) f

/-- The infimum of the empty set of polygons is the empty polygon. -/
@[simp]
protected theorem sInf_empty : sInf (∅ : Set ConvexSeq) = ⊤ := by
  refine coe_injective ?_
  rw [coe_sInf, coe_top, ← lowerConvexEnvelope_top]
  congr 1
  funext n
  exact WithTop.iInf_empty _

/-- A lower bound of a set of polygons lies below its pointwise infimum, also for the empty
set, whose pointwise infimum is `⊤`. -/
private theorem coe_le_iInf_apply (hR : R ∈ lowerBounds S) (n : ℕ) :
    R n ≤ ⨅ P : S, (P : ConvexSeq) n := by
  rcases isEmpty_or_nonempty S with hS | hS
  · simp
  · exact le_ciInf fun P => hR P.property n

/-- A nonempty set of polygons has its pointwise supremum as least upper bound. -/
protected theorem isLUB_sSup_of_nonempty {S : Set ConvexSeq} (hS : S.Nonempty) :
    IsLUB S (sSup S) := by
  have := hS.to_subtype
  exact ⟨fun P hP n => le_ciSup (f := fun P : S => (P : ConvexSeq) n) (OrderTop.bddAbove _)
    ⟨P, hP⟩, fun Q hQ n => ciSup_le fun P => hQ P.property n⟩

/-- A set of polygons bounded below has the envelope of its pointwise infimum as greatest lower
bound. -/
protected theorem isGLB_sInf_of_bddBelow {S : Set ConvexSeq} (hS : BddBelow S) :
    IsGLB S (sInf S) := by
  obtain ⟨R, hR⟩ := hS
  have ha : IsAdmissible fun n => ⨅ P : S, (P : ConvexSeq) n :=
    R.isConvexSeq.isAdmissible.mono (coe_le_iInf_apply hR)
  refine ⟨fun P hP n => (lowerConvexEnvelope_le ha n).trans ?_,
    fun Q hQ => le_envelope (coe_le_iInf_apply hQ)⟩
  exact ciInf_le ⟨R n, forall_mem_range.mpr fun P => hR P.property n⟩ (⟨P, hP⟩ : S)

/-- Nonempty sets of polygons have the pointwise supremum as least upper bound, and sets bounded
below have the envelope of the pointwise infimum as greatest lower bound. -/
noncomputable instance : ConditionallyCompleteLattice ConvexSeq where
  isLUB_sSup_of_isLUB S a ha := by
    rcases S.eq_empty_or_nonempty with rfl | hS
    · -- `ConvexSeq` has no least element, so `∅` has no least upper bound.
      obtain ⟨b, hb⟩ := exists_lt a
      exact absurd (ha.2 (show b ∈ upperBounds (∅ : Set ConvexSeq) from fun _ h => h.elim))
        (not_le_of_gt hb)
    · exact ConvexSeq.isLUB_sSup_of_nonempty hS
  isGLB_sInf_of_isGLB S a ha := ConvexSeq.isGLB_sInf_of_bddBelow ⟨a, ha.1⟩
  exists_isLUB_of_nonempty_bddAbove S hS _ := ⟨_, ConvexSeq.isLUB_sSup_of_nonempty hS⟩
  exists_isGLB_of_nonempty_bddBelow S _ hS := ⟨_, ConvexSeq.isGLB_sInf_of_bddBelow hS⟩

end ConvexSeq

end TauCeti
