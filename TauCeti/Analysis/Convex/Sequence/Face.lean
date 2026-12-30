/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Sequence.Supporting
public import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Order.Interval.Set.Nat
import Mathlib.Order.Interval.Set.OrdConnectedLinear
import Mathlib.Tactic.Linarith

/-!
# Finite faces of convex height sequences

A supporting line of slope `σ` lies below every height of a sequence. Its supporting face is
the set of indices where equality holds. A sequence with a finite nonempty domain, convex or
not, touches a supporting line of every slope and has a least contact index with it. For a
convex height sequence the contact set is order connected. Consequently, whenever it is finite
and nonempty it has unique absolute endpoints and consists of every integer between them.

The predicate `IsFiniteFace h σ l u` records these endpoints while leaving the supporting
intercept implicit. The intercept is nevertheless unique, and equals the supporting value at
`σ`. In particular, every nonempty convex height sequence with bounded finite domain has a
finite face at every real slope. Without convexity, a sequence with only finitely many finite
heights still has no supporting value `⊥`. A finite edge whose slope is strictly greater than
`σ` also guarantees a finite face of slope `σ`, with both endpoints at or before that edge.
For an infinite domain of finite heights, `IsConvexSeq.exists_isFiniteFace_iff_lt_iSup_unitSlope`
identifies the slopes with a finite face as the open half-line below the supremum of the finite
unit slopes in `EReal`. If this supremum is `⊤`, every real slope has a finite face.
Finite unit slopes before a finite face are strictly less than its slope,
on the face they equal its slope, and after it they are strictly greater. Consequently, on a
domain with a first finite index, a finite face's left and right endpoints count the unit
slopes respectively below and at most the face slope, and the unit edges of the face slope are
exactly those inside the face, so their number is its width. If moreover `h 0 ≤ a`, the height
at the number `N` of unit slopes at most `σ` is at most `a + σ N`. These absolute endpoints are the
geometric interface later used to identify extremal coefficients and count slope multiplicities.
A sequence lying above a line of slope `τ` meets every line of smaller slope only finitely often,
which bounds the supporting faces of smaller slope.

When a supporting line meets the sequence at index `m`, the finite heights through `m`
compute the supporting value at all slopes at most that of the line
(`TauCeti.IsSupportingLine.exists_finset_supportingValue_eq_inf'_of_mem_supportingFace`).

A supporting line of a point set also supports its lower convex envelope, and every contact
point with the points is a contact point with the envelope. The envelope touches the line no
earlier than the points do, so both have the same least contact index. Their greatest contact
indices can differ: the envelope may follow a ray that the points approach only in the limit.

## References

* N. Koblitz, *p-adic Numbers, p-adic Analysis, and Zeta-Functions*, second edition,
  Graduate Texts in Mathematics 58, Springer, 1984, Chapter IV §§3–4.
* M. Lazard, *Les zéros d'une fonction analytique d'une variable sur un corps valué complet*,
  Publications Mathématiques de l'IHÉS 14 (1962), §1.
-/

public section

namespace TauCeti

/-- A real affine line of slope `σ` and intercept `c` supports `h` from below. -/
def IsSupportingLine (h : ℕ → WithTop ℝ) (σ c : ℝ) : Prop :=
  ∀ n : ℕ, (((c + σ * n : ℝ) : WithTop ℝ) ≤ h n)

/-- A line supports a height sequence exactly when it lies below every height. -/
theorem isSupportingLine_iff_forall {h : ℕ → WithTop ℝ} {σ c : ℝ} :
    IsSupportingLine h σ c ↔ ∀ n : ℕ, (((c + σ * n : ℝ) : WithTop ℝ) ≤ h n) :=
  Iff.rfl

/-- A line supports a height sequence exactly when its intercept is at most the
supporting value. -/
theorem isSupportingLine_iff {h : ℕ → WithTop ℝ} {σ c : ℝ} :
    IsSupportingLine h σ c ↔ (c : EReal) ≤ supportingValue h σ :=
  coe_le_supportingValue_iff.symm

/-- A height sequence with a supporting line is admissible. -/
theorem IsSupportingLine.isAdmissible {h : ℕ → WithTop ℝ} {σ c : ℝ}
    (hc : IsSupportingLine h σ c) : IsAdmissible h :=
  isAdmissible_iff.mpr ⟨c, σ, hc⟩

/-- A line through a finite height supports a convex sequence exactly when its slope
lies between the adjacent finite unit slopes. A missing adjacent edge imposes no bound. -/
theorem IsConvexSeq.isSupportingLine_iff_unitSlope {h : ℕ → WithTop ℝ}
    (hh : IsConvexSeq h) {n : ℕ} (hn : h n ≠ ⊤) (σ : ℝ) :
    IsSupportingLine h σ ((h n).untop₀ - σ * n) ↔
      (∀ i, i + 1 = n → h i ≠ ⊤ → unitSlope h i ≤ σ) ∧
      (h (n + 1) ≠ ⊤ → σ ≤ unitSlope h n) := by
  constructor
  · intro hc
    constructor
    · intro i hi hif
      have hb := hc i
      rw [← WithTop.coe_untop₀_of_ne_top hif, WithTop.coe_le_coe] at hb
      rw [unitSlope_def, hi]
      have hcast : (i : ℝ) + 1 = n := by exact_mod_cast hi
      rw [← hcast] at hb
      nlinarith
    · intro hn'
      have hb := hc (n + 1)
      rw [← WithTop.coe_untop₀_of_ne_top hn', WithTop.coe_le_coe] at hb
      simp only [unitSlope_def, Nat.cast_add, Nat.cast_one] at hb ⊢
      linarith
  · rintro ⟨hleft, hright⟩ k
    by_cases hk : h k = ⊤
    · simp [hk]
    rw [← WithTop.coe_untop₀_of_ne_top hk, WithTop.coe_le_coe]
    rcases lt_trichotomy k n with hkn | rfl | hnk
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      have hi : h i ≠ ⊤ := hh.ne_top_of_le_of_le hk hn (by omega) (by omega)
      have hs := hh.sub_le_mul_slope hk hn hkn.le le_rfl
      have hb := hleft i rfl hi
      rw [Nat.cast_sub hkn.le] at hs
      have hdiff : (0 : ℝ) ≤ (i + 1 : ℕ) - (k : ℝ) :=
        sub_nonneg.mpr (Nat.cast_le.mpr hkn.le)
      nlinarith
    · simp
    · have hn' := hh.ne_top_of_le_of_le hn hk (Nat.le_succ n) hnk
      have hs := hh.mul_slope_le_sub hk hn hnk.le le_rfl
      have hb := hright hn'
      rw [Nat.cast_sub hnk.le] at hs
      have hdiff : 0 ≤ (k : ℝ) - n := sub_nonneg.mpr (Nat.cast_le.mpr hnk.le)
      nlinarith

/-- The supporting face cut out by a specified affine supporting line. -/
def supportingFace (h : ℕ → WithTop ℝ) (σ c : ℝ) : Set ℕ :=
  {n | h n = ((c + σ * n : ℝ) : WithTop ℝ)}

/-- Membership in a supporting face means equality with its affine line. -/
@[simp] theorem mem_supportingFace {h : ℕ → WithTop ℝ} {σ c : ℝ} {n : ℕ} :
    n ∈ supportingFace h σ c ↔ h n = ((c + σ * n : ℝ) : WithTop ℝ) :=
  Iff.rfl

/-- The intercept of a line of slope `σ` through a point of a height sequence bounds its
supporting value of slope `σ`. The line need not be a supporting line. -/
theorem supportingValue_le_coe_of_mem_supportingFace {h : ℕ → WithTop ℝ} {σ c : ℝ} {n : ℕ}
    (hn : n ∈ supportingFace h σ c) : supportingValue h σ ≤ (c : EReal) := by
  refine (supportingValue_le h σ n).trans_eq ?_
  rw [mem_supportingFace] at hn
  rw [hn, WithTop.toEReal_coe, ← EReal.coe_sub]
  congr 1
  ring

/-- Contact with a supporting line identifies its intercept with the supporting value. -/
theorem supportingValue_eq_coe_of_mem_supportingFace {h : ℕ → WithTop ℝ} {σ c : ℝ}
    (hc : IsSupportingLine h σ c) {n : ℕ} (hn : n ∈ supportingFace h σ c) :
    supportingValue h σ = (c : EReal) :=
  le_antisymm (supportingValue_le_coe_of_mem_supportingFace hn) (isSupportingLine_iff.mp hc)

/-- If a supporting line of slope `τ` meets the height sequence at `m`, the finite heights
at indices at most `m` compute the supporting value at every slope `σ ≤ τ`. -/
theorem IsSupportingLine.exists_finset_supportingValue_eq_inf'_of_mem_supportingFace
    {a : ℕ → WithTop ℝ} {τ c : ℝ} (hc : IsSupportingLine a τ c) {m : ℕ}
    (hm : m ∈ supportingFace a τ c) :
    ∃ (I : Finset ℕ) (hI : I.Nonempty),
      (∀ n, n ∈ I ↔ n ≤ m ∧ a n ≠ ⊤) ∧
      ∀ σ ≤ τ, supportingValue a σ =
        ((I.inf' hI (fun n => (a n).untop₀ - σ * n) : ℝ) : EReal) := by
  classical
  let I := (Finset.range (m + 1)).filter (fun n => a n ≠ ⊤)
  have hmem (n : ℕ) : n ∈ I ↔ n ≤ m ∧ a n ≠ ⊤ := by simp [I]
  have hmEq : a m = ((c + τ * m : ℝ) : WithTop ℝ) := mem_supportingFace.mp hm
  have hmI : m ∈ I := (hmem m).mpr ⟨le_rfl, hmEq ▸ WithTop.coe_ne_top⟩
  refine ⟨I, ⟨m, hmI⟩, hmem, fun σ hστ => ?_⟩
  let tilt (n : ℕ) : ℝ := (a n).untop₀ - σ * n
  obtain ⟨j, hj, hjEq⟩ := I.exists_mem_eq_inf' ⟨m, hmI⟩ tilt
  rw [hjEq]
  refine supportingValue_eq_coe_of_mem_supportingFace (n := j) (isSupportingLine_iff.mpr ?_) ?_
  · refine coe_le_supportingValue_iff_untop₀.mpr fun n hn => le_sub_iff_add_le.mp ?_
    have hle (k : ℕ) (hk : k ∈ I) : tilt j ≤ tilt k := hjEq ▸ I.inf'_le tilt hk
    by_cases hnm : n ≤ m
    · exact hle n ((hmem n).mpr ⟨hnm, hn⟩)
    · have hbound := WithTop.untop₀_le_untop₀ hn (isSupportingLine_iff_forall.mp hc n)
      have hmul : 0 ≤ (τ - σ) * (n - (m : ℝ)) :=
        mul_nonneg (sub_nonneg.mpr hστ) (sub_nonneg.mpr (by exact_mod_cast (le_of_not_ge hnm)))
      refine (hle m hmI).trans ?_
      simp only [tilt, hmEq, WithTop.untop₀_coe] at hbound ⊢
      nlinarith only [hbound, hmul]
  · simpa only [mem_supportingFace, tilt, sub_add_cancel] using
      (WithTop.coe_untop₀_of_ne_top ((hmem j).mp hj).2).symm

/-- A height sequence with a finite nonempty domain touches a supporting line of every slope,
and has a least contact index with it. The sequence need not be convex, so the contact set
need not be an interval. -/
theorem exists_isSupportingLine_isLeast_supportingFace {h : ℕ → WithTop ℝ}
    (hfinite : {n | h n ≠ ⊤}.Finite) (hne : {n | h n ≠ ⊤}.Nonempty) (σ : ℝ) :
    ∃ (c : ℝ) (i : ℕ), IsSupportingLine h σ c ∧ IsLeast (supportingFace h σ c) i := by
  obtain ⟨i, hi, hmin⟩ := hfinite.toFinset.exists_min_image (fun n => (h n).untop₀ - σ * n)
    (hfinite.toFinset_nonempty.mpr hne)
  rw [Set.Finite.mem_toFinset] at hi
  have hface : i ∈ supportingFace h σ ((h i).untop₀ - σ * i) := by
    rw [mem_supportingFace, sub_add_cancel, WithTop.coe_untop₀_of_ne_top hi]
  refine ⟨(h i).untop₀ - σ * i, sInf (supportingFace h σ ((h i).untop₀ - σ * i)), fun n => ?_,
    Nat.sInf_mem ⟨i, hface⟩, fun k hk => Nat.sInf_le hk⟩
  by_cases hn : h n = ⊤
  · simp [hn]
  rw [← WithTop.coe_untop₀_of_ne_top hn, WithTop.coe_le_coe]
  linarith [hmin n (hfinite.mem_toFinset.mpr hn)]

/-- A height sequence with only finitely many finite heights has no supporting value `⊥`. -/
theorem supportingValue_ne_bot_of_finite {h : ℕ → WithTop ℝ} (hfin : {n | h n ≠ ⊤}.Finite)
    (σ : ℝ) : supportingValue h σ ≠ ⊥ := by
  rcases Set.eq_empty_or_nonempty {n | h n ≠ ⊤} with hemp | hne
  · have htop : h = ⊤ := funext fun n => not_ne_iff.mp fun hn => by simpa using hemp.subset hn
    simp [htop]
  obtain ⟨c, -, hc, -⟩ := exists_isSupportingLine_isLeast_supportingFace hfin hne σ
  exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot c) (isSupportingLine_iff.mp hc)

/-- The contact indices of a supporting line on a convex height sequence are order connected. -/
theorem IsConvexSeq.ordConnected_supportingFace {h : ℕ → WithTop ℝ}
    (hh : IsConvexSeq h) {σ c : ℝ} (hc : IsSupportingLine h σ c) :
    (supportingFace h σ c).OrdConnected := by
  refine ⟨fun i hi k hk j hj ↦ ?_⟩
  rw [mem_supportingFace] at hi hk ⊢
  rcases eq_or_lt_of_le (hj.1.trans hj.2) with hik | hik
  · have hij : i = j := le_antisymm hj.1 (hik ▸ hj.2)
    subst j
    exact hi
  have hi_top : h i ≠ ⊤ := by rw [hi]; exact WithTop.coe_ne_top
  have hk_top : h k ≠ ⊤ := by rw [hk]; exact WithTop.coe_ne_top
  have hj_top := hh.ne_top_of_le_of_le hi_top hk_top hj.1 hj.2
  have hchord := hh.chord_inequality hi_top hk_top hj.1 hj.2
  have hi_real : (h i).untop₀ = c + σ * i := by
    rw [hi]
    exact WithTop.untop₀_coe _
  have hk_real : (h k).untop₀ = c + σ * k := by
    rw [hk]
    exact WithTop.untop₀_coe _
  rw [hi_real, hk_real] at hchord
  have hupper : (h j).untop₀ ≤ c + σ * j := by
    have hpos : (0 : ℝ) < k - i := sub_pos.mpr (Nat.cast_lt.mpr hik)
    nlinarith
  have hlower := hc j
  rw [← WithTop.coe_untop₀_of_ne_top hj_top, WithTop.coe_le_coe] at hlower
  rw [← WithTop.coe_untop₀_of_ne_top hj_top, WithTop.coe_eq_coe]
  exact le_antisymm hupper hlower

/-- A finite face of slope `σ` has absolute endpoints `l ≤ u`, and the contact set of
its supporting line is exactly the integer interval `[l, u]`. -/
def IsFiniteFace (h : ℕ → WithTop ℝ) (σ : ℝ) (l u : ℕ) : Prop :=
  l ≤ u ∧ ∃ c : ℝ,
    IsSupportingLine h σ c ∧ supportingFace h σ c = Set.Icc l u

/-- A finite face is given by ordered endpoints together with a supporting intercept whose
contact set is exactly the endpoint interval. -/
theorem isFiniteFace_iff {h : ℕ → WithTop ℝ} {σ : ℝ} {l u : ℕ} :
    IsFiniteFace h σ l u ↔
      l ≤ u ∧ ∃ c : ℝ, IsSupportingLine h σ c ∧ supportingFace h σ c = Set.Icc l u :=
  Iff.rfl

namespace IsFiniteFace

variable {h : ℕ → WithTop ℝ} {σ : ℝ} {l u : ℕ}

/-- The left endpoint of a finite face is at most its right endpoint. -/
theorem left_le_right (hf : IsFiniteFace h σ l u) : l ≤ u :=
  hf.1

/-- A finite face admits a supporting intercept whose full contact set is its endpoint
interval. -/
theorem exists_intercept (hf : IsFiniteFace h σ l u) :
    ∃ c : ℝ, IsSupportingLine h σ c ∧ supportingFace h σ c = Set.Icc l u :=
  hf.2

/-- Shifting a polygon to the right moves both endpoints of a finite face by the
same amount and preserves its slope. -/
theorem shift (hf : IsFiniteFace h σ l u) (k : ℕ) :
    IsFiniteFace (fun n => if k ≤ n then h (n - k) else ⊤) σ (l + k) (u + k) := by
  obtain ⟨c, hc, hface⟩ := hf.exists_intercept
  have line (n : ℕ) (hn : k ≤ n) : c - σ * k + σ * n = c + σ * ↑(n - k) := by
    rw [Nat.cast_sub hn]
    ring
  refine isFiniteFace_iff.mpr ⟨Nat.add_le_add_right hf.left_le_right k, c - σ * k, ?_, ?_⟩
  · intro n
    dsimp only
    split_ifs with hn
    · rw [line n hn]
      exact hc _
    · exact le_top
  · ext n
    rw [mem_supportingFace, Set.mem_Icc]
    split_ifs with hn
    · rw [line n hn, ← mem_supportingFace, hface, Set.mem_Icc]
      omega
    · simp only [WithTop.top_ne_coe, false_iff]
      omega

/-- The line of the face slope through any point of a finite face supports the sequence. -/
theorem isSupportingLine_untop₀_sub (hf : IsFiniteFace h σ l u) {n : ℕ}
    (hn : n ∈ Set.Icc l u) : IsSupportingLine h σ ((h n).untop₀ - σ * n) := by
  obtain ⟨c, hc, hface⟩ := hf.exists_intercept
  have hn' : h n = ((c + σ * n : ℝ) : WithTop ℝ) :=
    mem_supportingFace.mp (hface.symm.subset hn)
  rw [hn', WithTop.untop₀_coe, add_sub_cancel_right]
  exact hc

/-- The intercept cutting out a finite face is unique. -/
theorem existsUnique_intercept (hf : IsFiniteFace h σ l u) :
    ∃! c : ℝ, IsSupportingLine h σ c ∧ supportingFace h σ c = Set.Icc l u := by
  obtain ⟨c, hc, hface⟩ := hf.exists_intercept
  refine ⟨c, ⟨hc, hface⟩, fun d hd ↦ ?_⟩
  have hlc : l ∈ supportingFace h σ c := hface.symm.subset ⟨le_rfl, hf.left_le_right⟩
  have hld : l ∈ supportingFace h σ d := hd.2.symm.subset ⟨le_rfl, hf.left_le_right⟩
  have hcval := supportingValue_eq_coe_of_mem_supportingFace hc hlc
  have hdval := supportingValue_eq_coe_of_mem_supportingFace hd.1 hld
  exact_mod_cast hdval.symm.trans hcval

/-- A finite face's supporting value is its unique real intercept. -/
theorem existsUnique_supportingValue_eq (hf : IsFiniteFace h σ l u) :
    ∃! c : ℝ, supportingValue h σ = (c : EReal) := by
  obtain ⟨c, hc, hface⟩ := hf.existsUnique_intercept.exists
  have hl : l ∈ supportingFace h σ c := hface.symm.subset ⟨le_rfl, hf.left_le_right⟩
  refine ⟨c, supportingValue_eq_coe_of_mem_supportingFace hc hl, fun d hd ↦ ?_⟩
  exact_mod_cast hd.symm.trans (supportingValue_eq_coe_of_mem_supportingFace hc hl)

/-- A finite face has unique absolute endpoints. -/
theorem unique (hf : IsFiniteFace h σ l u) {l' u' : ℕ}
    (hf' : IsFiniteFace h σ l' u') : l = l' ∧ u = u' := by
  obtain ⟨c, hc, hface⟩ := hf.exists_intercept
  obtain ⟨d, hd, hface'⟩ := hf'.exists_intercept
  have hlc : l ∈ supportingFace h σ c := hface.symm.subset ⟨le_rfl, hf.left_le_right⟩
  have hl'd : l' ∈ supportingFace h σ d := hface'.symm.subset ⟨le_rfl, hf'.left_le_right⟩
  have hcd : c = d := EReal.coe_injective
    ((supportingValue_eq_coe_of_mem_supportingFace hc hlc).symm.trans
      (supportingValue_eq_coe_of_mem_supportingFace hd hl'd))
  subst d
  exact (Set.Icc_eq_Icc_iff hf.left_le_right).mp (hface.symm.trans hface')

/-- If a convex sequence `g` lies above `h` and agrees with it at both endpoints of a finite
face of `h`, then that is also a finite face of `g`. No new contacts appear outside its
interval. -/
theorem of_le_of_eq_endpoints (hf : IsFiniteFace h σ l u) {g : ℕ → WithTop ℝ}
    (hg : IsConvexSeq g) (hhg : h ≤ g) (hl : g l = h l) (hu : g u = h u) :
    IsFiniteFace g σ l u := by
  obtain ⟨c, hc, hface⟩ := hf.exists_intercept
  have hgc : IsSupportingLine g σ c := fun n => (hc n).trans (hhg n)
  have hgl : l ∈ supportingFace g σ c := by
    rw [mem_supportingFace, hl]
    exact mem_supportingFace.mp (hface.symm.subset ⟨le_rfl, hf.left_le_right⟩)
  have hgu : u ∈ supportingFace g σ c := by
    rw [mem_supportingFace, hu]
    exact mem_supportingFace.mp (hface.symm.subset ⟨hf.left_le_right, le_rfl⟩)
  refine ⟨hf.left_le_right, c, hgc, Set.Subset.antisymm ?_ ?_⟩
  · intro n hn
    apply hface.subset
    exact mem_supportingFace.mpr (le_antisymm
      ((hhg n).trans_eq (mem_supportingFace.mp hn)) (hc n))
  · exact (hg.ordConnected_supportingFace hgc).out hgl hgu

/-- The height at the left endpoint of a finite face is finite. -/
theorem left_ne_top (hf : IsFiniteFace h σ l u) : h l ≠ ⊤ := by
  obtain ⟨c, _, hface⟩ := hf.exists_intercept
  have hl : l ∈ supportingFace h σ c :=
    hface.symm.subset ⟨le_rfl, hf.left_le_right⟩
  rw [mem_supportingFace] at hl
  rw [hl]
  exact WithTop.coe_ne_top

/-- The height at the right endpoint of a finite face is finite. -/
theorem right_ne_top (hf : IsFiniteFace h σ l u) : h u ≠ ⊤ := by
  obtain ⟨c, _, hface⟩ := hf.exists_intercept
  have hu : u ∈ supportingFace h σ c :=
    hface.symm.subset ⟨hf.left_le_right, le_rfl⟩
  rw [mem_supportingFace] at hu
  rw [hu]
  exact WithTop.coe_ne_top

/-- The slope times the width of a finite face is the difference of its endpoint heights.
This includes the zero-width singleton case. -/
theorem mul_width_eq_sub (hf : IsFiniteFace h σ l u) :
    σ * (u - l : ℕ) = (h u).untop₀ - (h l).untop₀ := by
  obtain ⟨c, _, hface⟩ := hf.exists_intercept
  have hl := mem_supportingFace.mp (hface.symm.subset ⟨le_rfl, hf.left_le_right⟩)
  have hu := mem_supportingFace.mp (hface.symm.subset ⟨hf.left_le_right, le_rfl⟩)
  rw [hl, hu, WithTop.untop₀_coe, WithTop.untop₀_coe, Nat.cast_sub hf.left_le_right]
  ring

/-- A finite face of positive width has slope equal to its rise divided by its width. -/
theorem slope_eq_div (hf : IsFiniteFace h σ l u) (hlu : l < u) :
    σ = ((h u).untop₀ - (h l).untop₀) / (u - l : ℕ) := by
  exact (eq_div_iff (by exact_mod_cast (Nat.sub_pos_of_lt hlu).ne' :
    ((u - l : ℕ) : ℝ) ≠ 0)).mpr hf.mul_width_eq_sub

/-- A finite height outside a finite face lies strictly above the line of the face slope through
its left endpoint. No convexity is needed. -/
theorem lt_untop₀_of_notMem (hf : IsFiniteFace h σ l u) {k : ℕ} (hk : h k ≠ ⊤)
    (hkf : k ∉ Set.Icc l u) : (h l).untop₀ - σ * l + σ * k < (h k).untop₀ := by
  obtain ⟨c, hc, hface⟩ := hf.exists_intercept
  have hl := mem_supportingFace.mp (hface.symm.subset ⟨le_rfl, hf.left_le_right⟩)
  rw [hl, WithTop.untop₀_coe, add_sub_cancel_right, ← WithTop.coe_lt_coe,
    WithTop.coe_untop₀_of_ne_top hk]
  exact (hc k).lt_of_ne fun heq => hkf (hface ▸ mem_supportingFace.mpr heq.symm)

/-- A finite unit edge strictly before a finite face has slope strictly less than the
face slope. -/
theorem unitSlope_lt (hf : IsFiniteFace h σ l u) (hh : IsConvexSeq h)
    {i : ℕ} (hi : i ∈ finiteEdges h) (hil : i < l) : unitSlope h i < σ := by
  have hif := mem_finiteEdges.mp hi
  have hi_strict := hf.lt_untop₀_of_notMem hif.1 fun hi => by have := hi.1; omega
  have hs := hh.mul_slope_le_sub hf.left_ne_top hif.1 hil.le le_rfl
  rw [Nat.cast_sub hil.le] at hs
  have hil_real : (i : ℝ) < l := Nat.cast_lt.mpr hil
  nlinarith

/-- Every unit edge contained in a finite face has slope equal to the face slope. -/
theorem unitSlope_eq (hf : IsFiniteFace h σ l u) {i : ℕ}
    (hli : l ≤ i) (hiu : i < u) : unitSlope h i = σ := by
  obtain ⟨c, _, hface⟩ := hf.exists_intercept
  have hi : i ∈ supportingFace h σ c := hface.symm.subset ⟨hli, hiu.le⟩
  have hi' : i + 1 ∈ supportingFace h σ c :=
    hface.symm.subset ⟨hli.trans (Nat.le_succ i), hiu⟩
  rw [unitSlope_def]
  rw [mem_supportingFace] at hi hi'
  rw [hi, hi', WithTop.untop₀_coe, WithTop.untop₀_coe]
  push_cast
  ring

/-- A finite unit edge at or after the right endpoint of a finite face has slope strictly
greater than the face slope. -/
theorem lt_unitSlope (hf : IsFiniteFace h σ l u) (hh : IsConvexSeq h)
    {i : ℕ} (hi : i ∈ finiteEdges h) (hui : u ≤ i) : σ < unitSlope h i := by
  have hif := mem_finiteEdges.mp hi
  have hi_strict := hf.lt_untop₀_of_notMem hif.2 fun hi => by have := hi.2; omega
  have hu := hf.mul_width_eq_sub
  have hs := hh.sub_le_mul_slope hf.right_ne_top hif.2
    (hui.trans (Nat.le_succ i)) le_rfl
  rw [Nat.cast_sub (hui.trans (Nat.le_succ i))] at hs
  rw [Nat.cast_sub hf.left_le_right] at hu
  push_cast at hs hi_strict
  have hui_real : (u : ℝ) ≤ i := Nat.cast_le.mpr hui
  nlinarith

/-- A finite face's left endpoint is the first finite index plus the number of finite unit
slopes strictly below the face slope. The finite domain may be bounded or unbounded. -/
theorem left_eq_start_add_ncard_unitSlope_lt (hf : IsFiniteFace h σ l u)
    (hh : IsConvexSeq h) {a : ℕ} (ha : h a ≠ ⊤)
    (hfirst : ∀ n, h n ≠ ⊤ → a ≤ n) :
    l = a + {i | i ∈ finiteEdges h ∧ unitSlope h i < σ}.ncard := by
  have hal : a ≤ l := hfirst l hf.left_ne_top
  have hset : {i | i ∈ finiteEdges h ∧ unitSlope h i < σ} = Set.Ico a l := by
    ext i
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    constructor
    · rintro ⟨hi_edge, hslope⟩
      have hif := mem_finiteEdges.mp hi_edge
      refine ⟨hfirst i hif.1, ?_⟩
      by_contra hil
      have hli : l ≤ i := le_of_not_gt hil
      by_cases hiu : i < u
      · have heq := hf.unitSlope_eq hli hiu
        linarith
      · have hgt := hf.lt_unitSlope hh hi_edge (le_of_not_gt hiu)
        linarith
    · rintro ⟨hai, hil⟩
      have hi : h i ≠ ⊤ := hh.ne_top_of_le_of_le ha hf.left_ne_top hai hil.le
      have hi' : h (i + 1) ≠ ⊤ := hh.ne_top_of_le_of_le ha hf.left_ne_top
        (hai.trans (Nat.le_succ i)) (Nat.succ_le_iff.mpr hil)
      have hi_edge : i ∈ finiteEdges h := mem_finiteEdges.mpr ⟨hi, hi'⟩
      exact ⟨hi_edge, hf.unitSlope_lt hh hi_edge hil⟩
  rw [hset, Set.ncard_Ico_nat]
  omega

/-- A finite face's right endpoint is the first finite index plus the number of finite unit
slopes at most the face slope. The finite domain may be bounded or unbounded. -/
theorem right_eq_start_add_ncard_unitSlope_le (hf : IsFiniteFace h σ l u)
    (hh : IsConvexSeq h) {a : ℕ} (ha : h a ≠ ⊤)
    (hfirst : ∀ n, h n ≠ ⊤ → a ≤ n) :
    u = a + {i | i ∈ finiteEdges h ∧ unitSlope h i ≤ σ}.ncard := by
  have hau : a ≤ u := hfirst u hf.right_ne_top
  have hset : {i | i ∈ finiteEdges h ∧ unitSlope h i ≤ σ} = Set.Ico a u := by
    ext i
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    constructor
    · rintro ⟨hi_edge, hslope⟩
      have hif := mem_finiteEdges.mp hi_edge
      refine ⟨hfirst i hif.1, ?_⟩
      by_contra hiu
      have hgt := hf.lt_unitSlope hh hi_edge (le_of_not_gt hiu)
      linarith
    · rintro ⟨hai, hiu⟩
      have hi : h i ≠ ⊤ := hh.ne_top_of_le_of_le ha hf.right_ne_top hai hiu.le
      have hi' : h (i + 1) ≠ ⊤ := hh.ne_top_of_le_of_le ha hf.right_ne_top
        (hai.trans (Nat.le_succ i)) (Nat.succ_le_iff.mpr hiu)
      have hi_edge : i ∈ finiteEdges h := mem_finiteEdges.mpr ⟨hi, hi'⟩
      refine ⟨hi_edge, ?_⟩
      by_cases hil : i < l
      · exact (hf.unitSlope_lt hh hi_edge hil).le
      · exact (hf.unitSlope_eq (le_of_not_gt hil) hiu).le
  rw [hset, Set.ncard_Ico_nat]
  omega

/-- The finite unit edges of slope `σ` are exactly the unit edges inside the finite face of
slope `σ`. -/
theorem setOf_unitSlope_eq (hf : IsFiniteFace h σ l u) (hh : IsConvexSeq h) :
    {i | i ∈ finiteEdges h ∧ unitSlope h i = σ} = Set.Ico l u := by
  ext i
  simp only [Set.mem_ofPred_eq, Set.mem_Ico]
  refine ⟨fun ⟨hi, hslope⟩ ↦ ⟨le_of_not_gt fun hil ↦ (hf.unitSlope_lt hh hi hil).ne hslope,
    lt_of_not_ge fun hui ↦ (hf.lt_unitSlope hh hi hui).ne' hslope⟩, fun ⟨hli, hiu⟩ ↦ ?_⟩
  exact ⟨mem_finiteEdges.mpr ⟨hh.ne_top_of_le_of_le hf.left_ne_top hf.right_ne_top hli hiu.le,
    hh.ne_top_of_le_of_le hf.left_ne_top hf.right_ne_top (hli.trans (Nat.le_succ i)) hiu⟩,
    hf.unitSlope_eq hli hiu⟩

/-- The number of finite unit edges of slope `σ` is the width `u - l` of the finite face of
slope `σ`. -/
theorem ncard_setOf_unitSlope_eq (hf : IsFiniteFace h σ l u) (hh : IsConvexSeq h) :
    {i | i ∈ finiteEdges h ∧ unitSlope h i = σ}.ncard = u - l := by
  rw [hf.setOf_unitSlope_eq hh, Set.ncard_Ico_nat]

/-- Only finitely many finite unit edges have slope at most the slope of a finite face: all of
them lie before its right endpoint. -/
theorem finite_setOf_unitSlope_le (hf : IsFiniteFace h σ l u) (hh : IsConvexSeq h) :
    {i | i ∈ finiteEdges h ∧ unitSlope h i ≤ σ}.Finite :=
  (Set.finite_Iio u).subset fun _ hi ↦ Set.mem_Iio.mpr <| lt_of_not_ge fun hui ↦
    (hf.lt_unitSlope hh hi.1 hui).not_ge hi.2

/-- **Slope counts lie under the line of slope `σ` through `(0, a)`.** If `h 0 ≤ a` and `h` has
a finite face of slope `σ`, let `N` be the number of finite unit edges of slope at most `σ`. Then
`h N ≤ a + σ N`: these edges are the first `N` edges, and their slopes are at most `σ`. -/
theorem apply_ncard_setOf_unitSlope_le_le (hf : IsFiniteFace h σ l u) (hh : IsConvexSeq h)
    {a : ℝ} (h0 : h 0 ≤ a) :
    h {i | i ∈ finiteEdges h ∧ unitSlope h i ≤ σ}.ncard ≤
      ((a + σ * {i | i ∈ finiteEdges h ∧ unitSlope h i ≤ σ}.ncard : ℝ) : WithTop ℝ) := by
  -- The right endpoint of the face is the number of these edges.
  have hu := hf.right_eq_start_add_ncard_unitSlope_le hh (a := 0)
    (ne_top_of_le_ne_top WithTop.coe_ne_top h0) fun n _ ↦ n.zero_le
  rw [zero_add] at hu
  rw [← hu, ← WithTop.coe_untop₀_of_ne_top hf.right_ne_top, WithTop.coe_le_coe]
  -- The line of slope `σ` through the right endpoint supports `h`, in particular at `0`.
  have h0' := (hf.isSupportingLine_untop₀_sub (Set.right_mem_Icc.mpr hf.left_le_right) 0).trans h0
  rw [WithTop.coe_le_coe] at h0'
  push_cast at h0'
  linarith

end IsFiniteFace

/-- A finite nonempty supporting face of a convex height sequence has absolute endpoints. -/
theorem IsConvexSeq.exists_isFiniteFace_of_finite_supportingFace {h : ℕ → WithTop ℝ}
    (hh : IsConvexSeq h) {σ c : ℝ} (hc : IsSupportingLine h σ c)
    (hfinite : (supportingFace h σ c).Finite)
    (hne : (supportingFace h σ c).Nonempty) :
    ∃ l u : ℕ, IsFiniteFace h σ l u := by
  let s := supportingFace h σ c
  have hsconn : s.OrdConnected := hh.ordConnected_supportingFace hc
  have hsbdd : BddAbove s := hfinite.bddAbove
  have hseq : s = Set.Icc (sInf s) (sSup s) :=
    (hne.ordConnected_iff_of_bdd (OrderBot.bddBelow s) hsbdd).mp hsconn
  have hle : sInf s ≤ sSup s :=
    Nat.sInf_le (Nat.sSup_mem hne hsbdd)
  exact ⟨sInf s, sSup s, hle, c, hc, hseq⟩

/-- Every nonempty convex height sequence with a bounded finite domain has a finite face at
each real slope. The resulting endpoints are absolute indices in the original sequence. -/
theorem IsConvexSeq.exists_isFiniteFace_of_finiteDomain_eq_Icc {h : ℕ → WithTop ℝ}
    (hh : IsConvexSeq h) {a b : ℕ} (hab : a ≤ b)
    (hdom : ∀ n : ℕ, h n ≠ ⊤ ↔ a ≤ n ∧ n ≤ b) (σ : ℝ) :
    ∃ l u : ℕ, IsFiniteFace h σ l u := by
  let values : Set ℝ :=
    (fun n : ℕ ↦ (h n).untop₀ - σ * n) '' Set.Icc a b
  have hvalues_finite : values.Finite := Set.finite_Icc a b |>.image _
  have hvalues_nonempty : values.Nonempty :=
    ⟨(h a).untop₀ - σ * a, a, ⟨le_rfl, hab⟩, rfl⟩
  have hvalues_bdd : BddBelow values := hvalues_finite.bddBelow
  let c := sInf values
  have hc_mem : c ∈ values := hvalues_nonempty.csInf_mem hvalues_finite
  have hc : IsSupportingLine h σ c := by
    intro n
    by_cases hn : a ≤ n ∧ n ≤ b
    · have hn_top : h n ≠ ⊤ := (hdom n).mpr hn
      rw [← WithTop.coe_untop₀_of_ne_top hn_top, WithTop.coe_le_coe]
      have hle : c ≤ (h n).untop₀ - σ * n :=
        csInf_le hvalues_bdd ⟨n, hn, rfl⟩
      linarith
    · have hn_top : h n = ⊤ := not_ne_iff.mp (mt (hdom n).mp hn)
      simp [hn_top]
  have hface_finite : (supportingFace h σ c).Finite := by
    refine Set.Finite.subset (Set.finite_Icc a b) fun n hn ↦ ?_
    rw [mem_supportingFace] at hn
    exact (hdom n).mp (by rw [hn]; exact WithTop.coe_ne_top)
  have hface_nonempty : (supportingFace h σ c).Nonempty := by
    obtain ⟨n, hn, hnc⟩ := hc_mem
    refine ⟨n, ?_⟩
    rw [mem_supportingFace]
    have hn_top : h n ≠ ⊤ := (hdom n).mpr hn
    rw [← WithTop.coe_untop₀_of_ne_top hn_top, WithTop.coe_eq_coe]
    dsimp [c] at hnc
    linarith
  exact hh.exists_isFiniteFace_of_finite_supportingFace hc hface_finite hface_nonempty

/-- Every nonempty convex height sequence with finite domain has a finite face at each real
slope. No endpoints for the finite domain need to be supplied. -/
theorem IsConvexSeq.exists_isFiniteFace_of_finiteDomain {h : ℕ → WithTop ℝ}
    (hh : IsConvexSeq h) (hfinite : {n | h n ≠ ⊤}.Finite)
    (hne : {n | h n ≠ ⊤}.Nonempty) (σ : ℝ) :
    ∃ l u : ℕ, IsFiniteFace h σ l u := by
  let s := {n | h n ≠ ⊤}
  have hsbdd : BddAbove s := hfinite.bddAbove
  have hseq : s = Set.Icc (sInf s) (sSup s) :=
    (hne.ordConnected_iff_of_bdd (OrderBot.bddBelow s) hsbdd).mp hh.ordConnected
  have hle : sInf s ≤ sSup s := Nat.sInf_le (Nat.sSup_mem hne hsbdd)
  apply hh.exists_isFiniteFace_of_finiteDomain_eq_Icc hle
  intro n
  simpa only [s, Set.mem_ofPred_eq, Set.mem_Icc] using Set.ext_iff.mp hseq n

/-- Contact with a supporting line of slope `σ` occurs at or before any finite edge
whose slope is strictly greater than `σ`. -/
theorem IsConvexSeq.supportingFace_subset_Iic_of_lt_unitSlope {h : ℕ → WithTop ℝ}
    (hh : IsConvexSeq h) {σ c : ℝ} (hc : IsSupportingLine h σ c)
    {m : ℕ} (hm : m ∈ finiteEdges h) (hσ : σ < unitSlope h m) :
    supportingFace h σ c ⊆ Set.Iic m := by
  have hmf := mem_finiteEdges.mp hm
  intro n hn
  by_contra hnm
  have hmn : m < n := lt_of_not_ge hnm
  have hn_top : h n ≠ ⊤ := by
    rw [mem_supportingFace] at hn
    rw [hn]
    exact WithTop.coe_ne_top
  have hs := hh.mul_slope_le_sub hn_top hmf.1 hmn.le le_rfl
  rw [Nat.cast_sub hmn.le] at hs
  have hcm := hc m
  rw [← WithTop.coe_untop₀_of_ne_top hmf.1, WithTop.coe_le_coe] at hcm
  have hn_real : (h n).untop₀ = c + σ * n := by
    rw [mem_supportingFace] at hn
    rw [hn, WithTop.untop₀_coe]
  rw [hn_real] at hs
  nlinarith [mul_pos (sub_pos.mpr hσ)
    (sub_pos.mpr (Nat.cast_lt.mpr hmn) : (0 : ℝ) < n - m)]

/-- A finite edge of slope strictly greater than `σ` guarantees a finite nonempty face
of slope `σ`. Its right endpoint, and hence also its left endpoint, is at most the edge
index. The finite domain itself need not be bounded. -/
theorem IsConvexSeq.exists_isFiniteFace_of_lt_unitSlope {h : ℕ → WithTop ℝ}
    (hh : IsConvexSeq h) {σ : ℝ} {m : ℕ} (hm : m ∈ finiteEdges h)
    (hσ : σ < unitSlope h m) :
    ∃ l u : ℕ, IsFiniteFace h σ l u ∧ u ≤ m := by
  have hmf := mem_finiteEdges.mp hm
  let s : Set ℕ := {n | n ≤ m ∧ h n ≠ ⊤}
  have hs : s.Finite := (Set.finite_Iic m).subset fun _ hn ↦ hn.1
  obtain ⟨i, hi, hmin⟩ := Set.exists_min_image s
    (fun n ↦ (h n).untop₀ - σ * n) hs ⟨m, le_rfl, hmf.1⟩
  let c := (h i).untop₀ - σ * i
  have hcm : c ≤ (h m).untop₀ - σ * m := hmin m ⟨le_rfl, hmf.1⟩
  have hc : IsSupportingLine h σ c := by
    intro n
    by_cases hn : h n = ⊤
    · simp [hn]
    rw [← WithTop.coe_untop₀_of_ne_top hn, WithTop.coe_le_coe]
    by_cases hnm : n ≤ m
    · have hcn : c ≤ (h n).untop₀ - σ * n := hmin n ⟨hnm, hn⟩
      linarith
    · have hmn : m ≤ n := (lt_of_not_ge hnm).le
      have htail := hh.mul_slope_le_sub hn hmf.1 hmn le_rfl
      rw [Nat.cast_sub hmn] at htail
      have hprod := mul_nonneg (sub_nonneg.mpr hσ.le)
        (sub_nonneg.mpr (Nat.cast_le.mpr hmn) : (0 : ℝ) ≤ n - m)
      nlinarith
  have hcontact : i ∈ supportingFace h σ c := by
    rw [mem_supportingFace, ← WithTop.coe_untop₀_of_ne_top hi.2, WithTop.coe_eq_coe]
    dsimp [c]
    ring
  have hsub := hh.supportingFace_subset_Iic_of_lt_unitSlope hc hm hσ
  obtain ⟨l, u, hf⟩ := hh.exists_isFiniteFace_of_finite_supportingFace hc
    ((Set.finite_Iic m).subset hsub) ⟨i, hcontact⟩
  refine ⟨l, u, hf, ?_⟩
  obtain ⟨d, hd, hface⟩ := hf.exists_intercept
  exact hh.supportingFace_subset_Iic_of_lt_unitSlope hd hm hσ
    (hface.symm.subset ⟨hf.left_le_right, le_rfl⟩)

/-- A slope strictly below the supremum of the finite unit slopes in `EReal` has a finite face
in a convex sequence, whether its domain of finite heights is bounded or not. -/
theorem IsConvexSeq.exists_isFiniteFace_of_lt_iSup_unitSlope {h : ℕ → WithTop ℝ}
    (hh : IsConvexSeq h) {σ : ℝ}
    (hσ : (σ : EReal) < ⨆ i : finiteEdges h, (unitSlope h i : EReal)) :
    ∃ l u, IsFiniteFace h σ l u := by
  obtain ⟨i, hi⟩ := lt_iSup_iff.mp hσ
  obtain ⟨l, u, hf, _⟩ :=
    hh.exists_isFiniteFace_of_lt_unitSlope i.property (EReal.coe_lt_coe_iff.mp hi)
  exact ⟨l, u, hf⟩

/-- For a convex sequence with infinitely many finite heights, the slopes with a finite face
are exactly those strictly below the supremum of the finite unit slopes in `EReal`.
The supremum may be `⊤`. See Koblitz, Chapter IV §§3–4, and Lazard, §1. -/
theorem IsConvexSeq.exists_isFiniteFace_iff_lt_iSup_unitSlope {h : ℕ → WithTop ℝ}
    (hh : IsConvexSeq h) (hinf : {n | h n ≠ ⊤}.Infinite) {σ : ℝ} :
    (∃ l u, IsFiniteFace h σ l u) ↔ (σ : EReal) < ⨆ i : finiteEdges h, (unitSlope h i : EReal) := by
  refine ⟨?_, hh.exists_isFiniteFace_of_lt_iSup_unitSlope⟩
  rintro ⟨l, u, hf⟩
  obtain ⟨n, hn, hun⟩ := hinf.exists_gt u
  have hu : u ∈ finiteEdges h :=
    mem_finiteEdges.mpr ⟨hf.right_ne_top,
      hh.ne_top_of_le_of_le hf.right_ne_top hn (Nat.le_succ u) hun⟩
  exact lt_iSup_iff.mpr ⟨⟨u, hu⟩, EReal.coe_lt_coe_iff.mpr (hf.lt_unitSlope hh hu le_rfl)⟩

/-- A height sequence lying above a line of slope `τ` meets every line of a smaller slope `σ` in
only finitely many indices: at a contact index `n`, `c + σ n ≥ d + τ n`. No convexity is used. -/
theorem IsSupportingLine.finite_supportingFace {h : ℕ → WithTop ℝ} {τ d σ : ℝ}
    (hd : IsSupportingLine h τ d) (hστ : σ < τ) (c : ℝ) : (supportingFace h σ c).Finite := by
  refine (Set.finite_Iic ⌈(c - d) / (τ - σ)⌉₊).subset fun n hn ↦ ?_
  have hle := hd n
  rw [mem_supportingFace.mp hn, WithTop.coe_le_coe] at hle
  have hn' : (n : ℝ) ≤ (c - d) / (τ - σ) := by
    rw [le_div_iff₀ (sub_pos.mpr hστ)]
    linarith
  exact Set.mem_Iic.mpr (Nat.cast_le.mp (hn'.trans (Nat.le_ceil _)))

/-! ### Supporting faces of lower convex envelopes -/

namespace IsLowerConvexEnvelope

variable {a h : ℕ → WithTop ℝ} {σ c : ℝ}

/-- A height sequence and its lower convex envelope have the same supporting lines. -/
theorem isSupportingLine_iff (hh : IsLowerConvexEnvelope a h) :
    IsSupportingLine h σ c ↔ IsSupportingLine a σ c := by
  rw [TauCeti.isSupportingLine_iff, TauCeti.isSupportingLine_iff, hh.supportingValue_eq]

/-- Every contact point of a supporting line with the point heights is a contact point with
their lower convex envelope. -/
theorem supportingFace_subset (hh : IsLowerConvexEnvelope a h) (hc : IsSupportingLine a σ c) :
    supportingFace a σ c ⊆ supportingFace h σ c := fun n hn =>
  le_antisymm ((hh.le n).trans_eq hn)
    (hh.greatest (isConvexSeq_affine c σ) (isSupportingLine_iff_forall.mp hc) n)

/-- If a lower convex envelope touches a supporting line of its point heights at `n`, then the
point heights touch that line at some index at most `n`. The envelope may touch the line at
indices beyond every contact point, along a ray approached by the points only in the limit. -/
theorem exists_le_mem_supportingFace (hh : IsLowerConvexEnvelope a h)
    (hc : IsSupportingLine a σ c) {n : ℕ} (hn : n ∈ supportingFace h σ c) :
    ∃ k ≤ n, k ∈ supportingFace a σ c := by
  rw [isSupportingLine_iff_forall] at hc
  by_contra hne
  push Not at hne
  -- Every point up to `n` lies strictly above the line, hence above it by a uniform margin.
  let gap : ℕ → ℝ := fun k => if a k = ⊤ then 1 else (a k).untop₀ - (c + σ * k)
  have hgap (k : ℕ) (hk : k ≤ n) : 0 < gap k := by
    by_cases hak : a k = ⊤
    · simp [gap, hak]
    have hlt := (hc k).lt_of_ne (fun h => hne k hk h.symm)
    rw [← WithTop.coe_untop₀_of_ne_top hak, WithTop.coe_lt_coe] at hlt
    simp only [gap, hak, ↓reduceIte]
    linarith
  set ε := (Finset.range (n + 1)).inf' Finset.nonempty_range_add_one gap
  have hεpos : 0 < ε := (Finset.lt_inf'_iff _).mpr fun k hk =>
    hgap k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  -- Tilting the line about the abscissa `n + 1 / 2` gives a convex minorant of the points
  -- lying strictly above the envelope at `n`.
  set δ := ε / (2 * n + 2)
  have hδpos : 0 < δ := div_pos hεpos (by positivity)
  have hδε : δ * (2 * n + 2) = ε := div_mul_cancel₀ ε (by positivity)
  have hminor : (fun k : ℕ => ((c + δ * (2 * n + 1) + (σ - 2 * δ) * k : ℝ) : WithTop ℝ)) ≤ a := by
    intro k
    rcases le_or_gt k n with hk | hk
    · by_cases hak : a k = ⊤
      · simp [hak]
      have hεk : ε ≤ gap k := Finset.inf'_le _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
      simp only [gap, hak, ↓reduceIte] at hεk
      rw [← WithTop.coe_untop₀_of_ne_top hak, WithTop.coe_le_coe]
      nlinarith
    · refine le_trans ?_ (hc k)
      rw [WithTop.coe_le_coe]
      have hk' : (n : ℝ) + 1 ≤ k := by exact_mod_cast hk
      nlinarith
  have hle := hh.greatest (isConvexSeq_affine _ _) hminor n
  rw [hn, WithTop.coe_le_coe] at hle
  nlinarith

/-- A lower convex envelope and its point heights have the same least contact index with a
supporting line of the points. No analogous statement holds for greatest contact indices. -/
theorem isLeast_supportingFace_iff (hh : IsLowerConvexEnvelope a h)
    (hc : IsSupportingLine a σ c) {l : ℕ} :
    IsLeast (supportingFace h σ c) l ↔ IsLeast (supportingFace a σ c) l := by
  refine ⟨fun ⟨hl, hmin⟩ => ?_, fun ⟨hl, hmin⟩ => ⟨hh.supportingFace_subset hc hl, fun m hm => ?_⟩⟩
  · obtain ⟨k, hkl, hk⟩ := hh.exists_le_mem_supportingFace hc hl
    obtain rfl := le_antisymm hkl (hmin (hh.supportingFace_subset hc hk))
    exact ⟨hk, fun m hm => hmin (hh.supportingFace_subset hc hm)⟩
  · obtain ⟨k, hkm, hk⟩ := hh.exists_le_mem_supportingFace hc hm
    exact (hmin hk).trans hkm

end IsLowerConvexEnvelope

end TauCeti
