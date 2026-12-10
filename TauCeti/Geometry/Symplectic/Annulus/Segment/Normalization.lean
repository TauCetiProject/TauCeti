/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Module.ContinuousInverse
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Geometry.Symplectic.Annulus.Collar.Normalization
import TauCeti.Geometry.Symplectic.Annulus.Segment.JetRemoval
import TauCeti.Geometry.Symplectic.Annulus.Segment.Straightening
import TauCeti.Topology.Instances.Real.Strip

/-!
# Normalizing a diffeomorphism of the strip near the boundary of the square

Let `h` be a diffeomorphism of the closed strip `S = ℝ × [0, 1]` commuting with the deck
translation `(x, y) ↦ (x + 1, y)`, fixing both boundary lines `y = 0` and `y = 1` pointwise and
fixing the segment `{0} × [0, 1]` pointwise. By the deck symmetry it fixes every segment
`{k} × [0, 1]`, `k ∈ ℤ`, so it restricts to a diffeomorphism of the square `[0, 1] × [0, 1]` fixing
its boundary pointwise. Such a map arises as the lift of a diffeomorphism of the closed annulus
`(ℝ / ℤ) × [0, 1]` fixing both boundary circles and a radial arc joining them.

This file deforms `h`, through maps of the same kind, into a map equal to the identity near the
boundary of the square: on the collars `ℝ × [0, δ]` and `ℝ × [1 - δ, 1]` of the two lines and on the
bands `|x - k| ≤ δ` around the segments
(`TauCeti.exists_isotopy_eq_self_near_strip_collars_and_segments`). Every map of the family fixes
the boundary of the square pointwise, so the restrictions to the square form an isotopy relative
to the boundary. The deformation does not move `h` away from the boundary of the square: for a
prescribed `η > 0` every map of the family agrees with `h` at the points `(x, y)` with
`η ≤ y ≤ 1 - η` and `|x - round x| ≥ η`.

The deformation runs in three stages, joined by smooth changes of time
(`Real.smoothTransition`), so the whole family is `C^n` jointly in the time and the point.

* **The collars.** `TauCeti.exists_isotopy_eq_self_on_strip_collars` deforms `h` into a map `g`
  equal to the identity on collars of the two lines. Its deformation fixes every segment that `h`
  fixes.
* **The jet along the segment.** Precomposing `g` with the segment jet corrections `K_s` of
  `TauCeti.exists_stripSegmentJetCorrection_hasFDerivAt_comp_one`, which are the identity on the
  collars and fix the vertical lines `x = k`, deforms `g` into a map `g ∘ K_1` tangent to the
  identity along the segment.
* **Straightening near the segments.** `TauCeti.exists_isotopy_eq_self_near_strip_segments`
  deforms `g ∘ K_1` into a map equal to the identity near the segments. Its deformation fixes every
  point that `g ∘ K_1` fixes, so the collars stay fixed.

The three families are joined additively: with the times `σᵢ(t) = smoothTransition(3 t - i)`, the
family `A(σ₀(t)) + (B(σ₁(t)) - B(0)) + (C(σ₂(t)) - C(0))` runs through `A`, then `B`, then `C`,
because each stage ends where the next one begins and at every time at most one of the three times
`σᵢ(t)` lies strictly between `0` and `1`.

In the proof that a diffeomorphism of the closed annulus preserving orientation and each boundary
component is isotopic to the identity, this is the step before Smale's theorem, which applies to
diffeomorphisms of the square equal to the identity near the boundary.

## Main results

* `TauCeti.exists_isotopy_eq_self_near_strip_collars_and_segments`: the deformation of a
  diffeomorphism of the strip fixing both boundary lines and the segment `{0} × [0, 1]` into one
  equal to the identity near them.

## References

* S. Smale, *Diffeomorphisms of the 2-sphere*, Proc. Amer. Math. Soc. 10 (1959), 621–626
  (diffeomorphisms of the square that are the identity near the boundary).
* D. B. A. Epstein, *Curves on 2-manifolds and isotopies*, Acta Math. 115 (1966), 83–107.
-/

public section

noncomputable section

open Set Function
open scoped ContDiff

namespace TauCeti

/-! ### Maps of the strip fixing the boundary of the square -/

/-- The maps through which the deformation runs: maps of the plane commuting with the deck
translations, fixing both boundary lines of the strip and the segment `{0} × [0, 1]` pointwise,
mapping the strip bijectively onto itself, with invertible differential at every point of the
strip. -/
private structure IsSquareMap (f : ℝ × ℝ → ℝ × ℝ) : Prop where
  add_int : ∀ (p : ℝ × ℝ) (k : ℤ), f (p + ((k : ℝ), 0)) = f p + ((k : ℝ), 0)
  mk_zero : ∀ x : ℝ, f (x, 0) = (x, 0)
  mk_one : ∀ x : ℝ, f (x, 1) = (x, 1)
  zero_mk : ∀ y ∈ Icc (0 : ℝ) 1, f (0, y) = (0, y)
  bijOn : BijOn f (univ ×ˢ Icc 0 1) (univ ×ˢ Icc 0 1)
  isInvertible : ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, (fderiv ℝ f p).IsInvertible

private theorem IsSquareMap.comp {f g : ℝ × ℝ → ℝ × ℝ} (hf : IsSquareMap f) (hg : IsSquareMap g)
    (hfd : Differentiable ℝ f) (hgd : Differentiable ℝ g) : IsSquareMap (f ∘ g) where
  add_int p k := by simp only [comp_apply, hg.add_int, hf.add_int]
  mk_zero x := by simp only [comp_apply, hg.mk_zero, hf.mk_zero]
  mk_one x := by simp only [comp_apply, hg.mk_one, hf.mk_one]
  zero_mk y hy := by simp only [comp_apply, hg.zero_mk y hy, hf.zero_mk y hy]
  bijOn := hf.bijOn.comp hg.bijOn
  isInvertible p hp := by
    rw [fderiv_comp p (hfd _) (hgd p)]
    exact (hf.isInvertible _ (hg.bijOn.mapsTo hp)).comp (hg.isInvertible p hp)

/-! ### The three stages -/

/-- The jet removal along the segment, for a map equal to the identity on the collars: a jointly
`C^n` family of maps `K_s` of the kind `IsSquareMap`, equal to the identity on the collars and at
distance at least `η` from the segments `ℤ × [0, 1]`, such that `g ∘ K_1` is tangent to the
identity along the segment `{0} × [0, 1]`. -/
private theorem exists_isSquareMap_segmentJetCorrection {n : ℕ∞} (hn : 1 ≤ n)
    {g : ℝ × ℝ → ℝ × ℝ} (hg : ContDiff ℝ (n + 1) g) (hgs : IsSquareMap g) {δ : ℝ} (hδ : 0 < δ)
    (hcollar : ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, p.2 ≤ δ ∨ 1 - δ ≤ p.2 → g p = p) {η : ℝ}
    (hη : 0 < η) :
    ∃ K : ℝ → ℝ × ℝ → ℝ × ℝ, (ContDiff ℝ n fun q : ℝ × ℝ × ℝ ↦ K q.1 q.2) ∧ K 0 = id ∧
      (∀ s ∈ Icc (0 : ℝ) 1, IsSquareMap (K s) ∧
        ∀ p : ℝ × ℝ, η ≤ |p.1 - round p.1| ∨ p.2 ≤ δ ∨ 1 - δ ≤ p.2 → K s p = p) ∧
      ∀ y ∈ Icc (0 : ℝ) 1,
        HasFDerivAt (g ∘ K 1) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) (0, y) := by
  obtain ⟨α, β, P, hα, hβ, hP, hPp, hP0, hK, hjet⟩ :=
    exists_stripSegmentJetCorrection_hasFDerivAt_comp_one (n := (n : WithTop ℕ∞))
      (by exact_mod_cast hn) hg hgs.zero_mk hδ hcollar
      (fun y hy ↦ hgs.isInvertible _ ⟨mem_univ _, hy⟩) hη
  refine ⟨stripSegmentJetCorrection α β P,
    contDiff_stripSegmentJetCorrection hα hβ (hP.of_le (by exact_mod_cast le_top)),
    stripSegmentJetCorrection_zero α β P, fun s hs ↦ ?_, hjet⟩
  obtain ⟨hbij, hpre, hid, hinv⟩ := hK s hs
  refine ⟨⟨stripSegmentJetCorrection_add_int hPp, fun x ↦ hid _ (Or.inr (Or.inl hδ.le)),
    fun x ↦ hid _ (Or.inr (Or.inr (sub_le_self _ hδ.le))), fun y _ ↦ ?_,
    ?_, fun p _ ↦ hinv p⟩, hid⟩
  · simpa using stripSegmentJetCorrection_intCast_mk (α := α) (β := β) (t := s) hPp hP0 0 y
  · have hb := hbij.bijOn_preimage (t := univ ×ˢ Icc (0 : ℝ) 1)
    rwa [hpre] at hb

/-- The straightening near the segments, for a map equal to the identity on the collars and
tangent to the identity along the segment: a jointly `C^n` family of maps `C_s` of the kind
`IsSquareMap`, agreeing with `g` at distance at least `η` from the segments `ℤ × [0, 1]`, such
that `C_1` is the identity on the collars and near the segments. -/
private theorem exists_isSquareMap_straightening {n : ℕ∞} (hn : 1 ≤ n) {g : ℝ × ℝ → ℝ × ℝ}
    (hg : ContDiff ℝ n g) (hgs : IsSquareMap g) {δ : ℝ}
    (hcollar : ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, p.2 ≤ δ ∨ 1 - δ ≤ p.2 → g p = p)
    (hedge : ∀ y ∈ Icc (0 : ℝ) 1,
      HasFDerivAt g (ContinuousLinearMap.id ℝ (ℝ × ℝ)) (0, y)) {η : ℝ} (hη : 0 < η) :
    ∃ (C : ℝ → ℝ × ℝ → ℝ × ℝ) (δ' : ℝ), 0 < δ' ∧ (ContDiff ℝ n fun q : ℝ × ℝ × ℝ ↦ C q.1 q.2) ∧
      C 0 = g ∧
      (∀ s ∈ Icc (0 : ℝ) 1, IsSquareMap (C s) ∧
        ∀ p : ℝ × ℝ, η ≤ |p.1 - round p.1| → C s p = g p) ∧
      ∀ p ∈ (univ ×ˢ Icc 0 1 : Set (ℝ × ℝ)),
        p.2 ≤ δ ∨ 1 - δ ≤ p.2 ∨ |p.1 - round p.1| ≤ δ' → C 1 p = p := by
  obtain ⟨C, δ', hδ', hCc, hC0, hC, hC1⟩ := exists_isotopy_eq_self_near_strip_segments hn hg
    hgs.add_int hgs.mk_zero hgs.mk_one hgs.zero_mk (fun y hy ↦ (hedge y hy).fderiv)
    hgs.bijOn.mapsTo hgs.bijOn.injOn hgs.isInvertible hη
  refine ⟨C, δ', hδ', hCc, hC0, fun s hs ↦ ?_, fun p hp hpδ ↦ ?_⟩
  · obtain ⟨hper, hfix, hbij, hinv, hfar⟩ := hC s hs
    exact ⟨⟨hper, fun x ↦ hfix _ (hgs.mk_zero x), fun x ↦ hfix _ (hgs.mk_one x),
      fun y hy ↦ hfix _ (hgs.zero_mk y hy), hbij, hinv⟩, hfar⟩
  · -- On the collars `g` is the identity, and the family fixes every point `g` fixes.
    rcases hpδ with hpδ | hpδ | hpδ
    exacts [(hC 1 ⟨zero_le_one, le_rfl⟩).2.1 p (hcollar p hp (Or.inl hpδ)),
      (hC 1 ⟨zero_le_one, le_rfl⟩).2.1 p (hcollar p hp (Or.inr hpδ)), hC1 p hp hpδ]

/-! ### Joining the stages -/

/-- At every time `t`, at most one of the three stage times `σᵢ(t) = smoothTransition (3 t - i)`,
`i = 0, 1, 2`, lies strictly between `0` and `1`; the earlier ones are `1` and the later ones
`0`. -/
private theorem smoothTransition_stages (t : ℝ) :
    (Real.smoothTransition (3 * t - 1) = 0 ∧ Real.smoothTransition (3 * t - 2) = 0) ∨
      (Real.smoothTransition (3 * t) = 1 ∧ Real.smoothTransition (3 * t - 2) = 0) ∨
      (Real.smoothTransition (3 * t) = 1 ∧ Real.smoothTransition (3 * t - 1) = 1) := by
  rcases le_total (3 * t) 1 with h1 | h1
  · exact Or.inl ⟨Real.smoothTransition.zero_of_nonpos (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith)⟩
  rcases le_total (3 * t) 2 with h2 | h2
  · exact Or.inr (Or.inl ⟨Real.smoothTransition.one_of_one_le h1,
      Real.smoothTransition.zero_of_nonpos (by linarith)⟩)
  · exact Or.inr (Or.inr ⟨Real.smoothTransition.one_of_one_le h1,
      Real.smoothTransition.one_of_one_le (by linarith)⟩)

/-- Three jointly `C^n` families `A`, `B`, `C` of maps of the plane, each ending where the next
begins, through maps with a property `Q`, join into one jointly `C^n` family from `A 0` to `C 1`
through maps with the property `Q`: the family
`t ↦ A(σ₀(t)) + (B(σ₁(t)) - B(0)) + (C(σ₂(t)) - C(0))`, for the stage times
`σᵢ(t) = smoothTransition (3 t - i)`. -/
private theorem exists_join {n : ℕ∞} {A B C : ℝ → ℝ × ℝ → ℝ × ℝ}
    (hA : ContDiff ℝ n fun q : ℝ × ℝ × ℝ ↦ A q.1 q.2)
    (hB : ContDiff ℝ n fun q : ℝ × ℝ × ℝ ↦ B q.1 q.2)
    (hC : ContDiff ℝ n fun q : ℝ × ℝ × ℝ ↦ C q.1 q.2) (hAB : A 1 = B 0) (hBC : B 1 = C 0)
    {Q : (ℝ × ℝ → ℝ × ℝ) → Prop} (hQA : ∀ s ∈ Icc (0 : ℝ) 1, Q (A s))
    (hQB : ∀ s ∈ Icc (0 : ℝ) 1, Q (B s)) (hQC : ∀ s ∈ Icc (0 : ℝ) 1, Q (C s)) :
    ∃ H : ℝ → ℝ × ℝ → ℝ × ℝ, (ContDiff ℝ n fun q : ℝ × ℝ × ℝ ↦ H q.1 q.2) ∧ H 0 = A 0 ∧
      H 1 = C 1 ∧ ∀ t, Q (H t) := by
  have hσI (u : ℝ) : Real.smoothTransition u ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  -- The displacement of a stage from its start, at a `C^n` time `σ`.
  have hstage (F : ℝ → ℝ × ℝ → ℝ × ℝ) (hF : ContDiff ℝ n fun q : ℝ × ℝ × ℝ ↦ F q.1 q.2)
      (c : ℝ) : ContDiff ℝ n fun q : ℝ × ℝ × ℝ ↦
        F (Real.smoothTransition (3 * q.1 - c)) q.2 - F 0 q.2 :=
    (hF.comp (((Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)).comp contDiff_fst).prodMk
        contDiff_snd)).sub (hF.comp (contDiff_const.prodMk contDiff_snd))
  obtain ⟨H, hH⟩ : ∃ H : ℝ → ℝ × ℝ → ℝ × ℝ, ∀ t p, H t p = A 0 p +
      (A (Real.smoothTransition (3 * t - 0)) p - A 0 p) +
      (B (Real.smoothTransition (3 * t - 1)) p - B 0 p) +
      (C (Real.smoothTransition (3 * t - 2)) p - C 0 p) := ⟨_, fun _ _ ↦ rfl⟩
  refine ⟨H, ?_, funext fun p ↦ ?_, funext fun p ↦ ?_, fun t ↦ ?_⟩
  · simp only [hH]
    exact (((hA.comp (contDiff_const.prodMk contDiff_snd)).add (hstage A hA 0)).add
      (hstage B hB 1)).add (hstage C hC 2)
  · simp [hH, Real.smoothTransition.zero_of_nonpos]
  · norm_num [hH, Real.smoothTransition.one_of_one_le, hAB, hBC]
  -- At every time the family is one of `A`, `B` and `C`, at a time in `[0, 1]`.
  rcases smoothTransition_stages t with ⟨h1, h2⟩ | ⟨h0, h2⟩ | ⟨h0, h1⟩
  · convert hQA _ (hσI (3 * t - 0)) using 1
    funext p
    rw [hH, h1, h2]
    abel
  · convert hQB _ (hσI (3 * t - 1)) using 1
    funext p
    rw [hH, sub_zero, h0, h2, hAB]
    abel
  · convert hQC _ (hσI (3 * t - 2)) using 1
    funext p
    rw [hH, sub_zero, h0, h1, hAB, hBC]
    abel

/-! ### The deformation -/

/-- **Normalizing a diffeomorphism of the strip near the boundary of the square.** Let `h` be a
`C^(n + 2)` map of the plane, `n ≥ 1`, commuting with the deck translations `(x, y) ↦ (x + k, y)`,
fixing both boundary lines `y = 0` and `y = 1` of the strip `ℝ × [0, 1]` and the segment
`{0} × [0, 1]` pointwise, mapping the strip injectively into itself, with invertible differential
at every point of the strip. For every `η > 0` there is a family `H_t` of maps, jointly `C^n` in
the time and the point, from `H_0 = h` to a map `H_1` which is the identity at the points of the
strip in the collars `y ≤ δ` and `y ≥ 1 - δ` and in the bands `|x - round x| ≤ δ` around the
segments `ℤ × [0, 1]`, for some `δ > 0`, such that every `H_t`, `t ∈ [0, 1]`, commutes with the
deck translations, fixes both lines and the segment `{0} × [0, 1]` pointwise, maps the strip
bijectively onto itself with invertible differential at every point of the strip, and agrees with
`h` at the points `(x, y)` with `η ≤ y ≤ 1 - η` and `|x - round x| ≥ η`. -/
theorem exists_isotopy_eq_self_near_strip_collars_and_segments {n : ℕ∞} (hn : 1 ≤ n)
    {h : ℝ × ℝ → ℝ × ℝ} (hh : ContDiff ℝ (n + 2) h)
    (hper : ∀ (p : ℝ × ℝ) (k : ℤ), h (p + ((k : ℝ), 0)) = h p + ((k : ℝ), 0))
    (h₀ : ∀ x : ℝ, h (x, 0) = (x, 0)) (h₁ : ∀ x : ℝ, h (x, 1) = (x, 1))
    (hseg : ∀ y ∈ Icc (0 : ℝ) 1, h (0, y) = (0, y))
    (hmaps : MapsTo h (univ ×ˢ Icc 0 1) (univ ×ˢ Icc 0 1)) (hinj : InjOn h (univ ×ˢ Icc 0 1))
    (hinv : ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, (fderiv ℝ h p).IsInvertible) {η : ℝ} (hη : 0 < η) :
    ∃ (H : ℝ → ℝ × ℝ → ℝ × ℝ) (δ : ℝ), 0 < δ ∧ (ContDiff ℝ n fun q : ℝ × ℝ × ℝ ↦ H q.1 q.2) ∧
      H 0 = h ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        (∀ (p : ℝ × ℝ) (k : ℤ), H t (p + ((k : ℝ), 0)) = H t p + ((k : ℝ), 0)) ∧
        (∀ x : ℝ, H t (x, 0) = (x, 0)) ∧ (∀ x : ℝ, H t (x, 1) = (x, 1)) ∧
        (∀ y ∈ Icc (0 : ℝ) 1, H t (0, y) = (0, y)) ∧
        BijOn (H t) (univ ×ˢ Icc 0 1) (univ ×ˢ Icc 0 1) ∧
        (∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, (fderiv ℝ (H t) p).IsInvertible) ∧
        ∀ p : ℝ × ℝ, η ≤ p.2 → p.2 ≤ 1 - η → η ≤ |p.1 - round p.1| → H t p = h p) ∧
      ∀ p ∈ (univ ×ˢ Icc 0 1 : Set (ℝ × ℝ)),
        p.2 ≤ δ ∨ 1 - δ ≤ p.2 ∨ |p.1 - round p.1| ≤ δ → H 1 p = p := by
  have hn0 : (n : WithTop ℕ∞) ≠ 0 := (zero_lt_one.trans_le (by exact_mod_cast hn)).ne'
  have hn1 : ((n + 1 : ℕ∞) : WithTop ℕ∞) = n + 1 := by push_cast; rfl
  -- Stage 1: make `h` the identity on collars of the two lines, keeping the segment fixed.
  obtain ⟨A, δ₁, hδ₁, hAc, hA0, hA, hA1⟩ := exists_isotopy_eq_self_on_strip_collars
    (n := n + 1) le_add_self (by rwa [hn1, add_assoc, one_add_one_eq_two]) hper h₀ h₁ hmaps
    hinj hinv hη
  rw [hn1] at hAc
  have hAs (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : IsSquareMap (A t) ∧
      ∀ p : ℝ × ℝ, η ≤ p.2 → p.2 ≤ 1 - η → A t p = h p := by
    obtain ⟨hper', h₀', h₁', hbij, hinv', hband, hfix⟩ := hA t ht
    exact ⟨⟨hper', h₀', h₁', hfix 0 hseg, hbij, hinv'⟩, hband⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hgc : ContDiff ℝ (n + 1) (A 1) := hAc.comp (contDiff_prodMk_right 1)
  have hgd : Differentiable ℝ (A 1) := hgc.differentiable (by simp)
  -- Stage 2: make `A 1` tangent to the identity along the segment.
  obtain ⟨K, hKc, hK0, hK, hjet⟩ :=
    exists_isSquareMap_segmentJetCorrection hn hgc (hAs 1 h1).1 hδ₁ hA1 hη
  have hKd (s : ℝ) : Differentiable ℝ (K s) :=
    (hKc.comp (contDiff_prodMk_right s)).differentiable hn0
  have hBc : ContDiff ℝ n fun q : ℝ × ℝ × ℝ ↦ (A 1 ∘ K q.1) q.2 :=
    (hgc.of_le le_self_add).comp hKc
  -- Stage 3: straighten `A 1 ∘ K 1` near the segments.
  obtain ⟨C, δ₂, hδ₂, hCc, hC0, hC, hC1⟩ := exists_isSquareMap_straightening hn
    (g := A 1 ∘ K 1) (hBc.comp (contDiff_prodMk_right 1))
    ((hAs 1 h1).1.comp (hK 1 h1).1 hgd (hKd 1))
    (fun p hp hpδ ↦ by rw [comp_apply, (hK 1 h1).2 p (Or.inr hpδ), hA1 p hp hpδ]) hjet hη
  obtain ⟨H, hHc, hH0, hH1, hH⟩ := exists_join (B := fun s ↦ A 1 ∘ K s)
    (Q := fun f ↦ IsSquareMap f ∧
      ∀ p : ℝ × ℝ, η ≤ p.2 → p.2 ≤ 1 - η → η ≤ |p.1 - round p.1| → f p = h p)
    (hAc.of_le (by exact_mod_cast le_self_add)) hBc hCc (by simp [hK0]) hC0.symm
    (fun s hs ↦ ⟨(hAs s hs).1, fun p hp₁ hp₂ _ ↦ (hAs s hs).2 p hp₁ hp₂⟩)
    (fun s hs ↦ ⟨(hAs 1 h1).1.comp (hK s hs).1 hgd (hKd s), fun p hp₁ hp₂ hp₃ ↦ by
      rw [comp_apply, (hK s hs).2 p (Or.inl hp₃), (hAs 1 h1).2 p hp₁ hp₂]⟩)
    (fun s hs ↦ ⟨(hC s hs).1, fun p hp₁ hp₂ hp₃ ↦ by
      rw [(hC s hs).2 p hp₃, comp_apply, (hK 1 h1).2 p (Or.inl hp₃), (hAs 1 h1).2 p hp₁ hp₂]⟩)
  refine ⟨H, min δ₁ δ₂, lt_min hδ₁ hδ₂, hHc, hH0.trans hA0, fun t _ ↦ ?_, fun p hp hpδ ↦ ?_⟩
  · obtain ⟨hs, hfar⟩ := hH t
    exact ⟨hs.add_int, hs.mk_zero, hs.mk_one, hs.zero_mk, hs.bijOn, hs.isInvertible, hfar⟩
  · rw [hH1]
    refine hC1 p hp ?_
    rcases hpδ with hpδ | hpδ | hpδ
    exacts [Or.inl (hpδ.trans (min_le_left _ _)),
      Or.inr (Or.inl ((sub_le_sub_left (min_le_left _ _) 1).trans hpδ)),
      Or.inr (Or.inr (hpδ.trans (min_le_right _ _)))]

end TauCeti
