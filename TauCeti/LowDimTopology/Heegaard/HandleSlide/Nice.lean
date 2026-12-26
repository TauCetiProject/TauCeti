/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.HandleSlide
public import TauCeti.LowDimTopology.Heegaard.Nice

/-!
# Corners of the regions after a handle slide, and nice handle slides

This file counts the corners of the regions of the diagram
`TauCeti.HeegaardRegionSystem.handleSlide` obtained from a pointed Heegaard diagram by sliding
the `α`-curve `α₁` through `a` over the `α`-curve `α₂` through `c` along an arc through the region
`R` to the left of the `α`-arc starting at `a`, and shows that a nice handle slide takes a nice
diagram to a nice diagram when `α₁` and `α₂` run the same way along `R`: the same-orientation case
of Ozsváth–Stipsicz–Szabó, Theorem 3.8. The slide with the two curves oriented oppositely along
`R` is reduced to this case in `TauCeti.LowDimTopology.Heegaard.HandleSlide.Opposite`.

**Corners.** Write `D` for the region to the right of the `α`-arc starting at `a`. Every corner of
the old diagram is a corner of the new one with the same label, except that a corner of a region
to the right of `α₂` at a point `q` of `α₂` moves to the copy of `q`, and the two corners of `R` at
`alphaNext a` and at the copy of `alphaNext c` pass to the bigon `Sum.inr c` cut off from `R`. The
new corners are the four corners of each strip along `α₂`, at the two ends of its arc and at
their copies, and the strip along the arc starting at `c` belongs to `D`. In one formula, for
every weight `f` on the new regions
(`TauCeti.HeegaardRegionSystem.sum_sum_cornerRegion_handleSlide`),

`∑ₓ ∑ₖ f(corner) = ∑ₚ ∑ₖ f(old corner) + 2 (f(Sum.inr c) - f(R)) + 4 ∑_q f(strip q)`,

the last sum running over the points `q` of `α₂`. So the regions other than `R` and `D` keep their
corners, the bigon `Sum.inr c` has two corners and every other strip has four; when `R ≠ D`, `R`
loses two corners and `D` gains four, while when `R = D` the common region gains two corners
overall (`TauCeti.HeegaardRegionSystem.cornerCount_handleSlide_inl_of_ne` and its companions).

**Niceness.** In a nice diagram, `R` has at least the four corners at `a`, `alphaNext a`, `c` and
`alphaNext c`, so if it contains no basepoint it is a square, and after the slide its piece
`Sum.inl R` is a bigon. If `D` contains a basepoint, every new region containing no basepoint is
therefore a bigon or a square: a nice handle slide preserves niceness
(`TauCeti.HeegaardRegionSystem.IsNice.handleSlide`). The new regions other than the old ones are
discs, and cutting `R` along an arc and joining a disc to `D` along an arc do not change Euler
characteristics, so the new diagram has the Euler characteristics `Sum.elim χ 1`.

## Main results

* `TauCeti.HeegaardRegionSystem.sum_handleSlideAlphaLeft_inr`: the regions to the left of the
  copied arcs, weighted by any function.
* `TauCeti.HeegaardRegionSystem.sum_sum_cornerRegion_handleSlide`: the corners of the new diagram,
  weighted by any function of their regions.
* `TauCeti.HeegaardRegionSystem.cornerCount_handleSlide_inl_of_ne`,
  `TauCeti.HeegaardRegionSystem.cornerCount_handleSlide_inl_alphaLeft`,
  `TauCeti.HeegaardRegionSystem.cornerCount_handleSlide_inl_alphaRight`,
  `TauCeti.HeegaardRegionSystem.cornerCount_handleSlide_inr_self`,
  `TauCeti.HeegaardRegionSystem.cornerCount_handleSlide_inr_of_ne`: the numbers of corners of the
  new regions.
* `TauCeti.HeegaardRegionSystem.IsNice.handleSlide`: a handle slide of a nice diagram whose band
  opens into a region containing a basepoint gives a nice diagram, when the two curves run the
  same way along `R`.

## References

* P. Ozsváth, A. Stipsicz and Z. Szabó, *Combinatorial Heegaard Floer homology and nice Heegaard
  diagrams*, Adv. Math. **231** (2012), [arXiv:0912.0830](https://arxiv.org/abs/0912.0830),
  Definition 3.4 (nice handle slides) and Theorem 3.8 (nice moves preserve niceness).
-/

public section

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  {H : HeegaardRegionSystem n Point Region Basepoint} {a c : Point}

/-- The region `R` has corners at `a`, `alphaNext a`, `c` and `alphaNext c`, so at least
four. -/
theorem IsHandleSlideArc.four_le_cornerCount [Fintype Point] [DecidableEq Region]
    (h : H.IsHandleSlideArc a c) : 4 ≤ H.cornerCount (H.alphaLeft a) := by
  classical
  rw [cornerCount_eq_card]
  have hinj : Function.Injective fun k : Fin 4 => (![H.alphaNext a, H.alphaNext c, a, c] k, k) :=
    fun k₁ k₂ e => (Prod.ext_iff.1 e).2
  calc 4 = (Finset.univ.image fun k : Fin 4 =>
        (![H.alphaNext a, H.alphaNext c, a, c] k, k)).card := by
        rw [Finset.card_image_of_injective _ hinj]
        simp
    _ ≤ _ := Finset.card_le_card fun x hx => by
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hx
      fin_cases k <;> simp [cornerRegion_eq, h.alphaRight_eq_alphaLeft]

variable [DecidableEq Point]

/-- The new regions to the right of the arcs of `α₂`: the region `D` to the right of the `α`-arc
starting at `a` for the arc starting at `c`, and the strip `Sum.inr q` for the arc starting at any
other point `q`. Summing a function of them over the points of `α₂` splits accordingly. -/
theorem sum_handleSlideRightRegion {M : Type*} [AddCommMonoid M] [Fintype Point]
    (f : Region ⊕ {q // H.alpha q = H.alpha c} → M) :
    ∑ q : {q // H.alpha q = H.alpha c}, f (H.handleSlideRightRegion a c q) =
      f (Sum.inl (H.alphaRight a)) +
        ∑ q : {q // H.alpha q = H.alpha c}, if q = ⟨c, rfl⟩ then 0 else f (Sum.inr q) := by
  have hpt (q : {q // H.alpha q = H.alpha c}) : f (H.handleSlideRightRegion a c q) =
      (if q = ⟨c, rfl⟩ then f (Sum.inl (H.alphaRight a)) else 0) +
        if q = ⟨c, rfl⟩ then 0 else f (Sum.inr q) := by
    obtain ⟨q, hq⟩ := q
    by_cases hqc : q = c
    · subst q
      simp
    · have hqc' : (⟨q, hq⟩ : {q // H.alpha q = H.alpha c}) ≠ ⟨c, rfl⟩ :=
        fun e => hqc (congrArg Subtype.val e)
      simp [hqc', H.handleSlideRightRegion_of_ne hq hqc]
  simp only [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

variable (h : H.IsHandleSlideArc a c)

include h

section Corner

/-- The corners at an old point off `α₂`, other than `alphaNext a`, are unchanged. -/
theorem cornerRegion_handleSlide_inl_of_alpha_ne {p : Point} (hp : H.alpha p ≠ H.alpha c)
    (hpa : p ≠ H.alphaNext a) :
    (H.handleSlide h).cornerRegion (Sum.inl p) = Sum.inl ∘ H.cornerRegion p := by
  funext k
  fin_cases k <;> simp [cornerRegion_eq, hpa, hp]

/-- The corner of `R` at `alphaNext a` passes to the bigon `Sum.inr c`. -/
theorem cornerRegion_handleSlide_inl_alphaNext :
    (H.handleSlide h).cornerRegion (Sum.inl (H.alphaNext a)) =
      ![Sum.inr ⟨c, rfl⟩, Sum.inl (H.alphaRight a), Sum.inl (H.alphaLeft (H.alphaNext a)),
        Sum.inl (H.alphaRight (H.alphaNext a))] := by
  funext k
  fin_cases k <;> simp [cornerRegion_eq, h.alpha_ne]

/-- At a point of `α₂`, the corners on the side of the copy are the strips along the two arcs of
`α₂` at that point. -/
theorem cornerRegion_handleSlide_inl_of_alpha_eq {p : Point} (hp : H.alpha p = H.alpha c) :
    (H.handleSlide h).cornerRegion (Sum.inl p) =
      ![Sum.inl (H.alphaLeft (H.alphaNext.symm p)),
        H.handleSlideRightRegion a c (H.alphaNext.symm p), Sum.inl (H.alphaLeft p),
        H.handleSlideRightRegion a c p] := by
  funext k
  fin_cases k <;> simp [cornerRegion_eq, h.ne_alphaNext hp]

/-- At the copy of a point `q` of `α₂`, the corners are the old corners of `q` to the right of
`α₂`, beyond the copy (except that at the copy of `alphaNext c` the corner of `R` passes to the
bigon `Sum.inr c`), and the strips along the two arcs of `α₂` at `q`. -/
theorem cornerRegion_handleSlide_inr (q : {q // H.alpha q = H.alpha c}) :
    (H.handleSlide h).cornerRegion (Sum.inr q) =
      ![Sum.inl (H.alphaRight q), H.handleSlideRightRegion a c q,
        H.handleSlideAlphaLeft c (Sum.inr q),
        H.handleSlideRightRegion a c (H.alphaNext.symm q)] := by
  rw [cornerRegion_eq, handleSlide_alphaNext, handleSlide_alphaLeft, handleSlide_alphaRight,
    h.handleSlideAlphaLeft_handleSlideAlphaNext_symm_inr,
    h.handleSlideAlphaRight_handleSlideAlphaNext_symm_inr, handleSlideAlphaRight_inr]

/-- The corners at an old point, weighted by a function `f` of their regions, compared with the
old corners: the corner of `R` at `alphaNext a` passes to the bigon `Sum.inr c`, and at a point of
`α₂` the corners on the side of the copy pass to the strips. -/
private theorem sum_cornerRegion_handleSlide_inl
    (f : Region ⊕ {q // H.alpha q = H.alpha c} → ℤ) (p : Point) :
    ∑ k, f ((H.handleSlide h).cornerRegion (Sum.inl p) k) =
      ∑ k, f (Sum.inl (H.cornerRegion p k)) +
        (if p = H.alphaNext a then f (Sum.inr ⟨c, rfl⟩) - f (Sum.inl (H.alphaLeft a)) else 0) +
        (if H.alpha p = H.alpha c then
          f (H.handleSlideRightRegion a c (H.alphaNext.symm p)) -
              f (Sum.inl (H.alphaRight (H.alphaNext.symm p))) +
            (f (H.handleSlideRightRegion a c p) - f (Sum.inl (H.alphaRight p)))
        else 0) := by
  by_cases hpC : H.alpha p = H.alpha c
  · rw [cornerRegion_handleSlide_inl_of_alpha_eq h hpC]
    simp only [Fin.sum_univ_four, h.ne_alphaNext hpC, hpC, ↓reduceIte, cornerRegion_eq]
    simp
    ring
  · by_cases hpa : p = H.alphaNext a
    · subst hpa
      rw [cornerRegion_handleSlide_inl_alphaNext h]
      simp [Fin.sum_univ_four, h.alpha_ne, cornerRegion_eq]
      ring
    · rw [cornerRegion_handleSlide_inl_of_alpha_ne h hpC hpa]
      simp [hpa, hpC]

/-- The regions to the left of the copied arcs, weighted by a function `f`, are the old regions to
the right of the arcs of `α₂`, except that the bigon `Sum.inr c` takes the place of `R` to the left
of the arc of `α₁'` from the copy of `alphaNext c`. -/
theorem sum_handleSlideAlphaLeft_inr {M : Type*} [AddCommGroup M] [Fintype Point]
    (f : Region ⊕ {q // H.alpha q = H.alpha c} → M) :
    ∑ q : {q // H.alpha q = H.alpha c}, f (H.handleSlideAlphaLeft c (Sum.inr q)) =
      ∑ q : {q // H.alpha q = H.alpha c}, f (Sum.inl (H.alphaRight q)) +
        (f (Sum.inr ⟨c, rfl⟩) - f (Sum.inl (H.alphaLeft a))) := by
  have hpt (q : {q // H.alpha q = H.alpha c}) : f (H.handleSlideAlphaLeft c (Sum.inr q)) =
      f (Sum.inl (H.alphaRight (H.alphaNext.symm q))) +
        if q = ⟨H.alphaNext c, by simp⟩ then
          f (Sum.inr ⟨c, rfl⟩) - f (Sum.inl (H.alphaLeft a)) else 0 := by
    by_cases hq : q = ⟨H.alphaNext c, by simp⟩
    · subst hq
      simp [h.alphaRight_eq_alphaLeft]
    · have hq' : q.val ≠ H.alphaNext c := fun e => hq (Subtype.ext e)
      simp [hq, H.handleSlideAlphaLeft_inr_of_ne hq']
  simp only [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [H.sum_alphaNext_symm (fun q => f (Sum.inl (H.alphaRight q)))]

/-- **The corners after a handle slide.** Weighting the corners of the new diagram by a function
`f` of their regions gives the weighted old corners, with the two corners of `R` at
`alphaNext a` and at the copy of `alphaNext c` moved to the bigon `Sum.inr c`, plus the four
corners of the strip along each arc of `α₂`. -/
theorem sum_sum_cornerRegion_handleSlide [Fintype Point]
    (f : Region ⊕ {q // H.alpha q = H.alpha c} → ℤ) :
    ∑ x, ∑ k, f ((H.handleSlide h).cornerRegion x k) =
      ∑ p, ∑ k, f (Sum.inl (H.cornerRegion p k)) +
        2 * (f (Sum.inr ⟨c, rfl⟩) - f (Sum.inl (H.alphaLeft a))) +
        4 * ∑ q : {q // H.alpha q = H.alpha c}, f (H.handleSlideRightRegion a c q) := by
  -- The corners at the copies.
  have hcopy (q : {q // H.alpha q = H.alpha c}) :
      ∑ k, f ((H.handleSlide h).cornerRegion (Sum.inr q) k) =
        f (Sum.inl (H.alphaRight q)) + f (H.handleSlideRightRegion a c q) +
          f (H.handleSlideAlphaLeft c (Sum.inr q)) +
          f (H.handleSlideRightRegion a c (H.alphaNext.symm q)) := by
    rw [cornerRegion_handleSlide_inr h, Fin.sum_univ_four]
    simp
  have hsplit (g : Point → ℤ) : ∑ p, (if H.alpha p = H.alpha c then g p else 0) =
      ∑ q : {q // H.alpha q = H.alpha c}, g q := by
    rw [← Finset.sum_filter]
    exact Finset.sum_subtype _ (by simp) g
  rw [Fintype.sum_sum_type]
  simp only [sum_cornerRegion_handleSlide_inl h, hcopy, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hsplit, sum_handleSlideAlphaLeft_inr h,
    Finset.sum_sub_distrib]
  rw [H.sum_alphaNext_symm (fun q => f (H.handleSlideRightRegion a c q)),
    H.sum_alphaNext_symm (fun q => f (Sum.inl (H.alphaRight q)))]
  ring

variable [Fintype Point] [DecidableEq Region]

/-- The number of corners of a new region, through
`TauCeti.HeegaardRegionSystem.sum_sum_cornerRegion_handleSlide` with the indicator of the
region. -/
private theorem cornerCount_handleSlide (r : Region ⊕ {q // H.alpha q = H.alpha c}) :
    ((H.handleSlide h).cornerCount r : ℤ) =
      (∑ p, ∑ k, if Sum.inl (H.cornerRegion p k) = r then 1 else 0) +
        2 * ((if Sum.inr ⟨c, rfl⟩ = r then 1 else 0) -
          if Sum.inl (H.alphaLeft a) = r then 1 else 0) +
        4 * ((if Sum.inl (H.alphaRight a) = r then 1 else 0) +
          ∑ q : {q // H.alpha q = H.alpha c}, if q = ⟨c, rfl⟩ then 0 else
            if Sum.inr q = r then 1 else 0) := by
  have hR := sum_handleSlideRightRegion (H := H) (a := a) (c := c)
    fun s => if s = r then (1 : ℤ) else 0
  rw [cornerCount_eq_sum_sum, sum_sum_cornerRegion_handleSlide h fun s => if s = r then 1 else 0,
    hR]

/-- A region other than `R` and `D` keeps its corners. -/
theorem cornerCount_handleSlide_inl_of_ne {r : Region} (hR : r ≠ H.alphaLeft a)
    (hD : r ≠ H.alphaRight a) :
    (H.handleSlide h).cornerCount (Sum.inl r) = H.cornerCount r := by
  have := cornerCount_handleSlide h (Sum.inl r)
  simp only [Sum.inl.injEq, reduceCtorEq, ↓reduceIte, Ne.symm hR, Ne.symm hD, ite_self,
    Finset.sum_const_zero] at this
  rw [← Nat.cast_inj (R := ℤ), this, cornerCount_eq_sum_sum]
  ring

/-- `R` loses two corners to the bigon `Sum.inr c`, which has them at `alphaNext a` and at the
copy of `alphaNext c`. -/
theorem cornerCount_handleSlide_inl_alphaLeft (hRD : H.alphaLeft a ≠ H.alphaRight a) :
    (H.handleSlide h).cornerCount (Sum.inl (H.alphaLeft a)) + 2 =
      H.cornerCount (H.alphaLeft a) := by
  have := cornerCount_handleSlide h (Sum.inl (H.alphaLeft a))
  simp only [Sum.inl.injEq, reduceCtorEq, ↓reduceIte, Ne.symm hRD, ite_self,
    Finset.sum_const_zero] at this
  rw [← Nat.cast_inj (R := ℤ), Nat.cast_add, this, cornerCount_eq_sum_sum]
  ring

/-- The region `D`, into which the band opens, gains the four corners of the strip along the
`α₂`-arc starting at `c`. -/
theorem cornerCount_handleSlide_inl_alphaRight (hRD : H.alphaLeft a ≠ H.alphaRight a) :
    (H.handleSlide h).cornerCount (Sum.inl (H.alphaRight a)) =
      H.cornerCount (H.alphaRight a) + 4 := by
  have := cornerCount_handleSlide h (Sum.inl (H.alphaRight a))
  simp only [Sum.inl.injEq, reduceCtorEq, ↓reduceIte, hRD, ite_self,
    Finset.sum_const_zero] at this
  rw [← Nat.cast_inj (R := ℤ), Nat.cast_add, this, cornerCount_eq_sum_sum]
  push_cast
  ring

/-- The piece of `R` cut off by the band is a bigon. -/
theorem cornerCount_handleSlide_inr_self :
    (H.handleSlide h).cornerCount (Sum.inr ⟨c, rfl⟩) = 2 := by
  have := cornerCount_handleSlide h (Sum.inr ⟨c, rfl⟩)
  simp only [reduceCtorEq, ↓reduceIte, Sum.inr.injEq, Finset.sum_const_zero] at this
  have h₀ : (∑ x : {q // H.alpha q = H.alpha c},
      if x = ⟨c, rfl⟩ then (0 : ℤ) else if x = ⟨c, rfl⟩ then 1 else 0) = 0 :=
    Finset.sum_eq_zero fun x _ => by split_ifs <;> rfl
  rw [← Nat.cast_inj (R := ℤ), this, h₀]
  norm_num

/-- The strip along an `α₂`-arc other than the one starting at `c` is a square. -/
theorem cornerCount_handleSlide_inr_of_ne {q : {q // H.alpha q = H.alpha c}}
    (hq : q ≠ ⟨c, rfl⟩) : (H.handleSlide h).cornerCount (Sum.inr q) = 4 := by
  have := cornerCount_handleSlide h (Sum.inr q)
  simp only [reduceCtorEq, ↓reduceIte, Sum.inr.injEq, Ne.symm hq, Finset.sum_const_zero] at this
  rw [← Nat.cast_inj (R := ℤ), this]
  rw [Finset.sum_eq_single q (fun q' _ hq' => by simp [hq']) (by simp)]
  simp [hq]

end Corner

/-- **Nice handle slides preserve niceness**, when the two curves run the same way along `R`
(the same-orientation case of Ozsváth–Stipsicz–Szabó, Theorem 3.8; the opposite orientation is
`TauCeti.HeegaardRegionSystem.IsNice.oppositeHandleSlide`). Slide the `α`-curve through `a`
over the `α`-curve through `c` along an arc through the region `R` to the left of the `α`-arc
starting at `a`, as described by `IsHandleSlideArc`, in a nice diagram. If the band opens into a
region `D` containing a basepoint, the new diagram is nice: the new labels `Sum.inr q` (the strips
and the bigon cut off from `R`) receive Euler characteristic one and the old labels `Sum.inl r`
keep `χ r`. If `R` contains no basepoint, the piece `Sum.inl R` it retains is a bigon. -/
theorem IsNice.handleSlide [Fintype Point] [DecidableEq Region] {χ : Region → ℤ}
    (hH : H.IsNice χ) (hD : ∃ z, H.basepoint z = H.alphaRight a) :
    (H.handleSlide h).IsNice (Sum.elim χ 1) := by
  rw [isNice_iff]
  rintro (r | q) hr
  · have hr' : ∀ z, H.basepoint z ≠ r := fun z hz => hr z (by simp [hz])
    have hrD : r ≠ H.alphaRight a := by
      rintro rfl
      obtain ⟨z, hz⟩ := hD
      exact hr' z hz
    obtain ⟨hχ, hcount⟩ := isNice_iff.1 hH r hr'
    refine ⟨hχ, ?_⟩
    by_cases hrR : r = H.alphaLeft a
    · subst hrR
      have h₄ := h.four_le_cornerCount
      have h₂ := cornerCount_handleSlide_inl_alphaLeft h hrD
      omega
    · rw [cornerCount_handleSlide_inl_of_ne h hrR hrD]
      exact hcount
  · refine ⟨rfl, ?_⟩
    by_cases hq : q = ⟨c, rfl⟩
    · subst hq
      exact Or.inl (cornerCount_handleSlide_inr_self h)
    · exact Or.inr (cornerCount_handleSlide_inr_of_ne h hq)

end HeegaardRegionSystem

end TauCeti
