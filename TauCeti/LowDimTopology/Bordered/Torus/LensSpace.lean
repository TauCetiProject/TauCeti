/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.Torus.Glue
import TauCeti.Algebra.BigOperators.Fin
import TauCeti.GroupTheory.Perm.Fin
import TauCeti.GroupTheory.Perm.SumCongr
import TauCeti.Logic.Equiv.Fin.Rotate

/-!
# Gluing solid tori into the lens spaces `L(n + 1, 1)`

Two solid tori glued along their boundaries give the lens space `L(p, 1)` when the meridian of the
first winds `p` times along the longitude of the second. This file constructs, for `p = n + 1`, the
bordered Heegaard diagram of the first solid torus with the boundary of
`TauCeti.BorderedHeegaardRegionSystem.dualSolidTorus`, glues it to the solid-torus diagram
`TauCeti.BorderedHeegaardRegionSystem.solidTorus` by `TauCeti.BorderedHeegaardRegionSystem.glue`,
and computes the hat homology of the resulting closed diagram of genus two: it has rank `n + 1`,
the rank of `\widehat{HF}(L(n + 1, 1))`. Together with the three-sphere and `S¹ × S²` of
`TauCeti.LowDimTopology.Bordered.Torus.Glue`, this realises on glued diagrams the gluings of two
solid tori along the three boundary parametrizations computed algebraically in
`TauCeti.LowDimTopology.Bordered.Torus.Pairing`.

**The diagram.** Draw the punctured torus as the unit square of
`TauCeti.BorderedHeegaardRegionSystem.dualSolidTorus`: the arc `1` is the bottom side, running from
the boundary point `2` to the boundary point `0`, and the arc `0` is the left side, running from the
boundary point `1` to the boundary point `3`. The `β`-circle is a closed line of slope `n + 1`,
oriented downwards. It crosses the left side once, at the intersection point `0`, and the bottom
side `n + 1` times, at the intersection points `1, …, n + 1` from right to left, and it meets them
in this order (`TauCeti.BorderedHeegaardRegionSystem.lensSolidTorus_betaNext`). Its `n + 2` segments
cut the square into the `n + 3` regions `0, …, n + 2`: the segment starting at the intersection
point `j` has the region `j` on its left and the region `j + 1` on its right. The region `0` is the
triangle at the lower-right corner, the region `n + 2` the triangle at the upper-left corner, and
the regions between them are strips; the strip `n + 1` contains the lower-left corner, with the
basepoint, and the strip `1` the upper-right corner. This is
`TauCeti.BorderedHeegaardRegionSystem.lensSolidTorus`.

**Generators and domains.** A generator is a single intersection point
(`TauCeti.BorderedHeegaardIntersectionSystem.genusOneGeneratorEquiv`); the intersection point `0`
occupies the arc `0` and the others the arc `1`. Let `D` be a domain from `x` to `y`, both on the
arc `1`, and let `δ_j = D j - D (j + 1)` be the coefficient of its boundary on the `β`-segment
starting at `j`. Going along the `β`-circle, `δ` jumps by one at the points of `x` and of `y`, so
the sum of the `δ_j`, which telescopes to `D 0 - D (n + 2)`, is `(n + 2) δ_0` plus the difference of
the positions of the two points. When the border class of `D` vanishes at the boundary point `1`,
the regions `n + 2` and `1` have the same multiplicity, so this sum is `δ_0`. Then `(n + 1) δ_0` is
a difference of two positions in `1, …, n + 1`, which forces `δ_0 = 0` and `x = y`, and `D` is
constant (`TauCeti.BorderedHeegaardRegionSystem.eq_of_isDomainBetween_lensSolidTorus`,
`TauCeti.BorderedHeegaardRegionSystem.apply_eq_of_isDomainBetween_lensSolidTorus`). This is where
the factor `n + 1` of `H₁(L(n + 1, 1)) = ℤ / (n + 1)` appears.

**The glued diagram.** Glued to `solidTorus`, whose generator occupies the arc `0`, the generators
of `TauCeti.BorderedHeegaardRegionSystem.glueLensSolidTorus n` are the `n + 1` points on the arc
`1` (`TauCeti.BorderedHeegaardRegionSystem.card_generator_glueLensSolidTorus`). Seen from
`solidTorus`, the intervals on both sides of the boundary point `1` lie beside its region `1`, so
the restriction of a domain of the glued diagram to `lensSolidTorus n` has no border there. Hence
every domain of the glued diagram joins a generator to itself and is a multiple of the whole surface
(`TauCeti.BorderedHeegaardRegionSystem.eq_of_isDomainBetween_glueLensSolidTorus`,
`TauCeti.BorderedHeegaardRegionSystem.apply_eq_of_isDomainBetween_glueLensSolidTorus`). So the glued
diagram has no nonzero periodic domain and is weakly admissible, its hat differential vanishes, and
its hat homology has rank `n + 1`
(`TauCeti.BorderedHeegaardRegionSystem.finrank_hatHomology_glueLensSolidTorus`). For `n = 0` this is
a second diagram of the three-sphere. That the incidence data come from actual surfaces, and that
the glued diagram presents `L(n + 1, 1)`, is geometric and not part of this file.

## Main definitions

* `TauCeti.BorderedHeegaardRegionSystem.lensSolidTorus`: the bordered Heegaard diagram of the
  solid torus whose meridian winds `n + 1` times.
* `TauCeti.BorderedHeegaardRegionSystem.glueLensSolidTorus`: the closed diagram of genus two
  obtained by gluing it to `solidTorus`, of `L(n + 1, 1)`.

## Main results

* `TauCeti.BorderedHeegaardRegionSystem.isOppositeBoundary_lensSolidTorus_solidTorus`: the two
  pieces have opposite boundaries.
* `TauCeti.BorderedHeegaardRegionSystem.eq_of_isDomainBetween_lensSolidTorus`,
  `TauCeti.BorderedHeegaardRegionSystem.apply_eq_of_isDomainBetween_lensSolidTorus`: domains of
  `lensSolidTorus n` between generators on the arc `1` with no border at the boundary point `1`.
* `TauCeti.BorderedHeegaardRegionSystem.card_generator_glueLensSolidTorus`: the glued diagram has
  `n + 1` generators.
* `TauCeti.BorderedHeegaardRegionSystem.eq_of_isDomainBetween_glueLensSolidTorus`,
  `TauCeti.BorderedHeegaardRegionSystem.apply_eq_of_isDomainBetween_glueLensSolidTorus`,
  `TauCeti.BorderedHeegaardRegionSystem.periodicDomains_glueLensSolidTorus`,
  `TauCeti.BorderedHeegaardRegionSystem.weaklyAdmissible_glueLensSolidTorus`: its domains, periodic
  domains and admissibility.
* `TauCeti.BorderedHeegaardRegionSystem.finrank_hatHomology_glueLensSolidTorus`: its hat homology
  has rank `n + 1`.

## References

* R. Lipshitz, P. Ozsváth and D. Thurston, *Bordered Heegaard Floer homology*, Mem. Amer. Math.
  Soc. **254** (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687), Section 4.1
  (gluing bordered Heegaard diagrams), Chapter 9 (the pairing theorem) and Chapter 11 (solid tori
  and their framings).
* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §3 (the hat homology of lens spaces).
-/

public section

noncomputable section

namespace TauCeti

namespace BorderedHeegaardRegionSystem

open Equiv

variable (n : ℕ)

/-- The successor along the `α`-arcs of `lensSolidTorus n`: the rotation of `Fin (n + 2)` and the
transposition of `Fin 2`, carried over by exchanging the intersection point `0` with the boundary
node of the arc `1`. -/
private def lensSolidTorusAlphaNext : Perm (Fin (n + 2) ⊕ Fin 2) :=
  swap (.inl 0) (.inr 1) * Perm.sumCongr (finRotate (n + 2)) (swap 0 1) * swap (.inl 0) (.inr 1)

/-- The `α`-arc through each intersection point of `lensSolidTorus n`. -/
private def lensSolidTorusAlpha (j : Fin (n + 2)) : Fin 2 ⊕ Empty :=
  .inl (if j = 0 then 0 else 1)

/-- The nodes on each `α`-arc of `lensSolidTorus n` form one cycle: after exchanging the
intersection point `0` with the boundary node of the arc `1`, the nodes of the arc `1` are those of
the rotation of `Fin (n + 2)`, and those of the arc `0` those of the transposition of `Fin 2`. -/
private theorem lensSolidTorusAlphaNext_isCycleOn (c : Fin 2 ⊕ Empty) :
    (lensSolidTorusAlphaNext n).IsCycleOn
      {v | Sum.elim (lensSolidTorusAlpha n) Sum.inl v = c} := by
  set g : Perm (Fin (n + 2) ⊕ Fin 2) := swap (.inl 0) (.inr 1)
  have hσ : lensSolidTorusAlphaNext n =
      g * Perm.sumCongr (finRotate (n + 2)) (swap 0 1) * g⁻¹ := by
    rw [swap_inv]
    rfl
  rcases c with a | e
  · obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> simp
    · have h : {v | Sum.elim (lensSolidTorusAlpha n) Sum.inl v = .inl 0} =
          g '' (Sum.inr '' Set.univ) := by
        ext v
        rw [Set.mem_image_equiv, symm_swap]
        rcases v with j | b
        · by_cases hj : j = 0 <;> simp [lensSolidTorusAlpha, hj, swap_apply_def]
        · fin_cases b <;> simp [swap_apply_def]
      rw [hσ, h]
      refine Perm.IsCycleOn.conj (Perm.IsCycleOn.sumCongr_inr ?_ _)
      convert Perm.isCycleOn_swap (a := (0 : Fin 2)) (b := 1) using 1
      ext b
      fin_cases b <;> simp
    · have h : {v | Sum.elim (lensSolidTorusAlpha n) Sum.inl v = .inl 1} =
          g '' (Sum.inl '' Set.univ) := by
        ext v
        rw [Set.mem_image_equiv, symm_swap]
        rcases v with j | b
        · by_cases hj : j = 0 <;> simp [lensSolidTorusAlpha, hj, swap_apply_def]
        · fin_cases b <;> simp [swap_apply_def]
      rw [hσ, h]
      exact Perm.IsCycleOn.conj (Perm.IsCycleOn.sumCongr_inl isCycleOn_finRotate _)
  · exact e.elim

private theorem lensSolidTorusAlphaNext_apply (v : Fin (n + 2) ⊕ Fin 2) :
    lensSolidTorusAlphaNext n v = swap (.inl 0) (.inr 1)
      (Perm.sumCongr (finRotate (n + 2)) (swap 0 1) (swap (.inl 0) (.inr 1) v)) :=
  (rfl)

private theorem lensSolidTorusAlphaNext_symm_inl_zero :
    (lensSolidTorusAlphaNext n).symm (.inl 0) = .inr 0 := by
  rw [symm_apply_eq, lensSolidTorusAlphaNext_apply]
  simp [swap_apply_def]

private theorem lensSolidTorusAlphaNext_symm_inr_zero :
    (lensSolidTorusAlphaNext n).symm (.inr 0) = .inl 0 := by
  rw [symm_apply_eq, lensSolidTorusAlphaNext_apply]
  simp [swap_apply_def]

private theorem lensSolidTorusAlphaNext_symm_inl_one :
    (lensSolidTorusAlphaNext n).symm (.inl 1) = .inr 1 := by
  rw [symm_apply_eq, lensSolidTorusAlphaNext_apply]
  simp [swap_apply_def]

private theorem lensSolidTorusAlphaNext_symm_inr_one :
    (lensSolidTorusAlphaNext n).symm (.inr 1) = .inl (Fin.last (n + 1)) := by
  rw [symm_apply_eq, lensSolidTorusAlphaNext_apply]
  simp [swap_apply_def]

private theorem lensSolidTorusAlphaNext_symm_inl_succ {i : Fin (n + 1)} (hi : i ≠ 0) :
    (lensSolidTorusAlphaNext n).symm (.inl i.succ) = .inl i.castSucc := by
  rw [symm_apply_eq, lensSolidTorusAlphaNext_apply]
  simp [swap_apply_def, hi]

/-- **The bordered Heegaard diagram of a solid torus whose meridian winds `n + 1` times**: the
punctured torus with the arcs of `TauCeti.BorderedHeegaardRegionSystem.dualSolidTorus`, the arc `1`
along the bottom side from the boundary point `2` to the boundary point `0` and the arc `0` along
the left side from the boundary point `1` to the boundary point `3`, and a `β`-circle of slope
`n + 1`. The `β`-circle crosses the arc `0` at the intersection point `0` and the arc `1` at the
intersection points `1, …, n + 1`, in this order along both curves; the segment of the `β`-circle
starting at the intersection point `j` has the region `j` on its left and the region `j + 1` on its
right. The basepoint lies in the region `n + 1`. Glued to
`TauCeti.BorderedHeegaardRegionSystem.solidTorus`, it gives a diagram of the lens space
`L(n + 1, 1)` (`TauCeti.BorderedHeegaardRegionSystem.glueLensSolidTorus`). -/
def lensSolidTorus :
    BorderedHeegaardRegionSystem 1 4 (Fin 2) Empty (Fin (n + 2)) (Fin (n + 3)) where
  alpha := lensSolidTorusAlpha n
  beta _ := 0
  arcEnd := dualSolidTorus.arcEnd
  alphaNext := lensSolidTorusAlphaNext n
  alphaNext_isCycleOn := lensSolidTorusAlphaNext_isCycleOn n
  betaNext := finRotate (n + 2)
  betaNext_isCycleOn _ := by
    convert isCycleOn_finRotate using 1
    exact Set.eq_univ_of_forall fun _ ↦ Subsingleton.elim _ _
  alphaLeft := Sum.elim (fun j ↦ if j = 0 then (Fin.last (n + 1)).castSucc else j.succ)
    ![Fin.last (n + 2), 1]
  alphaRight := Sum.elim Fin.castSucc ![1, 0]
  betaLeft := Fin.castSucc
  betaRight := Fin.succ
  borderRegion :=
    ![(Fin.last (n + 1)).castSucc, Fin.last (n + 2), 1, 0, (Fin.last (n + 1)).castSucc]
  crossingCompatible j := by
    rw [HeegaardRegionSystem.isCrossingCompatible_iff]
    induction j using Fin.cases with
    | zero =>
      rw [Fin.finRotate_symm_zero]
      simp [lensSolidTorusAlphaNext_symm_inl_zero]
    | succ i =>
      left
      rw [Fin.finRotate_symm_succ]
      obtain rfl | hi := eq_or_ne i 0
      · simp [lensSolidTorusAlphaNext_symm_inl_one]
      · simp [lensSolidTorusAlphaNext_symm_inl_succ n hi, hi]
  alphaLeft_inr a := by
    rw [dualSolidTorus_arcEnd]
    fin_cases a <;> rfl
  alphaRight_inr a := by
    rw [dualSolidTorus_arcEnd]
    fin_cases a <;> rfl
  alphaLeft_symm_inr a := by
    rw [dualSolidTorus_arcEnd]
    obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> simp
    exacts [by simp [lensSolidTorusAlphaNext_symm_inr_zero],
      by simp [lensSolidTorusAlphaNext_symm_inr_one]]
  alphaRight_symm_inr a := by
    rw [dualSolidTorus_arcEnd]
    obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> simp
    exacts [by simp [lensSolidTorusAlphaNext_symm_inr_zero],
      by simp [lensSolidTorusAlphaNext_symm_inr_one]]
  borderRegion_last := rfl
  regionCovered r := by
    refine .inr (.inl ?_)
    induction r using Fin.lastCases with
    | last => exact ⟨Fin.last _, .inr rfl⟩
    | cast i => exact ⟨i, .inl rfl⟩

variable {n}

/-- The intersection point `0` of `lensSolidTorus n` lies on the arc `0`, the others on the
arc `1`. -/
@[simp]
theorem lensSolidTorus_alpha (j : Fin (n + 2)) :
    (lensSolidTorus n).alpha j = .inl (if j = 0 then 0 else 1) :=
  (rfl)

/-- The arcs of `lensSolidTorus n` end where those of
`TauCeti.BorderedHeegaardRegionSystem.dualSolidTorus` do: the arc `0` runs from the boundary point
`1` to the boundary point `3`, the arc `1` from the boundary point `2` to the boundary point `0`. -/
theorem lensSolidTorus_arcEnd : ⇑(lensSolidTorus n).arcEnd = Sum.elim ![1, 2] ![3, 0] :=
  dualSolidTorus_arcEnd

/-- Along the arc `1` of `lensSolidTorus n`, the boundary node is followed by the
intersection points `1, 2, …, n + 1`; along the arc `0`, the boundary node and the intersection
point `0` follow each other. -/
theorem lensSolidTorus_alphaNext : (lensSolidTorus n).alphaNext =
    swap (.inl 0) (.inr 1) * Perm.sumCongr (finRotate (n + 2)) (swap 0 1) *
      swap (.inl 0) (.inr 1) :=
  (rfl)

/-- Along the `β`-circle of `lensSolidTorus n`, the intersection points follow each other in
their order. -/
@[simp]
theorem lensSolidTorus_betaNext : (lensSolidTorus n).betaNext = finRotate (n + 2) :=
  (rfl)

/-- The regions to the left of the `α`-segments of `lensSolidTorus n`. -/
theorem lensSolidTorus_alphaLeft : (lensSolidTorus n).alphaLeft =
    Sum.elim (fun j ↦ if j = 0 then (Fin.last (n + 1)).castSucc else j.succ)
      ![Fin.last (n + 2), 1] :=
  (rfl)

/-- The regions to the right of the `α`-segments of `lensSolidTorus n`. -/
theorem lensSolidTorus_alphaRight :
    (lensSolidTorus n).alphaRight = Sum.elim Fin.castSucc ![1, 0] :=
  (rfl)

/-- The `β`-segment starting at the intersection point `j` of `lensSolidTorus n` has the region `j`
on its left. -/
@[simp]
theorem lensSolidTorus_betaLeft (j : Fin (n + 2)) :
    (lensSolidTorus n).betaLeft j = j.castSucc :=
  (rfl)

/-- The `β`-segment starting at the intersection point `j` of `lensSolidTorus n` has the region
`j + 1` on its right. -/
@[simp]
theorem lensSolidTorus_betaRight (j : Fin (n + 2)) :
    (lensSolidTorus n).betaRight j = j.succ :=
  (rfl)

/-- The boundary intervals of `lensSolidTorus n` lie beside the regions `n + 1`, `n + 2`, `1`, `0`
and `n + 1`. -/
theorem lensSolidTorus_borderRegion : (lensSolidTorus n).borderRegion =
    ![(Fin.last (n + 1)).castSucc, Fin.last (n + 2), 1, 0, (Fin.last (n + 1)).castSucc] :=
  (rfl)

/-- The basepoint of `lensSolidTorus n` lies in the region `n + 1`. -/
@[simp]
theorem lensSolidTorus_borderRegion_zero :
    (lensSolidTorus n).borderRegion 0 = (Fin.last (n + 1)).castSucc :=
  (rfl)

/-- The generator of `lensSolidTorus n` at the intersection point `0` occupies the arc `0`, every
other generator the arc `1`. -/
@[simp]
theorem occupied_lensSolidTorus (x : (lensSolidTorus n).Generator) :
    (lensSolidTorus n).occupied x = {if x.point 0 = 0 then 0 else 1} :=
  BorderedHeegaardIntersectionSystem.occupied_eq_singleton_of_alpha_eq (lensSolidTorus_alpha _)

/-- **The solid torus with winding meridian and the solid torus have opposite boundaries**, as
`TauCeti.BorderedHeegaardRegionSystem.dualSolidTorus` and `solidTorus` do. -/
theorem isOppositeBoundary_lensSolidTorus_solidTorus :
    IsOppositeBoundary (lensSolidTorus n) solidTorus := by
  refine isOppositeBoundary_iff.2 fun c ↦ ?_
  rw [solidTorus_arcEnd, lensSolidTorus_arcEnd]
  rcases c with a | a <;> fin_cases a <;> decide

/-- Every region of `lensSolidTorus n` lies beside its `β`-circle. -/
theorem isPointCovered_lensSolidTorus : (lensSolidTorus n).IsPointCovered := by
  refine isPointCovered_iff.2 fun r ↦ ?_
  induction r using Fin.lastCases with
  | last => exact ⟨Fin.last _, .inr (.inr (.inr rfl))⟩
  | cast i => exact ⟨i, .inr (.inr (.inl rfl))⟩

/-! ### Domains of the solid torus with winding meridian -/

/-- The generators of `lensSolidTorus n` on the arc `1` are those away from the intersection
point `0`. -/
private theorem val_point_ne_zero_of_occupied_lensSolidTorus {z : (lensSolidTorus n).Generator}
    (hz : (lensSolidTorus n).occupied z = {1}) : (z.point 0 : ℕ) ≠ 0 := by
  rw [occupied_lensSolidTorus, Finset.singleton_inj] at hz
  intro h0
  simp [show z.point 0 = 0 from Fin.ext h0] at hz

/-- Along the `β`-circle of `lensSolidTorus n`, the coefficient `D j - D (j + 1)` of the boundary of
a domain from `x` to `y`, both away from the intersection point `0`, drops by one at the point of
`x` and rises by one at the point of `y`. -/
private theorem sub_eq_of_isDomainBetween_lensSolidTorus {x y : (lensSolidTorus n).Generator}
    {D : Fin (n + 3) → ℤ} (hD : (lensSolidTorus n).IsDomainBetween x y D)
    (hx : (x.point 0 : ℕ) ≠ 0) (hy : (y.point 0 : ℕ) ≠ 0) (q : Fin (n + 2)) :
    D q.castSucc - D q.succ = D 0 - D 1 - (if (x.point 0 : ℕ) ≤ q then 1 else 0) +
      (if (y.point 0 : ℕ) ≤ q then 1 else 0) := by
  have hβ (q : Fin (n + 2)) :
      D ((finRotate (n + 2)).symm q).castSucc - D ((finRotate (n + 2)).symm q).succ -
          (D q.castSucc - D q.succ) =
        (if x.point 0 = q then 1 else 0) - (if y.point 0 = q then 1 else 0) := by
    simpa [BorderedHeegaardIntersectionSystem.generatorChain_apply,
      Subsingleton.elim ((lensSolidTorus n).beta q) 0] using congrFun (isDomainBetween_iff.1 hD).2 q
  induction q using Fin.induction with
  | zero => simp [hx, hy]
  | succ i ih =>
    have h := hβ i.succ
    rw [Fin.finRotate_symm_succ] at h
    simp only [Fin.ext_iff, Fin.val_succ, Fin.val_castSucc] at h ih ⊢
    split_ifs at h ih ⊢ <;> omega

/-- The counting argument behind `eq_of_isDomainBetween_lensSolidTorus`: a domain between generators
on the arc `1` whose border class vanishes at the boundary point `1` has no `β`-boundary, and joins
a generator to itself. -/
private theorem point_eq_and_forall_of_isDomainBetween_lensSolidTorus
    {x y : (lensSolidTorus n).Generator} {D : Fin (n + 3) → ℤ}
    (hD : (lensSolidTorus n).IsDomainBetween x y D) (hx : (lensSolidTorus n).occupied x = {1})
    (hy : (lensSolidTorus n).occupied y = {1}) (h1 : (lensSolidTorus n).borderClass D 1 = 0) :
    x.point 0 = y.point 0 ∧ ∀ i : Fin (n + 2), D i.castSucc = D i.succ := by
  have ha := val_point_ne_zero_of_occupied_lensSolidTorus hx
  have hb := val_point_ne_zero_of_occupied_lensSolidTorus hy
  have hδ := sub_eq_of_isDomainBetween_lensSolidTorus hD ha hb
  set a := x.point 0
  set b := y.point 0
  -- Adding up along the `β`-circle, the coefficients telescope to `D 0 - D (n + 2)`, and the
  -- border class at the boundary point `1` is `D (n + 2) - D 1`.
  have hcount (c : Fin (n + 2)) :
      ∑ q : Fin (n + 2), (if (c : ℕ) ≤ q then (1 : ℤ) else 0) = n + 2 - c := by
    have hfilter : Finset.univ.filter (fun q : Fin (n + 2) ↦ (c : ℕ) ≤ q) = Finset.Ici c := by
      ext
      simp
    rw [Finset.sum_boole, hfilter, Fin.card_Ici, Nat.cast_sub c.isLt.le]
    push_cast
    ring
  have hsum := Fin.sum_univ_castSucc_sub_succ D
  rw [Finset.sum_congr rfl fun q _ ↦ hδ q, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    hcount, hcount, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have h1' : D (Fin.last (n + 2)) = D 1 := by
    simpa [lensSolidTorus_borderRegion, sub_eq_zero] using h1
  have hk : ((n : ℤ) + 1) * (D 0 - D 1) = b - a := by
    push_cast at hsum
    linarith
  -- Since `1 ≤ a, b ≤ n + 1`, `(n + 1) (D 0 - D 1) = b - a` forces `D 0 = D 1`.
  have ha₁ : (1 : ℤ) ≤ (a : ℕ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 ha
  have hb₁ : (1 : ℤ) ≤ (b : ℕ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hb
  have ha₂ : ((a : ℕ) : ℤ) ≤ n + 1 := by exact_mod_cast Nat.lt_succ_iff.1 a.isLt
  have hb₂ : ((b : ℕ) : ℤ) ≤ n + 1 := by exact_mod_cast Nat.lt_succ_iff.1 b.isLt
  have hn : (0 : ℤ) ≤ n + 1 := by positivity
  have hk0 : D 0 - D 1 = 0 := by
    rcases lt_trichotomy (D 0 - D 1) 0 with h | h | h
    · have := mul_le_mul_of_nonneg_left (show D 0 - D 1 ≤ -1 by omega) hn
      linarith
    · exact h
    · have := mul_le_mul_of_nonneg_left (show 1 ≤ D 0 - D 1 by omega) hn
      linarith
  have hab : a = b := by
    rw [hk0, mul_zero, eq_comm, sub_eq_zero] at hk
    exact Fin.ext (by exact_mod_cast hk.symm)
  refine ⟨hab, fun i ↦ ?_⟩
  have := hδ i
  rw [hab, hk0] at this
  linarith

/-- **A domain of `lensSolidTorus n` between generators on the arc `1` with no border at the
boundary point `1` joins a generator to itself**: the `β`-boundary of a domain from `x` to `y` jumps
by one at their points, and adding up its coefficients along the `β`-circle gives
`(n + 1) (D 0 - D 1)` as the difference of the positions of the two points, of absolute value at
most `n`. -/
theorem eq_of_isDomainBetween_lensSolidTorus {x y : (lensSolidTorus n).Generator}
    {D : Fin (n + 3) → ℤ} (hD : (lensSolidTorus n).IsDomainBetween x y D)
    (hx : (lensSolidTorus n).occupied x = {1}) (hy : (lensSolidTorus n).occupied y = {1})
    (h1 : (lensSolidTorus n).borderClass D 1 = 0) : x = y :=
  (lensSolidTorus n).genusOneGeneratorEquiv.injective <| by
    simpa using (point_eq_and_forall_of_isDomainBetween_lensSolidTorus hD hx hy h1).1

/-- **Such a domain is a multiple of the whole surface**: a domain of `lensSolidTorus n` between
generators on the arc `1` with no border at the boundary point `1` has the same multiplicity in
every region. In particular its border class vanishes. -/
theorem apply_eq_of_isDomainBetween_lensSolidTorus {x y : (lensSolidTorus n).Generator}
    {D : Fin (n + 3) → ℤ} (hD : (lensSolidTorus n).IsDomainBetween x y D)
    (hx : (lensSolidTorus n).occupied x = {1}) (hy : (lensSolidTorus n).occupied y = {1})
    (h1 : (lensSolidTorus n).borderClass D 1 = 0) (r : Fin (n + 3)) :
    D r = D ((lensSolidTorus n).borderRegion 0) := by
  have h := (point_eq_and_forall_of_isDomainBetween_lensSolidTorus hD hx hy h1).2
  have h0 (r : Fin (n + 3)) : D r = D 0 := by
    induction r using Fin.induction with
    | zero => rfl
    | succ i ih => rw [← h, ← ih]
  rw [h0 r, h0 ((lensSolidTorus n).borderRegion 0)]

/-! ### Gluing into a lens space -/

/-- **The closed diagram of genus two of the lens space `L(n + 1, 1)`**: the solid torus with
winding meridian `TauCeti.BorderedHeegaardRegionSystem.lensSolidTorus n` glued to the solid-torus
diagram `TauCeti.BorderedHeegaardRegionSystem.solidTorus` along their boundaries, with the glued
`α`-circle `a` made of the two arcs `a`. -/
def glueLensSolidTorus (n : ℕ) : HeegaardRegionSystem (1 + 1) (Fin (n + 2) ⊕ Unit)
    (GlueRegion (lensSolidTorus n) solidTorus) Unit :=
  glue (lensSolidTorus n) solidTorus (Equiv.emptySum _ _)
    isOppositeBoundary_lensSolidTorus_solidTorus isPointCovered_lensSolidTorus
    isPointCovered_solidTorus

/-- `glueLensSolidTorus n` is the gluing of `lensSolidTorus n` to `solidTorus`. -/
theorem glueLensSolidTorus_def : glueLensSolidTorus n =
    glue (lensSolidTorus n) solidTorus (Equiv.emptySum _ _)
      isOppositeBoundary_lensSolidTorus_solidTorus isPointCovered_lensSolidTorus
      isPointCovered_solidTorus :=
  (rfl)

/-- **The glued diagram has `n + 1` generators**: the generator of `solidTorus` occupies the arc
`0`, so the generator of `lensSolidTorus n` must occupy the arc `1`, at one of the points
`1, …, n + 1`. -/
theorem card_generator_glueLensSolidTorus :
    Fintype.card (glueLensSolidTorus n).Generator = n + 1 := by
  have hcompl (x₂ : solidTorus.Generator) : (solidTorus.occupied x₂)ᶜ = {1} := by
    rw [occupied_solidTorus]
    decide
  -- The generators of the glued diagram are those of its intersection data, the gluing of the
  -- intersection data of the two solid tori.
  rw [← Nat.card_eq_fintype_card, glueLensSolidTorus_def, glue_toHeegaardIntersectionSystem,
    Nat.card_congr (BorderedHeegaardIntersectionSystem.glueGeneratorEquiv _),
    Nat.card_congr ((Equiv.prodUnique _ _).subtypeEquiv
      (q := fun x ↦ (lensSolidTorus n).occupied x = {1}) fun x ↦ by rw [hcompl]; rfl),
    Nat.card_congr ((lensSolidTorus n).genusOneGeneratorEquiv.subtypeEquiv
      (p := fun x ↦ (lensSolidTorus n).occupied x = {1}) (q := fun j ↦ j ≠ 0) fun x ↦ by
        simp [occupied_lensSolidTorus]),
    ← Nat.card_congr (finSuccAboveEquiv 0), Nat.card_eq_fintype_card, Fintype.card_fin]

section Glue

variable {e : (Empty ⊕ Empty) ⊕ Fin 2 ≃ Fin (1 + 1)}

/-- The occupancy of the generator of `lensSolidTorus n` cut out of a generator of the glued
diagram: the arc `1`, left unoccupied by the generator of `solidTorus`. -/
private theorem occupied_glueLeft_lensSolidTorus
    (x : (glue (lensSolidTorus n) solidTorus e isOppositeBoundary_lensSolidTorus_solidTorus
      isPointCovered_lensSolidTorus isPointCovered_solidTorus).Generator) :
    (lensSolidTorus n).occupied (BorderedHeegaardIntersectionSystem.glueLeft e x) = {1} := by
  have h := (BorderedHeegaardIntersectionSystem.glueGeneratorEquiv e x).property
  rw [occupied_solidTorus] at h
  exact (congrArg (fun z ↦ (lensSolidTorus n).occupied z.1)
    (BorderedHeegaardIntersectionSystem.coe_glueGeneratorEquiv e x)).symm.trans
      (h.trans (by decide : ({0}ᶜ : Finset (Fin 2)) = {1}))

/-- `eq_of_isDomainBetween_glueLensSolidTorus` and `apply_eq_of_isDomainBetween_glueLensSolidTorus`,
for any numbering `e` of the glued `α`-circles. -/
private theorem eq_and_apply_eq_of_isDomainBetween_glue_lensSolidTorus
    {x y : (glue (lensSolidTorus n) solidTorus e isOppositeBoundary_lensSolidTorus_solidTorus
      isPointCovered_lensSolidTorus isPointCovered_solidTorus).Generator}
    {D : GlueRegion (lensSolidTorus n) solidTorus → ℤ}
    (hD : (glue (lensSolidTorus n) solidTorus e isOppositeBoundary_lensSolidTorus_solidTorus
      isPointCovered_lensSolidTorus isPointCovered_solidTorus).IsDomainBetween x y D) :
    x = y ∧ ∀ r, D r = D (glueRegionLeft (lensSolidTorus n) solidTorus
      ((lensSolidTorus n).borderRegion 0)) := by
  obtain ⟨hD₁, -⟩ := isDomainBetween_glue_iff.1 hD
  have hR (i : Fin 5) : glueRegionLeft (lensSolidTorus n) solidTorus
      ((lensSolidTorus n).borderRegion i) =
        glueRegionRight (lensSolidTorus n) solidTorus (solidTorus.borderRegion i.rev) :=
    glueRegionLeft_borderRegion _ _ i
  -- The intervals on either side of the boundary point `1` lie beside the region `1` of
  -- `solidTorus`.
  have h1 : (lensSolidTorus n).borderClass (D ∘ glueRegionLeft (lensSolidTorus n) solidTorus) 1 =
      0 := by
    rw [borderClass_apply, Function.comp_apply, Function.comp_apply, hR, hR]
    simp [solidTorus_borderRegion]
  have hx := occupied_glueLeft_lensSolidTorus x
  have hy := occupied_glueLeft_lensSolidTorus y
  refine ⟨?_, fun r ↦ ?_⟩
  · refine (BorderedHeegaardIntersectionSystem.glueGeneratorEquiv e).injective (Subtype.ext ?_)
    refine (BorderedHeegaardIntersectionSystem.coe_glueGeneratorEquiv e x).trans
      ((Prod.ext ?_ (Subsingleton.elim _ _)).trans
        (BorderedHeegaardIntersectionSystem.coe_glueGeneratorEquiv e y).symm)
    exact eq_of_isDomainBetween_lensSolidTorus hD₁ hx hy h1
  · have hL (r : Fin (n + 3)) : D (glueRegionLeft (lensSolidTorus n) solidTorus r) =
        D (glueRegionLeft (lensSolidTorus n) solidTorus ((lensSolidTorus n).borderRegion 0)) :=
      apply_eq_of_isDomainBetween_lensSolidTorus hD₁ hx hy h1 r
    -- Both regions of `solidTorus` meet the boundary, so they are glued to regions of
    -- `lensSolidTorus n`.
    rcases exists_glueRegionLeft_or_exists_glueRegionRight (lensSolidTorus n) solidTorus r with
      ⟨r, rfl⟩ | ⟨r, rfl⟩
    · exact hL r
    · obtain rfl | rfl : r = 0 ∨ r = 1 := by fin_cases r <;> simp
      · simpa [hR 4, solidTorus_borderRegion] using hL ((lensSolidTorus n).borderRegion 4)
      · simpa [hR 2, solidTorus_borderRegion] using hL ((lensSolidTorus n).borderRegion 2)

end Glue

/-- **No domain of the glued diagram of `L(n + 1, 1)` joins two distinct generators.** The
restriction of a domain to `lensSolidTorus n` is a domain between generators on the arc `1` with no
border at the boundary point `1`, since the intervals on both sides of that point lie beside the
region `1` of `solidTorus`; so it joins a generator to itself
(`TauCeti.BorderedHeegaardRegionSystem.eq_of_isDomainBetween_lensSolidTorus`). This is the
combinatorial form of the `n + 1` generators lying in distinct classes of
`H₁(L(n + 1, 1)) = ℤ / (n + 1)`. -/
theorem eq_of_isDomainBetween_glueLensSolidTorus {x y : (glueLensSolidTorus n).Generator}
    {D : GlueRegion (lensSolidTorus n) solidTorus → ℤ}
    (hD : (glueLensSolidTorus n).IsDomainBetween x y D) : x = y :=
  (eq_and_apply_eq_of_isDomainBetween_glue_lensSolidTorus (e := Equiv.emptySum _ _) hD).1

/-- **Every domain of the glued diagram of `L(n + 1, 1)` is a multiple of the whole surface**: its
restriction to `lensSolidTorus n` is constant
(`TauCeti.BorderedHeegaardRegionSystem.apply_eq_of_isDomainBetween_lensSolidTorus`), and both
regions of `solidTorus` meet the boundary, so they are glued to regions of `lensSolidTorus n`.
This is the combinatorial form of `H₂(L(n + 1, 1)) = 0`. -/
theorem apply_eq_of_isDomainBetween_glueLensSolidTorus {x y : (glueLensSolidTorus n).Generator}
    {D : GlueRegion (lensSolidTorus n) solidTorus → ℤ}
    (hD : (glueLensSolidTorus n).IsDomainBetween x y D)
    (r : GlueRegion (lensSolidTorus n) solidTorus) :
    D r = D ((glueLensSolidTorus n).basepoint ()) :=
  (eq_and_apply_eq_of_isDomainBetween_glue_lensSolidTorus (e := Equiv.emptySum _ _) hD).2 r

/-- **The glued diagram has no nonzero periodic domain**: a periodic domain joins a generator to
itself, so it is a multiple of the whole surface, with multiplicity zero at the basepoint. -/
@[simp]
theorem periodicDomains_glueLensSolidTorus : (glueLensSolidTorus n).periodicDomains = ⊥ := by
  refine (AddSubgroup.eq_bot_iff_forall _).2 fun P hP ↦ funext fun r ↦ ?_
  have : Nonempty (glueLensSolidTorus n).Generator :=
    Fintype.card_pos_iff.1 (card_generator_glueLensSolidTorus.symm ▸ Nat.succ_pos n)
  obtain ⟨hx, hz⟩ :=
    (HeegaardRegionSystem.isDomainBetween_self_iff (x := Classical.arbitrary _)).2 hP
  rw [apply_eq_of_isDomainBetween_glueLensSolidTorus hx r, hz]
  rfl

/-- The glued diagram is weakly admissible. -/
theorem weaklyAdmissible_glueLensSolidTorus : (glueLensSolidTorus n).WeaklyAdmissible :=
  HeegaardRegionSystem.weaklyAdmissible_of_periodicDomains_eq_bot
    periodicDomains_glueLensSolidTorus

/-- **The hat differential of the glued diagram vanishes**, for every choice of Euler
characteristics of the regions: distinct generators are joined by no domain, and the diagram is
weakly admissible, so no domain from a generator to itself is counted. -/
@[simp]
theorem hatDifferential_glueLensSolidTorus
    (χ : GlueRegion (lensSolidTorus n) solidTorus → ℤ) :
    (glueLensSolidTorus n).hatDifferential χ = 0 :=
  HeegaardRegionSystem.hatDifferential_eq_zero_iff.2 fun x y ↦ by
    obtain rfl | hxy := eq_or_ne x y
    · exact weaklyAdmissible_glueLensSolidTorus.hatCoefficient_self χ x
    · refine HeegaardRegionSystem.hatCoefficient_eq_zero_of_hatDomains_eq_empty
        (Set.eq_empty_of_forall_notMem fun D hD ↦ hxy ?_)
      exact eq_of_isDomainBetween_glueLensSolidTorus
        (HeegaardRegionSystem.mem_hatDomains_iff.1 hD).1

/-- The hat differential of the glued diagram squares to zero, since it vanishes. -/
theorem hatDifferential_glueLensSolidTorus_comp_self_eq_zero
    (χ : GlueRegion (lensSolidTorus n) solidTorus → ℤ) :
    (glueLensSolidTorus n).hatDifferential χ ∘ₗ (glueLensSolidTorus n).hatDifferential χ = 0 := by
  rw [hatDifferential_glueLensSolidTorus, LinearMap.zero_comp]

/-- **The hat homology of the glued diagram has rank `n + 1`**, the rank of
`\widehat{HF}(L(n + 1, 1))`: the hat differential vanishes, so the homology is spanned by the
`n + 1` generators. -/
theorem finrank_hatHomology_glueLensSolidTorus
    (χ : GlueRegion (lensSolidTorus n) solidTorus → ℤ) :
    Module.finrank (ZMod 2)
      ((glueLensSolidTorus n).hatHomology χ
        (hatDifferential_glueLensSolidTorus_comp_self_eq_zero χ)) = n + 1 := by
  rw [HeegaardRegionSystem.finrank_hatHomology_of_hatDifferential_eq_zero
      (hatDifferential_glueLensSolidTorus χ), card_generator_glueLensSolidTorus]

end BorderedHeegaardRegionSystem

end TauCeti
