/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.AlphaPosition
public import TauCeti.LowDimTopology.Heegaard.HandleSlide.HatDifferential
public import TauCeti.LowDimTopology.Heegaard.HandleSlide.Nice

/-!
# The new generators of a handle slide and the rectangles joining them

A handle slide (`TauCeti.HeegaardRegionSystem.handleSlide`) replaces the `α`-curve `α₁` through `a`
by a curve `α₁'` which also passes through a copy `Sum.inr q` of every point `q` of the `α`-curve
`α₂` through `c`. The old generators are generators of the new diagram
(`TauCeti.HeegaardRegionSystem.handleSlideGenerator`), and their hat differential is computed in
`TauCeti.LowDimTopology.Heegaard.HandleSlide.HatDifferential`. This file treats the other
generators, which use a copy on `α₁'`.

**The new generators come in pairs.** A generator using the copy of `p` on `α₁'` has a point `q` on
`α₂`, and `p ≠ q`, since the two points lie on different `β`-curves. Its partner uses the copy of
`q` on `α₁'` and `p` on `α₂`, and the same points on the other `α`-curves
(`TauCeti.HeegaardRegionSystem.handleSlideSwapGenerator`). Order the points of `α₂` along the curve
from `alphaNext c` to `c` (`TauCeti.HeegaardRegionSystem.alphaPosition`, in
`TauCeti.LowDimTopology.Heegaard.AlphaPosition`). The new generators for
which `p` comes before `q` form the source family
(`TauCeti.HeegaardRegionSystem.handleSlideSourceGenerators`), those for which `q` comes before `p`
the target family (`TauCeti.HeegaardRegionSystem.handleSlideTargetGenerators`), and passing to the
partner is a bijection between the two (`TauCeti.HeegaardRegionSystem.handleSlideSwapEquiv`). The
generators in neither family are exactly the old ones
(`TauCeti.HeegaardRegionSystem.compl_handleSlideSourceGenerators_union_handleSlideTargetGenerators`,
`TauCeti.HeegaardRegionSystem.handleSlideGeneratorComplEquiv`).

**A rectangle joins each pair.** When `p` comes before `q`, the strips along the `α₂`-arcs from `p`
to `q` make up a rectangle with corners at `p`, `q` and their copies
(`TauCeti.HeegaardRegionSystem.handleSlideRectangle`). The order of the points is cut at the arc
starting at `c`, whose strip belongs to the old region `H.alphaRight a`, so the rectangle consists
of new regions only and avoids the basepoints. It is a domain from the generator using the copy of
`p` to its partner (`TauCeti.HeegaardRegionSystem.isDomainBetween_handleSlideRectangle`). Every
strip has four corners, so the Euler measure of the rectangle is `0`; its point measure at each of
the two generators is `1/2`, and its Maslov index is `1`
(`TauCeti.HeegaardRegionSystem.maslovIndex_handleSlideRectangle`).

**The coefficient of the pair.** When the original diagram is weakly admissible, the rectangle is
the only domain counted by the hat differential from a generator of the source family to its
partner, so that coefficient is `1`
(`TauCeti.HeegaardRegionSystem.WeaklyAdmissible.hatCoefficient_handleSlideSwapGenerator`): another
counted domain differs from the rectangle by a periodic domain whose restriction to the old regions
is a nonnegative periodic domain of the original diagram, hence zero.

## Main definitions

* `TauCeti.HeegaardRegionSystem.handleSlideRectangle`: the sum of the strips along the `α₂`-arcs
  from `p` to `q`.
* `TauCeti.HeegaardRegionSystem.handleSlideSwapGenerator`: the partner of a new generator.
* `TauCeti.HeegaardRegionSystem.handleSlideSourceGenerators`,
  `TauCeti.HeegaardRegionSystem.handleSlideTargetGenerators`: the two families of new generators.
* `TauCeti.HeegaardRegionSystem.handleSlideSwapEquiv`: the pairing of the two families.
* `TauCeti.HeegaardRegionSystem.handleSlideGeneratorComplEquiv`: the old generators are the
  generators using no copy.

## Main results

* `TauCeti.HeegaardRegionSystem.isDomainBetween_handleSlideRectangle`,
  `TauCeti.HeegaardRegionSystem.maslovIndex_handleSlideRectangle`: the rectangle is a domain of
  Maslov index one from a new generator to its partner.
* `TauCeti.HeegaardRegionSystem.WeaklyAdmissible.hatDomains_handleSlideSwapGenerator`,
  `TauCeti.HeegaardRegionSystem.WeaklyAdmissible.hatCoefficient_handleSlideSwapGenerator`: it is the
  only domain counted between them, and the hat differential has coefficient one there.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §7.3 (handle slide invariance).
* P. Ozsváth, A. Stipsicz and Z. Szabó, *Combinatorial Heegaard Floer homology and nice Heegaard
  diagrams*, Adv. Math. **231** (2012), [arXiv:0912.0830](https://arxiv.org/abs/0912.0830),
  Definition 3.4 (nice handle slides) and §7 (invariance under nice moves).
* R. Lipshitz, *A cylindrical reformulation of Heegaard Floer homology*, Geom. Topol. **10**
  (2006), [arXiv:math/0502404](https://arxiv.org/abs/math/0502404), §4 (the Maslov index
  `μ(D) = e(D) + n_x(D) + n_y(D)`).
-/

public section

open Function

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  (H : HeegaardRegionSystem n Point Region Basepoint)

section Corners

variable [DecidableEq Point] {c : Point}

/-- A function vanishing on the old regions and on the bigon cut off from `R` vanishes on the region
to the left of every copied arc, which is one of these. -/
theorem apply_handleSlideAlphaLeft_inr_eq_zero {M : Type*} [Zero M]
    {D : Region ⊕ {q // H.alpha q = H.alpha c} → M} (hD : D ∘ Sum.inl = 0)
    (hc : D (Sum.inr ⟨c, rfl⟩) = 0) (x : {q // H.alpha q = H.alpha c}) :
    D (H.handleSlideAlphaLeft c (Sum.inr x)) = 0 := by
  by_cases hx : x.val = H.alphaNext c
  · obtain ⟨x, hxC⟩ := x
    simp only at hx
    subst hx
    simpa using hc
  · rw [H.handleSlideAlphaLeft_inr_of_ne hx]
    exact congrFun hD _

variable {H} {a : Point} (h : H.IsHandleSlideArc a c)
include h

/-- The corner along the `α`-curves of a domain `D` of the new diagram at a point `x` of `α₂`, read
off from the old regions to the left of the two arcs of `α₂` at `x` and the regions to their
right. -/
theorem alphaArcBoundary_alphaBoundary_handleSlide_inl_of_alpha_eq
    (D : Region ⊕ {q // H.alpha q = H.alpha c} → ℤ) {x : Point} (hx : H.alpha x = H.alpha c) :
    (H.handleSlide h).alphaArcBoundary ((H.handleSlide h).alphaBoundary D) (Sum.inl x) =
      D (Sum.inl (H.alphaLeft (H.alphaNext.symm x))) -
          D (H.handleSlideRightRegion a c (H.alphaNext.symm x)) -
        (D (Sum.inl (H.alphaLeft x)) - D (H.handleSlideRightRegion a c x)) := by
  simp only [alphaArcBoundary_apply, alphaBoundary_apply, handleSlide_alphaNext,
    handleSlide_alphaLeft, handleSlide_alphaRight,
    H.handleSlideAlphaNext_symm_inl_of_ne (h.ne_alphaNext hx), handleSlideAlphaLeft_inl,
    handleSlideAlphaRight_inl]

/-- The corner along the `α`-curves of a domain `D` of the new diagram at the copy of a point `q`
of `α₂`, read off from the regions to the left and right of the two arcs of `α₁'` at the copy. -/
theorem alphaArcBoundary_alphaBoundary_handleSlide_inr
    (D : Region ⊕ {q // H.alpha q = H.alpha c} → ℤ) (q : {q // H.alpha q = H.alpha c}) :
    (H.handleSlide h).alphaArcBoundary ((H.handleSlide h).alphaBoundary D) (Sum.inr q) =
      D (Sum.inl (H.alphaRight q)) - D (H.handleSlideRightRegion a c q) -
        (D (H.handleSlideAlphaLeft c (Sum.inr q)) -
          D (H.handleSlideRightRegion a c (H.alphaNext.symm q))) := by
  rw [alphaArcBoundary_apply, alphaBoundary_apply, alphaBoundary_apply, handleSlide_alphaNext,
    handleSlide_alphaLeft, handleSlide_alphaRight,
    h.handleSlideAlphaLeft_handleSlideAlphaNext_symm_inr,
    h.handleSlideAlphaRight_handleSlideAlphaNext_symm_inr, handleSlideAlphaRight_inr]

end Corners

section Rectangle

variable {c : Point}

/-- **The rectangle joining a pair of new generators.** For points `p` and `q` of `α₂`, the sum of
the strips `Sum.inr r` along the `α₂`-arcs from `p` to `q`, that is, those starting at the points
`r` from `p` on and before `q`, counted from `alphaNext c`. It is zero unless `p` comes before
`q`. -/
noncomputable def handleSlideRectangle (p q : {q // H.alpha q = H.alpha c}) :
    Region ⊕ {q // H.alpha q = H.alpha c} → ℤ :=
  Sum.elim 0 fun r =>
    if H.alphaPosition p ≤ H.alphaPosition r ∧ H.alphaPosition r < H.alphaPosition q then 1 else 0

variable (p q : {q // H.alpha q = H.alpha c})

@[simp]
theorem handleSlideRectangle_inl (r : Region) : H.handleSlideRectangle p q (Sum.inl r) = 0 :=
  (rfl)

theorem handleSlideRectangle_inr (r : {q // H.alpha q = H.alpha c}) :
    H.handleSlideRectangle p q (Sum.inr r) =
      if H.alphaPosition p ≤ H.alphaPosition r ∧ H.alphaPosition r < H.alphaPosition q then 1
      else 0 :=
  (rfl)

/-- The rectangle does not contain the bigon cut off from `R`. -/
@[simp]
theorem handleSlideRectangle_inr_self : H.handleSlideRectangle p q (Sum.inr ⟨c, rfl⟩) = 0 := by
  rw [handleSlideRectangle_inr, ite_eq_right]
  exact fun h => absurd h.2 (H.alphaPosition_le_alphaPosition_self q).not_gt

/-- The rectangle is a nonnegative domain. -/
theorem handleSlideRectangle_nonneg : 0 ≤ H.handleSlideRectangle p q := by
  rintro (r | r)
  · simp
  · rw [handleSlideRectangle_inr]
    split_ifs <;> simp

variable [DecidableEq Point] (a : Point) {p q}

/-- The multiplicity of the rectangle to the right of the `α₂`-arc starting at `r`. -/
private theorem handleSlideRectangle_rightRegion (r : {q // H.alpha q = H.alpha c}) :
    H.handleSlideRectangle p q (H.handleSlideRightRegion a c r) =
      if H.alphaPosition p ≤ H.alphaPosition r ∧ H.alphaPosition r < H.alphaPosition q then 1
      else 0 := by
  obtain ⟨r, hr⟩ := r
  by_cases hrc : r = c
  · subst hrc
    rw [handleSlideRightRegion_self, handleSlideRectangle_inl, ite_eq_right]
    exact fun h => absurd h.2 (H.alphaPosition_le_alphaPosition_self q).not_gt
  · rw [H.handleSlideRightRegion_of_ne hr hrc, handleSlideRectangle_inr]

/-- The rectangle vanishes on the region to the left of every copied arc, which is an old region or
the bigon cut off from `R`. -/
private theorem handleSlideRectangle_alphaLeft_inr (x : {q // H.alpha q = H.alpha c}) :
    H.handleSlideRectangle p q (H.handleSlideAlphaLeft c (Sum.inr x)) = 0 :=
  H.apply_handleSlideAlphaLeft_inr_eq_zero (funext (H.handleSlideRectangle_inl p q))
    (H.handleSlideRectangle_inr_self p q) x

/-- Passing a point `r` of `α₂`, the multiplicity of the rectangle on the strips goes up at `p`
and down at `q`. -/
private theorem handleSlideRectangle_rightRegion_sub
    (hpq : H.alphaPosition p < H.alphaPosition q) (r : {q // H.alpha q = H.alpha c}) :
    H.handleSlideRectangle p q (H.handleSlideRightRegion a c r) -
        H.handleSlideRectangle p q (H.handleSlideRightRegion a c (H.alphaNext.symm r)) =
      (if r = p then 1 else 0) - if r = q then 1 else 0 := by
  have hr' : H.alpha (H.alphaNext.symm r) = H.alpha c := by simp [r.property]
  have h' := H.handleSlideRectangle_rightRegion (p := p) (q := q) a ⟨_, hr'⟩
  dsimp only at h'
  rw [handleSlideRectangle_rightRegion, h']
  simp only [← H.alphaPosition_inj (p := r)]
  by_cases hr : r.val = H.alphaNext c
  · obtain ⟨r, hrC⟩ := r
    simp only at hr
    subst hr
    have h₁ := H.alphaPosition_le_alphaPosition_self q
    simp only [Equiv.symm_apply_apply, alphaPosition_alphaNext]
    split_ifs <;> omega
  · rw [H.alphaPosition_eq_symm_add_one hr]
    split_ifs <;> omega

variable {H a} (h : H.IsHandleSlideArc a c)
include h

/-- The corners of the rectangle, read along the `α`-curves: for `p` before `q` on `α₂`, it has
its corners at `p`, `q` and at their copies. -/
theorem alphaArcBoundary_alphaBoundary_handleSlideRectangle
    (hpq : H.alphaPosition p < H.alphaPosition q) :
    (H.handleSlide h).alphaArcBoundary
        ((H.handleSlide h).alphaBoundary (H.handleSlideRectangle p q)) =
      (Pi.single (Sum.inr q) 1 - Pi.single (Sum.inr p) 1) +
        (Pi.single (Sum.inl p.val) 1 - Pi.single (Sum.inl q.val) 1) := by
  ext (x | x)
  · by_cases hx : H.alpha x = H.alpha c
    · have hsub := H.handleSlideRectangle_rightRegion_sub a hpq ⟨x, hx⟩
      dsimp only at hsub
      rw [alphaArcBoundary_alphaBoundary_handleSlide_inl_of_alpha_eq h _ hx,
        handleSlideRectangle_inl, handleSlideRectangle_inl]
      simp only [Subtype.ext_iff] at hsub
      simp only [Pi.add_apply, Pi.sub_apply, Pi.single_apply, reduceCtorEq, ↓reduceIte,
        Sum.inl.injEq]
      omega
    · have hxp : x ≠ p.val := fun e => hx (e ▸ p.property)
      have hxq : x ≠ q.val := fun e => hx (e ▸ q.property)
      by_cases hxa : x = H.alphaNext a
      · subst hxa
        simp [hxp, hxq, h.alpha_ne]
      · simp [hxp, hxq, hxa, hx]
  · have hsub := H.handleSlideRectangle_rightRegion_sub a hpq x
    rw [alphaArcBoundary_alphaBoundary_handleSlide_inr h, handleSlideRectangle_alphaLeft_inr,
      handleSlideRectangle_inl]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.single_apply, reduceCtorEq, ↓reduceIte,
      Sum.inr.injEq]
    omega

end Rectangle

section Generator

variable [DecidableEq Point] {H} {a c : Point} {h : H.IsHandleSlideArc a c}

/-- The point of a generator of the new diagram on an `α`-curve other than `α₁'` is an old
point. -/
theorem exists_handleSlide_generator_val_eq_inl (g : (H.handleSlide h).Generator) {i : Fin n}
    (hi : i ≠ H.alpha a) :
    ∃ q, H.alpha q = i ∧ (g.2 i : Point ⊕ {q // H.alpha q = H.alpha c}) = Sum.inl q := by
  have hα := (H.handleSlide h).alpha_coe g i
  rcases hq : (g.2 i : Point ⊕ {q // H.alpha q = H.alpha c}) with q | q
  · exact ⟨q, by simpa [hq] using hα, rfl⟩
  · rw [hq] at hα
    exact absurd (by simpa using hα.symm) hi

variable {g : (H.handleSlide h).Generator} {p q : {q // H.alpha q = H.alpha c}}

/-- **The partner of a new generator.** A generator `g` using the copy of a point `p` of `α₂` on
`α₁'` and the point `q` on `α₂` has as partner the generator using the copy of `q` on `α₁'` and `p`
on `α₂`, and agreeing with `g` on the other `α`-curves. -/
noncomputable def handleSlideSwapGenerator (g : (H.handleSlide h).Generator)
    (hp : (g.2 (H.alpha a) : Point ⊕ {q // H.alpha q = H.alpha c}) = Sum.inr p)
    (hq : (g.2 (H.alpha c) : Point ⊕ {q // H.alpha q = H.alpha c}) = Sum.inl q.val) :
    (H.handleSlide h).Generator :=
  (H.handleSlide h).generatorOf (g.1 * Equiv.swap (H.alpha a) (H.alpha c))
    (fun i => if i = H.alpha a then Sum.inr q else if i = H.alpha c then Sum.inl p.val else g.2 i)
    (fun i => by
      split_ifs with h₁ h₂
      · simp [h₁]
      · simp [h₂, p.property]
      · exact (H.handleSlide h).alpha_coe g i)
    fun i => by
      have hp' := (H.handleSlide h).beta_coe g (H.alpha a)
      have hq' := (H.handleSlide h).beta_coe g (H.alpha c)
      rw [hp] at hp'
      rw [hq] at hq'
      split_ifs with h₁ h₂
      · simpa [h₁] using hq'
      · simpa [h₂] using hp'
      · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h₁ h₂]
        exact (H.handleSlide h).beta_coe g i

variable (hp : (g.2 (H.alpha a) : Point ⊕ {q // H.alpha q = H.alpha c}) = Sum.inr p)
  (hq : (g.2 (H.alpha c) : Point ⊕ {q // H.alpha q = H.alpha c}) = Sum.inl q.val)

/-- The points of the partner of `g`: the copy of `q` on `α₁'`, the point `p` on `α₂`, and the
points of `g` on the other curves. -/
theorem handleSlideSwapGenerator_val (i : Fin n) :
    ((handleSlideSwapGenerator g hp hq).2 i : Point ⊕ {q // H.alpha q = H.alpha c}) =
      if i = H.alpha a then Sum.inr q else if i = H.alpha c then Sum.inl p.val else g.2 i := by
  simp [handleSlideSwapGenerator]

@[simp]
theorem handleSlideSwapGenerator_val_alpha_left :
    ((handleSlideSwapGenerator g hp hq).2 (H.alpha a) :
      Point ⊕ {q // H.alpha q = H.alpha c}) = Sum.inr q := by
  simp [handleSlideSwapGenerator_val]

@[simp]
theorem handleSlideSwapGenerator_val_alpha_right :
    ((handleSlideSwapGenerator g hp hq).2 (H.alpha c) :
      Point ⊕ {q // H.alpha q = H.alpha c}) = Sum.inl p.val := by
  simp [handleSlideSwapGenerator_val, h.alpha_ne.symm]

@[simp]
theorem handleSlideSwapGenerator_val_of_ne {i : Fin n} (ha : i ≠ H.alpha a)
    (hc : i ≠ H.alpha c) :
    ((handleSlideSwapGenerator g hp hq).2 i : Point ⊕ {q // H.alpha q = H.alpha c}) =
      g.2 i := by
  simp [handleSlideSwapGenerator_val, ha, hc]

/-- The partner of the partner of a new generator is the generator. -/
@[simp]
theorem handleSlideSwapGenerator_handleSlideSwapGenerator :
    handleSlideSwapGenerator (handleSlideSwapGenerator g hp hq)
      (handleSlideSwapGenerator_val_alpha_left hp hq)
      (handleSlideSwapGenerator_val_alpha_right hp hq) = g := by
  refine (H.handleSlide h).point_injective (funext fun i => ?_)
  simp only [HeegaardIntersectionSystem.point_apply, handleSlideSwapGenerator_val]
  split_ifs with h₁ h₂
  · rw [h₁, hp]
  · rw [h₂, hq]
  · rfl

/-- The `0`-chains of a new generator and its partner differ by the points on `α₁'` and `α₂`. -/
theorem generatorChain_handleSlideSwapGenerator_sub :
    (H.handleSlide h).generatorChain (handleSlideSwapGenerator g hp hq) -
        (H.handleSlide h).generatorChain g =
      (Pi.single (Sum.inr q) 1 - Pi.single (Sum.inr p) 1) +
        (Pi.single (Sum.inl p.val) 1 - Pi.single (Sum.inl q.val) 1) := by
  rw [HeegaardIntersectionSystem.generatorChain_eq_sum_single,
    HeegaardIntersectionSystem.generatorChain_eq_sum_single, ← Finset.sum_sub_distrib,
    Fintype.sum_eq_add (H.alpha a) (H.alpha c) h.alpha_ne]
  · simp only [HeegaardIntersectionSystem.point_apply, handleSlideSwapGenerator_val_alpha_left,
      handleSlideSwapGenerator_val_alpha_right, hp, hq]
  · rintro i ⟨ha, hc⟩
    simp only [HeegaardIntersectionSystem.point_apply,
      handleSlideSwapGenerator_val_of_ne hp hq ha hc, sub_self]

/-- **The rectangle joins a new generator to its partner**, when the point whose copy it uses comes
before its point on `α₂`. -/
theorem isDomainBetween_handleSlideRectangle (hpq : H.alphaPosition p < H.alphaPosition q) :
    (H.handleSlide h).IsDomainBetween g (handleSlideSwapGenerator g hp hq)
      (H.handleSlideRectangle p q) := by
  have hα := alphaArcBoundary_alphaBoundary_handleSlideRectangle h hpq
  rw [← generatorChain_handleSlideSwapGenerator_sub hp hq] at hα
  refine isDomainBetween_iff.mpr ⟨hα, ?_⟩
  have hβ := (H.handleSlide h).boundary_boundary_eq_zero (H.handleSlideRectangle p q)
  rw [hα] at hβ
  rw [eq_neg_of_add_eq_zero_right hβ, neg_sub]

end Generator

section Families

variable [DecidableEq Point] {H} {a c : Point} (h : H.IsHandleSlideArc a c)

/-- The generators of the diagram after a handle slide which use the copy of a point of `α₂`
coming before their point on `α₂`, in the order of the points of `α₂` from `alphaNext c` to `c`. -/
def handleSlideSourceGenerators : Set (H.handleSlide h).Generator :=
  {g | ∃ p q : {q // H.alpha q = H.alpha c},
    (g.2 (H.alpha a) : Point ⊕ {q // H.alpha q = H.alpha c}) = Sum.inr p ∧
      (g.2 (H.alpha c) : Point ⊕ {q // H.alpha q = H.alpha c}) = Sum.inl q.val ∧
        H.alphaPosition p < H.alphaPosition q}

/-- The generators of the diagram after a handle slide which use the copy of a point of `α₂`
coming after their point on `α₂`, in the order of the points of `α₂` from `alphaNext c` to `c`. -/
def handleSlideTargetGenerators : Set (H.handleSlide h).Generator :=
  {g | ∃ p q : {q // H.alpha q = H.alpha c},
    (g.2 (H.alpha a) : Point ⊕ {q // H.alpha q = H.alpha c}) = Sum.inr p ∧
      (g.2 (H.alpha c) : Point ⊕ {q // H.alpha q = H.alpha c}) = Sum.inl q.val ∧
        H.alphaPosition q < H.alphaPosition p}

variable {h} {g : (H.handleSlide h).Generator} {p q : {q // H.alpha q = H.alpha c}}

theorem mem_handleSlideSourceGenerators :
    g ∈ handleSlideSourceGenerators h ↔ ∃ p q : {q // H.alpha q = H.alpha c},
      (g.2 (H.alpha a) : Point ⊕ {q // H.alpha q = H.alpha c}) = Sum.inr p ∧
        (g.2 (H.alpha c) : Point ⊕ {q // H.alpha q = H.alpha c}) = Sum.inl q.val ∧
          H.alphaPosition p < H.alphaPosition q :=
  Iff.rfl

theorem mem_handleSlideTargetGenerators :
    g ∈ handleSlideTargetGenerators h ↔ ∃ p q : {q // H.alpha q = H.alpha c},
      (g.2 (H.alpha a) : Point ⊕ {q // H.alpha q = H.alpha c}) = Sum.inr p ∧
        (g.2 (H.alpha c) : Point ⊕ {q // H.alpha q = H.alpha c}) = Sum.inl q.val ∧
          H.alphaPosition q < H.alphaPosition p :=
  Iff.rfl

variable (h) in
/-- No generator uses the copy of a point of `α₂` coming both before and after its point on
`α₂`. -/
theorem disjoint_handleSlideSourceGenerators_handleSlideTargetGenerators :
    Disjoint (handleSlideSourceGenerators h) (handleSlideTargetGenerators h) := by
  refine Set.disjoint_left.mpr ?_
  rintro g ⟨p, q, hp, hq, hpq⟩ ⟨p', q', hp', hq', hpq'⟩
  obtain rfl := Sum.inr_injective (hp.symm.trans hp')
  obtain rfl := Subtype.ext (Sum.inl_injective (hq.symm.trans hq'))
  exact hpq.not_gt hpq'

/-- A generator of the new diagram using a copy belongs to one of the two families: the copy it
uses is not that of its point on `α₂`, since both lie on the same `β`-curve. -/
theorem mem_handleSlideSourceGenerators_union_handleSlideTargetGenerators_iff :
    g ∈ handleSlideSourceGenerators h ∪ handleSlideTargetGenerators h ↔
      ∃ p, (g.2 (H.alpha a) : Point ⊕ {q // H.alpha q = H.alpha c}) = Sum.inr p := by
  refine ⟨?_, fun ⟨p, hp⟩ => ?_⟩
  · rintro (⟨p, -, hp, -⟩ | ⟨p, -, hp, -⟩) <;> exact ⟨p, hp⟩
  · obtain ⟨q, hqC, hq⟩ := exists_handleSlide_generator_val_eq_inl g h.alpha_ne.symm
    have hpq : p ≠ ⟨q, hqC⟩ := by
      rintro rfl
      have hα := (H.handleSlide h).beta_coe g (H.alpha a)
      have hβ := (H.handleSlide h).beta_coe g (H.alpha c)
      rw [hp] at hα
      rw [hq] at hβ
      have hβq : (H.handleSlide h).beta (Sum.inr ⟨q, hqC⟩) =
          (H.handleSlide h).beta (Sum.inl q) := by simp
      exact h.alpha_ne (g.1.injective (hα.symm.trans (hβq.trans hβ)))
    rcases (H.alphaPosition_injective.ne hpq).lt_or_gt with hlt | hlt
    · exact Or.inl ⟨p, ⟨q, hqC⟩, hp, hq, hlt⟩
    · exact Or.inr ⟨p, ⟨q, hqC⟩, hp, hq, hlt⟩

variable (h) in
/-- **The old generators are the generators using no copy.** -/
theorem compl_handleSlideSourceGenerators_union_handleSlideTargetGenerators :
    (handleSlideSourceGenerators h ∪ handleSlideTargetGenerators h)ᶜ =
      Set.range (handleSlideGenerator h) := by
  ext g
  rw [Set.mem_compl_iff, mem_handleSlideSourceGenerators_union_handleSlideTargetGenerators_iff,
    Set.mem_range]
  constructor
  · intro hg
    have hl (i : Fin n) : ∃ q, (g.2 i : Point ⊕ {q // H.alpha q = H.alpha c}) = Sum.inl q := by
      by_cases hi : i = H.alpha a
      · subst hi
        rcases hq : (g.2 (H.alpha a) : Point ⊕ {q // H.alpha q = H.alpha c}) with q | q
        · exact ⟨q, rfl⟩
        · exact absurd ⟨q, hq⟩ hg
      · obtain ⟨q, -, hq⟩ := exists_handleSlide_generator_val_eq_inl g hi
        exact ⟨q, hq⟩
    choose q hq using hl
    refine ⟨H.generatorOf g.1 q (fun i => ?_) fun i => ?_,
      (H.handleSlide h).point_injective (funext fun i => ?_)⟩
    · simpa [hq i] using (H.handleSlide h).alpha_coe g i
    · simpa [hq i] using (H.handleSlide h).beta_coe g i
    · simp [hq i]
  · rintro ⟨x, rfl⟩ ⟨p, hp⟩
    simp at hp

variable (h) in
/-- The old generators, as the generators of the diagram after the handle slide using no copy. -/
noncomputable def handleSlideGeneratorComplEquiv :
    H.Generator ≃ ((handleSlideSourceGenerators h ∪ handleSlideTargetGenerators h)ᶜ :
      Set (H.handleSlide h).Generator) :=
  (Equiv.ofInjective _ (handleSlideGenerator_injective h)).trans
    (Equiv.subtypeEquivRight fun g => by
      rw [compl_handleSlideSourceGenerators_union_handleSlideTargetGenerators])

@[simp]
theorem coe_handleSlideGeneratorComplEquiv_apply (x : H.Generator) :
    (handleSlideGeneratorComplEquiv h x : (H.handleSlide h).Generator) =
      handleSlideGenerator h x := by
  simp [handleSlideGeneratorComplEquiv]

/-- The inverse of `TauCeti.HeegaardRegionSystem.handleSlideGeneratorComplEquiv` recovers the old
generator. -/
@[simp]
theorem handleSlideGenerator_handleSlideGeneratorComplEquiv_symm_apply
    (g : ((handleSlideSourceGenerators h ∪ handleSlideTargetGenerators h)ᶜ :
      Set (H.handleSlide h).Generator)) :
    handleSlideGenerator h ((handleSlideGeneratorComplEquiv h).symm g) = g := by
  rw [← coe_handleSlideGeneratorComplEquiv_apply, Equiv.apply_symm_apply]

/-- The partner of a new generator does not depend on the names of the two points it uses. -/
private theorem handleSlideSwapGenerator_eq {p' q' : {q // H.alpha q = H.alpha c}}
    (hp : (g.2 (H.alpha a) : Point ⊕ {q // H.alpha q = H.alpha c}) = Sum.inr p)
    (hq : (g.2 (H.alpha c) : Point ⊕ {q // H.alpha q = H.alpha c}) = Sum.inl q.val)
    (hp' : (g.2 (H.alpha a) : Point ⊕ {q // H.alpha q = H.alpha c}) = Sum.inr p')
    (hq' : (g.2 (H.alpha c) : Point ⊕ {q // H.alpha q = H.alpha c}) = Sum.inl q'.val) :
    handleSlideSwapGenerator g hp hq = handleSlideSwapGenerator g hp' hq' := by
  obtain rfl := Sum.inr_injective (hp.symm.trans hp')
  obtain rfl := Subtype.ext (Sum.inl_injective (hq.symm.trans hq'))
  rfl

/-- A generator is the partner of its partner. -/
private theorem handleSlideSwapGenerator_eq_of_eq {g' : (H.handleSlide h).Generator}
    {p' q' : {q // H.alpha q = H.alpha c}}
    {hp : (g.2 (H.alpha a) : Point ⊕ {q // H.alpha q = H.alpha c}) = Sum.inr p}
    {hq : (g.2 (H.alpha c) : Point ⊕ {q // H.alpha q = H.alpha c}) = Sum.inl q.val}
    (hg' : g' = handleSlideSwapGenerator g hp hq)
    (hp' : (g'.2 (H.alpha a) : Point ⊕ {q // H.alpha q = H.alpha c}) = Sum.inr p')
    (hq' : (g'.2 (H.alpha c) : Point ⊕ {q // H.alpha q = H.alpha c}) = Sum.inl q'.val) :
    handleSlideSwapGenerator g' hp' hq' = g := by
  subst hg'
  exact (handleSlideSwapGenerator_eq hp' hq' _ _).trans
    (handleSlideSwapGenerator_handleSlideSwapGenerator hp hq)

/-- A generator of one of the two families uses the copy of a point of `α₂` and a point of `α₂`. -/
private theorem exists_of_mem_union
    (hg : g ∈ handleSlideSourceGenerators h ∪ handleSlideTargetGenerators h) :
    ∃ p q : {q // H.alpha q = H.alpha c},
      (g.2 (H.alpha a) : Point ⊕ {q // H.alpha q = H.alpha c}) = Sum.inr p ∧
        (g.2 (H.alpha c) : Point ⊕ {q // H.alpha q = H.alpha c}) = Sum.inl q.val := by
  rcases hg with ⟨p, q, hp, hq, -⟩ | ⟨p, q, hp, hq, -⟩ <;> exact ⟨p, q, hp, hq⟩

/-- The partner of a generator of one of the two families, without naming the points it uses. -/
private noncomputable def handleSlidePartner (g : (H.handleSlide h).Generator)
    (hg : g ∈ handleSlideSourceGenerators h ∪ handleSlideTargetGenerators h) :
    (H.handleSlide h).Generator :=
  handleSlideSwapGenerator g (exists_of_mem_union hg).choose_spec.choose_spec.1
    (exists_of_mem_union hg).choose_spec.choose_spec.2

private theorem handleSlidePartner_eq
    (hg : g ∈ handleSlideSourceGenerators h ∪ handleSlideTargetGenerators h)
    (hp : (g.2 (H.alpha a) : Point ⊕ {q // H.alpha q = H.alpha c}) = Sum.inr p)
    (hq : (g.2 (H.alpha c) : Point ⊕ {q // H.alpha q = H.alpha c}) = Sum.inl q.val) :
    handleSlidePartner g hg = handleSlideSwapGenerator g hp hq :=
  handleSlideSwapGenerator_eq _ _ hp hq

/-- The partner exchanges the roles of the two points of `α₂` that a generator uses. -/
private theorem handleSlidePartner_mem
    {r : {q // H.alpha q = H.alpha c} → {q // H.alpha q = H.alpha c} → Prop}
    (hg : g ∈ handleSlideSourceGenerators h ∪ handleSlideTargetGenerators h)
    (hr : ∃ p q : {q // H.alpha q = H.alpha c},
      (g.2 (H.alpha a) : Point ⊕ {q // H.alpha q = H.alpha c}) = Sum.inr p ∧
        (g.2 (H.alpha c) : Point ⊕ {q // H.alpha q = H.alpha c}) = Sum.inl q.val ∧ r p q) :
    ∃ p q : {q // H.alpha q = H.alpha c},
      ((handleSlidePartner g hg).2 (H.alpha a) : Point ⊕ {q // H.alpha q = H.alpha c}) =
          Sum.inr p ∧
        ((handleSlidePartner g hg).2 (H.alpha c) : Point ⊕ {q // H.alpha q = H.alpha c}) =
          Sum.inl q.val ∧ r q p := by
  obtain ⟨p, q, hp, hq, hpq⟩ := hr
  rw [handleSlidePartner_eq hg hp hq]
  exact ⟨q, p, by simp, by simp, hpq⟩

/-- The partner of the partner of a generator is the generator. -/
private theorem handleSlidePartner_handleSlidePartner
    (hg : g ∈ handleSlideSourceGenerators h ∪ handleSlideTargetGenerators h)
    (hg' : handleSlidePartner g hg ∈
      handleSlideSourceGenerators h ∪ handleSlideTargetGenerators h) :
    handleSlidePartner (handleSlidePartner g hg) hg' = g := by
  obtain ⟨p, q, hp, hq⟩ := exists_of_mem_union hg
  obtain ⟨p', q', hp', hq'⟩ := exists_of_mem_union hg'
  rw [handleSlidePartner_eq hg' hp' hq']
  exact handleSlideSwapGenerator_eq_of_eq (handleSlidePartner_eq hg hp hq) hp' hq'

private theorem handleSlidePartner_mem_target (g : handleSlideSourceGenerators h) :
    handleSlidePartner g.val (Or.inl g.property) ∈ handleSlideTargetGenerators h :=
  handleSlidePartner_mem (r := fun p q => H.alphaPosition p < H.alphaPosition q) _ g.property

private theorem handleSlidePartner_mem_source (g : handleSlideTargetGenerators h) :
    handleSlidePartner g.val (Or.inr g.property) ∈ handleSlideSourceGenerators h :=
  handleSlidePartner_mem (r := fun p q => H.alphaPosition q < H.alphaPosition p) _ g.property

variable (h) in
/-- **The pairing of the new generators.** Exchanging the two points of `α₂` that a generator uses,
one through its copy on `α₁'` and one on `α₂` itself, identifies the two families of new
generators. -/
noncomputable def handleSlideSwapEquiv :
    handleSlideSourceGenerators h ≃ handleSlideTargetGenerators h where
  toFun g := ⟨_, handleSlidePartner_mem_target g⟩
  invFun g := ⟨_, handleSlidePartner_mem_source g⟩
  left_inv g := Subtype.ext
    (handleSlidePartner_handleSlidePartner _ (Or.inr (handleSlidePartner_mem_target g)))
  right_inv g := Subtype.ext
    (handleSlidePartner_handleSlidePartner _ (Or.inl (handleSlidePartner_mem_source g)))

/-- The pairing sends a generator to its partner. -/
theorem coe_handleSlideSwapEquiv_apply (g : handleSlideSourceGenerators h)
    (hp : (g.val.2 (H.alpha a) : Point ⊕ {q // H.alpha q = H.alpha c}) = Sum.inr p)
    (hq : (g.val.2 (H.alpha c) : Point ⊕ {q // H.alpha q = H.alpha c}) = Sum.inl q.val) :
    (handleSlideSwapEquiv h g : (H.handleSlide h).Generator) =
      handleSlideSwapGenerator g.val hp hq := by
  simp only [handleSlideSwapEquiv, Equiv.coe_fn_mk]
  exact handleSlidePartner_eq _ hp hq

/-- The inverse of the pairing sends a generator to its partner. -/
theorem coe_handleSlideSwapEquiv_symm_apply (g : handleSlideTargetGenerators h)
    (hp : (g.val.2 (H.alpha a) : Point ⊕ {q // H.alpha q = H.alpha c}) = Sum.inr p)
    (hq : (g.val.2 (H.alpha c) : Point ⊕ {q // H.alpha q = H.alpha c}) = Sum.inl q.val) :
    ((handleSlideSwapEquiv h).symm g : (H.handleSlide h).Generator) =
      handleSlideSwapGenerator g.val hp hq := by
  simp only [handleSlideSwapEquiv, Equiv.coe_fn_symm_mk]
  exact handleSlidePartner_eq _ hp hq

end Families

section Maslov

variable [DecidableEq Point] {H} {a c : Point} (h : H.IsHandleSlideArc a c)
  {p q : {q // H.alpha q = H.alpha c}}

include h in
/-- The point measure of the rectangle at a point of `α₂` is `1/4` at its corners `p` and `q`: the
rectangle can only fill the corners on the two strips meeting there. -/
private theorem pointMeasure_handleSlideRectangle_inl {x : {q // H.alpha q = H.alpha c}}
    (hpq : H.alphaPosition p < H.alphaPosition q) (hx : x = p ∨ x = q) :
    (H.handleSlide h).pointMeasure (H.handleSlideRectangle p q) (Sum.inl x.val) = 1 / 4 := by
  have hsub := H.handleSlideRectangle_rightRegion_sub a hpq x
  have hval := H.handleSlideRectangle_rightRegion (p := p) (q := q) a x
  have hne : p ≠ q := fun e => hpq.ne (by rw [e])
  rw [pointMeasure_apply_eq_sum, cornerRegion_handleSlide_inl_of_alpha_eq h x.property]
  suffices H.handleSlideRectangle p q (H.handleSlideRightRegion a c (H.alphaNext.symm x)) +
      H.handleSlideRectangle p q (H.handleSlideRightRegion a c x) = 1 by
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      handleSlideRectangle_inl, Int.cast_zero, zero_add, add_zero]
    have h1 : (H.handleSlideRectangle p q (H.handleSlideRightRegion a c (H.alphaNext.symm x)) : ℚ) +
        H.handleSlideRectangle p q (H.handleSlideRightRegion a c x) = 1 := mod_cast this
    rw [h1]
  rcases hx with rfl | rfl
  · simp only [le_refl, hpq, and_self, ↓reduceIte, hne] at hsub hval
    omega
  · simp only [lt_self_iff_false, and_false, ↓reduceIte, hne.symm] at hsub hval
    omega

/-- The rectangle has the same point measure at the copy of a point of `α₂` as at the point: the
corners at the two points which it can fill are those on the same two strips. -/
private theorem pointMeasure_handleSlideRectangle_inr (x : {q // H.alpha q = H.alpha c}) :
    (H.handleSlide h).pointMeasure (H.handleSlideRectangle p q) (Sum.inr x) =
      (H.handleSlide h).pointMeasure (H.handleSlideRectangle p q) (Sum.inl x.val) := by
  rw [pointMeasure_apply_eq_sum, pointMeasure_apply_eq_sum,
    cornerRegion_handleSlide_inl_of_alpha_eq h x.property, cornerRegion_handleSlide_inr h]
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    handleSlideRectangle_inl, handleSlideRectangle_alphaLeft_inr]
  ring

variable {h} {g : (H.handleSlide h).Generator} {x y : {q // H.alpha q = H.alpha c}}

/-- The point measure of the rectangle at a generator using the copy of one of `p` and `q` and the
other one on `α₂` is `1/2`. -/
private theorem generatorPointMeasure_handleSlideRectangle
    (hpq : H.alphaPosition p < H.alphaPosition q)
    (hx : (g.2 (H.alpha a) : Point ⊕ {q // H.alpha q = H.alpha c}) = Sum.inr x)
    (hy : (g.2 (H.alpha c) : Point ⊕ {q // H.alpha q = H.alpha c}) = Sum.inl y.val)
    (hx' : x = p ∨ x = q) (hy' : y = p ∨ y = q) :
    (H.handleSlide h).generatorPointMeasure g (H.handleSlideRectangle p q) = 1 / 2 := by
  rw [generatorPointMeasure_apply, Fintype.sum_eq_add (H.alpha a) (H.alpha c) h.alpha_ne]
  · rw [HeegaardIntersectionSystem.point_apply, HeegaardIntersectionSystem.point_apply, hx, hy,
      pointMeasure_handleSlideRectangle_inr, pointMeasure_handleSlideRectangle_inl h hpq hx',
      pointMeasure_handleSlideRectangle_inl h hpq hy']
    norm_num
  · rintro i ⟨ha, hc⟩
    obtain ⟨z, rfl, hz⟩ := exists_handleSlide_generator_val_eq_inl g ha
    rw [HeegaardIntersectionSystem.point_apply, hz, pointMeasure_apply_eq_sum,
      cornerRegion_handleSlide_inl_of_alpha_ne h hc (by rintro rfl; simp at ha)]
    simp

variable [DecidableEq Region] [Fintype Point] [Fintype Region]

/-- The rectangle has Euler measure zero, being a union of strips with four corners each. -/
theorem eulerMeasure_handleSlideRectangle (χ : Region → ℤ)
    (p q : {q // H.alpha q = H.alpha c}) :
    (H.handleSlide h).eulerMeasure (Sum.elim χ 1) (H.handleSlideRectangle p q) = 0 := by
  rw [eulerMeasure_apply]
  refine Finset.sum_eq_zero ?_
  rintro (r | r) -
  · simp
  · by_cases hr : r = ⟨c, rfl⟩
    · subst hr
      simp
    · rw [cornerCount_handleSlide_inr_of_ne h hr]
      norm_num

variable (hp : (g.2 (H.alpha a) : Point ⊕ {q // H.alpha q = H.alpha c}) = Sum.inr p)
  (hq : (g.2 (H.alpha c) : Point ⊕ {q // H.alpha q = H.alpha c}) = Sum.inl q.val)

/-- **The rectangle has Maslov index one** between a new generator and its partner. -/
theorem maslovIndex_handleSlideRectangle (χ : Region → ℤ)
    (hpq : H.alphaPosition p < H.alphaPosition q) :
    (H.handleSlide h).maslovIndex (Sum.elim χ 1) g (handleSlideSwapGenerator g hp hq)
      (H.handleSlideRectangle p q) = 1 := by
  rw [maslovIndex_apply, eulerMeasure_handleSlideRectangle,
    generatorPointMeasure_handleSlideRectangle hpq hp hq (Or.inl rfl) (Or.inr rfl),
    generatorPointMeasure_handleSlideRectangle hpq
      (handleSlideSwapGenerator_val_alpha_left hp hq)
      (handleSlideSwapGenerator_val_alpha_right hp hq) (Or.inr rfl) (Or.inl rfl)]
  norm_num

/-- **The rectangle is the only domain counted from a new generator to its partner** when the
original diagram is weakly admissible and the point whose copy the generator uses comes before its
point on `α₂`: another counted domain differs from the rectangle by a periodic domain whose
restriction to the old regions is nonnegative, hence zero. -/
theorem WeaklyAdmissible.hatDomains_handleSlideSwapGenerator (hW : H.WeaklyAdmissible)
    (χ : Region → ℤ) (hpq : H.alphaPosition p < H.alphaPosition q) :
    (H.handleSlide h).hatDomains (Sum.elim χ 1) g (handleSlideSwapGenerator g hp hq) =
      {H.handleSlideRectangle p q} := by
  have hR := isDomainBetween_handleSlideRectangle hp hq hpq
  refine Set.eq_singleton_iff_unique_mem.mpr ⟨mem_hatDomains_iff.mpr ⟨hR, fun z => by simp,
    H.handleSlideRectangle_nonneg p q, maslovIndex_handleSlideRectangle hp hq χ hpq⟩,
    fun D hD => ?_⟩
  obtain ⟨hD, hz, hD0, -⟩ := mem_hatDomains_iff.mp hD
  obtain ⟨hQeq, hQ⟩ := (mem_periodicDomains_handleSlide_iff h).mp
    (hR.sub_mem_periodicDomains_iff.mpr ⟨hD, fun z => by simpa using hz z⟩)
  have h0 : (D - H.handleSlideRectangle p q) ∘ Sum.inl = 0 :=
    weaklyAdmissible_iff.mp hW _ hQ fun r => by simpa using hD0 (Sum.inl r)
  rwa [h0, map_zero, sub_eq_zero] at hQeq

/-- **The hat differential joins a new generator to its partner with coefficient one**, when the
original diagram is weakly admissible and the point whose copy the generator uses comes before its
point on `α₂`. -/
theorem WeaklyAdmissible.hatCoefficient_handleSlideSwapGenerator (hW : H.WeaklyAdmissible)
    (χ : Region → ℤ) (hpq : H.alphaPosition p < H.alphaPosition q) :
    (H.handleSlide h).hatCoefficient (Sum.elim χ 1) g (handleSlideSwapGenerator g hp hq) = 1 := by
  rw [hatCoefficient_def, hW.hatDomains_handleSlideSwapGenerator hp hq χ hpq, Set.ncard_singleton,
    Nat.cast_one]

end Maslov

end HeegaardRegionSystem

end TauCeti
