/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.FingerMove
public import TauCeti.LowDimTopology.Heegaard.Triple.Basic
import TauCeti.GroupTheory.Perm.OrbitCount.Basic

/-!
# The push-off triple of a Heegaard diagram

Let `(Σ, α, β, z)` be a pointed Heegaard diagram. Push every `β`-curve `βⱼ` off itself to its
right by a small Hamiltonian isotopy, and let the push-off `γⱼ` make a small finger back across
`βⱼ` inside the `β`-arc starting at a chosen point `pⱼ ∈ α ∩ βⱼ`. Then `γⱼ` runs parallel to `βⱼ`,
meets it in exactly two points `θⱼ⁰` and `θⱼ¹`, in this order after `pⱼ` along both curves, and
every point `q` of `α ∩ β` has a copy `q'` in `α ∩ γ` next to it along the `α`-curve of `q`. This
is the triple `(Σ, α, β, γ, z)` with which Ozsváth and Szabó compare the Floer complexes of
`(α, β)` and `(α, γ)` by a triangle map: its diagram `(α, γ)` is a copy of `(α, β)`, its diagram
`(β, γ)` is the standard diagram of `#ⁿ (S¹ × S²)`, and the comparison is the triangle map
evaluated at the top generator `Θ = (θ₁⁰, …, θₙ⁰)` of `(β, γ)`.

This file performs the construction on the incidence data `TauCeti.HeegaardRegionSystem`
(`TauCeti.HeegaardRegionSystem.pushOffTriple`), in the conventions of the genus-one example
`TauCeti.HeegaardTripleRegionSystem.torusPushOffTriple`, of which it is the generalization.

* **Points.** The points of `α ∩ β` and of `α ∩ γ` are both indexed by the points of `H`, the copy
  `q'` of `q` being `q` itself in `α ∩ γ`, and `θⱼᵏ` is `(j, k) : Fin n × Fin 2`.
* **Order along the curves.** Along `βⱼ` and along `γⱼ` the points `θⱼ⁰`, `θⱼ¹` are inserted
  after `pⱼ` (`TauCeti.HeegaardRegionSystem.pushOffBetaNext`). Along an `α`-curve the copy `q'`
  comes after `q` when the crossing at `q` is positive, that is when the `α`-curve crosses `βⱼ`
  from its left to its right, and before `q` otherwise
  (`TauCeti.HeegaardRegionSystem.pushOffAlphaFirst`,
  `TauCeti.HeegaardRegionSystem.pushOffAlphaSecond`).
* **Regions.** The thin region between `βⱼ` and `γⱼ` is cut by the `α`-curves and the points
  `θⱼᵏ` into pieces, one starting at each point of `βⱼ`: the piece along the `β`-arc starting at a
  point `x` of `α ∩ β` or `β ∩ γ` is labelled `Sum.inr x`. It lies to the right of `βⱼ`, except
  for the bigon starting at `θⱼ⁰`, where the finger of `γⱼ` crosses to the left of `βⱼ`. Every
  region of `H` keeps its label `Sum.inl r`, and the basepoints stay in their regions.

The crossings of the three kinds are compatible with these labels because every crossing of `H`
is. As for every region system, the identification of the labels with the complementary regions
of actual curves is geometric and is not formalized here.

The domains below are the combinatorial inputs of the triangle map `x ⊗ Θ ↦ x'`:

* **The small triangles.** When the generator `x` of `(α, β)` passes through every chosen point
  `pⱼ`, the sum of the pieces starting at its points is a triangle domain with corners `x`, `Θ`
  and the generator `x'` of `(α, γ)` at the copies of the points of `x`
  (`TauCeti.HeegaardRegionSystem.isTriangleDomain_pushOffTriple_pushOffSmallTriangle`).
* **The two bigons.** The bigon `Sum.inr (Sum.inr (j, 0))` and the thin region to the right of
  `βⱼ`, the sum of all the other pieces along `βⱼ`, are both domains of `(β, γ)` from every
  generator through `θⱼ⁰` to the generator through `θⱼ¹` with the same other points
  (`TauCeti.HeegaardRegionSystem.isBetaGammaDomainBetween_pushOffBigon`,
  `TauCeti.HeegaardRegionSystem.isBetaGammaDomainBetween_pushOffStrip`). Both vanish on the
  regions of `H` (`TauCeti.HeegaardRegionSystem.pushOffBigon_inl`,
  `TauCeti.HeegaardRegionSystem.pushOffStrip_inl`), which contain the basepoints
  (`TauCeti.HeegaardRegionSystem.pushOffTriple_basepoint`). Their difference is a periodic domain
  of `(β, γ)`
  (`TauCeti.HeegaardRegionSystem.pushOffStrip_sub_pushOffBigon_mem_betaGammaPeriodicDomains`);
  geometrically it is the thin annulus between `βⱼ` and `γⱼ`, whose boundary is `βⱼ - γⱼ`, but
  this boundary is not computed here.
  So `Θ` is the generator of `(β, γ)` from which all these bigons start, its top generator.

## Main definitions

In the namespace `TauCeti.HeegaardRegionSystem`:

* `pushOffAlphaFirst`, `pushOffAlphaSecond`: the first and the second of the points `q`, `q'`
  along the `α`-curve of `q`.
* `pushOffAlphaNext`, `pushOffBetaNext`, `pushOffGammaNext`: the successors along the three
  families of curves.
* `pushOffTriple`: the incidence data of the triple.
* `pushOffTheta`: the generators of `(β, γ)`, one for each choice of `θⱼ⁰` or `θⱼ¹` on every curve.
* `pushOffSmallTriangle`, `pushOffBigon`, `pushOffStrip`: the small triangles and the two bigons.

## Main results

* `pushOffTheta_bijective`: the generators of `(β, γ)` are exactly the `2ⁿ` choices of points.
* `isTriangleDomain_pushOffTriple_pushOffSmallTriangle`: the small triangle of a generator through
  the chosen points is a triangle domain with corners `x`, `Θ`, `x'`.
* `isBetaGammaDomainBetween_pushOffBigon` and `isBetaGammaDomainBetween_pushOffStrip`: the two
  bigons from `θⱼ⁰` to `θⱼ¹`.
* `pushOffStrip_sub_pushOffBigon_mem_betaGammaPeriodicDomains`: their difference is periodic.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §9 (the triple `(α, β, γ)` in which
  `γ` is obtained from `β` by small isotopies, the top generator `Θ` of `(β, γ)` and the small
  triangles from `x ⊗ Θ` to the nearby generator `x'`).
-/

public section

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  (H : HeegaardRegionSystem n Point Region Basepoint)

open Equiv Equiv.Perm

/-! ### The order along the `α`-curves -/

section Alpha

open scoped Classical in
/-- The first of the two points `q ∈ α ∩ β` and `q' ∈ α ∩ γ` along the `α`-curve of `q`: `q` when
the crossing at `q` is positive, so that the `α`-curve meets `β` before its push-off `γ`, and `q'`
otherwise. -/
noncomputable def pushOffAlphaFirst (q : Point) : Point ⊕ Point :=
  if H.IsPositiveCrossing q then .inl q else .inr q

open scoped Classical in
/-- The second of the two points `q ∈ α ∩ β` and `q' ∈ α ∩ γ` along the `α`-curve of `q`. -/
noncomputable def pushOffAlphaSecond (q : Point) : Point ⊕ Point :=
  if H.IsPositiveCrossing q then .inr q else .inl q

variable {H}

theorem pushOffAlphaFirst_of_isPositiveCrossing {q : Point} (hq : H.IsPositiveCrossing q) :
    H.pushOffAlphaFirst q = .inl q := by
  simp [pushOffAlphaFirst, hq]

theorem pushOffAlphaFirst_of_not_isPositiveCrossing {q : Point} (hq : ¬H.IsPositiveCrossing q) :
    H.pushOffAlphaFirst q = .inr q := by
  simp [pushOffAlphaFirst, hq]

theorem pushOffAlphaSecond_of_isPositiveCrossing {q : Point} (hq : H.IsPositiveCrossing q) :
    H.pushOffAlphaSecond q = .inr q := by
  simp [pushOffAlphaSecond, hq]

theorem pushOffAlphaSecond_of_not_isPositiveCrossing {q : Point} (hq : ¬H.IsPositiveCrossing q) :
    H.pushOffAlphaSecond q = .inl q := by
  simp [pushOffAlphaSecond, hq]

/-- Every point of `α ∩ β` or of `α ∩ γ` is the first or the second point near a point of `H`. -/
theorem exists_eq_pushOffAlphaFirst_or_eq_pushOffAlphaSecond (y : Point ⊕ Point) :
    ∃ q, y = H.pushOffAlphaFirst q ∨ y = H.pushOffAlphaSecond q := by
  rcases y with q | q <;> refine ⟨q, ?_⟩ <;> by_cases hq : H.IsPositiveCrossing q <;>
    simp [pushOffAlphaFirst, pushOffAlphaSecond, hq]

variable (H)

private theorem pushOffAlphaOrder_involutive :
    Function.Involutive (Sum.elim H.pushOffAlphaFirst H.pushOffAlphaSecond) := by
  rintro (q | q) <;> by_cases hq : H.IsPositiveCrossing q <;>
    simp [pushOffAlphaFirst, pushOffAlphaSecond, hq]

/-- The involution of `α ∩ β ⊕ α ∩ γ` exchanging `Sum.inl q` with the first point near `q` and
`Sum.inr q` with the second one. -/
private noncomputable def pushOffAlphaOrder : Perm (Point ⊕ Point) :=
  Function.Involutive.toPerm _ H.pushOffAlphaOrder_involutive

private theorem pushOffAlphaOrder_first (q : Point) :
    H.pushOffAlphaOrder (H.pushOffAlphaFirst q) = .inl q :=
  H.pushOffAlphaOrder_involutive (.inl q)

private theorem pushOffAlphaOrder_second (q : Point) :
    H.pushOffAlphaOrder (H.pushOffAlphaSecond q) = .inr q :=
  H.pushOffAlphaOrder_involutive (.inr q)

private theorem pushOffAlphaOrder_inl (q : Point) :
    H.pushOffAlphaOrder (.inl q) = H.pushOffAlphaFirst q :=
  (rfl)

private theorem pushOffAlphaOrder_inr (q : Point) :
    H.pushOffAlphaOrder (.inr q) = H.pushOffAlphaSecond q :=
  (rfl)

/-- The successor along the `α`-curves of the push-off triple: the first point near `q` is followed
by the second one, and that by the first point near the old successor of `q`. -/
noncomputable def pushOffAlphaNext : Perm (Point ⊕ Point) :=
  H.pushOffAlphaOrder * (sumCongr H.alphaNext 1 * sumComm Point Point) * H.pushOffAlphaOrder

@[simp]
theorem pushOffAlphaNext_pushOffAlphaFirst (q : Point) :
    H.pushOffAlphaNext (H.pushOffAlphaFirst q) = H.pushOffAlphaSecond q := by
  simp [pushOffAlphaNext, pushOffAlphaOrder_first, pushOffAlphaOrder_inr]

@[simp]
theorem pushOffAlphaNext_pushOffAlphaSecond (q : Point) :
    H.pushOffAlphaNext (H.pushOffAlphaSecond q) = H.pushOffAlphaFirst (H.alphaNext q) := by
  simp [pushOffAlphaNext, pushOffAlphaOrder_second, pushOffAlphaOrder_inl]

@[simp]
theorem pushOffAlphaNext_symm_pushOffAlphaSecond (q : Point) :
    H.pushOffAlphaNext.symm (H.pushOffAlphaSecond q) = H.pushOffAlphaFirst q := by
  rw [Equiv.symm_apply_eq, pushOffAlphaNext_pushOffAlphaFirst]

@[simp]
theorem pushOffAlphaNext_symm_pushOffAlphaFirst (q : Point) :
    H.pushOffAlphaNext.symm (H.pushOffAlphaFirst q) =
      H.pushOffAlphaSecond (H.alphaNext.symm q) := by
  rw [Equiv.symm_apply_eq, pushOffAlphaNext_pushOffAlphaSecond, Equiv.apply_symm_apply]

/-- A function of the points of `H`, read on both copies, takes its value at `q` at the first
point near `q`. -/
@[simp]
theorem sumElim_pushOffAlphaFirst {ι : Type*} (f : Point → ι) (q : Point) :
    Sum.elim f f (H.pushOffAlphaFirst q) = f q := by
  by_cases hq : H.IsPositiveCrossing q <;> simp [pushOffAlphaFirst, hq]

/-- A function of the points of `H`, read on both copies, takes its value at `q` at the second
point near `q`. -/
@[simp]
theorem sumElim_pushOffAlphaSecond {ι : Type*} (f : Point → ι) (q : Point) :
    Sum.elim f f (H.pushOffAlphaSecond q) = f q := by
  by_cases hq : H.IsPositiveCrossing q <;> simp [pushOffAlphaSecond, hq]

/-- The successor along the `α`-curves of the push-off triple is one cycle on every `α`-curve. -/
theorem pushOffAlphaNext_isCycleOn (i : Fin n) :
    H.pushOffAlphaNext.IsCycleOn {y | Sum.elim H.alpha H.alpha y = i} := by
  refine isCycleOn_fiber_of_forall_sameCycle_apply (e := H.pushOffAlphaFirst) (f := H.alpha)
    H.alphaNext_isCycleOn (fun y => ?_) (fun q => by simp) (fun q => ?_) (fun y => ?_) i
  · obtain ⟨q, rfl | rfl⟩ := H.exists_eq_pushOffAlphaFirst_or_eq_pushOffAlphaSecond y <;>
      simp [H.alpha_alphaNext]
  · rw [← pushOffAlphaNext_pushOffAlphaSecond, ← pushOffAlphaNext_pushOffAlphaFirst,
      sameCycle_apply_right, sameCycle_apply_right]
  · obtain ⟨q, rfl | rfl⟩ := H.exists_eq_pushOffAlphaFirst_or_eq_pushOffAlphaSecond y
    · exact ⟨q, SameCycle.refl _ _⟩
    · exact ⟨q, by rw [← pushOffAlphaNext_pushOffAlphaFirst, sameCycle_apply_right]⟩

end Alpha

/-! ### The order along the `β`- and `γ`-curves -/

section Beta

variable (p : Fin n → Point) (hp : ∀ j, H.beta (p j) = j)

open scoped Classical in
private noncomputable def pushOffBetaNextFun : Point ⊕ Fin n × Fin 2 → Point ⊕ Fin n × Fin 2
  | .inl q => if p (H.beta q) = q then .inr (H.beta q, 0) else .inl (H.betaNext q)
  | .inr x => if x.2 = 0 then .inr (x.1, 1) else .inl (H.betaNext (p x.1))

open scoped Classical in
private noncomputable def pushOffBetaPrevFun : Point ⊕ Fin n × Fin 2 → Point ⊕ Fin n × Fin 2
  | .inl q => if p (H.beta q) = H.betaNext.symm q then .inr (H.beta q, 1)
      else .inl (H.betaNext.symm q)
  | .inr x => if x.2 = 0 then .inl (p x.1) else .inr (x.1, 0)

include hp in
private theorem pushOffBetaPrevFun_nextFun (x : Point ⊕ Fin n × Fin 2) :
    pushOffBetaPrevFun H p (pushOffBetaNextFun H p x) = x := by
  rcases x with q | ⟨j, k⟩
  · by_cases h : p (H.beta q) = q
    · simp [pushOffBetaNextFun, pushOffBetaPrevFun, h]
    · simp [pushOffBetaNextFun, pushOffBetaPrevFun, h, H.beta_betaNext]
  · fin_cases k <;> simp [pushOffBetaNextFun, pushOffBetaPrevFun, H.beta_betaNext, hp]

include hp in
private theorem pushOffBetaNextFun_prevFun (x : Point ⊕ Fin n × Fin 2) :
    pushOffBetaNextFun H p (pushOffBetaPrevFun H p x) = x := by
  rcases x with q | ⟨j, k⟩
  · by_cases h : p (H.beta q) = H.betaNext.symm q
    · simp [pushOffBetaNextFun, pushOffBetaPrevFun, h]
    · simp [pushOffBetaNextFun, pushOffBetaPrevFun, h, H.beta_betaNext_symm]
  · fin_cases k <;> simp [pushOffBetaNextFun, pushOffBetaPrevFun, hp]

/-- The successor along the `β`-curves of the push-off triple: the points `θⱼ⁰ = (j, 0)` and
`θⱼ¹ = (j, 1)` of `βⱼ ∩ γⱼ` are inserted, in this order, after the chosen point `p j` of `βⱼ`. -/
noncomputable def pushOffBetaNext : Perm (Point ⊕ Fin n × Fin 2) where
  toFun := pushOffBetaNextFun H p
  invFun := pushOffBetaPrevFun H p
  left_inv := pushOffBetaPrevFun_nextFun H p hp
  right_inv := pushOffBetaNextFun_prevFun H p hp

variable {H p}

@[simp]
theorem pushOffBetaNext_inl_self (j : Fin n) :
    H.pushOffBetaNext p hp (.inl (p j)) = .inr (j, 0) := by
  simp [pushOffBetaNext, pushOffBetaNextFun, hp]

theorem pushOffBetaNext_inl_of_ne {q : Point} (hq : p (H.beta q) ≠ q) :
    H.pushOffBetaNext p hp (.inl q) = .inl (H.betaNext q) := by
  simp [pushOffBetaNext, pushOffBetaNextFun, hq]

@[simp]
theorem pushOffBetaNext_inr_zero (j : Fin n) :
    H.pushOffBetaNext p hp (.inr (j, 0)) = .inr (j, 1) := by
  simp [pushOffBetaNext, pushOffBetaNextFun]

@[simp]
theorem pushOffBetaNext_inr_one (j : Fin n) :
    H.pushOffBetaNext p hp (.inr (j, 1)) = .inl (H.betaNext (p j)) := by
  simp [pushOffBetaNext, pushOffBetaNextFun]

@[simp]
theorem pushOffBetaNext_symm_inr_zero (j : Fin n) :
    (H.pushOffBetaNext p hp).symm (.inr (j, 0)) = .inl (p j) := by
  simp [pushOffBetaNext, pushOffBetaPrevFun]

@[simp]
theorem pushOffBetaNext_symm_inr_one (j : Fin n) :
    (H.pushOffBetaNext p hp).symm (.inr (j, 1)) = .inr (j, 0) := by
  simp [pushOffBetaNext, pushOffBetaPrevFun]

open scoped Classical in
/-- The predecessor along its `β`-curve of a point `q` of `α ∩ β` is `θⱼ¹` when the old predecessor
of `q` is the chosen point `p j`, and the old predecessor otherwise. -/
theorem pushOffBetaNext_symm_inl (q : Point) :
    (H.pushOffBetaNext p hp).symm (.inl q) = if p (H.beta q) = H.betaNext.symm q then
      .inr (H.beta q, 1) else .inl (H.betaNext.symm q) :=
  (rfl)

/-- The fibre of the `β`-curves on the points of `α ∩ β` and of `β ∩ γ`. -/
private theorem sumElim_pushOffBetaNext (x : Point ⊕ Fin n × Fin 2) :
    Sum.elim H.beta Prod.fst (H.pushOffBetaNext p hp x) = Sum.elim H.beta Prod.fst x := by
  rcases x with q | ⟨j, k⟩
  · by_cases hq : p (H.beta q) = q
    · obtain ⟨j, rfl⟩ : ∃ j, q = p j := ⟨_, hq.symm⟩
      simp [hp]
    · simp [pushOffBetaNext_inl_of_ne hp hq, H.beta_betaNext]
  · fin_cases k <;> simp [H.beta_betaNext, hp]

private theorem sameCycle_pushOffBetaNext_inl (q : Point) :
    (H.pushOffBetaNext p hp).SameCycle (.inl q) (.inl (H.betaNext q)) := by
  by_cases hq : p (H.beta q) = q
  · obtain ⟨j, rfl⟩ : ∃ j, q = p j := ⟨_, hq.symm⟩
    rw [← pushOffBetaNext_inr_one hp, ← pushOffBetaNext_inr_zero hp,
      ← pushOffBetaNext_inl_self hp, sameCycle_apply_right, sameCycle_apply_right,
      sameCycle_apply_right]
  · rw [← pushOffBetaNext_inl_of_ne hp hq, sameCycle_apply_right]

private theorem exists_sameCycle_pushOffBetaNext_inl (x : Point ⊕ Fin n × Fin 2) :
    ∃ q, (H.pushOffBetaNext p hp).SameCycle (.inl q) x := by
  rcases x with q | ⟨j, k⟩
  · exact ⟨q, SameCycle.refl _ _⟩
  · refine ⟨p j, ?_⟩
    rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl
    · rw [← pushOffBetaNext_inl_self hp, sameCycle_apply_right]
    · rw [← pushOffBetaNext_inr_zero hp, ← pushOffBetaNext_inl_self hp, sameCycle_apply_right,
        sameCycle_apply_right]

/-- The successor along the `β`-curves of the push-off triple is one cycle on every `β`-curve. -/
theorem pushOffBetaNext_isCycleOn (j : Fin n) :
    (H.pushOffBetaNext p hp).IsCycleOn {x | Sum.elim H.beta Prod.fst x = j} :=
  isCycleOn_fiber_of_forall_sameCycle_apply (e := Sum.inl) (f := H.beta)
    H.betaNext_isCycleOn (sumElim_pushOffBetaNext hp) (fun _ => rfl)
    (sameCycle_pushOffBetaNext_inl hp) (exists_sameCycle_pushOffBetaNext_inl hp) j

variable (H p)

/-- The successor along the `γ`-curves of the push-off triple. The curve `γⱼ` runs parallel to
`βⱼ`, so its points are ordered as those of `βⱼ`, with the copy `q'` in place of every point `q`
of `α ∩ βⱼ`. -/
noncomputable def pushOffGammaNext : Perm (Fin n × Fin 2 ⊕ Point) :=
  (sumComm Point (Fin n × Fin 2)).permCongr (H.pushOffBetaNext p hp)

variable {H p}

theorem pushOffGammaNext_apply (y : Fin n × Fin 2 ⊕ Point) :
    H.pushOffGammaNext p hp y = (H.pushOffBetaNext p hp y.swap).swap :=
  (rfl)

theorem pushOffGammaNext_symm_apply (y : Fin n × Fin 2 ⊕ Point) :
    (H.pushOffGammaNext p hp).symm y = ((H.pushOffBetaNext p hp).symm y.swap).swap :=
  (rfl)

@[simp]
theorem pushOffGammaNext_inr_self (j : Fin n) :
    H.pushOffGammaNext p hp (.inr (p j)) = .inl (j, 0) := by
  simp [pushOffGammaNext_apply]

theorem pushOffGammaNext_inr_of_ne {q : Point} (hq : p (H.beta q) ≠ q) :
    H.pushOffGammaNext p hp (.inr q) = .inr (H.betaNext q) := by
  simp [pushOffGammaNext_apply, pushOffBetaNext_inl_of_ne hp hq]

@[simp]
theorem pushOffGammaNext_inl_zero (j : Fin n) :
    H.pushOffGammaNext p hp (.inl (j, 0)) = .inl (j, 1) := by
  simp [pushOffGammaNext_apply]

@[simp]
theorem pushOffGammaNext_inl_one (j : Fin n) :
    H.pushOffGammaNext p hp (.inl (j, 1)) = .inr (H.betaNext (p j)) := by
  simp [pushOffGammaNext_apply]

@[simp]
theorem pushOffGammaNext_symm_inl_zero (j : Fin n) :
    (H.pushOffGammaNext p hp).symm (.inl (j, 0)) = .inr (p j) := by
  simp [pushOffGammaNext_symm_apply]

@[simp]
theorem pushOffGammaNext_symm_inl_one (j : Fin n) :
    (H.pushOffGammaNext p hp).symm (.inl (j, 1)) = .inl (j, 0) := by
  simp [pushOffGammaNext_symm_apply]

/-- The predecessor along its `γ`-curve of the copy `q'` of a point `q` is the point of `β ∩ γ` or
`α ∩ γ` corresponding to the predecessor of `q` along its `β`-curve. -/
theorem pushOffGammaNext_symm_inr (q : Point) :
    (H.pushOffGammaNext p hp).symm (.inr q) = ((H.pushOffBetaNext p hp).symm (.inl q)).swap :=
  (rfl)

/-- The fibre of the `γ`-curves on the points of `β ∩ γ` and of `α ∩ γ`. -/
private theorem sumElim_pushOffGammaNext (y : Fin n × Fin 2 ⊕ Point) :
    Sum.elim Prod.fst H.beta (H.pushOffGammaNext p hp y) = Sum.elim Prod.fst H.beta y := by
  have h := sumElim_pushOffBetaNext hp y.swap
  rw [pushOffGammaNext_apply]
  generalize H.pushOffBetaNext p hp y.swap = z at h
  rcases y with x | q <;> rcases z with z | z <;> simpa using h

/-- Two points in one cycle of the successor along the `β`-curves give, with the summands
swapped, two points in one cycle of the successor along the `γ`-curves. -/
private theorem sameCycle_pushOffGammaNext_swap {x x' : Point ⊕ Fin n × Fin 2}
    (h : (H.pushOffBetaNext p hp).SameCycle x x') :
    (H.pushOffGammaNext p hp).SameCycle x.swap x'.swap := by
  obtain ⟨m, rfl⟩ := h
  refine ⟨m, ?_⟩
  rw [pushOffGammaNext, ← permCongrHom_coe, ← map_zpow, permCongrHom_coe, permCongr_apply]
  simp

/-- The successor along the `γ`-curves of the push-off triple is one cycle on every `γ`-curve. -/
theorem pushOffGammaNext_isCycleOn (j : Fin n) :
    (H.pushOffGammaNext p hp).IsCycleOn {y | Sum.elim Prod.fst H.beta y = j} := by
  refine isCycleOn_fiber_of_forall_sameCycle_apply (e := Sum.inr) (f := H.beta)
    H.betaNext_isCycleOn (sumElim_pushOffGammaNext hp) (fun q => rfl)
    (fun q => sameCycle_pushOffGammaNext_swap hp (sameCycle_pushOffBetaNext_inl hp q))
    (fun y => ?_) j
  obtain ⟨q, hq⟩ := exists_sameCycle_pushOffBetaNext_inl hp y.swap
  exact ⟨q, by simpa using sameCycle_pushOffGammaNext_swap hp hq⟩

end Beta

/-! ### The regions and the triple -/

section Triple

variable (p : Fin n → Point) (hp : ∀ j, H.beta (p j) = j)

/-- The regions to the left of the `β`-arcs of the push-off triple. -/
private def pushOffBetaLeft : Point ⊕ Fin n × Fin 2 → Region ⊕ (Point ⊕ Fin n × Fin 2)
  | .inl q => .inl (H.betaLeft q)
  | .inr x => if x.2 = 0 then .inr (.inr x) else .inl (H.betaLeft (p x.1))

/-- The regions to the right of the `β`-arcs of the push-off triple. -/
private def pushOffBetaRight : Point ⊕ Fin n × Fin 2 → Region ⊕ (Point ⊕ Fin n × Fin 2)
  | .inl q => .inr (.inl q)
  | .inr x => if x.2 = 0 then .inl (H.betaRight (p x.1)) else .inr (.inr x)

/-- The regions to the left of the `γ`-arcs of the push-off triple. -/
private def pushOffGammaLeft : Fin n × Fin 2 ⊕ Point → Region ⊕ (Point ⊕ Fin n × Fin 2)
  | .inl x => if x.2 = 0 then .inl (H.betaLeft (p x.1)) else .inr (.inr x)
  | .inr q => .inr (.inl q)

/-- The regions to the right of the `γ`-arcs of the push-off triple. -/
private def pushOffGammaRight : Fin n × Fin 2 ⊕ Point → Region ⊕ (Point ⊕ Fin n × Fin 2)
  | .inl x => if x.2 = 0 then .inr (.inr x) else .inl (H.betaRight (p x.1))
  | .inr q => .inl (H.betaRight q)

open scoped Classical in
/-- The regions to the left of the `α`-arcs of the push-off triple. -/
private noncomputable def pushOffAlphaLeft (y : Point ⊕ Point) : Region ⊕ (Point ⊕ Fin n × Fin 2) :=
  Sum.elim (fun q => if H.IsPositiveCrossing q then .inr (.inl q)
      else .inr ((H.pushOffBetaNext p hp).symm (.inl q)))
    (fun q => .inl (H.alphaLeft q)) (H.pushOffAlphaOrder y)

open scoped Classical in
/-- The regions to the right of the `α`-arcs of the push-off triple. -/
private noncomputable def pushOffAlphaRight (y : Point ⊕ Point) :
    Region ⊕ (Point ⊕ Fin n × Fin 2) :=
  Sum.elim (fun q => if H.IsPositiveCrossing q then .inr ((H.pushOffBetaNext p hp).symm (.inl q))
      else .inr (.inl q))
    (fun q => .inl (H.alphaRight q)) (H.pushOffAlphaOrder y)

variable {H p}

private theorem pushOffBetaLeft_inl (q : Point) :
    pushOffBetaLeft H p (.inl q) = .inl (H.betaLeft q) :=
  (rfl)

private theorem pushOffBetaRight_inl (q : Point) :
    pushOffBetaRight H p (.inl q) = .inr (.inl q) :=
  (rfl)

private theorem pushOffGammaLeft_inr (q : Point) :
    pushOffGammaLeft H p (.inr q) = .inr (.inl q) :=
  (rfl)

private theorem pushOffGammaRight_inr (q : Point) :
    pushOffGammaRight H p (.inr q) = .inl (H.betaRight q) :=
  (rfl)

/-- The predecessor of a point `q` of `α ∩ β` along its `β`-curve is either the old predecessor or
`θⱼ¹`, when the old predecessor is the chosen point. -/
theorem pushOffBetaNext_symm_inl_eq_or (q : Point) :
    ((H.pushOffBetaNext p hp).symm (.inl q) = .inl (H.betaNext.symm q) ∧
        p (H.beta q) ≠ H.betaNext.symm q) ∨
      ((H.pushOffBetaNext p hp).symm (.inl q) = .inr (H.beta q, 1) ∧
        p (H.beta q) = H.betaNext.symm q) := by
  rw [pushOffBetaNext_symm_inl]
  split_ifs with h
  · exact Or.inr ⟨rfl, h⟩
  · exact Or.inl ⟨rfl, h⟩

private theorem pushOffBetaLeft_betaNext_symm_inl (q : Point) :
    pushOffBetaLeft H p ((H.pushOffBetaNext p hp).symm (.inl q)) =
      .inl (H.betaLeft (H.betaNext.symm q)) := by
  rcases pushOffBetaNext_symm_inl_eq_or hp q with ⟨h, -⟩ | ⟨h, hq⟩
  · simp [h, pushOffBetaLeft]
  · simp [h, pushOffBetaLeft, hq]

private theorem pushOffBetaRight_betaNext_symm_inl (q : Point) :
    pushOffBetaRight H p ((H.pushOffBetaNext p hp).symm (.inl q)) =
      .inr ((H.pushOffBetaNext p hp).symm (.inl q)) := by
  rcases pushOffBetaNext_symm_inl_eq_or hp q with ⟨h, -⟩ | ⟨h, -⟩ <;>
    simp [h, pushOffBetaRight]

private theorem pushOffGammaLeft_betaNext_symm_inl (q : Point) :
    pushOffGammaLeft H p ((H.pushOffBetaNext p hp).symm (.inl q)).swap =
      .inr ((H.pushOffBetaNext p hp).symm (.inl q)) := by
  rcases pushOffBetaNext_symm_inl_eq_or hp q with ⟨h, -⟩ | ⟨h, -⟩ <;>
    simp [h, pushOffGammaLeft]

private theorem pushOffGammaRight_betaNext_symm_inl (q : Point) :
    pushOffGammaRight H p ((H.pushOffBetaNext p hp).symm (.inl q)).swap =
      .inl (H.betaRight (H.betaNext.symm q)) := by
  rcases pushOffBetaNext_symm_inl_eq_or hp q with ⟨h, -⟩ | ⟨h, hq⟩
  · simp [h, pushOffGammaRight]
  · simp [h, pushOffGammaRight, hq]

open scoped Classical in
private theorem pushOffAlphaLeft_pushOffAlphaFirst (q : Point) :
    pushOffAlphaLeft H p hp (H.pushOffAlphaFirst q) = if H.IsPositiveCrossing q then
      .inr (.inl q) else .inr ((H.pushOffBetaNext p hp).symm (.inl q)) := by
  simp [pushOffAlphaLeft, pushOffAlphaOrder_first]

open scoped Classical in
private theorem pushOffAlphaRight_pushOffAlphaFirst (q : Point) :
    pushOffAlphaRight H p hp (H.pushOffAlphaFirst q) = if H.IsPositiveCrossing q then
      .inr ((H.pushOffBetaNext p hp).symm (.inl q)) else .inr (.inl q) := by
  simp [pushOffAlphaRight, pushOffAlphaOrder_first]

private theorem pushOffAlphaLeft_pushOffAlphaSecond (q : Point) :
    pushOffAlphaLeft H p hp (H.pushOffAlphaSecond q) = .inl (H.alphaLeft q) := by
  simp [pushOffAlphaLeft, pushOffAlphaOrder_second]

private theorem pushOffAlphaRight_pushOffAlphaSecond (q : Point) :
    pushOffAlphaRight H p hp (H.pushOffAlphaSecond q) = .inl (H.alphaRight q) := by
  simp [pushOffAlphaRight, pushOffAlphaOrder_second]

attribute [local simp] pushOffBetaLeft_inl pushOffBetaRight_inl pushOffGammaLeft_inr
  pushOffGammaRight_inr pushOffBetaLeft_betaNext_symm_inl pushOffBetaRight_betaNext_symm_inl
  pushOffGammaLeft_betaNext_symm_inl pushOffGammaRight_betaNext_symm_inl
  pushOffAlphaLeft_pushOffAlphaFirst pushOffAlphaRight_pushOffAlphaFirst
  pushOffAlphaLeft_pushOffAlphaSecond pushOffAlphaRight_pushOffAlphaSecond

/-- The crossing of `α` and `β` at a point `q` of the push-off triple. -/
private theorem pushOffCrossing_alphaBeta (q : Point) :
    IsCrossingCompatible H.pushOffAlphaNext (pushOffAlphaLeft H p hp) (pushOffAlphaRight H p hp)
      (H.pushOffBetaNext p hp) (pushOffBetaLeft H p) (pushOffBetaRight H p) (.inl q) (.inl q) := by
  rw [isCrossingCompatible_iff]
  by_cases hq : H.IsPositiveCrossing q
  · left
    rw [← pushOffAlphaFirst_of_isPositiveCrossing hq]
    obtain ⟨h₁, h₂, -, -⟩ := H.isPositiveCrossing_iff.1 hq
    simp [hq, h₁, h₂]
  · right
    obtain ⟨-, -, h₃, h₄⟩ := (isCrossingCompatible_iff.1 (H.crossingCompatible q)).resolve_left
      fun h => hq (H.isPositiveCrossing_iff.2 h)
    rw [← pushOffAlphaSecond_of_not_isPositiveCrossing hq]
    simp [hq, h₃, h₄]

/-- The crossing of `α` and `γ` at the copy `q'` of a point `q` in the push-off triple. -/
private theorem pushOffCrossing_alphaGamma (q : Point) :
    IsCrossingCompatible H.pushOffAlphaNext (pushOffAlphaLeft H p hp) (pushOffAlphaRight H p hp)
      (H.pushOffGammaNext p hp) (pushOffGammaLeft H p) (pushOffGammaRight H p) (.inr q)
      (.inr q) := by
  rw [isCrossingCompatible_iff, pushOffGammaNext_symm_inr]
  by_cases hq : H.IsPositiveCrossing q
  · left
    rw [← pushOffAlphaSecond_of_isPositiveCrossing hq]
    obtain ⟨-, -, h₃, h₄⟩ := H.isPositiveCrossing_iff.1 hq
    simp [hq, h₃, h₄]
  · right
    obtain ⟨h₁, h₂, -, -⟩ := (isCrossingCompatible_iff.1 (H.crossingCompatible q)).resolve_left
      fun h => hq (H.isPositiveCrossing_iff.2 h)
    rw [← pushOffAlphaFirst_of_not_isPositiveCrossing hq]
    simp [hq, h₁, h₂]

/-- The crossing of `β` and `γ` at `θⱼᵏ` in the push-off triple. -/
private theorem pushOffCrossing_betaGamma (x : Fin n × Fin 2) :
    IsCrossingCompatible (H.pushOffBetaNext p hp) (pushOffBetaLeft H p) (pushOffBetaRight H p)
      (H.pushOffGammaNext p hp) (pushOffGammaLeft H p) (pushOffGammaRight H p) (.inr x)
      (.inl x) := by
  obtain ⟨j, k⟩ := x
  rw [isCrossingCompatible_iff]
  rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl
  · left
    simp [pushOffBetaLeft, pushOffBetaRight, pushOffGammaLeft, pushOffGammaRight]
  · right
    simp [pushOffBetaLeft, pushOffBetaRight, pushOffGammaLeft, pushOffGammaRight]

variable (H p)

/-- **The push-off triple** of a Heegaard diagram `H`: the triple `(α, β, γ)` in which `γ` is the
push-off of the `β`-curves of `H` to their right, with a finger crossing back over `βⱼ` after the
chosen point `p j`. The points of `α ∩ β` and of `α ∩ γ` are those of `H`, the points of
`βⱼ ∩ γⱼ` are `θⱼ⁰ = (j, 0)` and `θⱼ¹ = (j, 1)`, and the regions are those of `H` together with
the pieces `Sum.inr x` of the thin region between `β` and `γ`, one starting at every point `x` of
a `β`-curve. -/
noncomputable def pushOffTriple :
    HeegaardTripleRegionSystem n Point (Fin n × Fin 2) Point (Region ⊕ (Point ⊕ Fin n × Fin 2))
      Basepoint where
  alphaBeta := H.toHeegaardIntersectionSystem
  betaGamma := ⟨inferInstance, Prod.fst, Prod.fst⟩
  alphaGamma := H.toHeegaardIntersectionSystem
  alphaNext := H.pushOffAlphaNext
  alphaNext_isCycleOn := H.pushOffAlphaNext_isCycleOn
  betaNext := H.pushOffBetaNext p hp
  betaNext_isCycleOn := pushOffBetaNext_isCycleOn hp
  gammaNext := H.pushOffGammaNext p hp
  gammaNext_isCycleOn := pushOffGammaNext_isCycleOn hp
  alphaLeft := pushOffAlphaLeft H p hp
  alphaRight := pushOffAlphaRight H p hp
  betaLeft := pushOffBetaLeft H p
  betaRight := pushOffBetaRight H p
  gammaLeft := pushOffGammaLeft H p
  gammaRight := pushOffGammaRight H p
  crossing_alphaBeta := pushOffCrossing_alphaBeta hp
  crossing_betaGamma := pushOffCrossing_betaGamma hp
  crossing_alphaGamma := pushOffCrossing_alphaGamma hp
  basepoint z := .inl (H.basepoint z)

end Triple

/-! ### The incidence data of the push-off triple -/

section API

variable {H} {p : Fin n → Point} {hp : ∀ j, H.beta (p j) = j}

/-- The diagram `(α, β)` of the push-off triple is that of `H`. -/
theorem pushOffTriple_alphaBeta :
    (H.pushOffTriple p hp).alphaBeta = H.toHeegaardIntersectionSystem :=
  (rfl)

/-- The diagram `(α, γ)` of the push-off triple is a copy of that of `H`. -/
theorem pushOffTriple_alphaGamma :
    (H.pushOffTriple p hp).alphaGamma = H.toHeegaardIntersectionSystem :=
  (rfl)

/-- The generators of the diagram `(α, β)` of the push-off triple are those of `H`. -/
def pushOffAlphaBetaGeneratorEquiv : (H.pushOffTriple p hp).alphaBeta.Generator ≃ H.Generator :=
  Equiv.refl _

/-- A generator of the diagram `(α, β)` of the push-off triple has the points it has as a
generator of `H`. -/
theorem point_pushOffAlphaBetaGeneratorEquiv (x : (H.pushOffTriple p hp).alphaBeta.Generator)
    (i : Fin n) : H.point (pushOffAlphaBetaGeneratorEquiv x) i =
      (H.pushOffTriple p hp).alphaBeta.point x i :=
  (rfl)

/-- A generator of `H`, as a generator of the diagram `(α, β)` of the push-off triple, has the
points it has in `H`. -/
theorem point_pushOffAlphaBetaGeneratorEquiv_symm (g : H.Generator) (i : Fin n) :
    (H.pushOffTriple p hp).alphaBeta.point (pushOffAlphaBetaGeneratorEquiv.symm g) i =
      H.point g i :=
  (rfl)

/-- The simp-normal form of `point_pushOffAlphaBetaGeneratorEquiv`, in which `point` is unfolded
by `TauCeti.HeegaardIntersectionSystem.point_apply`. -/
@[simp]
theorem coe_pushOffAlphaBetaGeneratorEquiv_snd (x : (H.pushOffTriple p hp).alphaBeta.Generator)
    (i : Fin n) : ((pushOffAlphaBetaGeneratorEquiv x).2 i : Point) = x.2 i :=
  (rfl)

/-- The simp-normal form of `point_pushOffAlphaBetaGeneratorEquiv_symm`, in which `point` is
unfolded by `TauCeti.HeegaardIntersectionSystem.point_apply`. -/
@[simp]
theorem coe_pushOffAlphaBetaGeneratorEquiv_symm_snd (g : H.Generator) (i : Fin n) :
    ((pushOffAlphaBetaGeneratorEquiv.symm g : (H.pushOffTriple p hp).alphaBeta.Generator).2 i :
      Point) = g.2 i :=
  (rfl)

/-- A generator of the diagram `(α, β)` of the push-off triple has the `0`-chain it has as a
generator of `H`. -/
@[simp]
theorem generatorChain_pushOffAlphaBetaGeneratorEquiv
    (x : (H.pushOffTriple p hp).alphaBeta.Generator) :
    H.generatorChain (pushOffAlphaBetaGeneratorEquiv x) =
      (H.pushOffTriple p hp).alphaBeta.generatorChain x :=
  (rfl)

/-- The generators of the diagram `(α, γ)` of the push-off triple are those of `H`: the generator
`x'` at the copies of the points of a generator `x` of `H` is `x` itself. -/
def pushOffAlphaGammaGeneratorEquiv :
    (H.pushOffTriple p hp).alphaGamma.Generator ≃ H.Generator :=
  Equiv.refl _

/-- A generator of the diagram `(α, γ)` of the push-off triple has the points it has as a
generator of `H`, read at their copies. -/
theorem point_pushOffAlphaGammaGeneratorEquiv (w : (H.pushOffTriple p hp).alphaGamma.Generator)
    (i : Fin n) : H.point (pushOffAlphaGammaGeneratorEquiv w) i =
      (H.pushOffTriple p hp).alphaGamma.point w i :=
  (rfl)

/-- A generator of `H`, as a generator of the diagram `(α, γ)` of the push-off triple, has the
copies of the points it has in `H`. -/
theorem point_pushOffAlphaGammaGeneratorEquiv_symm (g : H.Generator) (i : Fin n) :
    (H.pushOffTriple p hp).alphaGamma.point (pushOffAlphaGammaGeneratorEquiv.symm g) i =
      H.point g i :=
  (rfl)

/-- The simp-normal form of `point_pushOffAlphaGammaGeneratorEquiv`, in which `point` is unfolded
by `TauCeti.HeegaardIntersectionSystem.point_apply`. -/
@[simp]
theorem coe_pushOffAlphaGammaGeneratorEquiv_snd (w : (H.pushOffTriple p hp).alphaGamma.Generator)
    (i : Fin n) : ((pushOffAlphaGammaGeneratorEquiv w).2 i : Point) = w.2 i :=
  (rfl)

/-- The simp-normal form of `point_pushOffAlphaGammaGeneratorEquiv_symm`, in which `point` is
unfolded by `TauCeti.HeegaardIntersectionSystem.point_apply`. -/
@[simp]
theorem coe_pushOffAlphaGammaGeneratorEquiv_symm_snd (g : H.Generator) (i : Fin n) :
    ((pushOffAlphaGammaGeneratorEquiv.symm g : (H.pushOffTriple p hp).alphaGamma.Generator).2 i :
      Point) = g.2 i :=
  (rfl)

/-- A generator of the diagram `(α, γ)` of the push-off triple has the `0`-chain it has as a
generator of `H`. -/
@[simp]
theorem generatorChain_pushOffAlphaGammaGeneratorEquiv
    (w : (H.pushOffTriple p hp).alphaGamma.Generator) :
    H.generatorChain (pushOffAlphaGammaGeneratorEquiv w) =
      (H.pushOffTriple p hp).alphaGamma.generatorChain w :=
  (rfl)

@[simp]
theorem pushOffTriple_alphaBeta_alpha (q : Point) :
    (H.pushOffTriple p hp).alphaBeta.alpha q = H.alpha q :=
  (rfl)

@[simp]
theorem pushOffTriple_alphaBeta_beta (q : Point) :
    (H.pushOffTriple p hp).alphaBeta.beta q = H.beta q :=
  (rfl)

/-- The copy `q'` of a point `q` lies on the `α`-curve of `q`. -/
@[simp]
theorem pushOffTriple_alphaGamma_alpha (q : Point) :
    (H.pushOffTriple p hp).alphaGamma.alpha q = H.alpha q :=
  (rfl)

/-- The copy `q'` of a point `q` lies on the push-off of the `β`-curve of `q`. -/
@[simp]
theorem pushOffTriple_alphaGamma_beta (q : Point) :
    (H.pushOffTriple p hp).alphaGamma.beta q = H.beta q :=
  (rfl)

/-- The point `θⱼᵏ` lies on `βⱼ`. -/
@[simp]
theorem pushOffTriple_betaGamma_alpha (x : Fin n × Fin 2) :
    (H.pushOffTriple p hp).betaGamma.alpha x = x.1 :=
  (rfl)

/-- The point `θⱼᵏ` lies on `γⱼ`. -/
@[simp]
theorem pushOffTriple_betaGamma_beta (x : Fin n × Fin 2) :
    (H.pushOffTriple p hp).betaGamma.beta x = x.1 :=
  (rfl)

@[simp]
theorem pushOffTriple_alphaNext : (H.pushOffTriple p hp).alphaNext = H.pushOffAlphaNext :=
  (rfl)

@[simp]
theorem pushOffTriple_betaNext : (H.pushOffTriple p hp).betaNext = H.pushOffBetaNext p hp :=
  (rfl)

@[simp]
theorem pushOffTriple_gammaNext : (H.pushOffTriple p hp).gammaNext = H.pushOffGammaNext p hp :=
  (rfl)

/-- The basepoints of the push-off triple lie in the regions of `H` containing them. -/
@[simp]
theorem pushOffTriple_basepoint (z : Basepoint) :
    (H.pushOffTriple p hp).basepoint z = .inl (H.basepoint z) :=
  (rfl)

/-- At a positive crossing `q`, the `α`-arc from `q` to its copy `q'` has the piece starting at
`q` on its left. -/
theorem pushOffTriple_alphaLeft_pushOffAlphaFirst_of_isPositiveCrossing {q : Point}
    (hq : H.IsPositiveCrossing q) :
    (H.pushOffTriple p hp).alphaLeft (H.pushOffAlphaFirst q) = .inr (.inl q) := by
  simp [pushOffTriple, pushOffAlphaLeft_pushOffAlphaFirst, hq]

/-- At a positive crossing `q`, the `α`-arc from `q` to its copy `q'` has the piece ending at `q`
on its right. -/
theorem pushOffTriple_alphaRight_pushOffAlphaFirst_of_isPositiveCrossing {q : Point}
    (hq : H.IsPositiveCrossing q) :
    (H.pushOffTriple p hp).alphaRight (H.pushOffAlphaFirst q) =
      .inr ((H.pushOffBetaNext p hp).symm (.inl q)) := by
  simp [pushOffTriple, pushOffAlphaRight_pushOffAlphaFirst, hq]

/-- At a negative crossing `q`, the `α`-arc from the copy `q'` to `q` has the piece ending at `q`
on its left. -/
theorem pushOffTriple_alphaLeft_pushOffAlphaFirst_of_not_isPositiveCrossing {q : Point}
    (hq : ¬H.IsPositiveCrossing q) :
    (H.pushOffTriple p hp).alphaLeft (H.pushOffAlphaFirst q) =
      .inr ((H.pushOffBetaNext p hp).symm (.inl q)) := by
  simp [pushOffTriple, pushOffAlphaLeft_pushOffAlphaFirst, hq]

/-- At a negative crossing `q`, the `α`-arc from the copy `q'` to `q` has the piece starting at
`q` on its right. -/
theorem pushOffTriple_alphaRight_pushOffAlphaFirst_of_not_isPositiveCrossing {q : Point}
    (hq : ¬H.IsPositiveCrossing q) :
    (H.pushOffTriple p hp).alphaRight (H.pushOffAlphaFirst q) = .inr (.inl q) := by
  simp [pushOffTriple, pushOffAlphaRight_pushOffAlphaFirst, hq]

/-- The `α`-arc leaving the second point near `q` has the regions of `H` on its two sides. -/
@[simp]
theorem pushOffTriple_alphaLeft_pushOffAlphaSecond (q : Point) :
    (H.pushOffTriple p hp).alphaLeft (H.pushOffAlphaSecond q) = .inl (H.alphaLeft q) :=
  pushOffAlphaLeft_pushOffAlphaSecond hp q

@[simp]
theorem pushOffTriple_alphaRight_pushOffAlphaSecond (q : Point) :
    (H.pushOffTriple p hp).alphaRight (H.pushOffAlphaSecond q) = .inl (H.alphaRight q) :=
  pushOffAlphaRight_pushOffAlphaSecond hp q

/-- The `β`-arc starting at a point `q` of `α ∩ β` has the region of `H` on its left and the piece
starting at `q` on its right. -/
@[simp]
theorem pushOffTriple_betaLeft_inl (q : Point) :
    (H.pushOffTriple p hp).betaLeft (.inl q) = .inl (H.betaLeft q) :=
  (rfl)

@[simp]
theorem pushOffTriple_betaRight_inl (q : Point) :
    (H.pushOffTriple p hp).betaRight (.inl q) = .inr (.inl q) :=
  (rfl)

/-- The `β`-arc starting at `θⱼ⁰` has the bigon on its left. -/
@[simp]
theorem pushOffTriple_betaLeft_inr_zero (j : Fin n) :
    (H.pushOffTriple p hp).betaLeft (.inr (j, 0)) = .inr (.inr (j, 0)) :=
  (rfl)

@[simp]
theorem pushOffTriple_betaRight_inr_zero (j : Fin n) :
    (H.pushOffTriple p hp).betaRight (.inr (j, 0)) = .inl (H.betaRight (p j)) :=
  (rfl)

@[simp]
theorem pushOffTriple_betaLeft_inr_one (j : Fin n) :
    (H.pushOffTriple p hp).betaLeft (.inr (j, 1)) = .inl (H.betaLeft (p j)) :=
  (rfl)

/-- The `β`-arc starting at `θⱼ¹` has the piece starting at `θⱼ¹` on its right. -/
@[simp]
theorem pushOffTriple_betaRight_inr_one (j : Fin n) :
    (H.pushOffTriple p hp).betaRight (.inr (j, 1)) = .inr (.inr (j, 1)) :=
  (rfl)

/-- The `γ`-arc starting at the copy `q'` of a point `q` has the piece starting at `q` on its left
and the region of `H` on its right. -/
@[simp]
theorem pushOffTriple_gammaLeft_inr (q : Point) :
    (H.pushOffTriple p hp).gammaLeft (.inr q) = .inr (.inl q) :=
  (rfl)

@[simp]
theorem pushOffTriple_gammaRight_inr (q : Point) :
    (H.pushOffTriple p hp).gammaRight (.inr q) = .inl (H.betaRight q) :=
  (rfl)

@[simp]
theorem pushOffTriple_gammaLeft_inl_zero (j : Fin n) :
    (H.pushOffTriple p hp).gammaLeft (.inl (j, 0)) = .inl (H.betaLeft (p j)) :=
  (rfl)

/-- The `γ`-arc starting at `θⱼ⁰` has the bigon on its right. -/
@[simp]
theorem pushOffTriple_gammaRight_inl_zero (j : Fin n) :
    (H.pushOffTriple p hp).gammaRight (.inl (j, 0)) = .inr (.inr (j, 0)) :=
  (rfl)

@[simp]
theorem pushOffTriple_gammaLeft_inl_one (j : Fin n) :
    (H.pushOffTriple p hp).gammaLeft (.inl (j, 1)) = .inr (.inr (j, 1)) :=
  (rfl)

@[simp]
theorem pushOffTriple_gammaRight_inl_one (j : Fin n) :
    (H.pushOffTriple p hp).gammaRight (.inl (j, 1)) = .inl (H.betaRight (p j)) :=
  (rfl)

/-- The `β`-arc ending at a point `q` of `α ∩ β` has the piece starting at its start on its
right. -/
@[simp]
theorem pushOffTriple_betaRight_betaNext_symm_inl (q : Point) :
    (H.pushOffTriple p hp).betaRight ((H.pushOffBetaNext p hp).symm (.inl q)) =
      .inr ((H.pushOffBetaNext p hp).symm (.inl q)) :=
  pushOffBetaRight_betaNext_symm_inl hp q

/-- The `β`-arc ending at a point `q` of `α ∩ β` has the region of `H` to the left of the old arc
ending at `q` on its left. -/
@[simp]
theorem pushOffTriple_betaLeft_betaNext_symm_inl (q : Point) :
    (H.pushOffTriple p hp).betaLeft ((H.pushOffBetaNext p hp).symm (.inl q)) =
      .inl (H.betaLeft (H.betaNext.symm q)) :=
  pushOffBetaLeft_betaNext_symm_inl hp q

/-- The `γ`-arc ending at the copy `q'` of a point `q` has the piece starting at the start of the
`β`-arc ending at `q` on its left. -/
@[simp]
theorem pushOffTriple_gammaLeft_gammaNext_symm_inr (q : Point) :
    (H.pushOffTriple p hp).gammaLeft ((H.pushOffGammaNext p hp).symm (.inr q)) =
      .inr ((H.pushOffBetaNext p hp).symm (.inl q)) :=
  pushOffGammaLeft_betaNext_symm_inl hp q

/-- The `γ`-arc ending at the copy `q'` of a point `q` has the region of `H` to the right of the
old arc ending at `q` on its right. -/
@[simp]
theorem pushOffTriple_gammaRight_gammaNext_symm_inr (q : Point) :
    (H.pushOffTriple p hp).gammaRight ((H.pushOffGammaNext p hp).symm (.inr q)) =
      .inl (H.betaRight (H.betaNext.symm q)) :=
  pushOffGammaRight_betaNext_symm_inl hp q

end API

/-! ### The generators of `(β, γ)` -/

section Theta

variable (p : Fin n → Point) (hp : ∀ j, H.beta (p j) = j)

/-- The generator of the diagram `(β, γ)` of the push-off triple choosing the point `θⱼ^(a j)` on
every curve `βⱼ`. The generator `pushOffTheta H p hp 0` is the top generator `Θ`. -/
noncomputable def pushOffTheta (a : Fin n → Fin 2) : (H.pushOffTriple p hp).betaGamma.Generator :=
  HeegaardIntersectionSystem.generatorOf _ 1 (fun i => (i, a i)) (fun _ => by simp)
    (fun _ => by simp)

variable {H p hp}

/-- The point of `pushOffTheta H p hp a` on `βⱼ` is `θⱼ^(a j)`. -/
@[simp]
theorem coe_pushOffTheta_snd (a : Fin n → Fin 2) (i : Fin n) :
    ((H.pushOffTheta p hp a).2 i : Fin n × Fin 2) = (i, a i) :=
  HeegaardIntersectionSystem.generatorOf_val _ _ _ _ _ i

theorem point_pushOffTheta (a : Fin n → Fin 2) (i : Fin n) :
    (H.pushOffTriple p hp).betaGamma.point (H.pushOffTheta p hp a) i = (i, a i) := by
  simp

/-- The `0`-chain of `pushOffTheta H p hp a` is the indicator of the points `θⱼ^(a j)`. -/
theorem generatorChain_pushOffTheta (a : Fin n → Fin 2) (x : Fin n × Fin 2) :
    (H.pushOffTriple p hp).betaGamma.generatorChain (H.pushOffTheta p hp a) x =
      if a x.1 = x.2 then 1 else 0 := by
  classical
  simp [Prod.ext_iff]

variable (H p hp) in
/-- The generators of the diagram `(β, γ)` of the push-off triple are exactly the `2ⁿ` choices of
one of the points `θⱼ⁰`, `θⱼ¹` on every curve. -/
theorem pushOffTheta_bijective : Function.Bijective (H.pushOffTheta p hp) := by
  refine ⟨fun a b h => funext fun i => ?_, fun g => ⟨fun i => (g.2 i : Fin n × Fin 2).2, ?_⟩⟩
  · simpa using congrArg Prod.snd (congrFun (congrArg (H.pushOffTriple p hp).betaGamma.point h) i)
  · refine HeegaardIntersectionSystem.point_injective _ (funext fun i => ?_)
    have : (g.2 i : Fin n × Fin 2).1 = i := HeegaardIntersectionSystem.alpha_coe _ g i
    simp [Prod.ext_iff, this]

end Theta

/-! ### The small triangles and the bigons -/

section Domains

variable {H} {p : Fin n → Point} {hp : ∀ j, H.beta (p j) = j}

/-- The small triangle of a generator `x` of the diagram `(α, β)` of the push-off triple: the sum
of the pieces of the thin region between `β` and `γ` starting at the points of `x`. When `x` passes
through the chosen points, it is the domain of the small triangle with corners `x`, `Θ` and the
copy `x'` of `x`. -/
noncomputable def pushOffSmallTriangle (x : (H.pushOffTriple p hp).alphaBeta.Generator) :
    Region ⊕ (Point ⊕ Fin n × Fin 2) → ℤ :=
  Sum.elim 0 (Sum.elim ((H.pushOffTriple p hp).alphaBeta.generatorChain x) 0)

@[simp]
theorem pushOffSmallTriangle_inl (x : (H.pushOffTriple p hp).alphaBeta.Generator) (r : Region) :
    H.pushOffSmallTriangle x (.inl r) = 0 :=
  (rfl)

@[simp]
theorem pushOffSmallTriangle_inr_inl (x : (H.pushOffTriple p hp).alphaBeta.Generator)
    (q : Point) :
    H.pushOffSmallTriangle x (.inr (.inl q)) =
      (H.pushOffTriple p hp).alphaBeta.generatorChain x q :=
  (rfl)

@[simp]
theorem pushOffSmallTriangle_inr_inr (x : (H.pushOffTriple p hp).alphaBeta.Generator)
    (y : Fin n × Fin 2) : H.pushOffSmallTriangle x (.inr (.inr y)) = 0 :=
  (rfl)

/-- The `α`-part of the boundary of a domain carried by the pieces of the thin region and vanishing
on the pieces ending at the points of `α ∩ β`: along every `α`-arc it runs from each point `q` to
its copy `q'` with the multiplicity of the piece starting at `q`. -/
private theorem pushOffTriple_alphaArcBoundary_alphaBoundary
    {D : Region ⊕ (Point ⊕ Fin n × Fin 2) → ℤ} (hinl : ∀ r, D (.inl r) = 0)
    (hprev : ∀ q, D (.inr ((H.pushOffBetaNext p hp).symm (.inl q))) = 0) :
    (H.pushOffTriple p hp).alphaArcBoundary ((H.pushOffTriple p hp).alphaBoundary D) =
      Sum.elim (fun q => -D (.inr (.inl q))) fun q => D (.inr (.inl q)) := by
  funext y
  obtain ⟨q, rfl | rfl⟩ := H.exists_eq_pushOffAlphaFirst_or_eq_pushOffAlphaSecond y <;>
    by_cases hq : H.IsPositiveCrossing q <;>
    simp [pushOffTriple_alphaLeft_pushOffAlphaFirst_of_isPositiveCrossing,
      pushOffTriple_alphaRight_pushOffAlphaFirst_of_isPositiveCrossing,
      pushOffTriple_alphaLeft_pushOffAlphaFirst_of_not_isPositiveCrossing,
      pushOffTriple_alphaRight_pushOffAlphaFirst_of_not_isPositiveCrossing, hq, hprev, hinl] <;>
    simp [pushOffAlphaFirst, pushOffAlphaSecond, hq]

/-- **The small triangles of the push-off triple.** Let `x` be a generator of `(α, β)` passing
through the chosen point `p j` of every `β`-curve, and `x'` the generator of `(α, γ)` at the copies
of its points. Then the small triangle of `x` is a triangle domain with corners `x`, the top
generator `Θ` of `(β, γ)` and `x'`. -/
theorem isTriangleDomain_pushOffTriple_pushOffSmallTriangle
    (x : (H.pushOffTriple p hp).alphaBeta.Generator)
    (x' : (H.pushOffTriple p hp).alphaGamma.Generator)
    (hx' : (H.pushOffTriple p hp).alphaGamma.point x' = (H.pushOffTriple p hp).alphaBeta.point x)
    (hx : (H.pushOffTriple p hp).alphaBeta.betaPoint x = p) :
    (H.pushOffTriple p hp).IsTriangleDomain x (H.pushOffTheta p hp 0) x'
      (H.pushOffSmallTriangle x) := by
  classical
  have hgc (q : Point) :
      (H.pushOffTriple p hp).alphaBeta.generatorChain x q = if p (H.beta q) = q then 1 else 0 := by
    rw [HeegaardIntersectionSystem.generatorChain_apply,
      HeegaardIntersectionSystem.point_alpha_eq_iff_betaPoint_beta_eq, hx,
      pushOffTriple_alphaBeta_beta]
  have hgc' (q : Point) : (H.pushOffTriple p hp).alphaGamma.generatorChain x' q =
      (H.pushOffTriple p hp).alphaBeta.generatorChain x q := by
    simp only [HeegaardIntersectionSystem.generatorChain_apply, hx', pushOffTriple_alphaGamma_alpha,
      pushOffTriple_alphaBeta_alpha]
  have hpj (j : Fin n) : (H.pushOffTriple p hp).alphaBeta.generatorChain x (p j) = 1 := by
    rw [hgc, hp]
    simp
  -- The piece ending at a point of `α ∩ β` does not start at a point of `x`.
  have hprev (q : Point) :
      H.pushOffSmallTriangle x (.inr ((H.pushOffBetaNext p hp).symm (.inl q))) = 0 := by
    rcases pushOffBetaNext_symm_inl_eq_or hp q with ⟨h, hne⟩ | ⟨h, -⟩
    · rw [h, pushOffSmallTriangle_inr_inl, hgc, H.beta_betaNext_symm]
      simp [hne]
    · rw [h, pushOffSmallTriangle_inr_inr]
  refine HeegaardTripleRegionSystem.isTriangleDomain_iff.2
    ⟨funext fun y => ?_, funext fun y => ?_, funext fun y => ?_⟩
  · rw [pushOffTriple_alphaArcBoundary_alphaBoundary (fun r => rfl) hprev]
    rcases y with q | q <;> simp [hgc', -HeegaardIntersectionSystem.generatorChain_apply]
  · rcases y with q | ⟨j, k⟩
    · simp [hprev]
    · rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl <;>
        simp [-HeegaardIntersectionSystem.generatorChain_apply, hpj,
          generatorChain_pushOffTheta]
  · rcases y with ⟨j, k⟩ | q
    · rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl <;>
        simp [-HeegaardIntersectionSystem.generatorChain_apply, hpj,
          generatorChain_pushOffTheta]
    · simp [hprev, hgc', -HeegaardIntersectionSystem.generatorChain_apply]

variable (Point Region) in
/-- The bigon of the push-off triple between `βⱼ` and the finger of `γⱼ`: the piece starting at
`θⱼ⁰`, to the left of `βⱼ`. -/
noncomputable def pushOffBigon (j : Fin n) : Region ⊕ (Point ⊕ Fin n × Fin 2) → ℤ :=
  Sum.elim 0 (Sum.elim 0 fun y => if y = (j, 0) then 1 else 0)

@[simp]
theorem pushOffBigon_inl (j : Fin n) (r : Region) : pushOffBigon Point Region j (.inl r) = 0 :=
  (rfl)

@[simp]
theorem pushOffBigon_inr_inl (j : Fin n) (q : Point) :
    pushOffBigon Point Region j (.inr (.inl q)) = 0 :=
  (rfl)

@[simp]
theorem pushOffBigon_inr_inr (j : Fin n) (y : Fin n × Fin 2) :
    pushOffBigon Point Region j (.inr (.inr y)) = if y = (j, 0) then 1 else 0 :=
  (rfl)

variable (H) in
/-- The thin region of the push-off triple to the right of `βⱼ`: the sum of the pieces starting at
the points of `α ∩ βⱼ` and at `θⱼ¹`, that is of all the pieces along `βⱼ` other than the bigon. -/
noncomputable def pushOffStrip (j : Fin n) : Region ⊕ (Point ⊕ Fin n × Fin 2) → ℤ :=
  Sum.elim 0
    (Sum.elim (fun q => if H.beta q = j then 1 else 0) fun y => if y = (j, 1) then 1 else 0)

@[simp]
theorem pushOffStrip_inl (j : Fin n) (r : Region) : H.pushOffStrip j (.inl r) = 0 :=
  (rfl)

@[simp]
theorem pushOffStrip_inr_inl (j : Fin n) (q : Point) :
    H.pushOffStrip j (.inr (.inl q)) = if H.beta q = j then 1 else 0 :=
  (rfl)

@[simp]
theorem pushOffStrip_inr_inr (j : Fin n) (y : Fin n × Fin 2) :
    H.pushOffStrip j (.inr (.inr y)) = if y = (j, 1) then 1 else 0 :=
  (rfl)

/-- The `α`-arcs of the push-off triple have a region of `H`, a piece starting at a point of
`α ∩ β`, or the piece ending at such a point on each side; so a domain vanishing on the regions
of `H`, with equal multiplicities on the two pieces next to every point of `α ∩ β`, has no
`α`-boundary. -/
private theorem pushOffTriple_alphaBoundary_eq_zero {D : Region ⊕ (Point ⊕ Fin n × Fin 2) → ℤ}
    (hinl : ∀ r, D (.inl r) = 0)
    (hprev : ∀ q, D (.inr ((H.pushOffBetaNext p hp).symm (.inl q))) = D (.inr (.inl q))) :
    (H.pushOffTriple p hp).alphaBoundary D = 0 := by
  funext y
  obtain ⟨q, rfl | rfl⟩ := H.exists_eq_pushOffAlphaFirst_or_eq_pushOffAlphaSecond y
  · by_cases hq : H.IsPositiveCrossing q
    · simp [pushOffTriple_alphaLeft_pushOffAlphaFirst_of_isPositiveCrossing hq,
        pushOffTriple_alphaRight_pushOffAlphaFirst_of_isPositiveCrossing hq, hprev]
    · simp [pushOffTriple_alphaLeft_pushOffAlphaFirst_of_not_isPositiveCrossing hq,
        pushOffTriple_alphaRight_pushOffAlphaFirst_of_not_isPositiveCrossing hq, hprev]
  · simp [hinl]

/-- A domain vanishing on the regions of `H`, with equal multiplicities on the two pieces next to
every point of `α ∩ β`, is a domain of `(β, γ)` from the generator `pushOffTheta H p hp a` through
`θⱼ⁰` to the one through `θⱼ¹` with the same other points, when along every `βᵢ` both the piece
starting at `pᵢ` plus the bigon and the bigon plus the piece starting at `θᵢ¹` have multiplicity
`1` for `i = j` and `0` otherwise. -/
private theorem isBetaGammaDomainBetween_pushOffTheta_update {a : Fin n → Fin 2} {j : Fin n}
    (ha : a j = 0) {D : Region ⊕ (Point ⊕ Fin n × Fin 2) → ℤ} (hinl : ∀ r, D (.inl r) = 0)
    (hprev : ∀ q, D (.inr ((H.pushOffBetaNext p hp).symm (.inl q))) = D (.inr (.inl q)))
    (hfirst : ∀ i, D (.inr (.inl (p i))) + D (.inr (.inr (i, 0))) = if i = j then 1 else 0)
    (hsecond : ∀ i, D (.inr (.inr (i, 0))) + D (.inr (.inr (i, 1))) = if i = j then 1 else 0) :
    (H.pushOffTriple p hp).IsBetaGammaDomainBetween (H.pushOffTheta p hp a)
      (H.pushOffTheta p hp (Function.update a j 1)) D := by
  have h₀ (i : Fin n) :
      D (.inr (.inr (i, 0))) = (if i = j then 1 else 0) - D (.inr (.inl (p i))) := by
    linarith [hfirst i]
  have h₁ (i : Fin n) : D (.inr (.inr (i, 1))) = D (.inr (.inl (p i))) := by
    linarith [hfirst i, hsecond i]
  refine HeegaardTripleRegionSystem.isBetaGammaDomainBetween_iff.2
    ⟨pushOffTriple_alphaBoundary_eq_zero hinl hprev, funext fun y => ?_, funext fun y => ?_⟩
  · rcases y with q | ⟨i, k⟩
    · simp [hinl, hprev]
    · rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl <;> by_cases hi : i = j <;>
        simp [hinl, hi, ha, h₀, h₁, sub_sub_eq_add_sub]
  · rcases y with ⟨i, k⟩ | q
    · rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl <;> by_cases hi : i = j <;>
        simp [hinl, hi, ha, h₀, h₁]
    · simp [hinl, hprev]

/-- **The bigon of the push-off triple** is a domain of `(β, γ)` from every generator through
`θⱼ⁰` to the generator through `θⱼ¹` with the same other points. -/
theorem isBetaGammaDomainBetween_pushOffBigon {a : Fin n → Fin 2} {j : Fin n} (ha : a j = 0) :
    (H.pushOffTriple p hp).IsBetaGammaDomainBetween (H.pushOffTheta p hp a)
      (H.pushOffTheta p hp (Function.update a j 1)) (pushOffBigon Point Region j) := by
  refine isBetaGammaDomainBetween_pushOffTheta_update ha (fun r => rfl) (fun q => ?_)
    (fun i => by simp) (fun i => by simp)
  rcases pushOffBetaNext_symm_inl_eq_or hp q with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]

/-- **The thin region to the right of `βⱼ`** is a domain of `(β, γ)` from every generator through
`θⱼ⁰` to the generator through `θⱼ¹` with the same other points. -/
theorem isBetaGammaDomainBetween_pushOffStrip {a : Fin n → Fin 2} {j : Fin n} (ha : a j = 0) :
    (H.pushOffTriple p hp).IsBetaGammaDomainBetween (H.pushOffTheta p hp a)
      (H.pushOffTheta p hp (Function.update a j 1)) (H.pushOffStrip j) := by
  refine isBetaGammaDomainBetween_pushOffTheta_update ha (fun r => rfl) (fun q => ?_)
    (fun i => by simp [hp]) (fun i => by simp)
  rcases pushOffBetaNext_symm_inl_eq_or hp q with ⟨h, -⟩ | ⟨h, -⟩ <;>
    simp [h, H.beta_betaNext_symm]

/-- The difference of the two bigons from `θⱼ⁰` to `θⱼ¹` is a periodic domain of `(β, γ)`.
Geometrically it is the thin annulus between `βⱼ` and `γⱼ`, whose boundary is `βⱼ - γⱼ`; only
the membership is stated here. -/
theorem pushOffStrip_sub_pushOffBigon_mem_betaGammaPeriodicDomains (j : Fin n) :
    H.pushOffStrip j - pushOffBigon Point Region j ∈
      (H.pushOffTriple p hp).betaGammaPeriodicDomains :=
  (isBetaGammaDomainBetween_pushOffBigon (a := 0) (j := j)
    rfl).sub_mem_betaGammaPeriodicDomains_iff.2
      ⟨isBetaGammaDomainBetween_pushOffStrip rfl, fun z => by simp⟩

end Domains

end HeegaardRegionSystem

end TauCeti
