/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.PathConnected
public import TauCeti.LinearAlgebra.RootSystem.Weyl.ExtendedAffine.RootLevel

/-!
# Shrunken Weyl chambers

Let `b` be a base of a root pairing `P` over a linearly ordered ring, with coweight space `N`.
For each positive root `α` the *critical strip* of `α` is the open strip `-1 < α(x) < 0` of `N`.
Deleting all critical strips leaves the **shrunken set**

`N_sh = {x ∈ N | α(x) ≤ -1 or α(x) ≥ 0 for every positive root α}`

(`RootPairing.shrunkenSet`), and the **shrunken Weyl chambers** are its connected components.

On `N_sh` a positive root `α` is negative exactly when it is at most `-1`, so a point `x` of `N_sh`
determines the set

`C(x) = {y ∈ N | α(y) ≤ -1 if α(x) < 0, and α(y) ≥ 0 if α(x) ≥ 0, for every positive root α}`

(`RootPairing.shrunkenChamber`), the points of `N_sh` at which every positive root has the same sign
as at `x`. Over `ℝ`, when the root functionals are continuous on `N` (for instance when `N` is
finite-dimensional with its usual topology), this is the connected component of `x` in `N_sh`
(`RootPairing.connectedComponentIn_shrunkenSet`): `C(x)` is an intersection of closed half-spaces,
hence convex and connected, and the rest of `N_sh` is cut out by the finitely many opposite closed
half-spaces, which `C(x)` does not meet. So the shrunken chambers are the sets `C(x)`, the shifts of
the Weyl chambers obtained by pushing each wall `α = 0` with `α(x) < 0` to `α = -1`.

The **base alcove** is taken in He's orientation, opposite the dominant chamber: it is `-A`, where
`A = RootPairing.fundamentalAlcove P b`. When `P` is reduced, irreducible and crystallographic, `A`
is the alcove on which every positive root takes values in `(0, 1)`, so that every positive root
takes values in `(-1, 0)` on `-A`, and the base alcove lies inside every critical strip. An affine
automorphism `f` of `N`, such as an element of the Iwahori–Weyl group
`RootPairing.extendedAffineWeylGroup`, is **shrunken** (`RootPairing.IsShrunken`) when `f(-A)` lies
in `N_sh`. Over a linearly ordered field this says
that `f(-A)` lies in a single shrunken chamber
(`RootPairing.isShrunken_iff_exists_subset_shrunkenChamber`): `f(-A)` is convex, and a convex
subset of `N_sh` lies in a single shrunken chamber (`Convex.subset_shrunkenChamber`), since a
positive root changing sign along a segment in `N_sh` would take the value `-1/2` on it.

A based automorphism of the root pairing permutes the positive roots, so it preserves `N_sh`
(`RootPairing.image_coweightAffineHom_shrunkenSet`). For a reduced, irreducible, crystallographic
root pairing it also preserves `-A`, and conjugation by it preserves shrunkenness
(`RootPairing.isShrunken_conj_coweightAffineHom_iff`). For such a root pairing, a translation
`x ↦ λ + x` by an element `λ` of the coweight lattice is shrunken exactly when `λ` is regular, that
is, when no root vanishes at `λ` (`RootPairing.isShrunken_constVAdd_iff`). In particular a dominant
coweight orthogonal to some simple root gives a translation that is not shrunken, however large it
is. The identity is never shrunken (`RootPairing.not_isShrunken_one`): the base alcove lies in the
critical strip of the highest root.

These are the shrunken elements in the hypothesis of He's nonemptiness and dimension theorem for
affine Deligne–Lusztig varieties in the affine flag variety.

## Main definitions

* `RootPairing.shrunkenSet`: the complement of the critical strips `-1 < α(x) < 0`, `α > 0`.
* `RootPairing.shrunkenChamber`: the shrunken chamber `C(x)` through a point `x`.
* `RootPairing.IsShrunken`: an affine automorphism of `N` mapping the base alcove `-A` into the
  shrunken set.

## Main results

* `RootPairing.compl_shrunkenSet`: the complement of the shrunken set is the union of the critical
  strips of the positive roots.
* `RootPairing.connectedComponentIn_shrunkenSet`: **the connected component of a point `x` of the
  shrunken set is the shrunken chamber `C(x)`**, over `ℝ`, when the root functionals are
  continuous.
* `Convex.subset_shrunkenChamber`: a convex subset of the shrunken set lies in a single shrunken
  chamber.
* `RootPairing.isShrunken_iff_exists_subset_shrunkenChamber`: `f` is shrunken exactly when `f(-A)`
  lies in a single shrunken chamber.
* `RootPairing.isShrunken_conj_coweightAffineHom_iff`: for a reduced, irreducible, crystallographic
  root pairing, conjugation by a based automorphism preserves shrunkenness.
* `RootPairing.isShrunken_constVAdd_iff`: for such a root pairing, a translation by an element of
  the coweight lattice is shrunken exactly when it is regular.
* `RootPairing.not_isShrunken_one`: the identity is not shrunken.
* `RootPairing.isShrunken_coweightAffineHom_mul_iff`: for `z` in the extended affine Weyl group
  such that every positive root is negative on `z(-A)`, the element `g z` is shrunken exactly when
  the inclusions between root groups that this gives are strict.
* `RootPairing.isShrunken_coweightAffineHom_mul_constVAdd_neg_mul_iff`: the shrunken elements
  `x t^λ y` with `t^λ y` minimal in its coset `W₀ t^λ y`, in terms of the values of `λ`.

## References

* U. Görtz, T. J. Haines, R. E. Kottwitz and D. C. Reuman, *Affine Deligne–Lusztig varieties in
  affine flag varieties*, Compositio Math. 146 (2010), 1339–1382 (shrunken Weyl chambers).
* X. He, *Cordial elements and dimensions of affine Deligne–Lusztig varieties*, Forum Math. Pi 9
  (2021), e9, §2.2.
* X. He, *Hecke algebras and p-adic groups*, Current Developments in Mathematics 2015, §2.9.4.
-/

public section

open Set TauCeti Pointwise

namespace RootPairing

section CommRing

variable {ι R M N : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] [AddCommGroup M]
  [Module R M] [AddCommGroup N] [Module R N] (P : RootPairing ι R M N) (b : P.Base)

/-! ### The shrunken set and the shrunken chambers -/

/-- The **shrunken set** of a base `b`: the points of the coweight space at which no positive root
takes a value in the open interval `(-1, 0)`. It is the complement of the critical strips
(`RootPairing.compl_shrunkenSet`), and its connected components are the shrunken Weyl chambers
(`RootPairing.connectedComponentIn_shrunkenSet`). -/
def shrunkenSet : Set N :=
  {x | ∀ i ∈ posRoots P b, P.root' i x ∉ Ioo (-1) 0}

/-- The **shrunken chamber** through `x`: the points at which every positive root `α` is at most
`-1` if `α(x) < 0`, and nonnegative if `α(x) ≥ 0`. For `x` in the shrunken set this is the connected
component of `x` in the shrunken set, over `ℝ`, when the root functionals are continuous on `N`
(`RootPairing.connectedComponentIn_shrunkenSet`). -/
def shrunkenChamber (x : N) : Set N :=
  {y | ∀ i ∈ posRoots P b, P.root' i y ∈ if P.root' i x < 0 then Iic (-1) else Ici 0}

variable {P b} {x y : N}

@[simp]
lemma mem_shrunkenSet : x ∈ shrunkenSet P b ↔ ∀ i ∈ posRoots P b, P.root' i x ∉ Ioo (-1) 0 :=
  Iff.rfl

/-- A point is shrunken exactly when every positive root is at most `-1` or nonnegative there. -/
lemma mem_shrunkenSet_iff_le_or_le :
    x ∈ shrunkenSet P b ↔ ∀ i ∈ posRoots P b, P.root' i x ≤ -1 ∨ 0 ≤ P.root' i x := by
  simp only [mem_shrunkenSet, mem_Ioo, not_and_or, not_lt]

@[simp]
lemma mem_shrunkenChamber :
    y ∈ shrunkenChamber P b x ↔
      ∀ i ∈ posRoots P b, P.root' i y ∈ if P.root' i x < 0 then Iic (-1) else Ici 0 :=
  Iff.rfl

variable (P b) in
/-- **The shrunken set is the complement of the critical strips** `-1 < α(x) < 0` of the positive
roots `α`. -/
theorem compl_shrunkenSet :
    (shrunkenSet P b)ᶜ = ⋃ i ∈ posRoots P b, P.root' i ⁻¹' Ioo (-1) 0 := by
  ext x
  simp only [mem_compl_iff, mem_shrunkenSet, not_forall, not_not, mem_iUnion, mem_preimage,
    exists_prop]

variable (P b) in
/-- The origin, where every root vanishes, is shrunken: the critical strips are open, so their
boundary hyperplanes `α = 0` are not removed. -/
theorem zero_mem_shrunkenSet : (0 : N) ∈ shrunkenSet P b := by
  simp

/-- On the shrunken set a positive root is negative exactly when it is at most `-1`. -/
lemma root'_le_neg_one_of_mem_shrunkenSet (hx : x ∈ shrunkenSet P b) {i : ι}
    (hi : i ∈ posRoots P b) (hneg : P.root' i x < 0) : P.root' i x ≤ -1 :=
  ((mem_shrunkenSet_iff_le_or_le.1 hx i hi).resolve_right hneg.not_ge)

/-- The value of a root at a point of a shrunken chamber has the same sign as at the point defining
the chamber. -/
private lemma root'_neg_iff_of_mem_shrunkenChamber (hy : y ∈ shrunkenChamber P b x) {i : ι}
    (hi : i ∈ posRoots P b) : P.root' i y < 0 ↔ P.root' i x < 0 := by
  have h := hy i hi
  split_ifs at h with hx
  · exact iff_of_true ((mem_Iic.1 h).trans_lt (by norm_num)) hx
  · exact iff_of_false (mem_Ici.1 h).not_gt hx

/-- **A shrunken chamber is the set of shrunken points at which every positive root has the same
sign as at the point defining it.** -/
theorem mem_shrunkenChamber_iff_mem_shrunkenSet_and :
    y ∈ shrunkenChamber P b x ↔
      y ∈ shrunkenSet P b ∧ ∀ i ∈ posRoots P b, (P.root' i y < 0 ↔ P.root' i x < 0) := by
  refine ⟨fun hy ↦ ⟨mem_shrunkenSet_iff_le_or_le.2 fun i hi ↦ ?_,
    fun i hi ↦ root'_neg_iff_of_mem_shrunkenChamber hy hi⟩, fun ⟨hy, h⟩ i hi ↦ ?_⟩
  · have h := hy i hi
    split_ifs at h
    exacts [Or.inl h, Or.inr h]
  · split_ifs with hx
    · exact root'_le_neg_one_of_mem_shrunkenSet hy hi ((h i hi).2 hx)
    · exact mem_Ici.2 (not_lt.1 fun h' ↦ hx ((h i hi).1 h'))

/-- Shrunken chambers lie in the shrunken set. -/
theorem shrunkenChamber_subset_shrunkenSet : shrunkenChamber P b x ⊆ shrunkenSet P b :=
  fun _ hy ↦ (mem_shrunkenChamber_iff_mem_shrunkenSet_and.1 hy).1

/-- A shrunken point lies in its own shrunken chamber. -/
theorem self_mem_shrunkenChamber (hx : x ∈ shrunkenSet P b) : x ∈ shrunkenChamber P b x :=
  mem_shrunkenChamber_iff_mem_shrunkenSet_and.2 ⟨hx, fun _ _ ↦ Iff.rfl⟩

/-- A shrunken chamber is the shrunken chamber of each of its points. -/
theorem shrunkenChamber_eq_of_mem (hy : y ∈ shrunkenChamber P b x) :
    shrunkenChamber P b y = shrunkenChamber P b x := by
  ext z
  have h (i : ι) (hi : i ∈ posRoots P b) := root'_neg_iff_of_mem_shrunkenChamber hy hi
  simp only [mem_shrunkenChamber]
  exact forall₂_congr fun i hi ↦ by rw [if_congr (h i hi) rfl rfl]

variable (P b) in
/-- A shrunken chamber is an intersection of closed half-spaces, one for each positive root. -/
theorem shrunkenChamber_eq_biInter (x : N) :
    shrunkenChamber P b x =
      ⋂ i ∈ posRoots P b, P.root' i ⁻¹' (if P.root' i x < 0 then Iic (-1) else Ici 0) := by
  ext y
  simp

/-- A shrunken chamber is convex: it is an intersection of closed half-spaces. -/
theorem convex_shrunkenChamber (x : N) : Convex R (shrunkenChamber P b x) := by
  rw [shrunkenChamber_eq_biInter]
  refine convex_iInter₂ fun i _ ↦ ?_
  split_ifs
  exacts [(convex_Iic _).linear_preimage _, (convex_Ici _).linear_preimage _]

/-! ### Invariance under based automorphisms -/

/-- A based automorphism carries the shrunken set into itself: it permutes the positive roots. -/
private lemma coweightAffineHom_apply_mem_shrunkenSet {g : P.Aut} (hg : g ∈ b.basedAut) {x : N}
    (hx : x ∈ shrunkenSet P b) : P.coweightAffineHom g x ∈ shrunkenSet P b := by
  intro i hi
  rw [← Base.image_posRoots_of_mem_basedAut hg] at hi
  obtain ⟨j, hj, rfl⟩ := hi
  rw [coweightAffineHom_apply, Equiv.root'_coweightEquiv_symm_apply,
    _root_.Equiv.symm_apply_apply]
  exact hx j hj

/-- **A based automorphism preserves the shrunken set.** -/
theorem image_coweightAffineHom_shrunkenSet {g : P.Aut} (hg : g ∈ b.basedAut) :
    P.coweightAffineHom g '' shrunkenSet P b = shrunkenSet P b :=
  image_coweightAffineHom_eq_of_mapsTo P
    (fun _ hg _ ↦ coweightAffineHom_apply_mem_shrunkenSet hg) hg

end CommRing

/-! ### Shrunken chambers are the connected components of the shrunken set -/

section Real

variable {ι M N : Type*} [Finite ι] [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
  [TopologicalSpace N] [ContinuousAdd N] [ContinuousSMul ℝ N] {P : RootPairing ι ℝ M N}
  {b : P.Base} {x : N}

/-- **The connected component of a point `x` of the shrunken set is the shrunken chamber through
`x`**, for a real root pairing whose root functionals are continuous on the coweight space (as
they are when it is finite-dimensional and Hausdorff, by
`LinearMap.continuous_of_finiteDimensional`). So the shrunken Weyl chambers, the connected
components of the complement of the critical strips, are exactly the sets
`RootPairing.shrunkenChamber P b x` with `x` shrunken. -/
theorem connectedComponentIn_shrunkenSet (hc : ∀ i, Continuous (P.root' i))
    (hx : x ∈ shrunkenSet P b) :
    connectedComponentIn (shrunkenSet P b) x = shrunkenChamber P b x := by
  refine subset_antisymm ?_ ((convex_shrunkenChamber x).isPreconnected.subset_connectedComponentIn
    (self_mem_shrunkenChamber hx) shrunkenChamber_subset_shrunkenSet)
  -- Split the shrunken set into the chamber of `x` and the union of the opposite closed
  -- half-spaces; both pieces are closed and they are disjoint.
  rw [shrunkenChamber_eq_biInter]
  set u := ⋂ i ∈ posRoots P b, P.root' i ⁻¹' (if P.root' i x < 0 then Iic (-1) else Ici 0)
  set v := ⋃ i ∈ posRoots P b, P.root' i ⁻¹' (if P.root' i x < 0 then Ici 0 else Iic (-1))
  have hu : IsClosed u := isClosed_biInter fun i _ ↦ by
    split_ifs
    exacts [isClosed_Iic.preimage (hc i), isClosed_Ici.preimage (hc i)]
  have hv : IsClosed v := (posRoots_finite P b).isClosed_biUnion fun i _ ↦ by
    split_ifs
    exacts [isClosed_Ici.preimage (hc i), isClosed_Iic.preimage (hc i)]
  have hcover : connectedComponentIn (shrunkenSet P b) x ⊆ u ∪ v := by
    intro y hy
    have hy := mem_shrunkenSet_iff_le_or_le.1 (connectedComponentIn_subset _ _ hy)
    by_cases h : y ∈ u
    · exact Or.inl h
    · simp only [u, mem_iInter₂, not_forall] at h
      obtain ⟨i, hi, h⟩ := h
      refine Or.inr (mem_biUnion hi ?_)
      split_ifs at h ⊢
      · exact mem_Ici.2 ((hy i hi).resolve_left h)
      · exact mem_Iic.2 ((hy i hi).resolve_right h)
  have hdisj : connectedComponentIn (shrunkenSet P b) x ∩ (u ∩ v) = ∅ := by
    refine eq_empty_of_forall_notMem fun y ⟨_, hyu, hyv⟩ ↦ ?_
    simp only [v, mem_iUnion₂] at hyv
    obtain ⟨i, hi, hyv⟩ := hyv
    have hyu := mem_iInter₂.1 hyu i hi
    split_ifs at hyu hyv
    · linarith [mem_preimage.1 hyu, mem_Iic.1 hyu, mem_Ici.1 hyv]
    · linarith [mem_Ici.1 hyu, mem_Iic.1 hyv]
  rcases (isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn)
    u v hu hv hcover hdisj with h | h
  · exact h
  · -- `x` itself lies in its component but not in `v`.
    have hxv := h (mem_connectedComponentIn hx)
    simp only [v, mem_iUnion₂] at hxv
    obtain ⟨i, -, hxv⟩ := hxv
    exfalso
    split_ifs at hxv with hneg
    · exact (mem_Ici.1 hxv).not_gt hneg
    · exact hneg ((mem_Iic.1 hxv).trans_lt (by norm_num))

end Real

section Field

variable {ι R M N : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [AddCommGroup M]
  [Module R M] [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} {b : P.Base}

/-! ### Convex subsets of the shrunken set -/

/-- A positive root negative at one point of a convex subset of the shrunken set is negative at
every point of it: otherwise it would take the value `-1/2` between them. -/
private lemma root'_neg_of_convex {s : Set N} (hs : Convex R s) (hsS : s ⊆ shrunkenSet P b)
    {x y : N} (hx : x ∈ s) (hy : y ∈ s) {i : ι} (hi : i ∈ posRoots P b) (hxi : P.root' i x < 0) :
    P.root' i y < 0 := by
  by_contra! hyi
  have ha := root'_le_neg_one_of_mem_shrunkenSet (hsS hx) hi hxi
  obtain ⟨z, hz, hz'⟩ := (hs.linear_image (P.root' i)).ordConnected.out ⟨x, hx, rfl⟩
    ⟨y, hy, rfl⟩ (show (-1 / 2 : R) ∈ Icc _ _ from ⟨by linarith, by linarith⟩)
  refine mem_shrunkenSet.1 (hsS hz) i hi ?_
  rw [hz']
  constructor <;> norm_num

/-- **A convex subset of the shrunken set lies in a single shrunken chamber**, the chamber of any of
its points. -/
theorem _root_.Convex.subset_shrunkenChamber {s : Set N} (hs : Convex R s)
    (hsS : s ⊆ shrunkenSet P b) {x : N} (hx : x ∈ s) : s ⊆ shrunkenChamber P b x :=
  fun _ hy ↦ mem_shrunkenChamber_iff_mem_shrunkenSet_and.2 ⟨hsS hy, fun _ hi ↦
    ⟨root'_neg_of_convex hs hsS hy hx hi, root'_neg_of_convex hs hsS hx hy hi⟩⟩

variable [Finite ι] [Nonempty ι]

/-! ### Shrunken elements -/

variable (P b) in
/-- An affine automorphism `f` of the coweight space, such as an element of the Iwahori–Weyl group
`RootPairing.extendedAffineWeylGroup`, is **shrunken** when it maps the base alcove `-A` into the
shrunken set. Here `A = RootPairing.fundamentalAlcove P b`, so the base alcove is taken in He's
orientation, opposite the dominant chamber: for a reduced, irreducible, crystallographic `P` every
positive root takes values in `(-1, 0)` on it. The coefficients form a field, such as `ℚ` or `ℝ`,
so that the alcove is nonempty (`RootPairing.fundamentalAlcove_nonempty`): over `ℤ` it has no
points. Then `f` is shrunken exactly when `f(-A)` lies in a single shrunken chamber
(`RootPairing.isShrunken_iff_exists_subset_shrunkenChamber`). -/
def IsShrunken (f : N ≃ᵃ[R] N) : Prop :=
  f '' (-fundamentalAlcove P b) ⊆ shrunkenSet P b

/-- `f` is shrunken exactly when it maps the base alcove `-A` into the shrunken set. This is the
definition of `RootPairing.IsShrunken`, whose body is not exposed. -/
theorem isShrunken_def {f : N ≃ᵃ[R] N} :
    IsShrunken P b f ↔ f '' (-fundamentalAlcove P b) ⊆ shrunkenSet P b :=
  Iff.rfl

/-- `f` is shrunken exactly when `f(-x)` is shrunken for every point `x` of the fundamental
alcove. -/
lemma isShrunken_iff {f : N ≃ᵃ[R] N} :
    IsShrunken P b f ↔ ∀ x ∈ fundamentalAlcove P b, f (-x) ∈ shrunkenSet P b := by
  simp only [isShrunken_def, ← image_neg_eq_neg, image_image, subset_def, forall_mem_image]

/-- **An affine automorphism is shrunken exactly when it maps the base alcove into a single
shrunken chamber.** -/
theorem isShrunken_iff_exists_subset_shrunkenChamber {f : N ≃ᵃ[R] N} :
    IsShrunken P b f ↔
      ∃ x ∈ shrunkenSet P b, f '' (-fundamentalAlcove P b) ⊆ shrunkenChamber P b x := by
  rw [isShrunken_def]
  refine ⟨fun hf ↦ ?_, fun ⟨x, _, hx⟩ ↦ hx.trans shrunkenChamber_subset_shrunkenSet⟩
  obtain ⟨x₀, hx₀⟩ := fundamentalAlcove_nonempty b
  have hmem : f (-x₀) ∈ f '' (-fundamentalAlcove P b) :=
    mem_image_of_mem f (neg_mem_neg.2 hx₀)
  exact ⟨f (-x₀), hf hmem,
    (convex_fundamentalAlcove.neg.affine_image f.toAffineMap).subset_shrunkenChamber hf hmem⟩

/-- **The identity is not shrunken**: the base alcove lies in the critical strip of the highest
root, which takes values in `(0, 1)` on the fundamental alcove. -/
theorem not_isShrunken_one : ¬ IsShrunken P b 1 := fun h ↦ by
  obtain ⟨x₀, hx₀⟩ := fundamentalAlcove_nonempty b
  refine isShrunken_iff.1 h x₀ hx₀ b.highestRoot ((mem_posRoots P b _).2 b.isPos_highestRoot) ?_
  obtain ⟨hsimple, hθ⟩ := (mem_fundamentalAlcove P b).1 hx₀
  simp only [AffineEquiv.coe_one, id_eq, map_neg, mem_Ioo, neg_lt_neg_iff, Left.neg_neg_iff]
  exact ⟨hθ, root'_pos_of_isPos hsimple b.isPos_highestRoot⟩

variable [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible]

/-! ### Conjugation by based automorphisms -/

/-- **Conjugation by a based automorphism preserves shrunkenness.** This is the root-pairing form
of the invariance of shrunken elements under the based `σ`-action. -/
theorem isShrunken_conj_coweightAffineHom_iff {g : P.Aut} (hg : g ∈ b.basedAut)
    (f : N ≃ᵃ[R] N) :
    IsShrunken P b (P.coweightAffineHom g * f * (P.coweightAffineHom g)⁻¹) ↔ IsShrunken P b f := by
  have hg' : P.coweightAffineHom g⁻¹ '' (-fundamentalAlcove P b) = -fundamentalAlcove P b :=
    image_coweightAffineHom_neg_fundamentalAlcove (inv_mem hg)
  rw [map_inv] at hg'
  simp only [isShrunken_def, AffineEquiv.coe_mul, image_comp, hg']
  rw [← image_coweightAffineHom_shrunkenSet hg,
    image_subset_image_iff (P.coweightAffineHom g).injective,
    image_coweightAffineHom_shrunkenSet hg]

/-! ### Shrunken translations -/

/-- **A translation by an element `λ` of the coweight lattice is shrunken exactly when `λ` is
regular**, that is, when no root vanishes at `λ` (`RootPairing.IsRegularWeight` for the flipped
pairing `P.flip`). The translation carries the base alcove, on which every positive root takes
values in `(-1, 0)`, to the alcove on which it takes values in `(n - 1, n)` with `n = α(λ)` an
integer, and this open interval avoids `(-1, 0)` exactly when `n ≠ 0`. -/
theorem isShrunken_constVAdd_iff {v : N} (hv : v ∈ P.coweightLattice) :
    IsShrunken P b (AffineEquiv.constVAdd R N v) ↔ P.flip.IsRegularWeight v := by
  -- Regularity only needs to be checked on the positive roots. The flipped base `b.flip` has the
  -- same positive roots as `b`.
  rw [isRegularWeight_iff_forall_posRoots P.flip b.flip, posRoots_flip]
  simp only [flip_coroot', isShrunken_iff, AffineEquiv.constVAdd_apply, vadd_eq_add,
    ← sub_eq_add_neg, mem_shrunkenSet_iff_le_or_le, map_sub]
  refine ⟨fun h i hi hvi ↦ ?_, fun h x hx i hi ↦ ?_⟩
  · obtain ⟨x₀, hx₀⟩ := fundamentalAlcove_nonempty b
    obtain ⟨hx₁, hx₂⟩ := mem_fundamentalAlcove_iff_forall_isPos.1 hx₀ i ((mem_posRoots P b i).1 hi)
    rcases h x₀ hx₀ i hi with h' | h' <;> rw [hvi] at h' <;> linarith
  · obtain ⟨n, hn⟩ := P.mem_coweightLattice.1 hv i
    obtain ⟨hx₁, hx₂⟩ := mem_fundamentalAlcove_iff_forall_isPos.1 hx i ((mem_posRoots P b i).1 hi)
    have hn0 : n ≠ 0 := by
      rintro rfl
      exact h i hi (by simpa using hn)
    rw [hn]
    rcases lt_or_gt_of_ne hn0 with hneg | hpos
    · have : (n : R) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
      exact Or.inl (by linarith)
    · have : (1 : R) ≤ n := by exact_mod_cast hpos
      exact Or.inr (by linarith)

/-- **Shrunkenness is strictness of the root-group inclusions.** Let `z` be an element of
the extended affine Weyl group such that every positive root is negative on `z(-A)`, and let `g` be
an automorphism of the root pairing. Then `g z` is shrunken exactly when, for every positive root,
the inclusion of `RootPairing.Base.affineRootLevels_coweightAffineHom_mul_subset` is strict. -/
theorem isShrunken_coweightAffineHom_mul_iff {z : N ≃ᵃ[R] N} (g : P.Aut)
    (hz : z ∈ P.extendedAffineWeylGroup)
    (hneg : ∀ i, b.IsPos i → ∀ v ∈ fundamentalAlcove P b, P.root' i (z (-v)) < 0) :
    IsShrunken P b (P.coweightAffineHom g * z) ↔ ∀ i, b.IsPos i →
      b.affineRootLevels (g.indexEquiv i) (P.coweightAffineHom g * z) ⊂
        b.affineRootLevels (g.indexEquiv i) 1 := by
  have hval (i : ι) (u : N) : P.root' (g.indexEquiv i) ((P.coweightAffineHom g * z) u) =
      P.root' i (z u) := by
    simp [Equiv.root'_coweightEquiv_symm_apply]
  obtain ⟨v₀, hv₀⟩ := fundamentalAlcove_nonempty b
  rw [isShrunken_iff]
  constructor
  · refine fun h i hi ↦
      ⟨Base.affineRootLevels_coweightAffineHom_mul_subset (hneg i hi) g, fun hsub ↦ ?_⟩
    have hlt := hneg i hi v₀ hv₀
    rw [Base.affineRootLevels_coweightAffineHom_mul] at hsub
    by_cases hxi : b.IsPos (g.indexEquiv i)
    · -- `αᵢ + 1` is nonnegative on `z(-A)`, so `α_{g i}` takes values in `(-1, 0)`
      -- on `g z(-A)`.
      rw [Base.affineRootLevels_one_of_isPos hxi] at hsub
      have hle := Base.mem_affineRootLevels.1 (hsub self_mem_Ici) v₀ hv₀
      have hne := root'_apply_neg_ne_intCast_of_mem_extendedAffineWeylGroup hz hv₀ i (-1)
      push_cast at hle hne
      refine mem_shrunkenSet.1 (h v₀ hv₀) _ ((mem_posRoots P b _).2 hxi) ?_
      rw [hval]
      exact ⟨lt_of_le_of_ne (by linarith) hne.symm, hlt⟩
    · -- `αᵢ` itself is nonnegative on `z(-A)`, against the hypothesis on `z`.
      rw [Base.affineRootLevels_one_of_not_isPos hxi] at hsub
      have hle := Base.mem_affineRootLevels.1 (hsub self_mem_Ici) v₀ hv₀
      push_cast at hle
      linarith
  · refine fun h v hv ↦ mem_shrunkenSet.2 fun β hβ hmem ↦ ?_
    obtain ⟨i, rfl⟩ := g.indexEquiv.surjective β
    rw [hval] at hmem
    rw [mem_posRoots] at hβ
    by_cases hi : b.IsPos i
    · refine (h i hi).2 fun k hk ↦ ?_
      rw [Base.affineRootLevels_one_of_isPos hβ, mem_Ici] at hk
      have hk' : (1 : R) ≤ k := by exact_mod_cast hk
      rw [Base.affineRootLevels_coweightAffineHom_mul,
        Base.mem_affineRootLevels_iff_of_mem hz hv]
      linarith [hmem.1]
    · -- The opposite root `-αᵢ` is positive, so it is negative on `z(-A)`.
      have := hneg _ ((isPos_reflectionPerm_self_iff_mem_negRoots P b i).2
        ((mem_negRoots P b i).2 hi)) v hv
      rw [root'_reflectionPerm_self, LinearMap.neg_apply] at this
      linarith [hmem.2]

/-! ### Shrunken elements in normal form -/

/-- **The shrunken elements `x t^λ y` with `t^λ y` minimal in its coset `W₀ t^λ y`.** Here `t^λ`
acts as the translation by `-λ`, and minimality says that `λ` is dominant and orthogonal to no
inversion of `y⁻¹`. The element is shrunken exactly when every positive root `α` with `x α` positive
takes a value at least `1` at `λ`, and a value at least `2` if moreover `y⁻¹ α` is negative. -/
theorem isShrunken_coweightAffineHom_mul_constVAdd_neg_mul_iff {x y : P.weylGroup} {lam : N}
    (hlam : lam ∈ P.coweightLattice) (hdom : lam ∈ dominantChamber P.flip b.flip)
    (hy : ∀ i ∈ inversions P b y⁻¹, P.root' i lam ≠ 0) :
    IsShrunken P b (P.coweightAffineHom x * (AffineEquiv.constVAdd R N (-lam) *
      P.coweightAffineHom y)) ↔
      ∀ i, b.IsPos i → b.IsPos (P.weylGroupToPerm x i) →
        1 ≤ P.root' i lam ∧ (¬ b.IsPos (P.weylGroupToPerm y⁻¹ i) → 2 ≤ P.root' i lam) := by
  have hneg := Base.forall_root'_constVAdd_neg_mul_coweightAffineHom_apply_neg_neg_iff hlam |>.mpr
    ⟨hdom, hy⟩
  have hx (i : ι) (z : N) :
      P.root' (P.weylGroupToPerm x i) (P.coweightAffineHom x z) = P.root' i z := by
    simp [Equiv.root'_coweightEquiv_symm_apply]
  have hval (i : ι) (v : N) : P.root' i ((AffineEquiv.constVAdd R N (-lam) *
      P.coweightAffineHom y) (-v)) = -P.root' i lam - P.root' (P.weylGroupToPerm y⁻¹ i) v := by
    simp [Equiv.root'_coweightEquiv_symm_apply, Equiv.Perm.inv_def, sub_eq_add_neg]
  obtain ⟨v₀, hv₀⟩ := fundamentalAlcove_nonempty b
  simp only [isShrunken_iff, mem_shrunkenSet_iff_le_or_le, mem_posRoots]
  refine ⟨fun h i hi hxi ↦ ?_, fun h v hv β hβ ↦ ?_⟩
  · -- `αᵢ` is negative on `t_{-λ} y (-A)`, so it is at most `-1` there.
    have hle := (h v₀ hv₀ _ hxi).resolve_right (by
      rw [AffineEquiv.coe_mul, Function.comp_apply, hx]; exact (hneg i hi v₀ hv₀).not_ge)
    rw [AffineEquiv.coe_mul, Function.comp_apply, hx, hval] at hle
    obtain ⟨n, hn⟩ := P.mem_coweightLattice.mp hlam i
    rw [hn] at hle ⊢
    have hlt := root'_lt_one_of_mem_fundamentalAlcove hv₀ (P.weylGroupToPerm y⁻¹ i)
    refine ⟨?_, fun hyi ↦ ?_⟩
    · have : (0 : R) < n := by linarith
      exact_mod_cast (Int.cast_pos.mp this : 0 < n)
    · have := root'_neg_of_not_isPos ((mem_fundamentalAlcove P b).mp hv₀).1 hyi
      have : (1 : R) < n := by linarith
      exact_mod_cast (by exact_mod_cast this : 1 < n)
  · obtain ⟨i, rfl⟩ := (P.weylGroupToPerm x).surjective β
    rw [AffineEquiv.coe_mul, Function.comp_apply, hx]
    by_cases hi : b.IsPos i
    · obtain ⟨h₁, h₂⟩ := h i hi hβ
      rw [hval]
      left
      by_cases hyi : b.IsPos (P.weylGroupToPerm y⁻¹ i)
      · linarith [root'_pos_of_isPos ((mem_fundamentalAlcove P b).mp hv).1 hyi]
      · linarith [h₂ hyi, neg_one_lt_root'_of_mem_fundamentalAlcove hv (P.weylGroupToPerm y⁻¹ i)]
    · -- The opposite root `-αᵢ` is positive, so it is negative on `t_{-λ} y (-A)`.
      have := hneg _ ((isPos_reflectionPerm_self_iff_mem_negRoots P b i).mpr
        ((mem_negRoots P b i).mpr hi)) v hv
      rw [root'_reflectionPerm_self, LinearMap.neg_apply, neg_neg_iff_pos] at this
      exact .inr this.le
end Field

end RootPairing
