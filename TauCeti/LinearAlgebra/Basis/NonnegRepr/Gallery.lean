/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Basis.NonnegRepr.Facet
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Logic.Relation
import Mathlib.Data.Fintype.Lattice
import TauCeti.Algebra.Order.Field.Pi
import TauCeti.LinearAlgebra.AffineSpace.Ordered
import TauCeti.LinearAlgebra.Dual.Perturbation

/-!
# Galleries of dual chambers through a common face

Let each of finitely many bases cut out a chamber by the inequalities
`0 ≤ φ (b p i)`. For every facet suppose we can pass to a chamber on the opposite
side whose corresponding facet contains it. Over a linearly ordered field we obtain
the following galleries.

* `TauCeti.exists_reflTransGen_of_dualFacet_subset` reaches a chamber containing
  a prescribed covector by crossing only walls separating it from the current chamber.
  Thus a nonempty family of such chambers covers the dual space.
* `TauCeti.reflTransGen_of_dualFacet_subset` connects two chambers through facets
  containing any prescribed subset of their intersection, provided the destination
  has interior disjoint from the other interiors.
* `TauCeti.eq_of_reflTransGen_dualFacet` transports wall agreement along a gallery
  through a common face to every covector vanishing on its defining normals.

The first proof follows a ray avoiding simultaneous crossings, using
`TauCeti.exists_dual_pos_and_eq_of_add_smul_eq_zero` to choose the starting point and
`Finset.exists_pos_forall_nonneg_add_mul_iff` to find each exit. The second directs
the ray towards a point just inside the target chamber near the common face.
No chamber covering or intersection axiom is required.
-/

public section

open Finset Module Module.Basis Relation

namespace TauCeti

section OrderedSemiring

variable {P K M : Type*} {ι : P → Type*} [Semiring K] [Preorder K] [ZeroLEOneClass K]
  [AddCommMonoid M] [Module K M] (b : ∀ p, Basis (ι p) K M) (cross : ∀ p, ι p → P)

/-- Wall agreement propagates along a gallery to the entire linear space of
a common face. The covector `x` may have arbitrary signs on the free coordinates,
and the values `d` need no algebraic structure. -/
theorem eq_of_reflTransGen_dualFacet {F : Type*} {p q : P} {s : Set (ι p)}
    (h : ReflTransGen (fun r a ↦ ∃ i, cross r i = a ∧
      (b p).dualFace s ⊆ (b r).dualFacet i) p q)
    (x : Dual K M) (hx : ∀ i ∈ s, x (b p i) = 0) {d : P → F}
    (hwall : ∀ r i, x (b r i) = 0 → d (cross r i) = d r) : d p = d q := by
  have hk : Submodule.span K (b p '' s) ≤ LinearMap.ker x := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, hi, rfl⟩
    exact LinearMap.mem_ker.mpr (hx i hi)
  induction h with
  | refl => rfl
  | @tail r a _ h ih =>
    obtain ⟨i, rfl, hi⟩ := h
    rw [← dualFace_singleton] at hi
    have hle := (b p).span_image_le_of_dualFace_subset (b r) hi
    exact ih.trans (hwall r i (LinearMap.mem_ker.mp
      (hk (hle (Submodule.subset_span ⟨i, rfl, rfl⟩))))).symm

end OrderedSemiring

variable {P K M : Type*} {ι : P → Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup M] [Module K M] (b : ∀ p, Basis (ι p) K M) (cross : ∀ p, ι p → P)
  (hadj : ∀ p i, ∃ j, (b p).dualFacet i ⊆ (b (cross p i)).dualFacet j ∧
    (b p).repr (b (cross p i) j) i < 0)

-- From the current point on a generic ray there is a step to a neighbour
-- whose interior can be met only at later times.
private theorem exists_later_chamber {y z : Dual K M} {r s : P} [Finite (ι s)]
    {i : ι r} {j : ι s} {t u : K}
    (hf : (b r).dualFacet i ⊆ (b s).dualFacet j)
    (hn : (b r).repr (b s j) i < 0)
    (ht : 0 ≤ (y + t • z) (b r i))
    (hu : (y + u • z) ∈ (b r).dualFacet i) (hi : z (b r i) < 0)
    (hgen : z (b s j) ≠ 0 → (y + u • z) (b s j) = 0 →
      ∀ k, (y + u • z) (b s k) = 0 → j = k) :
    (∃ w : K, ∀ k, 0 < (y + w • z) (b s k)) ∧
      ∀ w : K, (∀ k, 0 < (y + w • z) (b s k)) → t < w := by
  have he := (b r).eq_smul_of_dualFacet_subset (b s) hf
  have hj : 0 < z (b s j) := by
    rw [he, map_smul, smul_eq_mul]
    exact mul_pos_of_neg_of_neg hn hi
  have hu := (b s).mem_dualFacet_iff.mp (hf hu)
  obtain ⟨v, _, hv⟩ := exists_pos_forall_pos_add_mul
    (fun k ↦ (y + u • z) (b s k)) (fun k ↦ z (b s k))
  refine ⟨⟨u + v, fun k ↦ ?_⟩, fun w hw ↦ ?_⟩
  · rw [add_smul, ← add_assoc]
    apply hv k
    rcases (hu.2 k).lt_or_eq with hk | hk
    · exact .inl hk
    exact .inr ⟨hk.symm, hgen hj.ne' hu.1 k hk.symm ▸ hj⟩
  have htj : (y + t • z) (b s j) ≤ 0 := by
    rw [he, map_smul, smul_eq_mul]
    exact mul_nonpos_of_nonpos_of_nonneg hn.le ht
  by_contra! h
  exact htj.not_gt ((hw j).trans_le
    (add_le_add_right (mul_le_mul_of_nonneg_right h hj.le) _))

variable [Finite P]

include hadj in
/-- **Coverage from a starting chamber.** Given a chamber `p`, we can reach one
containing `z` by crossing only facets on whose normals `z` is negative.
The interiors need not be disjoint. -/
theorem exists_reflTransGen_of_dualFacet_subset (p : P) (z : Dual K M) :
    ∃ q, ReflTransGen (fun r s ↦ ∃ i, cross r i = s ∧ z (b r i) < 0) p q ∧
      ∀ j, 0 ≤ z (b q j) := by
  have : ∀ r, Finite (ι r) := finite_of_dualFacet_subset b cross hadj
  obtain ⟨y, hy, hgen⟩ := exists_dual_pos_and_eq_of_add_smul_eq_zero b p z
  let R := fun r s ↦ ∃ i, cross r i = s ∧ z (b r i) < 0
  let A := {r // ReflTransGen R p r ∧ ∃ t : K, ∀ i, 0 < (y + t • z) (b r i)}
  have : Nonempty A := ⟨⟨p, .refl, 0, by simpa⟩⟩
  -- Take one interior time per reachable chamber met by the ray. For the
  -- last of these times, a further exit would force a strictly later choice.
  choose t ht using fun r : A ↦ r.property.2
  obtain ⟨r, hr⟩ := Finite.exists_max t
  refine ⟨r.val, r.property.1, ?_⟩
  by_contra! hz
  -- At the exit all coordinates are nonnegative, with a zero of negative slope.
  let := Fintype.ofFinite (ι r.val)
  obtain ⟨v, hv, h⟩ := univ.exists_pos_forall_nonneg_add_mul_iff
    (fun i ↦ (y + t r • z) (b r.val i)) (fun i ↦ z (b r.val i))
    (fun i _ ↦ ht r i) (by simpa)
  have hle := (h v hv.le).1.mpr le_rfl
  have hlt := mt (h v hv.le).2.mp (lt_irrefl v)
  simp only [mem_univ, forall_const] at hle hlt
  obtain ⟨i, hzero⟩ := not_forall.mp hlt
  have hfacet : y + (t r + v) • z ∈ (b r.val).dualFacet i := by
    rw [add_smul, ← add_assoc, mem_dualFacet_iff]
    exact ⟨le_antisymm (not_lt.mp hzero) (hle i), hle⟩
  have hi : z (b r.val i) < 0 := lt_of_not_ge fun hzi ↦
    hzero (add_pos_of_pos_of_nonneg (ht r i) (mul_nonneg hv.le hzi))
  obtain ⟨j, hf, hn⟩ := hadj r.val i
  obtain ⟨hs, hlater⟩ := exists_later_chamber b hf hn (ht r i).le hfacet hi
    (fun hj hu k ↦ hgen _ j k _ hj hu)
  let s : A := ⟨cross r.val i, r.property.1.tail ⟨i, rfl, hi⟩, hs⟩
  exact (hlater (t s) (ht s)).not_ge (hr s)

include hadj in
/-- **Galleries through a common face.** Suppose the open chamber of `q` is disjoint
from the other open chambers. If the closed chambers of `p` and `q` contain `D`, one
can pass from `p` to `q` across facets containing all of `D`. In particular we may take
`D` to be the full intersection of the two chambers. -/
theorem reflTransGen_of_dualFacet_subset (D : Set (Dual K M)) {p q : P}
    (hdisj : ∀ r (x : Dual K M), (∀ i, 0 < x (b r i)) → (∀ i, 0 < x (b q i)) → r = q)
    (hp : ∀ φ ∈ D, ∀ i, 0 ≤ φ (b p i)) (hq : ∀ φ ∈ D, ∀ i, 0 ≤ φ (b q i)) :
    ReflTransGen (fun r s ↦ ∃ i, cross r i = s ∧ D ⊆ (b r).dualFacet i) p q := by
  have : ∀ r, Finite (ι r) := finite_of_dualFacet_subset b cross hadj
  obtain ⟨z, hz, hzero⟩ := exists_dual_pos_and_forall_eq_zero_of_neg b D q hq
  obtain ⟨r, hpath, hr⟩ := exists_reflTransGen_of_dualFacet_subset b cross hadj p z
  -- The endpoint contains z. Perturb z into its interior, staying inside q.
  let y := (b r).constr K (fun _ ↦ (1 : K))
  obtain ⟨c, hc, hc'⟩ := exists_pos_forall_pos_add_mul (z ∘ b q) (y ∘ b q)
  have he : r = q := hdisj r (z + c • y)
    (fun i ↦ add_pos_of_nonneg_of_pos (hr i) (mul_pos hc (by simp [y])))
    (fun i ↦ hc' i (.inl (hz i)))
  suffices ReflTransGen (fun a s ↦ ∃ i, cross a i = s ∧ D ⊆ (b a).dualFacet i) p r ∧
      ∀ φ ∈ D, ∀ i, 0 ≤ φ (b r i) from he ▸ this.1
  clear he hc' y hr
  induction hpath with
  | refl => exact ⟨.refl, hp⟩
  | @tail a s _ h ih =>
    obtain ⟨i, rfl, hi⟩ := h
    have hsub : D ⊆ (b a).dualFacet i := fun φ hφ ↦
      (b a).mem_dualFacet_iff.mpr
        ⟨hzero a i (fun ψ hψ ↦ ih.2 ψ hψ i) hi φ hφ, ih.2 φ hφ⟩
    obtain ⟨j, hf, _⟩ := hadj a i
    refine ⟨ih.1.tail ⟨i, rfl, hsub⟩, fun φ hφ ↦ ?_⟩
    exact ((b (cross a i)).mem_dualFacet_iff.mp (hf (hsub hφ))).2

end TauCeti
