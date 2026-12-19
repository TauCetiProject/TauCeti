/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Basis.NonnegRepr.Facet
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Logic.Relation
import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.AffineSpace.Ordered
import TauCeti.LinearAlgebra.Dual.Lemmas
import TauCeti.LinearAlgebra.Dual.Perturbation

/-!
# Galleries of dual chambers through a common face

Let each of finitely many bases cut out a chamber by the inequalities
`0 ≤ φ (b p i)`. For every facet suppose we can pass to a chamber on the opposite
side having that same facet. We prove two gallery results over a linearly ordered field.

* `TauCeti.exists_reflTransGen_of_dualFacet_eq` reaches a chamber containing
  a prescribed covector by crossing only walls separating it from the current chamber.
  In particular the chambers cover the dual space.
* `TauCeti.reflTransGen_of_dualFacet_eq` connects two chambers through facets
  containing their entire intersection, provided the destination has interior
  disjoint from the other interiors.

The first proof follows a ray avoiding simultaneous crossings, using
`TauCeti.exists_forall_pos_and_forall_notMem` to choose the starting point and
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
  (hadj : ∀ p i, ∃ j, (b p).dualFacet i = (b (cross p i)).dualFacet j ∧
    (b p).repr (b (cross p i) j) i < 0)

include hadj in
/-- Distinct facets lead to distinct neighbours. Indeed, the coordinate detecting a
negative entry across one facet is nonnegative on every normal of a neighbour across
any other facet. -/
theorem injective_of_dualFacet_eq (p : P) : Function.Injective (cross p) := by
  intro i k h
  by_contra hne
  obtain ⟨j, _, hj⟩ := hadj p i
  have hk := hadj p k
  rw [← h] at hk
  obtain ⟨l, hl, _⟩ := hk
  have hmem := (b p).coord_mem_dualFacet hne
  rw [hl, mem_dualFacet_iff] at hmem
  exact hj.not_ge (hmem.2 j)

include hadj in
/-- In a finite family of chambers with an opposite neighbour across every facet,
each chamber has finitely many facets. -/
theorem finite_of_dualFacet_eq [Finite P] (p : P) : Finite (ι p) :=
  Finite.of_injective _ (injective_of_dualFacet_eq b cross hadj p)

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
  (hadj : ∀ p i, ∃ j, (b p).dualFacet i = (b (cross p i)).dualFacet j ∧
    (b p).repr (b (cross p i) j) i < 0)

-- Avoid the linear equations saying that two different coordinates vanish at
-- the same time on the ray. A coordinate parallel to the ray can be ignored.
private theorem exists_generic_start [Finite P] [∀ p, Finite (ι p)] (p : P) (z : Dual K M) :
    ∃ y : Dual K M, (∀ i, 0 < y (b p i)) ∧
      ∀ r (i j : ι r) (t : K), z (b r i) ≠ 0 →
        (y + t • z) (b r i) = 0 → (y + t • z) (b r j) = 0 → i = j := by
  classical
  let J := {u : Σ r, ι r × ι r // u.2.1 ≠ u.2.2 ∧ z (b u.1 u.2.1) ≠ 0}
  let v : J → M := fun ⟨⟨r, i, j⟩, _⟩ ↦ z (b r i) • b r j - z (b r j) • b r i
  let H := fun u ↦ LinearMap.ker (Dual.eval K M (v u))
  let L := fun i ↦ Dual.eval K M (b p i)
  let := Fintype.ofFinite J
  let := Fintype.ofFinite (ι p)
  have hH : ∀ S ∈ univ.image H, S ≠ ⊤ := by
    intro S hS htop
    obtain ⟨⟨⟨r, i, j⟩, hij, hi⟩, _, rfl⟩ := mem_image.mp hS
    have he := LinearMap.congr_fun (LinearMap.ker_eq_top.mp htop) ((b r).coord j)
    exact hi (by simpa [v, coord_apply, hij] using he)
  obtain ⟨y, hy, hgen⟩ := TauCeti.exists_forall_pos_and_forall_notMem
    ((b p).constr K (fun _ ↦ (1 : K))) (univ.image L)
    (by simp [L]) (univ.image H) hH
  refine ⟨y, fun i ↦ hy _ (mem_image_of_mem L (mem_univ i)), ?_⟩
  intro r i j t hzi hi hj
  by_contra hij
  let u : J := ⟨⟨r, i, j⟩, hij, hzi⟩
  apply hgen _ (mem_image_of_mem H (mem_univ u))
  rw [LinearMap.mem_ker, Dual.eval_apply]
  simp only [u, v, map_sub, map_smul, smul_eq_mul, LinearMap.add_apply,
    LinearMap.smul_apply] at hi hj ⊢
  linear_combination z (b r i) * hj - z (b r j) * hi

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
  obtain ⟨v, _, hv⟩ := Dual.exists_pos_forall_pos_add_smul (y + u • z) z (b s)
  refine ⟨⟨u + v, fun k ↦ ?_⟩, fun w hw ↦ ?_⟩
  · rw [add_smul, ← add_assoc]
    apply hv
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
/-- **Directed galleries cover the dual space.** From any chamber we can reach one
containing `z` by successive crossings through facets on whose normals `z` is negative.
The interiors need not be disjoint. -/
theorem exists_reflTransGen_of_dualFacet_eq (p : P) (z : Dual K M) :
    ∃ q, ReflTransGen (fun r s ↦ ∃ i, cross r i = s ∧ z (b r i) < 0) p q ∧
      ∀ j, 0 ≤ z (b q j) := by
  have : ∀ r, Finite (ι r) := finite_of_dualFacet_eq b cross hadj
  obtain ⟨y, hy, hgen⟩ := exists_generic_start b p z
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
  obtain ⟨hs, hlater⟩ := exists_later_chamber b hf.subset hn (ht r i).le hfacet hi
    (fun hj hu k ↦ hgen _ j k _ hj hu)
  let s : A := ⟨cross r.val i, r.property.1.tail ⟨i, rfl, hi⟩, hs⟩
  exact (hlater (t s) (ht s)).not_ge (hr s)

-- Choose a direction strictly inside the target chamber, positive also on every
-- normal which is nonnegative on D but does not vanish there identically.
private theorem exists_direction [∀ p, Finite (ι p)] (D : Set (Dual K M)) (q : P)
    (hq : ∀ φ ∈ D, ∀ i, 0 ≤ φ (b q i)) :
    ∃ z : Dual K M, (∀ i, 0 < z (b q i)) ∧
      ∀ r i, (∀ φ ∈ D, 0 ≤ φ (b r i)) → z (b r i) < 0 → ∀ φ ∈ D, φ (b r i) = 0 := by
  classical
  -- A finite sum of witnesses detects all the required strict inequalities.
  let J := {u : Σ r, ι r // ∃ φ ∈ D, 0 < φ (b u.1 u.2)}
  let := Fintype.ofFinite J
  choose φ hφ hpos using fun u : J ↦ u.property
  let η := ∑ u, φ u
  let y := (b q).constr K (fun _ ↦ (1 : K))
  let v := fun u : Σ r, ι r ↦ b u.1 u.2
  obtain ⟨c, hc, hc'⟩ := Dual.exists_pos_forall_pos_add_smul η y v
  refine ⟨η + c • y, fun i ↦ ?_, fun r i hi hz ψ hψ ↦ ?_⟩
  · refine add_pos_of_nonneg_of_pos ?_ (mul_pos hc (by simp [y]))
    simp only [η, LinearMap.sum_apply]
    exact sum_nonneg fun u _ ↦ hq _ (hφ u) i
  · refine ((hi ψ hψ).eq_or_lt.resolve_right fun hp ↦ ?_).symm
    apply hz.not_gt
    apply hc' ⟨r, i⟩
    left
    simp only [v, η, LinearMap.sum_apply]
    let u : J := ⟨⟨r, i⟩, ψ, hψ, hp⟩
    exact sum_pos' (fun w _ ↦ hi _ (hφ w)) ⟨u, mem_univ _, hpos u⟩

include hadj in
/-- **Galleries through a common face.** Suppose the open chamber of `q` is disjoint
from the other open chambers. If the closed chambers of `p` and `q` contain `D`, one
can pass from `p` to `q` across facets containing all of `D`. In particular we may take
`D` to be the full intersection of the two chambers. -/
theorem reflTransGen_of_dualFacet_eq (D : Set (Dual K M)) {p q : P}
    (hdisj : ∀ r (x : Dual K M), (∀ i, 0 < x (b r i)) → (∀ i, 0 < x (b q i)) → r = q)
    (hp : ∀ φ ∈ D, ∀ i, 0 ≤ φ (b p i)) (hq : ∀ φ ∈ D, ∀ i, 0 ≤ φ (b q i)) :
    ReflTransGen (fun r s ↦ ∃ i, cross r i = s ∧ D ⊆ (b r).dualFacet i) p q := by
  have : ∀ r, Finite (ι r) := finite_of_dualFacet_eq b cross hadj
  obtain ⟨z, hz, hzero⟩ := exists_direction b D q hq
  obtain ⟨r, hpath, hr⟩ := exists_reflTransGen_of_dualFacet_eq b cross hadj p z
  -- The endpoint contains z. Perturb z into its interior, staying inside q.
  let y := (b r).constr K (fun _ ↦ (1 : K))
  obtain ⟨c, hc, hc'⟩ := Dual.exists_pos_forall_pos_add_smul z y (b q)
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
    rw [hf] at hsub
    exact ((b (cross a i)).mem_dualFacet_iff.mp (hsub hφ)).2

end TauCeti
