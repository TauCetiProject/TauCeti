/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.PresentedGroup
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Algebra.Group.Commute.Hom

/-!
# The cyclic double affine braid presentation for GL

We use the cyclic form of the extended double affine braid relations for `GL (n + 1)`
(cf. I. G. Macdonald, *Affine Hecke Algebras and Orthogonal Polynomials*, §§3.4–3.5, 4.7).
The rotation advances the Laurent coordinates, picking up the central translation `Z`
at the last coordinate. There is no relation setting the determinant to one.

`DoubleAffineBraidExtension` keeps an additional central generator `S` in the crossing
relation `Tᵢ Xᵢ Tᵢ = S Xᵢ₊₁`. Setting `S = 1` gives the usual braid presentation.
Keeping it allows the Hecke specialization over rings where the parameter need not
have a square root. Multiplying each crossing by a central element `c` multiplies
`S` by `c²` and leaves `Z` unchanged (`Relations.rescale_of_commute`).
-/

public section

namespace TauCeti

namespace DoubleAffineBraidExtension

/-- Letters of the extended braid presentation with a formal crossing scalar. -/
inductive Letter (n : ℕ)
  /-- A Laurent coordinate. -/
  | X (i : Fin (n + 1))
  /-- A finite crossing. -/
  | T (i : Fin n)
  /-- Cyclic rotation. -/
  | rot
  /-- Central translation at the wrap of the Laurent coordinates. -/
  | Z
  /-- Central factor in the crossing relation. -/
  | S

open Letter

variable {n : ℕ} {G H : Type*} [Monoid G] [Monoid H]

/-- The double affine braid relations with a central factor in the Bernstein relation.
The last crossing rotates to the first in two steps, also when there is only one crossing. -/
structure Relations (f : Letter n → G) : Prop where
  /-- The wrap factor is central on generators. -/
  central_Z : ∀ a, Commute (f Z) (f a)
  /-- The crossing factor is central on generators. -/
  central_S : ∀ a, Commute (f S) (f a)
  /-- The Laurent lattice is abelian. -/
  commute_X : ∀ i j, Commute (f (X i)) (f (X j))
  /-- The adjacent braid relation. -/
  braid : ∀ i j, i.val + 1 = j.val →
    f (T i) * f (T j) * f (T i) = f (T j) * f (T i) * f (T j)
  /-- Disjoint crossings commute. -/
  distant : ∀ i j, i.val + 1 < j.val → Commute (f (T i)) (f (T j))
  /-- Crossing a coordinate on both sides advances it up to the central factor. -/
  cross : ∀ i, f (T i) * f (X i.castSucc) * f (T i) = f S * f (X i.succ)
  /-- A crossing commutes with the other coordinates. -/
  cross_distant : ∀ i j, j ≠ i.castSucc → j ≠ i.succ → Commute (f (T i)) (f (X j))
  /-- Rotation advances a nonfinal coordinate. -/
  cyclic_X : ∀ i : Fin n, f rot * f (X i.castSucc) = f (X i.succ) * f rot
  /-- Rotation of the final coordinate. -/
  wrap_X : f rot * f (X (Fin.last n)) = f Z * f (X 0) * f rot
  /-- Rotation advances a nonfinal crossing. -/
  cyclic_T : ∀ i j, i.val + 1 = j.val → f rot * f (T i) = f (T j) * f rot
  /-- Two rotations take the final crossing to the first. -/
  wrap_T : ∀ i j, i.val + 1 = n → j.val = 0 → f rot ^ 2 * f (T i) = f (T j) * f rot ^ 2

variable {f : Letter n → G}

/-- Double affine braid relations are preserved by monoid homomorphisms. -/
theorem Relations.map (h : Relations f) (φ : G →* H) : Relations (φ ∘ f) where
  central_Z a := (h.central_Z a).map φ
  central_S a := (h.central_S a).map φ
  commute_X i j := (h.commute_X i j).map φ
  braid i j hij := by simpa using congrArg φ (h.braid i j hij)
  distant i j hij := (h.distant i j hij).map φ
  cross i := by simpa using congrArg φ (h.cross i)
  cross_distant i j ha hb := (h.cross_distant i j ha hb).map φ
  cyclic_X i := by simpa using congrArg φ (h.cyclic_X i)
  wrap_X := by simpa using congrArg φ h.wrap_X
  cyclic_T i j hij := by simpa using congrArg φ (h.cyclic_T i j hij)
  wrap_T i j hi hj := by simpa using congrArg φ (h.wrap_T i j hi hj)

/-- Renormalize the crossings by `c` and the crossing parameter by `c²`. -/
def rescale (c : G) (f : Letter n → G) : Letter n → G
  | T i => c * f (T i)
  | S => c ^ 2 * f S
  | a => f a

section

variable (c : G) (f : Letter n → G)

@[simp] theorem rescale_X (i : Fin (n + 1)) : rescale c f (X i) = f (X i) := (rfl)

@[simp] theorem rescale_T (i : Fin n) : rescale c f (T i) = c * f (T i) := (rfl)

@[simp] theorem rescale_rot : rescale c f rot = f rot := (rfl)

@[simp] theorem rescale_Z : rescale c f Z = f Z := (rfl)

@[simp] theorem rescale_S : rescale c f S = c ^ 2 * f S := (rfl)

end

/-- Central rescaling preserves the full braid presentation. -/
theorem Relations.rescale_of_commute (h : Relations f) (c : G) (hc : ∀ a, Commute c (f a)) :
    Relations (rescale c f) := by
  have central (a b : Letter n) (hab : Commute (f a) (f b)) :
      Commute (f a) (rescale c f b) := by
    cases b
    case T => exact (hc a).symm.mul_right hab
    case S => exact ((hc a).symm.pow_right 2).mul_right hab
    all_goals exact hab
  have triple (i j : Fin n) :
      c * f (T i) * (c * f (T j)) * (c * f (T i)) =
        c ^ 3 * (f (T i) * f (T j) * f (T i)) := by
    rw [(hc _).symm.mul_mul_mul_comm, ((hc _).mul_right (hc _)).symm.mul_mul_mul_comm]
    simp only [pow_succ, pow_zero, one_mul]
  refine {
    central_Z := fun a ↦ central Z a (h.central_Z a)
    central_S := ?_
    commute_X := h.commute_X
    braid := ?_
    distant := ?_
    cross := ?_
    cross_distant := fun i j ha hb ↦ (hc _).mul_left (h.cross_distant i j ha hb)
    cyclic_X := h.cyclic_X
    wrap_X := h.wrap_X
    cyclic_T := ?_
    wrap_T := ?_ }
  · intro a
    have ha : Commute c (rescale c f a) := by
      cases a
      case T => exact (Commute.refl c).mul_right (hc _)
      case S => exact (Commute.self_pow c 2).mul_right (hc _)
      all_goals exact hc _
    exact (ha.pow_left 2).mul_left (central S a (h.central_S a))
  · intro i j hij
    simp only [rescale, triple, h.braid i j hij]
  · intro i j hij
    exact ((Commute.refl c).mul_right (hc _)).mul_left
      ((hc _).symm.mul_right (h.distant i j hij))
  · intro i
    simp only [rescale, mul_assoc, (hc _).symm.left_comm, pow_two]
    rw [← mul_assoc (f (T i)), h.cross]
  · intro i j hij
    simp only [rescale, (hc rot).symm.left_comm, h.cyclic_T i j hij, mul_assoc]
  · intro i j hi hj
    simp only [rescale, ((hc rot).pow_right 2).symm.left_comm, h.wrap_T i j hi hj, mul_assoc]

open FreeGroup (of)

private inductive Rel (n : ℕ) : FreeGroup (Letter n) → FreeGroup (Letter n) → Prop
  | central_Z (a) : Rel n (of Z * of a) (of a * of Z)
  | central_S (a) : Rel n (of S * of a) (of a * of S)
  | commute_X (i j) : Rel n (of (X i) * of (X j)) (of (X j) * of (X i))
  | braid (i j : Fin n) (h : i.val + 1 = j.val) :
      Rel n (of (T i) * of (T j) * of (T i)) (of (T j) * of (T i) * of (T j))
  | distant (i j : Fin n) (h : i.val + 1 < j.val) :
      Rel n (of (T i) * of (T j)) (of (T j) * of (T i))
  | cross (i : Fin n) : Rel n (of (T i) * of (X i.castSucc) * of (T i)) (of S * of (X i.succ))
  | cross_distant (i : Fin n) (j) (ha : j ≠ i.castSucc) (hb : j ≠ i.succ) :
      Rel n (of (T i) * of (X j)) (of (X j) * of (T i))
  | cyclic_X (i : Fin n) : Rel n (of rot * of (X i.castSucc)) (of (X i.succ) * of rot)
  | wrap_X : Rel n (of rot * of (X (Fin.last n))) (of Z * of (X 0) * of rot)
  | cyclic_T (i j : Fin n) (h : i.val + 1 = j.val) :
      Rel n (of rot * of (T i)) (of (T j) * of rot)
  | wrap_T (i j : Fin n) (hi : i.val + 1 = n) (hj : j.val = 0) :
      Rel n (of rot ^ 2 * of (T i)) (of (T j) * of rot ^ 2)

private def relators (n : ℕ) : Set (FreeGroup (Letter n)) :=
  {r | ∃ x y, Rel n x y ∧ r = x * y⁻¹}

end DoubleAffineBraidExtension

/-- The extended double affine braid presentation on `n + 1` strands with an extra central
crossing parameter. Use `DoubleAffineBraidExtension.lift` to define maps out of this group. -/
def DoubleAffineBraidExtension (n : ℕ) : Type :=
  PresentedGroup (DoubleAffineBraidExtension.relators n)

namespace DoubleAffineBraidExtension

@[no_expose] instance (n : ℕ) : Group (DoubleAffineBraidExtension n) :=
  inferInstanceAs (Group (PresentedGroup (relators n)))

open Letter

variable {n : ℕ} {G : Type*} [Group G]

/-- The generator represented by a letter. -/
def gen (a : Letter n) : DoubleAffineBraidExtension n :=
  PresentedGroup.of (rels := relators n) a

private def project (n : ℕ) : FreeGroup (Letter n) →* DoubleAffineBraidExtension n :=
  PresentedGroup.mk (relators n)

private theorem project_of (a : Letter n) : project n (FreeGroup.of a) = gen a := (rfl)

private theorem mk_rel {x y} (h : Rel n x y) : project n x = project n y :=
  PresentedGroup.mk_eq_mk_of_mul_inv_mem ⟨x, y, h, rfl⟩

/-- The canonical generators satisfy the double affine braid relations. -/
theorem relations (n : ℕ) : Relations (gen (n := n)) where
  central_Z a := by
    simpa only [commute_iff_eq, map_mul, project_of] using mk_rel (.central_Z a)
  central_S a := by
    simpa only [commute_iff_eq, map_mul, project_of] using mk_rel (.central_S a)
  commute_X i j := by
    simpa only [commute_iff_eq, map_mul, project_of] using mk_rel (.commute_X i j)
  braid i j h := by simpa only [map_mul, project_of] using mk_rel (.braid i j h)
  distant i j h := by
    simpa only [commute_iff_eq, map_mul, project_of] using mk_rel (.distant i j h)
  cross i := by simpa only [map_mul, project_of] using mk_rel (.cross i)
  cross_distant i j ha hb := by
    simpa only [commute_iff_eq, map_mul, project_of] using mk_rel (.cross_distant i j ha hb)
  cyclic_X i := by simpa only [map_mul, project_of] using mk_rel (.cyclic_X i)
  wrap_X := by simpa only [map_mul, project_of] using mk_rel (n := n) .wrap_X
  cyclic_T i j h := by simpa only [map_mul, project_of] using mk_rel (.cyclic_T i j h)
  wrap_T i j hi hj := by
    simpa only [map_mul, map_pow, project_of] using mk_rel (.wrap_T i j hi hj)

/-- The letters generate the whole group, including the two central directions. -/
@[simp]
theorem closure_range_gen (n : ℕ) :
    Subgroup.closure (Set.range (gen (n := n))) = ⊤ :=
  PresentedGroup.closure_range_of (relators n)

private theorem commute_of_commute_gen {x : DoubleAffineBraidExtension n}
    (hx : ∀ a, Commute x (gen a)) (b : DoubleAffineBraidExtension n) : Commute x b := by
  have h : Subgroup.closure (Set.range (gen (n := n))) ≤ Subgroup.centralizer {x} :=
    Subgroup.closure_le _ |>.mpr <| Set.range_subset_iff.mpr fun a ↦
      Subgroup.mem_centralizer_singleton_iff.mpr (hx a).symm
  rw [closure_range_gen] at h
  exact (Subgroup.mem_centralizer_singleton_iff.mp (h (Subgroup.mem_top b))).symm

/-- The wrap factor commutes with every braid. -/
theorem commute_Z (b : DoubleAffineBraidExtension n) : Commute (gen Z) b :=
  commute_of_commute_gen (relations n).central_Z b

/-- The crossing factor commutes with every braid. -/
theorem commute_S (b : DoubleAffineBraidExtension n) : Commute (gen S) b :=
  commute_of_commute_gen (relations n).central_S b

/-- A homomorphism is determined by the generator images, even for monoid targets. -/
@[ext]
theorem hom_ext {M : Type*} [Monoid M] {φ ψ : DoubleAffineBraidExtension n →* M}
    (h : ∀ a, φ (gen a) = ψ (gen a)) : φ = ψ :=
  MonoidHom.eq_of_eqOn_dense (closure_range_gen n) <| by
    rintro _ ⟨a, rfl⟩
    exact h a

variable {f : Letter n → G} (h : Relations f)

private theorem eval_rel (r : FreeGroup (Letter n)) (hr : r ∈ relators n)
    (hf : Relations f) : FreeGroup.lift f r = 1 := by
  obtain ⟨x, y, hxy, rfl⟩ := hr
  rw [map_mul, map_inv, mul_inv_eq_one]
  cases hxy <;> simp only [map_mul, map_pow, FreeGroup.lift_apply_of]
  case central_Z a => exact hf.central_Z a
  case central_S a => exact hf.central_S a
  case commute_X i j => exact hf.commute_X i j
  case braid i j hij => exact hf.braid i j hij
  case distant i j hij => exact hf.distant i j hij
  case cross i => exact hf.cross i
  case cross_distant i j ha hb => exact hf.cross_distant i j ha hb
  case cyclic_X i => exact hf.cyclic_X i
  case wrap_X => exact hf.wrap_X
  case cyclic_T i j hij => exact hf.cyclic_T i j hij
  case wrap_T i j hi hj => exact hf.wrap_T i j hi hj

/-- Extend a family satisfying the braid relations to a group homomorphism. -/
def lift : DoubleAffineBraidExtension n →* G :=
  PresentedGroup.toGroup (rels := relators n) (f := f) (fun r hr ↦ eval_rel r hr h)

/-- The extension realizes the specified generator images. -/
@[simp]
theorem lift_gen (a : Letter n) : lift h (gen a) = f a :=
  PresentedGroup.toGroup.of (rels := relators n) (f := f) (fun r hr ↦ eval_rel r hr h)

end DoubleAffineBraidExtension

end TauCeti
