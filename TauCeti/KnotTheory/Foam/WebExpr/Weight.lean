/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.KnotTheory.Foam.WebExpr.Closure
public import Mathlib.Algebra.Group.Even
import Mathlib.Tactic.Ring

/-!
# Quadratic web weights and integral closure shifts

The weight of a strand of label `a` at evaluation rank `N` is `a(N-a)`, computed
in integers even for labels above the rank. A trivalent vertex with small labels
`a,b` contributes the correction `(a+b)(N-a-b)+ab`. The weight of an expression
sums strand contributions and subtracts vertex corrections. Stacking subtracts
the weight of the common boundary: its two incident segments become one, or
close to a vertex-free circle, which contributes no interval edge.

Twice this local weight is the sum of the unsigned quadratic weights of the two
boundaries. Consequently parallel expressions have equal weights, and their
half-sum is an integer with explicit stacking and tensor formulas. These are
calculations on raw expression trees; no foam evaluation or incidence
interpretation is assumed.

The edge and vertex formulas and the closure-shift convention follow
L. J. Goertz, L. Marino and P. Wedrich, *Monoidal 2-categories from foam evaluation*,
arXiv:2602.11120v1, Example 4.33.
-/

public section

namespace TauCeti

namespace WebBoundary

/-- Unsigned quadratic boundary weight. Strand directions do not affect this weight,
and labels are not bounded by the evaluation rank. -/
def quantumWeight (N : ℕ) (s : WebBoundary ℕ) : ℤ :=
  (s.map fun x ↦ (x.1 : ℤ) * ((N : ℤ) - x.1)).sum

@[simp] theorem quantumWeight_nil (N : ℕ) : quantumWeight N [] = 0 := (rfl)

@[simp] theorem quantumWeight_cons (N a : ℕ) (b : Bool) (s : WebBoundary ℕ) :
    quantumWeight N ((a, b) :: s) = (a : ℤ) * ((N : ℤ) - a) + quantumWeight N s :=
  (rfl)

@[simp] theorem quantumWeight_append (N : ℕ) (s t : WebBoundary ℕ) :
    quantumWeight N (s ++ t) = quantumWeight N s + quantumWeight N t := by
  simp [quantumWeight]

/-- Reversing order and all directions preserves the unsigned boundary weight. -/
@[simp] theorem quantumWeight_invRev (N : ℕ) (s : WebBoundary ℕ) :
    quantumWeight N (FreeGroup.invRev s) = quantumWeight N s := by
  induction s with
  | nil => simp
  | cons x s ih =>
    rcases x with ⟨a, b⟩
    rw [FreeGroup.invRev_cons, quantumWeight_append, ih]
    simp [FreeGroup.invRev, add_comm]

end WebBoundary

namespace WebExpr

open WebBoundary

/-- The quadratic edge-minus-vertex weight of a natural-labelled expression.
Stacking removes one common-boundary contribution. Vertex-free circles have weight zero.
All subtractions are in integers, including those for labels larger than `N`. -/
def quantumWeight (N : ℕ) : {s t : WebBoundary ℕ} → WebExpr ℕ s t → ℤ
  | _, _, .id s => s.quantumWeight N
  | _, _, .cup a _ | _, _, .cap a _ => (a : ℤ) * ((N : ℤ) - a)
  | _, _, .merge (a := a) (b := b) (c := c) _
  | _, _, .split (a := a) (b := b) (c := c) _ =>
    (a : ℤ) * ((N : ℤ) - a) + (b : ℤ) * ((N : ℤ) - b) +
      (c : ℤ) * ((N : ℤ) - c) -
      (((a : ℤ) + b) * ((N : ℤ) - a - b) + (a : ℤ) * b)
  | _, _, .comp (t := t) f g => f.quantumWeight N + g.quantumWeight N - t.quantumWeight N
  | _, _, .tensor f g => f.quantumWeight N + g.quantumWeight N

variable (N : ℕ) {s t r : WebBoundary ℕ}

@[simp] theorem quantumWeight_id (s : WebBoundary ℕ) :
    (id s : WebExpr ℕ s s).quantumWeight N = s.quantumWeight N := (rfl)

@[simp] theorem quantumWeight_cup (a : ℕ) (b : Bool) :
    (cup a b).quantumWeight N = (a : ℤ) * ((N : ℤ) - a) := (rfl)

@[simp] theorem quantumWeight_cap (a : ℕ) (b : Bool) :
    (cap a b).quantumWeight N = (a : ℤ) * ((N : ℤ) - a) := (rfl)

/-- A merge has weight `a(N-a)+b(N-b)-ab`. -/
@[simp] theorem quantumWeight_merge {a b c : ℕ} (h : a + b = c) :
    (merge h).quantumWeight N =
      (a : ℤ) * ((N : ℤ) - a) + (b : ℤ) * ((N : ℤ) - b) - (a : ℤ) * b := by
  subst c
  simp only [quantumWeight, Nat.cast_add]
  ring

/-- A split has the same local weight as a merge. -/
@[simp] theorem quantumWeight_split {a b c : ℕ} (h : a + b = c) :
    (split h).quantumWeight N =
      (a : ℤ) * ((N : ℤ) - a) + (b : ℤ) * ((N : ℤ) - b) - (a : ℤ) * b := by
  subst c
  simp only [quantumWeight, Nat.cast_add]
  ring

@[simp] theorem quantumWeight_comp (f : WebExpr ℕ s t) (g : WebExpr ℕ t r) :
    (comp f g).quantumWeight N =
      f.quantumWeight N + g.quantumWeight N - t.quantumWeight N := (rfl)

@[simp] theorem quantumWeight_tensor {s' t'} (f : WebExpr ℕ s t) (g : WebExpr ℕ s' t') :
    (tensor f g).quantumWeight N = f.quantumWeight N + g.quantumWeight N := (rfl)

@[simp] theorem quantumWeight_cast {s' t' : WebBoundary ℕ}
    (hs : s = s') (ht : t = t') (f : WebExpr ℕ s t) :
    (f.cast hs ht).quantumWeight N = f.quantumWeight N := by
  subst hs ht
  simp only [cast_rfl]

/-- The local edge-minus-vertex formula is half the total boundary weight.
In particular the boundary sum is even, without any rank bound on labels. -/
theorem two_mul_quantumWeight (f : WebExpr ℕ s t) :
    2 * f.quantumWeight N = s.quantumWeight N + t.quantumWeight N := by
  induction f with
  | id s => simp; omega
  | cup a b => simp; ring
  | cap a b => simp; ring
  | merge h =>
    subst h
    simp only [quantumWeight_merge, WebBoundary.quantumWeight_cons,
      WebBoundary.quantumWeight_nil, Nat.cast_add]
    ring
  | split h =>
    subst h
    simp only [quantumWeight_split, WebBoundary.quantumWeight_cons,
      WebBoundary.quantumWeight_nil, Nat.cast_add]
    ring
  | comp f g hf hg => simp only [quantumWeight_comp]; omega
  | tensor f g hf hg =>
    simp only [quantumWeight_tensor, WebBoundary.quantumWeight_append]
    omega

/-- Parallel raw expressions have equal quadratic weights. -/
theorem quantumWeight_eq (f g : WebExpr ℕ s t) : f.quantumWeight N = g.quantumWeight N := by
  have := two_mul_quantumWeight N f
  have := two_mul_quantumWeight N g
  omega

/-- Boundary weights of a realizable pair have the same parity. -/
theorem even_boundary_quantumWeight_add (f : WebExpr ℕ s t) :
    Even (s.quantumWeight N + t.quantumWeight N) := by
  exact ⟨f.quantumWeight N, by have := two_mul_quantumWeight N f; omega⟩

/-- Recover the web weight from its ordered boundaries by integer division. -/
theorem quantumWeight_eq_boundary_half (f : WebExpr ℕ s t) :
    f.quantumWeight N = (s.quantumWeight N + t.quantumWeight N) / 2 := by
  have := two_mul_quantumWeight N f
  omega

/-- Height reflection preserves the quadratic weight. -/
@[simp] theorem quantumWeight_flip (f : WebExpr ℕ s t) :
    f.flip.quantumWeight N = f.quantumWeight N := by
  have := two_mul_quantumWeight N f
  have := two_mul_quantumWeight N f.flip
  omega

/-- A closed expression has weight zero; its vertex-free circles contribute no interval edges. -/
@[simp] theorem quantumWeight_closed (f : WebExpr ℕ [] []) : f.quantumWeight N = 0 := by
  have := two_mul_quantumWeight N f
  simp only [WebBoundary.quantumWeight_nil] at this
  omega

/-- Adding straight context strands adds their unsigned boundary weights. -/
@[simp] theorem quantumWeight_inContext (left right : WebBoundary ℕ) (f : WebExpr ℕ s t) :
    (f.inContext left right).quantumWeight N =
      left.quantumWeight N + f.quantumWeight N + right.quantumWeight N := by
  simp [inContext_def]

/-- The nested word cups have the weight of their undoubled boundary word. -/
@[simp] theorem quantumWeight_cupWord (s : WebBoundary ℕ) :
    (cupWord s).quantumWeight N = s.quantumWeight N := by
  have h := two_mul_quantumWeight N (cupWord s)
  simp only [WebBoundary.quantumWeight_nil, WebBoundary.quantumWeight_append,
    WebBoundary.quantumWeight_invRev] at h
  omega

/-- The nested word caps have the same weight as the word cups. -/
@[simp] theorem quantumWeight_capWord (s : WebBoundary ℕ) :
    (capWord s).quantumWeight N = s.quantumWeight N := by
  simp [capWord_def]

/-- The closure-state shift for two parallel expressions, before adjoining formal shifts. -/
def closureShift (f g : WebExpr ℕ s t) : ℤ := (f.quantumWeight N + g.quantumWeight N) / 2

/-- The defining half-sum is integral and equals either expression's quadratic weight. -/
@[simp] theorem closureShift_eq (f g : WebExpr ℕ s t) : closureShift N f g = f.quantumWeight N := by
  rw [closureShift, quantumWeight_eq N g f]
  omega

/-- The shift is independent of the expressions chosen with these boundaries. -/
theorem closureShift_eq_boundary_half (f g : WebExpr ℕ s t) :
    closureShift N f g = (s.quantumWeight N + t.quantumWeight N) / 2 := by
  rw [closureShift_eq, quantumWeight_eq_boundary_half]

/-- Stacking subtracts the common boundary contribution from the closure shift. -/
theorem closureShift_comp (f f' : WebExpr ℕ s t) (g g' : WebExpr ℕ t r) :
    closureShift N (comp f g) (comp f' g') =
      closureShift N f f' + closureShift N g g' - t.quantumWeight N := by simp

/-- Side-by-side placement adds closure shifts, with no sign or additional correction. -/
theorem closureShift_tensor {s' t'} (f f' : WebExpr ℕ s t) (g g' : WebExpr ℕ s' t') :
    closureShift N (tensor f g) (tensor f' g') = closureShift N f f' + closureShift N g g' := by
  simp

end WebExpr
end TauCeti
