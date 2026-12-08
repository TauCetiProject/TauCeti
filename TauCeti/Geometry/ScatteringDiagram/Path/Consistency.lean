/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Geometry.ScatteringDiagram.Path.Product

/-!
# Consistency of wall transport

Polygonal transport is determined by its endpoints precisely when every admissible
closed path has identity transport. It suffices to check loops at one basepoint
from which every endpoint is reachable. Codimension-one convex polyhedral walls
provide this reachability.
-/

public section

namespace TauCeti.WallComplement

section PathProduct

variable {V ι G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : ι → Set V}
  (product : ∀ ⦃x y : WallComplement W⦄, AdmissiblePLPath x y → G)

/-- A path evaluator is consistent when it depends only on the off-wall endpoints. -/
def IsPathProductConsistent : Prop :=
  ∀ ⦃x y : WallComplement W⦄ (p q : AdmissiblePLPath x y), product p = product q

/-- A consistent evaluator assigns equal products to paths with the same endpoints. -/
theorem isPathProductConsistent_iff :
    IsPathProductConsistent product ↔
      ∀ ⦃x y : WallComplement W⦄ (p q : AdmissiblePLPath x y), product p = product q :=
  (Iff.rfl)

variable [Group G]
  (hnil : ∀ x : WallComplement W, product (Quiver.Path.nil : AdmissiblePLPath x x) = 1)
  (hcomp : ∀ ⦃x y z : WallComplement W⦄ (p : AdmissiblePLPath x y) (q : AdmissiblePLPath y z),
    product (p.comp q) = product q * product p)

include hnil hcomp in
/-- A multiplicative path evaluator is consistent exactly when it is trivial on loops. -/
theorem isPathProductConsistent_iff_loop_eq_one :
    IsPathProductConsistent product ↔
      ∀ (x : WallComplement W) (p : AdmissiblePLPath x x), product p = 1 := by
  refine ⟨fun h x p => (h p .nil).trans (hnil x), fun h x _ p q => ?_⟩
  have hp := h x (p.comp q.reverse)
  have hq := h x (q.comp q.reverse)
  rw [hcomp] at hp hq
  exact mul_left_cancel (hp.trans hq.symm)

include hnil hcomp in
/-- Loops at a single off-wall basepoint suffice if it can reach every endpoint. -/
theorem isPathProductConsistent_iff_loop_eq_one_at_of_reachable
    {b : WallComplement W} (hconn : ∀ x, Nonempty (AdmissiblePLPath b x)) :
    IsPathProductConsistent product ↔ ∀ p : AdmissiblePLPath b b, product p = 1 := by
  rw [isPathProductConsistent_iff_loop_eq_one product hnil hcomp]
  refine ⟨fun h => h b, fun h x p => ?_⟩
  obtain ⟨q⟩ := hconn x
  have hp := h ((q.comp p).comp q.reverse)
  have hq := h (q.comp q.reverse)
  simp only [hcomp] at hp hq
  have heq := mul_left_cancel (hp.trans hq.symm)
  exact mul_right_cancel (heq.trans (one_mul _).symm)

end PathProduct

variable {V ι G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Finite ι]
  [Group G] {W : ι → Set V}
  (ν : ι → V →ₗ[ℝ] ℝ) (label : ι → G)
  (hcomm : ∀ i j, affineSpan ℝ (W i) =
    affineSpan ℝ (W j) → Commute (label i) (label j))

/-- Wall transport is consistent when all admissible paths with the same endpoints
have the same product. -/
def IsConsistent : Prop :=
  IsPathProductConsistent (fun {_ _} p => p.wallPathProduct ν label hcomm)

/-- Consistency is equality of the transport products of paths with common endpoints. -/
theorem isConsistent_iff :
    IsConsistent ν label hcomm ↔
      ∀ ⦃x y : WallComplement W⦄ (p q : AdmissiblePLPath x y),
        p.wallPathProduct ν label hcomm = q.wallPathProduct ν label hcomm :=
  Iff.rfl

variable {ν label hcomm}

/-- Consistent transport gives equal products for paths with common endpoints. -/
theorem IsConsistent.wallPathProduct_eq (h : IsConsistent ν label hcomm)
    {x y : WallComplement W} (p q : AdmissiblePLPath x y) :
    p.wallPathProduct ν label hcomm = q.wallPathProduct ν label hcomm :=
  h p q

/-- A consistent wall transport sends every admissible loop to the identity. -/
theorem IsConsistent.wallPathProduct_eq_one (h : IsConsistent ν label hcomm)
    {x : WallComplement W} (p : AdmissiblePLPath x x) :
    p.wallPathProduct ν label hcomm = 1 :=
  (h.wallPathProduct_eq p .nil).trans (Quiver.Path.wallPathProduct_nil ν label hcomm)

/-- Endpoint independence is equivalent to trivial transport on all closed paths. -/
theorem isConsistent_iff_wallPathProduct_eq_one :
    IsConsistent ν label hcomm ↔
      ∀ (x : WallComplement W) (p : AdmissiblePLPath x x),
        p.wallPathProduct ν label hcomm = 1 :=
  isPathProductConsistent_iff_loop_eq_one _ (fun _ => Quiver.Path.wallPathProduct_nil ν label hcomm)
    (fun {_ _ _} p q => Quiver.Path.wallPathProduct_comp _ _ _ p q)

/-- An off-wall basepoint that reaches every endpoint detects consistency by its loops. -/
theorem isConsistent_iff_wallPathProduct_eq_one_at_of_reachable
    {b : WallComplement W} (hconn : ∀ x, Nonempty (AdmissiblePLPath b x)) :
    IsConsistent ν label hcomm ↔
      ∀ p : AdmissiblePLPath b b, p.wallPathProduct ν label hcomm = 1 :=
  isPathProductConsistent_iff_loop_eq_one_at_of_reachable _
    (fun _ => Quiver.Path.wallPathProduct_nil ν label hcomm)
    (fun {_ _ _} p q => Quiver.Path.wallPathProduct_comp _ _ _ p q) hconn

/-- For convex polyhedral walls of codimension one, consistency can be tested using loops
at any single off-wall basepoint. -/
theorem isConsistent_iff_wallPathProduct_eq_one_at
    (hpoly : ∀ i, IsConvexPolyhedron (W i))
    (hdim : ∀ i, Module.finrank ℝ (affineSpan ℝ (W i)).direction + 1 = Module.finrank ℝ V)
    (b : WallComplement W) :
    IsConsistent ν label hcomm ↔
      ∀ p : AdmissiblePLPath b b, p.wallPathProduct ν label hcomm = 1 :=
  isConsistent_iff_wallPathProduct_eq_one_at_of_reachable fun x => by
    obtain ⟨q, -⟩ := AdmissiblePLPath.exists_length_eq_two hpoly hdim b x
    exact ⟨q⟩

end TauCeti.WallComplement
