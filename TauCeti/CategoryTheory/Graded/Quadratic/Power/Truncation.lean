/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Graded.Quadratic.Power.IdealProjection
public import TauCeti.CategoryTheory.Graded.Quadratic.Power.Kernel
public import TauCeti.CategoryTheory.Graded.Quadratic.Restriction.Orthogonal
import TauCeti.LinearAlgebra.Quotient.Basic

/-!
# Truncating homogeneous components of quadratic quotients

Suppose projection maps the relations on each square of retained endpoints onto
the new quadratic relations. In each positive length, projection on the quotient
then kills exactly the classes spanned by paths visiting an omitted vertex.
The inverse on the further quotient includes representatives. Inclusion need not
take relations to relations before killing the excluded classes.

The quotient construction follows the degree-two comparison in
`TauCeti.CategoryTheory.Graded.Quadratic.Truncation`.
For the quadratic dual of a full subquiver the square calculation comes from
`Square.map_proj_orthogonal`. This gives the positive-degree calculation underlying
Mazorchuk–Ovsienko–Stroppel, *Quadratic duals, Koszul dual functors, and
applications*, Lemma 27. The index `n` counts internal vertices, so the degree
is `n + 1`.
-/

public section

open TensorProduct Module

namespace TauCeti.Quadratic.Power

open Square (restrictArrows orthogonal)

noncomputable section

variable {R : Type*} [CommRing R] {ι κ : Type*} (e : κ ↪ ι)

section

variable {V : ι → ι → Type*} [∀ i j, AddCommMonoid (V i j)] [∀ i j, Module R (V i j)]

/-- The semimodule of composable tensors admits subtraction over a ring. -/
instance instAddCommGroup {n : ℕ} {i j : ι} : AddCommGroup (Power R V n i j) :=
  Module.addCommMonoidToAddCommGroup R

variable (L : ∀ i j, Submodule R (Square R V i j))
  (K : ∀ i j, Submodule R (Square R (restrictArrows e V) i j))
  (h : ∀ i j, (L (e i) (e j)).map (Square.proj e V R i j) ≤ K i j)

section

variable (n : ℕ) (i j : κ)

/-- Project a class of paths to the quotient by the projected quadratic relations. -/
def truncate :
    (Power R V n (e i) (e j) ⧸ relations L n (e i) (e j)) →ₗ[R]
      (Power R (restrictArrows e V) n i j ⧸ relations K n i j) :=
  (relations L n (e i) (e j)).mapQ _ (proj e V R n i j)
    (Submodule.map_le_iff_le_comap.mp (map_proj_relations_le e L K h n i j))

@[simp]
theorem truncate_mk (z : Power R V n (e i) (e j)) :
    truncate e L K h n i j (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk (proj e V R n i j z) :=
  Submodule.mapQ_apply _ _ _ _

theorem truncate_surjective : Function.Surjective (truncate e L K h n i j) :=
  (relations L n (e i) (e j)).mapQ_surjective _ _ _ (proj_surjective e V R n i j)

/-- Image of the span of paths through excluded vertices in the quadratic quotient. -/
def excludedClasses :
    Submodule R (Power R V n (e i) (e j) ⧸ relations L n (e i) (e j)) :=
  (excluded e V R n i j).map (relations L n (e i) (e j)).mkQ

/-- The excluded classes admit representatives in the span of omitted paths. -/
theorem mem_excludedClasses_iff (t : Power R V n (e i) (e j) ⧸ relations L n (e i) (e j)) :
    t ∈ excludedClasses e L n i j ↔
      ∃ z ∈ excluded e V R n i j, Submodule.Quotient.mk z = t :=
  Iff.rfl

end

variable (he : ∀ i j, (L (e i) (e j)).map (Square.proj e V R i j) = K i j)
  (n : ℕ) (i j : κ)

/-- After imposing relations, the only classes killed are represented by sums of
paths through omitted vertices. -/
theorem ker_truncate :
    LinearMap.ker (truncate e L K (fun x y => (he x y).le) n i j) = excludedClasses e L n i j := by
  rw [truncate, Submodule.ker_mapQ, ← map_proj_relations e L K he n i j,
    Submodule.comap_map_eq, ker_proj, Submodule.map_sup, Submodule.mkQ_map_self,
    bot_sup_eq, excludedClasses]

/-- Killing excluded classes gives the quadratic quotient for the projected relations. -/
def truncationEquiv :
    ((Power R V n (e i) (e j) ⧸ relations L n (e i) (e j)) ⧸
      excludedClasses e L n i j) ≃ₗ[R]
        (Power R (restrictArrows e V) n i j ⧸ relations K n i j) :=
  (Submodule.quotEquivOfEq _ _ (ker_truncate e L K he n i j).symm).trans
    ((truncate e L K (fun x y => (he x y).le) n i j).quotKerEquivOfSurjective
      (truncate_surjective e L K (fun x y => (he x y).le) n i j))

@[simp]
theorem truncationEquiv_mk (t : Power R V n (e i) (e j) ⧸ relations L n (e i) (e j)) :
    truncationEquiv e L K he n i j (Submodule.Quotient.mk t) =
      truncate e L K (fun x y => (he x y).le) n i j t := by
  rw [truncationEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]

@[simp]
theorem truncationEquiv_symm_mk (z : Power R (restrictArrows e V) n i j) :
    (truncationEquiv e L K he n i j).symm (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk (Submodule.Quotient.mk (incl e V R n i j z)) := by
  rw [LinearEquiv.symm_apply_eq, truncationEquiv_mk, truncate_mk, proj_incl]

end

variable {V : ι → ι → Type*} [∀ i j, AddCommGroup (V i j)] [∀ i j, Module R (V i j)]
  (L : ∀ i j, Submodule R (Square R V i j))
  (hs : ∀ i j, {x | x ∉ Set.range e ∧ Nontrivial (V x (e j) ⊗[R] V (e i) x)}.Finite)
  (hf : ∀ i j, ∀ x ∉ Set.range e, Nontrivial (V x (e j) ⊗[R] V (e i) x) →
    Module.Finite R (V x (e j)) ∧ Projective R (V x (e j)))
  [∀ i j, Projective R ((Square R V (e i) (e j) ⧸ L (e i) (e j)) ⧸
    LinearMap.range ((L (e i) (e j)).mkQ ∘ₗ Square.incl e V R i j))]
  (n : ℕ) (i j : κ)

/-- The quadratic dual of the full subquiver, degree by degree. Restrict the original
relations by inverse image, then take orthogonals with reversed endpoints. Only the
degree-two lifting argument needs finiteness of the contributing omitted blocks,
finite projectivity of their last arrows and projectivity of the cokernels. -/
def dualTruncationEquiv :
    ((Power R (reverseDual R V) n (e j) (e i) ⧸
      relations (V := reverseDual R V) (fun x y => orthogonal (L y x)) n (e j) (e i)) ⧸
        excludedClasses (V := reverseDual R V) e (fun x y => orthogonal (L y x)) n j i) ≃ₗ[R]
      (Power R (reverseDual R (restrictArrows e V)) n j i ⧸
        relations (V := reverseDual R (restrictArrows e V))
          (fun x y => orthogonal ((L (e y) (e x)).comap (Square.incl e V R y x))) n j i) :=
  truncationEquiv (V := reverseDual R V) e (fun x y => orthogonal (L y x))
    (fun x y => orthogonal ((L (e y) (e x)).comap (Square.incl e V R y x)))
    (fun x y => Square.map_proj_orthogonal e y x (hs y x) (hf y x) (L (e y) (e x))) n j i

@[simp]
theorem dualTruncationEquiv_mk (z : Power R (reverseDual R V) n (e j) (e i)) :
    dualTruncationEquiv e L hs hf n i j (Submodule.Quotient.mk (Submodule.Quotient.mk z)) =
      Submodule.Quotient.mk (proj e (reverseDual R V) R n j i z) := by
  rw [dualTruncationEquiv, truncationEquiv_mk, truncate_mk]

@[simp]
theorem dualTruncationEquiv_symm_mk
    (z : Power R (reverseDual R (restrictArrows e V)) n j i) :
    (dualTruncationEquiv e L hs hf n i j).symm (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk (Submodule.Quotient.mk (incl e (reverseDual R V) R n j i z)) := by
  rw [dualTruncationEquiv, truncationEquiv_symm_mk]

end

end TauCeti.Quadratic.Power
