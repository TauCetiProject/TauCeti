/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.FenchelMoreau
public import TauCeti.Analysis.Convex.NormalCone

/-!
# Support functions

Let `E` and `F` be real vector spaces paired by a bilinear form `B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ`. The
*support function* of a set `C ⊆ E` is the extended-real function

`σ_C y = ⨆ x ∈ C, B x y`

on `F` (`TauCeti.supportFunction`). It is `⊥` exactly when `C` is empty, and otherwise never `⊥`.
It is the Legendre–Fenchel conjugate of the indicator `ι_C` of `C`
(`TauCeti.fenchelConjugate_constraintIndicator`), so it is convex, and lower semicontinuous
whenever each functional `B x` is continuous; it is subadditive and positively homogeneous; and it
does not see the difference between `C` and its convex hull, nor, when each functional `B · y` is
continuous, its closed convex hull (`TauCeti.supportFunction_closure_convexHull`).

When `E` is locally convex, `B` represents every continuous linear functional on `E` and each
functional `B · y` is continuous, the Fenchel–Moreau theorem identifies the conjugate of `σ_C`
with the indicator of the closed convex hull of `C`
(`TauCeti.fenchelConjugate_flip_supportFunction`). Hence the support function determines the
closed convex hull: a point lies in `closure (convexHull ℝ C)` exactly when `B x y ≤ σ_C y` for
every `y` (`TauCeti.mem_closure_convexHull_iff_forall_le_supportFunction`), and two sets have the
same support function exactly when their closed convex hulls agree
(`TauCeti.supportFunction_eq_supportFunction_iff`). The inner product pairing of a real Hilbert
space satisfies these hypotheses (`TauCeti.fenchelConjugate_supportFunction`,
`TauCeti.mem_closure_convexHull_iff_forall_inner_le_supportFunction`). Under the conventions of
`EReal` both identities hold for empty `C`, where `σ_C = ⊥` and its conjugate is `⊤`.

## Main declarations

* `TauCeti.supportFunction B C`: the support function of `C` for the pairing `B`.
* `TauCeti.fenchelConjugate_constraintIndicator`: `ι_C⋆ = σ_C` for any pairing.
* `TauCeti.supportFunction_add_le` and `TauCeti.supportFunction_smul`: sublinearity.
* `TauCeti.convex_epigraph_supportFunction` and `TauCeti.lowerSemicontinuous_supportFunction`.
* `TauCeti.supportFunction_closure_convexHull`: `σ` of the closed convex hull of `C` is `σ_C`.
* `TauCeti.fenchelConjugate_flip_supportFunction`: for a pairing representing the continuous
  dual, `σ_C⋆` is the indicator of the closed convex hull of `C`;
  `TauCeti.fenchelConjugate_supportFunction` is the Hilbert space case.
* `TauCeti.mem_closure_convexHull_iff_forall_le_supportFunction` and
  `TauCeti.supportFunction_eq_supportFunction_iff`: the support function determines the closed
  convex hull; `TauCeti.mem_closure_convexHull_iff_forall_inner_le_supportFunction` is the
  Hilbert space case of the former.

## References

* H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., CMS Books in Mathematics, Springer 2017, Example 13.3(i), p. 221.
* J. M. Borwein and A. S. Lewis, *Convex Analysis and Nonlinear Optimization*, 2nd ed., CMS Books
  in Mathematics, Springer 2006, Corollary 4.2.3, p. 77.
-/

public section

noncomputable section

open Set
open scoped RealInnerProductSpace

namespace TauCeti

section Pairing

variable {E F : Type*} [AddCommMonoid E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]

/-- The support function `y ↦ ⨆ x ∈ C, B x y` of a set `C ⊆ E` for the pairing `B`. It is `⊥` when
`C` is empty and `⊤` where `B · y` is unbounded above on `C`. -/
def supportFunction (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (C : Set E) (y : F) : EReal :=
  ⨆ x ∈ C, (B x y : EReal)

variable (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) {C D : Set E} {x : E} {y : F} {a : EReal}

/-- The defining formula for the support function. -/
theorem supportFunction_apply (C : Set E) (y : F) :
    supportFunction B C y = ⨆ x ∈ C, (B x y : EReal) := (rfl)

/-- Every point of `C` bounds the support function from below. -/
theorem le_supportFunction (hx : x ∈ C) (y : F) : (B x y : EReal) ≤ supportFunction B C y :=
  le_iSup₂_of_le x hx le_rfl

/-- An upper bound for the support function is an upper bound for the pairing on `C`. -/
theorem supportFunction_le_iff : supportFunction B C y ≤ a ↔ ∀ x ∈ C, (B x y : EReal) ≤ a :=
  iSup₂_le_iff

/-- The support function of the empty set is `⊥`. -/
@[simp]
theorem supportFunction_empty (y : F) : supportFunction B ∅ y = ⊥ := by
  simp [supportFunction_apply]

/-- The support function takes the value `⊥` exactly at empty sets. -/
@[simp]
theorem supportFunction_eq_bot_iff : supportFunction B C y = ⊥ ↔ C = ∅ := by
  simp [supportFunction_apply, eq_empty_iff_forall_notMem]

/-- The support function of a nonempty set is never `⊥`. -/
theorem supportFunction_ne_bot (hC : C.Nonempty) (y : F) : supportFunction B C y ≠ ⊥ := by
  simpa using hC.ne_empty

/-- The support function of a singleton `{x}` is `B x`. -/
@[simp]
theorem supportFunction_singleton (x : E) (y : F) : supportFunction B {x} y = B x y := by
  simp [supportFunction_apply]

/-- The support function of a union is the pointwise maximum. -/
@[simp]
theorem supportFunction_union (C D : Set E) (y : F) :
    supportFunction B (C ∪ D) y = supportFunction B C y ⊔ supportFunction B D y :=
  iSup_union

/-- The support function is monotone in the set. -/
@[gcongr]
theorem supportFunction_mono (h : C ⊆ D) : supportFunction B C ≤ supportFunction B D :=
  fun _ ↦ biSup_mono h

/-- **Indicator–support duality**: the conjugate of the indicator of `C` is the support function
of `C`. -/
@[simp]
theorem fenchelConjugate_constraintIndicator (C : Set E) :
    fenchelConjugate B (constraintIndicator C) = supportFunction B C := by
  funext y
  refine le_antisymm (fenchelConjugate_le B fun x ↦ ?_)
    ((supportFunction_le_iff B).2 fun x hx ↦ ?_)
  · by_cases hx : x ∈ C
    · simpa [hx] using le_supportFunction B hx y
    · simp [hx]
  · simpa [hx] using sub_le_fenchelConjugate B (constraintIndicator C) x y

/-- The support function is subadditive. -/
theorem supportFunction_add_le (C : Set E) (y z : F) :
    supportFunction B C (y + z) ≤ supportFunction B C y + supportFunction B C z :=
  (supportFunction_le_iff B).2 fun x hx ↦ by
    rw [map_add, EReal.coe_add]
    exact add_le_add (le_supportFunction B hx y) (le_supportFunction B hx z)

/-- The support function is positively homogeneous. -/
theorem supportFunction_smul (C : Set E) {t : ℝ} (ht : 0 < t) (y : F) :
    supportFunction B C (t • y) = t * supportFunction B C y := by
  simp only [supportFunction_apply, map_smul, smul_eq_mul, EReal.coe_mul]
  rw [EReal.mul_iSup (EReal.coe_pos.2 ht) (EReal.coe_ne_top t)]
  exact iSup_congr fun x ↦ EReal.mul_iSup (EReal.coe_pos.2 ht) (EReal.coe_ne_top t) _ |>.symm

/-- The real epigraph of a support function is convex. -/
theorem convex_epigraph_supportFunction (C : Set E) :
    Convex ℝ {p : F × ℝ | supportFunction B C p.1 ≤ p.2} := by
  rw [← fenchelConjugate_constraintIndicator]
  exact convex_epigraph_fenchelConjugate B _

/-- A support function is lower semicontinuous for every topology on `F` in which each functional
`B x` is continuous. -/
theorem lowerSemicontinuous_supportFunction [TopologicalSpace F] (hB : ∀ x, Continuous (B x))
    (C : Set E) : LowerSemicontinuous (supportFunction B C) := by
  rw [← fenchelConjugate_constraintIndicator]
  exact lowerSemicontinuous_fenchelConjugate B hB _

/-- The support function of the convex hull of `C` is the support function of `C`. -/
@[simp]
theorem supportFunction_convexHull (C : Set E) :
    supportFunction B (convexHull ℝ C) = supportFunction B C := by
  refine le_antisymm (fun y ↦ (supportFunction_le_iff B).2 fun x hx ↦ ?_)
    (supportFunction_mono B (subset_convexHull ℝ C))
  -- The values `r` with `r ≤ σ_C y` form an interval of `ℝ`, so its preimage under the linear
  -- functional `B · y` is a convex set containing `C`.
  have hI : Convex ℝ {r : ℝ | (r : EReal) ≤ supportFunction B C y} := Set.OrdConnected.convex
    ⟨fun _ _ _ hs _ hr ↦ (EReal.coe_le_coe_iff.2 hr.2).trans hs⟩
  exact convexHull_min (fun x hx ↦ le_supportFunction B hx y) (hI.linear_preimage (B.flip y)) hx

/-- The support function of the closure of `C` is the support function of `C`, when every
functional `B · y` is continuous. -/
theorem supportFunction_closure [TopologicalSpace E] (hB : ∀ y, Continuous fun x ↦ B x y)
    (C : Set E) : supportFunction B (closure C) = supportFunction B C := by
  refine le_antisymm (fun y ↦ (supportFunction_le_iff B).2 fun x hx ↦ ?_)
    (supportFunction_mono B subset_closure)
  exact closure_minimal (fun x hx ↦ le_supportFunction B hx y)
    (isClosed_Iic.preimage (continuous_coe_real_ereal.comp (hB y))) hx

/-- The support function of the closed convex hull of `C` is the support function of `C`, when
every functional `B · y` is continuous. -/
@[simp]
theorem supportFunction_closure_convexHull [TopologicalSpace E]
    (hB : ∀ y, Continuous fun x ↦ B x y) (C : Set E) :
    supportFunction B (closure (convexHull ℝ C)) = supportFunction B C := by
  rw [supportFunction_closure B hB, supportFunction_convexHull]

end Pairing

section DualPairing

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [AddCommGroup F] [Module ℝ F]
  {B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ}

/-- **Support–indicator duality**: for a pairing `B` that represents every continuous linear
functional on the locally convex space `E` and makes every functional `B · y` continuous, the
conjugate of the support function of `C` is the indicator of the closed convex hull of `C`. -/
theorem fenchelConjugate_flip_supportFunction (hB : ∀ ℓ : E →L[ℝ] ℝ, ∃ y, ∀ x, B x y = ℓ x)
    (hBc : ∀ y, Continuous fun x ↦ B x y) (C : Set E) :
    fenchelConjugate B.flip (supportFunction B C) =
      constraintIndicator (closure (convexHull ℝ C)) := by
  rw [← supportFunction_closure_convexHull B hBc, ← fenchelConjugate_constraintIndicator]
  exact fenchelConjugate_flip_fenchelConjugate_eq hB
    (convex_epigraph_constraintIndicator (convex_convexHull ℝ C).closure)
    (lowerSemicontinuous_constraintIndicator isClosed_closure) (constraintIndicator_ne_bot _)

/-- For a pairing `B` that represents every continuous linear functional on the locally convex
space `E` and makes every functional `B · y` continuous, a point lies in the closed convex hull of
`C` exactly when it satisfies every inequality `B x y ≤ σ_C y`. -/
theorem mem_closure_convexHull_iff_forall_le_supportFunction
    (hB : ∀ ℓ : E →L[ℝ] ℝ, ∃ y, ∀ x, B x y = ℓ x) (hBc : ∀ y, Continuous fun x ↦ B x y)
    {C : Set E} {x : E} :
    x ∈ closure (convexHull ℝ C) ↔ ∀ y, (B x y : EReal) ≤ supportFunction B C y := by
  rw [← constraintIndicator_nonpos_iff, ← fenchelConjugate_flip_supportFunction hB hBc,
    fenchelConjugate_le_iff]
  simp only [LinearMap.flip_apply, EReal.sub_nonpos]

/-- For a pairing `B` that represents every continuous linear functional on the locally convex
space `E` and makes every functional `B · y` continuous, two sets have the same support function
exactly when they have the same closed convex hull. -/
theorem supportFunction_eq_supportFunction_iff (hB : ∀ ℓ : E →L[ℝ] ℝ, ∃ y, ∀ x, B x y = ℓ x)
    (hBc : ∀ y, Continuous fun x ↦ B x y) {C D : Set E} :
    supportFunction B C = supportFunction B D ↔
      closure (convexHull ℝ C) = closure (convexHull ℝ D) := by
  refine ⟨fun h ↦ constraintIndicator_injective ?_, fun h ↦ ?_⟩
  · rw [← fenchelConjugate_flip_supportFunction hB hBc, h,
      fenchelConjugate_flip_supportFunction hB hBc]
  · rw [← supportFunction_closure_convexHull B hBc, h, supportFunction_closure_convexHull B hBc]

end DualPairing

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Each functional `x ↦ ⟪x, y⟫` of the inner product pairing is continuous. -/
private theorem continuous_innerₗ_apply (y : H) : Continuous fun x ↦ innerₗ H x y := by
  simpa only [innerₗ_apply_apply, id_eq] using continuous_id.inner continuous_const

variable [CompleteSpace H]

/-- By the Fréchet–Riesz theorem, the inner product pairing represents every continuous linear
functional. -/
private theorem exists_innerₗ_eq (ℓ : H →L[ℝ] ℝ) : ∃ y, ∀ x, innerₗ H x y = ℓ x :=
  ⟨(InnerProductSpace.toDual ℝ H).symm ℓ, fun x ↦ by
    rw [innerₗ_apply_apply, real_inner_comm, InnerProductSpace.toDual_symm_apply]⟩

/-- **Support–indicator duality** on a real Hilbert space: the conjugate of the support function
of `C` is the indicator of the closed convex hull of `C`. -/
@[simp]
theorem fenchelConjugate_supportFunction (C : Set H) :
    fenchelConjugate (innerₗ H) (supportFunction (innerₗ H) C) =
      constraintIndicator (closure (convexHull ℝ C)) := by
  rw [← fenchelConjugate_flip_supportFunction exists_innerₗ_eq continuous_innerₗ_apply,
    flip_innerₗ]

/-- On a real Hilbert space, a point lies in the closed convex hull of `C` exactly when it satisfies
every inequality `⟪x, y⟫ ≤ σ_C y`. -/
theorem mem_closure_convexHull_iff_forall_inner_le_supportFunction {C : Set H} {x : H} :
    x ∈ closure (convexHull ℝ C) ↔ ∀ y, (⟪x, y⟫ : EReal) ≤ supportFunction (innerₗ H) C y := by
  simpa only [innerₗ_apply_apply] using
    mem_closure_convexHull_iff_forall_le_supportFunction exists_innerₗ_eq continuous_innerₗ_apply

end Hilbert

end TauCeti

end

end
