/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Icc
import TauCeti.Geometry.Manifold.Instances.Icc.Boundary

/-!
# A rectangle in the plane

For `a < b` and `c < d`, the rectangle `[a, b] × [c, d]`, a manifold with corners, sits in the
plane `ℝ × ℝ` through the inclusion `TauCeti.valIccProd`, which is smooth
(`TauCeti.contMDiff_valIccProd`). The nearest point projection `TauCeti.projIccProd` of the plane
onto the rectangle is a left inverse of the inclusion (`TauCeti.projIccProd_valIccProd`) and a
right inverse on the rectangle (`TauCeti.valIccProd_projIccProd`). It is continuous
(`TauCeti.continuous_projIccProd`), smooth on the rectangle (`TauCeti.contMDiffOn_projIccProd`),
and maps every point off the open rectangle to the boundary of the rectangle
(`TauCeti.projIccProd_mem_boundary`).
-/

public section

noncomputable section

open Set
open scoped Manifold ContDiff

namespace TauCeti

variable {a b c d : ℝ}

/-- The inclusion of the rectangle `[a, b] × [c, d]` into the plane. -/
def valIccProd (p : Icc a b × Icc c d) : ℝ × ℝ :=
  ((p.1 : ℝ), (p.2 : ℝ))

/-- The inclusion of the rectangle sends a point to the pair of its coordinates. -/
theorem valIccProd_apply (p : Icc a b × Icc c d) : valIccProd p = ((p.1 : ℝ), (p.2 : ℝ)) :=
  (rfl)

/-- The first coordinate of the inclusion of the rectangle. -/
@[simp]
theorem fst_valIccProd (p : Icc a b × Icc c d) : (valIccProd p).1 = p.1 :=
  (rfl)

/-- The second coordinate of the inclusion of the rectangle. -/
@[simp]
theorem snd_valIccProd (p : Icc a b × Icc c d) : (valIccProd p).2 = p.2 :=
  (rfl)

/-- The inclusion of the rectangle lands in the rectangle `Icc a b ×ˢ Icc c d` of the plane. -/
theorem valIccProd_mem (p : Icc a b × Icc c d) : valIccProd p ∈ Icc a b ×ˢ Icc c d :=
  ⟨p.1.property, p.2.property⟩

variable [Fact (a < b)] [Fact (c < d)]

/-- The nearest point projection of the plane onto the rectangle `[a, b] × [c, d]`. -/
def projIccProd (z : ℝ × ℝ) : Icc a b × Icc c d :=
  (projIcc a b (Fact.out : a < b).le z.1, projIcc c d (Fact.out : c < d).le z.2)

/-- The first coordinate of the nearest point projection onto the rectangle is the nearest point
projection of the first coordinate onto `[a, b]`. -/
@[simp]
theorem fst_projIccProd (z : ℝ × ℝ) :
    (projIccProd (a := a) (b := b) (c := c) (d := d) z).1 = projIcc a b (Fact.out : a < b).le z.1 :=
  (rfl)

/-- The second coordinate of the nearest point projection onto the rectangle is the nearest point
projection of the second coordinate onto `[c, d]`. -/
@[simp]
theorem snd_projIccProd (z : ℝ × ℝ) :
    (projIccProd (a := a) (b := b) (c := c) (d := d) z).2 = projIcc c d (Fact.out : c < d).le z.2 :=
  (rfl)

/-- The nearest point projection is a left inverse of the inclusion of the rectangle. -/
@[simp]
theorem projIccProd_valIccProd (p : Icc a b × Icc c d) : projIccProd (valIccProd p) = p :=
  Prod.ext (projIcc_val (Fact.out : a < b).le _) (projIcc_val (Fact.out : c < d).le _)

/-- On the rectangle, the nearest point projection is a right inverse of the inclusion. -/
theorem valIccProd_projIccProd {z : ℝ × ℝ} (hz : z ∈ Icc a b ×ˢ Icc c d) :
    valIccProd (projIccProd (a := a) (b := b) (c := c) (d := d) z) = z :=
  Prod.ext (congrArg Subtype.val (projIcc_of_mem (Fact.out : a < b).le hz.1))
    (congrArg Subtype.val (projIcc_of_mem (Fact.out : c < d).le hz.2))

/-- The nearest point projection onto the rectangle is continuous. -/
theorem continuous_projIccProd :
    Continuous (projIccProd (a := a) (b := b) (c := c) (d := d)) :=
  (continuous_projIcc.comp continuous_fst).prodMk (continuous_projIcc.comp continuous_snd)

/-- The inclusion of the rectangle into the plane is smooth. -/
theorem contMDiff_valIccProd {n : ℕ∞ω} :
    ContMDiff ((𝓡∂ 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ × ℝ) n
      (valIccProd (a := a) (b := b) (c := c) (d := d)) :=
  (contMDiff_subtypeVal_Icc.comp contMDiff_fst).prodMk_space
    (contMDiff_subtypeVal_Icc.comp contMDiff_snd)

/-- The nearest point projection onto the rectangle is smooth on the rectangle. -/
theorem contMDiffOn_projIccProd {n : ℕ∞ω} :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 1).prod (𝓡∂ 1)) n
      (projIccProd (a := a) (b := b) (c := c) (d := d)) (Icc a b ×ˢ Icc c d) :=
  (contMDiffOn_projIcc.comp (contDiff_fst.contMDiff.contMDiffOn)
      fun (z : ℝ × ℝ) (hz : z ∈ Icc a b ×ˢ Icc c d) ↦ hz.1).prodMk
    (contMDiffOn_projIcc.comp (contDiff_snd.contMDiff.contMDiffOn)
      fun (z : ℝ × ℝ) (hz : z ∈ Icc a b ×ˢ Icc c d) ↦ hz.2)

/-- A point of the plane off the open rectangle projects to the boundary of the rectangle. -/
theorem projIccProd_mem_boundary {z : ℝ × ℝ} (hz : z ∉ Ioo a b ×ˢ Ioo c d) :
    projIccProd z ∈ ((𝓡∂ 1).prod (𝓡∂ 1)).boundary (Icc a b × Icc c d) := by
  rw [mem_boundary_Icc_prod_iff]
  simp only [mem_prod, mem_Ioo, not_and_or, not_lt] at hz
  rcases hz with (h | h) | h | h <;>
    simp [projIcc_of_le_left, projIcc_of_right_le, h]

end TauCeti
