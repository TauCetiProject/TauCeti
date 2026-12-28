/-
Copyright (c) 2026 Fei Ren. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fei Ren
-/
module

public import Mathlib.CategoryTheory.Preadditive.Basic

/-!
# The Schur complement of a morphism

Let `j : A ⟶ X`, `u : X ⟶ Y` and `r : Y ⟶ B` be morphisms in a preadditive category such that the
composite `j ≫ u ≫ r : A ⟶ B` is an isomorphism `e`, and suppose that `j` has a cokernel and `r` has
a kernel. Then `X` is the sum of `A` and the cokernel of `j`, and `Y` is the sum of `B` and the
kernel of `r`. The *Schur complement* of `u` is the morphism
`coker j ⟶ ker r` induced by `u - u ≫ r ≫ e⁻¹ ≫ j ≫ u`. It is an isomorphism if and only if `u` is.

The higher Hasse–Witt operations are Schur complements: there `A ⟶ X` is a step of the conjugate
filtration on de Rham cohomology, `Y ⟶ B` is a step between quotients by the Hodge filtration, and
`u` is the canonical map.

## Main definitions

* `CategoryTheory.schurComplement j u r : cokernel j ⟶ kernel r`.

## Main results

* `CategoryTheory.π_schurComplement_ι`: the defining formula, and
  `CategoryTheory.eq_schurComplement_iff`: it determines the Schur complement.
* `CategoryTheory.comp_π_schurComplement_ι`: on a morphism `z : Z ⟶ X` with `z ≫ u ≫ r = 0`, the
  Schur complement is given by `u`.
* `CategoryTheory.isIso_schurComplement_iff`: the Schur complement is an isomorphism if and only if
  `u` is.

## References

* N. M. Katz, *Algebraic solutions of differential equations (`p`-curvature and the Hodge
  filtration)*, Invent. Math. **18** (1972), 1--118, §2.3.4.
-/

public section

open CategoryTheory.Limits

namespace CategoryTheory

variable {C : Type*} [Category* C] [Preadditive C] {A X Y B : C}
  (j : A ⟶ X) (u : X ⟶ Y) (r : Y ⟶ B) [IsIso (j ≫ u ≫ r)] [HasCokernel j] [HasKernel r]

/-- The **Schur complement** of `u : X ⟶ Y` for morphisms `j : A ⟶ X` and `r : Y ⟶ B` such that
`j ≫ u ≫ r` is an isomorphism `e`: the morphism `coker j ⟶ ker r` induced by
`u - u ≫ r ≫ e⁻¹ ≫ j ≫ u`. -/
noncomputable def schurComplement : cokernel j ⟶ kernel r :=
  kernel.lift r (cokernel.desc j (u - u ≫ r ≫ inv (j ≫ u ≫ r) ≫ j ≫ u) (by
    rw [Preadditive.comp_sub, sub_eq_zero]
    simpa only [Category.assoc] using (IsIso.hom_inv_id_assoc (j ≫ u ≫ r) (j ≫ u)).symm)) (by
    ext
    simp)

/-- The Schur complement is induced by `u - u ≫ r ≫ e⁻¹ ≫ j ≫ u`, where `e = j ≫ u ≫ r`. -/
@[reassoc (attr := simp)]
theorem π_schurComplement_ι :
    cokernel.π j ≫ schurComplement j u r ≫ kernel.ι r =
      u - u ≫ r ≫ inv (j ≫ u ≫ r) ≫ j ≫ u := by
  simp [schurComplement]

variable {j u r} in
/-- The Schur complement is the only morphism `coker j ⟶ ker r` that satisfies
`π_schurComplement_ι`. -/
theorem eq_schurComplement_iff {φ : cokernel j ⟶ kernel r} :
    φ = schurComplement j u r ↔
      cokernel.π j ≫ φ ≫ kernel.ι r = u - u ≫ r ≫ inv (j ≫ u ≫ r) ≫ j ≫ u := by
  rw [← π_schurComplement_ι, cancel_epi, cancel_mono]

/-- On a morphism `z : Z ⟶ X` with `z ≫ u ≫ r = 0`, the Schur complement is given by `u`. -/
theorem comp_π_schurComplement_ι {Z : C} (z : Z ⟶ X) (hz : z ≫ u ≫ r = 0) :
    z ≫ cokernel.π j ≫ schurComplement j u r ≫ kernel.ι r = z ≫ u := by
  simp [reassoc_of% hz]

/-- If `u` is an isomorphism, then so is its Schur complement. -/
instance isIso_schurComplement [IsIso u] : IsIso (schurComplement j u r) := by
  refine ⟨kernel.ι r ≫ inv u ≫ cokernel.π j, ?_, ?_⟩
  · ext
    simp [Preadditive.sub_comp]
  · ext
    simp

/-- **The Schur complement is an isomorphism if and only if the morphism is.** -/
theorem isIso_schurComplement_iff : IsIso (schurComplement j u r) ↔ IsIso u := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ inferInstance⟩
  -- The splittings of `X` and `Y` given by the isomorphism `j ≫ u ≫ r`.
  let s : cokernel j ⟶ X := cokernel.desc j (𝟙 X - u ≫ r ≫ inv (j ≫ u ≫ r) ≫ j) (by
    rw [Preadditive.comp_sub, Category.comp_id, sub_eq_zero]
    simpa only [Category.assoc] using (IsIso.hom_inv_id_assoc (j ≫ u ≫ r) j).symm)
  let t : Y ⟶ kernel r := kernel.lift r (𝟙 Y - r ≫ inv (j ≫ u ≫ r) ≫ j ≫ u) (by simp)
  have ht : u ≫ t = cokernel.π j ≫ schurComplement j u r := by
    ext
    simp [t]
  have hs : s ≫ u = schurComplement j u r ≫ kernel.ι r := by
    ext
    simp [s]
  refine ⟨r ≫ inv (j ≫ u ≫ r) ≫ j + t ≫ inv (schurComplement j u r) ≫ s, ?_, ?_⟩
  · simp [reassoc_of% ht, s]
  · simp [hs, t]

end CategoryTheory
