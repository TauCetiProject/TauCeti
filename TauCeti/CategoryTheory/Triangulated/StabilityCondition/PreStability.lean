/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.CategoryTheory.GrothendieckGroup.Triangulated.Basic
public import TauCeti.CategoryTheory.Triangulated.Slicing.Uniqueness
import TauCeti.CategoryTheory.Triangulated.Slicing.GrothendieckGroup

/-!
# Pre-stability conditions and the mass

Let `C` be an essentially small pretriangulated category and `v : K₀(C) →+ Λ` an additive map from
its triangulated Grothendieck group `TauCeti.TriangulatedK0 C`, the class map. A
*pre-stability condition* with respect to `v` (Bridgeland, Definition 5.1; Bayer, Definition 2.2)
is a slicing `P` of `C` together with a central charge `Z : Λ →+ ℂ` such that every nonzero object
`E` of a slice `P φ` has its central charge `Z(v[E])` on the open ray through `exp (iπφ)`. The
nonzero objects of the slices are the semistable objects of the pre-stability condition.

The *mass* of an object `E` is `|Z(v[A₀])| + ⋯ + |Z(v[Aₙ₋₁])|`, summed over the
Harder–Narasimhan factors `Aᵢ` of `E` (Bridgeland, §5). By the uniqueness of Harder–Narasimhan
filtrations it can be computed from any one of them. It bounds `|Z(v[E])|`, with equality for
objects of a slice, it vanishes exactly on the zero objects, and it is invariant under isomorphisms
and shifts. Bridgeland's generalized metric on stability conditions compares the masses of each
nonzero object for two stability conditions (Bridgeland, Proposition 8.1).

## Main definitions

* `TauCeti.PreStabilityCondition v`: pre-stability conditions with respect to `v`.
* `TauCeti.PreStabilityCondition.mass`: the mass `σ.mass E` of an object.

## Main results

* `TauCeti.PreStabilityCondition.Z_ne_zero_of_mem`: the central charge of a nonzero object of a
  slice is nonzero.
* `TauCeti.PreStabilityCondition.Z_eq_sum_factor`: `Z(v[E]) = Σᵢ Z(v[Aᵢ])` over the factors of any
  Harder–Narasimhan filtration of `E`; `TauCeti.PreStabilityCondition.Z_shift`: a shift by `n`
  multiplies the central charge by `(-1) ^ n`.
* `TauCeti.PreStabilityCondition.mass_eq_sum_factor`: the mass is the sum of the norms of the
  central charges of the factors of any Harder–Narasimhan filtration of `E`, and
  `TauCeti.PreStabilityCondition.mass_eq_sum_factor_of_iso` of any object isomorphic to `E`.
* `TauCeti.PreStabilityCondition.norm_Z_le_mass`: `|Z(v[E])| ≤ σ.mass E`.
* `TauCeti.PreStabilityCondition.mass_eq_norm_Z_of_mem`: for an object of a slice,
  `σ.mass E = |Z(v[E])|`.
* `TauCeti.PreStabilityCondition.mass_eq_zero_iff`, `TauCeti.PreStabilityCondition.mass_pos_iff`:
  the mass vanishes exactly on the zero objects.
* `TauCeti.PreStabilityCondition.mass_congr`, `TauCeti.PreStabilityCondition.mass_shift`: the mass
  is invariant under isomorphisms and shifts.

## References

* Tom Bridgeland, *Stability conditions on triangulated categories*, Ann. of Math. 166 (2007),
  Definition 5.1, the paragraph after Lemma 5.2, and Proposition 8.1.
* Arend Bayer, *A short proof of the deformation property of Bridgeland stability conditions*,
  Math. Ann. 375 (2019), Definition 2.2.
-/

public section

namespace TauCeti

open CategoryTheory Limits Pretriangulated ZeroObject

universe w

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [EssentiallySmall.{w} C]
  {Λ : Type*} [AddZeroClass Λ]

variable (v : TriangulatedK0.{w} C →+ Λ) in
/-- A pre-stability condition with respect to the class map `v : K₀(C) →+ Λ` (Bridgeland,
Definition 5.1; Bayer, Definition 2.2): a slicing of `C` and a central charge `Z : Λ →+ ℂ` such
that every nonzero object `E` of the slice `P φ` has central charge `Z(v[E]) = m · exp (iπφ)` for
some real `m > 0`. -/
@[ext]
structure PreStabilityCondition where
  /-- The slicing, whose slices `P φ` are the semistable objects of phase `φ` together with the
  zero objects. -/
  slicing : Slicing C
  /-- The central charge. -/
  Z : Λ →+ ℂ
  mem_ray (φ : ℝ) (E : C) (hE : slicing.P φ E) (hE' : ¬ IsZero E) :
    ∃ m : ℝ, 0 < m ∧
      Z (v (TriangulatedK0.of E)) = (m : ℂ) * Complex.exp (((Real.pi * φ : ℝ) : ℂ) * Complex.I)

namespace PreStabilityCondition

variable {v : TriangulatedK0.{w} C →+ Λ} (σ : PreStabilityCondition v) {E E' : C}

/-- The central charge of a nonzero object of a slice of a pre-stability condition is nonzero. -/
theorem Z_ne_zero_of_mem {φ : ℝ} (hE : σ.slicing.P φ E) (hE' : ¬ IsZero E) :
    σ.Z (v (TriangulatedK0.of E)) ≠ 0 := by
  obtain ⟨m, hm, h⟩ := σ.mem_ray φ E hE hE'
  rw [h]
  exact mul_ne_zero (Complex.ofReal_ne_zero.2 hm.ne') (Complex.exp_ne_zero _)

/-- The central charge of `E` is the sum of the central charges of the factors of any
Harder–Narasimhan filtration of `E`, for any family of slices: `Z(v[E]) = Σᵢ Z(v[Aᵢ])`. -/
theorem Z_eq_sum_factor {P : ℝ → ObjectProperty C} (F : HNFiltration P E) :
    σ.Z (v (TriangulatedK0.of E)) = ∑ i, σ.Z (v (TriangulatedK0.of (F.factor i))) := by
  simpa using congrArg (σ.Z.comp v) F.of_eq_sum_factor

/-- The shift by `n` multiplies the central charge by the sign `(-1) ^ n`. -/
theorem Z_shift (E : C) (n : ℤ) :
    σ.Z (v (TriangulatedK0.of (E⟦n⟧))) = (n.negOnePow : ℤ) • σ.Z (v (TriangulatedK0.of E)) := by
  rw [TriangulatedK0.of_shift, ← AddMonoidHom.comp_apply σ.Z v, map_zsmul, AddMonoidHom.comp_apply]

/-- The mass of an object `E` for a pre-stability condition `σ`: the sum of the norms
`|Z(v[Aᵢ])|` of the central charges of the Harder–Narasimhan factors `Aᵢ` of `E`
(Bridgeland, the paragraph after Lemma 5.2). It is `0` for a zero object, which has no factor. -/
noncomputable def mass (E : C) : ℝ :=
  ∑ i, ‖σ.Z (v (TriangulatedK0.of (σ.slicing.hnFactor E i)))‖

/-- The mass is the sum of the norms of the central charges of the Harder–Narasimhan factors
`σ.slicing.hnFactor E i`. -/
lemma mass_def (E : C) :
    σ.mass E = ∑ i, ‖σ.Z (v (TriangulatedK0.of (σ.slicing.hnFactor E i)))‖ :=
  (rfl)

/-- The mass of `E` is the sum of the norms of the central charges of the factors of any
Harder–Narasimhan filtration, for the slicing of `σ`, of an object isomorphic to `E`. -/
theorem mass_eq_sum_factor_of_iso {X : C} (F : HNFiltration σ.slicing.P X) (e : X ≅ E) :
    σ.mass E = ∑ i, ‖σ.Z (v (TriangulatedK0.of (F.factor i)))‖ := by
  have hn := σ.slicing.n_eq_n F (σ.slicing.hnFiltration E) e
  rw [mass_def]
  refine (Fintype.sum_equiv (finCongr hn) _ _ fun i ↦ ?_).symm
  obtain ⟨e'⟩ := σ.slicing.nonempty_iso_factor F (σ.slicing.hnFiltration E) e (i := i)
    (j := finCongr hn i) (by simp)
  rw [TriangulatedK0.of_congr e', Slicing.hnFactor_def]

/-- The mass of `E` is the sum of the norms of the central charges of the factors of any
Harder–Narasimhan filtration of `E` for the slicing of `σ`. -/
theorem mass_eq_sum_factor (F : HNFiltration σ.slicing.P E) :
    σ.mass E = ∑ i, ‖σ.Z (v (TriangulatedK0.of (F.factor i)))‖ :=
  σ.mass_eq_sum_factor_of_iso F (Iso.refl E)

/-- Isomorphic objects have the same mass. -/
theorem mass_congr (e : E ≅ E') : σ.mass E = σ.mass E' :=
  (σ.mass_eq_sum_factor (σ.slicing.hnFiltration E)).trans
    (σ.mass_eq_sum_factor_of_iso (σ.slicing.hnFiltration E) e).symm

/-- The mass is nonnegative. -/
@[simp]
theorem mass_nonneg (E : C) : 0 ≤ σ.mass E := by
  rw [mass_def]
  exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- A zero object has mass `0`. -/
@[simp]
theorem mass_eq_zero_of_isZero (hE : IsZero E) : σ.mass E = 0 := by
  rw [σ.mass_eq_sum_factor (HNFiltration.ofIsZero hE)]
  exact Finset.sum_eq_zero fun i _ ↦ (i.cast (HNFiltration.ofIsZero_n hE)).elim0

/-- The zero object has mass `0`. -/
@[simp]
theorem mass_zero : σ.mass (0 : C) = 0 :=
  σ.mass_eq_zero_of_isZero (isZero_zero C)

/-- The mass is positive exactly on the nonzero objects. -/
@[simp]
theorem mass_pos_iff : 0 < σ.mass E ↔ ¬ IsZero E := by
  refine ⟨fun h hE ↦ h.ne' (σ.mass_eq_zero_of_isZero hE), fun hE ↦ ?_⟩
  have := NeZero.of_pos ((σ.slicing.hnFiltration E).n_pos hE)
  rw [mass_def]
  exact Finset.sum_pos (fun i _ ↦ norm_pos_iff.2 (σ.Z_ne_zero_of_mem (σ.slicing.mem_hnFactor i)
    (σ.slicing.not_isZero_hnFactor i))) Finset.univ_nonempty

/-- **The mass vanishes exactly on the zero objects.** -/
@[simp]
theorem mass_eq_zero_iff : σ.mass E = 0 ↔ IsZero E := by
  rw [← not_iff_not, ← σ.mass_pos_iff, (σ.mass_nonneg E).lt_iff_ne', ne_eq]

/-- **The mass bounds the central charge** (Bridgeland, the paragraph after Lemma 5.2):
`|Z(v[E])| ≤ σ.mass E`. -/
theorem norm_Z_le_mass (E : C) : ‖σ.Z (v (TriangulatedK0.of E))‖ ≤ σ.mass E := by
  rw [σ.Z_eq_sum_factor (σ.slicing.hnFiltration E), σ.mass_eq_sum_factor (σ.slicing.hnFiltration E)]
  exact norm_sum_le _ _

/-- The mass of an object of a slice `σ.slicing.P φ` is the norm of its central charge. -/
theorem mass_eq_norm_Z_of_mem {φ : ℝ} (hE : σ.slicing.P φ E) :
    σ.mass E = ‖σ.Z (v (TriangulatedK0.of E))‖ := by
  by_cases hE' : IsZero E
  · simp [hE']
  · rw [σ.mass_eq_sum_factor (HNFiltration.single hE hE'),
      Fintype.sum_equiv (finCongr (HNFiltration.single_n hE hE')) _
        (fun _ ↦ ‖σ.Z (v (TriangulatedK0.of E))‖) fun i ↦ by
          -- `single` has `n := 1`, so `i : Fin (single hE hE').n` is an index of `Fin 1`, where
          -- `single_factor` is stated
          rw [HNFiltration.single_factor hE hE' i],
      Fin.sum_univ_one]

/-- An object and its shift by any integer have the same mass. -/
@[simp]
theorem mass_shift (E : C) (n : ℤ) : σ.mass (E⟦n⟧) = σ.mass E := by
  have hn := σ.slicing.hnFiltration_n_shift (E := E) n
  rw [mass_def, mass_def]
  refine Fintype.sum_equiv (finCongr hn) _ _ fun i ↦ ?_
  obtain ⟨e⟩ := σ.slicing.nonempty_iso_hnFactor_shift n (i := finCongr hn i) (j := i) (by simp)
  rw [TriangulatedK0.of_congr e, σ.Z_shift, ← Units.smul_def, norm_units_zsmul]

end PreStabilityCondition

end TauCeti
