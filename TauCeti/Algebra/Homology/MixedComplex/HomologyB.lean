/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.MixedComplex.Basic
public import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# Connes' operator on the homology of a mixed complex

The operator `B` of a mixed complex `(M, b, B)` anticommutes with `b`, so it induces maps
`HH_i(M) ⟶ HH_{i + 1}(M)` on `b`-homology. They square to zero and are natural in `M`.

As for the operator `B` itself, the maps are defined between any two degrees `i` and `j`, and vanish
unless `j = i + 1`.

## Main definitions

* `TauCeti.MixedComplex.cyclesB`: the map induced by `B` on `b`-cycles.
* `TauCeti.MixedComplex.homologyB`: the map induced by `B` on `b`-homology.

## Main results

* `TauCeti.MixedComplex.homologyB_naturality`: morphisms of mixed complexes commute with Connes'
  operators on homology.
* `TauCeti.MixedComplex.homologyB_homologyB`: Connes' operator on homology squares to zero.
* `TauCeti.MixedComplex.homologyB_moduleCatKerHomologyClass`: for modules, Connes' operator sends
  the class of a cycle `z` to the class of `B z`.

## References

* J.-L. Loday, *Cyclic Homology*, 2nd ed., Springer, 1998, §2.1.
-/

public section

open CategoryTheory Limits

namespace TauCeti.MixedComplex

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] (M : MixedComplex C) {N : MixedComplex C}

/-- `b B = -B b`, for all indices. -/
lemma neg_B_comp_d (i i' j j' : ℤ) (hi : i + 1 = i') (hj : j + 1 = j') :
    (-M.B i' j') ≫ M.complex.d j' j = M.complex.d i' i ≫ M.B i j := by
  by_cases h : i + 1 = j
  · obtain rfl : i' = j := by omega
    have := M.d_B_add_B_d_of_eq (i := i') (j := i) (j' := j') (k := i') (by omega) (by omega) rfl
    rw [Preadditive.neg_comp, eq_comm]
    exact eq_neg_of_add_eq_zero_left this
  · rw [M.shape_B i j h, M.shape_B i' j' (by omega), neg_zero, zero_comp, comp_zero]

/-- The operator `B` as a morphism between the short complexes which compute the homology in the
degrees `i` and `j`, with signs since `B` anticommutes with `b`. -/
private noncomputable def shortComplexB (i j : ℤ) : M.complex.sc i ⟶ M.complex.sc j where
  τ₁ := -M.B _ _
  τ₂ := M.B i j
  τ₃ := -M.B _ _
  comm₁₂ := M.neg_B_comp_d _ _ _ _ (by simp) (by simp)
  comm₂₃ := by
    have h := M.neg_B_comp_d ((ComplexShape.down ℤ).next i) i ((ComplexShape.down ℤ).next j) j
      (by simp) (by simp)
    rw [Preadditive.neg_comp] at h
    exact (neg_eq_iff_eq_neg.1 h).trans (Preadditive.comp_neg _ _).symm

section

variable (i j : ℤ) [M.complex.HasHomology i] [M.complex.HasHomology j] [N.complex.HasHomology i]
  [N.complex.HasHomology j]

/-- The map induced by `B` on the cycles of the underlying `b`-complex. -/
noncomputable def cyclesB : M.complex.cycles i ⟶ M.complex.cycles j :=
  ShortComplex.cyclesMap (M.shortComplexB i j)

/-- `cyclesB` is the restriction of `B`. -/
@[reassoc (attr := simp)]
lemma cyclesB_iCycles :
    M.cyclesB i j ≫ M.complex.iCycles j = M.complex.iCycles i ≫ M.B i j :=
  ShortComplex.cyclesMap_i _

/-- Connes' operator on `b`-homology, `HH_i(M) ⟶ HH_j(M)`, zero unless `j = i + 1`. It sends the
class of a cycle `z` to the class of `B z`: see `TauCeti.MixedComplex.homologyπ_homologyB`. -/
noncomputable def homologyB : M.complex.homology i ⟶ M.complex.homology j :=
  ShortComplex.homologyMap (M.shortComplexB i j)

/-- Connes' operator on homology is induced by `B` on cycles. -/
@[reassoc (attr := simp)]
lemma homologyπ_homologyB :
    M.complex.homologyπ i ≫ M.homologyB i j = M.cyclesB i j ≫ M.complex.homologyπ j :=
  ShortComplex.homologyπ_naturality _

/-- `cyclesB` vanishes where `B` does. -/
lemma cyclesB_eq_zero (h : M.B i j = 0) : M.cyclesB i j = 0 := by
  rw [← cancel_mono (M.complex.iCycles j), cyclesB_iCycles, h, comp_zero, zero_comp]

/-- `homologyB` vanishes where `B` does. -/
lemma homologyB_eq_zero (h : M.B i j = 0) : M.homologyB i j = 0 := by
  rw [← cancel_epi (M.complex.homologyπ i), homologyπ_homologyB, M.cyclesB_eq_zero i j h,
    comp_zero, zero_comp]

/-- `homologyB` vanishes unless `j = i + 1`. -/
lemma shape_homologyB (h : i + 1 ≠ j) : M.homologyB i j = 0 :=
  M.homologyB_eq_zero i j (M.shape_B i j h)

variable {M}

/-- The map induced by `B` on cycles is natural. -/
@[reassoc (attr := simp)]
lemma cyclesB_naturality (f : M ⟶ N) :
    HomologicalComplex.cyclesMap f.hom i ≫ N.cyclesB i j =
      M.cyclesB i j ≫ HomologicalComplex.cyclesMap f.hom j := by
  simp [← cancel_mono (N.complex.iCycles j)]

/-- Connes' operator on homology is natural. -/
@[reassoc (attr := simp)]
lemma homologyB_naturality (f : M ⟶ N) :
    HomologicalComplex.homologyMap f.hom i ≫ N.homologyB i j =
      M.homologyB i j ≫ HomologicalComplex.homologyMap f.hom j := by
  simp [← cancel_epi (M.complex.homologyπ i)]

end

section

variable (i j l : ℤ) [M.complex.HasHomology i] [M.complex.HasHomology j] [M.complex.HasHomology l]

/-- The map induced by `B` on cycles squares to zero. -/
@[reassoc (attr := simp)]
lemma cyclesB_cyclesB : M.cyclesB i j ≫ M.cyclesB j l = 0 := by
  simp [← cancel_mono (M.complex.iCycles l)]

/-- Connes' operator on homology squares to zero. -/
@[reassoc (attr := simp)]
lemma homologyB_homologyB : M.homologyB i j ≫ M.homologyB j l = 0 := by
  simp [← cancel_epi (M.complex.homologyπ i)]

end

section ModuleCat

variable {R : Type*} [Ring R] (M : MixedComplex (ModuleCat.{v} R)) {i j i' j' : ℤ}

/-- `B` sends cycles to cycles. -/
lemma d_B_apply_eq_zero {z : M.complex.X i} (hi : (ComplexShape.down ℤ).next i = i')
    (hz : M.complex.d i i' z = 0) : M.complex.d j j' (M.B i j z) = 0 := by
  subst hi
  obtain ⟨y, rfl⟩ : ∃ y, M.complex.iCycles i y = z :=
    ⟨M.complex.moduleCatCyclesMk z _ rfl hz, M.complex.iCycles_moduleCatCyclesMk _ _ _ _ _⟩
  rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply, ← Category.assoc, ← cyclesB_iCycles,
    Category.assoc, HomologicalComplex.iCycles_d, comp_zero]
  exact LinearMap.zero_apply y

/-- Connes' operator sends the class of an element `z` of the kernel of `b` to the class of `B z`.
-/
lemma homologyB_moduleCatKerHomologyClass (hi : (ComplexShape.down ℤ).next i = i')
    (hj : (ComplexShape.down ℤ).next j = j') (z : LinearMap.ker (M.complex.d i i').hom) :
    M.homologyB i j (M.complex.moduleCatKerHomologyClass hi z) =
      M.complex.moduleCatKerHomologyClass hj ⟨M.B i j z, M.d_B_apply_eq_zero hi z.property⟩ := by
  rw [HomologicalComplex.moduleCatKerHomologyClass_apply,
    HomologicalComplex.moduleCatKerHomologyClass_apply, ← ModuleCat.comp_apply,
    homologyπ_homologyB, ModuleCat.comp_apply]
  congr 1
  refine M.complex.moduleCat_iCycles_injective j ?_
  rw [HomologicalComplex.iCycles_moduleCatCyclesMk, ← ModuleCat.comp_apply, cyclesB_iCycles,
    ModuleCat.comp_apply, HomologicalComplex.iCycles_moduleCatCyclesMk]

end ModuleCat

end TauCeti.MixedComplex
