/-
Copyright (c) 2026 Fedor K. Popov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, jcguu95
-/
module

public import TauCeti.Algebra.Lie.Current.CentralExtension
public import TauCeti.Algebra.DirectSum.Internal

/-!
# Natural-degree grading of negative currents

The mode `-n-1` has degree `n+1`. Coefficient extraction identifies the negative-current
Lie algebra with the direct sum of its individual modes over any commutative ring.
The degree-zero Lie piece is zero, and bracketing modes adds their positive natural degrees.

The currents with coefficients in a Lie subalgebra `S` of `L` form a Lie subalgebra
(`TauCeti.CurrentAlgebra.negativeLoopSubalgebra`), and complementary subalgebras of `L` give
complementary subalgebras of negative currents
(`TauCeti.CurrentAlgebra.isCompl_negativeLoopSubalgebra`).

This is the negative-current grading used in Popov's complex affine-vacuum argument in
`VOA/Foundations/AffineLie.lean`, revision faedf8eb9e3fe275d3ac09e645aac694e496e965.
Fedor Popov supplied the formal source; Leonardo Rastelli supplied informal mathematics.
-/

public section
noncomputable section

open scoped LaurentSeries TensorProduct DirectSum
open LieAlgebra LieModule.Cohomology
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.CurrentAlgebra

section Ring

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
variable (Φ : LinearMap.BilinForm R L) (hΦ : Φ.lieInvariant L) (hΦs : Φ.IsSymm)

local notation "N" => negativeLieSubalgebra Φ hΦ hΦs
local notation "c" => twoCocycleOfBilinear R L Φ hΦ hΦs

/-- The range of the natural-indexed negative mode. -/
def negativeModePiece (n : ℕ) : Submodule R N := LinearMap.range (negativeMode Φ hΦ hΦs n)

/-- Membership in an individual negative mode range. -/
theorem mem_negativeModePiece_iff (n : ℕ) (z : N) :
    z ∈ negativeModePiece Φ hΦ hΦs n ↔ ∃ x : L, negativeMode Φ hΦ hΦs n x = z := Iff.rfl

/-- The individual mode ranges form an internal direct sum. -/
theorem isInternal_negativeModePiece : DirectSum.IsInternal (negativeModePiece Φ hΦ hΦs) := by
  apply TauCeti.DirectSum.isInternal_of_lof
    (e := fun n ↦ LinearEquiv.ofInjective (negativeMode Φ hΦ hΦs n)
      (by
        intro x y h
        apply negativeSingle_injective (Φ := Φ) (hΦ := hΦ) (hΦs := hΦs)
          (m := -(n : ℤ) - 1) (by omega)
        simpa only [negativeMode_apply] using h))
    (E := negativeModeEquiv Φ hΦ hΦs)
  intro n x
  rw [negativeModeEquiv_lof]
  exact (LinearEquiv.ofInjective_apply _ x).symm

/-- The natural degree-zero component is zero; degree `n+1` is mode `-n-1`. -/
def negativeDegreePiece : ℕ → Submodule R N
  | 0 => ⊥
  | n + 1 => negativeModePiece Φ hΦ hΦs n

/-- The negative-current degree-zero piece is zero. -/
@[simp]
theorem negativeDegreePiece_zero : negativeDegreePiece Φ hΦ hΦs 0 = ⊥ := (rfl)

/-- Positive degree is the corresponding negative-current mode range. -/
@[simp]
theorem negativeDegreePiece_succ (n : ℕ) :
    negativeDegreePiece Φ hΦ hΦs (n + 1) = negativeModePiece Φ hΦ hΦs n := (rfl)

/-- Negative currents have an internal natural degree decomposition, with zero piece zero. -/
theorem isInternal_negativeDegreePiece : DirectSum.IsInternal (negativeDegreePiece Φ hΦ hΦs) :=
  (isInternal_negativeModePiece Φ hΦ hΦs).nat_cons_bot

/-- Bracketing creation modes adds their positive natural degrees. -/
@[simp]
theorem lie_negativeMode_negativeMode (i j : ℕ) (x y : L) :
    ⁅negativeMode Φ hΦ hΦs i x, negativeMode Φ hΦ hΦs j y⁆ =
      negativeMode Φ hΦ hΦs (i + j + 1) ⁅x, y⁆ := by
  have hi := single_tmul_mem_truncSubmodule R L (by omega : -(i : ℤ) - 1 < 0) 1 x
  have hj := single_tmul_mem_truncSubmodule R L (by omega : -(j : ℤ) - 1 < 0) 1 y
  have hz := residuePairing_eq_zero_of_mem_truncSubmodule R L Φ hi hj (by omega)
  have hexp : -(i : ℤ) - 1 + (-(j : ℤ) - 1) = -((i + j + 1 : ℕ) : ℤ) - 1 := by
    push_cast
    ring
  apply Subtype.ext
  simp only [LieSubalgebra.coe_bracket, negativeMode_apply, coe_negativeSingle_apply]
  simp [bracket_ofTwoCocycle, twoCochainOfBilinear_apply_apply, hz,
    LieAlgebra.ExtendScalars.bracket_tmul, HahnSeries.single_mul_single, hexp]

variable {Φ hΦ hΦs} in
/-- **Induction on the modes of a negative current.** An additive property of the modes `x₋ₙ₋₁` with
`x` in a submodule `S` holds for every negative current with coefficients in `S`. -/
theorem negativeMode_induction {S : Submodule R L} {p : N → Prop} (zero : p 0)
    (add : ∀ z w, p z → p w → p (z + w)) (mode : ∀ n, ∀ x ∈ S, p (negativeMode Φ hΦ hΦs n x))
    {z : N} (hz : ∀ n, negativeModeCoeff Φ hΦ hΦs n z ∈ S) : p z := by
  classical
  obtain ⟨x, rfl⟩ := (negativeModeEquiv Φ hΦ hΦs).surjective z
  have hx (n : ℕ) : x n ∈ S := by
    simpa [← negativeModeEquiv_symm_apply] using hz n
  rw [← DirectSum.sum_support_of x, map_sum]
  refine Finset.sum_induction _ p add zero fun n _ ↦ ?_
  rw [← DirectSum.lof_eq_of R, negativeModeEquiv_lof]
  exact mode n _ (hx n)

variable {Φ hΦ hΦs} in
/-- Induction on the modes for the bracket of two negative currents with coefficients in `S`. -/
theorem lie_negativeMode_induction {S : Submodule R L} {p : N → Prop} (zero : p 0)
    (add : ∀ z w, p z → p w → p (z + w))
    (mode : ∀ n, ∀ x ∈ S, ∀ y ∈ S, p (negativeMode Φ hΦ hΦs n ⁅x, y⁆)) {z w : N}
    (hz : ∀ n, negativeModeCoeff Φ hΦ hΦs n z ∈ S) (hw : ∀ n, negativeModeCoeff Φ hΦ hΦs n w ∈ S) :
    p ⁅z, w⁆ := by
  refine negativeMode_induction (p := fun z ↦ p ⁅z, w⁆) (by simpa using zero)
    (fun z z' h h' ↦ by simpa using add _ _ h h') (fun i x hx ↦ ?_) hz
  refine negativeMode_induction (p := fun w ↦ p ⁅negativeMode Φ hΦ hΦs i x, w⁆)
    (by simpa using zero) (fun w w' h h' ↦ by simpa using add _ _ h h') (fun j y hy ↦ ?_) hw
  rw [lie_negativeMode_negativeMode]
  exact mode _ x hx y hy

/-- The Lie subalgebra `t⁻¹ S[t⁻¹]` of the negative currents with coefficients in a Lie subalgebra
`S` of `L`. -/
def negativeLoopSubalgebra (S : LieSubalgebra R L) : LieSubalgebra R N where
  carrier := {z | ∀ n, negativeModeCoeff Φ hΦ hΦs n z ∈ S}
  zero_mem' n := by simp
  add_mem' hz hw n := by simpa using S.add_mem (hz n) (hw n)
  smul_mem' r z hz n := by simpa using S.smul_mem r (hz n)
  lie_mem' hz hw := by
    refine lie_negativeMode_induction (S := S.toSubmodule)
      (p := fun z ↦ ∀ n, negativeModeCoeff Φ hΦ hΦs n z ∈ S) (by simp)
      (fun z z' hz hz' n ↦ by simpa using S.add_mem (hz n) (hz' n)) (fun i x hx y hy n ↦ ?_) hz hw
    rw [negativeModeCoeff_negativeMode]
    split_ifs
    exacts [S.lie_mem hx hy, S.zero_mem]

variable {Φ hΦ hΦs}

/-- A negative current lies in `negativeLoopSubalgebra` when its coefficients lie in `S`. -/
@[simp]
theorem mem_negativeLoopSubalgebra_iff {S : LieSubalgebra R L} {z : N} :
    z ∈ negativeLoopSubalgebra Φ hΦ hΦs S ↔ ∀ n, negativeModeCoeff Φ hΦ hΦs n z ∈ S := Iff.rfl

/-- A mode lies in `negativeLoopSubalgebra` exactly when its coefficient lies in `S`. -/
@[simp high]
theorem negativeMode_mem_negativeLoopSubalgebra_iff {S : LieSubalgebra R L} {n : ℕ} {x : L} :
    negativeMode Φ hΦ hΦs n x ∈ negativeLoopSubalgebra Φ hΦ hΦs S ↔ x ∈ S := by
  rw [mem_negativeLoopSubalgebra_iff]
  refine ⟨fun h ↦ by simpa using h n, fun hx i ↦ ?_⟩
  rw [negativeModeCoeff_negativeMode]
  split_ifs
  exacts [hx, S.zero_mem]

/-- The negative currents with coefficients in complementary subalgebras are complementary. -/
theorem isCompl_negativeLoopSubalgebra {S T : LieSubalgebra R L}
    (hST : IsCompl S.toSubmodule T.toSubmodule) :
    IsCompl (negativeLoopSubalgebra Φ hΦ hΦs S).toSubmodule
      (negativeLoopSubalgebra Φ hΦ hΦs T).toSubmodule := by
  refine ⟨Submodule.disjoint_def.2 fun z hz hz' ↦ ?_, codisjoint_iff_le_sup.2 fun z _ ↦ ?_⟩
  · rw [LieSubalgebra.mem_toSubmodule, mem_negativeLoopSubalgebra_iff] at hz hz'
    apply (negativeModeEquiv Φ hΦ hΦs).symm.injective
    ext n
    rw [negativeModeEquiv_symm_apply, map_zero, DirectSum.zero_apply]
    exact Submodule.disjoint_def.1 hST.disjoint _ (hz n) (hz' n)
  · refine negativeMode_induction (S := ⊤) (zero_mem _) (fun _ _ ↦ add_mem) (fun n x _ ↦ ?_)
      fun _ ↦ Submodule.mem_top
    obtain ⟨y, hy, y', hy', rfl⟩ :=
      Submodule.mem_sup.1 (hST.sup_eq_top.ge (Submodule.mem_top (x := x)))
    rw [map_add]
    exact Submodule.add_mem_sup (negativeMode_mem_negativeLoopSubalgebra_iff.2 hy)
      (negativeMode_mem_negativeLoopSubalgebra_iff.2 hy')

variable (Φ hΦ hΦs)

/-- The negative-current bracket respects positive natural degree. -/
instance gradedBracket_negativeDegreePiece : SetLike.GradedBracket
    (negativeDegreePiece Φ hΦ hΦs) (negativeDegreePiece Φ hΦ hΦs) where
  bracket_mem := by
    intro i j x y hx hy
    simp only [vadd_eq_add]
    cases i with
    | zero =>
      have hx0 : x = 0 := by simpa only [negativeDegreePiece_zero, Submodule.mem_bot] using hx
      subst x
      simpa only [zero_lie] using (Submodule.zero_mem (negativeDegreePiece Φ hΦ hΦs (0 + j)))
    | succ i =>
      cases j with
      | zero =>
        have hy0 : y = 0 := by simpa only [negativeDegreePiece_zero, Submodule.mem_bot] using hy
        subst y
        simpa only [lie_zero] using (Submodule.zero_mem (negativeDegreePiece Φ hΦ hΦs (i + 1 + 0)))
      | succ j =>
        rw [negativeDegreePiece_succ, mem_negativeModePiece_iff] at hx hy
        obtain ⟨x, rfl⟩ := hx
        obtain ⟨y, rfl⟩ := hy
        rw [show i + 1 + (j + 1) = (i + j + 1) + 1 by omega,
          negativeDegreePiece_succ, mem_negativeModePiece_iff, lie_negativeMode_negativeMode]
        exact ⟨⁅x, y⁆, rfl⟩

/-- The canonical direct-sum decomposition and bracket give an internal Lie grading. -/
noncomputable instance gradedLieAlgebraNegativeDegreePiece :
    GradedLieAlgebra (negativeDegreePiece Φ hΦ hΦs) where
  toGradedBracket := gradedBracket_negativeDegreePiece Φ hΦ hΦs
  toDecomposition := (isInternal_negativeDegreePiece Φ hΦ hΦs).chooseDecomposition

end Ring

end TauCeti.CurrentAlgebra
