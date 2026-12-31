/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Basis.SMul
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.LinearAlgebra.Span.UnitsSMul
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
import TauCeti.LinearAlgebra.Basis.Basic
import TauCeti.LinearAlgebra.Basis.Semilinear

/-!
# Rescaled basis vectors

Rescaling the vectors of a basis by units, as in `Module.Basis.unitsSMul`, changes no span of a
subfamily of basis vectors, and multiplies the matrices of linear maps on the left and on the right
by diagonal matrices.

## Main results

* `Module.Basis.smulOfIsRightRegular` rescales the vectors of a basis by right-regular weights
  to give a basis of their span over a possibly noncommutative semiring.
* `Module.Basis.mem_span_smul_iff`: a vector lies in the span of the `w i • b i` exactly when
  each of its coordinates is divisible by its weight `w i`.
* `Module.Basis.finiteIndex_span_smul`: for a finite basis `b` of a `ℤ`-module and nonzero
  weights `w i`, the span of the `w i • b i` has finite index.
* `Module.Basis.span_image_unitsSMul`: the vectors of `v.unitsSMul u` indexed by a set `S` span
  the same submodule as the vectors of `v` indexed by `S`.
* `LinearMap.toMatrix_unitsSMul_unitsSMul`: rescaling the bases of the source and the target by
  units `u₁` and `u₂` multiplies the matrix of a linear map by the diagonal matrix of the `u₂⁻¹`
  on the left and by that of the `u₁` on the right.
-/

public section

namespace Module.Basis

variable {ι R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

section Regular

variable (b : Basis ι R M) (w : ι → R) (hw : ∀ i, IsRightRegular (w i))
  {L : Submodule R M} (hL : Submodule.span R (Set.range fun i ↦ w i • b i) = L)

/-- Rescaling by right-regular weights gives a basis of the submodule they span. -/
noncomputable def smulOfIsRightRegular : Basis ι R L :=
  Basis.ofSpanEq (b.linearIndependent.smul_of_isRightRegular hw) hL

@[simp]
theorem coe_smulOfIsRightRegular_apply (i : ι) :
    (b.smulOfIsRightRegular w hw hL i : M) = w i • b i := by
  rw [smulOfIsRightRegular, Basis.coe_ofSpanEq]
  rfl

/-- Inclusion multiplies each coordinate on the right by its weight. -/
theorem repr_coe_eq_smulOfIsRightRegular_repr_mul (x : L) (i : ι) :
    b.repr (x : M) i = (b.smulOfIsRightRegular w hw hL).repr x i * w i := by
  exact LinearMap.repr_apply_of_forall_apply_eq_smul (Φ := L.subtype)
    (b := b.smulOfIsRightRegular w hw hL) (b' := b) (a := w)
    (b.coe_smulOfIsRightRegular_apply w hw hL) x i

end Regular

/-- Every coordinate of a vector in the span of the rescaled basis vectors `w i • b i` is divisible
by its weight. -/
theorem dvd_repr_of_mem_span_smul {S N : Type*} [CommSemiring S] [AddCommMonoid N] [Module S N]
    (b : Basis ι S N) (w : ι → S) {x : N}
    (hx : x ∈ Submodule.span S (Set.range fun i ↦ w i • b i)) (i : ι) : w i ∣ b.repr x i := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j, rfl⟩ := hy
    classical
    rw [map_smul, repr_self, _root_.smul_apply, smul_eq_mul, Finsupp.single_apply]
    split_ifs with h <;> simp [h]
  | zero => simp
  | add y z _ _ hy hz => simpa using dvd_add hy hz
  | smul r y _ hy => simpa using hy.mul_left r

/-- A vector lies in the span of the rescaled basis vectors `w i • b i` exactly when each of its
coordinates is divisible by its weight. -/
theorem mem_span_smul_iff {S N : Type*} [CommSemiring S] [AddCommMonoid N] [Module S N]
    (b : Basis ι S N) (w : ι → S) {x : N} :
    x ∈ Submodule.span S (Set.range fun i ↦ w i • b i) ↔ ∀ i, w i ∣ b.repr x i := by
  refine ⟨b.dvd_repr_of_mem_span_smul w, fun h ↦ ?_⟩
  choose c hc using h
  rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [hc i, mul_comm, mul_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

open Submodule in
/-- Rescaling the vectors of a basis by units does not change the span of the vectors indexed by
any set `S`. -/
theorem span_image_unitsSMul (v : Basis ι R M) (u : ι → Rˣ) (S : Set ι) :
    span R (v.unitsSMul u '' S) = span R (v '' S) := by
  simpa only [← unitsSMul_apply] using span_image_units_smul (v : ι → M) u S

/-- For a finite basis `b` of a `ℤ`-module and nonzero weights `w i`, the span of the rescaled
basis vectors `w i • b i` has finite index. -/
theorem finiteIndex_span_smul {N : Type*} [Finite ι] [AddCommGroup N] (b : Basis ι ℤ N)
    {w : ι → ℤ} (hw : ∀ i, w i ≠ 0) :
    (Submodule.span ℤ (Set.range fun i ↦ w i • b i)).toAddSubgroup.FiniteIndex := by
  have := Fintype.ofFinite ι
  have := Module.Free.of_basis b
  have := Module.Finite.of_basis b
  let b' := b.smulOfIsRightRegular w (fun i _ _ h ↦ mul_right_cancel₀ (hw i) h) rfl
  have hr : Module.finrank ℤ (Submodule.span ℤ (Set.range fun i ↦ w i • b i)) =
      Module.finrank ℤ N := by
    rw [Module.finrank_eq_card_basis b', Module.finrank_eq_card_basis b]
  have : Finite (N ⧸ Submodule.span ℤ (Set.range fun i ↦ w i • b i)) :=
    Submodule.finiteQuotientOfFreeOfRankEq _ hr
  have : Finite (N ⧸ (Submodule.span ℤ (Set.range fun i ↦ w i • b i)).toAddSubgroup) := this
  exact AddSubgroup.finiteIndex_of_finite_quotient

end Module.Basis

namespace LinearMap

open Matrix

variable {ι κ R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- **Rescaled bases.** Rescaling the vectors of the bases of the source and the target by units
`u₁` and `u₂` changes the matrix `A` of a linear map to `diag(u₂)⁻¹ A diag(u₁)`: the entry in the
column of `i` and the row of `k` is multiplied by `u₂ k⁻¹` and by `u₁ i`. -/
theorem toMatrix_unitsSMul_unitsSMul (v₁ : Module.Basis ι R M) (v₂ : Module.Basis κ R N)
    (u₁ : ι → Rˣ) (u₂ : κ → Rˣ) (f : M →ₗ[R] N) :
    toMatrix (v₁.unitsSMul u₁) (v₂.unitsSMul u₂) f =
      diagonal (fun k ↦ (↑(u₂ k)⁻¹ : R)) * toMatrix v₁ v₂ f * diagonal (fun i ↦ (u₁ i : R)) := by
  ext k i
  simp only [toMatrix_apply, Module.Basis.unitsSMul_apply, Module.Basis.repr_unitsSMul,
    Units.smul_def, map_smul, _root_.smul_apply, smul_eq_mul, diagonal_mul, mul_diagonal]
  ring

end LinearMap
