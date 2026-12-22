/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrthogonalSum
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.FrameCharacter
import TauCeti.LinearAlgebra.Matrix.Block.Congruence
import TauCeti.NumberTheory.NumberField.CMField.HeisenbergDatum.Nondegenerate
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrthogonalSum.AdeleMatrix

/-!
# The columns of a point of an orthogonal sum as a moved frame

Let `V` and `V′` be framed hermitian spaces of signs `t` and `t′`, and `k` a point of the adelic
unitary group of `V ⊕ V′`. The right block of columns of the adelic matrix of `k⁻¹`, with the finite
part multiplied by a finite idele `α`, is a moved frame `h⁻¹ x⁻¹ ξ m` of the standard frame `ξ` of
`V′`: take `h = diag(1, g′) k` and `m = x′ g′ α`, with `x′` the adelic frame of `V′` and any `g′` in
its unitary group.

For Weil data `W` with idele `α`, the adelic vacuum does not vanish at these scaled columns `X(k)`
exactly when the columns of `k⁻¹` are integral. The characters `β(2X(k), Z)`, for the `Z` that
vanish at the finite places of `A ∪ conj A`, determine the columns at the infinite places and at the
finite places outside `A ∪ conj A`.

## Main definitions

* `TauCeti.adelicUnitaryGroup.scaledColumns`: the scaled right columns of `k⁻¹`.

## Main results

* `TauCeti.FramedHermitianSpace.movedFrame_sumHom_one_mul`: the scaled columns are a moved frame.
* `TauCeti.adelicUnitaryGroup.scaledColumns_sumHom_mul`: they are invariant under the unitary group
  of the first summand.
* `TauCeti.WeilData.adelicVacuum_scaledColumns_ne_zero_iff`: the adelic vacuum does not vanish at
  the scaled columns exactly when the columns are integral.
* `TauCeti.WeilData.toAdeleMatrix_eq_of_forall_adelicHeisenbergDatum_eq`: the characters determine
  the columns away from `A ∪ conj A`.

## Attribution

Adapted from `New.SiegelWeil.movedFrame_inv_definiteBlockEmb_mul` and
`New.SiegelWeil.blockPeriod_eq_of_frameChar_eq` in `src/Lib/Weil/Periods/DescentVanishing.lean` of
the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0,
Copyright 2026 Anthropic, PBC; it descends from https://github.com/lsernau/grh-lean). There the
spaces are definite standard spaces and the frame is not scaled; here the signs and the spaces are
arbitrary.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti

open adelicUnitaryGroup FramedHermitianSpace GlobalNumberFields

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {ι κ : Type*} [Fintype ι]
  [DecidableEq ι] [Fintype κ] [DecidableEq κ] {t : ι → ℤˣ} {t' : κ → ℤˣ}

/-- The **scaled columns** of `k ∈ G(Sum.elim t t′)`: the right block of columns of the adelic
matrix of `k⁻¹`, with the finite part multiplied by the finite idele `α`. -/
def adelicUnitaryGroup.scaledColumns (α : 𝔸ᶠ[E]ˣ) (k : adelicUnitaryGroup E (Sum.elim t t')) :
    Matrix (ι ⊕ κ) κ (InfiniteAdeleRing E) × Matrix (ι ⊕ κ) κ 𝔸ᶠ[E] :=
  (of fun i j ↦ (adelicUnitaryGroup.toAdeleMatrix E _ k⁻¹ i (Sum.inr j)).1,
    of fun i j ↦ α * (adelicUnitaryGroup.toAdeleMatrix E _ k⁻¹ i (Sum.inr j)).2)

/-- The components of the scaled columns at the infinite and at the finite places. -/
theorem adelicUnitaryGroup.scaledColumns_def (α : 𝔸ᶠ[E]ˣ)
    (k : adelicUnitaryGroup E (Sum.elim t t')) :
    scaledColumns α k =
      (of fun i j ↦ (adelicUnitaryGroup.toAdeleMatrix E _ k⁻¹ i (Sum.inr j)).1,
        of fun i j ↦ α * (adelicUnitaryGroup.toAdeleMatrix E _ k⁻¹ i (Sum.inr j)).2) :=
  (rfl)

/-- The adelic vector of the scaled columns. -/
theorem adelicUnitaryGroup.adelicUncurry_scaledColumns (α : 𝔸ᶠ[E]ˣ)
    (k : adelicUnitaryGroup E (Sum.elim t t')) :
    adelicUncurry E (ι ⊕ κ) κ (scaledColumns α k) =
      (fun p ↦ (adelicUnitaryGroup.toAdeleMatrix E _ k⁻¹ p.1 (Sum.inr p.2)).1,
        fun p ↦ α * (adelicUnitaryGroup.toAdeleMatrix E _ k⁻¹ p.1 (Sum.inr p.2)).2) := by
  rw [adelicUncurry_apply, scaledColumns_def]
  rfl

/-- The scaled columns do not change when `k` is multiplied on the left by `diag(u, 1)`. -/
theorem adelicUnitaryGroup.scaledColumns_sumHom_mul (α : 𝔸ᶠ[E]ˣ) (u : adelicUnitaryGroup E t)
    (k : adelicUnitaryGroup E (Sum.elim t t')) :
    scaledColumns α (adelicUnitaryGroup.sumHom E t t' (u, 1) * k) = scaledColumns α k := by
  have h := (adelicUnitaryGroup.toCols₂_toAdeleMatrix_eq_iff_exists_inv_mul_eq_sumHom
    (adelicUnitaryGroup.sumHom E t t' (u, 1) * k)⁻¹ k⁻¹).2 ⟨u, by simp⟩
  have h' (i : ι ⊕ κ) (j : κ) := congrFun₂ h i j
  simp only [toCols₂_apply] at h'
  simp only [scaledColumns_def, h']

/-- The scaled columns depend continuously on the point. -/
theorem adelicUnitaryGroup.continuous_adelicUncurry_scaledColumns (α : 𝔸ᶠ[E]ˣ) :
    Continuous fun k : adelicUnitaryGroup E (Sum.elim t t') ↦
      adelicUncurry E (ι ⊕ κ) κ (scaledColumns α k) := by
  simp only [adelicUncurry_scaledColumns]
  have h (i j : ι ⊕ κ) : Continuous fun k : adelicUnitaryGroup E (Sum.elim t t') ↦
      adelicUnitaryGroup.toAdeleMatrix E _ k⁻¹ i j :=
    ((adelicUnitaryGroup.continuous_toAdeleMatrix _).comp continuous_inv).matrix_elem i j
  exact (continuous_pi fun p ↦ continuous_fst.comp (h _ _)).prodMk
    (continuous_pi fun p ↦ continuous_const.mul (continuous_snd.comp (h _ _)))

omit [NumberField E] [IsCMField E] in
/-- Moving the standard frame of the second summand by `diag(x, x′)⁻¹`, `diag(1, g′)⁻¹` and `A`, and
then multiplying on the right by `x′ g′ c`, gives `c` times the right columns of `A`. -/
private theorem mul_inv_fromBlocksGL_mul_fromRows {R : Type*} [CommRing R] [Algebra E R]
    (A : Matrix (ι ⊕ κ) (ι ⊕ κ) R) (x : GL ι R) (x' g' : GL κ R) (c : R) :
    A * (((fromBlocksGL ((1 : GL ι R), g'))⁻¹ : GL (ι ⊕ κ) R) : Matrix (ι ⊕ κ) (ι ⊕ κ) R) *
        ((((fromBlocksGL (x, x'))⁻¹ : GL (ι ⊕ κ) R) : Matrix (ι ⊕ κ) (ι ⊕ κ) R) *
          (fromRows 0 1 : Matrix (ι ⊕ κ) κ E).map (algebraMap E R)) *
      ((x' : Matrix κ κ R) * (g' : Matrix κ κ R) * scalar κ c) =
      of fun i j ↦ c * A i (Sum.inr j) := by
  have h1 : (fromRows 0 1 : Matrix (ι ⊕ κ) κ E).map (algebraMap E R) = fromRows 0 1 := by
    rw [fromRows_map, Matrix.map_zero _ (map_zero _), Matrix.map_one _ (map_zero _) (map_one _)]
  have h2 : (((fromBlocksGL ((1 : GL ι R), g'))⁻¹ : GL (ι ⊕ κ) R) : Matrix (ι ⊕ κ) (ι ⊕ κ) R) *
      ((((fromBlocksGL (x, x'))⁻¹ : GL (ι ⊕ κ) R) : Matrix (ι ⊕ κ) (ι ⊕ κ) R) *
        (fromRows 0 1 : Matrix (ι ⊕ κ) κ R)) *
        ((x' : Matrix κ κ R) * (g' : Matrix κ κ R)) = fromRows 0 1 := by
    rw [← map_inv, ← map_inv]
    simp only [Prod.inv_mk, coe_fromBlocksGL, fromBlocks_mul_fromRows, fromRows_mul,
      Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.mul_one, Matrix.mul_assoc]
    rw [Units.inv_mul_cancel_left, Units.inv_mul]
  rw [h1, Matrix.mul_assoc A, Matrix.mul_assoc A, ← Matrix.mul_assoc _ _ (scalar κ c), h2]
  ext i j
  simp [Matrix.mul_apply, diagonal_apply, mul_comm c]

/-- **The columns of a point are a moved frame.** For the frame `(0, 1)` of the second summand and
`m = x′ g′ α`, the frame moved by `diag(1, g′) k` consists of the right columns of `k⁻¹`, scaled by
`α`. -/
theorem FramedHermitianSpace.movedFrame_sumHom_one_mul (V : FramedHermitianSpace E t)
    (V' : FramedHermitianSpace E t') (α : 𝔸ᶠ[E]ˣ) (g' : adelicUnitaryGroup E t')
    (k : adelicUnitaryGroup E (Sum.elim t t')) :
    (V.sum V').movedFrame (fromRows 0 1 : Matrix (ι ⊕ κ) κ E)
        (V'.frame.1 * (g' : GL κ (InfiniteAdeleRing E) × GL κ 𝔸ᶠ[E]).1,
          V'.frame.2 * (g' : GL κ (InfiniteAdeleRing E) × GL κ 𝔸ᶠ[E]).2 *
            GeneralLinearGroup.scalar κ α)
        (adelicUnitaryGroup.sumHom E t t' (1, g') * k) = scaledColumns α k := by
  refine Prod.ext ?_ ?_
  · have h := mul_inv_fromBlocksGL_mul_fromRows (E := E)
      (((k : GL (ι ⊕ κ) (InfiniteAdeleRing E) × GL (ι ⊕ κ) 𝔸ᶠ[E]).1⁻¹ :
        GL (ι ⊕ κ) (InfiniteAdeleRing E)) : Matrix (ι ⊕ κ) (ι ⊕ κ) (InfiniteAdeleRing E))
      V.frame.1 V'.frame.1 (g' : GL κ (InfiniteAdeleRing E) × GL κ 𝔸ᶠ[E]).1 1
    simpa [movedFrame_def, scaledColumns_def] using h
  · have h := mul_inv_fromBlocksGL_mul_fromRows (E := E)
      (((k : GL (ι ⊕ κ) (InfiniteAdeleRing E) × GL (ι ⊕ κ) 𝔸ᶠ[E]).2⁻¹ :
        GL (ι ⊕ κ) 𝔸ᶠ[E]) : Matrix (ι ⊕ κ) (ι ⊕ κ) 𝔸ᶠ[E])
      V.frame.2 V'.frame.2 (g' : GL κ (InfiniteAdeleRing E) × GL κ 𝔸ᶠ[E]).2 α
    simpa [movedFrame_def, scaledColumns_def] using h

/-- The vacuum does not vanish at the scaled columns of `k⁻¹` exactly when these columns are
integral. -/
theorem WeilData.adelicVacuum_scaledColumns_ne_zero_iff {Φ : CMType E} (W : WeilData Φ)
    (k : adelicUnitaryGroup E (Sum.elim t t')) :
    W.adelicVacuum ((ι ⊕ κ) × κ) (adelicUncurry E (ι ⊕ κ) κ (scaledColumns W.α k)) ≠ 0 ↔
      ∀ i j, (adelicUnitaryGroup.toAdeleMatrix E _ k⁻¹ i (Sum.inr j)).2 ∈
        integralAdeles (𝓞 E) E := by
  rw [W.adelicVacuum_ne_zero_iff, mem_piIntegralAdeles, Prod.forall, adelicUncurry_scaledColumns]
  simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, Units.inv_mul_cancel_left]

/-- The characters `β(2X, Z)` for the `Z` that vanish at the places of `A ∪ conj A` determine the
right columns of `k⁻¹` away from these places. -/
theorem WeilData.toAdeleMatrix_eq_of_forall_adelicHeisenbergDatum_eq {Φ : CMType E} (W : WeilData Φ)
    {A : Set (HeightOneSpectrum (𝓞 E))} {a b : adelicUnitaryGroup E (Sum.elim t t')}
    (h : ∀ Z : Matrix (ι ⊕ κ) κ (InfiniteAdeleRing E) × Matrix (ι ⊕ κ) κ 𝔸ᶠ[E],
      projectPlaces (A ∪ conjPlace ⁻¹' A) (adelicUncurry E (ι ⊕ κ) κ Z).2 = 0 →
        adelicHeisenbergDatum ((ι ⊕ κ) × κ) (W.j / 2) W.half_j_mem_skewAdjoint
            (pairSigns (Sum.elim t t') 1)
            (adelicUncurry E (ι ⊕ κ) κ (scaledColumns W.α a + scaledColumns W.α a))
            (adelicUncurry E (ι ⊕ κ) κ Z) =
          adelicHeisenbergDatum ((ι ⊕ κ) × κ) (W.j / 2) W.half_j_mem_skewAdjoint
            (pairSigns (Sum.elim t t') 1)
            (adelicUncurry E (ι ⊕ κ) κ (scaledColumns W.α b + scaledColumns W.α b))
            (adelicUncurry E (ι ⊕ κ) κ Z)) (i : ι ⊕ κ) (j : κ) :
    (adelicUnitaryGroup.toAdeleMatrix E _ a⁻¹ i (Sum.inr j)).1 =
        (adelicUnitaryGroup.toAdeleMatrix E _ b⁻¹ i (Sum.inr j)).1 ∧
      ∀ w ∉ A ∪ conjPlace ⁻¹' A, (adelicUnitaryGroup.toAdeleMatrix E _ a⁻¹ i (Sum.inr j)).2 w =
        (adelicUnitaryGroup.toAdeleMatrix E _ b⁻¹ i (Sum.inr j)).2 w := by
  have hj : W.j / 2 ≠ 0 := by
    have hj0 : W.j ≠ 0 := fun h0 ↦ by
      have := W.apply_j_pos (Classical.arbitrary (InfinitePlace E))
      simp [h0] at this
    exact div_ne_zero hj0 two_ne_zero
  obtain ⟨h₁, h₂⟩ := (forall_adelicHeisenbergDatum_eq_iff_projectPlaces W.half_j_mem_skewAdjoint hj
    _ A _ _).1 fun y hy ↦ by
      obtain ⟨Z, rfl⟩ := (adelicUncurry E (ι ⊕ κ) κ).surjective y
      exact h Z hy
  rw [map_add, map_add, adelicUncurry_scaledColumns, adelicUncurry_scaledColumns] at h₁ h₂
  have two_cancel {R : Type} [CommRing R] [Algebra E R] {x y : R} (hxy : x + x = y + y) :
      x = y := by
    have h2 : IsUnit (algebraMap E R 2) := (IsUnit.mk0 (2 : E) two_ne_zero).map _
    refine h2.mul_left_cancel ?_
    rwa [map_ofNat, two_mul, two_mul]
  refine ⟨two_cancel ?_, fun w hw ↦ ?_⟩
  · exact congrFun h₁ (i, j)
  · have h_ij := congrArg (fun x : 𝔸ᶠ[E] ↦ x w) (congrFun h₂ (i, j))
    simp only [projectPlaces_apply, Set.mem_compl_iff, hw, not_false_eq_true, ite_true] at h_ij
    have h_unit : IsUnit ((W.α : 𝔸ᶠ[E]) w) := by
      simpa only [FiniteAdeleRing.proj_apply] using W.α.isUnit.map (FiniteAdeleRing.proj E w)
    refine h_unit.mul_left_cancel (two_cancel ?_)
    simpa only [Prod.snd_add, Pi.add_apply, FiniteAdeleRing.add_apply, FiniteAdeleRing.mul_apply]
      using h_ij

end TauCeti
