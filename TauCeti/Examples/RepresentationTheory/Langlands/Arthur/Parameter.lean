/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Norm
public import TauCeti.RepresentationTheory.Langlands.Arthur.Parameter.Class
public import TauCeti.RepresentationTheory.Langlands.LGroup.BinaryForm
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Topology
import TauCeti.RepresentationTheory.Langlands.Tempered.GeneralLinear
import TauCeti.Topology.Separation.Hausdorff

/-!
# Checks for Arthur parameters

Let `W` act trivially on `GLₙ`, where `n = d + 1`. The values of an Arthur parameter lie in the
L-group `GLₙ(ℂ) ⋊ W`, and the `W`-coordinate of the value at `((w, s), t)` is `w`. The *principal*
Arthur parameter `ψ` of `GLₙ` is the one whose `GLₙ`-coordinate is trivial on `W × SL₂(ℂ)` and is on
the Arthur `SL₂` the representation on the binary forms of degree `d`, the irreducible
representation of dimension `n`. If `W` is the Weil group of a local field `F`, it is the parameter
of the trivial representation of `GLₙ(F)`.

* The `GLₙ`-coordinate of the associated Langlands parameter `φ_ψ` is trivial on `SL₂(ℂ)`, and at
  `w` it is the diagonal matrix with entries `‖w‖ ^ ((n - 1) / 2 - j)` for `0 ≤ j < n`.
* The opposite diagonal `diag(‖w‖ ^ (-1/2), ‖w‖ ^ (1/2))` gives a parameter in the same class.
* The parameter `ψ` is bounded. If the norm is not trivial and `n ≥ 2`, then `φ_ψ`, regarded as an
  Arthur parameter trivial on the Arthur `SL₂`, is not bounded.
* The Weil group of a nonarchimedean local field, with its inertia group and its norm, satisfies the
  hypotheses.
-/

public section

noncomputable section

open CategoryTheory SemidirectProduct TauCeti.CommHopfAlgCat TauCeti.Langlands
open Matrix.SpecialLinearGroup
open scoped MatrixGroups

namespace TauCeti.Examples

universe u v

attribute [local instance] SpecialLinear.polynomialComodule

section Field

variable {k : Type u} [Field k] {W : Type v} [Group W] {d : ℕ}
  {σ : W →* Aut (GeneralLinear.coordinateHopfAlgebra k (d + 1))}

/-- The image of the trivial action has one element, which is invertible in `k`. -/
private theorem neZero_natCard_range (hσ : σ = 1) : NeZero (Nat.card σ.range : k) :=
  ⟨by simp [hσ, MonoidHom.range_one]⟩

variable [TopologicalSpace k] [TopologicalSpace W] (hσ : σ = 1)

include hσ in
private theorem commute_standard_binaryFormsHom [Finite σ.range] [NeZero (Nat.card σ.range : k)]
    (I : Subgroup W) (x : W × SL(2, k)) (s : SL(2, k)) :
    Commute (AdmissibleParameter.standard σ I x) (LGroup.binaryFormsHom σ s) :=
  SemidirectProduct.ext (by simp [hσ]) (by simp)

variable [IsTopologicalRing k] [Finite σ.range] (I : Subgroup W)

/-- The principal Arthur parameter of `GL_{d+1}`. -/
def principalArthurParameter : ArthurParameter σ I :=
  haveI := neZero_natCard_range (k := k) hσ
  (AdmissibleParameter.standard σ I).coprodSL2 (LGroup.binaryFormsHom σ)
    LGroup.isAlgebraic_binaryFormsHom (commute_standard_binaryFormsHom hσ I)

/-- The value of the principal Arthur parameter at `((w, s), t)` is the product of `(1, w)` and the
value at `t` of the representation on binary forms. -/
theorem principalArthurParameter_apply (x : (W × SL(2, k)) × SL(2, k)) :
    principalArthurParameter hσ I x = inr x.1.1 * LGroup.binaryFormsHom σ x.2 := by
  have := neZero_natCard_range (k := k) hσ
  rw [principalArthurParameter, AdmissibleParameter.coprodSL2_apply,
    AdmissibleParameter.standard_apply]

/-- The `GL_{d+1}`-coordinate of the associated Langlands parameter of the principal Arthur
parameter is trivial on `SL₂(k)`, and at `w` it is the diagonal matrix with entries
`χ w ^ (d - 2 * i)`. -/
theorem pointsMulEquiv_left_admissibleParameter_principalArthurParameter (χ : W →ₜ* kˣ)
    (hχ : (χ '' (I : Set W)).Finite) (x : W × SL(2, k)) :
    GeneralLinear.pointsMulEquiv (d + 1)
      ((principalArthurParameter hσ I).admissibleParameter χ hχ x).left =
      Matrix.GeneralLinearGroup.diagonal fun i : Fin (d + 1) ↦ χ x.1 ^ (d - 2 * i : ℤ) := by
  rw [← LGroup.pointsMulEquiv_left_binaryFormsHom_diag2nUnit (σ := σ),
    ArthurParameter.admissibleParameter_apply, principalArthurParameter_apply]
  simp [hσ]

/-- The principal Arthur parameter sends `(w, s)` in `W × SL₂(k)` to `(1, w)`, so its
`GL_{d+1}`-coordinate is trivial there. Its restriction to the Arthur `SL₂` is the representation on
the binary forms, which is irreducible in characteristic zero. -/
example [CharZero k] : (∀ x, principalArthurParameter hσ I (x, 1) = inr x.1) ∧
    (principalArthurParameter hσ I).arthurSL2 = LGroup.binaryFormsHom σ ∧
    IsAtom (SpecialLinear.binaryForms k d) :=
  ⟨fun x ↦ by rw [principalArthurParameter_apply, map_one, mul_one],
    MonoidHom.ext fun s ↦ by
      rw [ArthurParameter.arthurSL2_apply, principalArthurParameter_apply]
      simp,
    SpecialLinear.isAtom_binaryForms_of_charZero⟩

end Field

section Complex

variable {W : Type v} [Group W] [TopologicalSpace W] {d : ℕ}
  {σ : W →* Aut (GeneralLinear.coordinateHopfAlgebra ℂ (d + 1))} [Finite σ.range] (hσ : σ = 1)
  (I : Subgroup W) (norm : W →ₜ* Units.posSubgroup ℝ)
  (hχ : (Complex.ofRealSqrtHom.comp norm '' (I : Set W)).Finite)

/-- The `GLₙ`-coordinate at `(w, s)` of the associated Langlands parameter of the principal Arthur
parameter of `GLₙ`, for `n = d + 1`, is the diagonal matrix with entries
`‖w‖ ^ ((n - 1) / 2 - j)`. The `W`-coordinate is `w`. -/
example (x : W × SL(2, ℂ)) :
    (GeneralLinear.pointsMulEquiv (d + 1)
      ((principalArthurParameter hσ I).admissibleParameter (Complex.ofRealSqrtHom.comp norm)
        hχ x).left : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) =
        Matrix.diagonal fun j : Fin (d + 1) ↦
          ((((norm x.1).val : ℝ) ^ (((d + 1 : ℕ) - 1 : ℝ) / 2 - j) : ℝ) : ℂ) := by
  have hpos : (0 : ℝ) < (norm x.1).val := (Units.mem_posSubgroup _).mp (norm x.1).property
  rw [pointsMulEquiv_left_admissibleParameter_principalArthurParameter]
  ext i j
  rw [Matrix.GeneralLinearGroup.coe_diagonal_apply]
  congr 1
  ext j
  rw [Units.val_zpow_eq_zpow_val, ContinuousMonoidHom.comp_toFun, Complex.val_ofRealSqrtHom,
    ← Complex.ofReal_zpow, Real.sqrt_eq_rpow, ← Real.rpow_intCast, ← Real.rpow_mul hpos.le]
  congr 2
  push_cast
  ring

/-- The opposite diagonal `diag(‖w‖ ^ (-1/2), ‖w‖ ^ (1/2))` gives a conjugate parameter. -/
example [IsTopologicalGroup W] :
    have : IsTopologicalGroup (LGroup σ ℂ) := LGroup.isTopologicalGroup (by simp [hσ]) ℂ
    (Quotient.mk _ ((principalArthurParameter hσ I).admissibleParameter
        (Complex.ofRealSqrtHom.comp norm)⁻¹
          (by simpa [Set.image_image] using hχ.image (·⁻¹))) :
          AdmissibleParameterClass σ I) =
      Quotient.mk _ ((principalArthurParameter hσ I).admissibleParameter
        (Complex.ofRealSqrtHom.comp norm) hχ) := by
  have : IsTopologicalGroup (LGroup σ ℂ) := LGroup.isTopologicalGroup (by simp [hσ]) ℂ
  simpa using congrFun (ArthurParameterClass.admissibleClass_inv (σ := σ) (I := I)
    (Complex.ofRealSqrtHom.comp norm) hχ)
      (Quotient.mk _ (principalArthurParameter hσ I))

/-- The principal Arthur parameter is bounded. -/
example : (principalArthurParameter hσ I).IsBounded := by
  have := neZero_natCard_range (k := ℂ) hσ
  rw [principalArthurParameter, AdmissibleParameter.isBounded_coprodSL2_iff]
  exact AdmissibleParameter.isTempered_standard

/-- If `n ≥ 2` and `‖w‖ > 1` for some `w`, then the associated Langlands parameter of the principal
Arthur parameter of `GLₙ` defines an Arthur parameter which is not bounded. -/
example (hd : d ≠ 0) {w : W} (hw : 1 < ((norm w).val : ℝ)) :
    ¬((principalArthurParameter hσ I).admissibleParameter (Complex.ofRealSqrtHom.comp norm)
      hχ).toArthurParameter.IsBounded := by
  rw [AdmissibleParameter.isBounded_toArthurParameter_iff, AdmissibleParameter.isTempered_iff]
  intro hc
  -- In `GL_{d+1}(ℂ)` the parameter is the sum of the characters `w ↦ √‖w‖ ^ (d - 2 * i)`.
  let χ : W →* (Fin (d + 1) → ℂˣ) := MonoidHom.pi fun i ↦
    (zpowGroupHom (d - 2 * i : ℤ)).comp (Complex.ofRealSqrtHom.comp norm).toMonoidHom
  have ht : (CrossedCocycle.equivMonoidHom.symm
      (Matrix.GeneralLinearGroup.diagonal.comp χ)).IsTempered := by
    rw [CrossedCocycle.isTempered_iff]
    convert hc.closure_range_comp
      (map_continuous (GeneralLinear.pointsContinuousMulEquiv (k := ℂ) (R := ℂ) (d + 1))) using 3
    ext1 w
    rw [Function.comp_apply, GeneralLinear.pointsContinuousMulEquiv_apply,
      pointsMulEquiv_left_admissibleParameter_principalArthurParameter,
      CrossedCocycle.equivMonoidHom_symm_apply, MonoidHom.comp_apply]
    exact congrArg _ (funext fun i ↦ by simp [χ])
  have h1 : 1 < √((norm w).val : ℝ) ^ d :=
    one_lt_pow₀ (Real.lt_sqrt_of_sq_lt (by simpa using hw)) hd
  refine h1.ne' ?_
  simpa [χ, abs_of_nonneg] using CrossedCocycle.isTempered_diagonal_iff.mp ht 0 w

end Complex

section WeilGroup

open TauCeti.ClassFieldTheory

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {H : _root_.CommHopfAlgCat.{0} ℂ} {σ : WeilGroup K →* Aut H} [Finite σ.range]

/-- For the Weil group of a nonarchimedean local field and its inertia group, the positive square
root of the norm defines the associated Langlands parameter `φ_ψ (x) = ψ (x, d(w))`. -/
example (ψ : ArthurParameter σ (weilAbsNorm K).ker) :
    ∃ φ : AdmissibleParameter σ (weilAbsNorm K).ker,
      ∀ x, φ x = ψ (x, normDiagonal (weilAbsNorm K x.1)) :=
  ⟨_, ψ.admissibleParameter_ofRealSqrtHom_apply (weilAbsNorm K) <|
    (Set.finite_singleton 1).subset <| Set.image_subset_iff.mpr fun w hw ↦ by
      simp [show weilAbsNorm K w = 1 from MonoidHom.mem_ker.mp hw]⟩

end WeilGroup

end TauCeti.Examples
