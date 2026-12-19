/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Analytic.DilationEquation.ConstantReduction.Basic
public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Matrix
public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Rescale
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map

/-!
# Nonresonant constant reduction for holomorphic germs

Under positive-degree nonresonance of `A(0)`, the dilation equation reduces a matrix `A` of
holomorphic germs to its constant system `A(0)`. Existence uses `‖q‖ < 1`. The value at zero
determines a solution uniquely.
-/

public noncomputable section

open scoped Manifold Topology
open CategoryTheory Filter Matrix

namespace Matrix

open TauCeti TauCeti.holomorphicStructureSheaf

section StalkAnalytic

open scoped Matrix.Norms.Operator

variable {ι : Type*} [Fintype ι]

/-- The germ of `H(qz) A(0)` at `0`, computed from representatives of `H` and of `A(0)`. -/
private theorem toFilterGerm_rescale_mul_eval (q : ℂˣ)
    {A H_mat : Matrix ι ι ↑((holomorphicStructureSheaf 𝓘(ℂ) ℂ).presheaf.stalk (0 : ℂ))}
    {F H : ℂ → Matrix ι ι ℂ}
    (hF₀ : ∀ i j : ι, F 0 i j = eval 𝓘(ℂ) ℂ (0 : ℂ) (A i j))
    (hH : ∀ i j (l : Filter ℂ) (hl : l ≤ 𝓝 0),
      toFilterGerm 𝓘(ℂ) ℂ 0 l hl (H_mat i j) = (fun z ↦ H z i j))
    (i j : ι) :
    toFilterGerm 𝓘(ℂ) ℂ 0 (𝓝 0) le_rfl
      ((H_mat.map (holomorphicStructureSheaf.rescale q).toRingEquiv.toRingHom *
        (A.map (eval 𝓘(ℂ) ℂ (0 : ℂ))).map
          (algebraMap ℂ ↑((holomorphicStructureSheaf 𝓘(ℂ) ℂ).presheaf.stalk (0 : ℂ)))) i j) =
      (fun z ↦ (H ((q : ℂ) * z) * F 0) i j) := by
  refine toFilterGerm_matrix_mul le_rfl (F := fun z ↦ H ((q : ℂ) * z)) (G := fun _ ↦ F 0)
    (fun i k ↦ ?_) (fun k j ↦ ?_) i j
  · -- The entries of the rescaled matrix are the germs of `z ↦ H (q * z)`.
    have hr : (holomorphicStructureSheaf.rescale q).toRingEquiv.toRingHom (H_mat i k) =
        holomorphicStructureSheaf.rescale q (H_mat i k) := by
      simp only [RingEquiv.coe_toRingHom, AlgEquiv.coe_toRingEquiv]
    rw [Matrix.map_apply, hr, toFilterGerm_nhds_rescale q (H_mat i k), hH i k (𝓝 0) le_rfl,
      Germ.coe_compTendsto]
    -- The composite germ is by definition the germ of `z ↦ H (q * z) i k`.
    rfl
  · -- The entries of the constant matrix are constant germs.
    rw [Matrix.map_apply, Matrix.map_apply, toFilterGerm_algebraMap_stalk, hF₀ k j]
    -- The constant germ is by definition the germ of the constant function `fun _ ↦ F 0 k j`.
    rfl

private theorem stalk_gauge_eq_iff_eventually_comp_mul (q : ℂˣ)
    {A H_mat : Matrix ι ι ↑((holomorphicStructureSheaf 𝓘(ℂ) ℂ).presheaf.stalk (0 : ℂ))}
    {F H : ℂ → Matrix ι ι ℂ}
    (hF : ∀ i j (l : Filter ℂ) (hl : l ≤ 𝓝 0),
      toFilterGerm 𝓘(ℂ) ℂ 0 l hl (A i j) = (fun z ↦ F z i j))
    (hH : ∀ i j (l : Filter ℂ) (hl : l ≤ 𝓝 0),
      toFilterGerm 𝓘(ℂ) ℂ 0 l hl (H_mat i j) = (fun z ↦ H z i j)) :
    H_mat.map (holomorphicStructureSheaf.rescale q).toRingEquiv.toRingHom *
        (A.map (eval 𝓘(ℂ) ℂ (0 : ℂ))).map
          (algebraMap ℂ ↑((holomorphicStructureSheaf 𝓘(ℂ) ℂ).presheaf.stalk (0 : ℂ))) =
        A * H_mat ↔
      ∀ᶠ z in 𝓝 (0 : ℂ), H ((q : ℂ) * z) * F 0 = F z * H z := by
  have hF₀ (i j : ι) : F 0 i j = eval 𝓘(ℂ) ℂ (0 : ℂ) (A i j) :=
    (eval_eq_of_toFilterGerm_eq (hF i j (𝓝 0) le_rfl)).symm
  have hLHS (i j : ι) := toFilterGerm_rescale_mul_eval q hF₀ hH i j
  have hRHS (i j : ι) := toFilterGerm_matrix_mul le_rfl (fun i j ↦ hF i j (𝓝 0) le_rfl)
    (fun i j ↦ hH i j (𝓝 0) le_rfl) i j
  rw [← Matrix.ext_iff]
  constructor
  · intro heq
    have hentry (i j : ι) : ∀ᶠ z in 𝓝 (0 : ℂ), (H ((q : ℂ) * z) * F 0) i j = (F z * H z) i j := by
      have h' := congrArg (toFilterGerm 𝓘(ℂ) ℂ 0 (𝓝 0) le_rfl) (heq i j)
      rw [hLHS, hRHS, Germ.coe_eq] at h'
      exact h'
    filter_upwards [Filter.eventually_all.mpr fun i ↦
      Filter.eventually_all.mpr (hentry i)] with z hz
    exact Matrix.ext hz
  · intro heq i j
    apply toFilterGerm_nhds_injective 0
    rw [hLHS, hRHS, Germ.coe_eq]
    exact heq.mono fun z hz ↦ congrFun (congrFun hz i) j

/-- Let `A`, `H₁` and `H₂` be matrices of holomorphic germs at zero. Under positive-degree
nonresonance of `A(0)`, the equations `σ(Hᵢ) * A(0) = A * Hᵢ` and `H₁(0) = H₂(0)` imply
`H₁ = H₂`, where `σ` rescales the variable by `q`. -/
theorem eq_of_holomorphic_gauge_of_nonresonant
    (A : Matrix ι ι ↑((holomorphicStructureSheaf 𝓘(ℂ) ℂ).presheaf.stalk (0 : ℂ))) (q : ℂˣ)
    (hres : ∀ m : ℕ, 0 < m →
      Function.Injective (fun X : Matrix ι ι ℂ ↦
        (q : ℂ) ^ m • (X * A.map (eval 𝓘(ℂ) ℂ (0 : ℂ))) - A.map (eval 𝓘(ℂ) ℂ (0 : ℂ)) * X))
    {H₁ H₂ : Matrix ι ι ↑((holomorphicStructureSheaf 𝓘(ℂ) ℂ).presheaf.stalk (0 : ℂ))}
    (h₀ : H₁.map (eval 𝓘(ℂ) ℂ (0 : ℂ)) = H₂.map (eval 𝓘(ℂ) ℂ (0 : ℂ)))
    (h₁ : H₁.map (holomorphicStructureSheaf.rescale q).toRingEquiv.toRingHom *
        (A.map (eval 𝓘(ℂ) ℂ (0 : ℂ))).map
          (algebraMap ℂ ↑((holomorphicStructureSheaf 𝓘(ℂ) ℂ).presheaf.stalk (0 : ℂ))) =
      A * H₁)
    (h₂ : H₂.map (holomorphicStructureSheaf.rescale q).toRingEquiv.toRingHom *
        (A.map (eval 𝓘(ℂ) ℂ (0 : ℂ))).map
          (algebraMap ℂ ↑((holomorphicStructureSheaf 𝓘(ℂ) ℂ).presheaf.stalk (0 : ℂ))) =
      A * H₂) :
    H₁ = H₂ := by
  let _ := Classical.decEq ι
  obtain ⟨F, hFan, hF, hF₀⟩ := exists_analyticAt_matrix_toFilterGerm_eq (0 : ℂ) A
  obtain ⟨G₁, hG₁an, hG₁, hG₁₀⟩ := exists_analyticAt_matrix_toFilterGerm_eq (0 : ℂ) H₁
  obtain ⟨G₂, hG₂an, hG₂, hG₂₀⟩ := exists_analyticAt_matrix_toFilterGerm_eq (0 : ℂ) H₂
  have heq₁ := (stalk_gauge_eq_iff_eventually_comp_mul q hF hG₁).mp h₁
  have heq₂ := (stalk_gauge_eq_iff_eventually_comp_mul q hF hG₂).mp h₂
  have h0' : G₁ 0 = G₂ 0 := hG₁₀.trans (h₀.trans hG₂₀.symm)
  have hres' : ∀ m : ℕ, 0 < m →
      Function.Injective (fun X : Matrix ι ι ℂ ↦ (q : ℂ) ^ m • (X * F 0) - F 0 * X) := by
    simpa only [hF₀] using hres
  have hgerm := AnalyticAt.eventuallyEq_of_comp_mul_mul_eq_mul hFan hG₁an hG₂an hres' h0' heq₁ heq₂
  ext i j
  apply toFilterGerm_nhds_injective 0
  rw [hG₁ i j (𝓝 0) le_rfl, hG₂ i j (𝓝 0) le_rfl, Germ.coe_eq]
  exact hgerm.mono fun z hz ↦ congrFun (congrFun hz i) j

namespace GeneralLinearGroup

variable [DecidableEq ι]

/-- **Nonresonant constant reduction over the holomorphic stalk**: for `‖q‖ < 1`, any
holomorphically invertible system `A` whose constant term `A(0)` satisfies positive-degree
nonresonance is gauge equivalent by a holomorphically invertible matrix `H` with `H(0) = 1` to
the constant system `A(0)`. -/
theorem exists_holomorphic_gauge_of_nonresonant
    (A : GL ι ↑((holomorphicStructureSheaf 𝓘(ℂ) ℂ).presheaf.stalk (0 : ℂ))) (q : ℂˣ)
    (hq : ‖(q : ℂ)‖ < 1)
    (hres : ∀ m : ℕ, 0 < m →
      Function.Bijective (fun X : Matrix ι ι ℂ ↦
        (q : ℂ) ^ m • (X * A.val.map (eval 𝓘(ℂ) ℂ (0 : ℂ))) -
          A.val.map (eval 𝓘(ℂ) ℂ (0 : ℂ)) * X)) :
    ∃ H : GL ι ↑((holomorphicStructureSheaf 𝓘(ℂ) ℂ).presheaf.stalk (0 : ℂ)),
      H.val.map (eval 𝓘(ℂ) ℂ (0 : ℂ)) = 1 ∧
      map (holomorphicStructureSheaf.rescale q).toRingEquiv.toRingHom H *
          map (algebraMap ℂ ↑((holomorphicStructureSheaf 𝓘(ℂ) ℂ).presheaf.stalk (0 : ℂ)))
            (map (eval 𝓘(ℂ) ℂ (0 : ℂ)) A) =
        A * H := by
  have _ : CompleteSpace (Matrix ι ι ℂ) := FiniteDimensional.completeSpace ℂ (Matrix ι ι ℂ)
  obtain ⟨F, hFan, hF, hF₀⟩ := exists_analyticAt_matrix_toFilterGerm_eq (0 : ℂ) A.val
  have hF₀_unit : IsUnit (F 0) := by
    rw [hF₀, ← val_map_apply]
    exact (map (eval 𝓘(ℂ) ℂ (0 : ℂ)) A).isUnit
  have hres' : ∀ m : ℕ, 0 < m →
      Function.Bijective (fun X : Matrix ι ι ℂ ↦ (q : ℂ) ^ m • (X * F 0) - F 0 * X) := by
    simpa only [hF₀] using hres
  obtain ⟨Hfun, hHan, hH₀, hHeq, -, -⟩ :=
    AnalyticAt.exists_comp_mul_mul_eq_mul hFan hF₀_unit hq hres'
  obtain ⟨Hmat, hH, hHmat₀⟩ := exists_matrix_toFilterGerm_eq_of_analyticAt hHan
  have hdet : IsUnit Hmat.det := by
    rw [isUnit_stalk_iff, RingHom.map_det, RingHom.mapMatrix_apply, hHmat₀, hH₀, det_one]
    exact one_ne_zero
  refine ⟨mk'' Hmat hdet, hHmat₀.trans hH₀, Units.ext ?_⟩
  rw [Units.val_mul, val_map_apply, val_mk'', Units.val_mul, val_map_apply, val_map_apply]
  exact (stalk_gauge_eq_iff_eventually_comp_mul q hF hH).mpr hHeq

end GeneralLinearGroup

end StalkAnalytic

end Matrix
