/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Meromorphic.RegularSingular.Basic
public import TauCeti.Analysis.Meromorphic.Shearing
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Analytic.DilationEquation.ConstantReduction
import TauCeti.Analysis.Normed.Field.ZPowers
import TauCeti.LinearAlgebra.Matrix.Resonance

/-!
# Constant reduction of regular singular q-difference systems

For `0 < |q| < 1`, every regular singular `q`-difference system over `ℂ({z})` is meromorphically
gauge equivalent to an invertible constant system `C ∈ GLₙ(ℂ)` whose eigenvalues lie in the
half-open fundamental annulus `|q| < |a| ≤ 1`, including when `C` has repeated eigenvalues or
nontrivial Jordan blocks.

The reduction combines two steps:
1. A shearing gauge (`Matrix.GeneralLinearGroup.exists_shear_forall_charpoly_roots_norm_mem_Ioc`)
   places the characteristic roots of the constant term inside `|q| < |a| ≤ 1`.
2. In that annulus the positive-degree operators `X ↦ q^m X C - C X` are bijective, so
   nonresonant convergent constant reduction (`AnalyticAt.exists_comp_mul_mul_eq_mul`) produces a
   holomorphically invertible gauge from `C` to the sheared system, unique once its value at zero
   is prescribed.

Consequently, a local `q`-difference module over `ℂ({z})` is regular singular precisely when it
is isomorphic to the realization of a constant system.

## References

* J. Sauloy, *Systèmes aux q-différences singuliers réguliers : classification, matrice de
  connexion et monodromie*, Ann. Inst. Fourier **50** (2000), §§1.1.1 and 1.1.3–1.1.4.
* J. Sauloy, *Galois theory of fuchsian q-difference equations*, Ann. Sci. ÉNS **36** (2003),
  §2.1.
-/

public noncomputable section

open scoped Manifold Topology
open CategoryTheory Filter Matrix

namespace Matrix

open TauCeti TauCeti.holomorphicStructureSheaf

section Nonresonance

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- If every eigenvalue of `C` lies in the fundamental annulus `‖q‖ < ‖a‖ ≤ 1`, then the
constant-reduction operator `X ↦ q ^ m • (X * C) - C * X` is bijective for every `m > 0`. -/
theorem bijective_constReduction_of_spectrum_norm_mem_Ioc {q : ℂˣ} (hq : ‖(q : ℂ)‖ < 1)
    {C : Matrix ι ι ℂ} (hC : ∀ a ∈ spectrum ℂ C, ‖a‖ ∈ Set.Ioc ‖(q : ℂ)‖ 1)
    {m : ℕ} (hm : 0 < m) :
    Function.Bijective (fun X : Matrix ι ι ℂ ↦ (q : ℂ) ^ m • (X * C) - C * X) := by
  have hdisj : Disjoint (spectrum ℂ C) (spectrum ℂ ((q ^ m : ℂˣ) • C)) := by
    rw [Set.disjoint_left, spectrum.unit_smul_eq_smul]
    rintro _ hb ⟨a, ha, rfl⟩
    have hq₀ : 0 ≤ ‖(q : ℂ)‖ := norm_nonneg _
    have hqm : ‖(q : ℂ)‖ ^ m ≤ ‖(q : ℂ)‖ := by
      simpa using pow_le_pow_of_le_one hq₀ hq.le hm
    have hnorm : ‖(q ^ m : ℂˣ) • a‖ ≤ ‖(q : ℂ)‖ := by
      simp only [Units.smul_def, Units.val_pow_eq_pow_val, smul_eq_mul, norm_mul, norm_pow]
      exact (mul_le_mul_of_nonneg_right hqm (norm_nonneg a)).trans
        (by simpa using mul_le_of_le_one_right hq₀ (hC a ha).2)
    exact (hC _ hb).1.not_ge hnorm
  have hbij := (bijective_sylvesterMap_iff C ((q ^ m : ℂˣ) • C)).mpr hdisj
  have heq : (fun X : Matrix ι ι ℂ ↦ (q : ℂ) ^ m • (X * C) - C * X) =
      Neg.neg ∘ sylvesterMap C ((q ^ m : ℂˣ) • C) := by
    ext X i j
    simp [sylvesterMap_apply, Units.smul_def]
  rw [heq]
  exact neg_involutive.bijective.comp hbij

end Nonresonance

section StalkAnalytic

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {ι : Type*} [Fintype ι]

private theorem exists_analyticAt_matrix_of_stalk [DecidableEq ι]
    (M : Matrix ι ι ↑((holomorphicStructureSheaf 𝓘(ℂ) ℂ).presheaf.stalk (0 : ℂ))) :
    ∃ F : ℂ → Matrix ι ι ℂ, AnalyticAt ℂ F 0 ∧
      (∀ i j (l : Filter ℂ) (hl : l ≤ 𝓝 0),
        toFilterGerm 𝓘(ℂ) ℂ 0 l hl (M i j) = (fun z ↦ F z i j)) ∧
      F 0 = M.map (eval 𝓘(ℂ) ℂ (0 : ℂ)) := by
  choose f hf hfs using fun i j ↦ exists_toFilterGerm_eq_analyticAt 0 (M i j)
  let F (z : ℂ) : Matrix ι ι ℂ := ∑ i, ∑ j, f i j z • Matrix.single i j (1 : ℂ)
  have hFentry (z : ℂ) (i j : ι) : F z i j = f i j z := by
    simp [F, Matrix.sum_apply, Matrix.single_apply, ite_and]
  have hFan : AnalyticAt ℂ F 0 :=
    Finset.analyticAt_fun_sum _ fun i _ ↦ Finset.analyticAt_fun_sum _ fun j _ ↦
      (hf i j).smul analyticAt_const
  refine ⟨F, hFan, fun i j l hl ↦ ?_, Matrix.ext fun i j ↦ ?_⟩
  · simpa only [hFentry] using hfs i j l hl
  · rw [hFentry, Matrix.map_apply, eval_eq_of_toFilterGerm_eq (hfs i j (𝓝 0) le_rfl)]

private theorem exists_stalk_matrix_of_analyticAt [DecidableEq ι] (H : ℂ → Matrix ι ι ℂ)
    (hH : AnalyticAt ℂ H 0) :
    ∃ M : Matrix ι ι ↑((holomorphicStructureSheaf 𝓘(ℂ) ℂ).presheaf.stalk (0 : ℂ)),
      (∀ i j (l : Filter ℂ) (hl : l ≤ 𝓝 0),
        toFilterGerm 𝓘(ℂ) ℂ 0 l hl (M i j) = (fun z ↦ H z i j)) ∧
      M.map (eval 𝓘(ℂ) ℂ (0 : ℂ)) = H 0 := by
  let entry (i j : ι) : Matrix ι ι ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have h_entryAn (i j : ι) : AnalyticAt ℂ (fun z ↦ H z i j) 0 :=
    (entry i j).toContinuousLinearMap.analyticAt (H 0) |>.comp hH
  choose m hm using fun i j ↦ exists_toFilterGerm_eq_of_analyticAt (h_entryAn i j)
  refine ⟨Matrix.of m, fun i j l hl ↦ hm i j l hl, Matrix.ext fun i j ↦ ?_⟩
  exact eval_eq_of_toFilterGerm_eq (hm i j (𝓝 0) le_rfl)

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
  rw [Matrix.mul_apply, map_sum]
  have hsum :
      (∑ k : ι, toFilterGerm 𝓘(ℂ) ℂ 0 (𝓝 0) le_rfl
          ((H_mat.map (holomorphicStructureSheaf.rescale q).toRingEquiv.toRingHom) i k *
            ((A.map (eval 𝓘(ℂ) ℂ (0 : ℂ))).map (algebraMap ℂ _)) k j)) =
        Germ.coeRingHom (𝓝 (0 : ℂ)) (∑ k : ι, fun z ↦ H ((q : ℂ) * z) i k * F 0 k j) := by
    rw [map_sum (Germ.coeRingHom (𝓝 (0 : ℂ)))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hr : (holomorphicStructureSheaf.rescale q).toRingEquiv.toRingHom (H_mat i k) =
        holomorphicStructureSheaf.rescale q (H_mat i k) := rfl
    rw [map_mul, Matrix.map_apply, Matrix.map_apply, Matrix.map_apply,
      toFilterGerm_algebraMap_stalk, hr, toFilterGerm_nhds_rescale q (H_mat i k),
      hH i k (𝓝 0) le_rfl, Germ.coe_compTendsto, hF₀ k j]
    rfl
  refine hsum.trans ?_
  rw [Germ.coe_coeRingHom, Germ.coe_eq]
  exact .of_forall fun z ↦ by simp [Matrix.mul_apply]

private theorem toFilterGerm_mul
    {A H_mat : Matrix ι ι ↑((holomorphicStructureSheaf 𝓘(ℂ) ℂ).presheaf.stalk (0 : ℂ))}
    {F H : ℂ → Matrix ι ι ℂ}
    (hF : ∀ i j (l : Filter ℂ) (hl : l ≤ 𝓝 0),
      toFilterGerm 𝓘(ℂ) ℂ 0 l hl (A i j) = (fun z ↦ F z i j))
    (hH : ∀ i j (l : Filter ℂ) (hl : l ≤ 𝓝 0),
      toFilterGerm 𝓘(ℂ) ℂ 0 l hl (H_mat i j) = (fun z ↦ H z i j))
    (i j : ι) :
    toFilterGerm 𝓘(ℂ) ℂ 0 (𝓝 0) le_rfl ((A * H_mat) i j) = (fun z ↦ (F z * H z) i j) := by
  rw [Matrix.mul_apply, map_sum]
  have hsum :
      (∑ k : ι, toFilterGerm 𝓘(ℂ) ℂ 0 (𝓝 0) le_rfl (A i k * H_mat k j)) =
        Germ.coeRingHom (𝓝 (0 : ℂ)) (∑ k : ι, fun z ↦ F z i k * H z k j) := by
    rw [map_sum (Germ.coeRingHom (𝓝 (0 : ℂ)))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, hF i k (𝓝 0) le_rfl, hH k j (𝓝 0) le_rfl]
    rfl
  refine hsum.trans ?_
  rw [Germ.coe_coeRingHom, Germ.coe_eq]
  exact .of_forall fun z ↦ by simp [Matrix.mul_apply]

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
  have hRHS (i j : ι) := toFilterGerm_mul hF hH i j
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

/-- Uniqueness of a holomorphic gauge from a constant matrix to a holomorphically regular system
under positive-degree nonresonance. -/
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
  obtain ⟨F, hFan, hF, hF₀⟩ := exists_analyticAt_matrix_of_stalk A
  obtain ⟨G₁, hG₁an, hG₁, hG₁₀⟩ := exists_analyticAt_matrix_of_stalk H₁
  obtain ⟨G₂, hG₂an, hG₂, hG₂₀⟩ := exists_analyticAt_matrix_of_stalk H₂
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
  obtain ⟨F, hFan, hF, hF₀⟩ := exists_analyticAt_matrix_of_stalk A.val
  have hF₀_unit : IsUnit (F 0) := by
    rw [hF₀, ← val_map_apply]
    exact (map (eval 𝓘(ℂ) ℂ (0 : ℂ)) A).isUnit
  have hres' : ∀ m : ℕ, 0 < m →
      Function.Bijective (fun X : Matrix ι ι ℂ ↦ (q : ℂ) ^ m • (X * F 0) - F 0 * X) := by
    simpa only [hF₀] using hres
  obtain ⟨Hfun, hHan, hH₀, hHeq, -, -⟩ :=
    AnalyticAt.exists_comp_mul_mul_eq_mul hFan hF₀_unit hq hres'
  obtain ⟨Hmat, hH, hHmat₀⟩ := exists_stalk_matrix_of_analyticAt Hfun hHan
  have hdet : IsUnit Hmat.det := by
    rw [isUnit_stalk_iff, RingHom.map_det, RingHom.mapMatrix_apply, hHmat₀, hH₀, det_one]
    exact one_ne_zero
  have hmk : (mk'' Hmat hdet : Matrix ι ι _) = Hmat := rfl
  refine ⟨mk'' Hmat hdet, hHmat₀.trans hH₀, Units.ext ?_⟩
  rw [Units.val_mul, val_map_apply, hmk, Units.val_mul, val_map_apply, val_map_apply]
  exact (stalk_gauge_eq_iff_eventually_comp_mul q hF hH).mpr hHeq

/-- **Constant reduction of a holomorphically invertible system**: for `‖q‖ < 1`, every
holomorphically invertible system at zero is meromorphically gauge equivalent to a constant
matrix `C ∈ GL ι ℂ` whose spectrum lies in the fundamental annulus `‖q‖ < ‖a‖ ≤ 1`. -/
theorem exists_gauge_const_of_norm_lt_one
    (A : GL ι ↑((holomorphicStructureSheaf 𝓘(ℂ) ℂ).presheaf.stalk (0 : ℂ))) (q : ℂˣ)
    (hq : ‖(q : ℂ)‖ < 1) :
    ∃ (G : GL ι (meromorphicGerms ℂ 0)) (C : GL ι ℂ),
      map (meromorphicGerms.rescale q).toRingEquiv.toRingHom G *
          map (toMeromorphicGerms (0 : ℂ)) A =
        map (algebraMap ℂ (meromorphicGerms ℂ 0)) C * G ∧
          ∀ a ∈ spectrum ℂ C.val, ‖a‖ ∈ Set.Ioc ‖(q : ℂ)‖ 1 := by
  obtain ⟨G₁, B, hG₁, hroots⟩ := A.exists_shear_forall_charpoly_roots_norm_mem_Ioc q hq
  let C : GL ι ℂ := map (eval 𝓘(ℂ) ℂ (0 : ℂ)) B
  have hspec : ∀ a ∈ spectrum ℂ C.val, ‖a‖ ∈ Set.Ioc ‖(q : ℂ)‖ 1 := by
    intro a ha
    refine hroots a ((Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mpr ?_)
    exact Matrix.mem_spectrum_iff_isRoot_charpoly.mp ha
  obtain ⟨H, -, hH⟩ := exists_holomorphic_gauge_of_nonresonant B q hq
    (fun _ hm ↦ bijective_constReduction_of_spectrum_norm_mem_Ioc hq hspec hm)
  have hH_K : map (meromorphicGerms.rescale q).toRingEquiv.toRingHom
        (map (toMeromorphicGerms (0 : ℂ)) H) *
      map (algebraMap ℂ (meromorphicGerms ℂ 0)) C =
      map (toMeromorphicGerms (0 : ℂ)) B * map (toMeromorphicGerms (0 : ℂ)) H := by
    have h1 : map (meromorphicGerms.rescale q).toRingEquiv.toRingHom
          (map (toMeromorphicGerms (0 : ℂ)) H) =
        map (toMeromorphicGerms (0 : ℂ))
          (map (holomorphicStructureSheaf.rescale q).toRingEquiv.toRingHom H) := by
      ext i j
      simp
    have h2 : map (toMeromorphicGerms (0 : ℂ))
          (map (algebraMap ℂ ↑((holomorphicStructureSheaf 𝓘(ℂ) ℂ).presheaf.stalk (0 : ℂ))) C) =
        map (algebraMap ℂ (meromorphicGerms ℂ 0)) C := by
      ext i j
      simp
    rw [h1, ← h2, ← map_mul, hH, map_mul]
  have hHinv_K : map (meromorphicGerms.rescale q).toRingEquiv.toRingHom
        (map (toMeromorphicGerms (0 : ℂ)) H)⁻¹ *
      map (toMeromorphicGerms (0 : ℂ)) B =
      map (algebraMap ℂ (meromorphicGerms ℂ 0)) C * (map (toMeromorphicGerms (0 : ℂ)) H)⁻¹ := by
    have h := congrArg (fun X ↦
      (map (meromorphicGerms.rescale q).toRingEquiv.toRingHom
        (map (toMeromorphicGerms (0 : ℂ)) H))⁻¹ *
          X * (map (toMeromorphicGerms (0 : ℂ)) H)⁻¹) hH_K
    rw [← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul, mul_assoc, mul_assoc,
      mul_inv_cancel, mul_one, ← map_inv] at h
    exact h.symm
  refine ⟨(map (toMeromorphicGerms (0 : ℂ)) H)⁻¹ * G₁, C, ?_, hspec⟩
  rw [map_mul, mul_assoc, hG₁, ← mul_assoc, hHinv_K, mul_assoc]

end GeneralLinearGroup

end StalkAnalytic

end Matrix

namespace TauCeti

open holomorphicStructureSheaf

namespace MatrixDifferenceSystem

/-- The constant `q`-difference system with coefficient matrix `C ∈ GLₙ(ℂ)` over `ℂ({z})`. -/
@[expose] def ofConstant (q : ℂˣ) {n : ℕ} (C : GL (Fin n) ℂ) :
    MatrixDifferenceSystem (meromorphicGerms.rescale q).toRingEquiv.toRingHom :=
  ⟨n, GeneralLinearGroup.map (algebraMap ℂ (meromorphicGerms ℂ 0)) C⟩

@[simp] theorem ofConstant_size (q : ℂˣ) {n : ℕ} (C : GL (Fin n) ℂ) :
    (ofConstant q C).size = n := (rfl)

@[simp] theorem ofConstant_matrix (q : ℂˣ) {n : ℕ} (C : GL (Fin n) ℂ) :
    (ofConstant q C).matrix = GeneralLinearGroup.map (algebraMap ℂ (meromorphicGerms ℂ 0)) C :=
  (rfl)

/-- Every constant `q`-difference system is regular singular at zero. -/
theorem isRegularSingular_ofConstant (q : ℂˣ) {n : ℕ} (C : GL (Fin n) ℂ) :
    (ofConstant q C).toFrobeniusModule.IsRegularSingular := by
  refine FrobeniusModuleCat.hasInvariantLattice_of_systemMatrix_eq_map
    (ρ := (holomorphicStructureSheaf.rescale q).toRingEquiv) (toMeromorphicGerms_rescale q)
    (Pi.basisFun (meromorphicGerms ℂ 0) (Fin n))
    (GeneralLinearGroup.map (algebraMap ℂ _) C) ?_
  have hsys := (ofConstant q C).systemMatrix_toFrobeniusModule
  dsimp only [ofConstant] at hsys ⊢
  refine hsys.trans ?_
  ext i j
  simp [GeneralLinearGroup.map_apply]

/-- For `‖q‖ < 1`, every regular singular matrix system over `ℂ({z})` is meromorphically gauge
equivalent to a constant system whose eigenvalues lie in `‖q‖ < ‖a‖ ≤ 1`. -/
theorem exists_gauge_ofConstant_of_isRegularSingular {q : ℂˣ} (hq : ‖(q : ℂ)‖ < 1)
    (A : MatrixDifferenceSystem (meromorphicGerms.rescale q).toRingEquiv.toRingHom)
    (hA : A.toFrobeniusModule.IsRegularSingular) :
    ∃ (G : GL (Fin A.size) (meromorphicGerms ℂ 0)) (C : GL (Fin A.size) ℂ),
      A.gauge G = ofConstant q C ∧ ∀ a ∈ spectrum ℂ C.val, ‖a‖ ∈ Set.Ioc ‖(q : ℂ)‖ 1 := by
  obtain ⟨G₁, B, hB⟩ :=
    (A.hasInvariantLattice_toFrobeniusModule_iff
      (τ := (meromorphicGerms.rescale q).toRingEquiv)
      (ρ := (holomorphicStructureSheaf.rescale q).toRingEquiv)
      (toMeromorphicGerms_rescale q)).mp hA
  obtain ⟨G₂, C, hG₂, hspec⟩ := GeneralLinearGroup.exists_gauge_const_of_norm_lt_one B q hq
  have hB' : GeneralLinearGroup.map (meromorphicGerms.rescale q).toRingEquiv.toRingHom G₁ *
      A.matrix * G₁⁻¹ =
      GeneralLinearGroup.map (toMeromorphicGerms (0 : ℂ)) B := hB
  have hm : (A.gauge (G₂ * G₁)).matrix =
      GeneralLinearGroup.map (algebraMap ℂ (meromorphicGerms ℂ 0)) C := by
    rw [gauge_matrix, map_mul, _root_.mul_inv_rev,
      ← mul_assoc (_ * A.matrix) G₁⁻¹ G₂⁻¹,
      mul_assoc (GeneralLinearGroup.map _ G₂) (GeneralLinearGroup.map _ G₁) A.matrix,
      mul_assoc (GeneralLinearGroup.map _ G₂) (_ * A.matrix) G₁⁻¹,
      hB', hG₂, mul_inv_cancel_right]
  exact ⟨G₂ * G₁, C, MatrixDifferenceSystem.ext rfl (heq_of_eq hm), hspec⟩

end MatrixDifferenceSystem

namespace FrobeniusModuleCat

/-- For `‖q‖ < 1`, every regular singular `q`-difference module over `ℂ({z})` is isomorphic to a
constant system whose eigenvalues lie in the fundamental annulus `‖q‖ < ‖a‖ ≤ 1`. -/
theorem exists_iso_ofConstant_of_isRegularSingular {q : ℂˣ} (hq : ‖(q : ℂ)‖ < 1)
    {M : FrobeniusModuleCat (meromorphicGerms.rescale q).toRingEquiv.toRingHom}
    (hM : M.IsRegularSingular) :
    ∃ (n : ℕ) (C : GL (Fin n) ℂ),
      (∀ a ∈ spectrum ℂ C.val, ‖a‖ ∈ Set.Ioc ‖(q : ℂ)‖ 1) ∧
        Nonempty (M ≅ (MatrixDifferenceSystem.ofConstant q C).toFrobeniusModule) := by
  have := hM.finiteDimensional
  let b := Module.finBasis (meromorphicGerms ℂ 0) M.carrier
  let A : MatrixDifferenceSystem (meromorphicGerms.rescale q).toRingEquiv.toRingHom :=
    ⟨Module.finrank (meromorphicGerms ℂ 0) M.carrier, M.systemMatrix b⟩
  have eA : A.toFrobeniusModule ≅ M := MatrixDifferenceSystem.realizationIso M b
  have hA : A.toFrobeniusModule.IsRegularSingular := (isRegularSingular_iff_of_iso eA).mpr hM
  obtain ⟨G, C, hgauge, hspec⟩ := A.exists_gauge_ofConstant_of_isRegularSingular hq hA
  let eG : A.toFrobeniusModule ≅ (MatrixDifferenceSystem.ofConstant q C).toFrobeniusModule :=
    ((MatrixDifferenceSystem.realization _).mapIso (A.gaugeIso G)).trans
      (eqToIso (congrArg MatrixDifferenceSystem.toFrobeniusModule hgauge))
  exact ⟨A.size, C, hspec, ⟨eA.symm.trans eG⟩⟩

/-- For `‖q‖ < 1`, a `q`-difference module over `ℂ({z})` is regular singular if and only if it
is isomorphic to a constant system with eigenvalues in `‖q‖ < ‖a‖ ≤ 1`. -/
theorem isRegularSingular_iff_exists_iso_ofConstant_norm_mem_Ioc {q : ℂˣ} (hq : ‖(q : ℂ)‖ < 1)
    (M : FrobeniusModuleCat (meromorphicGerms.rescale q).toRingEquiv.toRingHom) :
    M.IsRegularSingular ↔
      ∃ (n : ℕ) (C : GL (Fin n) ℂ),
        (∀ a ∈ spectrum ℂ C.val, ‖a‖ ∈ Set.Ioc ‖(q : ℂ)‖ 1) ∧
          Nonempty (M ≅ (MatrixDifferenceSystem.ofConstant q C).toFrobeniusModule) :=
  ⟨exists_iso_ofConstant_of_isRegularSingular hq, fun ⟨_, C, _, ⟨e⟩⟩ ↦
    (isRegularSingular_iff_of_iso e).mpr (MatrixDifferenceSystem.isRegularSingular_ofConstant q C)⟩

/-- For `‖q‖ < 1`, a `q`-difference module over `ℂ({z})` is regular singular if and only if it
is isomorphic to a constant system. -/
theorem isRegularSingular_iff_exists_iso_ofConstant {q : ℂˣ} (hq : ‖(q : ℂ)‖ < 1)
    (M : FrobeniusModuleCat (meromorphicGerms.rescale q).toRingEquiv.toRingHom) :
    M.IsRegularSingular ↔
      ∃ (n : ℕ) (C : GL (Fin n) ℂ),
        Nonempty (M ≅ (MatrixDifferenceSystem.ofConstant q C).toFrobeniusModule) :=
  ⟨fun hM ↦ let ⟨n, C, _, h⟩ := exists_iso_ofConstant_of_isRegularSingular hq hM; ⟨n, C, h⟩,
    fun ⟨_, C, ⟨e⟩⟩ ↦ (isRegularSingular_iff_of_iso e).mpr
      (MatrixDifferenceSystem.isRegularSingular_ofConstant q C)⟩

end FrobeniusModuleCat

end TauCeti
