/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Sphere
public import TauCeti.Geometry.Manifold.DifferentialForm.Quotient
public import TauCeti.Geometry.Manifold.Instances.HopfManifold
public import TauCeti.Geometry.Symplectic.Manifold.Kahler
public import TauCeti.Geometry.Symplectic.Manifold.Volume.Exact
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Normed.Module.Basic
import TauCeti.Geometry.Manifold.Diffeomorph.CohomologicalEquation

/-!
# The second de Rham cohomology of Hopf manifolds, and the Hopf surface is not Kähler

Let `E` be a finite-dimensional real inner product space, also a normed space over a normed
`ℝ`-algebra `𝕜` such as `ℂ`, and let `c` be a unit of `𝕜` with `‖c‖ ≠ 1`. The Hopf manifold
`X = (E ∖ {0}) / ⟨c⟩` (`TauCeti.HopfManifold E c`) is homeomorphic to `S¹ × Sⁿ`, where
`n + 1 = dim_ℝ E`. When `n ≥ 3` its second de Rham cohomology vanishes
(`TauCeti.HopfManifold.subsingleton_deRhamCohomology_two`), as does that of `S¹ × Sⁿ`.

The proof works on the infinite cyclic covering `q : E ∖ {0} → X`, whose deck group is generated
by the dilation `Φ v = c • v`. Let `ω` be a closed two-form on `X`.

* Since `E ∖ {0}` deformation retracts onto `Sⁿ`, it has no de Rham cohomology in degrees one and
  two (`TauCeti.subsingleton_deRhamCohomology_nonZero`). So `q^* ω = dα` for a one-form `α`.
* The pullback `q^* ω` is invariant under `Φ`, so `Φ^* α - α` is closed, hence `df` for a smooth
  function `f`.
* The function `τ v = log ‖v‖ / log ‖c‖` satisfies `τ (c • v) = τ v + 1`, so `f = g ∘ Φ - g` for a
  smooth function `g` (`Diffeomorph.exists_contMDiff_comp_sub_eq`). Then `α' = α - dg` is
  another primitive of `q^* ω`, invariant under `Φ` and hence under the whole deck group.
* An invariant form descends to `X` (`TauCeti.SmoothForm.descend`): `α' = q^* a`, and
  `q^* (da) = dα' = q^* ω`, so `ω = da` is exact.

For the **primary Hopf surface** `(ℂ² ∖ {0}) / (z ↦ 2z)` (`TauCeti.HopfSurface`), of real
dimension four, this gives `H²_dR = 0`
(`TauCeti.HopfSurface.subsingleton_deRhamCohomology_two`). On a compact boundaryless manifold of
positive dimension a symplectic form has a nonzero de Rham class
(`TauCeti.SmoothTwoForm.IsSymplectic.nontrivial_deRhamCohomology_two`), so the Hopf surface
carries no symplectic form (`TauCeti.HopfSurface.not_isSymplectic`), and in particular no Kähler
form for any almost complex structure (`TauCeti.HopfSurface.not_isKahler`). It is the standard
compact complex surface that is not Kähler.

## Main results

* `TauCeti.HopfManifold.subsingleton_deRhamCohomology_two`: `H²_dR(X) = 0` for a Hopf manifold of
  real dimension at least four.
* `TauCeti.HopfSurface.subsingleton_deRhamCohomology_two`: `H²_dR = 0` for the primary Hopf
  surface.
* `TauCeti.HopfSurface.not_isSymplectic`, `TauCeti.HopfSurface.not_isKahler`: the primary Hopf
  surface carries no symplectic form and no Kähler pair.

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter VI, (4.7) (the Hopf
  surface is not Kähler since `H²(X, ℝ) = 0`).
* D. Huybrechts, *Complex Geometry: An Introduction*, Springer, 2005, Example 2.1.4 and
  Section 3.1 (the Hopf manifolds are diffeomorphic to `S¹ × S²ⁿ⁻¹` and are not Kähler).
* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, GTM 82, Springer, 1982
  (de Rham cohomology of spheres and of quotients by discrete groups).
-/

public section

noncomputable section

open Module Set
open scoped ContDiff Manifold

namespace TauCeti

namespace HopfManifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedSpace 𝕜 E]
  [IsScalarTower ℝ 𝕜 E] [FiniteDimensional ℝ E] [Nontrivial E] {c : 𝕜ˣ} [Fact (‖(c : 𝕜)‖ ≠ 1)]

/-- The translation coordinate `τ v = log ‖v‖ / log ‖c‖` of the dilation by `c`. -/
private def logNormRatio (c : 𝕜ˣ) (v : {v : E // v ≠ 0}) : ℝ :=
  Real.log ‖(v : E)‖ / Real.log ‖(c : 𝕜)‖

omit [NormedAlgebra ℝ 𝕜] [InnerProductSpace ℝ E] [IsScalarTower ℝ 𝕜 E] [FiniteDimensional ℝ E]
  [Nontrivial E] in
/-- The dilation by `c` translates `τ v = log ‖v‖ / log ‖c‖` by one. -/
private theorem logNormRatio_smul (v : {v : E // v ≠ 0}) :
    logNormRatio c (c • v) = logNormRatio c v + 1 := by
  have hc : Real.log ‖(c : 𝕜)‖ ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one (norm_pos_iff.mpr c.ne_zero) Fact.out
  have hnorm : ‖((c • v : {v : E // v ≠ 0}) : E)‖ = ‖(c : 𝕜)‖ * ‖(v : E)‖ := by
    simpa using Units.norm_coe_zpow_smul c 1 v
  rw [logNormRatio, logNormRatio, hnorm,
    Real.log_mul (norm_ne_zero_iff.mpr c.ne_zero) (norm_ne_zero_iff.mpr v.property)]
  field_simp
  ring

omit [NormedAlgebra ℝ 𝕜] [NormedSpace 𝕜 E] [IsScalarTower ℝ 𝕜 E] [FiniteDimensional ℝ E]
  [Fact (‖(c : 𝕜)‖ ≠ 1)] in
/-- The translation coordinate is smooth, since the norm of an inner product space is smooth away
from the origin. -/
private theorem contMDiff_logNormRatio : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (logNormRatio (E := E) c) := by
  intro v
  have hv : (v : E) ≠ 0 := v.property
  have h : ContDiffAt ℝ ∞ (fun w : E ↦ Real.log ‖w‖ / Real.log ‖(c : 𝕜)‖) v :=
    ((contDiffAt_norm ℝ hv).log (norm_ne_zero_iff.mpr hv)).div_const _
  exact h.contMDiffAt.comp v (contMDiff_val_nonZero v)

/-- Pulling a form back to `E ∖ {0}` along the orbit projection gives a form invariant under the
dilation by `c`. -/
private theorem mpullback_smul_mpullback_quotientMk {k : ℕ}
    (φ : SmoothForm 𝓘(ℝ, E) (HopfManifold E c) ℝ k) :
    SmoothForm.mpullback (c • · : {v : E // v ≠ 0} → {v : E // v ≠ 0})
        (contMDiff_const_smul c)
        (SmoothForm.mpullback (mk E c) isLocalDiffeomorph_quotientMk.contMDiff φ) =
      SmoothForm.mpullback (mk E c) isLocalDiffeomorph_quotientMk.contMDiff φ := by
  rw [SmoothForm.mpullback_mpullback]
  exact SmoothForm.mpullback_congr _ _ (funext fun v ↦ mk_smul v) φ

omit [FiniteDimensional ℝ E] [Fact (‖(c : 𝕜)‖ ≠ 1)] in
/-- A form on `E ∖ {0}` invariant under the dilation by `c` is invariant under every element of
the deck group `⟨c⟩`. -/
private theorem mpullback_smul_eq_of_mpullback_smul_eq {k : ℕ}
    {α : SmoothForm 𝓘(ℝ, E) {v : E // v ≠ 0} ℝ k}
    (hα : SmoothForm.mpullback (c • ·) (contMDiff_const_smul c) α = α)
    (g : Subgroup.zpowers c) :
    SmoothForm.mpullback (g • ·) (contMDiff_const_smul g) α = α := by
  -- The elements of `𝕜ˣ` whose dilation preserves `α` form a subgroup containing `c`.
  have hs (h : 𝕜ˣ) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (h • · : {v : E // v ≠ 0} → {v : E // v ≠ 0}) :=
    contMDiff_const_smul h
  let S : Subgroup 𝕜ˣ :=
    { carrier := {h | SmoothForm.mpullback (h • ·) (hs h) α = α}
      mul_mem' := fun {a b} ha hb ↦ by
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        rw [SmoothForm.mpullback_congr (hs (a * b)) ((hs a).comp (hs b))
          (funext fun v ↦ mul_smul a b v),
          ← SmoothForm.mpullback_mpullback _ _ (hs b) (hs a), ha, hb]
      one_mem' := by
        simp only [Set.mem_ofPred_eq]
        rw [SmoothForm.mpullback_congr (hs 1) contMDiff_id (funext fun v ↦ one_smul _ v),
          SmoothForm.mpullback_id (I := 𝓘(ℝ, E)), LinearMap.id_apply]
      inv_mem' := fun {a} ha ↦ by
        simp only [Set.mem_ofPred_eq] at ha ⊢
        conv_lhs => rw [← ha]
        rw [SmoothForm.mpullback_mpullback _ _ (hs a⁻¹) (hs a),
          SmoothForm.mpullback_congr ((hs a).comp (hs a⁻¹)) contMDiff_id
            (funext fun v ↦ smul_inv_smul a v),
          SmoothForm.mpullback_id (I := 𝓘(ℝ, E)), LinearMap.id_apply] }
  have hS : Subgroup.zpowers c ≤ S := Subgroup.zpowers_le.mpr hα
  exact (SmoothForm.mpullback_congr _ _ (funext fun v ↦ Subgroup.smul_def g v) α).trans
    (hS g.property)

omit [FiniteDimensional ℝ E] in
/-- A one-form `α` on `E ∖ {0}` whose defect `Φ^* α - α` under the dilation `Φ` by `c` is exact
becomes `Φ`-invariant after subtracting an exact form `dη`: if `Φ^* α - α = df`, take for `η` a
solution `g` of the cohomological equation `g ∘ Φ - g = f`. -/
private theorem exists_mpullback_smul_sub_mextDeriv_eq
    {α : SmoothForm 𝓘(ℝ, E) {v : E // v ≠ 0} ℝ 1}
    (hγ : SmoothForm.mpullback (c • ·) (contMDiff_const_smul c) α - α ∈
      exactForms 𝓘(ℝ, E) {v : E // v ≠ 0} 1) :
    ∃ η : SmoothForm 𝓘(ℝ, E) {v : E // v ≠ 0} ℝ 0,
      SmoothForm.mpullback (c • ·) (contMDiff_const_smul c) (α - mextDerivₗ 𝓘(ℝ, E) 0 η) =
        α - mextDerivₗ 𝓘(ℝ, E) 0 η := by
  have hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (c • · : {v : E // v ≠ 0} → {v : E // v ≠ 0}) :=
    contMDiff_const_smul c
  obtain ⟨f, hf, hdf⟩ := exists_contMDiff_mextDeriv_eq_of_mem_exactForms 𝓘(ℝ, E) hγ
  -- Solve `g ∘ Φ - g = f` with the translation coordinate `τ v = log ‖v‖ / log ‖c‖`.
  obtain ⟨g, hg, hgf⟩ := Diffeomorph.exists_contMDiff_comp_sub_eq
    (Diffeomorph.constSmul 𝓘(ℝ, E) ∞ c) contMDiff_logNormRatio
    (fun v ↦ by rw [Diffeomorph.constSmul_apply, logNormRatio_smul]) hf
  let η : SmoothForm 𝓘(ℝ, E) {v : E // v ≠ 0} ℝ 0 :=
    ⟨RoughForm.ofFunction _ g, (isSmoothForm_ofFunction_iff.mpr hg).mem_smoothBundleForms⟩
  refine ⟨η, ?_⟩
  rw [← sub_eq_zero]
  have hη : SmoothForm.mpullback _ hΦ η - η = ⟨RoughForm.ofFunction _ f,
      (isSmoothForm_ofFunction_iff.mpr hf).mem_smoothBundleForms⟩ := by
    apply Subtype.ext
    ext x v
    have hx := congrFun hgf x
    simp only [Pi.sub_apply, Function.comp_apply, Diffeomorph.constSmul_apply] at hx
    simp [η, ← hx]
  have hdη : mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.mpullback _ hΦ η - η) =
      SmoothForm.mpullback _ hΦ α - α := by
    rw [hη]
    exact Subtype.ext (by rw [mextDerivₗ_apply]; exact hdf)
  rw [map_sub, ← SmoothForm.mextDerivₗ_mpullback]
  calc _ = (SmoothForm.mpullback _ hΦ α - α) - (mextDerivₗ 𝓘(ℝ, E) 0
        (SmoothForm.mpullback _ hΦ η) - mextDerivₗ 𝓘(ℝ, E) 0 η) := by abel
    _ = 0 := by rw [← map_sub, hdη, sub_self]

/-- **Closed two-forms on Hopf manifolds are exact.** On a Hopf manifold of real dimension at least
four, every closed two-form is the exterior derivative of a one-form. -/
private theorem mem_exactForms_two (hE : 4 ≤ finrank ℝ E)
    {φ : SmoothForm 𝓘(ℝ, E) (HopfManifold E c) ℝ 2} (hφ : φ ∈ closedForms _ _ 2) :
    φ ∈ exactForms 𝓘(ℝ, E) (HopfManifold E c) 2 := by
  have : Fact (finrank ℝ E = (finrank ℝ E - 1) + 1) := ⟨by omega⟩
  have hq : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (mk E c) := isLocalDiffeomorph_quotientMk.contMDiff
  -- The pullback `β = q^* φ` to `E ∖ {0}` is closed, hence exact: `β = dα`.
  set β := SmoothForm.mpullback (mk E c) hq φ with hβ_def
  have hβ : mextDerivₗ 𝓘(ℝ, E) 2 β = 0 := by
    rw [hβ_def, SmoothForm.mextDerivₗ_mpullback, (mem_closedForms_iff_mextDerivₗ_eq_zero _ φ).mp hφ,
      map_zero]
  have hβex : β ∈ exactForms 𝓘(ℝ, E) {v : E // v ≠ 0} 2 := by
    have := subsingleton_deRhamCohomology_nonZero (E := E) (n := finrank ℝ E - 1) (k := 2)
      two_pos (by omega)
    exact (deRhamCohomology.mk_eq_zero_iff _ 2 ⟨β, (mem_closedForms_iff_mextDerivₗ_eq_zero _ β).mpr
      hβ⟩).mp (Subsingleton.elim _ _)
  rw [exactForms_succ] at hβex
  obtain ⟨α, hα⟩ := (LinearMap.mem_range).mp hβex
  -- The defect `Φ^* α - α` of the dilation `Φ` is closed, hence exact, so a corrected primitive
  -- `α' = α - dη` of `β` is invariant under `Φ`.
  have hγ : SmoothForm.mpullback _ (contMDiff_const_smul c) α - α ∈
      exactForms 𝓘(ℝ, E) {v : E // v ≠ 0} 1 := by
    have := subsingleton_deRhamCohomology_nonZero (E := E) (n := finrank ℝ E - 1) (k := 1)
      one_pos (by omega)
    refine (deRhamCohomology.mk_eq_zero_iff _ 1 ⟨_, (mem_closedForms_iff_mextDerivₗ_eq_zero _ _).mpr
      ?_⟩).mp (Subsingleton.elim _ _)
    rw [map_sub, SmoothForm.mextDerivₗ_mpullback, hα, mpullback_smul_mpullback_quotientMk, sub_self]
  obtain ⟨η, hα'Φ⟩ := exists_mpullback_smul_sub_mextDeriv_eq hγ
  -- So `α'` descends to the Hopf manifold, where it is a primitive of `φ`.
  have hα'G := mpullback_smul_eq_of_mpullback_smul_eq hα'Φ
  rw [exactForms_succ]
  refine (LinearMap.mem_range).mpr ⟨SmoothForm.descend _ hα'G, ?_⟩
  apply SmoothForm.mpullback_quotientMk_injective (G := Subgroup.zpowers c)
  rw [← SmoothForm.mextDerivₗ_mpullback, SmoothForm.mpullback_quotientMk_descend, map_sub, hα,
    ← LinearMap.comp_apply, mextDerivₗ_comp_mextDerivₗ, LinearMap.zero_apply, sub_zero]

/-- **The second de Rham cohomology of a Hopf manifold vanishes.** For a unit `c` with `‖c‖ ≠ 1`
and a real inner product space `E` of dimension at least four, the Hopf manifold
`(E ∖ {0}) / ⟨c⟩`, homeomorphic to `S¹ × Sⁿ` with `n = dim_ℝ E - 1 ≥ 3`, has `H²_dR = 0`. -/
theorem subsingleton_deRhamCohomology_two (hE : 4 ≤ finrank ℝ E) :
    Subsingleton (deRhamCohomology 𝓘(ℝ, E) (HopfManifold E c) 2) := by
  refine ⟨fun a b ↦ ?_⟩
  obtain ⟨φ, rfl⟩ := deRhamCohomology.mk_surjective _ 2 a
  obtain ⟨ψ, rfl⟩ := deRhamCohomology.mk_surjective _ 2 b
  rw [(deRhamCohomology.mk_eq_zero_iff _ 2 φ).mpr (mem_exactForms_two hE φ.property),
    (deRhamCohomology.mk_eq_zero_iff _ 2 ψ).mpr (mem_exactForms_two hE ψ.property)]

end HopfManifold

namespace HopfSurface

/-- **The primary Hopf surface has no second de Rham cohomology**: `H²_dR = 0` for
`(ℂ² ∖ {0}) / (z ↦ 2z)`, as for `S¹ × S³`. -/
theorem subsingleton_deRhamCohomology_two :
    Subsingleton (deRhamCohomology 𝓘(ℝ, EuclideanSpace ℂ (Fin 2)) HopfSurface 2) :=
  HopfManifold.subsingleton_deRhamCohomology_two
    (by rw [finrank_real_of_complex, finrank_euclideanSpace, Fintype.card_fin])

/-- **The primary Hopf surface is not symplectic**: no two-form on `(ℂ² ∖ {0}) / (z ↦ 2z)` is
closed and nondegenerate, since it is a compact four-manifold with `H²_dR = 0`. -/
theorem not_isSymplectic (σ : SmoothTwoForm 𝓘(ℝ, EuclideanSpace ℂ (Fin 2)) HopfSurface) :
    ¬σ.IsSymplectic := fun h ↦ by
  have := subsingleton_deRhamCohomology_two
  have := h.nontrivial_deRhamCohomology_two (n := 2)
    (by rw [finrank_real_of_complex, finrank_euclideanSpace, Fintype.card_fin])
  exact not_subsingleton (deRhamCohomology 𝓘(ℝ, EuclideanSpace ℂ (Fin 2)) HopfSurface 2)
    inferInstance

/-- **The primary Hopf surface is not Kähler**: `(ℂ² ∖ {0}) / (z ↦ 2z)` carries no Kähler pair
`(σ, J)` for any almost complex structure `J`, in particular for its own complex structure. -/
theorem not_isKahler (σ : SmoothTwoForm 𝓘(ℝ, EuclideanSpace ℂ (Fin 2)) HopfSurface)
    (J : SmoothAlmostComplexStructure 𝓘(ℝ, EuclideanSpace ℂ (Fin 2)) HopfSurface) :
    ¬σ.IsKahler J := fun h ↦ not_isSymplectic σ h.isSymplectic

end HopfSurface

end TauCeti
