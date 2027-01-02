/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.AddCircle
public import TauCeti.Geometry.Manifold.Instances.UniversalCover
import TauCeti.Geometry.Manifold.DeRham.Cover
import TauCeti.Geometry.Manifold.DifferentialForm.DegreeZero

/-!
# Circle-valued maps with a logarithm on the universal cover

Let `M` be a manifold with universal cover `p : X → M`, and let `P : π₁(M, b₀) → ℤ` be a character.
This file studies smooth maps `f : M → ℝ / ℤ` with a logarithm on `X` which changes by `P`: a smooth
function `F : X → ℝ` with `f ∘ p = F mod ℤ` and `F(γ x) = F(x) + P(γ)`
(`TauCeti.LogCircleMap`). On a path-connected σ-compact manifold every character has such a map.

The closed one-form `f^* dt` pulls back to `dF`, and its period along a loop `γ` is `-P(γ)`. The
sign comes from the action of `π₁(M, b₀)` on `X`, in which `γ` moves the base point of `X` to the
class of the inverse loop. Hence the pullback `f^* θ` of the angular class of the circle takes the
value `-P(γ)` on the class of `γ`, and every class of `H¹(M; ℤ)` is the pullback of the angular
class along such a map.

## Main definitions

* `TauCeti.LogCircleMap`: smooth maps to `ℝ / ℤ` with a logarithm changing by a given character.
* `TauCeti.LogCircleMap.form`: the closed one-form `f^* dt`.
* `TauCeti.LogCircleMap.angularClass`: the class `f^* θ` in `H¹(M; ℤ)`.

## Main results

* `TauCeti.LogCircleMap.nonempty`: every integral character belongs to a circle map.
* `TauCeti.LogCircleMap.periodHom_form`: the periods of `f^* dt`.
* `TauCeti.LogCircleMap.exists_angularClass_eq`: every class of `H¹(M; ℤ)` is the pullback of the
  angular class along a smooth circle map.

## References

* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, Graduate Texts in
  Mathematics 82, Springer, 1982.
-/

public section

noncomputable section

open CategoryTheory Function MonoidalCategory Module AlgebraicTopology
open TauCeti.HurewiczOne TauCeti.TopCat TauCeti.UniversalCover
open scoped ContDiff Manifold

-- The angular class is stated with the `ℤ`-linear structure `ModuleCat.instLinear`; instance search
-- would find `Linear.preadditiveIntLinear`.
attribute [local instance 1100] ModuleCat.instLinear

namespace TauCeti

section Basic

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [LocallyPathConnectedSpace M] [SemilocallySimplyConnectedSpace M] {b₀ : M}

/-- A smooth map `f` to the circle `ℝ / ℤ` with a logarithm `F` on the universal cover which
changes by the character `P` of the fundamental group: `f ∘ p = F mod ℤ` and
`F (γ x) = F x + P γ`. -/
structure LogCircleMap (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] (b₀ : M)
    (P : FundamentalGroup M b₀ →* Multiplicative ℤ) where
  /-- The map `f` to the circle. -/
  toContinuousMap : C(M, AddCircle (1 : ℝ))
  contMDiff : ContMDiff I 𝓘(ℝ) ∞ toContinuousMap
  /-- The logarithm `F` of `f` on the universal cover. -/
  log : C^∞⟮I, UniversalCover b₀; 𝓘(ℝ), ℝ⟯
  log_smul : ∀ γ x, log (γ • x) = log x + ((P γ).toAdd : ℝ)
  coe_log : toContinuousMap ∘ proj = fun x ↦ (log x : AddCircle (1 : ℝ))

namespace LogCircleMap

variable {P : FundamentalGroup M b₀ →* Multiplicative ℤ}

/-- On a connected manifold a circle map is determined by its logarithm, because the projection of
the universal cover is surjective. -/
@[ext]
theorem ext [PreconnectedSpace M] {f f' : LogCircleMap I b₀ P} (h : f.log = f'.log) : f = f' := by
  obtain ⟨φ, hφ, F, hF, hφF⟩ := f
  obtain ⟨φ', hφ', F', hF', hφF'⟩ := f'
  obtain rfl : F = F' := h
  obtain rfl : φ = φ' := ContinuousMap.ext fun m ↦ by
    obtain ⟨x, rfl⟩ := UniversalCover.proj_surjective_of_preconnectedSpace b₀ m
    exact (congrFun hφF x).trans (congrFun hφF' x).symm
  rfl

/-- Every integral character of the fundamental group belongs to a circle map. -/
theorem nonempty [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] [PathConnectedSpace M]
    (P : FundamentalGroup M b₀ →* Multiplicative ℤ) : Nonempty (LogCircleMap I b₀ P) := by
  obtain ⟨F, hF, hFP⟩ := UniversalCover.exists_contMDiff_smul_eq_add (I := I) (x₀ := b₀)
    ((Int.castAddHom ℝ).comp (MonoidHom.toAdditiveLeft P))
  have hG : ContMDiff I 𝓘(ℝ) ∞ fun x ↦ (F x : AddCircle (1 : ℝ)) :=
    (AddCircle.contMDiff_coe 1 ∞).comp hF
  obtain ⟨f, ⟨hf, hfp⟩, -⟩ := (UniversalCover.isLocalDiffeomorph_proj (I := I) (n := ∞)
    b₀).existsUnique_contMDiff_comp_eq UniversalCover.proj_surjective le_rfl hG fun x y hxy ↦ by
      obtain ⟨γ, rfl⟩ := UniversalCover.proj_eq_iff_mem_orbit.mp hxy
      simp [hFP]
  exact ⟨⟨⟨f, hf.continuous⟩, hf, ⟨F, hF⟩, hFP, hfp⟩⟩

/-- The closed one-form `f^* dt`. -/
def form (f : LogCircleMap I b₀ P) : closedForms I M 1 :=
  closedForms.mpullback f.toContinuousMap f.contMDiff 1
    ⟨AddCircle.timeForm 1,
      SmoothForm.mem_closedForms_iff_isClosed.2 (AddCircle.isClosed_timeForm 1)⟩

/-- The closed one-form of `f` is the pullback of the time form of the circle. -/
theorem coe_form (f : LogCircleMap I b₀ P) :
    f.form.val = SmoothForm.mpullback f.toContinuousMap f.contMDiff (AddCircle.timeForm 1) := by
  rw [form, closedForms.coe_mpullback]

/-- The form `f^* dt` pulls back to the differential of the logarithm of `f`. -/
theorem mpullback_proj_form (f : LogCircleMap I b₀ P) :
    SmoothForm.mpullback proj (contMDiff_proj b₀) f.form.val =
      mextDerivₗ I 0 (SmoothForm.ofFunction f.log) := by
  refine Subtype.ext ?_
  rw [coe_form, SmoothForm.mpullback_mpullback, mextDerivₗ_apply,
    SmoothForm.coe_ofFunction, SmoothForm.coe_mpullback]
  have hc : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ ((↑) : ℝ → AddCircle (1 : ℝ)) := AddCircle.contMDiff_coe 1 ∞
  have h := congrArg (fun φ ↦ φ.val) (SmoothForm.mpullback_mpullback f.log
    ((↑) : ℝ → AddCircle (1 : ℝ)) f.log.contMDiff hc (AddCircle.timeForm 1))
  simp only [SmoothForm.coe_mpullback, AddCircle.mpullback_coe_timeForm] at h
  rw [f.coe_log]
  refine h.symm.trans ?_
  rw [mpullback_mextDeriv_ofFunction (f.log.contMDiff.mdifferentiable (by simp))
    mdifferentiable_id]
  -- The function `id ∘ F` is `F` by definition.
  rfl

/-- The periods of `f^* dt` are the values of `-P`. -/
theorem periodHom_form [FiniteDimensional ℝ E] [T2Space M] (f : LogCircleMap I b₀ P)
    (γ : FundamentalGroup M b₀) :
    periodHom f.form.val.val b₀ (.ofMul γ) = -((P γ).toAdd : ℝ) := by
  have hc : mextDeriv f.form.val.val = 0 := (mem_closedForms I _).mp f.form.property
  have h := UniversalCover.apply_mk_eq_apply_mk_refl_add_pathClassIntegral
    (f.form.val.isSmoothForm.of_le (by simp)) hc (f.log.contMDiff.of_le (by simp))
    (by simpa using congrArg Subtype.val f.mpullback_proj_form.symm) γ.toPath
  rw [← Path.Homotopic.Quotient.trans_refl γ.toPath, ← UniversalCover.inv_smul_mk, f.log_smul,
    Path.Homotopic.Quotient.trans_refl] at h
  rw [periodHom_apply, toMul_ofMul]
  simp only [map_inv, toAdd_inv, Int.cast_neg] at h
  linarith

end LogCircleMap

end Basic

/-! ### The angular class of a circle map -/

section AngularClass

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [LocallyPathConnectedSpace M] [SemilocallySimplyConnectedSpace M] {b₀ : M}

namespace LogCircleMap

variable {P : FundamentalGroup M b₀ →* Multiplicative ℤ}

/-- The pullback `f^* θ` of the angular class of the circle. -/
def angularClass (f : LogCircleMap I b₀ P) :
    (TopCat.of M).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) 1 :=
  TopCat.singularCohomologyMap (TopCat.ofHom f.toContinuousMap) 1 (AddCircle.angularClass 1)

theorem angularClass_def (f : LogCircleMap I b₀ P) :
    f.angularClass =
      TopCat.singularCohomologyMap (TopCat.ofHom f.toContinuousMap) 1 (AddCircle.angularClass 1) :=
  (rfl)

variable [FiniteDimensional ℝ E] [T2Space M] [PathConnectedSpace M]

/-- The value of `f^* θ` on the class of a loop `γ` is `-P γ`. -/
theorem singularKronecker_angularClass_hurewiczHomologyAddEquiv (f : LogCircleMap I b₀ P)
    (γ : FundamentalGroup M b₀) :
    ((TopCat.of M).singularKronecker ℤ 1 f.angularClass (hurewiczHomologyAddEquiv (X := .of M) b₀
      (.refl ℤ) (.ofMul (Group.Abelianization.of γ))) : ℤ) = -(P γ).toAdd := by
  set c := hurewiczHomologyAddEquiv (X := .of M) b₀ (.refl ℤ) (.ofMul (Group.Abelianization.of γ))
  have h₁ : ((TopCat.of M).singularKronecker ℤ 1 f.angularClass c : ℤ) =
      (TopCat.of (AddCircle (1 : ℝ))).singularKronecker ℤ 1 (AddCircle.angularClass 1)
        (ContinuousMap.singularHomologyMap ℤ 1 f.toContinuousMap c) := by
    rw [ContinuousMap.singularHomologyMap_eq_singularHomologyFunctor_map]
    exact congrArg (fun g ↦ g.hom c) (TopCat.singularKronecker_naturality (k := ℤ)
      (TopCat.ofHom f.toContinuousMap) 1 (AddCircle.angularClass 1))
  have h₂ := AddCircle.homologyPeriodHom_timeForm_eq_singularKronecker_angularClass_mul (p := 1)
    (ContinuousMap.singularHomologyMap ℤ 1 f.toContinuousMap c)
  rw [homologyPeriodHom_singularHomologyMap (f.contMDiff.of_le (by simp))
    ((AddCircle.timeForm 1).isSmoothForm.of_le (by simp))
    ((SmoothForm.isClosed_def _).1 (AddCircle.isClosed_timeForm 1)), mul_one] at h₂
  have h₃ : homologyPeriodHom f.form.val.val c = -((P γ).toAdd : ℝ) := by
    rw [homologyPeriodHom_hurewiczHomologyAddEquiv, f.periodHom_form]
  rw [coe_form, SmoothForm.coe_mpullback] at h₃
  rw [h₁]
  exact Int.cast_injective (α := ℝ) (h₂.symm.trans (by rw [Int.cast_neg, h₃]))

/-- **Every class of `H¹(M; ℤ)` is the pullback of the angular class** of the circle along a smooth
map to `ℝ / ℤ`. -/
theorem exists_angularClass_eq [SigmaCompactSpace M] (I : ModelWithCorners ℝ E H)
    [IsManifold I ∞ M] (b₀ : M)
    (u : (TopCat.of M).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) 1) :
    ∃ (P : FundamentalGroup M b₀ →* Multiplicative ℤ) (f : LogCircleMap I b₀ P),
      f.angularClass = u := by
  let k (v : (TopCat.of M).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) 1) :
      ((singularChains ℤ).obj (TopCat.of M)).homology 1 →+ ℤ :=
    ((TopCat.of M).singularKronecker ℤ 1 v).hom.toAddMonoidHom
  let P : FundamentalGroup M b₀ →* Multiplicative ℤ := AddMonoidHom.toMultiplicativeRight
    (-(k u).comp ((hurewiczHomologyAddEquiv (X := .of M) b₀ (.refl ℤ)).toAddMonoidHom.comp
      (MonoidHom.toAdditive Group.Abelianization.of)))
  obtain ⟨f⟩ := nonempty (I := I) P
  refine ⟨P, f, TopCat.singularCohomology_one_ext _ fun c ↦ ?_⟩
  have h : k f.angularClass = k u :=
    homology_one_addMonoidHom_ext_of_fundamentalGroup (X := .of M) b₀ (.refl ℤ) fun γ ↦ by
      refine (f.singularKronecker_angularClass_hurewiczHomologyAddEquiv γ).trans ?_
      simp [P]
  exact DFunLike.congr_fun h c

end LogCircleMap

end AngularClass

end TauCeti
