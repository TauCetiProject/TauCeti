/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.GaloisCohomology.Kummer.Compact
public import TauCeti.NumberTheory.Padics.MultiplicativeCompletion.Kummer.Basic
import TauCeti.RepresentationTheory.Homological.ContCohomology.InverseLimit.Topology

-- Compare the concrete finite-level maps underlying the canonical cohomology functors.
import all TauCeti.FieldTheory.GaloisCohomology.Kummer.InverseLimit
import all TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologyComparison
import all TauCeti.Algebra.Category.ModuleCat.Topology.RestrictScalars
import all TauCeti.Algebra.Category.ModuleCat.Tower.Basic
import all TauCeti.Algebra.Category.ModuleCat.Tower.AddCommGroup
import all TauCeti.RepresentationTheory.Homological.ContCohomology.LowDegree
import all TauCeti.RepresentationTheory.Homological.ContCohomology.RestrictScalars

/-!
# Continuous p-adic Kummer theory

For a field in which `p` is invertible, continuous degree-one cohomology of the compact
Tate twist is the p-adic completion of `Kˣ`. The comparison uses finite-level Kummer classes
and Tate's inverse-limit theorem; it needs no finite-generation hypothesis on the units.

`padicKummerCohomologyEquiv` composes the compact coefficient comparison
`compactTateCoeffLimitIso`, the Milnor isomorphism `kummerH1CohomologyLimitEquiv` and the
limit Kummer isomorphism `padicKummerEquiv`. The standard
`ContCohomology.explicitH1IsoContinuousCohomology` compares the canonical and discrete
finite-level groups. The result is `ℤ_p`-linear, with a coefficient-projection formula for
its inverse on any specified power-class representative.

## References

* K. Rubin, *Euler Systems*, Chapter I, §2, Example 2.1, and Appendix B, Proposition 2.3.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopRep Topology Filter

namespace TauCeti

open ContCohomology

variable (p : ℕ) (K : Type*) [Field K]

private theorem kummerH1LevelComparison_transition (m : ℕ)
    (x : DiscreteH1 (AbsoluteGaloisGroup K) (KummerCoeff K (p ^ (m + 1)))) :
    explicitH1AddEquivContinuousCohomology _ _
        (discreteH1Equiv _ _ (kummerH1Transition p K m x)) =
      (continuousCohomologyFunctor _ _ 1).map (kummerCoeffTransition p K m)
        (explicitH1AddEquivContinuousCohomology _ _ (discreteH1Equiv _ _ x)) := by
  rw [discreteH1Equiv_kummerH1Transition]
  exact (explicitH1AddEquivContinuousCohomology_coeffMap _ _ _
    (kummerCoeffPow K (pow_dvd_pow p m.le_succ)) _).symm

private def kummerH1TowerComparison :
    (kummerH1Tower p K).toModuleFunctor ≅
      ContinuousCohomology.cohomologyTower (kummerCoeffTower p K) 1 := by
  let e (m : ℕ) : (kummerH1Tower p K).toModuleFunctor.obj (op m) ≅
      (ContinuousCohomology.cohomologyTower (kummerCoeffTower p K) 1).obj (op m) :=
    (forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).mapIso
      (explicitH1IsoContinuousCohomology (AbsoluteGaloisGroup K) (KummerCoeff K (p ^ m)))
  let f : (kummerH1Tower p K).toModuleFunctor ⟶
      ContinuousCohomology.cohomologyTower (kummerCoeffTower p K) 1 :=
    NatTrans.ofOpSequence (fun m ↦ (e m).hom) fun m ↦ by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      dsimp only [CompactCoefficients.Tower.toModuleFunctor,
        ContinuousCohomology.cohomologyTower, Functor.comp_map]
      rw [Functor.ofOpSequence_map_homOfLE_succ, Functor.ofOpSequence_map_homOfLE_succ]
      exact kummerH1LevelComparison_transition p K m x
  exact NatIso.ofComponents (fun m ↦ e m.unop) (fun f' ↦ f.naturality f')

/-- The limit of canonical continuous `H¹` groups is the existing limit of discrete
Kummer cohomology groups, via the standard degree-one comparison in each coordinate. -/
def kummerH1CanonicalLimitEquiv :
    (ContinuousCohomology.cohomologyTower (kummerCoeffTower p K) 1).lim ≃+
      kummerH1Limit p K := by
  letI : Module ℤ (ContinuousCohomology.cohomologyTower (kummerCoeffTower p K) 1).lim :=
    (ContinuousCohomology.cohomologyTower (kummerCoeffTower p K) 1).lim.module
  letI : Module ℤ (kummerH1Tower p K).toModuleFunctor.lim :=
    (kummerH1Tower p K).toModuleFunctor.lim.module
  exact (ModuleTower.limEquivOfIso (kummerH1TowerComparison p K).symm).toAddEquiv.trans
    (kummerH1Tower p K).limComparison.symm

/-- The canonical-to-discrete limit comparison is the standard comparison in each coordinate. -/
@[simp]
theorem kummerH1CanonicalLimitEquiv_apply (m : ℕ)
    (x : (ContinuousCohomology.cohomologyTower (kummerCoeffTower p K) 1).lim) :
    explicitH1AddEquivContinuousCohomology _ _
        (discreteH1Equiv _ _ ((kummerH1CanonicalLimitEquiv p K x).val m)) = x.val m := by
  simp only [kummerH1CanonicalLimitEquiv, AddEquiv.trans_apply,
    CompactCoefficients.Tower.coe_limComparison_symm_apply]
  exact (explicitH1IsoContinuousCohomology (AbsoluteGaloisGroup K)
    (KummerCoeff K (p ^ m))).inv_hom_id_apply _

variable [Fact p.Prime]

/-- The compact Tate comparison uses the categorical limit for the additive coefficient tower. -/
private def compactTateH1CoeffLimitEquiv :
    TopModuleCat.restrictScalarsInt.obj (continuousCohomology 1 (compactTateCoefficients p K))
      ≃L[ℤ] continuousCohomology 1 (limit (kummerCoeffTower p K)) :=
  let e := restrictScalarsIntIso (compactTateCoefficients p K) 1
  let f := (continuousCohomologyFunctor ℤ (AbsoluteGaloisGroup K) 1).mapIso
    (compactTateCoeffLimitIso p K)
  e.symm.toContinuousLinearEquiv.trans f.toContinuousLinearEquiv

private theorem coeffMap_compactTateH1CoeffLimitEquiv (m : ℕ)
    (x : continuousCohomology 1 (compactTateCoefficients p K)) :
    (continuousCohomologyFunctor _ _ 1).map (limit.π (kummerCoeffTower p K) (op m))
        (compactTateH1CoeffLimitEquiv p K x) =
      (continuousCohomologyFunctor _ _ 1).map (compactTateCoeffProj p K m)
        ((restrictScalarsIntEquiv (compactTateCoefficients p K) 1).symm x) := by
  -- Evaluating the composite coefficient map also unfolds the continuous comparison
  -- into restriction of scalars followed by the map of the coefficient isomorphism.
  exact congrArg (fun f ↦ f.hom ((restrictScalarsIntEquiv
    (compactTateCoefficients p K) 1).symm x))
      (((continuousCohomologyFunctor _ _ 1).map_comp _ _).symm.trans
        (congrArg (fun f ↦ (continuousCohomologyFunctor _ _ 1).map f)
          (compactTateCoeffLimitIso_hom_π p K m)))

/-- Continuous `H¹` of the compact Tate representation is the limit of the finite-level
Kummer cohomology groups. -/
private def compactTateH1LimitAddEquiv (hp : IsUnit (p : K)) :
    continuousCohomology 1 (compactTateCoefficients p K) ≃+ kummerH1Limit p K :=
  (compactTateH1CoeffLimitEquiv p K).toAddEquiv.trans
    ((kummerH1CohomologyLimitEquiv p K hp).trans (kummerH1CanonicalLimitEquiv p K))

/-- The compact-coefficient comparison sends a class to its roots-of-unity projections. -/
private theorem compactTateH1LimitAddEquiv_apply (hp : IsUnit (p : K)) (m : ℕ)
    (x : continuousCohomology 1 (compactTateCoefficients p K)) :
    explicitH1AddEquivContinuousCohomology _ _
        (discreteH1Equiv _ _ ((compactTateH1LimitAddEquiv p K hp x).val m)) =
      (continuousCohomologyFunctor _ _ 1).map (compactTateCoeffProj p K m)
        ((restrictScalarsIntEquiv (compactTateCoefficients p K) 1).symm x) := by
  -- Expose the nested applications so the two limit-coordinate lemmas can rewrite them.
  change explicitH1AddEquivContinuousCohomology _ _
    (discreteH1Equiv _ _ ((kummerH1CanonicalLimitEquiv p K
      (kummerH1CohomologyLimitEquiv p K hp (compactTateH1CoeffLimitEquiv p K x))).val m)) = _
  rw [kummerH1CanonicalLimitEquiv_apply, kummerH1CohomologyLimitEquiv_apply]
  exact coeffMap_compactTateH1CoeffLimitEquiv p K m x

private theorem compactTateH1Proj_smul (m : ℕ) (a : ℤ_[p])
    (x : continuousCohomology 1 (compactTateCoefficients p K)) :
    (continuousCohomologyFunctor _ _ 1).map (compactTateCoeffProj p K m)
        ((restrictScalarsIntEquiv (compactTateCoefficients p K) 1).symm (a • x)) =
      a.appr m • (continuousCohomologyFunctor _ _ 1).map (compactTateCoeffProj p K m)
        ((restrictScalarsIntEquiv (compactTateCoefficients p K) 1).symm x) := by
  let X := compactTateCoefficients p K
  let e := restrictScalarsIntEquiv X 1
  have hu : (continuousCohomologyFunctor _ _ 1).map (restrictScalarsInt.map (a • 𝟙 X)) (e.symm x) =
      e.symm (a • x) := by
    apply e.injective
    have h := congrArg (fun f ↦ f.hom (e.symm x))
      (coeffMap_comp_restrictScalarsIntIso_hom 1 (a • 𝟙 X))
    rw [ContinuousCohomology.coeffMap_smul_id X a 1] at h
    -- Evaluation of restriction of scalars is the same function on the underlying group.
    change
      e ((continuousCohomologyFunctor _ _ 1).map (restrictScalarsInt.map (a • 𝟙 X)) (e.symm x)) =
        a • e (e.symm x) at h
    simpa only [e.apply_symm_apply] using h
  rw [← hu]
  have h := congrArg (fun f ↦ ((continuousCohomologyFunctor _ _ 1).map f).hom (e.symm x))
    (smul_comp_compactTateCoeffProj p K m a)
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp] at h
  have hz := ContinuousCohomology.coeffMap_smul_id (R := ℤ)
    (ofDiscreteModule ℤ (AbsoluteGaloisGroup K) (KummerCoeff K (p ^ m))) (a.appr m : ℤ) 1
  -- The target hom group uses its canonical integer action, rather than its linear-category one.
  have hz' : (continuousCohomologyFunctor _ _ 1).map ((a.appr m : ℤ) • 𝟙
      (ofDiscreteModule ℤ (AbsoluteGaloisGroup K) (KummerCoeff K (p ^ m)))) =
      (a.appr m : ℤ) • 𝟙 _ := hz.trans (int_smul_eq_zsmul TopModuleCat.instModuleHom _ _)
  rw [hz'] at h
  -- The integer scalar on the topological cohomology object is its additive integer action.
  simp only [ConcreteCategory.comp_apply] at h
  let Y := continuousCohomology 1
    (ofDiscreteModule ℤ (AbsoluteGaloisGroup K) (KummerCoeff K (p ^ m)))
  let z : Y := (continuousCohomologyFunctor _ _ 1).map (compactTateCoeffProj p K m) (e.symm x)
  have ht : ((a.appr m : ℤ) • (𝟙 Y : Y ⟶ Y)).hom z = a.appr m • z := by
    calc
      _ = ((a.appr m : ℤ) • (𝟙 Y : Y ⟶ Y).hom) z :=
        DFunLike.congr_fun (TopModuleCat.hom_zsmul ℤ (a.appr m : ℤ) (𝟙 Y)) z
      _ = (a.appr m : ℤ) • z := rfl
      _ = a.appr m • z := natCast_zsmul _ _
  exact h.trans ht

/-- The compact Tate cohomology comparison is p-adic linear. -/
private theorem compactTateH1LimitAddEquiv_smul (hp : IsUnit (p : K)) (a : ℤ_[p])
    (x : continuousCohomology 1 (compactTateCoefficients p K)) :
    compactTateH1LimitAddEquiv p K hp (a • x) = a • compactTateH1LimitAddEquiv p K hp x := by
  apply Subtype.ext
  funext m
  rw [kummerH1Limit_smul_apply]
  apply ((discreteH1Equiv _ _).trans
    (explicitH1AddEquivContinuousCohomology (AbsoluteGaloisGroup K)
      (KummerCoeff K (p ^ m)))).injective
  rw [map_nsmul]
  exact (compactTateH1LimitAddEquiv_apply p K hp m (a • x)).trans
    ((compactTateH1Proj_smul p K m a x).trans
      (congrArg (a.appr m • ·) (compactTateH1LimitAddEquiv_apply p K hp m x).symm))

/-- Continuous `H¹` of the compact Tate representation is p-adic linearly equivalent to
the limit of the finite-level Kummer cohomology groups. -/
def compactTateH1LimitEquiv (hp : IsUnit (p : K)) :
    continuousCohomology 1 (compactTateCoefficients p K) ≃ₗ[ℤ_[p]] kummerH1Limit p K :=
  { compactTateH1LimitAddEquiv p K hp with
    map_smul' := compactTateH1LimitAddEquiv_smul p K hp }

/-- The compact-coefficient comparison sends a class to its roots-of-unity projections. -/
@[simp]
theorem compactTateH1LimitEquiv_apply (hp : IsUnit (p : K)) (m : ℕ)
    (x : continuousCohomology 1 (compactTateCoefficients p K)) :
    explicitH1AddEquivContinuousCohomology _ _
        (discreteH1Equiv _ _ ((compactTateH1LimitEquiv p K hp x).val m)) =
      (continuousCohomologyFunctor _ _ 1).map (compactTateCoeffProj p K m)
        ((restrictScalarsIntEquiv (compactTateCoefficients p K) 1).symm x) :=
  compactTateH1LimitAddEquiv_apply p K hp m x

private theorem compactTateH1CoeffLimitEquiv_coord (hp : IsUnit (p : K)) (m : ℕ)
    (x : continuousCohomology 1 (compactTateCoefficients p K)) :
    (explicitH1IsoContinuousCohomology _ _).hom ((compactTateH1LimitEquiv p K hp x).val m) =
      (continuousCohomologyFunctor _ _ 1).map (limit.π (kummerCoeffTower p K) (op m))
        (compactTateH1CoeffLimitEquiv p K x) := by
  rw [explicitH1IsoContinuousCohomology_hom_apply, compactTateH1LimitEquiv_apply,
    coeffMap_compactTateH1CoeffLimitEquiv]

private theorem continuous_compactTateH1LimitEquiv (hp : IsUnit (p : K)) :
    Continuous (compactTateH1LimitEquiv p K hp) := by
  refine continuous_induced_rng.2 (continuous_pi fun m ↦ ?_)
  let e := (explicitH1IsoContinuousCohomology (AbsoluteGaloisGroup K)
    (KummerCoeff K (p ^ m))).toContinuousLinearEquiv
  apply e.toHomeomorph.isInducing.continuous_iff.2
  let f := (continuousCohomologyFunctor _ _ 1).map (limit.π (kummerCoeffTower p K) (op m))
  refine (f.hom.continuous.comp (compactTateH1CoeffLimitEquiv p K).continuous).congr fun x ↦ ?_
  exact (compactTateH1CoeffLimitEquiv_coord p K hp m x).symm

private theorem continuous_compactTateH1LimitEquiv_symm (hp : IsUnit (p : K)) :
    Continuous (compactTateH1LimitEquiv p K hp).symm := by
  let e := compactTateH1LimitEquiv p K hp
  let h := compactTateH1CoeffLimitEquiv p K
  apply continuous_of_tendsto_nhds_zero e.symm
  have ht : Tendsto (fun y ↦ h (e.symm y)) (𝓝 0) (𝓝 0) := by
    have hb := ContinuousCohomology.hasBasis_nhds_zero_coeffMap_ker (kummerCoeffTower p K)
      (continuous_kummerCoeffTower_action p K) (kummerCoeffTower_map_surjective hp) 1
    apply hb.tendsto_right_iff.2
    intro m _
    have hm : Continuous (fun y : kummerH1Limit p K ↦ y.val m) :=
      (continuous_apply m).comp continuous_subtypeVal
    filter_upwards [hm.continuousAt.preimage_mem_nhds
        (by exact (isOpen_discrete ({0} : Set (DiscreteH1 _ _))).mem_nhds rfl)] with y hy
    have hcoord := compactTateH1CoeffLimitEquiv_coord p K hp m (e.symm y)
    rw [e.apply_symm_apply, Set.mem_singleton_iff.mp (Set.mem_preimage.mp hy)] at hcoord
    exact hcoord.symm.trans (_root_.map_zero (explicitH1IsoContinuousCohomology _ _).hom.hom)
  have hs := h.symm.continuous.tendsto 0
  rw [_root_.map_zero h.symm] at hs
  exact (hs.comp ht).congr fun y ↦ h.symm_apply_apply (e.symm y)

/-- Continuous cohomology of the compact Tate twist and the limit of the finite-level Kummer
cohomology groups are continuously linearly equivalent. -/
def compactTateH1LimitContinuousLinearEquiv (hp : IsUnit (p : K)) :
    continuousCohomology 1 (compactTateCoefficients p K) ≃L[ℤ_[p]] kummerH1Limit p K where
  toLinearEquiv := compactTateH1LimitEquiv p K hp
  continuous_toFun := continuous_compactTateH1LimitEquiv p K hp
  continuous_invFun := continuous_compactTateH1LimitEquiv_symm p K hp

/-- The continuous comparison has the usual algebraic comparison as its underlying map. -/
@[simp]
theorem compactTateH1LimitContinuousLinearEquiv_toLinearEquiv (hp : IsUnit (p : K)) :
    (compactTateH1LimitContinuousLinearEquiv p K hp).toLinearEquiv =
      compactTateH1LimitEquiv p K hp :=
  (rfl)

/-- The continuous comparison acts by the algebraic comparison. -/
@[simp]
theorem compactTateH1LimitContinuousLinearEquiv_apply (hp : IsUnit (p : K))
    (x : continuousCohomology 1 (compactTateCoefficients p K)) :
    compactTateH1LimitContinuousLinearEquiv p K hp x = compactTateH1LimitEquiv p K hp x :=
  (rfl)

/-- The inverse continuous comparison acts by the inverse algebraic comparison. -/
@[simp]
theorem compactTateH1LimitContinuousLinearEquiv_symm_apply (hp : IsUnit (p : K))
    (y : kummerH1Limit p K) :
    (compactTateH1LimitContinuousLinearEquiv p K hp).symm y =
      (compactTateH1LimitEquiv p K hp).symm y :=
  (rfl)

/-- **p-adic Kummer theory:** continuous `H¹(G_K, ℤ_p(1))` is the p-adic completion of
`Kˣ`, for every field in which `p` is invertible. -/
def padicKummerCohomologyEquiv (hp : IsUnit (p : K)) :
    continuousCohomology 1 (compactTateCoefficients p K) ≃ₗ[ℤ_[p]]
      Additive (padicCompletionUnits p K) :=
  (compactTateH1LimitEquiv p K hp).trans (padicKummerEquiv p K hp).symm

/-- Applying the limit Kummer map to the completion associated to a cohomology class gives
its family of finite-level coefficient projections. -/
@[simp]
theorem padicKummerMap_padicKummerCohomologyEquiv (hp : IsUnit (p : K))
    (x : continuousCohomology 1 (compactTateCoefficients p K)) :
    padicKummerMap p K hp (padicKummerCohomologyEquiv p K hp x) =
      compactTateH1LimitEquiv p K hp x := by
  rw [← padicKummerEquiv_apply]
  exact (padicKummerEquiv p K hp).apply_symm_apply _

/-- The inverse compact Kummer isomorphism has the prescribed family of Kummer classes. -/
@[simp]
theorem compactTateH1LimitEquiv_padicKummerCohomologyEquiv_symm (hp : IsUnit (p : K))
    (a : Additive (padicCompletionUnits p K)) :
    compactTateH1LimitEquiv p K hp ((padicKummerCohomologyEquiv p K hp).symm a) =
      padicKummerMap p K hp a := by
  rw [← padicKummerMap_padicKummerCohomologyEquiv, LinearEquiv.apply_symm_apply]

/-- If a completion coordinate is represented by a unit, the corresponding coefficient
projection of its compact Kummer class is the finite-level Kummer class of that unit. -/
theorem coeffMap_padicKummerCohomologyEquiv_symm_of_eq (hp : IsUnit (p : K))
    {a : Additive (padicCompletionUnits p K)} {m : ℕ} {b : Kˣ} (h : a.toMul.val m = b) :
    (continuousCohomologyFunctor _ _ 1).map (compactTateCoeffProj p K m)
        ((restrictScalarsIntEquiv (compactTateCoefficients p K) 1).symm
          ((padicKummerCohomologyEquiv p K hp).symm a)) =
      explicitH1AddEquivContinuousCohomology _ _
        (Multiplicative.toAdd (kummerMap K (p ^ m) (hp.natCast_pow m) b)) := by
  rw [← compactTateH1LimitEquiv_apply p K hp m,
    compactTateH1LimitEquiv_padicKummerCohomologyEquiv_symm,
    padicKummerMap_apply_of_eq hp h, AddEquiv.apply_symm_apply]

end TauCeti
