/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FixedPointIndex.Basic
public import TauCeti.Geometry.Manifold.Instances.MappingTorus.ClosedOrbit.Perturbation
public import TauCeti.Geometry.Manifold.Instances.MappingTorus.ClosedOrbit.Zeta
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.AlgebraicTopology.SemilocallySimplyConnected.LoopClass
import TauCeti.Dynamics.PeriodicPts.Finite
import TauCeti.Dynamics.PeriodicPts.PeriodicPair
import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Reparam
import TauCeti.Geometry.Manifold.EuclideanNeighborhoodRetract
import TauCeti.Geometry.Manifold.FixedPointIndex.Homotopy
import TauCeti.Geometry.Manifold.LocallyContractible
import TauCeti.RingTheory.NovikovSeries.OrbitZeta.Univariate
import TauCeti.Topology.Homotopy.Homotopic.Iterate
import TauCeti.Topology.Homotopy.LabelOpens
import TauCeti.Topology.Homotopy.LocallyContractible

/-!
# Signed counts of closed orbits in each class of `H₁(Y_φ; ℤ)` do not depend on the perturbation

Let `φ` be a diffeomorphism of a compact boundaryless manifold `M`, possibly with degenerate
periodic points, and let `ψ ∘ Φ₁ = φ` for a diffeotopy `Φ`, so that `ψ` is a perturbation of `φ`
in its isotopy class. The diffeomorphism `F : Y_φ ≃ Y_ψ` of mapping tori induced by `Φ`
(`TauCeti.SmoothMappingTorus.congrDiffeotopy`) carries the class in `H₁(Y_ψ; ℤ)` of the closed
orbit through a point `x` with `ψ^[n] x = x` to a class `F⁻¹_* [γ_x] ∈ H₁(Y_φ; ℤ)`. This file
shows that the signed count of the nondegenerate fixed points of `ψ^[n]` whose closed orbits have
a given class `g ∈ H₁(Y_φ; ℤ)` does not depend on the perturbation
(`TauCeti.SmoothMappingTorus.sum_fixedPointSign_eq_of_congrDiffeotopy`). Consequently, if all
iterates of two such perturbations `ψ` and `ψ'` have only nondegenerate fixed points, their orbit
zeta functions, transported to the Novikov completion of `H₁(Y_φ; ℤ)`, are equal
(`TauCeti.SmoothMappingTorus.orbitZeta_symm_congrDiffeotopy_eq_orbitZeta_symm_congrDiffeotopy`).
Pushed forward along the time period, both are the fixed-point index zeta function of `φ`
(`TauCeti.SmoothMappingTorus.`
`mapRingHom_orbitZeta_symm_congrDiffeotopy_eq_ofPowerSeries_fixedPointIndexZeta`); the equality
here also keeps the components of the classes in the kernel of the time period, torsion and free,
which that pushforward forgets. If the two perturbations are only nondegenerate up to a period
`C`, the transported orbit zeta functions of their periodic orbits of period at most `C` agree in
every period at most `C`
(`TauCeti.SmoothMappingTorus.`
`orbitZeta_symm_congrDiffeotopy_sub_orbitZeta_symm_congrDiffeotopy_mem_periodFiltration`), again
with no condition on `H₁(Y_φ; ℤ)` and none on the iterates beyond `C`.

**The isotopy.** For `s ∈ [0, 1]` put `ψ_s = φ ∘ Φ_s⁻¹`, so that `ψ₀ = φ` and `ψ₁ = ψ`. The
diffeotopy `Φ` reparametrized to the times `[0, s]` ends at `Φ_s`, so it induces a diffeomorphism
`F_s : Y_φ ≃ Y_(ψ_s)`, with `F₀` induced by the constant diffeotopy whatever `Φ` is, and
`F₁ = F`. A fixed point `x` of `ψ_s^[n]` gets the
label `F_s⁻¹_* [γ_x] ∈ H₁(Y_φ; ℤ)`. The closed orbit `τ ↦ F_s⁻¹ [n τ, x]` depends continuously on
`(s, x)`. Since `Y_φ` is a manifold, nearby loops are conjugate, so they have the same class
(`TauCeti.isLocallyConstant_loopClass`): the label is continuous on the compact fixed set
`{(s, x) | ψ_s^[n] x = x}`. The labelled count of the fixed points of `ψ^[n]` is then an index of
`φ^[n]` (`TauCeti.retractFixedPointIndex_eq_sum_fixedPointSign_of_homotopy`), and both `ψ` and `ψ'`
are compared with `φ`, at which the labels of the two isotopies agree.

**The zeta function.** The coefficient at `g` of the logarithm of the transported orbit zeta
function is `(1 / n) ∑ sgn det (1 - d(ψ^[n])_x)` over the fixed points `x` of `ψ^[n]` of label
`g`, where `n` is the time period of `g`
(`TauCeti.SmoothMappingTorus.hasSum_single_sign_det_div_orbitLog`). The labelled counts thus
determine the orbit zeta function, its classes included. Below a cutoff `C` the same holds for
the orbits of period at most `C`: an iterate of class `g` has period `n`, so for `n ≤ C` it is an
iterate of one of these orbits, and the coefficient at `g` is the coefficient of `t^n` in a
univariate orbit logarithm whose signs keep only the iterates of class `g`
(`TauCeti.NovikovSeries.coeff_orbitLog_eq_coeff_orbitLog_natCast`), and `n` times it is the
labelled count of the fixed points of `ψ^[n]`.

## Main results

* `TauCeti.SmoothMappingTorus.sum_fixedPointSign_eq_of_congrDiffeotopy`: two perturbations of `φ`
  have the same signed count of fixed points of `ψ^[n]` in each class of `H₁(Y_φ; ℤ)`.
* `TauCeti.SmoothMappingTorus.orbitZeta_symm_congrDiffeotopy_eq_orbitZeta_symm_congrDiffeotopy`:
  two perturbations of `φ` that are nondegenerate in every period have equal orbit zeta functions
  in the Novikov completion of `H₁(Y_φ; ℤ)`.
* `TauCeti.SmoothMappingTorus.`
  `orbitZeta_symm_congrDiffeotopy_sub_orbitZeta_symm_congrDiffeotopy_mem_periodFiltration`: two
  perturbations of `φ` that are nondegenerate up to a period `C` have orbit zeta functions of their
  orbits of period at most `C` that agree in `H₁(Y_φ; ℤ)` in every period at most `C`.

## References

* E.-N. Ionel and T. H. Parker, *Gromov invariants and symplectic maps*, Math. Ann. 314 (1999),
  127–158, §3 (the zeta function of a symplectic map and its perturbations).
* A. Dold, *Lectures on Algebraic Topology*, Springer, 1972, Chapter VII, §5.
-/

public section

noncomputable section

open Set Filter Topology Function TopologicalSpace TauCeti.HurewiczOne
open scoped Manifold ContDiff

namespace TauCeti.SmoothMappingTorus

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {φ ψ : M ≃ₘ⟮I, I⟯ M} {Φ : Diffeotopy I ∞ M}

/-! ### The isotopy from `φ` to a perturbation -/

/-- The diffeotopy `Φ` run over the times `[0, s]`: its time-`τ` slice is `Φ_(s τ)`. -/
private def isotopyDiffeotopy (Φ : Diffeotopy I ∞ M) (s : unitInterval) : Diffeotopy I ∞ M :=
  Φ.reparam ⟨(s * ·), contMDiff_mul_left.of_le le_top⟩

private theorem isotopyDiffeotopy_symm_apply (s τ : unitInterval) (x : M) :
    (isotopyDiffeotopy Φ s).symm (τ, x) = Φ.symm (s * τ, x) := by
  refine (Φ.symm_reparam_apply _ (τ, x)).trans ?_
  simp

private theorem isotopyDiffeotopy_final (s : unitInterval) :
    (isotopyDiffeotopy Φ s).final = Φ.timeSlice s := by
  refine (Φ.final_reparam _).trans (Diffeomorph.ext fun x ↦ ?_)
  simp [Diffeotopy.timeSlice_zero]

private theorem isotopyDiffeotopy_one : isotopyDiffeotopy Φ 1 = Φ := by
  rw [isotopyDiffeotopy, show (⟨(1 * ·), _⟩ : C^∞⟮𝓡∂ 1, unitInterval; 𝓡∂ 1, unitInterval⟯) =
    ContMDiffMap.id from ContMDiffMap.ext fun τ ↦ one_mul τ, Diffeotopy.reparam_id]

private theorem isotopyDiffeotopy_zero : isotopyDiffeotopy Φ 0 = Diffeotopy.refl I ∞ M := by
  rw [isotopyDiffeotopy, show (⟨(0 * ·), _⟩ : C^∞⟮𝓡∂ 1, unitInterval; 𝓡∂ 1, unitInterval⟯) =
    ContMDiffMap.const 0 from ContMDiffMap.ext fun τ ↦ zero_mul τ, Diffeotopy.reparam_const]

/-- The map `ψ_s = φ ∘ Φ_s⁻¹` at time `s` of the isotopy from `φ` to `φ ∘ Φ₁⁻¹`. -/
private def isotopyMap (φ : M ≃ₘ⟮I, I⟯ M) (Φ : Diffeotopy I ∞ M) (s : unitInterval) :
    M ≃ₘ⟮I, I⟯ M :=
  φ * (Φ.timeSlice s)⁻¹

private theorem isotopyMap_apply (s : unitInterval) (x : M) :
    isotopyMap φ Φ s x = φ (Φ.symm (s, x)) := by
  rw [isotopyMap, Diffeomorph.mul_apply, Diffeomorph.inv_def, Diffeotopy.symm_timeSlice_apply]

private theorem isotopyMap_inv_apply (s : unitInterval) (x : M) :
    (isotopyMap φ Φ s)⁻¹ x = Φ (s, φ.symm x) := by
  rw [isotopyMap, mul_inv_rev, inv_inv, Diffeomorph.mul_apply, Diffeotopy.timeSlice_apply,
    Diffeomorph.inv_def]

private theorem isotopyMap_zero : isotopyMap φ Φ 0 = φ := by
  rw [isotopyMap, Diffeotopy.timeSlice_zero, ← Diffeomorph.one_def, inv_one, mul_one]

private theorem isotopyMap_one (hΦ : ψ * Φ.final = φ) : isotopyMap φ Φ 1 = ψ := by
  rw [isotopyMap, ← Diffeotopy.final_def, ← hΦ, mul_inv_cancel_right]

/-- The diffeotopy `Φ` run over the times `[0, s]` ends at `Φ_s`, so it joins `ψ_s` to `φ`. -/
private theorem isotopyMap_mul_final_isotopyDiffeotopy (s : unitInterval) :
    isotopyMap φ Φ s * (isotopyDiffeotopy Φ s).final = φ := by
  rw [isotopyDiffeotopy_final, isotopyMap, inv_mul_cancel_right]

/-- The iterates `ψ_s ^ k`, `k ∈ ℤ`, depend continuously on `(s, x)`. -/
private theorem continuous_isotopyMap_zpow (k : ℤ) :
    Continuous fun p : unitInterval × M ↦ (isotopyMap φ Φ p.1 ^ k) p.2 := by
  have hψ : Continuous fun p : unitInterval × M ↦ isotopyMap φ Φ p.1 p.2 := by
    simp only [isotopyMap_apply]
    exact φ.continuous.comp Φ.symm.contMDiff.continuous
  have hψ' : Continuous fun p : unitInterval × M ↦ (isotopyMap φ Φ p.1)⁻¹ p.2 := by
    simp only [isotopyMap_inv_apply]
    exact Φ.contMDiff.continuous.comp
      (continuous_fst.prodMk (φ.symm.continuous.comp continuous_snd))
  have h₁ := continuous_fst.prodMk hψ
  have h₂ := continuous_fst.prodMk hψ'
  induction k using Int.induction_on with
  | zero => simpa using continuous_snd
  | succ i ih =>
    simp only [zpow_add_one, Diffeomorph.mul_apply]
    exact ih.comp h₁
  | pred i ih =>
    simp only [zpow_sub_one, Diffeomorph.mul_apply]
    exact ih.comp h₂

/-- The homotopy `(s, x) ↦ ψ_s x` from `φ` to `ψ`. -/
private def isotopyMapHomotopy (Φ : Diffeotopy I ∞ M) (hΦ : ψ * Φ.final = φ) :
    ContinuousMap.Homotopy (⟨φ, φ.continuous⟩ : C(M, M)) ⟨ψ, ψ.continuous⟩ where
  toFun p := isotopyMap φ Φ p.1 p.2
  continuous_toFun := by simpa only [zpow_one] using continuous_isotopyMap_zpow (φ := φ) (Φ := Φ) 1
  map_zero_left x := by simp only [isotopyMap_zero, ContinuousMap.coe_mk]
  map_one_left x := by simp only [isotopyMap_one hΦ, ContinuousMap.coe_mk]

/-- The homotopy `(s, x) ↦ ψ_s^[n] x` from `φ^[n]` to `ψ^[n]`. -/
private def isotopyHomotopy (Φ : Diffeotopy I ∞ M) (hΦ : ψ * Φ.final = φ) (n : ℕ) :
    ContinuousMap.Homotopy (⟨(⇑φ)^[n], φ.continuous.iterate n⟩ : C(M, M))
      ⟨(⇑ψ)^[n], ψ.continuous.iterate n⟩ :=
  (isotopyMapHomotopy Φ hΦ).iterate n

/-- The homotopy `isotopyHomotopy Φ hΦ n` at time `s` is `ψ_s^[n]`. -/
private theorem isotopyHomotopy_apply (hΦ : ψ * Φ.final = φ) (n : ℕ) (p : unitInterval × M) :
    isotopyHomotopy Φ hΦ n p = (⇑(isotopyMap φ Φ p.1))^[n] p.2 :=
  ContinuousMap.Homotopy.iterate_apply _ _ _

/-! ### The closed orbits of the isotopy, carried to `Y_φ` -/

section Transport

variable [T2Space M] [LocallyCompactSpace M] [IsManifold I ∞ M]

/-- The diffeomorphism `F_s : Y_φ ≃ Y_(ψ_s)` induced by the diffeotopy `Φ` reparametrized to the
times `[0, s]`. -/
private def isotopyCongr (Φ : Diffeotopy I ∞ M) (s : unitInterval) :=
  congrDiffeotopy (isotopyDiffeotopy Φ s) (isotopyMap_mul_final_isotopyDiffeotopy (φ := φ) s)
    le_rfl

/-- Near an integer time `k`, the point `F_s⁻¹ [t, x]` is `[t - k, Φ_(s c (t - k))⁻¹ (ψ_s ^ k x)]`,
where `c` is the collared smooth transition. -/
private theorem isotopyCongr_symm_mk (s : unitInterval) (k : ℤ) {t : ℝ}
    (ht : t ∈ Ioo ((k : ℝ) - 1 / 4) (k + 1)) (x : M) :
    (isotopyCongr (φ := φ) Φ s).symm (mk (isotopyMap φ Φ s) t x) =
      mk φ (t - k) (Φ.symm (s * collaredSmoothTransitionUnit (t - k),
        (isotopyMap φ Φ s ^ k) x)) := by
  have hmk (y : M) : mk φ t ((φ ^ (-k)) y) = mk φ (t - k) y := by
    rw [← sub_add_cancel t (k : ℝ), mk_add_intCast, sub_add_cancel, ← Diffeomorph.mul_apply,
      ← zpow_add, add_neg_cancel, zpow_zero, Diffeomorph.one_apply]
  rw [isotopyCongr, congrDiffeotopy_symm, congrDiffeotopy_mk,
    diffeotopyFamily_eq_of_mem_Ioo ((isotopyDiffeotopy Φ s).mul_final_symm_eq_of_mul_final_eq
      (isotopyMap_mul_final_isotopyDiffeotopy s)) k ht, Diffeomorph.mul_apply,
    Diffeomorph.mul_apply, Diffeotopy.timeSlice_apply, isotopyDiffeotopy_symm_apply, hmk]

/-- The point `F_s⁻¹ [t, x]` depends continuously on `(s, t, x)`. -/
private theorem continuous_isotopyCongr_symm_mk :
    Continuous fun q : unitInterval × ℝ × M ↦
      (isotopyCongr (φ := φ) Φ q.1).symm (mk (isotopyMap φ Φ q.1) q.2.1 q.2.2) := by
  refine continuous_iff_continuousAt.2 fun q₀ ↦ ?_
  set k := ⌊q₀.2.1⌋
  have h₀ : q₀.2.1 ∈ Ioo ((k : ℝ) - 1 / 4) (k + 1) :=
    ⟨by linarith [Int.floor_le q₀.2.1], Int.lt_floor_add_one _⟩
  have hmem : {q : unitInterval × ℝ × M | q.2.1 ∈ Ioo ((k : ℝ) - 1 / 4) (k + 1)} ∈ 𝓝 q₀ :=
    (isOpen_Ioo.preimage (continuous_fst.comp continuous_snd)).mem_nhds h₀
  have ht : Continuous fun q : unitInterval × ℝ × M ↦ q.2.1 - k :=
    (continuous_fst.comp continuous_snd).sub continuous_const
  have hx : Continuous fun q : unitInterval × ℝ × M ↦ (isotopyMap φ Φ q.1 ^ k) q.2.2 :=
    (continuous_isotopyMap_zpow k).comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  have hG : Continuous fun q : unitInterval × ℝ × M ↦ mk φ (q.2.1 - k)
      (Φ.symm (q.1 * collaredSmoothTransitionUnit (q.2.1 - k), (isotopyMap φ Φ q.1 ^ k) q.2.2)) :=
    (continuous_uncurry_mk φ).comp (ht.prodMk (Φ.symm.contMDiff.continuous.comp
      ((continuous_fst.mul (continuous_collaredSmoothTransitionUnit.comp ht)).prodMk hx)))
  exact hG.continuousAt.congr
    (eventually_of_mem hmem fun q hq ↦ (isotopyCongr_symm_mk q.1 k hq q.2.2).symm)

/-- The set of pairs `(s, x)` with `ψ_s^[n] x = x`, the fixed set of the homotopy `ψ_s^[n]`. -/
private abbrev isotopyFixedSet (φ : M ≃ₘ⟮I, I⟯ M) (Φ : Diffeotopy I ∞ M) (n : ℕ) :
    Set (unitInterval × M) :=
  {p | (⇑(isotopyMap φ Φ p.1))^[n] p.2 = p.2}

/-- The closed orbit of `ψ_s` through a fixed point `x` of `ψ_s^[n]`, carried to `Y_φ` by `F_s⁻¹`
and parametrized by the unit interval: `τ ↦ F_s⁻¹ [n τ, x]`. -/
private def isotopyLoop (Φ : Diffeotopy I ∞ M) (n : ℕ) (p : isotopyFixedSet φ Φ n) :
    Path ((isotopyCongr (φ := φ) Φ p.val.1).symm (mk (isotopyMap φ Φ p.val.1) 0 p.val.2))
      ((isotopyCongr (φ := φ) Φ p.val.1).symm (mk (isotopyMap φ Φ p.val.1) 0 p.val.2)) where
  toFun τ :=
    (isotopyCongr (φ := φ) Φ p.val.1).symm (mk (isotopyMap φ Φ p.val.1) (n * τ) p.val.2)
  continuous_toFun := continuous_isotopyCongr_symm_mk.comp (continuous_const.prodMk
    ((continuous_const.mul continuous_subtypeVal).prodMk continuous_const))
  source' := by simp
  target' := by
    simp only [Set.Icc.coe_one, mul_one]
    rw [← zero_add (n : ℝ), mk_add_natCast, p.property]

private theorem isotopyLoop_apply (n : ℕ) (p : isotopyFixedSet φ Φ n) (τ : unitInterval) :
    isotopyLoop Φ n p τ =
      (isotopyCongr (φ := φ) Φ p.val.1).symm (mk (isotopyMap φ Φ p.val.1) (n * τ) p.val.2) :=
  (rfl)

/-- The family of carried closed orbits is continuous in the fixed point `(s, x)`. -/
private theorem continuous_isotopyLoop (n : ℕ) :
    Continuous ↿(isotopyLoop (φ := φ) Φ n) :=
  continuous_isotopyCongr_symm_mk.comp ((continuous_subtypeVal.comp continuous_fst).fst.prodMk
    ((continuous_const.mul (continuous_subtypeVal.comp continuous_snd)).prodMk
      (continuous_subtypeVal.comp continuous_fst).snd))

open scoped Classical in
/-- The label of `(s, x)`: when `ψ_s^[n] x = x`, the class `F_s⁻¹_* [γ_x] ∈ H₁(Y_φ; ℤ)` of the
closed orbit through `x`, and `0` otherwise. -/
private def isotopyLabel (Φ : Diffeotopy I ∞ M) (n : ℕ) (p : unitInterval × M) :
    ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1 :=
  if h : IsPeriodicPt (isotopyMap φ Φ p.1) n p.2 then
    ContinuousMap.singularHomologyMap ℤ 1
      (isotopyCongr (φ := φ) Φ p.1).symm.toHomeomorph.toContinuousMap (closedOrbitHomologyClass h)
  else 0

/-- At a fixed point `x` of `ψ_s^[n]`, the label is `F_s⁻¹_* [γ_x]`. -/
private theorem isotopyLabel_of_isPeriodicPt {n : ℕ} {p : unitInterval × M}
    (h : IsPeriodicPt (isotopyMap φ Φ p.1) n p.2) :
    isotopyLabel Φ n p = ContinuousMap.singularHomologyMap ℤ 1
      (isotopyCongr (φ := φ) Φ p.1).symm.toHomeomorph.toContinuousMap
        (closedOrbitHomologyClass h) := by
  simp only [isotopyLabel, h, dite_true]

/-- On the fixed set, the label is the class of the carried closed orbit. -/
private theorem isotopyLabel_eq_loopClass (n : ℕ) (p : isotopyFixedSet φ Φ n) :
    isotopyLabel Φ n p = H₁AddEquivHomology ℤ _ (loopClass ℤ (isotopyLoop Φ n p)) := by
  have hp : IsPeriodicPt (isotopyMap φ Φ p.val.1) n p.val.2 := p.property
  rw [isotopyLabel_of_isPeriodicPt hp, closedOrbitHomologyClass_def, AddCircle.fundamentalClass_def,
    ContinuousMap.singularHomologyMap_loopClass, ContinuousMap.singularHomologyMap_loopClass]
  refine congrArg _ (loopClass_eq_of_apply_eq _ _ fun τ ↦ ?_)
  rw [Path.map_coe, Path.map_coe, isotopyLoop_apply]
  simp only [Function.comp_apply, AddCircle.zsmulLoop_zero_apply_eq_coe, Int.cast_one, one_mul,
    ContinuousMap.coe_mk, closedOrbit_coe, Homeomorph.coe_toContinuousMap,
    Diffeomorph.coe_toHomeomorph]

/-- **The label is locally constant on the fixed set.** Nearby carried closed orbits are
conjugate loops of the manifold `Y_φ`. -/
private theorem isLocallyConstant_restrict_isotopyLabel (n : ℕ) :
    IsLocallyConstant fun p : isotopyFixedSet φ Φ n ↦ isotopyLabel (φ := φ) Φ n p := by
  have := (𝓘(ℝ).prod I).stronglyLocallyContractibleSpace
  have := ChartedSpace.stronglyLocallyContractibleSpace (ModelProd ℝ H) (SmoothMappingTorus φ)
  have := (StronglyLocallyContractibleSpace.locallyContractible
    (X := SmoothMappingTorus φ)).locallyPathConnectedSpace
  convert (isLocallyConstant_loopClass ℤ _ (continuous_isotopyLoop (φ := φ) (Φ := Φ) n)).comp
    (H₁AddEquivHomology ℤ _) using 1
  ext p
  exact isotopyLabel_eq_loopClass n p

/-- Equal diffeotopies and equal perturbations carry closed-orbit classes to equal classes. -/
private theorem singularHomologyMap_symm_congrDiffeotopy_congr {Θ Θ' : Diffeotopy I ∞ M}
    {ψ₁ ψ₂ : M ≃ₘ⟮I, I⟯ M} (h₁ : ψ₁ * Θ.final = φ) (h₂ : ψ₂ * Θ'.final = φ) (hΘ : Θ = Θ')
    (hψ : ψ₁ = ψ₂) {n : ℕ} {x : M} (hx₁ : IsPeriodicPt ψ₁ n x) (hx₂ : IsPeriodicPt ψ₂ n x) :
    ContinuousMap.singularHomologyMap ℤ 1
        (congrDiffeotopy Θ h₁ le_rfl).symm.toHomeomorph.toContinuousMap
          (closedOrbitHomologyClass hx₁) =
      ContinuousMap.singularHomologyMap ℤ 1
        (congrDiffeotopy Θ' h₂ le_rfl).symm.toHomeomorph.toContinuousMap
          (closedOrbitHomologyClass hx₂) := by
  subst hΘ hψ
  rfl

/-- At time `1` the label is the class `F⁻¹_* [γ_x]` carried by the diffeomorphism `F` induced
by `Φ`. -/
private theorem isotopyLabel_one (hΦ : ψ * Φ.final = φ) {n : ℕ} {x : M}
    (hx : IsPeriodicPt ψ n x) :
    isotopyLabel Φ n (1, x) = ContinuousMap.singularHomologyMap ℤ 1
      (congrDiffeotopy Φ hΦ le_rfl).symm.toHomeomorph.toContinuousMap
        (closedOrbitHomologyClass hx) := by
  have hx₁ : IsPeriodicPt (isotopyMap φ Φ 1) n x := by rwa [isotopyMap_one hΦ]
  rw [isotopyLabel_of_isPeriodicPt (p := (1, x)) hx₁]
  exact singularHomologyMap_symm_congrDiffeotopy_congr _ _ isotopyDiffeotopy_one
    (isotopyMap_one hΦ) _ _

/-- At time `0` the labels of two isotopies agree: both are carried by the diffeomorphism induced
by the constant diffeotopy. -/
private theorem isotopyLabel_zero (Φ' : Diffeotopy I ∞ M) {n : ℕ} {x : M}
    (hx : IsPeriodicPt φ n x) :
    isotopyLabel Φ n (0, x) = isotopyLabel (φ := φ) Φ' n (0, x) := by
  have h₀ : φ * (Diffeotopy.refl I ∞ M).final = φ := by
    rw [Diffeotopy.final_refl, ← Diffeomorph.one_def, mul_one]
  have hx₀ (Θ : Diffeotopy I ∞ M) : IsPeriodicPt (isotopyMap φ Θ 0) n x := by
    rwa [isotopyMap_zero]
  rw [isotopyLabel_of_isPeriodicPt (p := (0, x)) (hx₀ Φ),
    isotopyLabel_of_isPeriodicPt (p := (0, x)) (hx₀ Φ')]
  have e := singularHomologyMap_symm_congrDiffeotopy_congr
    (isotopyMap_mul_final_isotopyDiffeotopy 0) h₀ isotopyDiffeotopy_zero isotopyMap_zero (hx₀ Φ) hx
  have e' := singularHomologyMap_symm_congrDiffeotopy_congr
    (isotopyMap_mul_final_isotopyDiffeotopy 0) h₀ isotopyDiffeotopy_zero isotopyMap_zero (hx₀ Φ')
    hx
  exact e.trans e'.symm

end Transport

/-! ### Labelled counts of fixed points -/

section Count

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- The label is continuous on the fixed set of the homotopy `ψ_s^[n]`, being locally constant
there. -/
private theorem continuousOn_isotopyLabel (hΦ : ψ * Φ.final = φ) (n : ℕ)
    [TopologicalSpace (((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1)] :
    ContinuousOn (isotopyLabel (φ := φ) Φ n) {p | isotopyHomotopy Φ hΦ n p = p.2} := by
  simp only [isotopyHomotopy_apply]
  exact continuousOn_iff_continuous_domRestrict.2
    (isLocallyConstant_restrict_isotopyLabel n).continuous

/-- The labelled count of the fixed points of `ψ^[n]` is the fixed-point index of `φ^[n]` on an
open set containing exactly the fixed points of `φ^[n]` whose label at time `0` is `g`. -/
private theorem sum_fixedPointSign_eq_retractFixedPointIndex (hΦ : ψ * Φ.final = φ) {n : ℕ}
    [TopologicalSpace (((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1)]
    [DiscreteTopology (((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1)]
    (g : ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1) {s : Finset M}
    (hs : ∀ x, x ∈ s ↔ ∃ hx : IsPeriodicPt ψ n x, ContinuousMap.singularHomologyMap ℤ 1
      (congrDiffeotopy Φ hΦ le_rfl).symm.toHomeomorph.toContinuousMap
        (closedOrbitHomologyClass hx) = g)
    (h : ∀ x ∈ s, IsNondegenerateFixedPt I (⇑ψ)^[n] x) (U : Opens M)
    (hU : ∀ x, (⇑φ)^[n] x = x → (x ∈ U ↔ isotopyLabel Φ n (0, x) = g)) :
    ∑ x ∈ s, fixedPointSign I (⇑ψ)^[n] x =
      ((⟨(⇑φ)^[n], φ.continuous.iterate n⟩ : C(M, M)).comp
        U.subtypeVal).retractFixedPointIndex := by
  have := IsEuclideanNeighborhoodRetract.of_isManifold (M := M) I
  set H := isotopyHomotopy Φ hΦ n
  refine (retractFixedPointIndex_eq_sum_fixedPointSign_of_homotopy I H
    (isClosed_eq H.continuous continuous_snd).isCompact (continuousOn_isotopyLabel hΦ n) g hU
    (fun x ↦ ?_) h).symm
  rw [hs x]
  exact ⟨fun ⟨hx, hg⟩ ↦ ⟨hx, (isotopyLabel_one hΦ hx).trans hg⟩,
    fun ⟨hx, hg⟩ ↦ ⟨hx, (isotopyLabel_one hΦ hx).symm.trans hg⟩⟩

/-- **Signed counts of labelled fixed points do not depend on the perturbation.** Let `φ` be a
diffeomorphism of a compact boundaryless manifold, and let `ψ ∘ Φ₁ = φ` and `ψ' ∘ Φ'₁ = φ` for
diffeotopies `Φ` and `Φ'`, inducing diffeomorphisms `F : Y_φ ≃ Y_ψ` and `F' : Y_φ ≃ Y_ψ'`. For a
class `g ∈ H₁(Y_φ; ℤ)`, let `s` be the fixed points `x` of `ψ^[n]` whose closed orbits have class
`F⁻¹_* [γ_x] = g`, and `s'` those of `ψ'^[n]` with `F'⁻¹_* [γ_x] = g`, all nondegenerate. Then
`∑_{x ∈ s} sgn det (1 - d(ψ^[n])_x) = ∑_{x ∈ s'} sgn det (1 - d(ψ'^[n])_x)`. The map `φ` itself
may have degenerate fixed points. -/
theorem sum_fixedPointSign_eq_of_congrDiffeotopy {ψ' : M ≃ₘ⟮I, I⟯ M} (Φ Φ' : Diffeotopy I ∞ M)
    (hΦ : ψ * Φ.final = φ) (hΦ' : ψ' * Φ'.final = φ) {n : ℕ}
    (g : ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1)
    {s s' : Finset M}
    (hs : ∀ x, x ∈ s ↔ ∃ hx : IsPeriodicPt ψ n x, ContinuousMap.singularHomologyMap ℤ 1
      (congrDiffeotopy Φ hΦ le_rfl).symm.toHomeomorph.toContinuousMap
        (closedOrbitHomologyClass hx) = g)
    (hs' : ∀ x, x ∈ s' ↔ ∃ hx : IsPeriodicPt ψ' n x, ContinuousMap.singularHomologyMap ℤ 1
      (congrDiffeotopy Φ' hΦ' le_rfl).symm.toHomeomorph.toContinuousMap
        (closedOrbitHomologyClass hx) = g)
    (h : ∀ x ∈ s, IsNondegenerateFixedPt I (⇑ψ)^[n] x)
    (h' : ∀ x ∈ s', IsNondegenerateFixedPt I (⇑ψ')^[n] x) :
    ∑ x ∈ s, fixedPointSign I (⇑ψ)^[n] x = ∑ x ∈ s', fixedPointSign I (⇑ψ')^[n] x := by
  -- Labels are compared in the discrete topology.
  let _ : TopologicalSpace
      (((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1) := ⊥
  have : DiscreteTopology
      (((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1) := ⟨rfl⟩
  -- Both counts are the index of `φ^[n]` on the points that are not fixed points of another label.
  set H := isotopyHomotopy Φ hΦ n
  have hU (x : M) (hx : (⇑φ)^[n] x = x) :=
    H.mem_labelOpens_iff (isClosed_eq H.continuous continuous_snd)
      (continuousOn_isotopyLabel hΦ n) g (t := 0) (by rwa [H.apply_zero])
  rw [sum_fixedPointSign_eq_retractFixedPointIndex hΦ g hs h _ hU,
    sum_fixedPointSign_eq_retractFixedPointIndex hΦ' g hs' h' _ fun x hx ↦ ?_]
  rw [← isotopyLabel_zero Φ' hx]
  exact hU x hx

end Count

/-! ### The orbit zeta function in `H₁` of the original mapping torus -/

section Zeta

open NovikovSeries

variable [FiniteDimensional ℝ E] [T2Space M] [LocallyCompactSpace M] [IsManifold I ∞ M]

/-- The class `F⁻¹_* [γ_x] ∈ H₁(Y_φ; ℤ)` of the closed orbit through a point `x` of period `n` of
`ψ`, carried by the diffeomorphism `F : Y_φ ≃ Y_ψ` induced by `Φ`. -/
private abbrev carriedClass (hΦ : ψ * Φ.final = φ) {n : ℕ} {x : M} (hx : IsPeriodicPt ψ n x) :
    ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1 :=
  ContinuousMap.singularHomologyMap ℤ 1
    (congrDiffeotopy Φ hΦ le_rfl).symm.toHomeomorph.toContinuousMap (closedOrbitHomologyClass hx)

/-- The carried class of a closed orbit of period `n` has time period `n`. -/
private theorem intTimePeriodHom_carriedClass (hΦ : ψ * Φ.final = φ) {n : ℕ} {x : M}
    (hx : IsPeriodicPt ψ n x) : intTimePeriodHom φ (carriedClass hΦ hx) = n := by
  rw [← intTimePeriodHom_closedOrbitHomologyClass hx,
    ← intTimePeriodHom_comp_singularHomologyMap_symm_congrDiffeotopy Φ hΦ, AddMonoidHom.comp_apply,
    LinearMap.toAddMonoidHom_coe]

variable {ι : Type*} {x : ι → M} {d : ι → ℕ} (K : Type*) [CommRing K] [Algebra ℚ K]

open scoped Classical in
/-- The term `sgn det (1 - d(ψ^[n])_y) / n` of a pair `(n, y)`, `ψ^[n] y = y`, in the coefficient at
`g` of the logarithm of the carried orbit zeta function of `ψ`: it is `0` unless the closed orbit
through `y` carries to `g`. -/
private def labelledTerm (hΦ : ψ * Φ.final = φ)
    (g : ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1)
    (q : {q : ℕ × M // 0 < q.1 ∧ IsPeriodicPt ψ q.1 q.2}) : K :=
  if carriedClass hΦ q.property.2 = g then algebraMap ℚ K
    ((SignType.sign (LinearMap.det (LinearMap.id -
      fixedPointDerivative I (⇑ψ)^[q.val.1] ⟨q.val.2, q.property.2.eq⟩)) : ℤ) / q.val.1)
  else 0

open scoped Classical in
/-- The coefficient at `g` of the logarithm of the carried orbit zeta function of `ψ` is the sum of
`sgn det (1 - d(ψ^[n])_y) / n` over the pairs `(n, y)`, `ψ^[n] y = y`, whose closed orbits carry to
`g`. -/
private theorem coeff_orbitLog_carriedClass (hΦ : ψ * Φ.final = φ)
    (hfin : ∀ n, 0 < n → (ptsOfPeriod ψ n).Finite) (hxd : ∀ i, IsPeriodicPt ψ (d i) (x i))
    (hd : ∀ i, 0 < d i) (hmin : ∀ i, minimalPeriod ψ (x i) = d i)
    (hrep : ∀ y ∈ periodicPts ψ, ∃! i, ∃ j, (⇑ψ)^[j] (x i) = y)
    (g : ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1) :
    (orbitLog K (timePeriodHom φ) (fun i ↦ carriedClass hΦ (hxd i))
        (fun i n ↦ SignType.sign (LinearMap.det (LinearMap.id -
          fixedPointDerivative I (⇑ψ)^[d i * n] ⟨x i, ((hxd i).mul_const n).eq⟩)))).coeff g =
      ∑ᶠ q : {q : ℕ × M // 0 < q.1 ∧ IsPeriodicPt ψ q.1 q.2}, labelledTerm K hΦ g q := by
  classical
  have hs := (hasSum_single_sign_det_div_orbitLog hfin hxd hd hmin hrep K).map
    (mapRingHom (RingHom.id K) _ (exists_period_rescale_singularHomologyMap_symm_congrDiffeotopy
      Φ hΦ)) (continuous_mapRingHom _ _ _)
  rw [mapRingHom_orbitLog _ _ _ (fun i ↦ timePeriodHom_closedOrbitHomologyClass_pos (hxd i) (hd i))
    (tendsto_timePeriodHom_closedOrbitHomologyClass hfin
      (injective_of_existsUnique_iterate (fun i ↦ mk_mem_periodicPts (hd i) (hxd i)) hrep) hxd hd)]
    at hs
  refine (coeff_eq_finsum_of_hasSum hs g).trans (finsum_congr fun q ↦ ?_)
  simp only [Function.comp_apply, mapRingHom_apply, map_single, RingHom.id_apply,
    AddMonoidHom.coe_ofClass, LinearMap.toAddMonoidHom_coe, coeff_single, Pi.single_apply,
    eq_comm (a := g), carriedClass, labelledTerm]

/-- No closed orbit carries to a class of nonpositive time period. -/
private theorem finsum_labelledTerm_eq_zero (hΦ : ψ * Φ.final = φ)
    (g : ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1)
    (hg : intTimePeriodHom φ g ≤ 0) :
    ∑ᶠ q : {q : ℕ × M // 0 < q.1 ∧ IsPeriodicPt ψ q.1 q.2}, labelledTerm K hΦ g q = 0 :=
  finsum_eq_zero_of_forall_eq_zero fun q ↦ ite_eq_right fun h ↦ by
    have := intTimePeriodHom_carriedClass hΦ q.property.2
    rw [h] at this
    have := q.property.1
    omega

open scoped Classical in
/-- When the fixed points of `ψ^[n]` whose closed orbits carry to `g` are nondegenerate, the sum
of their signs `sgn det (1 - d(ψ^[n])_y)` is their signed count. -/
private theorem finsum_ite_sign_det_eq_sum_fixedPointSign (hΦ : ψ * Φ.final = φ) {n : ℕ}
    (g : ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1) {s : Finset M}
    (hs : ∀ x, x ∈ s ↔ ∃ hx : IsPeriodicPt ψ n x, carriedClass hΦ hx = g)
    (h : ∀ x ∈ s, IsNondegenerateFixedPt I (⇑ψ)^[n] x) :
    (∑ᶠ y : {y : M // (⇑ψ)^[n] y = y}, if carriedClass hΦ (n := n) y.property = g then
        (SignType.sign (LinearMap.det (LinearMap.id - fixedPointDerivative I (⇑ψ)^[n] y)) : ℤ)
        else 0) = ∑ x ∈ s, fixedPointSign I (⇑ψ)^[n] x := by
  let G (x : M) : ℤ := if x ∈ s then fixedPointSign I (⇑ψ)^[n] x else 0
  have hterm (y : {y : M // (⇑ψ)^[n] y = y}) :
      (if carriedClass hΦ (n := n) y.property = g then (SignType.sign (LinearMap.det
        (LinearMap.id - fixedPointDerivative I (⇑ψ)^[n] y)) : ℤ) else 0) = G y := by
    by_cases hy : (y : M) ∈ s
    · rw [ite_eq_left ((hs y).1 hy).2]
      simp only [G, ite_eq_left hy]
      rw [(h y hy).fixedPointSign_eq_sign,
        fixedPointDet_eq_det_id_sub_fixedPointDerivative y.property]
    · rw [ite_eq_right fun h' ↦ hy ((hs y).2 ⟨y.property, h'⟩)]
      simp only [G, ite_eq_right hy]
  rw [finsum_congr hterm, finsum_eq_sum_of_support_subset _ (s := s.subtype _) fun y hy ↦
      Finset.mem_subtype.2 (by_contra fun h ↦ hy (ite_eq_right h)),
    Finset.sum_subtype_of_mem G (p := fun y ↦ (⇑ψ)^[n] y = y) fun x hx ↦ ((hs x).1 hx).1,
    Finset.sum_congr rfl fun x hx ↦ ite_eq_left hx]

open scoped Classical in
/-- The closed orbits carrying to a class `g` of time period `n > 0` are those of the fixed points
of `ψ^[n]` of label `g`, each contributing `sgn det (1 - d(ψ^[n])_y) / n`. -/
private theorem finsum_labelledTerm_eq_sum (hΦ : ψ * Φ.final = φ)
    (hnd : ∀ N, IsNondegenerateUpToPeriod I ψ N) {n : ℕ} (hn : 0 < n)
    (g : ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1)
    (hg : intTimePeriodHom φ g = n) {s : Finset M}
    (hs : ∀ x, x ∈ s ↔ ∃ hx : IsPeriodicPt ψ n x, carriedClass hΦ hx = g) :
    ∑ᶠ q : {q : ℕ × M // 0 < q.1 ∧ IsPeriodicPt ψ q.1 q.2}, labelledTerm K hΦ g q =
      algebraMap ℚ K ((n : ℚ)⁻¹ * ∑ x ∈ s, (fixedPointSign I (⇑ψ)^[n] x : ℚ)) := by
  -- Only the pairs of period `n` contribute.
  refine (finsum_congr fun q ↦ ?_).trans ((finsum_ite_fst_eq_finsum_fixedPoints_iterate hn
    (labelledTerm K hΦ g)).trans ?_)
  · -- A closed orbit carrying to `g` has period `n`.
    by_cases hq : carriedClass hΦ q.property.2 = g
    · have hqn : q.val.1 = n := by
        exact_mod_cast (intTimePeriodHom_carriedClass hΦ _).symm.trans ((congrArg _ hq).trans hg)
      rw [ite_eq_left hqn]
    · rw [labelledTerm, ite_eq_right hq, ite_self]
  · -- On the fixed points of `ψ^[n]`, the term is the integer term of the signed count over `n`.
    rw [← Int.cast_sum, ← finsum_ite_sign_det_eq_sum_fixedPointSign hΦ g hs
      fun y hy ↦ (hnd n).isNondegenerateFixedPt hn le_rfl ((hs y).1 hy).1]
    refine ((AddMonoidHom.map_finsum ((algebraMap ℚ K).toAddMonoidHom.comp
      ((AddMonoidHom.mulLeft (n : ℚ)⁻¹).comp (Int.castAddHom ℚ))) ?_).trans
        (finsum_congr fun y ↦ ?_)).symm
    · exact (s.finite_toSet.preimage Subtype.val_injective.injOn).subset fun y hy ↦
        by_contra fun h ↦ hy (ite_eq_right fun h' ↦ h ((hs y).2 ⟨y.property, h'⟩))
    · by_cases hy : carriedClass hΦ (n := n) y.property = g
      · simp [labelledTerm, hy, div_eq_inv_mul]
      · simp [labelledTerm, hy]

omit [FiniteDimensional ℝ E] in
open scoped Classical in
/-- A point lies in the finite set of the fixed points of `ψ^[n]` filtered by label `g` exactly
when it is a fixed point of `ψ^[n]` whose closed orbit carries to `g`. -/
private theorem mem_filter_carriedClass_iff {n : ℕ} (hfin : (ptsOfPeriod ψ n).Finite)
    (hΦ : ψ * Φ.final = φ)
    (g : ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1) (y : M) :
    y ∈ hfin.toFinset.filter (fun y ↦ ∃ hy : IsPeriodicPt ψ n y, carriedClass hΦ hy = g) ↔
      ∃ hy : IsPeriodicPt ψ n y, carriedClass hΦ hy = g :=
  Finset.mem_filter.trans ⟨fun h ↦ h.2, fun h ↦ ⟨hfin.mem_toFinset.2 h.1, h⟩⟩

/-- The carried class of a closed orbit of period `n` has time period `n`, as a real number. -/
private theorem timePeriodHom_carriedClass (hΦ : ψ * Φ.final = φ) {n : ℕ} {x : M}
    (hx : IsPeriodicPt ψ n x) : timePeriodHom φ (carriedClass hΦ hx) = n := by
  rw [← intCast_intTimePeriodHom, intTimePeriodHom_carriedClass]
  norm_cast

/-- The carried class of a closed orbit of positive period has positive time period. -/
private theorem timePeriodHom_carriedClass_pos (hΦ : ψ * Φ.final = φ) {n : ℕ} {x : M}
    (hx : IsPeriodicPt ψ n x) (hn : 0 < n) : 0 < timePeriodHom φ (carriedClass hΦ hx) := by
  rw [timePeriodHom_carriedClass hΦ hx]
  exact_mod_cast hn

/-- The logarithm of the carried orbit zeta function of `ψ` has no terms of nonpositive period. -/
private theorem orbitLog_carriedClass_mem_posIdeal (hΦ : ψ * Φ.final = φ)
    (hxd : ∀ i, IsPeriodicPt ψ (d i) (x i)) (hd : ∀ i, 0 < d i) :
    (⟨orbitLog K (timePeriodHom φ) (fun i ↦ carriedClass hΦ (hxd i))
        (fun i n ↦ SignType.sign (LinearMap.det (LinearMap.id -
          fixedPointDerivative I (⇑ψ)^[d i * n] ⟨x i, ((hxd i).mul_const n).eq⟩))),
      orbitLog_mem_nonnegSubring (fun i ↦ (timePeriodHom_carriedClass_pos hΦ (hxd i) (hd i)).le)
        _⟩ : nonnegSubring K (timePeriodHom φ)) ∈ posIdeal K (timePeriodHom φ) :=
  orbitLog_mem_posIdeal (fun i ↦ timePeriodHom_carriedClass_pos hΦ (hxd i) (hd i)) _

open scoped Classical in
/-- **Below a cutoff, `n` times a coefficient of the logarithm is a labelled count.** Let the
iterates `ψ^[m]`, `0 < m ≤ C`, have finitely many fixed points, and let `x i` be points of least
periods `d i > 0`, one on each periodic orbit of `ψ`. For a class `g` of time period `0 < n ≤ C`,
`n` times the coefficient at `g` of the logarithm of the carried orbit zeta function of the orbits
of period at most `C` is the sum of `sgn det (1 - d(ψ^[n])_y)` over the fixed points `y` of
`ψ^[n]` whose closed orbits carry to `g`. -/
private theorem natCast_mul_coeff_orbitLog_carriedClass_of_le (hΦ : ψ * Φ.final = φ) {C : ℕ}
    (hfin : ∀ n, 0 < n → n ≤ C → (ptsOfPeriod ψ n).Finite)
    (hxd : ∀ i, IsPeriodicPt ψ (d i) (x i)) (hd : ∀ i, 0 < d i)
    (hmin : ∀ i, minimalPeriod ψ (x i) = d i)
    (hrep : ∀ y ∈ periodicPts ψ, ∃! i, ∃ j, (⇑ψ)^[j] (x i) = y) {n : ℕ} (hn : 0 < n)
    (hnC : n ≤ C) (g : ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1)
    (hg : intTimePeriodHom φ g = n) :
    (n : K) * (orbitLog K (timePeriodHom φ)
        (fun i : {i // d i ≤ C} ↦ carriedClass hΦ (hxd i))
        (fun i m ↦ SignType.sign (LinearMap.det (LinearMap.id -
          fixedPointDerivative I (⇑ψ)^[d i * m] ⟨x i, ((hxd i).mul_const m).eq⟩)))).coeff g =
      ((∑ᶠ y : {y : M // (⇑ψ)^[n] y = y}, if carriedClass hΦ (n := n) y.property = g then
        (SignType.sign (LinearMap.det (LinearMap.id - fixedPointDerivative I (⇑ψ)^[n] y)) : ℤ)
        else 0 : ℤ) : K) := by
  have := (finite_setOf_le_of_finite_ptsOfPeriod hfin (injective_of_existsUnique_iterate
    (fun i ↦ mk_mem_periodicPts (hd i) (hxd i)) hrep) hxd hd).to_subtype
  -- Read the coefficient at `g` as a coefficient of a univariate orbit logarithm.
  rw [coeff_orbitLog_eq_coeff_orbitLog_natCast (d := fun i : {i // d i ≤ C} ↦ d i)
      (fun i ↦ timePeriodHom_carriedClass hΦ (hxd i)) (fun i ↦ hd i)
      (by simp [Filter.cofinite_eq_bot]) _ (by rw [← intCast_intTimePeriodHom, hg]; norm_cast),
    natCast_mul_coeff_orbitLog_natCast (d := fun i : {i // d i ≤ C} ↦ d i) (fun i ↦ hd i)
      (by simp [Filter.cofinite_eq_bot]) _ hn.ne']
  congr 1
  -- Sort the fixed points of `ψ^[n]` by orbit; an orbit whose period divides `n ≤ C` has period at
  -- most `C`, so the orbits of larger period contribute nothing.
  have hR := finsum_fixedPoints_iterate_eq_finsum_ite hmin hd hrep hn (hfin n hn hnC)
    (fun q ↦ if carriedClass hΦ q.property.2 = g then (SignType.sign (LinearMap.det
      (LinearMap.id - fixedPointDerivative I (⇑ψ)^[q.val.1] ⟨q.val.2, q.property.2.eq⟩)) : ℤ)
      else 0)
    (fun i m ↦ if m • carriedClass hΦ (hxd i) = g then (SignType.sign (LinearMap.det
      (LinearMap.id - fixedPointDerivative I (⇑ψ)^[d i * m] ⟨x i, ((hxd i).mul_const m).eq⟩)) : ℤ)
      else 0) (fun i k j h ↦ ?_)
  · refine Eq.trans ?_ hR.symm
    simp only [nsmul_eq_mul]
    rw [← TauCeti.finsum_comp_eq_of_injective (Subtype.val_injective (p := fun i ↦ d i ≤ C)) _
      fun i hi ↦ ite_eq_right fun hdvd ↦ hi ⟨⟨i, (Nat.le_of_dvd hn hdvd).trans hnC⟩, rfl⟩]
  · -- The closed orbit through `ψ^[j] (x i)` of period `d i * (k + 1)` carries to
    -- `(k + 1) • F⁻¹_* [γ_(x i)]`, and its sign is that of `x i`.
    have key (m : ℕ) (hm : m = (k + 1) * d i) (h' : IsPeriodicPt ψ m ((⇑ψ)^[j] (x i))) :
        closedOrbitHomologyClass h' = (k + 1) • closedOrbitHomologyClass (hxd i) := by
      subst hm
      rw [closedOrbitHomologyClass_apply_iterate ((hxd i).const_mul (k + 1)) j,
        closedOrbitHomologyClass_const_mul]
    simp only [carriedClass, key _ (Nat.mul_comm _ _) h.2, map_nsmul]
    rw [det_id_sub_fixedPointDerivative_apply_iterate ((hxd i).mul_const (k + 1))
      (fun _ ↦ ψ.contMDiff.mdifferentiable (by simp) _) j]

end Zeta

section ZetaCompact

open NovikovSeries

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M] [IsManifold I ∞ M]
  {ι : Type*} {x : ι → M} {d : ι → ℕ} (K : Type*) [CommRing K] [Algebra ℚ K]

/-- **The orbit zeta function of a perturbation does not depend on the perturbation, in
`H₁(Y_φ; ℤ)`.** Let `φ` be a diffeomorphism of a compact boundaryless manifold, possibly with
degenerate periodic points, and let `ψ ∘ Φ₁ = φ` and `ψ' ∘ Φ'₁ = φ` for diffeotopies `Φ` and `Φ'`,
all iterates of `ψ` and `ψ'` having only nondegenerate fixed points, with orbit representatives
`x i` of least periods `d i` and `x' i` of least periods `d' i`. Over a `ℚ`-algebra `K`, the orbit
zeta functions of `ψ` and `ψ'`, transported to the Novikov completion of `H₁(Y_φ; ℤ)` through the
diffeomorphisms `Y_φ ≃ Y_ψ` and `Y_φ ≃ Y_ψ'` induced by `Φ` and `Φ'`, are equal. No condition is
imposed on `H₁(Y_φ; ℤ)`: the components of the classes in the kernel of the time period, torsion
and free, are kept. -/
theorem orbitZeta_symm_congrDiffeotopy_eq_orbitZeta_symm_congrDiffeotopy (Φ : Diffeotopy I ∞ M)
    (hΦ : ψ * Φ.final = φ)
    (hxd : ∀ i, IsPeriodicPt ψ (d i) (x i)) (hd : ∀ i, 0 < d i)
    (hmin : ∀ i, minimalPeriod ψ (x i) = d i)
    (hrep : ∀ y ∈ periodicPts ψ, ∃! i, ∃ j, (⇑ψ)^[j] (x i) = y)
    (hnd : ∀ N, IsNondegenerateUpToPeriod I ψ N)
    {ψ' : M ≃ₘ⟮I, I⟯ M} (Φ' : Diffeotopy I ∞ M) (hΦ' : ψ' * Φ'.final = φ)
    {ι' : Type*} {x' : ι' → M} {d' : ι' → ℕ}
    (hxd' : ∀ i, IsPeriodicPt ψ' (d' i) (x' i)) (hd' : ∀ i, 0 < d' i)
    (hmin' : ∀ i, minimalPeriod ψ' (x' i) = d' i)
    (hrep' : ∀ y ∈ periodicPts ψ', ∃! i, ∃ j, (⇑ψ')^[j] (x' i) = y)
    (hnd' : ∀ N, IsNondegenerateUpToPeriod I ψ' N) :
    orbitZeta K (timePeriodHom φ) (fun i ↦ ContinuousMap.singularHomologyMap ℤ 1
          (congrDiffeotopy Φ hΦ le_rfl).symm.toHomeomorph.toContinuousMap
            (closedOrbitHomologyClass (hxd i)))
        (fun i n ↦ SignType.sign (LinearMap.det (LinearMap.id -
          fixedPointDerivative I (⇑ψ)^[d i * n] ⟨x i, ((hxd i).mul_const n).eq⟩))) =
      orbitZeta K (timePeriodHom φ) (fun i ↦ ContinuousMap.singularHomologyMap ℤ 1
          (congrDiffeotopy Φ' hΦ' le_rfl).symm.toHomeomorph.toContinuousMap
            (closedOrbitHomologyClass (hxd' i)))
        (fun i n ↦ SignType.sign (LinearMap.det (LinearMap.id -
          fixedPointDerivative I (⇑ψ')^[d' i * n] ⟨x' i, ((hxd' i).mul_const n).eq⟩))) := by
  classical
  have hfin := finite_ptsOfPeriod_of_forall_isNondegenerateUpToPeriod hnd ψ.continuous
  have hfin' := finite_ptsOfPeriod_of_forall_isNondegenerateUpToPeriod hnd' ψ'.continuous
  rw [orbitZeta_def, orbitZeta_def]
  congr 1
  -- Compare the coefficients of the logarithms class by class.
  ext g
  rw [coeff_orbitLog_carriedClass K hΦ hfin hxd hd hmin hrep g,
    coeff_orbitLog_carriedClass K hΦ' hfin' hxd' hd' hmin' hrep' g]
  rcases le_or_gt (intTimePeriodHom φ g) 0 with hg | hg
  · rw [finsum_labelledTerm_eq_zero K hΦ g hg, finsum_labelledTerm_eq_zero K hΦ' g hg]
  -- For `g` of time period `n > 0`, both are the labelled counts of the fixed points of the
  -- `n`-th iterates, divided by `n`.
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hg.le
  have hn₀ : 0 < n := by omega
  have hs := mem_filter_carriedClass_iff (hfin n hn₀) hΦ g
  have hs' := mem_filter_carriedClass_iff (hfin' n hn₀) hΦ' g
  rw [finsum_labelledTerm_eq_sum K hΦ hnd hn₀ g hn hs,
    finsum_labelledTerm_eq_sum K hΦ' hnd' hn₀ g hn hs']
  have h := sum_fixedPointSign_eq_of_congrDiffeotopy Φ Φ' hΦ hΦ' g hs hs'
    (fun y hy ↦ (hnd n).isNondegenerateFixedPt hn₀ le_rfl ((hs y).1 hy).1)
    (fun y hy ↦ (hnd' n).isNondegenerateFixedPt hn₀ le_rfl ((hs' y).1 hy).1)
  congr 2
  exact_mod_cast h

/-- **Independence of the perturbation in `H₁(Y_φ; ℤ)`, below a cutoff.** Let `φ` be a
diffeomorphism of a compact boundaryless manifold, possibly with degenerate periodic points, and
let `ψ ∘ Φ₁ = φ` and `ψ' ∘ Φ'₁ = φ` for diffeotopies `Φ` and `Φ'`, the iterates of `ψ` and `ψ'` up
to the period `C` having only nondegenerate fixed points, with orbit representatives `x i` of least
periods `d i` and `x' i` of least periods `d' i`. Over a `ℚ`-algebra `K`, the orbit zeta functions
of the periodic orbits of `ψ` and of `ψ'` of period at most `C`, transported to the Novikov
completion of `H₁(Y_φ; ℤ)` through the diffeomorphisms `Y_φ ≃ Y_ψ` and `Y_φ ≃ Y_ψ'` induced by `Φ`
and `Φ'`, agree in every period at most `C`. No condition is imposed on `H₁(Y_φ; ℤ)` or on the
iterates beyond `C`: the components of the classes in the kernel of the time period, torsion and
free, are kept. -/
theorem orbitZeta_symm_congrDiffeotopy_sub_orbitZeta_symm_congrDiffeotopy_mem_periodFiltration
    (Φ : Diffeotopy I ∞ M) (hΦ : ψ * Φ.final = φ)
    (hxd : ∀ i, IsPeriodicPt ψ (d i) (x i)) (hd : ∀ i, 0 < d i)
    (hmin : ∀ i, minimalPeriod ψ (x i) = d i)
    (hrep : ∀ y ∈ periodicPts ψ, ∃! i, ∃ j, (⇑ψ)^[j] (x i) = y)
    {C : ℕ} (hnd : IsNondegenerateUpToPeriod I ψ C)
    {ψ' : M ≃ₘ⟮I, I⟯ M} (Φ' : Diffeotopy I ∞ M) (hΦ' : ψ' * Φ'.final = φ)
    {ι' : Type*} {x' : ι' → M} {d' : ι' → ℕ}
    (hxd' : ∀ i, IsPeriodicPt ψ' (d' i) (x' i)) (hd' : ∀ i, 0 < d' i)
    (hmin' : ∀ i, minimalPeriod ψ' (x' i) = d' i)
    (hrep' : ∀ y ∈ periodicPts ψ', ∃! i, ∃ j, (⇑ψ')^[j] (x' i) = y)
    (hnd' : IsNondegenerateUpToPeriod I ψ' C) :
    orbitZeta K (timePeriodHom φ) (fun i : {i // d i ≤ C} ↦ ContinuousMap.singularHomologyMap ℤ 1
          (congrDiffeotopy Φ hΦ le_rfl).symm.toHomeomorph.toContinuousMap
            (closedOrbitHomologyClass (hxd i)))
        (fun i n ↦ SignType.sign (LinearMap.det (LinearMap.id -
          fixedPointDerivative I (⇑ψ)^[d i * n] ⟨x i, ((hxd i).mul_const n).eq⟩))) -
      orbitZeta K (timePeriodHom φ) (fun i : {i // d' i ≤ C} ↦ ContinuousMap.singularHomologyMap
          ℤ 1 (congrDiffeotopy Φ' hΦ' le_rfl).symm.toHomeomorph.toContinuousMap
            (closedOrbitHomologyClass (hxd' i)))
        (fun i n ↦ SignType.sign (LinearMap.det (LinearMap.id -
          fixedPointDerivative I (⇑ψ')^[d' i * n] ⟨x' i, ((hxd' i).mul_const n).eq⟩))) ∈
      periodFiltration K (timePeriodHom φ) (C + 1) := by
  classical
  have hfin (n : ℕ) (hn : 0 < n) (hnC : n ≤ C) := hnd.finite_ptsOfPeriod ψ.continuous hn hnC
  have hfin' (n : ℕ) (hn : 0 < n) (hnC : n ≤ C) := hnd'.finite_ptsOfPeriod ψ'.continuous hn hnC
  have hΛ := orbitLog_carriedClass_mem_posIdeal K hΦ (fun i : {i // d i ≤ C} ↦ hxd i) fun i ↦ hd i
  have hΛ' := orbitLog_carriedClass_mem_posIdeal K hΦ' (fun i : {i // d' i ≤ C} ↦ hxd' i)
    fun i ↦ hd' i
  -- Compare the logarithms, coefficient by coefficient below the cutoff.
  rw [orbitZeta_def, orbitZeta_def]
  refine (exp_sub_exp_mem_periodFiltration_iff hΛ hΛ').2 (mem_periodFiltration.2 fun g hg ↦ ?_)
  rw [coeff_sub, sub_eq_zero]
  rcases le_or_gt (intTimePeriodHom φ g) 0 with hg₀ | hg₀
  · -- Both logarithms vanish in nonpositive periods.
    have h0 : timePeriodHom φ g ≤ 0 := by
      rw [← intCast_intTimePeriodHom]
      exact_mod_cast hg₀
    rw [mem_posIdeal.1 hΛ g h0, mem_posIdeal.1 hΛ' g h0]
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hg₀.le
  have hn₀ : 0 < n := by omega
  have hnC : n ≤ C := by
    have h : ((n : ℤ) : ℝ) < C + 1 := by rwa [← hn, intCast_intTimePeriodHom]
    have : n < C + 1 := by exact_mod_cast h
    omega
  -- `n` times each coefficient at `g` is the labelled count of the fixed points of the `n`-th
  -- iterate, and these counts agree.
  have hunit : IsUnit (n : K) := by
    rw [← map_natCast (algebraMap ℚ K)]
    exact (isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 hn₀.ne')).map _
  refine hunit.mul_left_cancel ?_
  rw [natCast_mul_coeff_orbitLog_carriedClass_of_le K hΦ hfin hxd hd hmin hrep hn₀ hnC g hn,
    natCast_mul_coeff_orbitLog_carriedClass_of_le K hΦ' hfin' hxd' hd' hmin' hrep' hn₀ hnC g hn]
  have hs := mem_filter_carriedClass_iff (hfin n hn₀ hnC) hΦ g
  have hs' := mem_filter_carriedClass_iff (hfin' n hn₀ hnC) hΦ' g
  have hnds := fun y hy ↦ hnd.isNondegenerateFixedPt hn₀ hnC ((hs y).1 hy).1
  have hnds' := fun y hy ↦ hnd'.isNondegenerateFixedPt hn₀ hnC ((hs' y).1 hy).1
  rw [finsum_ite_sign_det_eq_sum_fixedPointSign hΦ g hs hnds,
    finsum_ite_sign_det_eq_sum_fixedPointSign hΦ' g hs' hnds',
    sum_fixedPointSign_eq_of_congrDiffeotopy Φ Φ' hΦ hΦ' g hs hs' hnds hnds']

end ZetaCompact

end TauCeti.SmoothMappingTorus
