/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.Soliton.EinsteinRigidity
import TauCeti.Analysis.InnerProductSpace.AlgebraicCurvature.Reaction.Ricci.Contact
import TauCeti.Geometry.RicciFlow.Soliton.RicciCurvature
import TauCeti.Geometry.RicciFlow.Soliton.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci.Pinching
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.RicciBounds

/-!
# Compact three-dimensional gradient Ricci solitons

A compact boundaryless three-dimensional gradient Ricci soliton with positive
Ricci curvature is Einstein. At a minimum of the normalized Ricci quadratic
form with parameter `s`, the soliton identities and the maximum principle give
`Ric(Q)(v,v) ≤ (s/3) Scal(Q)` for the curvature reaction `Q`. This forces `s = 1`, the
endpoint of the pinching family, where the trace-free Ricci tensor vanishes. The soliton
potential is locally constant and the sectional curvature equals half the soliton constant.

## References

* T. Ivey, *Ricci solitons on compact three-manifolds*, Differential Geom. Appl. 3 (1993),
  301–307. This file proves the positive-Ricci gradient case.
* R. S. Hamilton, *Three-manifolds with positive Ricci curvature*, J. Differential Geom. 17
  (1982), 255–306, §§9–10.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle CovariantDerivative Module TauCeti.FourTensor
open scoped ContDiff InnerProductSpace Manifold

namespace TauCeti.Manifold.SatisfiesGradientRicciSolitonEquation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  [I.Boundaryless] [CompactSpace M] {f : M → ℝ} {c : ℝ}
  (hsol : SatisfiesGradientRicciSolitonEquation (I := I) f c)

local notation "∇" => leviCivitaConnection I M

include hsol

/-- The Ricci tensor of a compact boundaryless three-dimensional gradient Ricci soliton with
positive Ricci curvature is pointwise proportional to the metric. -/
theorem ricciTensor_eq_scalarCurvature_div_three_smul_inner_of_ricciTensor_pos
    (hf : ContMDiff I 𝓘(ℝ) 2 f) (hdim : finrank ℝ E = 3)
    (hRic : ∀ (y : M) (w : TangentSpace I y), w ≠ 0 → 0 < ∇.ricciTensor y w w)
    (p : M) : ∇.ricciTensor p = (∇.scalarCurvature p / 3) • innerₗ (TangentSpace I p) := by
  have hf' := hsol.contMDiff hf
  have hn (y : M) : finrank ℝ (TangentSpace I y) = 3 := by rw [finrank_tangentSpace, hdim]
  have hi (y : M) : Nonempty (Fin (finrank ℝ (TangentSpace I y))) := by
    rw [hn y]
    infer_instance
  have hR (y : M) : 0 < ∇.scalarCurvature y := by
    exact ∇.scalarCurvature_pos_of_ricciTensor_pos y (by omega) (hRic y)
  let bp := stdOrthonormalBasis ℝ (TangentSpace I p)
  obtain ⟨i⟩ := hi p
  have : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
      (F := E) (V := (TangentSpace I : M → Type _))
  obtain ⟨a, ha, x, v, hv, heq, hle⟩ :=
    ∇.exists_ricciTensor_pinching_contact hRic (bp.toBasis.ne_zero i)
  let r (y : M) := (isMetricCompatible_leviCivitaConnection I).algebraicCurvature ∇
    (torsion_leviCivitaConnection_eq_zero I) y
  have hr (y : M) : (r y).val = ∇.curvatureFourTensor y :=
    IsMetricCompatible.coe_algebraicCurvature ∇ (isMetricCompatible_leviCivitaConnection I)
      (torsion_leviCivitaConnection_eq_zero I) y
  have hpin (y : M) : r y ∈ ricciPinchingCone (TangentSpace I y) (3 * a) := by
    apply mem_ricciPinchingCone.mpr
    intro w
    simpa only [hr, ricci_curvatureFourTensor,
      scalar_curvatureFourTensor, hn, Nat.cast_ofNat, mul_div_cancel_left₀ _ (by norm_num :
        (3 : ℝ) ≠ 0)] using hle y w
  have hineq :=
    le_neg_inner_roughLaplacian_ricciEndomorphism_sub_derivRicciTensor_of_pinching_contact
      hv heq (Filter.Eventually.of_forall hle) (mgradient I f x)
  rw [hsol.laplaceBeltrami_scalarCurvature_sub_mvfderiv_eq_reaction hf' x,
    hsol.neg_inner_roughLaplacian_ricciEndomorphism_sub_derivRicciTensor hf' x v v, heq] at hineq
  have hreaction : ricci (reactionTensor (r x).val) v v ≤
      (3 * a / 3) * scalar (reactionTensor (r x).val) := by
    rw [hr x]
    nlinarith only [hineq]
  have hcontact : ricci (r x).val v v = (3 * a / 3) * scalar (r x).val := by
    rw [hr x, ricci_curvatureFourTensor, scalar_curvatureFourTensor, heq]
    ring
  have hR' : 0 < scalar (r x).val := by rw [hr x, scalar_curvatureFourTensor]; exact hR x
  have ho := eq_one_of_ricciPinching_contact_reaction_le (hn x)
    (mul_pos (by norm_num : (0 : ℝ) < 3) ha).ne' hR' (hpin x) hv hcontact hreaction
  have hp := hpin p
  rw [ho] at hp
  have ht := mem_ricciPinchingCone_one_iff.mp hp
  rw [tracelessRicci_apply, hr, ricci_curvatureFourTensor, scalar_curvatureFourTensor, hn,
    Nat.cast_ofNat] at ht
  ext u v
  have h := DFunLike.congr_fun (DFunLike.congr_fun ht u) v
  simpa only [LinearMap.sub_apply, LinearMap.zero_apply, sub_eq_zero] using h

/-- On a compact boundaryless three-dimensional gradient Ricci soliton with positive Ricci
curvature, the potential is locally constant and the sectional curvature equals
half the soliton constant. -/
theorem isLocallyConstant_and_hasConstantSectionalCurvature_of_ricciTensor_pos
    (hf : ContMDiff I 𝓘(ℝ) 2 f) (hdim : finrank ℝ E = 3)
    (hRic : ∀ (x : M) (v : TangentSpace I x), v ≠ 0 → 0 < ∇.ricciTensor x v v) :
    IsLocallyConstant f ∧
      ∇.HasConstantSectionalCurvature (isMetricCompatible_leviCivitaConnection I) (c / 2) :=
  hsol.isLocallyConstant_and_hasConstantSectionalCurvature_of_ricciTensor_eq_smul_inner
    (hsol.contMDiff hf) hdim
    (fun x ↦ (∇.scalarCurvature_pos_of_ricciTensor_pos x (by omega) (hRic x)).ne')
    (hsol.ricciTensor_eq_scalarCurvature_div_three_smul_inner_of_ricciTensor_pos hf hdim hRic)

end TauCeti.Manifold.SatisfiesGradientRicciSolitonEquation
