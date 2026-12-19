/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Continuous.Basic
public import TauCeti.MeasureTheory.Integral.LocallyConvex.Basic
public import TauCeti.RepresentationTheory.Compact.Haar
public import TauCeti.RepresentationTheory.Continuous.StronglyContinuous

/-!
# The integrated operator of a locally convex representation of a compact group

Let `π` be a representation of a compact group `G` on a complete Hausdorff locally convex space
`E` over `ℝ` or `ℂ` whose action `(g, v) ↦ π g v` is jointly continuous. For a continuous function
`f` on `G` the **integrated operator** `π(f) v = ∫ g, f g • π g v` is defined with the integral
`ContinuousMap.compactIntegral` of continuous maps into a complete locally convex space, against
normalized Haar measure. Joint continuity makes `v ↦ (g ↦ f g • π g v)` continuous into `C(G, E)`
with the topology of uniform convergence, so `π(f)` is a continuous linear operator. On a Banach
space it is the Bochner integral
(`ContRepresentation.locallyConvexIntegratedOperator_apply_eq_integral`).

## Main definitions

* `ContRepresentation.locallyConvexIntegratedOperator π hπ f`: the operator `π(f)`.
* `ContRepresentation.locallyConvexIntegratedOperatorₗ π hπ`: `π(f)` as a linear map in `f`.

## Main results

* `ContRepresentation.apply_locallyConvexIntegratedOperator`: translating `π(f) v` translates `f`
  on the left.
* `ContRepresentation.locallyConvexIntegratedOperator_comp`: a class function acts by an
  intertwiner.
* `ContRepresentation.apply_locallyConvexIntegratedOperator_apply`: naturality of `π(f)` along
  continuous intertwiners.

## References

* R. Beuzart-Plessis, P.-H. Chaudouard, M. Zydor, *The global Gan–Gross–Prasad conjecture for
  unitary groups: the endoscopic case*, Publ. Math. IHÉS 135 (2022), Appendix A.
-/

public section

noncomputable section

open MeasureTheory TauCeti

namespace ContRepresentation

variable {k G E : Type*} [RCLike k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [AddCommGroup E] [Module k E] [Module ℝ E] [UniformSpace E] [IsUniformAddGroup E]
  [ContinuousSMul k E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [CompleteSpace E] [T2Space E]

variable (π : ContRepresentation k G E) (hπ : Continuous fun p : G × E ↦ π p.1 p.2)

/-- The weighted action `(v, g) ↦ f g • π g v`, as a continuous map of two variables. -/
private def weightedAction (f : C(G, k)) : C(E × G, E) :=
  ⟨fun q ↦ f q.2 • π q.2 q.1,
    (f.continuous.comp continuous_snd).smul (hπ.comp (continuous_snd.prodMk continuous_fst))⟩

/-- The **integrated operator** `π(f) v = ∫ g, f g • π g v` of a continuous function `f` on a
representation of a compact group with jointly continuous action on a complete Hausdorff locally
convex space, the integral being `ContinuousMap.compactIntegral` against normalized Haar measure. It
is continuous because `v ↦ (g ↦ f g • π g v)` is continuous into `C(G, E)` with the topology of
uniform convergence. -/
def locallyConvexIntegratedOperator (f : C(G, k)) : E →L[k] E where
  toFun v := ((weightedAction π hπ f).curry v).compactIntegral (haarProb G)
  map_add' v w := by
    rw [← ContinuousMap.compactIntegral_add]
    congr 1
    ext g
    simp [weightedAction]
  map_smul' c v := by
    rw [RingHom.id_apply, ← ContinuousMap.compactIntegral_smul]
    congr 1
    ext g
    simp [weightedAction, smul_comm (f g) c]
  cont := ContinuousMap.continuous_compactIntegral.comp (weightedAction π hπ f).curry.continuous

/-- The defining integral formula for `π(f)`. -/
theorem locallyConvexIntegratedOperator_apply (f : C(G, k)) (v : E) :
    locallyConvexIntegratedOperator π hπ f v =
      (⟨fun g ↦ f g • π g v, f.continuous.smul (continuous_apply_of_continuous_apply_prod hπ v)⟩ :
        C(G, E)).compactIntegral (haarProb G) :=
  (rfl)

@[simp]
theorem locallyConvexIntegratedOperator_add (f₁ f₂ : C(G, k)) :
    locallyConvexIntegratedOperator π hπ (f₁ + f₂) =
      locallyConvexIntegratedOperator π hπ f₁ + locallyConvexIntegratedOperator π hπ f₂ := by
  ext v
  simp only [locallyConvexIntegratedOperator_apply, add_apply,
    ← ContinuousMap.compactIntegral_add]
  congr 1
  ext g
  simp [add_smul]

@[simp]
theorem locallyConvexIntegratedOperator_smul (c : k) (f : C(G, k)) :
    locallyConvexIntegratedOperator π hπ (c • f) = c • locallyConvexIntegratedOperator π hπ f := by
  ext v
  simp only [locallyConvexIntegratedOperator_apply, smul_apply,
    ← ContinuousMap.compactIntegral_smul]
  congr 1
  ext g
  simp [mul_smul]

/-- The integrated operator, bundled as a linear map in the acting function. -/
def locallyConvexIntegratedOperatorₗ : C(G, k) →ₗ[k] E →L[k] E where
  toFun := locallyConvexIntegratedOperator π hπ
  map_add' := locallyConvexIntegratedOperator_add π hπ
  map_smul' := locallyConvexIntegratedOperator_smul π hπ

@[simp]
theorem locallyConvexIntegratedOperatorₗ_apply (f : C(G, k)) :
    locallyConvexIntegratedOperatorₗ π hπ f = locallyConvexIntegratedOperator π hπ f :=
  (rfl)

@[simp]
theorem locallyConvexIntegratedOperator_zero :
    locallyConvexIntegratedOperator π hπ (0 : C(G, k)) = 0 :=
  map_zero (locallyConvexIntegratedOperatorₗ π hπ)

/-- Translating an integrated vector translates the acting function on the left:
`π h (π(f) v) = π(f(h⁻¹ ·)) v`. -/
theorem apply_locallyConvexIntegratedOperator (f : C(G, k)) (h : G) (v : E) :
    π h (locallyConvexIntegratedOperator π hπ f v) =
      locallyConvexIntegratedOperator π hπ (f.comp (ContinuousMap.mulLeft h⁻¹)) v := by
  rw [locallyConvexIntegratedOperator_apply, locallyConvexIntegratedOperator_apply,
    ← (π h).compactIntegral_comp_comm]
  conv_rhs => rw [← ContinuousMap.compactIntegral_comp_mulLeft _ h]
  congr 1
  ext g
  simp [map_mul]

/-- **A class function acts by an intertwiner.** -/
theorem locallyConvexIntegratedOperator_comp {f : C(G, k)}
    (hf : ∀ g h : G, f (h * g * h⁻¹) = f g) (h : G) :
    (locallyConvexIntegratedOperator π hπ f).comp (π h) =
      (π h).comp (locallyConvexIntegratedOperator π hπ f) := by
  ext v
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    apply_locallyConvexIntegratedOperator, locallyConvexIntegratedOperator_apply,
    locallyConvexIntegratedOperator_apply, ← ContinuousMap.compactIntegral_comp_mulRight _ h⁻¹]
  congr 1
  ext g
  have hclass : f (g * h⁻¹) = f (h⁻¹ * g) := by
    simpa [mul_assoc] using hf (h⁻¹ * g) h
  have hinv : π h⁻¹ (π h v) = v := by simpa using π.apply_inv_apply (g := h⁻¹) (v := v)
  simp [hclass, hinv, map_mul]

/-- **Naturality.** A continuous linear map `T` intertwining `ρ` with `π` carries `ρ(f)` to
`π(f)`: `T (ρ(f) x) = π(f) (T x)`. The source may be any representation of the same kind, for
instance a finite-dimensional one. -/
theorem apply_locallyConvexIntegratedOperator_apply {F : Type*} [AddCommGroup F] [Module k F]
    [Module ℝ F] [UniformSpace F] [IsUniformAddGroup F] [ContinuousSMul k F] [ContinuousSMul ℝ F]
    [LocallyConvexSpace ℝ F] [CompleteSpace F] [T2Space F]
    (ρ : ContRepresentation k G F) (hρ : Continuous fun p : G × F ↦ ρ p.1 p.2) (T : F →L[k] E)
    (hT : ∀ g x, T (ρ g x) = π g (T x)) (f : C(G, k)) (x : F) :
    T (locallyConvexIntegratedOperator ρ hρ f x) =
      locallyConvexIntegratedOperator π hπ f (T x) := by
  rw [locallyConvexIntegratedOperator_apply, locallyConvexIntegratedOperator_apply,
    ← T.compactIntegral_comp_comm]
  congr 1
  ext g
  simp [hT]

end ContRepresentation
