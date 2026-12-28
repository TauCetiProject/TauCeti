/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Sobolev.Map.WeakDifferential
public import TauCeti.Geometry.Manifold.Sobolev.Pseudoholomorphic
import TauCeti.Geometry.Manifold.Sobolev.LocalMap.WeakDeriv.Calculus
import TauCeti.Geometry.Manifold.Sobolev.Map.Surface
import TauCeti.Geometry.Manifold.Sobolev.Pseudoholomorphic.Intrinsic.Analytic
import TauCeti.Geometry.Manifold.Sobolev.Pseudoholomorphic.Regularity

/-!
# The Cauchy–Riemann equation for the weak differential of a Sobolev map

A Sobolev map `u : X → M` from a Riemann surface has a weak differential `Du`, a field of linear
maps `T_x X → T_{u x} M` defined almost everywhere. For a family `J` of almost complex structures on
`M` parametrized by `X` and an inhomogeneous term `ν`, this file shows that `u` is weakly
pseudoholomorphic exactly when `Du + J(x, u) ∘ Du ∘ j = 2 ν(x, u)` almost everywhere. For a single
almost complex structure `J` on `M` and `ν = 0`, the equation is `Du + J(u) ∘ Du ∘ j = 0`, and for
exponents `p > 2` it holds exactly when `u` is a smooth pseudoholomorphic map.

## Main results

* `TauCeti.IsSobolevMap.isWeakPseudoholomorphic_iff_ae`: the equation for the weak differential.
* `TauCeti.IsSobolevMap.isWeakPseudoholomorphic_const_zero_iff_ae`: its homogeneous form for a
  single almost complex structure on the target.
* `TauCeti.IsSobolevMap.ae_add_comp_eq_zero_iff_contMDiff_and_isPseudoholomorphic`: for `p > 2`,
  solutions are smooth pseudoholomorphic maps.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Section 3.1 and Appendix B.
-/

public section

open Set
open scoped ContDiff ENNReal Manifold Topology TauCeti.ComplexManifold

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ∞ X]
  {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {p : ℝ≥0∞} {u : X → M}
  {Du : ∀ x, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] TangentSpace I (u x)}

/-- **The weak Cauchy–Riemann equation for the weak differential.** A Sobolev map `u` from a
Riemann surface with weak differential `Du` is weakly pseudoholomorphic for a family `J` of almost
complex structures on the target and an inhomogeneous term `ν` exactly when
`Du + J(x, u) ∘ Du ∘ j = 2 ν(x, u)` almost everywhere. -/
theorem IsSobolevMap.isWeakPseudoholomorphic_iff_ae {ℓ : ℕ∞}
    {J : ContMDiffAlmostComplexStructureFamily I M 𝓘(ℝ, ℂ) X ℓ}
    {ν : InhomogeneousTerm ((SmoothAlmostComplexStructure.ofComplexManifold ℂ X).toContMDiff ℓ) J}
    (hu : IsSobolevMap 𝓘(ℝ, ℂ) I p u) (hDu : HasWeakMFDerivMap 𝓘(ℝ, ℂ) I u Du) :
    IsWeakPseudoholomorphic J ν p u ↔
      ∀ᶠ x in Manifold.ae 𝓘(ℝ, ℂ) X, Du x + (J.tangentEndomorphism (x, u x)).comp ((Du x).comp
        ((SmoothAlmostComplexStructure.ofComplexManifold ℂ X).toEndomorphism x)) =
          (2 : ℝ) • ν.val.tangentHom (x, u x) := by
  have : IsManifold 𝓘(ℝ, ℂ) 1 X := IsManifold.restrictScalars_of_ne_zero 1 one_ne_zero
    (.of_le (n := ∞) (by simp))
  have : IsManifold 𝓘(ℂ) 1 X := .of_le (n := ∞) (by simp)
  have : HasGroupoid X (contDiffGroupoid 1 𝓘(ℂ)) := inferInstance
  have hm := memWkpLocMapOnGroupoid_univ.2 (memWkpLocMap_one_iff_isSobolevMap.2 hu)
  have hd := hasWeakMFDerivOnGroupoid_univ.2
    (hasWeakMFDeriv_iff_hasWeakMFDerivMap.2 ⟨hu.continuous, hDu⟩)
  rw [← isWeakPseudoholomorphicOn_univ,
    ← isWeakPseudoholomorphicOnGroupoid_iff_isWeakPseudoholomorphicOn isOpen_univ]
  refine Iff.trans ⟨fun h ↦ h.isCauchyRiemannEquationAEOn_of_hasWeakMFDerivOnGroupoid isOpen_univ
    hd, fun h ↦ .intro hm hd h⟩ ?_
  rw [isCauchyRiemannEquationAEOn_iff, Manifold.ae_iff]
  refine iff_of_eq (congrArg _ (Set.ext fun x ↦ ?_))
  simp

/-- **The homogeneous weak Cauchy–Riemann equation for the weak differential.** A Sobolev map `u`
from a Riemann surface with weak differential `Du` is weakly pseudoholomorphic for the almost
complex structure `J` of the target and `ν = 0` exactly when `Du + J(u) ∘ Du ∘ j = 0` almost
everywhere. -/
theorem IsSobolevMap.isWeakPseudoholomorphic_const_zero_iff_ae {ℓ : ℕ∞}
    (J : ContMDiffAlmostComplexStructure I ℓ M) (hu : IsSobolevMap 𝓘(ℝ, ℂ) I p u)
    (hDu : HasWeakMFDerivMap 𝓘(ℝ, ℂ) I u Du) :
    IsWeakPseudoholomorphic (ContMDiffAlmostComplexStructureFamily.const J) 0 p u ↔
      ∀ᶠ x in Manifold.ae 𝓘(ℝ, ℂ) X, Du x + (J.toEndomorphism (u x)).comp ((Du x).comp
        ((SmoothAlmostComplexStructure.ofComplexManifold ℂ X).toEndomorphism x)) = 0 := by
  rw [hu.isWeakPseudoholomorphic_iff_ae hDu]
  refine Filter.eventually_congr (.of_forall fun x ↦ ?_)
  simp

/-- **Elliptic regularity for the weak differential.** For `p > 2`, the weak differential of a map
`u` of class `W^{1,p}` from a Riemann surface satisfies `Du + J(u) ∘ Du ∘ j = 0` almost everywhere
exactly when `u` is a pseudoholomorphic map; in particular `u` is then smooth. -/
theorem IsSobolevMap.ae_add_comp_eq_zero_iff_contMDiff_and_isPseudoholomorphic
    [FiniteDimensional ℝ E] (J : SmoothAlmostComplexStructure I M) (hp : 2 < p)
    (hu : IsSobolevMap 𝓘(ℝ, ℂ) I p u) (hDu : HasWeakMFDerivMap 𝓘(ℝ, ℂ) I u Du) :
    (∀ᶠ x in Manifold.ae 𝓘(ℝ, ℂ) X, Du x + (J.toEndomorphism (u x)).comp ((Du x).comp
        ((SmoothAlmostComplexStructure.ofComplexManifold ℂ X).toEndomorphism x)) = 0) ↔
      ContMDiff 𝓘(ℝ, ℂ) I ∞ u ∧
        IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ X) J u := by
  simp_rw [← J.toContMDiff_toEndomorphism_apply ⊤]
  rw [← hu.isWeakPseudoholomorphic_const_zero_iff_ae (J.toContMDiff ⊤) hDu]
  refine ⟨fun h ↦ ?_, fun h ↦ (isWeakPseudoholomorphic_iff_isPseudoholomorphic J
    (h.1.of_le (by simp))).2 h.2⟩
  have hc : ContMDiff 𝓘(ℝ, ℂ) I ∞ u := h.contMDiff hp
  exact ⟨hc, (isWeakPseudoholomorphic_iff_isPseudoholomorphic J (hc.of_le (by simp))).1 h⟩

end TauCeti
