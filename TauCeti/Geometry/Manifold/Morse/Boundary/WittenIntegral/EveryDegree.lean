/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Witten
public import TauCeti.Geometry.Manifold.Morse.Boundary.Integral
public import TauCeti.Geometry.Manifold.Morse.Stable.Unstable.Integral
import TauCeti.Geometry.Manifold.Morse.Stable.Closure

/-!
# The Witten integration map in every degree

Helffer and Sjöstrand compare Witten's deformation `d_t = e^{-t f} d e^{t f}` of the de Rham complex
with the Morse cochain complex through the integration map `I_t(ω)(p) = ∫_{W^u(p)} e^{t f} ω`,
which integrates a form of degree `ind p` against the weight `e^{t f}` over the unstable manifold of
the critical point `p`. This file constructs `I_t` in every degree `k`, for a Morse–Smale adapted
pseudo-gradient of a Morse function on a compact manifold, and proves that it is onto the real Morse
cochains of degree `k`, for every `t`. The manifold need not be orientable.

**The map.** At a critical point `p` of index `k`, the value of `I_t ω` is the integral of
`e^{t f} ω` over `W^u(p)`, oriented by the orientation data `𝔬` of the integral Morse complex
(`TauCeti.IsAdaptedPseudoGradient.unstableIntegral`). The Morse–Smale condition makes these
integrals converge. In degrees zero, one and `dim M` it is the map constructed separately in
`TauCeti.Geometry.Manifold.Morse.Boundary.WittenIntegral` and
`TauCeti.Geometry.Manifold.Morse.Boundary.WittenIntegral.TopDegree`; see
`TauCeti.Geometry.Manifold.Morse.Boundary.WittenIntegral.Comparison`.

**Surjectivity.** Under the Morse–Smale condition the closure of `W^u(p')` only adds unstable
manifolds of critical points of index less than that of `p'`. So a critical point `p` of index `k`
has a neighbourhood `U` which meets no other unstable manifold of a critical point of index `k`. A
form `θ` which vanishes off `U` and has a nonzero integral over `W^u(p)`
(`TauCeti.IsAdaptedPseudoGradient.exists_unstableIntegral_ne_zero`) gives the form `e^{-t f} θ`,
whose Witten integral vanishes exactly at the critical points of index `k` other than `p`. Every
Morse cochain of degree `k` is the integral of a combination of these forms.

The cochain identity relating `I_t` in consecutive degrees, which needs Stokes' theorem on the
compactified unstable manifolds, is proved here in no degree; between degrees zero and one it is
`TauCeti.IsAdaptedPseudoGradient.wittenIntegralOne_wittenExtDerivₗ`.

## Main definitions

* `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.wittenIntegral`: the Witten integration map on
  forms of degree `k`.

## Main results

* `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.wittenIntegral_single`: its value at a critical
  point of index `k`.
* `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.wittenIntegral_surjective`: it is onto the Morse
  cochains of degree `k`.

## References

* E. Witten, *Supersymmetry and Morse theory*, J. Differential Geom. **17** (1982), 661–692, §2.
* B. Helffer and J. Sjöstrand, *Puits multiples en mécanique semi-classique IV: étude du
  complexe de Witten*, Comm. Partial Differential Equations **10** (1985), 245–340 (the
  comparison of the Witten complex with the Morse complex by integration over the unstable
  manifolds).
-/

public section

noncomputable section

open Function Manifold MeasureTheory Module Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M] {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {k : ℕ}

namespace IsAdaptedPseudoGradient

section Witten

variable {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯} {hX : IsAdaptedPseudoGradient (⇑f) X}
  (𝔬 : MorseOrientation (⇑f) X) (hf : IsMorse 𝓘(ℝ, E) f)

/-- **The Witten integration map in degree `k`.** For a Morse–Smale adapted pseudo-gradient of a
Morse function `f`, orientation data `𝔬` of its unstable manifolds and `t : ℝ`, the linear map
sending a `k`-form `θ` to the integral Morse cochain of index `k` whose value at a critical point
`p` of index `k` is the integral of `e^{t f} θ` over the unstable manifold `W^u(p)`, oriented by `𝔬`
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.wittenIntegral_single`). -/
def IsMorseSmale.wittenIntegral (h : hX.IsMorseSmale) (t : ℝ) :
    SmoothForm 𝓘(ℝ, E) M ℝ k →ₗ[ℝ]
      (({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = k} →₀ ℤ) →ₗ[ℤ] ℝ) where
  toFun θ := Finsupp.llift ℝ ℤ ℝ _ fun p ↦
    hX.unstableIntegral (𝔬.orientation p) p.property (expSMulEquiv k f t θ).val
  map_add' θ η := by
    rw [← map_add]
    congr 1
    funext p
    rw [Pi.add_apply, ← h.unstableIntegral_add (𝔬.coord_mfderiv_chart p) hf
      ((expSMulEquiv k f t θ).isSmoothForm.of_le (by simp))
      ((expSMulEquiv k f t η).isSmoothForm.of_le (by simp)), map_add, Submodule.coe_add]
  map_smul' a θ := by
    rw [← map_smul]
    congr 1
    funext p
    rw [Pi.smul_apply, RingHom.id_apply, map_smul, Submodule.coe_smul, unstableIntegral_smul,
      smul_eq_mul]

variable {𝔬 hf}

/-- The value of the Witten integration map at a critical point `p` of index `k`: the integral of
`e^{t f} θ` over `W^u(p)`. -/
@[simp]
theorem IsMorseSmale.wittenIntegral_single (h : hX.IsMorseSmale) (t : ℝ)
    (θ : SmoothForm 𝓘(ℝ, E) M ℝ k)
    (p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = k}) (n : ℤ) :
    h.wittenIntegral 𝔬 hf t θ (Finsupp.single p n) =
      n * hX.unstableIntegral (𝔬.orientation p) p.property (expSMulEquiv k f t θ).val := by
  simp [wittenIntegral, Finsupp.llift_apply, zsmul_eq_mul]

/-- **Unstable manifolds of the same dimension are locally separated.** Under the Morse–Smale
condition, a critical point `p` of index `k` has a neighbourhood which meets no unstable manifold of
another critical point of index `k`. -/
private theorem IsMorseSmale.compl_iUnion_unstableSet_mem_nhds (h : hX.IsMorseSmale)
    (hf : IsMorse 𝓘(ℝ, E) f)
    (p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = k}) :
    (⋃ p' ∈ {p' : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = k} | p' ≠ p},
      hX.flow.unstableSet p'.val.val)ᶜ ∈ 𝓝 p.val.val := by
  have := hf.finite_criticalPoints.to_subtype
  have hcl : IsClosed (⋃ p' ∈ {p' : {p : criticalPoints 𝓘(ℝ, E) f //
      manifoldMorseIndex 𝓘(ℝ, E) f p = k} | p' ≠ p}, closure (hX.flow.unstableSet p'.val.val)) :=
    (Set.toFinite _).isClosed_biUnion fun _ _ ↦ isClosed_closure
  refine Filter.mem_of_superset (hcl.isOpen_compl.mem_nhds ?_)
    (compl_subset_compl.2 (biUnion_mono subset_rfl fun _ _ ↦ subset_closure))
  simp only [mem_compl_iff, mem_iUnion, not_exists]
  intro p' hp' hmem
  have hne (q : M) (hq : p.val.val ∈ hX.flow.unstableSet q) : q = p.val.val := by
    by_contra hqp
    have hp := mem_criticalPoints_iff_mfderiv_eq_zero.1 p.val.property
    exact (Flow.disjoint_unstableSet hqp).ne_of_mem hq
      (Flow.self_mem_unstableSet_iff.2 (hX.flow_apply_of_mfderiv_eq_zero hp)) rfl
  by_cases hpp : p.val.val ∈ hX.flow.unstableSet p'.val.val
  · exact hp' (Subtype.ext (Subtype.ext (hne _ hpp)))
  · have hq := h.closure_unstableSet_diff_subset hf _ ⟨hmem, hpp⟩
    simp only [mem_iUnion] at hq
    obtain ⟨q, -, hind, hq⟩ := hq
    rw [hne q hq, p.property, p'.property] at hind
    exact hind.false

/-- **The Witten integration map is onto the Morse cochains, in every degree.** For every Morse
function on a compact manifold, every Morse–Smale adapted pseudo-gradient, all orientation data and
every `t`, every integral Morse cochain of degree `k` with real values is the Witten integral
`I_t θ` of some smooth `k`-form `θ`. -/
theorem IsMorseSmale.wittenIntegral_surjective (h : hX.IsMorseSmale) (t : ℝ) :
    Surjective (h.wittenIntegral (k := k) 𝔬 hf t) := by
  classical
  intro a
  have := hf.finite_criticalPoints.to_subtype
  have : Fintype {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = k} :=
    Fintype.ofFinite _
  -- For each `p` a form whose integral vanishes at the other critical points of index `k`.
  choose θ hθ0 hθ1 using fun p ↦ exists_unstableIntegral_ne_zero (𝔬.coord_mfderiv_chart p.val) hf
    (𝔬.orientation p.val) p.property (h.compl_iUnion_unstableSet_mem_nhds (k := k) hf p)
  set η := fun p ↦ expSMulEquiv k f (-t) (θ p)
  have hη (p) : expSMulEquiv k f t (η p) = θ p := by
    simp only [η, ← expSMulEquiv_symm, LinearEquiv.apply_symm_apply]
  set c := fun p ↦ hX.unstableIntegral (𝔬.orientation p.val) p.property (θ p).val
  refine ⟨∑ p, (a (Finsupp.single p 1) / c p) • η p, Finsupp.lhom_ext fun p' n ↦ ?_⟩
  rw [← Finsupp.smul_single_one, map_zsmul, map_zsmul, map_sum, LinearMap.sum_apply]
  congr 1
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, wittenIntegral_single, hη, Int.cast_one,
    one_mul]
  rw [Finset.sum_eq_single_of_mem p' (Finset.mem_univ _) fun p _ hp ↦ ?_]
  · exact div_mul_cancel₀ _ (hθ1 p')
  · rw [unstableIntegral_eq_zero (𝔬.coord_mfderiv_chart p'.val) hf fun y hy ↦ hθ0 p y ?_, mul_zero]
    exact not_not.2 (mem_biUnion (x := p') hp.symm hy)

end Witten

end IsAdaptedPseudoGradient

end TauCeti
