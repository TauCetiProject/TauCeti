/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.CompressibleEuler.Characteristic.InnerExpression
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.TangentCone.Deriv
import TauCeti.Analysis.Calculus.Deriv.Slope
import TauCeti.Analysis.Calculus.FDeriv.LevelSet
import TauCeti.Analysis.Calculus.TangentCone.LevelSet

/-!
# The inner equation on a sound-null hypersurface

Let `W ⊆ ℝ × E` be open and `φ : ℝ × E → ℝ` a `C¹` function on `W`. Wherever the spatial part of
`dφ` is nonzero, the zero set of `φ` in the part `t₀ ≤ t` of `W` is a hypersurface `C`, with
boundary the *edge* `{t₀} × 𝓔`. The *wedge* is the half-space `t₀ ≤ t` with `{φ < 0}` removed.

A field given on `C` alone has derivatives along `C`. In this file they are represented by the
derivative `fderivWithin ℝ U C p` within the set `C`. This is a linear map on the whole spacetime,
whose values on the tangent space `ker dφ(p)` are determined by `U` on `C`, and whose value on a
transverse vector carries no information. The inner expression of
`TauCeti.CompressibleEuler.EquationOfState.innerExpression` involves only the values on `ker dφ(p)`
when `dφ(p)` is future null, so the *inner equation* `ℓ · ℰ = 0` on `C` is a condition on the field
on `C` alone. It holds for every classical solution on a set containing `C`, such as `C` together
with an open set on one side of it.

## Main declarations

* `TauCeti.CompressibleEuler.characteristicEdge`,
  `TauCeti.CompressibleEuler.characteristicHypersurface`,
  `TauCeti.CompressibleEuler.characteristicWedge`: the sets `𝓔`, `C` and the wedge.
* `TauCeti.CompressibleEuler.span_tangentConeAt_characteristicHypersurface`: the tangent space
  of `C` is `ker dφ` where the spatial part of `dφ` is nonzero, also at points of the edge.
* `TauCeti.CompressibleEuler.apply_eq_of_hasFDerivWithinAt_characteristicHypersurface`: derivatives
  within `C` are unique on `ker dφ`, also at points of the edge.
* `TauCeti.CompressibleEuler.hasFDerivWithinAt_characteristicHypersurface_of_apply_eq`: conversely,
  a derivative within `C` may be replaced by every linear map with the same values on `ker dφ`.
* `TauCeti.CompressibleEuler.EquationOfState.innerExpression_fderivWithin_eq`:
  the inner expression on `C` can be computed from any derivative within `C`.
* `TauCeti.CompressibleEuler.EquationOfState.IsSolution.innerExpression_characteristicHypersurface`:
  classical solutions satisfy the inner equation.

## References

* A. D. Rendall, *Reduction of the characteristic initial value problem to the Cauchy problem and
  its applications to the Einstein equations*, Proc. R. Soc. Lond. A 427, 1990.
-/

public section

open Filter Set Topology

namespace TauCeti.CompressibleEuler

section Sets

variable {E : Type*} {t₀ : ℝ} {W V : Set (ℝ × E)} {φ : ℝ × E → ℝ}

/-- The edge of `φ` in `W` at the time `t₀`: the points `x` with `(t₀, x) ∈ W` and
`φ (t₀, x) = 0`. -/
def characteristicEdge (t₀ : ℝ) (W : Set (ℝ × E)) (φ : ℝ × E → ℝ) : Set E :=
  {x | (t₀, x) ∈ W ∧ φ (t₀, x) = 0}

/-- The hypersurface `{φ = 0}` in the part `t₀ ≤ t` of `W`. -/
def characteristicHypersurface (t₀ : ℝ) (W : Set (ℝ × E)) (φ : ℝ × E → ℝ) : Set (ℝ × E) :=
  {p | p ∈ W ∧ t₀ ≤ p.1 ∧ φ p = 0}

/-- The wedge of `φ`: the half-space `t₀ ≤ t` with the points of `W` where `φ < 0` removed. -/
def characteristicWedge (t₀ : ℝ) (W : Set (ℝ × E)) (φ : ℝ × E → ℝ) : Set (ℝ × E) :=
  {p | t₀ ≤ p.1 ∧ (p ∈ W → 0 ≤ φ p)}

/-- Membership in the edge. -/
@[simp]
theorem mem_characteristicEdge {x : E} :
    x ∈ characteristicEdge t₀ W φ ↔ (t₀, x) ∈ W ∧ φ (t₀, x) = 0 := Iff.rfl

/-- Membership in the hypersurface. -/
@[simp]
theorem mem_characteristicHypersurface {p : ℝ × E} :
    p ∈ characteristicHypersurface t₀ W φ ↔ p ∈ W ∧ t₀ ≤ p.1 ∧ φ p = 0 := Iff.rfl

/-- Membership in the wedge. -/
@[simp]
theorem mem_characteristicWedge {p : ℝ × E} :
    p ∈ characteristicWedge t₀ W φ ↔ t₀ ≤ p.1 ∧ (p ∈ W → 0 ≤ φ p) := Iff.rfl

/-- The wedge is the half-space `t₀ ≤ t` with the points of `W` where `φ < 0` removed. -/
theorem characteristicWedge_eq_sdiff :
    characteristicWedge t₀ W φ = {p | t₀ ≤ p.1} \ {p | p ∈ W ∧ φ p < 0} := by
  ext p
  simp only [mem_characteristicWedge, Set.mem_sdiff, mem_ofPred_eq, not_and, not_lt]

/-- The wedge is closed if the region `W` is open and `φ` is continuous on it. -/
theorem isClosed_characteristicWedge [TopologicalSpace E] (hW : IsOpen W) (hφ : ContinuousOn φ W) :
    IsClosed (characteristicWedge t₀ W φ) := by
  rw [characteristicWedge_eq_sdiff]
  exact (isClosed_le continuous_const continuous_fst).sdiff (hφ.isOpen_inter_preimage hW isOpen_Iio)

/-- The hypersurface lies in the wedge. -/
theorem characteristicHypersurface_subset_characteristicWedge :
    characteristicHypersurface t₀ W φ ⊆ characteristicWedge t₀ W φ :=
  fun _ hp ↦ ⟨hp.2.1, fun _ ↦ hp.2.2.ge⟩

/-- The points of the hypersurface at the time `t₀` are those over the edge. -/
theorem mk_mem_characteristicHypersurface_iff {x : E} :
    (t₀, x) ∈ characteristicHypersurface t₀ W φ ↔ x ∈ characteristicEdge t₀ W φ :=
  ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, le_rfl, h.2⟩⟩

/-- For the empty region the edge is empty. -/
@[simp]
theorem characteristicEdge_empty_region : characteristicEdge t₀ ∅ φ = ∅ := by
  ext x
  simp

/-- For the empty region the hypersurface is empty. -/
@[simp]
theorem characteristicHypersurface_empty_region : characteristicHypersurface t₀ ∅ φ = ∅ := by
  ext p
  simp

/-- For the empty region nothing is removed from the half-space. -/
@[simp]
theorem characteristicWedge_empty_region :
    characteristicWedge t₀ ∅ φ = Ici t₀ ×ˢ (univ : Set E) := by
  ext p
  simp

/-- The hypersurface in the smaller region `W ∩ V`. -/
theorem characteristicHypersurface_inter :
    characteristicHypersurface t₀ (W ∩ V) φ = characteristicHypersurface t₀ W φ ∩ V := by
  ext p
  simp only [mem_characteristicHypersurface, mem_inter_iff]
  tauto

/-- The edge in the smaller region `W ∩ V`. -/
theorem characteristicEdge_inter :
    characteristicEdge t₀ (W ∩ V) φ = characteristicEdge t₀ W φ ∩ {x | (t₀, x) ∈ V} := by
  ext x
  simp only [mem_characteristicEdge, mem_inter_iff, mem_ofPred_eq]
  tauto

/-- The edge does not change when the region is restricted to `t < T` with `t₀ < T`. -/
theorem characteristicEdge_inter_lt {T : ℝ} (hT : t₀ < T) :
    characteristicEdge t₀ (W ∩ {p | p.1 < T}) φ = characteristicEdge t₀ W φ :=
  characteristicEdge_inter.trans (inter_eq_left.2 fun _ _ ↦ hT)

end Sets

/-! ### Derivatives along the hypersurface -/

section Tangent

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {t₀ : ℝ} {W : Set (ℝ × E)} {φ : ℝ × E → ℝ} {p : ℝ × E}

/-- A vector `w` of `ker dφ(p)` pointing to the future is the velocity of a curve which stays in the
hypersurface for small positive parameters. The point `p` may lie over the edge. -/
theorem exists_hasDerivAt_eventually_mem_characteristicHypersurface (hW : IsOpen W)
    (hφ : ContDiffOn ℝ 1 φ W) (hp : p ∈ characteristicHypersurface t₀ W φ)
    (hd : fderiv ℝ φ p ≠ 0) {w : ℝ × E} (hw : fderiv ℝ φ p w = 0) (hw₁ : 0 < w.1) :
    ∃ γ : ℝ → ℝ × E, γ 0 = p ∧ HasDerivAt γ w 0 ∧
      ∀ᶠ τ in 𝓝[>] 0, γ τ ∈ characteristicHypersurface t₀ W φ := by
  have hstrict : HasStrictFDerivAt φ (fderiv ℝ φ p) p :=
    (hφ.contDiffAt (hW.mem_nhds hp.1)).hasStrictFDerivAt_fderiv one_ne_zero
  obtain ⟨γ, h0, hγ, hmem⟩ :=
    hstrict.exists_hasDerivAt_eventually_mem_preimage_singleton_of_ne_zero hd hw
  refine ⟨γ, h0, hγ, ?_⟩
  have hWγ : γ ⁻¹' W ∈ 𝓝 0 :=
    hγ.continuousAt.preimage_mem_nhds (by rw [h0]; exact hW.mem_nhds hp.1)
  -- The time component increases, because the velocity points to the future.
  have ht : HasDerivAt (fun τ ↦ (γ τ).1) w.1 0 :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := γ 0)).comp_hasDerivAt (0 : ℝ) hγ
  filter_upwards [mem_nhdsWithin_of_mem_nhds hWγ,
    ht.hasDerivWithinAt.eventually_nhdsGT_lt_of_pos hw₁,
    hmem.filter_mono nhdsWithin_le_nhds] with τ h₁ h₂ h₃
  have h₂' : (γ 0).1 < (γ τ).1 := h₂
  rw [h0] at h₂'
  exact ⟨h₁, hp.2.1.trans h₂'.le, Eq.trans h₃ hp.2.2⟩

/-- **The tangent space of the hypersurface.** If the spatial part of `dφ(p)` is nonzero, then the
tangent vectors of the hypersurface at `p` span `ker dφ(p)`. The point `p` may lie over the edge. -/
theorem span_tangentConeAt_characteristicHypersurface (hW : IsOpen W)
    (hφ : ContDiffOn ℝ 1 φ W) (hp : p ∈ characteristicHypersurface t₀ W φ)
    (hd : (fderiv ℝ φ p).comp (ContinuousLinearMap.inr ℝ ℝ E) ≠ 0) :
    Submodule.span ℝ (tangentConeAt ℝ (characteristicHypersurface t₀ W φ) p) =
      (fderiv ℝ φ p).ker := by
  -- The function `φ` vanishes on the hypersurface, so `dφ(p)` annihilates the tangent vectors.
  have hφ' := ((hφ.contDiffAt (hW.mem_nhds hp.1)).differentiableAt
    one_ne_zero).hasFDerivAt.hasFDerivWithinAt (s := characteristicHypersurface t₀ W φ)
  have h0 : HasFDerivWithinAt φ (0 : (ℝ × E) →L[ℝ] ℝ) (characteristicHypersurface t₀ W φ) p :=
    (hasFDerivWithinAt_const (0 : ℝ) p _).congr (fun q hq ↦ hq.2.2) hp.2.2
  refine le_antisymm (Submodule.span_le.2 fun v hv ↦ LinearMap.mem_ker.2 (hφ'.unique_on h0 hv))
    fun w hw ↦ ?_
  replace hw : fderiv ℝ φ p w = 0 := LinearMap.mem_ker.1 hw
  have hd' : fderiv ℝ φ p ≠ 0 := by
    intro h
    exact hd (by rw [h, ContinuousLinearMap.zero_comp])
  -- Vectors of `ker dφ(p)` which point to the future are tangent.
  have hpos (v : ℝ × E) (hv : fderiv ℝ φ p v = 0) (hv₁ : 0 < v.1) :
      v ∈ Submodule.span ℝ (tangentConeAt ℝ (characteristicHypersurface t₀ W φ) p) := by
    obtain ⟨γ, h0, hγ, hmem⟩ :=
      exists_hasDerivAt_eventually_mem_characteristicHypersurface hW hφ hp hd' hv hv₁
    exact Submodule.subset_span (tangentConeAt_mono_field (hγ.mem_posTangentConeAt h0 hmem))
  -- A tangent vector `L` with time component `1`.
  obtain ⟨L, hL, hL₁⟩ : ∃ L : ℝ × E, fderiv ℝ φ p L = 0 ∧ L.1 = 1 := by
    obtain ⟨u, hu⟩ := ContinuousLinearMap.exists_ne_zero hd
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] at hu
    refine ⟨(1, 0) - (fderiv ℝ φ p (1, 0) * (fderiv ℝ φ p (0, u))⁻¹) • (0, u), ?_, by simp⟩
    rw [map_sub, map_smul, smul_eq_mul, inv_mul_cancel_right₀ hu, sub_self]
  -- Adding a large multiple of `L` to `w` gives a vector pointing to the future.
  have hwL := hpos (w + (|w.1| + 1) • L) (by rw [map_add, map_smul, hw, hL]; simp) (by
    simp only [Prod.fst_add, Prod.smul_fst, hL₁, smul_eq_mul, mul_one]
    linarith [neg_abs_le w.1])
  simpa only [add_sub_cancel_right] using Submodule.sub_mem _ hwL
    (Submodule.smul_mem _ (|w.1| + 1) (hpos L hL (by rw [hL₁]; exact one_pos)))

/-- **Derivatives along the hypersurface are unique.** If the spatial part of `dφ(p)` is nonzero,
two derivatives of a map within the hypersurface at `p` agree on the tangent space `ker dφ(p)`. The
point `p` may lie over the edge. -/
theorem apply_eq_of_hasFDerivWithinAt_characteristicHypersurface (hW : IsOpen W)
    (hφ : ContDiffOn ℝ 1 φ W) (hp : p ∈ characteristicHypersurface t₀ W φ)
    (hd : (fderiv ℝ φ p).comp (ContinuousLinearMap.inr ℝ ℝ E) ≠ 0) {U : ℝ × E → F}
    {A A' : (ℝ × E) →L[ℝ] F}
    (hA : HasFDerivWithinAt U A (characteristicHypersurface t₀ W φ) p)
    (hA' : HasFDerivWithinAt U A' (characteristicHypersurface t₀ W φ) p) {w : ℝ × E}
    (hw : fderiv ℝ φ p w = 0) : A w = A' w :=
  LinearMap.eqOn_span (f := A.toLinearMap) (g := A'.toLinearMap) (hA.unique_on hA')
    ((span_tangentConeAt_characteristicHypersurface hW hφ hp hd).ge hw)

/-- **Only the values on the tangent space matter for derivatives along the hypersurface.** If `B`
is a derivative of a map within the hypersurface at `p`, so is every linear map `A` which agrees
with `B` on `ker dφ(p)`. -/
theorem hasFDerivWithinAt_characteristicHypersurface_of_apply_eq {U : ℝ × E → F}
    {A B : (ℝ × E) →L[ℝ] F} (hB : HasFDerivWithinAt U B (characteristicHypersurface t₀ W φ) p)
    (hp : φ p = 0) (hAB : ∀ w, fderiv ℝ φ p w = 0 → A w = B w) :
    HasFDerivWithinAt U A (characteristicHypersurface t₀ W φ) p := by
  by_cases hφ : DifferentiableAt ℝ φ p
  swap
  · have h : A = B := ContinuousLinearMap.ext fun w ↦
      hAB w (by rw [fderiv_zero_of_not_differentiableAt hφ, zero_apply])
    rwa [h]
  exact hB.of_apply_eq_on_ker hφ.hasFDerivAt.hasFDerivWithinAt
    (fun q hq ↦ (mem_characteristicHypersurface.1 hq).2.2.trans hp.symm) hAB

end Tangent

/-! ### The inner equation -/

namespace EquationOfState

variable {n : ℕ} {e : EquationOfState} {t₀ : ℝ} {W D : Set (ℝ × EuclideanSpace ℝ (Fin n))}
  {φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} {p : ℝ × EuclideanSpace ℝ (Fin n)}
  {U : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ}

/-- **The inner expression is defined on the hypersurface alone.** Where `dφ` is future null, the
inner expression of the derivative of `U` within the hypersurface is that of every other derivative
of `U` within the hypersurface, for instance that of the derivative of an extension of `U`. -/
theorem innerExpression_fderivWithin_eq (hW : IsOpen W)
    (hφ : ContDiffOn ℝ 1 φ W) (hp : p ∈ characteristicHypersurface t₀ W φ)
    (hU : ((U p).1, (U p).2.2) ∈ e.domain)
    (hζ : IsFutureNullCovector (e.soundSpeed ((U p).1, (U p).2.2), (U p).2.1) (fderiv ℝ φ p))
    {A : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin n) × ℝ}
    (hA : HasFDerivWithinAt U A (characteristicHypersurface t₀ W φ) p) :
    e.innerExpression (U p) (fderiv ℝ φ p)
        (fderivWithin ℝ U (characteristicHypersurface t₀ W φ) p) =
      e.innerExpression (U p) (fderiv ℝ φ p) A :=
  innerExpression_congr hU hζ fun _ hw ↦
    apply_eq_of_hasFDerivWithinAt_characteristicHypersurface hW hφ hp hζ.comp_inr_ne_zero
      hA.differentiableWithinAt.hasFDerivWithinAt hA hw

/-- **The inner equation holds on sound-null hypersurfaces.** Let `U` be a classical solution on a
set `D` containing the hypersurface. At every point where `dφ` is future null for the acoustical
cone of `U`, the inner expression of `U` along the hypersurface vanishes. The set `D` may lie on one
side of the hypersurface; by `IsSolution.of_subset_closure` it is then enough that `U` solves the
equations off the hypersurface and is `C¹` up to it. -/
theorem IsSolution.innerExpression_characteristicHypersurface (h : e.IsSolution D U)
    (hW : IsOpen W) (hφ : ContDiffOn ℝ 1 φ W) (hD : characteristicHypersurface t₀ W φ ⊆ D)
    (hp : p ∈ characteristicHypersurface t₀ W φ)
    (hζ : IsFutureNullCovector (e.acousticalCone U p) (fderiv ℝ φ p)) :
    e.innerExpression (U p) (fderiv ℝ φ p)
      (fderivWithin ℝ U (characteristicHypersurface t₀ W φ) p) = 0 := by
  rw [acousticalCone_apply] at hζ
  rw [innerExpression_fderivWithin_eq hW hφ hp (h.mem_domain p (hD hp)) hζ
    ((h.contDiffOn.differentiableOn one_ne_zero p (hD hp)).hasFDerivWithinAt.mono hD)]
  exact h.innerExpression_eq_zero (hD hp) _

end EquationOfState

end TauCeti.CompressibleEuler
