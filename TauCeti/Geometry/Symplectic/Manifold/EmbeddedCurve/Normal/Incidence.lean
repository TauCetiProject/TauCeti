/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Topology
public import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.CanonicalClass
public import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.IncidenceSign
import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Incidence.Perturbation

/-!
# Perturbing `J` to make the incidence sign of an embedded curve nonzero

Let `X` be a closed four-manifold with an almost complex structure `J` compatible with a two-form
`σ`, and let `C` be an embedded `J`-holomorphic curve in the class `A`, with `n` distinct points on
it. Taubes counts `C` through the points with its incidence sign
(`TauCeti.embeddedCurveIncidenceSign`), which is zero when the normal Cauchy–Riemann operator of `C`
together with the evaluation at the points is not bijective. If the sign is nonzero, then
`2 n = A · A - κ · A` for the canonical class `κ`
(`TauCeti.EmbeddedPseudoholomorphicCurve.two_mul_card_eq_of_incidenceSign_ne_zero`).

Conversely, if `2 n = A · A - κ · A`, then arbitrarily close to `J` in the `C^∞` topology there are
compatible structures `J'`, equal to `J` on `C` and off a given neighbourhood of `C`, for which the
incidence sign of `C` through the points is nonzero
(`TauCeti.EmbeddedPseudoholomorphicCurve.`
`exists_compatible_mem_nhds_embeddedCurveIncidenceSign_ne_zero`). The curve itself does not move.
The genus of `C` is arbitrary, and so is the sign of `χ(C) + A · A`: no automatic regularity is
used.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  44 (1996), 818–893.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition, AMS
  Colloquium Publications 52 (2012), Section 3.2.
-/

public section

noncomputable section

open Bundle Set Module Function TopologicalSpace TauCeti.SmoothAlmostComplexStructure
open scoped Manifold ContDiff Topology TauCeti.ComplexManifold

namespace TauCeti.EmbeddedPseudoholomorphicCurve

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} [I.Boundaryless] {X : Type} [TopologicalSpace X] [T2Space X]
  [CompactSpace X] [ChartedSpace E X] [IsManifold I ∞ X] {J : SmoothAlmostComplexStructure I X}
  (C : EmbeddedPseudoholomorphicCurve J)

/-- The complex line `ℂ` is the model fibre of the normal bundle of a curve. -/
local instance instFactFinrankComplexNormalIncidence : Fact (finrank ℝ ℂ = 2 * finrank ℂ ℂ) :=
  ⟨by simp⟩

variable [RiemannianBundle (fun y : X ↦ TangentSpace I y)]
  [IsContMDiffRiemannianBundle I ∞ E (fun y : X ↦ TangentSpace I y)]
  (G' : Type) [NormedAddCommGroup G'] [NormedSpace ℂ G'] [FiniteDimensional ℂ G']
  [Fact (finrank ℝ E = 2 * finrank ℂ G')] (hE : finrank ℝ E = 4)

/-- The intersection form of `X` for its orientation by `J`. -/
local notation "BJ" => HomologicalOrientation.intersectionForm
  (TauCeti.Manifold.Orientation.toHomologicalOrientation hE
    (SmoothAlmostComplexStructure.orientation J hE)) hE rfl

/-- **Curves of the expected dimension can be made to count.** Let `J` be compatible with `σ`, and
let `C` be an embedded `J`-holomorphic curve in a closed four-manifold, with finitely many distinct
points `x i` on it whose number is half the index `[C] · [C] - κ · [C]`, for the canonical class
`κ`. In every `C^∞` neighbourhood `𝒰` of `J` there is a structure `J'` compatible with `σ`, equal to
`J` on `C` and outside a given neighbourhood `O` of `C`, for which the image of `C` has nonzero
incidence sign through the points. The `C^∞` topology
`TauCeti.SmoothAlmostComplexStructure.frameTopology` is formed with any family of trivializations
`e i` over open sets `U i` covering `X`. -/
theorem exists_compatible_mem_nhds_embeddedCurveIncidenceSign_ne_zero {κ : Type*}
    (e : κ → Trivialization (E →L[ℝ] E)
      (π (E →L[ℝ] E) (fun y : X ↦ TangentSpace I y →L[ℝ] TangentSpace I y)))
    [∀ i, MemTrivializationAtlas (e i)]
    (U : κ → Opens X) (hU : ∀ i, (U i : Set X) ⊆ (e i).baseSet) (hcover : ∀ y, ∃ i, y ∈ U i)
    {σ : SmoothTwoForm I X} (h₀ : σ.Compatible J)
    {O : Set X} (hO : IsOpen O) (hCO : range C.toFun ⊆ O) {ι : Type*} [Finite ι]
    {x : ι → C.carrier} (hx : Injective x)
    (hcard : 2 * (Nat.card ι : ℤ) =
      BJ C.homologyClass C.homologyClass - BJ (J.canonicalClass G' hE) C.homologyClass) :
    letI := frameTopology e U hU
    ∀ 𝒰 ∈ 𝓝 J, ∃ J' ∈ 𝒰, σ.Compatible J' ∧
      (∀ y ∉ O, J'.toEndomorphism y = J.toEndomorphism y) ∧
      (∀ y ∈ range C.toFun, J'.toEndomorphism y = J.toEndomorphism y) ∧
      embeddedCurveIncidenceSign J' hE (range C.toFun) (C.toFun ∘ x) ≠ 0 := by
  intro 𝒰 h𝒰
  have hnum := C.eulerChar_add_two_mul_normalChernNumber_eq_sub G' hE
  rw [← hcard, C.normalChernNumber_def hE] at hnum
  obtain ⟨J', hJ'𝒰, hσ, hJ'O, hval, hJ', hf', hne⟩ :=
    C.toSmoothEmbedding.exists_compatible_mem_nhds_normalIncidenceSign_ne_zero J (P := ℂ)
      (by simp) (by simp [hE]) (C.mapsTo_tangentRange_toSmoothEmbedding (by simp)) e U hU hcover h₀
      C.isPseudoholomorphic_toSmoothEmbedding hO (by simpa using hCO) hx hnum 𝒰 h𝒰
  have hval' := forall_mem_range (p := fun y ↦ J'.toEndomorphism y = J.toEndomorphism y).2 hval
  rw [coe_toSmoothEmbedding] at hval'
  refine ⟨J', hJ'𝒰, hσ, hJ'O, hval', ?_⟩
  -- The curve `C`, for the structure `J'`.
  have h := embeddedCurveIncidenceSign_range hE (ofSmoothEmbedding C.toSmoothEmbedding hf') x
  rw [toFun_ofSmoothEmbedding, coe_toSmoothEmbedding, incidenceSign_ofSmoothEmbedding] at h
  exact h.trans_ne hne

end TauCeti.EmbeddedPseudoholomorphicCurve
