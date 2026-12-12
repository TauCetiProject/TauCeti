/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Operator
public import TauCeti.Geometry.Symplectic.Manifold.Nijenhuis
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred
import TauCeti.Geometry.Manifold.VectorBundle.ComplexStructure
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann

/-!
# The normal operator of an embedded curve and the Nijenhuis tensor

Let `f : M → X` be a `C²` pseudoholomorphic embedding of a manifold with an almost complex
structure `j`, for instance a Riemann surface, into a manifold with a smooth almost complex
structure `J`. Its normal Cauchy–Riemann operator `D_N`
(`TauCeti.SmoothEmbedding.normalCauchyRiemannOperator`) is a real Cauchy–Riemann operator on the
complex normal bundle, with the complex structure `J_N [w] = [J w]`. In general it does not commute
with `J_N`: its failure to do so is the Nijenhuis tensor `N_J` of `J`. For a section `ν`
differentiable at `x`, with orthogonal representative `w` of `ν x`,

`D_N (i • ν) v = i • D_N ν v + (1 / 2) J_N [N_J (df v, w)]`

(`TauCeti.SmoothEmbedding.fiberEquiv_normalCauchyRiemannOperator_I_smul_apply`). Consequently,
where `N_J` vanishes along `f`, for instance when `J` is integrable, `D_N` commutes with `J_N`
(`TauCeti.SmoothEmbedding.normalCauchyRiemannOperator_I_smul_of_nijenhuis_eq_zero`) and is a
complex linear Cauchy–Riemann operator, the `∂bar`-operator of a holomorphic structure on the normal
bundle (`TauCeti.SmoothEmbedding.isComplexLinearOperator_normalCauchyRiemannOperator`). This holds
for every pseudoholomorphic embedding into a complex manifold
(`TauCeti.SmoothEmbedding.isComplexLinearOperator_normalCauchyRiemannOperator_ofComplexManifold`).

The proof is in the charts at `x` and at `f x`. The structure `J'` of `J` read in the chart at
`f x` carries the chart lift `ξ` of `ν` to a lift `z ↦ J' (u z) (ξ z)` of `J_N ν`
(`TauCeti.SmoothEmbedding.eventually_normalClass_trivializationAt_symm_inChart_normalChartLift`),
and the linearization in this direction is `J (L ξ) + N_J (du v, ξ c)`
(`TauCeti.IsPseudoholomorphicAt.cauchyRiemannLinearization_writtenInExtChartAt_clm_apply`): the
coordinate identity `TauCeti.cauchyRiemannLinearization_clm_apply` with the Nijenhuis tensor read
in the chart (`TauCeti.SmoothAlmostComplexStructure.nijenhuis_apply_eq_fderivWithin_inChart`). The
normal operator does not depend on the lift
(`TauCeti.SmoothEmbedding.normalClass_cauchyRiemannLinearization_eq_of_lift`), which gives the
formula. The pointwise version on the model space, with a quotient by the tangent image instead of
the normal bundle, is `TauCeti.normalCauchyRiemannLinearization_clm_apply_eq_add_nijenhuis`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Section 3.1 (the linearized operator, its complex antilinear part and the Nijenhuis tensor) and
  Appendix C.1 (real linear Cauchy–Riemann operators).
* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*,
  J. Differential Geom. 44 (1996), 818–893 (the normal operator of an embedded curve).
-/

public section

noncomputable section

open Bundle Set Module Filter
open scoped Manifold ContDiff Topology TauCeti.ComplexManifold

namespace TauCeti

section Chart

variable {E V H H' M X : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ V H'} [I.Boundaryless] [I'.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace X] [ChartedSpace H' X] [IsManifold I' ∞ X]
  {j : SmoothAlmostComplexStructure I M} {J : SmoothAlmostComplexStructure I' X} {f : M → X}

/-- **The linearization in a chart on `J ξ`.** Let `f` be pseudoholomorphic at `x`, with
coordinate expression `u` in the charts at `x` and at `f x`, let `J'` be `J` read in the chart at
`f x`, and `ξ` a vector field along `u` differentiable at the chart centre `c`. Then the
Cauchy–Riemann linearization of `u` in the direction `z ↦ J' (u z) (ξ z)` is, at `c`,
`J (L ξ) + N_J (df v, ξ c)`, where `L ξ` is the linearization in the direction `ξ` and `N_J` the
Nijenhuis tensor of `J` at `f x`. -/
theorem IsPseudoholomorphicAt.cauchyRiemannLinearization_writtenInExtChartAt_clm_apply {x : M}
    (hfx : IsPseudoholomorphicAt j J f x) {ξ : E → V}
    (hξ : DifferentiableAt ℝ ξ (extChartAt I x x)) (v : E) :
    cauchyRiemannLinearization (j.inChart x (extChartAt I x x)) (J.inChart (f x))
        (writtenInExtChartAt I I' x f) (fun z ↦ J.inChart (f x) (writtenInExtChartAt I I' x f z)
          (ξ z)) (extChartAt I x x) v =
      J (f x) (cauchyRiemannLinearization (j.inChart x (extChartAt I x x)) (J.inChart (f x))
        (writtenInExtChartAt I I' x f) ξ (extChartAt I x x) v) +
        J.nijenhuis (f x) (mfderiv I I' f x v) (ξ (extChartAt I x x)) := by
  set c := extChartAt I x x
  set u := writtenInExtChartAt I I' x f
  have hfxd : MDifferentiableAt I I' f x := hfx.mdifferentiableAt
  have huc : u c = extChartAt I' (f x) (f x) :=
    writtenInExtChartAt_apply_extChartAt (mem_extChartAt_source x)
  have hu : DifferentiableAt ℝ u c := hfxd.differentiableAt_writtenInExtChartAt
  have hJ : DifferentiableAt ℝ (J.inChart (f x)) (u c) := by
    rw [huc]
    exact ((J.contDiffOn_inChart (f x)).contDiffAt
      (extChartAt_target_mem_nhds (f x))).differentiableAt (by simp)
  rw [cauchyRiemannLinearization_clm_apply hu hξ hJ
    hfx.cauchyRiemannOperator_writtenInExtChartAt_eq_zero v, hfxd.fderiv_writtenInExtChartAt, huc,
    J.inChart_extChartAt_self]
  set A := fderiv ℝ (J.inChart (f x)) (extChartAt I' (f x) (f x))
  -- Read `J (f x)` and the Nijenhuis tensor on the model space `V = TangentSpace I' (f x)`.
  set J₀ : V →L[ℝ] V := J.toEndomorphism (f x)
  let NK : V →L[ℝ] V →L[ℝ] V := J.nijenhuis (f x)
  -- `A d` anticommutes with `J (f x)`, since `J'² = -1` near the chart point.
  have hA (d w : V) : A d (J₀ w) = -J₀ (A d w) := by
    have h := J.fderivWithin_inChart_apply_apply (f x) d w
    rw [I'.range_eq_univ, fderivWithin_univ, J.inChart_extChartAt_self] at h
    exact h
  have hN (a b : V) : NK a b = A (J₀ a) b + A a (J₀ b) - A (J₀ b) a - A b (J₀ a) := by
    have h := J.nijenhuis_apply_eq_fderivWithin_inChart (f x) a b
    rw [I'.range_eq_univ, fderivWithin_univ] at h
    exact h
  have key (w a b : V) : J₀ w + (A (J₀ a) b - A (J₀ b) a + J₀ (A b a) - J₀ (A a b)) =
      J₀ w + NK a b := by
    rw [hN, hA, hA]
    abel
  exact key _ _ _

end Chart

end TauCeti

namespace TauCeti.SmoothEmbedding

section AlmostComplex

variable {E V P H H' M X : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ V H'} [I.Boundaryless] [I'.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace X] [ChartedSpace H' X] [IsManifold I' ∞ X] {n : ℕ∞ω}
  {f : SmoothEmbedding I I' n M X}
  {j : SmoothAlmostComplexStructure I M} {J : SmoothAlmostComplexStructure I' X}

variable [RiemannianBundle (fun y : X ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' 1 V (fun y : X ↦ TangentSpace I' y)] (hn : n ≠ 0)
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ P = 2 * finrank ℂ G)]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ P] [I.Boundaryless] [I'.Boundaryless]
  [IsManifold I ∞ M] [IsContMDiffRiemannianBundle I' 1 V (fun y : X ↦ TangentSpace I' y)] in
/-- **`J` carries the chart lift of `ν` to a lift of `J_N ν`.** Let `ξ` be the chart lift of a
normal section `ν` at `x` and `J'` the structure `J` read in the chart at `f x`. Near the chart
centre, the vector field `z ↦ J' (u z) (ξ z)` along the coordinate expression `u` of `f` lifts the
normal section `y ↦ J_N (ν y)`. -/
theorem eventually_normalClass_trivializationAt_symm_inChart_normalChartLift
    (hJ : ∀ x, MapsTo (J (f x)) (f.isImmersion.tangentRange x hn)
      (f.isImmersion.tangentRange x hn))
    (ν : Π x, f.isImmersion.NormalSpace x hn) (x : M) :
    ∀ᶠ z in 𝓝 (extChartAt I x x), f.isImmersion.normalClass ((extChartAt I x).symm z) hn
        ((trivializationAt V (TangentSpace I') (f x)).symm (f ((extChartAt I x).symm z))
          (J.inChart (f x) (writtenInExtChartAt I I' x f z) (f.normalChartLift hn ν x z))) =
      f.normalComplexStructureAt hn J _ (hJ _) (ν ((extChartAt I x).symm z)) := by
  have hsrc : (f : M → X) ⁻¹' (chartAt H' (f x)).source ∈ 𝓝 x :=
    f.contMDiff.continuous.continuousAt.preimage_mem_nhds (chart_source_mem_nhds H' (f x))
  filter_upwards [extChartAt_preimage_mem_nhds hsrc] with z hzf
  set y := (extChartAt I x).symm z
  have hb : f y ∈ (trivializationAt V (TangentSpace I') (f x)).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    exact hzf
  have hy : f y ∈ (extChartAt I' (f x)).source := by
    rw [extChartAt_source]
    exact hzf
  -- The coordinate expression of `f` at `z` is the chart image of `f y`.
  change f.isImmersion.normalClass y hn ((trivializationAt V (TangentSpace I') (f x)).symm (f y)
    (J.inChart (f x) (extChartAt I' (f x) (f y)) (f.normalChartLift hn ν x z))) = _
  rw [J.inChart_extChartAt_apply (f x) hy, Trivialization.symm_apply_apply_mk _ hb,
    ← normalComplexStructureAt_normalClass (hJ y),
    normalClass_trivializationAt_symm_normalChartLift ν hzf]

include hn in
/-- **The normal operator on `i • ν` and the Nijenhuis tensor.** Let `f` be a `C²` embedding,
pseudoholomorphic near `x`, and `ν` a section of its complex normal bundle differentiable at `x`.
Then `D_N (i • ν) = i • D_N ν + (1 / 2) J_N [N_J (df v, w)]` at `x`, where `w` is the orthogonal
representative of `ν x` and `N_J` the Nijenhuis tensor of `J` at `f x`. -/
theorem fiberEquiv_normalCauchyRiemannOperator_I_smul_apply (h2 : 2 ≤ n)
    (hdim : finrank ℝ P = finrank ℝ V - finrank ℝ E)
    (hJ : ∀ x, MapsTo (J (f x)) (f.isImmersion.tangentRange x hn)
      (f.isImmersion.tangentRange x hn))
    {x : M} (hf : ∀ᶠ y in 𝓝 x, IsPseudoholomorphicAt j J f y)
    {ν : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      Π x, (f.normalComplexStructure hn J hdim hJ).Fiber x}
    (hν : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      MDifferentiableAt I (I.prod 𝓘(ℝ, G)) (fun y ↦ TotalSpace.mk' G y (ν y)) x)
    (v : TangentSpace I x) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    (f.normalComplexStructure hn J hdim hJ).fiberEquiv x
        (f.normalCauchyRiemannOperator P hn j J hdim hJ (Complex.I • ν) x v) =
      (f.normalComplexStructure hn J hdim hJ).fiberEquiv x
          (Complex.I • f.normalCauchyRiemannOperator P hn j J hdim hJ ν x v) +
        (2⁻¹ : ℝ) • f.normalComplexStructureAt hn J x (hJ x) (f.isImmersion.normalClass x hn
          (J.nijenhuis (f x) (mfderiv I I' f x v) (f.normalRepresentative x hn
            ((f.normalComplexStructure hn J hdim hJ).fiberEquiv x (ν x))))) := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  -- A `let` rather than `set`: abstracting `JN` would retype `ν` and duplicate it.
  let JN := f.normalComplexStructure hn J hdim hJ
  set μ : Π y, f.isImmersion.NormalSpace y hn := fun y ↦ JN.fiberEquiv y (ν y)
  set c := extChartAt I x x
  set u := writtenInExtChartAt I I' x f
  set ξ := f.normalChartLift hn μ x
  have hfx := hf.self_of_nhds
  have hJN := ((f.contMDiff_normalComplexStructure (m := 1) hn J
    (by rw [one_add_one_eq_two]; exact h2) hdim hJ) x).mdifferentiableAt one_ne_zero
  have hμ := JN.mdifferentiableAt_section_fiberEquiv G hJN hν
  have hIμ := JN.mdifferentiableAt_section_fiberEquiv G hJN (hν.const_smul_section Complex.I)
  have hξ : DifferentiableAt ℝ ξ c := differentiableAt_normalChartLift h2 hdim hμ
  have hu : DifferentiableAt ℝ u c := hfx.mdifferentiableAt.differentiableAt_writtenInExtChartAt
  have huc : u c = extChartAt I' (f x) (f x) :=
    writtenInExtChartAt_apply_extChartAt (mem_extChartAt_source x)
  have hJ' : DifferentiableAt ℝ (J.inChart (f x)) (u c) := by
    rw [huc]
    exact ((J.contDiffOn_inChart (f x)).contDiffAt
      (extChartAt_target_mem_nhds (f x))).differentiableAt (by simp)
  -- The real section underlying `i • ν` is `J_N μ`.
  have hsec (y : M) : JN.fiberEquiv y ((Complex.I • ν) y) =
      f.normalComplexStructureAt hn J y (hJ y) (μ y) := by
    rw [Pi.smul_apply, JN.fiberEquiv_I_smul, normalComplexStructure_apply]
  -- `J'` applied to the chart lift of `μ` lifts `J_N μ`, the real section of `i • ν`.
  have hlift : ∀ᶠ z in 𝓝 c, f.isImmersion.normalClass ((extChartAt I x).symm z) hn
      ((trivializationAt V (TangentSpace I') (f x)).symm (f ((extChartAt I x).symm z))
        (J.inChart (f x) (u z) (ξ z))) =
      JN.fiberEquiv ((extChartAt I x).symm z) ((Complex.I • ν) ((extChartAt I x).symm z)) := by
    filter_upwards [eventually_normalClass_trivializationAt_symm_inChart_normalChartLift hn hJ μ x]
      with z hz
    rw [hz, hsec]
  have hξ' : DifferentiableAt ℝ (fun z ↦ J.inChart (f x) (u z) (ξ z)) c :=
    (hJ'.comp c hu).clm_apply hξ
  have hL := normalClass_cauchyRiemannLinearization_eq_of_lift h2 hdim hf hIμ hξ' hlift v
  have hξc : ξ c = f.normalRepresentative x hn (μ x) := normalChartLift_extChartAt μ x
  rw [hfx.cauchyRiemannLinearization_writtenInExtChartAt_clm_apply hξ v, hξc] at hL
  rw [fiberEquiv_normalCauchyRiemannOperator_apply, JN.fiberEquiv_I_smul,
    normalComplexStructure_apply, fiberEquiv_normalCauchyRiemannOperator_apply, ← hL, map_add,
    map_add, smul_add, map_smul, normalChartLinearization_def]
  exact congrArg₂ (· + ·)
    (congrArg _ (congrArg _ (normalComplexStructureAt_normalClass (hJ x) _).symm)) rfl

include hn in
/-- **Complex linearity where `N_J = 0`.** If the Nijenhuis tensor of `J` vanishes at `f x`, for
instance if `J` is integrable, then the normal operator commutes with multiplication by `i` at `x`
on sections differentiable there: `D_N (i • ν) = i • D_N ν`. -/
theorem normalCauchyRiemannOperator_I_smul_of_nijenhuis_eq_zero (h2 : 2 ≤ n)
    (hdim : finrank ℝ P = finrank ℝ V - finrank ℝ E)
    (hJ : ∀ x, MapsTo (J (f x)) (f.isImmersion.tangentRange x hn)
      (f.isImmersion.tangentRange x hn))
    {x : M} (hf : ∀ᶠ y in 𝓝 x, IsPseudoholomorphicAt j J f y) (hN : J.nijenhuis (f x) = 0)
    {ν : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      Π x, (f.normalComplexStructure hn J hdim hJ).Fiber x}
    (hν : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      MDifferentiableAt I (I.prod 𝓘(ℝ, G)) (fun y ↦ TotalSpace.mk' G y (ν y)) x) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    f.normalCauchyRiemannOperator P hn j J hdim hJ (Complex.I • ν) x =
      Complex.I • f.normalCauchyRiemannOperator P hn j J hdim hJ ν x := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  ext v
  apply ((f.normalComplexStructure hn J hdim hJ).fiberEquiv x).injective
  rw [fiberEquiv_normalCauchyRiemannOperator_I_smul_apply hn h2 hdim hJ hf hν v, hN]
  simp

variable (P G) in
include hn in
/-- **The normal operator of a curve in an integrable target is complex linear.** For a `C²`
pseudoholomorphic embedding `f` into a manifold whose almost complex structure has vanishing
Nijenhuis tensor along `f`, the normal Cauchy–Riemann operator commutes with multiplication by `i`:
it is the `∂bar`-operator of a holomorphic structure on the normal bundle. -/
theorem isComplexLinearOperator_normalCauchyRiemannOperator (h2 : 2 ≤ n)
    (hdim : finrank ℝ P = finrank ℝ V - finrank ℝ E)
    (hJ : ∀ x, MapsTo (J (f x)) (f.isImmersion.tangentRange x hn)
      (f.isImmersion.tangentRange x hn))
    (hf : IsPseudoholomorphic j J f) (hN : ∀ x, J.nijenhuis (f x) = 0) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    IsComplexLinearOperator G (f.normalCauchyRiemannOperator P hn j J hdim hJ) := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  exact (isRealCauchyRiemannOperator_normalCauchyRiemannOperator (hn := hn) P G h2 hdim
    hf).isComplexLinearOperator fun _ x hσ ↦
      normalCauchyRiemannOperator_I_smul_of_nijenhuis_eq_zero hn h2 hdim hJ
        (Eventually.of_forall hf.isPseudoholomorphicAt) (hN x) hσ

end AlmostComplex

section ComplexManifold

variable {E V P H M X : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace X] [ChartedSpace V X] [IsManifold 𝓘(ℂ, V) ∞ X] {n : ℕ∞ω}
  [RiemannianBundle (fun y : X ↦ TangentSpace 𝓘(ℝ, V) y)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, V) 1 V (fun y : X ↦ TangentSpace 𝓘(ℝ, V) y)]
  {f : SmoothEmbedding I 𝓘(ℝ, V) n M X} (hn : n ≠ 0) {j : SmoothAlmostComplexStructure I M}
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ P = 2 * finrank ℂ G)]

variable (P G) in
include hn in
/-- **The normal operator of a curve in a complex manifold is complex linear.** For a `C²`
pseudoholomorphic embedding `f` into a complex manifold `X`, with its integrable almost complex
structure `SmoothAlmostComplexStructure.ofComplexManifold`, the normal Cauchy–Riemann operator
commutes with multiplication by `i`. -/
theorem isComplexLinearOperator_normalCauchyRiemannOperator_ofComplexManifold (h2 : 2 ≤ n)
    (hdim : finrank ℝ P = finrank ℝ V - finrank ℝ E)
    (hJ : ∀ x, MapsTo (SmoothAlmostComplexStructure.ofComplexManifold V X (f x))
      (f.isImmersion.tangentRange x hn) (f.isImmersion.tangentRange x hn))
    (hf : IsPseudoholomorphic j (SmoothAlmostComplexStructure.ofComplexManifold V X) f) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    IsComplexLinearOperator G (f.normalCauchyRiemannOperator P hn j
      (SmoothAlmostComplexStructure.ofComplexManifold V X) hdim hJ) :=
  isComplexLinearOperator_normalCauchyRiemannOperator (hn := hn) P G h2 hdim hJ hf fun _ ↦ by simp

end ComplexManifold

end TauCeti.SmoothEmbedding
