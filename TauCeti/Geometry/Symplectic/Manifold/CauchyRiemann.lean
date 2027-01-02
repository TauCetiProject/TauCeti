/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Wirtinger.Basic
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Manifold.Measure.AE
public import TauCeti.Geometry.Symplectic.JHolomorphic.Linearization
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Chart
public import TauCeti.Geometry.Symplectic.Manifold.Energy
public import TauCeti.LinearAlgebra.Complex.LinearPart
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred
import TauCeti.Geometry.Symplectic.JHolomorphic.Naturality
import TauCeti.Topology.FiberBundle.Separation

/-!
# The Cauchy–Riemann section of a map between almost complex manifolds

Let `(M, j)` and `(M', J)` be manifolds with smooth almost complex structures; in the main case
`M` is a Riemann surface. The **Cauchy–Riemann section** of a map `u : M → M'` is

`∂bar_J u = (du + J ∘ du ∘ j) / 2`,

at each point `x` a real-linear map `T_x M → T_{u x} M'` (`TauCeti.cauchyRiemannSection`). It is
the complex-antilinear part of the manifold derivative of `u` for the structures `j x` and
`J (u x)` (`TauCeti.toLinearMap_cauchyRiemannSection`), so it anticommutes with the two structures
(`TauCeti.isComplexAntilinear_cauchyRiemannSection`), and `du - ∂bar_J u` is complex linear
(`TauCeti.isComplexLinearMap_mfderiv_sub_cauchyRiemannSection`). This is the half-normalized
convention of McDuff–Salamon; the operator `du + J ∘ du ∘ j` used by Wendl is twice it.

* **Pseudoholomorphic maps are its zeros.** At a point where `u` is differentiable, `∂bar_J u`
  vanishes exactly when `u` is pseudoholomorphic there in the sense of
  `TauCeti.IsPseudoholomorphicAt` (`TauCeti.cauchyRiemannSection_eq_zero_iff`), and a
  differentiable map is pseudoholomorphic exactly when its Cauchy–Riemann section vanishes
  everywhere (`TauCeti.isPseudoholomorphic_iff_forall_cauchyRiemannSection_eq_zero`). For a map of
  class `C¹` it is enough that it vanishes almost everywhere
  (`TauCeti.isPseudoholomorphic_iff_ae_cauchyRiemannSection_eq_zero`).
  Differentiability cannot be dropped: Mathlib's `mfderiv` is `0` where `u` is not
  differentiable, so there `∂bar_J u` is `0` as well
  (`TauCeti.cauchyRiemannSection_eq_zero_of_not_mdifferentiableAt`).
* **In charts.** The coordinate expression of a map pseudoholomorphic at `x`, in the charts at
  `x` and at `u x`, solves the coordinate Cauchy–Riemann equation `TauCeti.cauchyRiemannOperator`
  at the chart centre
  (`TauCeti.IsPseudoholomorphicAt.cauchyRiemannOperator_writtenInExtChartAt_eq_zero`). For a map
  pseudoholomorphic near `x`, it solves it near the chart centre, with the source structure read
  in the chart at each point
  (`TauCeti.eventually_cauchyRiemannOperator_writtenInExtChartAt_eq_zero`); the target chart may
  be centred at any point whose chart contains the image
  (`TauCeti.IsPseudoholomorphicAt.cauchyRiemannOperator_extChartAt_comp_eq_zero_of_mem`), as for
  a family of maps read in one fixed chart. On a Riemann surface this is the equation
  `∂ₛv + J_y(v) ∂ₜv = 0` for the coordinate expression `v`
  (`TauCeti.IsPseudoholomorphicAt.fderiv_extChartAt_comp_add_eq_zero_of_mem`). Conversely, when the
  target has no boundary, a coordinate solution `v : ℂ → E'` of `∂ₛv + J_y(v) ∂ₜv = 0` in the
  chart at `y` gives a pseudoholomorphic map `(extChartAt I' y).symm ∘ v`
  (`TauCeti.isPseudoholomorphicAt_extChartAt_symm_comp`; for a target with boundary,
  `TauCeti.isPseudoholomorphicAt_extChartAt_symm_comp_of_eventually_mem`). At a coordinate solution,
  the linearization of the Cauchy–Riemann operator is natural under the coordinate expression of a
  `C²` map pseudoholomorphic near the chart centre
  (`TauCeti.cauchyRiemannLinearization_writtenInExtChartAt_comp_of_cauchyRiemannOperator_eq_zero`).
* **Naturality.** Precomposing with a map pseudoholomorphic for the source structures, such as a
  biholomorphism of Riemann surfaces or a holomorphic chart, precomposes the section with its
  derivative (`TauCeti.cauchyRiemannSection_comp_of_isPseudoholomorphicAt_right`), and
  postcomposing with a map intertwining the target structures postcomposes it with its derivative
  (`TauCeti.cauchyRiemannSection_comp_of_isPseudoholomorphicAt_left`). Reversing both structures
  does not change the section (`TauCeti.cauchyRiemannSection_neg_neg`).
* **Complex vector spaces.** For a map between complex normed spaces, with multiplication by `i`
  as almost complex structure on both, the section is the conjugate Wirtinger derivative
  (`TauCeti.cauchyRiemannSection_ofComplexManifold_apply`).
* **Energy.** For a curve `u` from the standard complex line `ℝ × ℝ` into `M'` and a smooth
  two-form `ω` invariant under `J`, the energy density of `du` splits as
  `e(du) = 2 ω(∂s u, ∂t u) + 2 e(∂bar_J u)`
  (`TauCeti.SmoothTwoForm.Invariant.stdComplexLineEnergyDensity_mfderiv_eq`), where
  `e = TauCeti.SmoothTwoForm.stdComplexLineEnergyDensity`; the linear statement behind it is
  `TauCeti.SmoothTwoForm.Invariant.stdComplexLineEnergyDensity_eq_two_mul_twoForm_add` in
  `TauCeti.Geometry.Symplectic.Manifold.Energy`. Since
  the energy is half the integral of `e`, this is the pointwise form of the identity
  `E(u) = ∫ u*ω + ∫ e(∂bar_J u)` of McDuff–Salamon: the energy of a curve is its symplectic area
  plus the integral of the energy density of its Cauchy–Riemann section, which is twice the
  energy of that section. The integrated identity needs a taming form, since
  `TauCeti.SmoothTwoForm.stdComplexLineEnergy` truncates negative densities to `0`. For a taming
  form the second density is nonnegative and vanishes, at a point of differentiability, exactly
  when the curve is pseudoholomorphic there.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 2.2 (the operator `∂bar_J` and Lemma 2.2.1) and
  Section 3.1.
* C. Wendl, *Lectures on holomorphic curves in symplectic and contact geometry*, Section 2, on
  the nonlinear Cauchy–Riemann operator.
-/

public section

open Bundle Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace TauCeti

variable {E H M E' H' M' E'' H'' M'' E₀ H₀ M₀ : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']

/-! ### The section and its characterization -/

section Basic

variable {j : SmoothAlmostComplexStructure I M} {J : SmoothAlmostComplexStructure I' M'}
  {u : M → M'} {x : M}

/-- The **Cauchy–Riemann section** `∂bar_J u = (du + J ∘ du ∘ j) / 2` of a map `u : M → M'`
between manifolds with almost complex structures `j` and `J`, at the point `x`: a real-linear
map from the tangent space at `x` to the tangent space at `u x`, built from the manifold
derivative `mfderiv`. It vanishes at a point of differentiability exactly when `u` is
pseudoholomorphic there (`TauCeti.cauchyRiemannSection_eq_zero_iff`). -/
def cauchyRiemannSection (j : SmoothAlmostComplexStructure I M)
    (J : SmoothAlmostComplexStructure I' M') (u : M → M') (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I' (u x) :=
  (2⁻¹ : ℝ) • (mfderiv I I' u x +
    (J.toEndomorphism (u x)).comp ((mfderiv I I' u x).comp (j.toEndomorphism x)))

/-- The definition of the Cauchy–Riemann section. -/
theorem cauchyRiemannSection_def (j : SmoothAlmostComplexStructure I M)
    (J : SmoothAlmostComplexStructure I' M') (u : M → M') (x : M) :
    cauchyRiemannSection j J u x = (2⁻¹ : ℝ) • (mfderiv I I' u x +
      (J.toEndomorphism (u x)).comp ((mfderiv I I' u x).comp (j.toEndomorphism x))) :=
  (rfl)

/-- The Cauchy–Riemann section evaluated on a tangent vector:
`∂bar_J u (v) = (du v + J (du (j v))) / 2`. -/
theorem cauchyRiemannSection_apply (j : SmoothAlmostComplexStructure I M)
    (J : SmoothAlmostComplexStructure I' M') (u : M → M') (x : M) (v : TangentSpace I x) :
    cauchyRiemannSection j J u x v =
      (2⁻¹ : ℝ) • (mfderiv I I' u x v + J (u x) (mfderiv I I' u x (j x v))) :=
  (rfl)

/-- The Cauchy–Riemann section is the complex-antilinear part of the manifold derivative, for
the almost complex structures at the point and at its image. -/
theorem toLinearMap_cauchyRiemannSection (j : SmoothAlmostComplexStructure I M)
    (J : SmoothAlmostComplexStructure I' M') (u : M → M') (x : M) :
    (cauchyRiemannSection j J u x).toLinearMap =
      complexAntilinearPart (j.almostComplexStructureAt x).toLinearMap
        (J.almostComplexStructureAt (u x)).toLinearMap (mfderiv I I' u x).toLinearMap := by
  ext v
  simp only [complexAntilinearPart_apply,
    SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap, ContinuousLinearMap.coe_coe,
    cauchyRiemannSection_apply]

/-- The Cauchy–Riemann section anticommutes with the almost complex structures:
`∂bar_J u ∘ j = -J ∘ ∂bar_J u`. -/
theorem isComplexAntilinear_cauchyRiemannSection (j : SmoothAlmostComplexStructure I M)
    (J : SmoothAlmostComplexStructure I' M') (u : M → M') (x : M) :
    IsComplexAntilinear (j.almostComplexStructureAt x).toLinearMap
      (J.almostComplexStructureAt (u x)).toLinearMap
      (cauchyRiemannSection j J u x).toLinearMap := by
  rw [toLinearMap_cauchyRiemannSection]
  exact isComplexAntilinear_complexAntilinearPart (j.almostComplexStructureAt x).square_neg
    (J.almostComplexStructureAt (u x)).square_neg _

/-- The Cauchy–Riemann section anticommutes with the almost complex structures, on a tangent
vector. -/
theorem cauchyRiemannSection_apply_almostComplexStructure (j : SmoothAlmostComplexStructure I M)
    (J : SmoothAlmostComplexStructure I' M') (u : M → M') (x : M) (v : TangentSpace I x) :
    cauchyRiemannSection j J u x (j x v) = -J (u x) (cauchyRiemannSection j J u x v) := by
  simpa only [SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap,
    ContinuousLinearMap.coe_coe] using (isComplexAntilinear_cauchyRiemannSection j J u x).apply v

/-- The difference `du - ∂bar_J u`, the complex-linear part `∂_J u` of the derivative, commutes with
the almost complex structures. -/
theorem isComplexLinearMap_mfderiv_sub_cauchyRiemannSection (j : SmoothAlmostComplexStructure I M)
    (J : SmoothAlmostComplexStructure I' M') (u : M → M') (x : M) :
    IsComplexLinearMap (j.almostComplexStructureAt x) (J.almostComplexStructureAt (u x))
      (mfderiv I I' u x - cauchyRiemannSection j J u x).toLinearMap := by
  have hsub : (mfderiv I I' u x - cauchyRiemannSection j J u x).toLinearMap =
      complexLinearPart (j.almostComplexStructureAt x).toLinearMap
        (J.almostComplexStructureAt (u x)).toLinearMap (mfderiv I I' u x).toLinearMap := by
    rw [ContinuousLinearMap.toLinearMap_sub, toLinearMap_cauchyRiemannSection, sub_eq_iff_eq_add',
      add_comm, complexLinearPart_add_complexAntilinearPart]
  rw [isComplexLinearMap_iff_isComplexLinear, hsub]
  exact isComplexLinear_complexLinearPart (j.almostComplexStructureAt x).square_neg
    (J.almostComplexStructureAt (u x)).square_neg _

/-- The Cauchy–Riemann section of a map pseudoholomorphic at a point vanishes there. -/
theorem IsPseudoholomorphicAt.cauchyRiemannSection_eq_zero (hu : IsPseudoholomorphicAt j J u x) :
    cauchyRiemannSection j J u x = 0 := by
  ext v
  simp [cauchyRiemannSection_apply, hu.mfderiv_apply_commute]

/-- The identity map has vanishing Cauchy–Riemann section. -/
@[simp]
theorem cauchyRiemannSection_id (j : SmoothAlmostComplexStructure I M) (x : M) :
    cauchyRiemannSection j j id x = 0 :=
  (isPseudoholomorphicAt_id j x).cauchyRiemannSection_eq_zero

/-- A constant map has vanishing Cauchy–Riemann section. -/
@[simp]
theorem cauchyRiemannSection_const (j : SmoothAlmostComplexStructure I M)
    (J : SmoothAlmostComplexStructure I' M') (c : M') (x : M) :
    cauchyRiemannSection j J (fun _ ↦ c) x = 0 :=
  (isPseudoholomorphicAt_const j J c x).cauchyRiemannSection_eq_zero

/-- At a point where the map is not differentiable its Cauchy–Riemann section is `0`, because
Mathlib's `mfderiv` is `0` there. So `cauchyRiemannSection_eq_zero_iff` needs differentiability. -/
theorem cauchyRiemannSection_eq_zero_of_not_mdifferentiableAt (hu : ¬MDifferentiableAt I I' u x) :
    cauchyRiemannSection j J u x = 0 := by
  rw [cauchyRiemannSection_def, mfderiv_zero_of_not_mdifferentiableAt hu,
    ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero, add_zero, smul_zero]

/-- At a point where the map is differentiable, its Cauchy–Riemann section vanishes exactly when
the map is pseudoholomorphic there. -/
theorem cauchyRiemannSection_eq_zero_iff (hu : MDifferentiableAt I I' u x) :
    cauchyRiemannSection j J u x = 0 ↔ IsPseudoholomorphicAt j J u x := by
  refine ⟨fun h ↦ isPseudoholomorphicAt_iff_mfderiv.2 ⟨hu, fun w ↦ ?_⟩,
    IsPseudoholomorphicAt.cauchyRiemannSection_eq_zero⟩
  have hw := (toLinearMap_cauchyRiemannSection j J u x).symm.trans
    (congrArg ContinuousLinearMap.toLinearMap h)
  have hlin := (isComplexLinear_iff_complexAntilinearPart_eq_zero
    (J.almostComplexStructureAt (u x)).square_neg _).2 hw
  simpa only [SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap,
    ContinuousLinearMap.coe_coe] using hlin.apply w

/-- A differentiable map is pseudoholomorphic exactly when its Cauchy–Riemann section vanishes at
every point. -/
theorem isPseudoholomorphic_iff_forall_cauchyRiemannSection_eq_zero (hu : MDifferentiable I I' u) :
    IsPseudoholomorphic j J u ↔ ∀ x, cauchyRiemannSection j J u x = 0 := by
  rw [isPseudoholomorphic_iff]
  exact forall_congr' fun x ↦ (cauchyRiemannSection_eq_zero_iff (hu x)).symm

/-- **The Cauchy–Riemann equation almost everywhere.** A map of class `C¹` is pseudoholomorphic
exactly when its Cauchy–Riemann section vanishes almost everywhere. -/
theorem isPseudoholomorphic_iff_ae_cauchyRiemannSection_eq_zero [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hu : ContMDiff I I' 1 u) :
    IsPseudoholomorphic j J u ↔ ∀ᶠ x in Manifold.ae I M, cauchyRiemannSection j J u x = 0 := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  have : IsManifold I' 1 M' := .of_le (n := ∞) (by simp)
  have hd := hu.mdifferentiable one_ne_zero
  refine ⟨fun h ↦ .of_forall ((isPseudoholomorphic_iff_forall_cauchyRiemannSection_eq_zero hd).1 h),
    fun h ↦ isPseudoholomorphic_iff.2 fun x ↦
      isPseudoholomorphicAt_iff_mfderiv.2 ⟨hd x, fun v ↦ ?_⟩⟩
  -- Both sides of `du (j v) = J (du v)` are continuous in the tangent vector `v`, as sections of
  -- the pullback of `TM'` to `TM`.
  have hT := hu.continuous_tangentMap le_rfl
  let g : C(TangentBundle I M, M') :=
    ⟨fun p ↦ u p.proj, hu.continuous.comp (FiberBundle.continuous_proj E (TangentSpace I))⟩
  have ha : Continuous fun p ↦ TotalSpace.mk' E' (E := g *ᵖ (TangentSpace I' : M' → Type _)) p
      (mfderiv I I' u p.proj (j p.proj p.snd)) :=
    (inducing_pullbackTotalSpaceEmbedding E' _ g).continuous_iff.2 (continuous_id.prodMk
      (hT.comp (j.contMDiff_apply (V := fun p : TangentBundle I M ↦ p.snd)
        (contMDiff_id (n := 0))).continuous))
  have hb : Continuous fun p ↦ TotalSpace.mk' E' (E := g *ᵖ (TangentSpace I' : M' → Type _)) p
      (J (u p.proj) (mfderiv I I' u p.proj p.snd)) :=
    (inducing_pullbackTotalSpaceEmbedding E' _ g).continuous_iff.2 (continuous_id.prodMk
      ((J.contMDiff_apply (V := fun p : TangentBundle I' M' ↦ p.snd)
        (contMDiff_id (n := 0))).continuous.comp hT))
  -- They agree over a dense set of base points.
  refine (ha.continuousAt (x := ⟨x, v⟩)).section_eq_of_frequently_eq hb.continuousAt
    ((mem_closure_iff_frequently.1 (((Manifold.dense_of_mem_ae h).preimage
      (FiberBundle.isOpenMap_proj E (TangentSpace I : M → Type _))) ⟨x, v⟩)).mono fun p hp ↦ ?_)
  exact ((cauchyRiemannSection_eq_zero_iff (hd p.proj)).1 hp).mfderiv_apply_commute _

/-- Reversing both almost complex structures does not change the Cauchy–Riemann section. -/
@[simp]
theorem cauchyRiemannSection_neg_neg (j : SmoothAlmostComplexStructure I M)
    (J : SmoothAlmostComplexStructure I' M') (u : M → M') :
    cauchyRiemannSection (-j) (-J) u = cauchyRiemannSection j J u := by
  ext x v
  simp only [cauchyRiemannSection_apply, SmoothAlmostComplexStructure.neg_apply, map_neg, neg_neg]

end Basic

/-! ### The Cauchy–Riemann equation in charts -/

section Chart

variable [I.Boundaryless] {j : SmoothAlmostComplexStructure I M}
  {J : SmoothAlmostComplexStructure I' M'} {u : M → M'} {x : M}

/-- At a point where `u` is pseudoholomorphic, its coordinate expression in the charts at `x` and
at `u x` solves the Cauchy–Riemann equation at the chart centre, with the source structure frozen
at its value at the chart centre. -/
theorem IsPseudoholomorphicAt.cauchyRiemannOperator_writtenInExtChartAt_eq_zero
    (hu : IsPseudoholomorphicAt j J u x) :
    cauchyRiemannOperator (j.inChart x (extChartAt I x x)) (J.inChart (u x))
      (writtenInExtChartAt I I' x u) (extChartAt I x x) = 0 := by
  ext v
  rw [cauchyRiemannOperator_apply, zero_apply, hu.mdifferentiableAt.fderiv_writtenInExtChartAt,
    writtenInExtChartAt_apply_extChartAt (mem_extChartAt_source x), J.inChart_extChartAt_self,
    j.inChart_extChartAt_self]
  exact sub_eq_zero.2 (hu.mfderiv_apply_commute v)

/-- Away from the chart centre, the coordinate expression `φ_y ∘ u ∘ φ_x⁻¹` of `u` in the chart at
`x` and in the chart at any point `y` of the target solves the Cauchy–Riemann equation at every
chart point `z` whose point is one where `u` is pseudoholomorphic and lands in the chart at `y`, for
the source structure read in the chart at `x` at `z`. -/
theorem IsPseudoholomorphicAt.cauchyRiemannOperator_extChartAt_comp_eq_zero_of_mem (y : M')
    {z : E} (hz : z ∈ (extChartAt I x).target)
    (hu : IsPseudoholomorphicAt j J u ((extChartAt I x).symm z))
    (hw : u ((extChartAt I x).symm z) ∈ (extChartAt I' y).source) :
    cauchyRiemannOperator (j.inChart x z) (J.inChart y)
      (extChartAt I' y ∘ u ∘ (extChartAt I x).symm) z = 0 := by
  have hsymm : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I x).symm z :=
    (mdifferentiableWithinAt_extChartAt_symm hz).mdifferentiableAt
      (by simp [I.range_eq_univ])
  ext v
  rw [cauchyRiemannOperator_apply, zero_apply, sub_eq_zero]
  refine J.fderiv_extChartAt_comp_apply_eq_inChart y (u := u ∘ (extChartAt I x).symm)
    (hu.mdifferentiableAt.continuousAt.comp (continuousAt_extChartAt_symm'' hz)) hw ?_
  rw [mfderiv_comp z hu.mdifferentiableAt hsymm]
  exact (congrArg (mfderiv I I' u _) (j.mfderiv_extChartAt_symm_inChart_apply x hz v)).trans
    (hu.mfderiv_apply_commute _)

open scoped TauCeti.ComplexManifold in
/-- **The equation `∂ₛv + J_y(v) ∂ₜv = 0` in charts.** The coordinate expression `v` of a map `f`
from a Riemann surface, in the chart at `c` and in the chart at any point `y` of the target, solves
`∂ₛv + J_y(v) ∂ₜv = 0` at every chart point `z` whose point is one where `f` is pseudoholomorphic
and lands in the chart at `y`. -/
theorem IsPseudoholomorphicAt.fderiv_extChartAt_comp_add_eq_zero_of_mem {S : Type*}
    [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S] {f : S → M'} {c : S} (y : M')
    {z : ℂ} (hz : z ∈ (extChartAt 𝓘(ℝ, ℂ) c).target)
    (hf : IsPseudoholomorphicAt (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J f
      ((extChartAt 𝓘(ℝ, ℂ) c).symm z))
    (hw : f ((extChartAt 𝓘(ℝ, ℂ) c).symm z) ∈ (extChartAt I' y).source) :
    fderiv ℝ (extChartAt I' y ∘ f ∘ (extChartAt 𝓘(ℝ, ℂ) c).symm) z 1 +
      J.inChart y ((extChartAt I' y ∘ f ∘ (extChartAt 𝓘(ℝ, ℂ) c).symm) z)
        (fderiv ℝ (extChartAt I' y ∘ f ∘ (extChartAt 𝓘(ℝ, ℂ) c).symm) z Complex.I) = 0 := by
  have h := congrArg (fun T : ℂ →L[ℝ] E' ↦ T 1)
    (hf.cauchyRiemannOperator_extChartAt_comp_eq_zero_of_mem y hz hw)
  simp only [cauchyRiemannOperator_apply,
    SmoothAlmostComplexStructure.inChart_ofComplexManifold hz, zero_apply,
    _root_.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one, sub_eq_zero] at h
  have hm : (extChartAt I' y ∘ f ∘ (extChartAt 𝓘(ℝ, ℂ) c).symm) z ∈ (extChartAt I' y).target :=
    (extChartAt I' y).map_source hw
  rw [h, J.inChart_inChart y hm, add_neg_cancel]

/-- Away from the chart centre, the coordinate expression of `u` in the charts at `x` and at `u x`
solves the Cauchy–Riemann equation at every chart point `z` whose point `y` is one where `u` is
pseudoholomorphic and lands in the target chart, for the source structure read in the chart at `x`
at `z`. -/
theorem IsPseudoholomorphicAt.cauchyRiemannOperator_writtenInExtChartAt_eq_zero_of_mem
    {z : E} (hz : z ∈ (extChartAt I x).target)
    (hu : IsPseudoholomorphicAt j J u ((extChartAt I x).symm z))
    (hw : u ((extChartAt I x).symm z) ∈ (extChartAt I' (u x)).source) :
    cauchyRiemannOperator (j.inChart x z) (J.inChart (u x))
      (writtenInExtChartAt I I' x u) z = 0 :=
  hu.cauchyRiemannOperator_extChartAt_comp_eq_zero_of_mem (u x) hz hw

/-- If `u` is pseudoholomorphic near `x`, its coordinate expression in the charts at `x` and at
`u x` solves the Cauchy–Riemann equation near the chart centre, for the source structure read in
the chart at `x`. -/
theorem eventually_cauchyRiemannOperator_writtenInExtChartAt_eq_zero
    (hu : ∀ᶠ y in 𝓝 x, IsPseudoholomorphicAt j J u y) :
    ∀ᶠ z in 𝓝 (extChartAt I x x), cauchyRiemannOperator (j.inChart x z) (J.inChart (u x))
      (writtenInExtChartAt I I' x u) z = 0 := by
  have hc : ContinuousAt u x := hu.self_of_nhds.mdifferentiableAt.continuousAt
  filter_upwards [extChartAt_target_mem_nhds (I := I) x, extChartAt_preimage_mem_nhds hu,
    extChartAt_preimage_mem_nhds
      (hc.preimage_mem_nhds (extChartAt_source_mem_nhds (I := I') (u x)))] with z hz hzu hzc
  exact hzu.cauchyRiemannOperator_writtenInExtChartAt_eq_zero_of_mem hz hzc

/-- **A coordinate solution of the Cauchy–Riemann equation is pseudoholomorphic**, for a target
which may have a boundary. Let `v : ℂ → E'` be differentiable at `z`, with values near `z` in the
target of the extended chart at `y`. If `v` solves the Cauchy–Riemann equation
`∂ₛv + J_y(v) ∂ₜv = 0` at `z` for the structure `J_y` read in that chart, then the map
`(extChartAt I' y).symm ∘ v` into `M'` is pseudoholomorphic at `z` for multiplication by `i` on
`ℂ`. If `M'` has no boundary, it is enough that `v z` lies in the target
(`TauCeti.isPseudoholomorphicAt_extChartAt_symm_comp`). -/
theorem isPseudoholomorphicAt_extChartAt_symm_comp_of_eventually_mem
    (J : SmoothAlmostComplexStructure I' M') (y : M') {v : ℂ → E'} {z : ℂ}
    (hv : DifferentiableAt ℝ v z) (hvt : ∀ᶠ w in 𝓝 z, v w ∈ (extChartAt I' y).target)
    (hCR : fderiv ℝ v z 1 + J.inChart y (v z) (fderiv ℝ v z Complex.I) = 0) :
    IsPseudoholomorphicAt (AlmostComplexStructure.ofComplexModule ℂ).constSmooth J
      ((extChartAt I' y).symm ∘ v) z := by
  set φ := extChartAt I' y
  have hz : v z ∈ φ.target := hvt.self_of_nhds
  have hsymm := (mdifferentiableWithinAt_extChartAt_symm hz).hasMFDerivWithinAt
  have hcomp := (hsymm.comp z (hasMFDerivAt_iff_hasFDerivAt.2 hv.hasFDerivAt).hasMFDerivWithinAt
    (s := v ⁻¹' Set.range I') subset_rfl).hasMFDerivAt
      (hvt.mono fun _ hw ↦ extChartAt_target_subset_range y hw)
  -- In the chart, the derivative of `v` intertwines multiplication by `i` with `J_y`.
  have hlin := ((fderiv ℝ v z : ℂ →ₗ[ℝ] E').forall_apply_I_mul_eq_iff
    (A := (J.inChart y (v z) : E' →ₗ[ℝ] E')) (J.inChart_inChart y hz)).2 hCR
  refine isPseudoholomorphicAt_of_hasMFDerivAt hcomp fun (w : ℂ) ↦ ?_
  have hstd : (AlmostComplexStructure.ofComplexModule ℂ).constSmooth z w = Complex.I * w := by
    rw [AlmostComplexStructure.constSmooth_apply, AlmostComplexStructure.ofComplexModule_apply,
      smul_eq_mul]
  have hw : fderiv ℝ v z (Complex.I * w) = J.inChart y (v z) (fderiv ℝ v z w) := hlin w
  -- The goal is about the composite `D ∘L fderiv ℝ v z`, for `D` the derivative of `φ.symm`. Its
  -- type mentions the tangent spaces of `ℂ` and `E'`, which are `ℂ` and `E'` only after unfolding
  -- `TangentSpace`, so `rw` with `ContinuousLinearMap.comp_apply` fails. The `calc` block states
  -- the goal with the composite applied, which is the same by definition.
  calc mfderivWithin 𝓘(ℝ, E') I' φ.symm (Set.range I') (v z)
        (fderiv ℝ v z ((AlmostComplexStructure.ofComplexModule ℂ).constSmooth z w))
    _ = mfderivWithin 𝓘(ℝ, E') I' φ.symm (Set.range I') (v z)
        (J.inChart y (v z) (fderiv ℝ v z w)) := by rw [hstd, hw]
    _ = J (φ.symm (v z)) (mfderivWithin 𝓘(ℝ, E') I' φ.symm (Set.range I') (v z)
        (fderiv ℝ v z w)) := J.mfderivWithin_extChartAt_symm_inChart_apply y hz _

/-- **A coordinate solution of the Cauchy–Riemann equation is pseudoholomorphic.** Let
`v : ℂ → E'` be differentiable at `z`, with `v z` in the target of the extended chart at `y`. If
`v` solves the Cauchy–Riemann equation `∂ₛv + J_y(v) ∂ₜv = 0` at `z` for the structure `J_y`
read in that chart (`TauCeti.SmoothAlmostComplexStructure.inChart`), then the map
`(extChartAt I' y).symm ∘ v` into `M'` is pseudoholomorphic at `z` for multiplication by `i` on
`ℂ`. This is the converse direction of
`TauCeti.IsPseudoholomorphicAt.cauchyRiemannOperator_writtenInExtChartAt_eq_zero_of_mem`, for
maps out of the plane. -/
theorem isPseudoholomorphicAt_extChartAt_symm_comp [I'.Boundaryless]
    (J : SmoothAlmostComplexStructure I' M') (y : M') {v : ℂ → E'} {z : ℂ}
    (hv : DifferentiableAt ℝ v z) (hz : v z ∈ (extChartAt I' y).target)
    (hCR : fderiv ℝ v z 1 + J.inChart y (v z) (fderiv ℝ v z Complex.I) = 0) :
    IsPseudoholomorphicAt (AlmostComplexStructure.ofComplexModule ℂ).constSmooth J
      ((extChartAt I' y).symm ∘ v) z :=
  isPseudoholomorphicAt_extChartAt_symm_comp_of_eventually_mem J y hv
    (hv.continuousAt.eventually_mem ((isOpen_extChartAt_target y).mem_nhds hz)) hCR

/-- **Naturality of the linearization under a pseudoholomorphic map, in charts.** Let `u` be `C²`
at `x` and pseudoholomorphic near `x`, with coordinate expression `Ψ` in the charts at `x` and
`u x`. If `w` takes the point `c` to the chart image of `x` and solves the Cauchy–Riemann equation
at `c` for the structure read in the chart at `x`, then the linearization of `Ψ ∘ w` at `c` in the
direction `z ↦ dΨ (w z) (ξ z)`, for the structure read in the chart at `u x`, is `dΨ (w c)`
composed with the linearization of `w` at `c` in the direction `ξ`. -/
theorem cauchyRiemannLinearization_writtenInExtChartAt_comp_of_cauchyRiemannOperator_eq_zero
    [I'.Boundaryless] (hu : ContMDiffAt I I' 2 u x)
    (huj : ∀ᶠ y in 𝓝 x, IsPseudoholomorphicAt j J u y) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (j₀ : F →L[ℝ] F) {w ξ : F → E} {c : F} (hwc : w c = extChartAt I x x)
    (hw : DifferentiableAt ℝ w c) (hξ : DifferentiableAt ℝ ξ c)
    (hhol : cauchyRiemannOperator j₀ (j.inChart x) w c = 0) :
    cauchyRiemannLinearization j₀ (J.inChart (u x)) (writtenInExtChartAt I I' x u ∘ w)
        (fun z ↦ fderiv ℝ (writtenInExtChartAt I I' x u) (w z) (ξ z)) c =
      (fderiv ℝ (writtenInExtChartAt I I' x u) (w c)).comp
        (cauchyRiemannLinearization j₀ (j.inChart x) w ξ c) := by
  set Ψ := writtenInExtChartAt I I' x u
  have hΨ : ContDiffAt ℝ 2 Ψ (w c) := by
    rw [hwc]
    exact hu.contDiffAt_writtenInExtChartAt
  -- `dΨ` intertwines the structures read in the charts at `x` and `u x`.
  have hjJ : ∀ᶠ y in 𝓝 (w c), (fderiv ℝ Ψ y).comp (j.inChart x y) =
      (J.inChart (u x) (Ψ y)).comp (fderiv ℝ Ψ y) := by
    rw [hwc]
    filter_upwards [eventually_cauchyRiemannOperator_writtenInExtChartAt_eq_zero huj] with y hy
    exact ContinuousLinearMap.ext fun v ↦ fderiv_apply_eq_of_cauchyRiemannOperator_eq_zero hy v
  have hj : DifferentiableAt ℝ (j.inChart x) (w c) := by
    rw [hwc]
    exact ((j.contDiffOn_inChart x).contDiffAt
      (extChartAt_target_mem_nhds x)).differentiableAt (by simp)
  have hJ : DifferentiableAt ℝ (J.inChart (u x)) (Ψ (w c)) := by
    have hΨc : Ψ (extChartAt I x x) = extChartAt I' (u x) (u x) :=
      writtenInExtChartAt_apply_extChartAt (mem_extChartAt_source x)
    rw [hwc, hΨc]
    exact ((J.contDiffOn_inChart (u x)).contDiffAt
      (extChartAt_target_mem_nhds (u x))).differentiableAt (by simp)
  exact cauchyRiemannLinearization_comp_of_cauchyRiemannOperator_eq_zero j₀ (j.inChart x)
    (J.inChart (u x)) w ξ Ψ c hw hξ hΨ hj hJ hjJ hhol

end Chart

/-! ### Naturality -/

section Naturality

variable [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} [TopologicalSpace M''] [ChartedSpace H'' M'']
  [IsManifold I'' ∞ M'']
variable [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [TopologicalSpace H₀]
  {I₀ : ModelWithCorners ℝ E₀ H₀} [TopologicalSpace M₀] [ChartedSpace H₀ M₀] [IsManifold I₀ ∞ M₀]
variable {j₀ : SmoothAlmostComplexStructure I₀ M₀} {j : SmoothAlmostComplexStructure I M}
  {J : SmoothAlmostComplexStructure I' M'} {K : SmoothAlmostComplexStructure I'' M''}

/-- Postcomposing with a map that intertwines the target almost complex structures postcomposes
the Cauchy–Riemann section with its derivative: `∂bar_K (ψ ∘ u) = dψ ∘ ∂bar_J u`. -/
theorem cauchyRiemannSection_comp_of_isPseudoholomorphicAt_left {ψ : M' → M''} {u : M → M'} {x : M}
    (hψ : IsPseudoholomorphicAt J K ψ (u x)) (hu : MDifferentiableAt I I' u x) :
    cauchyRiemannSection j K (ψ ∘ u) x =
      (mfderiv I' I'' ψ (u x)).comp (cauchyRiemannSection j J u x) := by
  ext v
  simp only [cauchyRiemannSection_apply, mfderiv_comp x hψ.mdifferentiableAt hu,
    ContinuousLinearMap.comp_apply, map_smul, map_add, Function.comp_apply]
  rw [hψ.mfderiv_apply_commute]

/-- Precomposing with a map that intertwines the source almost complex structures, such as a
biholomorphism of Riemann surfaces or a holomorphic chart, precomposes the Cauchy–Riemann
section with its derivative: `∂bar_J (u ∘ φ) = ∂bar_J u ∘ dφ`. -/
theorem cauchyRiemannSection_comp_of_isPseudoholomorphicAt_right {u : M → M'} {φ : M₀ → M} {x : M₀}
    (hu : MDifferentiableAt I I' u (φ x)) (hφ : IsPseudoholomorphicAt j₀ j φ x) :
    cauchyRiemannSection j₀ J (u ∘ φ) x =
      (cauchyRiemannSection j J u (φ x)).comp (mfderiv I₀ I φ x) := by
  ext v
  simp only [cauchyRiemannSection_apply, mfderiv_comp x hu hφ.mdifferentiableAt,
    ContinuousLinearMap.comp_apply, Function.comp_apply]
  rw [hφ.mfderiv_apply_commute]

end Naturality

/-! ### Complex vector spaces -/

section ComplexVectorSpace

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W]

/-- For a map `g` between complex normed spaces, with multiplication by `i` as the almost complex
structure on both, the Cauchy–Riemann section is the conjugate Wirtinger derivative
`v ↦ (dg v + i dg (i v)) / 2`. -/
theorem cauchyRiemannSection_ofComplexManifold_apply (g : V → W) (x : V)
    (v : TangentSpace 𝓘(ℝ, V) x) :
    cauchyRiemannSection (SmoothAlmostComplexStructure.ofComplexManifold V V)
        (SmoothAlmostComplexStructure.ofComplexManifold W W) g x v =
      conjWirtingerDeriv g x v := by
  rw [cauchyRiemannSection_apply, conjWirtingerDeriv_eq_complexAntilinearPart, mfderiv_eq_fderiv]
  simp only [SmoothAlmostComplexStructure.toEndomorphism_ofComplexManifold]
  exact (ContinuousLinearMap.complexAntilinearPart_apply (fderiv ℝ g x) v).symm

end ComplexVectorSpace

/-! ### The energy identity -/

namespace SmoothTwoForm

variable {form : SmoothTwoForm I' M'} {J : SmoothAlmostComplexStructure I' M'}

/-- **The energy identity.** For a two-form invariant under `J`, the energy density of the
derivative of a curve `u` from the standard complex line is twice its symplectic area density
plus twice the energy density of its Cauchy–Riemann section:
`e(du) = 2 ω(∂s u, ∂t u) + 2 e(∂bar_J u)`. -/
theorem Invariant.stdComplexLineEnergyDensity_mfderiv_eq (hinv : form.Invariant J)
    (u : ℝ × ℝ → M') (z : ℝ × ℝ) :
    form.stdComplexLineEnergyDensity J (u z)
        (mfderiv (modelWithCornersSelf ℝ (ℝ × ℝ)) I' u z).toLinearMap =
      2 * SmoothBundleForm.eval₂ form (u z)
          (mfderiv (modelWithCornersSelf ℝ (ℝ × ℝ)) I' u z stdComplexLineReal)
          (mfderiv (modelWithCornersSelf ℝ (ℝ × ℝ)) I' u z stdComplexLineImag) +
        2 * form.stdComplexLineEnergyDensity J (u z)
          (cauchyRiemannSection (SmoothAlmostComplexStructure.product ℝ) J u z).toLinearMap := by
  rw [toLinearMap_cauchyRiemannSection,
    SmoothAlmostComplexStructure.product_almostComplexStructureAt]
  exact hinv.stdComplexLineEnergyDensity_eq_two_mul_twoForm_add (u z) _

end SmoothTwoForm

end TauCeti
