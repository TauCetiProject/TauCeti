/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Label
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Tube
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Trivialization
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.PontryaginThom.TubeCoord
import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Trivial.Chart
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# The normal coordinate of a framed pseudoholomorphic torus

Let `T` be an embedded pseudoholomorphic torus `f : ℂ ⧸ Λ → X` in an almost complex four-manifold
`(X, J)` with a framed normal line, and let `∂bar + ν + μ conj` be its normal operator. The torus
has a tube `τ : (ℂ ⧸ Λ) × ℂ → X` with the given normal framing, and the fibre coordinate
`N (τ (x, s)) = s` of the tube is a smooth function, defined near the torus, whose zero set is the
torus.

We show that `N` linearizes the pseudoholomorphic curve equation near `T` in the following sense.
On tangent vectors `v` of `X` near `df_x (1)`,
`(dN (v) + I dN (J v)) / 2 = -(ν(x) N + μ(x) conj N) + o(N)`,
and along the torus `dN` is the normal class read in the given framing.
Thus for `J`-holomorphic maps `w` that converge to `f` with their first derivatives, the functions
`N ∘ w` solve the equation of the normal operator up to `o(N ∘ w)`.

The proof is a first-order Taylor expansion, in charts, of the left-hand side at the torus. It
vanishes along the torus, because `dN` is complex linear there. Its derivative along the fibre
direction `ξ` of the tube is `-(I / 2) dN (L ξ)`, where `L` is the linearized Cauchy–Riemann
operator; the sign appears because `dN (ξ)` is constant along the torus. This is minus the normal
operator, which is `(1/2) J_N [L ξ]` for any lift `ξ` of the normal section.

## Main results

* `TauCeti.NormallyFramedTorus.exists_normalCoordinate`: the normal coordinate and its equation.
* `TauCeti.NormallyFramedTorus.mvfderiv_J_apply_of_normalClass_eq`: a function whose derivative
  along the torus reads the normal class in the framing is complex linear there.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  **44** (1996), 818–893.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Section 3.1 (the linearized operator).
-/

public section

noncomputable section

open Asymptotics Bundle Set Module Complex ComplexConjugate Filter Topology
open scoped Manifold ContDiff

namespace TauCeti

open SmoothAlmostComplexStructure

variable {W H' X : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ W H'}
  [TopologicalSpace X] [ChartedSpace H' X] [IsManifold I' ∞ X]

variable [FiniteDimensional ℝ W]

/-- The complex line `ℂ` is the model fibre of the normal line of a curve. -/
local instance instFactFinrankComplexTorusNormalCoordinate : Fact (finrank ℝ ℂ = 2 * finrank ℂ ℂ) :=
  ⟨by simp⟩

namespace NormallyFramedTorus

variable {J : SmoothAlmostComplexStructure I' X} {hW : finrank ℝ W = 4}
  {T : NormallyFramedTorus J hW}

variable {τ : (ℂ ⧸ T.lattice) × ℂ → X}

/-- Along the torus, the derivative of the fibre coordinate is the normal class read in the normal
framing. -/
private theorem normalClass_eq_normalFraming (hτ : IsLocalDiffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) I' ∞ τ)
    (hτ₀ : ∀ x, τ (x, 0) = T.toSmoothEmbedding x)
    (hτN : ∀ x (c : ℂ), T.toSmoothEmbedding.isImmersion.normalClass x (by simp)
      (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) I' τ (x, 0) (0, c)) = T.normalFraming x c)
    (hinj : Function.Injective τ) (x : ℂ ⧸ T.lattice)
    (v : TangentSpace I' (T.toSmoothEmbedding x)) :
    T.toSmoothEmbedding.isImmersion.normalClass x (by simp) v =
      T.normalFraming x (mvfderiv I' (tubeCoord τ) (T.toSmoothEmbedding x) v) := by
  have hd := (hτ (x, 0)).mdifferentiableAt (by simp)
  -- The tangent spaces at `τ (x, 0)` and at `f x` both unfold to `W`, and `hτ₀ x` identifies the
  -- two points, so `v` is also a tangent vector at `τ (x, 0)`.
  obtain ⟨⟨a, b⟩, hab⟩ := (hτ.isInvertible_mfderiv (by simp) (x, 0)).surjective
    (show TangentSpace I' (τ (x, 0)) from v)
  have hb : mvfderiv I' (tubeCoord τ) (T.toSmoothEmbedding x) v = b := by
    refine (apply_eq_of_tangentSpaceCast (fun p ↦ mvfderiv I' (tubeCoord τ) p) (hτ₀ x)
      (v₁ := v) (v₂ := v) rfl).symm.trans ?_
    rw [← hab]
    exact mvfderiv_tubeCoord_mfderiv_apply (hτ (x, 0)) hinj (by simp) (a, b)
  -- `v = df a + dτ (0, b)`, and `df a` has zero normal class. As above, `dτ (0, b)` is a tangent
  -- vector at `τ (x, 0)`, read at `f x`.
  have hv : v = mfderiv 𝓘(ℝ, ℂ) I' T.toSmoothEmbedding x a +
      (show TangentSpace I' (T.toSmoothEmbedding x) from
        mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) I' τ (x, 0) (0, b)) := by
    rw [← hd.mfderiv_apply_inl_eq_of_eventuallyEq (.of_forall hτ₀) a]
    refine hab.symm.trans (Eq.trans ?_ (map_add _ _ _))
    have h0 : ((a, b) : ℂ × ℂ) = (a, 0) + (0, b) := by simp
    exact congrArg (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) I' τ (x, 0)) h0
  rw [hb, ← hτN]
  conv_lhs => rw [hv]
  rw [map_add]
  exact (congrArg (· + _) (Manifold.IsImmersion.normalClass_mfderiv _ x _ _)).trans (zero_add _)

/-- **A function reading the normal class has complex-linear derivative along the torus.** If the
derivative of `N : X → ℂ` at a point `f x` of the torus reads the normal class of a tangent vector
in the framing of `T`, then it is complex linear: `dN (J v) = I dN (v)`. -/
theorem mvfderiv_J_apply_of_normalClass_eq {N : X → ℂ} {x : ℂ ⧸ T.lattice}
    (hNc : ∀ v : TangentSpace I' (T.toSmoothEmbedding x),
      T.toSmoothEmbedding.isImmersion.normalClass x (by simp) v =
        T.normalFraming x (mvfderiv I' N (T.toSmoothEmbedding x) v))
    (v : TangentSpace I' (T.toSmoothEmbedding x)) :
    mvfderiv I' N (T.toSmoothEmbedding x) (J (T.toSmoothEmbedding x) v) =
      I * mvfderiv I' N (T.toSmoothEmbedding x) v := by
  refine (T.normalFraming x).injective ?_
  rw [normalFraming_I_mul, ← hNc, ← hNc, SmoothEmbedding.normalComplexStructureAt_normalClass]

variable [I'.Boundaryless] [RiemannianBundle (fun y : X ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' ∞ W (fun y : X ↦ TangentSpace I' y)]

/-- The normal operator on a constant `c` is `ν c + μ conj c`. -/
private theorem normalOperator_const_apply_one_eq_add (x : ℂ ⧸ T.lattice) (c : ℂ) :
    T.normalOperator (fun _ ↦ c) x (1 : ℂ) =
      torusLinearCoeff T.normalOperator x * c + torusConjCoeff T.normalOperator x * conj c := by
  have : IsContMDiffRiemannianBundle I' 1 W (fun y : X ↦ TangentSpace I' y) :=
    .of_le (n := ∞) (by simp)
  rw [T.isRealCauchyRiemannOperator_normalOperator.apply_eq_torusCauchyRiemannOperator
    mdifferentiableAt_const]
  exact torusCauchyRiemannOperator_const_apply_one c x

/-- The normal operator on a constant `c`, computed from any lift `ξ` of the section `c e` to a
vector field along the torus. -/
private theorem normalOperator_const_apply_one
    (hτ : IsLocalDiffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) I' ∞ τ)
    (hτ₀ : ∀ x, τ (x, 0) = T.toSmoothEmbedding x)
    (hτN : ∀ x (c : ℂ), T.toSmoothEmbedding.isImmersion.normalClass x (by simp)
      (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) I' τ (x, 0) (0, c)) = T.normalFraming x c)
    (hinj : Function.Injective τ) (x : ℂ ⧸ T.lattice) (c : ℂ) {ξ : ℂ → W}
    (hξ : DifferentiableAt ℝ ξ (extChartAt 𝓘(ℝ, ℂ) x x))
    (hlift : ∀ᶠ z in 𝓝 (extChartAt 𝓘(ℝ, ℂ) x x),
      T.toSmoothEmbedding.isImmersion.normalClass ((extChartAt 𝓘(ℝ, ℂ) x).symm z) (by simp)
        ((trivializationAt W (TangentSpace I') (T.toSmoothEmbedding x)).symm
          (T.toSmoothEmbedding ((extChartAt 𝓘(ℝ, ℂ) x).symm z)) (ξ z)) =
        T.normalFraming ((extChartAt 𝓘(ℝ, ℂ) x).symm z) c) :
    T.normalOperator (fun _ ↦ c) x (1 : ℂ) =
      2⁻¹ * (I * mvfderiv I' (tubeCoord τ) (T.toSmoothEmbedding x) (cauchyRiemannLinearization
        ((ofComplexManifold ℂ (ℂ ⧸ T.lattice)).inChart x (extChartAt 𝓘(ℝ, ℂ) x x))
        (J.inChart (T.toSmoothEmbedding x)) (writtenInExtChartAt 𝓘(ℝ, ℂ) I' x T.toSmoothEmbedding)
        ξ (extChartAt 𝓘(ℝ, ℂ) x x) 1)) := by
  have : IsContMDiffRiemannianBundle I' 1 W (fun y : X ↦ TangentSpace I' y) :=
    .of_le (n := ∞) (by simp)
  let := T.toSmoothEmbedding.normalSpaceFiberBundle (n := ∞) (P := ℂ) (by simp) (by simp [hW])
  let := T.toSmoothEmbedding.normalSpaceVectorBundle (n := ∞) (P := ℂ) (by simp) (by simp [hW])
  let JN := T.toSmoothEmbedding.normalComplexStructure (P := ℂ) (by simp) J (by simp [hW])
    T.mapsTo_tangentRange
  have h1 := SmoothEmbedding.fiberEquiv_normalCauchyRiemannOperator_apply (f := T.toSmoothEmbedding)
    (hn := by simp) (j := ofComplexManifold ℂ (ℂ ⧸ T.lattice)) (P := ℂ) (by simp [hW])
    T.mapsTo_tangentRange (fun y ↦ c • T.frame y) x (1 : ℂ)
  have hsm : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (fun y ↦ TotalSpace.mk' ℂ
      (E := fun x ↦ T.toSmoothEmbedding.isImmersion.NormalSpace x (by simp)) y
        (JN.fiberEquiv y (c • T.frame y))) x := by
    simp only [JN, ← normalFraming_apply]
    exact (T.contMDiff_normalFraming c).mdifferentiable (by simp) x
  rw [← SmoothEmbedding.normalClass_cauchyRiemannLinearization_eq_of_lift (P := ℂ) (by simp)
    (by simp [hW]) (.of_forall fun y ↦ T.isPseudoholomorphic.isPseudoholomorphicAt y) hsm hξ
    (by simpa only [normalFraming_apply] using hlift) (1 : ℂ)] at h1
  refine (T.normalFraming x).injective ?_
  rw [normalFraming_apply, normalOperator_def]
  refine (congrArg (JN.fiberEquiv x)
    (apply_smul_eq_lineFrameOperator_smul _ _ _ _ _ _).symm).trans (h1.trans ?_)
  have h2 := normalClass_eq_normalFraming hτ hτ₀ hτN hinj x (cauchyRiemannLinearization
    ((ofComplexManifold ℂ (ℂ ⧸ T.lattice)).inChart x (extChartAt 𝓘(ℝ, ℂ) x x))
    (J.inChart (T.toSmoothEmbedding x)) (writtenInExtChartAt 𝓘(ℝ, ℂ) I' x T.toSmoothEmbedding)
    ξ (extChartAt 𝓘(ℝ, ℂ) x x) 1)
  refine (congrArg (fun q ↦ (2⁻¹ : ℝ) • T.toSmoothEmbedding.normalComplexStructureAt (by simp) J x
    (T.mapsTo_tangentRange x) q) h2).trans ?_
  rw [← normalFraming_I_mul, ← map_smul]
  congr 1
  simp

omit [IsManifold I' ∞ X] [FiniteDimensional ℝ W] [I'.Boundaryless]
  [RiemannianBundle (fun y : X ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' ∞ W (fun y : X ↦ TangentSpace I' y)] in
variable (τ) in
/-- The tube `τ` read in the chart of `ℂ ⧸ Λ` at `x` and the chart of `X` at `τ (x, 0)`. -/
private def chartTube {Λ : AddSubgroup ℂ} [DiscreteTopology Λ] (τ : (ℂ ⧸ Λ) × ℂ → X) (q : X)
    (x : ℂ ⧸ Λ) (p : ℂ × ℂ) : W :=
  extChartAt I' q (τ ((extChartAt 𝓘(ℝ, ℂ) x).symm p.1, p.2))

omit [I'.Boundaryless] [RiemannianBundle (fun y : X ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' ∞ W (fun y : X ↦ TangentSpace I' y)] in
/-- The tube is smooth in charts. -/
private theorem contDiffAt_chartTube (hτ : IsLocalDiffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) I' ∞ τ)
    (hτ₀ : ∀ x, τ (x, 0) = T.toSmoothEmbedding x) (x : ℂ ⧸ T.lattice) :
    ContDiffAt ℝ ∞ (chartTube (I' := I') τ (T.toSmoothEmbedding x) x)
      (extChartAt 𝓘(ℝ, ℂ) x x, 0) := by
  unfold chartTube
  simpa only [hτ₀, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
    PartialEquiv.refl_coe, id_eq] using
    (hτ (x, 0)).contMDiffAt.contDiffAt_extChartAt_comp_prod_extChartAt_symm

omit [I'.Boundaryless] [RiemannianBundle (fun y : X ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' ∞ W (fun y : X ↦ TangentSpace I' y)] in
/-- Near `x`, the torus stays in the chart of `X` at `f x`. -/
private theorem eventually_mem_chart_source (x : ℂ ⧸ T.lattice) :
    ∀ᶠ w in 𝓝 (extChartAt 𝓘(ℝ, ℂ) x x), T.toSmoothEmbedding ((extChartAt 𝓘(ℝ, ℂ) x).symm w) ∈
      (extChartAt I' (T.toSmoothEmbedding x)).source := by
  refine (T.toSmoothEmbedding.contMDiff.continuous.continuousAt.comp
    (continuousAt_extChartAt_symm x)).eventually_mem ?_
  rw [Function.comp_apply, extChartAt_to_inv]
  exact extChartAt_source_mem_nhds _

omit [RiemannianBundle (fun y : X ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' ∞ W (fun y : X ↦ TangentSpace I' y)] in
/-- The fibre coordinate is `C²` in the chart at a point of the torus. -/
private theorem contDiffAt_chart (hτ : IsLocalDiffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) I' ∞ τ)
    (hτ₀ : ∀ x, τ (x, 0) = T.toSmoothEmbedding x)
    (hinj : Function.Injective τ) (x : ℂ ⧸ T.lattice) :
    ContDiffAt ℝ 2 (tubeCoord τ ∘ (extChartAt I' (T.toSmoothEmbedding x)).symm)
      (extChartAt I' (T.toSmoothEmbedding x) (T.toSmoothEmbedding x)) :=
  (hτ₀ x ▸ contMDiffAt_tubeCoord (hτ (x, 0)) hinj).contDiffAt_comp_extChartAt_symm.of_le (by simp)

omit [I'.Boundaryless] [RiemannianBundle (fun y : X ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' ∞ W (fun y : X ↦ TangentSpace I' y)] in
/-- The fibre derivative of the tube is a vector field along the torus, in the chart, that lifts
the constant multiple `c e` of the frame. -/
private theorem eventually_normalClass_fderiv_chartTube
    (hτ : IsLocalDiffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) I' ∞ τ)
    (hτ₀ : ∀ x, τ (x, 0) = T.toSmoothEmbedding x)
    (hτN : ∀ x (c : ℂ), T.toSmoothEmbedding.isImmersion.normalClass x (by simp)
      (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) I' τ (x, 0) (0, c)) = T.normalFraming x c)
    (x : ℂ ⧸ T.lattice) (c : ℂ) :
    ∀ᶠ z in 𝓝 (extChartAt 𝓘(ℝ, ℂ) x x),
      T.toSmoothEmbedding.isImmersion.normalClass ((extChartAt 𝓘(ℝ, ℂ) x).symm z) (by simp)
        ((trivializationAt W (TangentSpace I') (T.toSmoothEmbedding x)).symm
          (T.toSmoothEmbedding ((extChartAt 𝓘(ℝ, ℂ) x).symm z))
          (fderiv ℝ (chartTube (I' := I') τ (T.toSmoothEmbedding x) x) (z, 0) (0, c))) =
        T.normalFraming ((extChartAt 𝓘(ℝ, ℂ) x).symm z) c := by
  have hd := ((Continuous.prodMk_left (0 : ℂ)).tendsto (extChartAt 𝓘(ℝ, ℂ) x x)).eventually
    ((((contDiffAt_chartTube hτ hτ₀ x).of_le (m := 2) (by simp)).eventually (by simp)).mono
      fun _ h ↦ h.differentiableAt (by simp))
  filter_upwards [eventually_mem_chart_source x, hd] with z hz hd
  set y := (extChartAt 𝓘(ℝ, ℂ) x).symm z
  set q := T.toSmoothEmbedding x
  have hy : τ (y, 0) ∈ (extChartAt I' q).source := by rwa [hτ₀]
  have hτy := (hτ (y, 0)).mdifferentiableAt (by simp)
  have hslice : ContinuousAt (fun s ↦ τ (y, s)) 0 :=
    hτy.continuousAt.comp (Continuous.prodMk_right y).continuousAt
  have hcomp : chartTube (I' := I') τ q x ∘ (fun s ↦ (z, s)) = extChartAt I' q ∘ fun s ↦ τ (y, s) :=
    funext fun _ ↦ by simp only [Function.comp_apply, chartTube, y]
  have h1 : fderiv ℝ (chartTube (I' := I') τ q x) (z, 0) (0, c) =
      fderiv ℝ (extChartAt I' q ∘ fun s ↦ τ (y, s)) 0 c := by
    rw [← hcomp, (hd.hasFDerivAt.comp (0 : ℂ) (hasFDerivAt_prodMk_right z 0)).fderiv,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
  have h2 := hslice.symmL_fderiv_extChartAt_comp_apply hy c
  rw [← h1, Trivialization.symmL_apply _
    (TangentBundle.mem_trivializationAt_baseSet_of_mem_extChartAt_source hy)] at h2
  have h3 := h2.trans (hτy.mfderiv_apply_inr_eq_of_eventuallyEq
    (g := fun s ↦ τ (y, s)) (.of_forall fun _ ↦ rfl) c).symm
  rw [← hτN y c, ← h3]
  -- The two sides are read at the equal points `f y` and `τ (y, 0)`.
  exact congrArg _ (apply_eq_of_tangentSpaceCast (I := I')
    (fun p w ↦ (trivializationAt W (TangentSpace I') q).symm p w) (hτ₀ y) rfl).symm

/-- The derivative of `dbarFunctionInChart`, in the chart, in the direction normal to the torus is
minus the normal operator on constants. -/
private theorem fderiv_dbarFunctionInChart_chartTube
    (hτ : IsLocalDiffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) I' ∞ τ)
    (hτ₀ : ∀ x, τ (x, 0) = T.toSmoothEmbedding x)
    (hτN : ∀ x (c : ℂ), T.toSmoothEmbedding.isImmersion.normalClass x (by simp)
      (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) I' τ (x, 0) (0, c)) = T.normalFraming x c)
    (hinj : Function.Injective τ) (x : ℂ ⧸ T.lattice) (c : ℂ) :
    fderiv ℝ (dbarFunctionInChart (tubeCoord τ ∘ (extChartAt I' (T.toSmoothEmbedding x)).symm)
        (J.inChart (T.toSmoothEmbedding x)))
      (extChartAt I' (T.toSmoothEmbedding x) (T.toSmoothEmbedding x),
        fderiv ℝ (writtenInExtChartAt 𝓘(ℝ, ℂ) I' x T.toSmoothEmbedding) (extChartAt 𝓘(ℝ, ℂ) x x) 1)
      (fderiv ℝ (chartTube (I' := I') τ (T.toSmoothEmbedding x) x)
        (extChartAt 𝓘(ℝ, ℂ) x x, 0) (0, c), 0) =
      -(torusLinearCoeff T.normalOperator x * c + torusConjCoeff T.normalOperator x * conj c) := by
  set q := T.toSmoothEmbedding x with hq
  set c₀ := extChartAt 𝓘(ℝ, ℂ) x x with hc₀
  set u := writtenInExtChartAt 𝓘(ℝ, ℂ) I' x T.toSmoothEmbedding with hu
  set Θ := chartTube (I' := I') τ q x
  have hu₀ : u c₀ = extChartAt I' q q := by simp [hu, hc₀, writtenInExtChartAt, hq]
  rw [← hu₀]
  have hNc := contDiffAt_chart hτ hτ₀ hinj x
  have hw := eventually_normalClass_fderiv_chartTube hτ hτ₀ hτN x c
  have hξ : DifferentiableAt ℝ (fun w ↦ fderiv ℝ Θ (w, 0) (0, c)) c₀ :=
    ((((contDiffAt_chartTube hτ hτ₀ x).fderiv_right (m := 1)
      (by norm_num)).differentiableAt one_ne_zero).comp c₀
      (differentiableAt_id.prodMk (differentiableAt_const _))).clm_apply
        (differentiableAt_const _)
  have hNξ : ∀ᶠ w in 𝓝 c₀, fderiv ℝ (tubeCoord τ ∘ (extChartAt I' q).symm) (u w)
      (fderiv ℝ Θ (w, 0) (0, c)) = c := by
    filter_upwards [eventually_mem_chart_source x, hw] with w hw h
    have huw : u w = extChartAt I' q (T.toSmoothEmbedding ((extChartAt 𝓘(ℝ, ℂ) x).symm w)) := by
      simp only [hu, writtenInExtChartAt, Function.comp_apply, hq]
    rw [huw, fderiv_comp_extChartAt_symm_apply q hw]
    exact (T.normalFraming _).injective
      ((normalClass_eq_normalFraming hτ hτ₀ hτN hinj _ _).symm.trans h)
  have hNJ (η : W) :
      fderiv ℝ (tubeCoord τ ∘ (extChartAt I' q).symm) (u c₀) (J.inChart q (u c₀) η) =
      I * fderiv ℝ (tubeCoord τ ∘ (extChartAt I' q).symm) (u c₀) η := by
    have hqs := mem_extChartAt_source (I := I') q
    rw [hu₀, fderiv_comp_extChartAt_symm_apply q hqs, fderiv_comp_extChartAt_symm_apply q hqs,
      J.inChart_extChartAt_apply q hqs, Trivialization.symm_proj_apply _ ⟨q, _⟩
        (TangentBundle.mem_trivializationAt_baseSet_of_mem_extChartAt_source hqs)]
    exact mvfderiv_J_apply_of_normalClass_eq
      (normalClass_eq_normalFraming hτ hτ₀ hτN hinj x) _
  have huc : ContDiffAt ℝ 2 u c₀ :=
    ((T.toSmoothEmbedding.contMDiff x).of_le (by simp)).contDiffAt_writtenInExtChartAt
  have hj : (ofComplexManifold ℂ (ℂ ⧸ T.lattice)).inChart x c₀ 1 = I := by
    rw [inChart_ofComplexManifold (mem_extChartAt_target x)]
    simp
  have h1 := fderiv_dbarFunctionInChart_eq_cauchyRiemannLinearization (u := u) (hu₀ ▸ hNc)
    ((J.contDiffAt_inChart (x := q) (hu₀ ▸ mem_extChartAt_target q)).differentiableAt (by simp))
    (huc.differentiableAt (by simp)) hξ hNξ hNJ hj
    (eventually_cauchyRiemannOperator_writtenInExtChartAt_eq_zero
      (.of_forall T.isPseudoholomorphic.isPseudoholomorphicAt)).self_of_nhds
  have h2 := normalOperator_const_apply_one hτ hτ₀ hτN hinj x c hξ hw
  rw [h1, smul_eq_mul, Complex.real_smul, ofReal_inv, ofReal_ofNat,
    ← normalOperator_const_apply_one_eq_add, h2, mvfderiv_eq_fderiv_comp_extChartAt_symm, hu₀]
  -- Up to the abbreviations `q`, `c₀` and `u`, both sides apply the same linear map to the same
  -- vector: on the right as a map on `TangentSpace I' q`, which unfolds to `W`, on the left as a
  -- map on `W`.
  rfl

omit [RiemannianBundle (fun y : X ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' ∞ W (fun y : X ↦ TangentSpace I' y)] in
/-- The tube in charts has a continuous local inverse, whose second component is the normal
coordinate. -/
private theorem exists_chartTube_rightInverse
    (hτ : IsLocalDiffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) I' ∞ τ)
    (hτ₀ : ∀ x, τ (x, 0) = T.toSmoothEmbedding x) (hinj : Function.Injective τ)
    (x : ℂ ⧸ T.lattice) :
    ∃ σ : W → ℂ × ℂ,
      ContinuousAt σ (extChartAt I' (T.toSmoothEmbedding x) (T.toSmoothEmbedding x)) ∧
      σ (extChartAt I' (T.toSmoothEmbedding x) (T.toSmoothEmbedding x)) =
        (extChartAt 𝓘(ℝ, ℂ) x x, 0) ∧
      (∀ᶠ y in 𝓝 (extChartAt I' (T.toSmoothEmbedding x) (T.toSmoothEmbedding x)),
        chartTube (I' := I') τ (T.toSmoothEmbedding x) x (σ y) = y) ∧
      ∀ᶠ p in 𝓝 (T.toSmoothEmbedding x),
        (σ (extChartAt I' (T.toSmoothEmbedding x) p)).2 = tubeCoord τ p := by
  set q := T.toSmoothEmbedding x
  have hx : τ (x, 0) = q := hτ₀ x
  let r := (hτ (x, 0)).localInverse
  have hr : ContMDiffAt I' (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ r q := hx ▸ (hτ (x, 0)).contMDiffAt_localInverse
  have hr₀ : r q = (x, 0) := hx ▸ (hτ (x, 0)).localInverse_eventuallyEq_left.self_of_nhds
  have hτr : ∀ᶠ p in 𝓝 q, τ (r p) = p := hx ▸ (hτ (x, 0)).localInverse_eventuallyEq_right
  let σ : W → ℂ × ℂ := fun y ↦ (extChartAt 𝓘(ℝ, ℂ) x (r ((extChartAt I' q).symm y)).1,
    (r ((extChartAt I' q).symm y)).2)
  have hsymm : ContinuousAt (extChartAt I' q).symm (extChartAt I' q q) :=
    continuousAt_extChartAt_symm q
  have hrs : ContinuousAt (fun y ↦ r ((extChartAt I' q).symm y)) (extChartAt I' q q) :=
    ContinuousAt.comp_of_eq hr.continuousAt hsymm (extChartAt_to_inv q)
  have hr₁ : r ((extChartAt I' q).symm (extChartAt I' q q)) = (x, 0) := by
    rw [extChartAt_to_inv, hr₀]
  have hσ₀ : σ (extChartAt I' q q) = (extChartAt 𝓘(ℝ, ℂ) x x, 0) := by simp only [σ, hr₁]
  have hσ : ContinuousAt σ (extChartAt I' q q) :=
    (ContinuousAt.comp_of_eq (continuousAt_extChartAt x) (continuousAt_fst.comp hrs)
      (congrArg Prod.fst hr₁)).prodMk (continuousAt_snd.comp hrs)
  have hΘσ : ∀ᶠ y in 𝓝 (extChartAt I' q q), chartTube (I' := I') τ q x (σ y) = y := by
    have h1 : ∀ᶠ y in 𝓝 (extChartAt I' q q),
        (r ((extChartAt I' q).symm y)).1 ∈ (extChartAt 𝓘(ℝ, ℂ) x).source :=
      (continuousAt_fst.comp hrs).eventually_mem
        (by simp only [Function.comp_apply, hr₁]; exact extChartAt_source_mem_nhds x)
    filter_upwards [h1, extChartAt_target_mem_nhds q,
      hsymm.eventually (by rwa [extChartAt_to_inv])] with y h1 h2 h3
    simp only [chartTube, σ]
    rw [(extChartAt 𝓘(ℝ, ℂ) x).left_inv h1, h3, (extChartAt I' q).right_inv h2]
  refine ⟨σ, hσ, hσ₀, hΘσ, ?_⟩
  filter_upwards [extChartAt_source_mem_nhds (I := I') q, hτr] with p h1 h2
  simp only [σ]
  rw [(extChartAt I' q).left_inv h1]
  exact (tubeCoord_apply hinj _ _).symm.trans (congrArg (tubeCoord τ) h2)

/-- In the chart, the function `dbarFunctionInChart` of the fibre coordinate is `-(ν s + μ conj s)`
up to `o(s)`, where `s` is the fibre coordinate, read by a right inverse `σ` of the tube. -/
private theorem isLittleO_dbarFunctionInChart_chart
    (hτ : IsLocalDiffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) I' ∞ τ)
    (hτ₀ : ∀ x, τ (x, 0) = T.toSmoothEmbedding x)
    (hτN : ∀ x (c : ℂ), T.toSmoothEmbedding.isImmersion.normalClass x (by simp)
      (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) I' τ (x, 0) (0, c)) = T.normalFraming x c)
    (hinj : Function.Injective τ) (x : ℂ ⧸ T.lattice) {σ : W → ℂ × ℂ}
    (hσ : ContinuousAt σ (extChartAt I' (T.toSmoothEmbedding x) (T.toSmoothEmbedding x)))
    (hσ₀ : σ (extChartAt I' (T.toSmoothEmbedding x) (T.toSmoothEmbedding x)) =
      (extChartAt 𝓘(ℝ, ℂ) x x, 0))
    (hΘσ : ∀ᶠ y in 𝓝 (extChartAt I' (T.toSmoothEmbedding x) (T.toSmoothEmbedding x)),
      chartTube (I' := I') τ (T.toSmoothEmbedding x) x (σ y) = y) :
    (fun p : W × W ↦
      dbarFunctionInChart (tubeCoord τ ∘ (extChartAt I' (T.toSmoothEmbedding x)).symm)
        (J.inChart (T.toSmoothEmbedding x)) p +
      (torusLinearCoeff T.normalOperator x * (σ p.1).2 +
        torusConjCoeff T.normalOperator x * conj (σ p.1).2))
      =o[𝓝 (extChartAt I' (T.toSmoothEmbedding x) (T.toSmoothEmbedding x),
        fderiv ℝ (writtenInExtChartAt 𝓘(ℝ, ℂ) I' x T.toSmoothEmbedding) (extChartAt 𝓘(ℝ, ℂ) x x) 1)]
      fun p ↦ (σ p.1).2 := by
  set q := T.toSmoothEmbedding x
  set c₀ := extChartAt 𝓘(ℝ, ℂ) x x
  set η₀ := fderiv ℝ (writtenInExtChartAt 𝓘(ℝ, ℂ) I' x T.toSmoothEmbedding) c₀ 1
  set Θ := chartTube (I' := I') τ q x
  have hΘ₀ : Θ (c₀, 0) = extChartAt I' q q := hσ₀ ▸ hΘσ.self_of_nhds
  -- `dbarFunctionInChart` in the coordinates `((z, η), s)`, where `(z, s)` are the coordinates of
  -- the tube.
  have hF := ((contDiffAt_dbarFunctionInChart (η₀ := η₀) (contDiffAt_chart hτ hτ₀ hinj x)
    ((J.contDiffAt_inChart (x := q) (mem_extChartAt_target q)).of_le
      (by simp))).hasStrictFDerivAt_fderiv one_ne_zero)
  have hΘ := (contDiffAt_chartTube hτ hτ₀ x).hasStrictFDerivAt_fderiv (by simp)
  have hπ := (hasStrictFDerivAt_fst (𝕜 := ℝ) (p := ((c₀, η₀), (0 : ℂ))))
  have hg := HasStrictFDerivAt.comp ((c₀, η₀), (0 : ℂ))
    (f := fun p : (ℂ × W) × ℂ ↦ (Θ (p.1.1, p.2), p.1.2)) (hΘ₀.symm ▸ hF)
    ((HasStrictFDerivAt.comp ((c₀, η₀), (0 : ℂ)) (f := fun p : (ℂ × W) × ℂ ↦ (p.1.1, p.2)) hΘ
      (hπ.fst.prodMk hasStrictFDerivAt_snd)).prodMk hπ.snd)
  have h0 : ∀ᶠ p : ℂ × W in 𝓝 (c₀, η₀), dbarFunctionInChart (tubeCoord τ ∘ (extChartAt I' q).symm)
      (J.inChart q) (Θ (p.1, 0), p.2) = 0 := by
    filter_upwards [continuousAt_fst.eventually (eventually_mem_chart_source x)] with p hp
    simp only [Θ, chartTube, hτ₀]
    rw [J.dbarFunctionInChart_extChartAt_eq_dbarFunction hp,
      (J.dbarFunction_eq_zero_iff (tubeCoord τ) _).2
        (mvfderiv_J_apply_of_normalClass_eq
          (normalClass_eq_normalFraming hτ hτ₀ hτN hinj _)), zero_apply]
  have hσ' : Tendsto (fun p : W × W ↦ σ p.1) (𝓝 (extChartAt I' q q, η₀)) (𝓝 (c₀, 0)) :=
    hσ₀ ▸ hσ.tendsto.comp continuousAt_fst
  refine ((hg.isLittleO_sub_apply_inr h0).comp_tendsto
    ((hσ'.fst_nhds.prodMk_nhds continuousAt_snd).prodMk_nhds hσ'.snd_nhds)).congr' ?_ .rfl
  filter_upwards [continuousAt_fst.eventually hΘσ] with p hp
  have hd := fderiv_dbarFunctionInChart_chartTube hτ hτ₀ hτN hinj x (σ p.1).2
  rw [← sub_neg_eq_add, ← hd]
  simp only [Function.comp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Prod.fst_zero, Prod.snd_zero,
    Prod.mk.eta, hp, hΘ₀]
  simp only [q, c₀, η₀]

/-- **The normal coordinate and the normal operator.** Near the tangent vectors of the torus, the
`∂bar`-derivative of the fibre coordinate `N` of the tube is `-(ν N + μ conj N)` up to `o(N)`. -/
private theorem isLittleO_of_tube (hτ : IsLocalDiffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) I' ∞ τ)
    (hτ₀ : ∀ x, τ (x, 0) = T.toSmoothEmbedding x)
    (hτN : ∀ x (c : ℂ), T.toSmoothEmbedding.isImmersion.normalClass x (by simp)
      (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) I' τ (x, 0) (0, c)) = T.normalFraming x c)
    (hinj : Function.Injective τ) (x : ℂ ⧸ T.lattice) :
    (fun v : TangentBundle I' X ↦
      J.dbarFunction (tubeCoord τ) v.proj v.snd +
        (torusLinearCoeff T.normalOperator x * tubeCoord τ v.proj +
          torusConjCoeff T.normalOperator x * conj (tubeCoord τ v.proj)))
      =o[𝓝 ⟨T.toSmoothEmbedding x, mfderiv 𝓘(ℝ, ℂ) I' T.toSmoothEmbedding x (1 : ℂ)⟩]
        fun v ↦ tubeCoord τ v.proj := by
  set q := T.toSmoothEmbedding x
  set c₀ := extChartAt 𝓘(ℝ, ℂ) x x
  set η₀ := fderiv ℝ (writtenInExtChartAt 𝓘(ℝ, ℂ) I' x T.toSmoothEmbedding) c₀ 1 with hη₀
  obtain ⟨σ, hσ, hσ₀, hΘσ, hσN⟩ := exists_chartTube_rightInverse hτ hτ₀ hinj x
  have hproj : Tendsto (TotalSpace.proj : TangentBundle I' X → X)
      (𝓝 ⟨q, mfderiv 𝓘(ℝ, ℂ) I' T.toSmoothEmbedding x (1 : ℂ)⟩) (𝓝 q) :=
    (FiberBundle.continuous_proj W (TangentSpace I')).tendsto _
  have hG : Tendsto (fun v : TangentBundle I' X ↦
      (extChartAt I' q v.proj, (trivializationAt W (TangentSpace I') q v).2))
      (𝓝 ⟨q, mfderiv 𝓘(ℝ, ℂ) I' T.toSmoothEmbedding x (1 : ℂ)⟩)
      (𝓝 (extChartAt I' q q, η₀)) := by
    have hη : (trivializationAt W (TangentSpace I') q
        ⟨q, mfderiv 𝓘(ℝ, ℂ) I' T.toSmoothEmbedding x (1 : ℂ)⟩).2 = η₀ := by
      rw [← Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _
          (mem_baseSet_trivializationAt W (TangentSpace I') q),
        TangentBundle.continuousLinearMapAt_trivializationAt (mem_chart_source H' q),
        mfderiv_extChartAt_self, hη₀, ((T.toSmoothEmbedding.contMDiff x).mdifferentiableAt
          (by simp)).fderiv_writtenInExtChartAt]
      -- `mfderiv_extChartAt_self` is the identity of `TangentSpace I' q`, which unfolds to `W`,
      -- so it fixes the vector of `W` on the right.
      exact ContinuousLinearMap.id_apply (M₁ := TangentSpace I' q) _
    rw [← hη]
    refine ((continuousAt_extChartAt q).tendsto.comp hproj).prodMk_nhds
      (((trivializationAt W (TangentSpace I') q).continuousAt ?_).snd.tendsto)
    rw [Trivialization.mem_source]
    exact mem_baseSet_trivializationAt W (TangentSpace I') q
  have main := (isLittleO_dbarFunctionInChart_chart hτ hτ₀ hτN hinj x hσ hσ₀ hΘσ).comp_tendsto hG
  refine main.congr' ?_ (hproj.eventually hσN)
  filter_upwards [hproj.eventually (extChartAt_source_mem_nhds (I := I') q),
    hproj.eventually hσN] with v h1 h2
  simp only [Function.comp_apply]
  rw [J.dbarFunctionInChart_extChartAt_eq_dbarFunction h1, h2,
    Trivialization.symm_proj_apply _ v
      (TangentBundle.mem_trivializationAt_baseSet_of_mem_extChartAt_source h1)]

/-- **The normal coordinate of a framed torus.** A framed pseudoholomorphic torus `T` in a second
countable Hausdorff manifold without boundary has a neighbourhood `U` and a smooth function
`N : U → ℂ` that vanishes exactly on the torus, such that near the tangent vectors `d f_x (1)`
`∂bar N (v) = (dN (v) + I dN (J v)) / 2 = -(ν(x) N + μ(x) conj N) + o(N)`,
where `∂bar + ν + μ conj` is the normal operator of `T`. For a `J`-holomorphic map `w`, the
left-hand side at `v = dw (1)` is the `∂bar`-derivative of `N ∘ w`, so `N ∘ w` satisfies the
equation of the kernel of the normal operator up to an error `o(N ∘ w)` as `w` tends to `T`.
Along the torus, `dN` reads the normal class of a tangent vector in the framing of `T`. -/
theorem exists_normalCoordinate [T2Space X] [SecondCountableTopology X]
    (T : NormallyFramedTorus J hW) :
    ∃ (U : Set X) (N : X → ℂ), IsOpen U ∧ ContMDiffOn I' 𝓘(ℝ, ℂ) ∞ N U ∧
      range T.toSmoothEmbedding ⊆ U ∧
      (∀ p ∈ U, N p = 0 → p ∈ range T.toSmoothEmbedding) ∧
      (∀ p ∈ range T.toSmoothEmbedding, N p = 0) ∧
      (∀ (x : ℂ ⧸ T.lattice) (v : TangentSpace I' (T.toSmoothEmbedding x)),
        T.toSmoothEmbedding.isImmersion.normalClass x (by simp) v =
          T.normalFraming x (mvfderiv I' N (T.toSmoothEmbedding x) v)) ∧
      ∀ x : ℂ ⧸ T.lattice, (fun v : TangentBundle I' X ↦
        J.dbarFunction N v.proj v.snd +
          (torusLinearCoeff T.normalOperator x * N v.proj +
            torusConjCoeff T.normalOperator x * conj (N v.proj)))
        =o[𝓝 ⟨T.toSmoothEmbedding x, mfderiv 𝓘(ℝ, ℂ) I' T.toSmoothEmbedding x (1 : ℂ)⟩]
          fun v ↦ N v.proj := by
  obtain ⟨τ, h, hτ, hτN⟩ := T.exists_isFramedTube
  refine ⟨range τ, tubeCoord τ, h.isOpenEmbedding.isOpen_range,
    contMDiffOn_tubeCoord hτ h.isOpenEmbedding.injective, h.range_subset_range,
    fun p hp ↦ (h.tubeCoord_eq_zero_iff hp).1,
    fun p hp ↦ (h.tubeCoord_eq_zero_iff (h.range_subset_range hp)).2 hp,
    normalClass_eq_normalFraming hτ h.apply_zero hτN h.isOpenEmbedding.injective,
    isLittleO_of_tube hτ h.apply_zero hτN h.isOpenEmbedding.injective⟩

end NormallyFramedTorus

end TauCeti
