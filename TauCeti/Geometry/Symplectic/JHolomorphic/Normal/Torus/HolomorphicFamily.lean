/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Label
import Mathlib.Analysis.Complex.Conformal
import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Trivial.Pullback
import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.NormalCoordinate

/-!
# The normal operator of a torus in a holomorphic family of curves

Let `C` be a pseudoholomorphic torus with a normal frame in an almost complex four-manifold `X`
(`TauCeti.NormallyFramedTorus`), parametrized by `ℂ ⧸ Λ`. In the frame, its normal operator is
`∂bar + ν + μ conj` for functions `ν` and `μ` on `ℂ ⧸ Λ`. The antilinear coefficient `μ` is not
zero in general, since `J` need not be integrable.

Suppose that the lift `ℂ → X` of the parametrization is the member at `s = 0` of a **holomorphic
family of curves**: a pseudoholomorphic map `F (z, s)`, defined on a neighbourhood of `ℂ × {0}` in
`ℂ × ℂ`, which is an immersion along `ℂ × {0}`. For example, `F` can be the universal covering of a
neighbourhood of `C` on which `J` is integrable. Then
(`TauCeti.NormallyFramedTorus.exists_quasiPeriodic_frame_of_holomorphic_family`):

* the normal operator is complex linear: `μ = 0`;
* the normal component `a` of `∂F/∂s` at `s = 0` is a nowhere vanishing solution of
  `∂bar a + ν a = 0` on `ℂ`;
* `a` inherits the symmetries of the family: if `F (z + γ, s) = F (z, c s)`, then
  `a (z + γ) = c a(z)`.

For the proof, let `N` be a normal coordinate of `C`, a complex function near `C` which vanishes on
`C` and whose derivative there reads the normal class of a vector in the frame
(`TauCeti.NormallyFramedTorus.exists_normalCoordinate`). Then `G = N ∘ F` satisfies the normal
equation `∂bar_z G + ν G + μ conj G = o(G)` near `s = 0`. Its derivative in `s` at `s = 0`, in the
direction `w`, is `a w`, and solves `∂bar (a w) + ν a w + μ conj (a w) = 0`. Comparing `w = 1` with
`w = i` gives `μ = 0`.

## Main results

* `TauCeti.NormallyFramedTorus.exists_quasiPeriodic_frame_of_holomorphic_family`

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  **44** (1996), 818–893 (the normal operator of a pseudoholomorphic torus).
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS (2012),
  Section 3.1 (the linearized Cauchy–Riemann operator of a curve).
-/

public section

noncomputable section

open Asymptotics Bundle Set Module Complex ComplexConjugate Filter Topology
open scoped Manifold ContDiff

namespace TauCeti

open SmoothAlmostComplexStructure

/-- The equation of the normal operator from its first order expansion: calculus of a function `G`
of two complex variables that vanishes on `w = 0`. -/
private theorem conjWirtingerDeriv_fderiv_inr_add_add_eq_zero {G : ℂ × ℂ → ℂ} {z s ν μ : ℂ}
    (hG : ContDiffAt ℝ ∞ G (z, 0)) (hG₀ : G (z, 0) = 0)
    (ho : (fun p : ℂ × ℂ ↦ conjWirtingerDeriv G p (1, 0) + (ν * G p + μ * conj (G p)))
      =o[𝓝 (z, 0)] G) :
    conjWirtingerDeriv (fun w ↦ fderiv ℝ G (w, 0) (0, s)) z 1 +
      ν * fderiv ℝ G (z, 0) (0, s) + μ * conj (fderiv ℝ G (z, 0) (0, s)) = 0 := by
  have hGd : HasFDerivAt G (fderiv ℝ G (z, 0)) (z, 0) :=
    (hG.differentiableAt (by simp)).hasFDerivAt
  -- The expression is `o(p - (z, 0))` and vanishes at `(z, 0)`, so its derivative there is zero.
  set k : ℂ × ℂ → ℂ := fun p ↦ conjWirtingerDeriv G p (1, 0) + (ν * G p + μ * conj (G p))
  have hk₀ : k (z, 0) = 0 := by
    have h := (ho.def one_pos).self_of_nhds
    rwa [hG₀, norm_zero, mul_zero, norm_le_zero_iff] at h
  have hk : HasFDerivAt k (0 : ℂ × ℂ →L[ℝ] ℂ) (z, 0) := by
    rw [hasFDerivAt_iff_isLittleO]
    refine (ho.trans_isBigO (?_ : G =O[𝓝 (z, 0)] fun p ↦ p - (z, 0))).congr_left fun p ↦ ?_
    · simpa [hG₀] using hGd.isBigO_sub
    · simp [hk₀]
  have hD : HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) (z, 0)) (z, 0) :=
    ((hG.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero).hasFDerivAt
  have hsymm := hG.isSymmSndFDerivAt (by simp)
  have hDv (v : ℂ × ℂ) := hD.clm_apply (hasFDerivAt_const v (z, (0 : ℂ)))
  have hk' := ((((hDv (1, 0)).add ((hDv (I, 0)).const_smul I)).const_smul (2 : ℂ)⁻¹).add
    ((hGd.const_mul ν).add
      ((conjCLE.toContinuousLinearMap.hasFDerivAt.comp _ hGd).const_mul μ)))
  have hkk := (hk.unique (hk'.congr_of_eventuallyEq (.of_forall fun p ↦ by
    simp [k, conjWirtingerDeriv_apply, mul_add])))
  have hline : HasFDerivAt (fun w ↦ fderiv ℝ G (w, 0) (0, s)) _ z :=
    (hDv (0, s)).comp (f := fun w : ℂ ↦ (w, (0 : ℂ))) z
      ((hasFDerivAt_id (𝕜 := ℝ) z).prodMk (hasFDerivAt_const (0 : ℂ) z))
  have h := DFunLike.congr_fun hkk (0, s)
  rw [conjWirtingerDeriv_apply, hline.fderiv]
  simp only [zero_apply, ContinuousLinearMap.comp_zero, zero_add, smul_add, add_apply, smul_apply,
    ContinuousLinearMap.flip_apply, hsymm (0, s), smul_eq_mul, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousAlgEquiv.coeCLE_apply, conjCAE_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, mul_one] at h ⊢
  linear_combination -h

/-- When the derivative of `G` in the second variable is moreover complex linear and nonzero, the
antilinear coefficient vanishes: the equation holds for `s = 1` and for `s = I`. -/
private theorem eq_zero_of_isLittleO_of_fderiv_inr {G : ℂ × ℂ → ℂ} {ν μ : ℂ → ℂ}
    (hG : ∀ z, ContDiffAt ℝ ∞ G (z, 0)) (hG₀ : ∀ z, G (z, 0) = 0)
    (ho : ∀ z, (fun p : ℂ × ℂ ↦ conjWirtingerDeriv G p (1, 0) + (ν z * G p + μ z * conj (G p)))
      =o[𝓝 (z, 0)] G)
    (hc : ∀ z c, fderiv ℝ G (z, 0) (0, c) = c * fderiv ℝ G (z, 0) (0, 1))
    (h₀ : ∀ z, fderiv ℝ G (z, 0) (0, 1) ≠ 0) (z : ℂ) : μ z = 0 := by
  set a : ℂ → ℂ := fun w ↦ fderiv ℝ G (w, 0) (0, 1)
  have h₁ : conjWirtingerDeriv a z 1 + ν z * a z + μ z * conj (a z) = 0 :=
    conjWirtingerDeriv_fderiv_inr_add_add_eq_zero (hG z) (hG₀ z) (ho z)
  have h₂ := conjWirtingerDeriv_fderiv_inr_add_add_eq_zero (s := I) (hG z) (hG₀ z) (ho z)
  have ha : (fun w ↦ fderiv ℝ G (w, 0) (0, I)) = fun w ↦ I * a w :=
    funext fun w ↦ hc w I
  rw [ha, conjWirtingerDeriv_const_mul, hc z I, map_mul, conj_I,
    smul_apply, smul_eq_mul] at h₂
  have h₃ : μ z * conj (a z) = 0 := by
    linear_combination (1 / 2 : ℂ) * h₁ + (I / 2) * h₂ +
      (-(1 / 2 : ℂ) * conjWirtingerDeriv a z 1 - (1 / 2 : ℂ) * ν z * a z +
        (1 / 2 : ℂ) * μ z * conj (a z)) * I_sq
  exact (mul_eq_zero.1 h₃).resolve_right (by simpa using h₀ z)

/-- An identity `G (z + γ, s) = G (z, c s)` multiplies the derivative in `s` at `0` by `c`. -/
private theorem fderiv_inr_add_eq_mul {G : ℂ × ℂ → ℂ} {γ c : ℂ}
    (hG : ∀ z, DifferentiableAt ℝ G (z, 0))
    (hl : ∀ z c, fderiv ℝ G (z, 0) (0, c) = c * fderiv ℝ G (z, 0) (0, 1))
    (hc : ∀ z s, G (z + γ, s) = G (z, c * s)) (z : ℂ) :
    fderiv ℝ G (z + γ, 0) (0, 1) = c * fderiv ℝ G (z, 0) (0, 1) := by
  have hline (w b : ℂ) : HasFDerivAt (fun s ↦ G (w, b * s))
      ((fderiv ℝ G (w, 0)).comp ((0 : ℂ →L[ℝ] ℂ).prod (ContinuousLinearMap.mul ℝ ℂ b))) 0 := by
    have h : HasFDerivAt G (fderiv ℝ G (w, 0)) (w, b * 0) := by
      rw [mul_zero]
      exact (hG w).hasFDerivAt
    exact h.comp (0 : ℂ) ((hasFDerivAt_const w (0 : ℂ)).prodMk
      (ContinuousLinearMap.mul ℝ ℂ b).hasFDerivAt)
  have h := (hline (z + γ) 1).unique ((hline z c).congr_of_eventuallyEq (.of_forall fun s ↦ by
    simp only [one_mul, hc]))
  have h' := DFunLike.congr_fun h 1
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, zero_apply,
    ContinuousLinearMap.mul_apply', mul_one] at h'
  exact h'.trans (hl z c)

variable {W H' X : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ W H'}
  [TopologicalSpace X] [ChartedSpace H' X] [IsManifold I' ∞ X]
  {J : SmoothAlmostComplexStructure I' X}

omit [FiniteDimensional ℝ W] in
/-- A pseudoholomorphic map of two complex variables is complex linear in the second one. -/
private theorem mfderiv_apply_inr_I_mul {F : ℂ × ℂ → X} {p : ℂ × ℂ}
    (hF : IsPseudoholomorphicAt (ofComplexManifold (ℂ × ℂ) (ℂ × ℂ)) J F p) (s : ℂ) :
    mfderiv 𝓘(ℝ, ℂ × ℂ) I' F p ((0, I * s) : ℂ × ℂ) =
      J (F p) (mfderiv 𝓘(ℝ, ℂ × ℂ) I' F p ((0, s) : ℂ × ℂ)) := by
  refine Eq.trans ?_ (hF.mfderiv_apply_commute ((0, s) : ℂ × ℂ))
  refine congrArg (fun v : ℂ × ℂ ↦ mfderiv 𝓘(ℝ, ℂ × ℂ) I' F p v) ?_
  refine Eq.trans ?_ (ofComplexManifold_apply (E := ℂ × ℂ) (M := ℂ × ℂ) p (0, s)).symm
  simp

/-- The complex line `ℂ` is the model fibre of the normal line of a curve. -/
local instance instFactFinrankComplexHolomorphicFamily : Fact (finrank ℝ ℂ = 2 * finrank ℂ ℂ) :=
  ⟨by simp⟩

namespace NormallyFramedTorus

variable {hW : finrank ℝ W = 4} {T : NormallyFramedTorus J hW} {F : ℂ × ℂ → X} {O : Set (ℂ × ℂ)}

/-- Along the torus the derivative of a function that reads the normal class in the framing is
complex linear, and it vanishes only on tangent vectors of the torus. The base point `p` is free, so
that the statement applies to tangent vectors at the points `F (z, 0)`. -/
private theorem mvfderiv_apply_of_normalClass_eq {N : X → ℂ} {x : ℂ ⧸ T.lattice}
    (hNc : ∀ v : TangentSpace I' (T.toSmoothEmbedding x),
      T.toSmoothEmbedding.isImmersion.normalClass x (by simp) v =
        T.normalFraming x (mvfderiv I' N (T.toSmoothEmbedding x) v)) {p : X}
    (hp : p = T.toSmoothEmbedding x) (v : TangentSpace I' p) :
    mvfderiv I' N p (J p v) = I * mvfderiv I' N p v ∧
      (mvfderiv I' N p v = 0 →
        ∃ u : ℂ, (mfderiv 𝓘(ℝ, ℂ) I' T.toSmoothEmbedding x u : W) = v) := by
  subst hp
  refine ⟨mvfderiv_J_apply_of_normalClass_eq hNc v, fun h ↦ ?_⟩
  have h' := hNc v
  rw [h, map_zero, Manifold.IsImmersion.normalClass_eq_zero_iff,
    Manifold.IsImmersion.mem_tangentRange_iff] at h'
  exact h'

/-- The derivative of the family along its zero slice is the derivative of the torus. -/
private theorem mfderiv_apply_inl (hO : IsOpen O) (hO₀ : ∀ z, (z, 0) ∈ O)
    (hF : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) I' ∞ F O) (hFT : ∀ z : ℂ, F (z, 0) = T.toSmoothEmbedding z)
    (z u : ℂ) : (mfderiv 𝓘(ℝ, ℂ × ℂ) I' F (z, 0) (u, 0) : W) =
      mfderiv 𝓘(ℝ, ℂ) I' T.toSmoothEmbedding (z : ℂ ⧸ T.lattice) u := by
  have h₁ := (((hF.contMDiffAt (hO.mem_nhds (hO₀ z))).mdifferentiableAt
    (by simp)).hasMFDerivAt).comp z
      ((hasFDerivAt_id (𝕜 := ℝ) z).prodMk (hasFDerivAt_const (0 : ℂ) z)).hasMFDerivAt
  have h₂ := ((T.toSmoothEmbedding.contMDiff.mdifferentiableAt
    (by simp)).hasMFDerivAt).comp z (T.lattice.hasMFDerivAt_quotientMk z)
  have h := hasMFDerivAt_unique h₁ (h₂.congr_of_eventuallyEq (.of_forall hFT))
  -- `TangentSpace I' y` is by definition `W` for every `y`, so both sides of `h` are maps
  -- `ℂ →L[ℝ] W`, and the `tangentSpaceCast` between the fibres at `T [z]` and `F (z, 0)` is the
  -- identity. At `u` the composites unfold to `dF (u, 0)` and to `dT u`, since the derivative of
  -- the quotient map is `id`. The different fibres block rewriting with `comp_apply`.
  exact congrArg (fun A : ℂ →L[ℝ] W ↦ A u) h

/-- The velocity of the curves of the family in the direction `1` tends to that of the torus. -/
private theorem tendsto_mfderiv_apply_inl_one (hO : IsOpen O) (hO₀ : ∀ z, (z, 0) ∈ O)
    (hF : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) I' ∞ F O) (hFT : ∀ z : ℂ, F (z, 0) = T.toSmoothEmbedding z)
    (z : ℂ) :
    Tendsto (fun p : ℂ × ℂ ↦
        (⟨F p, mfderiv 𝓘(ℝ, ℂ × ℂ) I' F p ((1, 0) : ℂ × ℂ)⟩ : TangentBundle I' X)) (𝓝 (z, 0))
      (𝓝 ⟨T.toSmoothEmbedding z,
        mfderiv 𝓘(ℝ, ℂ) I' T.toSmoothEmbedding (z : ℂ ⧸ T.lattice) (1 : ℂ)⟩) := by
  have h₁ : Continuous fun p : ℂ × ℂ ↦
      (⟨p, ((1, 0) : ℂ × ℂ)⟩ : TangentBundle 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ)) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ × ℂ)).symm.continuous.comp
      (continuous_id.prodMk continuous_const)
  have h₂ : ContinuousAt (tangentMap 𝓘(ℝ, ℂ × ℂ) I' F) ⟨(z, 0), ((1, 0) : ℂ × ℂ)⟩ :=
    (hF.contMDiffAt (hO.mem_nhds (hO₀ z))).continuousAt_tangentMap (by simp)
  -- The fibres over `F (z, 0)` and `T [z]` are both `W` by definition, so the equality in `W` of
  -- `mfderiv_apply_inl` is the heterogeneous equality of the two tangent vectors.
  have h₃ : tangentMap 𝓘(ℝ, ℂ × ℂ) I' F ⟨(z, 0), ((1, 0) : ℂ × ℂ)⟩ =
      ⟨T.toSmoothEmbedding z,
        mfderiv 𝓘(ℝ, ℂ) I' T.toSmoothEmbedding (z : ℂ ⧸ T.lattice) (1 : ℂ)⟩ :=
    TotalSpace.ext (hFT z) (heq_of_eq (mfderiv_apply_inl hO hO₀ hF hFT z 1))
  rw [← h₃]
  exact ContinuousAt.comp (f := fun p : ℂ × ℂ ↦
    (⟨p, ((1, 0) : ℂ × ℂ)⟩ : TangentBundle 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ))) h₂ h₁.continuousAt

variable [I'.Boundaryless] [RiemannianBundle (fun y : X ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' ∞ W (fun y : X ↦ TangentSpace I' y)]
  [T2Space X] [SecondCountableTopology X]

/-- **The normal operator of a torus in a holomorphic family.** Let `T` be a framed torus in an
almost complex four-manifold, and let `F` be a smooth pseudoholomorphic map from an open
neighbourhood `O` of `ℂ × {0}` in `ℂ × ℂ` with `F (z, 0) = T [z]`, whose differential is injective
along `ℂ × {0}`. Then the normal operator `∂bar + ν + μ conj` of `T` has `μ = 0`, and
`∂bar a + ν a = 0` has a smooth nowhere vanishing solution `a` on `ℂ` such that every symmetry
`F (z + γ, s) = F (z, c s)` of the family gives `a (z + γ) = c a(z)`. -/
theorem exists_quasiPeriodic_frame_of_holomorphic_family (T : NormallyFramedTorus J hW)
    (hO : IsOpen O) (hO₀ : ∀ z, (z, 0) ∈ O) (hF : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) I' ∞ F O)
    (hFJ : ∀ p ∈ O, IsPseudoholomorphicAt (ofComplexManifold (ℂ × ℂ) (ℂ × ℂ)) J F p)
    (hFi : ∀ z, Function.Injective (mfderiv 𝓘(ℝ, ℂ × ℂ) I' F (z, 0)))
    (hFT : ∀ z : ℂ, F (z, 0) = T.toSmoothEmbedding z) :
    (∀ x, torusConjCoeff T.normalOperator x = 0) ∧
      ∃ a : ℂ → ℂ, ContDiff ℝ ∞ a ∧ (∀ z, a z ≠ 0) ∧
        (∀ z, conjWirtingerDeriv a z 1 + torusLinearCoeff T.normalOperator z * a z = 0) ∧
        ∀ γ c : ℂ, (∀ z s, F (z + γ, s) = F (z, c * s)) → ∀ z, a (z + γ) = c * a z := by
  obtain ⟨U, N, hU, hN, hTU, -, hN₀, hNc, ho⟩ := T.exists_normalCoordinate
  have hFU (z : ℂ) : F (z, 0) ∈ U := hTU ⟨z, (hFT z).symm⟩
  have hFs (z : ℂ) := hF.contMDiffAt (hO.mem_nhds (hO₀ z))
  have hNd {p : X} (hp : p ∈ U) : MDifferentiableAt I' 𝓘(ℝ, ℂ) N p :=
    (hN.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
  -- The normal coordinate of the family, a function of two complex variables.
  set G : ℂ × ℂ → ℂ := N ∘ F with hGdef
  have hG (z : ℂ) : ContDiffAt ℝ ∞ G (z, 0) := contMDiffAt_iff_contDiffAt.1 <|
    (hN.contMDiffAt (hU.mem_nhds (hFU z))).comp _ (hFs z)
  have hG₀ (z : ℂ) : G (z, 0) = 0 := hN₀ _ ⟨z, (hFT z).symm⟩
  have hdG (z : ℂ) (v : ℂ × ℂ) : fderiv ℝ G (z, 0) v =
      mvfderiv I' N (F (z, 0)) (mfderiv 𝓘(ℝ, ℂ × ℂ) I' F (z, 0) v) := by
    refine Eq.trans ?_ (mvfderiv_comp_apply _ (hNd (hFU z))
      ((hFs z).mdifferentiableAt (by simp)) _)
    exact (mvfderiv_eq_fderiv_apply _ _ _).symm
  -- The curves of the family solve the equation of the normal operator to first order.
  have hoG (z : ℂ) : (fun p : ℂ × ℂ ↦ conjWirtingerDeriv G p (1, 0) +
      (torusLinearCoeff T.normalOperator z * G p + torusConjCoeff T.normalOperator z * conj (G p)))
        =o[𝓝 (z, 0)] G := by
    refine ((ho z).comp_tendsto (tendsto_mfderiv_apply_inl_one hO hO₀ hF hFT z)).congr' ?_ .rfl
    filter_upwards [(hFs z).continuousAt.eventually (hU.mem_nhds (hFU z)), hO.mem_nhds (hO₀ z)]
      with p hp hpO
    simp only [Function.comp_apply, hGdef]
    rw [← dbarFunction_ofComplexManifold_self_apply, dbarFunction_comp_of_isPseudoholomorphicAt
      (hFJ p hpO) (hNd hp)]
    exact congrArg (· + _) (ContinuousLinearMap.comp_apply _ _ _).symm
  have hI (z s : ℂ) : fderiv ℝ G (z, 0) (0, I * s) = I * fderiv ℝ G (z, 0) (0, s) := by
    rw [hdG, hdG, ← (mvfderiv_apply_of_normalClass_eq (hNc z) (hFT z) _).1]
    exact congrArg (mvfderiv I' N (F (z, 0))) (mfderiv_apply_inr_I_mul (hFJ _ (hO₀ z)) s)
  -- So the derivative of `G` in `s` is complex linear.
  have hl (z c : ℂ) : fderiv ℝ G (z, 0) (0, c) = c * fderiv ℝ G (z, 0) (0, 1) := by
    simpa using real_linearMap_map_smul_complex
      (ℓ := (fderiv ℝ G (z, 0)).toLinearMap ∘ₗ LinearMap.inr ℝ ℂ ℂ) (by simpa using hI z 1) c 1
  -- A tangent vector of the torus is not the image of the vertical vector `(0, 1)`.
  have h₀ (z : ℂ) : fderiv ℝ G (z, 0) (0, 1) ≠ 0 := fun h ↦ by
    obtain ⟨u, hu⟩ := (mvfderiv_apply_of_normalClass_eq (hNc z) (hFT z) _).2
      ((hdG z (0, 1)).symm.trans h)
    simpa using congrArg Prod.snd (hFi z ((mfderiv_apply_inl hO hO₀ hF hFT z u).trans hu))
  have hμ := eq_zero_of_isLittleO_of_fderiv_inr hG hG₀ hoG hl h₀
  refine ⟨fun x ↦ ?_, fun z ↦ fderiv ℝ G (z, 0) (0, 1), contDiff_iff_contDiffAt.2 fun z ↦ ?_, h₀,
    fun z ↦ ?_, fun γ c hc ↦ fderiv_inr_add_eq_mul (fun z ↦ (hG z).differentiableAt (by simp)) hl
      fun z s ↦ congrArg N (hc z s)⟩
  · obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact hμ z
  · exact (((hG z).fderiv_right (m := ∞) (by simp)).comp z
      (contDiffAt_id.prodMk contDiffAt_const)).clm_apply contDiffAt_const
  · simpa [hμ z] using
      conjWirtingerDeriv_fderiv_inr_add_add_eq_zero (s := 1) (hG z) (hG₀ z) (hoG z)

end NormallyFramedTorus

end TauCeti
