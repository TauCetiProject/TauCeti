/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.FirstJet.Connector
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Pullback
import TauCeti.Topology.FiberBundle.Separation

/-!
# The connector as covariant differentiation along the projection

Let `∇` be a covariant derivative on a vector bundle `V → M` of finite rank, with projection `π`.
The tautological section `w ↦ w` of `V` is a section along `π`, and covariant differentiation
along `π` (`CovariantDerivative.alongMap`) turns it, at each point `w` of the total space, into a
linear map `T_w V → V_(π w)`. This map is the connector `K` of `∇`
(`IsCovariantDerivativeOn.connector`): both are the covariant derivative on derivatives of
sections and the identity on vertical vectors, and these two properties characterize the connector
(`IsCovariantDerivativeOn.eq_connector_iff`).

Through this identity the regularity of covariant differentiation along maps
(`CovariantDerivative.contMDiffAt_alongMap_apply_of_contMDiffAt`) gives the regularity of the
connector of a `C^n` connection: it sends vector fields on the total space `C^n` at a point to
sections of `V` along `π` `C^n` there, and it is a `C^n` section of `Hom(T V, π^* V)` over the
total space.

## Main results

* `CovariantDerivative.alongMap_proj_snd_eq_connector`: the connector is covariant differentiation
  of the tautological section along the projection.
* `CovariantDerivative.contMDiffAt_connector_apply`: the connector of a `C^n` connection applied
  to a `C^n` vector field is `C^n`.
* `CovariantDerivative.contMDiff_connector`: the connector of a `C^n` connection is a `C^n`
  section of `Hom(T V, π^* V)`.

## References

* I. Kolář, P. W. Michor and J. Slovák, *Natural Operations in Differential Geometry*, Springer,
  1993, §11.11 (the connector of a linear connection).
-/

public section

noncomputable section

open Bundle Set
open scoped Manifold ContDiff

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]

namespace CovariantDerivative

open TauCeti.Manifold

variable [FiniteDimensional ℝ F] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  (cov : CovariantDerivative I F V)

section

variable [IsManifold I 1 M] [ContMDiffVectorBundle 1 F V I]

/-- **The connector is covariant differentiation of the tautological section.** Differentiating
the tautological section `w ↦ w` of `V`, a section along the bundle projection `π : V → M`, gives
at each point `w` of the total space the connector `K : T_w V → V_(π w)` of the connection. -/
theorem alongMap_proj_snd_eq_connector (w : TotalSpace F V) :
    cov.alongMap (I.prod 𝓘(ℝ, F)) (TotalSpace.proj : TotalSpace F V → M) (fun w ↦ w.snd) w =
      (cov.isCovariantDerivativeOn (s := univ)).connector w := by
  obtain ⟨x, a⟩ := w
  refine ((cov.isCovariantDerivativeOn (s := univ)).eq_connector_iff (mem_univ _)).2
    ⟨fun σ hσ hσa u ↦ ?_, fun b ↦ ?_⟩
  · dsimp only at hσa
    subst hσa
    have h := cov.alongMap_comp (TotalSpace.proj : TotalSpace F V → M) (fun w ↦ w.snd) hσ
      (mdifferentiableAt_proj V) (mdifferentiableAt_sectionCoord_snd _)
    -- Along the section `σ`, the projection is the identity and the tautological section is `σ`.
    have h' : cov.alongMap I id σ x =
        (cov.alongMap (I.prod 𝓘(ℝ, F)) (TotalSpace.proj : TotalSpace F V → M) (fun w ↦ w.snd)
          ⟨x, σ x⟩).comp (mfderiv I (I.prod 𝓘(ℝ, F)) (T% σ) x) := h
    rw [alongMap_id cov hσ] at h'
    exact (DFunLike.congr_fun h' u).symm
  · -- Restrict the tautological section to the vertical line `r ↦ a + r • b` in the fibre.
    have h := ContinuousLinearMap.ext_iff.1 (cov.alongMap_comp (K := 𝓘(ℝ))
      (TotalSpace.proj : TotalSpace F V → M) (fun w ↦ w.snd)
      (hasMFDerivAt_totalSpaceMk_add_smul x a b).mdifferentiableAt (mdifferentiableAt_proj V)
      (mdifferentiableAt_sectionCoord_snd _)) (1 : ℝ)
    -- The line passes through `a` at `r = 0`.
    generalize hc : a + (0 : ℝ) • b = c at h
    obtain rfl : c = a := by rw [← hc, zero_smul, add_zero]
    refine h.symm.trans ((alongMap_apply ..).trans ?_)
    -- The line lies over the constant map `x`, so only the coordinate derivative survives.
    have h0 : mfderiv 𝓘(ℝ) I ((TotalSpace.proj : TotalSpace F V → M) ∘
        fun r : ℝ ↦ TotalSpace.mk' F x (c + r • b)) 0 = 0 :=
      mfderiv_const (c := x)
    have hcoord : sectionCoord ℝ (F := F) ((TotalSpace.proj : TotalSpace F V → M) ∘
          fun r : ℝ ↦ TotalSpace.mk' F x (c + r • b))
        (fun p ↦ (TotalSpace.mk' F x (c + p • b)).snd)
        (((TotalSpace.proj : TotalSpace F V → M) ∘ fun r : ℝ ↦ TotalSpace.mk' F x (c + r • b)) 0) =
        fun r ↦ (trivializationAt F V x).continuousLinearMapAt ℝ x c +
          r • (trivializationAt F V x).continuousLinearMapAt ℝ x b := by
      ext r
      rw [sectionCoord_apply]
      exact (map_add _ _ _).trans (congrArg _ (map_smul _ _ _))
    -- The coordinate reading is the affine line `r ↦ c' + r • b'` in the model fibre `F`, whose
    -- derivative at `1 ∈ T_0 ℝ = ℝ` is `b'`.
    have hline : mvfderiv 𝓘(ℝ) (fun r : ℝ ↦ (trivializationAt F V x).continuousLinearMapAt ℝ x c +
        r • (trivializationAt F V x).continuousLinearMapAt ℝ x b) 0 (1 : ℝ) =
        (trivializationAt F V x).continuousLinearMapAt ℝ x b := by
      rw [TauCeti.mvfderiv_apply_one_eq_deriv,
        (((hasDerivAt_id' (0 : ℝ)).smul_const _).const_add _).deriv, one_smul]
    rw [h0]
    -- The velocity `1 : ℝ` is a vector of `TangentSpace 𝓘(ℝ) 0`, which is `ℝ` only after unfolding
    -- `TangentSpace`, so `rw` cannot match the applications to it.
    erw [zero_apply, map_zero, add_zero, hcoord, hline]
    exact (trivializationAt F V x).symmL_continuousLinearMapAt (R := ℝ)
      (FiberBundle.mem_baseSet_trivializationAt F V x) b

end

variable [IsManifold I ∞ M] [FiniteDimensional ℝ E] [T2Space M] {n : ℕ∞ω} [ENat.LEInfty n]
  [ContMDiffVectorBundle 1 F V I] [ContMDiffVectorBundle (n + 1) F V I]
  [ContMDiffCovariantDerivative cov n]

/-- **The connector of a `C^n` connection is `C^n` on `C^n` vector fields.** For a vector field
`Y` on the total space of a `C^(n + 1)` bundle `V`, `C^n` at `w₀`, the section `w ↦ K (Y w)` of `V`
along the projection is `C^n` at `w₀`, for the connector `K` of a `C^n` connection. -/
theorem contMDiffAt_connector_apply
    {Y : Π w : TotalSpace F V, TangentSpace (I.prod 𝓘(ℝ, F)) w} {w₀ : TotalSpace F V}
    (hY : ContMDiffAt (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)).tangent n
      (fun w ↦ (Y w : TangentBundle (I.prod 𝓘(ℝ, F)) (TotalSpace F V))) w₀) :
    ContMDiffAt (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) n
      (fun w ↦ TotalSpace.mk' F w.proj
        ((cov.isCovariantDerivativeOn (s := univ)).connector w (Y w))) w₀ := by
  simp_rw [← alongMap_proj_snd_eq_connector]
  -- The tautological section, read in the total space, is the identity map.
  exact cov.contMDiffAt_alongMap_apply_of_contMDiffAt (contMDiff_proj V w₀) contMDiffAt_id hY

omit [ContMDiffVectorBundle (n + 1) F V I] in
/-- **The connector of a `C^n` connection is `C^n`.** On a smooth bundle `V`, the connector
`K : T_w V → V_(π w)` of a `C^n` connection is a `C^n` section over the total space of the bundle
`Hom(T V, π^* V)`. -/
theorem contMDiff_connector [ContMDiffVectorBundle ∞ F V I] :
    ContMDiff (I.prod 𝓘(ℝ, F)) ((I.prod 𝓘(ℝ, F)).prod 𝓘(ℝ, E × F →L[ℝ] F)) n
      (fun w ↦ TotalSpace.mk' (E × F →L[ℝ] F)
        (E := fun w ↦ TangentSpace (I.prod 𝓘(ℝ, F)) w →L[ℝ]
          (((⟨TotalSpace.proj, FiberBundle.continuous_proj F V⟩ : C(TotalSpace F V, M)) :
            TotalSpace F V → M) *ᵖ V) w) w
        ((cov.isCovariantDerivativeOn (s := univ)).connector w)) := by
  have hn : n + 1 ≤ ∞ := by
    have := ENat.LEInfty.out (m := n)
    simp_all
  have : ContMDiffVectorBundle (n + 1) F V I := .of_le hn
  let p : C(TotalSpace F V, M) := ⟨TotalSpace.proj, FiberBundle.continuous_proj F V⟩
  have hp : ContMDiff (I.prod 𝓘(ℝ, F)) I n p := contMDiff_proj V
  have : ContMDiffVectorBundle n F ((p : TotalSpace F V → M) *ᵖ V) (I.prod 𝓘(ℝ, F)) :=
    Bundle.Pullback.contMDiffVectorBundle hp
  -- Test against smooth vector fields, and read sections of `π *ᵖ V` as sections along `π`.
  refine contMDiffOn_univ.1 <| contMDiffOn_hom_of_forall_contMDiff
    (V := TangentSpace (I.prod 𝓘(ℝ, F))) (W := (p : TotalSpace F V → M) *ᵖ V)
    ENat.LEInfty.out le_rfl fun Y hY w _ ↦ ?_
  exact ((Bundle.Pullback.contMDiffAt_iff p (hp w)).2
    ⟨contMDiffAt_id, cov.contMDiffAt_connector_apply ((hY w).of_le ENat.LEInfty.out)⟩)
    |>.contMDiffWithinAt

end CovariantDerivative
