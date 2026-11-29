/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Liouville
public import TauCeti.Geometry.Symplectic.Manifold.ConleyZehnder
import TauCeti.Geometry.Symplectic.Complex.ImInner.Kernel
import TauCeti.Geometry.Symplectic.Manifold.ConleyZehnder.Lagrangian
import TauCeti.Geometry.Symplectic.WittExtension
import TauCeti.Topology.FiberBundle.Separation
import TauCeti.Topology.VectorBundle.Contractible

/-!
# The Conley–Zehnder index in vertical frames of a cotangent bundle

Let `T*M` be the cotangent bundle of a finite-dimensional manifold `M`, with its canonical
symplectic form `ω = -dλ` (`TauCeti.CotangentBundle.symplecticForm`), and let `π : T*M → M` be the
projection. The *vertical* tangent space at a covector `z` is the kernel of `dπ_z`, the tangent
space of the fibre through `z`; it is a Lagrangian subspace
(`TauCeti.CotangentBundle.isLagrangian_ker_mfderiv_proj`).

A *vertical frame* along a path `γ` in `T*M` is a symplectic frame `χ` along `γ`
(`TauCeti.SmoothTwoForm.IsSymplecticFrame`) that carries a fixed subspace `L₀` of its model onto the
vertical tangent spaces. Such an `L₀` is automatically Lagrangian, since `χ` is symplectic. This
file shows that a family `Φ` of linear symplectic maps along a loop, such as the linearized flow
of a Hamiltonian along a periodic orbit, has the same Conley–Zehnder index in any two vertical
frames whose change of frame is a loop, such as two periodic vertical frames, whatever their models
(`TauCeti.CotangentBundle.frameConleyZehnderIndex_eq_of_map_eq_ker_mfderiv_proj`): two such
frames differ by a loop preserving a Lagrangian, which has Maslov index zero. This is the
independence among vertical frames that the canonical grading of Floer homology of cotangent
bundles uses.

Vertical frames exist along every continuous map `f : Y → T*M` from a contractible paracompact R₁
space, with any model `(W, ω₀, L₀)` of the right dimension
(`TauCeti.CotangentBundle.exists_isSymplecticFrame_map_eq_ker_mfderiv_proj`). The construction
starts from any symplectic frame `φ` along `f` with model `ℂⁿ` and its form `Im ⟪·, ·⟫_ℂ`, and a
frame `ψ` of `TM` along `π ∘ f`. Read in these frames, the differential of the projection is a
continuous family of surjections `B y = ψ(y)⁻¹ ∘ dπ ∘ φ(y) : ℂⁿ → ℝⁿ` whose kernels are the
Lagrangian subspaces `φ(y)⁻¹(ker dπ)`. A continuous family of linear symplectic isomorphisms
`ℝⁿ × ℝⁿ ≃ ℂⁿ` carries `0 × ℝⁿ` onto these kernels
(`TauCeti.exists_continuous_map_range_inr_eq_ker_of_isLagrangian`), and Witt's theorem moves
`(ℝⁿ × ℝⁿ, 0 × ℝⁿ)` to `(W, L₀)`.

Over a cap `u : Y → T*M` of a contractible loop `γ = u ∘ β`, such a frame along `u`, restricted to
`β`, is at once a periodic vertical frame along `γ` and a frame over the cap. So the Conley–Zehnder
index read in any periodic vertical frame along `γ` is the one read in any symplectic frame over the
cap (`TauCeti.CotangentBundle.frameConleyZehnderIndex_eq_comp_of_map_eq_ker_mfderiv_proj`): on
contractible orbits, the canonical grading by vertical frames agrees with the grading by caps.

A periodic vertical frame along a loop `γ` trivializes the vertical tangent spaces along `γ`, the
fibres of `T*M` along `π ∘ γ`, so it exists only when the pullback of `TM` along `π ∘ γ` is
orientable. Periodic vertical frames along loops that bound no cap, and the twisted frames needed
along loops whose pulled-back tangent bundle is not orientable, are not constructed here.

## Main results

* `TauCeti.CotangentBundle.frameConleyZehnderIndex_eq_of_map_eq_ker_mfderiv_proj`: vertical
  frames whose change of frame is a loop give the same Conley–Zehnder index.
* `TauCeti.CotangentBundle.exists_isSymplecticFrame_map_eq_ker_mfderiv_proj`: vertical frames
  exist along maps from contractible paracompact R₁ spaces.
* `TauCeti.CotangentBundle.frameConleyZehnderIndex_eq_comp_of_map_eq_ker_mfderiv_proj`: along a
  capped loop, the Conley–Zehnder index in a periodic vertical frame is the one in a frame over the
  cap.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §4.2 (the canonical grading of Floer
  homology of cotangent bundles).
* M. Abouzaid, *Symplectic cohomology and Viterbo's theorem*, in *Free loop spaces in geometry and
  topology*, IRMA Lect. Math. Theor. Phys. **24**, EMS, 2015, §1.4 (gradings from trivializations
  of the vertical distribution).
-/

public section

noncomputable section

open Bundle Module
open scoped ContDiff Manifold

namespace TauCeti.CotangentBundle

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  {W W' : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [NormedSpace ℝ W'] [FiniteDimensional ℝ W']
  {ω₀ : SymplecticForm W} {ω' : SymplecticForm W'} {L₀ : Submodule ℝ W} {L₀' : Submodule ℝ W'}

/-- **The Conley–Zehnder index in vertical frames.** Let `γ` be a path in `T*M` and `Φ` a family
of linear maps along `γ` preserving the canonical symplectic form. Let `χ` and `χ'` be symplectic
frames along `γ`, with models `(W, ω₀)` and `(W', ω')`, whose change of frame
`t ↦ χ(t)⁻¹ ∘ χ'(t)` is a loop, for instance periodic frames along a loop, and carrying subspaces
`L₀` of `W` and `L₀'` of `W'` onto the vertical tangent spaces `ker dπ` along `γ`. Then the
Conley–Zehnder index of `Φ` is the same in both frames. -/
theorem frameConleyZehnderIndex_eq_of_map_eq_ker_mfderiv_proj
    {γ : unitInterval → CotangentBundle I M}
    {Φ : ∀ t, TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (γ 0) ≃L[ℝ]
      TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (γ t)}
    {χ : ∀ t, W ≃L[ℝ] TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (γ t)}
    {χ' : ∀ t, W' ≃L[ℝ] TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (γ t)}
    (hχ : SmoothTwoForm.IsSymplecticFrame (symplecticForm I M) ω₀ γ χ)
    (hχ' : SmoothTwoForm.IsSymplecticFrame (symplecticForm I M) ω' γ χ')
    (hper : (χ' 0).trans (χ 0).symm = (χ' 1).trans (χ 1).symm)
    (hL : ∀ t, L₀.map (χ t : W →ₗ[ℝ] TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (γ t)) =
      (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I (TotalSpace.proj : CotangentBundle I M → M) (γ t)).ker)
    (hL' : ∀ t, L₀'.map (χ' t : W' →ₗ[ℝ] TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (γ t)) =
      (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I (TotalSpace.proj : CotangentBundle I M → M) (γ t)).ker)
    (hΦ : Continuous fun q : unitInterval × TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (γ 0) ↦
      (⟨γ q.1, Φ q.1 q.2⟩ : TangentBundle (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I M)))
    (hΦσ : ∀ t u v, (symplecticForm I M).eval₂ (γ t) (Φ t u) (Φ t v) =
      (symplecticForm I M).eval₂ (γ 0) u v) :
    SmoothTwoForm.frameConleyZehnderIndex ω' hχ' hΦ hΦσ =
      SmoothTwoForm.frameConleyZehnderIndex ω₀ hχ hΦ hΦσ := by
  -- The model subspace `L₀` is Lagrangian, since `χ` carries it onto the vertical tangent spaces,
  -- which are.
  have hL₀ : ω₀.IsLagrangian L₀ :=
    (hχ.isLagrangian_map_iff isSymplectic_symplecticForm.isNondegenerate 0).1
      (hL 0 ▸ isLagrangian_ker_mfderiv_proj (γ 0))
  exact SmoothTwoForm.frameConleyZehnderIndex_eq_of_map_eq_of_map_eq hχ hχ' hper hL₀ hL hL' hΦ
    hΦσ

/-! ### Existence of vertical frames -/

section Existence

/-- The differential of the projection `T*M → M`, read in a frame `φ` of `T(T*M)` along a map `f`
from a contractible paracompact R₁ space and in a frame of `TM` along `π ∘ f`, is a continuous
family of surjections `G → ℝⁿ` whose kernels are the preimages of the vertical tangent spaces. -/
private theorem exists_continuous_ker_eq_comap_ker_mfderiv_proj {Y : Type*} [TopologicalSpace Y]
    [R1Space Y] [ParacompactSpace Y] [ContractibleSpace Y] {f : Y → CotangentBundle I M}
    (hf : Continuous f) {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G] {φ : ∀ y, G ≃L[ℝ] TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (f y)}
    (hφ : Continuous fun q : Y × G ↦
      (⟨f q.1, φ q.1 q.2⟩ : TangentBundle (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I M))) :
    ∃ B : Y → G →L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)), Continuous B ∧
      (∀ y, Function.Surjective (B y)) ∧
      ∀ y, (B y).ker = (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I
        (TotalSpace.proj : CotangentBundle I M → M) (f y)).ker.comap (φ y : G →ₗ[ℝ] _) := by
  -- A frame `ψ` of `TM` along `π ∘ f`, with model `ℝⁿ` through `eF : ℝⁿ ≃ E`.
  obtain ⟨ψ, hψ⟩ := exists_continuous_frame (𝕜 := ℝ) (F := E) (E := TangentSpace I)
    (f := fun y ↦ (f y).proj) ((FiberBundle.continuous_proj (E →L[ℝ] ℝ) _).comp hf)
  let eF : EuclideanSpace ℝ (Fin (finrank ℝ E)) ≃L[ℝ] E :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  let dπ := fun y ↦ mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I
    (TotalSpace.proj : CotangentBundle I M → M) (f y)
  refine ⟨fun y ↦ (eF.symm : E →L[ℝ] _).comp
    (((ψ y).symm : TangentSpace I (f y).proj →L[ℝ] E).comp
      ((dπ y).comp (φ y : G →L[ℝ] TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (f y)))), ?_,
    fun y ↦ ?_, fun y ↦ ?_⟩
  · refine continuous_clm_apply.2 fun v ↦ eF.symm.continuous.comp ?_
    refine continuous_symm_apply_of_continuous_frame hψ ?_
    -- The vectors `dπ (φ y v)` are the tangent map of the projection applied to `φ y v`.
    have hπ : Continuous (tangentMap (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I
        (TotalSpace.proj : CotangentBundle I M → M)) :=
      (Bundle.contMDiff_proj (n := 1) _).continuous_tangentMap le_rfl
    exact hπ.comp (hφ.comp (Continuous.prodMk_left v))
  · -- In the chart at `f y`, `dπ` is the first projection.
    have hdπ : Function.Surjective (dπ y) := by
      simp only [dπ, Bundle.mfderiv_proj]
      exact fun v ↦ ⟨(v, 0), rfl⟩
    exact eF.symm.surjective.comp ((ψ y).symm.surjective.comp (hdπ.comp (φ y).surjective))
  · ext v
    simp [dπ]

variable [T2Space M] [SigmaCompactSpace M]

/-- **Vertical frames exist over contractible spaces.** Let `f : Y → T*M` be a continuous map from a
contractible paracompact R₁ space, such as a path, a disc or the domain of a cap of a loop, and let
`L₀` be a Lagrangian subspace of a symplectic vector space `(W, ω₀)` of the dimension of `T*M`. Then
there is a symplectic frame `χ` of `T(T*M)` along `f`, with model `(W, ω₀)`, carrying `L₀` onto the
vertical tangent spaces `ker dπ` at every point. -/
theorem exists_isSymplecticFrame_map_eq_ker_mfderiv_proj {Y : Type*} [TopologicalSpace Y]
    [R1Space Y] [ParacompactSpace Y] [ContractibleSpace Y] {f : Y → CotangentBundle I M}
    (hf : Continuous f) (hL₀ : ω₀.IsLagrangian L₀) (hW : finrank ℝ W = 2 * finrank ℝ E) :
    ∃ χ : ∀ y, W ≃L[ℝ] TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (f y),
      SmoothTwoForm.IsSymplecticFrame (symplecticForm I M) ω₀ f χ ∧
      ∀ y, L₀.map (χ y : W →ₗ[ℝ] TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (f y)) =
        (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I (TotalSpace.proj : CotangentBundle I M → M)
          (f y)).ker := by
  have hσ := (isSymplectic_symplecticForm (I := I) (M := M)).isNondegenerate
  -- A symplectic frame `φ` along `f` with model `G = ℂⁿ` and its form `Im ⟪·, ·⟫_ℂ`.
  let G := EuclideanSpace ℂ (Fin (finrank ℝ E))
  let F := EuclideanSpace ℝ (Fin (finrank ℝ E))
  have hG : finrank ℝ G = finrank ℝ (E × (E →L[ℝ] ℝ)) := by
    rw [finrank_real_of_complex, finrank_euclideanSpace_fin, Module.finrank_prod,
      ContinuousLinearMap.dual_finrank_eq]
    ring
  obtain ⟨φ, hφ⟩ := hσ.exists_isSymplecticFrame (ω₀ := imInnerSymplecticForm G) hG hf
  -- Read in `φ`, the vertical tangent spaces are the Lagrangian kernels of `B y : G → ℝⁿ`.
  obtain ⟨B, hB, hsurj, hkerB⟩ := exists_continuous_ker_eq_comap_ker_mfderiv_proj hf hφ.continuous
  have hker (y : Y) : (imInnerSymplecticForm G).IsLagrangian (B y).ker := by
    rw [hkerB]
    refine (hφ.isLagrangian_map_iff hσ y).1 ?_
    rw [Submodule.map_comap_eq_of_surjective (φ y).surjective]
    exact isLagrangian_ker_mfderiv_proj (f y)
  obtain ⟨A, hA, hAω, hAL⟩ := exists_continuous_map_range_inr_eq_ker_of_isLagrangian hB hsurj hker
  -- Move the model `(F × F, ω_std, 0 × F)` to `(W, ω₀, L₀)` by Witt's theorem.
  have hstd :
      (stdSymplecticForm (V := F)).IsLagrangian (LinearMap.range (LinearMap.inr ℝ F F)) := by
    have h0F : LinearMap.range (LinearMap.inr ℝ F F) = (⊥ : Submodule ℝ F).prod ⊤ := by
      ext ⟨a, b⟩
      simp [eq_comm]
    rw [h0F]
    exact SymplecticForm.isLagrangian_prod_bot_top
  have hdimW : finrank ℝ W = finrank ℝ (F × F) := by
    rw [hW, Module.finrank_prod, finrank_euclideanSpace_fin]
    ring
  obtain ⟨s, hs, hsL⟩ := SymplecticForm.exists_isSymplectomorphism_map_eq ω₀ stdSymplecticForm
    hdimW hL₀ hstd
  refine ⟨fun y ↦ (s.toContinuousLinearEquiv.trans (A y)).trans (φ y),
    hφ.trans_of_continuous (A := fun y ↦ s.toContinuousLinearEquiv.trans (A y))
      ((hA.clm_comp (continuous_const (y := (s.toContinuousLinearEquiv : W →L[ℝ] F × F)))).congr
        fun _ ↦ ContinuousLinearEquiv.comp_coe _ _) fun y v w ↦ ?_, fun y ↦ ?_⟩
  · simp only [ContinuousLinearEquiv.trans_apply, LinearEquiv.coe_toContinuousLinearEquiv', hAω]
    exact hs.apply v w
  · -- `χ y` carries `L₀` to `0 × F`, then onto `ker B y`, then onto the vertical tangent space.
    have hχ : ((s.toContinuousLinearEquiv.trans (A y)).trans (φ y) :
        W →ₗ[ℝ] TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (f y)) =
        (φ y : G →ₗ[ℝ] _) ∘ₗ (A y : F × F →ₗ[ℝ] G) ∘ₗ (s : W →ₗ[ℝ] F × F) :=
      LinearMap.ext fun _ ↦ by simp
    rw [hχ, Submodule.map_comp, Submodule.map_comp, hsL, hAL, hkerB,
      Submodule.map_comap_eq_of_surjective (φ y).surjective]

/-- **The canonical grading of a contractible orbit is its cap grading.** Let `u : Y → T*M` be a
cap, a continuous map from a contractible paracompact R₁ space such as a disc, and `β` a loop in
`Y`, so that `γ = u ∘ β` is a contractible loop in `T*M`. Let `Φ` be a family of linear maps along
`γ` preserving the canonical symplectic form, such as the linearized Hamiltonian flow along a
contractible periodic orbit. For a periodic vertical frame `χ` along `γ` and any symplectic frame
`φ` along the cap, the Conley–Zehnder index of `Φ` read in `χ` equals the one read in `φ` along `β`:
the grading by periodic vertical frames agrees with the grading by caps. -/
theorem frameConleyZehnderIndex_eq_comp_of_map_eq_ker_mfderiv_proj {Y : Type*}
    [TopologicalSpace Y] [R1Space Y] [ParacompactSpace Y] [ContractibleSpace Y]
    {u : Y → CotangentBundle I M} {y₀ : Y} (β : Path y₀ y₀)
    {φ : ∀ y, W' ≃L[ℝ] TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (u y)}
    (hφ : SmoothTwoForm.IsSymplecticFrame (symplecticForm I M) ω' u φ)
    {χ : ∀ t, W ≃L[ℝ] TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (u (β t))}
    (hχ : SmoothTwoForm.IsSymplecticFrame (symplecticForm I M) ω₀ (u ∘ β) χ)
    (hχper : ∀ v, χ 0 v = χ 1 v)
    (hL : ∀ t, L₀.map (χ t : W →ₗ[ℝ] TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (u (β t))) =
      (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I (TotalSpace.proj : CotangentBundle I M → M)
        (u (β t))).ker)
    {Φ : ∀ t, TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (u (β 0)) ≃L[ℝ]
      TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (u (β t))}
    (hΦ : Continuous fun q : unitInterval × TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (u (β 0)) ↦
      (⟨u (β q.1), Φ q.1 q.2⟩ : TangentBundle (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I M)))
    (hΦσ : ∀ t v w, (symplecticForm I M).eval₂ (u (β t)) (Φ t v) (Φ t w) =
      (symplecticForm I M).eval₂ (u (β 0)) v w) :
    SmoothTwoForm.frameConleyZehnderIndex ω₀ hχ hΦ hΦσ =
      SmoothTwoForm.frameConleyZehnderIndex ω' (hφ.comp β.continuous) hΦ hΦσ := by
  have hσ := (isSymplectic_symplecticForm (I := I) (M := M)).isNondegenerate
  -- `L₀` is Lagrangian, as the preimage of the vertical tangent space under `χ 0`.
  have hL₀ : ω₀.IsLagrangian L₀ :=
    (hχ.isLagrangian_map_iff hσ 0).1 (hL 0 ▸ isLagrangian_ker_mfderiv_proj (u (β 0)))
  have hW : finrank ℝ W = 2 * finrank ℝ E := by
    refine (χ 0).toLinearEquiv.finrank_eq.trans ?_
    -- The tangent spaces of `T*M` are the model space `E × (E →L[ℝ] ℝ)`.
    exact (by rw [Module.finrank_prod, ContinuousLinearMap.dual_finrank_eq]; ring :
      finrank ℝ (E × (E →L[ℝ] ℝ)) = 2 * finrank ℝ E)
  -- A vertical frame `ψ` over the whole cap, restricted along `β`, is periodic and vertical.
  have hu : Continuous u :=
    (FiberBundle.continuous_proj (E × (E →L[ℝ] ℝ)) _).comp
      (hφ.continuous.comp (Continuous.prodMk_left (0 : W')))
  obtain ⟨ψ, hψ, hψL⟩ := exists_isSymplecticFrame_map_eq_ker_mfderiv_proj hu hL₀ hW
  have hper : (χ 0).trans (ψ (β 0)).symm = (χ 1).trans (ψ (β 1)).symm := by
    -- The frame `ψ` takes the same values at the two ends `β 0 = β 1 = y₀` of the loop.
    have hψ₀₁ : ∀ y y' : Y, y = y' → ∀ x : E × (E →L[ℝ] ℝ), (ψ y).symm x = (ψ y').symm x := by
      rintro y _ rfl x
      rfl
    ext v
    simp only [ContinuousLinearEquiv.trans_apply]
    rw [hχper v]
    exact hψ₀₁ _ _ (by rw [β.source, β.target]) _
  rw [frameConleyZehnderIndex_eq_of_map_eq_ker_mfderiv_proj (hψ.comp β.continuous) hχ hper
    (fun t ↦ hψL (β t)) hL hΦ hΦσ]
  exact (SmoothTwoForm.frameConleyZehnderIndex_comp_eq hψ hφ β hΦ hΦσ).symm

end Existence

end TauCeti.CotangentBundle
