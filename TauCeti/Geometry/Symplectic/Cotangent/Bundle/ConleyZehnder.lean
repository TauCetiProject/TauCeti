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
import TauCeti.Topology.UnitInterval.Contractible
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

Along any loop `γ`, capped or not, periodic vertical frames exist exactly when `TM` has a
periodic frame along the loop `π ∘ γ`, that is, when the pullback of `TM` along `π ∘ γ` is trivial
(`TauCeti.CotangentBundle.exists_periodic_isSymplecticFrame_map_eq_ker_mfderiv_proj_iff`).
One direction reads the horizontal part `dπ ∘ χ` of a periodic vertical frame `χ` on a complement
of `L₀`. For the other, start from a vertical frame along the path `γ` with model `F × F` and
`L₀ = 0 × F`. A symplectic change of frame `(x, z) ↦ (P x, P'† z)` makes its horizontal part
`(x, z) ↦ dπ (χ (x, z))` the given periodic frame `ψ` of `TM`, read on `x`. The monodromy
`S = χ(1)⁻¹ ∘ χ(0)` then fixes the horizontal part, so `S - id` takes values in `0 × F`, and the
symplectic shears `id + t (S - id)` close the frame up
(`TauCeti.CotangentBundle.exists_periodic_isSymplecticFrame_map_eq_ker_mfderiv_proj`). The twisted
frames needed along loops whose pulled-back tangent bundle is not trivial are not constructed here.

## Main results

* `TauCeti.CotangentBundle.frameConleyZehnderIndex_eq_of_map_eq_ker_mfderiv_proj`: vertical
  frames whose change of frame is a loop give the same Conley–Zehnder index.
* `TauCeti.CotangentBundle.exists_isSymplecticFrame_map_eq_ker_mfderiv_proj`: vertical frames
  exist along maps from contractible paracompact R₁ spaces.
* `TauCeti.CotangentBundle.frameConleyZehnderIndex_eq_comp_of_map_eq_ker_mfderiv_proj`: along a
  capped loop, the Conley–Zehnder index in a periodic vertical frame is the one in a frame over the
  cap.
* `TauCeti.CotangentBundle.exists_periodic_isSymplecticFrame_map_eq_ker_mfderiv_proj`: periodic
  vertical frames exist along loops along which `TM` has a periodic frame.
* `TauCeti.CotangentBundle.exists_periodic_isSymplecticFrame_map_eq_ker_mfderiv_proj_iff`: and
  only along those.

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
  · exact eF.symm.surjective.comp ((ψ y).symm.surjective.comp
      ((Bundle.mfderiv_proj_surjective (IB := I) (f y)).comp (φ y).surjective))
  · ext v
    simp [dπ]

/-- The coordinate subspace `0 × F` is Lagrangian for the standard symplectic form of `F × F`. -/
private theorem isLagrangian_range_inr {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] :
    (stdSymplecticForm (V := F)).IsLagrangian (LinearMap.range (LinearMap.inr ℝ F F)) := by
  have h0F : LinearMap.range (LinearMap.inr ℝ F F) = (⊥ : Submodule ℝ F).prod ⊤ := by
    ext ⟨a, b⟩
    simp [eq_comm]
  rw [h0F]
  exact SymplecticForm.isLagrangian_prod_bot_top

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
  have hdimW : finrank ℝ W = finrank ℝ (F × F) := by
    rw [hW, Module.finrank_prod, finrank_euclideanSpace_fin]
    ring
  obtain ⟨s, hs, hsL⟩ := SymplecticForm.exists_isSymplectomorphism_map_eq ω₀ stdSymplecticForm
    hdimW hL₀ isLagrangian_range_inr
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

/-! ### Periodic vertical frames along loops -/

section Periodic

/-- A linear endomorphism preserving a symplectic form is injective. -/
private theorem injective_of_apply_apply_eq {V : Type*} [AddCommGroup V] [Module ℝ V]
    (θ : SymplecticForm V) {g : V →ₗ[ℝ] V} (hg : ∀ v w, θ (g v) (g w) = θ v w) :
    Function.Injective g :=
  (injective_iff_map_eq_zero g).2 fun v hv ↦ θ.nondegenerate.1 v fun w ↦ by
    simpa [hv] using (hg v w).symm

/-- An endomorphism of `F × F` preserving the standard symplectic form, as a linear equivalence: it
is injective, hence bijective. -/
private noncomputable def stdSymplecticEquiv {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (g : F × F →L[ℝ] F × F)
    (hg : ∀ v w, stdSymplecticForm (g v) (g w) = stdSymplecticForm v w) : (F × F) ≃L[ℝ] F × F :=
  (LinearEquiv.ofInjectiveEndo (g : F × F →ₗ[ℝ] F × F)
    (injective_of_apply_apply_eq stdSymplecticForm hg)).toContinuousLinearEquiv

/-- The linear equivalence `stdSymplecticEquiv g hg` is `g`. -/
private theorem coe_stdSymplecticEquiv {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (g : F × F →L[ℝ] F × F)
    (hg : ∀ v w, stdSymplecticForm (g v) (g w) = stdSymplecticForm v w) :
    (stdSymplecticEquiv g hg : F × F →L[ℝ] F × F) = g :=
  ContinuousLinearMap.ext fun _ ↦ rfl

/-- An injective endomorphism of `F × F` mapping `0 × F` into itself maps it onto itself. -/
private theorem map_range_inr_eq {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (G : (F × F) ≃L[ℝ] F × F) (hG : ∀ b, (G (0, b)).1 = 0) :
    (LinearMap.range (LinearMap.inr ℝ F F)).map (G : F × F →ₗ[ℝ] F × F) =
      LinearMap.range (LinearMap.inr ℝ F F) := by
  refine Submodule.eq_of_le_of_finrank_eq ?_
    (LinearEquiv.finrank_map_eq G.toLinearEquiv _)
  rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩
  exact ⟨(G (0, b)).2, Prod.ext (hG b).symm rfl⟩

/-- The image of a subspace under a composite `χ ∘ G` of linear equivalences. -/
private theorem map_coe_trans {A B C : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [AddCommGroup C] [Module ℝ C] [TopologicalSpace C]
    (G : A ≃L[ℝ] B) (χ : B ≃L[ℝ] C) (L : Submodule ℝ A) :
    L.map ((G.trans χ : A ≃L[ℝ] C) : A →ₗ[ℝ] C) = (L.map (G : A →ₗ[ℝ] B)).map (χ : B →ₗ[ℝ] C) := by
  rw [← Submodule.map_comp]
  rfl

omit [FiniteDimensional ℝ W] in
/-- **The horizontal part of a vertical frame.** If `χ` is a continuous frame of `T(T*M)` along `f`
carrying `L₀` onto the vertical tangent spaces, and `j : V → W` is a linear map from a space of the
dimension of `M` meeting `L₀` only in `0`, then `v ↦ dπ (χ y (j v))` is a continuous frame of `TM`
along `π ∘ f`. -/
private theorem exists_frame_eq_mfderiv_proj_apply {Y : Type*} [TopologicalSpace Y]
    {f : Y → CotangentBundle I M} {χ : ∀ y, W ≃L[ℝ] TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (f y)}
    (hχ : Continuous fun q : Y × W ↦
      (⟨f q.1, χ q.1 q.2⟩ : TangentBundle (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I M)))
    (hL : ∀ y, L₀.map (χ y : W →ₗ[ℝ] TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (f y)) =
      (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I (TotalSpace.proj : CotangentBundle I M → M) (f y)).ker)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (j : V →L[ℝ] W) (hj : ∀ v, j v ∈ L₀ → v = 0) (hV : finrank ℝ V = finrank ℝ E) :
    ∃ ρ : ∀ y, V ≃L[ℝ] TangentSpace I (f y).proj,
      (Continuous fun q : Y × V ↦ (⟨(f q.1).proj, ρ q.1 q.2⟩ : TangentBundle I M)) ∧
      ∀ y v, ρ y v = mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I
        (TotalSpace.proj : CotangentBundle I M → M) (f y) (χ y (j v)) := by
  let dπ := fun y ↦ mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I
    (TotalSpace.proj : CotangentBundle I M → M) (f y)
  have hinj (y : Y) : Function.Injective ((dπ y).comp ((χ y : W →L[ℝ] _).comp j)) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv ↦ hj v ?_
    -- `χ y (j v)` is vertical, so it is the image of a vector of `L₀`, which must be `j v`.
    obtain ⟨w, hw, hwv⟩ := (hL y).ge (LinearMap.mem_ker.2 hv)
    exact (χ y).injective hwv ▸ hw
  refine ⟨fun y ↦ (LinearMap.linearEquivOfInjective
    ((dπ y).comp ((χ y : W →L[ℝ] _).comp j) : V →ₗ[ℝ] TangentSpace I (f y).proj) (hinj y)
      hV).toContinuousLinearEquiv, ?_, fun y v ↦ rfl⟩
  have hπ : Continuous (tangentMap (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I
      (TotalSpace.proj : CotangentBundle I M → M)) :=
    (Bundle.contMDiff_proj (n := 1) _).continuous_tangentMap le_rfl
  exact hπ.comp (hχ.comp (continuous_fst.prodMk (j.continuous.comp continuous_snd)))

/-- A product map `(x, y) ↦ (P x, P'† y)` with `P' ∘ P = id` preserves the standard symplectic
form. -/
private theorem stdSymplecticForm_prodMap_adjoint {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] {P P' : F →L[ℝ] F} (hP : ∀ x, P' (P x) = x)
    (v w : F × F) :
    stdSymplecticForm (P.prodMap (ContinuousLinearMap.adjoint P') v)
        (P.prodMap (ContinuousLinearMap.adjoint P') w) = stdSymplecticForm v w := by
  simp [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_left, hP]

/-- If `id + N` preserves the standard symplectic form of `F × F` and `N` takes values in `0 × F`,
then so does `id + t N` for every `t`. -/
private theorem stdSymplecticForm_add_smul {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {N : F × F → F × F} (hN : ∀ v, (N v).1 = 0)
    (hω : ∀ v w, stdSymplecticForm (v + N v) (w + N w) = stdSymplecticForm v w) (t : ℝ)
    (v w : F × F) :
    stdSymplecticForm (v + t • N v) (w + t • N w) = stdSymplecticForm v w := by
  have h := hω v w
  simp only [stdSymplecticForm_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    hN, smul_zero, add_zero, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right] at h ⊢
  simp only [RCLike.conj_to_real]
  linear_combination t * h

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Prescribing the horizontal part of a vertical frame.** Let `χ` be a symplectic frame of
`T(T*M)` along `f`, with model `(F × F, ω_std)`, carrying `0 × F` onto the vertical tangent spaces,
and `ψ` a continuous frame of `TM` along `π ∘ f` with model `F`. Then there is such a frame `χ'`
whose horizontal part is `ψ`: `dπ (χ' y (x, z)) = ψ y x`. -/
private theorem exists_isSymplecticFrame_mfderiv_proj_apply_eq {Y : Type*} [TopologicalSpace Y]
    {f : Y → CotangentBundle I M}
    {χ : ∀ y, (F × F) ≃L[ℝ] TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (f y)}
    (hχ : SmoothTwoForm.IsSymplecticFrame (symplecticForm I M) stdSymplecticForm f χ)
    (hL : ∀ y, (LinearMap.range (LinearMap.inr ℝ F F)).map
      (χ y : F × F →ₗ[ℝ] TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (f y)) =
      (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I (TotalSpace.proj : CotangentBundle I M → M) (f y)).ker)
    (hF : finrank ℝ F = finrank ℝ E) {ψ : ∀ y, F ≃L[ℝ] TangentSpace I (f y).proj}
    (hψ : Continuous fun q : Y × F ↦ (⟨(f q.1).proj, ψ q.1 q.2⟩ : TangentBundle I M)) :
    ∃ χ' : ∀ y, (F × F) ≃L[ℝ] TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (f y),
      SmoothTwoForm.IsSymplecticFrame (symplecticForm I M) stdSymplecticForm f χ' ∧
      (∀ y, (LinearMap.range (LinearMap.inr ℝ F F)).map
        (χ' y : F × F →ₗ[ℝ] TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (f y)) =
        (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I (TotalSpace.proj : CotangentBundle I M → M)
          (f y)).ker) ∧
      ∀ y v, mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I (TotalSpace.proj : CotangentBundle I M → M) (f y)
        (χ' y v) = ψ y v.1 := by
  -- The horizontal part `ρ y x = dπ (χ y (x, 0))` of `χ`, and the changes of frame `P = ρ⁻¹ ψ`.
  obtain ⟨ρ, hρ, hρχ⟩ := exists_frame_eq_mfderiv_proj_apply hχ.continuous hL
    (ContinuousLinearMap.inl ℝ F F) (fun x ⟨z, hz⟩ ↦ (Prod.ext_iff.1 hz).1.symm) hF
  let P := fun y ↦ ((ψ y).trans (ρ y).symm : F →L[ℝ] F)
  let P' := fun y ↦ ((ρ y).trans (ψ y).symm : F →L[ℝ] F)
  have hP : Continuous P := continuous_trans_symm_of_continuous_frame hψ hρ
  have hP' : Continuous P' := continuous_trans_symm_of_continuous_frame hρ hψ
  -- The correction `g y (x, z) = (P x, P'† z)` is symplectic and preserves `0 × F`.
  let g := fun y ↦ (P y).prodMap (ContinuousLinearMap.adjoint (P' y))
  have hg (y : Y) (v w : F × F) : stdSymplecticForm (g y v) (g y w) = stdSymplecticForm v w :=
    stdSymplecticForm_prodMap_adjoint (fun x ↦ by simp [P, P']) v w
  let G := fun y ↦ stdSymplecticEquiv (g y) (hg y)
  have hGc : Continuous fun y ↦ (G y : F × F →L[ℝ] F × F) := by
    simp only [G, coe_stdSymplecticEquiv]
    exact (ContinuousLinearMap.prodMapL ℝ F F F F).continuous.comp
      (hP.prodMk (ContinuousLinearMap.adjoint.continuous.comp hP'))
  refine ⟨fun y ↦ (G y).trans (χ y), hχ.trans_of_continuous hGc fun y ↦ hg y, fun y ↦ ?_,
    fun y v ↦ ?_⟩
  · have hG := map_range_inr_eq (G y) fun b ↦ by simp [G, stdSymplecticEquiv, g]
    rw [map_coe_trans, hG, hL]
  · -- `χ y (P x, P'† z)` is `χ y (P x, 0)` plus a vertical vector.
    have hv : G y v = (P y v.1, 0) + (0, ContinuousLinearMap.adjoint (P' y) v.2) := by
      simp [G, stdSymplecticEquiv, g]
    have hvert : χ y (0, ContinuousLinearMap.adjoint (P' y) v.2) ∈
        (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I (TotalSpace.proj : CotangentBundle I M → M)
          (f y)).ker :=
      hL y ▸ Submodule.mem_map_of_mem ⟨_, rfl⟩
    have h0 : mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I (TotalSpace.proj : CotangentBundle I M → M) (f y)
        (χ y (0, ContinuousLinearMap.adjoint (P' y) v.2)) = 0 := hvert
    rw [ContinuousLinearEquiv.trans_apply, hv, map_add, map_add, h0, add_zero,
      ← ContinuousLinearMap.inl_apply (R := ℝ) (M₂ := F), ← hρχ]
    simp [P]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- Two points equal in the base carry the same differential of the projection. -/
private theorem mfderiv_proj_apply_congr {z z' : CotangentBundle I M} (h : z = z')
    (u : E × (E →L[ℝ] ℝ)) :
    mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I (TotalSpace.proj : CotangentBundle I M → M) z u =
      mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I (TotalSpace.proj : CotangentBundle I M → M) z' u := by
  subst h
  rfl

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- Two points equal in the base carry the same canonical symplectic form. -/
private theorem symplecticForm_eval₂_congr {z z' : CotangentBundle I M} (h : z = z')
    (u u' : E × (E →L[ℝ] ℝ)) :
    (symplecticForm I M).eval₂ z u u' = (symplecticForm I M).eval₂ z' u u' := by
  subst h
  rfl

omit [FiniteDimensional ℝ E] in
/-- **Closing up a vertical frame.** Along a loop `γ`, a vertical symplectic frame with model
`(F × F, ω_std, 0 × F)` whose horizontal part is a periodic frame `ψ` of `TM` along `π ∘ γ` is
corrected by a path of symplectic shears `id + t N` fixing `0 × F` into a periodic vertical
frame. -/
private theorem exists_periodic_isSymplecticFrame_of_mfderiv_proj_apply_eq
    {γ : unitInterval → CotangentBundle I M} (hγ₀₁ : γ 0 = γ 1)
    {χ : ∀ t, (F × F) ≃L[ℝ] TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (γ t)}
    (hχ : SmoothTwoForm.IsSymplecticFrame (symplecticForm I M) stdSymplecticForm γ χ)
    (hL : ∀ t, (LinearMap.range (LinearMap.inr ℝ F F)).map
      (χ t : F × F →ₗ[ℝ] TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (γ t)) =
      (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I (TotalSpace.proj : CotangentBundle I M → M) (γ t)).ker)
    {ψ : ∀ t, F ≃L[ℝ] TangentSpace I (γ t).proj} (hψper : ∀ x, ψ 0 x = ψ 1 x)
    (hχψ : ∀ t v, mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I (TotalSpace.proj : CotangentBundle I M → M)
      (γ t) (χ t v) = ψ t v.1) :
    ∃ χ' : ∀ t, (F × F) ≃L[ℝ] TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (γ t),
      SmoothTwoForm.IsSymplecticFrame (symplecticForm I M) stdSymplecticForm γ χ' ∧
      (∀ v, χ' 0 v = χ' 1 v) ∧
      ∀ t, (LinearMap.range (LinearMap.inr ℝ F F)).map
        (χ' t : F × F →ₗ[ℝ] TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (γ t)) =
        (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I (TotalSpace.proj : CotangentBundle I M → M)
          (γ t)).ker := by
  -- The monodromy `S = χ(1)⁻¹ ∘ χ(0)` of the frame around the loop, and `N = S - id`.
  let S : (F × F) →L[ℝ] F × F :=
    ((χ 1).symm : TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (γ 1) →L[ℝ] F × F).comp
      (χ 0 : (F × F) →L[ℝ] TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (γ 0))
  let N : F × F →L[ℝ] F × F := S - ContinuousLinearMap.id ℝ (F × F)
  have hS (v : F × F) : χ 1 (S v) = χ 0 v := (χ 1).apply_symm_apply _
  -- `S` keeps the horizontal part, since `ψ` is periodic, so `N` takes values in `0 × F`.
  have hN (v : F × F) : (N v).1 = 0 := by
    have h := (hχψ 1 (S v)).symm.trans ((congrArg _ (hS v)).trans
      ((mfderiv_proj_apply_congr hγ₀₁.symm (χ 0 v)).trans ((hχψ 0 v).trans (hψper v.1))))
    simp [N, (ψ 1).injective h]
  -- `S` is symplectic, as a change of symplectic frames at the point `γ 0 = γ 1`.
  have hSω (v w : F × F) : stdSymplecticForm (v + N v) (w + N w) = stdSymplecticForm v w := by
    have hvN (u : F × F) : u + N u = S u := by simp [N]
    rw [hvN, hvN, ← hχ.apply_apply 1, hS, hS]
    exact (symplecticForm_eval₂_congr hγ₀₁.symm _ _).trans (hχ.apply_apply 0 v w)
  -- The path of shears `H t = id + t N`.
  let h := fun t : unitInterval ↦ ContinuousLinearMap.id ℝ (F × F) + (t : ℝ) • N
  have hh (t : unitInterval) (v w : F × F) :
      stdSymplecticForm (h t v) (h t w) = stdSymplecticForm v w :=
    stdSymplecticForm_add_smul hN hSω t v w
  let H := fun t ↦ stdSymplecticEquiv (h t) (hh t)
  have hHc : Continuous fun t ↦ (H t : F × F →L[ℝ] F × F) := by
    simp only [H, coe_stdSymplecticEquiv, h]
    exact continuous_const.add (continuous_subtypeVal.smul continuous_const)
  refine ⟨fun t ↦ (H t).trans (χ t), hχ.trans_of_continuous hHc fun t ↦ hh t, fun v ↦ ?_,
    fun t ↦ ?_⟩
  · have h1 : H 1 v = S v := by simp [H, stdSymplecticEquiv, h, N]
    simp only [ContinuousLinearEquiv.trans_apply, h1, hS]
    simp [H, stdSymplecticEquiv, h]
  · have hG := map_range_inr_eq (H t) fun b ↦ by simp [H, stdSymplecticEquiv, h, hN]
    rw [map_coe_trans, hG, hL]

variable [T2Space M] [SigmaCompactSpace M]

/-- **Periodic vertical frames.** Let `γ` be a loop in `T*M` along which the tangent bundle of `M`
has a periodic frame `ψ`, that is, the pullback of `TM` along `π ∘ γ` is trivial, and let `L₀` be a
Lagrangian subspace of a symplectic vector space `(W, ω₀)` of the dimension of `T*M`. Then there
is a periodic symplectic frame `χ` of `T(T*M)` along `γ`, with model `(W, ω₀)`, carrying `L₀` onto
the vertical tangent spaces `ker dπ` at every point. -/
theorem exists_periodic_isSymplecticFrame_map_eq_ker_mfderiv_proj
    {γ : unitInterval → CotangentBundle I M} (hγ : Continuous γ) (hγ₀₁ : γ 0 = γ 1)
    {ψ : ∀ t, E ≃L[ℝ] TangentSpace I (γ t).proj}
    (hψ : Continuous fun q : unitInterval × E ↦ (⟨(γ q.1).proj, ψ q.1 q.2⟩ : TangentBundle I M))
    (hψper : ∀ v, ψ 0 v = ψ 1 v) (hL₀ : ω₀.IsLagrangian L₀)
    (hW : finrank ℝ W = 2 * finrank ℝ E) :
    ∃ χ : ∀ t, W ≃L[ℝ] TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (γ t),
      SmoothTwoForm.IsSymplecticFrame (symplecticForm I M) ω₀ γ χ ∧ (∀ v, χ 0 v = χ 1 v) ∧
      ∀ t, L₀.map (χ t : W →ₗ[ℝ] TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (γ t)) =
        (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I (TotalSpace.proj : CotangentBundle I M → M)
          (γ t)).ker := by
  let F := EuclideanSpace ℝ (Fin (finrank ℝ E))
  have hF : finrank ℝ F = finrank ℝ E := finrank_euclideanSpace_fin
  have hdim : finrank ℝ (F × F) = 2 * finrank ℝ E := by
    rw [Module.finrank_prod, hF]
    ring
  -- A vertical frame along the path `γ`, its horizontal part made the periodic frame `ψ`, then
  -- closed up into a periodic vertical frame, all with model `(F × F, ω_std, 0 × F)`.
  obtain ⟨χ₀, hχ₀, hχ₀L⟩ := exists_isSymplecticFrame_map_eq_ker_mfderiv_proj hγ
    isLagrangian_range_inr hdim
  let e : F ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq hF
  obtain ⟨χ₁, hχ₁, hχ₁L, hχ₁ψ⟩ := exists_isSymplecticFrame_mfderiv_proj_apply_eq hχ₀ hχ₀L hF
    (ψ := fun t ↦ e.trans (ψ t)) (hψ.comp (continuous_fst.prodMk (e.continuous.comp
      continuous_snd)))
  obtain ⟨χ, hχ, hχper, hχL⟩ := exists_periodic_isSymplecticFrame_of_mfderiv_proj_apply_eq hγ₀₁
    hχ₁ hχ₁L (ψ := fun t ↦ e.trans (ψ t)) (fun x ↦ hψper (e x)) hχ₁ψ
  -- Move the model to `(W, ω₀, L₀)` by Witt's theorem.
  obtain ⟨s, hs, hsL⟩ := SymplecticForm.exists_isSymplectomorphism_map_eq ω₀ stdSymplecticForm
    (hW.trans hdim.symm) hL₀ isLagrangian_range_inr
  refine ⟨fun t ↦ s.toContinuousLinearEquiv.trans (χ t),
    hχ.trans s.toContinuousLinearEquiv hs.apply, fun v ↦ hχper (s v), fun t ↦ ?_⟩
  rw [map_coe_trans, LinearEquiv.coe_toContinuousLinearEquiv, hsL, hχL]

/-- **Periodic vertical frames exist exactly along the loops whose projection pulls back a trivial
tangent bundle.** Let `γ` be a loop in `T*M` and `L₀` a Lagrangian subspace of a symplectic vector
space `(W, ω₀)` of the dimension of `T*M`. There is a periodic symplectic frame of `T(T*M)` along
`γ`, with model `(W, ω₀)`, carrying `L₀` onto the vertical tangent spaces, exactly when `TM` has a
periodic frame along the loop `π ∘ γ`. -/
theorem exists_periodic_isSymplecticFrame_map_eq_ker_mfderiv_proj_iff
    {γ : unitInterval → CotangentBundle I M} (hγ : Continuous γ) (hγ₀₁ : γ 0 = γ 1)
    (hL₀ : ω₀.IsLagrangian L₀) (hW : finrank ℝ W = 2 * finrank ℝ E) :
    (∃ χ : ∀ t, W ≃L[ℝ] TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (γ t),
      SmoothTwoForm.IsSymplecticFrame (symplecticForm I M) ω₀ γ χ ∧ (∀ v, χ 0 v = χ 1 v) ∧
      ∀ t, L₀.map (χ t : W →ₗ[ℝ] TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (γ t)) =
        (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I (TotalSpace.proj : CotangentBundle I M → M)
          (γ t)).ker) ↔
    ∃ ψ : ∀ t, E ≃L[ℝ] TangentSpace I (γ t).proj,
      (Continuous fun q : unitInterval × E ↦ (⟨(γ q.1).proj, ψ q.1 q.2⟩ : TangentBundle I M)) ∧
      ∀ v, ψ 0 v = ψ 1 v := by
  refine ⟨fun ⟨χ, hχ, hχper, hχL⟩ ↦ ?_, fun ⟨ψ, hψ, hψper⟩ ↦
    exists_periodic_isSymplecticFrame_map_eq_ker_mfderiv_proj hγ hγ₀₁ hψ hψper hL₀ hW⟩
  -- The horizontal part of `χ` on a complement `K` of `L₀` is a periodic frame of `TM`.
  obtain ⟨K, hK⟩ := Submodule.exists_isCompl L₀
  have hKdim : finrank ℝ K = finrank ℝ E := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hK
    have h2 := hL₀.two_mul_finrank
    omega
  let j : E →L[ℝ] W := K.subtypeL.comp (ContinuousLinearEquiv.ofFinrankEq hKdim.symm : E →L[ℝ] K)
  have hj (v : E) (hv : j v ∈ L₀) : v = 0 := by
    have h0 : j v = 0 := (Submodule.disjoint_def.1 hK.disjoint) _ hv (by simp [j])
    simpa [j] using h0
  obtain ⟨ρ, hρ, hρχ⟩ := exists_frame_eq_mfderiv_proj_apply hχ.continuous hχL j hj rfl
  refine ⟨ρ, hρ, fun v ↦ ?_⟩
  rw [hρχ, hρχ, ← hχper]
  exact mfderiv_proj_apply_congr hγ₀₁ _

end Periodic

end TauCeti.CotangentBundle
