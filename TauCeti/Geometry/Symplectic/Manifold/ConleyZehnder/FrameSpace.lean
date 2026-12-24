/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.ConleyZehnder
public import TauCeti.Geometry.Symplectic.SymplecticTransport
import TauCeti.Topology.VectorBundle.PointwiseContinuity

/-!
# The space of symplectic frames of a manifold

Let `σ` be a smooth two-form on a manifold `M` and `(W, ω₀)` a symplectic vector space. A symplectic
frame at a point `x` of `M` is a linear isomorphism `W ≃ T_x M` carrying `ω₀` to `σ`. This file
makes the symplectic frames at all points of `M` into a topological space
`TauCeti.SmoothTwoForm.SymplecticFrameSpace σ ω₀`, the total space of the symplectic frame bundle
of `(M, σ)` when `σ` is symplectic and `W` has the dimension of `M`.

Its use is that a symplectic frame of the tangent bundle along a map `f : Y → M`
(`TauCeti.SmoothTwoForm.IsSymplecticFrame`) is the same as a continuous lift of `f` to this space
(`TauCeti.SmoothTwoForm.IsSymplecticFrame.continuous_mk`,
`TauCeti.SmoothTwoForm.SymplecticFrameSpace.isSymplecticFrame`). Constructions of maps into an
arbitrary space, such as the gluing of discs along a pair of pants, therefore carry frames along
with them: apply the construction to the lifts, and project.

The topology is that of pointwise convergence of frames: `p ↦ p.frame v` is continuous into the
tangent bundle for every vector `v` of `W`, and the topology is the coarsest with this property. As
`W` is finite-dimensional, evaluation of frames is then continuous jointly in the frame and the
vector (`TauCeti.SmoothTwoForm.SymplecticFrameSpace.continuous_mk_frame_apply`).

Linear symplectic maps `A` of `(W, ω₀)` act on frames by precomposition
(`TauCeti.SmoothTwoForm.SymplecticFrameSpace.twist`), continuously in the frame and in `A`.

A loop of symplectic frames along a loop `γ` in `M` gives a Conley–Zehnder index of a family of
linear symplectic maps along `γ` (`TauCeti.SmoothTwoForm.frameConleyZehnderIndex`). It does not
change along homotopies of loops of frames over `γ`, it is the same for two loops of frames which
extend over one disc, and twisting the loop of frames by a loop of linear symplectic maps adds twice
the Maslov index of that loop.

## Main definitions

* `TauCeti.SmoothTwoForm.SymplecticFrameSpace`: the space of symplectic frames.
* `TauCeti.SmoothTwoForm.SymplecticFrameSpace.twist`: precomposition of a frame with a linear
  symplectic map of the model.

## Main results

* `TauCeti.SmoothTwoForm.SymplecticFrameSpace.isSymplecticFrame` and
  `TauCeti.SmoothTwoForm.IsSymplecticFrame.continuous_mk`: continuous maps into the space of
  symplectic frames are symplectic frames along maps into `M`.
* `TauCeti.SmoothTwoForm.SymplecticFrameSpace.tendsto_twist`: twisting is continuous.
* `TauCeti.SmoothTwoForm.frameConleyZehnderIndex_eq_of_homotopy_lift`,
  `TauCeti.SmoothTwoForm.frameConleyZehnderIndex_eq_of_square_lift`: homotopic loops of frames, and
  loops of frames which extend over one disc, give the same index.
* `TauCeti.SmoothTwoForm.frameConleyZehnderIndex_eq_add_maslovIndex_of_twist`: the index in a
  twisted loop of frames.

## References

* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford University Press
  (2017), Sections 2.2 and 2.6 (the Maslov index and trivializations of symplectic vector bundles).
-/

public section

noncomputable section

open Bundle Filter Module
open scoped Manifold ContDiff Topology

namespace TauCeti.SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The space of **symplectic frames** of a manifold `M` with a smooth two-form `σ`, with model a
symplectic vector space `(W, ω₀)`: a point of `M` together with a linear isomorphism from `W` to
the tangent space there which carries `ω₀` to `σ`. -/
structure SymplecticFrameSpace (σ : SmoothTwoForm I M) (ω₀ : SymplecticForm W) where
  /-- The point of the manifold at which the frame is given. -/
  point : M
  /-- The frame, a linear isomorphism from the model to the tangent space. -/
  frame : W ≃L[ℝ] TangentSpace I point
  /-- The frame carries the symplectic form of the model to the two-form. -/
  eval₂_frame : ∀ v w, σ.eval₂ point (frame v) (frame w) = ω₀ v w

namespace SymplecticFrameSpace

variable {σ : SmoothTwoForm I M} {ω₀ : SymplecticForm W}

/-- Two symplectic frames are equal when they take the same values in the tangent bundle. -/
@[ext]
theorem ext {p q : SymplecticFrameSpace σ ω₀}
    (h : ∀ v, (⟨p.point, p.frame v⟩ : TangentBundle I M) = ⟨q.point, q.frame v⟩) : p = q := by
  obtain ⟨x, φ, hφ⟩ := p
  obtain ⟨y, ψ, hψ⟩ := q
  obtain rfl : x = y := congrArg TotalSpace.proj (h 0)
  obtain rfl : φ = ψ := ContinuousLinearEquiv.ext (funext fun v ↦ TotalSpace.mk_inj.1 (h v))
  rfl

/-- The topology of pointwise convergence of frames in the tangent bundle. -/
instance : TopologicalSpace (SymplecticFrameSpace σ ω₀) :=
  .induced (fun p v ↦ (⟨p.point, p.frame v⟩ : TangentBundle I M)) Pi.topologicalSpace

/-- A family of symplectic frames converges to a frame exactly when its values at every vector of
the model converge in the tangent bundle. -/
theorem tendsto_nhds_iff {Y : Type*} {l : Filter Y} {f : Y → SymplecticFrameSpace σ ω₀}
    {p : SymplecticFrameSpace σ ω₀} : Tendsto f l (𝓝 p) ↔
      ∀ v, Tendsto (fun y ↦ (⟨(f y).point, (f y).frame v⟩ : TangentBundle I M)) l
        (𝓝 ⟨p.point, p.frame v⟩) := by
  rw [nhds_induced, tendsto_comap_iff, tendsto_pi_nhds]
  rfl

/-- The values of symplectic frames at a vector of the model depend continuously on the frame. -/
theorem continuous_mk_frame (v : W) :
    Continuous fun p : SymplecticFrameSpace σ ω₀ ↦ (⟨p.point, p.frame v⟩ : TangentBundle I M) :=
  continuous_iff_continuousAt.2 fun _ ↦ tendsto_nhds_iff.1 tendsto_id v

/-- The point at which a symplectic frame is given depends continuously on the frame. -/
theorem continuous_point : Continuous (point : SymplecticFrameSpace σ ω₀ → M) :=
  (FiberBundle.continuous_proj E (TangentSpace I)).comp (continuous_mk_frame 0)

/-- **Evaluation of symplectic frames is jointly continuous** in the frame and the vector, for a
finite-dimensional model. -/
theorem continuous_mk_frame_apply [FiniteDimensional ℝ W] :
    Continuous fun q : SymplecticFrameSpace σ ω₀ × W ↦
      (⟨q.1.point, q.1.frame q.2⟩ : TangentBundle I M) :=
  continuous_mk_apply_of_forall_continuous_mk_apply (f := point)
    (φ := fun p : SymplecticFrameSpace σ ω₀ ↦ (p.frame : W →L[ℝ] TangentSpace I p.point))
    continuous_mk_frame

/-- A continuous map into the space of symplectic frames is a symplectic frame along the map of its
points. -/
theorem isSymplecticFrame [FiniteDimensional ℝ W] {Y : Type*} [TopologicalSpace Y]
    {f : Y → SymplecticFrameSpace σ ω₀} (hf : Continuous f) :
    IsSymplecticFrame σ ω₀ (fun y ↦ (f y).point) fun y ↦ (f y).frame :=
  ⟨continuous_mk_frame_apply.comp (hf.prodMap continuous_id), fun y ↦ (f y).eval₂_frame⟩

variable [FiniteDimensional ℝ W]

/-- A continuous map into the space of symplectic frames whose points are the values of a map `g`
is a symplectic frame along `g`. -/
theorem isSymplecticFrame_of_point_eq {Y : Type*} [TopologicalSpace Y]
    {f : Y → SymplecticFrameSpace σ ω₀} (hf : Continuous f) {g : Y → M}
    (hfg : ∀ y, g y = (f y).point) : IsSymplecticFrame σ ω₀ g fun y ↦ (f y).frame :=
  (isSymplecticFrame hf).congr hfg

/-- The symplectic frame `v ↦ p (A v)`, for a symplectic frame `p` and a linear map `A` of the model
preserving its symplectic form. -/
def twist (p : SymplecticFrameSpace σ ω₀) (A : W →L[ℝ] W) (hA : ∀ u v, ω₀ (A u) (A v) = ω₀ u v) :
    SymplecticFrameSpace σ ω₀ where
  point := p.point
  frame := (ω₀.equivOfMapEq A hA).toContinuousLinearEquiv.trans p.frame
  eval₂_frame v w := (p.eval₂_frame _ _).trans (hA v w)

@[simp]
theorem twist_point (p : SymplecticFrameSpace σ ω₀) (A : W →L[ℝ] W)
    (hA : ∀ u v, ω₀ (A u) (A v) = ω₀ u v) : (p.twist A hA).point = p.point :=
  (rfl)

/-- The value of a twisted frame at a vector, as a point of the tangent bundle. -/
theorem mk_twist_frame_apply (p : SymplecticFrameSpace σ ω₀) (A : W →L[ℝ] W)
    (hA : ∀ u v, ω₀ (A u) (A v) = ω₀ u v) (v : W) :
    (⟨(p.twist A hA).point, (p.twist A hA).frame v⟩ : TangentBundle I M) =
      ⟨p.point, p.frame (A v)⟩ :=
  (rfl)

/-- Twisting by the identity does nothing. -/
@[simp]
theorem twist_one (p : SymplecticFrameSpace σ ω₀) (h : ∀ u v,
    ω₀ ((1 : W →L[ℝ] W) u) ((1 : W →L[ℝ] W) v) = ω₀ u v) : p.twist 1 h = p :=
  ext fun v ↦ p.mk_twist_frame_apply 1 h v

/-- Equal frames twisted by equal maps are equal. -/
theorem twist_congr {p q : SymplecticFrameSpace σ ω₀} (hpq : p = q) {A B : W →L[ℝ] W} (hAB : A = B)
    (hA : ∀ u v, ω₀ (A u) (A v) = ω₀ u v) :
    p.twist A hA = q.twist B (hAB ▸ hA) := by
  subst hpq hAB
  rfl

/-- **Twisting is continuous.** If symplectic frames `f y` converge to `p` and linear symplectic
maps `A y` of the model converge to `B`, the twisted frames converge to the twist of `p` by `B`. -/
theorem tendsto_twist {Y : Type*} {l : Filter Y} {f : Y → SymplecticFrameSpace σ ω₀}
    {p : SymplecticFrameSpace σ ω₀} (hf : Tendsto f l (𝓝 p)) {A : Y → W →L[ℝ] W} {B : W →L[ℝ] W}
    (hA : ∀ y u v, ω₀ (A y u) (A y v) = ω₀ u v) (hB : ∀ u v, ω₀ (B u) (B v) = ω₀ u v)
    (hAB : Tendsto A l (𝓝 B)) :
    Tendsto (fun y ↦ (f y).twist (A y) (hA y)) l (𝓝 (p.twist B hB)) :=
  tendsto_nhds_iff.2 fun v ↦ (continuous_mk_frame_apply.tendsto (p, B v)).comp
    (hf.prodMk_nhds (((ContinuousLinearMap.apply ℝ W v).continuous.tendsto B).comp hAB))

end SymplecticFrameSpace

variable {σ : SmoothTwoForm I M} {ω₀ : SymplecticForm W}

/-- A symplectic frame along a map `f` is a continuous lift of `f` to the space of symplectic
frames. -/
theorem IsSymplecticFrame.continuous_mk {Y : Type*} [TopologicalSpace Y] {f : Y → M}
    {φ : ∀ y, W ≃L[ℝ] TangentSpace I (f y)} (hφ : IsSymplecticFrame σ ω₀ f φ) :
    Continuous fun y ↦ (⟨f y, φ y, hφ.apply_apply y⟩ : SymplecticFrameSpace σ ω₀) :=
  continuous_iff_continuousAt.2 fun y ↦ SymplecticFrameSpace.tendsto_nhds_iff.2 fun v ↦
    (hφ.continuous.comp (Continuous.prodMk_left v)).tendsto y

/-! ### The Conley–Zehnder index in frames given by lifts -/

section ConleyZehnder

local notation "𝕀" => unitInterval

variable [FiniteDimensional ℝ W] [FiniteDimensional ℝ E] {γ : 𝕀 → M}
  {Φ : ∀ t, TangentSpace I (γ 0) ≃L[ℝ] TangentSpace I (γ t)}

/-- **Frames extended over a square, as lifts.** Let `K` and `K'` be maps of the unit square into
the space of symplectic frames with the same points, each of which takes the same value at the two
ends of every segment `s = const` and is constant along the edge `s = 1`. If the lifts `Γ` and `Γ'`
of a path `γ` are their restrictions to the edge `s = 0`, the frames they give along `γ` give the
same Conley–Zehnder index. -/
theorem frameConleyZehnderIndex_eq_of_square_lift {Γ Γ' : 𝕀 → SymplecticFrameSpace σ ω₀}
    (hΓ : Continuous Γ) (hΓ' : Continuous Γ') (hγ : ∀ t, γ t = (Γ t).point)
    (hγ' : ∀ t, γ t = (Γ' t).point) {K K' : 𝕀 × 𝕀 → SymplecticFrameSpace σ ω₀}
    (hK : Continuous K) (hK' : Continuous K') (hKK' : ∀ z, (K z).point = (K' z).point)
    (h₀ : ∀ t, K (0, t) = Γ t) (h₀' : ∀ t, K' (0, t) = Γ' t)
    (hper : ∀ s, K (s, 0) = K (s, 1)) (hper' : ∀ s, K' (s, 0) = K' (s, 1))
    (hone : ∀ t, K (1, t) = K (1, 0)) (hone' : ∀ t, K' (1, t) = K' (1, 0))
    (hΦ : Continuous fun q : 𝕀 × TangentSpace I (γ 0) ↦
      (⟨γ q.1, Φ q.1 q.2⟩ : TangentBundle I M))
    (hΦσ : ∀ t u v, σ.eval₂ (γ t) (Φ t u) (Φ t v) = σ.eval₂ (γ 0) u v) :
    frameConleyZehnderIndex ω₀
      (SymplecticFrameSpace.isSymplecticFrame_of_point_eq (g := γ) hΓ' hγ') hΦ hΦσ =
      frameConleyZehnderIndex ω₀
        (SymplecticFrameSpace.isSymplecticFrame_of_point_eq (g := γ) hΓ hγ) hΦ hΦσ := by
  -- The change of frame between two frames, read on the model space `E` of the tangent spaces.
  let c (p q : SymplecticFrameSpace σ ω₀) : W ≃L[ℝ] W :=
    ContinuousLinearEquiv.trans (M₂ := E) p.frame (ContinuousLinearEquiv.symm (M₂ := E) q.frame)
  refine frameConleyZehnderIndex_eq_of_square (g := fun z ↦ (K z).point)
    (ψ := fun z ↦ (K z).frame) (ψ' := fun z ↦ (K' z).frame) _ _
    (SymplecticFrameSpace.isSymplecticFrame hK)
    (SymplecticFrameSpace.isSymplecticFrame_of_point_eq hK' hKK') (fun t v ↦ ?_) (fun t v ↦ ?_)
    (fun s ↦ ?_) (fun t ↦ ?_) hΦ hΦσ
  · exact congrArg (fun p : SymplecticFrameSpace σ ω₀ ↦ (p.frame v : E)) (h₀ t).symm
  · exact congrArg (fun p : SymplecticFrameSpace σ ω₀ ↦ (p.frame v : E)) (h₀' t).symm
  · exact congrArg₂ c (hper' s) (hper s)
  · exact congrArg₂ c (hone' t) (hone t)

/-- **Homotopic frames give one index.** Let `K s`, for `s` in the unit interval, be a homotopy of
lifts of a path `γ` to the space of symplectic frames, each taking the same value at the two ends
of `γ`. Then the frames `K 0` and `K 1` along `γ` give the same Conley–Zehnder index. -/
theorem frameConleyZehnderIndex_eq_of_homotopy_lift {K : 𝕀 → 𝕀 → SymplecticFrameSpace σ ω₀}
    (hK : Continuous fun z : 𝕀 × 𝕀 ↦ K z.1 z.2) (hγ : ∀ s t, γ t = (K s t).point)
    (hper : ∀ s, K s 0 = K s 1)
    (hΦ : Continuous fun q : 𝕀 × TangentSpace I (γ 0) ↦
      (⟨γ q.1, Φ q.1 q.2⟩ : TangentBundle I M))
    (hΦσ : ∀ t u v, σ.eval₂ (γ t) (Φ t u) (Φ t v) = σ.eval₂ (γ 0) u v) :
    frameConleyZehnderIndex ω₀ (SymplecticFrameSpace.isSymplecticFrame_of_point_eq (g := γ)
        (hK.comp (Continuous.prodMk_right 0)) (hγ 0)) hΦ hΦσ =
      frameConleyZehnderIndex ω₀ (SymplecticFrameSpace.isSymplecticFrame_of_point_eq (g := γ)
        (hK.comp (Continuous.prodMk_right 1)) (hγ 1)) hΦ hΦσ := by
  let c (p q : SymplecticFrameSpace σ ω₀) : W ≃L[ℝ] W :=
    ContinuousLinearEquiv.trans (M₂ := E) p.frame (ContinuousLinearEquiv.symm (M₂ := E) q.frame)
  -- Compare, over the square, the frames `K s` with the frame `K 1`, constant in `s`.
  refine frameConleyZehnderIndex_eq_of_square (γ := γ) (g := fun z ↦ (K 1 z.2).point)
    (ψ := fun z ↦ (K 1 z.2).frame) (ψ' := fun z ↦ (K z.1 z.2).frame) _ _
    (SymplecticFrameSpace.isSymplecticFrame
      (hK.comp (continuous_const.prodMk continuous_snd)))
    (SymplecticFrameSpace.isSymplecticFrame_of_point_eq hK fun z ↦
      (hγ _ _).symm.trans (hγ _ _)) (fun t v ↦ rfl) (fun t v ↦ rfl)
    (fun s ↦ congrArg₂ c (hper s) (hper 1)) (fun t ↦ ?_) hΦ hΦσ
  have hc (p : SymplecticFrameSpace σ ω₀) : c p p = ContinuousLinearEquiv.refl ℝ W := by
    ext v
    exact p.frame.symm_apply_apply v
  exact (hc (K 1 t)).trans (hc (K 1 0)).symm

variable {Γ Γ' : 𝕀 → SymplecticFrameSpace σ ω₀}

/-- **Twisting a frame by a loop.** If the lift `Γ'` of a path `γ` to the space of symplectic frames
is the lift `Γ` twisted by a loop `A` of linear symplectic maps of the model, the Conley–Zehnder
index read in `Γ'` is the index read in `Γ` plus twice the Maslov index of `A`. -/
theorem frameConleyZehnderIndex_eq_add_maslovIndex_of_twist (hΓ : Continuous Γ)
    (hΓ' : Continuous Γ') (hγ : ∀ t, γ t = (Γ t).point) (hγ' : ∀ t, γ t = (Γ' t).point)
    {C : W →L[ℝ] W} (A : Path C C) (hA : ∀ t u v, ω₀ (A t u) (A t v) = ω₀ u v)
    (h : ∀ t, Γ' t = (Γ t).twist (A t) (hA t))
    (hΦ : Continuous fun q : 𝕀 × TangentSpace I (γ 0) ↦
      (⟨γ q.1, Φ q.1 q.2⟩ : TangentBundle I M))
    (hΦσ : ∀ t u v, σ.eval₂ (γ t) (Φ t u) (Φ t v) = σ.eval₂ (γ 0) u v) :
    frameConleyZehnderIndex ω₀ (SymplecticFrameSpace.isSymplecticFrame_of_point_eq (g := γ) hΓ' hγ')
        hΦ hΦσ =
      frameConleyZehnderIndex ω₀ (SymplecticFrameSpace.isSymplecticFrame_of_point_eq (g := γ) hΓ hγ)
        hΦ hΦσ + 2 * ω₀.maslovIndex A hA := by
  -- The change of frame from `Γ` to `Γ'` is `A`.
  have hc (t : 𝕀) (v : W) : (Γ t).frame.symm ((Γ' t).frame v) = A t v := by
    refine (Γ t).frame.symm_apply_eq.2 ?_
    exact congrArg (fun p : SymplecticFrameSpace σ ω₀ ↦ (p.frame v : E)) (h t)
  let c (p q : SymplecticFrameSpace σ ω₀) : W ≃L[ℝ] W :=
    ContinuousLinearEquiv.trans (M₂ := E) p.frame (ContinuousLinearEquiv.symm (M₂ := E) q.frame)
  have hper : c (Γ' 0) (Γ 0) = c (Γ' 1) (Γ 1) :=
    ContinuousLinearEquiv.ext <| funext fun v ↦
      (hc 0 v).trans (((by simp : A 0 v = A 1 v)).trans (hc 1 v).symm)
  have h₁ := SymplecticFrameSpace.isSymplecticFrame_of_point_eq (g := γ) hΓ hγ
  have h₂ := SymplecticFrameSpace.isSymplecticFrame_of_point_eq (g := γ) hΓ' hγ'
  rw [frameConleyZehnderIndex_eq_add_maslovIndex h₁ h₂ hper hΦ hΦσ]
  congr 3
  refine ω₀.maslovIndex_congr (transitionLoop h₁.continuous h₂.continuous hper) A _ fun t ↦ ?_
  ext v
  exact (transitionLoop_apply h₁.continuous h₂.continuous hper t v).trans (hc t v)

end ConleyZehnder

end TauCeti.SmoothTwoForm
