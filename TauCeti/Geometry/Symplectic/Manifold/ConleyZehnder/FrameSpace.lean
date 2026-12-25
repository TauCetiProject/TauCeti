/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.ConleyZehnder
public import TauCeti.Geometry.Symplectic.SymplecticTransport
public import TauCeti.Topology.Circle.Loop
import TauCeti.Topology.Homotopy.Extension.Square
import TauCeti.Topology.Homotopy.Path
import TauCeti.Topology.UnitInterval.Contractible
import TauCeti.Topology.VectorBundle.Contractible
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
vector (`TauCeti.SmoothTwoForm.SymplecticFrameSpace.continuous_totalSpaceMk_frame_apply`), and
symplectic frames which converge at every fixed vector, applied to convergent vectors, converge
(`TauCeti.SmoothTwoForm.SymplecticFrameSpace.tendsto_totalSpaceMk_frame_apply`).

Linear symplectic maps `A` of `(W, ω₀)` act on frames by precomposition
(`TauCeti.SmoothTwoForm.SymplecticFrameSpace.twist`), continuously in the frame and in `A`. Two
loops of frames over one loop in `M` differ by a twist by a loop of linear symplectic maps
(`TauCeti.SmoothTwoForm.SymplecticFrameSpace.exists_eq_twist_unitToCircle`).

For a nondegenerate `σ`, discs in `M`, and families of discs over a contractible paracompact R₁
space of parameters, lift to the space of symplectic frames, with a prescribed frame on the edges
which the discs send to the base point
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_symplecticFrameSpace_lift_eq_on_edges`,
`TauCeti.SmoothTwoForm.IsNondegenerate.exists_symplecticFrameSpace_lift_disc`).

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
* `TauCeti.SmoothTwoForm.SymplecticFrameSpace.exists_eq_twist_unitToCircle`: two loops of frames
  over one loop differ by a twist.
* `TauCeti.SmoothTwoForm.IsNondegenerate.exists_symplecticFrameSpace_lift_eq_on_edges`,
  `TauCeti.SmoothTwoForm.IsNondegenerate.exists_symplecticFrameSpace_lift_disc`: families of discs
  and discs lift to the space of symplectic frames.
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
open scoped Manifold ContDiff Topology Topology.Homotopy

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
theorem continuous_totalSpaceMk_frame (v : W) :
    Continuous fun p : SymplecticFrameSpace σ ω₀ ↦ (⟨p.point, p.frame v⟩ : TangentBundle I M) :=
  continuous_iff_continuousAt.2 fun _ ↦ tendsto_nhds_iff.1 tendsto_id v

/-- The point at which a symplectic frame is given depends continuously on the frame. -/
theorem continuous_point : Continuous (point : SymplecticFrameSpace σ ω₀ → M) :=
  (FiberBundle.continuous_proj E (TangentSpace I)).comp (continuous_totalSpaceMk_frame 0)

/-- Equal symplectic frames take equal values, read in the model space `E`. The values lie in the
tangent spaces at the points of the two frames, which are different types; both are `E` by
definition, and the statement compares the values there. -/
theorem frame_apply_congr {p q : SymplecticFrameSpace σ ω₀} (h : p = q) (v : W) :
    (p.frame v : E) = q.frame v := by
  subst h
  rfl

/-- The **change of frame** `q⁻¹ ∘ p` from a symplectic frame `q` to a symplectic frame `p`, a
linear automorphism of the model with `p v = q (p.transition q v)` when the two frames are at the
same point. The composite is formed by reading both tangent spaces as the model space `E`, which
they are by definition; it is the form in which the changes of frame of
`TauCeti.SmoothTwoForm.frameConleyZehnderIndex_eq_of_square` appear in the proofs below. -/
private abbrev transition (p q : SymplecticFrameSpace σ ω₀) : W ≃L[ℝ] W :=
  ContinuousLinearEquiv.trans (M₂ := E) p.frame (ContinuousLinearEquiv.symm (M₂ := E) q.frame)

/-- The change of frame from a frame to itself is the identity. -/
private theorem transition_self (p : SymplecticFrameSpace σ ω₀) :
    p.transition p = ContinuousLinearEquiv.refl ℝ W := by
  ext v
  exact p.frame.symm_apply_apply v

/-- **Evaluation of symplectic frames is jointly continuous** in the frame and the vector, for a
finite-dimensional model. -/
theorem continuous_totalSpaceMk_frame_apply [FiniteDimensional ℝ W] :
    Continuous fun q : SymplecticFrameSpace σ ω₀ × W ↦
      (⟨q.1.point, q.1.frame q.2⟩ : TangentBundle I M) :=
  continuous_totalSpaceMk_apply_of_forall (f := point)
    (φ := fun p : SymplecticFrameSpace σ ω₀ ↦ (p.frame : W →L[ℝ] TangentSpace I p.point))
    continuous_totalSpaceMk_frame

/-- **Convergent symplectic frames applied to convergent vectors converge.** If symplectic frames
`φ a` along `f` converge at every fixed vector to a symplectic frame `φ₀`, and vectors `v a`
converge to `v₀`, then `φ a (v a)` converges to `φ₀ v₀` in the tangent bundle, for a
finite-dimensional model. -/
theorem tendsto_totalSpaceMk_frame_apply [FiniteDimensional ℝ W] {α : Type*} {l : Filter α}
    {f : α → M} {φ : ∀ a, W ≃L[ℝ] TangentSpace I (f a)} {x : M} {φ₀ : W ≃L[ℝ] TangentSpace I x}
    (hφω : ∀ᶠ a in l, ∀ v w, σ.eval₂ (f a) (φ a v) (φ a w) = ω₀ v w)
    (hφ₀ω : ∀ v w, σ.eval₂ x (φ₀ v) (φ₀ w) = ω₀ v w)
    (hφ : ∀ w, Tendsto (fun a ↦ (⟨f a, φ a w⟩ : TangentBundle I M)) l (𝓝 ⟨x, φ₀ w⟩))
    {v : α → W} {v₀ : W} (hv : Tendsto v l (𝓝 v₀)) :
    Tendsto (fun a ↦ (⟨f a, φ a (v a)⟩ : TangentBundle I M)) l (𝓝 ⟨x, φ₀ v₀⟩) := by
  classical
  -- Read the frames as points of the space of symplectic frames, where they are symplectic.
  let P (a : α) : SymplecticFrameSpace σ ω₀ :=
    if ha : ∀ v w, σ.eval₂ (f a) (φ a v) (φ a w) = ω₀ v w then ⟨f a, φ a, ha⟩ else ⟨x, φ₀, hφ₀ω⟩
  have hP : ∀ᶠ a in l, ∀ w,
      (⟨(P a).point, (P a).frame w⟩ : TangentBundle I M) = ⟨f a, φ a w⟩ := by
    filter_upwards [hφω] with a ha w
    have hPa : P a = ⟨f a, φ a, ha⟩ := dite_eq_left ha
    rw [hPa]
  have hPt : Tendsto P l (𝓝 ⟨x, φ₀, hφ₀ω⟩) :=
    tendsto_nhds_iff.2 fun w ↦ (hφ w).congr' (hP.mono fun _ ha ↦ (ha w).symm)
  exact ((continuous_totalSpaceMk_frame_apply.tendsto _).comp (hPt.prodMk_nhds hv)).congr'
    (hP.mono fun a ha ↦ ha (v a))

/-- A continuous map into the space of symplectic frames is a symplectic frame along the map of its
points. -/
theorem isSymplecticFrame [FiniteDimensional ℝ W] {Y : Type*} [TopologicalSpace Y]
    {f : Y → SymplecticFrameSpace σ ω₀} (hf : Continuous f) :
    IsSymplecticFrame σ ω₀ (fun y ↦ (f y).point) fun y ↦ (f y).frame :=
  ⟨continuous_totalSpaceMk_frame_apply.comp (hf.prodMap continuous_id), fun y ↦ (f y).eval₂_frame⟩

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
@[simp]
theorem totalSpaceMk_twist_frame_apply (p : SymplecticFrameSpace σ ω₀) (A : W →L[ℝ] W)
    (hA : ∀ u v, ω₀ (A u) (A v) = ω₀ u v) (v : W) :
    (⟨(p.twist A hA).point, (p.twist A hA).frame v⟩ : TangentBundle I M) =
      ⟨p.point, p.frame (A v)⟩ :=
  (rfl)

/-- Twisting by the identity does nothing. -/
@[simp]
theorem twist_one (p : SymplecticFrameSpace σ ω₀) (h : ∀ u v,
    ω₀ ((1 : W →L[ℝ] W) u) ((1 : W →L[ℝ] W) v) = ω₀ u v) : p.twist 1 h = p :=
  ext fun v ↦ p.totalSpaceMk_twist_frame_apply 1 h v

/-- Twisting by `A` and then by `B` is twisting by `A ∘ B`. -/
@[simp]
theorem twist_twist (p : SymplecticFrameSpace σ ω₀) (A B : W →L[ℝ] W)
    (hA : ∀ u v, ω₀ (A u) (A v) = ω₀ u v) (hB : ∀ u v, ω₀ (B u) (B v) = ω₀ u v) :
    (p.twist A hA).twist B hB = p.twist (A ∘L B) fun u v ↦ (hA _ _).trans (hB u v) :=
  ext fun v ↦ ((p.twist A hA).totalSpaceMk_twist_frame_apply B hB v).trans
    (p.totalSpaceMk_twist_frame_apply A hA (B v))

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
  tendsto_nhds_iff.2 fun v ↦ (continuous_totalSpaceMk_frame_apply.tendsto (p, B v)).comp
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
  refine frameConleyZehnderIndex_eq_of_square (g := fun z ↦ (K z).point)
    (ψ := fun z ↦ (K z).frame) (ψ' := fun z ↦ (K' z).frame) _ _
    (SymplecticFrameSpace.isSymplecticFrame hK)
    (SymplecticFrameSpace.isSymplecticFrame_of_point_eq hK' hKK') (fun t v ↦ ?_) (fun t v ↦ ?_)
    (fun s ↦ ?_) (fun t ↦ ?_) hΦ hΦσ
  · exact SymplecticFrameSpace.frame_apply_congr (h₀ t).symm v
  · exact SymplecticFrameSpace.frame_apply_congr (h₀' t).symm v
  -- The changes of frame in the square lemma are written with the tangent spaces as the middle
  -- spaces; `SymplecticFrameSpace.transition` reads them as `E`, which they are by definition.
  · change (K' (s, 0)).transition (K (s, 0)) = (K' (s, 1)).transition (K (s, 1))
    rw [hper' s, hper s]
  · change (K' (1, t)).transition (K (1, t)) = (K' (1, 0)).transition (K (1, 0))
    rw [hone' t, hone t]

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
  -- Compare, over the square, the frames `K s` with the frame `K 1`, constant in `s`.
  refine frameConleyZehnderIndex_eq_of_square (γ := γ) (g := fun z ↦ (K 1 z.2).point)
    (ψ := fun z ↦ (K 1 z.2).frame) (ψ' := fun z ↦ (K z.1 z.2).frame) _ _
    (SymplecticFrameSpace.isSymplecticFrame
      (hK.comp (continuous_const.prodMk continuous_snd)))
    (SymplecticFrameSpace.isSymplecticFrame_of_point_eq hK fun z ↦
      (hγ _ _).symm.trans (hγ _ _)) (fun t v ↦ rfl) (fun t v ↦ rfl)
    (fun s ↦ ?_) (fun t ↦ ?_) hΦ hΦσ
  -- As in `frameConleyZehnderIndex_eq_of_square_lift`, the changes of frame are read in `E`.
  · change (K s 0).transition (K 1 0) = (K s 1).transition (K 1 1)
    rw [hper s, hper 1]
  · change (K 1 t).transition (K 1 t) = (K 1 0).transition (K 1 0)
    rw [SymplecticFrameSpace.transition_self, SymplecticFrameSpace.transition_self]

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
    exact (Γ t).frame.symm_apply_eq.2 (SymplecticFrameSpace.frame_apply_congr (h t) v)
  have hper : (Γ' 0).transition (Γ 0) = (Γ' 1).transition (Γ 1) :=
    ContinuousLinearEquiv.ext <| funext fun v ↦
      (hc 0 v).trans (((by simp : A 0 v = A 1 v)).trans (hc 1 v).symm)
  have h₁ := SymplecticFrameSpace.isSymplecticFrame_of_point_eq (g := γ) hΓ hγ
  have h₂ := SymplecticFrameSpace.isSymplecticFrame_of_point_eq (g := γ) hΓ' hγ'
  rw [frameConleyZehnderIndex_eq_add_maslovIndex h₁ h₂ hper hΦ hΦσ]
  congr 3
  refine ω₀.maslovIndex_congr (transitionLoop h₁.continuous h₂.continuous hper) A _ fun t ↦ ?_
  ext v
  exact (transitionLoop_apply h₁.continuous h₂.continuous hper t v).trans (hc t v)

/-- **Two loops of frames over one loop differ by a twist.** Two loops `R`, `Γ` at one symplectic
frame `r`, over the same loop in `M`, differ by a loop of linear symplectic maps of the model, here
given on the circle, which starts at the identity. -/
theorem SymplecticFrameSpace.exists_eq_twist_unitToCircle {r : SymplecticFrameSpace σ ω₀}
    (R Γ : Path r r) (hRΓ : ∀ t, (R t).point = (Γ t).point) :
    ∃ (L : C(Circle, W →L[ℝ] W)) (hL : ∀ w u v, ω₀ (L w u) (L w v) = ω₀ u v), L 1 = 1 ∧
      ∀ t, Γ t = (R t).twist (L (unitToCircle t)) (hL _) := by
  let g (t : 𝕀) : M := (R t).point
  have h₁ := isSymplecticFrame_of_point_eq (g := g) R.continuous fun _ ↦ rfl
  have h₂ := isSymplecticFrame_of_point_eq (g := g) Γ.continuous hRΓ
  have hper : (Γ 0).transition (R 0) = (Γ 1).transition (R 1) := by simp
  let A := transitionLoop (χ := fun t ↦ (R t).frame) (χ' := fun t ↦ (Γ t).frame) h₁.continuous
    h₂.continuous hper
  have hA (t : 𝕀) (v : W) : A t v = (R t).frame.symm ((Γ t).frame v) :=
    transitionLoop_apply h₁.continuous h₂.continuous hper t v
  refine ⟨A.toCircle, fun w u v ↦ ?_, ?_, fun t ↦ ext fun v ↦ ?_⟩
  · obtain ⟨t, rfl⟩ := unitToCircle_surjective w
    rw [A.toCircle_unitToCircle]
    exact apply_transitionLoop_apply h₁ h₂ hper t u v
  · rw [← unitToCircle_zero, A.toCircle_unitToCircle]
    ext v
    have hr : (Γ 0).transition (R 0) = r.transition r := by simp
    exact (hA 0 v).trans (congrArg (fun e : W ≃L[ℝ] W ↦ e v) (hr.trans r.transition_self))
  · rw [totalSpaceMk_twist_frame_apply]
    refine TotalSpace.ext (hRΓ t).symm (heq_of_eq ?_)
    rw [A.toCircle_unitToCircle, hA]
    exact ((R t).frame.apply_symm_apply _).symm

end ConleyZehnder

/-! ### Lifting discs to the space of symplectic frames -/

section Lift

local notation "𝕀" => unitInterval

variable [FiniteDimensional ℝ W] [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M]

/-- **Frames over families of discs.** Let `h` be a continuous family of maps of the unit square
into `M`, parametrized by a contractible paracompact R₁ space `Λ`, all with the value `x` on the
three edges `r = 1`, `t = 0`, `t = 1`. For every symplectic frame `p` at `x`, the family lifts to a
continuous family of maps into the space of symplectic frames, all with the value `p` on these
edges. -/
theorem IsNondegenerate.exists_symplecticFrameSpace_lift_eq_on_edges (hσ : σ.IsNondegenerate)
    {Λ : Type*} [TopologicalSpace Λ] [R1Space Λ] [ParacompactSpace Λ] [ContractibleSpace Λ]
    {h : Λ × 𝕀 × 𝕀 → M} (hh : Continuous h) (p : SymplecticFrameSpace σ ω₀)
    (hp : ∀ μ z, (z.1 = 1 ∨ z.2 = 0 ∨ z.2 = 1) → h (μ, z) = p.point) :
    ∃ L : Λ × 𝕀 × 𝕀 → SymplecticFrameSpace σ ω₀, Continuous L ∧ (∀ q, h q = (L q).point) ∧
      ∀ μ z, (z.1 = 1 ∨ z.2 = 0 ∨ z.2 = 1) → L (μ, z) = p := by
  obtain ⟨ρ, hρ, hρmem, hρeq⟩ := exists_edgeRetraction
  obtain ⟨ψ, hψ⟩ := hσ.exists_isSymplecticFrame (ω₀ := ω₀)
    (p.frame.toLinearEquiv.finrank_eq : finrank ℝ W = finrank ℝ E) hh
  -- The change of frame `A q` from `ψ` at the retraction of `q` to `p`.
  obtain ⟨A, hA, hAp⟩ := exists_continuous_frame_apply_eq_of_comp_eq_const hψ.continuous
    (ρ := fun q : Λ × 𝕀 × 𝕀 ↦ (q.1, ρ q.2)) (by fun_prop)
    (fun q ↦ hp _ _ (hρmem q.2)) p.frame
  have hAω (q u v) : ω₀ (A q u) (A q v) = ω₀ u v := by
    -- `A q` carries `p` to the frame `ψ` at the retraction of `q`, which is symplectic.
    obtain ⟨hpt, hu⟩ := TotalSpace.ext_iff.1 (hAp q u)
    obtain ⟨-, hv⟩ := TotalSpace.ext_iff.1 (hAp q v)
    have hu' : (ψ (q.1, ρ q.2) (A q u) : E) = p.frame u := eq_of_heq hu
    have hv' : (ψ (q.1, ρ q.2) (A q v) : E) = p.frame v := eq_of_heq hv
    have hpt' : h (q.1, ρ q.2) = p.point := hpt
    rw [← hψ.apply_apply (q.1, ρ q.2), ← p.eval₂_frame u v, hu', hv', hpt']
  refine ⟨_, (hψ.trans_of_continuous hA hAω).continuous_mk, fun _ ↦ rfl,
    fun μ z hz ↦ SymplecticFrameSpace.ext fun v ↦ ?_⟩
  have h := hAp (μ, z) v
  dsimp only at h
  rw [hρeq z hz] at h
  exact h

variable {x : M} {γ : Ω M x}

/-- **Discs lift to the space of symplectic frames.** Every disc `d` bounding a loop `γ` at `x`,
written as a path in the loop space of `M` from `γ` to the constant loop, lifts, for every
symplectic frame `p` at `x`, to a path from a loop at `p` to the constant loop in the loop space of
the space of symplectic frames. -/
theorem IsNondegenerate.exists_symplecticFrameSpace_lift_disc (hσ : σ.IsNondegenerate)
    (d : Path γ (Path.refl x)) (p : SymplecticFrameSpace σ ω₀) (hp : x = p.point) :
    ∃ (Γ : Ω (SymplecticFrameSpace σ ω₀) p) (D : Path Γ (Path.refl p)),
      ∀ r t, d r t = (D r t).point := by
  have hdc : Continuous fun q : Unit × 𝕀 × 𝕀 ↦ d q.2.1 q.2.2 := by fun_prop
  obtain ⟨L, hL, hLh, hLp⟩ := hσ.exists_symplecticFrameSpace_lift_eq_on_edges hdc p fun _ z hz ↦ by
    rcases hz with h | h | h <;> simp [h, hp]
  let Γ : Ω (SymplecticFrameSpace σ ω₀) p :=
    ⟨⟨fun t ↦ L ((), 0, t), by fun_prop⟩, hLp _ _ (Or.inr (Or.inl rfl)),
      hLp _ _ (Or.inr (Or.inr rfl))⟩
  have h₁ (t : 𝕀) : L ((), 1, t) = Path.refl p t := hLp _ _ (Or.inl rfl)
  refine ⟨Γ, Path.ofContinuousFamily (fun r t ↦ L ((), r, t)) (by fun_prop)
    (fun r ↦ hLp _ _ (Or.inr (Or.inl rfl))) (fun r ↦ hLp _ _ (Or.inr (Or.inr rfl)))
    (fun t ↦ rfl) h₁, fun r t ↦ ?_⟩
  rw [Path.ofContinuousFamily_apply]
  exact hLh ((), r, t)

end Lift

end TauCeti.SmoothTwoForm
