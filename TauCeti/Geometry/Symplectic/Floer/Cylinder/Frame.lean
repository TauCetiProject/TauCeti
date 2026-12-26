/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.ConleyZehnder.FrameSpace
public import TauCeti.Topology.Homotopy.CylinderLoops
import TauCeti.Topology.FiberBundle.Separation

/-!
# Symplectic frames along a cylinder

Let `(M, σ)` be a symplectic manifold and `u : ℝ × ℝ → M` a map with `u(s, 0) = u(s, 1)`, such as a
map of the cylinder read on its universal cover, whose loops `t ↦ u(s, t)` converge to loops `γ₀` as
`s → -∞` and `γ₁` as `s → ∞`. A symplectic frame along `u` with asymptotic frames
(`TauCeti.Floer.IsAsymptoticCylinderFrame`) is a continuous family of isomorphisms
`F z : W ≃ T_(u z) M` carrying a symplectic form `ω₀` of the model to `σ`, which agrees on the two
edges `t = 0` and `t = 1` and converges at the two ends to symplectic frames `ρ₀` along `γ₀` and
`ρ₁` along `γ₁`. Cauchy–Riemann operators along `u` are read in such frames, and their indices are
expressed through Conley–Zehnder indices read in `ρ₀` and `ρ₁`.

This file gives the basic consequences of the definition: the asymptotic frames are periodic, and
the loops of `u` converge to the asymptotic loops in `C(I, M)`, so that `u` sweeps out a free
homotopy of loops `TauCeti.cylinderLoopHomotopy` from `γ₁` to `γ₀`. Such a frame is a lift of `u` to
the space of symplectic frames `TauCeti.SmoothTwoForm.SymplecticFrameSpace`, whose loops converge to
the loops of asymptotic frames.

## Main definitions and results

* `TauCeti.Floer.IsAsymptoticCylinderFrame`: symplectic frames along a cylinder with asymptotic
  frames.
* `TauCeti.Floer.IsAsymptoticCylinderFrame.tendsto_cylinderLoops_atBot`,
  `TauCeti.Floer.IsAsymptoticCylinderFrame.tendsto_cylinderLoops_atTop`: the loops of the
  cylinder converge to the asymptotic loops.
* `TauCeti.Floer.IsAsymptoticCylinderFrame.exists_symplecticFrameSpace_lift`: such a frame as a
  lift to the space of symplectic frames.
-/

public section

noncomputable section

open Bundle Set Filter
open scoped Manifold Topology

namespace TauCeti.Floer

open SmoothTwoForm

local notation "𝕀" => unitInterval

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] {σ : SmoothTwoForm I M}
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {ω₀ : SymplecticForm W}
  {u : ℝ × ℝ → M} {y₀ y₁ : M} {γ₀ : Path y₀ y₀} {γ₁ : Path y₁ y₁}

variable (σ ω₀ u γ₀ γ₁) in
/-- A **symplectic frame along a cylinder with asymptotic frames.** For a map `u : ℝ × ℝ → M` with
asymptotic loops `γ₀` at `-∞` and `γ₁` at `∞`, this is a symplectic frame `F z : W ≃ T_(u z) M`
along `u` which agrees on the edges `t = 0` and `t = 1` and whose values at every vector converge,
jointly with the angle `t` in the unit interval, to those of a symplectic frame `ρ₀` along `γ₀` as
`s → -∞` and of a symplectic frame `ρ₁` along `γ₁` as `s → ∞`. -/
structure IsAsymptoticCylinderFrame (F : ∀ z, W ≃L[ℝ] TangentSpace I (u z))
    (ρ₀ : ∀ t, W ≃L[ℝ] TangentSpace I (γ₀ t)) (ρ₁ : ∀ t, W ≃L[ℝ] TangentSpace I (γ₁ t)) :
    Prop where
  /-- The frame is a symplectic frame along the map. -/
  isSymplecticFrame : IsSymplecticFrame σ ω₀ u F
  /-- The frame, and with it the map, agrees on the two edges of the strip `ℝ × [0, 1]`. -/
  apply_zero_eq_apply_one : ∀ s v,
    (⟨u (s, 0), F (s, 0) v⟩ : TangentBundle I M) = ⟨u (s, 1), F (s, 1) v⟩
  /-- The asymptotic frame at `-∞` is a symplectic frame along the asymptotic loop. -/
  isSymplecticFrame_atBot : IsSymplecticFrame σ ω₀ γ₀ ρ₀
  /-- The asymptotic frame at `∞` is a symplectic frame along the asymptotic loop. -/
  isSymplecticFrame_atTop : IsSymplecticFrame σ ω₀ γ₁ ρ₁
  /-- The frame converges to the asymptotic frame as `s → -∞`. -/
  tendsto_atBot : ∀ (t : 𝕀) v,
    Tendsto (fun z : ℝ × 𝕀 ↦ (⟨u (z.1, z.2), F (z.1, z.2) v⟩ : TangentBundle I M))
      (atBot ×ˢ 𝓝 t) (𝓝 ⟨γ₀ t, ρ₀ t v⟩)
  /-- The frame converges to the asymptotic frame as `s → ∞`. -/
  tendsto_atTop : ∀ (t : 𝕀) v,
    Tendsto (fun z : ℝ × 𝕀 ↦ (⟨u (z.1, z.2), F (z.1, z.2) v⟩ : TangentBundle I M))
      (atTop ×ˢ 𝓝 t) (𝓝 ⟨γ₁ t, ρ₁ t v⟩)

namespace IsAsymptoticCylinderFrame

variable {F : ∀ z, W ≃L[ℝ] TangentSpace I (u z)} {ρ₀ : ∀ t, W ≃L[ℝ] TangentSpace I (γ₀ t)}
  {ρ₁ : ∀ t, W ≃L[ℝ] TangentSpace I (γ₁ t)}

/-- A map which carries a frame along a cylinder is continuous. -/
theorem continuous_map (hF : IsAsymptoticCylinderFrame σ ω₀ u γ₀ γ₁ F ρ₀ ρ₁) : Continuous u :=
  (FiberBundle.continuous_proj E (TangentSpace I : M → Type _)).comp
    (hF.isSymplecticFrame.continuous.comp (Continuous.prodMk_left (0 : W)))

/-- A map which carries a frame along a cylinder agrees on the edges `t = 0` and `t = 1`. -/
theorem map_zero_eq_map_one (hF : IsAsymptoticCylinderFrame σ ω₀ u γ₀ γ₁ F ρ₀ ρ₁) (s : ℝ) :
    u (s, 0) = u (s, 1) :=
  congrArg TotalSpace.proj (hF.apply_zero_eq_apply_one s 0)

/-- The loops of a map which carries a frame along a cylinder converge to the asymptotic loop at
`-∞`. -/
theorem tendsto_cylinderLoops_atBot (hF : IsAsymptoticCylinderFrame σ ω₀ u γ₀ γ₁ F ρ₀ ρ₁) :
    Tendsto (cylinderLoops u hF.continuous_map) atBot (𝓝 γ₀.toContinuousMap) :=
  tendsto_cylinderLoops_of_forall_tendsto _ fun t ↦
    ((FiberBundle.continuous_proj E (TangentSpace I : M → Type _)).tendsto _).comp
      (hF.tendsto_atBot t 0)

/-- The loops of a map which carries a frame along a cylinder converge to the asymptotic loop at
`∞`. -/
theorem tendsto_cylinderLoops_atTop (hF : IsAsymptoticCylinderFrame σ ω₀ u γ₀ γ₁ F ρ₀ ρ₁) :
    Tendsto (cylinderLoops u hF.continuous_map) atTop (𝓝 γ₁.toContinuousMap) :=
  tendsto_cylinderLoops_of_forall_tendsto _ fun t ↦
    ((FiberBundle.continuous_proj E (TangentSpace I : M → Type _)).tendsto _).comp
      (hF.tendsto_atTop t 0)

/-- Limits of a frame along a cylinder at the angles `0` and `1` agree. -/
private theorem totalSpaceMk_eq_of_tendsto [T2Space M]
    (hF : IsAsymptoticCylinderFrame σ ω₀ u γ₀ γ₁ F ρ₀ ρ₁) {l : Filter ℝ} [l.NeBot] {v : W}
    {p : 𝕀 → TangentBundle I M}
    (h : ∀ t : 𝕀, Tendsto (fun z : ℝ × 𝕀 ↦ (⟨u (z.1, z.2), F (z.1, z.2) v⟩ : TangentBundle I M))
      (l ×ˢ 𝓝 t) (𝓝 (p t))) : p 0 = p 1 := by
  have hT : T2Space (TangentBundle I M) :=
    inferInstanceAs (T2Space (TotalSpace E (TangentSpace I : M → Type _)))
  have hmk (t : 𝕀) : Tendsto (fun s : ℝ ↦ (s, t)) l (l ×ˢ 𝓝 t) :=
    tendsto_id.prodMk tendsto_const_nhds
  refine tendsto_nhds_unique ((h 0).comp (hmk _)) (((h 1).comp (hmk _)).congr fun s ↦ ?_)
  simpa using (hF.apply_zero_eq_apply_one s v).symm

variable [T2Space M] in
/-- The asymptotic frame at `-∞` of a frame along a cylinder is periodic. -/
theorem totalSpaceMk_apply_zero_eq_apply_one_atBot
    (hF : IsAsymptoticCylinderFrame σ ω₀ u γ₀ γ₁ F ρ₀ ρ₁) (v : W) :
    (⟨γ₀ 0, ρ₀ 0 v⟩ : TangentBundle I M) = ⟨γ₀ 1, ρ₀ 1 v⟩ :=
  hF.totalSpaceMk_eq_of_tendsto (p := fun t ↦ ⟨γ₀ t, ρ₀ t v⟩) fun t ↦ hF.tendsto_atBot t v

variable [T2Space M] in
/-- The asymptotic frame at `∞` of a frame along a cylinder is periodic. -/
theorem totalSpaceMk_apply_zero_eq_apply_one_atTop
    (hF : IsAsymptoticCylinderFrame σ ω₀ u γ₀ γ₁ F ρ₀ ρ₁) (v : W) :
    (⟨γ₁ 0, ρ₁ 0 v⟩ : TangentBundle I M) = ⟨γ₁ 1, ρ₁ 1 v⟩ :=
  hF.totalSpaceMk_eq_of_tendsto (p := fun t ↦ ⟨γ₁ t, ρ₁ t v⟩) fun t ↦ hF.tendsto_atTop t v

variable [T2Space M] in
/-- **A frame along a cylinder as a lift to the space of symplectic frames.** A symplectic frame
along a cylinder `u` with asymptotic frames `ρ₀`, `ρ₁` gives a continuous lift `u'` of `u` to the
space of symplectic frames, with `u'(s, 0) = u'(s, 1)`, whose loops converge at the two ends to the
loops of frames `R₀`, `R₁` given by `ρ₀` and `ρ₁`. -/
theorem exists_symplecticFrameSpace_lift (hF : IsAsymptoticCylinderFrame σ ω₀ u γ₀ γ₁ F ρ₀ ρ₁) :
    ∃ (u' : ℝ × ℝ → SymplecticFrameSpace σ ω₀) (r₀ r₁ : SymplecticFrameSpace σ ω₀)
      (R₀ : Path r₀ r₀) (R₁ : Path r₁ r₁), (∀ z, u z = (u' z).point) ∧ Continuous u' ∧
      (∀ s, u' (s, 0) = u' (s, 1)) ∧
      (∀ t, R₀ t = ⟨γ₀ t, ρ₀ t, hF.isSymplecticFrame_atBot.apply_apply t⟩) ∧
      (∀ t, R₁ t = ⟨γ₁ t, ρ₁ t, hF.isSymplecticFrame_atTop.apply_apply t⟩) ∧
      (∀ t : 𝕀, Tendsto (fun z : ℝ × 𝕀 ↦ u' (z.1, z.2)) (atBot ×ˢ 𝓝 t) (𝓝 (R₀ t))) ∧
      ∀ t : 𝕀, Tendsto (fun z : ℝ × 𝕀 ↦ u' (z.1, z.2)) (atTop ×ˢ 𝓝 t) (𝓝 (R₁ t)) :=
  ⟨fun z ↦ ⟨u z, F z, hF.isSymplecticFrame.apply_apply z⟩, _, _,
    { toFun t := ⟨γ₀ t, ρ₀ t, hF.isSymplecticFrame_atBot.apply_apply t⟩
      continuous_toFun := hF.isSymplecticFrame_atBot.continuous_mk
      source' := rfl
      target' := SymplecticFrameSpace.ext fun v ↦
        (hF.totalSpaceMk_apply_zero_eq_apply_one_atBot v).symm },
    { toFun t := ⟨γ₁ t, ρ₁ t, hF.isSymplecticFrame_atTop.apply_apply t⟩
      continuous_toFun := hF.isSymplecticFrame_atTop.continuous_mk
      source' := rfl
      target' := SymplecticFrameSpace.ext fun v ↦
        (hF.totalSpaceMk_apply_zero_eq_apply_one_atTop v).symm },
    fun _ ↦ rfl, hF.isSymplecticFrame.continuous_mk,
    fun s ↦ SymplecticFrameSpace.ext (hF.apply_zero_eq_apply_one s), fun _ ↦ rfl, fun _ ↦ rfl,
    fun t ↦ SymplecticFrameSpace.tendsto_nhds_iff.2 (hF.tendsto_atBot t),
    fun t ↦ SymplecticFrameSpace.tendsto_nhds_iff.2 (hF.tendsto_atTop t)⟩

end IsAsymptoticCylinderFrame

end TauCeti.Floer
