/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.Grading
public import TauCeti.Geometry.Symplectic.Floer.Cap.Plane.Basic
import TauCeti.Geometry.Symplectic.Floer.Cap.FramedCap
import TauCeti.Geometry.Symplectic.Manifold.ConleyZehnder.FrameSpace
import TauCeti.Topology.FiberBundle.Separation

/-!
# The Conley–Zehnder index of the cap of a plane

Let `u : ℂ → M` be a continuous map of a PSS plane into a symplectic manifold `(M, σ)`, whose end
loops converge to a loop `γ`, and let `Φ(t) : T_(γ 0) M ≃ T_(γ t) M` be a continuous family of
linear maps preserving `σ`, such as the linearized flow along a Hamiltonian orbit. The plane is
itself a cap of `γ` (`TauCeti.Floer.PSSPlane.rawCap`). This file proves that the Conley–Zehnder
index of `Φ` at this cap is the index of `Φ` read along `γ` in the limit `ρ` of any symplectic frame
of `u^* TM` over the whole plane which converges along the end
(`TauCeti.Floer.PSSPlane.conleyZehnderIndex_rawCap`,
`TauCeti.Floer.PSSPlane.conleyZehnderIndex_capClass`).

The frame is a lift of `u` to the space of symplectic frames
`TauCeti.SmoothTwoForm.SymplecticFrameSpace`, a map of the plane whose end loops converge to the
loop of frames `ρ`. The cap of the lift is a disc of frames over the cap of `u`, which computes the
index (`TauCeti.Floer.RawCap.conleyZehnderIndex_fromPath_mk_eq`).

## Main results

* `TauCeti.Floer.PSSPlane.conleyZehnderIndex_rawCap`: the index of the raw cap of a plane in a
  frame over the plane.
* `TauCeti.Floer.PSSPlane.conleyZehnderIndex_capClass`: the same for its cap class.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  planes of the PSS maps as caps of their limit orbits.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS (2012),
  Section 12.1 (the grading of capped periodic orbits).
-/

public section

noncomputable section

open Bundle Filter Set CategoryTheory AlgebraicTopology HomotopyGroup
open scoped Manifold Topology Topology.Homotopy

namespace TauCeti.Floer.PSSPlane

open SmoothTwoForm

local notation "𝕀" => unitInterval

section Raw

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
  {σ : SmoothTwoForm I M}
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {ω₀ : SymplecticForm W} {u : ℝ × ℝ → M} {y : M} {γ : Path y y}

/-- **The index of the raw cap of a plane.** Let `u` be a continuous map of a PSS plane into a
symplectic manifold whose end loops converge to a loop `γ` with a smooth based cap, let `χ` be a
symplectic frame along `u` over the whole plane which converges along the end to a symplectic frame
`ρ` along `γ`, and let `Φ` be a continuous family of linear symplectic maps along `γ`. Then the
Conley–Zehnder index of `Φ` at the raw cap of the plane is the index of `Φ` read in the frame
`ρ`. -/
theorem conleyZehnderIndex_rawCap (hσ : σ.IsNondegenerate) (p : PSSPlane) (hu : Continuous u)
    (hγ : ∀ t : 𝕀, Tendsto (p.endLoopMap u) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (hcap : ∃ w, IsSmoothBasedCap I γ w)
    {χ : ∀ z, W ≃L[ℝ] TangentSpace I (u z)} (hχ : IsSymplecticFrame σ ω₀ u χ)
    {ρ : ∀ t, W ≃L[ℝ] TangentSpace I (γ t)} (hρ : IsSymplecticFrame σ ω₀ γ ρ)
    (hχρ : ∀ (t : 𝕀) v, Tendsto (p.endLoopMap fun z ↦ (⟨u z, χ z v⟩ : TangentBundle I M))
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 ⟨γ t, ρ t v⟩))
    {Φ : ∀ t, TangentSpace I (γ 0) ≃L[ℝ] TangentSpace I (γ t)}
    (hΦ : Continuous fun q : 𝕀 × TangentSpace I (γ 0) ↦
      (⟨γ q.1, Φ q.1 q.2⟩ : TangentBundle I M))
    (hΦσ : ∀ t v w, σ.eval₂ (γ t) (Φ t v) (Φ t w) = σ.eval₂ (γ 0) v w) :
    RawCap.conleyZehnderIndex hσ hcap hΦ hΦσ (p.rawCap hu hγ) =
      frameConleyZehnderIndex ω₀ hρ hΦ hΦσ := by
  -- The frame is a lift `u'` of `u` to the space of symplectic frames, with end loops converging
  -- to the loop of frames `Γ`.
  let u' (z : ℝ × ℝ) : SymplecticFrameSpace σ ω₀ := ⟨u z, χ z, hχ.apply_apply z⟩
  have hu' : Continuous u' := hχ.continuous_mk
  let G (t : 𝕀) : SymplecticFrameSpace σ ω₀ := ⟨γ t, ρ t, hρ.apply_apply t⟩
  have hG (t : 𝕀) : Tendsto (p.endLoopMap u') (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (G t)) :=
    SymplecticFrameSpace.tendsto_nhds_iff.2 fun v ↦ (hχρ t v).congr fun z ↦ by
      rw [endLoopMap_apply, p.endLoopMap_apply u' z]
  have hG₁ : G 1 = G 0 := SymplecticFrameSpace.ext fun v ↦ by
    have hT : T2Space (TangentBundle I M) :=
      inferInstanceAs (T2Space (TotalSpace E (TangentSpace I : M → Type _)))
    have hmk (t : ℝ) : Tendsto (fun s : ℝ ↦ (s, t)) atTop (atTop ×ˢ 𝓝 t) :=
      tendsto_id.prodMk tendsto_const_nhds
    refine tendsto_nhds_unique ((hχρ 1 v).comp (hmk _)) (((hχρ 0 v).comp (hmk _)).congr fun s ↦ ?_)
    simpa using (p.periodic_endLoopMap (fun z ↦ (⟨u z, χ z v⟩ : TangentBundle I M)) s 0).symm
  let Γ : Path (G 0) (G 0) := ⟨⟨G, hρ.continuous_mk⟩, rfl, hG₁⟩
  -- The path of loops of the raw cap of `u` is the image of that of the raw cap of `u'`.
  have hD := RawCap.transportPath_apply_of_apply
    ⟨_, SymplecticFrameSpace.continuous_point (σ := σ) (ω₀ := ω₀)⟩
    (F := p.endLoopHomotopy hu hγ) (G := p.endLoopHomotopy (γ := Γ) hu' hG)
    (d := Path.refl _) (d' := Path.refl _)
    (p.endLoopHomotopy_apply_of_apply _ hu hγ hu' hG (fun _ ↦ rfl) fun _ ↦ rfl) fun _ _ ↦ rfl
  have h := RawCap.conleyZehnderIndex_fromPath_mk_eq hσ hcap (γ := γ) (Γ := Γ) _ hD
    (fun _ ↦ rfl) hΦ hΦσ
  rw [← RawCap.transportAlong_fromPath_mk_eq_transportPath] at h
  rw [rawCap_def]
  exact h

end Raw

section Spherical

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [T2Space M] [SigmaCompactSpace M]
  {σ : SmoothTwoForm I M}
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {ω₀ : SymplecticForm W}
  {ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {u : ℝ × ℝ → M} {y : M} {γ : Path y y}

/-- **The index of the cap class of a plane.** In the situation of
`TauCeti.Floer.PSSPlane.conleyZehnderIndex_rawCap`, the Conley–Zehnder index of `Φ` at the cap class
of the plane is the index of `Φ` read in the asymptotic frame `ρ`. -/
theorem conleyZehnderIndex_capClass (hσ : σ.IsNondegenerate)
    (hc : ∀ a, c (hurewiczIntHom M y 1 a) = hσ.firstChernHom y a) (p : PSSPlane)
    (hu : Continuous u)
    (hγ : ∀ t : 𝕀, Tendsto (p.endLoopMap u) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (hcap : ∃ w, IsSmoothBasedCap I γ w)
    {χ : ∀ z, W ≃L[ℝ] TangentSpace I (u z)} (hχ : IsSymplecticFrame σ ω₀ u χ)
    {ρ : ∀ t, W ≃L[ℝ] TangentSpace I (γ t)} (hρ : IsSymplecticFrame σ ω₀ γ ρ)
    (hχρ : ∀ (t : 𝕀) v, Tendsto (p.endLoopMap fun z ↦ (⟨u z, χ z v⟩ : TangentBundle I M))
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 ⟨γ t, ρ t v⟩))
    {Φ : ∀ t, TangentSpace I (γ 0) ≃L[ℝ] TangentSpace I (γ t)}
    (hΦ : Continuous fun q : 𝕀 × TangentSpace I (γ 0) ↦
      (⟨γ q.1, Φ q.1 q.2⟩ : TangentBundle I M))
    (hΦσ : ∀ t v w, σ.eval₂ (γ t) (Φ t v) (Φ t w) = σ.eval₂ (γ 0) v w) :
    SphericalCapClass.conleyZehnderIndex hσ hc hcap hΦ hΦσ (p.capClass ω c hu hγ) =
      frameConleyZehnderIndex ω₀ hρ hΦ hΦσ := by
  rw [capClass_def, SphericalCapClass.conleyZehnderIndex_mk]
  exact p.conleyZehnderIndex_rawCap hσ hu hγ hcap hχ hρ hχρ hΦ hΦσ

end Spherical

end TauCeti.Floer.PSSPlane
