/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.Grading
public import TauCeti.Geometry.Symplectic.Manifold.ConleyZehnder.FrameSpace
import Mathlib.Analysis.Convex.Contractible
import TauCeti.Geometry.Symplectic.Floer.Cap.Smoothing
import TauCeti.Geometry.Symplectic.WittExtension
import TauCeti.Topology.Homotopy.Extension.Cube

/-!
# The Conley–Zehnder index of a cap in a frame over a continuous disc

Let `γ` be a loop in a symplectic manifold `(M, σ)` and `Φ(t) : T_(γ 0) M ≃ T_(γ t) M` a continuous
family of linear maps preserving `σ`, such as the linearized flow along a Hamiltonian orbit. The
Conley–Zehnder index of `Φ` at a raw cap `D` of `γ` (`TauCeti.Floer.RawCap.conleyZehnderIndex`) is
defined through smooth caps and frames over them. Constructions of caps, such as gluing discs along
a pair of pants, produce discs which are only continuous. This file computes the index from such a
disc: it is the index of `Φ` read along `γ` in the restriction of any continuous symplectic frame
over any continuous disc `d` in the class `D`, constant on the edges of the square which `d` sends
to the base point (`TauCeti.Floer.RawCap.conleyZehnderIndex_fromPath_mk_eq`).

A symplectic frame over a disc in `M` is a disc in the space of symplectic frames
`TauCeti.SmoothTwoForm.SymplecticFrameSpace` which projects to it. With discs written as paths in
the loop space from `γ` to the constant loop, the condition on the edges says that the lifted disc
is again such a path, from a loop of frames `Γ` over `γ` to the constant loop. Every disc has such a
lift, starting at any prescribed frame at the base point (`TauCeti.Floer.exists_path_lift`), and so
does every family of discs over a contractible space of parameters
(`TauCeti.Floer.exists_continuous_lift_eq_on_edges`).

## Main results

* `TauCeti.Floer.exists_continuous_lift_eq_on_edges`: symplectic frames over families of discs.
* `TauCeti.Floer.exists_path_lift`: discs lift to the space of symplectic frames.
* `TauCeti.Floer.RawCap.conleyZehnderIndex_fromPath_mk_eq`: the index of a raw cap in a frame over
  a continuous disc.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS (2012),
  Section 12.1 (the grading of capped periodic orbits).
-/

public section

noncomputable section

open Bundle Module Set CategoryTheory Topology
open scoped Manifold ContDiff Topology.Homotopy

namespace TauCeti

open SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {σ : SmoothTwoForm I M}
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {ω₀ : SymplecticForm W}

local notation "𝕀" => unitInterval

namespace Floer

/-- A retraction of the unit square onto its three edges `r = 1`, `t = 0` and `t = 1`. -/
private theorem exists_edgeRetraction :
    ∃ ρ : 𝕀 × 𝕀 → 𝕀 × 𝕀, Continuous ρ ∧ (∀ z, (ρ z).1 = 1 ∨ (ρ z).2 = 0 ∨ (ρ z).2 = 1) ∧
      ∀ z, (z.1 = 1 ∨ z.2 = 0 ∨ z.2 = 1) → ρ z = z := by
  obtain ⟨r, hr, hr'⟩ := hasHomotopyExtensionProperty_zero_one.exists_retraction
  refine ⟨fun z ↦ (unitInterval.symm (r (unitInterval.symm z.1, z.2)).1,
    (r (unitInterval.symm z.1, z.2)).2), by fun_prop, fun z ↦ ?_, fun z hz ↦ ?_⟩
  · have h := mem_cylinderExtensionDomain_iff.1 (hr (unitInterval.symm z.1, z.2))
    exact h.imp (fun h ↦ by simp [h]) id
  · have h : (unitInterval.symm z.1, z.2) ∈ cylinderExtensionDomain ({0, 1} : Set 𝕀) :=
      mem_cylinderExtensionDomain_iff.2 (hz.imp (fun h ↦ by simp [h]) id)
    simp [hr' _ h]

variable [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M]

/-- **Frames over families of discs.** Let `h` be a continuous family of maps of the unit square
into `M`, parametrized by a contractible space `Λ`, all with the value `x` on the three edges
`r = 1`, `t = 0`, `t = 1`. For every symplectic frame `p` at `x`, the family lifts to a continuous
family of maps into the space of symplectic frames, all with the value `p` on these edges. -/
theorem exists_continuous_lift_eq_on_edges (hσ : σ.IsNondegenerate) {Λ : Type*}
    [TopologicalSpace Λ] [R1Space Λ] [ParacompactSpace Λ]
    [ContractibleSpace Λ] {h : Λ × 𝕀 × 𝕀 → M} (hh : Continuous h)
    (p : SymplecticFrameSpace σ ω₀)
    (hp : ∀ μ z, (z.1 = 1 ∨ z.2 = 0 ∨ z.2 = 1) → h (μ, z) = p.point) :
    ∃ L : Λ × 𝕀 × 𝕀 → SymplecticFrameSpace σ ω₀, Continuous L ∧ (∀ q, h q = (L q).point) ∧
      ∀ μ z, (z.1 = 1 ∨ z.2 = 0 ∨ z.2 = 1) → L (μ, z) = p := by
  obtain ⟨ρ, hρ, hρmem, hρeq⟩ := exists_edgeRetraction
  have : ContractibleSpace 𝕀 := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  obtain ⟨ψ, hψ⟩ := hσ.exists_isSymplecticFrame (ω₀ := ω₀)
    (p.frame.toLinearEquiv.finrank_eq : finrank ℝ W = finrank ℝ E) hh
  have hx (q : Λ × 𝕀 × 𝕀) : h (q.1, ρ q.2) = p.point := hp _ _ (hρmem _)
  -- The change of frame from the frame at the retraction of a point to `p`.
  let A (q : Λ × 𝕀 × 𝕀) : W ≃L[ℝ] W :=
    ContinuousLinearEquiv.trans (M₂ := E) p.frame
      (ContinuousLinearEquiv.symm (M₂ := E) (ψ (q.1, ρ q.2)))
  have hψρ := hψ.comp (g := fun q : Λ × 𝕀 × 𝕀 ↦ (q.1, ρ q.2)) (by fun_prop)
  have hpc : IsSymplecticFrame σ ω₀ (fun q : Λ × 𝕀 × 𝕀 ↦ h (q.1, ρ q.2)) fun _ ↦ p.frame :=
    SymplecticFrameSpace.isSymplecticFrame_of_point_eq (f := fun _ ↦ p) continuous_const hx
  have hA : Continuous fun q ↦ (A q : W →L[ℝ] W) :=
    continuous_trans_symm_of_continuous_frame (f := fun q : Λ × 𝕀 × 𝕀 ↦ h (q.1, ρ q.2))
      (φ := fun _ ↦ p.frame) (ψ := fun q ↦ ψ (q.1, ρ q.2)) hpc.continuous hψρ.continuous
  have hAω (q u v) : ω₀ (A q u) (A q v) = ω₀ u v := hpc.apply_trans_symm_apply hψρ q u v
  refine ⟨_, (hψ.trans_of_continuous hA hAω).continuous_mk, fun _ ↦ rfl,
    fun μ z hz ↦ SymplecticFrameSpace.ext fun v ↦ ?_⟩
  refine TotalSpace.ext (hp μ z hz) (heq_of_eq ?_)
  have h : A (μ, z) v = (ψ (μ, z)).symm (p.frame v) := by
    change (ψ (μ, ρ z)).symm (p.frame v) = _
    rw [hρeq z hz]
  rw [ContinuousLinearEquiv.trans_apply, h]
  exact (ψ (μ, z)).apply_symm_apply _

variable {x : M} {γ : Ω M x}

/-- **Discs lift to the space of symplectic frames.** Every path `d` in the loop space of `M` at `x`
from a loop `γ` to the constant loop lifts, for every symplectic frame `p` at `x`, to a path from a
loop at `p` to the constant loop in the loop space of the space of symplectic frames. -/
theorem exists_path_lift (hσ : σ.IsNondegenerate) (d : Path γ (Path.refl x))
    (p : SymplecticFrameSpace σ ω₀) (hp : x = p.point) :
    ∃ (Γ : Ω (SymplecticFrameSpace σ ω₀) p) (D : Path Γ (Path.refl p)),
      ∀ r t, d r t = (D r t).point := by
  have hdc : Continuous fun q : Unit × 𝕀 × 𝕀 ↦ d q.2.1 q.2.2 := by fun_prop
  obtain ⟨L, hL, hLh, hLp⟩ := exists_continuous_lift_eq_on_edges hσ hdc p fun _ z hz ↦ by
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

variable {Φ : ∀ t, TangentSpace I (γ 0) ≃L[ℝ] TangentSpace I (γ t)}

/-- **A symplectic frame over a smooth cap, as a lift to the space of symplectic frames.** A smooth
based cap `u` of `γ` lifts to a continuous map `K` of the unit square into the space of symplectic
frames, for every model `(W, ω₀)` of the dimension of `M`, which is constant on the edges `s = 1`,
`t = 0`, `t = 1`; and the index of `u` is the index read along `γ` in the frames `K (0, t)`. -/
private theorem IsSmoothBasedCap.exists_lift (hσ : σ.IsNondegenerate) {u : ℝ × ℝ → M}
    (hu : IsSmoothBasedCap I γ u) (hW : finrank ℝ W = finrank ℝ E)
    (hΦ : Continuous fun q : 𝕀 × TangentSpace I (γ 0) ↦
      (⟨γ q.1, Φ q.1 q.2⟩ : TangentBundle I M))
    (hΦσ : ∀ t u v, σ.eval₂ (γ t) (Φ t u) (Φ t v) = σ.eval₂ (γ 0) u v) :
    ∃ (K : 𝕀 × 𝕀 → SymplecticFrameSpace σ ω₀) (hK : Continuous K)
      (hKγ : ∀ t, γ t = (K (0, t)).point), (∀ z : 𝕀 × 𝕀, (K z).point = u (z.1, z.2)) ∧
      (∀ z, (z.1 = 1 ∨ z.2 = 0 ∨ z.2 = 1) → K z = K (1, 0)) ∧
      hu.conleyZehnderIndex hσ hΦ hΦσ =
        frameConleyZehnderIndex ω₀ (SymplecticFrameSpace.isSymplecticFrame_of_point_eq (g := γ)
          (f := fun t ↦ K (0, t)) (hK.comp (by fun_prop)) hKγ) hΦ hΦσ := by
  have : Fact _ := ⟨hσ.two_mul_finrank_euclideanSpace x⟩
  obtain ⟨J, hJ⟩ := hσ.exists_compatible
  obtain ⟨χ, hχ, -, hχ₀⟩ := hu.exists_unitary_isSymplecticFrame_eq_on_edges
    (G := EuclideanSpace ℂ (Fin (finrank ℝ E / 2))) hJ
  obtain ⟨e, he⟩ := SymplecticForm.exists_isSymplectomorphism ω₀ (imInnerSymplecticForm _)
    (hW.trans (χ (0, 0)).toLinearEquiv.finrank_eq.symm)
  have hχe := hχ.trans e.toContinuousLinearEquiv fun v w ↦ he.apply v w
  let K (z : 𝕀 × 𝕀) : SymplecticFrameSpace σ ω₀ := ⟨_, _, hχe.apply_apply (z.1, z.2)⟩
  have hux (z : 𝕀 × 𝕀) (hz : z.1 = 1 ∨ z.2 = 0 ∨ z.2 = 1) : u (z.1, z.2) = x := by
    rw [← hu.toPath_apply z.1 z.2]
    rcases hz with h | h | h <;> simp [h]
  refine ⟨K, hχe.continuous_mk.comp (by fun_prop), fun t ↦ (hu.apply_zero t).symm, fun _ ↦ rfl,
    fun z hz ↦ ?_,
    hu.conleyZehnderIndex_eq hσ hχe (fun s t hs ht hst v ↦ hχ₀ s t hs ht hst (e v)) hΦ hΦσ⟩
  have hz' : (z.1 : ℝ) = 1 ∨ (z.2 : ℝ) = 0 ∨ (z.2 : ℝ) = 1 := by simpa using hz
  exact SymplecticFrameSpace.ext fun v ↦ TotalSpace.ext
    ((hux z hz).trans (hux (1, 0) (Or.inl rfl)).symm)
    (heq_of_eq (hχ₀ z.1 z.2 z.1.property z.2.property hz' (e v)))

variable [I.Boundaryless]

/-- **The index of a raw cap in a frame over a continuous disc.** Let `d` be a disc bounding a loop
`γ` which has a smooth based cap, as a path in the loop space from `γ` to the constant loop, and let
`D` be a symplectic frame over `d`: a path in the loop space of the space of symplectic frames, from
a loop `Γ` over `γ` to the constant loop, projecting to `d`. Then the Conley–Zehnder index of a
family `Φ` at the raw cap of `d` is the index of `Φ` read along `γ` in the frames `Γ`. -/
theorem RawCap.conleyZehnderIndex_fromPath_mk_eq (hσ : σ.IsNondegenerate)
    (hcap : ∃ u, IsSmoothBasedCap I γ u) {p : SymplecticFrameSpace σ ω₀}
    {Γ : Ω (SymplecticFrameSpace σ ω₀) p} {d : Path γ (Path.refl x)} (D : Path Γ (Path.refl p))
    (hD : ∀ r t, d r t = (D r t).point) (hγ : ∀ t, γ t = (Γ t).point)
    (hΦ : Continuous fun q : 𝕀 × TangentSpace I (γ 0) ↦
      (⟨γ q.1, Φ q.1 q.2⟩ : TangentBundle I M))
    (hΦσ : ∀ t u v, σ.eval₂ (γ t) (Φ t u) (Φ t v) = σ.eval₂ (γ 0) u v) :
    conleyZehnderIndex hσ hcap hΦ hΦσ
        (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk d)) =
      frameConleyZehnderIndex ω₀
        (SymplecticFrameSpace.isSymplecticFrame_of_point_eq (g := γ) Γ.continuous hγ) hΦ hΦσ := by
  -- A smooth based cap `u` in the class of `d`, and a homotopy `h` from it to `d`.
  obtain ⟨-, g, hg, hgp, hgγ⟩ := exists_isSmoothBasedCap_iff.1 hcap
  obtain ⟨u, hu, hud⟩ := RawCap.exists_isSmoothBasedCap_homotopyClass_eq hg hgp hgγ
    (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk d))
  rw [← hud, conleyZehnderIndex_homotopyClass]
  rw [IsSmoothBasedHomotopy.homotopyClass_def] at hud
  obtain ⟨h⟩ : Path.Homotopic hu.toPath d := Path.Homotopic.Quotient.eq.1 hud
  have hx : x = p.point := by simpa using hD 1 0
  -- A symplectic frame over the homotopy, constant on the edges.
  have hhc : Continuous fun q : 𝕀 × 𝕀 × 𝕀 ↦ h (q.1, q.2.1) q.2.2 := by fun_prop
  have : ContractibleSpace 𝕀 := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  obtain ⟨L, hL, hLh, hLp⟩ := exists_continuous_lift_eq_on_edges hσ hhc p fun s z hz ↦ by
    rcases hz with hz | hz | hz <;> simp [hz, hx]
  -- A symplectic frame over `u`, constant on the edges.
  obtain ⟨K, hK, hKγ, hKu, hKe, hidx⟩ := hu.exists_lift (ω₀ := ω₀) hσ
    (p.frame.toLinearEquiv.finrank_eq) hΦ hΦσ
  rw [hidx]
  -- The two frames over `u`, the two frames over `d`, and the frame over the homotopy give the
  -- same index along `γ`.
  let L₀ (s : 𝕀) (t : 𝕀) : SymplecticFrameSpace σ ω₀ := L (s, 0, t)
  have hLγ (s t : 𝕀) : γ t = (L₀ s t).point := by simpa using hLh (s, 0, t)
  have hu₀ (s t : 𝕀) : u (s, t) = (L (0, s, t)).point := by
    rw [← hLh, h.apply_zero]
    exact (hu.toPath_apply s t).symm
  calc
    _ = frameConleyZehnderIndex ω₀ (SymplecticFrameSpace.isSymplecticFrame_of_point_eq (g := γ)
          (f := L₀ 0) (by fun_prop) (hLγ 0)) hΦ hΦσ :=
      frameConleyZehnderIndex_eq_of_square_lift (Γ' := fun t ↦ K (0, t)) (by fun_prop)
        (by fun_prop) (hLγ 0) hKγ (K := fun z ↦ L (0, z)) (K' := K) (by fun_prop) hK
        (fun z ↦ (hu₀ _ _).symm.trans (hKu z).symm) (fun _ ↦ rfl) (fun _ ↦ rfl)
        (by simp [hLp]) (by simp [hKe]) (by simp [hLp]) (by simp [hKe]) hΦ hΦσ
    _ = frameConleyZehnderIndex ω₀ (SymplecticFrameSpace.isSymplecticFrame_of_point_eq (g := γ)
          (f := L₀ 1) (by fun_prop) (hLγ 1)) hΦ hΦσ :=
      frameConleyZehnderIndex_eq_of_homotopy_lift (K := L₀) (by fun_prop) hLγ
        (by simp [L₀, hLp]) hΦ hΦσ
    _ = _ := (frameConleyZehnderIndex_eq_of_square_lift (by fun_prop) Γ.continuous (hLγ 1) hγ
        (K := fun z ↦ L (1, z)) (K' := fun z ↦ D z.1 z.2) (by fun_prop) (by fun_prop)
        (fun z ↦ (hLh _).symm.trans (by simp [hD])) (fun _ ↦ rfl) (by simp) (by simp [hLp])
        (by simp) (by simp [hLp]) (by simp) hΦ hΦσ).symm

end Floer

end TauCeti
