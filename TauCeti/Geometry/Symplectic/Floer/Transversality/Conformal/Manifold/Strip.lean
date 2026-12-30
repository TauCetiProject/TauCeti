/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Strip.Jet
public import TauCeti.Geometry.Symplectic.Floer.Transversality.Conformal.Manifold
import TauCeti.Geometry.Symplectic.Floer.Transversality.Conformal.Manifold.W1p

/-!
# Hamiltonian variations of Floer maps into a manifold on the strip

Let `u` be a map from the strip `ℝ × [0, 1]` to a manifold `M` with a nondegenerate two-form, and
let `Φ` be a frame along `u` modelled on a finite-dimensional complex inner product space `F`. Write
`D_u` for the operator on jets with coefficient field
`TauCeti.SmoothTwoForm.floerFrameConformalJetCoeff` for the weight `1`. When `Φ` is invertible,
differentiable and carries `i` to `J` along `u`, this is the linearized Floer operator along `u`
read in the frame (`TauCeti.SmoothTwoForm.apply_floerFrameConformalJetCoeff_jet`); the theorem here
does not need this.

* `TauCeti.SmoothTwoForm.IsNondegenerate.sup_span_frameHamiltonianVariationsOn_strip_eq_top`: a
  closed subspace of finite codimension in `Lᵖ(ℝ × [0, 1], F)`, `1 < p < ∞`, which contains `D_u ξ`
  for all `ξ` with compact support in the open strip `ℝ × (0, 1)`, spans the whole space together
  with the Hamiltonian variations supported near the graph of `u` over a nonempty open subset of the
  open strip.

No boundary or periodicity condition enters. The case of cylinders is in
`TauCeti.Geometry.Symplectic.Floer.Cylinder.Transversality`.

**Proof.** The strip measure is the area measure of the flat metric on the open strip, which is
connected, so the detection of the cokernel by Hamiltonian variations on open sets of the plane
(`TauCeti.Geometry.Symplectic.Floer.Transversality.Conformal.Manifold.W1p`) applies there.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Proposition 3.2.1 and Section 8.1.
* A. Floer, H. Hofer and D. Salamon, *Transversality in elliptic Morse theory for the symplectic
  action*, Duke Math. J. 80 (1995), 251–292.
-/

public section

noncomputable section

open Bundle Function MeasureTheory Set Filter
open TauCeti.StripSobolev (stripMeasure jet)
open scoped ENNReal Manifold Topology

namespace TauCeti.SmoothTwoForm.IsNondegenerate

attribute [local instance] InnerProductSpace.complexToReal

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M] [T2Space M] {ω : SmoothTwoForm I M} (hω : ω.IsNondegenerate)
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {J : ℝ × ℝ → ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x} {Ks Kt : ℝ × ℝ → M → ℝ}
  {u : ℝ × ℝ → M} {Φ : ∀ z, F →L[ℝ] TangentSpace I (u z)}
  (hM : MemLp (ω.floerFrameConformalJetCoeff cov (fun _ ↦ 1) J Ks Kt u Φ) ∞ stripMeasure)
  {O : Set (ℝ × ℝ)} (hO : IsOpen O) (hOne : O.Nonempty) (hOS : O ⊆ univ ×ˢ Ioo (0 : ℝ) 1)
  (hΦ : ∀ v, ContinuousOn (fun z ↦ (⟨u z, Φ z v⟩ : TangentBundle I M)) O)
  (hΦi : ∀ z ∈ O, (Φ z).IsInvertible) {W : Set ((ℝ × ℝ) × M)} (hW : ∀ z ∈ O, W ∈ 𝓝 (z, u z))

include hω hM hO hOne hOS hΦ hΦi hW

/-- **Hamiltonian variations span the cokernel of the linearized Floer operator on the strip.** Let
`1 < p < ∞`, let `u` be a map into a manifold with a nondegenerate two-form and `Φ` a frame along
`u`, and let `D_u` be the operator on jets with the coefficient field
`TauCeti.SmoothTwoForm.floerFrameConformalJetCoeff` for the weight `1`, assumed essentially bounded
on the strip `ℝ × [0, 1]`; it is the linearized Floer operator along `u` read in the frame when `Φ`
is invertible, differentiable and carries `i` to `J` along `u`
(`TauCeti.SmoothTwoForm.apply_floerFrameConformalJetCoeff_jet`). Let `S` be a closed subspace of
`Lᵖ(ℝ × [0, 1], F)` of finite codimension which contains `D_u ξ` for every `C²` map `ξ` with compact
support in the open strip `ℝ × (0, 1)`. Let the frame be continuous and invertible over a nonempty
open subset `O` of the open strip, and let `W` be a neighbourhood of the graph of `u` over `O`. Then
`S` and the Hamiltonian variations supported in `W` span `Lᵖ(ℝ × [0, 1], F)`.

No boundary or periodicity condition is imposed, so this applies to the cylinder and to the strip
with boundary conditions. -/
theorem sup_span_frameHamiltonianVariationsOn_strip_eq_top (hp : 1 < p) (hpt : p ≠ ∞)
    {S : Submodule ℝ (Lp F p stripMeasure)} (hSc : IsClosed (S : Set (Lp F p stripMeasure)))
    (hSf : S.CoFG)
    (hS : ∀ (ξ : ℝ × ℝ → F) (f : Lp (F × F × F) p stripMeasure), ContDiff ℝ 2 ξ →
      HasCompactSupport ξ → tsupport ξ ⊆ univ ×ˢ Ioo (0 : ℝ) 1 → f =ᵐ[stripMeasure] jet ξ →
        jetOperator p stripMeasure
          (ω.floerFrameConformalJetCoeff cov (fun _ ↦ 1) J Ks Kt u Φ) f ∈ S) :
    S ⊔ Submodule.span ℝ (ω.frameHamiltonianVariationsOn (univ ×ˢ Icc (0 : ℝ) 1) p Φ W) = ⊤ := by
  set Ω : Set (ℝ × ℝ) := univ ×ˢ Ioo (0 : ℝ) 1
  have hΩ : IsOpen Ω := isOpen_univ.prod isOpen_Ioo
  have hρ : ConformalSobolev.IsWeight Ω fun _ ↦ 1 :=
    ⟨hΩ, continuousOn_const, fun _ _ ↦ one_pos⟩
  -- The strip measure is the area measure of the flat metric on the open strip.
  have hμ : stripMeasure = ConformalSobolev.areaMeasure Ω fun _ ↦ 1 := by
    simp [ConformalSobolev.areaMeasure_def, StripSobolev.stripMeasure_eq_restrict_univ_prod_Ioo, Ω]
  have hvar : ω.frameHamiltonianVariationsOn (univ ×ˢ Icc (0 : ℝ) 1) p Φ W =
      {g : Lp F p stripMeasure | ∃ δK : ℝ × ℝ → M → ℝ,
        ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞) (uncurry δK) ∧
          HasCompactSupport (uncurry δK) ∧ tsupport (uncurry δK) ⊆ W ∧
            ∀ᵐ z ∂stripMeasure, Φ z (g z) = -ω.hamiltonianVectorField (δK z) (u z)} :=
    Set.ext fun _ ↦ mem_frameHamiltonianVariationsOn_iff
  rw [hvar]
  clear hvar
  generalize stripMeasure = μ at *
  subst hμ
  convert hω.sup_span_conformalFrameHamiltonianVariationsOn_eq_top_of_forall_toW1p_mem hM hO hOne
    hOS hΦ hΦi hW hp hpt hρ hΩ (isPreconnected_univ.prod isPreconnected_Ioo) Subset.rfl (by simp)
    hSc hSf fun ξ _ ↦ ?_ using 3
  · ext g
    simp [mem_conformalFrameHamiltonianVariationsOn_iff]
  · obtain ⟨hξ, hξc, hξΩ⟩ := ConformalSobolev.mem_testSection_iff.1 ξ.property
    refine hS ξ _ hξ hξc hξΩ ?_
    filter_upwards [ConformalSobolev.coeFn_jetLp p hρ ξ] with z hz
    simp [hz, ConformalSobolev.orthonormalJet_apply, StripSobolev.jet_apply]

end TauCeti.SmoothTwoForm.IsNondegenerate
