/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.CliffordProjection
public import TauCeti.Topology.VectorBundle.SpinStructure.Twist.Spinor
import Mathlib.LinearAlgebra.TensorProduct.Prod

/-!
# The twisted canonical `Spinᶜ` structure `s_ω ⊗ E`

Let `s` be a `Spinᶜ` structure of rank four and let `L` be a principal `U(1)`-bundle over the
same base, with Hermitian line `E = L ×_{U(1)} ℂ`. The positive half-spinors of the twist
`s ⊗ E = s.twist L` are `W⁺(s ⊗ E)_x ≃ W⁺(s)_x ⊗ E_x`
(`TauCeti.SpinCStructure.halfSpinorBundleTwistEquiv`). This file shows that the Seiberg–Witten
algebra of the twist is that of `s` on the first factor: the Clifford map
`C_x : ⋀² (E x) → End_ℂ (W⁺_x)` (`TauCeti.SpinCStructure.cliffordRestriction`) and the Clifford
projection `P_x(ω)` act on `φ ⊗ ε` through `φ`, and the quadratic two-form satisfies
`q_x(φ ⊗ ε) = |ε|² q_x(φ)`. The key input is that the frame `[(p, q), 1]` of the twist has the
vector frame of `p` (`TauCeti.SpinCStructure.vectorFrame_twist_inl`), since the central circle
acts trivially on vectors.

For the canonical `Spinᶜ` structure `s_ω` of a rank-four bundle with an orthogonal complex
structure `J` (`TauCeti.OrthonormalFrameBundle.canonicalSpinCStructure`), with canonical spinor `u₀`
and fibrewise splitting `W⁺(s_ω)_x ≃ ℂ × K⁻¹_x`
(`TauCeti.OrthonormalFrameBundle.canonicalHalfSpinorEquivProd`), this gives Taubes's description of
the twisted canonical structure `s_ω ⊗ E` used for the label `E` of the Seiberg–Witten equations
on a symplectic four-manifold:

* `W⁺(s_ω ⊗ E)_x ≃ E_x × (K⁻¹_x ⊗ E_x)`, `φ ⊗ ε ↦ (⟪u₀(x), φ⟫ ε, ω(u₀(x), φ) ⊗ ε)`
  (`TauCeti.OrthonormalFrameBundle.canonicalHalfSpinorTwistEquivProd`), with components
  continuous on total spaces, so a positive spinor of the twist is `u₀ ⊗ α + β` with `α ∈ E_x`
  and `β ∈ K⁻¹_x ⊗ E_x`;
* `L(s_ω ⊗ E)_x ≃ K⁻¹_x ⊗ (E_x ⊗ E_x)`
  (`TauCeti.OrthonormalFrameBundle.canonicalDeterminantLineTwistEquiv`), continuous on total
  spaces;
* `P_α = (1 + C(ω) / 2) / 2` of the twist is the projection onto the summand `E`, so the
  `-2i`-eigenbundle of `c₂(ω)` on `W⁺(s_ω ⊗ E)` is `u₀ ⊗ E`
  (`OrthonormalFrameBundle.canonicalHalfSpinorTwistEquivProd_cliffordProjection_kahlerForm`);
* `q(u₀ ⊗ ε) = |ε|² ω / 4` for a unit model spinor, Taubes's `q(α u₀) = |α|² iω / 4`
  (`quadraticTwoForm_twist_halfSpinorBundleTwistEquiv_symm_canonicalSpinor_tmul`).

The twist keeps the line `E` itself, not only its first Chern class: no square root of a
determinant line is taken, and two-torsion labels are kept. The class identities `l = -κ + 2e`
and `d = e² - κe` are not treated here.

## Main definitions

* `TauCeti.OrthonormalFrameBundle.canonicalHalfSpinorTwistEquivProd`: the splitting
  `W⁺(s_ω ⊗ E)_x ≃ E_x × (K⁻¹_x ⊗ E_x)`.
* `TauCeti.OrthonormalFrameBundle.canonicalDeterminantLineTwistEquiv`:
  `L(s_ω ⊗ E)_x ≃ K⁻¹_x ⊗ (E_x ⊗ E_x)`.

## Main results

* `TauCeti.SpinCStructure.vectorFrame_twist_inl`: the vector frame of `[(p, q), 1]` is that of
  `p`.
* `TauCeti.SpinCStructure.cliffordRestriction_twist_halfSpinorBundleTwistEquiv_symm_tmul`,
  `TauCeti.SpinCStructure.halfSpinorBundleTwistEquiv_cliffordRestriction`: the Clifford map of
  the twist is `C_x(α) ⊗ id`.
* `TauCeti.SpinCStructure.cliffordProjection_twist_halfSpinorBundleTwistEquiv_symm_tmul`,
  `TauCeti.SpinCStructure.quadraticTwoForm_twist_halfSpinorBundleTwistEquiv_symm_tmul`: the
  Clifford projection and `q_x(φ ⊗ ε) = |ε|² q_x(φ)`.
* `OrthonormalFrameBundle.canonicalHalfSpinorTwistEquivProd_halfSpinorBundleTwistEquiv_symm_tmul`,
  `TauCeti.OrthonormalFrameBundle.canonicalHalfSpinorTwistEquivProd_mk`: the twisted splitting
  on pure tensors and in frames.
* `TauCeti.OrthonormalFrameBundle.continuous_fst_canonicalHalfSpinorTwistEquivProd`,
  `TauCeti.OrthonormalFrameBundle.continuous_snd_canonicalHalfSpinorTwistEquivProd`,
  `TauCeti.OrthonormalFrameBundle.continuous_canonicalDeterminantLineTwistEquiv`: continuity on
  total spaces.
* `TauCeti.OrthonormalFrameBundle.cliffordProjection_twist_kahlerForm_apply_eq_self_iff`: a
  positive spinor of the twist lies on its canonical line exactly when its `K⁻¹ ⊗ E`-component
  vanishes.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, §1(c)–(d).
* C. Okonek and A. Teleman, *Seiberg–Witten invariants and the Van de Ven conjecture*, 1995, §5
  (`W⁺ = E ⊕ K⁻¹E` and `L = K⁻¹E²` for the twisted canonical structure).
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §3.1.
-/

public section

noncomputable section

open Bundle MulOpposite Module Module.End CliffordAlgebra TauCeti TauCeti.CliffordAlgebra
  TauCeti.PrincipalBundle
open scoped TensorProduct TauCeti.ModuleTopology

/-- The proof that the standard form on `ℝ⁴` is nonzero, on which `Spinᶜ(4)` depends. -/
local notation "hpos" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0)

namespace TauCeti.SpinCStructure

open Orientation.HalfSpinModel

local notation "SpinC" => spinCGroup (realCliffordForm 4 0) hpos
/-- Multiplication by the central circle of `Spinᶜ(4)`. -/
local notation "μ" => spinCGroup.mulCircle (realCliffordForm 4 0) hpos
local notation "hμ" => spinCGroup.continuous_mulCircle (realCliffordForm 4 0) hpos

variable {X : Type*} [TopologicalSpace X] {F : Type*} {E : X → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiberBundle F E]
  [VectorBundle ℝ F E]
  (L : X → Type) [TopologicalSpace (TotalSpace Circle L)] [∀ x, TopologicalSpace (L x)]
  [FiberBundle Circle L] [∀ x, MulAction Circleᵐᵒᵖ (L x)] [PrincipalBundle Circle L]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Fact (finrank ℝ V = 4)] {Q : QuadraticForm ℝ V}
  {o : Orientation ℝ V (Fin 4)} {hQ : ∀ v, Q v = -‖v‖ ^ 2}
  {b : OrthonormalBasis (Fin 4) ℝ V}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)}

omit [Fact (finrank ℝ V = 4)] in
/-- **The vector frame of `[(p, q), 1]`** in the twist of a `Spinᶜ` structure by `L` is the
vector frame of `p`. -/
@[simp]
theorem vectorFrame_twist_inl (s : SpinCStructure F E 4) {x : X} (p : s.P x) (q : L x) :
    (s.twist L).vectorFrame b (Extend.inl μ hμ (FiberProd.mk p q)) = s.vectorFrame b p := by
  have h := ((s.twist L).toFrame_mk (Extend.inl μ hμ (FiberProd.mk p q))).symm.trans
    ((OrthonormalFrameLift.toFrame_twist_inl s (Q := L) _ _ _ _ _ x p q).trans (s.toFrame_mk p))
  exact vectorFrame_eq_of_frameAt_eq (OrthonormalFrameBundle.mk_eq_mk_iff.1 h)

/-- The comparison `W⁺(s.twist L)_x ≃ W⁺(s)_x ⊗ E_x`, abbreviated in this file. -/
local notation "τ" s:max x:max =>
  SpinCStructure.halfSpinorBundleTwistEquiv L o hQ b ρ hρ 1 s x

/-- **The Clifford map of a twist on pure tensors**: under `W⁺(s.twist L)_x ≃ W⁺(s)_x ⊗ E_x`,
the Clifford map of the twist acts on the first factor,
`C_x(α) (φ ⊗ ε) = C_x(α) φ ⊗ ε`. -/
@[simp]
theorem cliffordRestriction_twist_halfSpinorBundleTwistEquiv_symm_tmul (s : SpinCStructure F E 4)
    {x : X} (α : ⋀[ℝ]^2 (E x)) (φ : s.halfSpinorBundle o hQ b ρ hρ 1 x)
    (ε : AssociatedBundle Circle L ℂ x) :
    (s.twist L).cliffordRestriction o hQ b ρ hρ x α ((τ s x).symm (φ ⊗ₜ[ℂ] ε)) =
      (τ s x).symm (s.cliffordRestriction o hQ b ρ hρ x α φ ⊗ₜ[ℂ] ε) := by
  obtain ⟨p, φ, rfl⟩ := AssociatedBundle.exists_mk φ
  obtain ⟨q, a, rfl⟩ := AssociatedBundle.exists_mk ε
  have h := cliffordRestriction_mk (o := o) (hQ := hQ) (b := b) (ρ := ρ) (hρ := hρ) (s.twist L)
    (Extend.inl μ hμ (FiberProd.mk p q)) α (a • φ)
  rw [vectorFrame_twist_inl, map_smul, map_smul, map_smul] at h
  exact (congrArg _ (halfSpinorBundleTwistEquiv_symm_tmul L o hQ b ρ hρ 1 s p q φ a)).trans
    (h.trans ((halfSpinorBundleTwistEquiv_symm_tmul L o hQ b ρ hρ 1 s p q _ a).symm.trans
      (congrArg (fun z ↦ (τ s x).symm (z ⊗ₜ[ℂ] _)) (cliffordRestriction_mk s p α φ).symm)))

/-- **The Clifford map of a twist** is that of `s` tensored with the identity of `E_x`, under
`W⁺(s.twist L)_x ≃ W⁺(s)_x ⊗ E_x`. -/
theorem halfSpinorBundleTwistEquiv_cliffordRestriction (s : SpinCStructure F E 4) {x : X}
    (α : ⋀[ℝ]^2 (E x)) (ψ : (s.twist L).halfSpinorBundle o hQ b ρ hρ 1 x) :
    (τ s x) ((s.twist L).cliffordRestriction o hQ b ρ hρ x α ψ) =
      TensorProduct.map (s.cliffordRestriction o hQ b ρ hρ x α).toLinearMap LinearMap.id
        ((τ s x) ψ) := by
  obtain ⟨t, rfl⟩ := (τ s x).symm.surjective ψ
  rw [ContinuousLinearEquiv.apply_symm_apply]
  induction t using TensorProduct.inductionOn with
  | tmul φ ε => simp
  | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]

/-- **The Clifford projection of a twist on pure tensors**: under
`W⁺(s.twist L)_x ≃ W⁺(s)_x ⊗ E_x`, `P_x(ω) (φ ⊗ ε) = P_x(ω) φ ⊗ ε`. -/
@[simp]
theorem cliffordProjection_twist_halfSpinorBundleTwistEquiv_symm_tmul (s : SpinCStructure F E 4)
    {x : X} (ω : ⋀[ℝ]^2 (E x)) (φ : s.halfSpinorBundle o hQ b ρ hρ 1 x)
    (ε : AssociatedBundle Circle L ℂ x) :
    (s.twist L).cliffordProjection o hQ b ρ hρ x ω ((τ s x).symm (φ ⊗ₜ[ℂ] ε)) =
      (τ s x).symm (s.cliffordProjection o hQ b ρ hρ x ω φ ⊗ₜ[ℂ] ε) := by
  simp only [cliffordProjection_eq_smul, smul_apply, add_apply, one_apply_eq_self,
    cliffordRestriction_twist_halfSpinorBundleTwistEquiv_symm_tmul, ← TensorProduct.smul_tmul',
    TensorProduct.add_tmul, map_add, map_smul]

/-- **The quadratic two-form of a twist on pure tensors**: under
`W⁺(s.twist L)_x ≃ W⁺(s)_x ⊗ E_x`, `q_x(φ ⊗ ε) = |ε|² q_x(φ)`. -/
@[simp]
theorem quadraticTwoForm_twist_halfSpinorBundleTwistEquiv_symm_tmul (s : SpinCStructure F E 4)
    {x : X} (φ : s.halfSpinorBundle o hQ b ρ hρ 1 x) (ε : AssociatedBundle Circle L ℂ x) :
    (s.twist L).quadraticTwoForm o hQ b ρ hρ x ((τ s x).symm (φ ⊗ₜ[ℂ] ε)) =
      ‖ε‖ ^ 2 • s.quadraticTwoForm o hQ b ρ hρ x φ := by
  obtain ⟨p, φ, rfl⟩ := AssociatedBundle.exists_mk φ
  obtain ⟨q, a, rfl⟩ := AssociatedBundle.exists_mk ε
  have h := quadraticTwoForm_mk (o := o) (hQ := hQ) (b := b) (ρ := ρ) (hρ := hρ) (x := x)
    (s.twist L) (Extend.inl μ hμ (FiberProd.mk p q)) (a • φ)
  rw [vectorFrame_twist_inl, LinearIsometryEquiv.map_smul, SeibergWitten.quadraticTwoForm_smul,
    Submodule.coe_smul, map_smul] at h
  exact (congrArg _ (halfSpinorBundleTwistEquiv_symm_tmul L o hQ b ρ hρ 1 s p q φ a)).trans
    (h.trans (by rw [AssociatedBundle.norm_mk, quadraticTwoForm_mk]))

end TauCeti.SpinCStructure

/-! ### The twisted canonical splitting -/

namespace TauCeti.OrthonormalFrameBundle

open Orientation.HalfSpinModel SeibergWitten
open scoped InnerProductSpace

local notation "SpinC" => spinCGroup (realCliffordForm 4 0) hpos

variable {X : Type} [TopologicalSpace X] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContinuousFiberNorm F E] {J : ∀ x, E x ≃ₗᵢ[ℝ] E x}
  {J₀ : unitary (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))}
  {hJ : Continuous fun v : TotalSpace F E ↦ (⟨v.proj, J v.proj v.snd⟩ : TotalSpace F E)}
  {hJ₂ : ∀ x v, J x (J x v) = -v}
  {hJ₀ : ∀ v, (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
    ((J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) v) = -v}
  {hF : finrank ℝ F = 4} {e : OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4))}
  {h₀ : (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) (e 0) = e 1}
  {h₂ : (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) (e 2) = e 3}
  {Jc : Bundle.ContinuousComplexStructure F E} (hJc : ∀ x v, Jc x v = J x v)
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [Fact (finrank ℝ F = 2 * finrank ℂ G)]
  [FiniteDimensional ℂ G] [FiniteDimensional ℝ F]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
  {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)} {hQ : ∀ v, Q v = -‖v‖ ^ 2}
  {b : OrthonormalBasis (Fin 4) ℝ V}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)}
  (hrank : finrank ℂ (eigenspace (ρ (chirality Q o)) 1) = 2)
  {ω : o.HalfSpinModel hQ b ρ hρ 1 [⋀^Fin 2]→ₗ[ℂ] ℂ} (hω : ω ≠ 0)
  {u : o.HalfSpinModel hQ b ρ hρ 1} (hu₀ : u ≠ 0)
  (L : X → Type) [TopologicalSpace (TotalSpace Circle L)] [∀ x, TopologicalSpace (L x)]
  [FiberBundle Circle L] [∀ x, MulAction Circleᵐᵒᵖ (L x)] [PrincipalBundle Circle L]

/-- The dimension `Fact` makes the oriented four-space finite-dimensional. -/
local instance finiteDimensionalTwistModel : FiniteDimensional ℝ V :=
  .of_fact_finrank_eq_succ 3

/-- The canonical `Spinᶜ` structure, abbreviated in this file. -/
local notation "𝔰" => canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂

/-- The comparison `W⁺(s_ω.twist L)_x ≃ W⁺(s_ω)_x ⊗ E_x`, abbreviated in this file. -/
local notation "τ" x:max =>
  SpinCStructure.halfSpinorBundleTwistEquiv L o hQ b ρ hρ 1 (𝔰) x

/-- The splitting `W⁺(s_ω)_x ≃ ℂ × K⁻¹_x`, abbreviated in this file. -/
local notation "σ" x:max =>
  canonicalHalfSpinorEquivProd (G := G) hJ hJ₂ hJ₀ hF e h₀ h₂ hJc hrank hω hu₀ x

/-- The splitting `W⁺(s_ω)_x ≃ ℂ × K⁻¹_x` tensored with `E_x`, followed by distributivity:
`φ ⊗ ε ↦ (φ₁ ε, φ₂ ⊗ ε)` for `σ φ = (φ₁, φ₂)`. -/
private def canonicalHalfSpinorTensorEquivProd (x : X) :
    (𝔰).halfSpinorBundle o hQ b ρ hρ 1 x ⊗[ℂ] AssociatedBundle Circle L ℂ x ≃ₗ[ℂ]
      AssociatedBundle Circle L ℂ x ×
        (DetBundle ℂ G Jc.Fiber x ⊗[ℂ] AssociatedBundle Circle L ℂ x) :=
  TensorProduct.congr (σ x).toLinearEquiv (LinearEquiv.refl ℂ _) ≪≫ₗ
    TensorProduct.prodLeft ℂ ℂ ℂ _ _ ≪≫ₗ
    (TensorProduct.lid ℂ _).prodCongr (LinearEquiv.refl ℂ _)

private theorem canonicalHalfSpinorTensorEquivProd_tmul (x : X)
    (φ : (𝔰).halfSpinorBundle o hQ b ρ hρ 1 x) (ε : AssociatedBundle Circle L ℂ x) :
    canonicalHalfSpinorTensorEquivProd hJc hrank hω hu₀ L x (φ ⊗ₜ[ℂ] ε) =
      (((σ x) φ).1 • ε, ((σ x) φ).2 ⊗ₜ[ℂ] ε) := by
  simp [canonicalHalfSpinorTensorEquivProd]

variable (hJ hJ₂ hJ₀ hF e h₀ h₂) in
/-- **The splitting `W⁺_x ≃ E_x × (K⁻¹_x ⊗ E_x)` of the positive half-spinors of the twisted
canonical `Spinᶜ` structure** `s_ω ⊗ E`, for a principal `U(1)`-bundle `L` with Hermitian line
`E = L ×_{U(1)} ℂ`: the comparison `W⁺(s_ω ⊗ E)_x ≃ W⁺(s_ω)_x ⊗ E_x`
(`TauCeti.SpinCStructure.halfSpinorBundleTwistEquiv`), followed by the canonical splitting
`W⁺(s_ω)_x ≃ ℂ × K⁻¹_x` (`TauCeti.OrthonormalFrameBundle.canonicalHalfSpinorEquivProd`) tensored
with `E_x`. It sends `φ ⊗ ε` to `(⟪u₀(x), φ⟫ ε, ω(u₀(x), φ) ⊗ ε)`
(`OrthonormalFrameBundle.canonicalHalfSpinorTwistEquivProd_halfSpinorBundleTwistEquiv_symm_tmul`),
and its components are continuous on total spaces when `u` lies on the canonical line
(`TauCeti.OrthonormalFrameBundle.continuous_fst_canonicalHalfSpinorTwistEquivProd`,
`TauCeti.OrthonormalFrameBundle.continuous_snd_canonicalHalfSpinorTwistEquivProd`). So a positive
spinor of the twist is `u₀ ⊗ α + β` with `α` a vector of `E_x` and `β` in
`K⁻¹_x ⊗ E_x`. -/
def canonicalHalfSpinorTwistEquivProd (x : X) :
    ((𝔰).twist L).halfSpinorBundle o hQ b ρ hρ 1 x ≃L[ℂ]
      AssociatedBundle Circle L ℂ x ×
        (DetBundle ℂ G Jc.Fiber x ⊗[ℂ] AssociatedBundle Circle L ℂ x) :=
  (τ x).trans (LinearEquiv.toContinuousLinearEquivOfIsModuleTopology
    (canonicalHalfSpinorTensorEquivProd hJc hrank hω hu₀ L x))

/-- The twisted splitting, abbreviated in this file. -/
local notation "σ'" x:max =>
  canonicalHalfSpinorTwistEquivProd (G := G) hJ hJ₂ hJ₀ hF e h₀ h₂ hJc hrank hω hu₀ L x

/-- The canonical spinor at `x`, abbreviated in this file. -/
local notation "u₀" x:max => canonicalSpinor hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ u x

/-- **The twisted splitting on pure tensors**: `W⁺(s_ω ⊗ E)_x ≃ E_x × (K⁻¹_x ⊗ E_x)` sends
`φ ⊗ ε` to `(φ₁ ε, φ₂ ⊗ ε)`, where `(φ₁, φ₂)` is the image of `φ` under the canonical splitting
`W⁺(s_ω)_x ≃ ℂ × K⁻¹_x`, so `φ₁ = ⟪u₀(x), φ⟫`
(`TauCeti.OrthonormalFrameBundle.canonicalHalfSpinorEquivProd_apply`). -/
@[simp]
theorem canonicalHalfSpinorTwistEquivProd_halfSpinorBundleTwistEquiv_symm_tmul (x : X)
    (φ : (𝔰).halfSpinorBundle o hQ b ρ hρ 1 x) (ε : AssociatedBundle Circle L ℂ x) :
    (σ' x) ((τ x).symm (φ ⊗ₜ[ℂ] ε)) = (((σ x) φ).1 • ε, ((σ x) φ).2 ⊗ₜ[ℂ] ε) := by
  simp [canonicalHalfSpinorTwistEquivProd, canonicalHalfSpinorTensorEquivProd_tmul]

/-- **The twisted canonical spinors span the summand `E`**: the twisted splitting sends
`u₀(x) ⊗ ε` to `(‖u‖² ε, 0)`. -/
theorem canonicalHalfSpinorTwistEquivProd_halfSpinorBundleTwistEquiv_symm_canonicalSpinor_tmul
    (x : X) (ε : AssociatedBundle Circle L ℂ x) :
    (σ' x) ((τ x).symm ((u₀ x) ⊗ₜ[ℂ] ε)) = ((‖u‖ : ℂ) ^ 2 • ε, 0) := by
  rw [canonicalHalfSpinorTwistEquivProd_halfSpinorBundleTwistEquiv_symm_tmul,
    canonicalHalfSpinorEquivProd_canonicalSpinor, TensorProduct.zero_tmul]

/-- **The inverse of the twisted splitting on the summand `E`**: `(ε, 0)` comes from
`u₀(x) ⊗ (ε / ‖u‖²)`. -/
@[simp]
theorem canonicalHalfSpinorTwistEquivProd_symm_mk_zero (x : X)
    (ε : AssociatedBundle Circle L ℂ x) :
    (σ' x).symm (ε, 0) = (τ x).symm ((u₀ x) ⊗ₜ[ℂ] (((‖u‖ : ℂ) ^ 2)⁻¹ • ε)) := by
  rw [ContinuousLinearEquiv.symm_apply_eq,
    canonicalHalfSpinorTwistEquivProd_halfSpinorBundleTwistEquiv_symm_canonicalSpinor_tmul,
    smul_inv_smul₀ (by simpa using hu₀)]

/-- **The inverse of the twisted splitting on the summand `K⁻¹ ⊗ E`**: `(0, k ⊗ ε)` comes from
`φ ⊗ ε`, where `φ` is the vector of the complement of `u₀(x)` with component `k` in `K⁻¹_x`. -/
@[simp]
theorem canonicalHalfSpinorTwistEquivProd_symm_zero_tmul (x : X)
    (k : DetBundle ℂ G Jc.Fiber x) (ε : AssociatedBundle Circle L ℂ x) :
    (σ' x).symm (0, k ⊗ₜ[ℂ] ε) = (τ x).symm ((σ x).symm (0, k) ⊗ₜ[ℂ] ε) := by
  rw [ContinuousLinearEquiv.symm_apply_eq,
    canonicalHalfSpinorTwistEquivProd_halfSpinorBundleTwistEquiv_symm_tmul,
    ContinuousLinearEquiv.apply_symm_apply, zero_smul]

/-- Multiplication by the central circle of `Spinᶜ(4)`. -/
local notation "μ" => spinCGroup.mulCircle (realCliffordForm 4 0) hpos
local notation "hμ" => spinCGroup.continuous_mulCircle (realCliffordForm 4 0) hpos

/-- **The twisted splitting in a frame**: `[[(p, q), h], φ] ↦ (φ₁ [q, 1], φ₂ ⊗ [q, 1])`, where
`(φ₁, φ₂)` is the image of `[p, h φ]` under the canonical splitting. -/
theorem canonicalHalfSpinorTwistEquivProd_mk {x : X} (p : (𝔰).P x) (q : L x) (h : SpinC)
    (φ : o.HalfSpinModel hQ b ρ hρ 1) :
    (σ' x) (AssociatedBundle.mk (P := Extend (FiberProd (𝔰).P L) μ hμ) SpinC
        (Extend.mk μ hμ (FiberProd.mk p q) h) φ) =
      (((σ x) (AssociatedBundle.mk SpinC p (h • φ))).1 • AssociatedBundle.mk Circle q (1 : ℂ),
        ((σ x) (AssociatedBundle.mk SpinC p (h • φ))).2 ⊗ₜ[ℂ]
          AssociatedBundle.mk Circle q (1 : ℂ)) :=
  (congrArg (σ' x) ((τ x).symm_apply_eq.2
    (SpinCStructure.halfSpinorBundleTwistEquiv_mk L o hQ b ρ hρ 1 (𝔰) p q h φ).symm)).symm.trans
    (canonicalHalfSpinorTwistEquivProd_halfSpinorBundleTwistEquiv_symm_tmul hJc hrank hω hu₀ L x _
      _)

section Continuity

variable {JV : AlmostComplexStructure V}
  (hJV : ∀ w, JV (b.repr.symm w) =
    b.repr.symm ((J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) w))
  (hu : cliffordProjection o ρ JV.kahlerForm (toPositiveHalfSpinors o hQ b ρ hρ u) =
    toPositiveHalfSpinors o hQ b ρ hρ u)

include hJV hu in
/-- **The `E`-component of the twisted splitting is continuous** from the total space of
`W⁺(s_ω ⊗ E)` to that of `E`, when the model spinor lies on the canonical line. -/
theorem continuous_fst_canonicalHalfSpinorTwistEquivProd :
    Continuous fun z : TotalSpace (o.HalfSpinModel hQ b ρ hρ 1)
        (((𝔰).twist L).halfSpinorBundle o hQ b ρ hρ 1) ↦
      TotalSpace.mk' ℂ (E := AssociatedBundle Circle L ℂ) z.proj ((σ' z.proj) z.snd).1 := by
  refine (SpinCStructure.continuous_twist_associatedBundle_iff L (𝔰)).2 ?_
  -- On `((P ×_X L) × Spinᶜ(4)) × S⁺`, the component is `(((p, q), h), φ) ↦ [q, φ₁]`.
  have hc := (FiberProd.continuous_totalSpaceMk_snd.comp
    (continuous_fst.comp continuous_fst)).totalSpaceMk_associatedBundleMk
      ((continuous_fst_canonicalHalfSpinorEquivProd (G := G) hJc hrank hω hu₀ hJV hu).comp
        (SpinCStructure.continuous_twist_associatedBundleMk_fst_smul
          (M := o.HalfSpinModel hQ b ρ hρ 1) L (𝔰)))
  exact hc.congr fun y ↦ congrArg (TotalSpace.mk _)
    ((AssociatedBundle.mk_eq_smul_mk_one _ _).trans (congrArg Prod.fst
      (canonicalHalfSpinorTwistEquivProd_mk (G := G) hJc hrank hω hu₀ L ..)).symm)

include hJV hu in
/-- **The `K⁻¹ ⊗ E`-component of the twisted splitting is continuous** from the total space of
`W⁺(s_ω ⊗ E)` to that of `K⁻¹ ⊗ E`, when the model spinor lies on the canonical line. -/
theorem continuous_snd_canonicalHalfSpinorTwistEquivProd :
    Continuous fun z : TotalSpace (o.HalfSpinModel hQ b ρ hρ 1)
        (((𝔰).twist L).halfSpinorBundle o hQ b ρ hρ 1) ↦
      TotalSpace.mk' (ProjectiveTensor ℂ ℂ ℂ)
        (E := fun x ↦ DetBundle ℂ G Jc.Fiber x ⊗[ℂ] AssociatedBundle Circle L ℂ x) z.proj
        ((σ' z.proj) z.snd).2 := by
  refine (SpinCStructure.continuous_twist_associatedBundle_iff L (𝔰)).2 ?_
  -- On `((P ×_X L) × Spinᶜ(4)) × S⁺`, the component is `(((p, q), h), φ) ↦ φ₂ ⊗ [q, 1]`.
  have hc := ((continuous_snd_canonicalHalfSpinorEquivProd (G := G) hJc hrank hω hu₀ hJV hu).comp
    (SpinCStructure.continuous_twist_associatedBundleMk_fst_smul
      (M := o.HalfSpinModel hQ b ρ hρ 1) L (𝔰))).tmul_section (𝕜 := ℂ)
    (SpinCStructure.continuous_twist_associatedBundleMk_snd_one
      (M := o.HalfSpinModel hQ b ρ hρ 1) L (𝔰))
  exact hc.congr fun y ↦ congrArg (TotalSpace.mk _)
    (congrArg Prod.snd (canonicalHalfSpinorTwistEquivProd_mk (G := G) hJc hrank hω hu₀ L ..)).symm

end Continuity

/-! ### The determinant line of the twisted canonical structure -/

/-- The comparison `L(s_ω.twist L)_x ≃ L(s_ω)_x ⊗ (E_x ⊗ E_x)`, abbreviated in this file. -/
local notation "τL" x:max => SpinCStructure.determinantLineTwistEquiv L (𝔰) x

variable (hJ hJ₂ hJ₀ hF e h₀ h₂) in
/-- **The determinant line of the twisted canonical `Spinᶜ` structure** `s_ω ⊗ E` is
`K⁻¹ ⊗ E²`: the comparison `L(s_ω ⊗ E)_x ≃ L(s_ω)_x ⊗ (E_x ⊗ E_x)`
(`TauCeti.SpinCStructure.determinantLineTwistEquiv`), followed by the identification
`L(s_ω)_x ≃ K⁻¹_x = Λ²_ℂ (E x, J x)`
(`TauCeti.OrthonormalFrameBundle.canonicalDeterminantLineEquivDetBundle`) on the first factor. Its
forward map is continuous on total spaces
(`TauCeti.OrthonormalFrameBundle.continuous_canonicalDeterminantLineTwistEquiv`). -/
def canonicalDeterminantLineTwistEquiv (x : X) :
    ((𝔰).twist L).determinantLine x ≃L[ℂ]
      DetBundle ℂ G Jc.Fiber x ⊗[ℂ]
        (AssociatedBundle Circle L ℂ x ⊗[ℂ] AssociatedBundle Circle L ℂ x) :=
  (τL x).trans (TensorProduct.congr
    (canonicalDeterminantLineEquivDetBundle (G := G) hJ hJ₂ hJ₀ hF e h₀ h₂ hJc x).toLinearEquiv
    (LinearEquiv.refl ℂ _)).toContinuousLinearEquivOfIsModuleTopology

/-- The determinant line comparison of the twist, abbreviated in this file. -/
local notation "δ" x:max =>
  canonicalDeterminantLineTwistEquiv (G := G) hJ hJ₂ hJ₀ hF e h₀ h₂ hJc L x

/-- **The determinant line of the twist on pure tensors**: `w ⊗ t ↦ w' ⊗ t`, where `w'` is the
image of `w` in `K⁻¹_x`. -/
@[simp]
theorem canonicalDeterminantLineTwistEquiv_determinantLineTwistEquiv_symm_tmul (x : X)
    (w : (𝔰).determinantLine x)
    (t : AssociatedBundle Circle L ℂ x ⊗[ℂ] AssociatedBundle Circle L ℂ x) :
    (δ x) ((τL x).symm (w ⊗ₜ[ℂ] t)) =
      canonicalDeterminantLineEquivDetBundle (G := G) hJ hJ₂ hJ₀ hF e h₀ h₂ hJc x w ⊗ₜ[ℂ] t := by
  simp [canonicalDeterminantLineTwistEquiv]

/-- **The determinant line of the twist in a frame**:
`[[(p, q), h], w] ↦ w' ⊗ ([q, 1] ⊗ [q, 1])`, where `w'` is the image of `[p, h w]` in `K⁻¹_x`. -/
theorem canonicalDeterminantLineTwistEquiv_mk {x : X} (p : (𝔰).P x) (q : L x) (h : SpinC)
    (w : SpinCStructure.DeterminantModel 4) :
    (δ x) (AssociatedBundle.mk (P := Extend (FiberProd (𝔰).P L) μ hμ) SpinC
        (Extend.mk μ hμ (FiberProd.mk p q) h) w) =
      canonicalDeterminantLineEquivDetBundle (G := G) hJ hJ₂ hJ₀ hF e h₀ h₂ hJc x
          (AssociatedBundle.mk SpinC p (h • w)) ⊗ₜ[ℂ]
        (AssociatedBundle.mk Circle q (1 : ℂ) ⊗ₜ[ℂ] AssociatedBundle.mk Circle q (1 : ℂ)) :=
  (congrArg (δ x) ((τL x).symm_apply_eq.2
    (SpinCStructure.determinantLineTwistEquiv_mk L (𝔰) p q h w).symm)).symm.trans
    (canonicalDeterminantLineTwistEquiv_determinantLineTwistEquiv_symm_tmul hJc L x _ _)

/-- **The determinant line comparison of the twist is continuous** on total spaces. -/
theorem continuous_canonicalDeterminantLineTwistEquiv :
    Continuous fun v : TotalSpace (SpinCStructure.DeterminantModel 4)
        ((𝔰).twist L).determinantLine ↦
      TotalSpace.mk' (ProjectiveTensor ℂ ℂ (ProjectiveTensor ℂ ℂ ℂ))
        (E := fun x ↦ DetBundle ℂ G Jc.Fiber x ⊗[ℂ]
          (AssociatedBundle Circle L ℂ x ⊗[ℂ] AssociatedBundle Circle L ℂ x))
        v.proj ((δ v.proj) v.snd) := by
  refine (SpinCStructure.continuous_twist_associatedBundle_iff L (𝔰)).2 ?_
  -- On `((P ×_X L) × Spinᶜ(4)) × Λ`, the comparison is
  -- `(((p, q), h), w) ↦ w' ⊗ ([q, 1] ⊗ [q, 1])`.
  have hc := ((continuous_canonicalDeterminantLineEquivDetBundle (G := G) h₀ h₂ hJc).comp
    (SpinCStructure.continuous_twist_associatedBundleMk_fst_smul
      (M := SpinCStructure.DeterminantModel 4) L (𝔰))).tmul_section (𝕜 := ℂ)
    ((SpinCStructure.continuous_twist_associatedBundleMk_snd_one
      (M := SpinCStructure.DeterminantModel 4) L (𝔰)).tmul_section (𝕜 := ℂ)
      (SpinCStructure.continuous_twist_associatedBundleMk_snd_one
        (M := SpinCStructure.DeterminantModel 4) L (𝔰)))
  exact hc.congr fun y ↦ congrArg (TotalSpace.mk _)
    (canonicalDeterminantLineTwistEquiv_mk (G := G) hJc L ..).symm

/-! ### Taubes's projections on the twisted canonical structure -/

section Projection

variable {JV : AlmostComplexStructure V}
  (hJV : ∀ w, JV (b.repr.symm w) =
    b.repr.symm ((J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) w))
  (hu : cliffordProjection o ρ JV.kahlerForm (toPositiveHalfSpinors o hQ b ρ hρ u) =
    toPositiveHalfSpinors o hQ b ρ hρ u)
  (hu₁ : ‖u‖ = 1)
  (hωV : o.hodgeStar (Eq.symm (Fact.out : finrank ℝ V = 4) : 2 + 2 = finrank ℝ V) JV.kahlerForm =
    JV.kahlerForm)
  {x : X} [FiniteDimensional ℝ (E x)] {Jx : AlmostComplexStructure (E x)}
  (hJx : ∀ v, Jx v = J x v)

include hJV hu hu₁ hωV hJx in
/-- **`P_α` of the twist is the projection onto the summand `E`** of the twisted splitting
`W⁺(s_ω ⊗ E)_x ≃ E_x × (K⁻¹_x ⊗ E_x)`: it keeps the `E`-component and kills the
`K⁻¹ ⊗ E`-component. So the `-2i`-eigenbundle of `c₂(ω)` on `W⁺(s_ω ⊗ E)` is `u₀ ⊗ E ≃ E`. -/
theorem canonicalHalfSpinorTwistEquivProd_cliffordProjection_kahlerForm
    (ψ : ((𝔰).twist L).halfSpinorBundle o hQ b ρ hρ 1 x) :
    (σ' x) (((𝔰).twist L).cliffordProjection o hQ b ρ hρ x Jx.kahlerForm ψ) =
      (((σ' x) ψ).1, 0) := by
  have hrank' : finrank ℂ (positiveHalfSpinors o ρ) = 2 := by
    rwa [positiveHalfSpinors_eq_eigenspace]
  obtain ⟨t, rfl⟩ := (τ x).symm.surjective ψ
  induction t using TensorProduct.inductionOn with
  | tmul φ ε =>
    rw [SpinCStructure.cliffordProjection_twist_halfSpinorBundleTwistEquiv_symm_tmul,
      canonicalHalfSpinorTwistEquivProd_halfSpinorBundleTwistEquiv_symm_tmul,
      canonicalHalfSpinorTwistEquivProd_halfSpinorBundleTwistEquiv_symm_tmul,
      cliffordProjection_kahlerForm_apply hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu hu₁ hωV hrank'
        hJx, ContinuousLinearEquiv.map_smul, canonicalHalfSpinorEquivProd_canonicalSpinor, hu₁]
    refine Prod.ext ?_ ?_
    · simp [canonicalHalfSpinorEquivProd_apply]
    · rw [Prod.smul_snd]
      exact (congrArg (· ⊗ₜ[ℂ] ε) (smul_zero _)).trans (TensorProduct.zero_tmul _ _)
  | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂, Prod.fst_add, Prod.mk_add_mk, add_zero]

include hJV hu hu₁ hωV hJx in
/-- **The canonical line of the twist**: a positive spinor of `s_ω ⊗ E` is fixed by `P_α`, that
is, lies in the `-2i`-eigenbundle of `c₂(ω)`, exactly when its `K⁻¹ ⊗ E`-component vanishes. -/
theorem cliffordProjection_twist_kahlerForm_apply_eq_self_iff
    {ψ : ((𝔰).twist L).halfSpinorBundle o hQ b ρ hρ 1 x} :
    ((𝔰).twist L).cliffordProjection o hQ b ρ hρ x Jx.kahlerForm ψ = ψ ↔ ((σ' x) ψ).2 = 0 := by
  rw [← (σ' x).injective.eq_iff,
    canonicalHalfSpinorTwistEquivProd_cliffordProjection_kahlerForm hJc hrank hω hu₀ L hJV hu hu₁
      hωV hJx, Prod.ext_iff]
  simp [eq_comm]

end Projection

omit [FiniteDimensional ℝ F] in
include hrank in
/-- **The quadratic two-form of a twisted canonical spinor**: `q_x(u₀(x) ⊗ ε) = (|ε|² ‖u‖² / 4) ω`
for the Kähler two-vector `ω` of `J`. For a unit model spinor this is Taubes's
`q(α u₀) = |α|² iω / 4` for a section `α` of `E`. -/
theorem quadraticTwoForm_twist_halfSpinorBundleTwistEquiv_symm_canonicalSpinor_tmul
    {JV : AlmostComplexStructure V}
    (hJV : ∀ w, JV (b.repr.symm w) =
      b.repr.symm ((J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) w))
    (hu : cliffordProjection o ρ JV.kahlerForm (toPositiveHalfSpinors o hQ b ρ hρ u) =
      toPositiveHalfSpinors o hQ b ρ hρ u)
    (hωV : o.hodgeStar (Eq.symm (Fact.out : finrank ℝ V = 4) : 2 + 2 = finrank ℝ V)
      JV.kahlerForm = JV.kahlerForm)
    (x : X) [FiniteDimensional ℝ (E x)] {Jx : AlmostComplexStructure (E x)}
    (hJx : ∀ v, Jx v = J x v) (ε : AssociatedBundle Circle L ℂ x) :
    ((𝔰).twist L).quadraticTwoForm o hQ b ρ hρ x ((τ x).symm ((u₀ x) ⊗ₜ[ℂ] ε)) =
      (‖ε‖ ^ 2 * ‖u‖ ^ 2 / 4) • Jx.kahlerForm := by
  rw [SpinCStructure.quadraticTwoForm_twist_halfSpinorBundleTwistEquiv_symm_tmul,
    quadraticTwoForm_canonicalSpinor hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu hωV
      (by rwa [positiveHalfSpinors_eq_eigenspace]) x hJx,
    smul_smul, mul_div_assoc]

end TauCeti.OrthonormalFrameBundle
