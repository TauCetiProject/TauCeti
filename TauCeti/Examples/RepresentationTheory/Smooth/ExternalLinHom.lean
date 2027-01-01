/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import TauCeti.RepresentationTheory.Smooth.CompactMatrixCoefficients.FormalDegree
import TauCeti.RepresentationTheory.Smooth.Admissible.IntertwiningMap

/-!
# Checks for smooth endomorphisms and the formal degree

* *The action on operators.* On `Hom(V, W)` the pair `(g, h)` acts by `T ↦ σ(h) ∘ T ∘ ρ(g⁻¹)`. The
  identity acts trivially, the inverse falls on the linear form of a rank-one operator, and on the
  operators of a line on which `G` acts by a character `χ` the pair `(b, a)` acts by `χ(a) / χ(b)`.
* *Smooth operators.* `End(V)^∞` is zero for `V = 0` and is all of `End(V)` for a trivial
  representation, of any dimension.
* *Formal degree.* For a compact Hausdorff group and a Haar measure with `μ(G) ≠ 0`, the trivial
  line has formal degree `μ(G)⁻¹`.
* *Complex coefficients.* Let `G` be a Hausdorff group with a compact open subgroup and let `μ` be a
  nonzero bi-invariant Haar measure. For an irreducible admissible complex representation,
  `C_c^∞(G)` maps onto `End(V)^∞`. If the matrix coefficients of an irreducible complex
  representation are compactly supported, it is admissible and the formal degree gives an
  equivariant section.
-/

public section

open LocallyConstant Representation TauCeti.HaarMeasureWithValues
open scoped TensorProduct

namespace TauCeti

section Action

variable {k G H V W : Type*} [Field k] [Group G] [Group H]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- The identity of `G × H` acts trivially. -/
example (ρ : Representation k G V) (σ : Representation k H W) (T : V →ₗ[k] W) :
    externalLinHom ρ σ (1, 1) T = T :=
  LinearMap.congr_fun (map_one (externalLinHom ρ σ)) T

/-- On a rank-one operator the inverse sits in the linear form. -/
example (ρ : Representation k G V) (σ : Representation k H W) (g : G) (h : H)
    (l : Module.Dual k V) (w : W) :
    externalLinHom ρ σ (g, h) (l.smulRight w) = (l ∘ₗ ρ g⁻¹).smulRight (σ h w) := by
  ext v
  simp

/-- On the operators of a line with character `χ`, the pair `(b, a)` acts by `χ(a) / χ(b)`. -/
example (χ : G →* kˣ) (a b : G) (T : k →ₗ[k] k) :
    externalLinHom (charTwist χ (trivial k G k)) (charTwist χ (trivial k G k)) (b, a) T =
      ((χ a / χ b : kˣ) : k) • T := by
  have hT (c : k) : T c = c * T 1 := by simpa using T.map_smul c 1
  have hb : charTwist χ (trivial k G k) b⁻¹ 1 = ((χ b)⁻¹ : kˣ) := by
    simp [-map_inv, map_inv χ]
  ext
  rw [externalLinHom_apply, LinearMap.comp_apply, LinearMap.comp_apply, hb, hT, charTwist_apply]
  simp [div_eq_mul_inv, mul_assoc]

variable [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]

/-- The smooth endomorphisms of the zero representation are zero. -/
example (ρ : Representation k G PUnit) : (externalLinHom ρ ρ).smoothVectors.toSubmodule = ⊥ :=
  Subsingleton.elim _ _

/-- Every endomorphism of a trivial representation is smooth, in any dimension. -/
example : (externalLinHom (trivial k G V) (trivial k G V)).smoothVectors = ⊤ :=
  smoothVectors_externalLinHom_eq_top_of_isTrivial

/-- A smooth linear form and a vector of a smooth representation define a smooth operator. -/
example (ρ : Representation k G V) [ρ.IsSmooth] (l : ρ.dual.smoothVectors.toSubmodule) (v : V) :
    (l : Module.Dual k V).smulRight v ∈ (externalLinHom ρ ρ).smoothVectors := by
  have h : (smoothDualTensorHom ρ ρ (l ⊗ₜ v) : V →ₗ[k] V) = (l : Module.Dual k V).smulRight v := by
    ext w
    simp
  exact h ▸ (smoothDualTensorHom ρ ρ (l ⊗ₜ v)).property

end Action

/-- For a compact group and a Haar measure with `μ(G) ≠ 0`, the trivial line has formal degree
`μ(G)⁻¹`. -/
example {k G : Type*} [Field k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [CompactSpace G] (μ : HaarMeasureWithValues k G) (hμ : μ ⊤ ≠ 0) :
    haveI := (hasCompactMatrixCoefficients_iff_compactSpace_of_isTrivial
      (ρ := trivial k G k)).2 ‹_›
    (trivial k G k).HasFormalDegree μ (μ ⊤)⁻¹ := by
  refine hasFormalDegree_iff.2 fun l v w ↦ ?_
  have hl (x : k) : (l : Module.Dual k k) x = x * (l : Module.Dual k k) 1 := by
    simpa using (l : Module.Dual k k).map_smul x 1
  have hc : (trivial k G k).compactMatrixCoefficient (l ⊗ₜ v) =
      ⟨compactOpenIndicator ⊤ ((l : Module.Dual k k) v),
        compactOpenIndicator_mem_compactlySupported _ _⟩ := by
    ext g
    simp [-map_inv]
  rw [hc, integratedAction_trivial, CompactOpensAddContent.integral_compactOpenIndicator, hl v,
    hl w]
  simp only [smul_eq_mul]
  field_simp

section Complex

variable {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G V} [ρ.IsIrreducible]
  {μ : HaarMeasureWithValues ℂ G}

/-- For an irreducible admissible complex representation of a group with a compact open subgroup and
a nonzero bi-invariant Haar measure, `C_c^∞(G) → End(V)^∞` is surjective. -/
example [ρ.IsAdmissible] (hG : ∃ U : OpenSubgroup G, IsCompact (U : Set G)) (hμ : μ ≠ 0)
    (hμr : ∀ g, rightTranslation ℂ ℂ G g μ = μ) :
    Function.Surjective (integratedActionTwoSided μ ρ hμr) :=
  integratedActionTwoSided_surjective
    (IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAdmissible hG).surjective hμ hμr

/-- For an irreducible compact complex representation of a group with a compact open subgroup `U`
and a nonzero bi-invariant Haar measure, the formal degree splits `C_c^∞(G) → End(V)^∞`. -/
example [ρ.HasCompactMatrixCoefficients] {U : OpenSubgroup G} (hU : IsCompact (U : Set G))
    (hμ : μ ≠ 0) (hμr : ∀ g, rightTranslation ℂ ℂ G g μ = μ) :
    haveI : CompactSpace U := isCompact_iff_compactSpace.1 hU
    have hA : HasUnitProOrder ℂ U := hasUnitProOrder_of_algebra ℂ
    haveI := HasCompactMatrixCoefficients.isAdmissible (ρ := ρ) _ hU hA
    (integratedActionTwoSided μ ρ hμr).comp (ρ.formalDegreeSection μ ⟨U, hU, hA⟩) =
      IntertwiningMap.id _ :=
  have : CompactSpace U := isCompact_iff_compactSpace.1 hU
  have hA : HasUnitProOrder ℂ U := hasUnitProOrder_of_algebra ℂ
  have := HasCompactMatrixCoefficients.isAdmissible (ρ := ρ) _ hU hA
  open scoped ComplexOrder in
  (hasFormalDegree_formalDegree
    (IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAdmissible ⟨U, hU⟩).surjective
    hμ hμr).integratedActionTwoSided_comp_formalDegreeSection ⟨U, hU, hA⟩ hμr

end Complex

end TauCeti
