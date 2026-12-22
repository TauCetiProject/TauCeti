/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
import Mathlib.Analysis.LocallyConvex.HahnBanach
import TauCeti.Analysis.LocallyConvex.Transpose

/-!
# The dual of the cohomology of a complex with closed range

Let `E₀ →d₀ E₁ →d₁ E₂` be continuous linear maps with `d₁ ∘ d₀ = 0`. Its cohomology at `E₁` is
`H = ker d₁ ⧸ range d₀`, written as
`LinearMap.ker d₁ ⧸ (LinearMap.range d₀).comap (LinearMap.ker d₁).subtype` and carrying the
quotient of the subspace topology. The transposed complex `E₂′ → E₁′ → E₀′` of strong duals has
the transposes `d₁′ = precomp 𝕜 d₁` and `d₀′ = precomp 𝕜 d₀`
(`ContinuousLinearMap.range_precomp_le_ker_precomp`), and its cohomology at `E₁′` is
`H′ = ker d₀′ ⧸ range d₁′`. A quotient of a subspace of a space of continuous linear maps does not
elaborate (the quotient instance is not found through `Submodule.addCommGroup`), so `H′` is
written as the kernel of the map `E₁′ ⧸ range d₁′ → E₀′` induced by `d₀′`, which is the same
space.

This file identifies `H′` with the continuous dual of `H`. A functional `φ` on `E₁` with
`φ ∘ d₀ = 0` restricts to `ker d₁` and vanishes on `range d₀`, and every `ψ ∘ d₁` vanishes on
`ker d₁`, so the class of `φ` in `H′` defines the continuous functional `[x] ↦ φ x` on `H`
(`ContinuousLinearMap.kerLiftQPrecompToStrongDual`). This map is

* surjective when `E₁` is locally convex
  (`ContinuousLinearMap.surjective_kerLiftQPrecompToStrongDual`): by the Hahn–Banach theorem a
  functional on `H`, pulled back to `ker d₁`, extends to `E₁`, and the extension vanishes on
  `range d₀ ⊆ ker d₁`;
* injective when `E₁` and `E₂` are Fréchet spaces and `d₁` has closed range
  (`ContinuousLinearMap.injective_kerLiftQPrecompToStrongDual`): a functional vanishing on
  `ker d₁` is of the form `ψ ∘ d₁` by the closed-range theorem
  `ContinuousLinearMap.range_precomp_eq_orthogonalBilin_ker`.

Together they give the linear isomorphism
`ContinuousLinearMap.kerLiftQPrecompEquivStrongDual : H′ ≃ₗ[𝕜] StrongDual 𝕜 H`. No closedness of
`range d₀` is needed: when it fails, `H` is not Hausdorff and its dual is that of its Hausdorff
quotient. This is the algebraic part of the duality between the cohomology of a complex of
Fréchet spaces with closed ranges and that of its strong transpose complex; it does not compare
the topologies of the two sides.

## Main declarations

* `ContinuousLinearMap.range_precomp_le_ker_precomp`: the transpose of a complex is a complex.
* `ContinuousLinearMap.kerLiftQPrecompToStrongDual`: the map `H′ → StrongDual 𝕜 H`.
* `ContinuousLinearMap.surjective_kerLiftQPrecompToStrongDual`,
  `ContinuousLinearMap.injective_kerLiftQPrecompToStrongDual`.
* `ContinuousLinearMap.kerLiftQPrecompEquivStrongDual`: `H′ ≃ₗ[𝕜] StrongDual 𝕜 H`.

## References

* H. Komatsu, *Projective and injective limits of weakly compact sequences of locally convex
  spaces*, J. Math. Soc. Japan **19** (1967), 366–383, Theorem 19.
-/

public section

open Topology

namespace ContinuousLinearMap

variable {𝕜 E₀ E₁ E₂ : Type*}

section Algebraic

variable [NormedField 𝕜]
  [AddCommGroup E₀] [TopologicalSpace E₀] [Module 𝕜 E₀]
  [AddCommGroup E₁] [TopologicalSpace E₁] [Module 𝕜 E₁]
  [AddCommGroup E₂] [TopologicalSpace E₂] [Module 𝕜 E₂]
  {d₀ : E₀ →L[𝕜] E₁} {d₁ : E₁ →L[𝕜] E₂}

/-- The transpose of a complex is a complex: if `d₁ ∘ d₀ = 0`, then every functional `ψ ∘ d₁`
vanishes on the range of `d₀`. -/
theorem range_precomp_le_ker_precomp (h : d₁.comp d₀ = 0) :
    LinearMap.range (precomp 𝕜 d₁ : StrongDual 𝕜 E₂ →L[𝕜] StrongDual 𝕜 E₁).toLinearMap ≤
      LinearMap.ker (precomp 𝕜 d₀ : StrongDual 𝕜 E₁ →L[𝕜] StrongDual 𝕜 E₀).toLinearMap := by
  rintro _ ⟨ψ, rfl⟩
  rw [LinearMap.mem_ker, coe_coe, coe_coe, precomp_apply, precomp_apply, comp_assoc, h, comp_zero]

/-- The class of a functional `φ` on `E₁` in `E₁′ ⧸ range d₁′` lies in the cohomology of the
transposed complex, the kernel of the map induced by `d₀′`, exactly when `φ ∘ d₀ = 0`. -/
theorem mk_mem_ker_liftQ_precomp_iff (h : d₁.comp d₀ = 0) (φ : StrongDual 𝕜 E₁) :
    Submodule.Quotient.mk φ ∈ LinearMap.ker ((LinearMap.range
        (precomp 𝕜 d₁ : StrongDual 𝕜 E₂ →L[𝕜] StrongDual 𝕜 E₁).toLinearMap).liftQ
          (precomp 𝕜 d₀ : StrongDual 𝕜 E₁ →L[𝕜] StrongDual 𝕜 E₀).toLinearMap
          (range_precomp_le_ker_precomp h)) ↔ φ.comp d₀ = 0 := by
  simp [LinearMap.mem_ker]

/-- The pairing of the cohomology of the transposed complex with the cohomology of a complex
`E₀ →d₀ E₁ →d₁ E₂`. The cohomology `ker d₀′ ⧸ range d₁′` of the transposed complex is written as
the kernel of the map `E₁′ ⧸ range d₁′ → E₀′` induced by `d₀′`. The class of a functional `φ` on
`E₁` with `φ ∘ d₀ = 0` is sent to the functional `[x] ↦ φ x` on the cohomology
`ker d₁ ⧸ range d₀`; it is well defined because `φ` vanishes on `range d₀` and every `ψ ∘ d₁`
vanishes on `ker d₁`. -/
noncomputable def kerLiftQPrecompToStrongDual (h : d₁.comp d₀ = 0) :
    LinearMap.ker ((LinearMap.range
        (precomp 𝕜 d₁ : StrongDual 𝕜 E₂ →L[𝕜] StrongDual 𝕜 E₁).toLinearMap).liftQ
          (precomp 𝕜 d₀ : StrongDual 𝕜 E₁ →L[𝕜] StrongDual 𝕜 E₀).toLinearMap
          (range_precomp_le_ker_precomp h)) →ₗ[𝕜]
      StrongDual 𝕜 (LinearMap.ker d₁.toLinearMap ⧸
        (LinearMap.range d₀.toLinearMap).comap (LinearMap.ker d₁.toLinearMap).subtype) where
  toFun q := Submodule.liftQL _
    ((LinearMap.range (precomp 𝕜 d₁ : StrongDual 𝕜 E₂ →L[𝕜] StrongDual 𝕜 E₁).toLinearMap).liftQ
      (precomp 𝕜 (LinearMap.ker d₁.toLinearMap).subtypeL :
        StrongDual 𝕜 E₁ →L[𝕜] StrongDual 𝕜 (LinearMap.ker d₁.toLinearMap)).toLinearMap
      (by
        rintro _ ⟨ψ, rfl⟩
        refine LinearMap.mem_ker.2 (ext fun x ↦ ?_)
        simp) q.val) <| by
    obtain ⟨q, hq⟩ := q
    obtain ⟨φ, rfl⟩ := Submodule.mkQ_surjective _ q
    rintro x ⟨y, hy⟩
    rw [coe_coe, Submodule.subtype_apply] at hy
    have hφ := congr($(LinearMap.mem_ker.1 hq) y)
    simp only [Submodule.mkQ_apply, Submodule.liftQ_apply, coe_coe, precomp_apply, comp_apply,
      zero_apply, hy] at hφ
    simpa using hφ
  map_add' q q' := by
    ext x
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
    simp
  map_smul' c q := by
    ext x
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
    simp

/-- The class of a functional `φ` on `E₁` with `φ ∘ d₀ = 0` acts on the class of `x ∈ ker d₁` by
`φ x`. -/
@[simp]
theorem kerLiftQPrecompToStrongDual_mk_mk (h : d₁.comp d₀ = 0) (φ : StrongDual 𝕜 E₁)
    (hφ : Submodule.Quotient.mk φ ∈ LinearMap.ker ((LinearMap.range
        (precomp 𝕜 d₁ : StrongDual 𝕜 E₂ →L[𝕜] StrongDual 𝕜 E₁).toLinearMap).liftQ
          (precomp 𝕜 d₀ : StrongDual 𝕜 E₁ →L[𝕜] StrongDual 𝕜 E₀).toLinearMap
          (range_precomp_le_ker_precomp h)))
    (x : LinearMap.ker d₁.toLinearMap) :
    kerLiftQPrecompToStrongDual h ⟨Submodule.Quotient.mk φ, hφ⟩ (Submodule.Quotient.mk x) = φ x :=
  (rfl)

end Algebraic

section Surjective

variable [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
  [AddCommGroup E₀] [TopologicalSpace E₀] [Module 𝕜 E₀]
  [AddCommGroup E₁] [TopologicalSpace E₁] [Module 𝕜 E₁] [PolynormableSpace 𝕜 E₁]
  [AddCommGroup E₂] [TopologicalSpace E₂] [Module 𝕜 E₂]

/-- Every continuous functional on the cohomology `ker d₁ ⧸ range d₀` of a complex whose middle
space is locally convex is induced by a continuous functional `φ` on `E₁` with `φ ∘ d₀ = 0`, by the
Hahn–Banach theorem. -/
theorem surjective_kerLiftQPrecompToStrongDual {d₀ : E₀ →L[𝕜] E₁} {d₁ : E₁ →L[𝕜] E₂}
    (h : d₁.comp d₀ = 0) : Function.Surjective (kerLiftQPrecompToStrongDual h) := by
  intro ψ
  -- Extend the pullback of `ψ` to `ker d₁` to a functional `φ` on `E₁`.
  obtain ⟨φ, hφ⟩ := StrongDual.exists_extension _ (ψ.comp (Submodule.mkQL _))
  have hφ₀ : φ.comp d₀ = 0 := ext fun y ↦ by
    have hy : d₀ y ∈ LinearMap.ker d₁.toLinearMap := LinearMap.mem_ker.2 congr($h y)
    have hy₀ : (Submodule.Quotient.mk ⟨d₀ y, hy⟩ :
        LinearMap.ker d₁.toLinearMap ⧸
          (LinearMap.range d₀.toLinearMap).comap (LinearMap.ker d₁.toLinearMap).subtype) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2 ⟨y, rfl⟩
    simpa [hy₀] using hφ ⟨d₀ y, hy⟩
  refine ⟨⟨Submodule.Quotient.mk φ, LinearMap.mem_ker.2 ?_⟩, ext fun x ↦ ?_⟩
  · simpa using hφ₀
  · obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
    simpa using hφ x

end Surjective

section Injective

variable [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
  [AddCommGroup E₀] [TopologicalSpace E₀] [Module 𝕜 E₀]
  [AddCommGroup E₁] [Module 𝕜 E₁] [UniformSpace E₁] [IsUniformAddGroup E₁] [CompleteSpace E₁]
  [(𝓝 (0 : E₁)).IsCountablyGenerated] [ContinuousSMul 𝕜 E₁]
  [AddCommGroup E₂] [Module 𝕜 E₂] [UniformSpace E₂] [IsUniformAddGroup E₂] [CompleteSpace E₂]
  [(𝓝 (0 : E₂)).IsCountablyGenerated] [PolynormableSpace 𝕜 E₂] [T2Space E₂]

/-- If `d₁` is a continuous linear map with closed range between Fréchet spaces, then a functional
`φ` on `E₁` with `φ ∘ d₀ = 0` that vanishes on `ker d₁` is of the form `ψ ∘ d₁`, by the closed-range
theorem; so the pairing of the cohomology of the transposed complex with the cohomology
`ker d₁ ⧸ range d₀` is nondegenerate on the side of the transposed complex. -/
theorem injective_kerLiftQPrecompToStrongDual {d₀ : E₀ →L[𝕜] E₁} {d₁ : E₁ →L[𝕜] E₂}
    (h : d₁.comp d₀ = 0) (hd₁ : IsClosed (LinearMap.range d₁.toLinearMap : Set E₂)) :
    Function.Injective (kerLiftQPrecompToStrongDual h) := by
  refine (injective_iff_map_eq_zero _).2 fun ⟨q, hq⟩ hq₀ ↦ ?_
  obtain ⟨φ, rfl⟩ := Submodule.mkQ_surjective _ q
  refine Subtype.ext ((Submodule.Quotient.mk_eq_zero _).2 ?_)
  rw [d₁.range_precomp_eq_orthogonalBilin_ker hd₁, Submodule.mem_orthogonalBilin]
  intro x hx
  simpa using congr($hq₀ (Submodule.Quotient.mk ⟨x, hx⟩))

end Injective

section Equiv

variable [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
  [AddCommGroup E₀] [TopologicalSpace E₀] [Module 𝕜 E₀]
  [AddCommGroup E₁] [Module 𝕜 E₁] [UniformSpace E₁] [IsUniformAddGroup E₁] [CompleteSpace E₁]
  [(𝓝 (0 : E₁)).IsCountablyGenerated] [ContinuousSMul 𝕜 E₁] [PolynormableSpace 𝕜 E₁]
  [AddCommGroup E₂] [Module 𝕜 E₂] [UniformSpace E₂] [IsUniformAddGroup E₂] [CompleteSpace E₂]
  [(𝓝 (0 : E₂)).IsCountablyGenerated] [PolynormableSpace 𝕜 E₂] [T2Space E₂]
  {d₀ : E₀ →L[𝕜] E₁} {d₁ : E₁ →L[𝕜] E₂}

/-- **Duality for the cohomology of a complex with closed range.** Let `E₀ →d₀ E₁ →d₁ E₂` be a
complex, `d₁ ∘ d₀ = 0`, with `E₁` and `E₂` Fréchet spaces and `d₁` of closed range. Then the
cohomology `ker d₀′ ⧸ range d₁′` of the transposed complex `E₂′ → E₁′ → E₀′` of strong duals,
written as the kernel of the map `E₁′ ⧸ range d₁′ → E₀′` induced by `d₀′`, is the continuous dual
of the cohomology `ker d₁ ⧸ range d₀`: the class of `φ` acts on the class of `x` by `φ x`. -/
noncomputable def kerLiftQPrecompEquivStrongDual (h : d₁.comp d₀ = 0)
    (hd₁ : IsClosed (LinearMap.range d₁.toLinearMap : Set E₂)) :
    LinearMap.ker ((LinearMap.range
        (precomp 𝕜 d₁ : StrongDual 𝕜 E₂ →L[𝕜] StrongDual 𝕜 E₁).toLinearMap).liftQ
          (precomp 𝕜 d₀ : StrongDual 𝕜 E₁ →L[𝕜] StrongDual 𝕜 E₀).toLinearMap
          (range_precomp_le_ker_precomp h)) ≃ₗ[𝕜]
      StrongDual 𝕜 (LinearMap.ker d₁.toLinearMap ⧸
        (LinearMap.range d₀.toLinearMap).comap (LinearMap.ker d₁.toLinearMap).subtype) :=
  .ofBijective (kerLiftQPrecompToStrongDual h)
    ⟨injective_kerLiftQPrecompToStrongDual h hd₁, surjective_kerLiftQPrecompToStrongDual h⟩

/-- The duality isomorphism `ContinuousLinearMap.kerLiftQPrecompEquivStrongDual` is the map
`ContinuousLinearMap.kerLiftQPrecompToStrongDual`. -/
@[simp]
theorem coe_kerLiftQPrecompEquivStrongDual (h : d₁.comp d₀ = 0)
    (hd₁ : IsClosed (LinearMap.range d₁.toLinearMap : Set E₂)) :
    ⇑(kerLiftQPrecompEquivStrongDual h hd₁) = kerLiftQPrecompToStrongDual h :=
  (rfl)

/-- The inverse of the duality isomorphism `ContinuousLinearMap.kerLiftQPrecompEquivStrongDual`
sends a functional `ψ` on the cohomology `ker d₁ ⧸ range d₀` to the class of any functional `φ` on
`E₁` with `φ ∘ d₀ = 0` inducing it, that is, with `ψ [x] = φ x` for every `x ∈ ker d₁`. -/
theorem kerLiftQPrecompEquivStrongDual_symm_eq_mk (h : d₁.comp d₀ = 0)
    (hd₁ : IsClosed (LinearMap.range d₁.toLinearMap : Set E₂))
    (ψ : StrongDual 𝕜 (LinearMap.ker d₁.toLinearMap ⧸
      (LinearMap.range d₀.toLinearMap).comap (LinearMap.ker d₁.toLinearMap).subtype))
    (φ : StrongDual 𝕜 E₁)
    (hφ : Submodule.Quotient.mk φ ∈ LinearMap.ker ((LinearMap.range
        (precomp 𝕜 d₁ : StrongDual 𝕜 E₂ →L[𝕜] StrongDual 𝕜 E₁).toLinearMap).liftQ
          (precomp 𝕜 d₀ : StrongDual 𝕜 E₁ →L[𝕜] StrongDual 𝕜 E₀).toLinearMap
          (range_precomp_le_ker_precomp h)))
    (hψ : ∀ x, ψ (Submodule.Quotient.mk x) = φ x) :
    (kerLiftQPrecompEquivStrongDual h hd₁).symm ψ = ⟨Submodule.Quotient.mk φ, hφ⟩ := by
  rw [LinearEquiv.symm_apply_eq]
  ext x
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
  simp [hψ]

end Equiv

end ContinuousLinearMap
