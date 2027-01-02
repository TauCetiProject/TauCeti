/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.Polar
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.SesquilinearForm.Orthogonal
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
import Mathlib.Analysis.LocallyConvex.HahnBanach
import TauCeti.Analysis.Normed.Ring.PseudoUniformizer
import TauCeti.Topology.Algebra.IsUniformGroup.Submodule
import TauCeti.Topology.Algebra.OpenMapping.FSpace
import TauCeti.Topology.UniformSpace.Equicontinuity.Comp

/-!
# Ranges of strong transposes

The strong transpose of a continuous linear map is given by precomposition. Its range always
annihilates the kernel of the original map. Under completeness and first-countability hypotheses
and with a Hausdorff polynormable codomain, a closed range gives equality with the annihilator
by open mapping and Hahn–Banach. This gives the forward direction of closed-range transposition.
A dense range gives injectivity of the transpose, and a right inverse `j` of `T` separates the
range of the transpose from every span of functionals vanishing on the image of `j`.

The transpose takes polars of images to preimages of polars, `(T '' s)° = (T′)⁻¹' s°`, and maps
equicontinuous families of functionals to equicontinuous families.

## Main declarations

* `ContinuousLinearMap.coe_range_precomp`
* `ContinuousLinearMap.range_precomp_le_orthogonalBilin_ker`
* `ContinuousLinearMap.range_precomp_le_ker_precomp`
* `ContinuousLinearMap.injective_precomp_of_denseRange`
* `ContinuousLinearMap.disjoint_range_precomp_span`
* `ContinuousLinearMap.polar_image`
* `ContinuousLinearMap.equicontinuous_precomp_comp`
* `ContinuousLinearMap.range_precomp_eq_orthogonalBilin_ker`
-/

public section

open Function Set Topology

namespace ContinuousLinearMap

variable {𝕜 E F : Type*}

section Algebraic

variable [NormedField 𝕜] [AddCommGroup E] [TopologicalSpace E] [Module 𝕜 E]
  [AddCommGroup F] [TopologicalSpace F] [Module 𝕜 F]

/-- The range of the transpose `precomp 𝕜 T` on strong duals, as a set, consists of the
compositions `b ∘ T`. -/
theorem coe_range_precomp (T : E →L[𝕜] F) :
    ((precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E).range : Set (StrongDual 𝕜 E)) =
      range fun b : StrongDual 𝕜 F ↦ b.comp T :=
  (rfl)

/-- The range of the adjoint annihilates the kernel. -/
theorem range_precomp_le_orthogonalBilin_ker (T : E →L[𝕜] F) :
    (precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E).range ≤
      T.ker.orthogonalBilin (topDualPairing 𝕜 E).flip := by
  rintro _ ⟨g, rfl⟩ x hx
  simp_all

/-- The transpose of a complex is a complex: if `T ∘ S = 0`, then every functional `b ∘ T`
vanishes on the range of `S`. -/
theorem range_precomp_le_ker_precomp {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [Module 𝕜 G] {S : G →L[𝕜] E} {T : E →L[𝕜] F} (h : T.comp S = 0) :
    LinearMap.range (precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E).toLinearMap ≤
      LinearMap.ker (precomp 𝕜 S : StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 G).toLinearMap := by
  rintro _ ⟨b, rfl⟩
  simp [comp_assoc, h]

/-- If `T` has dense range, then its transpose `precomp 𝕜 T` on strong duals is injective. -/
theorem injective_precomp_of_denseRange {T : E →L[𝕜] F} (hT : DenseRange T) :
    Injective (precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E) :=
  fun f g hfg ↦ DFunLike.coe_injective <|
    hT.equalizer f.continuous g.continuous (funext fun x ↦ DFunLike.congr_fun hfg x)

/-- If `j : F → E` is a right inverse of `T`, the range of the transpose `precomp 𝕜 T` meets the
span of any set `s` of functionals vanishing on the image of `j` trivially: every element of the
span vanishes on the image of `j`, and `b ∘ T` vanishes there only for `b = 0`. -/
theorem disjoint_range_precomp_span {T : E →L[𝕜] F} {j : F → E} (hj : ∀ y, T (j y) = y)
    {s : Set (StrongDual 𝕜 E)} (hs : ∀ ψ ∈ s, ∀ y, ψ (j y) = 0) :
    Disjoint (precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E).range (Submodule.span 𝕜 s) := by
  rw [Submodule.disjoint_def]
  rintro _ ⟨b, rfl⟩ hb
  have hv (y : F) : ∀ ψ ∈ Submodule.span 𝕜 s, ψ (j y) = 0 := by
    intro ψ hψ
    induction hψ using Submodule.span_induction with
    | mem x hx => exact hs x hx y
    | zero => simp
    | add x y _ _ hx hy => simp [hx, hy]
    | smul c x _ hx => simp [hx]
  have hb0 : b = 0 := ContinuousLinearMap.ext fun y ↦ by
    simpa [hj] using hv y _ hb
  simp [hb0]

/-- The polar of the image of a set under a continuous linear map `T` is the preimage of the polar
of the set under the transpose of `T`: `(T '' s)° = (T′)⁻¹' s°`. -/
theorem polar_image (T : E →L[𝕜] F) (s : Set E) :
    StrongDual.polar 𝕜 (T '' s) =
      (precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E) ⁻¹' StrongDual.polar 𝕜 s := by
  ext f
  simp [StrongDual.polar, LinearMap.polar_mem_iff]

/-- The transpose of a continuous linear map `T` maps equicontinuous families of continuous linear
functionals to equicontinuous families. -/
theorem equicontinuous_precomp_comp {ι : Type*} (T : E →L[𝕜] F) {f : ι → StrongDual 𝕜 F}
    (hf : Equicontinuous ((↑) ∘ f)) :
    Equicontinuous ((↑) ∘ (precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E) ∘ f) :=
  by simpa [Function.comp_def, coe_comp] using hf.comp_continuous T.continuous

end Algebraic

section Uniform

variable [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [IsUniformAddGroup E] [CompleteSpace E]
  [(𝓝 (0 : E)).IsCountablyGenerated] [ContinuousSMul 𝕜 E]
  [AddCommGroup F] [Module 𝕜 F] [UniformSpace F] [IsUniformAddGroup F] [CompleteSpace F]
  [(𝓝 (0 : F)).IsCountablyGenerated] [PolynormableSpace 𝕜 F] [T2Space F]

/-- If a continuous linear map `T : E →L[𝕜] F` from a complete first-countable uniform
topological vector space into a complete, first-countable Hausdorff polynormable space has
closed range, then the range of its transpose `T.precomp 𝕜` is the annihilator of `ker T`. -/
theorem range_precomp_eq_orthogonalBilin_ker (T : E →L[𝕜] F)
    (hT : IsClosed (LinearMap.range T.toLinearMap : Set F)) :
    (precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E).range =
      T.ker.orthogonalBilin (topDualPairing 𝕜 E).flip := by
  refine le_antisymm T.range_precomp_le_orthogonalBilin_ker fun φ hφ ↦ ?_
  let M := LinearMap.range T.toLinearMap
  have : CompleteSpace M := hT.completeSpace_coe
  have : (𝓝 (0 : M)).IsCountablyGenerated := by
    rw [nhds_induced]
    exact Filter.comap.isCountablyGenerated _ _
  have := TauCeti.NormedRing.IsTate.of_nontriviallyNormedField 𝕜
  let T₀ : E →L[𝕜] M := T.rangeRestrict
  have hT₀_surj : Function.Surjective T₀ := T.toLinearMap.surjective_rangeRestrict
  have hT₀_quot : IsQuotientMap T₀ := T₀.isQuotientMap_of_hasZeroSequenceOfUnits hT₀_surj
  -- Factor `φ` through the surjective map `T₀` and extend from `M` to `F` by Hahn–Banach.
  have hker : LinearMap.ker T₀.toLinearMap ≤ LinearMap.ker φ.toLinearMap := by
    intro x hx
    exact LinearMap.mem_ker.2 (hφ x (by simpa [T₀] using hx))
  let ψ₀ₗ : M →ₗ[𝕜] 𝕜 := T₀.toLinearMap.liftOfSurjective hT₀_surj ⟨φ.toLinearMap, hker⟩
  have hψ₀ (x : E) : ψ₀ₗ (T₀ x) = φ x := LinearMap.equivOfSurjective_apply _ hker
  have hψ₀_comp : ψ₀ₗ ∘ T₀ = φ := funext hψ₀
  have hψ₀_cont : Continuous ψ₀ₗ :=
    hT₀_quot.continuous_iff.2 (by rw [hψ₀_comp]; exact φ.continuous)
  obtain ⟨ψ, hψ⟩ := StrongDual.exists_extension M ⟨ψ₀ₗ, hψ₀_cont⟩
  refine ⟨ψ, ContinuousLinearMap.ext fun x ↦ ?_⟩
  have hx := hψ (T₀ x)
  exact hx.trans (hψ₀ x)

end Uniform

end ContinuousLinearMap
