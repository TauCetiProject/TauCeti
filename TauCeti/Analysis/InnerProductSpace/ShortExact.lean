/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.OrthogonalLeftInverse
public import TauCeti.Analysis.InnerProductSpace.OrthogonalSplitting.Hilbert
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Exact

/-!
# Topological splittings of short exact sequences through Hilbert spaces

Combined with `Function.Exact.isClosed_range`, every algebraically short exact sequence
`0 → E₁ --f--> H₂ --g--> E₃ → 0` of bounded linear maps with `E₁, E₃` Banach spaces and `H₂` a
Hilbert space splits topologically:

* `ContinuousLinearMap.HasLeftInverse.of_injective_of_exact_of_innerProductSpace`: `f` admits its
  orthogonal left inverse `ρ = f.orthogonalLeftInverse`.
* `ContinuousLinearMap.HasRightInverse.of_surjective_of_innerProductSpace` (from
  `TauCeti.Analysis.InnerProductSpace.OrthogonalSplitting.Hilbert`): `g` admits its orthogonal
  right inverse `σ = ContinuousLinearMap.orthogonalRightInverse (.id 𝕜 H₂) g`.
* `TauCeti.orthogonalLeftInverse_comp_orthogonalRightInverse`,
  `TauCeti.comp_orthogonalLeftInverse_add_orthogonalRightInverse_comp`: `ρ ∘ σ = 0` and
  `f ∘ ρ + σ ∘ g = id`.
* `TauCeti.orthogonalShortExactEquiv`: `f.coprod σ` is a continuous linear equivalence
  `E₁ × E₃ ≃L[𝕜] H₂` with inverse `ρ.prod g`.

## References

* N. Bourbaki, *Topological Vector Spaces*, Chapter V (*Hilbert Spaces*), §1, no. 5–6.
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §19.1.
-/

public section

namespace ContinuousLinearMap

open scoped InnerProductSpace

/-- In an exact sequence `0 → E --f--> H` followed by `H --q--> G`, with `E` a Banach space, `H` a
Hilbert space, and `G` a `T₁` topological module, `f` admits a continuous linear left inverse. -/
theorem HasLeftInverse.of_injective_of_exact_of_innerProductSpace
    {𝕜 E H G : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    [TopologicalSpace G] [AddCommMonoid G] [Module 𝕜 G] [T1Space G]
    {f : E →L[𝕜] H} {q : H →L[𝕜] G}
    (hf : Function.Injective f) (hfq : Function.Exact f q) : f.HasLeftInverse :=
  .of_injective_of_isClosed_range hf
    (by simpa only [LinearMap.coe_range, coe_coe] using hfq.isClosed_range)

end ContinuousLinearMap

namespace TauCeti

section ShortExact

open scoped InnerProductSpace

variable {𝕜 E H F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
  {f : E →L[𝕜] H} {g : H →L[𝕜] F}

/-- In an algebraically short exact sequence `0 → E --f--> H --g--> F → 0` with `E, F` Banach
spaces and `H` a Hilbert space, the orthogonal left inverse of `f` annihilates the orthogonal
right inverse of `g`. -/
@[simp] theorem orthogonalLeftInverse_comp_orthogonalRightInverse
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g) :
    f.orthogonalLeftInverse ∘L
      ContinuousLinearMap.orthogonalRightInverse (ContinuousLinearMap.id 𝕜 H) g = 0 := by
  have h : f.HasLeftInverse := .of_injective_of_exact_of_innerProductSpace hf hfg
  apply ContinuousLinearMap.coe_injective
  rw [ContinuousLinearMap.toLinearMap_comp, ContinuousLinearMap.toLinearMap_zero,
    ← LinearMap.range_le_ker_iff, g.range_orthogonalRightInverse hg,
    f.ker_orthogonalLeftInverse h, (Function.Exact.linearMap_ker_eq hfg).symm]

@[simp] theorem orthogonalLeftInverse_orthogonalRightInverse_apply
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g)
    (z : F) :
    f.orthogonalLeftInverse
      (ContinuousLinearMap.orthogonalRightInverse (ContinuousLinearMap.id 𝕜 H) g z) = 0 :=
  DFunLike.congr_fun (orthogonalLeftInverse_comp_orthogonalRightInverse hf hfg hg) z

/-- In an algebraically short exact sequence `0 → E --f--> H --g--> F → 0` with `E, F` Banach
spaces and `H` a Hilbert space, the projections `f ∘ ρ` and `σ ∘ g` built from the orthogonal
inverses sum to the identity on `H`. -/
theorem comp_orthogonalLeftInverse_add_orthogonalRightInverse_comp
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g) :
    f ∘L f.orthogonalLeftInverse +
      ContinuousLinearMap.orthogonalRightInverse (ContinuousLinearMap.id 𝕜 H) g ∘L g =
        ContinuousLinearMap.id 𝕜 H := by
  have h : f.HasLeftInverse := .of_injective_of_exact_of_innerProductSpace hf hfg
  have := h.hasOrthogonalProjection_range
  have : CompleteSpace g.ker := g.isClosed_ker.completeSpace_coe
  rw [ContinuousLinearMap.comp_orthogonalLeftInverse_eq_starProjection h,
    g.orthogonalRightInverse_comp_self hg]
  have hker : f.range = g.ker := (Function.Exact.linearMap_ker_eq hfg).symm
  ext x
  have hproj : f.range.starProjection = g.ker.starProjection := by congr!
  rw [add_apply, hproj, ContinuousLinearMap.id_apply]
  exact Submodule.starProjection_add_starProjection_orthogonal x

/-- **Orthogonal topological splitting of a short exact sequence through a Hilbert space.**
An algebraically short exact sequence `0 → E --f--> H --g--> F → 0` of bounded linear maps, with
`E, F` Banach spaces and `H` a Hilbert space, induces a canonical continuous linear equivalence
`E × F ≃L[𝕜] H` sending `(x, z)` to `f x + orthogonalRightInverse (.id 𝕜 H) g z`, with
inverse `f.orthogonalLeftInverse.prod g`. -/
noncomputable def orthogonalShortExactEquiv
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g) :
    (E × F) ≃L[𝕜] H := by
  have hker : f.range = g.ker := (Function.Exact.linearMap_ker_eq hfg).symm
  have hclo : IsClosed (Set.range (f : E → H)) := by
    simpa only [LinearMap.coe_range, ContinuousLinearMap.coe_coe] using hfg.isClosed_range
  have : CompleteSpace g.ker := g.isClosed_ker.completeSpace_coe
  exact (((f.equivRange hf hclo).trans (ContinuousLinearEquiv.ofEq _ _ hker)).prodCongr
    (g.orthogonalKerEquiv hg).symm).trans
    (g.ker.prodEquivOfIsTopCompl g.kerᗮ g.ker.isTopCompl_orthogonal)

@[simp] theorem orthogonalShortExactEquiv_apply
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g)
    (xz : E × F) :
    orthogonalShortExactEquiv hf hfg hg xz =
      f xz.1 + ContinuousLinearMap.orthogonalRightInverse (ContinuousLinearMap.id 𝕜 H) g xz.2 := by
  have hker : f.range = g.ker := (Function.Exact.linearMap_ker_eq hfg).symm
  have hclo : IsClosed (Set.range (f : E → H)) := by
    simpa only [LinearMap.coe_range, ContinuousLinearMap.coe_coe] using hfg.isClosed_range
  have : CompleteSpace g.ker := g.isClosed_ker.completeSpace_coe
  dsimp only [orthogonalShortExactEquiv]
  rw [ContinuousLinearEquiv.trans_apply, Submodule.prodEquivOfIsTopCompl_apply,
    ContinuousLinearEquiv.prodCongr_apply, ContinuousLinearEquiv.trans_apply]
  dsimp only
  rw [← g.orthogonalRightInverse_apply hg]
  have hf1 : (((ContinuousLinearEquiv.ofEq _ _ hker) ((f.equivRange hf hclo) xz.1) : g.ker) : H) =
      f xz.1 :=
    congrArg Subtype.val (DFunLike.congr_fun (f.coe_linearMap_equivRange hf hclo) xz.1)
  exact congrArg (· + _) hf1

@[simp] theorem orthogonalShortExactEquiv_symm_apply
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g)
    (y : H) :
    (orthogonalShortExactEquiv hf hfg hg).symm y =
      (f.orthogonalLeftInverse y, g y) := by
  have hker : f.range = g.ker := (Function.Exact.linearMap_ker_eq hfg).symm
  have hclo : IsClosed (Set.range (f : E → H)) := by
    simpa only [LinearMap.coe_range, ContinuousLinearMap.coe_coe] using hfg.isClosed_range
  have : CompleteSpace g.ker := g.isClosed_ker.completeSpace_coe
  have : CompleteSpace f.range := hclo.completeSpace_coe
  dsimp only [orthogonalShortExactEquiv]
  rw [ContinuousLinearEquiv.symm_trans_apply, Submodule.prodEquivOfIsTopCompl_symm_apply,
    ContinuousLinearEquiv.prodCongr_symm, ContinuousLinearEquiv.prodCongr_apply,
    ContinuousLinearEquiv.symm_trans_apply, ContinuousLinearEquiv.symm_symm, Prod.mk.injEq]
  refine ⟨?_, ?_⟩
  · rw [f.orthogonalLeftInverse_apply hf hclo y]
    congr 1
    apply Subtype.ext
    change (g.ker.orthogonalProjectionOnto y : H) = (f.range.orthogonalProjectionOnto y : H)
    simp only [Submodule.coe_orthogonalProjectionOnto_apply, hker]
  · rw [g.orthogonalKerEquiv_apply hg]
    have hsum := (g.ker.prodEquivOfIsTopCompl g.kerᗮ g.ker.isTopCompl_orthogonal).apply_symm_apply y
    rw [Submodule.prodEquivOfIsTopCompl_symm_apply, Submodule.prodEquivOfIsTopCompl_apply] at hsum
    have hgsum := congrArg g hsum
    dsimp only at hgsum ⊢
    have hg0 : g (g.ker.projectionOntoL g.kerᗮ g.ker.isTopCompl_orthogonal y : H) = 0 :=
      LinearMap.mem_ker.mp (Submodule.coe_mem _)
    rw [map_add, hg0, zero_add] at hgsum
    exact hgsum

@[simp] theorem toContinuousLinearMap_orthogonalShortExactEquiv
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g) :
    (orthogonalShortExactEquiv hf hfg hg : E × F →L[𝕜] H) =
      f.coprod (ContinuousLinearMap.orthogonalRightInverse (ContinuousLinearMap.id 𝕜 H) g) := by
  ext xz <;> simp

@[simp] theorem toContinuousLinearMap_orthogonalShortExactEquiv_symm
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g) :
    ((orthogonalShortExactEquiv hf hfg hg).symm : H →L[𝕜] E × F) =
      f.orthogonalLeftInverse.prod g := by
  ext y <;> simp

end ShortExact

end TauCeti
