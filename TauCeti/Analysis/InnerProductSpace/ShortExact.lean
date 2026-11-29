/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.ContinuousInverse
public import Mathlib.Topology.Algebra.Module.Equiv.Prod
public import Mathlib.Topology.Algebra.Module.Equiv.Submodule
public import TauCeti.Analysis.InnerProductSpace.OrthogonalLeftInverse
public import TauCeti.Analysis.InnerProductSpace.OrthogonalSplitting
public import TauCeti.Analysis.InnerProductSpace.Projection.Basic
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Exact

/-!
# Topological splittings of short exact sequences through Hilbert spaces

When the ambient space is a Hilbert space over an `RCLike` field, the Banach open mapping theorem
combined with orthogonal projection upgrades algebraic injectivity (with closed range) and
algebraic surjectivity to canonical continuous linear one-sided inverses:

* `ContinuousLinearMap.orthogonalLeftInverse`: for an injective bounded map `f : E →L[𝕜] H` from a
  Banach space into a Hilbert space with closed range, it agrees with
  `(f.equivRange _ _)⁻¹ ∘ P_{im f}`
  (`ContinuousLinearMap.orthogonalLeftInverse_eq_comp_orthogonalProjectionOnto`), the unique
  continuous linear left inverse of `f` vanishing on `(range f)ᗮ`
  (`ContinuousLinearMap.eq_orthogonalLeftInverse`).
* `ContinuousLinearMap.orthogonalRightInverse (ContinuousLinearMap.id 𝕜 H) g`: for a surjective
  bounded map `g : H →L[𝕜] F` from a Hilbert space onto a Banach space, inverting the bijection
  `g|_{(ker g)ᗮ} : (ker g)ᗮ → F` gives the unique continuous linear right inverse of `g` with range
  in `(ker g)ᗮ` (`ContinuousLinearMap.eq_orthogonalRightInverse`).

Combined with `Function.Exact.isClosed_range`, every algebraically short exact sequence
`0 → E₁ --f--> H₂ --g--> E₃ → 0` of bounded linear maps with `E₁, E₃` Banach spaces and `H₂` a
Hilbert space splits topologically: `f` admits its orthogonal left inverse `ρ`, `g` admits its
orthogonal right inverse `σ = ContinuousLinearMap.orthogonalRightInverse (.id 𝕜 H₂) g`, and
`f.coprod σ` is a continuous linear equivalence `E₁ × E₃ ≃L[𝕜] H₂` with inverse `ρ.prod g`
(`TauCeti.orthogonalShortExactEquiv`).

## References

* N. Bourbaki, *Topological Vector Spaces*, Chapter V (*Hilbert Spaces*), §1, no. 5–6.
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §19.1.
-/

public section

namespace ContinuousLinearMap

section OrthogonalInverses

open scoped InnerProductSpace

variable {𝕜 E H F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]

section LeftInverse

/-- **Evaluation formula for `f.orthogonalLeftInverse`**: for an injective continuous linear map
`f : E →L[𝕜] H` from a Banach space into a Hilbert space with closed range, project `H`
orthogonally onto `range f` and apply the Banach bounded inverse `(f.equivRange _ _)⁻¹`. -/
theorem orthogonalLeftInverse_eq_comp_orthogonalProjectionOnto
    (f : E →L[𝕜] H) (hf : Function.Injective f) (hclo : IsClosed (Set.range f)) :
    let : CompleteSpace f.range := hclo.completeSpace_coe
    f.orthogonalLeftInverse =
      (f.equivRange hf hclo).symm.toContinuousLinearMap ∘L
        f.range.orthogonalProjectionOnto := by
  have : CompleteSpace f.range := hclo.completeSpace_coe
  dsimp only
  symm
  refine eq_orthogonalLeftInverse ?_ fun y hy ↦ ?_
  · ext x
    have hproj : (f.range.orthogonalProjectionOnto (f x) : H) = f x := by
      rw [← Submodule.starProjection_apply]
      exact Submodule.starProjection_eq_self_iff.2 (LinearMap.mem_range_self _ x)
    have he : ((f.equivRange hf hclo x : f.range) : H) = f x :=
      congrArg Subtype.val (DFunLike.congr_fun (f.coe_linearMap_equivRange hf hclo) x)
    simp only [comp_apply, ContinuousLinearEquiv.coe_coe, id_apply,
      ContinuousLinearEquiv.symm_apply_eq]
    exact Subtype.ext (hproj.trans he.symm)
  · have hmem : y ∈ f.rangeᗮ := by
      rintro _ ⟨x, rfl⟩
      exact hy x
    have h0 : f.range.orthogonalProjectionOnto y = 0 :=
      LinearMap.mem_ker.1 (Submodule.ker_orthogonalProjectionOnto.ge hmem)
    simp [h0]

/-- Pointwise evaluation formula for `f.orthogonalLeftInverse`: project `y` orthogonally onto
`range f` and apply the inverse of `f.equivRange`. -/
theorem orthogonalLeftInverse_apply
    (f : E →L[𝕜] H) (hf : Function.Injective f) (hclo : IsClosed (Set.range f)) (y : H) :
    let : CompleteSpace f.range := hclo.completeSpace_coe
    f.orthogonalLeftInverse y =
      (f.equivRange hf hclo).symm (f.range.orthogonalProjectionOnto y) := by
  rw [f.orthogonalLeftInverse_eq_comp_orthogonalProjectionOnto hf hclo]
  rfl

end LeftInverse

/-- In an exact sequence `0 → E --f--> H` followed by `H --q--> G`, with `E` a Banach space, `H` a
Hilbert space, and `G` a `T₁` topological module, `f` admits a continuous linear left inverse. -/
theorem HasLeftInverse.of_injective_of_exact_of_innerProductSpace {G : Type*} [TopologicalSpace G]
    [AddCommMonoid G] [Module 𝕜 G] [T1Space G] {f : E →L[𝕜] H} {q : H →L[𝕜] G}
    (hf : Function.Injective f) (hfq : Function.Exact f q) : f.HasLeftInverse :=
  .of_injective_of_isClosed_range hf
    (by simpa only [LinearMap.coe_range, coe_coe] using hfq.isClosed_range)

section RightInverse
variable (g : H →L[𝕜] F)

omit [CompleteSpace F] in
private theorem range_comp_subtypeL_orthogonal_eq_top (hg : Function.Surjective g) :
    (g ∘L g.kerᗮ.subtypeL).range = ⊤ :=
  have : CompleteSpace g.ker := g.isClosed_ker.completeSpace_coe
  g.range_comp_subtypeL_orthogonal.trans (LinearMap.range_eq_top.2 hg)

private noncomputable def restrictOrthogonalEquiv (hg : Function.Surjective g) : g.kerᗮ ≃L[𝕜] F :=
  ContinuousLinearEquiv.ofBijective (g ∘L g.kerᗮ.subtypeL) g.ker_comp_subtypeL_orthogonal
    (range_comp_subtypeL_orthogonal_eq_top g hg)

private noncomputable def rightInverseCandidate (hg : Function.Surjective g) : F →L[𝕜] H :=
  g.kerᗮ.subtypeL ∘L (restrictOrthogonalEquiv g hg).symm.toContinuousLinearMap

private theorem isOrthogonalRightInverse_rightInverseCandidate (hg : Function.Surjective g) :
    IsOrthogonalRightInverse (ContinuousLinearMap.id 𝕜 H) g
      (rightInverseCandidate g hg) where
  rightInverse y := by
    rw [rightInverseCandidate, comp_apply, ContinuousLinearEquiv.coe_coe,
      ← comp_apply g g.kerᗮ.subtypeL]
    exact (restrictOrthogonalEquiv g hg).apply_symm_apply y
  inner_eq_zero y k hk := by
    dsimp only [ContinuousLinearMap.id_apply]
    exact Submodule.inner_left_of_mem_orthogonal hk (Submodule.coe_mem _)

/-- For a surjective continuous linear map `g : H →L[𝕜] F` from a Hilbert space onto a Banach
space, `ContinuousLinearMap.orthogonalRightInverse (.id 𝕜 H) g` is a right inverse of `g` taking
values in `(ker g)ᗮ`. -/
theorem isOrthogonalRightInverse_orthogonalRightInverse (hg : Function.Surjective g) :
    IsOrthogonalRightInverse (ContinuousLinearMap.id 𝕜 H) g
      (orthogonalRightInverse (ContinuousLinearMap.id 𝕜 H) g) :=
  (isOrthogonalRightInverse_rightInverseCandidate g
    hg).isOrthogonalRightInverse_orthogonalRightInverse

private theorem rightInverseCandidate_eq_orthogonalRightInverse (hg : Function.Surjective g) :
    rightInverseCandidate g hg = orthogonalRightInverse (ContinuousLinearMap.id 𝕜 H) g :=
  (isOrthogonalRightInverse_rightInverseCandidate g hg).eq_orthogonalRightInverse
    Function.injective_id

/-- `orthogonalRightInverse (.id 𝕜 H) g` is a right inverse of `g`. -/
theorem rightInverse_orthogonalRightInverse (hg : Function.Surjective g) :
    Function.RightInverse (orthogonalRightInverse (ContinuousLinearMap.id 𝕜 H) g) g :=
  (g.isOrthogonalRightInverse_orthogonalRightInverse hg).rightInverse

@[simp] theorem apply_orthogonalRightInverse (hg : Function.Surjective g) (y : F) :
    g (orthogonalRightInverse (ContinuousLinearMap.id 𝕜 H) g y) = y :=
  g.rightInverse_orthogonalRightInverse hg y

@[simp] theorem self_comp_orthogonalRightInverse (hg : Function.Surjective g) :
    g ∘L orthogonalRightInverse (ContinuousLinearMap.id 𝕜 H) g = ContinuousLinearMap.id 𝕜 F :=
  ContinuousLinearMap.ext (g.rightInverse_orthogonalRightInverse hg)

/-- Composing `orthogonalRightInverse (.id 𝕜 H) g` on the left of `g` recovers the orthogonal
projection onto `(ker g)ᗮ`. -/
@[simp] theorem orthogonalRightInverse_comp_self (hg : Function.Surjective g) :
    orthogonalRightInverse (ContinuousLinearMap.id 𝕜 H) g ∘L g = g.kerᗮ.starProjection := by
  have : CompleteSpace g.ker := g.isClosed_ker.completeSpace_coe
  rw [← rightInverseCandidate_eq_orthogonalRightInverse g hg]
  set e := restrictOrthogonalEquiv g hg
  ext x
  have hx : e (g.kerᗮ.orthogonalProjectionOnto x) = g x := by
    simp only [e, restrictOrthogonalEquiv, ContinuousLinearEquiv.coeFn_ofBijective, comp_apply,
      Submodule.subtypeL_apply, Submodule.coe_orthogonalProjectionOnto_apply]
    exact DFunLike.congr_fun g.comp_starProjection_orthogonal_ker x
  have hsymm : e.symm (g x) = g.kerᗮ.orthogonalProjectionOnto x :=
    e.injective (by rw [e.apply_symm_apply, hx])
  simpa only [rightInverseCandidate, comp_apply, Submodule.subtypeL_apply,
    ContinuousLinearEquiv.coe_coe, Submodule.starProjection_apply] using
    congrArg Subtype.val hsymm

/-- `orthogonalRightInverse (.id 𝕜 H) g` is injective, so its kernel is `⊥`. -/
@[simp] theorem ker_orthogonalRightInverse (hg : Function.Surjective g) :
    (orthogonalRightInverse (ContinuousLinearMap.id 𝕜 H) g).ker = ⊥ :=
  LinearMap.ker_eq_bot.2 (g.rightInverse_orthogonalRightInverse hg).injective

/-- The range of `orthogonalRightInverse (.id 𝕜 H) g` is `(ker g)ᗮ`. -/
@[simp] theorem range_orthogonalRightInverse (hg : Function.Surjective g) :
    (orthogonalRightInverse (ContinuousLinearMap.id 𝕜 H) g).range = g.kerᗮ := by
  rw [← rightInverseCandidate_eq_orthogonalRightInverse g hg, rightInverseCandidate,
    toLinearMap_comp, ContinuousLinearEquiv.toLinearMap_toContinuousLinearMap,
    LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _),
    Submodule.toLinearMap_subtypeL, Submodule.range_subtype]

omit [CompleteSpace H] [CompleteSpace F] in
/-- **Uniqueness of the Hilbert-space orthogonal right inverse.** Any continuous linear right
inverse of `g` whose range is contained in `(ker g)ᗮ` equals
`orthogonalRightInverse (.id 𝕜 H) g`. -/
theorem eq_orthogonalRightInverse {R : F →L[𝕜] H}
    (hR : g ∘L R = ContinuousLinearMap.id 𝕜 F) (hrange : R.range ≤ g.kerᗮ) :
    R = orthogonalRightInverse (ContinuousLinearMap.id 𝕜 H) g := by
  refine IsOrthogonalRightInverse.eq_orthogonalRightInverse (ι := ContinuousLinearMap.id 𝕜 H)
    Function.injective_id ⟨fun y ↦ DFunLike.congr_fun hR y, fun y k hk ↦ ?_⟩
  dsimp only [ContinuousLinearMap.id_apply]
  exact Submodule.inner_left_of_mem_orthogonal hk (hrange (LinearMap.mem_range_self _ y))

end RightInverse

/-- Every surjective continuous linear map from a Hilbert space onto a Banach space admits a
continuous linear right inverse. -/
theorem HasRightInverse.of_surjective_of_innerProductSpace {g : H →L[𝕜] F}
    (hg : Function.Surjective g) : g.HasRightInverse :=
  ⟨orthogonalRightInverse (ContinuousLinearMap.id 𝕜 H) g,
    g.rightInverse_orthogonalRightInverse hg⟩

end OrthogonalInverses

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
    (E × F) ≃L[𝕜] H :=
  have : CompleteSpace f.range := hfg.isClosed_range.completeSpace_coe
  have hclo' : IsClosed (Set.range f) := by
    simpa only [LinearMap.coe_range, ContinuousLinearMap.coe_coe] using hfg.isClosed_range
  let e₁ : E ≃L[𝕜] f.range := f.equivRange hf hclo'
  let e₂ : f.rangeᗮ ≃L[𝕜] F :=
    (ContinuousLinearEquiv.ofEq f.rangeᗮ g.kerᗮ (by rw [hfg.linearMap_ker_eq])).trans
      (ContinuousLinearMap.restrictOrthogonalEquiv g hg)
  (e₁.prodCongr e₂.symm).trans
    (f.range.prodEquivOfIsTopCompl f.rangeᗮ f.range.isTopCompl_orthogonal)

@[simp] theorem orthogonalShortExactEquiv_apply
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g)
    (xz : E × F) :
    orthogonalShortExactEquiv hf hfg hg xz =
      f xz.1 + ContinuousLinearMap.orthogonalRightInverse (ContinuousLinearMap.id 𝕜 H) g xz.2 := by
  have : CompleteSpace f.range := hfg.isClosed_range.completeSpace_coe
  simp only [orthogonalShortExactEquiv, ContinuousLinearEquiv.trans_apply,
    ContinuousLinearEquiv.prodCongr_apply, Submodule.prodEquivOfIsTopCompl_apply]
  congr 1
  exact DFunLike.congr_fun (g.rightInverseCandidate_eq_orthogonalRightInverse hg) xz.2

@[simp] theorem orthogonalShortExactEquiv_symm_apply
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g)
    (y : H) :
    (orthogonalShortExactEquiv hf hfg hg).symm y =
      (f.orthogonalLeftInverse y, g y) := by
  have : CompleteSpace f.range := hfg.isClosed_range.completeSpace_coe
  have hclo' : IsClosed (Set.range f) := by
    simpa only [LinearMap.coe_range, ContinuousLinearMap.coe_coe] using hfg.isClosed_range
  rw [orthogonalShortExactEquiv, ContinuousLinearEquiv.symm_trans_apply,
    ContinuousLinearEquiv.prodCongr_symm, ContinuousLinearEquiv.prodCongr_apply,
    Submodule.prodEquivOfIsTopCompl_symm_apply]
  ext
  · exact (f.orthogonalLeftInverse_apply hf hclo' y).symm
  · dsimp only [ContinuousLinearEquiv.symm_symm, ContinuousLinearEquiv.trans_apply,
      ContinuousLinearMap.restrictOrthogonalEquiv, ContinuousLinearEquiv.coeFn_ofBijective,
      ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, ContinuousLinearEquiv.ofEq]
    have hsum : (f.range.projectionOntoL f.rangeᗮ f.range.isTopCompl_orthogonal y : H) +
        (f.rangeᗮ.projectionOntoL f.range f.range.isTopCompl_orthogonal.symm y : H) = y :=
      Submodule.projection_add_projection_eq_self f.range.isTopCompl_orthogonal.isCompl y
    have hker :
        g (f.range.projectionOntoL f.rangeᗮ f.range.isTopCompl_orthogonal y : H) = 0 := by
      have hmem : (f.range.projectionOntoL f.rangeᗮ f.range.isTopCompl_orthogonal y : H) ∈
          f.range := Submodule.coe_mem _
      rw [← ContinuousLinearMap.coe_coe, ← LinearMap.mem_ker]
      exact hfg.linearMap_ker_eq.ge hmem
    calc g (f.rangeᗮ.projectionOntoL f.range f.range.isTopCompl_orthogonal.symm y : H)
        = g ((f.range.projectionOntoL f.rangeᗮ f.range.isTopCompl_orthogonal y : H) +
            (f.rangeᗮ.projectionOntoL f.range f.range.isTopCompl_orthogonal.symm y : H)) := by
          rw [map_add, hker, zero_add]
      _ = g y := by rw [hsum]

@[simp] theorem toContinuousLinearMap_orthogonalShortExactEquiv
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g) :
    (orthogonalShortExactEquiv hf hfg hg : E × F →L[𝕜] H) =
      f.coprod (ContinuousLinearMap.orthogonalRightInverse (ContinuousLinearMap.id 𝕜 H) g) := by
  apply ContinuousLinearMap.ext
  rintro ⟨x, z⟩
  simp

@[simp] theorem toContinuousLinearMap_orthogonalShortExactEquiv_symm
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g) :
    ((orthogonalShortExactEquiv hf hfg hg).symm : H →L[𝕜] E × F) =
      f.orthogonalLeftInverse.prod g := by
  ext y <;> simp

end ShortExact

end TauCeti
