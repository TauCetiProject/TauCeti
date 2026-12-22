/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Category.Orbibundle
public import TauCeti.Geometry.Manifold.Etale.Effective
public import TauCeti.Geometry.Manifold.Groupoid.Examples
public import TauCeti.Topology.CategoryTheory.Groupoid.Effective.TrivialGerbe

/-!
# Smooth trivial gerbes and their effective reduction

Given a `C^n` manifold `N` and a discrete group `K`, the trivial gerbe `SingleObj K × Discrete N`
inherits `C^n` étale manifold structures on objects (`Homeomorph.pullbackChartedSpace` along
`TauCeti.TrivialGerbe.objectHomeomorph`) and total arrows (`IsLocalHomeomorph.chartedSpaceComap`
along source), making source and target `C^n` local diffeomorphisms.

Comparing with the smooth unit groupoid `Discrete N`
(`TauCeti.Geometry.Manifold.Groupoid.Examples`), `TauCeti.TrivialGerbe.effectiveQuotientEquivalence`
upgrades to `C^n` diffeomorphisms on objects (`effectiveQuotientObjectDiffeomorph`) and total arrows
(`effectiveQuotientArrowDiffeomorph`), while for nontrivial `K` and nonempty `N` there is no
categorical equivalence with `Discrete N` (`TauCeti.TrivialGerbe.isEmpty_equivalence_discrete`).

A representation `σ` of a discrete monoid `K` on `F` makes the trivial bundle with fibre `F` over
`SingleObj K × Discrete N` an orbibundle, every arrow `(k, x)` acting by `σ k`
(`TauCeti.TrivialGerbe.orbibundle`). The bundle on objects is trivial, but when `2 ≠ 0` in `𝕜` and
some `k` acts by `-1`, as the generator of `ℤ/2` does in its sign representation on `ℝ`, its
only invariant section is zero (`TauCeti.TrivialGerbe.invariantSections_orbibundle_eq_bot`): the
isotropy of the point `[*/K]` is kept in its orbibundles.

## References

* A. Adem, J. Leida and Y. Ruan, *Orbifolds and Stringy Topology*, Cambridge University Press,
  2007, Chapter 1, Section 1.2.
* I. Moerdijk, *Orbifolds as groupoids: an introduction*, Section 2.4.
-/

public section

open CategoryTheory Topology
open scoped Manifold ContDiff

namespace TauCeti.TrivialGerbe

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H]
  (K N : Type*) [TopologicalSpace N] [ChartedSpace H N]

/-- Objects of the trivial gerbe `SingleObj K × Discrete N` carry the charted-space structure
pulled back from `N` along `objectHomeomorph`. -/
@[instance_reducible]
def chartedSpaceObjects : ChartedSpace H (SingleObj K × Discrete N) :=
  (objectHomeomorph K N).pullbackChartedSpace

/-- Objects of `SingleObj K × Discrete N` form a `C^n` manifold whenever `N` does. -/
theorem isManifold_objects (I : ModelWithCorners 𝕜 E H) (n : ℕ∞ω) [IsManifold I n N] :
    letI := chartedSpaceObjects (H := H) K N
    IsManifold I n (SingleObj K × Discrete N) :=
  (objectHomeomorph K N).pullback_isManifold I n

/-- The object space of `SingleObj K × Discrete N` is `C^n` diffeomorphic to `N`. -/
def objectDiffeomorph (I : ModelWithCorners 𝕜 E H) (n : ℕ∞ω) :
    letI := chartedSpaceObjects (H := H) K N
    (SingleObj K × Discrete N) ≃ₘ^n⟮I, I⟯ N :=
  (objectHomeomorph K N).pullbackDiffeomorph I n

@[simp]
theorem objectDiffeomorph_apply (I : ModelWithCorners 𝕜 E H) (n : ℕ∞ω)
    (x : SingleObj K × Discrete N) :
    letI := chartedSpaceObjects (H := H) K N
    objectDiffeomorph K N I n x = x.2.as := by
  let := chartedSpaceObjects (H := H) K N; simp [objectDiffeomorph]

@[simp]
theorem objectDiffeomorph_symm_apply (I : ModelWithCorners 𝕜 E H) (n : ℕ∞ω) (y : N) :
    letI := chartedSpaceObjects (H := H) K N
    (objectDiffeomorph K N I n).symm y = (SingleObj.star K, ⟨y⟩) := by
  let := chartedSpaceObjects (H := H) K N; simp [objectDiffeomorph]

@[simp]
theorem objectDiffeomorph_toHomeomorph (I : ModelWithCorners 𝕜 E H) (n : ℕ∞ω) :
    letI := chartedSpaceObjects (H := H) K N
    (objectDiffeomorph K N I n).toHomeomorph = objectHomeomorph K N := by
  let := chartedSpaceObjects (H := H) K N; simp [objectDiffeomorph]

section Monoid

variable [Monoid K] [TopologicalSpace K] [DiscreteTopology K]

/-- For discrete `K`, total arrows of `SingleObj K × Discrete N` carry the charted-space structure
pulled back from objects along the locally homeomorphic source. -/
@[instance_reducible]
noncomputable def chartedSpaceArrows :
    ChartedSpace H (Quiver.Total (SingleObj K × Discrete N)) :=
  letI := chartedSpaceObjects (H := H) K N
  (isLocalHomeomorph_source K N).chartedSpaceComap

/-- For discrete `K`, total arrows of `SingleObj K × Discrete N` form a `C^n` manifold whenever
`N` does. -/
theorem isManifold_arrows (I : ModelWithCorners 𝕜 E H) (n : ℕ∞ω) [IsManifold I n N] :
    letI := chartedSpaceObjects (H := H) K N
    letI := chartedSpaceArrows (H := H) K N
    IsManifold I n (Quiver.Total (SingleObj K × Discrete N)) :=
  letI := chartedSpaceObjects (H := H) K N
  haveI := isManifold_objects K N I n
  (isLocalHomeomorph_source K N).isManifold_chartedSpaceComap

/-- The source map of `SingleObj K × Discrete N` is a `C^n` local diffeomorphism. -/
theorem isLocalDiffeomorph_source (I : ModelWithCorners 𝕜 E H) (n : ℕ∞ω) :
    letI := chartedSpaceObjects (H := H) K N
    letI := chartedSpaceArrows (H := H) K N
    IsLocalDiffeomorph I I n
      (Quiver.Total.left :
        Quiver.Total (SingleObj K × Discrete N) → SingleObj K × Discrete N) :=
  letI := chartedSpaceObjects (H := H) K N
  (isLocalHomeomorph_source K N).isLocalDiffeomorph_chartedSpaceComap

/-- The target map of `SingleObj K × Discrete N` is a `C^n` local diffeomorphism. -/
theorem isLocalDiffeomorph_target (I : ModelWithCorners 𝕜 E H) (n : ℕ∞ω) :
    letI := chartedSpaceObjects (H := H) K N
    letI := chartedSpaceArrows (H := H) K N
    IsLocalDiffeomorph I I n
      (Quiver.Total.right :
        Quiver.Total (SingleObj K × Discrete N) → SingleObj K × Discrete N) :=
  target_eq_source K N ▸ isLocalDiffeomorph_source K N I n

/-- For discrete `K`, a map into `Quiver.Total (SingleObj K × Discrete N)` is `C^n` iff it is
continuous and its composite with the source is `C^n`. -/
theorem contMDiff_arrows_iff
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
    {I : ModelWithCorners 𝕜 E H} {n : ℕ∞ω}
    {f : M → Quiver.Total (SingleObj K × Discrete N)} :
    letI := chartedSpaceObjects (H := H) K N
    letI := chartedSpaceArrows (H := H) K N
    ContMDiff J I n f ↔ Continuous f ∧ ContMDiff J I n (Quiver.Total.left ∘ f) :=
  letI := chartedSpaceObjects (H := H) K N
  (isLocalHomeomorph_source K N).contMDiff_chartedSpaceComap_iff

end Monoid

section Group

variable [Group K] [TopologicalSpace K]

/-- On objects, `effectiveQuotientToDiscrete K N` upgrades to a `C^n` diffeomorphism between
`EffectiveQuotient (SingleObj K × Discrete N)` and `Discrete N`. -/
def effectiveQuotientObjectDiffeomorph (I : ModelWithCorners 𝕜 E H) (n : ℕ∞ω) :
    letI := chartedSpaceObjects (H := H) K N
    EffectiveQuotient (SingleObj K × Discrete N) ≃ₘ^n⟮I, I⟯ Discrete N :=
  letI := chartedSpaceObjects (H := H) K N
  ((EffectiveQuotient.objDiffeomorph I n (SingleObj K × Discrete N)).symm.trans
    (objectDiffeomorph K N I n)).trans (UnitGroupoid.objectDiffeomorph I n N).symm

@[simp]
theorem coe_effectiveQuotientObjectDiffeomorph (I : ModelWithCorners 𝕜 E H) (n : ℕ∞ω) :
    letI := chartedSpaceObjects (H := H) K N
    ⇑(effectiveQuotientObjectDiffeomorph K N I n) = (effectiveQuotientToDiscrete K N).obj := by
  let := chartedSpaceObjects (H := H) K N
  funext y
  obtain ⟨x, rfl⟩ := (EffectiveQuotient.objHomeomorph (SingleObj K × Discrete N)).surjective y
  simp [effectiveQuotientObjectDiffeomorph, EffectiveQuotient.objEquiv_symm_toEffectiveQuotient_obj]

@[simp]
theorem coe_effectiveQuotientObjectDiffeomorph_symm (I : ModelWithCorners 𝕜 E H) (n : ℕ∞ω) :
    letI := chartedSpaceObjects (H := H) K N
    ⇑(effectiveQuotientObjectDiffeomorph K N I n).symm =
      (discreteToEffectiveQuotient K N).obj := by
  let := chartedSpaceObjects (H := H) K N
  exact funext fun z ↦ (effectiveQuotientObjectDiffeomorph K N I n).injective (by simp)

@[simp]
theorem effectiveQuotientObjectDiffeomorph_toHomeomorph (I : ModelWithCorners 𝕜 E H) (n : ℕ∞ω) :
    letI := chartedSpaceObjects (H := H) K N
    (effectiveQuotientObjectDiffeomorph K N I n).toHomeomorph =
      effectiveQuotientObjectHomeomorph K N := by
  let := chartedSpaceObjects (H := H) K N
  exact Homeomorph.ext fun y ↦ by simp

section Etale

variable [DiscreteTopology K]

/-- **Smooth effective quotient of the trivial gerbe.** On total arrows,
`effectiveQuotientToDiscrete K N` upgrades to a `C^n` diffeomorphism between
`Quiver.Total (EffectiveQuotient (SingleObj K × Discrete N))` and `Quiver.Total (Discrete N)`. -/
noncomputable def effectiveQuotientArrowDiffeomorph (I : ModelWithCorners 𝕜 E H) (n : ℕ∞ω) :
    letI := chartedSpaceObjects (H := H) K N
    letI := EffectiveQuotient.chartedSpaceArrows (H := H) (isLocalHomeomorph_source K N)
    Quiver.Total (EffectiveQuotient (SingleObj K × Discrete N)) ≃ₘ^n⟮I, I⟯
      Quiver.Total (Discrete N) :=
  letI := chartedSpaceObjects (H := H) K N
  letI := EffectiveQuotient.chartedSpaceArrows (H := H) (isLocalHomeomorph_source K N)
  { toEquiv := (effectiveQuotientArrowHomeomorph K N).toEquiv
    contMDiff_toFun :=
      (UnitGroupoid.isLocalDiffeomorph_source.comp_contMDiff_iff
        (effectiveQuotientArrowHomeomorph K N).continuous).1 <| by
          simpa [Function.comp_def, Prefunctor.mapTotal_left] using
            (effectiveQuotientObjectDiffeomorph K N I n).contMDiff.comp
              (EffectiveQuotient.contMDiff_source (isLocalHomeomorph_source K N))
    contMDiff_invFun :=
      (EffectiveQuotient.contMDiff_arrows_iff (isLocalHomeomorph_source K N)).mpr
        ⟨(effectiveQuotientArrowHomeomorph K N).symm.continuous, by
          simpa [Function.comp_def, discreteToEffectiveQuotient_obj] using
            (effectiveQuotientObjectDiffeomorph K N I n).symm.contMDiff.comp
              UnitGroupoid.isLocalDiffeomorph_source.contMDiff⟩ }

@[simp]
theorem coe_effectiveQuotientArrowDiffeomorph (I : ModelWithCorners 𝕜 E H) (n : ℕ∞ω) :
    letI := chartedSpaceObjects (H := H) K N
    letI := EffectiveQuotient.chartedSpaceArrows (H := H) (isLocalHomeomorph_source K N)
    ⇑(effectiveQuotientArrowDiffeomorph K N I n) =
      (effectiveQuotientToDiscrete K N).toPrefunctor.mapTotal :=
  coe_effectiveQuotientArrowHomeomorph K N

@[simp]
theorem coe_effectiveQuotientArrowDiffeomorph_symm (I : ModelWithCorners 𝕜 E H) (n : ℕ∞ω) :
    letI := chartedSpaceObjects (H := H) K N
    letI := EffectiveQuotient.chartedSpaceArrows (H := H) (isLocalHomeomorph_source K N)
    ⇑(effectiveQuotientArrowDiffeomorph K N I n).symm =
      (discreteToEffectiveQuotient K N).toPrefunctor.mapTotal :=
  coe_effectiveQuotientArrowHomeomorph_symm K N

@[simp]
theorem effectiveQuotientArrowDiffeomorph_toHomeomorph (I : ModelWithCorners 𝕜 E H) (n : ℕ∞ω) :
    letI := chartedSpaceObjects (H := H) K N
    letI := EffectiveQuotient.chartedSpaceArrows (H := H) (isLocalHomeomorph_source K N)
    (effectiveQuotientArrowDiffeomorph K N I n).toHomeomorph =
      effectiveQuotientArrowHomeomorph K N :=
  Homeomorph.ext fun _ ↦ rfl

end Etale

end Group

section Orbibundle

variable [Monoid K] [TopologicalSpace K] [DiscreteTopology K]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- A representation `σ` of `K` on `F` makes the trivial bundle with fibre `F` over the trivial
gerbe `[N/K] = SingleObj K × Discrete N` an orbibundle: the arrow `(k, x)` acts by `σ k`. Every
isotropy monoid `End x` is `K` (times the trivial endomorphisms of `Discrete N`), acting on the
fibre by `σ`. -/
noncomputable def orbibundle (I : ModelWithCorners 𝕜 E H) (n : ℕ∞ω) (σ : K →* F →L[𝕜] F) :
    letI := chartedSpaceObjects (H := H) K N
    letI := chartedSpaceArrows (H := H) K N
    Orbibundle I n F (Bundle.Trivial (SingleObj K × Discrete N) F) :=
  letI := chartedSpaceObjects (H := H) K N
  letI := chartedSpaceArrows (H := H) K N
  Orbibundle.ofTrivial (fun a ↦ σ a.1)
    (fun _ ↦ by simp [SingleObj.id_as_one, ContinuousLinearMap.one_def])
    (fun _ _ ↦ by simp [SingleObj.comp_as_mul, ContinuousLinearMap.mul_def]) fun a₀ ↦ by
      -- The arrow label in `K` is locally constant, since `K` is discrete.
      have h : IsLocallyConstant fun a : Quiver.Total (SingleObj K × Discrete N) ↦ a.hom.1 :=
        (IsLocallyConstant.iff_continuous _).2 <| by
          simpa [Function.comp_def, arrowHomeomorph_apply] using
            continuous_fst.comp (arrowHomeomorph K N).continuous
      exact (contMDiffAt_const (c := σ a₀.hom.1)).congr_of_eventuallyEq <|
        (h.eventually_eq a₀).mono fun a ha ↦ by simp only [ha]

@[simp]
theorem orbibundle_act (I : ModelWithCorners 𝕜 E H) (n : ℕ∞ω) (σ : K →* F →L[𝕜] F)
    {x y : SingleObj K × Discrete N} (a : x ⟶ y) :
    letI := chartedSpaceObjects (H := H) K N
    letI := chartedSpaceArrows (H := H) K N
    (orbibundle K N I n σ).act a = σ a.1 :=
  letI := chartedSpaceObjects (H := H) K N
  letI := chartedSpaceArrows (H := H) K N
  Orbibundle.ofTrivial_act _ _ _ _ a

/-- **The trivial gerbe with a sign has no nonzero invariant section.** If `2 ≠ 0` in `𝕜` and
some `k : K` acts on `F` by `-1`, for instance the generator of `ℤ/2` in its sign representation
on `F = ℝ`, the only invariant section of the orbibundle of `σ` on `[N/K]` is zero, although the
bundle on objects is trivial. So invariant sections of an orbibundle need not contain a local
frame. -/
theorem invariantSections_orbibundle_eq_bot [NeZero (2 : 𝕜)] (I : ModelWithCorners 𝕜 E H)
    (n : ℕ∞ω) (σ : K →* F →L[𝕜] F) {k : K} (hk : σ k = -1) :
    letI := chartedSpaceObjects (H := H) K N
    letI := chartedSpaceArrows (H := H) K N
    (orbibundle K N I n σ).invariantSections I = ⊥ := by
  let := chartedSpaceObjects (H := H) K N
  let := chartedSpaceArrows (H := H) K N
  refine (Submodule.eq_bot_iff _).2 fun s hs ↦ ContMDiffSection.ext fun x ↦ ?_
  -- The arrow `(k, 𝟙 x.2) : x ⟶ x` of the product category. Arrows of `SingleObj K` are by
  -- definition the elements of `K` (Mathlib's `SingleObj.id_as_one` and `SingleObj.comp_as_mul`
  -- use the same identification), so `k` is an arrow `x.1 ⟶ x.1`.
  simpa using (orbibundle K N I n σ).eq_zero_of_mem_invariantSections_of_act_eq_neg hs
    (Prod.mkHom (X₁ := x.1) (X₂ := x.1) k (𝟙 x.2)) fun v ↦ by simp [hk]

end Orbibundle

end TauCeti.TrivialGerbe
