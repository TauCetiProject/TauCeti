/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Determinant

/-!
# Naturality of `C^n` determinant lines

The determinant line `det E = ⋀ʳ E` of a vector bundle (`TauCeti.DetBundle`) is natural in the
bundle, compatible with pullback and trivial on lines, by homeomorphisms of total spaces
(`TauCeti.DetBundle.congrModelHomeomorph`, `TauCeti.DetBundle.pullbackHomeomorph`,
`TauCeti.DetBundle.lineHomeomorph`). This file shows that these are `C^n` diffeomorphisms over the
identity of the base, so that `det` is a functor on `C^n` vector bundles and their `C^n` fibrewise
linear isomorphisms. Over `ℂ` with `n = ∞`, the determinant line of a holomorphic vector bundle is
thus natural in holomorphic bundle isomorphisms, commutes with holomorphic pullback, and is the
bundle itself for a holomorphic line bundle, all by biholomorphisms of total spaces.

* A `C^n` fibrewise linear isomorphism `e` between bundles with finite-dimensional model fibres
  `F₁` and `F'` induces the `C^n` diffeomorphism `TauCeti.DetBundle.congrModelDiffeomorph e`,
  `v₁ ∧ ⋯ ∧ vᵣ ↦ e v₁ ∧ ⋯ ∧ e vᵣ` on each fibre. Read in the induced charts it is multiplication by
  the determinant of the coordinate expression of `e`
  (`TauCeti.DetBundle.chartCoord_congrModelEquiv`), a polynomial in the matrix entries of that
  expression. For a common model fibre this is `TauCeti.DetBundle.congrDiffeomorph`, which
  preserves identities, composition and inverses.
* For a continuous map `f`, the pullback of `det E` along `f` and the determinant line of the
  pullback of `E` are identified by `TauCeti.DetBundle.pullbackDiffeomorph`, and for a line bundle
  `L`, `det L` is identified with `L` by `TauCeti.DetBundle.lineDiffeomorph`. In the induced charts
  both are constant linear maps, so both are `C^n` for every `n` with no smoothness assumption on
  `E`, `L` or `f`.

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §3.
* Daniel Huybrechts, *Complex Geometry: An Introduction*, Springer, 2005, Section 2.2.
-/

public section

noncomputable section

open Bundle Module
open scoped Manifold ContDiff

namespace TauCeti.DetBundle

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {B : Type*} [TopologicalSpace B]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] {HB : Type*}
  [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB} [ChartedSpace HB B] {n : ℕ∞ω}

/-! ### Functoriality in `C^n` bundle isomorphisms -/

section ModelCongr

variable {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] [FiniteDimensional 𝕜 F₁]
  {E₁ : B → Type*} [∀ x, AddCommGroup (E₁ x)] [∀ x, Module 𝕜 (E₁ x)]
  [∀ x, TopologicalSpace (E₁ x)] [TopologicalSpace (TotalSpace F₁ E₁)]
  [FiberBundle F₁ E₁] [VectorBundle 𝕜 F₁ E₁]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F'] [FiniteDimensional 𝕜 F']
  {E' : B → Type*} [∀ x, AddCommGroup (E' x)] [∀ x, Module 𝕜 (E' x)]
  [∀ x, TopologicalSpace (E' x)] [TopologicalSpace (TotalSpace F' E')]
  [FiberBundle F' E'] [VectorBundle 𝕜 F' E']

/-- The determinant line transport `TauCeti.DetBundle.congrModelEquiv e` of a `C^n` fibrewise
linear isomorphism `e` is `C^n` on total spaces. -/
theorem contMDiff_congrModelEquiv (e : ∀ x, E₁ x ≃L[𝕜] E' x)
    (he : ContMDiff (IB.prod 𝓘(𝕜, F₁)) (IB.prod 𝓘(𝕜, F')) n
      (fun p : TotalSpace F₁ E₁ ↦ TotalSpace.mk' F' p.proj (e p.proj p.snd))) :
    ContMDiff (IB.prod 𝓘(𝕜, 𝕜)) (IB.prod 𝓘(𝕜, 𝕜)) n
      (fun p : TotalSpace 𝕜 (DetBundle 𝕜 F₁ E₁) ↦ TotalSpace.mk' 𝕜
        (E := DetBundle 𝕜 F' E') p.proj (congrModelEquiv e p.proj p.snd)) := by
  have : ∀ x, IsTopologicalAddGroup (E' x) := VectorBundle.isTopologicalAddGroup 𝕜 F' E'
  have : ∀ x, ContinuousSMul 𝕜 (E' x) := VectorBundle.continuousSMul 𝕜 F' E'
  have hS := (contMDiff_hom_bundle_iff (fun x ↦ (e x : E₁ x →L[𝕜] E' x))).2 he
  refine contMDiff_bundleMap_of_contMDiffAt_coordinates
    (fun x (v : DetBundle 𝕜 F₁ E₁ x) ↦ congrModelEquiv (F' := F') (E' := E') e x v) fun a ↦ ?_
  have hr : finrank 𝕜 F₁ = finrank 𝕜 F' := by
    let : FiniteDimensional 𝕜 (E₁ a) := VectorBundle.finiteDimensional 𝕜 F₁ E₁ a
    rw [← VectorBundle.finrank_eq 𝕜 F₁ E₁ a, ← VectorBundle.finrank_eq 𝕜 F' E' a]
    exact (e a).toLinearEquiv.finrank_eq
  -- The determinant, in the bases `Module.finBasis`, of an operator `F₁ → F'` is a polynomial in
  -- its matrix entries, hence smooth.
  let D : (F₁ →L[𝕜] F') → 𝕜 := fun A ↦
    (Module.finBasis 𝕜 F').continuousDet fun j ↦ A (Module.finBasis 𝕜 F₁ (Fin.cast hr.symm j))
  have hD : ContDiff 𝕜 n D :=
    (Module.finBasis 𝕜 F').continuousDet.toContinuousMultilinearMap.contDiff.comp
      (contDiff_pi.2 fun j ↦ (ContinuousLinearMap.apply 𝕜 F'
        (Module.finBasis 𝕜 F₁ (Fin.cast hr.symm j))).contDiff)
  refine ⟨fun x ↦ D (ContinuousLinearMap.inCoordinates F₁ E₁ F' E' a x a x (e x)) •
      ContinuousLinearMap.id 𝕜 𝕜, ?_, ?_⟩
  · -- The coordinate expression of `e` at `a` is `C^n` at `a`, being that of a `C^n` section of
    -- the Hom bundle.
    exact (hD.contMDiff.contMDiffAt.comp a ((contMDiffAt_hom_bundle _).1 (hS a)).2).smul
      contMDiffAt_const
  · rintro x ⟨hx, hx'⟩ v
    rw [trivializationAt_baseSet] at hx hx'
    rw [trivializationAt_apply_mk hx', trivializationAt_apply_mk hx,
      chartCoord_congrModelEquiv e hr _ _ hx hx']
    simp [D, ContinuousLinearMap.inCoordinates]

variable (e : ∀ x, E₁ x ≃L[𝕜] E' x)
  (he : ContMDiff (IB.prod 𝓘(𝕜, F₁)) (IB.prod 𝓘(𝕜, F')) n
    (fun p : TotalSpace F₁ E₁ ↦ TotalSpace.mk' F' p.proj (e p.proj p.snd)))

/-- **Functoriality of the determinant line in `C^n` bundle isomorphisms.** A `C^n` fibrewise
linear isomorphism `e` between vector bundles with finite-dimensional model fibres `F₁` and `F'`,
not necessarily the same, induces a `C^n` diffeomorphism of the total spaces of their determinant
lines over the identity of the base, which is `TauCeti.DetBundle.congrModelEquiv e` on each fibre.
Over `ℂ` with `n = ∞`, a biholomorphic isomorphism of holomorphic vector bundles induces a
biholomorphic isomorphism of their determinant lines. -/
def congrModelDiffeomorph :
    TotalSpace 𝕜 (DetBundle 𝕜 F₁ E₁) ≃ₘ^n⟮IB.prod 𝓘(𝕜, 𝕜), IB.prod 𝓘(𝕜, 𝕜)⟯
      TotalSpace 𝕜 (DetBundle 𝕜 F' E') :=
  bundleDiffeomorph (congrModelEquiv e) (contMDiff_congrModelEquiv e he)

@[simp]
theorem congrModelDiffeomorph_apply (p : TotalSpace 𝕜 (DetBundle 𝕜 F₁ E₁)) :
    congrModelDiffeomorph e he p = ⟨p.proj, congrModelEquiv e p.proj p.snd⟩ :=
  bundleDiffeomorph_apply _ _ p

@[simp]
theorem congrModelDiffeomorph_symm_apply (p : TotalSpace 𝕜 (DetBundle 𝕜 F' E')) :
    (congrModelDiffeomorph e he).symm p = ⟨p.proj, (congrModelEquiv e p.proj).symm p.snd⟩ :=
  bundleDiffeomorph_symm_apply _ _ p

/-- The underlying homeomorphism of `TauCeti.DetBundle.congrModelDiffeomorph` is
`TauCeti.DetBundle.congrModelHomeomorph`. -/
@[simp]
theorem toHomeomorph_congrModelDiffeomorph :
    (congrModelDiffeomorph e he).toHomeomorph = congrModelHomeomorph e he.continuous :=
  Homeomorph.ext fun p ↦ by simp

end ModelCongr

section Congr

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  {E : B → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module 𝕜 (E x)]
  [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle 𝕜 F E]
  {E' : B → Type*} [∀ x, AddCommGroup (E' x)] [∀ x, Module 𝕜 (E' x)]
  [∀ x, TopologicalSpace (E' x)] [TopologicalSpace (TotalSpace F E')]
  [FiberBundle F E'] [VectorBundle 𝕜 F E']
  {E'' : B → Type*} [∀ x, AddCommGroup (E'' x)] [∀ x, Module 𝕜 (E'' x)]
  [∀ x, TopologicalSpace (E'' x)] [TopologicalSpace (TotalSpace F E'')]
  [FiberBundle F E''] [VectorBundle 𝕜 F E'']

/-- The isomorphism `TauCeti.DetBundle.congrEquiv e` of determinant lines induced by a `C^n`
fibrewise linear isomorphism `e` between bundles with the same model fibre is `C^n` on total
spaces. -/
theorem contMDiff_congrEquiv (e : ∀ x, E x ≃L[𝕜] E' x)
    (he : ContMDiff (IB.prod 𝓘(𝕜, F)) (IB.prod 𝓘(𝕜, F)) n
      (fun p : TotalSpace F E ↦ TotalSpace.mk' F p.proj (e p.proj p.snd))) :
    ContMDiff (IB.prod 𝓘(𝕜, 𝕜)) (IB.prod 𝓘(𝕜, 𝕜)) n
      (fun p : TotalSpace 𝕜 (DetBundle 𝕜 F E) ↦ TotalSpace.mk' 𝕜
        (E := DetBundle 𝕜 F E') p.proj (congrEquiv e p.proj p.snd)) := by
  simpa only [congrModelEquiv_eq_congrEquiv] using contMDiff_congrModelEquiv e he

/-- **Functoriality of the determinant line in `C^n` bundle isomorphisms.** A `C^n` fibrewise
linear isomorphism `e` between vector bundles with the same finite-dimensional model fibre induces
a `C^n` diffeomorphism of the total spaces of their determinant lines over the identity of the
base, which is `TauCeti.DetBundle.congrEquiv e` on each fibre. -/
def congrDiffeomorph (e : ∀ x, E x ≃L[𝕜] E' x)
    (he : ContMDiff (IB.prod 𝓘(𝕜, F)) (IB.prod 𝓘(𝕜, F)) n
      (fun p : TotalSpace F E ↦ TotalSpace.mk' F p.proj (e p.proj p.snd))) :
    TotalSpace 𝕜 (DetBundle 𝕜 F E) ≃ₘ^n⟮IB.prod 𝓘(𝕜, 𝕜), IB.prod 𝓘(𝕜, 𝕜)⟯
      TotalSpace 𝕜 (DetBundle 𝕜 F E') :=
  bundleDiffeomorph (congrEquiv e) (contMDiff_congrEquiv e he)

section

variable (e : ∀ x, E x ≃L[𝕜] E' x)
  (he : ContMDiff (IB.prod 𝓘(𝕜, F)) (IB.prod 𝓘(𝕜, F)) n
    (fun p : TotalSpace F E ↦ TotalSpace.mk' F p.proj (e p.proj p.snd)))

@[simp]
theorem congrDiffeomorph_apply (p : TotalSpace 𝕜 (DetBundle 𝕜 F E)) :
    congrDiffeomorph e he p = ⟨p.proj, congrEquiv e p.proj p.snd⟩ :=
  bundleDiffeomorph_apply _ _ p

@[simp]
theorem congrDiffeomorph_symm_apply (p : TotalSpace 𝕜 (DetBundle 𝕜 F E')) :
    (congrDiffeomorph e he).symm p = ⟨p.proj, (congrEquiv e p.proj).symm p.snd⟩ :=
  bundleDiffeomorph_symm_apply _ _ p

/-- The underlying homeomorphism of `TauCeti.DetBundle.congrDiffeomorph` is
`TauCeti.DetBundle.congrHomeomorph`. -/
@[simp]
theorem toHomeomorph_congrDiffeomorph :
    (congrDiffeomorph e he).toHomeomorph = congrHomeomorph e he.continuous :=
  Homeomorph.ext fun p ↦ by simp

/-- The identity of a bundle induces the identity of its determinant line. -/
@[simp]
theorem congrDiffeomorph_refl
    (h : ContMDiff (IB.prod 𝓘(𝕜, F)) (IB.prod 𝓘(𝕜, F)) n
      (fun p : TotalSpace F E ↦ TotalSpace.mk' F p.proj
        (ContinuousLinearEquiv.refl 𝕜 (E p.proj) p.snd))) :
    congrDiffeomorph (fun x ↦ ContinuousLinearEquiv.refl 𝕜 (E x)) h = Diffeomorph.refl _ _ _ :=
  Diffeomorph.ext fun p ↦ by simp

/-- The diffeomorphisms of determinant lines induced by `C^n` bundle isomorphisms compose. -/
theorem congrDiffeomorph_trans (e' : ∀ x, E' x ≃L[𝕜] E'' x)
    (he' : ContMDiff (IB.prod 𝓘(𝕜, F)) (IB.prod 𝓘(𝕜, F)) n
      (fun p : TotalSpace F E' ↦ TotalSpace.mk' F p.proj (e' p.proj p.snd)))
    (h : ContMDiff (IB.prod 𝓘(𝕜, F)) (IB.prod 𝓘(𝕜, F)) n
      (fun p : TotalSpace F E ↦ TotalSpace.mk' F p.proj ((e p.proj).trans (e' p.proj) p.snd))) :
    congrDiffeomorph (fun x ↦ (e x).trans (e' x)) h =
      (congrDiffeomorph e he).trans (congrDiffeomorph e' he') :=
  Diffeomorph.ext fun p ↦ by simp [congrEquiv_trans]

/-- The inverse of the diffeomorphism of determinant lines induced by `e` is induced by the
inverse of `e`. -/
theorem congrDiffeomorph_symm
    (h : ContMDiff (IB.prod 𝓘(𝕜, F)) (IB.prod 𝓘(𝕜, F)) n
      (fun p : TotalSpace F E' ↦ TotalSpace.mk' F p.proj ((e p.proj).symm p.snd))) :
    (congrDiffeomorph e he).symm = congrDiffeomorph (fun x ↦ (e x).symm) h :=
  Diffeomorph.ext fun p ↦ by simp [congrEquiv_symm]

end

end Congr

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  {E : B → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module 𝕜 (E x)]
  [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle 𝕜 F E]

/-! ### Pullback -/

section Pullback

variable {EB' : Type*} [NormedAddCommGroup EB'] [NormedSpace 𝕜 EB'] {HB' : Type*}
  [TopologicalSpace HB'] {IB' : ModelWithCorners 𝕜 EB' HB'} {B' : Type*} [TopologicalSpace B']
  [ChartedSpace HB' B'] {K : Type*} [FunLike K B' B] [ContinuousMapClass K B' B] (f : K)

/-- The identification `TauCeti.DetBundle.pullbackEquiv` of the pullback of `det E` with the
determinant line of the pullback of `E` is `C^n` on total spaces for every `n`: in the induced
trivializations it is the identity of `𝕜`. -/
theorem contMDiff_pullbackEquiv :
    ContMDiff (IB'.prod 𝓘(𝕜, 𝕜)) (IB'.prod 𝓘(𝕜, 𝕜)) n
      (fun p : TotalSpace 𝕜 ((f : B' → B) *ᵖ (DetBundle 𝕜 F E)) ↦ TotalSpace.mk' 𝕜
        (E := DetBundle 𝕜 F ((f : B' → B) *ᵖ E)) p.proj
        (pullbackEquiv (f : B' → B) p.proj p.snd)) :=
  contMDiff_bundleMap_of_constant_coordinates
    (fun y (v : ((f : B' → B) *ᵖ (DetBundle 𝕜 F E)) y) ↦ pullbackEquiv (f : B' → B) y v)
    (ContinuousLinearMap.id 𝕜 𝕜)
    fun a y ⟨(hy : f y ∈ (trivializationAt 𝕜 (DetBundle 𝕜 F E) (f a)).baseSet), hy'⟩ v ↦ by
    rw [trivializationAt_baseSet] at hy hy'
    rw [trivializationAt_apply_mk hy', ContinuousLinearMap.id_apply]
    exact (chartCoord_pullbackEquiv _ f hy' v).trans
      (congrArg Prod.snd (trivializationAt_apply_mk hy v)).symm

/-- **Pullback of the determinant line as a `C^n` diffeomorphism.** For a continuous map
`f : B' → B` between manifolds, the pullback of the determinant line of `E` and the determinant
line of `f *ᵖ E` are `C^n` diffeomorphic, for every `n`, by
`TauCeti.DetBundle.pullbackEquiv` on each fibre. Over `ℂ` with `n = ∞`, the pullback of the
holomorphic determinant line is biholomorphic to the determinant line of the pullback. -/
def pullbackDiffeomorph :
    TotalSpace 𝕜 ((f : B' → B) *ᵖ (DetBundle 𝕜 F E)) ≃ₘ^n⟮IB'.prod 𝓘(𝕜, 𝕜), IB'.prod 𝓘(𝕜, 𝕜)⟯
      TotalSpace 𝕜 (DetBundle 𝕜 F ((f : B' → B) *ᵖ E)) :=
  bundleDiffeomorph (pullbackEquiv (f : B' → B)) (contMDiff_pullbackEquiv f)

@[simp]
theorem pullbackDiffeomorph_apply (p : TotalSpace 𝕜 ((f : B' → B) *ᵖ (DetBundle 𝕜 F E))) :
    pullbackDiffeomorph (IB' := IB') (n := n) f p =
      ⟨p.proj, pullbackEquiv (f : B' → B) p.proj p.snd⟩ :=
  bundleDiffeomorph_apply _ _ p

@[simp]
theorem pullbackDiffeomorph_symm_apply
    (p : TotalSpace 𝕜 (DetBundle 𝕜 F ((f : B' → B) *ᵖ E))) :
    (pullbackDiffeomorph (IB' := IB') (n := n) f).symm p =
      ⟨p.proj, (pullbackEquiv (f : B' → B) p.proj).symm p.snd⟩ :=
  bundleDiffeomorph_symm_apply _ _ p

/-- The underlying homeomorphism of `TauCeti.DetBundle.pullbackDiffeomorph` is
`TauCeti.DetBundle.pullbackHomeomorph`. -/
@[simp]
theorem toHomeomorph_pullbackDiffeomorph :
    (pullbackDiffeomorph (IB' := IB') (n := n) (F := F) (E := E) f).toHomeomorph =
      pullbackHomeomorph f :=
  Homeomorph.ext fun p ↦ by simp

end Pullback

/-! ### The determinant line of a line bundle -/

section Line

/-- The identification `TauCeti.DetBundle.lineEquiv` of the determinant line of a line bundle
`L` with `L` is `C^n` on total spaces for every `n`: in the induced trivializations it sends `c`
to `c` times the single vector of the basis `Module.finBasis 𝕜 F` of the model fibre. -/
theorem contMDiff_lineEquiv (hF : finrank 𝕜 F = 1) :
    ContMDiff (IB.prod 𝓘(𝕜, 𝕜)) (IB.prod 𝓘(𝕜, F)) n
      (fun p : TotalSpace 𝕜 (DetBundle 𝕜 F E) ↦
        TotalSpace.mk' F p.proj (lineEquiv hF p.proj p.snd)) := by
  have : Unique (Fin (finrank 𝕜 F)) := (finCongr hF).unique
  refine contMDiff_bundleMap_of_constant_coordinates
    (fun x (v : DetBundle 𝕜 F E x) ↦ lineEquiv hF x v)
    (ContinuousLinearMap.toSpanSingleton 𝕜 (Module.finBasis 𝕜 F default)) fun a x ⟨hx, _⟩ v ↦ ?_
  rw [trivializationAt_baseSet] at hx
  rw [snd_apply_lineEquiv hF _ hx _ default, trivializationAt_apply_mk hx,
    ContinuousLinearMap.toSpanSingleton_apply]

/-- **The determinant line of a line bundle is the line bundle, as a `C^n` diffeomorphism.** For
a vector bundle `L` whose model fibre is a line, `det L` and `L` are `C^n` diffeomorphic, for
every `n`, by `TauCeti.DetBundle.lineEquiv` on each fibre. Over `ℂ` with `n = ∞`, the determinant
line of a holomorphic line bundle is biholomorphic to it. -/
def lineDiffeomorph (hF : finrank 𝕜 F = 1) :
    TotalSpace 𝕜 (DetBundle 𝕜 F E) ≃ₘ^n⟮IB.prod 𝓘(𝕜, 𝕜), IB.prod 𝓘(𝕜, F)⟯ TotalSpace F E :=
  bundleDiffeomorph (lineEquiv hF) (contMDiff_lineEquiv hF)

@[simp]
theorem lineDiffeomorph_apply (hF : finrank 𝕜 F = 1) (p : TotalSpace 𝕜 (DetBundle 𝕜 F E)) :
    lineDiffeomorph (IB := IB) (n := n) hF p = ⟨p.proj, lineEquiv hF p.proj p.snd⟩ :=
  bundleDiffeomorph_apply _ _ p

@[simp]
theorem lineDiffeomorph_symm_apply (hF : finrank 𝕜 F = 1) (p : TotalSpace F E) :
    (lineDiffeomorph (IB := IB) (n := n) hF).symm p =
      ⟨p.proj, (lineEquiv hF p.proj).symm p.snd⟩ :=
  bundleDiffeomorph_symm_apply _ _ p

/-- The underlying homeomorphism of `TauCeti.DetBundle.lineDiffeomorph` is
`TauCeti.DetBundle.lineHomeomorph`. -/
@[simp]
theorem toHomeomorph_lineDiffeomorph (hF : finrank 𝕜 F = 1) :
    (lineDiffeomorph (IB := IB) (n := n) (E := E) hF).toHomeomorph = lineHomeomorph hF :=
  Homeomorph.ext fun p ↦ by simp

end Line

end TauCeti.DetBundle
