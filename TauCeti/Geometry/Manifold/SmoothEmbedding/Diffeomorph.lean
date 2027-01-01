/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.Group
public import TauCeti.Geometry.Manifold.Immersion.Basic
public import TauCeti.Geometry.Manifold.Immersion.Differential
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import TauCeti.Geometry.Manifold.Immersion.Interior

/-!
# Composing smooth embeddings with diffeomorphisms

Mathlib defines `Manifold.IsSmoothEmbedding` as an immersion that is also a topological embedding,
and lists `Diffeomorph.isSmoothEmbedding` as a `TODO` in
`Mathlib/Geometry/Manifold/SmoothEmbedding.lean`, because a general composite of immersions has to
combine two complements.

Composing with a **diffeomorphism** is elementary, and
`TauCeti/Geometry/Manifold/Immersion.lean` settles it at the level of immersions: a diffeomorphism
carries charts to charts, so both composites are immersions with the *same* complement. This file
adds the topological half — composing with a diffeomorphism on either side preserves being a
topological embedding — and packages the result as operations on the bundled type
`TauCeti.SmoothEmbedding`.

Since the composition is transparent, the bundled operations are just reindexing: a
`TauCeti.SmoothEmbedding` may be reparametrised by a diffeomorphism of its source
(`TauCeti.SmoothEmbedding.compDiffeomorph`) or transported by a diffeomorphism of its target
(`TauCeti.SmoothEmbedding.transDiffeomorph`). Reparametrisation leaves the image alone and
transport moves it by the ambient diffeomorphism, and the two assemble into an action of the
self-diffeomorphism group `TauCeti.Diff` of the target and a right action of that of the source;
the two actions commute, which is recorded as a `SMulCommClass` instance.

This is the transport needed by geometric knot presentations, where a knot presentation is a
smooth embedding of the circle into the ambient manifold `N`: reversing the orientation of such a
presentation and rotating its parametrisation are precisely precomposition with a diffeomorphism
of the circle, while the ambient `Diff(N)`-action is postcomposition.

## Main results

* `TauCeti.isSmoothEmbedding_comp_diffeomorph` and
  `TauCeti.isSmoothEmbedding_diffeomorph_comp`, with their `_iff` companions: smooth embeddings are
  stable under composition with a diffeomorphism on either side.
* `TauCeti.isSmoothEmbedding_comp_continuousLinearEquiv`: a smooth embedding of a vector space stays
  one after a linear change of coordinates of the source, which changes its model.
* `Diffeomorph.isSmoothEmbedding_comp`: from a boundaryless source, a diffeomorphism onto a
  boundaryless manifold with a different finite-dimensional model transports smooth embeddings.
* `TauCeti.isSmoothEmbedding_diffeomorph`: a diffeomorphism is a smooth embedding.
* `TauCeti.isSmoothEmbedding_continuousLinearEquiv`: a continuous linear equivalence between normed
  spaces is a smooth embedding.
* `Manifold.IsSmoothEmbedding.exists_diffeomorph_of_range_eq`: conversely, two smooth embeddings
  with the same image differ by a diffeomorphism of their sources.

## Main definitions

* `TauCeti.SmoothEmbedding.ofDiffeomorph`: a diffeomorphism as a bundled smooth embedding.
* `TauCeti.SmoothEmbedding.ofContinuousLinearEquiv`: a continuous linear equivalence as a bundled
  smooth embedding.
* `TauCeti.SmoothEmbedding.compDiffeomorph`: reparametrise a bundled smooth embedding by a
  diffeomorphism of its source.
* `TauCeti.SmoothEmbedding.transDiffeomorph`: transport a bundled smooth embedding by a
  diffeomorphism of its target.
* the `MulAction (Diff J N n) (SmoothEmbedding I J n M N)` given by transport, and the
  reparametrisation action of `(Diff I M n)ᵐᵒᵖ`.

## References

* M. Hirsch, *Differential Topology*, Springer GTM 33 (1976), Chapter 1, for immersions and
  embeddings and their behaviour under composition.
-/

public section

noncomputable section

namespace TauCeti

open _root_.Manifold Set
open scoped _root_.Manifold ContDiff

section IsSmoothEmbedding

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H : Type*} [TopologicalSpace H] {G : Type*} [TopologicalSpace G]
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 E' G}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M']
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {P : Type*} [TopologicalSpace P] [ChartedSpace G P]
  {n : ℕ∞ω} {f : M → N}

/-- Reparametrising a smooth embedding by a diffeomorphism of the source gives a smooth
embedding. -/
theorem isSmoothEmbedding_comp_diffeomorph [IsManifold I n M']
    (e : M' ≃ₘ^n⟮I, I⟯ M) (h : IsSmoothEmbedding I J n f) :
    IsSmoothEmbedding I J n (f ∘ e) :=
  ⟨isImmersion_comp_diffeomorph e h.isImmersion, h.isEmbedding.comp e.toHomeomorph.isEmbedding⟩

/-- Precomposing a smooth embedding of a vector space with a continuous linear equivalence gives a
smooth embedding, for the new source model. -/
theorem isSmoothEmbedding_comp_continuousLinearEquiv {E₀ : Type*} [NormedAddCommGroup E₀]
    [NormedSpace 𝕜 E₀] {g : E → N} (e : E₀ ≃L[𝕜] E) (h : IsSmoothEmbedding 𝓘(𝕜, E) J n g) :
    IsSmoothEmbedding 𝓘(𝕜, E₀) J n (g ∘ e) :=
  ⟨isImmersion_comp_continuousLinearEquiv e h.isImmersion,
    h.isEmbedding.comp e.toHomeomorph.isEmbedding⟩

/-- Transporting a smooth embedding by a diffeomorphism of the target gives a smooth embedding. -/
theorem isSmoothEmbedding_diffeomorph_comp [IsManifold J n P]
    (h : IsSmoothEmbedding I J n f) (e : N ≃ₘ^n⟮J, J⟯ P) :
    IsSmoothEmbedding I J n (e ∘ f) :=
  ⟨h.isImmersion.comp_diffeomorph e, e.toHomeomorph.isEmbedding.comp h.isEmbedding⟩

/-- Precomposition with a diffeomorphism of the source neither creates nor destroys a smooth
embedding. -/
theorem isSmoothEmbedding_comp_diffeomorph_iff [IsManifold I n M] [IsManifold I n M']
    (e : M' ≃ₘ^n⟮I, I⟯ M) : IsSmoothEmbedding I J n (f ∘ e) ↔ IsSmoothEmbedding I J n f := by
  refine ⟨fun h => ?_, isSmoothEmbedding_comp_diffeomorph e⟩
  have hcomp : (f ∘ ⇑e) ∘ ⇑e.symm = f := funext fun y => by simp
  have h' := isSmoothEmbedding_comp_diffeomorph e.symm h
  rwa [hcomp] at h'

/-- Postcomposition with a diffeomorphism of the target neither creates nor destroys a smooth
embedding. -/
theorem isSmoothEmbedding_diffeomorph_comp_iff [IsManifold J n N] [IsManifold J n P]
    (e : N ≃ₘ^n⟮J, J⟯ P) : IsSmoothEmbedding I J n (e ∘ f) ↔ IsSmoothEmbedding I J n f := by
  refine ⟨fun h => ?_, fun h => isSmoothEmbedding_diffeomorph_comp h e⟩
  have hcomp : ⇑e.symm ∘ ⇑e ∘ f = f := funext fun y => by simp
  have h' := isSmoothEmbedding_diffeomorph_comp h e.symm
  rwa [hcomp] at h'

/-- A diffeomorphism is a smooth embedding.

This is the statement Mathlib lists as the `TODO` `Diffeomorph.isSmoothEmbedding` in
`Mathlib/Geometry/Manifold/SmoothEmbedding.lean`; the name is flat here because a `Diffeomorph`
namespace nested in `TauCeti` would break dot notation on Mathlib's type. -/
theorem isSmoothEmbedding_diffeomorph [IsManifold I n M] [IsManifold I n M']
    (e : M ≃ₘ^n⟮I, I⟯ M') : IsSmoothEmbedding I I n e :=
  ⟨e.isImmersion, e.toHomeomorph.isEmbedding⟩

/-- A continuous linear equivalence between normed spaces is a smooth embedding. -/
theorem isSmoothEmbedding_continuousLinearEquiv (e : E ≃L[𝕜] E') :
    IsSmoothEmbedding 𝓘(𝕜, E) 𝓘(𝕜, E') n e := by
  simpa using isSmoothEmbedding_comp_continuousLinearEquiv e IsSmoothEmbedding.id

end IsSmoothEmbedding

section ChangeOfModel

variable {𝕜 : Type*} [RCLike 𝕜]
  {E E' E'' H G G' M N P : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [NormedAddCommGroup E''] [NormedSpace 𝕜 E''] [FiniteDimensional 𝕜 E'']
  [TopologicalSpace H] [TopologicalSpace G] [TopologicalSpace G']
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 E' G} {K : ModelWithCorners 𝕜 E'' G'}
  [I.Boundaryless] [K.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace G N]
  [TopologicalSpace P] [ChartedSpace G' P]
  {n : ℕ∞ω} [IsManifold I n M] [IsManifold K n P] {f : M → N}

/-- Transporting a smooth embedding from a boundaryless manifold by a diffeomorphism of the target
onto a boundaryless manifold gives a smooth embedding, also when the new target has a different
finite-dimensional model. -/
theorem _root_.Diffeomorph.isSmoothEmbedding_comp (Φ : N ≃ₘ^n⟮J, K⟯ P) (hn : 1 ≤ n)
    (h : IsSmoothEmbedding I J n f) : IsSmoothEmbedding I K n (Φ ∘ f) :=
  ⟨Φ.isImmersion_comp hn h.isImmersion, Φ.toHomeomorph.isEmbedding.comp h.isEmbedding⟩

end ChangeOfModel

section Boundaryless

variable {𝕜 : Type*} [RCLike 𝕜]
  {E E' H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Nontrivial E]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [FiniteDimensional 𝕜 E']
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 E' G}
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace G N]
  {n : ℕ∞ω} [IsManifold I n M] [IsManifold J n N]

/-- A `C^n` diffeomorphism from a manifold without boundary is a smooth embedding, also when the
models of source and target differ, if `1 ≤ n`, the dimension is positive and the model of the
target is finite-dimensional. The models may have a boundary: this applies to a manifold without
boundary whose charts are read in a half-space. -/
theorem _root_.Diffeomorph.isSmoothEmbedding_of_boundarylessManifold [BoundarylessManifold I M]
    (Φ : M ≃ₘ^n⟮I, J⟯ N) (hn : 1 ≤ n) : IsSmoothEmbedding I J n Φ := by
  have hn' : n ≠ 0 := (zero_lt_one.trans_le hn).ne'
  have : BoundarylessManifold J N := Φ.boundarylessManifold hn'
  refine ⟨isImmersion_iff_forall_isImmersionAt.2 fun x ↦ ?_, Φ.toHomeomorph.isEmbedding⟩
  refine Φ.contMDiff.contMDiffOn.isImmersionAt_of_injective_mfderiv_of_isInteriorPoint isOpen_univ
    (mem_univ x) hn BoundarylessManifold.isInteriorPoint BoundarylessManifold.isInteriorPoint ?_
  rw [← Φ.mfderivToContinuousLinearEquiv_coe hn']
  exact (Φ.mfderivToContinuousLinearEquiv hn' x).injective

end Boundaryless

section RangeEq

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E E' F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup E']
  [NormedSpace 𝕜 E'] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H H' G : Type*} [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace G]
  {I : ModelWithCorners 𝕜 E H} {I' : ModelWithCorners 𝕜 E' H'} {J : ModelWithCorners 𝕜 F G}
  {M P N : Type*} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace P]
  [ChartedSpace H' P] [TopologicalSpace N] [ChartedSpace G N] {n : ℕ∞ω} {f : M → N} {g : P → N}

/-- **Smooth embeddings with the same image differ by a diffeomorphism.** If `f : M → N` and
`g : P → N` are `C^n` embeddings with the same image, then `g⁻¹ ∘ f` is a `C^n` diffeomorphism from
`M` to `P`, which may be modelled on a different space. -/
theorem _root_.Manifold.IsSmoothEmbedding.exists_diffeomorph_of_range_eq
    (hf : IsSmoothEmbedding I J n f) (hg : IsSmoothEmbedding I' J n g) (h : range f = range g) :
    ∃ e : M ≃ₘ^n⟮I, I'⟯ P, ∀ x, g (e x) = f x := by
  have hfg : ∀ x, ∃ y, g y = f x := fun x ↦ h.subset (mem_range_self x)
  have hgf : ∀ y, ∃ x, f x = g y := fun y ↦ h.symm.subset (mem_range_self y)
  choose φ hφ using hfg
  choose ψ hψ using hgf
  have hφs : ContMDiff I I' n φ := by
    rw [hg.contMDiff_iff_comp, show g ∘ φ = f from funext hφ]
    exact hf.contMDiff
  have hψs : ContMDiff I' I n ψ := by
    rw [hf.contMDiff_iff_comp, show f ∘ ψ = g from funext hψ]
    exact hg.contMDiff
  exact ⟨⟨⟨φ, ψ, fun x ↦ hf.isEmbedding.injective (by rw [hψ, hφ]),
    fun y ↦ hg.isEmbedding.injective (by rw [hφ, hψ])⟩, hφs, hψs⟩, hφ⟩

end RangeEq

namespace SmoothEmbedding

section Bundled

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H : Type*} [TopologicalSpace H] {G : Type*} [TopologicalSpace G]
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 E' G}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M']
  {M'' : Type*} [TopologicalSpace M''] [ChartedSpace H M'']
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {P : Type*} [TopologicalSpace P] [ChartedSpace G P]
  {n : ℕ∞ω}

/-- A diffeomorphism, as a bundled smooth embedding. -/
def ofDiffeomorph [IsManifold I n M] [IsManifold I n M'] (e : M ≃ₘ^n⟮I, I⟯ M') :
    SmoothEmbedding I I n M M' :=
  SmoothEmbedding.ofIsSmoothEmbedding e (isSmoothEmbedding_diffeomorph e)

@[simp]
theorem ofDiffeomorph_apply [IsManifold I n M] [IsManifold I n M'] (e : M ≃ₘ^n⟮I, I⟯ M') (x : M) :
    ofDiffeomorph e x = e x := by
  simp only [ofDiffeomorph, ofIsSmoothEmbedding_apply]

@[simp]
theorem coe_ofDiffeomorph [IsManifold I n M] [IsManifold I n M'] (e : M ≃ₘ^n⟮I, I⟯ M') :
    ⇑(ofDiffeomorph e) = e := by
  funext x
  exact ofDiffeomorph_apply e x

/-- A continuous linear equivalence between normed spaces, as a bundled smooth embedding. -/
def ofContinuousLinearEquiv (e : E ≃L[𝕜] E') : SmoothEmbedding 𝓘(𝕜, E) 𝓘(𝕜, E') n E E' :=
  SmoothEmbedding.ofIsSmoothEmbedding e (isSmoothEmbedding_continuousLinearEquiv e)

@[simp]
theorem ofContinuousLinearEquiv_apply (e : E ≃L[𝕜] E') (x : E) :
    ofContinuousLinearEquiv (n := n) e x = e x := by
  simp only [ofContinuousLinearEquiv, ofIsSmoothEmbedding_apply]

@[simp]
theorem coe_ofContinuousLinearEquiv (e : E ≃L[𝕜] E') :
    ⇑(ofContinuousLinearEquiv (n := n) e) = e := by
  funext x
  exact ofContinuousLinearEquiv_apply e x

/-- A diffeomorphism is onto, so as a smooth embedding it has full image.

Not a `simp` lemma: `coe_ofDiffeomorph` already rewrites the left-hand side, so this form is never
in normal form. -/
theorem range_ofDiffeomorph [IsManifold I n M] [IsManifold I n M'] (e : M ≃ₘ^n⟮I, I⟯ M') :
    range (ofDiffeomorph e) = univ := by
  rw [coe_ofDiffeomorph]
  exact (EquivLike.surjective e).range_eq

/-- **Reparametrisation.** A diffeomorphism `e : M' ≃ₘ M` of the source turns a bundled smooth
embedding `f : M → N` into the bundled smooth embedding `f ∘ e : M' → N`. For a geometric knot
presentation, an embedding of the circle into the ambient manifold `N`, this is the change of
parametrisation of the knot, orientation reversal included. -/
def compDiffeomorph [IsManifold I n M'] (f : SmoothEmbedding I J n M N)
    (e : M' ≃ₘ^n⟮I, I⟯ M) : SmoothEmbedding I J n M' N :=
  SmoothEmbedding.ofIsSmoothEmbedding (f ∘ e)
    (isSmoothEmbedding_comp_diffeomorph e f.isSmoothEmbedding)

@[simp]
theorem compDiffeomorph_apply [IsManifold I n M']
    (f : SmoothEmbedding I J n M N) (e : M' ≃ₘ^n⟮I, I⟯ M) (x : M') :
    f.compDiffeomorph e x = f (e x) := by
  simp only [compDiffeomorph, ofIsSmoothEmbedding_apply, Function.comp_apply]

@[simp]
theorem coe_compDiffeomorph [IsManifold I n M']
    (f : SmoothEmbedding I J n M N) (e : M' ≃ₘ^n⟮I, I⟯ M) :
    ⇑(f.compDiffeomorph e) = f ∘ e := by
  funext x
  exact compDiffeomorph_apply f e x

/-- Reparametrising by the identity diffeomorphism changes nothing. -/
@[simp]
theorem compDiffeomorph_refl [IsManifold I n M] (f : SmoothEmbedding I J n M N) :
    f.compDiffeomorph (_root_.Diffeomorph.refl I M n) = f := by
  apply SmoothEmbedding.ext
  intro x
  rw [compDiffeomorph_apply]
  rfl

/-- Reparametrising twice is reparametrising by the composite diffeomorphism. -/
@[simp]
theorem compDiffeomorph_compDiffeomorph [IsManifold I n M']
    [IsManifold I n M''] (f : SmoothEmbedding I J n M N) (e : M' ≃ₘ^n⟮I, I⟯ M)
    (e' : M'' ≃ₘ^n⟮I, I⟯ M') :
    (f.compDiffeomorph e).compDiffeomorph e' = f.compDiffeomorph (e'.trans e) := by
  apply SmoothEmbedding.ext
  intro x
  rw [compDiffeomorph_apply, compDiffeomorph_apply, compDiffeomorph_apply]
  rfl

/-- Reparametrisation does not move the image of an embedding.

Not a `simp` lemma: `coe_compDiffeomorph` already rewrites the left-hand side, so this form is never
in normal form. -/
theorem range_compDiffeomorph [IsManifold I n M']
    (f : SmoothEmbedding I J n M N) (e : M' ≃ₘ^n⟮I, I⟯ M) :
    range (f.compDiffeomorph e) = range f := by
  rw [coe_compDiffeomorph]
  exact (EquivLike.surjective e).range_comp _

/-- **Ambient transport.** A diffeomorphism `e : N ≃ₘ P` of the target turns a bundled smooth
embedding `f : M → N` into the bundled smooth embedding `e ∘ f : M → P`. For a geometric knot
presentation this is the action of the ambient diffeomorphism group on knots. -/
def transDiffeomorph [IsManifold J n P] (f : SmoothEmbedding I J n M N)
    (e : N ≃ₘ^n⟮J, J⟯ P) : SmoothEmbedding I J n M P :=
  SmoothEmbedding.ofIsSmoothEmbedding (e ∘ f)
    (isSmoothEmbedding_diffeomorph_comp f.isSmoothEmbedding e)

@[simp]
theorem transDiffeomorph_apply [IsManifold J n P]
    (f : SmoothEmbedding I J n M N) (e : N ≃ₘ^n⟮J, J⟯ P) (x : M) :
    f.transDiffeomorph e x = e (f x) := by
  simp only [transDiffeomorph, ofIsSmoothEmbedding_apply, Function.comp_apply]

@[simp]
theorem coe_transDiffeomorph [IsManifold J n P]
    (f : SmoothEmbedding I J n M N) (e : N ≃ₘ^n⟮J, J⟯ P) :
    ⇑(f.transDiffeomorph e) = e ∘ f := by
  funext x
  exact transDiffeomorph_apply f e x

/-- Transporting by the identity diffeomorphism changes nothing. -/
@[simp]
theorem transDiffeomorph_refl [IsManifold J n N] (f : SmoothEmbedding I J n M N) :
    f.transDiffeomorph (_root_.Diffeomorph.refl J N n) = f := by
  apply SmoothEmbedding.ext
  intro x
  rw [transDiffeomorph_apply]
  rfl

/-- Transporting twice is transporting by the composite diffeomorphism. -/
@[simp]
theorem transDiffeomorph_transDiffeomorph {Q : Type*} [TopologicalSpace Q] [ChartedSpace G Q]
    [IsManifold J n P] [IsManifold J n Q] (f : SmoothEmbedding I J n M N)
    (e : N ≃ₘ^n⟮J, J⟯ P) (e' : P ≃ₘ^n⟮J, J⟯ Q) :
    (f.transDiffeomorph e).transDiffeomorph e' = f.transDiffeomorph (e.trans e') := by
  apply SmoothEmbedding.ext
  intro x
  rw [transDiffeomorph_apply, transDiffeomorph_apply, transDiffeomorph_apply]
  rfl

/-- Ambient transport moves the image of an embedding by the ambient diffeomorphism.

Not a `simp` lemma: `coe_transDiffeomorph` already rewrites the left-hand side, so this form is
never in normal form. -/
theorem range_transDiffeomorph [IsManifold J n P]
    (f : SmoothEmbedding I J n M N) (e : N ≃ₘ^n⟮J, J⟯ P) :
    range (f.transDiffeomorph e) = e '' range f := by
  rw [coe_transDiffeomorph, range_comp]

/-- Reparametrising and transporting commute: they act on opposite sides of the embedding. This is
the normal form for a mixed reparametrisation-and-transport, with the transport innermost. -/
@[simp]
theorem transDiffeomorph_compDiffeomorph [IsManifold I n M'] [IsManifold J n P]
    (f : SmoothEmbedding I J n M N)
    (e : M' ≃ₘ^n⟮I, I⟯ M) (e' : N ≃ₘ^n⟮J, J⟯ P) :
    (f.compDiffeomorph e).transDiffeomorph e' = (f.transDiffeomorph e').compDiffeomorph e :=
  SmoothEmbedding.ext fun x => by rw [transDiffeomorph_apply, compDiffeomorph_apply,
    compDiffeomorph_apply, transDiffeomorph_apply]

/-- The self-diffeomorphism group of the target acts on the smooth embeddings into it, by ambient
transport. This is the action of `Diff(N)` on geometric knot presentations in `N`. -/
instance instMulActionDiff [IsManifold J n N] :
    MulAction (Diff J N n) (SmoothEmbedding I J n M N) where
  smul e f := f.transDiffeomorph e
  one_smul f := f.transDiffeomorph_refl
  mul_smul e e' f := (f.transDiffeomorph_transDiffeomorph e' e).symm

@[simp]
theorem smul_def [IsManifold J n N] (e : Diff J N n) (f : SmoothEmbedding I J n M N) :
    e • f = f.transDiffeomorph e := rfl

/-- The self-diffeomorphism group of the source acts on the smooth embeddings out of it *on the
right*, by reparametrisation; the action is recorded on the opposite group. -/
instance instMulActionMulOppositeDiff [IsManifold I n M] :
    MulAction (Diff I M n)ᵐᵒᵖ (SmoothEmbedding I J n M N) where
  smul e f := f.compDiffeomorph e.unop
  one_smul f := f.compDiffeomorph_refl
  mul_smul e e' f := (f.compDiffeomorph_compDiffeomorph e'.unop e.unop).symm

@[simp]
theorem unop_smul_def [IsManifold I n M] (a : (Diff I M n)ᵐᵒᵖ) (f : SmoothEmbedding I J n M N) :
    a • f = f.compDiffeomorph a.unop := rfl

/-- Ambient transport and reparametrisation commute, so the two actions are compatible. -/
instance instSMulCommClassDiff [IsManifold I n M] [IsManifold J n N] :
    SMulCommClass (Diff J N n) (Diff I M n)ᵐᵒᵖ (SmoothEmbedding I J n M N) :=
  ⟨fun e a f => transDiffeomorph_compDiffeomorph f a.unop e⟩

end Bundled

end SmoothEmbedding

end TauCeti
