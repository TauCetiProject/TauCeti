/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Contactization
public import TauCeti.Geometry.Symplectic.Liouville.Hypersurface.Basic

/-!
# Liouville hypersurfaces in a contactization

Let `θ` be a one-form on a manifold `M`. The contactization `M × ℝ` carries the one-form `dz - θ`,
whose restriction to the graph of a function `h : M → ℝ` is `dh - θ`, a primitive of `-dθ`. So the
part over `W ⊆ M` of the graph is a Liouville hypersurface of `ker (dz - θ)`, with contact form
`dz - θ`, exactly when `W` is a Liouville domain for `-dθ` with primitive `dh - θ`
(`TauCeti.isLiouvilleHypersurface_contactization_graph_iff`). For the slices `z = c` the primitive
is `-θ` (`TauCeti.isLiouvilleHypersurface_contactization_slice_iff`): a Liouville domain is a
Liouville hypersurface in its contactization.

When `M` has no boundary, the graph of every smooth function `h` is a smooth embedding
(`ContMDiff.isSmoothEmbedding_graph`), so such embeddings `j` exist.

## Main results

* `TauCeti.isLiouvilleHypersurface_contactization_iff`: sections of `M × ℝ → M` which are Liouville
  hypersurfaces.
* `TauCeti.isLiouvilleHypersurface_contactization_graph_iff`: graphs in a contactization which are
  Liouville hypersurfaces.
* `TauCeti.isLiouvilleHypersurface_contactization_slice_iff`: the case of a slice `z = c`.

## References

* S. Ganatra, J. Pardon, V. Shende, *Covariantly functorial wrapped Floer theory on Liouville
  sectors*, Publ. Math. IHÉS 131 (2020), Definition 2.14.
-/

public section

open Module
open scoped ContDiff Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {θ : SmoothForm I M ℝ 1} {j : SmoothEmbedding I (I.prod 𝓘(ℝ)) ∞ M (M × ℝ)}
  {W : Set M}

/-- **Sections of a contactization as Liouville hypersurfaces.** Let `j : M → M × ℝ` be a smooth
embedding which is a section of the projection to `M`. Then `j(W)` is a Liouville hypersurface of
the contactization `(M × ℝ, dz - θ)` exactly when `W` is a Liouville domain in `M` for `-dθ` with
primitive `j^* (dz - θ)`. -/
theorem isLiouvilleHypersurface_contactization_iff (hj : ∀ x, (j x).1 = x) :
    IsLiouvilleHypersurface θ.contactization.kerDistribution θ.contactization j W ↔
      IsLiouvilleDomain (-mextDerivₗ I 1 θ)
        (SmoothForm.mpullback j j.contMDiff θ.contactization) W := by
  have hfst : Prod.fst ∘ j = id := funext hj
  have hd : mextDerivₗ I 1 (SmoothForm.mpullback j j.contMDiff θ.contactization) =
      -mextDerivₗ I 1 θ := by
    rw [SmoothForm.mextDerivₗ_mpullback, SmoothForm.mextDerivₗ_contactization,
      SmoothForm.mpullback_mpullback]
    simp only [hfst, SmoothForm.mpullback_id, LinearMap.id_apply]
  refine ⟨fun hW ↦ hd ▸ hW.isLiouvilleDomain, fun hW ↦ ?_⟩
  refine (SmoothForm.isContactForm_contactization_iff.2
    hW.isNondegenerate).isLiouvilleHypersurface_iff.2 ⟨?_, by rwa [hd]⟩
  rw [finrank_prod, finrank_self]

/-- **Graphs as Liouville hypersurfaces of a contactization.** The part over `W` of the graph of a
smooth function `h : M → ℝ` is a Liouville hypersurface of the contactization `(M × ℝ, dz - θ)`
exactly when `W` is a Liouville domain in `M` for `-dθ` with primitive `dh - θ`. -/
theorem isLiouvilleHypersurface_contactization_graph_iff {h : M → ℝ} (hh : ContMDiff I 𝓘(ℝ) ∞ h)
    (hj : ∀ x, j x = (x, h x)) :
    IsLiouvilleHypersurface θ.contactization.kerDistribution θ.contactization j W ↔
      IsLiouvilleDomain (-mextDerivₗ I 1 θ)
        (SmoothForm.mpullback h hh SmoothForm.realLineCoordForm - θ) W := by
  have hpull : SmoothForm.mpullback j j.contMDiff θ.contactization =
      SmoothForm.mpullback h hh SmoothForm.realLineCoordForm - θ := by
    rw [SmoothForm.mpullback_congr j.contMDiff (contMDiff_id.prodMk hh) (funext hj)]
    refine Subtype.ext ((SmoothForm.mpullback_prodMk_contactization θ contMDiff_id hh).trans ?_)
    rw [SmoothForm.coe_mpullback, mpullback_id, Submodule.coe_sub, SmoothForm.coe_mpullback,
      SmoothForm.mpullback_realLineCoordForm]
  rw [isLiouvilleHypersurface_contactization_iff fun x ↦ congrArg Prod.fst (hj x), hpull]

/-- **A Liouville domain is a Liouville hypersurface in its contactization**: the slice
`W × {c}` is a Liouville hypersurface of `(M × ℝ, dz - θ)` exactly when `W` is a Liouville domain in
`M` for `-dθ` with primitive `-θ`. -/
theorem isLiouvilleHypersurface_contactization_slice_iff {c : ℝ} (hj : ∀ x, j x = (x, c)) :
    IsLiouvilleHypersurface θ.contactization.kerDistribution θ.contactization j W ↔
      IsLiouvilleDomain (-mextDerivₗ I 1 θ) (-θ) W := by
  have hs : ContMDiff I (I.prod 𝓘(ℝ)) ∞ (fun x : M ↦ (x, c)) :=
    contMDiff_id.prodMk contMDiff_const
  rw [isLiouvilleHypersurface_contactization_iff fun x ↦ congrArg Prod.fst (hj x),
    SmoothForm.mpullback_congr j.contMDiff hs (funext hj),
    SmoothForm.mpullback_slice_contactization]

end TauCeti
