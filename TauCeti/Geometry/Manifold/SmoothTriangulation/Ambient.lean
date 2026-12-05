/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothTriangulation.StarImmersion
import TauCeti.Geometry.Manifold.SmoothTriangulation.Lipschitz.Basic
import TauCeti.Topology.MetricSpace.Lipschitz.Perturbation

/-!
# Ambient straightening by secant approximation

For an injective star immersion of a complex on a finite vertex type into a finite-dimensional
real normed space, every sufficiently fine edgewise secant approximation is induced by an
ambient homeomorphism.
The homeomorphism fixes the complement of any prescribed open neighbourhood of the original
image. Thus replacing the embedded complex by its rectilinear secant approximation can be done
by changing ambient coordinates, while preserving everything outside that neighbourhood.

The star-immersion separation bound converts the barycentric Lipschitz estimate for the secant
error into a Lipschitz displacement on the embedded complex. The relative Lipschitz extension
theorem then produces the ambient homeomorphism. This is a straightening step for a given finite
embedded complex; it does not construct a triangulation of an arbitrary manifold.

## References

* J. Munkres, *Elementary Differential Topology*, Annals of Math. Studies 54 (1966), Chapter II,
  Sections 9–10 (secant approximation and fitting together triangulations).
* J. H. C. Whitehead, *On C¹-complexes*, Ann. of Math. 41 (1940), 809–824.
-/

public section

open Set Function Filter AbstractSimplicialComplex TauCeti.SetLike

namespace TauCeti.IsStarImmersion

/-- An injective star immersion of a complex on a finite vertex type can be replaced by its
secant approximation on every sufficiently fine edgewise subdivision by an ambient
homeomorphism fixing the complement of a prescribed open neighbourhood of its image. -/
theorem eventually_exists_homeomorph_comp_eq_secantMap
    {ι E : Type*} [Finite ι] [LinearOrder ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : AbstractSimplicialComplex ι} {n : WithTop ℕ∞} {f : Realization K → E}
    (h : TauCeti.IsStarImmersion n f) (hn : 1 ≤ n) (hf : Injective f)
    {U : Set E} (hU : IsOpen U) (hfU : range f ⊆ U) :
    ∀ᶠ k in atTop, ∃ Φ : E ≃ₜ E,
      (∀ x, Φ (f (edgewiseSubdivisionRealizationMap K k x)) =
        (K.edgewiseSubdivision k).secantMap (f ∘ edgewiseSubdivisionRealizationMap K k) x) ∧
      EqOn Φ id Uᶜ := by
  let := Fintype.ofFinite ι
  -- Use the barycentric coordinate metric, in which the secant error is Lipschitz small.
  let e := K.realizationHomeomorphRange (toFinite K.faces)
  let : CompactSpace (range fun x : Realization K => (x.val : ι → ℝ)) := e.compactSpace
  obtain ⟨C, -, hanti⟩ := h.exists_antilipschitzWith hn hf
  have hanti' : AntilipschitzWith C (f ∘ e.symm) := hanti
  obtain ⟨δ, hδ, hext⟩ := hanti'.exists_pos_forall_exists_homeomorph_comp_eq
    (isCompact_range (h.continuous.comp e.symm.continuous)) hU (by
      rintro _ ⟨x, rfl⟩
      exact hfU (mem_range_self _))
  have hface (σ : Face K) : ∃ F : (σ.val → ℝ) → E,
      (∀ x : StandardSimplex σ.val, F (fun a => x.val a) = f (faceInclusion K σ x)) ∧
        ContDiffOn ℝ 1 F (range fun t : Convexity.StdSimplex ℝ σ.val => ⇑t.weights) := by
    obtain ⟨F, hF, hFc, -⟩ := isSimplexImmersion_iff.mp (h.isSimplexImmersion σ)
    exact ⟨F, hF, (contMDiffOn_iff_contDiffOn.mp hFc).of_le hn⟩
  filter_upwards [eventually_ne_atTop 0,
    eventually_norm_secantMap_sub_sub_le_edgewiseSubdivision hface hδ,
    h.continuous.eventually_norm_secantMap_sub_lt_edgewiseSubdivision (toFinite K.faces) hδ]
    with k hk hlip hsize
  let Ψ := (edgewiseSubdivisionRealizationHomeomorph K hk).trans e
  let s := (K.edgewiseSubdivision k).secantMap (f ∘ edgewiseSubdivisionRealizationMap K k)
  have hΨ (x : Realization (K.edgewiseSubdivision k)) :
      e.symm (Ψ x) = edgewiseSubdivisionRealizationMap K k x := by
    rw [Homeomorph.trans_apply, e.symm_apply_apply, edgewiseSubdivisionRealizationHomeomorph_apply]
  have hdist (x y : Realization (K.edgewiseSubdivision k)) : dist (Ψ x) (Ψ y) =
      ‖((edgewiseSubdivisionRealizationMap K k x).val : ι → ℝ) -
        (edgewiseSubdivisionRealizationMap K k y).val‖ := by
    rw [dist_eq_norm_realizationHomeomorphRange_symm _ (toFinite _), hΨ, hΨ]
  obtain ⟨Φ, hΦ, hfix⟩ := hext (s ∘ Ψ.symm) (by
    intro p q
    obtain ⟨x, rfl⟩ := Ψ.surjective p
    obtain ⟨y, rfl⟩ := Ψ.surjective q
    simpa only [hdist, comp_apply, Homeomorph.symm_apply_apply, hΨ, s] using hlip x y) (by
    intro p
    obtain ⟨x, rfl⟩ := Ψ.surjective p
    simpa only [comp_apply, Homeomorph.symm_apply_apply, hΨ, s] using (hsize x).le)
  exact ⟨Φ, fun x => by simpa only [comp_apply, Homeomorph.symm_apply_apply, hΨ, s] using hΦ (Ψ x),
    hfix⟩

end TauCeti.IsStarImmersion
