/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.AlmostComplex.Manifold.Basic
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family.FaceJets
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Polar

/-!
# Almost complex data on the pair of pants with prescribed corner jets

The almost complex structures used for the operations of Hamiltonian Floer theory come in families
parametrized by polytopes. Over the boundary faces of the parameter space they are fixed in
advance, with all their normal derivatives, by the operations which the family connects; on the
cylindrical ends of the domain they are the structures attached to the ends. Before any generic
choice is made one needs a smooth family of compatible structures satisfying both kinds of
constraints.

This file constructs such families on the pair of pants `S = ℂ ∖ {0, 1}`, for a σ-compact
Hausdorff manifold `M` without boundary with a nondegenerate two-form `σ`, in the case where the
parameter space is all of `ι → ℝ`, for a finite type `ι`, and the faces are whole coordinate
hyperplanes `t i = c`. For a finite set of
such faces, let `a φ m` be the prescribed derivative of order `m` normal to the face `φ`, and let
`J t q` be the loop of structures attached to the end `q` at the parameter `t`. Suppose that at each
face separately the derivatives are those of a family of `σ`-compatible structures, that they are
compatible to all orders where two faces meet, and that on the parts `±s > 2` of the ends they are
the normal derivatives of the structures of the ends. Then there is a smooth family of
`σ`-compatible structures with the prescribed derivatives at all the faces, equal to the structures
of the ends on the parts `±s ≥ 3`
(`TauCeti.Floer.exists_compatible_family_hasFaceJets`).

The background family is the pair-of-pants structure
`TauCeti.SmoothTwoForm.Compatible.pairOfPantsAlmostComplex` of the end structures, which already has
the prescribed normal derivatives over the parts `±s > 2` of the ends; the relative extension
theorem `TauCeti.ContMDiffAlmostComplexStructureFamily.exists_compatible_hasFaceJets_eqOn` corrects
it elsewhere. Neither closedness of `σ` nor compactness of `M` is used.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, Section 8.1.
* P. Seidel, *Fukaya categories and Picard–Lefschetz theory*, Section 9.
-/

public section

open Bundle Function Set
open scoped ContDiff Manifold Topology
open TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture

namespace TauCeti.Floer

variable {ι E H M : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate)
  {J : (ι → ℝ) → Puncture → ℝ → SmoothAlmostComplexStructure I M}

/-- The pair-of-pants structures of a smooth family of end structures form a smooth family of
compatible structures, equal to the end structures on the parts `±s ≥ 2` of the ends. -/
private theorem exists_compatible_family_eq_end (hJ : ∀ t q τ, σ.Compatible (J t q τ))
    (hJp : ∀ t q, Periodic (J t q) 1)
    (hJs : ∀ q, ContMDiff (𝓘(ℝ).prod (𝓘(ℝ, ι → ℝ).prod I)) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      fun p : ℝ × ((ι → ℝ) × M) ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2.2 ((J p.2.1 q p.1).toEndomorphism p.2.2)) :
    ∃ G : ContMDiffAlmostComplexStructureFamily I M (𝓘(ℝ, ι → ℝ).prod 𝓘(ℝ, ℂ))
        ((ι → ℝ) × opens) ⊤,
      (∀ p : ((ι → ℝ) × opens) × M,
        (hσ.symplecticFormAt p.2).Compatible (G.almostComplexStructureAt p)) ∧
      ∀ (t : ι → ℝ) (q : Puncture) (w : opens) (x : M), 2 ≤ q.endSign * (q.endCoord w).re →
        G.endomorphismField (t, (w, x)) = (J t q (q.endCoord w).im).toEndomorphism x := by
  obtain ⟨J₀, h₀⟩ := hσ.exists_compatible
  let L (p : ((ι → ℝ) × opens) × M) : SmoothAlmostComplexStructure I M :=
    h₀.pairOfPantsAlmostComplex (J p.1.1) (fun q τ ↦ (hJ p.1.1 q τ).tames)
      ⟨p.1.2, mem_opens.1 p.1.2.property⟩
  let G : ContMDiffAlmostComplexStructureFamily I M (𝓘(ℝ, ι → ℝ).prod 𝓘(ℝ, ℂ))
      ((ι → ℝ) × opens) ⊤ :=
    .ofContMDiff (fun p ↦ (L p).toEndomorphism p.2)
      (h₀.contMDiff_pairOfPantsAlmostComplex_family (fun t q τ ↦ (hJ t q τ).tames) hJp hJs
        contMDiff_fst.fst (contMDiff_subtypeVal.comp contMDiff_fst.snd) contMDiff_snd
        fun p ↦ mem_opens.1 p.1.2.property)
      fun p v ↦ (L p).apply_apply p.2 v
  have hG (p : ((ι → ℝ) × opens) × M) : G.toEndomorphism p = (L p).toEndomorphism p.2 :=
    ContMDiffAlmostComplexStructureFamily.ofContMDiff_toEndomorphism_apply _ _ _ p
  refine ⟨G, fun p ↦ ?_, fun t q w x hq ↦ ?_⟩
  · have h : G.almostComplexStructureAt p = (L p).almostComplexStructureAt p.2 := by
      apply AlmostComplexStructure.toLinearMap_injective
      rw [ContMDiffAlmostComplexStructureFamily.almostComplexStructureAt_toLinearMap, hG]
      exact ((L p).almostComplexStructureAt_toLinearMap p.2).symm
    rw [h]
    exact (h₀.compatible_pairOfPantsAlmostComplex _ _ (hJ p.1.1) _).compatibleAt p.2
  · rw [ContMDiffAlmostComplexStructureFamily.endomorphismField_apply, hG]
    exact congrArg (fun K : SmoothAlmostComplexStructure I M ↦ K.toEndomorphism x)
      (h₀.pairOfPantsAlmostComplex_cylindricalEndLift (J t) _ _ (hJp t q)
        (q.cylindricalEndLift_endCoord (ne_endCenter (mem_opens.1 w.property) q)).symm hq)

variable [DecidableEq ι] [I.Boundaryless]

/-- **Almost complex data with prescribed corner jets and prescribed ends.** Let `J t q` be loops of
period one of `σ`-compatible almost complex structures attached to the ends `q` of the pair of
pants `S`, depending smoothly on `t : ι → ℝ`. Let `a φ m` be fields of endomorphisms of the tangent
spaces of `M` over `(ι → ℝ) × S`, prescribed as normal derivatives of order `m` at finitely many
coordinate faces `φ = (i, c)`, such that

* for each face `φ` separately, the `a φ m` are the normal derivatives at `φ` of a smooth family of
  `σ`-compatible structures;
* the prescribed derivatives are compatible to all orders where two faces meet;
* on the parts `±s > 2` of the ends, they are the normal derivatives of the end structures.

Then there is a smooth family `K` of `σ`-compatible structures over `(ι → ℝ) × S` which has all the
prescribed normal derivatives at the faces, and which on the part `±s ≥ 3` of every end `q` is the
structure `J t q` at the angular coordinate, for every value of the parameters.

The parameters range over all of `ι → ℝ` and the faces are the whole hyperplanes `t i = c`: the
hypotheses on the end structures and on the `a φ m` are made there, and not only on the boundary
faces of a polytope. -/
theorem exists_compatible_family_hasFaceJets {Φ : Set (ι × ℝ)} (hΦ : Φ.Finite)
    (hJ : ∀ t q τ, σ.Compatible (J t q τ)) (hJp : ∀ t q, Periodic (J t q) 1)
    (hJs : ∀ q, ContMDiff (𝓘(ℝ).prod (𝓘(ℝ, ι → ℝ).prod I)) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      fun p : ℝ × ((ι → ℝ) × M) ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2.2 ((J p.2.1 q p.1).toEndomorphism p.2.2))
    {a : ι × ℝ → ℕ → (ι → ℝ) × (opens × M) → E →L[ℝ] E}
    (ha : ∀ φ ∈ Φ, ∃ K : ContMDiffAlmostComplexStructureFamily I M (𝓘(ℝ, ι → ℝ).prod 𝓘(ℝ, ℂ))
        ((ι → ℝ) × opens) ⊤,
      (∀ p : ((ι → ℝ) × opens) × M,
        (hσ.symplecticFormAt p.2).Compatible (K.almostComplexStructureAt p)) ∧
      HasFaceJets {φ} a K.endomorphismField)
    (hcompat : FaceJetsCompatible Φ a)
    (hend : ∀ φ ∈ Φ, ∀ (m : ℕ) (t : ι → ℝ) (q : Puncture) (w : opens) (x : M),
      t φ.1 = φ.2 → 2 < q.endSign * (q.endCoord w).re →
        a φ m (t, (w, x)) = iteratedDeriv (F := E →L[ℝ] E) m
          (fun s ↦ (J (update t φ.1 s) q (q.endCoord w).im).toEndomorphism x) φ.2) :
    ∃ K : ContMDiffAlmostComplexStructureFamily I M (𝓘(ℝ, ι → ℝ).prod 𝓘(ℝ, ℂ))
        ((ι → ℝ) × opens) ⊤,
      (∀ p : ((ι → ℝ) × opens) × M,
        (hσ.symplecticFormAt p.2).Compatible (K.almostComplexStructureAt p)) ∧
      HasFaceJets Φ a K.endomorphismField ∧
      ∀ (t : ι → ℝ) (q : Puncture) (w : opens) (x : M), 3 ≤ q.endSign * (q.endCoord w).re →
        K.endomorphismField (t, (w, x)) = (J t q (q.endCoord w).im).toEndomorphism x := by
  obtain ⟨G, hG, hGe⟩ := exists_compatible_family_eq_end hσ hJ hJp hJs
  have hcont (q : Puncture) : Continuous fun p : opens × M ↦
      q.endSign * (q.endCoord (p.1 : ℂ)).re := by
    simpa only [comp_def, coe_opensHomeomorph] using q.continuous_endSign_mul_re_endCoord.comp
      (opensHomeomorph.continuous.comp continuous_fst)
  have : SigmaCompactSpace opens :=
    have := opens.isOpen.locallyCompactSpace
    inferInstance
  obtain ⟨K, hK, hKa, hKG⟩ :=
    ContMDiffAlmostComplexStructureFamily.exists_compatible_hasFaceJets_eqOn hσ hΦ hcompat ha hG
      (A := ⋃ q : Puncture, {p | 3 ≤ q.endSign * (q.endCoord (p.1 : ℂ)).re})
      (U := ⋃ q : Puncture, {p | 2 < q.endSign * (q.endCoord (p.1 : ℂ)).re})
      (isClosed_iUnion_of_finite fun q ↦ isClosed_le continuous_const (hcont q))
      (isOpen_iUnion fun q ↦ isOpen_lt continuous_const (hcont q))
      (iUnion_mono fun q p hp ↦ lt_of_lt_of_le (by norm_num) (mem_ofPred.1 hp))
      fun φ hφ m t p hp ht ↦ by
        obtain ⟨q, hq⟩ := mem_iUnion.1 hp
        exact (congrArg (fun u : ℝ → E →L[ℝ] E ↦ iteratedDeriv m u φ.2) (funext fun s ↦
          hGe (update t φ.1 s) q p.1 p.2 (mem_ofPred.1 hq).le)).trans
            (hend φ hφ m t q p.1 p.2 ht hq).symm
  exact ⟨K, hK, hKa, fun t q w x hq ↦
    (hKG t (w, x) (mem_iUnion.2 ⟨q, hq⟩)).trans (hGe t q w x (by linarith))⟩

end TauCeti.Floer
