/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.CriticalPoints
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Topology
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Curry
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Vanishing
import TauCeti.Geometry.Manifold.Morse.Persistence

/-!
# Critical points of families of functions

For a function on `P × M`, the critical locus of the family records the pairs `(p, x)`
where the derivative in the `M` direction vanishes. It is closed even at boundary points.
On compact manifolds its projection to `M` over a compact parameter set is compact, and any
open set containing that projection still contains it after small weak Whitney perturbations.
In a family on a compact manifold, an open set containing the critical points of one member with
values in a closed set `C` contains those of the nearby members with values in `C`
(`ContMDiff.eventually_forall_mem_criticalPoints_curry_imp_mem`). If the critical points of one
member of a `C²` family in a compact set are nondegenerate, then so are those of the nearby members
(`ContMDiff.eventually_forall_isManifoldNondegenerateCriticalPoint_curry`).

The statements about the critical locus use joint closedness of the zero locus of the differential
in the map and the point (`TauCeti.isClosed_setOf_mfderiv_eq_zero`) and continuity of currying.
Persistence of nondegeneracy in a family pulls back an open condition in the weak Whitney topology
(`TauCeti.isOpen_setOf_forall_isManifoldNondegenerateCriticalPoint`) along the curried family.
-/

public section

open Set TauCeti
open scoped Manifold ContDiff Topology TauCeti.ManifoldWeakWhitney

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [LocallyCompactSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {E' H' P : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace P] [ChartedSpace H' P]

namespace ContMDiff

variable [IsManifold I 1 M] [IsManifold J 1 P] {F : P × M → ℝ}

/-- The critical locus of a jointly `C¹` family is closed in the product of
parameter and source manifolds. -/
theorem isClosed_setOf_mem_criticalPoints_curry (hF : ContMDiff (J.prod I) 𝓘(ℝ) 1 F) :
    IsClosed {z : P × M | z.2 ∈ criticalPoints I (fun x ↦ F (z.1, x))} := by
  let f := ContMDiffMap.manifoldWeakWhitneyCurry
    (⟨F, hF⟩ : C^1⟮J.prod I, P × M; 𝓘(ℝ), ℝ⟯)
  have he (p : P) : ⇑(f p) = fun x ↦ F (p, x) := by
    funext x
    exact ContMDiffMap.manifoldWeakWhitneyCurry_apply ⟨F, hF⟩ p x
  have h := (isClosed_setOf_mfderiv_eq_zero (I := I) (J := 𝓘(ℝ)) (N := ℝ) (n := 1)
    le_rfl).preimage ((f.continuous.comp continuous_fst).prodMk (continuous_snd (Y := M)))
  convert h using 1
  ext z
  simp only [mem_preimage, mem_ofPred_eq, Function.comp_apply, ← he,
    mem_criticalPoints_iff_mfderiv_eq_zero]

/-- On a compact manifold the union of the critical sets over a compact parameter set
is compact. -/
theorem isCompact_biUnion_criticalPoints [CompactSpace M] (hF : ContMDiff (J.prod I) 𝓘(ℝ) 1 F)
    {S : Set P} (hS : IsCompact S) :
    IsCompact (⋃ p ∈ S, criticalPoints I (fun x ↦ F (p, x))) := by
  have h := ((hS.prod (isCompact_univ (X := M))).inter_right
    hF.isClosed_setOf_mem_criticalPoints_curry).image continuous_snd
  convert h using 1
  ext x
  simp

/-- **Critical points with prescribed values stay in an open set.** Let `F` be a jointly `C¹`
family of functions on a compact manifold, `C` a closed set of values and `O` an open set of `M`.
If every critical point of the member at `p₀` with value in `C` lies in `O`, then so does every
critical point with value in `C` of the members at parameters close to `p₀`. -/
theorem eventually_forall_mem_criticalPoints_curry_imp_mem [CompactSpace M]
    (hF : ContMDiff (J.prod I) 𝓘(ℝ) 1 F) {C : Set ℝ} (hC : IsClosed C) {O : Set M} (hO : IsOpen O)
    {p₀ : P} (h : ∀ x ∈ criticalPoints I (fun x ↦ F (p₀, x)), F (p₀, x) ∈ C → x ∈ O) :
    ∀ᶠ p in 𝓝 p₀, ∀ x ∈ criticalPoints I (fun x ↦ F (p, x)), F (p, x) ∈ C → x ∈ O := by
  -- The pairs `(p, x)` violating the conclusion form a closed set.
  have hcl : IsClosed {z : P × M | z.2 ∈ criticalPoints I (fun x ↦ F (z.1, x)) ∧
      F z ∈ C ∧ z.2 ∉ O} :=
    hF.isClosed_setOf_mem_criticalPoints_curry.inter
      ((hC.preimage hF.continuous).inter (hO.isClosed_compl.preimage continuous_snd))
  filter_upwards [isCompact_univ.eventually_forall_of_forall_eventually
    (P := fun p x ↦ ¬ (x ∈ criticalPoints I (fun x ↦ F (p, x)) ∧ F (p, x) ∈ C ∧ x ∉ O)) fun x _ ↦
    hcl.isOpen_compl.mem_nhds (x := (p₀, x)) fun hx ↦ hx.2.2 (h x hx.1 hx.2.1)] with p hp x hx hxC
  by_contra hxO
  exact hp x (mem_univ x) ⟨hx, hxC, hxO⟩

omit [LocallyCompactSpace E] [IsManifold I 1 M] [IsManifold J 1 P] in
/-- **Nondegeneracy on a compact set persists in a family.** Let `F` be a jointly `C²` family of
functions on a boundaryless finite-dimensional manifold and `K` a compact set. If every critical
point in `K` of the member at `p₀` is nondegenerate, then so is every critical point in `K` of the
members at parameters close to `p₀`. -/
theorem eventually_forall_isManifoldNondegenerateCriticalPoint_curry [FiniteDimensional ℝ E]
    [I.Boundaryless] [IsManifold I 2 M] [IsManifold J 2 P] (hF : ContMDiff (J.prod I) 𝓘(ℝ) 2 F)
    {K : Set M} (hK : IsCompact K) {p₀ : P}
    (h : ∀ x ∈ K, x ∈ criticalPoints I (fun x ↦ F (p₀, x)) →
      IsManifoldNondegenerateCriticalPoint I (fun x ↦ F (p₀, x)) x) :
    ∀ᶠ p in 𝓝 p₀, ∀ x ∈ K, x ∈ criticalPoints I (fun x ↦ F (p, x)) →
      IsManifoldNondegenerateCriticalPoint I (fun x ↦ F (p, x)) x := by
  let f := ContMDiffMap.manifoldWeakWhitneyCurry
    (⟨F, hF⟩ : C^2⟮J.prod I, P × M; 𝓘(ℝ), ℝ⟯)
  have he (p : P) : ⇑(f p) = fun x ↦ F (p, x) :=
    funext fun x ↦ ContMDiffMap.manifoldWeakWhitneyCurry_apply ⟨F, hF⟩ p x
  simp only [← he] at h ⊢
  exact f.continuous.continuousAt.eventually_mem
    ((isOpen_setOf_forall_isManifoldNondegenerateCriticalPoint le_rfl hK).mem_nhds h)

end ContMDiff

namespace TauCeti

/-- Confining all slice critical points to an open set over a compact parameter set is
an open condition on the whole family in the weak Whitney topology. -/
theorem isOpen_setOf_forall_criticalPoints_curry_subset [CompactSpace M] [LocallyCompactSpace E']
    {n : ℕ∞ω} [IsManifold I n M] [IsManifold J n P] (hn : 1 ≤ n)
    {S : Set P} (hS : IsCompact S) {O : Set M} (hO : IsOpen O) :
    IsOpen {F : C^n⟮J.prod I, P × M; 𝓘(ℝ), ℝ⟯ |
      ∀ p ∈ S, criticalPoints I (fun x ↦ F (p, x)) ⊆ O} := by
  have ho := isOpen_setOf_forall_mfderiv_eq_zero_imp_mem (I := I) (J := 𝓘(ℝ)) (N := ℝ) hn hO
  convert (ContinuousMap.isOpen_setOfPred_mapsTo hS ho).preimage
    (ContMDiffMap.continuous_manifoldWeakWhitneyCurry (I' := J)) using 1
  ext F
  have he (p : P) : ⇑(F.manifoldWeakWhitneyCurry p) = fun x ↦ F (p, x) :=
    funext fun _ ↦ ContMDiffMap.manifoldWeakWhitneyCurry_apply _ _ _
  simp only [mem_preimage, mem_ofPred_eq, MapsTo, subset_def]
  refine forall_congr' fun p ↦ forall_congr' fun _ ↦ ?_
  rw [← he]
  simp only [mem_criticalPoints_iff_mfderiv_eq_zero]

end TauCeti
