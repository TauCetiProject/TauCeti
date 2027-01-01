/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Automorphic.ConstantTerm.Smooth
public import TauCeti.RepresentationTheory.Automorphic.Induced.Basic
import TauCeti.RepresentationTheory.Automorphic.ConstantTerm.KFinite
import TauCeti.RepresentationTheory.GKModule.CommutingAction.ConstantTerm

/-!
# Constituents of induced modules through constant terms

Let `G` be the archimedean group, `D` the group of finite adelic points, `Γ` a subgroup of `G × D`
and `V` a jointly stable space of `K`-finite left `Γ`-invariant smooth functions of finite level,
for instance a space of automorphic forms. Let `N i` be finitely many subgroups of `G × D`, such as
the unipotent radicals of representatives of the conjugacy classes of rational parabolic subgroups,
and let `Y i` be a space of functions on a group `P i × D' i` mapping to `G × D`.

Suppose that the index set is ordered so that the restriction of the constant term `f_{N i}` lies in
`Y i` whenever `f_{N j} = 0` for all `j < i`, and that only `f = 0` has vanishing constant terms
along all `N i`. Then every irreducible subquotient of `V` is a subquotient of the module induced
from some `Y i` (`TauCeti.adelicSmoothFunctions.exists_isSubquotientOf_induced`). With the identity
maps of `G` and `D`, the induced module is the largest jointly stable subspace of `Y i`.

In the application to automorphic forms, `Y i` is the space of cusp forms along a parabolic subgroup,
and the statement is the constant-term half of the passage from automorphic representations to
cuspidal induction. The other half, the decomposition of these cusp forms along the Levi quotient, is
not treated here.

## References

* R. P. Langlands, *On the notion of an automorphic representation*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), Proposition 2, p. 204, and its proof.
-/

public section

noncomputable section

open scoped ContDiff Manifold TensorProduct

namespace TauCeti.adelicSmoothFunctions

open GKModule

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G] {D : Type*} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {K : Type*} [Monoid K] {κ : K →* G} {Γ : Subgroup (G × D)}
  {V : GKSubmodule (kFiniteModule I D κ)}

/-- Let `X` be a jointly stable subspace of `V`. If the constant terms along `N` of the members of
`X` restrict to elements of `W`, they lie in the module induced from `W`. -/
private theorem constantTermHom_mem_induced {N : Subgroup (G × D)} [LocallyCompactSpace N]
    [SecondCountableTopology N] [T2Space N] [DiscreteTopology (Γ.subgroupOf N)]
    [CompactSpace (N ⧸ Γ.subgroupOf N)]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} {P : Type*} [TopologicalSpace P] [ChartedSpace H' P] [Monoid P]
    {D' : Type*} [Group D'] [TopologicalSpace D'] {φ : ContMDiffMonoidMorphism I' I ∞ P G}
    {ψ : D' →ₜ* D} {W : Submodule ℂ (adelicSmoothFunctions I' P D')}
    (hV : ∀ f ∈ V, f.val ∈ leftInvariant I Γ) (hVD : (kFiniteAction I D κ).IsStable V)
    {X : GKSubmodule ((kFiniteModule I D κ).submodule V)}
    (hX : ((kFiniteAction I D κ).submodule V hVD).IsStable X)
    (hXW : ∀ f ∈ X, comap φ ψ (constantTerm I Γ N ⟨f.val.val, hV f.val f.property⟩) ∈ W)
    {f : V.toLieSubmodule} (hf : f ∈ X) : constantTermHom N hV f ∈ induced κ φ ψ W := by
  have hF := (isIntertwiningMap_constantTermHom N hV hVD).comp_gkModuleHom
    (CommutingAction.isIntertwiningMap_incl _ X hX)
  exact (range_le_induced_iff hF).mpr (fun v ↦ by
    rw [Hom.comp_apply, GKSubmodule.coe_incl, coe_constantTermHom_apply]
    exact hXW v.val v.property)
    (Hom.mem_range.mpr ⟨⟨f, hf⟩, by rw [Hom.comp_apply, GKSubmodule.coe_incl]⟩)

variable {W : Type*} [AddCommGroup W] [Module ℂ W]
  [LieRingModule (ℂ ⊗[ℝ] GroupLieAlgebra I G) W] [LieModule ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) W]
  {M : GKModule ((Lie.complexAd I G).comp κ) W} {B : M.CommutingAction D}

/-- **Constituents through constant terms.** Let `V` be a jointly stable space of left `Γ`-invariant
functions and `N i` finitely many subgroups, indexed by a preorder. Suppose that for `f ∈ V` the
constant term along `N i` restricts to an element of `Y i` as soon as the constant terms along the
`N j` with `j < i` vanish, and that `f = 0` if all its constant terms vanish. Then every irreducible
subquotient of `V` occurs in the module induced from some `Y i`. -/
theorem exists_isSubquotientOf_induced {ι : Type*} [Finite ι] [Preorder ι]
    {N : ι → Subgroup (G × D)} [∀ i, LocallyCompactSpace (N i)]
    [∀ i, SecondCountableTopology (N i)] [∀ i, T2Space (N i)]
    [∀ i, DiscreteTopology (Γ.subgroupOf (N i))] [∀ i, CompactSpace (N i ⧸ Γ.subgroupOf (N i))]
    {E' : ι → Type*} [∀ i, NormedAddCommGroup (E' i)] [∀ i, NormedSpace ℝ (E' i)]
    {H' : ι → Type*} [∀ i, TopologicalSpace (H' i)] {I' : ∀ i, ModelWithCorners ℝ (E' i) (H' i)}
    {P : ι → Type*} [∀ i, TopologicalSpace (P i)] [∀ i, ChartedSpace (H' i) (P i)]
    [∀ i, Monoid (P i)] {D' : ι → Type*} [∀ i, Group (D' i)] [∀ i, TopologicalSpace (D' i)]
    {φ : ∀ i, ContMDiffMonoidMorphism (I' i) I ∞ (P i) G} {ψ : ∀ i, D' i →ₜ* D}
    {Y : ∀ i, Submodule ℂ (adelicSmoothFunctions (I' i) (P i) (D' i))}
    (hV : ∀ f ∈ V, f.val ∈ leftInvariant I Γ) (hVD : (kFiniteAction I D κ).IsStable V)
    (hY : ∀ i, ∀ f (hf : f ∈ V), (∀ j < i, Γ.constantTerm (N j) f.val.val = 0) →
      comap (φ i) (ψ i) (constantTerm I Γ (N i) ⟨f.val, hV f hf⟩) ∈ Y i)
    (hzero : ∀ f ∈ V, (∀ i, Γ.constantTerm (N i) f.val.val = 0) → f = 0)
    (hB : B.IsIrreducible)
    (h : B.IsSubquotientOf ((kFiniteAction I D κ).submodule V hVD)) :
    ∃ i, B.IsSubquotientOf ((kFiniteAction I D κ).submodule (induced κ (φ i) (ψ i) (Y i))
      (isStable_induced κ (φ i) (ψ i) (Y i))) := by
  have hT (i : ι) := isIntertwiningMap_constantTermHom (N i) hV hVD
  have hT0 (i : ι) (f : V.toLieSubmodule) :
      constantTermHom (N i) hV f = 0 ↔ Γ.constantTerm (N i) f.val.val.val = 0 := by
    rw [Subtype.ext_iff, coe_constantTermHom_apply, Subtype.ext_iff, coe_constantTerm,
      ZeroMemClass.coe_zero, ZeroMemClass.coe_zero]
  refine h.exists_of_forall_lt_apply_eq_zero hB hT
    (fun i ↦ isStable_induced κ (φ i) (ψ i) (Y i)) (fun i f hf ↦ ?_) fun f hf ↦
      Subtype.ext (hzero f.val f.property fun i ↦ (hT0 i f).mp (hf i))
  refine constantTermHom_mem_induced hV hVD
    (X := ⨅ j : {j // j < i}, (constantTermHom (N j) hV).ker)
    (CommutingAction.isStable_iInf fun j ↦ (hT j).isStable_ker) (fun f hf ↦ ?_)
    (GKSubmodule.mem_iInf.mpr fun j ↦ Hom.mem_ker.mpr (hf j j.property))
  exact hY i f.val f.property fun j hj ↦
    (hT0 j f).mp (Hom.mem_ker.mp (GKSubmodule.mem_iInf.mp hf ⟨j, hj⟩))

end TauCeti.adelicSmoothFunctions
