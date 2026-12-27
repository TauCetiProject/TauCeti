/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.LocallyClosed
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.Boundary
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.ClosedOrbit
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.Dimension
import TauCeti.AlgebraicGeometry.AugmentationPoint.Dense

/-!
# The closure relation between projective orbits

Let `G = Spec H` be an affine group of finite type over an algebraically closed field `k`, acting
on a finite-dimensional representation `M`. For lines `[m]` and `[n]` in `P(M)` with orbits `Oₘ`
and `Oₙ`, the full topological images of the projective orbit morphisms, this file compares
`Oₙ` with the closure of `Oₘ`:

* `[n]` lies in `closure Oₘ` exactly when every homogeneous polynomial that vanishes at all rational
  translates of `m` vanishes at `n`; this condition is sufficient over every field and for every
  affine group (`TauCeti.Comodule.projectiveOrbitMap_mem_closure_range_of_forall`);
* `Oₙ ⊆ closure Oₘ` exactly when the line `[n]` lies in `closure Oₘ`, because the closure is closed
  and invariant under rational translations;
* if `[n]` lies in `closure Oₘ`, then `dim Oₙ ≤ dim Oₘ`, with equality only when `Oₙ = Oₘ`;
* consequently, if each of `[m]` and `[n]` lies in the closure of the orbit of the other, the two
  orbits coincide.

These are the reflexivity, transitivity and antisymmetry inputs for the closure order on orbits,
in which `O ≤ O'` means `O ⊆ closure O'`. Neither connectedness, smoothness nor reducedness of the
group is assumed.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed., GTM 126, §1.8.
* D. H. Collingwood and W. M. McGovern, *Nilpotent Orbits in Semisimple Lie Algebras*,
  Van Nostrand Reinhold, 1993, §6.2.
-/

public section

open AlgebraicGeometry

namespace TauCeti.Comodule

universe u

variable {k H M : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [AddCommGroup M] [Module k M] [Comodule k H M]
  [Module.Finite k M]

omit [IsAlgClosed k] [Algebra.FiniteType k H] in
/-- If every homogeneous polynomial `P ∈ Sym(M*)` vanishing at all rational translates `g • m` also
vanishes at `n`, then the line `[n]` lies in the closure of the orbit of `[m]`. This holds over
every field; for the converse see
`TauCeti.Comodule.projectiveOrbitMap_mem_closure_range_iff`. -/
theorem projectiveOrbitMap_mem_closure_range_of_forall
    (m : M) (hm : Module.IsUnimodular k m) (n : M) (hn : Module.IsUnimodular k n)
    (h : ∀ (d : ℕ), ∀ P ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k M) d,
      (∀ g : WithConv (H →ₐ[k] k),
        SymmetricAlgebra.lift (Module.Dual.eval k M (basePointsRepresentation M g m)) P = 0) →
      SymmetricAlgebra.lift (Module.Dual.eval k M n) P = 0) :
    projectiveOrbitMap (H := H) n hn (AlgHom.kernelPoint (Bialgebra.counitAlgHom k H)) ∈
      closure (Set.range (projectiveOrbitMap (H := H) m hm)) := by
  let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k M)
  -- Otherwise a homogeneous basic open set around the line through `n` avoids the orbit.
  by_contra hnot
  obtain ⟨_, ⟨f, rfl⟩, hnf, hf⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp (Proj.isBasis_basicOpen 𝒜)
      (U := ⟨_, isClosed_closure.isOpen_compl⟩)
      (TopologicalSpace.Opens.mem_mk.mpr (Set.mem_compl_iff _ _ |>.mpr hnot))
  rw [Proj.basicOpen_eq_iSup_proj] at hnf hf
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hnf
  have hP : GradedRing.proj 𝒜 i f ∈ 𝒜 i := by
    rw [GradedRing.proj_apply]
    exact SetLike.coe_mem _
  refine (Proj.mem_basicOpen 𝒜 _ _).mp hi ((mem_projectiveOrbitMap_counit_iff n hn hP).mpr
    (h i _ hP fun g ↦ ?_))
  refine (mem_projectiveOrbitMap_kernelPoint_iff m hm g hP).mp ?_
  by_contra hg
  have hx := (le_iSup _ i).trans hf ((Proj.mem_basicOpen 𝒜 _ _).mpr hg)
  rw [TopologicalSpace.Opens.mem_mk, Set.mem_compl_iff] at hx
  exact hx (subset_closure (Set.mem_range_self _))

/-- **The closure of a projective orbit is cut out by homogeneous polynomials.** The line `[n]` lies
in the closure of the orbit of `[m]` exactly when every homogeneous polynomial `P ∈ Sym(M*)`
vanishing at all rational translates `g • m` also vanishes at `n`. -/
theorem projectiveOrbitMap_mem_closure_range_iff
    (m : M) (hm : Module.IsUnimodular k m) (n : M) (hn : Module.IsUnimodular k n) :
    projectiveOrbitMap (H := H) n hn (AlgHom.kernelPoint (Bialgebra.counitAlgHom k H)) ∈
        closure (Set.range (projectiveOrbitMap (H := H) m hm)) ↔
      ∀ (d : ℕ), ∀ P ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k M) d,
        (∀ g : WithConv (H →ₐ[k] k),
          SymmetricAlgebra.lift (Module.Dual.eval k M (basePointsRepresentation M g m)) P = 0) →
        SymmetricAlgebra.lift (Module.Dual.eval k M n) P = 0 := by
  refine ⟨fun h d P hP hvanish ↦ ?_, projectiveOrbitMap_mem_closure_range_of_forall m hm n hn⟩
  let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k M)
  have hclosed : IsClosed (Proj.basicOpen 𝒜 P : Set (Proj 𝒜))ᶜ :=
    (Proj.basicOpen 𝒜 P).isOpen.isClosed_compl
  have hrange : Set.range (projectiveOrbitMap (H := H) m hm) ⊆
      (Proj.basicOpen 𝒜 P : Set (Proj 𝒜))ᶜ := by
    rintro _ ⟨x, rfl⟩
    refine (denseRange_kernelPoint (k := k) (A := H)).induction_on
      (p := fun x ↦ projectiveOrbitMap (H := H) m hm x ∈
        (Proj.basicOpen 𝒜 P : Set (Proj 𝒜))ᶜ) x
      (hclosed.preimage (projectiveOrbitMap (H := H) m hm).continuous) fun g ↦ ?_
    rw [Set.mem_compl_iff, SetLike.mem_coe, Proj.mem_basicOpen, not_not]
    exact (mem_projectiveOrbitMap_kernelPoint_iff m hm (WithConv.toConv g) hP).mpr
      (hvanish (WithConv.toConv g))
  have hmem := closure_minimal hrange hclosed h
  rw [Set.mem_compl_iff, SetLike.mem_coe, Proj.mem_basicOpen, not_not] at hmem
  exact (mem_projectiveOrbitMap_counit_iff n hn hP).mp hmem

/-- The orbit of the line `[n]` lies in the closure of the orbit of `[m]` exactly when the line
`[n]` itself does. -/
theorem range_projectiveOrbitMap_subset_closure_iff
    (m : M) (hm : Module.IsUnimodular k m) (n : M) (hn : Module.IsUnimodular k n) :
    Set.range (projectiveOrbitMap (H := H) n hn) ⊆
        closure (Set.range (projectiveOrbitMap (H := H) m hm)) ↔
      projectiveOrbitMap (H := H) n hn (AlgHom.kernelPoint (Bialgebra.counitAlgHom k H)) ∈
        closure (Set.range (projectiveOrbitMap (H := H) m hm)) :=
  range_projectiveOrbitMap_subset_iff_of_isClosed n hn isClosed_closure fun g ↦
    Set.mapsTo_iff_image_subset.mpr
      (image_projectivePointTranslation_closure_range_projectiveOrbitMap g m hm).subset

/-- The closure of the orbit of the line `[n]` lies in the closure of the orbit of `[m]` exactly
when the line `[n]` lies in the closure of the orbit of `[m]`. -/
theorem closure_range_projectiveOrbitMap_subset_closure_iff
    (m : M) (hm : Module.IsUnimodular k m) (n : M) (hn : Module.IsUnimodular k n) :
    closure (Set.range (projectiveOrbitMap (H := H) n hn)) ⊆
        closure (Set.range (projectiveOrbitMap (H := H) m hm)) ↔
      projectiveOrbitMap (H := H) n hn (AlgHom.kernelPoint (Bialgebra.counitAlgHom k H)) ∈
        closure (Set.range (projectiveOrbitMap (H := H) m hm)) :=
  isClosed_closure.closure_subset_iff.trans (range_projectiveOrbitMap_subset_closure_iff m hm n hn)

/-- An orbit whose line lies in the closure of another orbit has at most its Krull dimension. -/
theorem topologicalKrullDim_range_projectiveOrbitMap_le_of_mem_closure
    {m : M} (hm : Module.IsUnimodular k m) {n : M} (hn : Module.IsUnimodular k n)
    (hnm : projectiveOrbitMap (H := H) n hn (AlgHom.kernelPoint (Bialgebra.counitAlgHom k H)) ∈
      closure (Set.range (projectiveOrbitMap (H := H) m hm))) :
    topologicalKrullDim (Set.range (projectiveOrbitMap (H := H) n hn)) ≤
      topologicalKrullDim (Set.range (projectiveOrbitMap (H := H) m hm)) := by
  rw [← topologicalKrullDim_closure_range_projectiveOrbitMap m hm]
  exact (Topology.IsEmbedding.inclusion ((range_projectiveOrbitMap_subset_closure_iff
    m hm n hn).mpr hnm)).isInducing.topologicalKrullDim_le

/-- **An orbit in the closure of an orbit of no larger dimension is that orbit.** If the line
`[n]` lies in the closure of the orbit of `[m]` and `dim Oₘ ≤ dim Oₙ`, then `Oₙ = Oₘ`. -/
theorem range_projectiveOrbitMap_eq_of_mem_closure_of_le
    {m : M} (hm : Module.IsUnimodular k m) {n : M} (hn : Module.IsUnimodular k n)
    (hnm : projectiveOrbitMap (H := H) n hn (AlgHom.kernelPoint (Bialgebra.counitAlgHom k H)) ∈
      closure (Set.range (projectiveOrbitMap (H := H) m hm)))
    (hdim : topologicalKrullDim (Set.range (projectiveOrbitMap (H := H) m hm)) ≤
      topologicalKrullDim (Set.range (projectiveOrbitMap (H := H) n hn))) :
    Set.range (projectiveOrbitMap (H := H) n hn) =
      Set.range (projectiveOrbitMap (H := H) m hm) := by
  refine (range_projectiveOrbitMap_eq_iff m hm n hn).mpr ?_
  by_contra h
  exact (topologicalKrullDim_range_projectiveOrbitMap_lt hm hn ⟨hnm, h⟩).not_ge hdim

/-- **Antisymmetry of the closure relation.** If each of the lines `[m]` and `[n]` lies in the
closure of the orbit of the other, the two orbits coincide. -/
theorem range_projectiveOrbitMap_eq_of_mem_closure_of_mem_closure
    {m : M} (hm : Module.IsUnimodular k m) {n : M} (hn : Module.IsUnimodular k n)
    (hnm : projectiveOrbitMap (H := H) n hn (AlgHom.kernelPoint (Bialgebra.counitAlgHom k H)) ∈
      closure (Set.range (projectiveOrbitMap (H := H) m hm)))
    (hmn : projectiveOrbitMap (H := H) m hm (AlgHom.kernelPoint (Bialgebra.counitAlgHom k H)) ∈
      closure (Set.range (projectiveOrbitMap (H := H) n hn))) :
    Set.range (projectiveOrbitMap (H := H) n hn) =
      Set.range (projectiveOrbitMap (H := H) m hm) :=
  range_projectiveOrbitMap_eq_of_mem_closure_of_le hm hn hnm
    (topologicalKrullDim_range_projectiveOrbitMap_le_of_mem_closure hn hm hmn)

end TauCeti.Comodule
