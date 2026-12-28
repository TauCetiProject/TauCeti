/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.Scheme
import TauCeti.Algebra.AlgebraicGroup.Connected.Irreducible
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.ClosedPoints
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.ClosureOrder
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra.Hypersurface
import TauCeti.Topology.KrullDimension.Irreducible

/-!
# Fixed vectors detected by invariant functionals on an orbit closure

Let `G` be a connected affine group of finite type over an algebraically closed field
`k`, acting on a finite-dimensional representation `M`. An orbit closure in the projective space
of `M` is irreducible and proper, so as soon as it avoids a hyperplane it lies in an affine chart
and is a single point. The line through the chosen vector is then stable under `G`.

This file records that statement, and the criterion for a fixed vector that follows from it: if
every line in the closure of the orbit of `[v]` is detected by a functional whose value along the
orbit of `v` is constant, then `G` fixes `v`. A single functional need not detect every limit of
the orbit; the point is that two such functionals are proportional along the orbit, hence on its
closure, so that the one which detects `v` detects all the limits.

No solvability is assumed, in contrast with the Borel fixed-point theorem.

## Main declarations

* `TauCeti.Comodule.map_span_eq_span_of_closure_range_projectiveOrbitMap_subset_basicOpen`: a
  line whose orbit closure avoids a hyperplane is stable.
* `TauCeti.Comodule.basePointsRepresentation_eq_self_of_forall_mem_closure`: a vector is fixed if
  functionals constant along its orbit detect every line in the closure of its projective orbit.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §10.4.
* J. S. Milne, *Algebraic Groups* (2017), Chapter 17, §§a and f.
-/

public section

open CategoryTheory AlgebraicGeometry WithConv

namespace TauCeti.Comodule

universe u

variable {k H M : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [AddCommGroup M] [Module k M] [Comodule k H M] [Module.Finite k M]

/-- **A line whose orbit closure avoids a hyperplane is stable.** Let `G` be a connected affine
group of finite type over an algebraically closed field. If the closure of the orbit of the line
`[m]` lies in the affine chart of a linear form `φ`, every rational point of `G` preserves the
line `k ∙ m`. -/
theorem map_span_eq_span_of_closure_range_projectiveOrbitMap_subset_basicOpen
    (m : M) (hm : Module.IsUnimodular k m) (φ : Module.Dual k M)
    (hφ : closure (Set.range (projectiveOrbitMap (H := H) m hm)) ⊆
      Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k M))
        (SymmetricAlgebra.ι k (Module.Dual k M) φ))
    (g : WithConv (H →ₐ[k] k)) :
    (k ∙ m).map (basePointsRepresentation M g) = k ∙ m := by
  -- The orbit closure is irreducible, and has dimension zero since it is closed in the
  -- projective space and contained in an affine chart. So it is a single point.
  let Z := closure (Set.range (projectiveOrbitMap (H := H) m hm))
  have : IrreducibleSpace (PrimeSpectrum H) :=
    _root_.CommHopfAlgCat.irreducibleSpace_primeSpectrum_of_connectedSpace k
      (_root_.CommHopfAlgCat.of k H)
  have hZ : IsIrreducible Z := (isIrreducible_range_projectiveOrbitMap m hm).closure
  have : IrreducibleSpace Z := Subtype.irreducibleSpace hZ
  have : Nonempty (TopologicalSpace.IrreducibleCloseds Z) :=
    ⟨⟨Set.univ, IrreducibleSpace.isIrreducible_univ Z, isClosed_univ⟩⟩
  have hdim : topologicalKrullDim Z = 0 := le_antisymm
    (TauCeti.SymmetricAlgebra.topologicalKrullDim_le_zero_of_subset_basicOpen
      (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule k (Module.Dual k M) φ) one_pos
      isClosed_closure hφ)
    Order.krullDim_nonneg
  have hsub : Subsingleton Z := topologicalKrullDim_eq_zero_iff_subsingleton.mp hdim
  exact (projectiveOrbitMap_kernelPoint_eq_one_iff m hm g).mp
    (Set.subsingleton_coe Z |>.mp hsub (subset_closure ⟨_, rfl⟩) (subset_closure ⟨_, rfl⟩))

/-- **Fixed vectors from invariant functionals.** Let `G` be a connected affine group of
finite type over an algebraically closed field, and `v` a vector of a finite-dimensional
representation. Suppose that for every line `[w]` in the closure of the orbit of `[v]` there is a
functional which is constant along the orbit of `v` and does not vanish at `w`. Then every
rational point of `G` fixes `v`. -/
theorem basePointsRepresentation_eq_self_of_forall_mem_closure
    (v : M) (hv : Module.IsUnimodular k v)
    (h : ∀ (w : M) (hw : Module.IsUnimodular k w),
      projectiveOrbitMap (H := H) w hw (AlgHom.kernelPoint (Bialgebra.counitAlgHom k H)) ∈
        closure (Set.range (projectiveOrbitMap (H := H) v hv)) →
      ∃ φ : Module.Dual k M,
        (∀ g : WithConv (H →ₐ[k] k), φ (basePointsRepresentation M g v) = φ v) ∧ φ w ≠ 0)
    (g : WithConv (H →ₐ[k] k)) :
    basePointsRepresentation M g v = v := by
  let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k M)
  obtain ⟨φ, hφ, hφv⟩ := h v hv (subset_closure ⟨_, rfl⟩)
  -- The functional `φ` detects every line `[w]` in the closure: if `ψ` detects `[w]`, then
  -- `φ v • ψ - ψ v • φ` vanishes along the orbit of `v`, hence at `w`.
  have hclosure (w : M) (hw : Module.IsUnimodular k w)
      (hmem : projectiveOrbitMap (H := H) w hw
        (AlgHom.kernelPoint (Bialgebra.counitAlgHom k H)) ∈
          closure (Set.range (projectiveOrbitMap (H := H) v hv))) : φ w ≠ 0 := by
    obtain ⟨ψ, hψ, hψw⟩ := h w hw hmem
    have hzero := (projectiveOrbitMap_mem_closure_range_iff v hv w hw).mp hmem 1
      (SymmetricAlgebra.ι k (Module.Dual k M) (φ v • ψ - ψ v • φ))
      (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule k _ _) fun g ↦ by
        simp [hφ g, hψ g, mul_comm]
    intro hφw
    simp [hφw, hφv, hψw] at hzero
  -- So the closure lies in the chart of `φ`, since a closed set without closed points is empty.
  have hsub : closure (Set.range (projectiveOrbitMap (H := H) v hv)) ⊆
      Proj.basicOpen 𝒜 (SymmetricAlgebra.ι k (Module.Dual k M) φ) := by
    rw [← Set.sdiff_eq_empty, ← Set.not_nonempty_iff_eq_empty]
    intro hne
    obtain ⟨x, ⟨hx, hxφ⟩, hxc⟩ := (isClosed_closure.sdiff
      (Proj.basicOpen 𝒜 _).isOpen).exists_closed_singleton hne
    obtain ⟨w, hw, rfl⟩ :=
      (ProjectiveSpectrum.mem_closedPoints_iff_exists_projectiveOrbitMap_eq (H := H) x).mp hxc
    refine hxφ ((Proj.mem_basicOpen 𝒜 _ _).mpr fun hmem ↦ hclosure w hw hx ?_)
    simpa using (mem_projectiveOrbitMap_counit_iff w hw
      (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule k _ φ)).mp hmem
  -- Hence the line `k ∙ v` is stable, and the invariant value `φ v ≠ 0` pins down the scalar.
  have hline := map_span_eq_span_of_closure_range_projectiveOrbitMap_subset_basicOpen v hv φ hsub g
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
    (hline ▸ Submodule.mem_map_of_mem (Submodule.mem_span_singleton_self v) :
      basePointsRepresentation M g v ∈ k ∙ v)
  have hcφ : c * φ v = 1 * φ v := by simpa [← hc] using hφ g
  rw [← hc, mul_right_cancel₀ hφv hcφ, one_smul]

end TauCeti.Comodule
