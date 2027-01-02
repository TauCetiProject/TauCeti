/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.Points
import TauCeti.AlgebraicGeometry.Morphisms.Proper
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra.Basic
import TauCeti.Topology.Closure

/-!
# Vectors fixed because of invariant linear forms

Let an affine group over a field act linearly on a finite-dimensional vector space `M`. Let `S` be
a set of rational points of the group which contains `1`, and let `m : M` be nonzero. Write `Z` for
the closure of the set of the lines `[g m]` with `g ∈ S` in projective space. Suppose that `Z` is
connected, and that a set `F` of linear forms on `M`, each constant on the vectors `g m` with
`g ∈ S`, has no common zero on `Z`. Then every `g ∈ S` fixes `m`.

To see this, choose `f ∈ F` with `f m ≠ 0`. Every form in `F` is a multiple of `f` on `Z`, so `f`
has no zero on `Z`. So `Z` lies in the affine chart `f ≠ 0`, and it is a point because it is closed
and connected. Since `f (g m) = f m`, this gives `g m = m`.

If `S` consists of the rational points of a connected closed subgroup and is topologically dense in
it, then `Z` is connected. Over an algebraically closed field the rational points of a closed
subgroup of finite type are dense by `TauCeti.denseRange_kernelPoint`. The last step of Luna's
proof of a theorem of Chevalley on Borel subgroups can be replaced by this argument. Luna uses that
the orbits of a unipotent group on an affine variety are closed. The group need not be unipotent
here.

## Main declarations

* `TauCeti.Comodule.basePointsRepresentation_eq_self_of_forall_exists_mem_basicOpen`: the points in
  `S` fix `m`.
* `basePointsRepresentation_eq_self_of_mem_quotientPointsSubgroup_of_forall_exists_mem_basicOpen`
  in the namespace `TauCeti.Comodule`: the same for the rational points of a connected closed
  subgroup, if they are topologically dense in it. The subgroup need not be reduced.

## References

* D. Luna, *Retour sur un théorème de Chevalley*, Enseign. Math. (2) 45 (1999), 317–320.
* P. Duarte, [TauCeti#73792](https://github.com/TauCetiProject/TauCeti/pull/73792), for
  replacing the last step of Luna's proof by the comparison of two invariant linear forms.
-/

public section

open AlgebraicGeometry

namespace TauCeti.Comodule

universe u

variable {k H M : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup M] [Module k M] [Comodule k H M] [Module.Finite k M]

/-- **A vector is fixed if enough linear forms are constant on its translates.** Let `S` be a set of
rational points of an affine group over a field which contains `1`. Let `F` be a set of linear forms
on a finite-dimensional representation, each constant on the translates of `m` by the points in `S`.
Let `Z` be the closure of the set of lines through these translates in projective space. If `Z` is
connected and `F` has no common zero on `Z`, then the points in `S` fix `m`. -/
theorem basePointsRepresentation_eq_self_of_forall_exists_mem_basicOpen
    {S : Set (WithConv (H →ₐ[k] k))} (h1 : 1 ∈ S) {F : Set (Module.Dual k M)} (m : M)
    (hm : Module.IsUnimodular k m)
    (hconn : IsPreconnected (closure ((fun g : WithConv (H →ₐ[k] k) ↦
      projectiveOrbitMap (H := H) m hm (AlgHom.kernelPoint g.ofConv)) '' S)))
    (hF : ∀ f ∈ F, ∀ g ∈ S, f (basePointsRepresentation M g m) = f m)
    (hcover : ∀ x ∈ closure ((fun g : WithConv (H →ₐ[k] k) ↦
        projectiveOrbitMap (H := H) m hm (AlgHom.kernelPoint g.ofConv)) '' S),
      ∃ f ∈ F, x ∈ Proj.basicOpen (SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k M))
        (SymmetricAlgebra.ι k (Module.Dual k M) f))
    {g : WithConv (H →ₐ[k] k)} (hg : g ∈ S) :
    basePointsRepresentation M g m = m := by
  let A := SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k M)
  set p := fun g : WithConv (H →ₐ[k] k) ↦
    projectiveOrbitMap (H := H) m hm (AlgHom.kernelPoint g.ofConv)
  have hp (g : WithConv (H →ₐ[k] k)) (f : Module.Dual k M) :
      p g ∈ Proj.basicOpen A (SymmetricAlgebra.ι k _ f) ↔ f (basePointsRepresentation M g m) ≠ 0 :=
    (Proj.mem_basicOpen ..).trans (ι_mem_projectiveOrbitMap_kernelPoint_iff ..).not
  -- A form of `F` which does not vanish at `m`.
  obtain ⟨f, hfF, hf⟩ := hcover _ (subset_closure (Set.mem_image_of_mem p h1))
  rw [hp, hF f hfF 1 h1] at hf
  -- A zero of `f` on the closure would be a common zero of `F`, so it lies in the chart `f ≠ 0`.
  have hZf : closure (p '' S) ⊆ Proj.basicOpen A (SymmetricAlgebra.ι k _ f) := by
    intro x hx
    obtain ⟨f', hf'F, hf'⟩ := hcover x hx
    have hlx : x ∉ Proj.basicOpen A (SymmetricAlgebra.ι k _ (f m • f' - f' m • f)) := by
      refine closure_minimal ?_ (Proj.basicOpen A _).isOpen.isClosed_compl hx
      rintro _ ⟨g, hg, rfl⟩ hgx
      refine (hp g _).mp hgx ?_
      simp [hF f hfF g hg, hF f' hf'F g hg, mul_comm]
    rw [SetLike.mem_coe, Proj.mem_basicOpen]
    rw [Proj.mem_basicOpen] at hf'
    rw [Proj.mem_basicOpen, not_not] at hlx
    -- The linear forms which vanish at `x` are a subspace `W`. By definition `l ∈ W` means that
    -- `ι l` lies in the ideal of `x`.
    let W := (x.asHomogeneousIdeal.toIdeal.restrictScalars k).comap (SymmetricAlgebra.ι k _)
    exact fun hfx ↦ hf' <| (W.smul_mem_iff hf).mp <| (W.sub_mem_iff_left (W.smul_mem _ hfx)).mp hlx
  have hpg : p g = p 1 :=
    (Proj.isAffineOpen_basicOpen A _ (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule k _ f)
      one_pos).subsingleton_of_isPreconnected_of_subset (TauCeti.SymmetricAlgebra.projToSpec k _)
        isClosed_closure hconn hZf (subset_closure (Set.mem_image_of_mem p hg))
        (subset_closure (Set.mem_image_of_mem p h1))
  -- So `g` maps `m` to a multiple `c • m`, and `f` shows that `c = 1`.
  have hspan := (projectiveOrbitMap_kernelPoint_eq_iff_span_eq m hm m hm g 1).mp hpg
  rw [map_one, one_apply_eq_self] at hspan
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hspan ▸ Submodule.mem_span_singleton_self _)
  have hc1 : c = 1 := by simpa [← hc, hf] using hF f hfF g hg
  rw [← hc, hc1, one_smul]

/-- **A closed subgroup fixes a vector if enough linear forms are constant on its translates.** Let
`U` be a connected closed subgroup of an affine group over a field, and let the rational points of
`U` be topologically dense in `U`. Let `F` be a set of linear forms on a finite-dimensional
representation, each constant on the translates of `m` by the rational points of `U`. If `F` has no
common zero on the closure of the set of lines through these translates in projective space, then
the rational points of `U` fix `m`. -/
theorem
    basePointsRepresentation_eq_self_of_mem_quotientPointsSubgroup_of_forall_exists_mem_basicOpen
    (U : HopfIdeal k H)
    (hdense : DenseRange (AlgHom.kernelPoint (k := k)
      (H := CommHopfAlgCat.quotient (_root_.CommHopfAlgCat.of k H) U)))
    [PreconnectedSpace
      (PrimeSpectrum (CommHopfAlgCat.quotient (_root_.CommHopfAlgCat.of k H) U))]
    {F : Set (Module.Dual k M)} (m : M) (hm : Module.IsUnimodular k m)
    (hF : ∀ f ∈ F, ∀ u ∈ CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of k H) U
      (CommAlgCat.of k k), f (basePointsRepresentation (H := H) M u m) = f m)
    (hcover : ∀ x ∈ closure ((fun u : WithConv (H →ₐ[k] k) ↦
        projectiveOrbitMap (H := H) m hm (AlgHom.kernelPoint u.ofConv)) ''
          CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of k H) U
            (CommAlgCat.of k k)),
      ∃ f ∈ F, x ∈ Proj.basicOpen (SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k M))
        (SymmetricAlgebra.ι k (Module.Dual k M) f))
    {u : WithConv (H →ₐ[k] k)}
    (hu : u ∈ CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of k H) U
      (CommAlgCat.of k k)) :
    basePointsRepresentation M u m = m := by
  refine basePointsRepresentation_eq_self_of_forall_exists_mem_basicOpen (one_mem _) m hm ?_ hF
    hcover hu
  let Q := CommHopfAlgCat.quotient (_root_.CommHopfAlgCat.of k H) U
  let q : H →ₐc[k] Q := (CommHopfAlgCat.mkQuotient (_root_.CommHopfAlgCat.of k H) U).hom
  have hrange := CommHopfAlgCat.range_mapDomain_mkQuotient (_root_.CommHopfAlgCat.of k H) U (A := k)
  -- The orbit map on `U`. As rational points are dense in `U`, they give the closure of its range.
  -- The underlying space of `Spec H` is by definition the prime spectrum of `H`.
  let ψ := projectiveOrbitMap (H := H) m hm ∘ PrimeSpectrum.comap ((q : H →ₐ[k] Q) : H →+* Q)
  have hψ : Continuous ψ :=
    (projectiveOrbitMap (H := H) m hm).continuous.comp (PrimeSpectrum.continuous_comap _)
  have hpt (v : WithConv (Q →ₐ[k] k)) : ψ (AlgHom.kernelPoint v.ofConv) =
      projectiveOrbitMap (H := H) m hm (AlgHom.kernelPoint (BialgHom.mapDomain q v).ofConv) := by
    rw [BialgHom.mapDomain_apply]
    -- The left side is by definition the orbit map at the preimage under `q` of the kernel point.
    exact congrArg (projectiveOrbitMap (H := H) m hm) (AlgHom.comap_kernelPoint ..)
  have himage : (fun u : WithConv (H →ₐ[k] k) ↦
      projectiveOrbitMap (H := H) m hm (AlgHom.kernelPoint u.ofConv)) ''
        CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of k H) U (CommAlgCat.of k k) =
      ψ '' Set.range (AlgHom.kernelPoint (k := k) (H := Q)) := by
    apply subset_antisymm
    · rintro _ ⟨u, hu, rfl⟩
      obtain ⟨v, rfl⟩ := hrange.superset hu
      exact ⟨_, ⟨v.ofConv, rfl⟩, hpt v⟩
    · rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
      exact ⟨_, hrange.subset ⟨WithConv.toConv v, rfl⟩, (hpt _).symm⟩
  -- By definition `DenseRange f` says that the range of `f` is dense.
  have hclosure : closure (ψ '' Set.range (AlgHom.kernelPoint (k := k) (H := Q))) =
      closure (Set.range ψ) :=
    hψ.closure_image_of_dense hdense
  rw [himage, hclosure]
  exact (isPreconnected_range hψ).closure

end TauCeti.Comodule
