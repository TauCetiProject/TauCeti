/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.FixedPoint.Existence
public import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.Naturality
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Conjugation
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Separation

/-!
# Solvable subgroups and closed projective orbits

All groups are affine and of finite type over an algebraically closed field. A reduced connected
solvable group mapping to another group fixes a rational point of
every closed projective orbit of the latter. The ambient group need not be connected or
reduced. Restriction of the representation makes the orbit an invariant closed subset for
the solvable group, so the projective Borel fixed-point theorem applies. The same argument gives a
fixed rational point in every nonempty closed subset of projective space which lies in an orbit and
is preserved by the solvable group, whether or not the orbit is closed
(`BialgHom.exists_projectiveOrbitMap_kernelPoint_mem_fixed_of_isClosed_of_isSolvable`).

Consequently a reduced connected solvable closed subgroup is contained in a conjugate of every
closed subgroup which contains the rational points of the stabilizer of such an orbit's base point.
The conjugate can be chosen such that the fixed point lies in a given nonempty stable closed subset
of projective space contained in an orbit
(`HopfIdeal.exists_projectiveOrbitMap_kernelPoint_mem_and_conjugate_le`). The conclusion is an
inclusion of closed subgroup schemes: reducedness of the solvable subgroup upgrades rational-point
containment to an inclusion of defining Hopf ideals. This is the fixed-point step in conjugacy of
Borel subgroups with projective homogeneous space.

The proof uses `Comodule.exists_fixed_mem_of_isClosed_of_isSolvable`, the rational-point
description of projective orbits, and `HopfIdeal.le_of_quotientPointsSubgroup_le`.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §§10--11.
* J. S. Milne, *Algebraic Groups* (2017), Theorems 17.5--17.6.
-/

public section

open CategoryTheory AlgebraicGeometry WithConv TopologicalSpace

open TauCeti TauCeti.Comodule

namespace BialgHom

universe u

variable {k H K M : Type u} [Field k] [IsAlgClosed k]
  [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [CommRing K] [HopfAlgebra k K] [Algebra.FiniteType k K]
  [IsReduced K] [ConnectedSpace (PrimeSpectrum K)]
  [Group.IsSolvable (WithConv (K →ₐ[k] k))]
  [AddCommGroup M] [Module k M] [Comodule k H M] [Module.Finite k M]

/-- **Borel's fixed point theorem in a closed part of an orbit.** Let `G` be an affine group of
finite type over an algebraically closed field. Let a reduced connected solvable affine group of
finite type act through a morphism `f` to `G`, and let `Z` be a nonempty subset of the orbit of the
line through `m` under `G`. Suppose that `Z` is closed in projective space and stable under the
solvable group. Then the solvable group fixes the line through a translate `g m` which belongs to
`Z`. If the whole orbit is closed, then it is a possible choice of `Z`, so the solvable group fixes
a rational point of the orbit. -/
theorem exists_projectiveOrbitMap_kernelPoint_mem_fixed_of_isClosed_of_isSolvable
    (f : H →ₐc[k] K) (m : M) (hm : Module.IsUnimodular k m)
    {Z : Set (Proj (SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k M)))}
    (hZ : IsClosed Z) (hne : Z.Nonempty)
    (hZm : Z ⊆ Set.range (projectiveOrbitMap (H := H) m hm))
    (hinvariant : ∀ h : WithConv (K →ₐ[k] k),
      Set.MapsTo (projectivePointTranslation (M := M) (BialgHom.mapDomain f h)).hom Z Z) :
    ∃ g : WithConv (H →ₐ[k] k),
      projectiveOrbitMap (H := H) m hm (AlgHom.kernelPoint g.ofConv) ∈ Z ∧
      ∀ h : WithConv (K →ₐ[k] k),
        (projectivePointTranslation (M := M) (BialgHom.mapDomain f h)).hom
            (projectiveOrbitMap (H := H) m hm (AlgHom.kernelPoint g.ofConv)) =
          projectiveOrbitMap (H := H) m hm (AlgHom.kernelPoint g.ofConv) := by
  let : Comodule k K M := Corestrict f.toCoalgHom
  obtain ⟨x, hx, hxc, hfixed⟩ := exists_fixed_mem_of_isClosed_of_isSolvable (H := K) hZ hne
    fun h ↦ by simpa only [BialgHom.projectivePointTranslation_corestrict] using hinvariant h
  have hx' : x ∈ Set.range (fun g : WithConv (H →ₐ[k] k) ↦
      projectiveOrbitMap (H := H) m hm (AlgHom.kernelPoint g.ofConv)) := by
    rw [range_projectiveOrbitMap_kernelPoint_eq_range_inter_closedPoints]
    exact ⟨hZm hx, hxc⟩
  obtain ⟨g, rfl⟩ := hx'
  exact ⟨g, hx, fun h ↦ by
    simpa only [BialgHom.projectivePointTranslation_corestrict] using hfixed h⟩

end BialgHom

namespace TauCeti.HopfIdeal

universe u

variable {k : Type u} [Field k] [IsAlgClosed k]
  {H : FiniteTypeCommHopfAlgCat.{u, u} k}
  {M : Type u} [AddCommGroup M] [Module k M] [Comodule k H M] [Module.Finite k M]

/-- Let `I` define a reduced connected solvable closed subgroup of an affine group of finite type
over an algebraically closed field, and let `Z` be a nonempty subset of the orbit of the line
through `m`. Suppose that `Z` is closed in projective space and stable under this subgroup. Let `D`
define a closed subgroup which contains all rational points that fix this line, for example its
stabilizer. Then the subgroup of `I` is contained scheme-theoretically in the conjugate by `g` of
the subgroup of `D`, for some `g` such that the line through `g m` belongs to `Z`. The subgroup of
`D` need not be smooth. -/
theorem exists_projectiveOrbitMap_kernelPoint_mem_and_conjugate_le
    (D I : HopfIdeal k H) [IsReduced (FiniteTypeCommHopfAlgCat.quotient H I)]
    [ConnectedSpace (PrimeSpectrum (FiniteTypeCommHopfAlgCat.quotient H I))]
    [Group.IsSolvable (WithConv ((FiniteTypeCommHopfAlgCat.quotient H I) →ₐ[k] k))]
    (m : M) (hm : Module.IsUnimodular k m)
    {Z : Set (Proj (SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k M)))}
    (hZ : IsClosed Z) (hne : Z.Nonempty)
    (hZm : Z ⊆ Set.range (Comodule.projectiveOrbitMap (H := H) m hm))
    (hinvariant : ∀ a ∈ CommHopfAlgCat.quotientPointsSubgroup H.obj I (CommAlgCat.of k k),
      Set.MapsTo (Comodule.projectivePointTranslation (M := M) a).hom Z Z)
    (hstab : ∀ a : WithConv (H →ₐ[k] k),
      Comodule.projectiveOrbitMap (H := H) m hm (AlgHom.kernelPoint a.ofConv) =
          Comodule.projectiveOrbitMap (H := H) m hm
            (AlgHom.kernelPoint (Bialgebra.counitAlgHom k H)) →
        a ∈ CommHopfAlgCat.quotientPointsSubgroup H.obj D (CommAlgCat.of k k)) :
    ∃ g : WithConv (H →ₐ[k] k),
      Comodule.projectiveOrbitMap (H := H) m hm (AlgHom.kernelPoint g.ofConv) ∈ Z ∧
        D.conjugate g ≤ I := by
  let q := (CommHopfAlgCat.mkQuotient H.obj I).hom
  have hrange := CommHopfAlgCat.range_mapDomain_mkQuotient H.obj I (A := k)
  obtain ⟨g, hgZ, hg⟩ :=
    q.exists_projectiveOrbitMap_kernelPoint_mem_fixed_of_isClosed_of_isSolvable m hm hZ hne hZm
      fun h ↦ hinvariant _ (hrange.subset ⟨h, rfl⟩)
  refine ⟨g, hgZ, le_of_quotientPointsSubgroup_le (K := k) ?_⟩
  intro a ha
  obtain ⟨h, hh : BialgHom.mapDomain q h = a⟩ := hrange.superset ha
  have hfix := hg h
  rw [hh, Comodule.projectivePointTranslation_projectiveOrbitMap_kernelPoint] at hfix
  have hconj := congrArg (fun x ↦ (Comodule.projectivePointTranslation (M := M) g⁻¹).hom x) hfix
  simp only [Comodule.projectivePointTranslation_projectiveOrbitMap_kernelPoint,
    ← mul_assoc, inv_mul_cancel] at hconj
  refine (CommHopfAlgCat.extendPoint_inv_mul_mul_mem_quotientPointsSubgroup_iff_mem_conjugate
    D g (CommAlgCat.of k k) a).mp ?_
  rw [HopfAlgebra.extendPoint_self]
  apply hstab
  simpa only [mul_assoc, AlgHom.convOne_def, Algebra.ofId_self, AlgHom.id_comp] using hconj

/-- Let `D` define a closed subgroup of an affine group of finite type over an algebraically closed
field which contains all rational points that fix the line through `m`, for example the stabilizer
of this line. If the orbit of the line is closed, then every reduced connected solvable closed
subgroup is contained scheme-theoretically in a conjugate of the subgroup of `D`, which need not be
smooth. -/
theorem exists_conjugate_le_of_isClosed_projectiveOrbit
    (D I : HopfIdeal k H) [IsReduced (FiniteTypeCommHopfAlgCat.quotient H I)]
    [ConnectedSpace (PrimeSpectrum (FiniteTypeCommHopfAlgCat.quotient H I))]
    [Group.IsSolvable (WithConv ((FiniteTypeCommHopfAlgCat.quotient H I) →ₐ[k] k))]
    (m : M) (hm : Module.IsUnimodular k m)
    (hclosed : IsClosed (Set.range (Comodule.projectiveOrbitMap (H := H) m hm)))
    (hstab : ∀ a : WithConv (H →ₐ[k] k),
      Comodule.projectiveOrbitMap (H := H) m hm (AlgHom.kernelPoint a.ofConv) =
          Comodule.projectiveOrbitMap (H := H) m hm
            (AlgHom.kernelPoint (Bialgebra.counitAlgHom k H)) →
        a ∈ CommHopfAlgCat.quotientPointsSubgroup H.obj D (CommAlgCat.of k k)) :
    ∃ g : WithConv (H →ₐ[k] k), D.conjugate g ≤ I := by
  obtain ⟨g, -, hg⟩ := exists_projectiveOrbitMap_kernelPoint_mem_and_conjugate_le D I m hm hclosed
    ⟨_, Set.mem_range_self (AlgHom.kernelPoint (Bialgebra.counitAlgHom k H))⟩ subset_rfl
    (fun a _ ↦ Set.mapsTo_iff_image_subset.mpr
      (Comodule.image_projectivePointTranslation_range_projectiveOrbitMap a m hm).le) hstab
  exact ⟨g, hg⟩

end TauCeti.HopfIdeal
