/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.CyclicSubgroup.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Hom.Kernel
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.CyclicSubgroup.Field.Points
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.ExactOrder.Multiplicity

/-!
# Isogenies with cyclic kernel over an algebraically closed field

Let `f : E ⟶ E'` be an isogeny of elliptic curves over an algebraically closed field `K`. The kernel
of `f` is a cyclic subgroup of order `N`, in the sense of `EllipticCurveGeom.IsCyclicSubgroup`, if
and only if `f` has degree `N` and the group of rational points of its kernel is cyclic
(`EllipticCurveGeom.isCyclicSubgroup_kernelIdeal_iff_of_isAlgClosed`). If the rational points of
the kernel are the multiples of `P`, then the kernel is the divisor `[P] + [2P] + ⋯ + [NP]`, since
they all have the same multiplicity
(`EllipticCurveGeom.eq_multiplesDivisor_of_forall_mem_zpowers`). The characteristic of `K` may
divide `N`: for instance, the kernel of an iterated Frobenius is the zero section with multiplicity,
a cyclic subgroup with trivial group of rational points.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, §1.4 and §3.4.
* J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., GTM 106, Springer, 2009, III.4.
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj

universe u

namespace TauCeti.AlgebraicGeometry.EllipticCurveGeom

variable {K : Type u} [Field K] {E E' : EllipticCurveGeom (Spec (.of K))} {N : ℕ}

/-- **Isogenies with cyclic kernel over an algebraically closed field.** The kernel of a finite
flat homomorphism `f`, for instance of an isogeny, is a cyclic subgroup of order `N` if and only if
`f` has degree `N` and the rational points of its kernel form a cyclic group. The characteristic of
`K` may divide `N`. -/
theorem isCyclicSubgroup_kernelIdeal_iff_of_isAlgClosed [IsAlgClosed K]
    (f : E.toCommGrp ⟶ E'.toCommGrp) [IsFinite f.hom.hom.hom.left] [Flat f.hom.hom.hom.left] :
    E.IsCyclicSubgroup (kernelIdeal f) N ↔ (∀ s, GroupScheme.degree f.hom s = N) ∧
      IsCyclic (IsMonHom.monoidHom f.hom.hom.hom (𝟙_ (Over (Spec (.of K))))).ker := by
  have hker (x : 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk E.structureMap) :
      kernelIdeal f ≤ x.left.ker ↔
        x ∈ (IsMonHom.monoidHom f.hom.hom.hom (𝟙_ (Over (Spec (.of K))))).ker := by
    rw [kernelIdeal_le_ker_left_iff, MonoidHom.mem_ker, IsMonHom.monoidHom_apply]
  constructor
  · intro h
    refine ⟨fun s ↦ by rw [← finrank_subschemeι_kernelIdeal, h.finrank_eq], ?_⟩
    obtain ⟨P, -, hI⟩ := h.exists_generator_of_isAlgClosed
    refine ⟨⟨P, (hker P).mp ?_⟩, fun ⟨x, hx⟩ ↦ ?_⟩
    · rw [hI]
      simpa using multiplesDivisor_le_ker (P := P) h.pos
    · obtain ⟨a, -, rfl⟩ := exists_eq_pow_of_mem_support_multiplesDivisor x
        (IsLocalRing.closedPoint K) (hI ▸ Scheme.IdealSheafData.support_antitone ((hker x).mpr hx)
          (x.left.range_subset_ker_support ⟨_, rfl⟩))
      exact ⟨(a + 1 : ℕ), Subtype.ext (zpow_natCast P (a + 1))⟩
  · rintro ⟨hdeg, hcyc⟩
    obtain ⟨⟨P, hP⟩, hgen⟩ := hcyc.exists_generator
    have hI := eq_multiplesDivisor_of_forall_mem_zpowers (exists_grpObj_isMonHom_kernelIdeal f)
      (fun s ↦ (finrank_subschemeι_kernelIdeal f s).trans (hdeg s)) ((hker P).mpr hP)
      fun x hx ↦ by
        obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (hgen ⟨x, (hker x).mp hx⟩)
        exact Subgroup.mem_zpowers_iff.mpr ⟨n, congrArg Subtype.val hn⟩
    have hPN : E.IsOfExactOrder P N :=
      (isOfExactOrder_iff_of_multiplesDivisor_eq hI.symm).mpr (exists_grpObj_isMonHom_kernelIdeal f)
    rw [hI]
    exact hPN.isCyclicSubgroup_multiplesDivisor

end TauCeti.AlgebraicGeometry.EllipticCurveGeom
