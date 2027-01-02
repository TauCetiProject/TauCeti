/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugacy.Containment
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.IdentityComponent
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Tangent
public import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.Scheme
public import TauCeti.Algebra.AlgebraicGroup.Representation.Stabilizer
public import Mathlib.RingTheory.KrullDimension.Basic
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Dimension
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Smooth.Dimension
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.Solvability
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.StabilizerDimension
import TauCeti.Algebra.AlgebraicGroup.Smooth.PerfectField
import TauCeti.Algebra.AlgebraicGroup.Tangent.Regularity
import TauCeti.RingTheory.KrullDimension.Quotient

/-!
# The dimension bound for solvable closed subgroups

Over an algebraically closed field, a closed subgroup whose rational points form a solvable
group has dimension at most that of any prescribed Borel subgroup. Neither the ambient group
nor the solvable subgroup needs to be reduced or connected.

Reduction preserves Krull dimension. The reduced subgroup is smooth, and its identity
component has the same dimension and is a Borel candidate. Borel containment conjugates this
candidate into the prescribed Borel, and conjugation preserves dimension through its quotient
Hopf-algebra isomorphism.

Combined with the dimension formula for projective orbits, the bound gives a closedness criterion
for orbits: if every line of a closed set `Z` of projective space has a stabilizer with solvable
rational points, then the orbit in `Z` of a line whose stabilizer contains a Borel subgroup has
minimal dimension among the orbits in `Z`, so it is closed and its orbit scheme is proper.
Applied with `Z` the whole projective space, the criterion shows that for a group `G` with solvable
rational points the quotient by a closed subgroup containing a Borel subgroup is proper. This is
the solvable base case of the completeness of `G/B`
(`TauCeti.HopfIdeal.IsBorelOverAlgClosed.isProper_hom`).

## Main declarations

* `TauCeti.HopfIdeal.IsBorelOverAlgClosed.ringKrullDim_quotient_le`: the dimension bound for
  arbitrary closed subgroups with solvable rational points.
* `TauCeti.HopfIdeal.IsBorelOverAlgClosed.finrank_lieSubalgebra_eq`: the Lie algebras of any two
  Borel subgroups have the same dimension.
* `TauCeti.HopfIdeal.IsBorelOverAlgClosed.isBorelOverAlgClosed_iff_ringKrullDim_eq`: a Borel
  candidate is a Borel subgroup exactly when it has the dimension of one.
* `TauCeti.HopfIdeal.IsBorelOverAlgClosed.isProper_projectiveOrbitToSpec_of_forall_mem_isSolvable`:
  an orbit whose stabilizer contains a Borel subgroup, inside a closed set of lines with solvable
  stabilizers, is proper.

## References

* J. E. Humphreys, *Linear Algebraic Groups*, §21.3.
* J. S. Milne, *Algebraic Groups* (2017), §17.a and Theorem 17.9.
-/

public section

open AlgebraicGeometry

namespace TauCeti.HopfIdeal

universe u

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {H : FiniteTypeCommHopfAlgCat.{u, u} k}

/-- Every closed subgroup with solvable rational points has dimension at most that of a
Borel subgroup. The closed subgroup may be nonreduced and disconnected. -/
theorem IsBorelOverAlgClosed.ringKrullDim_quotient_le {B : HopfIdeal k H}
    (hB : IsBorelOverAlgClosed k H B) (D : HopfIdeal k H)
    [Group.IsSolvable (WithConv ((H ⧸ D.toIdeal) →ₐ[k] k))] :
    ringKrullDim (H ⧸ D.toIdeal) ≤ ringKrullDim (H ⧸ B.toIdeal) := by
  let Q := FiniteTypeCommHopfAlgCat.quotient H D
  have hQ : geometricallySolvablePointsCommHopfAlgProperty k Q.obj :=
    geometricallySolvablePointsCommHopfAlgProperty_of_isAlgClosed Q.obj
  let R := reduction k Q
  let _ : Algebra.Smooth k (Q ⧸ R.toIdeal) :=
    (smoothCommHopfAlgProperty_iff _).mp
      (smoothCommHopfAlgProperty_of_perfectField_of_isReduced k
        (FiniteTypeCommHopfAlgCat.quotient Q R).obj)
  let _ := R.smooth_identityComponent
  have hC : IsBorelCandidate k Q R.identityComponent :=
    IsBorelCandidate.mk ((smoothCommHopfAlgProperty_iff _).mpr inferInstance)
      R.geometricallyConnected_identityComponent
      (geometricallySolvablePointsCommHopfAlgProperty_quotient k Q.obj
        R.identityComponent hQ)
  let f := FiniteTypeCommHopfAlgCat.mkQuotient H D
  have hf : Function.Surjective (FiniteTypeCommHopfAlgCat.toBialgHom f) :=
    CommHopfAlgCat.mkQuotient_surjective H.obj D
  let P := R.identityComponent.comapOfSurjective
    (FiniteTypeCommHopfAlgCat.toBialgHom f) hf
  have hP : IsBorelCandidate k H P :=
    (isBorelCandidate_comapOfSurjective_iff f hf R.identityComponent).mpr hC
  have hdim : ringKrullDim (H ⧸ P.toIdeal) = ringKrullDim (H ⧸ D.toIdeal) := by
    let e := CommHopfAlgCat.ofIso (f.hom.quotientIsoOfSurjective hf R.identityComponent)
    calc
      ringKrullDim (H ⧸ P.toIdeal) = ringKrullDim (Q ⧸ R.identityComponent.toIdeal) :=
        ringKrullDim_eq_of_ringEquiv e.toAlgEquiv.toRingEquiv
      _ = ringKrullDim (Q ⧸ R.toIdeal) :=
        R.ringKrullDim_quotient_identityComponent_of_smooth
      _ = ringKrullDim Q := by rw [reduction_toIdeal, ringKrullDim_quotient_nilradical]
  obtain ⟨g, hg⟩ := hB.exists_le_conjugate_of_isBorelCandidate hP
  calc
    ringKrullDim (H ⧸ D.toIdeal) = ringKrullDim (H ⧸ P.toIdeal) := hdim.symm
    _ = ringKrullDim (H ⧸ (P.conjugate g).toIdeal) :=
      (ringKrullDim_eq_of_ringEquiv
        (P.quotientConjugationEquiv _ g rfl).toAlgEquiv.toRingEquiv).symm
    _ ≤ ringKrullDim (H ⧸ B.toIdeal) :=
      ringKrullDim_le_of_surjective
        (CommHopfAlgCat.quotientMapOfLe H.obj hg).hom.toAlgHom.toRingHom
        (CommHopfAlgCat.quotientMapOfLe_surjective H.obj hg)

omit [IsAlgClosed k] in
/-- The Lie algebras of any two Borel subgroups have the same dimension. -/
theorem IsBorelOverAlgClosed.finrank_lieSubalgebra_eq {B C : HopfIdeal k H}
    (hB : IsBorelOverAlgClosed k H B) (hC : IsBorelOverAlgClosed k H C) :
    Module.finrank k (B.lieSubalgebra (B := k)) = Module.finrank k (C.lieSubalgebra (B := k)) := by
  obtain ⟨_, hB'⟩ := (isBorelOverAlgClosed_iff ..).mp hB
  have hC' := ((isBorelOverAlgClosed_iff ..).mp hC).2
  have := hB'.1.geometricallySolvable.isSolvable
  have := hC'.1.geometricallySolvable.isSolvable
  have : Algebra.Smooth k (H ⧸ B.toIdeal) := (smoothCommHopfAlgProperty_iff _).mp hB'.1.smooth
  have : Algebra.Smooth k (H ⧸ C.toIdeal) := (smoothCommHopfAlgProperty_iff _).mp hC'.1.smooth
  have h := (hC.ringKrullDim_quotient_le B).antisymm (hB.ringKrullDim_quotient_le C)
  rw [ringKrullDim_quotient_eq_finrank_lieSubalgebra_of_smooth,
    ringKrullDim_quotient_eq_finrank_lieSubalgebra_of_smooth] at h
  exact_mod_cast h

omit [IsAlgClosed k] in
/-- **Borel subgroups are the Borel candidates of maximal dimension.** Over an algebraically closed
field, a smooth connected solvable closed subgroup is a Borel subgroup exactly when it has the
dimension of a given Borel subgroup. -/
theorem IsBorelOverAlgClosed.isBorelOverAlgClosed_iff_ringKrullDim_eq {B I : HopfIdeal k H}
    (hB : IsBorelOverAlgClosed k H B) (hI : IsBorelCandidate k H I) :
    IsBorelOverAlgClosed k H I ↔ ringKrullDim (H ⧸ I.toIdeal) = ringKrullDim (H ⧸ B.toIdeal) := by
  have := ((isBorelOverAlgClosed_iff _ _ _).mp hB).1
  have hsolv {J : HopfIdeal k H} (hJ : IsBorelCandidate k H J) :
      Group.IsSolvable (WithConv ((H ⧸ J.toIdeal) →ₐ[k] k)) := hJ.geometricallySolvable.isSolvable
  have hBcand := ((isBorelOverAlgClosed_iff _ _ _).mp hB).2.1
  have := hsolv hI
  have := hsolv hBcand
  refine ⟨fun hI' ↦ (hB.ringKrullDim_quotient_le I).antisymm (hI'.ringKrullDim_quotient_le B),
    fun hdim ↦ ?_⟩
  refine (isBorelOverAlgClosed_iff _ _ _).mpr ⟨inferInstance,
    minimal_of_finrank_quotientLie_maximal (IsBorelCandidate k H) (fun hJ ↦ hJ.smooth)
      (fun hJ ↦ hJ.geometricallyConnected.connectedSpace) hI fun J hJ _ ↦ ?_⟩
  -- For smooth groups the dimension of the Lie algebra is the dimension of the group.
  have := hsolv hJ
  have : Algebra.Smooth k (H ⧸ I.toIdeal) := (smoothCommHopfAlgProperty_iff _).mp hI.smooth
  have : Algebra.Smooth k (H ⧸ J.toIdeal) := (smoothCommHopfAlgProperty_iff _).mp hJ.smooth
  have hle := (hB.ringKrullDim_quotient_le J).trans hdim.ge
  rw [← HopfAlgebra.smooth_iff_finrank_lie_eq_ringKrullDim.mp ‹Algebra.Smooth k (H ⧸ I.toIdeal)›,
    ← HopfAlgebra.smooth_iff_finrank_lie_eq_ringKrullDim.mp ‹Algebra.Smooth k (H ⧸ J.toIdeal)›]
    at hle
  exact_mod_cast hle

/-- **An orbit with a Borel subgroup in its stabilizer is proper.** Let `B` be a Borel subgroup of
a reduced affine group of finite type over an algebraically closed field, and let `D` cut out the
stabilizer of a line `[m]`, with `D ≤ B` as Hopf ideals: the Borel subgroup cut out by `B` lies in
the stabilizer, so `B` fixes `[m]`. If the orbit of `[m]` lies in a closed subset `Z` of
projective space every line of which has a stabilizer with solvable rational points, then the
orbit scheme of `[m]` is proper over the base field. -/
theorem IsBorelOverAlgClosed.isProper_projectiveOrbitToSpec_of_forall_mem_isSolvable
    [IsReduced H] {M : Type u} [AddCommGroup M] [Module k M] [Comodule k H M] [Module.Finite k M]
    {B : HopfIdeal k H} (hB : IsBorelOverAlgClosed k H B)
    (m : M) (hm : Module.IsUnimodular k m) (D : HopfIdeal k H) (hDB : D ≤ B)
    (hstab : ∀ a : WithConv (H →ₐ[k] k),
      a ∈ CommHopfAlgCat.quotientPointsSubgroup H.obj D (CommAlgCat.of k k) ↔
        Comodule.projectiveOrbitMap (H := H) m hm (AlgHom.kernelPoint a.ofConv) =
          Comodule.projectiveOrbitMap (H := H) m hm
            (AlgHom.kernelPoint (Bialgebra.counitAlgHom k H)))
    {Z : Set (Proj (SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k M)))}
    (hZ : IsClosed Z) (hmZ : Set.range (Comodule.projectiveOrbitMap (H := H) m hm) ⊆ Z)
    (hsolv : ∀ (m' : M) (hm' : Module.IsUnimodular k m'),
      Comodule.projectiveOrbitMap (H := H) m' hm'
          (AlgHom.kernelPoint (Bialgebra.counitAlgHom k H)) ∈ Z →
        Group.IsSolvable
          (WithConv ((H ⧸ ((k ∙ m').stabilizerHopfIdeal H).toIdeal) →ₐ[k] k))) :
    IsProper (Comodule.projectiveOrbitToSpec (H := H) m hm) := by
  rw [Comodule.isProper_projectiveOrbitToSpec_iff_isClosed]
  refine Comodule.isClosed_range_projectiveOrbitMap_of_forall_mem_ringKrullDim_le m hm D hstab hZ
    hmZ fun m' hm' hm'Z ↦
      ⟨_, Comodule.mem_quotientPointsSubgroup_stabilizerHopfIdeal_span_iff m' hm', ?_⟩
  have := hsolv m' hm' hm'Z
  exact (hB.ringKrullDim_quotient_le _).trans (ringKrullDim_le_of_surjective
    (CommHopfAlgCat.quotientMapOfLe H.obj hDB).hom.toAlgHom.toRingHom
    (CommHopfAlgCat.quotientMapOfLe_surjective H.obj hDB))

end TauCeti.HopfIdeal
