/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Borel.CompleteQuotient
public import TauCeti.Algebra.AlgebraicGroup.Parabolic.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.Quotient
import TauCeti.Algebra.AlgebraicGroup.Borel.Existence
import TauCeti.Algebra.AlgebraicGroup.Borel.ProjectiveOrbit
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.Functoriality
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.ProperDescent
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.SolvableSubgroup
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero

/-!
# Proper homogeneous quotients and parabolic subgroups

Let `G` be a reduced affine group of finite type over an algebraically closed field `k` and let
`H` be a closed subgroup. The homogeneous quotient `G/H` is represented by a projective orbit
scheme, locally closed in the projective space of a finite-dimensional representation
(`HopfIdeal.exists_fppfHomogeneousQuotient_iso_projectiveOrbitPoints`). If that scheme is proper
over `k`, then `H` contains a conjugate of every Borel subgroup of `G`; when `H` is moreover
smooth, it is parabolic. In characteristic zero every closed subgroup is smooth by Cartier's
theorem, so properness of `G/H` alone makes `H` parabolic.

The proof follows Borel's argument. Properness, which does not depend on the chosen
representing orbit, transfers to an orbit of Chevalley's coset criterion, whose line has
stabilizer exactly `H` on rational points. A proper orbit scheme is closed in projective space,
so the Borel fixed-point theorem gives every connected solvable subgroup a fixed point on the
orbit, that is, a conjugate of it lies in the stabilizer `H`.

Conversely, if `H` contains a Borel subgroup `B`, then `G/B` is proper by
`IsBorelOverAlgClosed.isProper_hom`. The quotient morphism `G/B ⟶ G/H` is surjective, so
properness descends to `G/H` by `Comodule.isProper_projectiveOrbitToSpec_of_le`.
Thus `G/H` is proper exactly when `H` contains a Borel subgroup, and for smooth `H` this
is equivalent to parabolicity.

## Main declarations

* `TauCeti.HopfIdeal.exists_conjugate_le_of_isProper_projectiveOrbitToSpec`: if a projective
  orbit representing `G/H` is proper, every Borel candidate lies in a conjugate of `H`.
* `TauCeti.HopfIdeal.exists_le_isBorelOverAlgClosed_of_isProper_projectiveOrbitToSpec`: if a
  projective orbit representing `G/H` is proper, `H` contains a Borel subgroup.
* `TauCeti.HopfIdeal.isParabolicOverAlgClosed_of_isProper_projectiveOrbitToSpec`: a smooth
  closed subgroup with proper homogeneous quotient is parabolic.
* `TauCeti.HopfIdeal.isParabolicOverAlgClosed_of_isProper_projectiveOrbitToSpec_of_charZero`:
  in characteristic zero, a closed subgroup with proper homogeneous quotient is parabolic.
* `TauCeti.HopfIdeal.IsBorelOverAlgClosed.isProper_projectiveOrbitToSpec_of_le`: a closed
  subgroup containing a Borel has proper homogeneous quotient.
* `TauCeti.HopfIdeal.isProper_projectiveOrbitToSpec_iff_exists_le_isBorelOverAlgClosed`:
  properness is equivalent to containing a Borel subgroup.
* `TauCeti.HopfIdeal.isProper_projectiveOrbitToSpec_iff_isParabolicOverAlgClosed`: for a smooth
  subgroup, properness is equivalent to parabolicity.
* `TauCeti.HopfIdeal.isProper_overHom_iff_exists_le_isBorelOverAlgClosed`,
  `TauCeti.HopfIdeal.isProper_overHom_iff_isParabolicOverAlgClosed`: the same two equivalences
  for any scheme representing `G/H`.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), Corollary 11.2.
* J. S. Milne, *Algebraic Groups* (2017), Theorem 17.16.
* J. E. Humphreys, *Linear Algebraic Groups*, GTM 21, §21.3.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.HopfIdeal

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {G : FiniteTypeCommHopfAlgCat.{u, u} k}
  {M : Type u} [AddCommGroup M] [Module k M] [Comodule k G M] [Module.Finite k M]

/-- **If `G/N` is proper, `N` contains a conjugate of every Borel subgroup.** Let `I`
define a closed subgroup `N` of a reduced affine group `G` of finite type over an algebraically
closed field. If some projective orbit scheme representing `G/N` is proper over the base field,
then every Borel candidate, in particular every Borel subgroup, lies in a conjugate of `N`. -/
theorem exists_conjugate_le_of_isProper_projectiveOrbitToSpec [IsReduced G]
    (I : HopfIdeal k G) {J : HopfIdeal k G} (hJ : IsBorelCandidate k G J)
    {m : M} {hm : Module.IsUnimodular k m}
    (e : CommHopfAlgCat.fppfHomogeneousQuotient G.obj I ≅
      Comodule.projectiveOrbitPointsSheaf (H := G.obj) m hm)
    [IsProper (Comodule.projectiveOrbitToSpec (H := G) m hm)] :
    ∃ g : WithConv (G →ₐ[k] k), I.conjugate g ≤ J := by
  -- Chevalley's coset criterion supplies an orbit whose line has stabilizer `N` on rational
  -- points.
  obtain ⟨V, _, _, _, _, m', hm', ⟨e'⟩, hstab⟩ :=
    I.exists_fppfHomogeneousQuotient_iso_projectiveOrbitPoints_and_mem_iff
  -- Properness does not depend on the orbit representing `G/N`, and makes that orbit closed.
  have : IsProper (Comodule.projectiveOrbitToSpec (H := G) m' hm') :=
    (Comodule.isProper_projectiveOrbitToSpec_iff_of_fppfHomogeneousQuotient_iso I e e').mp ‹_›
  have hclosed := Comodule.isClosed_range_projectiveOrbitMap_of_isProper (H := G) m' hm'
  exact hJ.exists_conjugate_le fun K _ _ _ ↦
    exists_conjugate_le_of_isClosed_projectiveOrbit I K m' hm' hclosed fun a ↦
      (hstab a).mpr

/-- **If `G/N` is proper, `N` contains a Borel subgroup.** Let `I` define a closed subgroup `N`
of a reduced affine group `G` of finite type over an algebraically closed field. If some projective
orbit scheme representing `G/N` is proper over the base field, then `N` contains a Borel
subgroup. -/
theorem exists_le_isBorelOverAlgClosed_of_isProper_projectiveOrbitToSpec [IsReduced G]
    (I : HopfIdeal k G) {m : M} {hm : Module.IsUnimodular k m}
    (e : CommHopfAlgCat.fppfHomogeneousQuotient G.obj I ≅
      Comodule.projectiveOrbitPointsSheaf (H := G.obj) m hm)
    [IsProper (Comodule.projectiveOrbitToSpec (H := G) m hm)] :
    ∃ B : HopfIdeal k G, IsBorelOverAlgClosed k G B ∧ I ≤ B := by
  obtain ⟨B, hB⟩ := exists_minimal_isBorelCandidate G
  have hB' : IsBorelOverAlgClosed k G B :=
    (isBorelOverAlgClosed_iff k G B).mpr ⟨inferInstance, hB⟩
  obtain ⟨g, hg⟩ := exists_conjugate_le_of_isProper_projectiveOrbitToSpec I hB.prop e
  exact ⟨B.conjugate g⁻¹, hB'.conjugate g⁻¹, by simpa using conjugate_mono g⁻¹ hg⟩

/-- **Proper implies parabolic.** Over an algebraically closed field, a smooth closed subgroup of
a reduced affine group of finite type is parabolic as soon as some projective orbit scheme
representing its homogeneous quotient is proper over the base field. -/
theorem isParabolicOverAlgClosed_of_isProper_projectiveOrbitToSpec [IsReduced G]
    (I : HopfIdeal k G)
    (hI : smoothCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient G I).obj)
    {m : M} {hm : Module.IsUnimodular k m}
    (e : CommHopfAlgCat.fppfHomogeneousQuotient G.obj I ≅
      Comodule.projectiveOrbitPointsSheaf (H := G.obj) m hm)
    [IsProper (Comodule.projectiveOrbitToSpec (H := G) m hm)] :
    IsParabolicOverAlgClosed k G I :=
  (isParabolicOverAlgClosed_iff k G I).mpr
    ⟨inferInstance, hI, exists_le_isBorelOverAlgClosed_of_isProper_projectiveOrbitToSpec I e⟩

/-- **Proper implies parabolic in characteristic zero.** Over an algebraically closed field of
characteristic zero, every closed subgroup of an affine group of finite type whose homogeneous
quotient is represented by a proper projective orbit scheme is parabolic. Cartier's theorem
supplies the smoothness of the group and of the subgroup. -/
theorem isParabolicOverAlgClosed_of_isProper_projectiveOrbitToSpec_of_charZero [CharZero k]
    (I : HopfIdeal k G) {m : M} {hm : Module.IsUnimodular k m}
    (e : CommHopfAlgCat.fppfHomogeneousQuotient G.obj I ≅
      Comodule.projectiveOrbitPointsSheaf (H := G.obj) m hm)
    [IsProper (Comodule.projectiveOrbitToSpec (H := G) m hm)] :
    IsParabolicOverAlgClosed k G I := by
  have := (smoothCommHopfAlgProperty_iff _).mp (smoothCommHopfAlgProperty_of_charZero k G.obj)
  have : IsReduced G := isReduced_of_smooth k G
  exact isParabolicOverAlgClosed_of_isProper_projectiveOrbitToSpec I
    (smoothCommHopfAlgProperty_of_charZero k _) e

namespace IsBorelOverAlgClosed

variable [IsReduced G]

/-- Over an algebraically closed field, a closed subgroup containing a Borel subgroup of a
reduced finite-type affine group has proper homogeneous quotient. -/
theorem isProper_projectiveOrbitToSpec_of_le {B I : HopfIdeal k G}
    (hB : IsBorelOverAlgClosed k G B) (hIB : I ≤ B)
    {m : M} {hm : Module.IsUnimodular k m}
    (e : CommHopfAlgCat.fppfHomogeneousQuotient G.obj I ≅
      Comodule.projectiveOrbitPointsSheaf (H := G.obj) m hm) :
    IsProper (Comodule.projectiveOrbitToSpec (H := G) m hm) := by
  obtain ⟨V, _, _, _, _, v, hv, ⟨eB⟩⟩ :=
    B.exists_fppfHomogeneousQuotient_iso_projectiveOrbitPoints
  have : IsProper (Comodule.projectiveOrbitToSpec (H := G) v hv) := hB.isProper_hom eB
  exact Comodule.isProper_projectiveOrbitToSpec_of_le hIB eB e

end IsBorelOverAlgClosed

/-- A closed subgroup of a reduced finite-type affine group over an algebraically closed field
has proper homogeneous quotient exactly when it contains a Borel subgroup. -/
theorem isProper_projectiveOrbitToSpec_iff_exists_le_isBorelOverAlgClosed [IsReduced G]
    (I : HopfIdeal k G) {m : M} {hm : Module.IsUnimodular k m}
    (e : CommHopfAlgCat.fppfHomogeneousQuotient G.obj I ≅
      Comodule.projectiveOrbitPointsSheaf (H := G.obj) m hm) :
    IsProper (Comodule.projectiveOrbitToSpec (H := G) m hm) ↔
      ∃ B : HopfIdeal k G, IsBorelOverAlgClosed k G B ∧ I ≤ B :=
  ⟨fun _ ↦ exists_le_isBorelOverAlgClosed_of_isProper_projectiveOrbitToSpec I e,
    fun ⟨_, hB, hIB⟩ ↦ hB.isProper_projectiveOrbitToSpec_of_le hIB e⟩

/-- A smooth closed subgroup of a reduced finite-type affine group over an algebraically closed
field is parabolic exactly when its homogeneous quotient is proper. -/
theorem isProper_projectiveOrbitToSpec_iff_isParabolicOverAlgClosed [IsReduced G]
    (I : HopfIdeal k G)
    (hI : smoothCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient G I).obj)
    {m : M} {hm : Module.IsUnimodular k m}
    (e : CommHopfAlgCat.fppfHomogeneousQuotient G.obj I ≅
      Comodule.projectiveOrbitPointsSheaf (H := G.obj) m hm) :
    IsProper (Comodule.projectiveOrbitToSpec (H := G) m hm) ↔
      IsParabolicOverAlgClosed k G I := by
  rw [isProper_projectiveOrbitToSpec_iff_exists_le_isBorelOverAlgClosed I e,
    isParabolicOverAlgClosed_iff]
  exact ⟨fun h ↦ ⟨inferInstance, hI, h⟩, fun h ↦ h.2.2⟩

section OverHom

variable {X : Over (Spec (CommRingCat.of k))}

/-- **Proper is containing a Borel subgroup, for any representing scheme.** Let `G` be a reduced
finite-type affine group over an algebraically closed field and let `I` cut out a closed subgroup.
Every scheme representing `G/I` is proper over the base field exactly when the closed subgroup
cut out by `I` contains a Borel subgroup. In terms of Hopf ideals this is `I ≤ B` for the ideal `B`
of a Borel subgroup, since inclusion of ideals reverses inclusion of subgroups. Properness does not
depend on the representing scheme, so this follows from the projective-orbit form
`isProper_projectiveOrbitToSpec_iff_exists_le_isBorelOverAlgClosed`. -/
theorem isProper_overHom_iff_exists_le_isBorelOverAlgClosed [IsReduced G] (I : HopfIdeal k G)
    (e : CommHopfAlgCat.fppfHomogeneousQuotient G.obj I ≅ CommAlgCat.pointsSheaf X) :
    IsProper X.hom ↔ ∃ B : HopfIdeal k G, IsBorelOverAlgClosed k G B ∧ I ≤ B := by
  obtain ⟨_, _, _, _, _, m, hm, ⟨e'⟩⟩ := I.exists_fppfHomogeneousQuotient_iso_projectiveOrbitPoints
  exact (CommHopfAlgCat.isProper_overHom_iff_of_fppfHomogeneousQuotient_iso _ I e e').trans
    (isProper_projectiveOrbitToSpec_iff_exists_le_isBorelOverAlgClosed (m := m) (hm := hm) I e')

/-- **Proper is parabolic, for any representing scheme.** Let `G` be a reduced finite-type affine
group over an algebraically closed field and let `I` cut out a smooth closed subgroup. Every
scheme representing `G/I` is proper over the base field exactly when the subgroup is
parabolic. -/
theorem isProper_overHom_iff_isParabolicOverAlgClosed [IsReduced G] (I : HopfIdeal k G)
    (hI : smoothCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient G I).obj)
    (e : CommHopfAlgCat.fppfHomogeneousQuotient G.obj I ≅ CommAlgCat.pointsSheaf X) :
    IsProper X.hom ↔ IsParabolicOverAlgClosed k G I := by
  rw [isProper_overHom_iff_exists_le_isBorelOverAlgClosed I e, isParabolicOverAlgClosed_iff]
  exact ⟨fun h ↦ ⟨inferInstance, hI, h⟩, fun h ↦ h.2.2⟩

end OverHom

end TauCeti.HopfIdeal
