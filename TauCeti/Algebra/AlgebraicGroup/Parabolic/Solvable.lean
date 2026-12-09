/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Parabolic.ProjectiveOrbit
public import TauCeti.Algebra.AlgebraicGroup.Solvable.Radical.Construction
public import TauCeti.Algebra.AlgebraicGroup.Torus.Basic
import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugation
import TauCeti.Algebra.AlgebraicGroup.Borel.Dimension
import TauCeti.Algebra.AlgebraicGroup.Borel.Existence
import TauCeti.Algebra.AlgebraicGroup.Borel.Radical
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.ProperDescent
import TauCeti.Algebra.AlgebraicGroup.Solvable.Radical.Characteristic
import TauCeti.Algebra.AlgebraicGroup.Torus.SmoothConnected

/-!
# Proper homogeneous quotients of solvable groups

Let `G` be a reduced affine group of finite type over an algebraically closed field `k` whose
group of rational points is solvable. Then a homogeneous quotient `G/H`, represented by a
projective orbit scheme, is proper over `k` exactly when the closed subgroup `H` contains a Borel
subgroup; when `H` is smooth, exactly when `H` is parabolic. This is the characterization of
parabolic subgroups by completeness of `G/H` (Borel, Corollary 11.2; Milne, Theorem 17.16) for
solvable groups, where it holds without any completeness input: the direction "proper implies
parabolic" is `HopfIdeal.isParabolicOverAlgClosed_of_isProper_projectiveOrbitToSpec`, and for the
converse every stabilizer of a line is a closed subgroup of `G` with solvable rational points, so
the dimension bound for solvable subgroups makes the orbit of a line fixed by a Borel subgroup a
closed orbit of minimal dimension in the whole projective space.

When `G` is moreover smooth and geometrically connected, so that its solvable radical is the whole
group, `G` is its own unique Borel subgroup. Then `G` is its only parabolic subgroup, and `G/H` is
proper only for `H = G`: the only proper homogeneous quotient of `G` is the point. This applies
to every torus.

## Main declarations

* `HopfIdeal.IsBorelOverAlgClosed.isProper_projectiveOrbitToSpec_of_le_of_isSolvable`:
  for solvable `G`, if `H` contains a Borel subgroup, every projective orbit scheme representing
  `G/H` is proper.
* `HopfIdeal.isProper_projectiveOrbitToSpec_iff_exists_isBorelOverAlgClosed_le_of_isSolvable`:
  for solvable `G`, `G/H` is proper exactly when `H` contains a Borel subgroup.
* `HopfIdeal.isProper_projectiveOrbitToSpec_iff_isParabolicOverAlgClosed_of_isSolvable`:
  for solvable `G` and smooth `H`, `G/H` is proper exactly when `H` is parabolic.
* `HopfIdeal.isParabolicOverAlgClosed_iff_eq_bot` and
  `HopfIdeal.isProper_projectiveOrbitToSpec_iff_eq_bot`: if the solvable radical is the
  whole group, the whole group is its only parabolic subgroup and its only closed subgroup with
  proper homogeneous quotient.
* `torusCommHopfAlgProperty.solvableRadicalDefiningIdeal_eq_bot`: the solvable radical of
  a torus is the whole torus, so both statements apply to tori.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), Corollary 11.2.
* J. S. Milne, *Algebraic Groups* (2017), Theorem 17.16.
* J. E. Humphreys, *Linear Algebraic Groups*, GTM 21, §21.3.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti

universe u

namespace HopfIdeal

section Parabolic

variable {k : Type u} [Field k] {G : FiniteTypeCommHopfAlgCat.{u, u} k} {I : HopfIdeal k G}

/-- **A connected solvable group is its only parabolic subgroup.** If the solvable radical is the
whole group, that is, if the group is smooth, geometrically connected and geometrically solvable,
then over an algebraically closed field the whole group, cut out by the zero Hopf ideal, is its
only parabolic subgroup. -/
theorem isParabolicOverAlgClosed_iff_eq_bot
    (hG : FiniteTypeCommHopfAlgCat.solvableRadicalDefiningIdeal G = ⊥) :
    IsParabolicOverAlgClosed k G I ↔ IsAlgClosed k ∧ I = ⊥ := by
  constructor
  · intro hI
    obtain ⟨J, hJ, hIJ⟩ := hI.exists_le_isBorelOverAlgClosed
    exact ⟨hI.isAlgClosed,
      le_bot_iff.mp (hJ.eq_bot_of_solvableRadicalDefiningIdeal_eq_bot hG ▸ hIJ)⟩
  · rintro ⟨hk, rfl⟩
    exact ((isBorelOverAlgClosed_iff_eq_bot hG).mpr ⟨hk, rfl⟩).isParabolicOverAlgClosed

end Parabolic

section Proper

variable {k : Type u} [Field k] [IsAlgClosed k] {G : FiniteTypeCommHopfAlgCat.{u, u} k}
  {M : Type u} [AddCommGroup M] [Module k M] [Comodule k G M] [Module.Finite k M]

attribute [local instance] Comodule.exteriorPower

/-- **Containing a Borel subgroup implies proper, for solvable groups.** Let `G` be a reduced
affine group of finite type over an algebraically closed field whose rational points form a
solvable group, and let `I` cut out a closed subgroup `H` containing the Borel subgroup cut out by
`B`. Then every projective orbit scheme representing `G/H` is proper over the base field. -/
theorem IsBorelOverAlgClosed.isProper_projectiveOrbitToSpec_of_le_of_isSolvable [IsReduced G]
    [Group.IsSolvable (WithConv (G →ₐ[k] k))] {B I : HopfIdeal k G}
    (hB : IsBorelOverAlgClosed k G B) (hIB : I ≤ B) {m : M} {hm : Module.IsUnimodular k m}
    (e : CommHopfAlgCat.fppfHomogeneousQuotient G.obj I ≅
      Comodule.projectiveOrbitPointsSheaf (H := G.obj) m hm) :
    IsProper (Comodule.projectiveOrbitToSpec (H := G) m hm) := by
  have := Algebra.FiniteType.isNoetherianRing k G
  -- Chevalley's coset criterion supplies an orbit whose line has stabilizer `H`.
  obtain ⟨V, n, hV, m', hm', hcoset⟩ :=
    I.exists_finite_subcomodule_exteriorPower_coset_matrixCoefficient.{u, u, u}
      (IsNoetherian.noetherian I.toIdeal)
  let : Module.Finite k V := hV
  let : AddCommGroup V := Module.addCommMonoidToAddCommGroup k
  have hstab := Comodule.mem_quotientPointsSubgroup_iff_projectiveOrbitMap_kernelPoint_eq hm'
    (hcoset (CommAlgCat.of k k))
  -- Every stabilizer of a line is a closed subgroup of `G`, so its rational points are solvable,
  -- and the orbit of `[m']` is closed in the whole projective space.
  have hG := geometricallySolvablePointsCommHopfAlgProperty_of_isAlgClosed G.obj
  have : IsProper (Comodule.projectiveOrbitToSpec (H := G) m' hm') :=
    hB.isProper_projectiveOrbitToSpec_of_forall_mem_isSolvable m' hm' I hIB hstab isClosed_univ
      (Set.subset_univ _) fun _ _ _ ↦
        (geometricallySolvablePointsCommHopfAlgProperty_quotient k G.obj _ hG).isSolvable
  -- Properness does not depend on the orbit representing `G/H`.
  exact Comodule.isProper_projectiveOrbitToSpec_of_le le_rfl
    (Comodule.fppfHomogeneousQuotientIsoProjectiveOrbitPoints I m' hm' hcoset) e

/-- **Proper quotients of solvable groups.** Let `G` be a reduced affine group of finite type over
an algebraically closed field whose rational points form a solvable group. A projective orbit
scheme representing `G/H` is proper over the base field exactly when the closed subgroup `H` cut
out by `I` contains a Borel subgroup. No smoothness of `H` is needed. -/
theorem isProper_projectiveOrbitToSpec_iff_exists_isBorelOverAlgClosed_le_of_isSolvable
    [IsReduced G] [Group.IsSolvable (WithConv (G →ₐ[k] k))] (I : HopfIdeal k G)
    {m : M} {hm : Module.IsUnimodular k m}
    (e : CommHopfAlgCat.fppfHomogeneousQuotient G.obj I ≅
      Comodule.projectiveOrbitPointsSheaf (H := G.obj) m hm) :
    IsProper (Comodule.projectiveOrbitToSpec (H := G) m hm) ↔
      ∃ B : HopfIdeal k G, IsBorelOverAlgClosed k G B ∧ I ≤ B := by
  refine ⟨fun _ ↦ ?_,
    fun ⟨B, hB, hIB⟩ ↦ hB.isProper_projectiveOrbitToSpec_of_le_of_isSolvable hIB e⟩
  obtain ⟨B, hB⟩ := exists_minimal_isBorelCandidate G
  have hB' : IsBorelOverAlgClosed k G B :=
    (isBorelOverAlgClosed_iff k G B).mpr ⟨inferInstance, hB⟩
  obtain ⟨g, hg⟩ := exists_conjugate_le_of_isProper_projectiveOrbitToSpec I hB.prop e
  exact ⟨B.conjugate g⁻¹, hB'.conjugate g⁻¹, by simpa using conjugate_mono g⁻¹ hg⟩

/-- **Proper is parabolic, for solvable groups.** Let `G` be a reduced affine group of finite type
over an algebraically closed field whose rational points form a solvable group, and let `I` cut
out a smooth closed subgroup `H`. A projective orbit scheme representing `G/H` is proper over the
base field exactly when `H` is parabolic. -/
theorem isProper_projectiveOrbitToSpec_iff_isParabolicOverAlgClosed_of_isSolvable [IsReduced G]
    [Group.IsSolvable (WithConv (G →ₐ[k] k))] (I : HopfIdeal k G)
    (hI : smoothCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient G I).obj)
    {m : M} {hm : Module.IsUnimodular k m}
    (e : CommHopfAlgCat.fppfHomogeneousQuotient G.obj I ≅
      Comodule.projectiveOrbitPointsSheaf (H := G.obj) m hm) :
    IsProper (Comodule.projectiveOrbitToSpec (H := G) m hm) ↔
      IsParabolicOverAlgClosed k G I := by
  rw [isProper_projectiveOrbitToSpec_iff_exists_isBorelOverAlgClosed_le_of_isSolvable I e,
    isParabolicOverAlgClosed_iff]
  exact ⟨fun h ↦ ⟨inferInstance, hI, h⟩, fun h ↦ h.2.2⟩

/-- **The only proper homogeneous quotient of a connected solvable group is the point.** If the
solvable radical of an affine group of finite type over an algebraically closed field is the whole
group, a projective orbit scheme representing `G/H` is proper over the base field exactly when the
closed subgroup `H` cut out by `I` is the whole group. No smoothness of `H` is needed. -/
theorem isProper_projectiveOrbitToSpec_iff_eq_bot
    (hG : FiniteTypeCommHopfAlgCat.solvableRadicalDefiningIdeal G = ⊥) (I : HopfIdeal k G)
    {m : M} {hm : Module.IsUnimodular k m}
    (e : CommHopfAlgCat.fppfHomogeneousQuotient G.obj I ≅
      Comodule.projectiveOrbitPointsSheaf (H := G.obj) m hm) :
    IsProper (Comodule.projectiveOrbitToSpec (H := G) m hm) ↔ I = ⊥ := by
  obtain ⟨-, hsmooth, hsolv⟩ :=
    (FiniteTypeCommHopfAlgCat.solvableRadicalDefiningIdeal_eq_bot_iff G).mp hG
  have : IsReduced G := isReduced_of_smooth k G
  have := hsolv.isSolvable
  rw [isProper_projectiveOrbitToSpec_iff_exists_isBorelOverAlgClosed_le_of_isSolvable I e]
  simp only [isBorelOverAlgClosed_iff_eq_bot hG]
  exact ⟨fun ⟨_, ⟨_, hB⟩, h⟩ ↦ le_bot_iff.mp (hB ▸ h),
    fun h ↦ ⟨⊥, ⟨inferInstance, rfl⟩, h.le⟩⟩

end Proper

end HopfIdeal

namespace torusCommHopfAlgProperty

variable {k : Type u} [Field k] {G : FiniteTypeCommHopfAlgCat.{u, u} k}

/-- **The solvable radical of a torus is the whole torus.** A torus is smooth, geometrically
connected and commutative, hence geometrically solvable. Consequently, over an algebraically
closed field a torus is its own unique Borel subgroup and its only parabolic subgroup
(`HopfIdeal.isParabolicOverAlgClosed_iff_eq_bot`), and its only proper homogeneous quotient is
the point (`HopfIdeal.isProper_projectiveOrbitToSpec_iff_eq_bot`). -/
theorem solvableRadicalDefiningIdeal_eq_bot (hG : torusCommHopfAlgProperty k G) :
    FiniteTypeCommHopfAlgCat.solvableRadicalDefiningIdeal G = ⊥ := by
  have := hG.isCocomm
  exact (FiniteTypeCommHopfAlgCat.solvableRadicalDefiningIdeal_eq_bot_iff G).mpr
    ⟨hG.geometricallyConnected, (smoothCommHopfAlgProperty_iff _).mp hG.smooth,
      geometricallySolvablePointsCommHopfAlgProperty_of_isCocomm k G.obj⟩

end torusCommHopfAlgProperty

end TauCeti
