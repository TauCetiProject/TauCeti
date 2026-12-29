/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Parabolic.ProjectiveOrbit
public import TauCeti.Algebra.AlgebraicGroup.Solvable.Radical.Construction
import TauCeti.Algebra.AlgebraicGroup.Borel.Radical
import TauCeti.Algebra.AlgebraicGroup.Solvable.Radical.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Solvable.Radical.Characteristic
import TauCeti.RingTheory.Smooth.GeometricallyReduced

/-!
# Proper homogeneous quotients of solvable groups

When the solvable radical of a reduced finite-type affine group `G` over an algebraically
closed field is the whole group, `G` is its own unique Borel subgroup and its only parabolic
subgroup. Over any field, the solvable radical is contained in every parabolic subgroup, so the
last statement holds without the assumption that the field is algebraically closed.

Consequently a homogeneous quotient of `G` is proper exactly when it is the quotient by the whole
group. This applies in particular to tori.

The properness characterization for arbitrary reduced ambient groups is in
`Parabolic.ProjectiveOrbit`.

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
theorem isParabolicOverAlgClosed_iff_eq_bot_of_solvableRadicalDefiningIdeal_eq_bot
    (hG : FiniteTypeCommHopfAlgCat.solvableRadicalDefiningIdeal G = ⊥) :
    IsParabolicOverAlgClosed k G I ↔ IsAlgClosed k ∧ I = ⊥ := by
  constructor
  · intro hI
    obtain ⟨J, hJ, hIJ⟩ := hI.exists_le_isBorelOverAlgClosed
    exact ⟨hI.isAlgClosed,
      le_bot_iff.mp (hJ.eq_bot_of_solvableRadicalDefiningIdeal_eq_bot hG ▸ hIJ)⟩
  · rintro ⟨hk, rfl⟩
    exact ((isBorelOverAlgClosed_iff_eq_bot_of_solvableRadicalDefiningIdeal_eq_bot hG).mpr
      ⟨hk, rfl⟩).isParabolicOverAlgClosed

/-- **The solvable radical is contained in every parabolic subgroup**, over any field. -/
theorem IsParabolic.le_solvableRadicalDefiningIdeal (hI : IsParabolic k G.obj I) :
    I ≤ FiniteTypeCommHopfAlgCat.solvableRadicalDefiningIdeal G := by
  obtain ⟨B, hB, hIB⟩ := IsParabolicOverAlgClosed.exists_le_isBorelOverAlgClosed
    ((isParabolic_iff_isParabolicOverAlgClosed_baseChange k G.obj I).mp hI)
  exact (CommHopfAlgCat.baseChangeHopfIdeal_le_iff_of_faithfullyFlat
    (K := AlgebraicClosure k) I _).mp (hIB.trans (hB.le_solvableRadicalDefiningIdeal.trans
      (FiniteTypeCommHopfAlgCat.solvableRadicalDefiningIdeal_baseChange_le G)))

/-- **A connected solvable group over any field is its only parabolic subgroup.** If the solvable
radical of `G` is the whole group, that is, if `G` is smooth, geometrically connected and
geometrically solvable, then the whole group is the only parabolic subgroup of `G`. For example,
this holds for tori. -/
theorem isParabolic_iff_eq_bot_of_solvableRadicalDefiningIdeal_eq_bot
    (hG : FiniteTypeCommHopfAlgCat.solvableRadicalDefiningIdeal G = ⊥) :
    IsParabolic k G.obj I ↔ I = ⊥ := by
  refine ⟨fun hI ↦ le_bot_iff.mp (hG ▸ hI.le_solvableRadicalDefiningIdeal), ?_⟩
  rintro rfl
  exact (isParabolic_bot_iff G.obj).mpr ((smoothCommHopfAlgProperty_iff _).mpr
    ((FiniteTypeCommHopfAlgCat.solvableRadicalDefiningIdeal_eq_bot_iff G).mp hG).2.1)

end Parabolic

section Proper

variable {k : Type u} [Field k] [IsAlgClosed k] {G : FiniteTypeCommHopfAlgCat.{u, u} k}
  {M : Type u} [AddCommGroup M] [Module k M] [Comodule k G M] [Module.Finite k M]

/-- **The only proper homogeneous quotient of a connected solvable group is the point.** If the
solvable radical of an affine group of finite type over an algebraically closed field is the whole
group, a projective orbit scheme representing `G/H` is proper over the base field exactly when the
closed subgroup `H` cut out by `I` is the whole group. No smoothness of `H` is needed. -/
theorem isProper_projectiveOrbitToSpec_iff_eq_bot_of_solvableRadicalDefiningIdeal_eq_bot
    (hG : FiniteTypeCommHopfAlgCat.solvableRadicalDefiningIdeal G = ⊥) (I : HopfIdeal k G)
    {m : M} {hm : Module.IsUnimodular k m}
    (e : CommHopfAlgCat.fppfHomogeneousQuotient G.obj I ≅
      Comodule.projectiveOrbitPointsSheaf (H := G.obj) m hm) :
    IsProper (Comodule.projectiveOrbitToSpec (H := G) m hm) ↔ I = ⊥ := by
  obtain ⟨-, hsmooth, -⟩ :=
    (FiniteTypeCommHopfAlgCat.solvableRadicalDefiningIdeal_eq_bot_iff G).mp hG
  have : IsReduced G := isReduced_of_smooth k G
  rw [isProper_projectiveOrbitToSpec_iff_exists_le_isBorelOverAlgClosed I e]
  simp only [isBorelOverAlgClosed_iff_eq_bot_of_solvableRadicalDefiningIdeal_eq_bot hG]
  exact ⟨fun ⟨_, ⟨_, hB⟩, h⟩ ↦ le_bot_iff.mp (hB ▸ h),
    fun h ↦ ⟨⊥, ⟨inferInstance, rfl⟩, h.le⟩⟩

end Proper

end HopfIdeal

end TauCeti
