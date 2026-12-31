/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.InnerConjugation
import TauCeti.CategoryTheory.Aut.Basic

/-!
# Outer automorphisms along an isomorphism of affine groups

Let `G = Spec H` be an affine group over a commutative ring `R`. The inner automorphisms given by
the `R`-valued points form the normal subgroup `H.innerAut.range` of the automorphism group of `H`,
and the quotient is the group of outer automorphisms. This file transports outer automorphisms along
an isomorphism of affine groups.

The transport depends only on the class of the isomorphism up to inner automorphisms
(`TauCeti.CommHopfAlgCat.outerAutCongr_innerConjugationIso_trans` and
`TauCeti.CommHopfAlgCat.outerAutCongr_trans_innerConjugationIso`). So a group which is given only up
to inner automorphisms, like the dual group of a reductive group, still has a well-defined group of
outer automorphisms, and one can speak about outer actions on it.

Over a field that is not algebraically closed, or over a ring, an automorphism which is inner
locally need not be given by a rational point. Such an automorphism is not trivial in this quotient.

## Main definitions

* `TauCeti.CommHopfAlgCat.outerAutCongr`: the isomorphism of the groups of outer automorphisms given
  by an isomorphism of affine groups.

## References

* B. Conrad, *Reductive Group Schemes* (2014), §7.1.
-/

public section

noncomputable section

open CategoryTheory

open _root_.CommHopfAlgCat (innerAut_asIso innerConjugationIso_inv_point)

namespace TauCeti.CommHopfAlgCat

universe u

variable {R : Type u} [CommRing R] {H L K : _root_.CommHopfAlgCat.{u} R}

/-- An isomorphism of affine groups carries the group of inner automorphisms onto the group of inner
automorphisms. -/
theorem map_conjAut_range_innerAut (e : H ≅ L) :
    H.innerAut.range.map (e.conjAut : Aut H →* Aut L) = L.innerAut.range := by
  ext σ
  simp only [Subgroup.mem_map, MonoidHom.mem_range, exists_exists_eq_and, MonoidHom.coe_ofClass,
    conjAut_innerAut]
  refine ⟨fun ⟨g, hg⟩ ↦ ⟨_, hg⟩, fun ⟨g, hg⟩ ↦ ⟨BialgHom.mapDomain e.hom.hom g, ?_⟩⟩
  rw [← hg]
  refine congrArg _ ?_
  ext a
  simp

/-- **Transport of outer automorphisms** along an isomorphism of affine groups, given by
`e : H ≅ L` on coordinate rings. The class of `σ` goes to the class of `e⁻¹ ≫ σ ≫ e`. -/
def outerAutCongr (e : H ≅ L) : Aut H ⧸ H.innerAut.range ≃* Aut L ⧸ L.innerAut.range :=
  QuotientGroup.congr _ _ e.conjAut (map_conjAut_range_innerAut e)

@[simp]
theorem outerAutCongr_mk (e : H ≅ L) (σ : Aut H) :
    outerAutCongr e (QuotientGroup.mk σ) = QuotientGroup.mk (e.conjAut σ) :=
  QuotientGroup.congr_mk _ _ _ _ σ

@[simp]
theorem outerAutCongr_refl : outerAutCongr (Iso.refl H) = .refl _ := by
  ext x
  induction x using QuotientGroup.induction_on with | _ σ =>
  rw [outerAutCongr_mk, MulEquiv.refl_apply]
  exact congrArg _ (Aut.ext (by simp [Iso.conjAut_apply]))

@[simp]
theorem outerAutCongr_trans (e : H ≅ L) (f : L ≅ K) :
    (outerAutCongr e).trans (outerAutCongr f) = outerAutCongr (e ≪≫ f) := by
  ext x
  induction x using QuotientGroup.induction_on with | _ σ =>
  simp

@[simp]
theorem outerAutCongr_symm (e : H ≅ L) : (outerAutCongr e).symm = outerAutCongr e.symm := by
  refine MulEquiv.ext fun x ↦ (MulEquiv.symm_apply_eq _).mpr ?_
  simp [← MulEquiv.trans_apply]

/-- An automorphism `σ` acts on the outer automorphisms by conjugation with its class. -/
@[simp]
theorem outerAutCongr_asIso (σ : Aut H) :
    outerAutCongr σ.asIso = MulAut.conj (QuotientGroup.mk σ : Aut H ⧸ H.innerAut.range) := by
  ext x
  induction x using QuotientGroup.induction_on with | _ τ =>
  simp

/-- An inner automorphism acts trivially on the outer automorphisms. -/
@[simp]
theorem outerAutCongr_innerConjugationIso (g : WithConv (H →ₐ[R] R)) :
    outerAutCongr (H.innerConjugationIso g) = .refl _ := by
  have hσ : H.innerConjugationIso g = (H.innerAut g⁻¹).asIso := by rw [innerAut_asIso, inv_inv]
  have hg : (QuotientGroup.mk (H.innerAut g⁻¹) : Aut H ⧸ H.innerAut.range) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr ⟨_, rfl⟩
  rw [hσ, outerAutCongr_asIso, hg, map_one, MulAut.one_def]

/-- The inverse of an inner automorphism acts trivially on the outer automorphisms. -/
@[simp]
theorem outerAutCongr_innerConjugationIso_symm (g : WithConv (H →ₐ[R] R)) :
    outerAutCongr (H.innerConjugationIso g).symm = .refl _ := by
  rw [← innerConjugationIso_inv_point, outerAutCongr_innerConjugationIso]

/-- **Isomorphisms which differ by an inner automorphism transport outer automorphisms in the same
way.** -/
@[simp]
theorem outerAutCongr_innerConjugationIso_trans (g : WithConv (H →ₐ[R] R)) (e : H ≅ L) :
    outerAutCongr (H.innerConjugationIso g ≪≫ e) = outerAutCongr e := by
  ext x
  rw [← outerAutCongr_trans, outerAutCongr_innerConjugationIso, MulEquiv.trans_apply,
    MulEquiv.refl_apply]

/-- Isomorphisms which differ by an inner automorphism of the target of the coordinate map transport
outer automorphisms in the same way. -/
@[simp]
theorem outerAutCongr_trans_innerConjugationIso (e : H ≅ L) (g : WithConv (L →ₐ[R] R)) :
    outerAutCongr (e ≪≫ L.innerConjugationIso g) = outerAutCongr e := by
  rw [trans_innerConjugationIso, outerAutCongr_innerConjugationIso_trans]

@[simp]
theorem outerAutCongr_innerConjugationIso_symm_trans (g : WithConv (H →ₐ[R] R)) (e : H ≅ L) :
    outerAutCongr ((H.innerConjugationIso g).symm ≪≫ e) = outerAutCongr e := by
  rw [← innerConjugationIso_inv_point, outerAutCongr_innerConjugationIso_trans]

@[simp]
theorem outerAutCongr_trans_innerConjugationIso_symm (e : H ≅ L) (g : WithConv (L →ₐ[R] R)) :
    outerAutCongr (e ≪≫ (L.innerConjugationIso g).symm) = outerAutCongr e := by
  rw [← innerConjugationIso_inv_point, outerAutCongr_trans_innerConjugationIso]

end TauCeti.CommHopfAlgCat
