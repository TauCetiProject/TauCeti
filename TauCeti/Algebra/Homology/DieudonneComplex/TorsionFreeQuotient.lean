/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.Module.Torsion.Basic
public import TauCeti.Algebra.Homology.DieudonneComplex.Basic

/-!
# The `p`-torsion-free quotient of a Dieudonné complex

The elements of a Dieudonné complex `M` killed by a power of `p` form a graded subgroup stable
under the differential and the Frobenius. The quotient `M / M[p^∞]` is the largest
`p`-torsion-free quotient of `M`: its terms are `p`-torsion-free, and every morphism from `M` to
a `p`-torsion-free Dieudonné complex factors uniquely through it.

This is the first step in the construction of the saturation of a Dieudonné complex, since
saturated Dieudonné complexes are `p`-torsion-free.

## Main definitions

* `TauCeti.DieudonneComplex.torsionFreeQuotient`: the quotient `M / M[p^∞]`.
* `TauCeti.DieudonneComplex.toTorsionFreeQuotient`: the projection `M ⟶ M / M[p^∞]`.
* `TauCeti.DieudonneComplex.torsionFreeQuotientDesc`: the factorization of a morphism to a
  `p`-torsion-free Dieudonné complex.

## Main results

* `TauCeti.DieudonneComplex.toTorsionFreeQuotient_f_apply_eq_zero_iff`: the kernel of the
  projection consists of the elements killed by a power of `p`.
* `TauCeti.DieudonneComplex.isSMulRegular_torsionFreeQuotient`: the quotient is
  `p`-torsion-free.

## References

* B. Bhatt, J. Lurie, A. Mathew, *Revisiting the de Rham–Witt complex*, Astérisque 424 (2021),
  arXiv:1805.05501, proof of Proposition 2.3.1.
-/

public section

open CategoryTheory

universe u

namespace TauCeti

namespace DieudonneComplex

variable {p : ℕ} (M : DieudonneComplex.{u} p)

/-- The subgroup of elements of `M.X n` killed by a power of `p`. -/
private def pTorsion (n : ℤ) : AddSubgroup (M.X n) :=
  (Submodule.torsion' ℤ (M.X n) (Submonoid.powers p)).toAddSubgroup

private lemma mem_pTorsion_iff {n : ℤ} {x : M.X n} : x ∈ M.pTorsion n ↔ ∃ r : ℕ, p ^ r • x = 0 := by
  simp [pTorsion, Submonoid.mem_powers_iff, Submonoid.smul_def]

private lemma pTorsion_le_comap {M N : DieudonneComplex.{u} p} {m n : ℤ} (f : M.X m →+ N.X n) :
    M.pTorsion m ≤ (N.pTorsion n).comap f := fun x hx ↦ by
  obtain ⟨r, hr⟩ := M.mem_pTorsion_iff.1 hx
  exact N.mem_pTorsion_iff.2 ⟨r, by rw [← map_nsmul, hr, map_zero]⟩

/-- The largest `p`-torsion-free quotient `M / M[p^∞]` of a Dieudonné complex `M`: the quotient
by the elements killed by a power of `p`. -/
noncomputable def torsionFreeQuotient : DieudonneComplex.{u} p where
  X n := AddCommGrpCat.of (M.X n ⧸ M.pTorsion n)
  d i j := AddCommGrpCat.ofHom (QuotientAddGroup.map _ _ (M.d i j).hom (pTorsion_le_comap _))
  shape i j h := by
    ext x
    simp [M.shape i j h]
  d_comp_d' i j k _ _ := by
    ext x
    simp
  F n := AddCommGrpCat.ofHom (QuotientAddGroup.map _ _ (M.F n).hom (pTorsion_le_comap _))
  d_F _ x := by
    induction x using QuotientAddGroup.induction_on with
    | H x => exact congrArg (QuotientAddGroup.mk' _) (M.d_F _ x)

/-- The projection `M ⟶ M / M[p^∞]`. -/
noncomputable def toTorsionFreeQuotient : M ⟶ M.torsionFreeQuotient where
  hom :=
    { f _ := AddCommGrpCat.ofHom (QuotientAddGroup.mk' _)
      comm' _ _ _ := rfl }
  comm_F _ := rfl

/-- The projection `M ⟶ M / M[p^∞]` is surjective in every degree. -/
lemma toTorsionFreeQuotient_f_surjective (n : ℤ) :
    Function.Surjective (M.toTorsionFreeQuotient.hom.f n).hom :=
  QuotientAddGroup.mk'_surjective _

/-- The kernel of the projection `M ⟶ M / M[p^∞]` consists of the elements killed by a power of
`p`. -/
@[simp]
lemma toTorsionFreeQuotient_f_apply_eq_zero_iff {n : ℤ} {x : M.X n} :
    (M.toTorsionFreeQuotient.hom.f n).hom x = 0 ↔ ∃ r : ℕ, p ^ r • x = 0 :=
  (QuotientAddGroup.eq_zero_iff x).trans M.mem_pTorsion_iff

/-- The quotient `M / M[p^∞]` is `p`-torsion-free. -/
lemma isSMulRegular_torsionFreeQuotient (n : ℤ) :
    IsSMulRegular (M.torsionFreeQuotient.X n) p := by
  refine .of_right_eq_zero_of_smul fun x hx ↦ ?_
  obtain ⟨x, rfl⟩ := M.toTorsionFreeQuotient_f_surjective n x
  rw [← map_nsmul, toTorsionFreeQuotient_f_apply_eq_zero_iff] at hx
  obtain ⟨r, hr⟩ := hx
  exact M.toTorsionFreeQuotient_f_apply_eq_zero_iff.2 ⟨r + 1, by rw [pow_succ, mul_smul, hr]⟩

variable {M}

/-- Morphisms out of `M / M[p^∞]` are determined by their composites with the projection. -/
lemma torsionFreeQuotient_hom_ext {N : DieudonneComplex.{u} p} {g g' : M.torsionFreeQuotient ⟶ N}
    (h : M.toTorsionFreeQuotient ≫ g = M.toTorsionFreeQuotient ≫ g') : g = g' := by
  ext n y
  obtain ⟨x, rfl⟩ := M.toTorsionFreeQuotient_f_surjective n y
  exact ConcreteCategory.congr_hom (HomologicalComplex.congr_hom (congrArg Hom.hom h) n) x

/-- The projection `M ⟶ M / M[p^∞]` is an isomorphism iff `M` is `p`-torsion-free. -/
lemma isIso_toTorsionFreeQuotient_iff :
    IsIso M.toTorsionFreeQuotient ↔ ∀ n, IsSMulRegular (M.X n) p := by
  rw [isIso_iff_bijective]
  refine ⟨fun h n ↦ .of_right_eq_zero_of_smul fun x hx ↦ (h n).1 ?_, fun h n ↦
    ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_, M.toTorsionFreeQuotient_f_surjective n⟩⟩
  · rw [map_zero, toTorsionFreeQuotient_f_apply_eq_zero_iff]
    exact ⟨1, by rw [pow_one, hx]⟩
  · obtain ⟨r, hr⟩ := M.toTorsionFreeQuotient_f_apply_eq_zero_iff.1 hx
    exact ((h n).pow r).right_eq_zero_of_smul hr

section Desc

variable {N : DieudonneComplex.{u} p} (hN : ∀ n, IsSMulRegular (N.X n) p) (f : M ⟶ N)

include hN in
private lemma pTorsion_le_ker (n : ℤ) : M.pTorsion n ≤ (f.hom.f n).hom.ker := fun x hx ↦ by
  obtain ⟨r, hr⟩ := M.mem_pTorsion_iff.1 hx
  exact ((hN n).pow r).right_eq_zero_of_smul (by rw [← map_nsmul, hr, map_zero])

/-- The morphism `M / M[p^∞] ⟶ N` induced by a morphism `f : M ⟶ N` to a `p`-torsion-free
Dieudonné complex. -/
noncomputable def torsionFreeQuotientDesc : M.torsionFreeQuotient ⟶ N where
  hom :=
    { f n := AddCommGrpCat.ofHom (QuotientAddGroup.lift _ (f.hom.f n).hom (pTorsion_le_ker hN f n))
      comm' i j _ := by
        ext y
        obtain ⟨x, rfl⟩ := M.toTorsionFreeQuotient_f_surjective i y
        exact ConcreteCategory.congr_hom (f.hom.comm i j) x }
  comm_F n := by
    ext y
    obtain ⟨x, rfl⟩ := M.toTorsionFreeQuotient_f_surjective n y
    exact ConcreteCategory.congr_hom (f.comm_F n) x

@[reassoc (attr := simp)]
lemma toTorsionFreeQuotient_comp_torsionFreeQuotientDesc :
    M.toTorsionFreeQuotient ≫ torsionFreeQuotientDesc hN f = f :=
  (rfl)

end Desc

end DieudonneComplex

end TauCeti
