/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Factor
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Ample
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Criteria
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.QuasiInverse

/-!
# Isogenous abelian varieties

Two abelian varieties `A` and `B` over a field `K` are *isogenous*
(`TauCeti.AlgebraicGeometry.AbelianVariety.IsIsogenous A B`) if there is an isogeny `A ⟶ B` over
`K`. This is an equivalence relation, as every isogeny has a quasi-inverse. The field `K` is part of
the relation.

The relation is compatible with finite products and with extension of the field `K`, and isogenous
abelian varieties have the same dimension and are simple simultaneously. They are exactly those
which become isomorphic in the category of abelian varieties with rational homomorphisms
(`TauCeti.AlgebraicGeometry.AbelianVariety.isIsogenous_iff_nonempty_iso`), and those which are
isogeny factors of each other
(`TauCeti.AlgebraicGeometry.AbelianVariety.isIsogenous_iff_isIsogenyFactor`).

The relation `TauCeti.AlgebraicGeometry.AbelianVariety.EquivariantlyIsogenous` is the analogue for
abelian varieties with an action of a `ℚ`-algebra.

## References

* J. S. Milne, *Abelian Varieties* (2008), Chapter I, §§8 and 10.
-/

public section

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory

universe u

namespace TauCeti.AlgebraicGeometry.AbelianVariety

open scoped Hom

variable {K : Type u} [Field K] {A B C D : AbelianVariety K}

/-- Two abelian varieties over `K` are *isogenous* if there is an isogeny over `K` from the first
to the second. -/
def IsIsogenous (A B : AbelianVariety K) : Prop :=
  ∃ f : A ⟶ B, IsIsogeny f

/-- Unfolding lemma for `IsIsogenous`. -/
theorem isIsogenous_def : IsIsogenous A B ↔ ∃ f : A ⟶ B, IsIsogeny f :=
  Iff.rfl

/-- The source and the target of an isogeny are isogenous. -/
theorem IsIsogeny.isIsogenous {f : A ⟶ B} (hf : IsIsogeny f) : IsIsogenous A B :=
  ⟨f, hf⟩

/-- Isomorphic abelian varieties are isogenous. -/
theorem isIsogenous_of_iso (e : A ≅ B) : IsIsogenous A B :=
  (isIsogeny_of_isIso e.hom).isIsogenous

namespace IsIsogenous

/-- Every abelian variety is isogenous to itself. -/
@[refl, simp]
theorem refl (A : AbelianVariety K) : IsIsogenous A A :=
  (isIsogeny_id A).isIsogenous

/-- Being isogenous is symmetric: a quasi-inverse of an isogeny is an isogeny. -/
@[symm]
theorem symm (h : IsIsogenous A B) : IsIsogenous B A := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨g, hfg, -⟩ := hf.exists_comp_eq_mulBy_deg
  have hcomp : IsIsogeny (f ≫ g) :=
    hfg ▸ isIsogeny_mulBy A (Int.natCast_ne_zero.mpr (deg_pos hf).ne')
  exact ((isIsogeny_comp_iff f g hf.dim_eq.ge).mp hcomp).2.isIsogenous

/-- Being isogenous is transitive. -/
@[trans]
theorem trans (h : IsIsogenous A B) (h' : IsIsogenous B C) : IsIsogenous A C :=
  let ⟨_, hf⟩ := h
  let ⟨_, hg⟩ := h'
  (hf.comp hg).isIsogenous

end IsIsogenous

/-- `A` is isogenous to `B` exactly when `B` is isogenous to `A`. -/
theorem isIsogenous_comm : IsIsogenous A B ↔ IsIsogenous B A :=
  ⟨.symm, .symm⟩

/-- Being isogenous is an equivalence relation on the abelian varieties over `K`. -/
theorem equivalence_isIsogenous : Equivalence (IsIsogenous (K := K)) :=
  ⟨.refl, .symm, .trans⟩

/-- A finite product of isogenies is an isogeny. -/
theorem IsIsogeny.piMap {J : Type*} [Finite J] {F G : J → AbelianVariety K}
    {φ : ∀ j, F j ⟶ G j} (hφ : ∀ j, IsIsogeny (φ j)) : IsIsogeny (Limits.Pi.map φ) := by
  have := Fintype.ofFinite J
  -- The `φ j` have quasi-inverses `ψ j` with the same multiplier `n`, the product of the degrees.
  let n : ℕ := ∏ j, deg (φ j)
  have hn : n ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ (deg_pos (hφ j)).ne'
  have hψ (j : J) : ∃ ψ : G j ⟶ F j, φ j ≫ ψ = mulBy (F j) n := by
    obtain ⟨g, hg, -⟩ := (hφ j).exists_comp_eq_mulBy_deg
    obtain ⟨c, hc⟩ : deg (φ j) ∣ n := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    refine ⟨g ^ (c : ℤ), ?_⟩
    rw [Hom.comp_zpow, hg, mulBy_eq_zpow, mulBy_eq_zpow, ← zpow_mul, hc, Nat.cast_mul]
  choose ψ hψ using hψ
  have hcomp : Limits.Pi.map φ ≫ Limits.Pi.map ψ = mulBy (∏ᶜ F) n := by
    refine Pi.hom_ext _ _ fun j ↦ ?_
    rw [Category.assoc, Limits.Pi.map_π, Limits.Pi.map_π_assoc, hψ, mulBy_comp]
  have hdim : (∏ᶜ F).dim = (∏ᶜ G).dim := by
    rw [dim_piObj, dim_piObj]
    exact Finset.sum_congr rfl fun j _ ↦ (hφ j).dim_eq
  exact ((isIsogeny_comp_iff _ _ hdim.ge).mp
    (hcomp ▸ isIsogeny_mulBy _ (Int.natCast_ne_zero.mpr hn))).1

namespace IsIsogenous

/-- Isogenous abelian varieties have the same dimension. -/
theorem dim_eq (h : IsIsogenous A B) : A.dim = B.dim :=
  let ⟨_, hf⟩ := h
  hf.dim_eq

/-- Isogenous abelian varieties are simple simultaneously. -/
theorem isSimple_iff (h : IsIsogenous A B) : IsSimple A ↔ IsSimple B :=
  let ⟨_, hf⟩ := h
  hf.isSimple_iff

/-- Isogenous abelian varieties stay isogenous after extension of the ground field. -/
theorem baseChange (h : IsIsogenous A B) (L : Type u) [Field L] [Algebra K L] :
    IsIsogenous (A.baseChange L) (B.baseChange L) :=
  let ⟨_, hf⟩ := h
  (hf.baseChange L).isIsogenous

/-- The product of two abelian varieties is isogenous to the product of two abelian varieties
isogenous to them. -/
theorem prod (h : IsIsogenous A B) (h' : IsIsogenous C D) :
    IsIsogenous (A.prod C) (B.prod D) :=
  let ⟨_, hf⟩ := h
  let ⟨_, hg⟩ := h'
  (hf.tensorHom hg).isIsogenous

/-- Finite products of isogenous abelian varieties are isogenous. -/
theorem piObj {J : Type*} [Finite J] {F G : J → AbelianVariety K}
    (h : ∀ j, IsIsogenous (F j) (G j)) : IsIsogenous (∏ᶜ F) (∏ᶜ G) := by
  choose φ hφ using h
  exact (IsIsogeny.piMap hφ).isIsogenous

/-- An abelian variety `A` isogenous to `B` is an isogeny factor of `B`. -/
theorem isIsogenyFactor (h : IsIsogenous A B) : IsIsogenyFactor A B :=
  let ⟨_, hf⟩ := h
  hf.isIsogenyFactor

/-- Whether `B` is an isogeny factor of `A` depends only on the isogeny classes of `A` and `B`. -/
theorem isIsogenyFactor_congr {A' B' : AbelianVariety K} (hB : IsIsogenous B B')
    (hA : IsIsogenous A A') : IsIsogenyFactor B A ↔ IsIsogenyFactor B' A' :=
  ⟨fun h ↦ (hB.symm.isIsogenyFactor.trans h).trans hA.isIsogenyFactor,
    fun h ↦ (hB.isIsogenyFactor.trans h).trans hA.symm.isIsogenyFactor⟩

end IsIsogenous

/-- Two abelian varieties are isogenous exactly when each is an isogeny factor of the other. -/
theorem isIsogenous_iff_isIsogenyFactor :
    IsIsogenous A B ↔ IsIsogenyFactor A B ∧ IsIsogenyFactor B A :=
  ⟨fun h ↦ ⟨h.isIsogenyFactor, h.symm.isIsogenyFactor⟩,
    fun h ↦ h.1.exists_isIsogeny_of_isIsogenyFactor h.2⟩

/-- **Isogenies are rational isomorphisms.** Two abelian varieties are isogenous exactly when they
are isomorphic in the category of abelian varieties with rational homomorphisms. -/
theorem isIsogenous_iff_nonempty_iso :
    IsIsogenous A B ↔
      Nonempty ((coefficientFunctor ℚ).obj A ≅ (coefficientFunctor ℚ).obj B) := by
  let F : AbelianVariety K ⥤ WithCoefficients ℚ K := coefficientFunctor ℚ
  refine ⟨fun ⟨f, hf⟩ ↦ ?_, fun ⟨e⟩ ↦ ?_⟩
  · have := hf.isIso_coefficientFunctor_map ℚ
    exact ⟨asIso (F.map f)⟩
  · -- A nonzero multiple of `e` is the image of an integral homomorphism `f`.
    obtain ⟨n, f, hn, hf⟩ :=
      CoefficientHom.exists_zsmul_eq_ofHom (coefficientFunctorHomLinearEquiv ℚ A B e.hom)
    let u : ℚˣ := Units.mk0 n (Int.cast_ne_zero.mpr hn)
    have hmap : F.map f = u • e.hom := by
      apply (coefficientFunctorHomLinearEquiv ℚ A B).injective
      rw [Units.smul_def, map_smul, coefficientFunctorHomLinearEquiv_map, ← hf, Units.val_mk0,
        Int.cast_smul_eq_zsmul]
    have : IsIso (F.map f) := by
      rw [hmap]
      refine ⟨u⁻¹ • e.inv, ?_, ?_⟩ <;> simp [smul_smul]
    exact ⟨f, (isIso_rat_coefficientFunctor_map_iff_isIsogeny f).mp this⟩

end TauCeti.AlgebraicGeometry.AbelianVariety
