/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Basic
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Flag.Basic
import TauCeti.RingTheory.WittVector.MapEquiv

/-!
# The Witt vector loop group of `GL_n`

Let `p` be a prime and `k` a commutative ring. This file defines the loop group of `GL_n` in the
setting of Witt vectors, as the functor `S ↦ GL_n(W(S)[1/p])` from perfect `k`-algebras of
characteristic `p` to groups, and its projections to the Witt vector affine Grassmannian and to the
Witt vector affine flag variety: they send a loop `h` to the lattice `h W(S)ⁿ` and to the translate
by `h` of the standard chain of lattices. The first is surjective over every perfect local ring, and
the second over every perfect field.

## Main definitions

* `TauCeti.AffineGrassmannian.wittLoopGL p k n`: the loop group of `GL_n`.
* `TauCeti.AffineGrassmannian.wittLoopToLattice p k n`: the projection to the affine Grassmannian.
* `TauCeti.AffineGrassmannian.wittLoopToFlags p k n`: the projection to the affine flag variety.

## Main results

* `TauCeti.AffineGrassmannian.wittLoopToLattice_app_surjective`: every point of the affine
  Grassmannian over a perfect local ring comes from a loop.
* `TauCeti.AffineGrassmannian.wittLoopToFlags_app_surjective`: every point of the affine flag
  variety over a perfect field comes from a loop.

## References

* X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*, Ann. of Math. 185
  (2017), §1.
-/

public section

open CategoryTheory Matrix TauCeti.CommAlgCat
open TauCeti.ProjectiveLattice

universe w u

namespace TauCeti.AffineGrassmannian

variable {p : ℕ} [Fact p.Prime] {k : Type u} [CommRing k] {n : ℕ}

local notation "𝕎" => WittVector p

variable (p k n) in
/-- **The Witt vector loop group of `GL_n`** on perfect `k`-algebras of characteristic `p`: it sends
`S` to the group `GL_n(W(S)[1/p])`. An abbreviation so that its values are groups of invertible
matrices. -/
noncomputable abbrev wittLoopGL : PerfectFpAlgCat.{w} p k ⥤ GrpCat.{w} where
  obj S := GrpCat.of (GL (Fin n) (Localization.Away (p : 𝕎 S.obj)))
  map {S T} φ := GrpCat.ofHom <| GeneralLinearGroup.map <|
    Localization.awayNatCastMap p (WittVector.map (φ.hom.hom : S.obj →+* T.obj))
  map_id S := by
    ext g i j
    simp [WittVector.map_id, Localization.awayNatCastMap_id]
  map_comp {S T U} φ ψ := by
    refine GrpCat.hom_ext (MonoidHom.ext fun g ↦ ?_)
    rw [ObjectProperty.FullSubcategory.comp_hom, CommAlgCat.hom_comp, AlgHom.comp_toRingHom,
      WittVector.map_comp, Localization.awayNatCastMap_comp, GeneralLinearGroup.map_comp]
    -- Composition in `GrpCat` is composition of homomorphisms.
    rfl

variable {S T : PerfectFpAlgCat.{w} p k}

/-- A map of perfect `k`-algebras acts on loops entrywise. -/
theorem wittLoopGL_map_apply (φ : S ⟶ T) (h : GL (Fin n) (Localization.Away (p : 𝕎 S.obj))) :
    (wittLoopGL p k n ⋙ forget GrpCat).map φ h = GeneralLinearGroup.map
      (Localization.awayNatCastMap p (WittVector.map (φ.hom.hom : S.obj →+* T.obj))) h :=
  (rfl)

variable (p k n) in
/-- **The projection from the loop group to the affine Grassmannian**, which sends a loop `h` over
`S` to the lattice `h W(S)ⁿ`. -/
noncomputable def wittLoopToLattice :
    wittLoopGL.{w} p k n ⋙ forget GrpCat ⟶ perfectAlgebraWittLatticeFunctor p n k where
  app S := ↾fun h : GL (Fin n) (Localization.Away (p : 𝕎 S.obj)) ↦
    h • standard (𝕎 S.obj) (Localization.Away (p : 𝕎 S.obj)) (Fin n)
  naturality _ _ φ := ConcreteCategory.hom_ext _ _ fun h ↦
    Eq.symm <| (perfectAlgebraWittLatticeFunctor_map_apply φ _).trans <|
      (awayNatCastBaseChange_GL_smul _ h _).trans
        (congrArg (_ • ·) (awayNatCastBaseChange_standard _))

/-- The value of `TauCeti.AffineGrassmannian.wittLoopToLattice` at a loop. -/
@[simp↓]
theorem wittLoopToLattice_app_apply (h : GL (Fin n) (Localization.Away (p : 𝕎 S.obj))) :
    (wittLoopToLattice p k n).app S h =
      h • standard (𝕎 S.obj) (Localization.Away (p : 𝕎 S.obj)) (Fin n) :=
  (rfl)

variable (p k n) in
/-- **The projection from the loop group to the affine flag variety**, which sends a loop `h` over
`S` to the translate by `h` of the standard chain of lattices. -/
noncomputable def wittLoopToFlags :
    wittLoopGL.{w} p k n ⋙ forget GrpCat ⟶ (wittFlags p k n).toFunctor where
  app S := ↾fun h : GL (Fin n) (Localization.Away (p : 𝕎 S.obj)) ↦
    ⟨fun i ↦ h • standardChain (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 S.obj)) i,
      mem_wittFlags_of_isStandardChain (isStandardChain_iff.2 ⟨h, fun _ ↦ rfl⟩)⟩
  naturality _ _ φ := ConcreteCategory.hom_ext _ _ fun h ↦
    Subtype.ext (pi_map_smul_standardChain φ h).symm

/-- The value of `TauCeti.AffineGrassmannian.wittLoopToFlags` at a loop, as a tuple of lattices. -/
@[simp↓]
theorem coe_wittLoopToFlags_app_apply (h : GL (Fin n) (Localization.Away (p : 𝕎 S.obj))) :
    ((wittLoopToFlags p k n).app S h).val = fun i ↦
      h • standardChain (IsLocalization.Away.algebraMap_isUnit
        (S := Localization.Away (p : 𝕎 S.obj)) (p : 𝕎 S.obj)) i :=
  (rfl)

/-- Every point of the affine Grassmannian over a perfect local ring comes from a loop. -/
theorem wittLoopToLattice_app_surjective [IsLocalRing S.obj] :
    Function.Surjective ((wittLoopToLattice p k n).app S) := by
  have : CharP S.obj p := S.property.charP_of_nontrivial
  intro (Λ : ProjectiveLattice (𝕎 S.obj) (Localization.Away (p : 𝕎 S.obj))
    (Fin n → Localization.Away (p : 𝕎 S.obj)))
  obtain ⟨h, hh⟩ := ProjectiveLattice.exists_GL_smul_standard_eq (Submonoid.powers (p : 𝕎 S.obj)) Λ
  exact ⟨h, (wittLoopToLattice_app_apply h).trans hh⟩

/-- Every point of the affine flag variety over a perfect field comes from a loop. -/
theorem wittLoopToFlags_app_surjective (hS : IsField S.obj) :
    Function.Surjective ((wittLoopToFlags p k n).app S) := by
  obtain ⟨K, _, _, _, _, _, rfl⟩ := PerfectFpAlgCat.exists_eq_mk_of_isField hS
  rintro ⟨Λ, hΛ⟩
  obtain ⟨h, hh⟩ := isStandardChain_iff.1 (mem_wittFlags_field_iff.1 hΛ)
  refine ⟨h, Subtype.ext ?_⟩
  rw [coe_wittLoopToFlags_app_apply]
  exact funext hh

end TauCeti.AffineGrassmannian
