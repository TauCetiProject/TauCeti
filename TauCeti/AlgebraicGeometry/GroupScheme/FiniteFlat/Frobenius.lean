/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Frobenius.Relative
public import TauCeti.AlgebraicGeometry.GroupScheme.FiniteFlat
import TauCeti.Algebra.AlgebraicGroup.Frobenius.Trivial
import TauCeti.AlgebraicGeometry.AffineGroupScheme.Frobenius
import TauCeti.AlgebraicGeometry.GroupScheme.FiniteFlat.Affine.KilledBy

/-!
# Relative Frobenius of finite locally free commutative group schemes

Over a scheme `S` of characteristic `p`, the relative Frobenius `G ⟶ G^{(p)}` of a finite locally
free commutative group scheme `G` is a homomorphism to its base change along the absolute Frobenius
of `S`, and it is natural in `G`.

If the relative Frobenius of `G` is trivial, then `G` is killed by `p`. Applied to the kernel of the
relative Frobenius of a smooth commutative group scheme, this is what makes multiplication by `p`
factor through the relative Frobenius (`CategoryTheory.CommGrp.verschiebung`). As for Deligne's
theorem on the rank (`TauCeti.AlgebraicGeometry.GroupScheme.KilledByRank`), the statement is local
on the base, and over an affine base it is an identity in the coordinate Hopf algebra, whose
relative Frobenius is trivial by `TauCeti.relativeFrobeniusGrpHom_hopfSpec_eq_zero_iff`; the
identity is
`TauCeti.AlgHom.convPow_eq_one_of_toConv_relativeFrobeniusBialgHom_eq_one`.

## Main definitions

* `FiniteFlatCommGroupScheme.relativeFrobenius`: the relative Frobenius `G ⟶ G^{(p)}`.

## Main results

* `FiniteFlatCommGroupScheme.relativeFrobenius_naturality`: homomorphisms commute with it.
* `FiniteFlatCommGroupScheme.pow_eq_one_of_relativeFrobeniusGrpHom_eq_zero`: if it is trivial, then
  `G` is killed by `p`.

## References

* R. Pink, *Finite group schemes*, lecture notes, ETH Zürich, 2004/05, §14.
* M. Demazure and A. Grothendieck, *Schémas en groupes (SGA 3)*, Exposé VII_A, §4.
* The Stacks Project, chapter Varieties, section Frobenii.
-/

public section

open CategoryTheory Limits AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj

universe u

namespace TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme

variable {S : Scheme.{u}} (G : FiniteFlatCommGroupScheme S) {H : FiniteFlatCommGroupScheme S}
  (p : ℕ) [Fact p.Prime] (hS : (p : Γ(S, ⊤)) = 0)

/-- **The relative Frobenius `G ⟶ G^{(p)}`** of a finite locally free commutative group scheme over
a scheme of characteristic `p`. -/
noncomputable def relativeFrobenius : G ⟶ G.baseChange (S.frobenius p hS) :=
  homMk (S.relativeFrobeniusGrpHom p hS (Grp.mk G.toOver) ≫
    eqToHom (G.grpMk_baseChange (S.frobenius p hS)).symm)

/-- The relative Frobenius of `G` is that of its underlying group scheme. -/
@[simp]
theorem relativeFrobenius_hom :
    (G.relativeFrobenius p hS).hom = S.relativeFrobeniusGrpHom p hS (Grp.mk G.toOver) ≫
      eqToHom (G.grpMk_baseChange (S.frobenius p hS)).symm :=
  (rfl)

/-- Read on group objects, through `grpMk_baseChange`, the relative Frobenius of `G` is the relative
Frobenius of its underlying group scheme. -/
theorem relativeFrobenius_hom_comp_eqToHom :
    (G.relativeFrobenius p hS).hom ≫ eqToHom (G.grpMk_baseChange (S.frobenius p hS)) =
      S.relativeFrobeniusGrpHom p hS (Grp.mk G.toOver) := by
  rw [relativeFrobenius_hom, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

variable {G}

/-- Every homomorphism of finite locally free commutative group schemes commutes with the relative
Frobenius. -/
@[reassoc]
theorem relativeFrobenius_naturality (f : G ⟶ H) :
    f ≫ H.relativeFrobenius p hS =
      G.relativeFrobenius p hS ≫ (baseChangeFunctor (S.frobenius p hS)).map f := by
  ext1
  simp [Scheme.relativeFrobeniusGrpHom_naturality_assoc]

/-! ### Group schemes with trivial Frobenius -/

/-- The case of an affine base of `pow_eq_one_of_relativeFrobeniusGrpHom_eq_zero`. -/
private theorem pow_eq_one_of_relativeFrobeniusGrpHom_eq_zero_of_isAffine {R : CommRingCat.{u}}
    (G : FiniteFlatCommGroupScheme (Spec R)) (p : ℕ) [Fact p.Prime] (hS : (p : Γ(Spec R, ⊤)) = 0)
    (h : (Spec R).relativeFrobeniusGrpHom p hS (Grp.mk G.toOver) = 0) : (𝟙 G.toOver) ^ p = 1 := by
  let G' := (toAffine R).obj G
  let H := FiniteLocallyFreeCommAffineGroupSchemeCat.coordinateHopfAlgebra R G'
  -- `G` is the Hopf spectrum of its coordinate Hopf algebra `H`.
  let e : (hopfSpec (CommRingCat.of R)).obj (op H.obj) ≅ Grp.mk G.toOver :=
    FiniteLocallyFreeCommAffineGroupSchemeCat.hopfSpecCoordinateHopfAlgebraGrpIso R G'
  have hR : (p : R) = 0 := by simpa using congr((Scheme.ΓSpecIso R).hom $hS)
  -- `Spec R` is `Spec (CommRingCat.of R)`, the base of the Hopf spectrum, by eta for `R`
  have hH := (relativeFrobeniusGrpHom_hopfSpec_eq_zero_iff (H := H) hR).1
    (Scheme.relativeFrobeniusGrpHom_eq_zero_of_mono e.hom
      ((congrArg (e.hom ≫ ·) h).trans comp_zero))
  -- the coordinate Hopf algebra is an algebra over `R`, which is `CommRingCat.of R` by eta
  exact pow_eq_one_of_toConv_id_coordinateHopfAlgebra_pow_eq_one G
    (AlgHom.convPow_eq_one_of_toConv_relativeFrobeniusBialgHom_eq_one hH _) _

/-- **A finite locally free commutative group scheme with trivial Frobenius is killed by `p`.** Let
`G` be a finite locally free commutative group scheme over a scheme `S` in which the prime `p`
vanishes. If the relative Frobenius `G ⟶ G^{(p)}` is trivial, then `x ^ p = 1` for every point
`x : X ⟶ G` over `S`. -/
theorem pow_eq_one_of_relativeFrobeniusGrpHom_eq_zero {S : Scheme.{u}}
    (G : FiniteFlatCommGroupScheme S) {p : ℕ} [Fact p.Prime] {hS : (p : Γ(S, ⊤)) = 0}
    (h : S.relativeFrobeniusGrpHom p hS (Grp.mk G.toOver) = 0) {X : Over S} (x : X ⟶ G.toOver) :
    x ^ p = 1 := by
  refine Grp.pow_eq_one_of_openCover (Grp.mk G.toOver) S.affineCover (fun i ↦ ?_) x
  rw [← G.grpMk_baseChange (S.affineCover.f i)]
  let f := S.affineCover.f i
  refine pow_eq_one_of_relativeFrobeniusGrpHom_eq_zero_of_isAffine (G.baseChange f) p
    (Scheme.natCast_eq_zero_of_hom f hS) ?_
  -- the member `S.affineCover.X i` of the affine cover is a spectrum by construction
  exact (congrArg (fun K ↦ (S.affineCover.X i).relativeFrobeniusGrpHom p _ K = 0)
    (G.grpMk_baseChange f)).mpr (Scheme.Hom.relativeFrobeniusGrpHom_pullback_eq_zero f h)

end TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme
