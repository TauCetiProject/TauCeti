/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.AbelianScheme.Isogeny.Degree
public import TauCeti.AlgebraicGeometry.AbelianScheme.RelativeDimension
public import TauCeti.AlgebraicGeometry.Frobenius.Relative
import TauCeti.AlgebraicGeometry.Frobenius.Smooth
import TauCeti.AlgebraicGeometry.Frobenius.UniversalHomeomorphism

/-!
# Relative Frobenius of abelian schemes

Relative Frobenius is a homomorphism from an abelian scheme in characteristic `p` to its
base change along Frobenius on the base. It is an isogeny, and the rank of its scheme-theoretic
kernel at a base point `s` is `p` raised to the dimension of the fibre at `s`.

## Main declarations

* `relativeFrobenius`, with `toGrpFunctor_map_relativeFrobenius`,
  `toOverHom_relativeFrobenius_left` and `toOverHom_relativeFrobenius`: the group homomorphism
  and its underlying maps.
* `relativeFrobenius_naturality`: relative Frobenius commutes with homomorphisms.
* `isIsogeny_relativeFrobenius`, `finrank_relativeFrobenius` and `degree_relativeFrobenius`:
  the isogeny property and its pointwise rank and degree formulas.

## References

* The Stacks Project, Tag 0CC6, for the rank of the relative Frobenius of a smooth morphism.
-/

public section

open CategoryTheory Limits _root_.AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.AbelianScheme

variable {S : Scheme.{u}} (A : AbelianScheme S) (p : ℕ) [Fact p.Prime]
  (hS : (p : Γ(S, ⊤)) = 0)

/-- Relative Frobenius, as a homomorphism from an abelian scheme to its canonical twist. -/
noncomputable def relativeFrobenius : A ⟶ A.baseChange (S.frobenius p hS) :=
  InducedCategory.homMk (S.relativeFrobeniusGrpHom p hS (Grp.mk A.toOver))

/-- The image of relative Frobenius under the group-scheme functor. -/
@[simp]
theorem toGrpFunctor_map_relativeFrobenius :
    toGrpFunctor.map (A.relativeFrobenius p hS) =
      S.relativeFrobeniusGrpHom p hS (Grp.mk A.toOver) :=
  (rfl)

/-- The underlying scheme morphism is the canonical relative Frobenius over the base. -/
@[simp]
theorem toOverHom_relativeFrobenius_left :
    (toOverHom (A.relativeFrobenius p hS)).left = A.toOver.hom.relativeFrobenius p hS := by
  rw [← toGrpFunctor_map_hom_hom, toGrpFunctor_map_relativeFrobenius,
    Scheme.relativeFrobeniusGrpHom_hom_hom_left]

/-- The morphism over the base is the corresponding component of relative Frobenius. -/
theorem toOverHom_relativeFrobenius :
    toOverHom (A.relativeFrobenius p hS) = (S.relativeFrobeniusNatTrans p hS).app A.toOver :=
  Over.OverMorphism.ext ((A.toOverHom_relativeFrobenius_left p hS).trans
    (Scheme.relativeFrobeniusNatTrans_app_left S p hS A.toOver).symm)

/-- Relative Frobenius of abelian schemes is natural in homomorphisms. -/
@[reassoc]
theorem relativeFrobenius_naturality {B : AbelianScheme S} (f : A ⟶ B) :
    A.relativeFrobenius p hS ≫ (baseChangeFunctor (S.frobenius p hS)).map f =
      f ≫ B.relativeFrobenius p hS := by
  refine toOverHom_injective ((toOverHom_comp _ _).trans (Eq.trans ?_ (toOverHom_comp _ _).symm))
  calc
    _ = (S.relativeFrobeniusNatTrans p hS).app A.toOver ≫
        (Over.pullback (S.frobenius p hS)).map (toOverHom f) :=
      congrArg₂ (· ≫ ·) (A.toOverHom_relativeFrobenius p hS)
        (toOverHom_baseChangeFunctor_map _ f)
    _ = toOverHom f ≫ (S.relativeFrobeniusNatTrans p hS).app B.toOver :=
      ((S.relativeFrobeniusNatTrans p hS).naturality (toOverHom f)).symm
    _ = _ := congrArg (toOverHom f ≫ ·) (B.toOverHom_relativeFrobenius p hS).symm

/-- The relative Frobenius of an abelian scheme is a finite flat surjective homomorphism. -/
theorem isIsogeny_relativeFrobenius : IsIsogeny (A.relativeFrobenius p hS) := by
  apply (isIsogeny_iff_isFinite_and_surjective _).2
  have hFinite := Scheme.Hom.isFinite_relativeFrobenius_of_smooth A.toOver.hom hS
  have hHomeo := Scheme.Hom.isUniversalHomeomorphism_relativeFrobenius A.toOver.hom p hS
  have hSurj : Surjective (A.toOver.hom.relativeFrobenius p hS) :=
    Surjective.of_universally_isHomeomorph hHomeo.universally_isHomeomorph
  rw [toOverHom_relativeFrobenius_left]
  exact ⟨hFinite, hSurj⟩

/-- At a point over `s`, the rank of relative Frobenius is `p` to the dimension of the fibre. -/
theorem finrank_relativeFrobenius
    (x : ↥(pullback A.toOver.hom (S.frobenius p hS))) :
    (A.toOver.hom.relativeFrobenius p hS).finrank x =
      p ^ A.relativeDimension (pullback.snd A.toOver.hom (S.frobenius p hS) x) := by
  let s := pullback.snd A.toOver.hom (S.frobenius p hS) x
  have : SmoothOfRelativeDimension (A.relativeDimension s)
      (pullback.snd A.toOver.hom (S.fromSpecResidueField s)) :=
    A.smoothOfRelativeDimension_baseChange_fromSpecResidueField s
  exact A.toOver.hom.finrank_relativeFrobenius_of_smoothOfRelativeDimension_fromSpecResidueField
    hS s (A.relativeDimension s) x rfl

/-- The fibrewise rank as a function on the relative Frobenius target. Stating the
function equation avoids matching definitionally equal representations of its point type. -/
@[simp]
theorem finrank_relativeFrobenius_eq :
    (A.toOver.hom.relativeFrobenius p hS).finrank =
      fun x ↦ p ^ A.relativeDimension (pullback.snd A.toOver.hom (S.frobenius p hS) x) :=
  funext (A.finrank_relativeFrobenius p hS)

/-- The rank of the underlying relative Frobenius morphism on the abelian-scheme twist. -/
@[simp↓]
theorem finrank_toOverHom_relativeFrobenius :
    (toOverHom (A.relativeFrobenius p hS)).left.finrank =
      fun x ↦ p ^ A.relativeDimension (pullback.snd A.toOver.hom (S.frobenius p hS) x) :=
  (congrArg Scheme.Hom.finrank (A.toOverHom_relativeFrobenius_left p hS)).trans
    (A.finrank_relativeFrobenius_eq p hS)

/-- The rank of the scheme-theoretic kernel at `s` is `p ^ A.relativeDimension s`. -/
@[simp↓]
theorem degree_relativeFrobenius (s : S) :
    GroupScheme.degree (toGrpFunctor.map (A.relativeFrobenius p hS)) s =
      p ^ A.relativeDimension s := by
  let B := A.baseChange (S.frobenius p hS)
  have h := A.isIsogeny_relativeFrobenius p hS
  have he : B.toOver.hom (B.zeroSection s) = s :=
    congrArg (fun φ : S ⟶ S ↦ φ s) B.zeroSection_comp_toOver_hom
  calc
    _ = GroupScheme.degree (toGrpFunctor.map (A.relativeFrobenius p hS))
        (B.toOver.hom (B.zeroSection s)) := congrArg _ he.symm
    _ = (toOverHom (A.relativeFrobenius p hS)).left.finrank (B.zeroSection s) :=
      (h.finrank_left_eq_degree (B.zeroSection s)).symm
    _ = p ^ A.relativeDimension (B.toOver.hom (B.zeroSection s)) :=
      congrFun (A.finrank_toOverHom_relativeFrobenius p hS) (B.zeroSection s)
    _ = _ := congrArg (fun z ↦ p ^ A.relativeDimension z) he

end TauCeti.AlgebraicGeometry.AbelianScheme
