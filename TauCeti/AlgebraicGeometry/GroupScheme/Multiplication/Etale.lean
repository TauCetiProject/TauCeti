/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Multiplication.Unramified
public import TauCeti.AlgebraicGeometry.Morphisms.Etale.FormallyEtale
import TauCeti.AlgebraicGeometry.Morphisms.FormallySmooth.Lift.Sheaf
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.CategoryTheory.Comma.Over

/-!
# Étale multiplication on smooth commutative group schemes

When an integer is invertible on the base, multiplication by that integer on a smooth
commutative group scheme is étale. Across a first-order thickening, the correction to any
local lift is the unique integer root of the discrepancy in the reduction kernel. A flat
group scheme, locally of finite presentation, that is killed by an integer invertible on the base
is itself étale (`TauCeti.GroupScheme.etale_hom_of_id_zpow_eq_one`).

## References

* [Stacks Project, Lemma 39.9.9](https://stacks.math.columbia.edu/tag/0BFH), the special case of
  nonzero abelian varieties over a field.
* [Stacks Project, Tag 02HM](https://stacks.math.columbia.edu/tag/02HM), the infinitesimal
  criterion.
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open Opposite TopologicalSpace
open scoped CategoryTheory.Obj CategoryTheory.MonObj

namespace TauCeti.GroupScheme

open TauCeti.AlgebraicGeometry

universe u

/-- Multiplication by an invertible integer is formally étale if the group structure map
induces formally smooth ring maps on affine charts. -/
theorem formallyEtale_zpow_id_left_of_formallySmooth_appLE_of_isUnit {S : Scheme.{u}}
    (G : Over S) [CommGrpObj G]
    (hG : ∀ (W : S.Opens) (V : G.left.Opens), IsAffineOpen W → IsAffineOpen V →
      ∀ e : V ≤ G.hom ⁻¹ᵁ W, (G.hom.appLE W V e).hom.FormallySmooth)
    {n : ℤ} (hn : IsUnit (n : Γ(S, ⊤))) :
    FormallyEtale (𝟙 G ^ n).left := by
  let f := (𝟙 G ^ n).left
  have : FormallyUnramified f := formallyUnramified_zpow_id_left_of_isUnit G hn
  refine (formallyEtale_iff f).mpr ⟨⟨?_⟩, inferInstance⟩
  intro T T' _ i _ x y w
  have hbase : x ≫ G.hom = i ≫ y ≫ G.hom := (𝟙 G ^ n).comp_hom_eq_of_comm w
  have hw (U : T'.Opens) :
      ((i ⁻¹ᵁ U).ι ≫ x) ≫ f = i ∣_ U ≫ U.ι ≫ y := by
    rw [Category.assoc, w, morphismRestrict_ι_assoc]
  have hlocal (t : T') : ∃ U : T'.Opens, t ∈ U ∧ Nonempty ((liftPresheaf i x f y).obj (op U)) := by
    obtain ⟨U, ht, hb⟩ := exists_thickeningLift_restrict_of_formallySmooth_appLE
      (i := i) (a := x) (f := G.hom) (IsFirstOrderThickening.isNilpotent_ker i)
      hG (y ≫ G.hom) hbase t
    rw [← Category.assoc] at hb
    obtain ⟨b⟩ := hb
    exact ⟨U, ht, (nonempty_and_subsingleton_thickeningLift_zpow (i ∣_ U) G hn _ _ (hw U) b).1⟩
  obtain ⟨⟨l⟩, -⟩ := ThickeningLift.nonempty_and_subsingleton_of_locally_nonempty hlocal
    (fun _ ↦ inferInstance)
  exact ⟨l.hom, l.comp_hom, l.hom_comp⟩

/-- Multiplication by an integer invertible on the base of a formally smooth commutative group
scheme is formally étale. -/
theorem formallyEtale_zpow_id_left_of_isUnit {S : Scheme.{u}} (G : Over S) [CommGrpObj G]
    [FormallySmooth G.hom] {n : ℤ} (hn : IsUnit (n : Γ(S, ⊤))) :
    FormallyEtale (𝟙 G ^ n).left :=
  formallyEtale_zpow_id_left_of_formallySmooth_appLE_of_isUnit G
    (fun _ _ hW hV e ↦ G.hom.formallySmooth_appLE hW hV e) hn

/-- Multiplication by an integer invertible on the base of a smooth commutative group
scheme is étale. -/
theorem etale_zpow_id_left_of_isUnit {S : Scheme.{u}} (G : Over S) [CommGrpObj G]
    [Smooth G.hom] {n : ℤ} (hn : IsUnit (n : Γ(S, ⊤))) :
    Etale (𝟙 G ^ n).left := by
  have := formallyEtale_zpow_id_left_of_formallySmooth_appLE_of_isUnit G
    (fun _ _ hW hV e ↦ (G.hom.smooth_appLE hW hV e).formallySmooth) hn
  exact etale_left_of_formallyEtale _

/-- **A flat group scheme, locally of finite presentation, that is killed by an integer invertible
on the base is étale.** It need not be commutative. -/
theorem etale_hom_of_id_zpow_eq_one {S : Scheme.{u}} (G : Over S) [GrpObj G] [Flat G.hom]
    [LocallyOfFinitePresentation G.hom] {n : ℤ} (hn : IsUnit (n : Γ(S, ⊤))) (hG : 𝟙 G ^ n = 1) :
    Etale G.hom :=
  have := formallyUnramified_hom_of_id_zpow_eq_one G hn hG
  .of_formallyUnramified_of_flat _

/-- Multiplication by an integer nonzero in the ground field of a smooth commutative group
scheme is étale. -/
theorem etale_zpow_id_left_of_intCast_ne_zero {K : Type u} [Field K]
    (G : CommGrp (Over (Spec (.of K)))) [Smooth G.X.hom] {n : ℤ} (hn : (n : K) ≠ 0) :
    Etale (𝟙 G.X ^ n).left :=
  etale_zpow_id_left_of_isUnit G.X
    ((CommRingCat.isUnit_intCast_ΓSpec_iff (.of K) n).2 (isUnit_iff_ne_zero.mpr hn))

end TauCeti.GroupScheme
