/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.Basic
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono

/-!
# Loop groups and extension of the base ring

Let `G` be the affine group over a commutative ring `k` with coordinate Hopf algebra `H`, and let
`K` be a commutative `k`-algebra. The base change `G_K` has coordinate Hopf algebra `K ⊗[k] H`. For
a commutative `K`-algebra `R`, the loops `G_K(R⸨t⸩)` of `G_K` over `R` are the loops `G(R⸨t⸩)` of
`G` over the `k`-algebra underlying `R`, because the points of `G_K` in a `K`-algebra are the points
of `G` in the underlying `k`-algebra (`TauCeti.AlgHom.baseChangePointsMulEquiv`). The same holds for
the positive loops `G(R⟦t⟧)`, and the two identifications are compatible with the inclusion of
positive loops into loops.

Laurent series over `R` carry their coefficientwise algebra structures `HahnSeries.instAlgebra`
over `k` and over `K`, as in `TauCeti.HopfAlgebra.loopGroup`.

## Main declarations

* `TauCeti.HopfAlgebra.loopGroupBaseChangeIso`: the isomorphism `LG(R) ≅ L(G_K)(R)`, natural in
  the commutative `K`-algebra `R`.
* `TauCeti.HopfAlgebra.positiveLoopGroupBaseChangeIso`: the same for positive loops.

## Main results

* `TauCeti.HopfAlgebra.loopGroupBaseChangeIso_hom_app_positiveLoopToLoop_app`: compatibility with
  the inclusion of positive loops into loops.
* `TauCeti.HopfAlgebra.loopGroupBaseChangeIso_hom_app_mem_range_iff`: a loop of `G` is positive
  exactly when the corresponding loop of `G_K` is.
* `CommHopfAlgCat.Hom.loopGroupBaseChangeIso_hom_app_loopGroupFunctor_map_app` and
  `CommHopfAlgCat.Hom.positiveLoopGroupBaseChangeIso_hom_app_positiveLoopGroupFunctor_map_app`:
  naturality in `G`.
-/

public section

open CategoryTheory WithConv PowerSeries LaurentSeries
open scoped TensorProduct

universe u u' v w

-- The coefficientwise `k`-algebra structure on Laurent series, as in `loopGroup`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.HopfAlgebra

variable (k : Type u) [CommRing k] (K : Type u') [CommRing K] [Algebra k K]
  (H : Type v) [Semiring H] [_root_.HopfAlgebra k H]

variable {k K H} in
/-- Base change of points commutes with post-composition by a `K`-algebra map `φ`, where `ψ` is `φ`
regarded as a map of `k`-algebras. -/
private theorem baseChangePointsMulEquiv_mapValue_of_restrictScalars_eq {A B : Type*}
    [CommRing A] [Algebra k A] [Algebra K A] [IsScalarTower k K A]
    [CommRing B] [Algebra k B] [Algebra K B] [IsScalarTower k K B]
    {φ : A →ₐ[K] B} {ψ : A →ₐ[k] B} (h : φ.restrictScalars k = ψ) (g : WithConv (H →ₐ[k] A)) :
    AlgHom.baseChangePointsMulEquiv (K := K) (AlgHom.mapValue ψ g) =
      AlgHom.mapValue φ (AlgHom.baseChangePointsMulEquiv (K := K) g) := by
  subst h
  exact (AlgHom.mapValue_baseChangePointsMulEquiv φ g).symm

-- The naturality proofs of the two isomorphisms below unfold the maps of the functors by
-- `loopGroup_map_apply` and `positiveLoopGroup_map_apply`. What remains definitional is that the
-- component at `R` is `AlgHom.baseChangePointsMulEquiv` and that the composite with
-- `CommAlgCat.restrictScalars` is evaluated at the `k`-algebra underlying `R`. Because the types in
-- the goal match those of the lemmas only up to this unfolding, `rw` fails, and the lemmas are
-- composed with `trans` instead.

/-- **Loop groups commute with base change.** For a commutative `K`-algebra `R`, the loops of `G`
over the `k`-algebra underlying `R` are the loops of `G_K` over `R`. -/
noncomputable def loopGroupBaseChangeIso :
    CommAlgCat.restrictScalars.{max u' w} (algebraMap k K) ⋙ loopGroup.{u, v, max u' w} k H ≅
      loopGroup.{u', max u' v, max u' w} K (K ⊗[k] H) :=
  NatIso.ofComponents
    (fun R ↦
      letI : Algebra k R := Algebra.compHom R (algebraMap k K)
      haveI : IsScalarTower k K R := .of_algebraMap_eq' rfl
      (AlgHom.baseChangePointsMulEquiv (k := k) (K := K) (A := H) (R := R⸨X⸩)).toGrpIso)
    fun {R S} f ↦ by
      let : Algebra k R := Algebra.compHom R (algebraMap k K)
      have : IsScalarTower k K R := .of_algebraMap_eq' rfl
      let : Algebra k S := Algebra.compHom S (algebraMap k K)
      have : IsScalarTower k K S := .of_algebraMap_eq' rfl
      ext g
      have hf : (HahnSeries.mapAlgHom (Γ := ℤ) f.hom).restrictScalars k =
          HahnSeries.mapAlgHom (f.hom.restrictScalars k) := by ext; simp
      exact (congrArg (AlgHom.baseChangePointsMulEquiv (k := k) (K := K) (A := H) (R := S⸨X⸩))
        (loopGroup_map_apply k H ((CommAlgCat.restrictScalars (algebraMap k K)).map f) g)).trans
          ((baseChangePointsMulEquiv_mapValue_of_restrictScalars_eq hf g).trans
            (loopGroup_map_apply K (K ⊗[k] H) f _).symm)

/-- **Positive loop groups commute with base change.** For a commutative `K`-algebra `R`, the
positive loops of `G` over the `k`-algebra underlying `R` are the positive loops of `G_K` over
`R`. -/
noncomputable def positiveLoopGroupBaseChangeIso :
    CommAlgCat.restrictScalars.{max u' w} (algebraMap k K) ⋙
        positiveLoopGroup.{u, v, max u' w} k H ≅
      positiveLoopGroup.{u', max u' v, max u' w} K (K ⊗[k] H) :=
  NatIso.ofComponents
    (fun R ↦
      letI : Algebra k R := Algebra.compHom R (algebraMap k K)
      haveI : IsScalarTower k K R := .of_algebraMap_eq' rfl
      (AlgHom.baseChangePointsMulEquiv (k := k) (K := K) (A := H) (R := R⟦X⟧)).toGrpIso)
    fun {R S} f ↦ by
      let : Algebra k R := Algebra.compHom R (algebraMap k K)
      have : IsScalarTower k K R := .of_algebraMap_eq' rfl
      let : Algebra k S := Algebra.compHom S (algebraMap k K)
      have : IsScalarTower k K S := .of_algebraMap_eq' rfl
      ext g
      have hf : (PowerSeries.mapAlgHom f.hom).restrictScalars k =
          PowerSeries.mapAlgHom (f.hom.restrictScalars k) := by
        ext; simp [PowerSeries.mapAlgHom_apply]
      exact (congrArg (AlgHom.baseChangePointsMulEquiv (k := k) (K := K) (A := H) (R := S⟦X⟧))
        (positiveLoopGroup_map_apply k H
          ((CommAlgCat.restrictScalars (algebraMap k K)).map f) g)).trans
          ((baseChangePointsMulEquiv_mapValue_of_restrictScalars_eq hf g).trans
            (positiveLoopGroup_map_apply K (K ⊗[k] H) f _).symm)

-- The four evaluation lemmas below spell out the source and target of the component `app R`:
-- `simp` rewrites the objects of the composite functors in its type by `Functor.comp_obj`, so
-- with the types left implicit the left-hand sides are not in simp normal form and the lemmas
-- never fire.

/-- The loop of `G_K` corresponding to a loop `g` of `G` sends `s ⊗ h` to `s • g(h)`. -/
@[simp]
theorem loopGroupBaseChangeIso_hom_app_apply_tmul (R : CommAlgCat.{max u' w} K)
    (g : (loopGroup k H).obj (CommAlgCat.restrictScalarsObj (algebraMap k K) R))
    (s : K) (h : H) :
    dsimp% (ConcreteCategory.hom
        (X := (loopGroup k H).obj (CommAlgCat.restrictScalarsObj (algebraMap k K) R))
        (Y := (loopGroup K (K ⊗[k] H)).obj R)
        ((loopGroupBaseChangeIso k K H).hom.app R) g).ofConv (s ⊗ₜ[k] h) =
      HSMul.hSMul (β := R⸨X⸩) s (g.ofConv h) :=
  letI : Algebra k R := Algebra.compHom R (algebraMap k K)
  haveI : IsScalarTower k K R := .of_algebraMap_eq' rfl
  AlgHom.baseChangePointsMulEquiv_apply_tmul (k := k) (K := K) (A := H) (R := R⸨X⸩) g s h

/-- The loop of `G` corresponding to a loop `g` of `G_K` sends `h` to `g(1 ⊗ h)`. -/
@[simp]
theorem loopGroupBaseChangeIso_inv_app_apply (R : CommAlgCat.{max u' w} K)
    (g : (loopGroup K (K ⊗[k] H)).obj R) (h : H) :
    dsimp% (ConcreteCategory.hom (X := (loopGroup K (K ⊗[k] H)).obj R)
        (Y := (loopGroup k H).obj (CommAlgCat.restrictScalarsObj (algebraMap k K) R))
        ((loopGroupBaseChangeIso k K H).inv.app R) g).ofConv h = g.ofConv (1 ⊗ₜ[k] h) :=
  letI : Algebra k R := Algebra.compHom R (algebraMap k K)
  haveI : IsScalarTower k K R := .of_algebraMap_eq' rfl
  AlgHom.baseChangePointsMulEquiv_symm_apply (k := k) (K := K) (A := H) (R := R⸨X⸩) g h

/-- The positive loop of `G_K` corresponding to a positive loop `g` of `G` sends `s ⊗ h` to
`s • g(h)`. -/
@[simp]
theorem positiveLoopGroupBaseChangeIso_hom_app_apply_tmul (R : CommAlgCat.{max u' w} K)
    (g : (positiveLoopGroup k H).obj (CommAlgCat.restrictScalarsObj (algebraMap k K) R))
    (s : K) (h : H) :
    dsimp% (ConcreteCategory.hom
        (X := (positiveLoopGroup k H).obj (CommAlgCat.restrictScalarsObj (algebraMap k K) R))
        (Y := (positiveLoopGroup K (K ⊗[k] H)).obj R)
        ((positiveLoopGroupBaseChangeIso k K H).hom.app R) g).ofConv (s ⊗ₜ[k] h) =
      HSMul.hSMul (β := R⟦X⟧) s (g.ofConv h) :=
  letI : Algebra k R := Algebra.compHom R (algebraMap k K)
  haveI : IsScalarTower k K R := .of_algebraMap_eq' rfl
  AlgHom.baseChangePointsMulEquiv_apply_tmul (k := k) (K := K) (A := H) (R := R⟦X⟧) g s h

/-- The positive loop of `G` corresponding to a positive loop `g` of `G_K` sends `h` to
`g(1 ⊗ h)`. -/
@[simp]
theorem positiveLoopGroupBaseChangeIso_inv_app_apply (R : CommAlgCat.{max u' w} K)
    (g : (positiveLoopGroup K (K ⊗[k] H)).obj R) (h : H) :
    dsimp% (ConcreteCategory.hom (X := (positiveLoopGroup K (K ⊗[k] H)).obj R)
        (Y := (positiveLoopGroup k H).obj (CommAlgCat.restrictScalarsObj (algebraMap k K) R))
        ((positiveLoopGroupBaseChangeIso k K H).inv.app R) g).ofConv h = g.ofConv (1 ⊗ₜ[k] h) :=
  letI : Algebra k R := Algebra.compHom R (algebraMap k K)
  haveI : IsScalarTower k K R := .of_algebraMap_eq' rfl
  AlgHom.baseChangePointsMulEquiv_symm_apply (k := k) (K := K) (A := H) (R := R⟦X⟧) g h

/-- The base change isomorphisms of loops and of positive loops are compatible with the inclusion of
positive loops into loops. -/
theorem loopGroupBaseChangeIso_hom_app_positiveLoopToLoop_app (R : CommAlgCat.{max u' w} K)
    (g : (positiveLoopGroup k H).obj (CommAlgCat.restrictScalarsObj (algebraMap k K) R)) :
    (loopGroupBaseChangeIso k K H).hom.app R
        ((positiveLoopToLoop k H).app (CommAlgCat.restrictScalarsObj (algebraMap k K) R) g) =
      (positiveLoopToLoop K (K ⊗[k] H)).app R
        ((positiveLoopGroupBaseChangeIso k K H).hom.app R g) := by
  let : Algebra k R := Algebra.compHom R (algebraMap k K)
  have : IsScalarTower k K R := .of_algebraMap_eq' rfl
  have hι : (HahnSeries.ofPowerSeriesAlg (A := R) ℤ K).restrictScalars k =
      HahnSeries.ofPowerSeriesAlg ℤ k := by ext; simp
  exact (congrArg _ (positiveLoopToLoop_app_apply k H _ g)).trans
    ((baseChangePointsMulEquiv_mapValue_of_restrictScalars_eq hι g).trans
      (positiveLoopToLoop_app_apply K (K ⊗[k] H) R _).symm)

/-- A loop of `G` is positive exactly when the corresponding loop of `G_K` is. -/
theorem loopGroupBaseChangeIso_hom_app_mem_range_iff (R : CommAlgCat.{max u' w} K)
    (g : (loopGroup k H).obj (CommAlgCat.restrictScalarsObj (algebraMap k K) R)) :
    (loopGroupBaseChangeIso k K H).hom.app R g ∈
        ((positiveLoopToLoop K (K ⊗[k] H)).app R).hom.range ↔
      g ∈ ((positiveLoopToLoop k H).app
        (CommAlgCat.restrictScalarsObj (algebraMap k K) R)).hom.range := by
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨m, rfl⟩ := (ConcreteCategory.bijective_of_isIso
      ((positiveLoopGroupBaseChangeIso k K H).hom.app R)).2 n
    exact ⟨m, (ConcreteCategory.bijective_of_isIso ((loopGroupBaseChangeIso k K H).hom.app R)).1
      ((loopGroupBaseChangeIso_hom_app_positiveLoopToLoop_app k K H R m).trans hn)⟩
  · rintro ⟨m, rfl⟩
    exact ⟨_, (loopGroupBaseChangeIso_hom_app_positiveLoopToLoop_app k K H R m).symm⟩

end TauCeti.HopfAlgebra

namespace CommHopfAlgCat.Hom

open TauCeti TauCeti.HopfAlgebra

/-- The base change isomorphism of loop groups is natural in the group: for a morphism `φ : H ⟶ L`
of commutative Hopf algebras, it intertwines composition of loops with `φ` and with the scalar
extension of `φ`. -/
theorem loopGroupBaseChangeIso_hom_app_loopGroupFunctor_map_app {k : Type u} [CommRing k]
    {K : Type u'} [CommRing K] [Algebra k K] {H L : CommHopfAlgCat.{v} k} (φ : H ⟶ L)
    (R : CommAlgCat.{max u' w} K)
    (g : (loopGroup k L).obj (CommAlgCat.restrictScalarsObj (algebraMap k K) R)) :
    (loopGroupBaseChangeIso k K H).hom.app R
        (((TauCeti.CommHopfAlgCat.loopGroupFunctor k).map φ.op).app
          (CommAlgCat.restrictScalarsObj (algebraMap k K) R) g) =
      ((TauCeti.CommHopfAlgCat.loopGroupFunctor K).map
        (TauCeti.CommHopfAlgCat.baseChangeMap (K := K) φ).op).app R
          ((loopGroupBaseChangeIso k K L).hom.app R g) := by
  let : Algebra k R := Algebra.compHom R (algebraMap k K)
  have : IsScalarTower k K R := .of_algebraMap_eq' rfl
  -- `loopGroupFunctor_map_app_apply` turns both functor maps into `BialgHom.mapDomain`.
  exact (congrArg _ (TauCeti.CommHopfAlgCat.loopGroupFunctor_map_app_apply k φ.op _ g)).trans
    ((BialgHom.baseChangePointsMulEquiv_mapDomain (K := K) (R := R⸨X⸩) φ.hom g).trans
      (TauCeti.CommHopfAlgCat.loopGroupFunctor_map_app_apply K
        (TauCeti.CommHopfAlgCat.baseChangeMap (K := K) φ).op R _).symm)

/-- The base change isomorphism of positive loop groups is natural in the group: for a morphism
`φ : H ⟶ L` of commutative Hopf algebras, it intertwines composition of positive loops with `φ` and
with the scalar extension of `φ`. -/
theorem positiveLoopGroupBaseChangeIso_hom_app_positiveLoopGroupFunctor_map_app {k : Type u}
    [CommRing k] {K : Type u'} [CommRing K] [Algebra k K] {H L : CommHopfAlgCat.{v} k} (φ : H ⟶ L)
    (R : CommAlgCat.{max u' w} K)
    (g : (positiveLoopGroup k L).obj (CommAlgCat.restrictScalarsObj (algebraMap k K) R)) :
    (positiveLoopGroupBaseChangeIso k K H).hom.app R
        (((TauCeti.CommHopfAlgCat.positiveLoopGroupFunctor k).map φ.op).app
          (CommAlgCat.restrictScalarsObj (algebraMap k K) R) g) =
      ((TauCeti.CommHopfAlgCat.positiveLoopGroupFunctor K).map
        (TauCeti.CommHopfAlgCat.baseChangeMap (K := K) φ).op).app R
          ((positiveLoopGroupBaseChangeIso k K L).hom.app R g) := by
  let : Algebra k R := Algebra.compHom R (algebraMap k K)
  have : IsScalarTower k K R := .of_algebraMap_eq' rfl
  -- `positiveLoopGroupFunctor_map_app_apply` turns both functor maps into `BialgHom.mapDomain`.
  exact (congrArg _
      (TauCeti.CommHopfAlgCat.positiveLoopGroupFunctor_map_app_apply k φ.op _ g)).trans
    ((BialgHom.baseChangePointsMulEquiv_mapDomain (K := K) (R := R⟦X⟧) φ.hom g).trans
      (TauCeti.CommHopfAlgCat.positiveLoopGroupFunctor_map_app_apply K
        (TauCeti.CommHopfAlgCat.baseChangeMap (K := K) φ).op R _).symm)

end CommHopfAlgCat.Hom
