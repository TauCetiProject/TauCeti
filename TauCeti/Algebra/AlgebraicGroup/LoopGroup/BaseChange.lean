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
* `CommHopfAlgCat.Hom.loopGroupBaseChangeIso_hom_app_loopGroupFunctor_map_app`: naturality in `G`.
-/

public section

open CategoryTheory WithConv PowerSeries LaurentSeries
open scoped TensorProduct

universe u u' v w

-- The coefficientwise `k`-algebra structure on Laurent series, as in `loopGroup`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.HopfAlgebra

section Unbundled

variable {k K H R S : Type*} [CommRing k] [CommRing K] [Algebra k K] [Semiring H]
  [_root_.HopfAlgebra k H] [CommRing R] [Algebra K R] [Algebra k R] [IsScalarTower k K R]
  [CommRing S] [Algebra K S] [Algebra k S] [IsScalarTower k K S]

/-- Base change of loops commutes with a change of coefficients. -/
private theorem baseChangePointsMulEquiv_mapValue_laurentSeries (f : R →ₐ[K] S)
    (g : WithConv (H →ₐ[k] R⸨X⸩)) :
    AlgHom.baseChangePointsMulEquiv (K := K)
        (AlgHom.mapValue (HahnSeries.mapAlgHom (f.restrictScalars k)) g) =
      AlgHom.mapValue (HahnSeries.mapAlgHom f) (AlgHom.baseChangePointsMulEquiv g) := by
  ext h
  simp [AlgHom.mapValue_apply]

/-- Base change of positive loops commutes with a change of coefficients. -/
private theorem baseChangePointsMulEquiv_mapValue_powerSeries (f : R →ₐ[K] S)
    (g : WithConv (H →ₐ[k] R⟦X⟧)) :
    AlgHom.baseChangePointsMulEquiv (K := K)
        (AlgHom.mapValue (PowerSeries.mapAlgHom (f.restrictScalars k)) g) =
      AlgHom.mapValue (PowerSeries.mapAlgHom f) (AlgHom.baseChangePointsMulEquiv g) := by
  ext h
  simp [AlgHom.mapValue_apply, PowerSeries.mapAlgHom_apply]

/-- Base change of loops extends base change of positive loops. -/
private theorem baseChangePointsMulEquiv_mapValue_ofPowerSeriesAlg
    (g : WithConv (H →ₐ[k] R⟦X⟧)) :
    AlgHom.baseChangePointsMulEquiv (K := K)
        (AlgHom.mapValue (HahnSeries.ofPowerSeriesAlg ℤ k) g) =
      AlgHom.mapValue (HahnSeries.ofPowerSeriesAlg ℤ K) (AlgHom.baseChangePointsMulEquiv g) := by
  ext h
  simp [AlgHom.mapValue_apply]

end Unbundled

variable (k : Type u) [CommRing k] (K : Type u') [CommRing K] [Algebra k K]
  (H : Type v) [Semiring H] [_root_.HopfAlgebra k H]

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
      exact baseChangePointsMulEquiv_mapValue_laurentSeries f.hom g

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
      exact baseChangePointsMulEquiv_mapValue_powerSeries f.hom g

/-- The loop of `G_K` corresponding to a loop `g` of `G` sends `s ⊗ h` to `s • g(h)`. -/
theorem loopGroupBaseChangeIso_hom_app_apply_tmul (R : CommAlgCat.{max u' w} K)
    (g : (loopGroup k H).obj (CommAlgCat.restrictScalarsObj (algebraMap k K) R))
    (s : K) (h : H) :
    ((loopGroupBaseChangeIso k K H).hom.app R g).ofConv (s ⊗ₜ[k] h) =
      HSMul.hSMul (β := R⸨X⸩) s (g.ofConv h) :=
  letI : Algebra k R := Algebra.compHom R (algebraMap k K)
  haveI : IsScalarTower k K R := .of_algebraMap_eq' rfl
  AlgHom.baseChangePointsMulEquiv_apply_tmul (k := k) (K := K) (A := H) (R := R⸨X⸩) g s h

/-- The loop of `G` corresponding to a loop `g` of `G_K` sends `h` to `g(1 ⊗ h)`. -/
theorem loopGroupBaseChangeIso_inv_app_apply (R : CommAlgCat.{max u' w} K)
    (g : (loopGroup K (K ⊗[k] H)).obj R) (h : H) :
    ((loopGroupBaseChangeIso k K H).inv.app R g).ofConv h = g.ofConv (1 ⊗ₜ[k] h) :=
  letI : Algebra k R := Algebra.compHom R (algebraMap k K)
  haveI : IsScalarTower k K R := .of_algebraMap_eq' rfl
  AlgHom.baseChangePointsMulEquiv_symm_apply (k := k) (K := K) (A := H) (R := R⸨X⸩) g h

/-- The positive loop of `G_K` corresponding to a positive loop `g` of `G` sends `s ⊗ h` to
`s • g(h)`. -/
theorem positiveLoopGroupBaseChangeIso_hom_app_apply_tmul (R : CommAlgCat.{max u' w} K)
    (g : (positiveLoopGroup k H).obj (CommAlgCat.restrictScalarsObj (algebraMap k K) R))
    (s : K) (h : H) :
    ((positiveLoopGroupBaseChangeIso k K H).hom.app R g).ofConv (s ⊗ₜ[k] h) =
      HSMul.hSMul (β := R⟦X⟧) s (g.ofConv h) :=
  letI : Algebra k R := Algebra.compHom R (algebraMap k K)
  haveI : IsScalarTower k K R := .of_algebraMap_eq' rfl
  AlgHom.baseChangePointsMulEquiv_apply_tmul (k := k) (K := K) (A := H) (R := R⟦X⟧) g s h

/-- The positive loop of `G` corresponding to a positive loop `g` of `G_K` sends `h` to
`g(1 ⊗ h)`. -/
theorem positiveLoopGroupBaseChangeIso_inv_app_apply (R : CommAlgCat.{max u' w} K)
    (g : (positiveLoopGroup K (K ⊗[k] H)).obj R) (h : H) :
    ((positiveLoopGroupBaseChangeIso k K H).inv.app R g).ofConv h = g.ofConv (1 ⊗ₜ[k] h) :=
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
  exact ((congrArg _ (positiveLoopToLoop_app_apply k H _ g)).trans
    (baseChangePointsMulEquiv_mapValue_ofPowerSeriesAlg (K := K) (R := R) g)).trans
      (positiveLoopToLoop_app_apply K (K ⊗[k] H) R _).symm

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
  exact BialgHom.baseChangePointsMulEquiv_mapDomain (K := K) (R := R⸨X⸩) φ.hom g

end CommHopfAlgCat.Hom
