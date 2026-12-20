/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.DoubleCoset
public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.Basic
public import TauCeti.CategoryTheory.CosetPresheaf
import TauCeti.RingTheory.LaurentSeries.Basic

/-!
# Cosets of the positive loop group

Let `G` be the affine group over a commutative ring `k` with coordinate Hopf algebra `H`, with
loop group `LG(R) = G(R⸨t⸩)` and positive loop group `L⁺G(R) = G(R⟦t⟧)`. The presheaf quotient
`R ↦ LG(R) / L⁺G(R)` is `TauCeti.CategoryTheory.cosetPresheaf (positiveLoopToLoop k H)`, and the
affine Grassmannian is its sheafification. This file proves that the presheaf quotient is
separated, and constructs the presheaf of double cosets `R ↦ L⁺G(R) \ LG(R) / L⁺G(R)`, as a
functor on commutative `k`-algebras. Neither presheaf is a sheaf in general, and no sheafification
is made here.

The main result is that the presheaf quotient is separated: for an injective map `R → S`, the map
`LG(R) / L⁺G(R) → LG(S) / L⁺G(S)` is injective. Faithfully flat maps are injective, so the
presheaf quotient embeds in its sheafification for the topologies that they define. The proof
reads positivity on coefficients: a loop `g` is positive exactly when no Laurent series `g(h)` has
a polar part, and the vanishing of a coefficient can be tested after an injective map.

The double cosets do not have this property in the file, because their equality needs two positive
loops to exist and not only one condition on coefficients.

## Main declarations

* `TauCeti.HopfAlgebra.mem_range_positiveLoopToLoop_app_iff`: a loop is positive exactly when its
  values have no polar part.
* `TauCeti.HopfAlgebra.map_mem_range_positiveLoopToLoop_app_iff`: positivity can be tested after an
  injective coefficient map.
* `TauCeti.HopfAlgebra.cosetPresheaf_positiveLoopToLoop_map_injective`: the presheaf quotient is
  separated.
* `TauCeti.HopfAlgebra.loopDoubleCosetFunctor`: the presheaf of double cosets.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*, §VI.1.
* X. Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*, in
  *Geometry of moduli spaces and representation theory*, IAS/Park City Math. Ser. 24 (2017), §1.2.
-/

public section

open CategoryTheory PowerSeries LaurentSeries WithConv

universe u v w w'

-- The coefficientwise `k`-algebra structure on Laurent series, as in `loopGroup`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.HopfAlgebra

section Points

variable {k : Type u} [CommRing k] {H : Type v} [Semiring H] [_root_.HopfAlgebra k H]
  {R S : Type*} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]

/-- A loop is positive exactly when its values have no polar part. -/
theorem mem_range_mapValue_ofPowerSeriesAlg_iff {g : WithConv (H →ₐ[k] R⸨X⸩)} :
    g ∈ (AlgHom.mapValue (H := H) (HahnSeries.ofPowerSeriesAlg ℤ k : R⟦X⟧ →ₐ[k] R⸨X⸩)).range ↔
      ∀ h, ∀ n < 0, (g.ofConv h).coeff n = 0 := by
  rw [MonoidHom.mem_range, ← MonoidHom.mem_mrange,
    AlgHom.mem_mrange_mapValue_iff HahnSeries.ofPowerSeries_injective]
  exact forall_congr' fun h ↦ LaurentSeries.mem_range_ofPowerSeries_iff

/-- **Positivity of a loop descends along injective maps.** If `R → S` is injective, then a loop
over `R` is positive exactly when its image over `S` is positive. -/
theorem mapValue_mem_range_ofPowerSeriesAlg_iff {φ : R →ₐ[k] S} (hφ : Function.Injective φ)
    {g : WithConv (H →ₐ[k] R⸨X⸩)} :
    AlgHom.mapValue (HahnSeries.mapAlgHom φ) g ∈
        (AlgHom.mapValue (H := H) (HahnSeries.ofPowerSeriesAlg ℤ k : S⟦X⟧ →ₐ[k] S⸨X⸩)).range ↔
      g ∈ (AlgHom.mapValue (H := H)
        (HahnSeries.ofPowerSeriesAlg ℤ k : R⟦X⟧ →ₐ[k] R⸨X⸩)).range := by
  rw [mem_range_mapValue_ofPowerSeriesAlg_iff, mem_range_mapValue_ofPowerSeriesAlg_iff]
  refine forall₃_congr fun h n _ ↦ ?_
  have hc : ((AlgHom.mapValue (HahnSeries.mapAlgHom φ) g).ofConv h).coeff n =
      φ ((g.ofConv h).coeff n) := by
    rw [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply, HahnSeries.mapAlgHom_apply]
    exact HahnSeries.map_coeff _ _ _
  rw [hc, map_eq_zero_iff φ hφ]

end Points

section Functors

variable {k : Type u} [CommRing k] {H : Type v} [Semiring H] [_root_.HopfAlgebra k H]

/-- A loop is positive exactly when its values have no polar part. -/
theorem mem_range_positiveLoopToLoop_app_iff {R : CommAlgCat.{w} k}
    {g : WithConv (H →ₐ[k] R⸨X⸩)} :
    g ∈ ((positiveLoopToLoop k H).app R).hom.range ↔ ∀ h, ∀ n < 0, (g.ofConv h).coeff n = 0 := by
  rw [positiveLoopToLoop_app_hom]
  exact mem_range_mapValue_ofPowerSeriesAlg_iff

/-- Along an injective coefficient map, a loop is positive exactly when its image is positive. -/
theorem map_mem_range_positiveLoopToLoop_app_iff {R S : CommAlgCat.{w} k} {f : R ⟶ S}
    (hf : Function.Injective f) {g : (loopGroup k H).obj R} :
    (loopGroup k H).map f g ∈ ((positiveLoopToLoop k H).app S).hom.range ↔
      g ∈ ((positiveLoopToLoop k H).app R).hom.range := by
  rw [positiveLoopToLoop_app_hom, positiveLoopToLoop_app_hom, loopGroup_map_apply]
  exact mapValue_mem_range_ofPowerSeriesAlg_iff hf

/-- **The presheaf quotient `LG / L⁺G` is separated for injective maps**: an injective map of
coefficient algebras induces an injective map on the cosets. -/
theorem cosetPresheaf_positiveLoopToLoop_map_injective {R S : CommAlgCat.{w} k} {f : R ⟶ S}
    (hf : Function.Injective f) :
    Function.Injective ((CategoryTheory.cosetPresheaf.{w'} (positiveLoopToLoop k H)).map f) := by
  intro a b h
  induction a using CategoryTheory.cosetPresheaf.induction_on with | h x =>
  induction b using CategoryTheory.cosetPresheaf.induction_on with | h y =>
  rw [CategoryTheory.cosetPresheaf.map_mk, CategoryTheory.cosetPresheaf.map_mk,
    CategoryTheory.cosetPresheaf.mk_eq_mk_iff, ← map_inv, ← map_mul] at h
  exact (CategoryTheory.cosetPresheaf.mk_eq_mk_iff _ _ _ _).mpr
    ((map_mem_range_positiveLoopToLoop_app_iff hf).mp h)

variable (k H)

/-- **The presheaf of double cosets `L⁺G \ LG / L⁺G`.** The local Hecke stack is its
stack-theoretic version, which keeps the stabilizers. -/
@[expose] noncomputable def loopDoubleCosetFunctor : CommAlgCat.{w} k ⥤ Type (max v w) where
  obj R := DoubleCoset.Quotient
    (((positiveLoopToLoop k H).app R).hom.range : Set ((loopGroup k H).obj R))
    ((positiveLoopToLoop k H).app R).hom.range
  map {R S} f := ↾Quotient.map ((loopGroup k H).map f) (by
    intro x y h
    obtain ⟨a, ha, b, hb, rfl⟩ := DoubleCoset.rel_iff.mp h
    exact DoubleCoset.rel_iff.mpr ⟨_, (positiveLoopToLoop k H).map_mem_range_app f ha, _,
      (positiveLoopToLoop k H).map_mem_range_app f hb, by rw [map_mul, map_mul]⟩)
  map_id R := by
    ext q
    induction q using Quotient.inductionOn with | _ g =>
      exact congrArg (DoubleCoset.mk _ _) (by rw [(loopGroup k H).map_id]; rfl)
  map_comp {R S T} f g := by
    ext q
    induction q using Quotient.inductionOn with | _ x =>
      exact congrArg (DoubleCoset.mk _ _) (by rw [(loopGroup k H).map_comp]; rfl)

variable {k H}

/-- A coefficient map sends the double coset of a loop to the double coset of its image. -/
@[simp]
theorem loopDoubleCosetFunctor_map_mk {R S : CommAlgCat.{w} k} (f : R ⟶ S)
    (g : (loopGroup k H).obj R) :
    (loopDoubleCosetFunctor k H).map f (DoubleCoset.mk _ _ g) =
      DoubleCoset.mk _ _ ((loopGroup k H).map f g) :=
  (rfl)

end Functors

end TauCeti.HopfAlgebra
