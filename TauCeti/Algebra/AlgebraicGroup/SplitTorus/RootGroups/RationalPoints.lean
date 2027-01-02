/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.BaseChange.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Vanishing
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Basic
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.CoordinateBaseChange
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.RationalPoints
import TauCeti.Algebra.AlgebraicGroup.Connected.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Connected.Generated
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.RationalPoints
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.SmoothConnected
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Density
import TauCeti.Algebra.AlgebraicGroup.Smooth.GeometricallyReduced
import TauCeti.RingTheory.Spectrum.Prime.TensorProduct

/-!
# Rational points of a group with a split maximal torus and root groups

Let `G` be an affine group of finite type over a commutative ring `R` with projective cotangent
space, with a split maximal torus `T` and a system of root groups `x_i : 𝔾ₐ → G`, and let `E` be an
infinite field over `R` such that `G_E` is connected. Then the subgroup of `G(E)` that `T(E)` and
all `x_i(E)` generate is Zariski dense in `G_E`. In particular `G(E)` is Zariski dense in `G_E`, and
a homomorphism from `G_E` to an affine group over `E` is determined by its values on `T(E)` and
`x_i(E)`. As in `TauCeti.HopfIdeal.vanishingIdeal_eq_bot_iff`, Zariski dense means that only the
zero function vanishes on the subgroup. An affine group with a Zariski dense set of rational points
is reduced, so it follows that a connected group over a field with root groups is smooth, and so is
every connected fibre `G_k`.

Split reductive group schemes have root groups by [SGA 3, Exposé XXII, Théorème 1.1], which is not
proved here. The results below do not assume that `G` is reductive. Of the axioms in
`TauCeti.SplitMaximalTorus.RootGroups` they use at most that `Lie T` and the images of the
differentials of the `x_i` span `Lie G`.

For the density results the field must be infinite: over a field with `q` elements, the `q`-th power
map and the identity of `𝔾ₘ` agree on rational points.

## Main results

* `TauCeti.SplitMaximalTorus.RootGroups.vanishingIdeal_map_baseChangePointsMulEquiv_eq_bot`: `T(E)`
  and the `x_i(E)` generate a Zariski dense subgroup of `G_E`.
* `TauCeti.SplitMaximalTorus.RootGroups.vanishingIdeal_top_baseChange`: `G(E)` is Zariski dense in
  `G_E`. By `TauCeti.HopfIdeal.bialgHom_ext_of_forall_mapDomain_eq`, a homomorphism from `G_E` is
  then determined by its values on `G(E)`.
* `TauCeti.SplitMaximalTorus.RootGroups.bialgHom_ext_baseChange`: homomorphisms from `G_E` are
  determined by their values on `T(E)` and `x_i(E)`.
* `TauCeti.SplitMaximalTorus.RootGroups.vanishingIdeal_range_sup_iSup_range_eq_bot`,
  `TauCeti.SplitMaximalTorus.RootGroups.vanishingIdeal_top` and
  `TauCeti.SplitMaximalTorus.RootGroups.bialgHom_ext`: the case `R = E`, without base change. Over a
  field the cotangent space is always projective.
* `TauCeti.SplitMaximalTorus.RootGroups.connectedSpace_baseChange_of_vanishingIdeal_eq_bot`:
  conversely, over any field `E`, the group `G_E` is connected if `T(E)` and the `x_i(E)` generate a
  Zariski dense subgroup.
* `TauCeti.SplitMaximalTorus.RootGroups.algebraSmooth_baseChange`: a connected fibre `G_k` is
  smooth. `TauCeti.SplitMaximalTorus.RootGroups.algebraSmooth` is the case where `R` is a field.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed., Corollary 18.3.
* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XXII, Section 1 (root groups of
  split groups).
-/

public section

open CategoryTheory TauCeti.HopfIdeal WithConv
open scoped TensorProduct

universe u v w

namespace TauCeti.SplitMaximalTorus.RootGroups

variable {r : ℕ} {ι : Type v} {Y : Type w} [AddCommGroup Y]

section Field

variable {k : Type u} [Field k] [Infinite k] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
variable [ConnectedSpace (PrimeSpectrum H)]
variable {T : SplitMaximalTorus k H r} {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y}
variable (D : T.RootGroups P)

include D

/-- **The torus and the root groups generate a Zariski dense subgroup**: for a connected group `G`
of finite type over an infinite field `k`, the subgroup of `G(k)` that `T(k)` and all `x_i(k)`
generate is Zariski dense in `G`. -/
theorem vanishingIdeal_range_sup_iSup_range_eq_bot :
    vanishingIdeal ((T.coordinateMap.hom.mapDomain (A := k)).range ⊔
      ⨆ i, (D.rootPoints (A := k) i).range) = ⊥ := by
  simp_rw [D.range_rootPoints, MonoidHom.range_eq_map]
  exact vanishingIdeal_sup_iSup_map_eq_bot D.range_sup_iSup_range_eq_top
    (DiagonalizableGroup.vanishingIdeal_top (M := ULift.{u} (Fin r) →₀ ℤ))
    fun _ ↦ AdditiveGroup.vanishingIdeal_top

/-- **The rational points of a connected group of finite type with a split maximal torus and root
groups are Zariski dense over an infinite field.** -/
theorem vanishingIdeal_top : vanishingIdeal (⊤ : Subgroup (WithConv (H →ₐ[k] k))) = ⊥ :=
  vanishingIdeal_eq_bot_of_le D.vanishingIdeal_range_sup_iSup_range_eq_bot le_top

/-- **Homomorphisms are determined on the torus and the root groups**: two homomorphisms from a
connected group of finite type over an infinite field `k` to an affine monoid are equal if they
agree on `T(k)` and on all `x_i(a)` with `a` in `k`. -/
theorem bialgHom_ext {B : Type*} [Semiring B] [Bialgebra k B] {φ ψ : B →ₐc[k] H}
    (hT : ∀ t : WithConv (MonoidAlgebra k (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) →ₐ[k] k),
      φ.mapDomain (T.coordinateMap.hom.mapDomain t) = ψ.mapDomain (T.coordinateMap.hom.mapDomain t))
    (hD : ∀ i (a : k), φ.mapDomain (D.rootPoints i (.ofAdd a)) =
      ψ.mapDomain (D.rootPoints i (.ofAdd a))) : φ = ψ := by
  refine bialgHom_ext_of_forall_mapDomain_eq D.vanishingIdeal_range_sup_iSup_range_eq_bot
    (sup_le ?_ (iSup_le fun i ↦ ?_) : _ ≤ MonoidHom.eqLocus φ.mapDomain ψ.mapDomain)
  · rintro _ ⟨t, rfl⟩
    exact hT t
  · rintro _ ⟨a, rfl⟩
    exact hD i a.toAdd

end Field

section Connected

variable {R : Type u} [CommRing R] {H : CommHopfAlgCat.{u} R} [Algebra.FiniteType R H]
variable {T : SplitMaximalTorus R H r} {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y}

/-- **Connectedness from the torus and the root groups.** Let `E` be a field over `R`. If the points
of `T` and of the root groups with values in `E` generate a Zariski dense subgroup of `G_E`, then
`G_E` is connected. For infinite `E` and projective cotangent space the converse is
`RootGroups.vanishingIdeal_map_baseChangePointsMulEquiv_eq_bot`. -/
theorem connectedSpace_baseChange_of_vanishingIdeal_eq_bot (D : T.RootGroups P) (E : Type*)
    [Field E] [Algebra R E]
    (h : vanishingIdeal (((T.coordinateMap.hom.mapDomain (A := E)).range ⊔
      ⨆ i, (D.rootPoints (A := E) i).range).map
        (AlgHom.baseChangePointsMulEquiv (k := R) (K := E) (A := H) (R := E)).toMonoidHom) = ⊥) :
    ConnectedSpace (PrimeSpectrum (E ⊗[R] H)) := by
  have : ConnectedSpace
      (PrimeSpectrum (E ⊗[R] MonoidAlgebra R (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)))) :=
    DiagonalizableGroup.connectedSpace_primeSpectrum_baseChange_coordinateRing R E
      (SplitTorus.characterGroup (ULift.{u} (Fin r)))
  have : ConnectedSpace (PrimeSpectrum (E ⊗[R] SymmetricAlgebra R R)) :=
    AdditiveGroup.connectedSpace_primeSpectrum_baseChange_coordinateHopfAlgebra R E
  simp_rw [D.range_rootPoints] at h
  exact HopfIdeal.connectedSpace_baseChange_of_vanishingIdeal_sup_iSup_range_eq_bot E h

end Connected

section BaseChange

variable {R : Type u} [CommRing R] {H : CommHopfAlgCat.{u} R} [Algebra.FiniteType R H]
variable {T : SplitMaximalTorus R H r} {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y}
variable (D : T.RootGroups P)
variable (E : Type*) [Field E] [Infinite E] [Algebra R E]
variable [Module.Projective R (Bialgebra.CotangentSpace R H)]
variable [ConnectedSpace (PrimeSpectrum (E ⊗[R] H))]

include D

/-- **The torus and the root groups generate a Zariski dense subgroup.** Let `G` be of finite type
over `R` with projective cotangent space. If `E` is an infinite field over `R` and `G_E` is
connected, then the subgroup of `G(E)` that `T(E)` and all `x_i(E)` generate is Zariski dense in
`G_E`. -/
theorem vanishingIdeal_map_baseChangePointsMulEquiv_eq_bot :
    vanishingIdeal (((T.coordinateMap.hom.mapDomain (A := E)).range ⊔
      ⨆ i, (D.rootPoints (A := E) i).range).map
        (AlgHom.baseChangePointsMulEquiv (k := R) (K := E) (A := H) (R := E)).toMonoidHom) = ⊥ := by
  simp_rw [D.range_rootPoints]
  exact vanishingIdeal_map_baseChangePointsMulEquiv_range_sup_iSup_range_eq_bot E
    D.range_sup_iSup_range_eq_top

/-- **The rational points of a group with root groups are Zariski dense over an infinite field.**
Let `G` be of finite type over `R` with projective cotangent space. If `E` is an infinite field over
`R` and `G_E` is connected, then `G_E(E)` is Zariski dense in `G_E`. -/
theorem vanishingIdeal_top_baseChange :
    vanishingIdeal (⊤ : Subgroup (WithConv (E ⊗[R] H →ₐ[E] E))) = ⊥ :=
  vanishingIdeal_eq_bot_of_le (D.vanishingIdeal_map_baseChangePointsMulEquiv_eq_bot E) le_top

variable {E} in
/-- **Homomorphisms are determined on the torus and the root groups.** Let `G` be of finite type
over `R` with projective cotangent space. If `E` is an infinite field over `R` and `G_E` is
connected, then two homomorphisms from `G_E` to an affine monoid over `E` are equal if they agree on
`T(E)` and on all `x_i(a)` with `a` in `E`. -/
theorem bialgHom_ext_baseChange {B : Type*} [Semiring B] [Bialgebra E B] {φ ψ : B →ₐc[E] E ⊗[R] H}
    (hT : ∀ t : WithConv (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) →ₐ[R] E),
      φ.mapDomain (AlgHom.baseChangePointsMulEquiv (T.coordinateMap.hom.mapDomain t)) =
        ψ.mapDomain (AlgHom.baseChangePointsMulEquiv (T.coordinateMap.hom.mapDomain t)))
    (hD : ∀ i (a : E),
      φ.mapDomain (AlgHom.baseChangePointsMulEquiv (D.rootPoints i (.ofAdd a))) =
        ψ.mapDomain (AlgHom.baseChangePointsMulEquiv (D.rootPoints i (.ofAdd a)))) : φ = ψ := by
  refine bialgHom_ext_of_forall_mapDomain_eq
    (D.vanishingIdeal_map_baseChangePointsMulEquiv_eq_bot E) (Subgroup.map_le_iff_le_comap.mpr ?_ :
      _ ≤ MonoidHom.eqLocus φ.mapDomain ψ.mapDomain)
  refine sup_le ?_ (iSup_le fun i ↦ ?_)
  · rintro _ ⟨t, rfl⟩
    exact hT t
  · rintro _ ⟨a, rfl⟩
    exact hD i a.toAdd

end BaseChange

section Fibers

variable {R : Type u} [CommRing R] {H : CommHopfAlgCat.{u} R} [Algebra.FiniteType R H]
variable [Module.Projective R (Bialgebra.CotangentSpace R H)]
variable {T : SplitMaximalTorus R H r} {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y}
variable (D : T.RootGroups P)
variable (k : Type u) [Field k] [Algebra R k] [ConnectedSpace (PrimeSpectrum (k ⊗[R] H))]

include D

/-- **The connected fibres of a group with a split maximal torus and root groups are smooth.** Let
`G` be of finite type over `R` with projective cotangent space. If `k` is a field over `R` and `G_k`
is connected, then `G_k` is smooth: over an algebraic closure the rational points are Zariski dense,
so `G_k` is geometrically reduced. -/
theorem algebraSmooth_baseChange : Algebra.Smooth k (k ⊗[R] H) := by
  let E := AlgebraicClosure k
  let e := (Algebra.TensorProduct.cancelBaseChange R k E E H).toRingEquiv
  have hconn : ConnectedSpace (PrimeSpectrum (E ⊗[k] (k ⊗[R] H))) :=
    (geometricallyConnectedCommHopfAlgProperty_iff_connectedSpace_baseChange k E
      (CommHopfAlgCat.baseChange (K := k) H)).mp (.of_connectedSpace k _)
  have : ConnectedSpace (PrimeSpectrum (E ⊗[R] H)) :=
    PrimeSpectrum.connectedSpace_tensorProduct_tensorProduct_iff.mp hconn
  have : IsReduced (E ⊗[R] H) := by
    have h := isRadical_vanishingIdeal (⊤ : Subgroup (WithConv (E ⊗[R] H →ₐ[E] E)))
    rwa [D.vanishingIdeal_top_baseChange E, HopfIdeal.bot_toIdeal, Ideal.isRadical_bot_iff] at h
  have : Algebra.IsGeometricallyReduced k (k ⊗[R] H) :=
    (Algebra.isGeometricallyReduced_field_iff k (k ⊗[R] H)).mpr
      (isReduced_of_injective e e.injective)
  exact (smoothCommHopfAlgProperty_iff (CommHopfAlgCat.baseChange (K := k) H)).mp
    (smoothCommHopfAlgProperty_of_geometricallyReduced k _ (.of_isGeometricallyReduced _))

end Fibers

section Smooth

variable {k : Type u} [Field k] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
variable [ConnectedSpace (PrimeSpectrum H)]
variable {T : SplitMaximalTorus k H r} {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y}

/-- **A connected affine group of finite type over a field with a split maximal torus and root
groups is smooth.** -/
theorem algebraSmooth (D : T.RootGroups P) : Algebra.Smooth k H := by
  let e := Algebra.TensorProduct.lid k H
  have : ConnectedSpace (PrimeSpectrum (k ⊗[k] H)) :=
    (PrimeSpectrum.homeomorphOfRingEquiv e.symm.toRingEquiv).surjective.connectedSpace
      (PrimeSpectrum.homeomorphOfRingEquiv e.symm.toRingEquiv).continuous
  have := D.algebraSmooth_baseChange k
  exact .of_equiv e

end Smooth

end TauCeti.SplitMaximalTorus.RootGroups
