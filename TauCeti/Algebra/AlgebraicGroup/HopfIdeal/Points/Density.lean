/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Smooth.Basic
public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Basic
public import TauCeti.Algebra.AlgebraicGroup.BaseChange.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Vanishing
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Tangent
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Cotangent
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.BaseChange
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.RationalPoints
import TauCeti.Algebra.AlgebraicGroup.BaseChange.Naturality
import TauCeti.Algebra.AlgebraicGroup.Connected.BaseChange
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Smooth.LieAlgebra
import TauCeti.Algebra.AlgebraicGroup.Smooth.GeometricallyReduced
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RationalPoints
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.BaseChange.Range
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.BaseChange
import TauCeti.RingTheory.TensorProduct.Reduced

/-!
# Zariski density of rational points from the Lie algebra

Let `G` be a connected affine group of finite type over a field `k`, and let `T → G` and `Kᵢ → G`
be homomorphisms from affine groups whose rational points are Zariski dense. If the images of
`Lie T` and of all `Lie Kᵢ` span `Lie G`, then the subgroup of `G(k)` that the rational points of
`T` and `Kᵢ` generate is Zariski dense in `G`. The field `k` can have any characteristic, need not
be perfect, and `G` is not assumed to be smooth.

The proof considers the Zariski closure `Z` of the generated subgroup. The rational points of `Z`
separate the functions on `Z`, so `Z` is geometrically reduced and therefore smooth
(`TauCeti.HopfIdeal.smooth_quotient_vanishingIdeal`). Its Lie algebra contains the images of `Lie T`
and `Lie Kᵢ`, so it is `Lie G`. A smooth closed subgroup of a connected group with the same Lie
algebra is the whole group.

There is also a version for groups over a commutative ring `R` with projective cotangent space, and
points with values in a field `E` over `R`. Here the span condition is only needed over `R`.

As in `TauCeti.HopfIdeal.vanishingIdeal_eq_bot_iff`, a subgroup `S` of `G(k)` is Zariski dense if
`vanishingIdeal S = ⊥`. If `G` is not reduced, this is stronger than density in the underlying
topological space.

## Main results

* `TauCeti.HopfIdeal.smooth_quotient_vanishingIdeal`: the Zariski closure of a subgroup of rational
  points is smooth.
* `TauCeti.HopfIdeal.range_dualCotangentMap_le_comap_lieSubalgebra_vanishingIdeal`: the Lie algebra
  of the closure contains the image of `Lie K`, if a Zariski dense subgroup of `K(k)` maps into the
  given subgroup.
* `TauCeti.HopfIdeal.vanishingIdeal_sup_iSup_map_eq_bot`: the density theorem over a field.
* `TauCeti.HopfIdeal.vanishingIdeal_map_baseChangePointsMulEquiv_sup_iSup_map_eq_bot`: the density
  theorem for groups over a commutative ring.
* `TauCeti.HopfIdeal.vanishingIdeal_map_baseChangePointsMulEquiv_range_sup_iSup_range_eq_bot`: if
  the field `E` is infinite and `G_E` is connected, then a split torus and homomorphisms from `𝔾ₐ`
  whose differentials span `Lie G` generate a Zariski dense subgroup of `G_E`.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed., §18.2 and Corollary 18.3 (density of rational points
  of connected reductive groups over an infinite field).
* J. S. Milne, *Algebraic Groups* (2017), Section 1.d (density of points) and
  Proposition 10.15 (smooth subgroups with the same Lie algebra).
-/

public section

open WithConv
open scoped TensorProduct

namespace TauCeti.HopfIdeal

section Field

variable {k H : Type*} [Field k] [CommRing H] [HopfAlgebra k H]

/-- **The Zariski closure of a group of rational points is smooth.** This holds over every field,
also if the ambient affine group of finite type is not reduced. -/
instance smooth_quotient_vanishingIdeal [Algebra.FiniteType k H]
    (S : Subgroup (WithConv (H →ₐ[k] k))) :
    Algebra.Smooth k (H ⧸ (vanishingIdeal S).toIdeal) := by
  have : Algebra.IsGeometricallyReduced k (H ⧸ (vanishingIdeal S).toIdeal) :=
    .of_forall_algHom (fun f : H ⧸ (vanishingIdeal S).toIdeal →ₐ[k] k ↦ f) fun x hx ↦
      eq_zero_of_forall_liftQuotientPoint_apply_eq_zero S x fun _ ↦ hx _
  exact (smoothCommHopfAlgProperty_iff _).mp <| smoothCommHopfAlgProperty_of_geometricallyReduced k
    (_root_.CommHopfAlgCat.of k (H ⧸ (vanishingIdeal S).toIdeal)) <| .of_isGeometricallyReduced _

variable {L : Type*} [CommRing L] [HopfAlgebra k L]

/-- Let `φ` be a homomorphism from an affine group `K` to `G`, and let `S` be a subgroup of `G(k)`
that contains the image of a Zariski dense subgroup `T` of `K(k)`. Then the Lie algebra of the
Zariski closure of `S` contains the image of `Lie K`. -/
theorem range_dualCotangentMap_le_comap_lieSubalgebra_vanishingIdeal {φ : H →ₐc[k] L}
    {T : Subgroup (WithConv (L →ₐ[k] k))} (hT : vanishingIdeal T = ⊥)
    {S : Subgroup (WithConv (H →ₐ[k] k))} (h : T.map φ.mapDomain ≤ S) :
    LinearMap.range (Derivation.dualCotangentMap φ) ≤
      ((vanishingIdeal S).lieSubalgebra (B := k)).toSubmodule.comap
        (Derivation.cotangentLinearEquiv (R := k) (A := H) (B := k)).toLinearMap := by
  rintro _ ⟨y, rfl⟩
  rw [Submodule.mem_comap, LinearEquiv.coe_toLinearMap,
    Derivation.cotangentLinearEquiv_dualCotangentMap, LieSubalgebra.mem_toSubmodule]
  refine derivationComp_mem_lieSubalgebra_of_forall_eq_zero (fun x hx ↦ ?_) _
  rw [← mem_bot (R := k), ← hT]
  exact mem_vanishingIdeal_map.mp (vanishingIdeal_antitone h hx)

/-- **Zariski density from the Lie algebra.** Let `G` be a connected affine group of finite type
over a field `k`, and let `T → G` and `Kᵢ → G` be homomorphisms of affine groups, given by `π` and
`x i`. If the images of `Lie T` and of all `Lie Kᵢ` span `Lie G`, then Zariski dense subgroups of
`T(k)` and `Kᵢ(k)` together generate a Zariski dense subgroup of `G`. -/
theorem vanishingIdeal_sup_iSup_map_eq_bot [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] {ι : Sort*} {K : ι → Type*} [∀ i, CommRing (K i)]
    [∀ i, HopfAlgebra k (K i)] {π : H →ₐc[k] L} {x : ∀ i, H →ₐc[k] K i}
    (h : LinearMap.range (Derivation.dualCotangentMap π) ⊔
      ⨆ i, LinearMap.range (Derivation.dualCotangentMap (x i)) = ⊤)
    {S : Subgroup (WithConv (L →ₐ[k] k))} (hS : vanishingIdeal S = ⊥)
    {T : ∀ i, Subgroup (WithConv (K i →ₐ[k] k))} (hT : ∀ i, vanishingIdeal (T i) = ⊥) :
    vanishingIdeal (S.map π.mapDomain ⊔ ⨆ i, (T i).map (x i).mapDomain) = ⊥ := by
  refine eq_bot_of_lieSubalgebra_eq_top (H := _root_.CommHopfAlgCat.of k H)
    (.of_connectedSpace k _) _ ?_
  rw [← LieSubalgebra.toSubmodule_inj, LieSubalgebra.top_toSubmodule]
  refine Submodule.comap_injective_of_surjective
    (Derivation.cotangentLinearEquiv (R := k) (A := H) (B := k)).surjective ?_
  rw [Submodule.comap_top, eq_top_iff, ← h]
  exact sup_le (range_dualCotangentMap_le_comap_lieSubalgebra_vanishingIdeal hS le_sup_left)
    (iSup_le fun i ↦ range_dualCotangentMap_le_comap_lieSubalgebra_vanishingIdeal (hT i)
      (le_sup_of_le_right (le_iSup_of_le i le_rfl)))

end Field

section BaseChange

variable {R H L : Type*} (E : Type*) [CommRing R] [Field E] [Algebra R E] [CommRing H]
  [HopfAlgebra R H] [CommRing L] [HopfAlgebra R L]

/-- **Zariski density from the Lie algebra, over a commutative ring.** Let `G` be an affine group
of finite type over `R` with projective cotangent space, and let `T → G` and `Kᵢ → G` be
homomorphisms of affine groups over `R` such that the images of `Lie T` and of all `Lie Kᵢ` span
`Lie G`. Let `E` be a field over `R` for which `G_E` is connected. Then subgroups of `T(E)` and
`Kᵢ(E)` that are Zariski dense in `T_E` and `(Kᵢ)_E` together generate a subgroup of `G(E)` that is
Zariski dense in `G_E`. -/
theorem vanishingIdeal_map_baseChangePointsMulEquiv_sup_iSup_map_eq_bot [Algebra.FiniteType R H]
    [Module.Projective R (Bialgebra.CotangentSpace R H)] [ConnectedSpace (PrimeSpectrum (E ⊗[R] H))]
    {ι : Sort*} {K : ι → Type*} [∀ i, CommRing (K i)] [∀ i, HopfAlgebra R (K i)] {π : H →ₐc[R] L}
    {x : ∀ i, H →ₐc[R] K i}
    (h : LinearMap.range (Derivation.dualCotangentMap π) ⊔
      ⨆ i, LinearMap.range (Derivation.dualCotangentMap (x i)) = ⊤)
    {S : Subgroup (WithConv (L →ₐ[R] E))}
    (hS : vanishingIdeal (S.map (AlgHom.baseChangePointsMulEquiv (K := E)).toMonoidHom) = ⊥)
    {T : ∀ i, Subgroup (WithConv (K i →ₐ[R] E))}
    (hT : ∀ i, vanishingIdeal
      ((T i).map (AlgHom.baseChangePointsMulEquiv (K := E)).toMonoidHom) = ⊥) :
    vanishingIdeal ((S.map π.mapDomain ⊔ ⨆ i, (T i).map (x i).mapDomain).map
      (AlgHom.baseChangePointsMulEquiv (K := E)).toMonoidHom) = ⊥ := by
  simp_rw [Subgroup.map_sup, Subgroup.map_iSup, Subgroup.map_map,
    BialgHom.baseChangePointsMulEquiv_comp_mapDomain, ← Subgroup.map_map]
  exact vanishingIdeal_sup_iSup_map_eq_bot (H := E ⊗[R] H) (L := E ⊗[R] L)
    (K := fun i ↦ E ⊗[R] K i)
    (Derivation.range_dualCotangentMap_baseChange_sup_iSup_eq_top E h) hS hT

/-- **A split torus and additive groups whose Lie algebras span generate a Zariski dense subgroup.**
Let `G` be an affine group of finite type over a commutative ring `R` with projective cotangent
space. Let `T` be a split torus, and let `T → G` and `xᵢ : 𝔾ₐ → G` be homomorphisms over `R` such
that the images of their differentials span `Lie G`. If `E` is an infinite field over `R` and `G_E`
is connected, then the subgroup of `G(E)` that the images of `T(E)` and all `xᵢ(E)` generate is
Zariski dense in `G_E`. -/
theorem vanishingIdeal_map_baseChangePointsMulEquiv_range_sup_iSup_range_eq_bot
    [Algebra.FiniteType R H] [Module.Projective R (Bialgebra.CotangentSpace R H)]
    [ConnectedSpace (PrimeSpectrum (E ⊗[R] H))] [Infinite E] {σ : Type*} {ι : Sort*}
    {π : H →ₐc[R] MonoidAlgebra R (Multiplicative (σ →₀ ℤ))} {x : ι → H →ₐc[R] SymmetricAlgebra R R}
    (h : LinearMap.range (Derivation.dualCotangentMap π) ⊔
      ⨆ i, LinearMap.range (Derivation.dualCotangentMap (x i)) = ⊤) :
    vanishingIdeal ((MonoidHom.range
      (G := WithConv (MonoidAlgebra R (Multiplicative (σ →₀ ℤ)) →ₐ[R] E)) π.mapDomain ⊔
        ⨆ i, ((x i).mapDomain (A := E)).range).map
          (AlgHom.baseChangePointsMulEquiv (K := E)).toMonoidHom) = ⊥ := by
  simp_rw [MonoidHom.range_eq_map]
  refine vanishingIdeal_map_baseChangePointsMulEquiv_sup_iSup_map_eq_bot E h ?_ fun i ↦ ?_
  · rw [Subgroup.map_top_of_surjective _ (MulEquiv.surjective _)]
    exact (vanishingIdeal_top_eq_bot_congr (MonoidAlgebra.scalarTensorBialgEquiv
      (G := Multiplicative (σ →₀ ℤ)) R E).toAlgEquiv).mpr SplitTorus.vanishingIdeal_top
  · rw [Subgroup.map_top_of_surjective _ (MulEquiv.surjective _)]
    exact (vanishingIdeal_top_eq_bot_congr
      AdditiveGroup.gaScalarTensorBialgEquiv.toAlgEquiv).mpr AdditiveGroup.vanishingIdeal_top

end BaseChange

end TauCeti.HopfIdeal
