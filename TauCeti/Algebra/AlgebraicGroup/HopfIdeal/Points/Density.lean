/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Smooth.Basic
public import TauCeti.Algebra.AlgebraicGroup.BaseChange.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Vanishing
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Tangent
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Cotangent
import TauCeti.Algebra.AlgebraicGroup.BaseChange.Naturality
import TauCeti.Algebra.AlgebraicGroup.Connected.BaseChange
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Smooth.LieAlgebra
import TauCeti.Algebra.AlgebraicGroup.Smooth.GeometricallyReduced
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.BaseChange.Range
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

Conversely, let `T` and all `Kᵢ` be connected. If the images of their rational points generate a
Zariski dense subgroup of `G`, then `G` is connected: an idempotent function on `G` is invariant
under translation by these points, so it is constant on the subgroup. This needs no assumption on
the Lie algebras, and `G` need not be of finite type.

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
* `TauCeti.HopfIdeal.connectedSpace_of_vanishingIdeal_sup_iSup_range_eq_bot`: a group is connected
  if homomorphisms from connected groups generate a Zariski dense subgroup.
* `TauCeti.HopfIdeal.connectedSpace_baseChange_of_vanishingIdeal_sup_iSup_range_eq_bot`: the same
  for groups over a commutative ring and points with values in a field.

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

/-- Let `K` be a connected affine group and `K → G` a homomorphism, given by `φ`. The values of an
idempotent function on `G` at rational points do not change under left translation by the image of a
rational point of `K`, since the pullback to `K` of every translate is an idempotent, so `0` or
`1`. -/
private theorem mapDomain_mul_ofConv_apply_of_isIdempotentElem [ConnectedSpace (PrimeSpectrum L)]
    (φ : H →ₐc[k] L) {e : H} (he : IsIdempotentElem e) (f : WithConv (L →ₐ[k] k))
    (g : WithConv (H →ₐ[k] k)) : (φ.mapDomain f * g).ofConv e = g.ofConv e := by
  let e' := φ (HopfAlgebra.rightTranslationAlgHom g e)
  have he' : IsIdempotentElem e' :=
    (he.map (HopfAlgebra.rightTranslationAlgHom g)).map (φ : H →ₐ[k] L)
  have hf : f.ofConv e' = (1 : WithConv (L →ₐ[k] k)).ofConv e' := by
    rcases he'.eq_zero_or_eq_one_of_preconnectedSpace with h | h <;>
      simp only [h, map_zero, map_one]
  rw [← HopfAlgebra.ofConv_rightTranslationAlgHom, BialgHom.mapDomain_apply_apply, hf,
    ← BialgHom.mapDomain_apply_apply, map_one, HopfAlgebra.ofConv_rightTranslationAlgHom, one_mul]

/-- **A group generated by connected groups is connected.** Let `T → G` and `Kᵢ → G` be
homomorphisms of affine groups over a field `k`, given by `π` and `x i`, with `T` and all `Kᵢ`
connected. If the images of `T(k)` and `Kᵢ(k)` together generate a Zariski dense subgroup of `G`,
then `G` is connected. No group has to be of finite type. -/
theorem connectedSpace_of_vanishingIdeal_sup_iSup_range_eq_bot [ConnectedSpace (PrimeSpectrum L)]
    {ι : Sort*} {K : ι → Type*} [∀ i, CommRing (K i)] [∀ i, HopfAlgebra k (K i)]
    [∀ i, ConnectedSpace (PrimeSpectrum (K i))] {π : H →ₐc[k] L} {x : ∀ i, H →ₐc[k] K i}
    (h : vanishingIdeal
      ((π.mapDomain (A := k)).range ⊔ ⨆ i, ((x i).mapDomain (A := k)).range) = ⊥) :
    ConnectedSpace (PrimeSpectrum H) := by
  have : Nontrivial H := Bialgebra.nontrivial k
  refine connectedSpace_primeSpectrum_iff_idempotent_eq_zero_or_one.mpr fun e he ↦ ?_
  -- The points under whose left translations the values of `e` are invariant.
  let N : Subgroup (WithConv (H →ₐ[k] k)) :=
    { carrier := {a | ∀ g, (a * g).ofConv e = g.ofConv e}
      one_mem' := fun g ↦ by rw [one_mul]
      mul_mem' := fun ha hb g ↦ by rw [mul_assoc, ha, hb]
      inv_mem' := fun {a} ha g ↦ by rw [← ha, mul_inv_cancel_left] }
  have hN : (π.mapDomain (A := k)).range ⊔ ⨆ i, ((x i).mapDomain (A := k)).range ≤ N := by
    refine sup_le ?_ (iSup_le fun i ↦ ?_) <;> rintro _ ⟨f, rfl⟩ g <;>
      exact mapDomain_mul_ofConv_apply_of_isIdempotentElem _ he f g
  -- So `e` is constant on a Zariski dense subgroup.
  have hc : e = algebraMap k H ((1 : WithConv (H →ₐ[k] k)).ofConv e) :=
    sub_eq_zero.mp <| vanishingIdeal_eq_bot_iff.mp h _ fun g hg ↦ by
      rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply, sub_eq_zero, ← mul_one g]
      exact hN hg 1
  rw [hc]
  exact (IsIdempotentElem.iff_eq_zero_or_one.mp (he.map (1 : WithConv (H →ₐ[k] k)).ofConv)).imp
    (fun h ↦ by rw [h, map_zero]) fun h ↦ by rw [h, map_one]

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

/-- **A group generated by connected groups is connected, over a commutative ring.** Let `T → G`
and `Kᵢ → G` be homomorphisms of affine groups over `R`, given by `π` and `x i`, and let `E` be a
field over `R` for which `T_E` and all `(Kᵢ)_E` are connected. If the images of `T(E)` and `Kᵢ(E)`
together generate a subgroup of `G(E)` that is Zariski dense in `G_E`, then `G_E` is connected. -/
theorem connectedSpace_baseChange_of_vanishingIdeal_sup_iSup_range_eq_bot
    [ConnectedSpace (PrimeSpectrum (E ⊗[R] L))] {ι : Sort*} {K : ι → Type*} [∀ i, CommRing (K i)]
    [∀ i, HopfAlgebra R (K i)] [∀ i, ConnectedSpace (PrimeSpectrum (E ⊗[R] K i))]
    {π : H →ₐc[R] L} {x : ∀ i, H →ₐc[R] K i}
    (h : vanishingIdeal
      (((π.mapDomain (A := E)).range ⊔ ⨆ i, ((x i).mapDomain (A := E)).range).map
        (AlgHom.baseChangePointsMulEquiv (K := E)).toMonoidHom) = ⊥) :
    ConnectedSpace (PrimeSpectrum (E ⊗[R] H)) := by
  simp_rw [Subgroup.map_sup, Subgroup.map_iSup, MonoidHom.map_range,
    BialgHom.baseChangePointsMulEquiv_comp_mapDomain, MonoidHom.range_comp,
    MulEquiv.toMonoidHom_eq_coe, MulEquiv.range_eq_top, ← MonoidHom.range_eq_map] at h
  exact connectedSpace_of_vanishingIdeal_sup_iSup_range_eq_bot (H := E ⊗[R] H) (L := E ⊗[R] L)
    (K := fun i ↦ E ⊗[R] K i) h

end BaseChange

end TauCeti.HopfIdeal
