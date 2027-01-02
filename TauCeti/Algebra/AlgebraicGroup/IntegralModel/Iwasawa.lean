/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.DoubleCoset
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Henselian
public import TauCeti.Algebra.AlgebraicGroup.BaseChange.Point.Action
public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Representability
public import TauCeti.Algebra.AlgebraicGroup.IntegralModel.Basic
public import TauCeti.Algebra.AlgebraicGroup.Parabolic.Over
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BaseChange.Points
import TauCeti.Algebra.AlgebraicGroup.Dynamic.ClosedImmersion.Parabolic
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Iwasawa.Basic
import TauCeti.GroupTheory.Coset.SubgroupOf

/-!
# The Iwasawa decomposition and its cells for a smooth integral model

Let `O` be a henselian discrete valuation ring with finite residue field and fraction field `K`, and
let `𝒢` be a smooth affine model over `O`, with connected fibres, of an affine group `G` over `K`.
Let `λ` be a cocharacter of `𝒢` over `O` such that `P(λ)` is a parabolic subgroup of `𝒢`. This file
states the Iwasawa decomposition `G(K) = Z(λ)(K) U(λ)(K) 𝒢(O)` for the subgroup `𝒢(O)` of `G(K)`,
and describes its cells, the double cosets `U(λ)(K) z 𝒢(O)` with `z ∈ Z(λ)(K)`: two elements `z` and
`z'` give the same cell exactly when they have the same image in `Z(λ)(K) ⧸ (Z(λ)(K) ∩ 𝒢(O))`. So

`U(λ)(K) \ G(K) / 𝒢(O) ≃ Z(λ)(K) ⧸ (Z(λ)(K) ∩ 𝒢(O))`.

Inversion gives the corresponding statement for `𝒢(O) \ G(K) / U(λ)(K)`. These are the cells over
which one integrates in the Satake transform and in the theory of unramified principal series.

The cells are disjoint because `𝒢(O)` is in good position with respect to `P(λ)`. Let `z ∈ Z(λ)(K)`
and `u ∈ U(λ)(K)` be such that `z u` is integral. As `P(λ)` is closed in `𝒢`, the integral point
`z u` lies in `P(λ)(O)`. So the limit of `λ(t) (z u) λ(t)⁻¹` for `t → 0` is a point over `O`, and it
is equal to `z`. This holds for every smooth model over every ring `O ⊆ K`, and it gives
`P(λ)(K) ∩ 𝒢(O) = (Z(λ)(K) ∩ 𝒢(O)) (U(λ)(K) ∩ 𝒢(O))`.

Connected fibres are needed for the decomposition. Let `N` be the normalizer of the diagonal torus
`T` of `SL₂`, and let `𝒢` be the open subgroup of `N` whose special fibre is that of `T`. For a
cocharacter `λ ≠ 1` of `T` all of `P(λ)`, `P(-λ)` and `Z(λ)` are equal to `T`, and `𝒢(O) = T(O)`, so
`T(K) 𝒢(O) ≠ N(K)`.

## Main definitions

* `TauCeti.IntegralModel.SmoothModel.restrictPointsMulEquiv`: the identification of `G(K)` with the
  points of `𝒢` with values in `K`.
* `TauCeti.IntegralModel.SmoothModel.genericFiberCocharacter`: a cocharacter of `𝒢` as a cocharacter
  of `G`.
* `TauCeti.IntegralModel.SmoothModel.iwasawaCellEquiv`: the bijection from
  `Z(λ)(K) ⧸ (Z(λ)(K) ∩ 𝒢(O))` to the Iwasawa cells.

## Main results

* `TauCeti.IntegralModel.SmoothModel.parabolic_inf_integralPoints`: the integral points of `P(λ)`
  are the products of integral points of `Z(λ)` and of `U(λ)`.
* `TauCeti.IntegralModel.SmoothModel.levi_mul_unipotent_mul_integralPoints_eq_univ`: the Iwasawa
  decomposition.

## References

* F. Bruhat, J. Tits, *Groupes réductifs sur un corps local I*, Publ. Math. IHÉS 41 (1972),
  Proposition 4.4.3.
* J. Tits, *Reductive groups over local fields*, in *Automorphic forms, representations and
  L-functions*, Proc. Sympos. Pure Math. 33, Part 1 (1979), §3.3.
-/

public section

open CategoryTheory TauCeti.Cocharacter TauCeti.HopfAlgebra IsLocalRing
open scoped Pointwise TensorProduct

namespace TauCeti.IntegralModel.SmoothModel

universe u

section Restrict

variable {O K : Type u} [CommRing O] [CommRing K] [Algebra O K]
  {H : FiniteTypeCommHopfAlgCat.{u, u} K} (𝒢 : SmoothModel O K H)

/-- The identification of the points `G(K)` of the generic fibre of a smooth model `𝒢` with the
points `Hom_O(O[𝒢], K)` of `𝒢` with values in `K`. -/
noncomputable def restrictPointsMulEquiv :
    WithConv (H →ₐ[K] K) ≃* WithConv (𝒢.coord →ₐ[O] K) :=
  (CommHopfAlgCat.ofIso ((ObjectProperty.ι _).mapIso 𝒢.genericFiberIso)).restrictPointsMulEquiv K

/-- The restriction of `g` to `𝒢` is the composite `O[𝒢] → K ⊗[O] O[𝒢] ≅ H → K`. -/
@[simp]
theorem restrictPointsMulEquiv_apply (g : WithConv (H →ₐ[K] K)) (a : 𝒢.coord) :
    (𝒢.restrictPointsMulEquiv g).ofConv a =
      g.ofConv (FiniteTypeCommHopfAlgCat.toBialgHom 𝒢.genericFiberIso.hom (1 ⊗ₜ[O] a)) :=
  BialgEquiv.restrictPointsMulEquiv_apply ..

/-- The base change to `K` of the restriction of `g` to `𝒢` is the point of `K ⊗[O] O[𝒢]` that
corresponds to `g`. -/
theorem baseChangePointsMulEquiv_restrictPointsMulEquiv (g : WithConv (H →ₐ[K] K)) :
    AlgHom.baseChangePointsMulEquiv (k := O) (K := K) (𝒢.restrictPointsMulEquiv g) =
      BialgHom.mapDomain (FiniteTypeCommHopfAlgCat.toBialgHom 𝒢.genericFiberIso.hom) g := by
  rw [← MulEquiv.eq_symm_apply]
  ext a
  simp

/-- A point of `G(K)` is integral for `𝒢` exactly when its restriction to `𝒢` comes from a point of
`𝒢(O)`. -/
theorem restrictPointsMulEquiv_mem_range_iff {g : WithConv (H →ₐ[K] K)} :
    𝒢.restrictPointsMulEquiv g ∈ (AlgHom.mapValue (H := 𝒢.coord) (Algebra.ofId O K)).range ↔
      g ∈ 𝒢.integralPoints := by
  rw [mem_integralPoints_iff_mapDomain, mem_integralPoints_iff_exists, MonoidHom.mem_range,
    ← baseChangePointsMulEquiv_restrictPointsMulEquiv]
  simp [AlgHom.pointsBaseChange_def]

/-- The cocharacter of the generic fibre of a smooth model `𝒢` defined by a cocharacter of `𝒢`. -/
noncomputable abbrev genericFiberCocharacter (l : 𝒢.coord →ₐc[O] LaurentPolynomial O) :
    H →ₐc[K] LaurentPolynomial K :=
  (l.baseChangeCocharacter K).comp (FiniteTypeCommHopfAlgCat.toBialgHom 𝒢.genericFiberIso.inv)

variable {𝒢} {l : 𝒢.coord →ₐc[O] LaurentPolynomial O} {g : WithConv (H →ₐ[K] K)}

/-- Pulling back the base change of the restriction of `g` along `H ≅ K ⊗[O] O[𝒢]` gives `g`. -/
private theorem mapDomain_inv_baseChangePointsMulEquiv (g : WithConv (H →ₐ[K] K)) :
    BialgHom.mapDomain (FiniteTypeCommHopfAlgCat.toBialgHom 𝒢.genericFiberIso.inv)
      (AlgHom.baseChangePointsMulEquiv (k := O) (K := K) (𝒢.restrictPointsMulEquiv g)) = g := by
  rw [baseChangePointsMulEquiv_restrictPointsMulEquiv]
  ext h
  rw [BialgHom.mapDomain_apply_apply, BialgHom.mapDomain_apply_apply,
    FiniteTypeCommHopfAlgCat.toBialgHom_hom_inv_apply]

/-- The comorphism `H → K ⊗[O] O[𝒢]` of the identification of the generic fibre is surjective. -/
private theorem surjective_genericFiberIso_inv :
    Function.Surjective (FiniteTypeCommHopfAlgCat.toBialgHom 𝒢.genericFiberIso.inv) :=
  fun a ↦ ⟨_, FiniteTypeCommHopfAlgCat.toBialgHom_inv_hom_apply 𝒢.genericFiberIso a⟩

/-- Restriction to `𝒢` identifies `P(λ)(K)` for a cocharacter `λ` of `𝒢` and for the cocharacter of
the generic fibre that it defines. -/
@[simp]
theorem restrictPointsMulEquiv_mem_parabolic_iff :
    𝒢.restrictPointsMulEquiv g ∈ parabolic K l ↔
      g ∈ parabolic K (𝒢.genericFiberCocharacter l) := by
  rw [← baseChangePointsMulEquiv_mem_parabolic_iff (S := K),
    BialgHom.mem_parabolic_iff_of_surjective _ surjective_genericFiberIso_inv,
    mapDomain_inv_baseChangePointsMulEquiv]

/-- Restriction to `𝒢` identifies `Z(λ)(K)` for a cocharacter `λ` of `𝒢` and for the cocharacter of
the generic fibre that it defines. -/
@[simp]
theorem restrictPointsMulEquiv_mem_levi_iff :
    𝒢.restrictPointsMulEquiv g ∈ levi K l ↔
      g ∈ levi K (𝒢.genericFiberCocharacter l) := by
  rw [← baseChangePointsMulEquiv_mem_levi_iff (S := K),
    mem_levi_iff_of_surjective _ surjective_genericFiberIso_inv,
    mapDomain_inv_baseChangePointsMulEquiv]

/-- Restriction to `𝒢` identifies `U(λ)(K)` for a cocharacter `λ` of `𝒢` and for the cocharacter of
the generic fibre that it defines. -/
@[simp]
theorem restrictPointsMulEquiv_mem_unipotent_iff :
    𝒢.restrictPointsMulEquiv g ∈ unipotent K l ↔
      g ∈ unipotent K (𝒢.genericFiberCocharacter l) := by
  rw [← baseChangePointsMulEquiv_mem_unipotent_iff (S := K),
    BialgHom.mem_unipotent_iff_of_surjective _ surjective_genericFiberIso_inv,
    mapDomain_inv_baseChangePointsMulEquiv]

variable [FaithfulSMul O K]

/-- **Integral points are in good position with respect to `P(λ)`.** If `z ∈ Z(λ)(K)` and
`u ∈ U(λ)(K)`, and `z u` is integral for `𝒢`, then `z` is integral. -/
theorem mem_integralPoints_of_mul_mem {z u : WithConv (H →ₐ[K] K)}
    (hz : z ∈ levi K (𝒢.genericFiberCocharacter l))
    (hu : u ∈ unipotent K (𝒢.genericFiberCocharacter l))
    (hzu : z * u ∈ 𝒢.integralPoints) : z ∈ 𝒢.integralPoints := by
  rw [← restrictPointsMulEquiv_mem_levi_iff] at hz
  rw [← restrictPointsMulEquiv_mem_unipotent_iff] at hu
  rw [← restrictPointsMulEquiv_mem_range_iff, map_mul] at hzu
  rw [← restrictPointsMulEquiv_mem_range_iff]
  obtain ⟨w, hw⟩ := hzu
  have hwP : w ∈ parabolic O l := (mapValue_mem_parabolic_iff
    (φ := Algebra.ofId O K) (FaithfulSMul.algebraMap_injective O K)).mp
      (hw ▸ mul_mem (levi_le_parabolic hz) (unipotent_le_parabolic hu))
  obtain ⟨huP, hu1⟩ := mem_unipotent_iff.mp hu
  -- The limit of `w` is a point over `O`, and over `K` it is the limit `z` of `z u`.
  refine ⟨limit O l ⟨w, hwP⟩, ?_⟩
  rw [mapValue_limit]
  calc limit K l ⟨_, parabolic_le_comap _ hwP⟩
    _ = limit K l (⟨_, levi_le_parabolic hz⟩ * ⟨_, huP⟩) := congrArg _ (Subtype.ext hw)
    _ = _ := by rw [map_mul, hu1, mul_one, limit_of_mem_levi hz]

/-- **`P(λ)(K) ∩ 𝒢(O) = (Z(λ)(K) ∩ 𝒢(O)) (U(λ)(K) ∩ 𝒢(O))`** for a cocharacter `λ` of a smooth model
`𝒢`. -/
theorem parabolic_inf_integralPoints (l : 𝒢.coord →ₐc[O] LaurentPolynomial O) :
    ((parabolic K (𝒢.genericFiberCocharacter l) ⊓ 𝒢.integralPoints : Subgroup _) :
        Set (WithConv (H →ₐ[K] K))) =
      ((levi K (𝒢.genericFiberCocharacter l) ⊓ 𝒢.integralPoints : Subgroup _) :
        Set (WithConv (H →ₐ[K] K))) *
      ((unipotent K (𝒢.genericFiberCocharacter l) ⊓ 𝒢.integralPoints : Subgroup _) :
        Set (WithConv (H →ₐ[K] K))) := by
  refine subset_antisymm (fun g hg ↦ ?_) ?_
  · have hz := limit_mem_levi ⟨g, hg.1⟩
    have hu := limit_inv_mul_mem_unipotent hg.1
    have hzO := mem_integralPoints_of_mul_mem hz hu (by simpa using hg.2)
    exact ⟨_, ⟨hz, hzO⟩, _, ⟨hu, 𝒢.integralPoints.mul_mem (inv_mem hzO) hg.2⟩,
      mul_inv_cancel_left _ _⟩
  · rintro _ ⟨z, hz, u, hu, rfl⟩
    exact ⟨mul_mem (levi_le_parabolic hz.1) (unipotent_le_parabolic hu.1), mul_mem hz.2 hu.2⟩

end Restrict

variable {O K : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [HenselianLocalRing O] [Finite (ResidueField O)] [Field K] [Algebra O K] [IsFractionRing O K]
  {H : FiniteTypeCommHopfAlgCat.{u, u} K} {𝒢 : SmoothModel O K H}
  {l : 𝒢.coord →ₐc[O] LaurentPolynomial O}

/-- **Iwasawa decomposition** `G(K) = Z(λ)(K) U(λ)(K) 𝒢(O)` for a smooth model `𝒢` of `G` with
connected fibres, for instance a reductive model, and a cocharacter `λ` of `𝒢` such that `P(λ)` is a
parabolic subgroup of `𝒢`. Here `λ` is regarded as a cocharacter of `G` by means of the
identification of `G` with the generic fibre of `𝒢`. -/
theorem levi_mul_unipotent_mul_integralPoints_eq_univ (h𝒢 : 𝒢.HasConnectedFibers)
    (hl : HopfIdeal.IsParabolicOver O (.of O 𝒢.coord) (parabolicDefiningHopfIdeal l)) :
    (levi K (𝒢.genericFiberCocharacter l) : Set (WithConv (H →ₐ[K] K))) *
      (unipotent K (𝒢.genericFiberCocharacter l) : Set (WithConv (H →ₐ[K] K))) *
      (𝒢.integralPoints : Set (WithConv (H →ₐ[K] K))) = Set.univ := by
  have : ConnectedSpace (PrimeSpectrum (ResidueField O ⊗[O] 𝒢.coord)) :=
    h𝒢.specialFiber.connectedSpace
  have := h𝒢.connectedSpace_baseChange
  refine Set.eq_univ_of_forall fun g ↦ ?_
  obtain ⟨w, q, hq, hwq⟩ := exists_mapValue_ofId_mul_eq hl (𝒢.restrictPointsMulEquiv g⁻¹)
  obtain ⟨w', hw'⟩ := 𝒢.restrictPointsMulEquiv.surjective (AlgHom.mapValue (Algebra.ofId O K) w)
  obtain ⟨q, rfl⟩ := 𝒢.restrictPointsMulEquiv.surjective q
  rw [restrictPointsMulEquiv_mem_parabolic_iff] at hq
  rw [← hw', ← map_mul, 𝒢.restrictPointsMulEquiv.apply_eq_iff_eq] at hwq
  refine ⟨q⁻¹, ⟨_, limit_mem_levi ⟨_, inv_mem hq⟩, _, limit_inv_mul_mem_unipotent (inv_mem hq),
    mul_inv_cancel_left _ _⟩, w'⁻¹, inv_mem ?_, by simp [← mul_inv_rev, hwq]⟩
  exact 𝒢.restrictPointsMulEquiv_mem_range_iff.mp (hw' ▸ ⟨w, rfl⟩)

/-- **The Iwasawa cells.** Let `𝒢` be a smooth model of `G` with connected fibres, for instance a
reductive model, and `λ` a cocharacter of `𝒢` such that `P(λ)` is a parabolic subgroup of `𝒢`. Then
`z ↦ U(λ)(K) z 𝒢(O)` is a bijection from `Z(λ)(K) ⧸ (Z(λ)(K) ∩ 𝒢(O))` to the set of double cosets
of `U(λ)(K)` and `𝒢(O)` in `G(K)`. -/
noncomputable def iwasawaCellEquiv (h𝒢 : 𝒢.HasConnectedFibers)
    (hl : HopfIdeal.IsParabolicOver O (.of O 𝒢.coord) (parabolicDefiningHopfIdeal l)) :
    levi K (𝒢.genericFiberCocharacter l) ⧸
        𝒢.integralPoints.subgroupOf (levi K (𝒢.genericFiberCocharacter l)) ≃
      DoubleCoset.Quotient
        (unipotent K (𝒢.genericFiberCocharacter l) : Set (WithConv (H →ₐ[K] K)))
        𝒢.integralPoints :=
  Subgroup.quotientComapEquivDoubleCoset (φ := (levi K _).subtype)
    (fun z ↦ BialgHom.range_subtype_levi_le_normalizer_unipotent _ ⟨z, rfl⟩)
    (fun z _ hu ↦ mem_integralPoints_of_mul_mem z.property hu)
    (by simpa using levi_mul_unipotent_mul_integralPoints_eq_univ h𝒢 hl)

/-- The bijection `iwasawaCellEquiv` sends the class of `z` to the cell `U(λ)(K) z 𝒢(O)`. -/
@[simp]
theorem iwasawaCellEquiv_mk (h𝒢 : 𝒢.HasConnectedFibers)
    (hl : HopfIdeal.IsParabolicOver O (.of O 𝒢.coord) (parabolicDefiningHopfIdeal l))
    (z : levi K (𝒢.genericFiberCocharacter l)) :
    iwasawaCellEquiv h𝒢 hl (QuotientGroup.mk z) =
      DoubleCoset.mk (unipotent K (𝒢.genericFiberCocharacter l)) 𝒢.integralPoints z :=
  Subgroup.quotientComapEquivDoubleCoset_mk _ _ _ z

end TauCeti.IntegralModel.SmoothModel
