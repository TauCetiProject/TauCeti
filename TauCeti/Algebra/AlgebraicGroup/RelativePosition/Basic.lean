/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.WeylGroup
public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.BaseChange
public import Mathlib.GroupTheory.DoubleCoset
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
import TauCeti.Algebra.Algebra.Tower
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BaseChange.Points
import TauCeti.GroupTheory.DoubleCoset.Identity
import TauCeti.GroupTheory.DoubleCoset.Inv
import TauCeti.GroupTheory.DoubleCoset.Map
import TauCeti.RingTheory.DiscreteValuationRing.FractionRing

/-!
# Relative position with respect to a cocharacter

Let `G = Spec H` be an affine group scheme over a commutative ring `R`, let `O` be a discrete
valuation ring which is an `R`-algebra, and let `K` be its fraction field. For a cocharacter `l` of
`G`, a point `g ∈ G(K)` has *relative position* `l` when it lies in the double coset
`G(O) l(ϖ) G(O)` of the value of `l` at a uniformizer `ϖ` of `O`
(`TauCeti.Cocharacter.HasRelativePosition`).

This is the position of a modification of `G`-torsors. Let `E₁` and `E₂` be trivial `G`-torsors
over `O` with trivializations `e₁` and `e₂`, and let `α` be an isomorphism between them over `K`.
Then `α(e₁) = e₂ g` for some `g ∈ G(K)`, and other trivializations replace `g` by an element of
`G(O) g G(O)`. So the relative position depends on `α` only
(`TauCeti.Cocharacter.hasRelativePosition_mapValue_mul_iff`,
`TauCeti.Cocharacter.hasRelativePosition_mul_mapValue_iff`). It does not depend on the uniformizer
(`TauCeti.Cocharacter.hasRelativePosition_iff_mem_doubleCoset`). The inverse modification has the
opposite position, and the trivial position means that `α` extends to `O`.

The cases of interest are `O = k⟦t⟧`, for which the double cosets are the Schubert cells of the
affine Grassmannian, `O = B_dR⁺`, for which they are the Schubert cells of the
`B_dR⁺`-Grassmannian and bound the modifications of vector bundles on the Fargues–Fontaine curve,
and the ring of integers `O` of a `p`-adic field `K` with `G` defined over `R = O`, for which they
are the double cosets of the Cartan decomposition of `G(K)`.

## Main definitions

* `TauCeti.Cocharacter.HasRelativePosition O l g`: the point `g ∈ G(K)` lies in `G(O) l(ϖ) G(O)`.
* `TauCeti.Cocharacter.schubertCell O l`: the Schubert cell `G(O) l(ϖ) G(O) / G(O)`, the cosets of
  the points of relative position `l`.

## Main results

* `TauCeti.Cocharacter.hasRelativePosition_iff_mem_doubleCoset`: independence of the uniformizer.
* `TauCeti.Cocharacter.hasRelativePosition_oppositeCocharacter_inv_iff`: the position of `g⁻¹`.
* `TauCeti.Cocharacter.hasRelativePosition_conjCocharacter_iff` and
  `BialgHom.hasRelativePosition_cocharacter_comp_iff_of_mem_weylGroup`: conjugate cocharacters
  define the same position, in particular those in one orbit of the Weyl group.
* `BialgHom.hasRelativePosition_cocharacter_one_iff`: the points of trivial position are the points
  of `G(O)`.
* `TauCeti.Cocharacter.hasRelativePosition_baseChangeCocharacter_iff`: independence of the base
  ring.
* `TauCeti.Cocharacter.HasRelativePosition.mapDomain`: a homomorphism `G → G'` maps the position `l`
  to its image.
* `TauCeti.Cocharacter.HasRelativePosition.mapValue`: compatibility with unramified extensions
  of `O`.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459, §VI.2.
* P. Scholze and J. Weinstein, *Berkeley lectures on p-adic geometry* (2020), §19.2.
-/

public section

open DoubleCoset WithConv
open scoped TensorProduct

namespace TauCeti.Cocharacter

variable {R H K : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H] [CommRing K] [Algebra R K]

section Ring

variable (O : Type*) [CommRing O] [Algebra R O] [Algebra O K] [IsScalarTower R O K]

/-- The point `g ∈ G(K)` has **relative position** `l` over `O`, for a cocharacter `l` of the affine
group `G = Spec H`, if it lies in the double coset `G(O) l(ϖ) G(O)` for a uniformizer `ϖ` of `O`.
Here `K` is meant to be the fraction field of a discrete valuation ring `O`, in which case every
uniformizer gives the same double coset (`hasRelativePosition_iff_mem_doubleCoset`). -/
def HasRelativePosition (l : H →ₐc[R] LaurentPolynomial R) (g : WithConv (H →ₐ[R] K)) : Prop :=
  ∃ (ϖ : O) (u : Kˣ), Irreducible ϖ ∧ algebraMap O K ϖ = u ∧
    g ∈ doubleCoset (pointsHom K l u)
      (AlgHom.mapValue (H := H) (IsScalarTower.toAlgHom R O K)).range
      (AlgHom.mapValue (H := H) (IsScalarTower.toAlgHom R O K)).range

/-- The **Schubert cell** `G(O) l(ϖ) G(O) / G(O)` of a cocharacter `l` of `G = Spec H`: the cosets
`g G(O)` in `G(K) / G(O)` of the points `g` of relative position `l`. -/
def schubertCell (l : H →ₐc[R] LaurentPolynomial R) :
    Set (WithConv (H →ₐ[R] K) ⧸ (AlgHom.mapValue (H := H) (IsScalarTower.toAlgHom R O K)).range) :=
  {x | ∃ g : WithConv (H →ₐ[R] K), HasRelativePosition O l g ∧ (g : _ ⧸ _) = x}

variable {O} {l : H →ₐc[R] LaurentPolynomial R} {g : WithConv (H →ₐ[R] K)}

/-- The defining condition of `HasRelativePosition`: membership in the double coset of the value of
the cocharacter at some uniformizer. -/
theorem hasRelativePosition_iff :
    HasRelativePosition O l g ↔ ∃ (ϖ : O) (u : Kˣ), Irreducible ϖ ∧ algebraMap O K ϖ = u ∧
      g ∈ doubleCoset (pointsHom K l u)
        (AlgHom.mapValue (H := H) (IsScalarTower.toAlgHom R O K)).range
        (AlgHom.mapValue (H := H) (IsScalarTower.toAlgHom R O K)).range :=
  Iff.rfl

/-- The value of the cocharacter `l` at a uniformizer has relative position `l`. -/
theorem hasRelativePosition_pointsHom (l : H →ₐc[R] LaurentPolynomial R) {ϖ : O} {u : Kˣ}
    (hϖ : Irreducible ϖ) (hu : algebraMap O K ϖ = u) :
    HasRelativePosition O l (pointsHom K l u) :=
  ⟨ϖ, u, hϖ, hu, mem_doubleCoset_self _ _ _⟩

-- The invariance under `G(O)` is not a simp lemma: `AlgHom.mapValue_apply` rewrites the left-hand
-- side.
/-- Left multiplication by a point of `G(O)` does not change the relative position. -/
theorem hasRelativePosition_mapValue_mul_iff (a : WithConv (H →ₐ[R] O)) :
    HasRelativePosition O l (AlgHom.mapValue (IsScalarTower.toAlgHom R O K) a * g) ↔
      HasRelativePosition O l g := by
  simp only [hasRelativePosition_iff, mul_mem_doubleCoset_iff (MonoidHom.mem_range.mpr ⟨a, rfl⟩)]

/-- Right multiplication by a point of `G(O)` does not change the relative position. -/
theorem hasRelativePosition_mul_mapValue_iff (a : WithConv (H →ₐ[R] O)) :
    HasRelativePosition O l (g * AlgHom.mapValue (IsScalarTower.toAlgHom R O K) a) ↔
      HasRelativePosition O l g := by
  simp only [hasRelativePosition_iff,
    mul_mem_doubleCoset_iff_right (MonoidHom.mem_range.mpr ⟨a, rfl⟩)]

/-- The defining condition of the Schubert cell: `x` is the coset of a point of relative position
`l`. -/
theorem mem_schubertCell_iff
    {x : WithConv (H →ₐ[R] K) ⧸ (AlgHom.mapValue (H := H) (IsScalarTower.toAlgHom R O K)).range} :
    x ∈ schubertCell O l ↔
      ∃ g : WithConv (H →ₐ[R] K), HasRelativePosition O l g ∧ (g : _ ⧸ _) = x :=
  Iff.rfl

/-- The coset of `g` lies in the Schubert cell of `l` exactly when `g` has relative position `l`. -/
@[simp]
theorem mk_mem_schubertCell_iff :
    (g : WithConv (H →ₐ[R] K) ⧸
      (AlgHom.mapValue (H := H) (IsScalarTower.toAlgHom R O K)).range) ∈ schubertCell O l ↔
        HasRelativePosition O l g := by
  refine ⟨?_, fun h ↦ ⟨g, h, rfl⟩⟩
  rintro ⟨g', hg', h⟩
  obtain ⟨a, ha⟩ := QuotientGroup.eq.mp h
  rwa [← mul_inv_cancel_left g' g, ← ha, hasRelativePosition_mul_mapValue_iff]

/-- **The position of the inverse modification**: if `g` has relative position `l`, then `g⁻¹` has
the relative position given by the opposite cocharacter `t ↦ l(t⁻¹)`. -/
@[simp]
theorem hasRelativePosition_oppositeCocharacter_inv_iff :
    HasRelativePosition O l.oppositeCocharacter g⁻¹ ↔ HasRelativePosition O l g := by
  simp only [hasRelativePosition_iff, pointsHom_oppositeCocharacter, map_inv,
    inv_mem_doubleCoset_inv_iff]

/-- **Conjugate cocharacters define the same relative position**, for the conjugation by a point of
`G(R)`. -/
@[simp]
theorem hasRelativePosition_conjCocharacter_iff (c : WithConv (H →ₐ[R] R)) :
    HasRelativePosition O (l.conjCocharacter c) g ↔ HasRelativePosition O l g := by
  have hc : AlgHom.mapValue (H := H) (Algebra.ofId R K) c ∈
      (AlgHom.mapValue (H := H) (IsScalarTower.toAlgHom R O K)).range :=
    ⟨AlgHom.mapValue (Algebra.ofId R O) c, AlgHom.mapValue_mapValue_ofId _ c⟩
  have h (u : Kˣ) := doubleCoset_eq_of_mem
    (mul_mul_mem_doubleCoset hc (mem_doubleCoset_self _ _ (pointsHom K l u)) (inv_mem hc))
  simp only [hasRelativePosition_iff, BialgHom.pointsHom_conjCocharacter, h]

/-- **Functoriality in the group.** Let the homomorphism `G → G'` be given by `φ` on coordinate
rings. If `g` has relative position `l`, then the image of `g` in `G'(K)` has as relative position
the cocharacter `𝔾ₘ → G → G'`. -/
theorem HasRelativePosition.mapDomain (h : HasRelativePosition O l g) {H' : Type*} [CommRing H']
    [HopfAlgebra R H'] (φ : H' →ₐc[R] H) :
    HasRelativePosition O (l.comp φ) (BialgHom.mapDomain φ g) := by
  obtain ⟨ϖ, u, hϖ, hu, h⟩ := h
  have hO : ∀ x ∈ (AlgHom.mapValue (H := H) (IsScalarTower.toAlgHom R O K)).range,
      BialgHom.mapDomain φ x ∈
        (AlgHom.mapValue (H := H') (IsScalarTower.toAlgHom R O K)).range := by
    rintro _ ⟨a, rfl⟩
    exact ⟨BialgHom.mapDomain φ a, (BialgHom.mapDomain_mapValue_apply ..).symm⟩
  refine ⟨ϖ, u, hϖ, hu, ?_⟩
  simpa only [pointsHom_apply, BialgHom.mapDomain_comp, MonoidHom.comp_apply] using
    map_mem_doubleCoset (BialgHom.mapDomain φ) hO hO h

/-- **Compatibility with unramified extensions.** Let `f : K → K'` restrict to a homomorphism
`O → O'` which sends uniformizers to uniformizers. If `g ∈ G(K)` has relative position `l` over `O`,
then its image in `G(K')` has relative position `l` over `O'`. -/
theorem HasRelativePosition.mapValue (h : HasRelativePosition O l g) {O' K' : Type*}
    [CommRing O'] [Algebra R O'] [CommRing K'] [Algebra R K'] [Algebra O' K']
    [IsScalarTower R O' K']
    (φ : O →ₐ[R] O') (f : K →ₐ[R] K')
    (hf : f.comp (IsScalarTower.toAlgHom R O K) = (IsScalarTower.toAlgHom R O' K').comp φ)
    (hφ : ∀ ϖ, Irreducible ϖ → Irreducible (φ ϖ)) :
    HasRelativePosition O' l (AlgHom.mapValue f g) := by
  obtain ⟨ϖ, u, hϖ, hu, h⟩ := h
  have hO : ∀ x ∈ (AlgHom.mapValue (H := H) (IsScalarTower.toAlgHom R O K)).range,
      AlgHom.mapValue f x ∈ (AlgHom.mapValue (H := H) (IsScalarTower.toAlgHom R O' K')).range := by
    rintro _ ⟨a, rfl⟩
    exact ⟨AlgHom.mapValue φ a, by rw [AlgHom.mapValue_mapValue, AlgHom.mapValue_mapValue, hf]⟩
  refine ⟨φ ϖ, Units.map f.toMonoidHom u, hφ ϖ hϖ, ?_, ?_⟩
  · simpa [hu] using (DFunLike.congr_fun hf ϖ).symm
  · rw [← mapValue_pointsHom]
    exact map_mem_doubleCoset (AlgHom.mapValue f) hO hO h

/-- **Relative positions do not depend on the base ring**: for an `R`-algebra `S` and an `S`-algebra
`O`, a point of `G(K)` has relative position `l` exactly when the corresponding point of `G_S(K)`
has as relative position the base change of `l` to `S`. -/
@[simp]
theorem hasRelativePosition_baseChangeCocharacter_iff (S : Type*) [CommRing S] [Algebra R S]
    [Algebra S O] [Algebra S K] [IsScalarTower R S O] [IsScalarTower R S K] [IsScalarTower S O K] :
    HasRelativePosition O (l.baseChangeCocharacter S)
        (AlgHom.baseChangePointsMulEquiv (k := R) (K := S) (A := H) g) ↔
      HasRelativePosition O l g := by
  let e := AlgHom.baseChangePointsMulEquiv (k := R) (K := S) (A := H) (R := K)
  have hO : ((AlgHom.mapValue (H := S ⊗[R] H) (IsScalarTower.toAlgHom S O K)).range : Set _) =
      e '' (AlgHom.mapValue (H := H) (IsScalarTower.toAlgHom R O K)).range := by
    have h (a : WithConv (H →ₐ[R] O)) :
        AlgHom.mapValue (IsScalarTower.toAlgHom S O K) (AlgHom.baseChangePointsMulEquiv a) =
          e (AlgHom.mapValue (IsScalarTower.toAlgHom R O K) a) := by
      rw [AlgHom.mapValue_baseChangePointsMulEquiv, IsScalarTower.restrictScalars_toAlgHom]
    rw [MonoidHom.coe_range, MonoidHom.coe_range, ← Set.range_comp,
      ← (AlgHom.baseChangePointsMulEquiv (k := R) (K := S) (A := H) (R := O)).surjective.range_comp]
    exact congrArg Set.range (funext h)
  simp only [hasRelativePosition_iff, hO, ← baseChangePointsMulEquiv_pointsHom]
  exact exists₂_congr fun _ _ ↦ and_congr_right' <| and_congr_right' <|
    mem_doubleCoset_image_iff e.injective _ _ _ _

end Ring

section DiscreteValuationRing

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra R O]
  [Algebra O K] [IsScalarTower R O K]
  {l : H →ₐc[R] LaurentPolynomial R} {g : WithConv (H →ₐ[R] K)}

/-- The values of a cocharacter at two uniformizers differ by a factor in `G(O)`. -/
theorem exists_pointsHom_eq_mul_mapValue {ϖ ϖ' : O} {u u' : Kˣ} (hϖ : Irreducible ϖ)
    (hu : algebraMap O K ϖ = u) (hϖ' : Irreducible ϖ') (hu' : algebraMap O K ϖ' = u') :
    ∃ b : WithConv (H →ₐ[R] O), pointsHom K l u' =
      pointsHom K l u * AlgHom.mapValue (IsScalarTower.toAlgHom R O K) b := by
  obtain ⟨v, rfl⟩ := IsDiscreteValuationRing.associated_of_irreducible O hϖ hϖ'
  refine ⟨pointsHom O l v, ?_⟩
  rw [mapValue_pointsHom, ← map_mul]
  exact congrArg _ (Units.ext (by simp [← hu, ← hu']))

/-- **The relative position does not depend on the uniformizer**: it is membership in the double
coset `G(O) l(ϖ) G(O)` for any given uniformizer `ϖ` of the discrete valuation ring `O`. -/
theorem hasRelativePosition_iff_mem_doubleCoset {ϖ : O} {u : Kˣ} (hϖ : Irreducible ϖ)
    (hu : algebraMap O K ϖ = u) :
    HasRelativePosition O l g ↔ g ∈ doubleCoset (pointsHom K l u)
      (AlgHom.mapValue (H := H) (IsScalarTower.toAlgHom R O K)).range
      (AlgHom.mapValue (H := H) (IsScalarTower.toAlgHom R O K)).range := by
  refine ⟨?_, fun h ↦ ⟨ϖ, u, hϖ, hu, h⟩⟩
  rintro ⟨ϖ', u', hϖ', hu', h⟩
  obtain ⟨b, hb⟩ := exists_pointsHom_eq_mul_mapValue (l := l) hϖ hu hϖ' hu'
  have hO : AlgHom.mapValue (IsScalarTower.toAlgHom R O K) b ∈
      (AlgHom.mapValue (H := H) (IsScalarTower.toAlgHom R O K)).range := ⟨b, rfl⟩
  rwa [hb, doubleCoset_eq_of_mem
    (mul_mem_doubleCoset_of_mem_right (mem_doubleCoset_self _ _ _) hO)] at h

end DiscreteValuationRing

end TauCeti.Cocharacter

namespace BialgHom

open TauCeti TauCeti.Cocharacter

variable {R H K X O : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H] [CommRing K]
  [Algebra R K] [CommGroup X] [CommRing O] [Algebra R O] [Algebra O K] [IsScalarTower R O K]
  {g : WithConv (H →ₐ[R] K)}

/-- If `g` has the relative position given by the cocharacter `ψ` of `D(X)`, then `g⁻¹` has the one
given by `ψ⁻¹`. -/
theorem hasRelativePosition_cocharacter_inv_iff (π : H →ₐc[R] MonoidAlgebra R X)
    (ψ : X →* Multiplicative ℤ) :
    HasRelativePosition O (π.cocharacter ψ⁻¹) g⁻¹ ↔ HasRelativePosition O (π.cocharacter ψ) g := by
  rw [cocharacter_inv, hasRelativePosition_oppositeCocharacter_inv_iff]

/-- **Trivial relative position.** A point of `G(K)` has the relative position of the trivial
cocharacter exactly when it is a point of `G(O)`, that is, when the modification extends to an
isomorphism over `O`. -/
@[simp]
theorem hasRelativePosition_cocharacter_one_iff [IsDomain O] [IsDiscreteValuationRing O]
    [IsFractionRing O K] (π : H →ₐc[R] MonoidAlgebra R X) :
    HasRelativePosition O (π.cocharacter 1) g ↔
      g ∈ (AlgHom.mapValue (H := H) (IsScalarTower.toAlgHom R O K)).range := by
  obtain ⟨ϖ, u, hϖ, hu⟩ := IsDiscreteValuationRing.exists_irreducible_algebraMap_eq_unit O K
  rw [hasRelativePosition_iff_mem_doubleCoset hϖ hu, pointsHom_cocharacter_one,
    doubleCoset_one_self, SetLike.mem_coe]

/-- **Cocharacters in one orbit of the Weyl group define the same relative position.** With the
longest element of the Weyl group and `hasRelativePosition_cocharacter_inv_iff` this gives the
position `-w₀ μ` for the inverse of a point of dominant position `μ`. -/
theorem hasRelativePosition_cocharacter_comp_iff_of_mem_weylGroup [ConnectedSpace (PrimeSpectrum R)]
    {π : H →ₐc[R] MonoidAlgebra R X} {hπ : Function.Surjective π} {w : MulAut X}
    (hw : w ∈ weylGroup π hπ) (ψ : X →* Multiplicative ℤ) :
    HasRelativePosition O (π.cocharacter (ψ.comp w.toMonoidHom)) g ↔
      HasRelativePosition O (π.cocharacter ψ) g := by
  obtain ⟨n, rfl⟩ := (mem_weylGroup_iff_exists_normalizerCharacterHom_eq π hπ).mp hw
  rw [← inv_inv n, ← conjCocharacter_cocharacter, hasRelativePosition_conjCocharacter_iff]

end BialgHom
