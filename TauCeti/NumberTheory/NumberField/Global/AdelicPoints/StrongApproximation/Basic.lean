/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.DoubleCoset
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Away.Basic
import TauCeti.Topology.Algebra.Group.DenseRange
import TauCeti.Topology.Algebra.Group.OpenQuotient

/-!
# Strong approximation for an affine group

Let `R` be a Dedekind domain with fraction field `K`, let `G = Spec H` be an affine group over `K`
and let `S` be a set of height one primes of `R`. Write `G(K_S)` for the group of adelic points
whose component at every finite place outside `S` is trivial; the infinite components are arbitrary.
The group `G` has *strong approximation* with respect to the infinite places and `S` when
`G(K) G(K_S)` is dense in `G(𝔸_K)`. For a number field `K` and `R = 𝓞 K` this is strong
approximation with respect to the set of places consisting of `S` and the archimedean places.

This holds exactly when `G(K)` is dense in the points `G(𝔸_{K,f}^S)` over the finite
adeles away from `S`. It then gives `G(𝔸_{K,f}^S) = G(K) U` for every open subgroup `U`. For `S = ∅`
it says that `G(K)` is dense in `G(𝔸_{K,f})`, and then `G(K)\G(𝔸_{K,f})/U` is a point for every
open subgroup `U`.

## Main definitions

* `TauCeti.AdelicPoints.finiteSupportedOn R K H S`: the subgroup `G(K_S)` of `G(𝔸_K)`.
* `TauCeti.AdelicPoints.HasStrongApproximation R K H S`: strong approximation with respect to the
  infinite places and `S`.

## Main results

* `TauCeti.AdelicPoints.hasStrongApproximation_iff_denseRange_finiteAwayDiagonal`: strong
  approximation means that `G(K)` is dense in `G(𝔸_{K,f}^S)`.
* `TauCeti.AdelicPoints.hasStrongApproximation_empty_iff`: for `S = ∅` it means that `G(K)` is dense
  in `G(𝔸_{K,f})`.
* `TauCeti.AdelicPoints.HasStrongApproximation.mono`: strong approximation for `S` implies strong
  approximation for every larger set.
* `TauCeti.AdelicPoints.HasStrongApproximation.exists_finiteAwayDiagonal_mul_eq`:
  `G(𝔸_{K,f}^S) = G(K) U`.
* `TauCeti.AdelicPoints.HasStrongApproximation.subsingleton_doubleCosetQuotient`: the class set
  `G(K)\G(𝔸_{K,f})/U` is a point.
* `TauCeti.AdelicPoints.HasStrongApproximation.of_denseRange_mapDomain`: strong approximation passes
  from `G'` to `G` along a homomorphism `G' → G` with dense image on the points away from `S`.

## References

* A. S. Rapinchuk, *On strong approximation for algebraic groups*, MSRI Publications 61 (2014),
  arXiv:1207.4425, §2.1, Definition, p. 7.
* A. Borel, *Some finiteness properties of adele groups over number fields*, Publ. Math. IHÉS 16
  (1963), §2.6, p. 13.
-/

public section

open IsDedekindDomain HeightOneSpectrum NumberField Topology WithConv
open scoped Pointwise

namespace TauCeti.AdelicPoints

variable (R K H : Type*) [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [CommRing H] [HopfAlgebra K H] {S T : Set (HeightOneSpectrum R)}

/-- The subgroup `G(K_S)` of the adelic points whose component at every finite place outside `S` is
trivial. The infinite components are arbitrary. -/
noncomputable def finiteSupportedOn (S : Set (HeightOneSpectrum R)) :
    Subgroup (AdelicPoints R K H) :=
  ((finiteAwayProjection R K H S).comp (finiteProjection R K H)).ker

/-- `G(K_S)` is the kernel of the projection of the finite component away from `S`. -/
theorem finiteSupportedOn_def (S : Set (HeightOneSpectrum R)) :
    finiteSupportedOn R K H S =
      ((finiteAwayProjection R K H S).comp (finiteProjection R K H)).ker :=
  (rfl)

/-- An affine group `G = Spec H` has **strong approximation** with respect to the infinite places
and the set `S` of finite places when `G(K) G(K_S)` is dense in `G(𝔸_K)`. -/
def HasStrongApproximation (S : Set (HeightOneSpectrum R)) : Prop :=
  Dense ((diagonal R K H).range * finiteSupportedOn R K H S : Set (AdelicPoints R K H))

variable {R K H}

/-- Strong approximation is the density of the set `G(K) G(K_S)` in `G(𝔸_K)`. -/
theorem hasStrongApproximation_def : HasStrongApproximation R K H S ↔
    Dense ((diagonal R K H).range * finiteSupportedOn R K H S : Set (AdelicPoints R K H)) :=
  Iff.rfl

/-- An adelic point lies in `G(K_S)` exactly when its component at every finite place outside `S` is
trivial. -/
@[simp]
theorem mem_finiteSupportedOn_iff {x : AdelicPoints R K H} :
    x ∈ finiteSupportedOn R K H S ↔ ∀ v ∉ S, localProjection R K H v x = 1 := by
  rw [finiteSupportedOn_def, MonoidHom.mem_ker, MonoidHom.comp_apply]
  constructor
  · intro h v hv
    refine WithConv.ofConv_injective (AlgHom.ext fun a ↦ ?_)
    simpa [algebraMap_adicCompletion] using
      congrArg (fun y : FiniteAwayPoints R K H S ↦ y.ofConv a ⟨v, hv⟩) h
  · refine fun h ↦ WithConv.ofConv_injective
      (AlgHom.ext fun a ↦ FiniteAdeleRing.Away.ext fun v ↦ ?_)
    simpa [algebraMap_adicCompletion] using
      congrArg (fun y ↦ y.ofConv a) (h v.val v.property)

/-- `G(K_S)` grows with `S`. -/
@[gcongr]
theorem finiteSupportedOn_mono (h : S ⊆ T) :
    finiteSupportedOn R K H S ≤ finiteSupportedOn R K H T := fun _ hx ↦
  mem_finiteSupportedOn_iff.2 fun v hv ↦ mem_finiteSupportedOn_iff.1 hx v fun hv' ↦ hv (h hv')

variable (R K H) in
/-- For `S = ∅`, `G(K_S)` consists of the adelic points with trivial finite component. -/
theorem finiteSupportedOn_empty : finiteSupportedOn R K H ∅ = (finiteProjection R K H).ker := by
  rw [finiteSupportedOn_def]
  exact MonoidHom.ker_comp_of_injective _ _ finiteAwayProjection_empty_bijective.1

variable (R K H) in
/-- When `S` contains every finite place, `G(K_S)` is the whole group of adelic points. -/
@[simp]
theorem finiteSupportedOn_univ : finiteSupportedOn R K H Set.univ = ⊤ :=
  eq_top_iff.2 fun _ _ ↦ mem_finiteSupportedOn_iff.2 fun v hv ↦ (hv (Set.mem_univ v)).elim

/-- Strong approximation: every adelic point is a limit of products `g y` of a rational point `g`
and an adelic point `y` with trivial components at the finite places outside `S`. -/
theorem hasStrongApproximation_iff : HasStrongApproximation R K H S ↔
    Dense {x : AdelicPoints R K H | ∃ g : WithConv (H →ₐ[K] K), ∃ y : AdelicPoints R K H,
      (∀ v ∉ S, localProjection R K H v y = 1) ∧ diagonal R K H g * y = x} := by
  rw [hasStrongApproximation_def]
  refine iff_of_eq (congrArg Dense (Set.ext fun x ↦ ?_))
  simp [Set.mem_mul]

/-- An affine group has strong approximation with respect to the infinite places and `S` exactly
when its rational points are dense in its points over the finite adeles away from `S`. -/
theorem hasStrongApproximation_iff_denseRange_finiteAwayDiagonal :
    HasStrongApproximation R K H S ↔ DenseRange (finiteAwayDiagonal R K H S) := by
  have hf : IsOpenQuotientMap ((finiteAwayProjection R K H S).comp (finiteProjection R K H)) :=
    isOpenQuotientMap_finiteAwayProjection.comp isOpenQuotientMap_finiteProjection
  rw [hasStrongApproximation_def, finiteSupportedOn_def, hf.dense_mul_ker_iff, DenseRange,
    MonoidHom.coe_range, ← Set.range_comp]
  refine iff_of_eq (congrArg (Dense <| Set.range ·) (funext fun g ↦ ?_))
  simp

/-- An affine group has strong approximation with respect to the infinite places exactly when its
rational points are dense in its finite adelic points. -/
theorem hasStrongApproximation_empty_iff :
    HasStrongApproximation R K H ∅ ↔ DenseRange (finiteDiagonal R K H) := by
  rw [hasStrongApproximation_def, finiteSupportedOn_empty,
    isOpenQuotientMap_finiteProjection.dense_mul_ker_iff, DenseRange, MonoidHom.coe_range,
    ← Set.range_comp]
  exact iff_of_eq (congrArg (Dense <| Set.range ·) (funext finiteProjection_diagonal))

namespace HasStrongApproximation

/-- Strong approximation with respect to the infinite places and `S` implies strong approximation
with respect to the infinite places and every `T ⊇ S`. -/
theorem mono (h : HasStrongApproximation R K H S) (hST : S ⊆ T) : HasStrongApproximation R K H T :=
  Dense.mono (Set.mul_subset_mul_left (finiteSupportedOn_mono hST)) h

/-- **`G(𝔸_{K,f}^S) = G(K) U`** for every open subgroup `U`, when `G` has strong approximation with
respect to the infinite places and `S`. -/
theorem exists_finiteAwayDiagonal_mul_eq (h : HasStrongApproximation R K H S)
    {U : Subgroup (FiniteAwayPoints R K H S)} (hU : IsOpen (U : Set (FiniteAwayPoints R K H S)))
    (x : FiniteAwayPoints R K H S) :
    ∃ g : WithConv (H →ₐ[K] K), ∃ u ∈ U, finiteAwayDiagonal R K H S g * u = x :=
  (hasStrongApproximation_iff_denseRange_finiteAwayDiagonal.1 h).exists_mul_eq hU x

/-- **`G(𝔸_{K,f}) = G(K) U`** for every open subgroup `U`, when `G` has strong approximation with
respect to the infinite places. -/
theorem exists_finiteDiagonal_mul_eq (h : HasStrongApproximation R K H ∅)
    {U : Subgroup (FiniteAdelicPoints R K H)} (hU : IsOpen (U : Set (FiniteAdelicPoints R K H)))
    (x : FiniteAdelicPoints R K H) :
    ∃ g : WithConv (H →ₐ[K] K), ∃ u ∈ U, finiteDiagonal R K H g * u = x :=
  (hasStrongApproximation_empty_iff.1 h).exists_mul_eq hU x

/-- **The class set is a point**: `G(K)\G(𝔸_{K,f})/U` has one element for every open subgroup `U`,
when `G` has strong approximation with respect to the infinite places. -/
theorem subsingleton_doubleCosetQuotient (h : HasStrongApproximation R K H ∅)
    {U : Subgroup (FiniteAdelicPoints R K H)} (hU : IsOpen (U : Set (FiniteAdelicPoints R K H))) :
    Subsingleton (DoubleCoset.Quotient
      ((finiteDiagonal R K H).range : Set (FiniteAdelicPoints R K H))
      (U : Set (FiniteAdelicPoints R K H))) := by
  -- Every double coset is that of `1`.
  have key (x : FiniteAdelicPoints R K H) :
      DoubleCoset.mk (finiteDiagonal R K H).range U 1 = DoubleCoset.mk _ U x := by
    obtain ⟨g, u, hu, hx⟩ := h.exists_finiteDiagonal_mul_eq hU x
    exact DoubleCoset.eq.2 ⟨_, ⟨g, rfl⟩, u, hu, by rw [mul_one, hx]⟩
  refine ⟨?_⟩
  rintro ⟨x⟩ ⟨y⟩
  exact (key x).symm.trans (key y)

variable {H' : Type*} [CommRing H'] [HopfAlgebra K H']

/-- Let `φ` be the coordinate map of a homomorphism `G' → G` whose image on the points over the
finite adeles away from `S` is dense. If `G'` has strong approximation with respect
to the infinite places and `S`, then so does `G`. -/
theorem of_denseRange_mapDomain (φ : H →ₐc[K] H')
    (hφ : DenseRange (BialgHom.mapDomain φ : FiniteAwayPoints R K H' S →* FiniteAwayPoints R K H S))
    (h : HasStrongApproximation R K H' S) : HasStrongApproximation R K H S := by
  rw [hasStrongApproximation_iff_denseRange_finiteAwayDiagonal] at h ⊢
  refine (hφ.comp h (BialgHom.continuous_mapDomain φ)).mono ?_
  rintro _ ⟨g, rfl⟩
  refine ⟨BialgHom.mapDomain φ g, WithConv.ofConv_injective (AlgHom.ext fun a ↦ ?_)⟩
  simp

end HasStrongApproximation

/-- Strong approximation is invariant under isomorphisms of affine groups. -/
theorem hasStrongApproximation_congr {H' : Type*} [CommRing H'] [HopfAlgebra K H']
    (e : H ≃ₐc[K] H') : HasStrongApproximation R K H S ↔ HasStrongApproximation R K H' S :=
  ⟨.of_denseRange_mapDomain e.symm.toBialgHom
      (e.symm.coe_mapDomainContinuousMulEquiv (R := FiniteAdeleRing.Away R K S) ▸
        e.symm.mapDomainContinuousMulEquiv.surjective.denseRange),
    .of_denseRange_mapDomain e.toBialgHom
      (e.coe_mapDomainContinuousMulEquiv (R := FiniteAdeleRing.Away R K S) ▸
        e.mapDomainContinuousMulEquiv.surjective.denseRange)⟩

end TauCeti.AdelicPoints
