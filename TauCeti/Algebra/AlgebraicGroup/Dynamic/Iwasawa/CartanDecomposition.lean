/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Henselian
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.BaseChange.Points
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Opposite
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.SemiInvariant.Basic
public import TauCeti.Algebra.AlgebraicGroup.IntegralModel.Points
public import TauCeti.GroupTheory.Subgroup.IwahoriFactorization
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Iwasawa.Basic
import TauCeti.Algebra.AlgebraicGroup.Dynamic.SemiInvariant.Descent

/-!
# The Cartan decomposition for a pair of opposite dynamic parabolics

Let `R` be a henselian discrete valuation ring with finite residue field and fraction field `K`, for
example the ring of integers of a nonarchimedean local field. Let `G` be a smooth affine group over
`R` with connected fibres, and let `λ` be a cocharacter of `G` over `R` such that `P(λ)` and `P(-λ)`
are parabolic subgroups. This file proves that

`G(K) = G(R) Z(λ)⁺ G(R)`,

where `Z(λ)⁺ ⊆ Z(λ)(K)` is the submonoid of positive elements for `G(R)`: the elements `z` with
`z U(λ)(R) z⁻¹ ⊆ U(λ)(R)` and `z⁻¹ U(-λ)(R) z ⊆ U(-λ)(R)`
(`Subgroup.positiveSubmonoid`). In particular `G(K) = G(R) Z(λ)(K) G(R)`.

If `G` is a reductive group scheme, then `G(R)` is a hyperspecial subgroup of `G(K)`. No splitting
assumption is made. If `P(λ)` is a Borel subgroup, then `Z(λ)` is a maximal torus `T`, and the
theorem is the Cartan decomposition `G(K) = G(R) T(K)⁺ G(R)` of a group which is quasi-split over
`R`, for instance of an unramified reductive group over a local field.

Both parabolicity hypotheses are needed. Let `G = 𝔾ₘ ⋉ 𝔾ₐ` and let `λ` be the inclusion of `𝔾ₘ`, so
that `P(λ) = G` and `P(-λ) = Z(λ) = 𝔾ₘ`. For a uniformizer `ϖ`, the element `(1, ϖ⁻¹)` is not in
`G(R) 𝔾ₘ(K) G(R)`.

The proof uses the Iwasawa decompositions for `λ` and `-λ`, and no Bruhat–Tits building. Let `f` be
a separating parabolic semi-invariant function for `λ`. It has bounded denominators on the double
coset `G(R) g G(R)`. By the Iwasawa decomposition this double coset contains points `p` of
`P(λ)(K)`, and we take one for which `f(p)` has the least valuation. Write `p = z u` with
`z ∈ Z(λ)(K)` and `u ∈ U(λ)(K)`.

* The values of `f` on `G(R) g G(R)` are multiples of `f(p)`. So by the integrality criterion for
  `U(λ)`, the factor `u` is integral, and `z` is in the double coset.
* As `f(z) = f(p)` is minimal too, the integrality criteria show that conjugation by `z⁻¹` and `z`
  preserves `U(λ)(R)` and `U(-λ)(R)`. So `z⁻¹` is positive. The theorem follows by applying this to
  `g⁻¹`.

## Main results

* `TauCeti.Cocharacter.IsSeparatingParabolicSemiInvariant.exists_mul_mul_eq`: the decomposition over
  any discrete valuation ring, for a cocharacter with a separating parabolic semi-invariant and
  Iwasawa decompositions for `P(λ)` and `P(-λ)`.
* `TauCeti.Cocharacter.exists_mul_mul_eq`: the decomposition over a henselian
  discrete valuation ring with finite residue field.
* `TauCeti.Cocharacter.integralPoints_mul_positiveSubmonoid_mul_integralPoints_eq_univ` and
  `TauCeti.Cocharacter.integralPoints_mul_levi_mul_integralPoints_eq_univ`: the decompositions as
  equalities of subsets of the points of the generic fibre.

## References

* F. Bruhat, J. Tits, *Groupes réductifs sur un corps local I*, Publ. Math. IHÉS 41 (1972),
  Proposition 4.4.3.
* J. Tits, *Reductive groups over local fields*, Proc. Sympos. Pure Math. 33 (1979), §3.3.
-/

public section

open WithConv TauCeti TauCeti.Cocharacter TauCeti.HopfAlgebra IsLocalRing
open scoped nonZeroDivisors Pointwise TensorProduct

universe u

namespace TauCeti.Cocharacter

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {K : Type u} [Field K]
  [Algebra R K] [IsFractionRing R K] {H : Type u} [CommRing H] [HopfAlgebra R H]
  {l : H →ₐc[R] LaurentPolynomial R}

/-- The map `G(R) → G(K)`. -/
local notation "ι" => AlgHom.mapValue (H := H) (Algebra.ofId R K)

namespace IsSeparatingParabolicSemiInvariant

variable {f : H}

/-- If `G(K) = G(R) P(λ)(K)`, then every double coset `G(R) g G(R)` contains a point `p` of
`P(λ)(K)` such that all values of `f` on the double coset are multiples of `f(p)` by elements of
`R`. -/
private theorem exists_mem_parabolic_forall_apply_eq (hf : IsSeparatingParabolicSemiInvariant l f)
    (hI : ∀ g : WithConv (H →ₐ[R] K), ∃ w : WithConv (H →ₐ[R] R), ∃ q ∈ parabolic K l, ι w * q = g)
    (g : WithConv (H →ₐ[R] K)) :
    ∃ p ∈ parabolic K l, (∃ x y, ι x * g * ι y = p) ∧
      ∀ x y, ∃ c, (ι x * p * ι y).ofConv f = p.ofConv f * algebraMap R K c := by
  obtain ⟨d, hd, hdg⟩ :=
    IntegralModel.exists_forall_smul_mapValue_mul_mul_mapValue_apply_mem_range g f
  choose r hr using hdg
  -- Choose the point so that `r x y`, which is `d f(p)`, has the least valuation.
  let S : Set (WithConv (H →ₐ[R] R) × WithConv (H →ₐ[R] R)) :=
    {a | ι a.1 * g * ι a.2 ∈ parabolic K l}
  have hS : S.Nonempty := by
    obtain ⟨w, q, hq, hwq⟩ := hI g
    refine ⟨(w⁻¹, 1), show ι w⁻¹ * g * ι 1 ∈ parabolic K l from ?_⟩
    rwa [← hwq, map_inv, map_one, mul_one, inv_mul_cancel_left]
  obtain ⟨⟨x₀, y₀⟩, h₀, hmin⟩ := exists_minimalFor_of_wellFoundedLT (· ∈ S)
    (fun a ↦ IsDiscreteValuationRing.addVal R (r a.1 a.2)) hS
  refine ⟨_, h₀, ⟨x₀, y₀, rfl⟩, fun x y ↦ ?_⟩
  obtain ⟨w, q, hq, hwq⟩ := hI (ι x * (ι x₀ * g * ι y₀) * ι y)
  have hq' : ι (w⁻¹ * x * x₀) * g * ι (y₀ * y) = q := by
    rw [← inv_mul_eq_iff_eq_mul.mpr hwq.symm]
    simp only [map_mul, map_inv, mul_assoc]
  obtain ⟨c, hc⟩ := IsDiscreteValuationRing.addVal_le_iff_dvd.mp <|
    (le_total _ _).elim id (hmin (j := (w⁻¹ * x * x₀, y₀ * y)) (hq' ▸ hq : _ ∈ parabolic K l))
  have hd0 : algebraMap R K d ≠ 0 := by simpa using nonZeroDivisors.ne_zero hd
  have hqf : q.ofConv f = (ι x₀ * g * ι y₀).ofConv f * algebraMap R K c := by
    refine mul_left_cancel₀ hd0 ?_
    rw [← mul_assoc, ← Algebra.smul_def, ← Algebra.smul_def, ← hr, ← hq', ← hr, hc, map_mul]
  have hw : (ι w).ofConv f = algebraMap R K (w.ofConv f) := by simp
  refine ⟨w.ofConv f * c, ?_⟩
  rw [← hwq, hf.apply_mul_of_mem_parabolic _ hq, hqf, map_mul, hw, mul_left_comm]

variable [Algebra.Smooth R H]

/-- **Cartan decomposition** over a discrete valuation ring `R` with fraction field `K`. Let `λ` be
a cocharacter of a smooth affine group `G` over `R` that has a separating parabolic semi-invariant
function, and suppose that `G(K) = G(R) P(λ)(K)` and `G(K) = G(R) P(-λ)(K)`. Then every point of
`G(K)` is a product `x z y` with `x` and `y` in `G(R)` and a positive element `z` of `Z(λ)(K)`. -/
theorem exists_mul_mul_eq (hf : IsSeparatingParabolicSemiInvariant l f)
    (hI : ∀ g : WithConv (H →ₐ[R] K), ∃ w : WithConv (H →ₐ[R] R), ∃ q ∈ parabolic K l, ι w * q = g)
    (hI' : ∀ g : WithConv (H →ₐ[R] K), ∃ w : WithConv (H →ₐ[R] R),
      ∃ q ∈ parabolic K l.oppositeCocharacter, ι w * q = g)
    (g : WithConv (H →ₐ[R] K)) :
    ∃ x : WithConv (H →ₐ[R] R), ∃ z ∈ (ι).range.positiveSubmonoid (unipotent K l)
      (unipotent K l.oppositeCocharacter) (levi K l).subtype, ∃ y : WithConv (H →ₐ[R] R),
        ι x * z * ι y = g := by
  obtain ⟨p, hp, ⟨x, y, hxy⟩, hmin⟩ := hf.exists_mem_parabolic_forall_apply_eq hI g⁻¹
  have hp0 : p.ofConv f ≠ 0 := (hf.isUnit_apply hp).ne_zero
  obtain ⟨z, hz, u, hu, rfl⟩ : ∃ z ∈ levi K l, ∃ u ∈ unipotent K l, z * u = p :=
    ⟨_, limit_mem_levi ⟨p, hp⟩, _, limit_inv_mul_mem_unipotent hp, mul_inv_cancel_left _ _⟩
  have hz' : z ∈ parabolic K l.oppositeCocharacter := levi_le_parabolic (by simpa using hz)
  have hzu : (z * u).ofConv f = z.ofConv f := by
    rw [hf.apply_mul_of_mem_parabolic _ (unipotent_le_parabolic hu),
      hf.apply_eq_one_of_mem_unipotent hu, mul_one]
  rw [hzu] at hp0
  simp only [hzu] at hmin
  -- A point `q` of `P(-λ)(K)` with `z q` in the double coset has an integral value `f(q)`.
  have key {q : WithConv (H →ₐ[R] K)} (hq : q ∈ parabolic K l.oppositeCocharacter) {c : R}
      (h : (z * q).ofConv f = z.ofConv f * algebraMap R K c) :
      q.ofConv f ∈ (algebraMap R K).range := by
    rw [hf.apply_mul_of_mem_parabolic_oppositeCocharacter hz' hq] at h
    exact ⟨c, (mul_left_cancel₀ hp0 h).symm⟩
  obtain ⟨u, rfl⟩ := hf.exists_mapValue_ofId_eq_of_mem_unipotent (fun v _ ↦ hI v) hu (hI' _)
    fun a ha ↦ by
      obtain ⟨c, hc⟩ := hmin 1 a
      exact key ha (by rw [← hc, map_one, one_mul, mul_assoc])
  replace hmin (a b : WithConv (H →ₐ[R] R)) :
      ∃ c, (ι a * z * ι b).ofConv f = z.ofConv f * algebraMap R K c := by
    obtain ⟨c, hc⟩ := hmin a (u⁻¹ * b)
    refine ⟨c, hc ▸ congrArg (fun x : WithConv (H →ₐ[R] K) ↦ x.ofConv f) ?_⟩
    rw [map_mul, map_inv]
    group
  refine ⟨y * u⁻¹, ⟨z⁻¹, inv_mem hz⟩, Subgroup.mem_positiveSubmonoid_iff.mpr ⟨?_, ?_⟩, x, ?_⟩
  · rintro _ ⟨⟨n, rfl⟩, hn⟩
    rw [Subgroup.subtype_apply]
    have hn' := conj_mem_unipotent (levi_le_parabolic (inv_mem hz)) hn
    refine ⟨hf.exists_mapValue_ofId_eq_of_mem_unipotent (fun v _ ↦ hI v) hn' (hI' _)
      fun a ha ↦ ?_, hn'⟩
    obtain ⟨c, hc⟩ := hmin n a
    exact key ha (by rw [← hc]; congr 2; group)
  · rintro _ ⟨⟨n, rfl⟩, hn⟩
    rw [Subgroup.subtype_apply, inv_inv]
    have hn' := conj_mem_unipotent hz' hn
    refine ⟨hf.exists_mapValue_ofId_eq_of_mem_unipotent_oppositeCocharacter hn' (hI _)
      fun a ↦ ?_, hn'⟩
    obtain ⟨c, hc⟩ := hmin a n
    refine ⟨c, mul_right_cancel₀ hp0 ?_⟩
    rw [← hf.apply_mul_of_mem_parabolic _ (levi_le_parabolic hz), mul_comm, ← hc]
    congr 2
    group
  · have hg : g = ι y * (z * ι u)⁻¹ * ι x := by rw [← hxy]; group
    rw [hg, map_mul, map_inv]
    group

end IsSeparatingParabolicSemiInvariant

variable [HenselianLocalRing R] [Finite (ResidueField R)] [Algebra.Smooth R H]
  [ConnectedSpace (PrimeSpectrum (ResidueField R ⊗[R] H))]

/-- **Cartan decomposition.** Let `R` be a henselian discrete valuation ring with finite residue
field and fraction field `K`, let `G` be a smooth affine group over `R` with connected fibres, and
let `λ` be a cocharacter such that `P(λ)` and `P(-λ)` are parabolic subgroups of `G`. Every point of
`G(K)` is a product `x z y` with `x` and `y` in `G(R)` and a positive element `z` of `Z(λ)(K)`. -/
theorem exists_mul_mul_eq [ConnectedSpace (PrimeSpectrum (K ⊗[R] H))]
    (hl : HopfIdeal.IsParabolicOver R (.of R H) (parabolicDefiningHopfIdeal l))
    (hl' : HopfIdeal.IsParabolicOver R (.of R H)
      (parabolicDefiningHopfIdeal l.oppositeCocharacter))
    (g : WithConv (H →ₐ[R] K)) :
    ∃ x : WithConv (H →ₐ[R] R), ∃ z ∈ (ι).range.positiveSubmonoid (unipotent K l)
      (unipotent K l.oppositeCocharacter) (levi K l).subtype, ∃ y : WithConv (H →ₐ[R] R),
        ι x * z * ι y = g := by
  obtain ⟨f, hf⟩ := exists_isSeparatingParabolicSemiInvariant l hl
  exact hf.exists_mul_mul_eq (exists_mapValue_ofId_mul_eq hl)
    (exists_mapValue_ofId_mul_eq hl') g

variable (K) [ConnectedSpace (PrimeSpectrum (K ⊗[R] H))]

/-- **Cartan decomposition**, for the subgroup of integral points: `G(K) = G(R) Z(λ)⁺ G(R)`, as
subsets of the group of points of the generic fibre `G_K`, where `Z(λ)⁺` is the submonoid of
positive elements of `Z(λ)(K)` for `G(R)`. -/
theorem integralPoints_mul_positiveSubmonoid_mul_integralPoints_eq_univ
    (hl : HopfIdeal.IsParabolicOver R (.of R H) (parabolicDefiningHopfIdeal l))
    (hl' : HopfIdeal.IsParabolicOver R (.of R H)
      (parabolicDefiningHopfIdeal l.oppositeCocharacter)) :
    (IntegralModel.integralPoints R K H : Set (WithConv (K ⊗[R] H →ₐ[K] K))) *
      (((IntegralModel.integralPoints R K H).positiveSubmonoid
        (unipotent K (l.baseChangeCocharacter K))
        (unipotent K (l.baseChangeCocharacter K).oppositeCocharacter)
        (levi K (l.baseChangeCocharacter K)).subtype).map
          (levi K (l.baseChangeCocharacter K)).subtype : Set (WithConv (K ⊗[R] H →ₐ[K] K))) *
      (IntegralModel.integralPoints R K H : Set (WithConv (K ⊗[R] H →ₐ[K] K))) = Set.univ := by
  let e := AlgHom.baseChangePointsMulEquiv (k := R) (K := K) (A := H) (R := K)
  have hP : IntegralModel.integralPoints R K H = (ι).range.map e.toMonoidHom := by
    rw [IntegralModel.integralPoints_def, AlgHom.pointsBaseChange_def, MonoidHom.range_comp]
  have hU (l : H →ₐc[R] LaurentPolynomial R) :
      (unipotent K (l.baseChangeCocharacter K)).comap e.toMonoidHom = unipotent K l :=
    Subgroup.ext fun g ↦ baseChangePointsMulEquiv_mem_unipotent_iff l g
  refine Set.eq_univ_of_forall fun g ↦ ?_
  obtain ⟨g, rfl⟩ := e.surjective g
  obtain ⟨x, z, hz, y, rfl⟩ := exists_mul_mul_eq hl hl' g
  rw [map_mul, map_mul, hP]
  refine Set.mul_mem_mul (Set.mul_mem_mul (Subgroup.mem_map_of_mem _ ⟨x, rfl⟩)
    ⟨⟨e z, (baseChangePointsMulEquiv_mem_levi_iff l _).mpr z.property⟩, ?_, rfl⟩)
    (Subgroup.mem_map_of_mem _ ⟨y, rfl⟩)
  refine (Subgroup.mem_positiveSubmonoid_map_iff (ψ := e.toMonoidHom) (a := z)
    (φ := (levi K l).subtype) (φ' := (levi K _).subtype) e.injective rfl).mpr ?_
  rwa [BialgHom.oppositeCocharacter_baseChangeCocharacter, hU, hU]

/-- **Cartan decomposition** `G(K) = G(R) Z(λ)(K) G(R)`, as subsets of the group of points of the
generic fibre `G_K`. -/
theorem integralPoints_mul_levi_mul_integralPoints_eq_univ
    (hl : HopfIdeal.IsParabolicOver R (.of R H) (parabolicDefiningHopfIdeal l))
    (hl' : HopfIdeal.IsParabolicOver R (.of R H)
      (parabolicDefiningHopfIdeal l.oppositeCocharacter)) :
    (IntegralModel.integralPoints R K H : Set (WithConv (K ⊗[R] H →ₐ[K] K))) *
      (levi K (l.baseChangeCocharacter K) : Set (WithConv (K ⊗[R] H →ₐ[K] K))) *
      (IntegralModel.integralPoints R K H : Set (WithConv (K ⊗[R] H →ₐ[K] K))) = Set.univ :=
  Set.eq_univ_of_univ_subset <|
    (integralPoints_mul_positiveSubmonoid_mul_integralPoints_eq_univ K hl hl').ge.trans <|
      Set.mul_subset_mul_right <| Set.mul_subset_mul_left <| by
        rintro _ ⟨z, -, rfl⟩
        exact z.property

end TauCeti.Cocharacter
