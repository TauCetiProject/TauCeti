/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.WeylGroup
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.RealPart.Point
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.RealCoweight
public import TauCeti.Algebra.AlgebraicGroup.Representation.WeightCocharacter.Tangent
public import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Basic
public import TauCeti.NumberTheory.WeilNumber.GradedPure
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.MixedPoint
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.Weight.Multiplicity
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.Points
import TauCeti.Algebra.AlgebraicGroup.Dynamic.WeightFiltration.Comparison
import TauCeti.Algebra.AlgebraicGroup.Dynamic.WeightFiltration.Conjugation
import TauCeti.Algebra.AlgebraicGroup.Representation.WeightCocharacter.Global
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero
import TauCeti.Algebra.Coalgebra.Comodule.Finite.MatrixCoefficient
import TauCeti.Algebra.Coalgebra.Comodule.PointSeparation
import TauCeti.NumberTheory.WeilNumber.Embedding
import TauCeti.NumberTheory.WeilNumber.Power

/-!
# Real parts and global weight patterns

Let `G = Spec H` be an affine group over an algebraically closed field `k` of characteristic zero.
A semisimple point `s` of `G` whose power is a point of a closed diagonalizable subgroup `D(X)` has
a real part `ν : X → ℝ` for each embedding `ι : k → ℂ`
(`TauCeti.DiagonalizableGroup.HasRealPart`): it records the numbers `log_q |ι χ(s)|`. If `s` is
mixed with integral weights, then `2 ν` takes integral values, so it is a cocharacter of `D(X)`, and
this cocharacter is the weight cocharacter of `s`
(`TauCeti.HopfAlgebra.IsMixedPoint.weightCocharacter`). In particular `ν` does not depend on `ι`,
and its weight multiplicities on a representation are the multiplicities of the weights of `s`.

This gives the comparison of real parts at two places. Let `N` be a closed subgroup of `G`; the
example to keep in mind is the dual group in an `L`-group. Let `γ` and `γ'` be points of `G`, such
as the images of Frobenius elements at two places with residue fields of `q` and `q'` elements, both
pure of the same weight on the graded pieces of one finite increasing filtration of a faithful
representation of `G`. If the semisimple parts of `γ` and `γ'` have, after conjugation by points of
`N`, real parts `ν` and `ν'` along a diagonalizable subgroup of `N`, then `ν` and `ν'` have the same
weight multiplicities on every representation of `N`. If the diagonalizable subgroup is a maximal
torus of `N`, they are conjugate under its Weyl group.

The comparison takes place in `N`, although `γ` and `γ'` need not lie in `N`: their weight
cocharacters do, and these have the same weight filtration on the faithful representation.

Over `ℂ` the value of the weight cocharacter `λ` of `s` at the positive square root of `q` is
`q ^ ν`, the positive real part of `s`. So `s λ(√q)⁻¹` is the compact part of `s` in the polar
decomposition, if `s` is the image of a point of a diagonalizable group.

## Main results

* `TauCeti.DiagonalizableGroup.HasRealPart.isGeometric`: the real part of a mixed point takes values
  in `½ ℤ`.
* `TauCeti.DiagonalizableGroup.HasRealPart.cocharacterWeightSpace_cocharacter_eq_weightPart` and
  `TauCeti.DiagonalizableGroup.HasRealPart.weightCocharacter_eq`: twice the real part is a
  cocharacter whose weight spaces are the weight parts of the point, so it is the weight
  cocharacter.
* `TauCeti.DiagonalizableGroup.HasRealPart.weightElement_eq`: in the Lie algebra, twice the real
  part is the weight element.
* `TauCeti.DiagonalizableGroup.HasRealPart.realWeightMultiplicity_eq_count`: the weight
  multiplicities of the real part are the multiplicities of the weights of the point. In
  `TauCeti.DiagonalizableGroup.HasRealPart.realWeightMultiplicity_eq_count_of_conj_semisimplePart`,
  `ν` is a real part of a conjugate of the semisimple part of the point.
* `TauCeti.HopfAlgebra.realWeightMultiplicity_eq_of_isGradedPure`: the real parts at two places have
  the same weight multiplicities.
* `TauCeti.HopfAlgebra.exists_mem_weylGroup_comp_eq_of_isGradedPure`: the real parts at two places
  are conjugate under the Weyl group.
* `TauCeti.HopfAlgebra.pointsHom_weightCocharacter_eq_mapDomain_realPoint`: over `ℂ`, the value of
  the weight cocharacter at `√q` is `q ^ ν`.
* `TauCeti.HopfAlgebra.mapDomain_mul_pointsHom_weightCocharacter_inv`: dividing a mixed point of a
  diagonalizable group by this value leaves its compact part, and
  `TauCeti.HopfAlgebra.isCentralPoint_semisimplePart_mul_pointsHom_inv` transfers centrality of the
  compact part to a point whose semisimple part is conjugate to such a point.

## References

* D. Ciubotaru, M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, §2.4, Proposition 2.7, and §10.1, Proposition 10.2 and the proof of
  Theorem 1.11.
-/

public section

open WithConv BialgHom TauCeti.Cocharacter TauCeti.HopfAlgebra TauCeti.DiagonalizableGroup Module

namespace TauCeti.DiagonalizableGroup.HasRealPart

universe u v

variable {k H : Type u} {X : Type v} [Field k] [IsAlgClosed k] [Algebra ℚ k] [CommRing H]
  [_root_.HopfAlgebra k H] [CommGroup X] {ι : k →+* ℂ} {q : ℝ} {π : H →ₐc[k] MonoidAlgebra k X}
  {s : WithConv (H →ₐ[k] k)} {ν : Additive X →+ ℝ}

omit [IsAlgClosed k] in
/-- If a mixed point `s` has real part `ν` along a closed diagonalizable subgroup `D(X)`, then some
power `s ^ n` with `n ≠ 0` is a point `t` of `D(X)`, and the value at `t` of every character `χ` is
a Weil `q ^ n`-number of weight `2 ν(χ)`. -/
private theorem exists_pow_eq_mapDomain_and_isWeilNumber (hπ : Function.Surjective π)
    (h : HasRealPart ι q π s ν) (hs : IsMixedPoint q s) :
    ∃ n : ℕ, n ≠ 0 ∧ ∃ t : WithConv (MonoidAlgebra k X →ₐ[k] k), s ^ n = BialgHom.mapDomain π t ∧
      ∀ χ, ∃ m : ℤ, 2 * ν (.ofMul χ) = m ∧
        IsWeilNumber (q ^ n) m ((charOfPoint t.ofConv χ : kˣ) : k) := by
  obtain ⟨n, hn, t, ht, hν⟩ := (hasRealPart_iff ι q π).mp h
  refine ⟨n, hn, t, ht, fun χ ↦ ?_⟩
  have hq := hs.one_lt
  have hmixed : IsMixedPoint (q ^ n) t := by
    rw [← isMixedPoint_mapDomain_iff_of_surjective hπ, ← ht,
      isMixedPoint_pow_iff hn (zero_le_one.trans hq.le)]
    exact hs
  obtain ⟨m, hm⟩ := DiagonalizableGroup.isMixedPoint_iff.mp hmixed χ
  rw [pointsMulEquiv_apply] at hm
  refine ⟨m, ?_, hm⟩
  -- Compute the `ι`-weight of `χ(t)` relative to `q` in two ways.
  have h₁ := (((isWeilNumber_pow_left_iff hn (zero_le_one.trans hq.le)).mp hm).isIotaPure ι)
    |>.iotaWeight_eq
  rw [iotaWeight_apply_eq_two_mul_realPart, ← hν] at h₁
  push_cast [smul_apply, nsmul_eq_mul] at h₁
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn) (by linarith)

omit [IsAlgClosed k] in
/-- **The real part of a mixed point is geometric**: it takes values in `½ ℤ`. -/
theorem isGeometric (hπ : Function.Surjective π)
    (h : HasRealPart ι q π s ν) (hs : IsMixedPoint q s) : ν.IsGeometric := by
  obtain ⟨n, -, t, -, hχ⟩ := h.exists_pow_eq_mapDomain_and_isWeilNumber hπ hs
  exact AddMonoidHom.isGeometric_iff.mpr fun χ ↦ (hχ χ).imp fun _ ↦ And.left

omit [IsAlgClosed k] in
/-- Let `s` be mixed with real part `ν` along a closed diagonalizable subgroup `D(X)`, and let `ψ`
be the cocharacter `2 ν` of `D(X)`. Then on every finite-dimensional representation, the weight
spaces of `ψ` are the weight parts of `s`. -/
theorem cocharacterWeightSpace_cocharacter_eq_weightPart (hπ : Function.Surjective π)
    (h : HasRealPart ι q π s ν) (hs : IsMixedPoint q s) {ψ : X →* Multiplicative ℤ}
    (hψ : ∀ χ, 2 * ν (.ofMul χ) = pairing χ ψ) (M : Type*) [AddCommGroup M] [Module k M]
    [Comodule k H M] [FiniteDimensional k M] (i : ℤ) :
    (π.cocharacter ψ).cocharacterWeightSpace M i =
      weightPart q i (Comodule.basePointsRepresentation (R := k) (H := H) M s) := by
  obtain ⟨n, hn, t, ht, hχ⟩ := h.exists_pow_eq_mapDomain_and_isWeilNumber hπ hs
  refine cocharacterWeightSpace_eq_weightPart_of_forall_le (fun i ↦ ?_) i
  rw [cocharacterWeightSpace_cocharacter]
  refine iSup₂_le fun χ hχi v hv ↦ ?_
  obtain ⟨m, hm, hW⟩ := hχ χ
  obtain rfl : m = i := by rw [← hχi]; exact_mod_cast hm.symm.trans (hψ χ)
  rw [← weightPart_pow hn (zero_le_one.trans hs.one_lt.le), ← map_pow, ht]
  exact mem_weightPart_of_apply_eq_smul hW
    (basePointsRepresentation_mapDomain_of_mem_weightSpace π t hv)

/-- **Twice the real part of a mixed point is its weight cocharacter.** Let `s` be mixed with real
part `ν` along a closed diagonalizable subgroup `D(X)`, and let `ψ` be the cocharacter `2 ν` of
`D(X)`. Then the weight cocharacter of `s` is the cocharacter `ψ`, seen in the whole group. -/
theorem weightCocharacter_eq (hπ : Function.Surjective π)
    (h : HasRealPart ι q π s ν) (hs : IsMixedPoint q s) {ψ : X →* Multiplicative ℤ}
    (hψ : ∀ χ, 2 * ν (.ofMul χ) = pairing χ ψ) : hs.weightCocharacter = π.cocharacter ψ :=
  (hs.eq_weightCocharacter_of_forall fun M i ↦
    (h.cocharacterWeightSpace_cocharacter_eq_weightPart hπ hs hψ M i).le).symm

/-- **Twice the real part of a mixed point is its weight element.** Let `s` be mixed with real part
`ν` along a closed diagonalizable subgroup `D(X)`, and let `ψ` be the cocharacter `2 ν` of `D(X)`.
Then the weight element of `s` is the differential of `ψ` at the unit tangent vector. -/
theorem weightElement_eq (hπ : Function.Surjective π)
    (h : HasRealPart ι q π s ν) (hs : IsMixedPoint q s) {ψ : X →* Multiplicative ℤ}
    (hψ : ∀ χ, 2 * ν (.ofMul χ) = pairing χ ψ) :
    hs.weightElement = derivationComp (B := k) (π.cocharacter ψ)
      ((MultiplicativeGroup.tangentLinearEquiv (R := k) (B := k)).symm 1) := by
  rw [hs.weightElement_def, h.weightCocharacter_eq hπ hs hψ]

omit [IsAlgClosed k] in
/-- **The weight multiplicities of the real part are those of the point.** The multiplicity of `i`
along the real part of a mixed point `s` is the multiplicity of the weight `i` of `s`. -/
theorem realWeightMultiplicity_eq_count (hπ : Function.Surjective π)
    (h : HasRealPart ι q π s ν) (hs : IsMixedPoint q s) (M : Type*) [AddCommGroup M] [Module k M]
    [Comodule k H M] [FiniteDimensional k M] (i : ℤ) :
    realWeightMultiplicity M π ν i =
      (weightMultiset q (Comodule.basePointsRepresentation (R := k) (H := H) M s)).count i := by
  obtain ⟨ψ, hψ⟩ := AddMonoidHom.isGeometric_iff_exists_pairing.mp (h.isGeometric hπ hs)
  rw [count_weightMultiset (hs.isMixed_basePointsRepresentation M),
    realWeightMultiplicity_eq_finrank_cocharacterWeightSpace hψ,
    h.cocharacterWeightSpace_cocharacter_eq_weightPart hπ hs hψ]

/-- Let `γ` be a mixed point, and let `ν` be a real part of a conjugate of its semisimple part. The
multiplicity of `i` along `ν` is the multiplicity of the weight `i` of `γ`. -/
theorem realWeightMultiplicity_eq_count_of_conj_semisimplePart (hπ : Function.Surjective π)
    {γ x : WithConv (H →ₐ[k] k)}
    (h : HasRealPart ι q π (x * Point.semisimplePart k H k γ * x⁻¹) ν) (hγ : IsMixedPoint q γ)
    (M : Type u) [AddCommGroup M] [Module k M] [Comodule k H M] [FiniteDimensional k M] (i : ℤ) :
    realWeightMultiplicity M π ν i =
      (weightMultiset q (Comodule.basePointsRepresentation (R := k) (H := H) M γ)).count i := by
  have hs := isMixedPoint_semisimplePart_iff.mpr hγ
  have hs' := (isMixedPoint_conj_iff (x := x)).mpr hs
  rw [h.realWeightMultiplicity_eq_count hπ hs', hs'.count_weightMultiset_eq_finrank,
    hs.weightCocharacter_mul_mul_inv, finrank_cocharacterWeightSpace_conjCocharacter,
    hγ.weightCocharacter_semisimplePart, hγ.count_weightMultiset_eq_finrank]

end TauCeti.DiagonalizableGroup.HasRealPart

namespace TauCeti.HopfAlgebra

universe u v

variable {k K V : Type u} {X : Type v} [Field k] [IsAlgClosed k] [Algebra ℚ k] [CommRing K]
  [_root_.HopfAlgebra k K] [AddCommGroup V] [Module k V] [CommGroup X] {ι ι' : k →+* ℂ}
  {q q' : ℝ} {ν ν' : Additive X →+ ℝ}

/-- Let `N` be a closed subgroup of `G`, let `D(X)` be a closed diagonalizable subgroup of `N`, and
let `γ` be a point of `G` pure of weight `w` on the graded pieces of a finite increasing filtration
`F` of a faithful representation of `G`. If a conjugate of the semisimple part of `γ` by a point of
`N` has real part `ν` along `D(X)`, then `ν` is geometric, and `N` has a cocharacter with the weight
multiplicities of `ν`, whose opposite has the filtration `F`, up to the sign and a shift of the
index. -/
private theorem isGeometric_and_exists_weightFiltration_eq {w a₀ b₀ : ℤ} {F : ℤ → Submodule k V}
    [FiniteDimensional k V] {H : Type u} [CommRing H] [_root_.HopfAlgebra k H] [Comodule k H V]
    {γ : WithConv (H →ₐ[k] k)} (hV : Comodule.IsFaithful (k := k) (H := H) (V := V))
    (hF : Monotone F) (ha₀ : F a₀ = ⊥) (hb₀ : F b₀ = ⊤)
    (h : IsGradedPure q w F (Comodule.basePointsRepresentation (R := k) (H := H) V γ))
    {f : H →ₐc[k] K} (hf : Function.Surjective f) {π : K →ₐc[k] MonoidAlgebra k X}
    (hπ : Function.Surjective π) {x : WithConv (K →ₐ[k] k)}
    (hν : HasRealPart ι q (π.comp f)
      (mapDomain f x * Point.semisimplePart k H k γ * (mapDomain f x)⁻¹) ν) :
    ν.IsGeometric ∧ ∃ l : K →ₐc[k] LaurentPolynomial k,
      (∀ a, (l.comp f).oppositeCocharacter.weightFiltration V a = F (-a - w)) ∧
      ∀ (U : Type u) [AddCommGroup U] [Module k U] [Comodule k K U] [FiniteDimensional k U] (i : ℤ),
        realWeightMultiplicity U π ν i = finrank k (l.cocharacterWeightSpace U i) := by
  have hπf : Function.Surjective (π.comp f) := by
    rw [BialgHom.coe_comp]
    exact hπ.comp hf
  rcases subsingleton_or_nontrivial V with hV₀ | hV₀
  · -- The group has only one point, so the real part is zero.
    have := hV.subsingleton_points k
    have h0 : ν = 0 := hν.unique (mapDomain_injective_of_surjective _ hπf)
      (hasRealPart_zero_of_pow_eq_one ι q _ one_ne_zero (Subsingleton.elim _ _))
    have hψ (χ : X) : 2 * ν (.ofMul χ) = pairing χ (1 : X →* Multiplicative ℤ) := by simp [h0]
    exact ⟨AddMonoidHom.isGeometric_iff_exists_pairing.mpr ⟨1, hψ⟩, π.cocharacter 1,
      fun a ↦ Subsingleton.elim _ _,
      fun U _ _ _ _ i ↦ realWeightMultiplicity_eq_finrank_cocharacterWeightSpace hψ i⟩
  have hγ := h.isMixedPoint_of_isFaithful_of_nontrivial hV hF ha₀ hb₀
  have hs := isMixedPoint_semisimplePart_iff.mpr hγ
  have hs' := (isMixedPoint_conj_iff (x := mapDomain f x)).mpr hs
  have hgeom := hν.isGeometric hπf hs'
  obtain ⟨ψ, hψ⟩ := AddMonoidHom.isGeometric_iff_exists_pairing.mp hgeom
  refine ⟨hgeom, (π.cocharacter ψ).conjCocharacter x⁻¹, fun a ↦ ?_, fun U _ _ _ _ i ↦ ?_⟩
  · rw [conjCocharacter_comp, cocharacter_comp, ← hν.weightCocharacter_eq hπf hs' hψ,
      hs.weightCocharacter_mul_mul_inv, conjCocharacter_conjCocharacter, ← map_mul, inv_mul_cancel,
      map_one, conjCocharacter_one, hγ.weightCocharacter_semisimplePart,
      hγ.weightFiltration_oppositeCocharacter_weightCocharacter_of_isGradedPure hF ha₀ hb₀ h]
  · rw [finrank_cocharacterWeightSpace_conjCocharacter,
      realWeightMultiplicity_eq_finrank_cocharacterWeightSpace hψ]

variable {w a₀ b₀ : ℤ} {F : ℤ → Submodule k V} [FiniteDimensional k V]

/-- **Real parts at two places have the same weight multiplicities.** Let `N` be a closed subgroup
of `G`, for example the neutral component, and let `D(X)` be a closed diagonalizable subgroup of
`N`. Let the points `γ` and `γ'` of `G` be pure of the same weight, relative to `q` and `q'`, on the
graded pieces of one finite increasing filtration of a faithful representation of `G`. Suppose that
the semisimple parts of `γ` and `γ'` have real parts `ν` and `ν'` along `D(X)`, after conjugation by
points of `N`. Then `ν` and `ν'` have the same weight multiplicities on every finite-dimensional
representation of `N`, which need not extend to `G`. The embeddings `ι` and `ι'` of `k` in `ℂ` used
for the real parts may differ. -/
theorem realWeightMultiplicity_eq_of_isGradedPure {H : Type u} [CommRing H]
    [_root_.HopfAlgebra k H] [Comodule k H V] {γ γ' : WithConv (H →ₐ[k] k)}
    (hV : Comodule.IsFaithful (k := k) (H := H) (V := V)) (hF : Monotone F)
    (ha₀ : F a₀ = ⊥) (hb₀ : F b₀ = ⊤)
    (h : IsGradedPure q w F (Comodule.basePointsRepresentation (R := k) (H := H) V γ))
    (h' : IsGradedPure q' w F (Comodule.basePointsRepresentation (R := k) (H := H) V γ'))
    {f : H →ₐc[k] K} (hf : Function.Surjective f) {π : K →ₐc[k] MonoidAlgebra k X}
    (hπ : Function.Surjective π) {x x' : WithConv (K →ₐ[k] k)}
    (hν : HasRealPart ι q (π.comp f)
      (mapDomain f x * Point.semisimplePart k H k γ * (mapDomain f x)⁻¹) ν)
    (hν' : HasRealPart ι' q' (π.comp f)
      (mapDomain f x' * Point.semisimplePart k H k γ' * (mapDomain f x')⁻¹) ν')
    (U : Type u) [AddCommGroup U] [Module k U] [Comodule k K U] [FiniteDimensional k U] (i : ℤ) :
    realWeightMultiplicity U π ν i = realWeightMultiplicity U π ν' i := by
  obtain ⟨-, l, hl, hU⟩ :=
    isGeometric_and_exists_weightFiltration_eq hV hF ha₀ hb₀ h hf hπ hν
  obtain ⟨-, l', hl', hU'⟩ :=
    isGeometric_and_exists_weightFiltration_eq hV hF ha₀ hb₀ h' hf hπ hν'
  -- Compare the two cocharacters of `N` on the restriction of `V`, where both filtrations are `F`.
  let _ : Comodule k K V := Comodule.Corestrict f.toCoalgHom
  have key := (Comodule.isFaithful_corestrict_of_surjective f hf
    hV).finrank_cocharacterWeightSpace_eq_of_forall_weightFiltration_eq
      (μ := l.oppositeCocharacter) (ν := l'.oppositeCocharacter) (fun a ↦ by
        rw [weightFiltration_corestrict, weightFiltration_corestrict, ← oppositeCocharacter_comp,
          ← oppositeCocharacter_comp, hl, hl']) U (-i)
  rwa [cocharacterWeightSpace_oppositeCocharacter, cocharacterWeightSpace_oppositeCocharacter,
    neg_neg, ← hU, ← hU'] at key

/-- **Real parts at two places are conjugate under the Weyl group.** Let `N` be a closed subgroup of
`G`, for example the dual group in an `L`-group, and let `T = D(X)` be a maximal torus of `N`. Let
the points `γ` and `γ'` of `G` be pure of the same weight, relative to `q` and `q'`, on the graded
pieces of one finite increasing filtration of a faithful representation of `G`. If the semisimple
parts of `γ` and `γ'` have real parts `ν` and `ν'` along `T`, after conjugation by points of `N`,
then `ν` and `ν'` are conjugate under the Weyl group of `T` in `N`. -/
theorem exists_mem_weylGroup_comp_eq_of_isGradedPure {K : FiniteTypeCommHopfAlgCat.{u, u} k}
    {H X : Type u} [CommRing H] [_root_.HopfAlgebra k H] [Comodule k H V] [CommGroup X]
    {ν ν' : Additive X →+ ℝ} {γ γ' : WithConv (H →ₐ[k] k)}
    (hV : Comodule.IsFaithful (k := k) (H := H) (V := V)) (hF : Monotone F)
    (ha₀ : F a₀ = ⊥) (hb₀ : F b₀ = ⊤)
    (h : IsGradedPure q w F (Comodule.basePointsRepresentation (R := k) (H := H) V γ))
    (h' : IsGradedPure q' w F (Comodule.basePointsRepresentation (R := k) (H := H) V γ'))
    {f : H →ₐc[k] K} (hf : Function.Surjective f) {π : K →ₐc[k] MonoidAlgebra k X}
    {hπ : Function.Surjective π}
    (hT : HopfIdeal.IsMaximalTorus k K.obj (HopfIdeal.kerOfSurjective π hπ))
    {x x' : WithConv (K →ₐ[k] k)}
    (hν : HasRealPart ι q (π.comp f)
      (mapDomain f x * Point.semisimplePart k H k γ * (mapDomain f x)⁻¹) ν)
    (hν' : HasRealPart ι' q' (π.comp f)
      (mapDomain f x' * Point.semisimplePart k H k γ' * (mapDomain f x')⁻¹) ν') :
    ∃ σ ∈ weylGroup π hπ, ν'.comp (MonoidHom.toAdditive σ.toMonoidHom) = ν := by
  -- In characteristic zero every affine group is reduced.
  have : CharZero k := algebraRat.charZero k
  have : IsReduced K := isReduced_of_charZero k K
  refine (forall_realWeightMultiplicity_eq_iff hT
    (isGeometric_and_exists_weightFiltration_eq hV hF ha₀ hb₀ h hf hπ hν).1
    (isGeometric_and_exists_weightFiltration_eq hV hF ha₀ hb₀ h' hf hπ hν').1).mp ?_
  exact fun U _ _ _ _ i ↦
    realWeightMultiplicity_eq_of_isGradedPure hV hF ha₀ hb₀ h h' hf hπ hν hν' U i

/-! ### The compact part of the polar decomposition -/

section Complex

open TauCeti.Comodule

variable {H : Type} {X : Type v} [CommRing H] [_root_.HopfAlgebra ℂ H] [CommGroup X]
  {π : H →ₐc[ℂ] MonoidAlgebra ℂ X} {q : ℝ} {c : ℂˣ}

/-- **The value of the weight cocharacter at `√q`.** If a mixed point `s` of a complex group has
real part `ν` along a homomorphism `D(X) → G`, for example the inclusion of a torus, then the value
of its weight cocharacter at `√q` is `q ^ ν`. The homomorphism need not be a closed immersion. -/
theorem pointsHom_weightCocharacter_eq_mapDomain_realPoint {s : WithConv (H →ₐ[ℂ] ℂ)}
    {ν : Additive X →+ ℝ} (hs : IsMixedPoint q s) (hν : HasRealPart (.id ℂ) q π s ν)
    (hc : (c : ℂ) = (√q : ℝ)) :
    pointsHom ℂ hs.weightCocharacter c = mapDomain π (toConv (point (realPoint q ν))) := by
  classical
  have hq : 0 < q := zero_lt_one.trans hs.one_lt
  obtain ⟨n, hn, t, ht, hνt⟩ := (hasRealPart_iff _ q π).mp hν
  -- It suffices to compare the actions on weight vectors `v` for `D(X)` in representations `M`.
  refine ofConv_injective (AlgHom.ext fun y ↦ ?_)
  obtain ⟨M, φ, m, rfl⟩ := FGComoduleCat.exists_matrixCoefficient_eq (K := ℂ) y
  refine eqOn_matrixCoefficientSubalgebra_of_endOfPoint_eq _ _ (LinearMap.ext fun z ↦ ?_)
    (matrixCoefficient_mem_subalgebra φ m)
  induction z using TensorProduct.inductionOn_iSup
    (DiagonalizableGroup.isInternal_weightSpace M π.toCoalgHom).submodule_iSup_eq_top with
  | zero => simp only [map_zero]
  | add z z' hz hz' => rw [map_add, map_add, hz, hz']
  | tmul χ a v hv =>
    rcases eq_or_ne v 0 with rfl | hv₀
    · simp only [TensorProduct.tmul_zero, map_zero]
    -- The eigenvalue `χ(t)` of `s ^ n` on `v` is a Weil number, and its weight is `2 ν(χ)`.
    have hv' : basePointsRepresentation M (s ^ n) v = ((charOfPoint t.ofConv χ : ℂˣ) : ℂ) • v := by
      rw [ht]
      exact basePointsRepresentation_mapDomain_of_mem_weightSpace π t hv
    obtain ⟨i, hi⟩ := isMixed_iff_forall_hasEigenvalue.mp
      (((isMixedPoint_pow_iff hn hq.le).mpr hs).isMixed_basePointsRepresentation M) _
      (Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hv', hv₀⟩)
    have hνi : 2 * ν (.ofMul χ) = i := by
      have h₁ := (((isWeilNumber_pow_left_iff hn hq.le).mp hi).isIotaPure (.id ℂ)).iotaWeight_eq
      rw [iotaWeight_apply_eq_two_mul_realPart, ← hνt] at h₁
      push_cast [AddMonoidHom.smul_apply, nsmul_eq_mul] at h₁
      exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn) (by linarith)
    have hvi : v ∈ hs.weightCocharacter.cocharacterWeightSpace M i := by
      rw [hs.cocharacterWeightSpace_weightCocharacter, ← weightPart_pow hn hq.le, ← map_pow]
      exact mem_weightPart_of_apply_eq_smul hi hv'
    rw [endOfPoint_pointsHom_tmul_of_mem_cocharacterWeightSpace _ c a hvi, mapDomain_apply,
      ofConv_toConv, ofConv_toConv,
      DiagonalizableGroup.endOfPoint_tmul_of_mem_weightSpace M π _ a hv]
    -- Both sides are `v`, scaled by `(√q) ^ i` and by `q ^ ν(χ)`, where `ν(χ) = i / 2`.
    have hνi' : ν (.ofMul χ) = i / 2 := by linarith
    simp [← charOfPoint_apply_coe, coe_realPoint_apply hq, hνi',
      Real.rpow_div_two_eq_sqrt _ hq.le, hc]

/-- **The compact part of a mixed point.** Let `t` be a point of a diagonalizable group `D(X)` whose
image in a complex group is mixed, with weight cocharacter `λ`. Then the product of this image and
`λ(√q)⁻¹` is the image of the compact part of `t` in the polar decomposition. -/
theorem mapDomain_mul_pointsHom_weightCocharacter_inv {t : WithConv (MonoidAlgebra ℂ X →ₐ[ℂ] ℂ)}
    (hs : IsMixedPoint q (mapDomain π t)) (hc : (c : ℂ) = (√q : ℝ)) :
    mapDomain π t * (pointsHom ℂ hs.weightCocharacter c)⁻¹ =
      mapDomain π (toConv (point (Circle.toUnits.comp (compactPart (charOfPoint t.ofConv))))) := by
  rw [pointsHom_weightCocharacter_eq_mapDomain_realPoint hs
    (hasRealPart_mapDomain (.id ℂ) q π t) hc, mul_inv_eq_iff_eq_mul, ← map_mul]
  congr 1
  refine pointsMulEquiv.injective ?_
  simp only [map_mul, pointsMulEquiv_apply, charOfPoint_point]
  exact (compactPart_mul_realPoint (zero_lt_one.trans hs.one_lt) hs.one_lt.ne' _).symm

/-- Let the semisimple part of a mixed point `γ` of a complex group be conjugate to the image of a
point `t` of a diagonalizable group. If the image of the compact part of `t` is central, then so is
the point `γ_ss λ(√q)⁻¹`, where `λ` is the weight cocharacter of `γ`. -/
theorem isCentralPoint_semisimplePart_mul_pointsHom_inv {γ x : WithConv (H →ₐ[ℂ] ℂ)}
    {t : WithConv (MonoidAlgebra ℂ X →ₐ[ℂ] ℂ)} (hγ : IsMixedPoint q γ)
    (ht : x * Point.semisimplePart ℂ H ℂ γ * x⁻¹ = mapDomain π t) (hc : (c : ℂ) = (√q : ℝ))
    (hs : IsCentralPoint
      (mapDomain π (toConv (point (Circle.toUnits.comp (compactPart (charOfPoint t.ofConv))))))) :
    IsCentralPoint (Point.semisimplePart ℂ H ℂ γ * (pointsHom ℂ hγ.weightCocharacter c)⁻¹) := by
  have hs₀ : IsMixedPoint q (mapDomain π t) :=
    ht ▸ isMixedPoint_conj_iff.mpr (isMixedPoint_semisimplePart_iff.mpr hγ)
  have hl : hs₀.weightCocharacter = hγ.weightCocharacter.conjCocharacter x := by
    rw [← hγ.weightCocharacter_semisimplePart, ← IsMixedPoint.weightCocharacter_mul_mul_inv]
    congr 1
    exact ht.symm
  rw [← mapDomain_mul_pointsHom_weightCocharacter_inv hs₀ hc, hl, pointsHom_conjCocharacter,
    ← ht] at hs
  simp only [Algebra.ofId_self, AlgHom.mapValue_id, MonoidHom.id_apply] at hs
  -- The central point in `hs` is the conjugate by `x` of the point in question, so they are equal.
  rw [conj_inv, conj_mul] at hs
  rwa [← (isConj_iff.mpr ⟨x, rfl⟩).eq_of_right_mem_center
    (center_le_center (mem_center.mpr hs))] at hs

end Complex

end TauCeti.HopfAlgebra
