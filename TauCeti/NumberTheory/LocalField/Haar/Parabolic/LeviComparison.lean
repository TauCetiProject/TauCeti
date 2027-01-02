/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.LeviComparison
public import TauCeti.NumberTheory.LocalField.Haar.DynamicParabolicModulus
public import TauCeti.RingTheory.LocalRing.Card
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Reductive
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.FormStabilizer

/-!
# Evenness of the difference of two modulus exponents

Let `G` be an affine group over a nonarchimedean local field `K` with residue field of order `q`,
and suppose that the cotangent space of `G` at the identity is finite-dimensional, as it is for `G`
of finite type. Let `λ` be a cocharacter of `G`. For a rational point `m` of the Levi subgroup
`Z(λ)` put `δ(m) = det(Ad(m) | Lie U(λ))`.
Let `g` conjugate `Z(λ)` to the Levi subgroup `Z(λ')` of a second cocharacter, and write `δ'` for
the same function of `λ'`. If the Lie algebra of `G` carries an invariant bilinear form whose
radical lies in `Lie Z(λ)`, as it does for a reductive group in characteristic zero, then

`v(δ'(g m g⁻¹)) - v(δ(m))` is even.

This needs no smoothness. Suppose now that `U(λ)` and `U(λ')` are smooth, as they are if `G` is
smooth. Then the modulus character of `P(λ)` takes the value `q ^ (-v(δ(m)))` at `m`, and likewise
for `λ'`. So the ratio of the square roots `δ_{P(λ')}^{1/2}(g m g⁻¹)` and `δ_{P(λ)}^{1/2}(m)` is an
integral power of `q`, and does not depend on the choice of a square root of `q`. For `λ = λ'` this
power is the factor by which the action of the relative Weyl group is twisted on constant terms that
are not normalized by `δ^{1/2}`.

Where `Δ(m) = det(1 - Ad(m⁻¹) | Lie U(λ))` is nonzero, the product `|Δ(m)| δ_{P(λ)}^{1/2}(m)` is
moreover the same for `(λ, m)` and `(λ', g m g⁻¹)`. This is the factor between a normalized constant
term and an orbital integral.

For `GL₂`, with `λ(t) = diag(t, 1)` and `g` the nontrivial permutation matrix, one has
`δ(diag(a, d)) = a / d` and `δ(g diag(a, d) g⁻¹) = d / a`, and the difference of the valuations is
`2 (v(d) - v(a))`.

## Main results

* `BialgHom.even_normalizedValuation_unipotentAdjointDet_sub`: the difference of the exponents is
  even.

If `U(λ)` and `U(λ')` are smooth:

* `BialgHom.parabolicModulusChar_eq_mul_zpow`: the comparison of the two modulus characters for a
  unit `r` by an integral power of `r ^ 2`.
* `BialgHom.parabolicModulusChar_mul_zpow_unipotentAdjointDetOneSubInv`: invariance of
  `|Δ| δ^{1/2}`.

For a reductive group in characteristic zero, which is smooth:

* `TauCeti.reductiveCommHopfAlgProperty.even_normalizedValuation_unipotentAdjointDet_sub`,
  `TauCeti.reductiveCommHopfAlgProperty.parabolicModulusChar_eq_mul_zpow` and
  `TauCeti.reductiveCommHopfAlgProperty.parabolicModulusChar_mul_zpow_unipotentAdjointDetOneSubInv`:
  the same three statements.

## References

* P. Cartier, *Representations of `p`-adic groups: a survey*, in Proc. Sympos. Pure Math. 33.1
  (1979), §4.2.
* D. Treumann, A. Venkatesh, *Functoriality, Smith theory, and the Brauer homomorphism*, Ann. of
  Math. 183 (2016), §7.2.
-/

public section

open ValuativeRel TauCeti TauCeti.Cocharacter WithConv

universe u

namespace BialgHom

variable {K H : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [CommRing H] [HopfAlgebra K H]
  [Module.Finite K (Bialgebra.CotangentSpace K H)]
  {l l' : H →ₐc[K] LaurentPolynomial K}
  {B : LinearMap.BilinForm K (Derivation K H (Bialgebra.CounitAlgebra K H K))}
  (hB : Representation.IsInvariantForm (Derivation.adjointRepresentation K H K) B)
  (hker : LinearMap.ker B ≤ ((leviDefiningHopfIdeal l).lieSubalgebra (B := K)).toSubmodule)
  {g : WithConv (H →ₐ[K] K)}
  (hg : (leviDefiningHopfIdeal l).conjugate g = leviDefiningHopfIdeal l')
  {m : parabolic K l} {m' : parabolic K l'} (hm : (m : WithConv (H →ₐ[K] K)) ∈ levi K l)
  (hgm : (m' : WithConv (H →ₐ[K] K)) = g * m * g⁻¹)
include hB hker hg hm hgm

/-- **Evenness of the difference of the modulus exponents.** Let the Lie algebra of `G` carry an
invariant bilinear form whose left radical lies in `Lie Z(λ)`. If `g` conjugates `Z(λ)` to `Z(λ')`,
the valuations of `det(Ad(g m g⁻¹) | Lie U(λ'))` and `det(Ad(m) | Lie U(λ))` have the same parity,
for every rational point `m` of `Z(λ)`. -/
theorem even_normalizedValuation_unipotentAdjointDet_sub :
    Even ((normalizedValuation K (l'.unipotentAdjointDet m')).toAdd -
      (normalizedValuation K (l.unipotentAdjointDet m)).toAdd) := by
  simpa only [map_div, toAdd_div] using even_toAdd_normalizedValuation_of_isSquare
    (isSquare_unipotentAdjointDet_div hB hker hg hm hgm)

variable [Algebra.Smooth K (H ⧸ l.unipotentDefiningHopfIdeal.toIdeal)]
  [Algebra.Smooth K (H ⧸ l'.unipotentDefiningHopfIdeal.toIdeal)] {A : Type*} [Monoid A] (r : Aˣ)

/-- **Comparison of the modulus characters by an integral power.** Let `U(λ)` and `U(λ')` be smooth,
as they are for smooth `G`, and let the Lie algebra of `G` carry an invariant bilinear form whose
left radical lies in `Lie Z(λ)`. For a unit `r` of a monoid, the modulus characters of `P(λ')` at
`g m g⁻¹` and of `P(λ)` at `m` for `r` differ by a power of `r ^ 2`. For `r` a square root of `q`,
this expresses the ratio of `δ_{P(λ')}^{1/2}(g m g⁻¹)` and `δ_{P(λ)}^{1/2}(m)` as an integral power
of `q`. -/
theorem parabolicModulusChar_eq_mul_zpow :
    l'.parabolicModulusChar r m' = l.parabolicModulusChar r m *
      (r ^ 2) ^ (((normalizedValuation K (l.unipotentAdjointDet m)).toAdd -
        (normalizedValuation K (l'.unipotentAdjointDet m')).toAdd) / 2) := by
  have h := even_normalizedValuation_unipotentAdjointDet_sub hB hker hg hm hgm
  rw [parabolicModulusChar_apply, parabolicModulusChar_apply, ← zpow_natCast, ← zpow_mul,
    ← zpow_add]
  congr 1
  obtain ⟨n, hn⟩ := h
  lia

/-- **Invariance of `|Δ| δ^{1/2}`.** Let `U(λ)` and `U(λ')` be smooth, and let the Lie algebra of
`G` carry an invariant bilinear form whose left radical lies in `Lie Z(λ)`. Let
`Δ(m) = det(1 - Ad(m⁻¹) | Lie U(λ))` be nonzero, and let `Δ'` be the same function of `λ'`. For a
unit `r` of a monoid, the product of the modulus character for `r` and `(r ^ 2) ^ (-v(Δ))` has the
same value at `m` for `λ` and at `g m g⁻¹` for `λ'`. For `r` a square root of `q`, this is the
product `δ^{1/2} |Δ|`. -/
theorem parabolicModulusChar_mul_zpow_unipotentAdjointDetOneSubInv
    (h : l.unipotentAdjointDetOneSubInv m ≠ 0) :
    l'.parabolicModulusChar r m' *
        (r ^ 2) ^ (-(normalizedValuation K (Units.mk0 _ <| mt
          (unipotentAdjointDetOneSubInv_eq_zero_iff_of_conjugate hB hker hg hm hgm).mp h)).toAdd) =
      l.parabolicModulusChar r m *
        (r ^ 2) ^ (-(normalizedValuation K (Units.mk0 _ h)).toAdd) := by
  have h' := mt (unipotentAdjointDetOneSubInv_eq_zero_iff_of_conjugate hB hker hg hm hgm).mp h
  have hu : Units.mk0 _ h' ^ 2 * l'.unipotentAdjointDet m' =
      Units.mk0 _ h ^ 2 * l.unipotentAdjointDet m :=
    Units.ext <| by
      simpa using unipotentAdjointDetOneSubInv_sq_mul_unipotentAdjointDet hB hker hg hm hgm
  have hv := congr((normalizedValuation K $hu).toAdd)
  simp only [map_mul, map_pow, toAdd_mul, toAdd_pow] at hv
  rw [parabolicModulusChar_apply, parabolicModulusChar_apply, ← zpow_natCast, ← zpow_mul,
    ← zpow_mul, ← zpow_add, ← zpow_add]
  congr 1
  simp only [nsmul_eq_mul] at hv
  push_cast at hv ⊢
  linear_combination -hv

end BialgHom

namespace TauCeti.reductiveCommHopfAlgProperty

variable {K : Type u} [Field K] [CharZero K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {H : FiniteTypeCommHopfAlgCat.{u, u} K}
  (hH : reductiveCommHopfAlgProperty K H) {l l' : H.obj →ₐc[K] LaurentPolynomial K}
  {g : WithConv (H.obj →ₐ[K] K)}
  (hg : (leviDefiningHopfIdeal l).conjugate g = leviDefiningHopfIdeal l')
  {m : parabolic K l} {m' : parabolic K l'} (hm : (m : WithConv (H.obj →ₐ[K] K)) ∈ levi K l)
  (hgm : (m' : WithConv (H.obj →ₐ[K] K)) = g * m * g⁻¹)
include hH hg hm hgm

/-- **Evenness of the difference of the modulus exponents**, for a reductive group in characteristic
zero. See `BialgHom.even_normalizedValuation_unipotentAdjointDet_sub`. -/
theorem even_normalizedValuation_unipotentAdjointDet_sub :
    Even ((normalizedValuation K (l'.unipotentAdjointDet m')).toAdd -
      (normalizedValuation K (l.unipotentAdjointDet m)).toAdd) :=
  BialgHom.even_normalizedValuation_unipotentAdjointDet_sub
    (Derivation.isInvariantForm_killingForm K H.obj K)
    (hH.ker_killingForm_le_lieSubalgebra_leviDefiningHopfIdeal l) hg hm hgm

variable [Algebra.Smooth K (H.obj ⧸ l.unipotentDefiningHopfIdeal.toIdeal)]
  [Algebra.Smooth K (H.obj ⧸ l'.unipotentDefiningHopfIdeal.toIdeal)] {A : Type*} [Monoid A] (r : Aˣ)

/-- **Comparison of the modulus characters by an integral power**, for a reductive group in
characteristic zero. See `BialgHom.parabolicModulusChar_eq_mul_zpow`. The smoothness of `U(λ)` and
`U(λ')` is automatic, by `BialgHom.smooth_quotient_unipotentDefiningHopfIdeal`, and is assumed only
so that the characters can be written down. -/
theorem parabolicModulusChar_eq_mul_zpow :
    l'.parabolicModulusChar r m' = l.parabolicModulusChar r m *
      (r ^ 2) ^ (((normalizedValuation K (l.unipotentAdjointDet m)).toAdd -
        (normalizedValuation K (l'.unipotentAdjointDet m')).toAdd) / 2) :=
  BialgHom.parabolicModulusChar_eq_mul_zpow (Derivation.isInvariantForm_killingForm K H.obj K)
    (hH.ker_killingForm_le_lieSubalgebra_leviDefiningHopfIdeal l) hg hm hgm r

/-- **Invariance of `|Δ| δ^{1/2}`**, for a reductive group in characteristic zero. See
`BialgHom.parabolicModulusChar_mul_zpow_unipotentAdjointDetOneSubInv`. -/
theorem parabolicModulusChar_mul_zpow_unipotentAdjointDetOneSubInv
    (h : l.unipotentAdjointDetOneSubInv m ≠ 0) :
    l'.parabolicModulusChar r m' *
        (r ^ 2) ^ (-(normalizedValuation K (Units.mk0 _ <| mt
          (hH.unipotentAdjointDetOneSubInv_eq_zero_iff_of_conjugate hg hm hgm).mp h)).toAdd) =
      l.parabolicModulusChar r m *
        (r ^ 2) ^ (-(normalizedValuation K (Units.mk0 _ h)).toAdd) :=
  BialgHom.parabolicModulusChar_mul_zpow_unipotentAdjointDetOneSubInv
    (Derivation.isInvariantForm_killingForm K H.obj K)
    (hH.ker_killingForm_le_lieSubalgebra_leviDefiningHopfIdeal l) hg hm hgm r h

end TauCeti.reductiveCommHopfAlgProperty
