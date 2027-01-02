/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Smooth
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.AdjointDet
public import TauCeti.MeasureTheory.Group.AveragedConstantTerm
public import TauCeti.NumberTheory.LocalField.NormalizedValuation
public import TauCeti.Topology.Algebra.PointTopology.Group
import TauCeti.MeasureTheory.Group.Contracting
import TauCeti.MeasureTheory.Measure.Haar.Unimodular
import TauCeti.MeasureTheory.Measure.Map.Basic
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.Topology.Algebra.PointTopology.Dynamic
import TauCeti.Topology.Algebra.PointTopology.Separation
import TauCeti.Topology.Algebra.PointTopology.Smooth.Group.CommutatorMap
import TauCeti.Topology.Algebra.ValuativeRel.AdicTopology

/-!
# Constant terms and integrals over unipotent conjugates

Let `G` be an affine group over a nonarchimedean local field `K` and `λ` a cocharacter of `G` whose
dynamic unipotent subgroup `U(λ)` is smooth, as it is for smooth `G`. Let `m` be a rational point of
the dynamic Levi subgroup `Z(λ)` with `det (1 - Ad(m⁻¹) | Lie U(λ)) ≠ 0`. Then
`n ↦ m⁻¹ n⁻¹ m n` is a homeomorphism of `U(λ)(K)`, so every element of `m U(λ)(K)` is conjugate to
`m` by exactly one element of `U(λ)(K)`, and

`∫ f(n⁻¹ m n) dn = |det (1 - Ad(m⁻¹) | Lie U(λ))|⁻¹ ∫ f(m n) dn`,

with integrals over `U(λ)(K)`. If `G` is reductive, `P(λ)` is a parabolic subgroup with Levi
subgroup `Z(λ)` and unipotent radical `U(λ)`, and the integral on the right is, up to the factor
`δ_P(m)^{1/2}`, the constant term of `f` along `P(λ)` at `m`. So constant terms are determined by
integrals over conjugates of `m`. This is the computation in the descent of orbital integrals to
Levi subgroups, and in the proof that the Satake transform has values in the invariants of the Weyl
group. No reductivity is used here, and the characteristic of `K` is arbitrary.

The condition on `m` cannot be dropped. If `m = 1` and `U(λ)(K)` is not trivial, then `n⁻¹ m n = 1`
for all `n`, so the conjugates do not fill `m U(λ)(K)`. If moreover `f ≥ 0` vanishes at `1` and has
positive integral over `U(λ)(K)`, then the left side is `0` and the right side is `∞`, as
`|0|⁻¹ = ∞` in `[0, ∞]`.

The proof does not use a filtration of `U(λ)`. The map is a commutator map, and it commutes with
conjugation by `λ(ϖ)`, for a uniformizer `ϖ`, which contracts `U(λ)(K)` to `1`. So it is enough to
know it near `1`, where its differential is `1 - Ad(m⁻¹)`; see
`TauCeti.Topology.Algebra.PointTopology.Smooth.Group.CommutatorMap`.

## Main results

* `BialgHom.existsUnique_unipotent_inv_mul_mul_eq`: for `u ∈ U(λ)(K)` there is exactly one
  `n ∈ U(λ)(K)` with `n⁻¹ m n = m u`.
* `BialgHom.exists_homeomorph_unipotent_inv_mul_mul_eq`: there is a homeomorphism `e` of `U(λ)(K)`
  with `n⁻¹ m n = m e(n)`.
* `BialgHom.map_eq_inv_smul_of_unipotent_inv_mul_mul_eq`: it multiplies Haar measure by
  `|det (1 - Ad(m⁻¹) | Lie U(λ))|`.
* `BialgHom.isMulRightInvariant_unipotent`: Haar measures on `U(λ)(K)` are right invariant.
* `BialgHom.lintegral_unipotent_inv_mul_mul`, `BialgHom.integral_unipotent_inv_mul_mul`: the
  integral formula.
* `BialgHom.integral_orbitalMeasure_eq_smul_averagedConstantTerm_unipotent`: given the integration
  formula of an Iwasawa decomposition, the orbital integral of `f` at `m` is a multiple of the
  averaged constant term of `f` along `P(λ)` at `m`, without the factor `δ_P(m)^{1/2}`. Here
  `(n, q) ↦ f(q⁻¹ m n q)` is integrable on `U(λ)(K) × Q`.

## References

* P. Cartier, *Representations of `p`-adic groups: a survey*, Proc. Sympos. Pure Math. 33 (1979),
  Part 1, §4.2, for the use in the Satake isomorphism.
* Harish-Chandra, *Harmonic analysis on reductive `p`-adic groups*, Lecture Notes in Mathematics
  162, Springer (1970), for the descent of orbital integrals.
-/

public section

open Filter MeasureTheory Measure MonoidHom TauCeti TauCeti.Cocharacter TauCeti.HopfIdeal
  TauCeti.PointTopology Topology ValuativeRel
open scoped ENNReal NNReal

namespace BialgHom

variable {K H : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [CommRing H] [HopfAlgebra K H] {l : H →ₐc[K] LaurentPolynomial K}
  [Algebra.Smooth K (H ⧸ l.unipotentDefiningHopfIdeal.toIdeal)]

omit [Algebra.Smooth K (H ⧸ l.unipotentDefiningHopfIdeal.toIdeal)] in
variable (l) in
/-- Conjugation by `λ(ϖ)`, for a uniformizer `ϖ`, contracts `U(λ)(K)` to the identity. It commutes
with conjugation by the points of `Z(λ)(K)`. -/
private theorem exists_contracting_automorphism :
    ∃ D : unipotent K l ≃ₜ* unipotent K l, (∀ n, Tendsto (fun k : ℕ ↦ D^[k] n) atTop (𝓝 1)) ∧
      ∀ p : parabolic K l, (p : WithConv (H →ₐ[K] K)) ∈ levi K l → Function.Commute
        ((unipotent K l).normalizerConj (Subgroup.inclusion parabolic_le_normalizer_unipotent p))
          D := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  let ϖ : Kˣ := Units.mk0 (π : K) fun h ↦ hπ.ne_zero (Subtype.ext h)
  have hϖ : IsTopologicallyNilpotent (ϖ : K) := by
    simpa only [ϖ, Units.val_mk0] using hπ.isTopologicallyNilpotent_coe
  let z : parabolic K l := ⟨pointsHom K l ϖ, levi_le_parabolic (pointsHom_mem_levi ϖ)⟩
  refine ⟨_, tendsto_iterate_normalizerConj_pointsHom hϖ, fun p hp n ↦ ?_⟩
  have h : p * z = z * p := Subtype.ext <| by
    simpa only [Subgroup.coe_mul, z] using (l.commute_pointsHom_of_mem_levi hp ϖ).eq
  simpa only [map_mul, Subgroup.normalizerConj_mul, ContinuousMulEquiv.trans_apply] using
    congrArg (fun q : parabolic K l ↦ (unipotent K l).normalizerConj
      (Subgroup.inclusion parabolic_le_normalizer_unipotent q) n) h

omit [Algebra.Smooth K (H ⧸ l.unipotentDefiningHopfIdeal.toIdeal)] in
/-- **`U(λ)(K)` is unimodular**: every Haar measure on it is right invariant, if it is locally
compact. This holds because `U(λ)(K)` is contracted by conjugation by `λ(ϖ)`, for a
uniformizer `ϖ`. -/
theorem isMulRightInvariant_unipotent [LocallyCompactSpace (unipotent K l)]
    [MeasurableSpace (unipotent K l)] [BorelSpace (unipotent K l)]
    (μ : Measure (unipotent K l)) [μ.IsHaarMeasure] : μ.IsMulRightInvariant := by
  obtain ⟨D, hD, -⟩ := exists_contracting_automorphism l
  exact isMulRightInvariant_of_tendsto_iterate_symm μ (D := D.symm) (by simpa using hD)

variable {m : parabolic K l}

omit [ValuativeRel K] [IsNonarchimedeanLocalField K]
  [Algebra.Smooth K (H ⧸ l.unipotentDefiningHopfIdeal.toIdeal)] in
/-- The elements `n⁻¹ m n` of `m U(λ)(K)`, for `n ∈ U(λ)(K)`, in terms of the commutator map of
conjugation by `m⁻¹`. -/
private theorem inv_mul_mul_eq_mul_commutatorMap (m : parabolic K l) (n : unipotent K l) :
    (n : WithConv (H →ₐ[K] K))⁻¹ * m * n = m * ((commutatorMap ((unipotent K l).normalizerConj
      (Subgroup.inclusion parabolic_le_normalizer_unipotent m⁻¹)) n⁻¹)⁻¹ : unipotent K l) := by
  simp only [commutatorMap_apply, div_eq_mul_inv, Subgroup.coe_inv, Subgroup.coe_mul,
    Subgroup.coe_normalizerConj_apply, Subgroup.coe_inclusion]
  group

omit [ValuativeRel K] [IsNonarchimedeanLocalField K]
  [Algebra.Smooth K (H ⧸ l.unipotentDefiningHopfIdeal.toIdeal)] in
/-- A map `e` with `n⁻¹ m n = m e(n)` is given by the commutator map of conjugation by `m⁻¹`. -/
private theorem eq_inv_commutatorMap_inv {e : unipotent K l → unipotent K l}
    (he : ∀ n : unipotent K l, (n : WithConv (H →ₐ[K] K))⁻¹ * m * n = m * e n) :
    e = Inv.inv ∘ commutatorMap ((unipotent K l).normalizerConj
      (Subgroup.inclusion parabolic_le_normalizer_unipotent m⁻¹)) ∘ Inv.inv :=
  funext fun n ↦ Subtype.ext <|
    mul_left_cancel ((he n).symm.trans (inv_mul_mul_eq_mul_commutatorMap m n))

omit [TopologicalSpace K] [ValuativeRel K] [IsNonarchimedeanLocalField K]
  [Algebra.Smooth K (H ⧸ l.unipotentDefiningHopfIdeal.toIdeal)] in
/-- The adjoint action of `p ∈ P(λ)(K)` on `Lie U(λ)`, for `p` as an element of the normalizer of
`U(λ)(K)`. -/
private theorem unipotentAdjointRepresentation_eq (p : parabolic K l) :
    l.unipotentAdjointRepresentation p =
      l.unipotentDefiningHopfIdeal.stabilizerAdjointRepresentation (B := K)
        ⟨Subgroup.inclusion parabolic_le_normalizer_unipotent p, by
          simpa only [Subgroup.coe_inclusion] using
            l.parabolic_le_stabilizer_unipotentDefiningHopfIdeal p.property⟩ := by
  simp only [unipotentAdjointRepresentation_apply, Subgroup.coe_inclusion]

section

variable (hm : (m : WithConv (H →ₐ[K] K)) ∈ levi K l)
  (hdet : LinearMap.det (1 - l.unipotentAdjointRepresentation m⁻¹) ≠ 0)

include hm hdet

/-- **The unipotent conjugates of a Levi element.** Let `m ∈ Z(λ)(K)` with
`det (1 - Ad(m⁻¹) | Lie U(λ)) ≠ 0`. There is a homeomorphism `e` of `U(λ)(K)` with
`n⁻¹ m n = m e(n)` for all `n`. -/
theorem exists_homeomorph_unipotent_inv_mul_mul_eq :
    ∃ e : unipotent K l ≃ₜ unipotent K l,
      ∀ n : unipotent K l, (n : WithConv (H →ₐ[K] K))⁻¹ * m * n = m * e n := by
  obtain ⟨D, hD, hmD⟩ := exists_contracting_automorphism l
  rw [unipotentAdjointRepresentation_eq] at hdet
  have h := isHomeomorph_commutatorMap_normalizerConj_of_tendsto_iterate _
    (quotientPointsSubgroup_unipotentDefiningHopfIdeal (A := K) l).symm _ _ hdet
    (D := D.toMulEquiv) (by simpa using hD) (by simpa using hmD m⁻¹ (by simpa using hm))
  refine ⟨((Homeomorph.inv _).trans h.homeomorph).trans (Homeomorph.inv _), fun n ↦ ?_⟩
  simpa only [Homeomorph.trans_apply, Homeomorph.coe_inv, IsHomeomorph.homeomorph_apply] using
    inv_mul_mul_eq_mul_commutatorMap m n

/-- **Passing to unipotent conjugates scales Haar measure.** Let `m ∈ Z(λ)(K)` with
`det (1 - Ad(m⁻¹) | Lie U(λ)) ≠ 0`. The map `e` of `U(λ)(K)` with `n⁻¹ m n = m e(n)` for all `n`
takes a Haar measure `μ` to `|det (1 - Ad(m⁻¹) | Lie U(λ))|⁻¹ • μ`. It is a homeomorphism by
`BialgHom.exists_homeomorph_unipotent_inv_mul_mul_eq`. -/
theorem map_eq_inv_smul_of_unipotent_inv_mul_mul_eq {e : unipotent K l → unipotent K l}
    (he : ∀ n : unipotent K l, (n : WithConv (H →ₐ[K] K))⁻¹ * m * n = m * e n)
    [MeasurableSpace (unipotent K l)] [BorelSpace (unipotent K l)]
    (μ : Measure (unipotent K l)) [μ.IsHaarMeasure] :
    μ.map e = ((normalizedAbsoluteValue K (LinearMap.det
      (1 - l.unipotentAdjointRepresentation m⁻¹)) : ℝ≥0) : ℝ≥0∞)⁻¹ • μ := by
  obtain ⟨D, hD, hmD⟩ := exists_contracting_automorphism l
  have hN := (quotientPointsSubgroup_unipotentDefiningHopfIdeal (A := K) l).symm
  rw [unipotentAdjointRepresentation_eq] at hdet ⊢
  have hmD' := hmD m⁻¹ (by simpa using hm)
  have hc := (isHomeomorph_commutatorMap_normalizerConj_of_tendsto_iterate _ hN _ _ hdet
    (D := D.toMulEquiv) (by simpa using hD) (by simpa using hmD')).continuous.measurable
  have : μ.IsMulRightInvariant := isMulRightInvariant_unipotent μ
  have : μ.IsInvInvariant := isInvInvariant_of_isMulRightInvariant μ
  let i := (Homeomorph.inv (unipotent K l)).toMeasurableEquiv
  have hi : ⇑i = Inv.inv := by rw [Homeomorph.toMeasurableEquiv_coe, Homeomorph.coe_inv]
  have hi' : ⇑i.symm = Inv.inv := by
    rw [Homeomorph.toMeasurableEquiv_symm_coe]
    exact funext fun n ↦ (Homeomorph.symm_apply_eq _).2 (by simp)
  have hμ : μ.map i.symm = μ := by rw [hi', map_inv_eq_self]
  have h := map_conj_eq_smul_of_map_eq_smul i hc.aemeasurable
    (by rw [hμ, map_commutatorMap_normalizerConj_eq_inv_smul_of_tendsto_iterate _ hN _ _ hdet hD
      hmD' μ])
  rwa [hi, hi', ← eq_inv_commutatorMap_inv he] at h

/-- **The elements of `m U(λ)(K)` are the `U(λ)(K)`-conjugates of `m`.** Let `m ∈ Z(λ)(K)` with
`det (1 - Ad(m⁻¹) | Lie U(λ)) ≠ 0`. For every `u ∈ U(λ)(K)` there is exactly one `n ∈ U(λ)(K)` with
`n⁻¹ m n = m u`. -/
theorem existsUnique_unipotent_inv_mul_mul_eq (u : unipotent K l) :
    ∃! n : unipotent K l, (n : WithConv (H →ₐ[K] K))⁻¹ * m * n = m * u := by
  obtain ⟨e, he⟩ := exists_homeomorph_unipotent_inv_mul_mul_eq hm hdet
  simpa only [he, mul_right_inj, SetLike.coe_eq_coe] using e.bijective.existsUnique u

section

variable [MeasurableSpace (unipotent K l)] [BorelSpace (unipotent K l)]
  (μ : Measure (unipotent K l)) [μ.IsHaarMeasure]

/-- **Constant terms and integrals over unipotent conjugates.** Let `m ∈ Z(λ)(K)` with
`det (1 - Ad(m⁻¹) | Lie U(λ)) ≠ 0`. Then
`∫ f(n⁻¹ m n) dn = |det (1 - Ad(m⁻¹) | Lie U(λ))|⁻¹ ∫ f(m n) dn`, with integrals over `U(λ)(K)`,
for every function `f` on `G(K)` with values in `[0, ∞]`. -/
theorem lintegral_unipotent_inv_mul_mul (f : WithConv (H →ₐ[K] K) → ℝ≥0∞) :
    ∫⁻ n : unipotent K l, f ((n : WithConv (H →ₐ[K] K))⁻¹ * m * n) ∂μ =
      ((normalizedAbsoluteValue K (LinearMap.det
        (1 - l.unipotentAdjointRepresentation m⁻¹)) : ℝ≥0) : ℝ≥0∞)⁻¹ *
          ∫⁻ n : unipotent K l, f (m * n) ∂μ := by
  obtain ⟨e, he⟩ := exists_homeomorph_unipotent_inv_mul_mul_eq hm hdet
  have h := lintegral_map_equiv (μ := μ) (fun n : unipotent K l ↦ f (m * n)) e.toMeasurableEquiv
  rw [Homeomorph.toMeasurableEquiv_coe,
    map_eq_inv_smul_of_unipotent_inv_mul_mul_eq hm hdet he μ, lintegral_smul_measure,
    smul_eq_mul] at h
  simp only [he]
  exact h.symm

/-- **Constant terms and integrals over unipotent conjugates**, for functions with values in a
normed space. Let `m ∈ Z(λ)(K)` with `det (1 - Ad(m⁻¹) | Lie U(λ)) ≠ 0`. Then
`∫ f(n⁻¹ m n) dn = |det (1 - Ad(m⁻¹) | Lie U(λ))|⁻¹ ∫ f(m n) dn`, with integrals over
`U(λ)(K)`. -/
theorem integral_unipotent_inv_mul_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : WithConv (H →ₐ[K] K) → E) :
    ∫ n : unipotent K l, f ((n : WithConv (H →ₐ[K] K))⁻¹ * m * n) ∂μ =
      (normalizedAbsoluteValue K (LinearMap.det
        (1 - l.unipotentAdjointRepresentation m⁻¹)) : ℝ)⁻¹ •
          ∫ n : unipotent K l, f (m * n) ∂μ := by
  obtain ⟨e, he⟩ := exists_homeomorph_unipotent_inv_mul_mul_eq hm hdet
  have h := integral_map_equiv (μ := μ) e.toMeasurableEquiv (fun n : unipotent K l ↦ f (m * n))
  rw [Homeomorph.toMeasurableEquiv_coe,
    map_eq_inv_smul_of_unipotent_inv_mul_mul_eq hm hdet he μ, integral_smul_measure] at h
  simp only [he]
  rw [ENNReal.toReal_inv, ENNReal.coe_toReal] at h
  exact h.symm

end

/-- **Orbital integrals and averaged constant terms** in parabolic descent. Let `m ∈ Z(λ)(K)` with
`det (1 - Ad(m⁻¹) | Lie U(λ)) ≠ 0`, let `C` be a subgroup of `G(K)` centralizing `m`, and let `Q` be
a subgroup of `G(K)`. Let `η` be a measure on `G(K)` with `∫_Q ∫_C ∫_U f(x n q) dn dx dq = c ∫ f dη`
for `U = U(λ)(K)` and a constant `0 < c < ∞`. In applications `η` is a Haar measure and this is the
integration formula of an Iwasawa decomposition `G(K) = C U Q`. Suppose that the action of `C` on
`G(K)` has an orbit cutoff for the measure `dx`, that `f` is a.e. strongly measurable for the image
of `dn dq` under `(n, q) ↦ q⁻¹ m n q`, and that `(n, q) ↦ f(q⁻¹ m n q)` is integrable on `U × Q`.
Then the orbital integral of `f` at `m`, for `η`, is `(c |det (1 - Ad(m⁻¹) | Lie U(λ))|)⁻¹` times
`∫_Q ∫_U f(q⁻¹ m n q) dn dq`. This is the constant term of `f` along `P(λ)` at `m`, averaged over
`Q` and without the factor `δ_P(m)^{1/2}`. -/
theorem integral_orbitalMeasure_eq_smul_averagedConstantTerm_unipotent {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace (WithConv (H →ₐ[K] K))]
    [BorelSpace (WithConv (H →ₐ[K] K))] [MeasurableMul₂ (WithConv (H →ₐ[K] K))]
    {C Q : Subgroup (WithConv (H →ₐ[K] K))} (hC : C ≤ Subgroup.centralizer {m.val})
    (μ : Measure (unipotent K l)) [μ.IsHaarMeasure] {κ : Measure Q} [SFinite κ] {ν : Measure C}
    [SFinite ν] [HasOrbitCutoff ν (WithConv (H →ₐ[K] K))] {η : Measure (WithConv (H →ₐ[K] K))}
    {c : ℝ≥0∞} (hc₀ : c ≠ 0) (hc : c ≠ ∞)
    (h_iwa : ∀ f : WithConv (H →ₐ[K] K) → ℝ≥0∞, Measurable f →
      ∫⁻ q : Q, ∫⁻ x : C, ∫⁻ n : unipotent K l, f (x * n * q) ∂μ ∂ν ∂κ = c * ∫⁻ g, f g ∂η)
    {f : WithConv (H →ₐ[K] K) → E}
    (hf : AEStronglyMeasurable f
      ((μ.prod κ).map fun p ↦ (p.2 : WithConv (H →ₐ[K] K))⁻¹ * (m * p.1) * p.2))
    (hi : Integrable (fun p : unipotent K l × Q ↦
      f ((p.2 : WithConv (H →ₐ[K] K))⁻¹ * (m * p.1) * p.2)) (μ.prod κ)) :
    ∫ g, f g ∂η.orbitalMeasure ν hC =
      (((normalizedAbsoluteValue K (LinearMap.det
        (1 - l.unipotentAdjointRepresentation m⁻¹)) : ℝ≥0) : ℝ≥0∞)⁻¹ / c).toReal •
          μ.averagedConstantTerm κ f m :=
  integral_orbitalMeasure_eq_smul_averagedConstantTerm hC hc₀ hc h_iwa
    (fun f _ ↦ lintegral_unipotent_inv_mul_mul hm hdet μ f) hf hi

end

end BialgHom
