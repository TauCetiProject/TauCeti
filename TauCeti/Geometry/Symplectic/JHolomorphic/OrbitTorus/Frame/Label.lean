/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.Label
public import TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.Trivialization
import TauCeti.Analysis.Complex.Inner

/-!
# The twisted signs of the model operator of a unitary frame of an orbit

Let `x` be a periodic point of period `d` of a map preserving a symplectic form, with linearized
return map `P : V → V` on the plane `V = T_x M` and symplectic form `σ` on `V`, and let `K(t)` be
the loop of complex structures of `V` along the orbit through which a block almost complex
structure of the suspension acts on vertical vectors, with the seam identity
`P K(t + d) = K(t) P`. A *unitary frame* from `ℂ` along the orbit is a path of isomorphisms
`Φ(t) : ℂ → V` with `K(t) Φ(t) = Φ(t) i`, `σ(Φ(t) x, Φ(t) y) = ⟪i x, y⟫` and `P Φ(t + d) = Φ(t)`;
when `K` is smooth there is a smooth one (`TauCeti.exists_unitary_frame`). In the frame `Φ` the
normal operator of the orbit-torus slice sends `∂s` to half the model operator `∂s + i ∂t + S(t)`
(`TauCeti.SmoothEmbedding.`
`fiberEquiv_normalCauchyRiemannOperator_prodMkLeft_apply_stdComplexLineReal_of_frame`), where
`S(t) = i Φ(t)⁻¹ Φ'(t)` is the connection of the frame (`TauCeti.frameConnection`), a smooth
`d`-periodic loop of symmetric real-linear maps of `ℂ`. On the orbit torus `ℂ ⧸ Λ` with periods `ℓ`
and `d i`, that operator is `2 (∂bar + ν + μ conj)` for the smooth coefficients with
`S (Im z) w = 2 (ν z w + μ z conj w)` (`TauCeti.exists_contMDiff_apply_im_eq_two_mul`).

This file shows that the twisted determinant signs of that operator (`TauCeti.torusTwistSign`) are
the signs that the actual return map `P` prescribes (`TauCeti.orbitTorusTwistSign`), read in any
basis of `V`, for every sign character: `+` for a sign character nontrivial on the circle,
`sgn det (1 - P)` for the trivial character and `sgn det (1 + P)` for the character nontrivial on
the orbit only. In particular these signs do not depend on the frame, and the local series of the
orbit torus is that of the label `(det (1 - P) > 0, [det (1 + P) < 0])` of `P`, the label with which
the orbit tori of a symplectic suspension enter Taubes's count.

* The return map `Ψ(d)` of the loop equation `w' = i S(t) w` of the frame is conjugate to `P`
  (`TauCeti.det_aeval_dysonSeriesLeft_frameConnection`), so the two prescribe the same signs
  (`TauCeti.orbitTorusTwistSign_toMatrix_dysonSeriesLeft_frameConnection`).
* The twisted signs of the model operator of any symmetric periodic loop are the signs its return
  map prescribes (`TauCeti.torusTwistSign_eq_orbitTorusTwistSign`); together with the previous
  step this gives the signs of `P` for the connection of a unitary frame, for every sign character
  (`TauCeti.torusTwistSign_eq_orbitTorusTwistSign_of_frame`), and the local series of the label of
  `P` (`TauCeti.torusWeightSeries_torusTwistSign_eq_of_frame`).
* For a smooth loop `K` there is a smooth unitary frame, and its connection has smooth coefficients
  on the orbit torus, so the model operator of the connection of such a frame carries the signs
  of `P` (`TauCeti.exists_unitary_frame_forall_torusTwistSign_eq_orbitTorusTwistSign`).

These are statements about the model operator of the connection. The frame lives on the cover
`(ℝ × ℝ) × M` of the suspension. When the vertical family of the block structure does not depend on
`s` along the orbit, the frame descends to a frame of the normal line of the embedded orbit torus,
in which the normal operator of the torus is this model operator, so that the label of the torus is
that of `P`: see `TauCeti.Geometry.Symplectic.Manifold.Suspension.OrbitTorus.Label`. For other block
structures this identification is not done.

## Main results

* `TauCeti.orbitTorusTwistSign_toMatrix_dysonSeriesLeft_frameConnection`: the return map of the
  connection of a frame and the return map `P` prescribe the same signs.
* `TauCeti.torusTwistSign_eq_orbitTorusTwistSign_of_frame`: the twisted signs of the model operator
  of the connection of a unitary frame are the signs of `P`, for every sign character.
* `TauCeti.apply_zero_eq_and_twistLabel_eq_of_eq_orbitTorusTwistSign_toMatrix`: signs prescribed by
  `P` have untwisted sign `sgn det (1 - P)` and twist label `[det (1 + P) < 0]`.
* `TauCeti.torusWeightSeries_torusTwistSign_eq_of_frame`: the local series of the label read off
  these twisted signs is the series of the label `(det (1 - P) > 0, [det (1 + P) < 0])` of `P`.
* `TauCeti.exists_unitary_frame_forall_torusTwistSign_eq_orbitTorusTwistSign`: a smooth unitary
  frame exists, and in it the twisted signs are the signs of `P`, for every sign character.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*,
  J. Differential Geom. 44 (1996), 818--893.
* E.-N. Ionel and T. H. Parker, *Gromov invariants and symplectic maps*, Math. Ann. 314 (1999),
  127--158, Lemma 3.2 (the operators of the orbit tori and the signs of `det (1 ∓ P)`).
-/

public section

noncomputable section

open Complex ComplexConjugate
open scoped Manifold ContDiff ENNReal RealInnerProductSpace

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {Φ : ℝ → ℂ →L[ℝ] V}
  {P : V →L[ℝ] V} {d : ℝ}

/-- **The return map of a frame prescribes the signs of `P`.** For a `C¹` path of frames
`Φ(t) : ℂ → V` with invertible values, compatible with the seam, `P Φ(t + d) = Φ(t)`, the return
map `Ψ(d)` of the loop equation `w' = i S(t) w` of its connection `S`, read in the basis `(1, i)`,
prescribes the same signs as `P`, read in any basis of `V`. -/
theorem orbitTorusTwistSign_toMatrix_dysonSeriesLeft_frameConnection
    (b : Module.Basis (Fin 2) ℝ V) (hΦ1 : ContDiff ℝ 1 Φ) (hΦ : ∀ t, (Φ t).IsInvertible)
    (hseam : ∀ t, P ∘L Φ (t + d) = Φ t) (χ : ℤ × ℤ →+ ZMod 2) :
    orbitTorusTwistSign (LinearMap.toMatrix basisOneI basisOneI
      ((dysonSeriesLeft (fun t ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L
        frameConnection (I • ContinuousLinearMap.id ℝ ℂ) Φ t) d : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)) χ =
      orbitTorusTwistSign (LinearMap.toMatrix b b (P : V →ₗ[ℝ] V)) χ := by
  have hdet (p : Polynomial ℝ) := det_aeval_dysonSeriesLeft_frameConnection
    (J₀ := I • ContinuousLinearMap.id ℝ ℂ) hΦ1 hΦ (fun x ↦ by simp) hseam p
  have h₁ := hdet (1 - Polynomial.X)
  have h₂ := hdet (1 + Polynomial.X)
  simp only [map_sub, map_add, map_one, Polynomial.aeval_X, ← LinearMap.det_toMatrix basisOneI,
    ← LinearMap.det_toMatrix b, LinearMap.toMatrix_one] at h₁ h₂
  exact congrFun (orbitTorusTwistSign_eq_of_sign_det_eq (congrArg _ h₁) (congrArg _ h₂)) χ

variable {ℓ : ℝ} {Λ : AddSubgroup ℂ} [DiscreteTopology Λ] [IsZLattice ℝ Λ.toIntSubmodule]
  (A : FiniteBundleAtlas ℂ (ℂ ⧸ Λ) ℂ (Bundle.Trivial (ℂ ⧸ Λ) ℂ)) {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {e : ℤ × ℤ ≃+ Λ} {σ : V →L[ℝ] V →L[ℝ] ℝ}

/-- **The model operator of the connection of a unitary frame carries the signs of `P`.**
Let `ℂ ⧸ Λ` be the orbit torus with periods `e (1, 0) = ℓ` and `e (0, 1) = d i`, and let
`Φ(t) : ℂ → V` be a `C¹` path of isomorphisms that pull a bilinear form `σ` of `V` back to the form
`⟪i x, y⟫`, and are compatible with the seam, `P Φ(t + d) = Φ(t)`. Let the model operator
`∂bar + ν + μ conj` have smooth coefficients with `S (Im z) w = 2 (ν z w + μ z conj w)` for the
connection `S` of `Φ`. For every basis `b` of `V` and every sign character `χ`, the determinant
sign of the operator twisted by `χ` is the sign `TauCeti.orbitTorusTwistSign` prescribed by the
matrix of `P` in `b`: `+` for `χ` nontrivial on the circle, `sgn det (1 - P)` for the trivial
character and `sgn det (1 + P)` for the character nontrivial on the orbit only.

When `Φ(t)` is moreover complex linear from `i` to the complex structure `K(t)` of `V`, the
operator `∂s + i ∂t + S(t)` is the vertical operator `∂s + K(t) ∂t` of the orbit torus read in the
frame (`TauCeti.orbitTorusVerticalOperator_frame_apply`); its twisted signs therefore depend only on
the seam map `P`, not on the unitary frame. -/
theorem torusTwistSign_eq_orbitTorusTwistSign_of_frame (b : Module.Basis (Fin 2) ℝ V)
    (hp : 1 < p) (hp_top : p ≠ ⊤) (hℓ : 0 < ℓ) (hd : 0 < d) (he₁ : (e (1, 0) : ℂ) = ℓ)
    (he₂ : (e (0, 1) : ℂ) = d * I) (hΦ1 : ContDiff ℝ 1 Φ) (hΦ : ∀ t, (Φ t).IsInvertible)
    (hσΦ : ∀ t x y, σ (Φ t x) (Φ t y) = ⟪(I • ContinuousLinearMap.id ℝ ℂ) x, y⟫)
    (hseam : ∀ t, P ∘L Φ (t + d) = Φ t) {ν μ : ℂ ⧸ Λ → ℂ}
    (hν : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν) (hμ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ)
    (hνμ : ∀ (z : ℂ) w,
      frameConnection (I • ContinuousLinearMap.id ℝ ℂ) Φ z.im w = 2 * (ν z * w + μ z * conj w))
    (χ : Λ →+ ZMod 2) :
    torusTwistSign A hν hμ hp hp_top χ =
      orbitTorusTwistSign (LinearMap.toMatrix b b (P : V →ₗ[ℝ] V)) (χ.comp e.toAddMonoidHom) := by
  -- The connection of a unitary frame is symmetric.
  have hsym (t : ℝ) (v w : ℂ) :
      ⟪frameConnection (I • ContinuousLinearMap.id ℝ ℂ) Φ t v, w⟫ =
        ⟪v, frameConnection (I • ContinuousLinearMap.id ℝ ℂ) Φ t w⟫ :=
    isSymmetric_frameConnection (fun x y ↦ by simpa using real_inner_I_mul_left x y)
      ((hΦ1.differentiable one_ne_zero) t) (hΦ t) hσΦ v w
  rw [← orbitTorusTwistSign_toMatrix_dysonSeriesLeft_frameConnection b hΦ1 hΦ hseam]
  have key := torusTwistSign_eq_orbitTorusTwistSign A hp hp_top hℓ hd (q := 1) (n := 1)
    (j := 0) (by rw [he₁, Nat.cast_one, one_mul]) (by rw [he₂]; push_cast; ring)
    (frameConnection_periodic (hΦ1.differentiable one_ne_zero) hΦ hseam) hsym hν hμ hνμ χ
  rwa [pow_one] at key

/-- **The label of signs prescribed by an endomorphism of a real plane.** Signs `s` on the sign
characters of a lattice `Λ` that are the signs `TauCeti.orbitTorusTwistSign` prescribed by the
matrix of `P` in some basis, read through a basis `e : ℤ × ℤ ≃+ Λ`, have untwisted sign
`sgn det (1 - P)` and twist label `1` if `det (1 + P) < 0`, `0` otherwise. -/
theorem apply_zero_eq_and_twistLabel_eq_of_eq_orbitTorusTwistSign_toMatrix {Λ : Type*}
    [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (hrank : Module.finrank ℤ Λ = 2)
    {e : ℤ × ℤ ≃+ Λ} (b : Module.Basis (Fin 2) ℝ V) {s : (Λ →+ ZMod 2) → SignType}
    (hs : ∀ χ, s χ = orbitTorusTwistSign (LinearMap.toMatrix b b (P : V →ₗ[ℝ] V))
      (χ.comp e.toAddMonoidHom)) :
    s 0 = SignType.sign (LinearMap.det (LinearMap.id - (P : V →ₗ[ℝ] V))) ∧
      twistLabel hrank s =
        if LinearMap.det (LinearMap.id + (P : V →ₗ[ℝ] V)) < 0 then 1 else 0 := by
  obtain ⟨h₀, hlabel⟩ := apply_zero_eq_and_twistLabel_eq_of_eq_orbitTorusTwistSign hrank hs
  rw [h₀, hlabel, twistLabel_orbitTorusTwistSign, orbitTorusTwistSign_zero,
    ← LinearMap.det_toMatrix b, ← LinearMap.det_toMatrix b, map_sub, map_add,
    LinearMap.toMatrix_id]
  exact ⟨rfl, rfl⟩

open PowerSeries in
/-- **The local series of an orbit torus in a unitary frame is that of its return map.** Under
the hypotheses of `TauCeti.torusTwistSign_eq_orbitTorusTwistSign_of_frame`, the local series of
the orbit torus, of the label read off its four twisted determinant signs (the untwisted sign and
the twist label), is the series `f_(det (1 - P) > 0, [det (1 + P) < 0])` of the label that the seam
map `P` prescribes. This is the label with which the orbit tori of a symplectic suspension are
weighted in Taubes's count, see
`TauCeti.SmoothMappingTorus.configurationCount_circleCrossHom_eq_coeff_eulerProduct`. No
nondegeneracy of `P` is needed. -/
theorem torusWeightSeries_torusTwistSign_eq_of_frame [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    (hrank : Module.finrank ℤ Λ = 2) (hp : 1 < p) (hp_top : p ≠ ⊤) (hℓ : 0 < ℓ) (hd : 0 < d)
    (he₁ : (e (1, 0) : ℂ) = ℓ) (he₂ : (e (0, 1) : ℂ) = d * I) (hΦ1 : ContDiff ℝ 1 Φ)
    (hΦ : ∀ t, (Φ t).IsInvertible)
    (hσΦ : ∀ t x y, σ (Φ t x) (Φ t y) = ⟪(I • ContinuousLinearMap.id ℝ ℂ) x, y⟫)
    (hseam : ∀ t, P ∘L Φ (t + d) = Φ t) {ν μ : ℂ ⧸ Λ → ℂ}
    (hν : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν) (hμ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ)
    (hνμ : ∀ (z : ℂ) w,
      frameConnection (I • ContinuousLinearMap.id ℝ ℂ) Φ z.im w = 2 * (ν z * w + μ z * conj w)) :
    torusWeightSeries (decide (torusTwistSign A hν hμ hp hp_top 0 = 1))
        (twistLabel hrank (torusTwistSign A hν hμ hp hp_top)) =
      torusWeightSeries (decide (0 < LinearMap.det (LinearMap.id - (P : V →ₗ[ℝ] V))))
        (if LinearMap.det (LinearMap.id + (P : V →ₗ[ℝ] V)) < 0 then 1 else 0) := by
  -- Read `P` in the basis of `V` that `Φ(0)` carries from `(1, i)`.
  obtain ⟨E, -⟩ := hΦ 0
  set b := basisOneI.map E.toLinearEquiv
  obtain ⟨h₀, hlabel⟩ := apply_zero_eq_and_twistLabel_eq_of_eq_orbitTorusTwistSign_toMatrix hrank b
    (torusTwistSign_eq_orbitTorusTwistSign_of_frame A b hp hp_top hℓ hd he₁ he₂ hΦ1 hΦ hσΦ hseam
      hν hμ hνμ)
  rw [hlabel, h₀]
  simp only [sign_eq_one_iff]

/-- **A smooth unitary frame, whose connection's model operator carries the signs of `P`.**
Let `V` be a real plane with basis `b`, carrying a smooth loop `K(t)` of complex structures that
preserve an antisymmetric form `σ`, which tames `K(0)`, and let `P` preserve `σ` and satisfy the
seam identity `P K(t + d) = K(t) P`, with `d > 0`. Then there is a smooth unitary frame
`Φ(t) : ℂ → V`, with `K(t) Φ(t) = Φ(t) i`, `σ(Φ(t) x, Φ(t) y) = ⟪i x, y⟫` and
`P Φ(t + d) = Φ(t)`, whose connection `S` has smooth coefficients on the orbit torus `ℂ ⧸ Λ` with
periods `e (1, 0) = ℓ` and `e (0, 1) = d i`, `S (Im z) w = 2 (ν z w + μ z conj w)`, and the model
operator `∂bar + ν + μ conj` twisted by every sign character `χ` has the determinant sign
prescribed by `P`. -/
theorem exists_unitary_frame_forall_torusTwistSign_eq_orbitTorusTwistSign
    (b : Module.Basis (Fin 2) ℝ V) {K : ℝ → V →L[ℝ] V} (hK : ContDiff ℝ ∞ K)
    (hKsq : ∀ t x, K t (K t x) = -x) (hσ : ∀ x y, σ x y = -σ y x)
    (hσK : ∀ t x y, σ (K t x) (K t y) = σ x y) (htame : ∀ x, x ≠ 0 → 0 < σ x (K 0 x))
    (hPσ : ∀ x y, σ (P x) (P y) = σ x y) (hPK : ∀ t, P ∘L K (t + d) = K t ∘L P)
    (hp : 1 < p) (hp_top : p ≠ ⊤) (hℓ : 0 < ℓ) (hd : 0 < d) (he₁ : (e (1, 0) : ℂ) = ℓ)
    (he₂ : (e (0, 1) : ℂ) = d * I) :
    ∃ Φ : ℝ → ℂ →L[ℝ] V, ContDiff ℝ ∞ Φ ∧ (∀ t, (Φ t).IsInvertible) ∧
      (∀ t, K t ∘L Φ t = Φ t ∘L (I • ContinuousLinearMap.id ℝ ℂ)) ∧
      (∀ t x y, σ (Φ t x) (Φ t y) = ⟪(I • ContinuousLinearMap.id ℝ ℂ) x, y⟫) ∧
      (∀ t, P ∘L Φ (t + d) = Φ t) ∧
      ∃ (ν μ : ℂ ⧸ Λ → ℂ) (hν : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν)
        (hμ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ),
        (∀ (z : ℂ) w, frameConnection (I • ContinuousLinearMap.id ℝ ℂ) Φ z.im w =
          2 * (ν z * w + μ z * conj w)) ∧
        ∀ χ : Λ →+ ZMod 2,
          torusTwistSign A hν hμ hp hp_top χ =
            orbitTorusTwistSign (LinearMap.toMatrix b b (P : V →ₗ[ℝ] V))
              (χ.comp e.toAddMonoidHom) := by
  have : FiniteDimensional ℝ V := b.finiteDimensional_of_finite
  have hW : Module.finrank ℝ ℂ = Module.finrank ℝ V := by
    rw [Complex.finrank_real_complex, Module.finrank_eq_card_basis b, Fintype.card_fin]
  have hK' : ContDiff ℝ ((⊤ : ℕ∞) + 1) K := by simpa using hK
  obtain ⟨Φ, hΦs, hΦ, hKΦ, hσΦ, hseam⟩ :=
    exists_unitary_frame (J₀ := I • ContinuousLinearMap.id ℝ ℂ) hW
      (fun x y ↦ by simpa using real_inner_I_mul_left x y) (fun x ↦ by simp) hK' hKsq hσ hσK
      htame hd.ne' hPσ hPK
  -- The connection is smooth and `d`-periodic, so it has smooth coefficients on the torus.
  have hS : ContDiff ℝ ∞ (frameConnection (I • ContinuousLinearMap.id ℝ ℂ) Φ) := by
    simpa using contDiff_frameConnection (m := ⊤) hΦs hΦ
  have hΦ1 : ContDiff ℝ 1 Φ := hΦs.of_le (by simp)
  obtain ⟨ν, μ, hν, hμ, hνμ⟩ := exists_contMDiff_apply_im_eq_two_mul
    (exists_im_eq_intCast_mul (q := 1) (j := 0) (by rw [he₁, Nat.cast_one, one_mul])
      (by rw [he₂]; push_cast; ring)) hS
    (frameConnection_periodic (hΦ1.differentiable one_ne_zero) hΦ hseam)
  exact ⟨Φ, by simpa using hΦs, hΦ, hKΦ, hσΦ, hseam, ν, μ, hν, hμ, hνμ,
    torusTwistSign_eq_orbitTorusTwistSign_of_frame A b hp hp_top hℓ hd he₁ he₂ hΦ1 hΦ hσΦ hseam
      hν hμ hνμ⟩

end TauCeti
