/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.ConleyZehnder.Crossing
public import TauCeti.Geometry.Symplectic.Floer.AsymptoticOperator.Crossing

import TauCeti.Algebra.Order.Group.Pointwise.Interval
import TauCeti.Geometry.Symplectic.ConleyZehnder.Homotopy

/-!
# The Conley–Zehnder index of the weighted asymptotic operators

Let `(V, ω)` be a finite-dimensional symplectic vector space, `S r` a continuous family of
infinitesimally symplectic maps and `J r` a continuous family of `ω`-compatible complex
structures. The asymptotic operator `A ζ = J_r (ζ' - S r ζ)` of `S`
(`TauCeti.Floer.asymptoticOperator`) shifted by a weight `δ` is the asymptotic operator `A - δ`
of the field `S r - δ J_r` (`TauCeti.Floer.asymptoticOperator_sub_smul`). Its Conley–Zehnder
index is that of the propagator `Ψ_δ = TauCeti.dysonSeriesLeft (S - δ J)` on `[0, 1]`, a path of
linear symplectic maps from the identity; this is the index with which a weighted end of a
Cauchy–Riemann operator enters its Riemann–Roch formula. For a one-periodic `S`, the operator
`A - δ` has a nonzero periodic kernel element exactly when the return map `Ψ_δ(1)` has a nonzero
fixed vector, that is, when `δ` is an eigenvalue of `A`, by
`Floer.exists_ne_zero_asymptoticOperator_eq_zero_iff_exists_ne_zero_dysonSeriesLeft_apply_eq_self`.

This file proves the **weight-crossing law** for this index
(`TauCeti.Floer.conleyZehnderIndex_sub_conleyZehnderIndex_eq_neg_finrank`): for weights
`δ₀ < δ₁`, with `k δ` the dimension of the space of fixed vectors of `Ψ_δ(1)`,

`CZ(Ψ_{δ₁}) - CZ(Ψ_{δ₀}) = -((k δ₀ + k δ₁) / 2 + ∑ᶠ δ ∈ (δ₀, δ₁), k δ)`.

So raising the weight through a value `δ` at which `Ψ_δ(1)` has fixed vectors lowers the index by
their number, and a weight at an end of the range counts one half. It is the Conley–Zehnder
counterpart of the weight crossing of the Fredholm index of a Cauchy–Riemann operator on a
cylinder, which changes by the multiplicity of the eigenvalue of `A` that the weight crosses.

The proof has two steps.

* **From the family to its return maps.** The propagators `(s, t) ↦ Ψ_{δ(s)}(t)` along the
  segment `δ(s)` from `δ₀` to `δ₁` form a square of linear symplectic maps, all starting at the
  identity, so the index of `Ψ_{δ₁}` is that of `Ψ_{δ₀}` plus the index of the path
  `s ↦ Ψ_{δ(s)}(1)` of return maps
  (`TauCeti.SymplecticForm.conleyZehnderIndex_eq_add_of_forall_eq_one`). This holds for any
  jointly continuous family of infinitesimally symplectic fields along a segment of parameters
  (`TauCeti.Floer.exists_conleyZehnderIndex_sub_conleyZehnderIndex_eq`).
* **The crossings of the return maps.** The crossing form of the return maps at a fixed vector `v`
  of `Ψ_δ(1)` is `ω(∂_δ Ψ_δ(1) v, v) = ∫₀¹ ω(ζ, J ζ) > 0` with `ζ r = Ψ_δ(r) v`
  (`TauCeti.Floer.apply_deriv_dysonSeriesLeft_sub_smul_apply_neg`), so every crossing is regular
  with positive definite crossing form, of signature the dimension of the fixed space. The
  crossing form formula
  (`TauCeti.SymplecticForm.conleyZehnderIndex_eq_neg_crossingForm_add_finsum`) then computes the
  index of the return maps
  (`TauCeti.Floer.conleyZehnderIndex_eq_neg_finrank_of_eq_dysonSeriesLeft_sub_smul`).

## References

* J. Robbin and D. Salamon, *The Maslov index for paths*, Topology **32** (1993), 827–844,
  Sections 2 and 4 (catenation, homotopy and the crossing form formula).
* J. Robbin and D. Salamon, *The spectral flow and the Maslov index*, Bull. London Math. Soc.
  27 (1995), 1–33, Section 7, Lemma 7.43 (the crossing forms of the operators and of their
  fundamental solutions agree, for Dirichlet boundary conditions).
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2.
-/

public section

open Function Module Set
open scoped unitInterval

namespace TauCeti.Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {J : ℝ → AlmostComplexStructure V} {S : ℝ → V →L[ℝ] V}

/-- **Weight crossings of the return maps are positive definite.** For continuous families `S`
and `J`, with `S r` infinitesimally symplectic and `J r` compatible with `ω`, let `Ψ_δ` be the
propagator of `ζ' = (S r - δ J_r) ζ`. At every weight `δ`, the crossing form
`v ↦ ω(∂_δ Ψ_δ(1) v, v)` of the return maps `δ ↦ Ψ_δ(1)` on the fixed vectors of `Ψ_δ(1)` is
positive definite. In particular every crossing of the return maps is regular. -/
theorem posDef_crossingForm_dysonSeriesLeft_sub_smul (hSc : Continuous S) (hJc : Continuous J)
    (hJ : ∀ r, ω.Compatible (J r)) (hskew : ∀ r u w, ω (S r u) w + ω u (S r w) = 0) (δ : ℝ) :
    (ω.crossingForm ((dysonSeriesLeft
        (fun r ↦ S r - δ • LinearMap.toContinuousLinearMap (J r).toLinearMap) 1 :
          V →L[ℝ] V) : V →ₗ[ℝ] V)
      ((deriv (fun ε ↦ dysonSeriesLeft
        (fun r ↦ S r - ε • LinearMap.toContinuousLinearMap (J r).toLinearMap) 1) δ :
          V →L[ℝ] V) : V →ₗ[ℝ] V)).PosDef := by
  rintro ⟨v, hv⟩ hv₀
  set D := deriv (fun ε ↦ dysonSeriesLeft
    (fun r ↦ S r - ε • LinearMap.toContinuousLinearMap (J r).toLinearMap) 1) δ
  have hneg := apply_deriv_dysonSeriesLeft_sub_smul_apply_neg hSc hJc hJ hskew one_pos
    (fun h ↦ hv₀ (Subtype.ext h)) (by simpa using End.mem_eigenspace_iff.1 hv)
  have hswap : ω (D v) v = -ω v (D v) := (ω.isAlt.neg_eq v (D v)).symm
  simpa [hswap] using neg_pos.2 hneg

/-- **The index of the weighted return maps.** For continuous families `S` and `J`, with `S r`
infinitesimally symplectic and `J r` compatible with `ω`, let `Ψ_δ` be the propagator of
`ζ' = (S r - δ J_r) ζ`, and let `R` be a path of linear symplectic maps following the return maps
`Ψ_{δ(s)}(1)` along the segment `δ(s) = δ₀ + s (δ₁ - δ₀)`, `δ₀ < δ₁`. Then the Conley–Zehnder
index of `R` is minus the half-sum of the dimensions of the fixed spaces of `Ψ_{δ₀}(1)` and
`Ψ_{δ₁}(1)`, minus the sum of the dimensions of the fixed spaces of `Ψ_δ(1)` for `δ₀ < δ < δ₁`. -/
theorem conleyZehnderIndex_eq_neg_finrank_of_eq_dysonSeriesLeft_sub_smul (hSc : Continuous S)
    (hJc : Continuous J) (hJ : ∀ r, ω.Compatible (J r))
    (hskew : ∀ r u w, ω (S r u) w + ω u (S r w) = 0) {δ₀ δ₁ : ℝ} (hδ : δ₀ < δ₁) {B₀ B₁ : V →L[ℝ] V}
    (R : Path B₀ B₁)
    (hR : ∀ s u v, ω (R s u) (R s v) = ω u v)
    (hRf : ∀ s : I, R s = dysonSeriesLeft
      (fun r ↦ S r - (δ₀ + s * (δ₁ - δ₀)) • LinearMap.toContinuousLinearMap (J r).toLinearMap) 1) :
    ω.conleyZehnderIndex R hR =
      -((finrank ℝ (End.eigenspace ((dysonSeriesLeft
            (fun r ↦ S r - δ₀ • LinearMap.toContinuousLinearMap (J r).toLinearMap) 1 :
              V →L[ℝ] V) : V →ₗ[ℝ] V) 1) +
          finrank ℝ (End.eigenspace ((dysonSeriesLeft
            (fun r ↦ S r - δ₁ • LinearMap.toContinuousLinearMap (J r).toLinearMap) 1 :
              V →L[ℝ] V) : V →ₗ[ℝ] V) 1) : ℕ) / 2 +
        (((∑ᶠ δ ∈ Ioo δ₀ δ₁, (finrank ℝ (End.eigenspace ((dysonSeriesLeft
            (fun r ↦ S r - δ • LinearMap.toContinuousLinearMap (J r).toLinearMap) 1 :
              V →L[ℝ] V) : V →ₗ[ℝ] V) 1) : ℤ)) : ℤ) : ℝ)) := by
  set Jc : ℝ → V →L[ℝ] V := fun r ↦ LinearMap.toContinuousLinearMap (J r).toLinearMap
  set Ψ : ℝ → V →L[ℝ] V := fun δ ↦ dysonSeriesLeft (fun r ↦ S r - δ • Jc r) 1
  set k : ℝ → ℤ := fun δ ↦ finrank ℝ (End.eigenspace (Ψ δ : V →ₗ[ℝ] V) 1) with hk
  set c : ℝ → ℝ := fun s ↦ δ₀ + s * (δ₁ - δ₀) with hc
  have hJc' : Continuous Jc := AlmostComplexStructure.continuous_iff.1 hJc
  -- The return maps are differentiable in the weight.
  have hΨd (δ : ℝ) : HasDerivAt Ψ (deriv Ψ δ) δ := by
    refine (hasDerivAt_dysonSeriesLeft_parameter (p := fun ε r ↦ S r - ε • Jc r)
      (p' := fun _ r ↦ -Jc r)
      ((hSc.comp continuous_snd).sub (continuous_fst.smul (hJc'.comp continuous_snd)))
      (hJc'.comp continuous_snd).neg (fun ε r ↦ ?_) δ 1).differentiableAt.hasDerivAt
    simpa using ((hasDerivAt_id ε).smul_const (Jc r)).const_sub (S r)
  have hcd (s : ℝ) : HasDerivAt c (δ₁ - δ₀) s :=
    (((hasDerivAt_id' s).mul_const (δ₁ - δ₀)).const_add δ₀).congr_deriv (one_mul _)
  set f' : ℝ → V →L[ℝ] V := fun s ↦ (δ₁ - δ₀) • deriv Ψ (c s)
  -- At a weight where `Ψ` has fixed vectors, its crossing form along `c` is positive definite.
  have hpos (s : ℝ) : (ω.crossingForm (Ψ (c s) : V →ₗ[ℝ] V) (f' s)).PosDef := fun v hv ↦ by
    simpa [f'] using mul_pos (sub_pos.2 hδ)
      (posDef_crossingForm_dysonSeriesLeft_sub_smul hSc hJc hJ hskew (c s) v hv)
  -- A positive definite crossing form has signature the dimension of the fixed space.
  have hsig (s : ℝ) : ((sigPos (ω.crossingForm (Ψ (c s) : V →ₗ[ℝ] V) (f' s)) : ℤ) -
      sigNeg (ω.crossingForm (Ψ (c s) : V →ₗ[ℝ] V) (f' s))) = k (c s) := by
    simp [hk, QuadraticForm.sigPos_eq_finrank_of_posDef (hpos s),
      QuadraticForm.sigNeg_eq_zero_of_posDef (hpos s)]
  rw [ω.conleyZehnderIndex_eq_neg_crossingForm_add_finsum R hR (f := Ψ ∘ c) (f' := f') hRf
      (fun s _ _ ↦ ((hΨd (c s)).scomp s (hcd s)).hasDerivWithinAt)
      fun s _ _ ↦ QuadraticMap.nondegenerate_iff_radical_eq_bot.2
        (hpos s).anisotropic.radical_eq_bot]
  simp only [comp_apply, hsig]
  -- Reindex the interior crossings by the weight `δ = c s`.
  rw [finsum_mem_eq_of_bijOn c (bijOn_add_mul_sub_Ioo hδ) fun s _ ↦ rfl, show c 0 = δ₀ by simp [hc],
    show c 1 = δ₁ by simp [hc]]
  simp only [k]
  push_cast
  ring

/-- **The square of propagators along a segment of parameters.** Let `p ε r` be a jointly
continuous family of linear maps of `(V, ω)`, infinitesimally symplectic for the parameters
`ε ∈ [δ₀, δ₁]`, and let `Ψ₀`, `Ψ₁` be the propagators `dysonSeriesLeft (p δ₀)` and
`dysonSeriesLeft (p δ₁)` on `[0, 1]`, paths of linear symplectic maps from the identity. Then the
return maps `s ↦ dysonSeriesLeft (p (δ₀ + s (δ₁ - δ₀))) 1`, `s ∈ [0, 1]`, form a path `R` of
linear symplectic maps from the end of `Ψ₀` to the end of `Ψ₁`, and `CZ(Ψ₁) - CZ(Ψ₀) = CZ(R)`. -/
theorem exists_conleyZehnderIndex_sub_conleyZehnderIndex_eq {p : ℝ → ℝ → V →L[ℝ] V}
    (hp : Continuous (uncurry p)) {δ₀ δ₁ : ℝ} (hδ : δ₀ ≤ δ₁)
    (hskew : ∀ ε ∈ Icc δ₀ δ₁, ∀ r u w, ω (p ε r u) w + ω u (p ε r w) = 0)
    {B₀ B₁ : V →L[ℝ] V} (Ψ₀ : Path 1 B₀) (Ψ₁ : Path 1 B₁)
    (hΨ₀ : ∀ t u v, ω (Ψ₀ t u) (Ψ₀ t v) = ω u v) (hΨ₁ : ∀ t u v, ω (Ψ₁ t u) (Ψ₁ t v) = ω u v)
    (h₀ : ∀ t : I, Ψ₀ t = dysonSeriesLeft (p δ₀) t)
    (h₁ : ∀ t : I, Ψ₁ t = dysonSeriesLeft (p δ₁) t) :
    ∃ (R : Path B₀ B₁) (hR : ∀ s u v, ω (R s u) (R s v) = ω u v),
      (∀ s : I, R s = dysonSeriesLeft (p (δ₀ + s * (δ₁ - δ₀))) 1) ∧
        ω.conleyZehnderIndex Ψ₁ hΨ₁ - ω.conleyZehnderIndex Ψ₀ hΨ₀ = ω.conleyZehnderIndex R hR := by
  have hmem (s : I) : δ₀ + s * (δ₁ - δ₀) ∈ Icc δ₀ δ₁ :=
    ⟨by nlinarith [unitInterval.nonneg s], by nlinarith [unitInterval.le_one s]⟩
  -- The square of propagators along the segment of parameters from `δ₀` to `δ₁`.
  let G : C(I × I, V →L[ℝ] V) :=
    ⟨fun q ↦ dysonSeriesLeft (p (δ₀ + q.1 * (δ₁ - δ₀))) q.2,
      (continuous_parametric_dysonSeriesLeft hp).comp
        ((continuous_const.add ((continuous_subtypeVal.comp continuous_fst).mul
          continuous_const)).prodMk (continuous_subtypeVal.comp continuous_snd))⟩
  have hG (q : I × I) (u v : V) : ω (G q u) (G q v) = ω u v := by
    have hB (u w : V) : ω.toBilinForm.toContinuousBilinearMap u w = ω u w :=
      LinearMap.toContinuousBilinearMap_apply _ _ _
    simp only [G, ContinuousMap.coe_mk]
    simpa only [hB] using apply_dysonSeriesLeft_apply_dysonSeriesLeft
      (M := p (δ₀ + q.1 * (δ₁ - δ₀))) (hp.comp (continuous_const.prodMk continuous_id))
      ω.toBilinForm.toContinuousBilinearMap
      (by simpa only [hB] using hskew _ (hmem q.1)) q.2 u v
  -- Its edge at time `1`, the path of return maps.
  let R : Path B₀ B₁ :=
    { toFun := fun s ↦ G (s, 1)
      continuous_toFun := G.continuous.comp (continuous_id.prodMk continuous_const)
      source' := by simpa [G] using (h₀ 1).symm
      target' := by simpa [G] using (h₁ 1).symm }
  refine ⟨R, fun s ↦ hG (s, 1), fun s ↦ rfl, ?_⟩
  rw [ω.conleyZehnderIndex_eq_add_of_forall_eq_one Ψ₀ Ψ₁ R G hG (fun t ↦ by simp [G, h₀])
      (fun t ↦ by simp [G, h₁]) (fun s ↦ rfl) fun s ↦ dysonSeriesLeft_zero _,
    add_sub_cancel_left]

/-- **The weight-crossing law for the Conley–Zehnder index.** For continuous families `S` and `J`,
with `S r` infinitesimally symplectic and `J r` compatible with `ω`, let `Ψ_δ` be the propagator of
`ζ' = (S r - δ J_r) ζ`, the field of the weighted asymptotic operator `A - δ`, and let `Ψ₀`, `Ψ₁` be
the paths `Ψ_{δ₀}`, `Ψ_{δ₁}` on `[0, 1]` for weights `δ₀ < δ₁`. Then
`CZ(Ψ₁) - CZ(Ψ₀) = -((k δ₀ + k δ₁) / 2 + ∑ᶠ δ ∈ (δ₀, δ₁), k δ)`, where `k δ` is the dimension of
the space of fixed vectors of the return map `Ψ_δ(1)`. -/
theorem conleyZehnderIndex_sub_conleyZehnderIndex_eq_neg_finrank (hSc : Continuous S)
    (hJc : Continuous J) (hJ : ∀ r, ω.Compatible (J r))
    (hskew : ∀ r u w, ω (S r u) w + ω u (S r w) = 0) {δ₀ δ₁ : ℝ} (hδ : δ₀ < δ₁)
    {B₀ B₁ : V →L[ℝ] V} (Ψ₀ : Path 1 B₀) (Ψ₁ : Path 1 B₁)
    (hΨ₀ : ∀ t u v, ω (Ψ₀ t u) (Ψ₀ t v) = ω u v) (hΨ₁ : ∀ t u v, ω (Ψ₁ t u) (Ψ₁ t v) = ω u v)
    (h₀ : ∀ t : I, Ψ₀ t = dysonSeriesLeft
      (fun r ↦ S r - δ₀ • LinearMap.toContinuousLinearMap (J r).toLinearMap) t)
    (h₁ : ∀ t : I, Ψ₁ t = dysonSeriesLeft
      (fun r ↦ S r - δ₁ • LinearMap.toContinuousLinearMap (J r).toLinearMap) t) :
    ω.conleyZehnderIndex Ψ₁ hΨ₁ - ω.conleyZehnderIndex Ψ₀ hΨ₀ =
      -((finrank ℝ (End.eigenspace ((dysonSeriesLeft
            (fun r ↦ S r - δ₀ • LinearMap.toContinuousLinearMap (J r).toLinearMap) 1 :
              V →L[ℝ] V) : V →ₗ[ℝ] V) 1) +
          finrank ℝ (End.eigenspace ((dysonSeriesLeft
            (fun r ↦ S r - δ₁ • LinearMap.toContinuousLinearMap (J r).toLinearMap) 1 :
              V →L[ℝ] V) : V →ₗ[ℝ] V) 1) : ℕ) / 2 +
        (((∑ᶠ δ ∈ Ioo δ₀ δ₁, (finrank ℝ (End.eigenspace ((dysonSeriesLeft
            (fun r ↦ S r - δ • LinearMap.toContinuousLinearMap (J r).toLinearMap) 1 :
              V →L[ℝ] V) : V →ₗ[ℝ] V) 1) : ℤ)) : ℤ) : ℝ)) := by
  set Jc : ℝ → V →L[ℝ] V := fun r ↦ LinearMap.toContinuousLinearMap (J r).toLinearMap
  have hJc' : Continuous Jc := AlmostComplexStructure.continuous_iff.1 hJc
  obtain ⟨R, hR, hRf, h⟩ := exists_conleyZehnderIndex_sub_conleyZehnderIndex_eq
    (p := fun ε r ↦ S r - ε • Jc r)
    ((hSc.comp continuous_snd).sub (continuous_fst.smul (hJc'.comp continuous_snd))) hδ.le
    (fun ε _ r ↦ sub_smul_apply_add_apply_eq_zero (hJ r).invariant (hskew r) ε) Ψ₀ Ψ₁ hΨ₀ hΨ₁
    h₀ h₁
  rw [h]
  exact conleyZehnderIndex_eq_neg_finrank_of_eq_dysonSeriesLeft_sub_smul hSc hJc hJ hskew hδ R hR
    hRf

end TauCeti.Floer
