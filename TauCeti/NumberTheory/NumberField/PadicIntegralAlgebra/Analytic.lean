/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.PadicIntegralAlgebra.PrincipalCharacterRadius
public import TauCeti.NumberTheory.NumberField.PadicIntegralAlgebra.ProP
public import TauCeti.NumberTheory.NumberField.PadicIntegralAlgebra.Uniform
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.OrbitChar.Analytic
import TauCeti.NumberTheory.Padics.Basic

/-!
# Eventual analyticity of weights along principal units

Let `O_p = ℤ_p ⊗[ℤ] 𝓞 K` be the integral `p`-adic algebra of a number field `K`, and let
`κ : O_pˣ → Rˣ` be a continuous character, a `p`-adic weight. The principal unit group
`H_1 = 1 + p O_p` is pro-`p`, so each `u ∈ H_1` has `p`-adic powers `u ^ z`, `z ∈ ℤ_p`. The
**orbit character** of `κ` at `u` is the continuous additive character

```text
z ↦ κ(u ^ z),   ℤ_p → R
```

(`TauCeti.NumberField.PadicIntegralAlgebra.orbitChar`), the orbit character
`TauCeti.IsProP.orbitChar` of the restriction of `κ` to `H_1`. It is the restriction of `κ` to the
one-parameter subgroup through `u`, and is determined by its value `κ(u)` at `z = 1`.

When `R` is a complete ultrametric normed ring over `ℤ_p`, the orbit character is the Mahler
series `z ↦ ∑ₙ (z choose n) tⁿ = (1 + t) ^ z` with `t = κ(u) - 1`
(`TauCeti.IsProP.orbitChar_eq_addChar_of_value_at_one`). When moreover `R` is a normed
`ℚ_p`-module and `‖κ(u) - 1‖ < r_h = p ^ (-1 / ((p - 1) pʰ))`, Amice's expansion of `(1 + t) ^ z`
shows that the orbit character is analytic on every disc `a + pʰ ℤ_p`: it is the evaluation of a
coefficient vector of norm one in the analytic stage `LA_h(R)`. These facts hold for any pro-`p`
group (`TauCeti.IsProP.eval_addCharExpansion_eq_orbitChar` and its companions), and the results
of the same names below are their specialisations to `H_1`.

This gives two forms of the eventual analyticity of continuous weights along the one-parameter
subgroups `z ↦ u ^ z` of the principal units.

* For any complete ultrametric normed `ℚ_p`-algebra `R`, a continuous weight is analytic along
  every one-parameter subgroup through a principal unit `u` close enough to `1`: for every such
  `u`, hence for every `u ∈ H_s` for some depth `s`, the orbit character is analytic on the whole
  of `ℤ_p`, at every level. The depth depends on `κ`, and is not bounded in terms of any numerical
  invariant fixed in advance.
* If the norm of `R` is moreover power-multiplicative, as on a uniform Banach `ℚ_p`-algebra, the
  principal character radius `T(κ) = sup { ‖κ(u) - 1‖ : u ∈ H_depth }` is less than one, and any
  level `h` with `T(κ) < r_h` serves for all `u ∈ H_depth` at once. Such a level exists because
  `r_h → 1`, and every larger level works as well. In fact a single level serves for all
  `u ∈ H_1`: by compactness the values `‖κ(u) - 1‖`, `u ∈ H_1`, attain a maximum, and it is less
  than one. The level is only an upper bound: nothing is claimed about the least level at which a
  given weight is analytic.

The same holds for `κ` itself on the multi-parameter charts of the principal units. For a finite
family `u : Fin d → H_1`, the ordered product `x ↦ u₁ ^ x₁ ⋯ u_d ^ x_d`
(`TauCeti.IsProP.padicPowProd`) maps `ℤ_pᵈ` into `H_1`, and
`κ(u₁ ^ x₁ ⋯ u_d ^ x_d) = ∏ᵢ κ(uᵢ ^ xᵢ)`. Hence, for commutative `R`, the function
`x ↦ κ(u₁ ^ x₁ ⋯ u_d ^ x_d)` is analytic on the polydiscs of level `h`, with an expansion of norm
one in `LA_h(ℤ_pᵈ, R)`, as soon as every `‖κ(uᵢ) - 1‖ < r_h`. Again this gives two forms.

* For a complete ultrametric normed `ℚ_p`-algebra `R`, there is a depth `s` such that for every
  finite family in `H_s` the function `x ↦ κ(u₁ ^ x₁ ⋯ u_d ^ x_d)` is analytic at every level.
* If `T(κ) < r_h`, the level `h` serves for every finite family in `H_depth`. If the norm of `R`
  is power-multiplicative, a single level serves for every finite family in `H_1`: by
  compactness the values `‖κ(u) - 1‖`, `u ∈ H_1`, attain a maximum, and it is less than one.

For `1 < (p - 1) s`, that is, `s ≥ 1` for odd `p` and `s ≥ 2` for `p = 2`, the group `H_s` is
uniform of dimension `d = [K : ℚ]`
(`TauCeti.NumberField.PadicIntegralAlgebra.isUniform_principalUnits`). For a topological
generating family `u₁, …, u_d` of `H_s`, the ordered product is then a homeomorphism
`ℤ_pᵈ ≃ₜ H_s` (`TauCeti.IsUniform.padicPowProdHomeomorph`), and the statements above become
analyticity of `κ` on the neighbourhood `H_s` of `1` itself: in these coordinates, on each polydisc
`a + pʰ ℤ_pᵈ`, the restriction of `κ` to `H_s` is given by a power series converging on the closed
polydisc of radius `|pʰ|` around `a`. Again there are three forms.

* For a complete ultrametric normed `ℚ_p`-algebra `R`, there is a uniform `H_s` on which `κ` is
  analytic at every level, in the coordinates of every minimal generating family.
* If `T(κ) < r_h`, then `κ` is analytic at level `h` on `H_depth`, which is uniform.
* If the norm of `R` is power-multiplicative, a single level serves for every uniform `H_s`.

## Main definitions

All declarations are in the namespace `TauCeti.NumberField.PadicIntegralAlgebra`.

* `orbitChar κ u`: the orbit character `z ↦ κ(u ^ z)`.

## Main results

* `continuous_orbitChar`: the orbit character is continuous.
* `eval_addCharExpansion_eq_orbitChar`: if `‖κ(u) - 1‖ < r_h`, the orbit character is analytic on
  the discs of level `h`.
* `exists_eval_eq_orbitChar_of_norm_sub_one_lt`: in that case the orbit character is the
  evaluation of a coefficient vector of norm one.
* `eventually_exists_eval_eq_orbitChar`: for `u` close enough to `1`, the orbit character is
  analytic at every level.
* `exists_eval_eq_orbitChar_of_principalCharacterRadius_lt`: if `T(κ) < r_h`, every orbit
  character along `H_depth` is analytic at level `h`.
* `exists_forall_norm_sub_one_lt_amiceRadius`: for a power-multiplicative norm in which
  `‖p‖ < 1`, there is a level `h` with `‖κ(u) - 1‖ < r_h` for every `u ∈ H_1`.
* `exists_forall_le_exists_eval_eq_orbitChar`: for a power-multiplicative norm, all orbit
  characters along `H_1` are analytic at a common level.
* `exists_eval_eq_apply_padicPowProd_of_norm_sub_one_lt`: if every `‖κ(uᵢ) - 1‖ < r_h`, the
  function `x ↦ κ(u₁ ^ x₁ ⋯ u_d ^ x_d)` on `ℤ_pᵈ` is analytic on the polydiscs of level `h`.
* `exists_forall_exists_eval_eq_apply_padicPowProd`: in the ordered coordinates of finite
  families in a deep enough `H_s`, the weight is analytic at every level.
* `exists_eval_eq_apply_padicPowProd_of_principalCharacterRadius_lt`: if `T(κ) < r_h`, the
  weight is analytic at level `h` in the ordered coordinates of all finite families in `H_depth`.
* `exists_forall_le_exists_eval_eq_apply_padicPowProd`: for a power-multiplicative norm, the
  weight is analytic at a common level in the ordered coordinates of all finite families in
  `H_1`.
* `exists_eval_eq_apply_padicPowProdHomeomorph_of_forall_norm_sub_one_lt`: if `‖κ(v) - 1‖ < r_h`
  on a uniform `H_s`, the weight is analytic at level `h` in the coordinates `ℤ_pᵈ ≃ₜ H_s` of every
  minimal generating family.
* `exists_forall_exists_eval_eq_apply_padicPowProdHomeomorph`: there is a uniform `H_s` on which
  the weight is analytic at every level in these coordinates.
* `exists_eval_eq_apply_padicPowProdHomeomorph_of_principalCharacterRadius_lt`: if `T(κ) < r_h`,
  the weight is analytic at level `h` in the coordinates of the uniform group `H_depth`.
* `exists_forall_le_exists_eval_eq_apply_padicPowProdHomeomorph`: for a power-multiplicative norm,
  the weight is analytic at a common level in the coordinates of every uniform `H_s`.

## References

* F. Andreatta, A. Iovita, V. Pilloni, *The adic, cuspidal, Hilbert eigenvarieties*, Res. Math.
  Sci. 3 (2016), §2, Proposition 2.8.
* C. Birkbeck, B. Heuer, C. Williams, *Overconvergent Hilbert modular forms via perfectoid
  modular varieties*, Ann. Inst. Fourier 73 (2023), §6.1.
* Y. Amice, *Interpolation p-adique*, Bull. Soc. Math. France 92 (1964).
-/

public section

open Filter Topology

namespace TauCeti.NumberField.PadicIntegralAlgebra

variable {K : Type*} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]

/-- **The orbit character** of a continuous character `κ : O_pˣ → Rˣ` at a principal unit
`u ∈ H_1`: the additive character `z ↦ κ(u ^ z)` of `ℤ_p`, where `u ^ z` is the `p`-adic power in
the pro-`p` group `H_1`. It is `TauCeti.IsProP.orbitChar` for the restriction of `κ` to `H_1`,
with values in `R`, so the lemmas about the latter apply to it. -/
noncomputable abbrev orbitChar {R : Type*} [Monoid R] [TopologicalSpace R]
    (κ : (PadicIntegralAlgebra K p)ˣ →ₜ* Rˣ) (u : principalUnits K p 1) : AddChar ℤ_[p] R :=
  (isProP_principalUnits K p one_ne_zero).orbitChar
    ((Units.coeHom R).comp ((κ : (PadicIntegralAlgebra K p)ˣ →* Rˣ).comp
      (principalUnits K p 1).subtype)) u

omit [NumberField K] in
/-- The restriction of a continuous weight to `H_s`, with values in `R`, is continuous. -/
private theorem continuous_restrict {R : Type*} [Monoid R] [TopologicalSpace R]
    (κ : (PadicIntegralAlgebra K p)ˣ →ₜ* Rˣ) {s : ℕ} :
    Continuous ((Units.coeHom R).comp ((κ : (PadicIntegralAlgebra K p)ˣ →* Rˣ).comp
      (principalUnits K p s).subtype)) :=
  Units.continuous_val.comp (κ.continuous.comp continuous_subtypeVal)

/-- The orbit character of a continuous weight is continuous. -/
theorem continuous_orbitChar {R : Type*} [Monoid R] [TopologicalSpace R]
    (κ : (PadicIntegralAlgebra K p)ˣ →ₜ* Rˣ) (u : principalUnits K p 1) :
    Continuous (orbitChar κ u) :=
  (isProP_principalUnits K p one_ne_zero).continuous_orbitChar (continuous_restrict κ) u

/-- **A common radius on the principal units.** If the seminorm of `R` is power-multiplicative,
as on a uniform Banach `ℚ_p`-algebra, and `‖p‖ < 1` in `R`, then for every continuous weight `κ`
there is a level `h` with `‖κ(u) - 1‖ < r_h` for every `u ∈ H_1`: on the compact group `H_1` the
values `‖κ(u) - 1‖` attain a maximum, which is less than one, and `r_h → 1`. -/
theorem exists_forall_norm_sub_one_lt_amiceRadius {R : Type*} [SeminormedRing R]
    [IsUltrametricDist R] (hR : IsPowMul (‖·‖ : R → ℝ)) (hpR : ‖(p : R)‖ < 1)
    (κ : (PadicIntegralAlgebra K p)ˣ →ₜ* Rˣ) :
    ∃ h, ∀ u ∈ principalUnits K p 1, ‖((κ u : Rˣ) : R) - 1‖ < amiceRadius p h := by
  -- A power-multiplicative seminorm has `‖1‖ = 0`, and then vanishes, or `‖1‖ = 1`.
  rcases hR.map_one_eq_zero_or_one with h1 | h1
  · refine ⟨0, fun u _ ↦ lt_of_le_of_lt ?_ (amiceRadius_pos 0)⟩
    simpa [h1] using norm_mul_le (((κ u : Rˣ) : R) - 1) 1
  have : NormOneClass R := ⟨h1⟩
  obtain ⟨v, hv, hmax⟩ := exists_isMaxOn_norm_sub_one 1 κ
  obtain ⟨h, hh⟩ := exists_lt_amiceRadius (p := p)
    (norm_sub_one_lt_one_of_mem_principalUnits hR hpR κ hv)
  exact ⟨h, fun u hu ↦ (hmax hu).trans_lt hh⟩

section Analytic

variable {R : Type*} [NormedRing R] [Algebra ℤ_[p] R] [IsBoundedSMul ℤ_[p] R] [Module ℚ_[p] R]
  [IsBoundedSMul ℚ_[p] R] [IsUltrametricDist R] [CompleteSpace R]
  (S : Type*) [Semiring S] [Module S R] [ContinuousConstSMul S R] [SMulCommClass ℤ_[p] S R]

/-- **Analyticity of an orbit character.** If `‖κ(u) - 1‖ < r_h`, the orbit character
`z ↦ κ(u ^ z)` is analytic on the discs `a + pʰ ℤ_p` of level `h`: it is the evaluation of the
expansion in `LA_h(R)` of the character `(1 + t) ^ z`, `t = κ(u) - 1`. -/
theorem eval_addCharExpansion_eq_orbitChar (κ : (PadicIntegralAlgebra K p)ˣ →ₜ* Rˣ)
    (u : principalUnits K p 1) {h : ℕ} (hu : ‖((κ u : Rˣ) : R) - 1‖ < amiceRadius p h) :
    ⇑(AnalyticStage.eval S (AnalyticStage.addCharExpansion p h _ hu)) = orbitChar κ u :=
  (isProP_principalUnits K p one_ne_zero).eval_addCharExpansion_eq_orbitChar S
    (continuous_restrict κ) u hu

variable [NormOneClass R]

/-- If `‖κ(u) - 1‖ < r_h`, the orbit character `z ↦ κ(u ^ z)` is the evaluation of a coefficient
vector of norm one in `LA_h(R)`. -/
theorem exists_eval_eq_orbitChar_of_norm_sub_one_lt (κ : (PadicIntegralAlgebra K p)ˣ →ₜ* Rˣ)
    (u : principalUnits K p 1) {h : ℕ} (hu : ‖((κ u : Rˣ) : R) - 1‖ < amiceRadius p h) :
    ∃ f : AnalyticStage p h R, ‖f‖ = 1 ∧ ⇑(AnalyticStage.eval S f) = orbitChar κ u :=
  (isProP_principalUnits K p one_ne_zero).exists_eval_eq_orbitChar_of_norm_sub_one_lt S
    (continuous_restrict κ) u hu

/-- **Eventual analyticity of the orbit characters of a continuous weight.** For a continuous
character `κ` of `O_pˣ` with values in a complete ultrametric normed `ℚ_p`-algebra `R`, every
principal unit `u` close enough to `1` has an orbit character `z ↦ κ(u ^ z)` analytic on `ℤ_p` at
every level `h`: it is the evaluation of a coefficient vector of norm one in `LA_h(R)`. Since the
`H_s` form a basis of neighbourhoods of `1`, this holds for all `u ∈ H_s` for some depth `s`. This
is analyticity along each one-parameter subgroup `z ↦ u ^ z`, not analyticity of `κ` on a polydisc
chart of `H_s`. -/
theorem eventually_exists_eval_eq_orbitChar (κ : (PadicIntegralAlgebra K p)ˣ →ₜ* Rˣ) :
    ∀ᶠ u in 𝓝 (1 : principalUnits K p 1),
      ∀ h, ∃ f : AnalyticStage p h R, ‖f‖ = 1 ∧ ⇑(AnalyticStage.eval S f) = orbitChar κ u :=
  (isProP_principalUnits K p one_ne_zero).eventually_exists_eval_eq_orbitChar S
    (continuous_restrict κ)

/-- **A common level from the principal character radius.** If the principal character radius
`T(κ)` of a continuous weight `κ` is less than `r_h`, then for every `u ∈ H_depth` the orbit
character `z ↦ κ(u ^ z)` is analytic on the discs of level `h`, with an expansion of norm one. -/
theorem exists_eval_eq_orbitChar_of_principalCharacterRadius_lt
    (κ : (PadicIntegralAlgebra K p)ˣ →ₜ* Rˣ) {h : ℕ}
    (hT : principalCharacterRadius κ < amiceRadius p h) (u : principalUnits K p 1)
    (hu : (u : (PadicIntegralAlgebra K p)ˣ) ∈ principalUnits K p (principalCharacterDepth p)) :
    ∃ f : AnalyticStage p h R, ‖f‖ = 1 ∧ ⇑(AnalyticStage.eval S f) = orbitChar κ u :=
  exists_eval_eq_orbitChar_of_norm_sub_one_lt S κ u
    (lt_of_le_of_lt (norm_sub_one_le_principalCharacterRadius κ hu) hT)

/-- **The orbit characters of a weight on a uniform algebra are analytic at a common level.** If
the norm of `R` is power-multiplicative, as on a uniform Banach `ℚ_p`-algebra, then for every
continuous weight `κ` there is a level `h` such that for every `k ≥ h` and every `u ∈ H_1` the
orbit character `z ↦ κ(u ^ z)` is analytic on the discs of level `k`, with an expansion of norm
one. This needs no deeper principal unit group: the values `‖κ(u) - 1‖`, `u ∈ H_1`, attain a
maximum, which is less than one. -/
theorem exists_forall_le_exists_eval_eq_orbitChar (hR : IsPowMul (‖·‖ : R → ℝ))
    (κ : (PadicIntegralAlgebra K p)ˣ →ₜ* Rˣ) :
    ∃ h, ∀ k, h ≤ k → ∀ u : principalUnits K p 1,
      ∃ f : AnalyticStage p k R, ‖f‖ = 1 ∧ ⇑(AnalyticStage.eval S f) = orbitChar κ u := by
  -- `‖p‖ ≤ ‖p‖_p = p⁻¹ < 1` in the normed `ℤ_p`-algebra `R`.
  obtain ⟨h, hh⟩ := exists_forall_norm_sub_one_lt_amiceRadius hR
    ((norm_natCast_le_norm_natCast_padic p).trans_lt Padic.norm_p_lt_one) κ
  exact ⟨h, fun k hk u ↦ exists_eval_eq_orbitChar_of_norm_sub_one_lt S κ u
    ((hh u u.property).trans_le (strictMono_amiceRadius.monotone hk))⟩

end Analytic

section Chart

variable {R : Type*} [NormedCommRing R] [Algebra ℤ_[p] R] [IsBoundedSMul ℤ_[p] R]
  [Module ℚ_[p] R] [IsBoundedSMul ℚ_[p] R] [IsUltrametricDist R] [CompleteSpace R]
  [NormOneClass R]
  (S : Type*) [Semiring S] [Module S R] [ContinuousConstSMul S R] [SMulCommClass ℤ_[p] S R]

/-- **Analyticity of a weight in ordered coordinates on the principal units.** If a finite family
`u : Fin d → H_1` satisfies `‖κ(uᵢ) - 1‖ < r_h` for every `i`, the function
`x ↦ κ(u₁ ^ x₁ ⋯ u_d ^ x_d)` on `ℤ_pᵈ` is analytic on the polydiscs `a + pʰ ℤ_pᵈ` of level `h`,
with an expansion of norm one in `LA_h(ℤ_pᵈ, R)`. -/
theorem exists_eval_eq_apply_padicPowProd_of_norm_sub_one_lt
    (κ : (PadicIntegralAlgebra K p)ˣ →ₜ* Rˣ) {d : ℕ} (u : Fin d → principalUnits K p 1) {h : ℕ}
    (hu : ∀ i, ‖((κ (u i) : Rˣ) : R) - 1‖ < amiceRadius p h) :
    ∃ f : MvAnalyticStage p (Fin d) h R, ‖f‖ = 1 ∧ ⇑(MvAnalyticStage.eval S f) =
      fun x ↦ ((κ ((isProP_principalUnits K p one_ne_zero).padicPowProd u x) : Rˣ) : R) := by
  obtain ⟨f, hf, he⟩ :=
    (isProP_principalUnits K p one_ne_zero).exists_eval_eq_comp_padicPowProd_of_norm_sub_one_lt S
      (continuous_restrict κ) u hu
  exact ⟨f, hf, he.trans (funext fun x ↦ by simp)⟩

/-- **Eventual analyticity of a weight in ordered coordinates on the principal units.** For a
continuous character `κ` of `O_pˣ` with values in a commutative complete ultrametric normed
`ℚ_p`-algebra `R`, there is a depth `s` such that for every finite family `u : Fin d → H_1` of
elements of `H_s` the function `x ↦ κ(u₁ ^ x₁ ⋯ u_d ^ x_d)` on `ℤ_pᵈ` is analytic at every level
`h`, with an expansion of norm one in `LA_h(ℤ_pᵈ, R)`. The depth depends on `κ`. -/
theorem exists_forall_exists_eval_eq_apply_padicPowProd
    (κ : (PadicIntegralAlgebra K p)ˣ →ₜ* Rˣ) :
    ∃ s, ∀ (d : ℕ) (u : Fin d → principalUnits K p 1),
      (∀ i, (u i : (PadicIntegralAlgebra K p)ˣ) ∈ principalUnits K p s) →
        ∀ h, ∃ f : MvAnalyticStage p (Fin d) h R, ‖f‖ = 1 ∧ ⇑(MvAnalyticStage.eval S f) =
          fun x ↦ ((κ ((isProP_principalUnits K p one_ne_zero).padicPowProd u x) : Rˣ) : R) := by
  obtain ⟨U, hU, hUf⟩ :=
    (isProP_principalUnits K p one_ne_zero).exists_nhds_one_forall_exists_eval_eq_comp_padicPowProd
      S (continuous_restrict κ)
  -- The `H_s` are a basis of neighbourhoods of `1` in `O_pˣ`, hence one of them lies in `U`.
  obtain ⟨V, hV, hVU⟩ := (mem_nhds_subtype _ _ _).mp hU
  obtain ⟨s, -, hs⟩ := (hasBasis_nhds_one_principalUnits K p).mem_iff.mp hV
  refine ⟨s, fun d u hu h ↦ ?_⟩
  obtain ⟨f, hf, he⟩ := hUf d u (fun i ↦ hVU (hs (hu i))) h
  exact ⟨f, hf, he.trans (funext fun x ↦ by simp)⟩

/-- **A common level in ordered coordinates from the principal character radius.** If the
principal character radius `T(κ)` of a continuous weight `κ` is less than `r_h`, then for every
finite family `u : Fin d → H_1` of elements of `H_depth` the function `x ↦ κ(u₁ ^ x₁ ⋯ u_d ^ x_d)`
on `ℤ_pᵈ` is analytic on the polydiscs of level `h`, with an expansion of norm one. -/
theorem exists_eval_eq_apply_padicPowProd_of_principalCharacterRadius_lt
    (κ : (PadicIntegralAlgebra K p)ˣ →ₜ* Rˣ) {h : ℕ}
    (hT : principalCharacterRadius κ < amiceRadius p h) {d : ℕ} (u : Fin d → principalUnits K p 1)
    (hu : ∀ i, (u i : (PadicIntegralAlgebra K p)ˣ) ∈
      principalUnits K p (principalCharacterDepth p)) :
    ∃ f : MvAnalyticStage p (Fin d) h R, ‖f‖ = 1 ∧ ⇑(MvAnalyticStage.eval S f) =
      fun x ↦ ((κ ((isProP_principalUnits K p one_ne_zero).padicPowProd u x) : Rˣ) : R) :=
  exists_eval_eq_apply_padicPowProd_of_norm_sub_one_lt S κ u fun i ↦
    (norm_sub_one_le_principalCharacterRadius κ (hu i)).trans_lt hT

/-- **A weight on a uniform algebra is analytic at a common level in the ordered coordinates of
`H_1`.** If the norm of `R` is power-multiplicative, as on a uniform Banach `ℚ_p`-algebra, then for
every continuous weight `κ` there is a level `h` such that for every `k ≥ h` and every finite
family `u : Fin d → H_1` the function `x ↦ κ(u₁ ^ x₁ ⋯ u_d ^ x_d)` on `ℤ_pᵈ` is analytic on the
polydiscs of level `k`, with an expansion of norm one. This needs no deeper principal unit group:
the values `‖κ(u) - 1‖`, `u ∈ H_1`, attain a maximum, which is less than one. -/
theorem exists_forall_le_exists_eval_eq_apply_padicPowProd (hR : IsPowMul (‖·‖ : R → ℝ))
    (κ : (PadicIntegralAlgebra K p)ˣ →ₜ* Rˣ) :
    ∃ h, ∀ k, h ≤ k → ∀ (d : ℕ) (u : Fin d → principalUnits K p 1),
      ∃ f : MvAnalyticStage p (Fin d) k R, ‖f‖ = 1 ∧ ⇑(MvAnalyticStage.eval S f) =
        fun x ↦ ((κ ((isProP_principalUnits K p one_ne_zero).padicPowProd u x) : Rˣ) : R) := by
  -- `‖p‖ ≤ ‖p‖_p = p⁻¹ < 1` in the normed `ℤ_p`-algebra `R`.
  obtain ⟨h, hh⟩ := exists_forall_norm_sub_one_lt_amiceRadius hR
    ((norm_natCast_le_norm_natCast_padic p).trans_lt Padic.norm_p_lt_one) κ
  exact ⟨h, fun k hk d u ↦ exists_eval_eq_apply_padicPowProd_of_norm_sub_one_lt S κ u
    fun i ↦ (hh _ (u i).property).trans_le (strictMono_amiceRadius.monotone hk)⟩

/-- **Analyticity of a weight on a uniform principal unit group.** Let `1 < (p - 1) s`, so that
`H_s` is uniform of dimension `d = [K : ℚ]`, and let `u₁, …, u_d` topologically generate `H_s`, so
that `x ↦ u₁ ^ x₁ ⋯ u_d ^ x_d` is a homeomorphism `ℤ_pᵈ ≃ₜ H_s`. If `‖κ(v) - 1‖ < r_h` for every
`v ∈ H_s`, then in these coordinates the restriction of `κ` to `H_s` is analytic on the polydiscs
`a + pʰ ℤ_pᵈ` of level `h`, with an expansion of norm one in `LA_h(ℤ_pᵈ, R)`. -/
theorem exists_eval_eq_apply_padicPowProdHomeomorph_of_forall_norm_sub_one_lt
    (κ : (PadicIntegralAlgebra K p)ˣ →ₜ* Rˣ) {s h : ℕ} (hs : 1 < (p - 1) * s)
    (hκ : ∀ v ∈ principalUnits K p s, ‖((κ v : Rˣ) : R) - 1‖ < amiceRadius p h)
    {u : Fin (Module.finrank ℚ K) → principalUnits K p s}
    (hu : (Subgroup.closure (Set.range u)).topologicalClosure = ⊤) :
    ∃ f : MvAnalyticStage p (Fin (Module.finrank ℚ K)) h R, ‖f‖ = 1 ∧
      ⇑(MvAnalyticStage.eval S f) = fun x ↦ ((κ ((isUniform_principalUnits hs)
        |>.padicPowProdHomeomorph hu (topologicalGeneratorRankNat_principalUnits hs).symm x) :
          Rˣ) : R) := by
  obtain ⟨f, hf, he⟩ :=
    (isUniform_principalUnits hs).isProP.exists_eval_eq_comp_padicPowProd_of_norm_sub_one_lt S
      (continuous_restrict κ) u fun i ↦ hκ _ (u i).property
  exact ⟨f, hf, he.trans (funext fun x ↦ by simp)⟩

/-- **Eventual analyticity of a weight on a uniform principal unit group.** For a continuous
character `κ` of `O_pˣ` with values in a commutative complete ultrametric normed `ℚ_p`-algebra
`R`, there is a depth `s` with `1 < (p - 1) s`, so that `H_s` is uniform of dimension
`d = [K : ℚ]`, such that for every topological generating family `u₁, …, u_d` of `H_s` the
restriction of `κ` to `H_s` is analytic at every level `h` in the coordinates
`x ↦ u₁ ^ x₁ ⋯ u_d ^ x_d` of `H_s`, with an expansion of norm one in `LA_h(ℤ_pᵈ, R)`. The depth
depends on `κ`. -/
theorem exists_forall_exists_eval_eq_apply_padicPowProdHomeomorph
    (κ : (PadicIntegralAlgebra K p)ˣ →ₜ* Rˣ) :
    ∃ s, ∃ hs : 1 < (p - 1) * s, ∀ {u : Fin (Module.finrank ℚ K) → principalUnits K p s}
      (hu : (Subgroup.closure (Set.range u)).topologicalClosure = ⊤) (h : ℕ),
      ∃ f : MvAnalyticStage p (Fin (Module.finrank ℚ K)) h R, ‖f‖ = 1 ∧
        ⇑(MvAnalyticStage.eval S f) = fun x ↦ ((κ ((isUniform_principalUnits hs)
          |>.padicPowProdHomeomorph hu (topologicalGeneratorRankNat_principalUnits hs).symm x) :
            Rˣ) : R) := by
  -- Near `1` the values of `κ` are within `r_0 ≤ r_h` of `1`, and the `H_s` are a basis of
  -- neighbourhoods of `1`.
  have hU : ∀ᶠ v in 𝓝 (1 : (PadicIntegralAlgebra K p)ˣ),
      ‖((κ v : Rˣ) : R) - 1‖ < amiceRadius p 0 :=
    IsProP.eventually_norm_sub_one_lt_amiceRadius_zero (p := p)
      (χ := (Units.coeHom R).comp (κ : (PadicIntegralAlgebra K p)ˣ →* Rˣ))
      (Units.continuous_val.comp κ.continuous)
  obtain ⟨t, -, ht⟩ := (hasBasis_nhds_one_principalUnits K p).mem_iff.mp hU
  have hs : 1 < (p - 1) * (t + 2) := by
    have := (Fact.out : p.Prime).two_le
    exact lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_left _ (by omega))
  refine ⟨t + 2, hs, fun hu h ↦
    exists_eval_eq_apply_padicPowProdHomeomorph_of_forall_norm_sub_one_lt S κ hs (fun v hv ↦ ?_) hu⟩
  exact (ht (principalUnits_antitone K p (Nat.le_add_right t 2) hv)).trans_le
    (strictMono_amiceRadius.monotone (Nat.zero_le h))

/-- **Analyticity of a weight on `H_depth` from the principal character radius.** The group
`H_depth` is uniform of dimension `d = [K : ℚ]`. If the principal character radius `T(κ)` of a
continuous weight `κ` is less than `r_h`, then for every topological generating family
`u₁, …, u_d` of `H_depth` the restriction of `κ` to `H_depth` is analytic on the polydiscs of
level `h` in the coordinates `x ↦ u₁ ^ x₁ ⋯ u_d ^ x_d`, with an expansion of norm one. -/
theorem exists_eval_eq_apply_padicPowProdHomeomorph_of_principalCharacterRadius_lt
    (κ : (PadicIntegralAlgebra K p)ˣ →ₜ* Rˣ) {h : ℕ}
    (hT : principalCharacterRadius κ < amiceRadius p h)
    {u : Fin (Module.finrank ℚ K) → principalUnits K p (principalCharacterDepth p)}
    (hu : (Subgroup.closure (Set.range u)).topologicalClosure = ⊤) :
    ∃ f : MvAnalyticStage p (Fin (Module.finrank ℚ K)) h R, ‖f‖ = 1 ∧
      ⇑(MvAnalyticStage.eval S f) = fun x ↦ ((κ ((isUniform_principalUnits
        (one_lt_sub_one_mul_principalCharacterDepth Fact.out)).padicPowProdHomeomorph hu
          (topologicalGeneratorRankNat_principalUnits
            (one_lt_sub_one_mul_principalCharacterDepth Fact.out)).symm x) : Rˣ) : R) :=
  exists_eval_eq_apply_padicPowProdHomeomorph_of_forall_norm_sub_one_lt S κ
    (one_lt_sub_one_mul_principalCharacterDepth Fact.out)
    (fun _ hv ↦ (norm_sub_one_le_principalCharacterRadius κ hv).trans_lt hT) hu

/-- **A weight on a uniform algebra is analytic at a common level on every uniform principal unit
group.** If the norm of `R` is power-multiplicative, as on a uniform Banach `ℚ_p`-algebra, then for
every continuous weight `κ` there is a level `h` such that for every `k ≥ h`, every `s` with
`1 < (p - 1) s` and every topological generating family `u₁, …, u_d` of `H_s`, `d = [K : ℚ]`, the
restriction of `κ` to `H_s` is analytic on the polydiscs of level `k` in the coordinates
`x ↦ u₁ ^ x₁ ⋯ u_d ^ x_d`, with an expansion of norm one. -/
theorem exists_forall_le_exists_eval_eq_apply_padicPowProdHomeomorph
    (hR : IsPowMul (‖·‖ : R → ℝ)) (κ : (PadicIntegralAlgebra K p)ˣ →ₜ* Rˣ) :
    ∃ h, ∀ k, h ≤ k → ∀ {s : ℕ} (hs : 1 < (p - 1) * s)
      {u : Fin (Module.finrank ℚ K) → principalUnits K p s}
      (hu : (Subgroup.closure (Set.range u)).topologicalClosure = ⊤),
      ∃ f : MvAnalyticStage p (Fin (Module.finrank ℚ K)) k R, ‖f‖ = 1 ∧
        ⇑(MvAnalyticStage.eval S f) = fun x ↦ ((κ ((isUniform_principalUnits hs)
          |>.padicPowProdHomeomorph hu (topologicalGeneratorRankNat_principalUnits hs).symm x) :
            Rˣ) : R) := by
  -- `‖p‖ ≤ ‖p‖_p = p⁻¹ < 1` in the normed `ℤ_p`-algebra `R`.
  obtain ⟨h, hh⟩ := exists_forall_norm_sub_one_lt_amiceRadius hR
    ((norm_natCast_le_norm_natCast_padic p).trans_lt Padic.norm_p_lt_one) κ
  refine ⟨h, fun k hk s hs u hu ↦
    exists_eval_eq_apply_padicPowProdHomeomorph_of_forall_norm_sub_one_lt S κ hs (fun v hv ↦ ?_) hu⟩
  have hs1 : 1 ≤ s := Nat.pos_of_ne_zero (by rintro rfl; simp at hs)
  exact (hh v (principalUnits_antitone K p hs1 hv)).trans_le (strictMono_amiceRadius.monotone hk)

end Chart

end TauCeti.NumberField.PadicIntegralAlgebra
