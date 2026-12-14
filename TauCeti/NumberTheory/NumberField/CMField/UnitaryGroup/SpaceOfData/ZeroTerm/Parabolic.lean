/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.ParabolicAction
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Adapted.Slice
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdaptedPoint.WeilData

/-!
# The zero term under the parabolic subgroup of a splitting

Let `D` be an isotropic splitting of a framed hermitian space `V` over `V₀` along `p`, `θ` a
bounded form on `𝒮(V)` invariant under the rational vectors of `V`, `θ₀` a theta functional of
`V₀` for a right-invariant probability measure on the core quotient, and `μ` a right-invariant
probability measure on `𝔸^p / E^p`, with `E` containing primitive fourth and seventh roots of
unity. Every family of maps `𝒮(V) → 𝒮(V₀)` with the mixed law is a multiple of the slices, when
`θ ≠ 0`. Hence an element `g` of `G(s)` that preserves the span of the adelic frame `k` and acts
on the core modulo `k` by `g₀` transforms the zero term by a scalar,
`ev_D(ω(g) f) = c · ω₀(g₀) ev_D(f)`. For the unipotent elements `n(c, b)` the scalar is `1`: they
are commutators of the Levi element `m(2, 1)` with unipotent elements, and the scalars of a
commutator cancel. In particular, for `Z` skew-hermitian, `(ω(n(0, j Z)) f)[ξ] = β_1(ξ, Z ξ) f[ξ]`.

## Main results

* `TauCeti.IsotropicSplitting.IsMixedLaw.exists_eq_smul_slice`: a family with the mixed law is a
  multiple of the slices, for `θ ≠ 0`.
* `TauCeti.IsotropicSplitting.exists_zeroTerm_dataWeilRep_eq_smul`: an element preserving the
  span of `k` and acting by `g₀` on the core modulo `k` transforms the zero term by a multiple of
  `ω₀(g₀)`.
* `TauCeti.IsotropicSplitting.exists_zeroTerm_dataWeilRep_adelicLevi_eq_smul`,
  `TauCeti.IsotropicSplitting.exists_zeroTerm_dataWeilRep_adelicUnipotent_eq_smul`: the Levi
  element `m(a, g₀)` transforms the zero term by a multiple of `ω₀(g₀)`, and `n(c, b)` by a
  scalar.
* `TauCeti.IsotropicSplitting.zeroTerm_dataWeilRep_commutatorElement`: a commutator of elements
  transforming the zero term by scalars fixes it.
* `TauCeti.IsotropicSplitting.zeroTerm_dataWeilRep_adelicUnipotent`: the adelic unipotent
  elements fix the zero term.
* `TauCeti.IsotropicSplitting.slice_dataWeilRep_adelicUnipotent_zero`: the unipotent formula
  `(ω(n(0, j Z)) f)[ξ] = β_1(ξ, Z ξ) f[ξ]` for `Z` skew-hermitian.

## References

Ported from `New.Space.Splitting.exists_zeroTerm_omega_eq_smul`,
`New.Space.Splitting.zeroTerm_omega` and `New.Space.Splitting.slice_omega_radicalElement_zero` in
`src/Lib/Weil/MixedModel/ThetaInvariance.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). The source reads the unipotent scalar off at
an adapted point; here it is `1` because the unipotent elements are commutators.
-/

public section
noncomputable section

open Matrix NumberField MeasureTheory
open scoped NumberField.AdeleRing commutatorElement

namespace TauCeti

open ReproducingModel WeilData

namespace IsotropicSplitting

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n₀ p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p]
  {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
  (D : IsotropicSplitting V.gram V₀.gram p) {Φ : CMType E} (W : WeilData Φ)

variable (μ : Measure (((p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E p).rationalVectors.range))
  [IsProbabilityMeasure μ] [μ.IsAddRightInvariant]
  {θ : W.spaceOfData s →L[ℂ] ℂ} {θ₀ : W.spaceOfData s₀ →L[ℂ] ℂ}
  (hθ : IsLatticeInvariant V.rationalVectors θ)
  {ν₀ : Measure (((n₀ → InfiniteAdeleRing E) × (n₀ → 𝔸ᶠ[E])) ⧸ V₀.rationalVectors.range)}
  [IsProbabilityMeasure ν₀] [ν₀.IsAddRightInvariant] {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7)
  (hθ₀ : IsThetaFunctional V₀.rationalVectors ν₀ θ₀)

include hθ h₄ h₇ hθ₀ in
/-- **The mixed law determines the slices up to a scalar**: for `θ ≠ 0`, every family of bounded
maps `T_ξ : 𝒮(V) → 𝒮(V₀)` with the mixed law is `c` times the slices.
Here `θ` is invariant under the rational vectors of `V`, `θ₀` is a theta functional of
`V₀` for a right-invariant probability measure on the core quotient, `μ` is a right-invariant
probability measure on `𝔸^p / E^p` and `E` contains primitive fourth and seventh roots of unity. -/
theorem IsMixedLaw.exists_eq_smul_slice (h_ne : θ ≠ 0)
    {T : ((p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) → W.spaceOfData s →L[ℂ] W.spaceOfData s₀}
    (hT : D.IsMixedLaw W T) : ∃ c : ℂ, T = c • D.slice W μ θ θ₀ := by
  obtain ⟨_, _, _, _, g, hg, -⟩ := D.exists_isAdapted_of_isPrimitiveRoot W h₄ h₇ 1
  obtain ⟨c', hc'0, hc'⟩ :=
    IsAdapted.exists_ne_zero_slice_dataWeilRep_dataVacuum D W μ hθ h₄ h₇ hθ₀ hg h_ne
  obtain ⟨c, hc⟩ := hg.exists_apply_dataWeilRep_dataVacuum_of_isMixedLaw W h₄ h₇ hT
  have hS := D.isMixedLaw_slice W μ hθ hθ₀
  refine ⟨c / c', funext fun ξ ↦ ContinuousLinearMap.ext fun f ↦ ?_⟩
  -- Both families are determined by their values at `0` on the translates of `ω(g) vac`.
  have h0 : T 0 = (c / c') • D.slice W μ θ θ₀ 0 := by
    refine W.hom_ext_dataWeilRep h₄ h₇ g fun y ↦ ?_
    obtain ⟨a, w, b, hy⟩ : ∃ a w b, D.lVec a + D.coreVec w + D.kVec b = g • y :=
      ⟨_, _, _, D.lVec_lCoordVec_add_coreVec_ιCoordVec_add_kVec_kCoordVec _⟩
    rw [_root_.smul_apply, dataWeilRep_dataHeisenbergRep, ← hy,
      (isMixedLaw_iff D W).1 hT, (isMixedLaw_iff D W).1 hS, hc, hc']
    simp only [map_smul, smul_smul]
    congr 1
    field_simp
  rw [Pi.smul_apply, _root_.smul_apply,
    ← hT.apply_zero_dataHeisenbergRep_lVec, ← hS.apply_zero_dataHeisenbergRep_lVec, h0,
    _root_.smul_apply]

include hθ h₄ h₇ hθ₀ in
/-- **Schur's lemma for the zero term**: if `g ∈ G(s)` maps every vector `x⁻¹ k b` of the frame
`k` to a vector of `k`, and every core vector `x⁻¹ ι x₀ w` to `x⁻¹ ι x₀ (g₀ w)` plus a vector of
`k`, then `ev_D(ω(g) f) = c · ω₀(g₀) ev_D(f)` for some `c` and all `f`.
Here `θ` is invariant under the rational vectors of `V`, `θ₀` is a theta functional of
`V₀` for a right-invariant probability measure on the core quotient, `μ` is a right-invariant
probability measure on `𝔸^p / E^p` and `E` contains primitive fourth and seventh roots of unity. -/
theorem exists_zeroTerm_dataWeilRep_eq_smul {g : adelicUnitaryGroup E s}
    {g₀ : adelicUnitaryGroup E s₀} (hk : ∀ b, ∃ b', g • D.kVec b = D.kVec b')
    (hcore : ∀ w, ∃ b, g • D.coreVec w = D.coreVec (g₀ • w) + D.kVec b) :
    ∃ c : ℂ, ∀ f, D.zeroTerm W μ θ θ₀ (W.dataWeilRep s h₄ h₇ g f) =
      c • W.dataWeilRep s₀ h₄ h₇ g₀ (D.zeroTerm W μ θ θ₀ f) := by
  by_cases h_ne : θ = 0
  · exact ⟨0, fun f ↦ by simp [h_ne, D.zeroTerm_zero W μ hθ₀]⟩
  set ev := D.zeroTerm W μ θ θ₀
  set ω₀ := W.dataWeilRep s₀ h₄ h₇
  set L := ω₀ g₀⁻¹ ∘L ev ∘L W.dataWeilRep s h₄ h₇ g
  -- `L = ω₀(g₀⁻¹) ∘ ev ∘ ω(g)` is invariant along `k` and equivariant along the core.
  have hLk (b f) : L (W.dataHeisenbergRep s (D.kVec b) f) = L f := by
    obtain ⟨b', hb'⟩ := hk b
    simp only [L, ContinuousLinearMap.comp_apply, dataWeilRep_dataHeisenbergRep, hb',
      ev, D.zeroTerm_dataHeisenbergRep_kVec W μ hθ hθ₀]
  have hLcore (w f) : L (W.dataHeisenbergRep s (D.coreVec w) f) =
      W.dataHeisenbergRep s₀ w (L f) := by
    obtain ⟨b, hb⟩ := hcore w
    simp only [L, ContinuousLinearMap.comp_apply, dataWeilRep_dataHeisenbergRep, hb,
      dataHeisenbergRep_coreVec_add_kVec, ev, D.zeroTerm_dataHeisenbergRep_kVec W μ hθ hθ₀,
      D.zeroTerm_dataHeisenbergRep_coreVec W μ hθ₀, ω₀, dataWeilRep_dataHeisenbergRep,
      inv_smul_smul]
  obtain ⟨c, hc⟩ := IsMixedLaw.exists_eq_smul_slice D W μ hθ h₄ h₇ hθ₀ h_ne
    (isMixedLaw_comp_dataHeisenbergRep_lVec hLk hLcore)
  refine ⟨c, fun f ↦ ?_⟩
  have hf := DFunLike.congr_fun (congrFun hc 0) f
  simp only [map_zero, HeisenbergDatum.Representation.zero_apply, ContinuousLinearMap.comp_apply,
    Pi.smul_apply, _root_.smul_apply, slice_zero, L] at hf
  rw [← W.dataWeilRep_dataWeilRep_inv h₄ h₇ g₀ (ev _), hf, map_smul]

include hθ h₄ h₇ hθ₀ in
/-- The adelic Levi element `m(a, g₀)` transforms the zero term by a multiple of `ω₀(g₀)`:
`ev_D(ω(m(a, g₀)) f) = c · ω₀(g₀) ev_D(f)` for some `c` and all `f`.
Here `θ` is invariant under the rational vectors of `V`, `θ₀` is a theta functional of
`V₀` for a right-invariant probability measure on the core quotient, `μ` is a right-invariant
probability measure on `𝔸^p / E^p` and `E` contains primitive fourth and seventh roots of unity. -/
theorem exists_zeroTerm_dataWeilRep_adelicLevi_eq_smul
    (x : (GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) × adelicUnitaryGroup E s₀) :
    ∃ c : ℂ, ∀ f, D.zeroTerm W μ θ θ₀ (W.dataWeilRep s h₄ h₇ (D.adelicLevi x) f) =
      c • W.dataWeilRep s₀ h₄ h₇ x.2 (D.zeroTerm W μ θ θ₀ f) :=
  D.exists_zeroTerm_dataWeilRep_eq_smul W μ hθ h₄ h₇ hθ₀
    (fun v ↦ ⟨_, D.adelicLevi_smul_kVec x v⟩)
    (fun w ↦ ⟨0, by rw [D.adelicLevi_smul_coreVec, map_zero, add_zero]⟩)

variable {j : Eˣ} (hj : star (j : E) = -j)

include hθ h₄ h₇ hθ₀ in
/-- The adelic unipotent element `n(c, b)` transforms the zero term by a scalar:
`ev_D(ω(n(c, b)) f) = z · ev_D(f)` for some `z` and all `f`.
Here `θ` is invariant under the rational vectors of `V`, `θ₀` is a theta functional of
`V₀` for a right-invariant probability measure on the core quotient, `μ` is a right-invariant
probability measure on `𝔸^p / E^p` and `E` contains primitive fourth and seventh roots of unity. -/
theorem exists_zeroTerm_dataWeilRep_adelicUnipotent_eq_smul
    (c : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E])
    (b : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) :
    ∃ z : ℂ, ∀ f, D.zeroTerm W μ θ θ₀ (W.dataWeilRep s h₄ h₇ (D.adelicUnipotent hj c b) f) =
      z • D.zeroTerm W μ θ θ₀ f := by
  obtain ⟨z, hz⟩ := D.exists_zeroTerm_dataWeilRep_eq_smul W μ hθ h₄ h₇ hθ₀ (g₀ := 1)
    (fun v ↦ ⟨v, D.adelicUnipotent_smul_kVec hj c b v⟩)
    (fun w ↦ ⟨_, by rw [one_smul, D.adelicUnipotent_smul_coreVec hj]⟩)
  exact ⟨z, fun f ↦ by rw [hz, map_one, one_apply_eq_self]⟩

omit [IsProbabilityMeasure μ] [μ.IsAddRightInvariant] in
/-- If `g`, `g⁻¹` and `h` transform the zero term by scalars, `ev_D ∘ ω(g) = z_g · ev_D` and
likewise for `g⁻¹` and `h`, then the commutator `⁅g, h⁆` fixes it: `ev_D(ω(⁅g, h⁆) f) = ev_D(f)`.
This holds for any `θ`, `θ₀` and `μ`, with `E` containing primitive fourth and seventh roots of
unity. -/
theorem zeroTerm_dataWeilRep_commutatorElement {g h : adelicUnitaryGroup E s} {zg zg' zh : ℂ}
    (hg : ∀ f, D.zeroTerm W μ θ θ₀ (W.dataWeilRep s h₄ h₇ g f) = zg • D.zeroTerm W μ θ θ₀ f)
    (hg' : ∀ f, D.zeroTerm W μ θ θ₀ (W.dataWeilRep s h₄ h₇ g⁻¹ f) = zg' • D.zeroTerm W μ θ θ₀ f)
    (hh : ∀ f, D.zeroTerm W μ θ θ₀ (W.dataWeilRep s h₄ h₇ h f) = zh • D.zeroTerm W μ θ θ₀ f)
    (f : W.spaceOfData s) :
    D.zeroTerm W μ θ θ₀ (W.dataWeilRep s h₄ h₇ ⁅g, h⁆ f) = D.zeroTerm W μ θ θ₀ f := by
  have hgg (f') : (zg * zg') • D.zeroTerm W μ θ θ₀ f' = D.zeroTerm W μ θ θ₀ f' := by
    rw [mul_smul, ← hg', ← hg, dataWeilRep_dataWeilRep_inv]
  have hhh : zh • D.zeroTerm W μ θ θ₀ (W.dataWeilRep s h₄ h₇ h⁻¹ f) = D.zeroTerm W μ θ θ₀ f := by
    rw [← hh, dataWeilRep_dataWeilRep_inv]
  simp only [commutatorElement_def, map_mul, mul_apply_eq_comp, hg, hh, hg', smul_smul]
  rw [show zg * (zh * zg') = zg * zg' * zh by ring, ← smul_smul, hhh, hgg]

include hθ h₄ h₇ hθ₀ in
/-- The commutator `⁅m(2, 1), n(c, b)⁆ = n(2c, 4b) n(-c, -b)` fixes the zero term. -/
private theorem zeroTerm_dataWeilRep_adelicUnipotent_two_mul_neg
    (c : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E])
    (b : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) (f : W.spaceOfData s) :
    D.zeroTerm W μ θ θ₀ (W.dataWeilRep s h₄ h₇ (D.adelicUnipotent hj
      ((2 : InfiniteAdeleRing E) • c.1, (2 : 𝔸ᶠ[E]) • c.2)
      ((4 : InfiniteAdeleRing E) • b.1, (4 : 𝔸ᶠ[E]) • b.2) * D.adelicUnipotent hj (-c) (-b)) f) =
      D.zeroTerm W μ θ θ₀ f := by
  set ev := D.zeroTerm W μ θ θ₀
  set ω := W.dataWeilRep s h₄ h₇
  -- The Levi element `m = m(2, 1)` acts on `ev` by scalars, and so does `m⁻¹`.
  set r : Eˣ := Units.mk0 2 two_ne_zero
  set a : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E] :=
    (GeneralLinearGroup.scalar p (Units.map (algebraMap E (InfiniteAdeleRing E)).toMonoidHom r),
      GeneralLinearGroup.scalar p (Units.map (algebraMap E 𝔸ᶠ[E]).toMonoidHom r))
  have hm (x : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) :
      ∃ z : ℂ, ∀ f, ev (ω (D.adelicLevi (x, 1)) f) = z • ev f := by
    obtain ⟨z, hz⟩ := D.exists_zeroTerm_dataWeilRep_adelicLevi_eq_smul W μ hθ h₄ h₇ hθ₀ (x, 1)
    exact ⟨z, fun f ↦ by rw [hz, map_one, one_apply_eq_self]⟩
  obtain ⟨zm, hzm⟩ := hm a
  obtain ⟨zm', hzm'⟩ := hm a⁻¹
  have hzm'' (f) : ev (ω (D.adelicLevi (a, 1))⁻¹ f) = zm' • ev f := by
    rw [← map_inv, Prod.inv_mk, inv_one, hzm']
  -- `⁅m, n(c, b)⁆` is the unipotent element `n(2c, 4b) n(-c, -b)`.
  have h2 : star (r : E) = 2 := by rw [Units.val_mk0, star_ofNat]
  have h4 : (r : E) * star (r : E) = 4 := by rw [h2, Units.val_mk0]; norm_num
  have hcomm : ⁅D.adelicLevi (a, 1), D.adelicUnipotent hj c b⁆ =
      D.adelicUnipotent hj ((2 : InfiniteAdeleRing E) • c.1, (2 : 𝔸ᶠ[E]) • c.2)
        ((4 : InfiniteAdeleRing E) • b.1, (4 : 𝔸ᶠ[E]) • b.2) * D.adelicUnipotent hj (-c) (-b) := by
    rw [D.commutatorElement_adelicLevi_scalar_adelicUnipotent, h4, h2, map_ofNat, map_ofNat,
      map_ofNat, map_ofNat]
  obtain ⟨z, hz⟩ := D.exists_zeroTerm_dataWeilRep_adelicUnipotent_eq_smul W μ hθ h₄ h₇ hθ₀ hj c b
  rw [← hcomm]
  exact D.zeroTerm_dataWeilRep_commutatorElement W μ h₄ h₇ hzm hzm'' hz f

include hθ h₄ h₇ hθ₀ in
/-- **The unipotent elements fix the zero term**: `ev_D(ω(n(c, b)) f) = ev_D(f)` for all adelic
`c` and `b`.
Here `θ` is invariant under the rational vectors of `V`, `θ₀` is a theta functional of
`V₀` for a right-invariant probability measure on the core quotient, `μ` is a right-invariant
probability measure on `𝔸^p / E^p` and `E` contains primitive fourth and seventh roots of unity. -/
theorem zeroTerm_dataWeilRep_adelicUnipotent
    (c : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E])
    (b : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) (f : W.spaceOfData s) :
    D.zeroTerm W μ θ θ₀ (W.dataWeilRep s h₄ h₇ (D.adelicUnipotent hj c b) f) =
      D.zeroTerm W μ θ θ₀ f := by
  set ev := D.zeroTerm W μ θ θ₀
  set ω := W.dataWeilRep s h₄ h₇
  have hfix := D.zeroTerm_dataWeilRep_adelicUnipotent_two_mul_neg W μ hθ h₄ h₇ hθ₀ hj
  -- `n(c, b) = n(c, 0) n(0, b)`.
  have hsplit (c b) :
      D.adelicUnipotent hj c b = D.adelicUnipotent hj c 0 * D.adelicUnipotent hj 0 b := by
    simp only [D.adelicUnipotent_mul_adelicUnipotent, add_zero, Matrix.mul_zero, smul_zero,
      zero_add, Prod.fst_zero, Prod.snd_zero, Prod.mk.eta]
  -- The centre: `n(0, b) = ⁅m, n(0, b / 3)⁆` fixes `ev`.
  have hcentre (b) (f) : ev (ω (D.adelicUnipotent hj 0 b) f) = ev f := by
    have h3 : ∀ {R : Type} [CommRing R] [Algebra E R] (x : Matrix p p R),
        (4 : R) • (algebraMap E R 3⁻¹ • x) + -(algebraMap E R 3⁻¹ • x) = x := by
      intro R _ _ x
      rw [smul_smul, ← neg_smul, ← add_smul]
      -- the coefficient is the image of `4 · 3⁻¹ - 3⁻¹ = 1` in `R`
      rw [← map_ofNat (algebraMap E R) 4, ← map_mul, ← map_neg, ← map_add,
        show (4 : E) * 3⁻¹ + -3⁻¹ = 1 by norm_num, map_one, one_smul]
    have h : D.adelicUnipotent hj 0 b =
        D.adelicUnipotent hj ((2 : InfiniteAdeleRing E) • (0 : Matrix n₀ p (InfiniteAdeleRing E)),
          (2 : 𝔸ᶠ[E]) • (0 : Matrix n₀ p 𝔸ᶠ[E]))
          ((4 : InfiniteAdeleRing E) • (algebraMap E (InfiniteAdeleRing E) 3⁻¹ • b.1),
            (4 : 𝔸ᶠ[E]) • (algebraMap E 𝔸ᶠ[E] 3⁻¹ • b.2)) *
        D.adelicUnipotent hj (-0)
          (-(algebraMap E (InfiniteAdeleRing E) 3⁻¹ • b.1, algebraMap E 𝔸ᶠ[E] 3⁻¹ • b.2)) := by
      rw [D.adelicUnipotent_mul_adelicUnipotent]
      congr 1
      · ext1 <;> simp
      · ext1 <;> simp only [Prod.fst_neg, Prod.snd_neg, Prod.fst_zero, Prod.snd_zero, smul_zero,
          neg_zero, conjTranspose_zero, Matrix.zero_mul, add_zero, h3]
    rw [h]
    exact hfix 0 (algebraMap E (InfiniteAdeleRing E) 3⁻¹ • b.1, algebraMap E 𝔸ᶠ[E] 3⁻¹ • b.2) f
  -- `⁅m, n(c, 0)⁆ = n(c, 0) n(0, β)` for some `β`.
  have hc0 (c) (f) : ev (ω (D.adelicUnipotent hj c 0) f) = ev f := by
    obtain ⟨β, h⟩ : ∃ β, ∀ f',
        ev (ω (D.adelicUnipotent hj c 0 * D.adelicUnipotent hj 0 β) f') = ev f' := by
      have e : ((2 : InfiniteAdeleRing E) • c.1, (2 : 𝔸ᶠ[E]) • c.2) + -c = c := by
        ext1 <;> simp [two_smul]
      have h := hfix c 0
      rw [D.adelicUnipotent_mul_adelicUnipotent, e, hsplit] at h
      exact ⟨_, h⟩
    calc ev (ω (D.adelicUnipotent hj c 0) f)
        = ev (ω (D.adelicUnipotent hj c 0 * D.adelicUnipotent hj 0 β)
            (ω (D.adelicUnipotent hj 0 β)⁻¹ f)) := by
          rw [map_mul, mul_apply_eq_comp, dataWeilRep_dataWeilRep_inv]
      _ = ev f := by rw [h, D.adelicUnipotent_inv, neg_zero, hcentre]
  rw [hsplit, map_mul, mul_apply_eq_comp, hc0, hcentre]

include hθ h₄ h₇ hθ₀ in
/-- **The unipotent formula**: for a skew-hermitian adelic matrix `Z` (`Z* = -Z` in both
components), `(ω(n(0, j Z)) f)[ξ] = β_1(ξ, Z ξ) · f[ξ]`, where `β_1` is the adelic Heisenberg
datum of the standard signs on `𝔸^p`.
Here `θ` is invariant under the rational vectors of `V`, `θ₀` is a theta functional of
`V₀` for a right-invariant probability measure on the core quotient, `μ` is a right-invariant
probability measure on `𝔸^p / E^p` and `E` contains primitive fourth and seventh roots of unity. -/
theorem slice_dataWeilRep_adelicUnipotent_zero
    {Z : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]} (hZ₁ : Z.1ᴴ = -Z.1)
    (hZ₂ : Z.2ᴴ = -Z.2) (ξ : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) (f : W.spaceOfData s) :
    D.slice W μ θ θ₀ ξ (W.dataWeilRep s h₄ h₇ (D.adelicUnipotent hj 0
        (algebraMap E (InfiniteAdeleRing E) j • Z.1, algebraMap E 𝔸ᶠ[E] j • Z.2)) f) =
      adelicHeisenbergDatum p (W.j / 2) W.half_j_mem_skewAdjoint 1 ξ (Z.adelicMulVec ξ) •
        D.slice W μ θ θ₀ ξ f := by
  set n := D.adelicUnipotent hj 0
    (algebraMap E (InfiniteAdeleRing E) j • Z.1, algebraMap E 𝔸ᶠ[E] j • Z.2)
  set ϱ := W.dataHeisenbergRep s
  set ev := D.zeroTerm W μ θ θ₀
  -- `n⁻¹ • x⁻¹ l ξ = x⁻¹ (l ξ + k (Z ξ))`.
  have hinv : n⁻¹ • D.lVec ξ = D.lVec ξ + D.kVec (Z.adelicMulVec ξ) := by
    -- main's formula for `n(c, j Z')` with `c = 0` and `Z' = -Z`
    have h := D.adelicUnipotent_smul_smul_lVec hj (c := 0) (Z := -Z) (by simp [hZ₁])
      (by simp [hZ₂]) ξ
    have hZξ : (-Z).adelicMulVec ξ = -Z.adelicMulVec ξ := by simp [Matrix.neg_mulVec]
    rw [D.adelicUnipotent_inv, neg_zero, Prod.neg_mk, ← smul_neg, ← smul_neg]
    rw [Prod.fst_neg, Prod.snd_neg] at h
    rw [h, hZξ, map_neg, sub_neg_eq_add]
    simp [Prod.mk_zero_zero]
  have hk : ev (ϱ (D.kVec (Z.adelicMulVec ξ)) (ϱ (D.lVec ξ) f)) = ev (ϱ (D.lVec ξ) f) :=
    D.zeroTerm_dataHeisenbergRep_kVec W μ hθ hθ₀ _ _
  have hω : ϱ (D.lVec ξ) (W.dataWeilRep s h₄ h₇ n f) =
      W.dataWeilRep s h₄ h₇ n (ϱ (n⁻¹ • D.lVec ξ) f) := by
    rw [dataWeilRep_dataHeisenbergRep, smul_inv_smul]
  -- `n` fixes the zero term, so the slice of `ω(n) f` at `ξ` is `ev(ϱ(x⁻¹(l ξ + k (Z ξ))) f)`
  rw [slice_apply, slice_apply, hω, D.zeroTerm_dataWeilRep_adelicUnipotent W μ hθ h₄ h₇ hθ₀ hj,
    hinv, ← hk, HeisenbergDatum.Representation.apply_apply, map_smul, add_comm]
  -- the two phases `β(x⁻¹ k (Z ξ), x⁻¹ l ξ)` and `β_1(ξ, Z ξ)` cancel
  rw [smul_smul, ← D.adelicHeisenbergDatum_lVec_kVec, mul_comm,
    HeisenbergDatum.apply_mul_apply_swap, one_smul]

end IsotropicSplitting

end TauCeti
