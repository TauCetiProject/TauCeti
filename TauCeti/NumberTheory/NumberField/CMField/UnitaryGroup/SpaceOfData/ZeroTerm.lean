/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.IsotropicMean
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdaptedPoint.CoreVec
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicAction.WeilRep
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.AdelicVectors
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ThetaFunctional
import Mathlib.Algebra.Module.LinearMap.DivisionRing
import TauCeti.NumberTheory.NumberField.CMField.IntegralAdeleNorm

/-!
# Zero terms and slices along an isotropic splitting

Let `D` be an isotropic splitting of a framed hermitian space `V` of signs `s` over a framed
hermitian space `V₀` of signs `s₀`, with isotropic frames `k, l` of rank `p` and core `ι`. Let `θ`
be a bounded form on the space of data `𝒮(V)` invariant under the rational vectors of `V`, and
`θ₀` a theta functional of `V₀`. The **zero term** `ev_D : 𝒮(V) → 𝒮(V₀)` is the bounded map
determined by its theta values `θ₀(ϱ(y) ev_D f) = ∫ θ(ϱ(x⁻¹ ι x₀ y + x⁻¹ k b) f) dμ(b)`, the
integral running over `b ∈ 𝔸^p / E^p`. Its translates `f[x] = ev_D(ϱ(x⁻¹ l x) f)` along the frame
`l` are the **slices** of `f`.

The adelic vectors `x⁻¹ l a`, `x⁻¹ k b` and `x⁻¹ ι x₀ w` of the splitting
(`TauCeti.IsotropicSplitting.lVec`, `TauCeti.IsotropicSplitting.kVec`,
`TauCeti.IsotropicSplitting.coreVec`) and the Heisenberg datum of `V` on them come from
`TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.AdelicVectors`.

## Main definitions

* `TauCeti.IsotropicSplitting.kMean`: the mean `ℓ_D` of `θ` along the frame `k`.
* `TauCeti.IsotropicSplitting.zeroTerm`: the zero term `ev_D`.
* `TauCeti.IsotropicSplitting.slice`: the slices `f ↦ f[x]`.
* `TauCeti.IsotropicSplitting.IsMixedLaw`: the transformation law of a family of slices under the
  Heisenberg operators of `l`, the core and `k`.

## Main results

* `TauCeti.IsotropicSplitting.exists_zeroTerm`,
  `TauCeti.IsotropicSplitting.apply_dataHeisenbergRep_zeroTerm`,
  `TauCeti.IsotropicSplitting.existsUnique_zeroTerm`: the zero term exists, is unique, and has
  the stated theta values.
* `TauCeti.IsotropicSplitting.zeroTerm_dataHeisenbergRep_coreVec`,
  `TauCeti.IsotropicSplitting.zeroTerm_dataHeisenbergRep_kVec`: `ev_D` is equivariant along the
  core and, for a right-invariant `μ`, invariant along `k`.
* `TauCeti.IsotropicSplitting.isMixedLaw_slice`: for a right-invariant `μ`, the slices satisfy
  the mixed law.

## References

Ported from `src/Lib/Weil/MixedModel/ZeroTerm.lean` (the zero term and the slices) and
`IsMixedLaw` in `src/Lib/Weil/MixedModel/IsotropicSplitting.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). The source fixes `θ` to be the theta
functional of `V` and the measure to be the Haar probability measure; here `θ` is any lattice
invariant form and `μ` any finite measure, right-invariant where needed.
-/

public section
noncomputable section

open Matrix MeasureTheory NumberField
open scoped NumberField.AdeleRing

namespace TauCeti

namespace IsotropicSplitting

open ReproducingModel WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n₀ p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p]
  {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
  (D : IsotropicSplitting V.gram V₀.gram p) {Φ : CMType E} (W : WeilData Φ)
  (μ : Measure (((p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E p).rationalVectors.range))
  {θ : W.spaceOfData s →L[ℂ] ℂ} {θ₀ : W.spaceOfData s₀ →L[ℂ] ℂ}

/-! ### The mean along the frame `k` -/

/-- A form invariant under the rational vectors of `V` is invariant under the rational vectors
`x⁻¹ k γ`, `γ ∈ E^p`, of the frame `k`. -/
theorem apply_dataHeisenbergRep_kVec_of_mem
    (hθ : IsLatticeInvariant V.rationalVectors θ) :
    ∀ γ ∈ (FramedHermitianSpace.standard E p).rationalVectors.range, ∀ f,
      θ (W.dataHeisenbergRep s (D.kVec γ) f) = θ f := by
  rintro _ ⟨γ, rfl⟩ f
  rw [kVec_rationalVectors]
  exact hθ.apply_dataHeisenbergRep _ f

/-! ### The zero term -/

variable (θ θ₀) in
open scoped Classical in
/-- The **zero term** `ev_D : 𝒮(V) → 𝒮(V₀)` of a splitting `D`, for forms `θ` on `𝒮(V)` and `θ₀`
on `𝒮(V₀)` and a measure `μ` on `𝔸^p / E^p`: the bounded map whose theta values
`θ₀(ϱ(y) ev_D f)` are the means `∫ θ(ϱ(x⁻¹ ι x₀ y + x⁻¹ k b) f) dμ(b)` of the theta values of `f`
along the frame `k`. It is a map with these theta values if one exists, and `0` otherwise. Such a
map exists and is unique for `E` containing primitive fourth and seventh roots of unity, `θ`
invariant under the rational vectors of `V`, `θ₀` a theta functional of `V₀` and `μ` finite
(`TauCeti.IsotropicSplitting.existsUnique_zeroTerm`). -/
def zeroTerm : W.spaceOfData s →L[ℂ] W.spaceOfData s₀ :=
  if h : ∃ L : W.spaceOfData s →L[ℂ] W.spaceOfData s₀, ∀ f y,
      θ₀ (W.dataHeisenbergRep s₀ y (L f)) =
        ∫ q, θ (W.dataHeisenbergRep s (D.coreVec y + D.kVec (Quotient.out q)) f) ∂μ then
    h.choose
  else 0

/-! ### Slices and the mixed law -/

variable (θ θ₀) in
/-- The **slice** `f ↦ f[x] = ev_D(ϱ(x⁻¹ l x) f)` at `x ∈ 𝔸^p`, a bounded map `𝒮(V) → 𝒮(V₀)`. -/
def slice (x : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) :
    W.spaceOfData s →L[ℂ] W.spaceOfData s₀ :=
  D.zeroTerm W μ θ θ₀ ∘L W.dataHeisenbergRep s (D.lVec x)

/-- The slice at `x` is the zero term of the translate by `x⁻¹ l x`. -/
theorem slice_apply (x : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) (f : W.spaceOfData s) :
    D.slice W μ θ θ₀ x f = D.zeroTerm W μ θ θ₀ (W.dataHeisenbergRep s (D.lVec x) f) :=
  (rfl)

/-- The slice at `0` is the zero term. -/
@[simp]
theorem slice_zero : D.slice W μ θ θ₀ 0 = D.zeroTerm W μ θ θ₀ := by
  ext1 f
  rw [slice_apply, map_zero, HeisenbergDatum.Representation.zero_apply]

/-- A family `T_x : 𝒮(V) → 𝒮(V₀)`, `x ∈ 𝔸^p`, of bounded maps has the **mixed law** of the
splitting `D` if `T_x(ϱ(x⁻¹(l a + ι x₀ w + k b)) f) = ψ(½ j · b*(2x + a)) · ϱ(w) T_{x+a} f` for
all `a, b ∈ 𝔸^p`, adelic vectors `w` of `V₀` and `f`. The phase is the datum
`β_1(2x + a, b)` of the standard signs on `𝔸^p`, written with `2x + a = x + (x + a)`. -/
def IsMixedLaw (T : ((p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) →
    W.spaceOfData s →L[ℂ] W.spaceOfData s₀) : Prop :=
  ∀ x a w b f, T x (W.dataHeisenbergRep s (D.lVec a + D.coreVec w + D.kVec b) f) =
    adelicHeisenbergDatum p (W.j / 2) W.half_j_mem_skewAdjoint 1 (x + (x + a)) b •
      W.dataHeisenbergRep s₀ w (T (x + a) f)

/-- A family `T_x` has the mixed law of `D` iff
`T_x(ϱ(x⁻¹(l a + ι x₀ w + k b)) f) = β_1(x + (x + a), b) · ϱ(w) T_{x+a} f` for all
`x, a, w, b` and `f`. -/
theorem isMixedLaw_iff {T : ((p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) →
    W.spaceOfData s →L[ℂ] W.spaceOfData s₀} :
    D.IsMixedLaw W T ↔ ∀ x a w b f,
      T x (W.dataHeisenbergRep s (D.lVec a + D.coreVec w + D.kVec b) f) =
        adelicHeisenbergDatum p (W.j / 2) W.half_j_mem_skewAdjoint 1 (x + (x + a)) b •
          W.dataHeisenbergRep s₀ w (T (x + a) f) :=
  Iff.rfl

variable [IsFiniteMeasure μ]

/-- The **mean along the frame `k`** of a form `θ` invariant under the rational vectors of `V`:
the bounded form `ℓ_D(f) = ∫ θ(ϱ(x⁻¹ k b) f) dμ(b)` over `b ∈ 𝔸^p / E^p`, the integrand being
evaluated at a representative `b` of each class. -/
def kMean (hθ : IsLatticeInvariant V.rationalVectors θ) : W.spaceOfData s →L[ℂ] ℂ :=
  (W.dataHeisenbergRep s).isotropicMean μ (D.adelicHeisenbergDatum_kVec_kVec _ _)
    (D.apply_dataHeisenbergRep_kVec_of_mem W hθ)

variable (hθ : IsLatticeInvariant V.rationalVectors θ)

/-- The mean along the frame `k` is `ℓ_D(f) = ∫ θ(ϱ(x⁻¹ k b) f) dμ(b)`. -/
theorem kMean_apply (f : W.spaceOfData s) :
    D.kMean W μ hθ f = ∫ q, θ (W.dataHeisenbergRep s (D.kVec (Quotient.out q)) f) ∂μ :=
  HeisenbergDatum.Representation.isotropicMean_apply _ _ _ _ f

/-- The mean of the theta values of `f` along the frame `k`, read at `x⁻¹ ι x₀ y`, is the mean
along `k` of `ϱ(x⁻¹ ι x₀ y) f`. -/
theorem integral_apply_dataHeisenbergRep_coreVec_add_kVec (f : W.spaceOfData s)
    (y : (n₀ → InfiniteAdeleRing E) × (n₀ → 𝔸ᶠ[E])) :
    ∫ q, θ (W.dataHeisenbergRep s (D.coreVec y + D.kVec (Quotient.out q)) f) ∂μ =
      D.kMean W μ hθ (W.dataHeisenbergRep s (D.coreVec y) f) := by
  rw [kMean_apply]
  refine integral_congr_ae (.of_forall fun q ↦ ?_)
  simp only [HeisenbergDatum.Representation.apply_apply, adelicHeisenbergDatum_kVec_coreVec,
    one_smul, add_comm]

/-- The mean along the frame `k` is invariant under the rational vectors of the core:
`ℓ_D(ϱ(x⁻¹ ι γ) f) = ℓ_D(f)` for `γ ∈ E^{n₀}`. -/
theorem kMean_dataHeisenbergRep_coreVec_rationalVectors (γ : n₀ → E) (f : W.spaceOfData s) :
    D.kMean W μ hθ (W.dataHeisenbergRep s (D.coreVec (V₀.rationalVectors γ)) f) =
      D.kMean W μ hθ f := by
  rw [kMean_apply, kMean_apply]
  refine integral_congr_ae (.of_forall fun q ↦ ?_)
  dsimp only
  rw [HeisenbergDatum.Representation.apply_apply_comm, adelicHeisenbergDatum_kVec_coreVec,
    one_pow, one_smul, coreVec_rationalVectors]
  exact hθ.apply_dataHeisenbergRep _ _

/-- For a right-invariant measure, the mean along the frame `k` is invariant along `k`:
`ℓ_D(ϱ(x⁻¹ k b) f) = ℓ_D(f)`. -/
theorem kMean_dataHeisenbergRep_kVec
    [MeasurableAdd (((p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) ⧸
      (FramedHermitianSpace.standard E p).rationalVectors.range)] [μ.IsAddRightInvariant]
    (b : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) (f : W.spaceOfData s) :
    D.kMean W μ hθ (W.dataHeisenbergRep s (D.kVec b) f) = D.kMean W μ hθ f :=
  HeisenbergDatum.Representation.isotropicMean_apply_map _ _ _ _ b f

/-! ### Uniqueness and existence of the zero term -/

variable {ν₀ : Measure (((n₀ → InfiniteAdeleRing E) × (n₀ → 𝔸ᶠ[E])) ⧸ V₀.rationalVectors.range)}
  [MeasurableAdd (((n₀ → InfiniteAdeleRing E) × (n₀ → 𝔸ᶠ[E])) ⧸ V₀.rationalVectors.range)]
  [ν₀.IsAddRightInvariant] {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  (hθ₀ : IsThetaFunctional V₀.rationalVectors ν₀ θ₀)

omit [IsFiniteMeasure μ] in
include hθ₀ in
/-- **The zero term is unique**: a bounded map whose theta values `θ₀(ϱ(y) L f)` are the means
`∫ θ(ϱ(x⁻¹ ι x₀ y + x⁻¹ k b) f) dμ(b)` is the zero term. -/
theorem eq_zeroTerm [IsFiniteMeasure ν₀] {L : W.spaceOfData s →L[ℂ] W.spaceOfData s₀}
    (hL : ∀ f y, θ₀ (W.dataHeisenbergRep s₀ y (L f)) =
      ∫ q, θ (W.dataHeisenbergRep s (D.coreVec y + D.kVec (Quotient.out q)) f) ∂μ) :
    L = D.zeroTerm W μ θ θ₀ := by
  have h : ∃ L : W.spaceOfData s →L[ℂ] W.spaceOfData s₀, ∀ f y,
      θ₀ (W.dataHeisenbergRep s₀ y (L f)) =
        ∫ q, θ (W.dataHeisenbergRep s (D.coreVec y + D.kVec (Quotient.out q)) f) ∂μ := ⟨L, hL⟩
  simp only [zeroTerm, h, ↓reduceDIte]
  ext1 f
  exact hθ₀.injective_apply_dataHeisenbergRep
    (funext fun y ↦ (hL f y).trans (h.choose_spec f y).symm)

variable [IsProbabilityMeasure ν₀]

include hθ₀ in
/-- **The mean along `k` factors over products.** Let `e : n₁ ⊕ n₀ ≃ n` split the signs `s` into
`s₁` and `s₀`, and let `g ∈ G(s)` carry the core coordinates `(0, y)` of `e` to `x⁻¹ ι x₀ y`, that
is `g • (0, y) = x⁻¹ ι x₀ y`. Then there is a bounded form `c` on the space of data of `s₁` with
`ℓ_D(ω(g)(w ⊠ v)) = c(w) · θ₀(v)` for `w ∈ 𝒮(s₁)` and `v ∈ 𝒮(V₀)`. -/
theorem exists_kMean_dataWeilRep_boxProd_eq_mul {n₁ : Type*} [Fintype n₁] [DecidableEq n₁]
    {s₁ : n₁ → ℤˣ} {e : n₁ ⊕ n₀ ≃ n} (hs : s ∘ e = Sum.elim s₁ s₀) {g : adelicUnitaryGroup E s}
    (hg : ∀ y, g • adelicSplitEquiv E e (0, y) = D.coreVec y) :
    ∃ c : W.spaceOfData s₁ →L[ℂ] ℂ, ∀ w v,
      D.kMean W μ hθ (W.dataWeilRep s h₄ h₇ g (W.boxProd hs w v)) = c w * θ₀ v := by
  set ℓ := D.kMean W μ hθ
  set ω := W.dataWeilRep s h₄ h₇
  have h_prod (y : (n₀ → InfiniteAdeleRing E) × (n₀ → 𝔸ᶠ[E])) (w v) :
      ℓ (W.dataHeisenbergRep s (D.coreVec y) (ω g (W.boxProd hs w v))) =
        ℓ (ω g (W.boxProd hs w (W.dataHeisenbergRep s₀ y v))) := by
    rw [← hg, ← dataWeilRep_dataHeisenbergRep, ← boxProd_dataHeisenbergRep,
      HeisenbergDatum.Representation.zero_apply]
  -- For fixed `w`, `v ↦ ℓ (ω(g) (w ⊠ v))` is invariant, so it is a multiple of `θ₀`.
  have h_inv (w) : IsLatticeInvariant V₀.rationalVectors (ℓ ∘L ω g ∘L W.boxProd hs w) := by
    rw [isLatticeInvariant_iff]
    intro γ v
    have := h_prod (V₀.rationalVectors γ) w v
    rw [D.kMean_dataHeisenbergRep_coreVec_rationalVectors W μ hθ] at this
    simpa only [ContinuousLinearMap.comp_apply, dataHeisenbergRep_eq] using this.symm
  obtain ⟨v₀, hv₀⟩ := (LinearMap.surjective_iff_ne_zero (f := θ₀.toLinearMap)).mpr
    (fun h ↦ hθ₀.ne_zero (ContinuousLinearMap.coe_injective h)) 1
  rw [ContinuousLinearMap.coe_coe] at hv₀
  refine ⟨ℓ ∘L ω g ∘L (W.boxProd hs).flip v₀, fun w v ↦ ?_⟩
  have h := hθ₀.eq_smul (W.isSelfDualLattice_rationalVectors V₀) (h_inv w)
  have h₁ := DFunLike.congr_fun h v
  have h₂ := DFunLike.congr_fun h v₀
  simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply, smul_eq_mul] at h₁ h₂
  rw [hv₀, mul_one] at h₂
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
  rw [h₁, h₂]

include h₄ h₇ hθ hθ₀ in
/-- The zero term exists: there is a bounded map `L : 𝒮(V) → 𝒮(V₀)` whose theta values
`θ₀(ϱ(y) L f)` are the means `∫ θ(ϱ(x⁻¹ ι x₀ y + x⁻¹ k b) f) dμ(b)`. -/
theorem exists_zeroTerm :
    ∃ L : W.spaceOfData s →L[ℂ] W.spaceOfData s₀, ∀ f y,
      θ₀ (W.dataHeisenbergRep s₀ y (L f)) =
        ∫ q, θ (W.dataHeisenbergRep s (D.coreVec y + D.kVec (Quotient.out q)) f) ∂μ := by
  simp_rw [D.integral_apply_dataHeisenbergRep_coreVec_add_kVec W μ hθ]
  -- A point `g` adapted to `1` carries the coordinates of `H_p ⊕ V₀` to the adelic frames.
  obtain ⟨u, hu⟩ := IsCMField.exists_star_mul_self_eq_neg_one h₄ h₇
  have hε : algebraMap E 𝔸ᶠ[E] W.traceOne + star (algebraMap E 𝔸ᶠ[E] W.traceOne) = 1 := by
    rw [← algebraMap_star_comm, ← map_add, W.traceOne_add_star, map_one]
  obtain ⟨g, -, e, hs, hg₁, hg₂⟩ := D.exists_isAdapted
    (IsCMField.coe_star_mul_self_eq_neg_one hu) hε
    (u : IsDedekindDomain.FiniteAdeleRing.integralAdeles (𝓞 E) E).property
    W.algebraMap_traceOne_mem_integralAdeles 1
  rw [adelicFramesAt_one_one] at hg₁ hg₂
  have hg := D.smul_adelicSplitEquiv_zero (X := (_, _)) hg₁ hg₂
  obtain ⟨c, hc⟩ := D.exists_kMean_dataWeilRep_boxProd_eq_mul W μ hθ h₄ h₇ hθ₀ hs hg
  set ω := W.dataWeilRep s h₄ h₇
  -- `T` acts as if it sent `ϱ(z) vac = ϱ(z₁) vac ⊠ ϱ(z₂) vac` to `c (ϱ(z₁) vac) · ϱ(z₂) vac`.
  let K (z : (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) : W.spaceOfData s₀ :=
    c (W.dataHeisenbergRep _ ((adelicSplitEquiv E e).symm z).1 (W.dataVacuum _)) •
      W.dataHeisenbergRep s₀ ((adelicSplitEquiv E e).symm z).2 (W.dataVacuum s₀)
  have hK : Continuous K :=
    (c.continuous.comp ((W.dataHeisenbergRep _).continuous_apply_apply
      (continuous_fst.comp (adelicSplitEquiv E e).symm.continuous) continuous_const)).smul
      ((W.dataHeisenbergRep s₀).continuous_apply_apply
        (continuous_snd.comp (adelicSplitEquiv E e).symm.continuous) continuous_const)
  have hK_bdd (z) : ‖K z‖ ≤ ‖c‖ * ‖W.dataVacuum (Sum.elim (1 : p → ℤˣ) (-1 : p → ℤˣ))‖ *
      ‖W.dataVacuum s₀‖ := by
    grw [norm_smul, c.le_opNorm]
    simp [HeisenbergDatum.Representation.norm_apply]
  obtain ⟨T, hT⟩ := ReproducingModel.exists_lift
    (β := adelicHeisenbergDatum n (W.j / 2) W.half_j_mem_skewAdjoint s) (μ := W.vacuumMeasure n)
    (e := W.adelicVacuum n) (X := W.spaceOfData s₀) (Y := ℂ) hK hK_bdd
  refine ⟨T ∘L ω g⁻¹, fun f y ↦ ?_⟩
  have h := hT ((θ₀ : W.spaceOfData s₀ →L[ℂ] ℂ) ∘L W.dataHeisenbergRep s₀ y)
    (D.kMean W μ hθ ∘L W.dataHeisenbergRep s (D.coreVec y) ∘L ω g) (fun z ↦ ?_) (ω g⁻¹ f)
  · have hω : ω g (ω g⁻¹ f) = f := by
      have := DFunLike.congr_fun (map_mul ω g g⁻¹) f
      rw [mul_inv_cancel, map_one] at this
      exact this.symm
    simpa only [ContinuousLinearMap.comp_apply, hω] using h
  obtain ⟨⟨z₁, z₂⟩, rfl⟩ := (adelicSplitEquiv E e).surjective z
  rw [← dataHeisenbergRep_eq, ← dataVacuum_eq]
  simp only [ContinuousLinearMap.comp_apply, K, ContinuousAddEquiv.symm_apply_apply, map_smul,
    smul_eq_mul]
  rw [← hg, ← dataWeilRep_dataHeisenbergRep, ← W.boxProd_dataVacuum hs,
    ← boxProd_dataHeisenbergRep, ← boxProd_dataHeisenbergRep,
    HeisenbergDatum.Representation.zero_apply, hc]

include h₄ h₇ hθ hθ₀

/-- The theta values of the zero term are the means of the theta values along the frame `k`:
`θ₀(ϱ(y) ev_D f) = ∫ θ(ϱ(x⁻¹ ι x₀ y + x⁻¹ k b) f) dμ(b)`. -/
theorem apply_dataHeisenbergRep_zeroTerm (f : W.spaceOfData s)
    (y : (n₀ → InfiniteAdeleRing E) × (n₀ → 𝔸ᶠ[E])) :
    θ₀ (W.dataHeisenbergRep s₀ y (D.zeroTerm W μ θ θ₀ f)) =
      ∫ q, θ (W.dataHeisenbergRep s (D.coreVec y + D.kVec (Quotient.out q)) f) ∂μ := by
  have h := D.exists_zeroTerm W μ hθ h₄ h₇ hθ₀
  simp only [zeroTerm, h, ↓reduceDIte]
  exact h.choose_spec f y

/-- **Existence and uniqueness of the zero term**: there is exactly one bounded linear map
`ev_D : 𝒮(V) → 𝒮(V₀)` whose theta values `θ₀(ϱ(y) ev_D f)` are the means
`∫ θ(ϱ(x⁻¹ ι x₀ y + x⁻¹ k b) f) dμ(b)` over `b ∈ 𝔸^p / E^p`. -/
theorem existsUnique_zeroTerm :
    ∃! L : W.spaceOfData s →L[ℂ] W.spaceOfData s₀, ∀ f y,
      θ₀ (W.dataHeisenbergRep s₀ y (L f)) =
        ∫ q, θ (W.dataHeisenbergRep s (D.coreVec y + D.kVec (Quotient.out q)) f) ∂μ :=
  ⟨_, D.apply_dataHeisenbergRep_zeroTerm W μ hθ h₄ h₇ hθ₀,
    fun _ hL ↦ D.eq_zeroTerm W μ hθ₀ hL⟩

/-- The theta values of the zero term are the mean `ℓ_D` of `θ` along the frame `k` at
`ϱ(x⁻¹ ι x₀ y) f`. -/
theorem apply_dataHeisenbergRep_zeroTerm_eq_kMean (f : W.spaceOfData s)
    (y : (n₀ → InfiniteAdeleRing E) × (n₀ → 𝔸ᶠ[E])) :
    θ₀ (W.dataHeisenbergRep s₀ y (D.zeroTerm W μ θ θ₀ f)) =
      D.kMean W μ hθ (W.dataHeisenbergRep s (D.coreVec y) f) := by
  rw [D.apply_dataHeisenbergRep_zeroTerm W μ hθ h₄ h₇ hθ₀,
    D.integral_apply_dataHeisenbergRep_coreVec_add_kVec W μ hθ]

/-- The zero term is equivariant along the core: `ev_D(ϱ(x⁻¹ ι x₀ w) f) = ϱ(w) ev_D f`. -/
theorem zeroTerm_dataHeisenbergRep_coreVec (w : (n₀ → InfiniteAdeleRing E) × (n₀ → 𝔸ᶠ[E]))
    (f : W.spaceOfData s) :
    D.zeroTerm W μ θ θ₀ (W.dataHeisenbergRep s (D.coreVec w) f) =
      W.dataHeisenbergRep s₀ w (D.zeroTerm W μ θ θ₀ f) := by
  refine hθ₀.injective_apply_dataHeisenbergRep (funext fun y ↦ ?_)
  beta_reduce
  rw [HeisenbergDatum.Representation.apply_apply, map_smul,
    D.apply_dataHeisenbergRep_zeroTerm_eq_kMean W μ hθ h₄ h₇ hθ₀,
    D.apply_dataHeisenbergRep_zeroTerm_eq_kMean W μ hθ h₄ h₇ hθ₀,
    HeisenbergDatum.Representation.apply_apply, map_smul, map_add,
    adelicHeisenbergDatum_coreVec_coreVec]

/-- The zero term is invariant along the frame `k`: `ev_D(ϱ(x⁻¹ k b) f) = ev_D f`, for a
right-invariant measure `μ`. -/
theorem zeroTerm_dataHeisenbergRep_kVec
    [MeasurableAdd (((p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) ⧸
      (FramedHermitianSpace.standard E p).rationalVectors.range)] [μ.IsAddRightInvariant]
    (b : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) (f : W.spaceOfData s) :
    D.zeroTerm W μ θ θ₀ (W.dataHeisenbergRep s (D.kVec b) f) = D.zeroTerm W μ θ θ₀ f := by
  refine hθ₀.injective_apply_dataHeisenbergRep (funext fun y ↦ ?_)
  beta_reduce
  rw [D.apply_dataHeisenbergRep_zeroTerm_eq_kMean W μ hθ h₄ h₇ hθ₀,
    D.apply_dataHeisenbergRep_zeroTerm_eq_kMean W μ hθ h₄ h₇ hθ₀,
    HeisenbergDatum.Representation.apply_apply_comm, adelicHeisenbergDatum_coreVec_kVec, one_pow,
    one_smul, kMean_dataHeisenbergRep_kVec]

include h₄ h₇ hθ hθ₀ in
/-- **The slices have the mixed law**: for a right-invariant measure `μ`,
`(ϱ(x⁻¹(l a + ι x₀ w + k b)) f)[x] = ψ(½ j · b*(2x + a)) · ϱ(w) f[x + a]`. -/
theorem isMixedLaw_slice
    [MeasurableAdd (((p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) ⧸
      (FramedHermitianSpace.standard E p).rationalVectors.range)] [μ.IsAddRightInvariant] :
    D.IsMixedLaw W (D.slice W μ θ θ₀) := by
  intro x a w b f
  set ϱ := W.dataHeisenbergRep s
  set β := adelicHeisenbergDatum n (W.j / 2) W.half_j_mem_skewAdjoint s
  set β₁ := adelicHeisenbergDatum p (W.j / 2) W.half_j_mem_skewAdjoint (1 : p → ℤˣ)
  -- `ϱ(l x) ϱ(l a + ι w + k b) = β₁(x, b) β₁(x + a, b) ϱ(k b) ϱ(ι w) ϱ(l (x + a))`.
  have h_phase : β (D.lVec x) (D.lVec a + D.coreVec w + D.kVec b) = β₁ x b := by
    simp only [β, β₁, HeisenbergDatum.map_add_right, adelicHeisenbergDatum_lVec_lVec,
      adelicHeisenbergDatum_lVec_coreVec, adelicHeisenbergDatum_lVec_kVec, one_mul]
  have h_swap : β (D.kVec b) (D.lVec (x + a)) * β₁ (x + a) b = 1 := by
    rw [← D.adelicHeisenbergDatum_lVec_kVec (W.j / 2) W.half_j_mem_skewAdjoint (x + a) b,
      HeisenbergDatum.apply_mul_apply_swap]
  have h_op : ϱ (D.lVec x + (D.lVec a + D.coreVec w + D.kVec b)) f =
      β₁ (x + a) b • ϱ (D.kVec b) (ϱ (D.coreVec w) (ϱ (D.lVec (x + a)) f)) := by
    rw [ϱ.apply_apply (D.coreVec w) (D.lVec (x + a)), adelicHeisenbergDatum_coreVec_lVec, one_smul,
      ϱ.apply_apply (D.kVec b), HeisenbergDatum.map_add_right,
      adelicHeisenbergDatum_kVec_coreVec, one_mul, smul_smul, mul_comm, h_swap, one_smul, map_add]
    congr 2
    abel
  rw [slice_apply, slice_apply, HeisenbergDatum.Representation.apply_apply, h_phase, h_op,
    map_smul, map_smul, D.zeroTerm_dataHeisenbergRep_kVec W μ hθ h₄ h₇ hθ₀,
    D.zeroTerm_dataHeisenbergRep_coreVec W μ hθ h₄ h₇ hθ₀, smul_smul,
    ← HeisenbergDatum.map_add_left]

end IsotropicSplitting

end TauCeti
