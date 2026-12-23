/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting.Unipotent.Pullback
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Hom.Lagrangian
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Hom.Unipotent

/-!
# Zero terms of `Hom(V, T)` along the transversal isotropic subspaces

Let `D = (k, l, ι)` be a rational isotropic splitting of a framed hermitian space `V` of signs `s`
on `n` over `V₀` of signs `s₀` on `n₀`, along `p`, let `T` be a framed hermitian space of signs
`s′` on `n′`, and let `j` be the purely imaginary unit of the Weil data. For a rational
`b : Matrix p p E`, the pullback `D_b` of `D` by the unipotent element `n(0, b)`
(`TauCeti.IsotropicSplitting.unipotentPullback`) has the frames `k` and `l + k ⅟2 (j⁻¹ (b + bᴴ))`;
for a hermitian `b` the second is `l + k j⁻¹ b`. Exchanging its frames gives a splitting along the
isotropic subspace spanned by `l + k j⁻¹ b`, which meets the span of `k` only in `0`.

The matrix slices of `D_b` differ from those of `D` by a phase
(`TauCeti.IsotropicSplitting.homSlice_unipotentPullback`):
`f_{D_b}[X] = ψ(½ tr(b X* ε′ X)) · f_D[X]`, with `ψ` the standard character of the adeles and
`ε′ = diag(s′)` at the infinite places and `1` at the finite places. So the zero term of
`Hom(V, T)` along the exchanged splitting is the integral of the slices of `D` against the phase
(`TauCeti.IsotropicSplitting.measureReal_smul_zeroTerm_homSource_swap_unipotentPullback`):
`ν(𝓕) · ev(f) = ∫ ψ(½ tr(b x* ε′ x)) · f_D[x] dν(x)`. For the hyperbolic plane with frames `e`
(`k`) and `e′` (`l`), `p` a point, `T` definite (`ε′ = 1`) of rank `m` and `b = β ∈ E⁺`, this is
the formula behind the Siegel–Weil step `ev_{Λ_β}(f) = ∫ Ψ(x) ψ(β x* x / 2) dx` along the line
`Λ_β` of `e′ + j⁻¹ β e`, with `Ψ` the values of `f` in the Schrödinger model of the frame `e`,
once the zero term along the exchanged splitting is identified with the zero term along `Λ_β` and
`ν(𝓕) = 1`. The identification holds for any complete splitting `P` (the zero space as core) and
any Lagrangian `L` spanned by `l + k j⁻¹ b`, and gives
(`Matrix.IsLagrangian.measureReal_smul_zeroTerm_eq_integral_of_range_l_add_k_mul_eq`)
`ν(𝓕) · ev_L(f) = ∫ ψ(½ tr(b x* ε′ x)) · f[x] dν(x)`, with `f[x]` the values of `f` in the
Schrödinger model of `P`.

## Main definitions

* `TauCeti.IsotropicSplitting.unipotentSlicePhase`: the phase `ψ(½ tr(b X* ε′ X))`.

## Main results

* `TauCeti.IsotropicSplitting.zeroTerm_homSource_unipotentPullback`: `D_b` and `D` induce the
  same zero term on `Hom(V, T)`.
* `TauCeti.IsotropicSplitting.homSlice_unipotentPullback`: the matrix slices of `D_b` are those
  of `D` times the phase.
* `TauCeti.IsotropicSplitting.measureReal_smul_zeroTerm_homSource_swap_unipotentPullback`: the
  zero term along the exchanged splitting of `D_b` is the integral of the slices of `D` against
  the phase.
* `Matrix.IsLagrangian.measureReal_smul_zeroTerm_eq_integral_of_range_l_add_k_mul_eq`: the zero
  term along the span of `l + k j⁻¹ b` is the integral of the values of `f` against the phase.

## Provenance

Ported from `New.SiegelWeil.zeroTerm_shearSplitting` in
`src/Lib/SiegelWeil/OneVector/SiegelClassSum.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). There the space is the hyperbolic plane, `T`
the standard definite space, the theta functionals the normalized ones and the measure of covolume
one; here `D` is any rational splitting, `T` any framed hermitian space, `θ` any lattice invariant
form, `θ₀` any theta functional, and the covolume `ν(𝓕)` of the Haar measure appears as a factor.
The identification with the zero term along `Λ_β` is adapted from the same lemma, which states it
for the hyperbolic plane; here it holds for any complete splitting and hermitian `b`.
-/

public section
noncomputable section

open Matrix MeasureTheory NumberField
open scoped Kronecker NumberField.AdeleRing

namespace TauCeti

namespace IsotropicSplitting

open GlobalNumberFields ReproducingModel WeilData FramedHermitianSpace

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n₀ n' p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype n'] [DecidableEq n'] [Fintype p]
  [DecidableEq p] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {s' : n' → ℤˣ} {V : FramedHermitianSpace E s}
  {V₀ : FramedHermitianSpace E s₀} (D : IsotropicSplitting V.gram V₀.gram p)
  (T : FramedHermitianSpace E s')

/-! ### The slices and the exchanged zero term -/

/-- The **phase of the unipotent element** `n(0, b)` on the matrix slices of `Hom(V, T)` at an
adelic `n′ × p` matrix `X`: `ψ(½ tr(b X* ε′ X))`, the product of the archimedean character at
`½ tr(b X_∞* diag(s′) X_∞)` and the finite character at `½ tr(b X_f* X_f)`. -/
def unipotentSlicePhase (s' : n' → ℤˣ) (b : Matrix p p E)
    (X : Matrix n' p (InfiniteAdeleRing E) × Matrix n' p 𝔸ᶠ[E]) : ℂ :=
  (infiniteAdeleAddChar E (⅟2 * (b.map (algebraMap E _) * (X.1ᴴ *
      diagonal (fun i ↦ ((s' i : ℤ) : InfiniteAdeleRing E)) * X.1)).trace) : ℂ) *
    (finiteAdeleAddChar E (⅟2 * (b.map (algebraMap E _) * (X.2ᴴ * X.2)).trace) : ℂ)

omit [DecidableEq p] in
/-- The phase of `n(0, b)` at `X` is the product of the archimedean character at
`½ tr(b X_∞* diag(s′) X_∞)` and the finite character at `½ tr(b X_f* X_f)`. -/
theorem unipotentSlicePhase_def (s' : n' → ℤˣ) (b : Matrix p p E)
    (X : Matrix n' p (InfiniteAdeleRing E) × Matrix n' p 𝔸ᶠ[E]) :
    unipotentSlicePhase s' b X =
      (infiniteAdeleAddChar E (⅟2 * (b.map (algebraMap E _) * (X.1ᴴ *
          diagonal (fun i ↦ ((s' i : ℤ) : InfiniteAdeleRing E)) * X.1)).trace) : ℂ) *
        (finiteAdeleAddChar E (⅟2 * (b.map (algebraMap E _) * (X.2ᴴ * X.2)).trace) : ℂ) :=
  (rfl)

section Slice

variable {Φ : CMType E} (W : WeilData Φ)
  (μ : Measure (((n' × p → InfiniteAdeleRing E) × (n' × p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (n' × p)).rationalVectors.range))
  [IsProbabilityMeasure μ] [μ.IsAddRightInvariant]
  {θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ} {θ₀ : W.spaceOfData (pairSigns s' s₀) →L[ℂ] ℂ}
  (hθ : IsLatticeInvariant (V.hom T).rationalVectors θ)
  {ν₀ : Measure (((n' × n₀ → InfiniteAdeleRing E) × (n' × n₀ → 𝔸ᶠ[E])) ⧸
    (V₀.hom T).rationalVectors.range)}
  [IsProbabilityMeasure ν₀] [ν₀.IsAddRightInvariant]
  (hθ₀ : IsThetaFunctional (V₀.hom T).rationalVectors ν₀ θ₀)
  {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  {j : Eˣ} (hj : star (j : E) = -j) (b : Matrix p p E)

include hθ hθ₀ h₄ h₇ in
/-- **The pullback by `n(0, b)` induces the same zero term**: it has the frame `k` and the core
embedding of `D`. Here `E` contains primitive fourth and seventh roots of unity, `θ` is invariant
under the rational vectors of `Hom(V, T)`, `θ₀` is a theta functional of `Hom(V₀, T)` for a
right-invariant probability measure on its core quotient, and the zero terms are taken against a
right-invariant probability measure `μ` on `𝔸^{n′ × p} / E^{n′ × p}`. -/
theorem zeroTerm_homSource_unipotentPullback :
    ((D.unipotentPullback hj b).homSource T).zeroTerm W μ θ θ₀ =
      (D.homSource T).zeroTerm W μ θ θ₀ := by
  refine (D.homSource T).zeroTerm_eq_of_ι_eq W μ μ hθ h₄ h₇ hθ₀ ?_ ?_
  · rw [homSource_ι, homSource_ι, unipotentPullback_ιCoord]
  · rw [homSource_k, homSource_k, unipotentPullback_lCoord, ← homSource_k]
    exact (D.homSource T).gram_kk

include hθ hθ₀ h₄ h₇ in
/-- **The matrix slices of the pullback by `n(0, b)`**: for the unit `j` of the Weil data,
`f_{D_b}[X] = ψ(½ tr(b X* ε′ X)) · f_D[X]`, where `D_b` is the pullback of `D` by `n(0, b)`. Here
`E` contains primitive fourth and seventh roots of unity, `θ` is invariant under the rational
vectors of `Hom(V, T)`, `θ₀` is a theta functional of `Hom(V₀, T)` for a right-invariant
probability measure on its core quotient, and the slices are taken against a right-invariant
probability measure `μ` on `𝔸^{n′ × p} / E^{n′ × p}`. -/
theorem homSlice_unipotentPullback
    (X : Matrix n' p (InfiniteAdeleRing E) × Matrix n' p 𝔸ᶠ[E])
    (f : W.spaceOfData (pairSigns s' s)) :
    (D.unipotentPullback (j := Units.mk0 W.j W.j_ne_zero) W.star_j b).homSlice T W μ θ θ₀ X f =
      unipotentSlicePhase s' b X • D.homSlice T W μ θ θ₀ X f := by
  have hj : star ((Units.mk0 W.j W.j_ne_zero : Eˣ) : E) = -(Units.mk0 W.j W.j_ne_zero : Eˣ) :=
    W.star_j
  -- The slice of `D_b` at `X` is the zero slice of `D` at `ϱ(X kCoord n(0, b) x) f`.
  have h := D.homSlice_zero_dataHeisenbergRep_unipotent T W μ hθ hθ₀ X 0
    (b.map (algebraMap E _), b.map (algebraMap E _)) f
  dsimp only at h
  -- For rational `b`, the adelic unipotent element is the rational point `x⁻¹ n(0, b) x`, so the
  -- Heisenberg argument is `X kCoord_{D_b} x`, read through the frames.
  have hg := D.adelicUnipotent_eq_rationalEmbedding hj 0 b
  simp only [map_zero, Matrix.map_zero, Matrix.mul_zero, Prod.mk_zero_zero] at hg
  have hY : (X.1 * D.infiniteSplitting.kCoord *
        ((D.adelicUnipotent hj 0 (b.map (algebraMap E _), b.map (algebraMap E _)) :
          GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).1 : Matrix n n (InfiniteAdeleRing E)),
      X.2 * D.finiteSplitting.kCoord *
        ((D.adelicUnipotent hj 0 (b.map (algebraMap E _), b.map (algebraMap E _)) :
          GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).2 : Matrix n n 𝔸ᶠ[E])) =
      (X.1 * ((D.unipotentPullback hj b).kCoord.map (algebraMap E _) *
          (V.frame.1 : Matrix n n (InfiniteAdeleRing E))),
        X.2 * ((D.unipotentPullback hj b).kCoord.map (algebraMap E _) *
          (V.frame.2 : Matrix n n 𝔸ᶠ[E]))) := by
    rw [hg]
    simp only [FramedHermitianSpace.coe_rationalEmbedding, Units.val_mul, coe_units_inv,
      GeneralLinearGroup.val_map_apply, infiniteSplitting_kCoord, finiteSplitting_kCoord,
      unipotentPullback_kCoord, Matrix.map_mul, Matrix.mul_assoc,
      mul_nonsing_inv_cancel_left _ _ (isUnits_det_units _)]
  rw [hY] at h
  simp only [Prod.fst_zero, Prod.snd_zero, conjTranspose_zero, Matrix.zero_mul,
    Matrix.mul_zero, Prod.mk_zero_zero, map_zero, HeisenbergDatum.Representation.zero_apply] at h
  rw [homSlice_apply, zeroTerm_homSource_unipotentPullback D T W μ hθ hθ₀ h₄ h₇ hj b,
    ← homSlice_zero, unipotentSlicePhase_def]
  exact h

variable [μ.IsAddHaarMeasure]
  (ν : Measure ((n' × p → InfiniteAdeleRing E) × (n' × p → 𝔸ᶠ[E]))) [ν.IsAddHaarMeasure]
  {𝓕 : Set ((n' × p → InfiniteAdeleRing E) × (n' × p → 𝔸ᶠ[E]))}

include hθ hθ₀ h₄ h₇ in
/-- **The zero term along a transversal isotropic subspace is a twisted integral of slices**: for
the pullback `D_b` of `D` by `n(0, b)`, whose frames exchanged span `l + k ⅟2 (j⁻¹ (b + bᴴ))`, the
zero term `ev` of `Hom(V, T)` for the exchanged splitting satisfies
`ν(𝓕) · ev(f) = ∫ ψ(½ tr(b x* ε′ x)) · f_D[x] dν(x)`, the integral running over adelic `n′ × p`
matrices `x`, read as vectors of `𝔸^{n′ × p}`. Here `ν` is a Haar measure on `𝔸^{n′ × p}`, `𝓕` is a
fundamental domain of the rational vectors `E^{n′ × p}`, `E` contains primitive fourth and seventh
roots of unity, `θ` is invariant under the rational vectors of `Hom(V, T)`, `θ₀` is a theta
functional of `Hom(V₀, T)` for a right-invariant probability measure on its core quotient, and the
zero terms are taken against the Haar probability measure `μ` on `𝔸^{n′ × p} / E^{n′ × p}`. -/
theorem measureReal_smul_zeroTerm_homSource_swap_unipotentPullback
    (h𝓕 : IsAddFundamentalDomain
      (FramedHermitianSpace.standard E (n' × p)).rationalVectors.range.op 𝓕 ν)
    (f : W.spaceOfData (pairSigns s' s)) :
    ν.real 𝓕 • ((D.unipotentPullback (j := Units.mk0 W.j W.j_ne_zero) W.star_j b).swap.homSource
        T).zeroTerm W μ θ θ₀ f =
      ∫ x, unipotentSlicePhase s' b ((adelicUncurry E n' p).symm x) •
        D.homSlice T W μ θ θ₀ ((adelicUncurry E n' p).symm x) f ∂ν := by
  have hj : star ((Units.mk0 W.j W.j_ne_zero : Eˣ) : E) = -(Units.mk0 W.j W.j_ne_zero : Eˣ) :=
    W.star_j
  rw [(D.unipotentPullback hj b).measureReal_smul_zeroTerm_homSource_swap T W μ hθ h₄ h₇ hθ₀ ν
    h𝓕 f]
  exact integral_congr_ae (.of_forall fun x ↦ D.homSlice_unipotentPullback T W μ hθ hθ₀ h₄ h₇ b _ f)

end Slice

end IsotropicSplitting

end TauCeti

/-! ### The zero term along the graph of a hermitian matrix -/

namespace Matrix.IsLagrangian

open TauCeti TauCeti.IsotropicSplitting TauCeti.ReproducingModel TauCeti.WeilData
  TauCeti.FramedHermitianSpace

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n' p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype p] [DecidableEq p] {s : n → ℤˣ}
  {s' : n' → ℤˣ} {V : FramedHermitianSpace E s} (T : FramedHermitianSpace E s')
  {Φ : CMType E} (W : WeilData Φ)
  (μ : Measure (((n' × p → InfiniteAdeleRing E) × (n' × p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (n' × p)).rationalVectors.range))
  [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure]
  {θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ} (hθ : IsLatticeInvariant (V.hom T).rationalVectors θ)
  {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  (P : CompleteSplitting V.gram p) {b : Matrix p p E}
  {L : Submodule E (n → E)} (hL : V.gram.IsLagrangian L)
  (ν : Measure ((n' × p → InfiniteAdeleRing E) × (n' × p → 𝔸ᶠ[E]))) [ν.IsAddHaarMeasure]
  {𝓕 : Set ((n' × p → InfiniteAdeleRing E) × (n' × p → 𝔸ᶠ[E]))}

include hL in
omit [DecidableEq n'] in
/-- If `l + k j⁻¹ b` spans a Lagrangian, then `b` is hermitian. -/
private theorem isHermitian_of_range_l_add_k_mul_eq
    (hLb : LinearMap.range (P.l + P.k * (W.j⁻¹ • b)).mulVecLin = L) : b.IsHermitian := by
  let : Invertible (2 : E) := invertibleOfNonzero two_ne_zero
  obtain ⟨X, hX, hXL⟩ := (P.exists_range_l_add_k_mul_eq_iff hL).2
    (hLb ▸ P.disjoint_range_l_add_k_mul_lagrangian _)
  obtain rfl := P.range_l_add_k_mul_inj.1 (hXL.trans hLb.symm)
  rw [conjTranspose_smul, star_inv₀, W.star_j, inv_neg, neg_smul, neg_inj] at hX
  rw [IsHermitian]
  exact smul_right_injective _ (inv_ne_zero W.j_ne_zero) hX

include hθ h₄ h₇ in
/-- **The zero term along the graph of a hermitian matrix.** Let `P` be a complete splitting of
`V` along `p`, `j` the purely imaginary unit of the Weil data and `b` a `p × p` matrix such that
`l + k j⁻¹ b` spans a Lagrangian `L` (then `b` is hermitian). The zero term along `L` satisfies
`ν(𝓕) · ev_L(f) = ∫ ψ(½ tr(b x* ε′ x)) · f[x] dν(x)`, where `f[x]` is the value at `x` in the
Schrödinger model of `P` (`Matrix.CompleteSplitting.mixedValue`), the integral runs over adelic
`n′ × p` matrices `x`, read as vectors of `𝔸^{n′ × p}`, `ν` is a Haar measure on `𝔸^{n′ × p}` and
`𝓕` a fundamental domain of the rational vectors `E^{n′ × p}`. Here `E` contains primitive fourth
and seventh roots of unity, `θ` is invariant under the rational vectors of `Hom(V, T)`, and the
values are taken against the Haar probability measure `μ` on `𝔸^{n′ × p} / E^{n′ × p}`. For the
hyperbolic plane (`p` a point), `T` definite (`ε′ = 1`) and `b = β ∈ E⁺` this is
`ev_{Λ_β}(f) = ∫ Ψ(x) ψ(β x* x / 2) dx` when `ν(𝓕) = 1`. -/
theorem measureReal_smul_zeroTerm_eq_integral_of_range_l_add_k_mul_eq
    (hLb : LinearMap.range (P.l + P.k * (W.j⁻¹ • b)).mulVecLin = L)
    (h𝓕 : IsAddFundamentalDomain
      (FramedHermitianSpace.standard E (n' × p)).rationalVectors.range.op 𝓕 ν)
    (f : W.spaceOfData (pairSigns s' s)) :
    ν.real 𝓕 • hL.zeroTerm T W θ f =
      ∫ x, unipotentSlicePhase s' b ((adelicUncurry E n' p).symm x) •
        P.mixedValue T W μ θ ((adelicUncurry E n' p).symm x) f ∂ν := by
  have hb := isHermitian_of_range_l_add_k_mul_eq W P hL hLb
  set j : Eˣ := Units.mk0 W.j W.j_ne_zero
  have hj : star (j : E) = -j := W.star_j
  set D := P.copy rfl gram_standard
  -- The exchanged pullback of `P` by `n(0, b)` is a complete splitting with Lagrangian `L`.
  set P' : CompleteSplitting V.gram p := (P.unipotentPullback hj b).swap
  have hP' : P'.lagrangian = L := by
    rw [CompleteSplitting.lagrangian_def, swap_k, unipotentPullback_l_of_isHermitian _ hj hb, ← hLb,
      Units.val_inv_eq_inv_val, Units.val_mk0]
  have h_copy : P'.copy rfl gram_standard = (D.unipotentPullback hj b).swap := by
    ext1 <;> simp [D, P']
  -- The rank-zero core carries the evaluation at its point as a theta functional.
  let ν₀ : Measure ((((n' × Empty) → InfiniteAdeleRing E) × ((n' × Empty) → 𝔸ᶠ[E])) ⧸
      ((FramedHermitianSpace.standard E Empty).hom T).rationalVectors.range) :=
    Measure.addHaarMeasure ⊤
  have : IsProbabilityMeasure ν₀ := ⟨Measure.addHaarMeasure_self⟩
  have hθ₀ : IsThetaFunctional ((FramedHermitianSpace.standard E Empty).hom T).rationalVectors ν₀
      (evalCLM 0 : W.spaceOfData (pairSigns s' (1 : Empty → ℤˣ)) →L[ℂ] ℂ) :=
    isThetaFunctional_evalCLM_zero ν₀
  have h := D.measureReal_smul_zeroTerm_homSource_swap_unipotentPullback T W μ hθ hθ₀ h₄ h₇ b ν
    h𝓕 f
  have h_vac : evalCLM 0 (W.dataVacuum (pairSigns s' (1 : Empty → ℤˣ))) = 1 := by
    rw [evalCLM_apply, dataVacuum_eq, vacuum_apply_zero]
  -- Over the zero space each slice is its value times the vacuum.
  have h_int (x : (n' × p → InfiniteAdeleRing E) × (n' × p → 𝔸ᶠ[E])) :
      unipotentSlicePhase s' b ((adelicUncurry E n' p).symm x) •
          D.homSlice T W μ θ (evalCLM 0) ((adelicUncurry E n' p).symm x) f =
        (unipotentSlicePhase s' b ((adelicUncurry E n' p).symm x) •
          P.mixedValue T W μ θ ((adelicUncurry E n' p).symm x) f) •
          W.dataVacuum (pairSigns s' (1 : Empty → ℤˣ)) := by
    conv_lhs => rw [eq_apply_zero_smul_vacuum (D.homSlice T W μ θ (evalCLM 0)
      ((adelicUncurry E n' p).symm x) f), ← dataVacuum_eq]
    rw [smul_smul, CompleteSplitting.mixedValue_def, ContinuousLinearMap.comp_apply, evalCLM_apply,
      smul_eq_mul]
  rw [hL.zeroTerm_eq_mixedValue_zero T W hθ _ hP' μ, CompleteSplitting.mixedValue_def,
    ContinuousLinearMap.comp_apply, homSlice_zero, h_copy,
    ← ContinuousLinearMap.map_smul_of_tower, h, integral_congr_ae (.of_forall h_int),
    integral_smul_const, map_smul, h_vac, smul_eq_mul, mul_one]

end Matrix.IsLagrangian
