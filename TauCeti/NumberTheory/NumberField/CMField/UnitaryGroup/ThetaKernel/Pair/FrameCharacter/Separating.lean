/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrthogonalSum.Period.Level
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.FrameCharacter.Columns
import Mathlib.Analysis.Complex.Tietze
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Compact
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FiniteVolume
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Haar.Unimodular
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrthogonalSum.IntegralColumns
import TauCeti.Topology.TietzeExtension

/-!
# Separating tests for the periods over a summand

Let `V ⊕ V′` be an orthogonal sum and `Y` a function on its adelic unitary group. This file gives
separating tests for the period of `Y` over `V`, together with a continuous description of the
period through them.

The tests are the characters `Z ↦ β(2X, Z)` of an adelic frame `X`, for the `Z` in the subgroup
`TauCeti.finiteVanishingAt` of adelic matrices that vanish at the finite places of `A ∪ conj A`.
Together they form a point of a compact product of circles (`TauCeti.WeilData.frameCharacters`),
and the functions on that product that restrict to a single character form a separating submonoid
closed under conjugation. If the real points of `V ⊕ V′` are compact and `Y` is right invariant
under the integral points supported on `A ∪ conj A`, the period over `V` depends, on the compact set
of points with integral finite part, only on the characters of the scaled right columns `X` of
`h⁻¹`. By Tietze's theorem its conjugate is then a continuous function of these characters wherever
the vacuum at `X` is nonzero.

Together, the two results let the Stone–Weierstrass argument of
`MeasureTheory.Integrable.ae_eq_zero_of_separatesPoints_of_forall_integral_comp_mul_eq_zero`
force the period to vanish once its integrals against every character `β(2X, Z)` vanish.

## Main definitions

* `TauCeti.finiteVanishingAt`: the adelic matrices that vanish at the finite places of
  `A ∪ conj A`.
* `TauCeti.WeilData.frameCharacters`: the characters of a frame, as a point of a product of circles.

## Main results

* `TauCeti.WeilData.exists_submonoid_frameCharacters`: the characters as separating tests.
* `TauCeti.WeilData.exists_continuousMap_eq_star_sumPeriod`: the conjugate of the period is a
  continuous function of the characters of the scaled columns where the vacuum is nonzero.

## Attribution

Adapted from `New.SiegelWeil.exists_continuousMap_eq_conj_blockPeriod` and the test monoid of
`New.SiegelWeil.integral_continuousMap_frameChar_eq_zero` in
`src/Lib/Weil/Periods/DescentVanishing.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0,
Copyright 2026 Anthropic, PBC; it descends from https://github.com/lsernau/grh-lean). The source
treats definite standard spaces and the characters `frameChar` of frames of the second block; here
the signs are arbitrary up to the compactness of the real points, and the characters are those of
the adelic Heisenberg datum. The factorization step uses the port of
`New.SiegelWeil.exists_continuousMap_comp_eq` in `TauCeti/Topology/TietzeExtension.lean`.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open Matrix MeasureTheory NumberField
open scoped NumberField.AdeleRing

namespace TauCeti

open WeilData FramedHermitianSpace adelicUnitaryGroup finiteAdelicUnitaryGroup

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

section Characters

variable (E) (n' p : Type*)

/-- The subgroup of adelic `n′ × p` matrices whose finite part vanishes at the places of
`A ∪ conj A`. -/
def finiteVanishingAt (A : Set (HeightOneSpectrum (𝓞 E))) :
    AddSubgroup (Matrix n' p (InfiniteAdeleRing E) × Matrix n' p 𝔸ᶠ[E]) where
  carrier := {Z | projectPlaces (A ∪ conjPlace ⁻¹' A) (adelicUncurry E n' p Z).2 = 0}
  add_mem' hZ hZ' := by
    rw [Set.mem_ofPred_eq, map_add, Prod.snd_add, projectPlaces_add, hZ, hZ', add_zero]
  zero_mem' := by rw [Set.mem_ofPred_eq, map_zero, Prod.snd_zero, projectPlaces_zero]
  neg_mem' hZ := by rw [Set.mem_ofPred_eq, map_neg, Prod.snd_neg, projectPlaces_neg, hZ, neg_zero]

variable {E n' p}

/-- Membership in `finiteVanishingAt`: vanishing of the finite part at `A ∪ conj A`. -/
theorem mem_finiteVanishingAt {A : Set (HeightOneSpectrum (𝓞 E))}
    {Z : Matrix n' p (InfiniteAdeleRing E) × Matrix n' p 𝔸ᶠ[E]} :
    Z ∈ finiteVanishingAt E n' p A ↔
      projectPlaces (A ∪ conjPlace ⁻¹' A) (adelicUncurry E n' p Z).2 = 0 :=
  Iff.rfl

variable [Fintype n'] [DecidableEq n'] [Fintype p] [DecidableEq p] {Φ : CMType E} (W : WeilData Φ)

/-- The characters `Z ↦ β(2X, Z)` of an adelic `n′ × p` matrix `X`, for the `Z` that vanish at
the finite places of `A ∪ conj A`, as a point of a product of unit circles. -/
def WeilData.frameCharacters (s' : n' → ℤˣ) (A : Set (HeightOneSpectrum (𝓞 E)))
    (X : Matrix n' p (InfiniteAdeleRing E) × Matrix n' p 𝔸ᶠ[E]) :
    finiteVanishingAt E n' p A → Circle :=
  fun Z ↦ ⟨adelicHeisenbergDatum (n' × p) (W.j / 2) W.half_j_mem_skewAdjoint (pairSigns s' 1)
    (adelicUncurry E n' p (X + X)) (adelicUncurry E n' p Z),
    mem_sphere_zero_iff_norm.2 (by simp)⟩

/-- The coordinates of `frameCharacters` are the characters `β(2X, Z)`. -/
@[simp]
theorem WeilData.coe_frameCharacters_apply (s' : n' → ℤˣ) (A : Set (HeightOneSpectrum (𝓞 E)))
    (X : Matrix n' p (InfiniteAdeleRing E) × Matrix n' p 𝔸ᶠ[E]) (Z : finiteVanishingAt E n' p A) :
    (W.frameCharacters s' A X Z : ℂ) =
      adelicHeisenbergDatum (n' × p) (W.j / 2) W.half_j_mem_skewAdjoint (pairSigns s' 1)
        (adelicUncurry E n' p (X + X)) (adelicUncurry E n' p Z) :=
  (rfl)

/-- The characters of a frame depend continuously on the frame. -/
theorem WeilData.continuous_frameCharacters (s' : n' → ℤˣ) (A : Set (HeightOneSpectrum (𝓞 E))) :
    Continuous (W.frameCharacters (p := p) s' A) :=
  continuous_pi fun _ ↦ Continuous.subtype_mk (HeisenbergDatum.continuous_apply_apply _
    (continuous_adelicUncurry.comp (continuous_id.add continuous_id)) continuous_const) _

/-- **The characters of a frame as tests.** Some submonoid of the continuous functions on the
product of circles is closed under conjugation, separates points, and consists of functions that
are, at every point `frameCharacters X`, the character `β(2X, Z)` of some `Z` that vanishes at the
finite places of `A ∪ conj A`. -/
theorem WeilData.exists_submonoid_frameCharacters (s' : n' → ℤˣ)
    (A : Set (HeightOneSpectrum (𝓞 E))) :
    ∃ S : Submonoid C(finiteVanishingAt E n' p A → Circle, ℂ),
      (∀ φ ∈ S, star φ ∈ S) ∧ (∀ x y, x ≠ y → ∃ φ ∈ S, φ x ≠ φ y) ∧
      ∀ φ ∈ S, ∃ Z : finiteVanishingAt E n' p A, ∀ X,
        φ (W.frameCharacters s' A X) = (W.frameCharacters s' A X Z : ℂ) := by
  refine ⟨{ carrier := {φ | ∃ Z, ∀ X,
              φ (W.frameCharacters s' A X) = (W.frameCharacters s' A X Z : ℂ)}
            mul_mem' := ?_
            one_mem' := ⟨0, fun X ↦ by simp⟩ },
    ?_, fun x y hxy ↦ ?_, fun φ hφ ↦ hφ⟩
  · rintro φ ψ ⟨Z, hφ⟩ ⟨Z', hψ⟩
    refine ⟨Z + Z', fun X ↦ ?_⟩
    simp only [FunLike.coe_mul, Pi.mul_apply, hφ, hψ, coe_frameCharacters_apply,
      AddSubgroup.coe_add, map_add, HeisenbergDatum.map_add_right]
  · rintro φ ⟨Z, hφ⟩
    refine ⟨-Z, fun X ↦ ?_⟩
    simp only [ContinuousMap.star_apply, hφ, coe_frameCharacters_apply, AddSubgroup.coe_neg,
      map_neg, HeisenbergDatum.apply_neg, Complex.star_def, HeisenbergDatum.conj_apply]
  · obtain ⟨Z, hZ⟩ := Function.ne_iff.1 hxy
    exact ⟨⟨fun c ↦ (c Z : ℂ), continuous_subtypeVal.comp (continuous_apply Z)⟩,
      ⟨Z, fun X ↦ rfl⟩, fun h ↦ hZ (Circle.ext h)⟩

end Characters

section Tietze

variable {Φ : CMType E} (W : WeilData Φ) {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [DecidableEq κ] {t : ι → ℤˣ}
  {t' : κ → ℤˣ} (V : FramedHermitianSpace E t) {ρ : Measure (adelicUnitaryGroup E t)}
  [ρ.IsHaarMeasure] {Y : adelicUnitaryGroup E (Sum.elim t t') → ℂ} {ζ₄ ζ₇ : E}

/-- **The conjugate period is a function of the characters.** Let the real points of the unitary
group of signs `Sum.elim t t'` be compact, and `Y` be continuous and bounded, left invariant under
the rational points of `V` and right invariant under the integral points supported on
`A ∪ conj A`. Then some continuous `χ` on the product of circles satisfies
`χ(β(2X(k), ·)) = conj (period of Y at k)` wherever the vacuum does not
vanish at the scaled right columns `X(k)` of `k⁻¹`. -/
theorem WeilData.exists_continuousMap_eq_star_sumPeriod
    [CompactSpace (infiniteAdelicUnitaryGroup E (Sum.elim t t'))] (h₄ : IsPrimitiveRoot ζ₄ 4)
    (h₇ : IsPrimitiveRoot ζ₇ 7) (hY : Continuous Y) {C : ℝ} (hC : ∀ h, ‖Y h‖ ≤ C)
    (hY_inv : ∀ γ ∈ V.rationalPoints, ∀ h, Y (adelicUnitaryGroup.sumHom E t t' (γ, 1) * h) = Y h)
    (A : Set (HeightOneSpectrum (𝓞 E)))
    (hY_level : ∀ k ∈ integralAdelicUnitaryGroup E (ι ⊕ κ) ⊓
      supportedOn E (ι ⊕ κ) (A ∪ conjPlace ⁻¹' A), ∀ h,
        Y (h * adelicUnitaryGroup.ofFinite E _ k) = Y h) :
    ∃ χ : C(finiteVanishingAt E (ι ⊕ κ) κ A → Circle, ℂ),
      ∀ k : adelicUnitaryGroup E (Sum.elim t t'),
        W.adelicVacuum ((ι ⊕ κ) × κ) (adelicUncurry E (ι ⊕ κ) κ (scaledInvToCols₂ W.α k)) ≠ 0 →
          χ (W.frameCharacters (Sum.elim t t') A (scaledInvToCols₂ W.α k)) =
            star (V.sumPeriod ρ Y k) := by
  -- On the compact set `K` of points with integral finite part the period factors through the
  -- characters, and every point with nonzero vacuum is moved into `K` by some `diag(u, 1)`.
  let K : Set (adelicUnitaryGroup E (Sum.elim t t')) :=
    adelicUnitaryGroup.finitePart E _ ⁻¹' (integralAdelicUnitaryGroup E (ι ⊕ κ) : Set _)
  have : CompactSpace K := isCompact_iff_compactSpace.1
    ((adelicUnitaryGroup.isProperMap_finitePart _).isCompact_preimage
      (isCompact_integralAdelicUnitaryGroup E _))
  have hX : Continuous fun k : adelicUnitaryGroup E (Sum.elim t t') ↦
      W.frameCharacters (Sum.elim t t') A (scaledInvToCols₂ W.α k) := by
    have h_symm : Continuous (adelicUncurry E (ι ⊕ κ) κ).symm := by
      simp only [funext (adelicUncurry_symm_apply (E := E) (m := ι ⊕ κ) (q := κ))]
      exact (continuous_pi fun i ↦ continuous_pi fun j ↦
        (continuous_apply (i, j)).comp continuous_fst).prodMk (continuous_pi fun i ↦
          continuous_pi fun j ↦ (continuous_apply (i, j)).comp continuous_snd)
    refine (W.continuous_frameCharacters _ A).comp ?_
    simpa only [Function.comp_def, LinearEquiv.symm_apply_apply, AddEquiv.symm_apply_apply] using
      h_symm.comp (continuous_adelicUncurry_scaledInvToCols₂ W.α)
  let pK : C(K, finiteVanishingAt E (ι ⊕ κ) κ A → Circle) :=
    ⟨_, hX.comp continuous_subtypeVal⟩
  let fK : C(K, ℂ) := ⟨fun k ↦ star (V.sumPeriod ρ Y k),
    (continuous_star.comp (V.continuous_sumPeriod hY hC)).comp
      continuous_subtypeVal⟩
  obtain ⟨χ, hχ⟩ := (ContinuousMap.exists_comp_eq_iff_factorsThrough (p := pK) (f := fK)).2
    fun a b hab ↦ by
      have h_cols := W.toAdeleMatrix_inv_inr_eq_away_of_forall_adelicHeisenbergDatum_eq
        (A := A) (a := (a : adelicUnitaryGroup E (Sum.elim t t'))) (b := b)
        fun Z hZ ↦ congrArg Subtype.val (congrFun hab ⟨Z, hZ⟩)
      exact congrArg star (V.sumPeriod_eq_of_forall_notMem hY.measurable hY_inv
        (Function.Involutive.preimage_union_preimage conjPlace_conjPlace A) hY_level a.property
        b.property
        (fun i j ↦ (h_cols i j).1) (fun i j ↦ (h_cols i j).2))
  refine ⟨χ, fun k hk ↦ ?_⟩
  obtain ⟨u, hu⟩ := adelicUnitaryGroup.exists_finitePart_sumHom_mul_mem h₄ h₇ k
    ((W.adelicVacuum_scaledInvToCols₂_ne_zero_iff k).1 hk)
  have h := congrArg (· ⟨_, hu⟩) hχ
  simpa only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, Function.comp_apply, pK, fK,
    scaledInvToCols₂_sumHom_mul, V.sumPeriod_sumHom_mk_one_mul hY.measurable hY_inv] using h

end Tietze

end TauCeti
