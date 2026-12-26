/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Hom
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Vacuum.Projection
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Adapted.Slice

/-!
# Matrix slices of translated vacua

Let `D` be an isotropic splitting of a framed hermitian space `V` over `V₀` with isotropic frames
`k, l` of rank `p`, and `T` a framed hermitian space of signs `s′` on `n′`. The matrix slices
`f ↦ f[X]` of `Hom(V, T)` are indexed by the adelic `n′ × p` matrices `X`. For a base-adapted `D`,
the slices of the vacuum are a constant times the Gaussian weight `|vac(X)|²` times the vacuum
`vac₀` of `Hom(V₀, T)`. Translating the vacuum by the isotropic vector `Z lCoord x`, for an adelic
`n′ × p` matrix `Z`, multiplies this by the character `X ↦ β_{s′}(2X, Z)`. The product
`β_{s′}(2X, Z) · |vac(X)|²` is `TauCeti.WeilData.characterWeight`, and the translate is
`TauCeti.IsotropicSplitting.translatedVacuum`.

If `Z` vanishes at the finite places of `S ∪ conj S`, the translate is still a vacuum above `S`. The
characters of these `Z` separate the matrices `X` up to their components at `S ∪ conj S`
(`TauCeti.forall_adelicHeisenbergDatum_eq_iff_projectPlaces`).

## Main definitions

* `TauCeti.WeilData.characterWeight`: the function `X ↦ β_{s′}(2X, Z) · |vac(X)|²`.
* `TauCeti.IsotropicSplitting.translatedVacuum`: the translate `ϱ(Z lCoord x) vac` of the vacuum.

## Main results

* `TauCeti.WeilData.continuous_characterWeight`: `X ↦ β_{s′}(2X, Z) · |vac(X)|²` is continuous.
* `TauCeti.IsotropicSplitting.projOn_translatedVacuum`: the translate of the vacuum by `Z lCoord x`
  is a vacuum above `S` if `Z` vanishes at the finite places of `S ∪ conj S`.
* `TauCeti.IsotropicSplitting.exists_ne_zero_homSlice_translatedVacuum`: its slice at `X` is
  `c · β_{s′}(2X, Z) · |vac(X)|² · vac₀`, with `c ≠ 0` independent of `X` and `Z`.

## Attribution

Adapted from `New.SiegelWeil.exists_theta_homSlice_eq_mul_frameChar` in
`src/Lib/Weil/Periods/DescentVanishing.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0,
Copyright 2026 Anthropic, PBC; it descends from https://github.com/lsernau/grh-lean). The source treats the theta value of the
slice for the hyperbolic space `V` over the zero space `V₀` and a definite standard space `T`, with
the factor of the character named `frameChar` and the weight named `frameWeight`.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open Matrix MeasureTheory NumberField
open scoped NumberField.AdeleRing

namespace TauCeti

open ReproducingModel

namespace WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n' p : Type*} [Fintype n'] [DecidableEq n'] [Fintype p] [DecidableEq p]

/-- The value `β_{s′}(2X, Z) · |vac(X)|²` at an adelic `n′ × p` matrix `X`: the character of `Z`
times the Gaussian weight. -/
def characterWeight (s' : n' → ℤˣ) (Z X : Matrix n' p (InfiniteAdeleRing E) × Matrix n' p 𝔸ᶠ[E]) :
    ℂ :=
  adelicHeisenbergDatum (n' × p) (W.j / 2) W.half_j_mem_skewAdjoint (pairSigns s' 1)
      (adelicUncurry E n' p (X + X)) (adelicUncurry E n' p Z) *
    ‖W.adelicVacuum (n' × p) (adelicUncurry E n' p X)‖ ^ 2

/-- The value of the weighted character: `β_{s′}(2X, Z) · |vac(X)|²`. -/
theorem characterWeight_apply (s' : n' → ℤˣ)
    (Z X : Matrix n' p (InfiniteAdeleRing E) × Matrix n' p 𝔸ᶠ[E]) :
    W.characterWeight s' Z X =
      adelicHeisenbergDatum (n' × p) (W.j / 2) W.half_j_mem_skewAdjoint (pairSigns s' 1)
          (adelicUncurry E n' p (X + X)) (adelicUncurry E n' p Z) *
        ‖W.adelicVacuum (n' × p) (adelicUncurry E n' p X)‖ ^ 2 :=
  (rfl)

/-- The weighted character `X ↦ β_{s′}(2X, Z) · |vac(X)|²` is continuous. -/
theorem continuous_characterWeight (s' : n' → ℤˣ)
    (Z : Matrix n' p (InfiniteAdeleRing E) × Matrix n' p 𝔸ᶠ[E]) :
    Continuous (W.characterWeight s' Z) := by
  have vac_cont := (W.isVacuum_adelicVacuum (pairSigns s' (1 : p → ℤˣ))).continuous
  simp only [funext (W.characterWeight_apply s' Z)]
  exact (HeisenbergDatum.continuous_apply_apply _
    (continuous_adelicUncurry.comp (continuous_id.add continuous_id)) continuous_const).mul
      ((Complex.continuous_ofReal.comp (vac_cont.comp continuous_adelicUncurry).norm).pow 2)

end WeilData

namespace IsotropicSplitting

open WeilData FramedHermitianSpace

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n₀ p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p]
  {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
  (D : IsotropicSplitting V.gram V₀.gram p) {Φ : CMType E} (W : WeilData Φ)
  {n' : Type*} [Fintype n'] [DecidableEq n'] {s' : n' → ℤˣ}

/-- The translate `ϱ(Z lCoord x) vac` of the vacuum of `Hom(V, T)`, for an adelic `n′ × p` matrix
`Z` and the adelic frame `x` of `V`. -/
def translatedVacuum (s' : n' → ℤˣ)
    (Z : Matrix n' p (InfiniteAdeleRing E) × Matrix n' p 𝔸ᶠ[E]) :
    W.spaceOfData (pairSigns s' s) :=
  W.dataHeisenbergRep (pairSigns s' s) (adelicUncurry E n' n
    (Z.1 * (D.lCoord.map (algebraMap E _) * (V.frame.1 : Matrix n n _)),
      Z.2 * (D.lCoord.map (algebraMap E _) * (V.frame.2 : Matrix n n _))))
    (W.dataVacuum (pairSigns s' s))

/-- The translated vacuum is the vacuum moved by the Heisenberg operator of `Z lCoord x`. -/
theorem translatedVacuum_def (s' : n' → ℤˣ)
    (Z : Matrix n' p (InfiniteAdeleRing E) × Matrix n' p 𝔸ᶠ[E]) :
    D.translatedVacuum W s' Z =
      W.dataHeisenbergRep (pairSigns s' s) (adelicUncurry E n' n
        (Z.1 * (D.lCoord.map (algebraMap E _) * (V.frame.1 : Matrix n n _)),
          Z.2 * (D.lCoord.map (algebraMap E _) * (V.frame.2 : Matrix n n _))))
        (W.dataVacuum (pairSigns s' s)) :=
  (rfl)

/-- If the adelic `n′ × p` matrix `Z` vanishes at the finite places of `S ∪ conj S`, the translate
`ϱ(Z lCoord x) vac` of the vacuum of `Hom(V, T)` is still a vacuum above `S`. -/
theorem projOn_translatedVacuum {S : Set (HeightOneSpectrum (𝓞 E))}
    {Z : Matrix n' p (InfiniteAdeleRing E) × Matrix n' p 𝔸ᶠ[E]}
    (hZ : projectPlaces (S ∪ conjPlace ⁻¹' S) (adelicUncurry E n' p Z).2 = 0) :
    W.projOn (pairSigns s' s) S (D.translatedVacuum W s' Z) = D.translatedVacuum W s' Z := by
  rw [translatedVacuum_def, W.projOn_dataHeisenbergRep_of_projectPlaces_eq_zero, projOn_dataVacuum]
  rw [projectPlaces_adelicUncurry_mul_snd, hZ, mulVec_zero]

variable (T : FramedHermitianSpace E s')
  (μ : Measure (((n' × p → InfiniteAdeleRing E) × (n' × p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (n' × p)).rationalVectors.range))
  [IsProbabilityMeasure μ] [μ.IsAddRightInvariant]
  {θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ} {θ₀ : W.spaceOfData (pairSigns s' s₀) →L[ℂ] ℂ}
  (hθ : IsLatticeInvariant (V.hom T).rationalVectors θ)
  {ν₀ : Measure (((n' × n₀ → InfiniteAdeleRing E) × (n' × n₀ → 𝔸ᶠ[E])) ⧸
    (V₀.hom T).rationalVectors.range)}
  [IsProbabilityMeasure ν₀] [ν₀.IsAddRightInvariant] {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7) (hθ₀ : IsThetaFunctional (V₀.hom T).rationalVectors ν₀ θ₀)

include hθ h₄ h₇ hθ₀ in
/-- **The matrix slices of a translated vacuum are characters times a Gaussian weight.** Let `D` be
base-adapted and `θ ≠ 0`. There is `c ≠ 0` such that for all adelic `n′ × p` matrices `X` and `Z`,
`(ϱ(Z lCoord x) vac)[X] = c · β_{s′}(2X, Z) · |vac(X)|² · vac₀`, where `β_{s′}` is the Heisenberg
datum of the signs `(i, c) ↦ s′_i` on `𝔸^{n′ × p}`. -/
theorem exists_ne_zero_homSlice_translatedVacuum (hD : IsBaseAdapted V V₀ D) (h_ne : θ ≠ 0) :
    ∃ c ≠ (0 : ℂ), ∀ X Z : Matrix n' p (InfiniteAdeleRing E) × Matrix n' p 𝔸ᶠ[E],
      D.homSlice T W μ θ θ₀ X (D.translatedVacuum W s' Z) =
        (c * W.characterWeight s' Z X) • W.dataVacuum (pairSigns s' s₀) := by
  obtain ⟨c, hc, h⟩ := (D.isAdapted_homSource T hD).exists_ne_zero_slice_dataWeilRep_dataVacuum
    (D.homSource T) W μ hθ h₄ h₇ hθ₀ h_ne
  refine ⟨c, hc, fun X Z ↦ ?_⟩
  -- The slice of the vacuum at `X`: the scaling `t` cancels against the index `t^{−*} X`.
  have h_vac : D.homSlice T W μ θ θ₀ X (W.dataVacuum (pairSigns s' s)) =
      (c * ‖W.adelicVacuum (n' × p) (adelicUncurry E n' p X)‖ ^ 2) •
        W.dataVacuum (pairSigns s' s₀) := by
    have h' := h (Prod.adelicMulVec
      ((((T.homScaling p).1⁻¹ : GL (n' × p) _) : Matrix (n' × p) (n' × p) _)ᴴ,
        (((T.homScaling p).2⁻¹ : GL (n' × p) _) : Matrix (n' × p) (n' × p) _)ᴴ)
      (adelicUncurry E n' p X))
    rw [map_one, one_apply_eq_self, ← homSlice_eq_slice_adelicMulVec] at h'
    rw [h']
    simp only [Prod.adelicMulVec_apply, mulVec_mulVec, ← conjTranspose_mul, ← Units.val_mul,
      inv_mul_cancel, Units.val_one, conjTranspose_one, one_mulVec, Prod.mk.eta]
  have h_law := ((D.homSource T).isMixedLaw_slice W μ hθ hθ₀).apply_dataHeisenbergRep_kVec
    (adelicUncurry E n' p ((T.frame.1 : Matrix n' n' _) * X.1, (T.frame.2 : Matrix n' n' _) * X.2))
    (adelicUncurry E n' p (T.gram.map (algebraMap E _) * (T.frame.1 : Matrix n' n' _) * Z.1,
      T.gram.map (algebraMap E _) * (T.frame.2 : Matrix n' n' _) * Z.2))
    (W.dataVacuum (pairSigns s' s))
  rw [homSource_kVec, ← homSlice_def, ← map_add, Prod.mk_add_mk, ← Matrix.mul_add,
    ← Matrix.mul_add, h_vac] at h_law
  rw [translatedVacuum_def, characterWeight_apply, h_law,
    ← T.adelicHeisenbergDatum_adelicUncurry_frame_mul, smul_smul]
  congr 1
  simp only [Prod.fst_add, Prod.snd_add]
  ring

end IsotropicSplitting

end TauCeti
