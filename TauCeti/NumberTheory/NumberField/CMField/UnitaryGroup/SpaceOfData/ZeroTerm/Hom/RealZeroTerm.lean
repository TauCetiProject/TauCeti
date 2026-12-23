/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Hom.Stages
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Adapted.PrescribedSlices
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Fourier
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.BaseAdapted
import TauCeti.Analysis.Calculus.BumpFunction.Normed

/-!
# Real zero terms of base-adapted splittings on spaces of maps

Let `D` be a base-adapted isotropic splitting of a framed hermitian space `V` over `V₀` along `p`
(`TauCeti.IsotropicSplitting.IsBaseAdapted`) and `T` a framed hermitian space. The **real zero
term** of `D` on `Hom(V, T)` (`TauCeti.IsotropicSplitting.realZeroTerm`) is the value at `0` in
the real mixed model (`TauCeti.IsotropicSplitting.IsAdapted.mixedModel`) of the splitting of
`Hom(V, T)` over `Hom(V₀, T)` induced by `D`: a continuous linear map from the Fock space of the
real coordinates of `Hom(V, T)` to that of `Hom(V₀, T)`. On real insertions `v ⊗ f` the zero term
of the induced splitting is `v[0] ⊗ T_0(pr_∞ f)`, with `v[0]` the real zero term of `v`. When
hyperbolic planes are removed from an identity between theta integrals of two spaces of maps, the
real vector on the side of the small space is replaced by its real zero term.

## Main results

* `TauCeti.IsotropicSplitting.zeroTerm_homSource_realIntegrated`: the zero term of the induced
  splitting on a real insertion `v ⊗ f` is `v[0] ⊗ T_0(pr_∞ f)`.
* `TauCeti.IsotropicSplitting.realZeroTerm_vacuum`: the real zero term fixes the vacuum.
* `TauCeti.IsotropicSplitting.hasFiniteMoments_realZeroTerm`: it keeps finite moments.
* `TauCeti.IsotropicSplitting.realZeroTerm_eq_of_ι_eq`: the real zero term depends only on the core
  embedding and the span of the isotropic frame `k`, not on the measure used for the slices.
* `TauCeti.IsotropicSplitting.realZeroTerm_reindex`: reindexing the frames does not change it.
* `TauCeti.IsotropicSplitting.realZeroTerm_comp`: along a composite splitting it is the composite of
  the real zero terms.
* `TauCeti.IsotropicSplitting.realZeroTerm_eq_comp_splitOff`: in particular the planes of a
  splitting along `p ⊕ q` may be removed in two stages, those of `q` last.
* `TauCeti.IsotropicSplitting.exists_hasFiniteMoments_realZeroTerm_eq`: every Fock vector of finite
  moments is the real zero term of one.

## References

The real zero term is `New.Exchange.realSlice D T 0` in
`src/New/Determinant/Exchange/RemovingPlanes.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean), and the results are its
`realSlice_zero_congr`, `realSlice_zero_comp` and `exists_isSchwartzVector_realSlice_zero_eq`;
the two stages are those of its `exists_rowColExchangeIdentity_removing_planes`.
-/

public section

noncomputable section

open IsDedekindDomain Matrix MeasureTheory NumberField
open scoped NumberField.AdeleRing

namespace TauCeti

namespace IsotropicSplitting

open ReproducingModel WeilData FramedHermitianSpace

variable {E : Type} [Field E] [NumberField E] [IsCMField E] [DecidableEq (InfinitePlace E)]
  {n n₀ n₁ n' p q : Type*} [Fintype n] [DecidableEq n] [Fintype n₀] [DecidableEq n₀]
  [Fintype n₁] [DecidableEq n₁] [Fintype n'] [DecidableEq n'] [Fintype p] [DecidableEq p]
  [Fintype q] [DecidableEq q] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {s₁ : n₁ → ℤˣ} {s' : n' → ℤˣ}
  {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
  {V₁ : FramedHermitianSpace E s₁} {Φ : CMType E} (W : WeilData Φ) {ζ₄ ζ₇ : E}
  (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  {D : IsotropicSplitting V.gram V₀.gram p} (hD : IsBaseAdapted V V₀ D)
  (T : FramedHermitianSpace E s')
  (μ : Measure (((n' × p → InfiniteAdeleRing E) × (n' × p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (n' × p)).rationalVectors.range))
  [IsProbabilityMeasure μ] [μ.IsAddRightInvariant]
  {θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ} (hθ : IsLatticeInvariant (V.hom T).rationalVectors θ)
  (h_ne : θ ≠ 0)
  {θ₀ : W.spaceOfData (pairSigns s' s₀) →L[ℂ] ℂ}
  {ν₀ : Measure (((n' × n₀ → InfiniteAdeleRing E) × (n' × n₀ → 𝔸ᶠ[E])) ⧸
    (V₀.hom T).rationalVectors.range)}
  [IsProbabilityMeasure ν₀] [ν₀.IsAddRightInvariant]
  (hθ₀ : IsThetaFunctional (V₀.hom T).rationalVectors ν₀ θ₀)

/-- The **real zero term** of a base-adapted splitting `D` of `V` over `V₀` on `Hom(V, T)`: the
value at `0` in the real mixed model of the splitting of `Hom(V, T)` over `Hom(V₀, T)` induced by
`D`, for the theta functionals `θ` of `Hom(V, T)` and `θ₀` of `Hom(V₀, T)` and the slices taken
against the right-invariant probability measure `μ`. The form `θ` is invariant under the rational
vectors and nonzero, so that the zero term at `0` is nonzero. -/
def realZeroTerm :
    Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns s' s)) →L[ℂ]
      Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns s' s₀)) :=
  ((isAdapted_homSource D T hD).mixedModel W h₄ h₇
    ((D.homSource T).isMixedLaw_slice W μ hθ hθ₀)
    (by
      rw [slice_zero]
      exact (D.homSource T).zeroTerm_ne_zero W μ hθ h₄ h₇ hθ₀
        h_ne)).slice 0

/-- The real zero term is the value at `0` in the real mixed model of the induced splitting. -/
theorem realZeroTerm_def :
    realZeroTerm W h₄ h₇ hD T μ hθ h_ne hθ₀ =
      ((isAdapted_homSource D T hD).mixedModel W h₄ h₇
        ((D.homSource T).isMixedLaw_slice W μ hθ hθ₀)
        (by
          rw [slice_zero]
          exact (D.homSource T).zeroTerm_ne_zero W μ hθ h₄ h₇ hθ₀
            h_ne)).slice 0 :=
  (rfl)

/-- **The real zero term keeps finite moments**: the real zero term of a Fock vector with finite
moments has finite moments. -/
theorem hasFiniteMoments_realZeroTerm
    {v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns s' s))}
    (hv : Fock.HasFiniteMoments v) :
    Fock.HasFiniteMoments (realZeroTerm W h₄ h₇ hD T μ hθ h_ne hθ₀ v) := by
  rw [realZeroTerm_def]
  exact Fock.MixedModel.hasFiniteMoments_slice _ 0 hv

/-- **The zero term on real insertions**: the zero term of the splitting of `Hom(V, T)` induced by
`D` maps `v ⊗ f` to `v[0] ⊗ T_0(pr_∞ f)`, where `v[0]` is the real zero term of `v`. -/
theorem zeroTerm_homSource_realIntegrated
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns s' s)))
    (f : W.spaceOfData (pairSigns s' s)) :
    (D.homSource T).zeroTerm W μ θ θ₀ (W.realIntegrated _ v f) =
      W.realIntegrated _ (realZeroTerm W h₄ h₇ hD T μ hθ h_ne hθ₀ v)
        ((D.homSource T).zeroTerm W μ θ θ₀ (W.projReal _ f)) := by
  have h := (isAdapted_homSource D T hD).apply_zero_dataWeilRep_realIntegrated W h₄ h₇
    ((D.homSource T).isMixedLaw_slice W μ hθ hθ₀)
    (by
      rw [slice_zero]
      exact (D.homSource T).zeroTerm_ne_zero W μ hθ h₄ h₇ hθ₀ h_ne) v f
  rw [map_one, one_apply_eq_self, one_apply_eq_self] at h
  rw [← slice_zero, realZeroTerm_def]
  exact h

/-- **The real zero term fixes the vacuum.** -/
@[simp]
theorem realZeroTerm_vacuum :
    realZeroTerm W h₄ h₇ hD T μ hθ h_ne hθ₀ ReproducingModel.vacuum = ReproducingModel.vacuum := by
  rw [realZeroTerm_def, IsAdapted.mixedModel_slice, ContinuousLinearMap.comp_apply, mulVec_zero,
    HeisenbergDatum.Representation.zero_apply]
  exact ((isAdapted_homSource D T hD).exists_apply_zero_dataWeilRep_realIntegrated_eq W h₄ h₇
    ((D.homSource T).isMixedLaw_slice W μ hθ hθ₀)).choose_spec.1

/-- **The real zero term depends only on `ι` and the span of `k`**: if a base-adapted splitting
`D'` of `V` over `V₀` has the core embedding of `D` and `k'ᴴ J k = 0`, it has the real zero term of
`D`, whatever the measures used for the slices. -/
theorem realZeroTerm_eq_of_ι_eq {D' : IsotropicSplitting V.gram V₀.gram q}
    (hD' : IsBaseAdapted V V₀ D') (hι : D'.ι = D.ι) (hk : D'.kᴴ * V.gram * D.k = 0)
    (μ' : Measure (((n' × q → InfiniteAdeleRing E) × (n' × q → 𝔸ᶠ[E])) ⧸
      (FramedHermitianSpace.standard E (n' × q)).rationalVectors.range))
    [IsProbabilityMeasure μ'] [μ'.IsAddRightInvariant] :
    realZeroTerm W h₄ h₇ hD' T μ' hθ h_ne hθ₀ = realZeroTerm W h₄ h₇ hD T μ hθ h_ne hθ₀ := by
  simp only [realZeroTerm_def]
  exact hD.mixedModel_homSource_slice_zero_eq_of_ι_eq T W h₄ h₇ hθ hθ₀ hD' hι hk _ _

/-- **Reindexing the frames does not change the real zero term.** -/
theorem realZeroTerm_reindex (e : p ≃ q)
    (μ' : Measure (((n' × q → InfiniteAdeleRing E) × (n' × q → 𝔸ᶠ[E])) ⧸
      (FramedHermitianSpace.standard E (n' × q)).rationalVectors.range))
    [IsProbabilityMeasure μ'] [μ'.IsAddRightInvariant] :
    realZeroTerm W h₄ h₇ (hD.reindex e) T μ' hθ h_ne hθ₀ =
      realZeroTerm W h₄ h₇ hD T μ hθ h_ne hθ₀ := by
  refine realZeroTerm_eq_of_ι_eq W h₄ h₇ hD T μ hθ h_ne hθ₀ (hD.reindex e) (reindex_ι D e) ?_ μ'
  have h : (D.reindex e).kᴴ * V.gram * D.k = (D.kᴴ * V.gram * D.k).submatrix e.symm id := by
    rw [reindex_k, conjTranspose_submatrix]
    rfl
  rw [h, D.gram_kk]
  rfl

/-- **Real zero terms in stages**: for base-adapted splittings `D` of `V` over `V₀` and `D'` of
`V₀` over `V₁`, the real zero term of `D ∘ D'` is the real zero term of `D` followed by that of
`D'`. -/
theorem realZeroTerm_comp {D' : IsotropicSplitting V₀.gram V₁.gram q}
    (hD' : IsBaseAdapted V₀ V₁ D')
    (μ' : Measure (((n' × q → InfiniteAdeleRing E) × (n' × q → 𝔸ᶠ[E])) ⧸
      (FramedHermitianSpace.standard E (n' × q)).rationalVectors.range))
    [IsProbabilityMeasure μ'] [μ'.IsAddRightInvariant]
    (μ'' : Measure (((n' × (p ⊕ q) → InfiniteAdeleRing E) × (n' × (p ⊕ q) → 𝔸ᶠ[E])) ⧸
      (FramedHermitianSpace.standard E (n' × (p ⊕ q))).rationalVectors.range))
    [IsProbabilityMeasure μ''] [μ''.IsAddRightInvariant]
    {θ₁ : W.spaceOfData (pairSigns s' s₁) →L[ℂ] ℂ}
    {ν₁ : Measure (((n' × n₁ → InfiniteAdeleRing E) × (n' × n₁ → 𝔸ᶠ[E])) ⧸
      (V₁.hom T).rationalVectors.range)}
    [IsProbabilityMeasure ν₁] [ν₁.IsAddRightInvariant]
    (hθ₁ : IsThetaFunctional (V₁.hom T).rationalVectors ν₁ θ₁) :
    realZeroTerm W h₄ h₇ (hD.comp hD') T μ'' hθ h_ne hθ₁ =
      realZeroTerm W h₄ h₇ hD' T μ' hθ₀.isLatticeInvariant hθ₀.ne_zero hθ₁ ∘L
        realZeroTerm W h₄ h₇ hD T μ hθ h_ne hθ₀ := by
  simp only [realZeroTerm_def]
  exact hD.mixedModel_homSource_slice_zero_eq_comp T W h₄ h₇ hθ hθ₀ hD' hθ₁ _ _ _

/-- **Real zero terms are onto on vectors of finite moments** (Determinants 3.6 (a)): every Fock
vector of finite moments of `Hom(V₀, T)` is the real zero term along `D` of a Fock vector of finite
moments of `Hom(V, T)`. -/
theorem exists_hasFiniteMoments_realZeroTerm_eq
    {v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns s' s₀))}
    (hv : Fock.HasFiniteMoments v) :
    ∃ w, Fock.HasFiniteMoments w ∧ realZeroTerm W h₄ h₇ hD T μ hθ h_ne hθ₀ w = v := by
  obtain ⟨τ, hτ, hτ_supp, hτ_int⟩ :=
    exists_contDiff_hasCompactSupport_integral_eq_one (Fock.measure (InfinitePlace E × (n' × p)))
  have hT0 : (D.swap.homSource T).slice W μ θ θ₀ 0 ≠ 0 := by
    rw [slice_zero]
    exact (D.swap.homSource T).zeroTerm_ne_zero W μ hθ h₄ h₇ hθ₀ h_ne
  have hT'0 : (D.swap.swap.homSource T).slice W μ θ θ₀ 0 ≠ 0 := by
    rw [swap_swap, slice_zero]
    exact (D.homSource T).zeroTerm_ne_zero W μ hθ h₄ h₇ hθ₀ h_ne
  obtain ⟨w, hw, h0, -⟩ := hD.swap.exists_hasFiniteMoments_homSource_mixedModel_slice_eq W h₄ h₇
    T μ hθ hθ₀ hT0 hT'0 hτ hτ_supp hτ_int hv
  have h1 : realZeroTerm W h₄ h₇ hD.swap.swap T μ hθ h_ne hθ₀ w = v := by
    rw [realZeroTerm_def]
    exact h0
  rw [realZeroTerm_eq_of_ι_eq W h₄ h₇ hD T μ hθ h_ne hθ₀ hD.swap.swap (by rw [swap_swap])
    (by rw [swap_swap]; exact D.gram_kk) μ] at h1
  exact ⟨w, hw, h1⟩

section SplitOff

variable {c ε : 𝔸ᶠ[E]} (hc : star c * c = -1) (hε : ε + star ε = 1)
  (hcO : c ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E)
  (hεO : ε ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E)

/-- **Removing the planes in two stages**: let `D` be a base-adapted splitting of `V` over `V₀`
along `p ⊕ q`. Its real zero term is the real zero term of `D.splitOff`, a splitting of `V` over
`H_q ⊕ V₀` along `p`, followed by that of the splitting of `H_q ⊕ V₀` over `V₀` that removes the
planes of `q`. Here `H_q` is framed by integral finite adeles `c` with `conj c · c = −1` and `ε`
with `ε + conj ε = 1`, and `θ₁` is a theta functional of `Hom(H_q ⊕ V₀, T)`. -/
theorem realZeroTerm_eq_comp_splitOff {D : IsotropicSplitting V.gram V₀.gram (p ⊕ q)}
    (hD : IsBaseAdapted V V₀ D)
    (μ : Measure (((n' × (p ⊕ q) → InfiniteAdeleRing E) × (n' × (p ⊕ q) → 𝔸ᶠ[E])) ⧸
      (FramedHermitianSpace.standard E (n' × (p ⊕ q))).rationalVectors.range))
    [IsProbabilityMeasure μ] [μ.IsAddRightInvariant]
    (μ₁ : Measure (((n' × p → InfiniteAdeleRing E) × (n' × p → 𝔸ᶠ[E])) ⧸
      (FramedHermitianSpace.standard E (n' × p)).rationalVectors.range))
    [IsProbabilityMeasure μ₁] [μ₁.IsAddRightInvariant]
    (μ₂ : Measure (((n' × q → InfiniteAdeleRing E) × (n' × q → 𝔸ᶠ[E])) ⧸
      (FramedHermitianSpace.standard E (n' × q)).rationalVectors.range))
    [IsProbabilityMeasure μ₂] [μ₂.IsAddRightInvariant]
    {θ₁ : W.spaceOfData (pairSigns s' (Sum.elim (Sum.elim (1 : q → ℤˣ) (-1)) s₀)) →L[ℂ] ℂ}
    {ν₁ : Measure (((n' × ((q ⊕ q) ⊕ n₀) → InfiniteAdeleRing E) ×
        (n' × ((q ⊕ q) ⊕ n₀) → 𝔸ᶠ[E])) ⧸
      (((FramedHermitianSpace.hyperbolic q hc hε).sum V₀).hom T).rationalVectors.range)}
    [IsProbabilityMeasure ν₁] [ν₁.IsAddRightInvariant]
    (hθ₁ : IsThetaFunctional
      (((FramedHermitianSpace.hyperbolic q hc hε).sum V₀).hom T).rationalVectors ν₁ θ₁) :
    realZeroTerm W h₄ h₇ hD T μ hθ h_ne hθ₀ =
      realZeroTerm W h₄ h₇ (isBaseAdapted_removeHyperbolic hc hε hcO hεO q V₀) T μ₂
          hθ₁.isLatticeInvariant hθ₁.ne_zero hθ₀ ∘L
        realZeroTerm W h₄ h₇ (hD.splitOff hc hε hcO hεO) T μ₁ hθ h_ne hθ₁ := by
  have hB := hD.splitOff hc hε hcO hεO
  have hC := isBaseAdapted_removeHyperbolic hc hε hcO hεO q V₀
  have h := splitOff_copy_comp_removeHyperbolic hc hε D
  rw [← realZeroTerm_comp W h₄ h₇ hB T μ₁ hθ h_ne hθ₁ hC μ₂ μ hθ₀]
  exact (realZeroTerm_eq_of_ι_eq W h₄ h₇ hD T μ hθ h_ne hθ₀ (hB.comp hC) (by rw [h])
    (by rw [h]; exact D.gram_kk) μ).symm

end SplitOff

end IsotropicSplitting

end TauCeti
