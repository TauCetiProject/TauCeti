/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Adapted.HomLocalDatum
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.Terms.Parabolic
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.SemilocalCharacter.StandardData
public import TauCeti.NumberTheory.ThetaLift.StandardData.Frame
public import TauCeti.NumberTheory.ThetaLift.StandardData.Tame
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Adapted.LocalDatum.StandardRow

/-!
# Terms of the theta kernel on the standard row and column data

Let `D` be a base-adapted splitting of a framed hermitian space `V` over `V₀` along `p`, and let
`L^∨` be the last block of dual rows of its adapted frame `(K | I | L)`, read at a set of finite
places disjoint from its conjugate, over the integral subring `O`. For a locally constant character
`χ` of `O` this file computes the terms `θ_ξ(f; g, h)` of the theta kernel of `(V, T)` at the points
`g = n(c, r) m(m, g₀)` of the parabolic subgroup of `D`, for two local data `f`:

* the standard row datum `M ↦ χ⁻¹(det (L^∨; M))` of `L^∨`, where the rank of `V` is `#p` plus the
  rank of `T`;
* the transposed standard column datum `M ↦ χ⁻¹(det (L^∨ Mᵀ))`, read through `π ∘ conj`, for `T` of
  rank `#p`.

Both functions depend on `M` only through `M (K | I)`, so
`TauCeti.IsotropicSplitting.IsBaseAdapted.thetaTerm_localDatum` applies. Let `y` be the finite part
of `h⁻¹ x_T⁻¹ ξ m`. If `y` is not integral, the terms vanish. If it is, the slice of the row datum
is, up to the value of `χ` at a unit, the standard row datum of `yᵀ` for the smaller space `V₀`,
transposed. The slice of the column datum is the scalar `χ⁻¹(det (π (conj y)))` on integral
matrices, so the term is this scalar times a term of the vacuum.

For the character of the norm-one torus that belongs to the row datum, the terms are also invariant
under right translation of `h` by the integral finite points `K₀` of `T`.

## Main results

* `TauCeti.IsotropicSplitting.IsBaseAdapted.thetaTerm_standardRowDatum`: the terms of the standard
  row datum, and `TauCeti.IsotropicSplitting.IsBaseAdapted.thetaTerm_standardRowDatum_eq_zero`:
  their vanishing if `y` is not integral.
* `TauCeti.IsotropicSplitting.IsBaseAdapted.thetaTerm_standardColDatum`: the terms of the transposed
  standard column datum.
* `TauCeti.IsotropicSplitting.thetaTerm_standardRowDatum_mul_ofFinite`: invariance under `K₀`.

## Attribution

Adapted from `New.Exchange.thetaTerm_stdRowDatum_eq`, `New.Exchange.thetaTerm_stdColDatum_eq` and
`New.Exchange.thetaTerm_stdRowDatum_mul_of_mem_stdLevel` in
`src/New/Determinant/Exchange/LargeTriple.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0,
Copyright 2026 Anthropic, PBC; it descends from https://github.com/lsernau/grh-lean). There the
character is the one of a split tame character and `ξ` is the first block of columns of an
orthogonal sum, or `1`; here `χ` is any locally constant character of `O` and `ξ` any rational
matrix. The slice of the row datum is identified here with a standard row datum of the smaller
space.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open Matrix MeasureTheory NumberField TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NumberField.AdeleRing

namespace TauCeti

namespace IsotropicSplitting

open ReproducingModel WeilData FramedHermitianSpace adelicUnitaryGroup

variable {E : Type} [Field E] [NumberField E] [IsCMField E] [DecidableEq (InfinitePlace E)]
  {n n₀ p : Type*} [Fintype n] [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p]
  [DecidableEq p] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s}
  {V₀ : FramedHermitianSpace E s₀} {D : IsotropicSplitting V.gram V₀.gram p} {Φ : CMType E}
  (W : WeilData Φ) (a b : normOneAutomorphicCharacters E) {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7) {F : Type*} [CommRing F] [TopologicalSpace F] {O : Subring F}
  {A : Set (HeightOneSpectrum (𝓞 E))} {π : 𝔸ᶠ[E] →+* F} (hD : IsBaseAdapted V V₀ D)
  (χ : MulChar O ℂ) {κ : ℂ} (c : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E])
  (r : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E])
  (m : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) (g₀ : adelicUnitaryGroup E s₀)

/-! ### Standard row data -/

section Row

variable {n' : Type*} [Fintype n'] [DecidableEq n'] {s' : n' → ℤˣ} {T : FramedHermitianSpace E s'}
  (μ : Measure (((n' × p → InfiniteAdeleRing E) × (n' × p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (n' × p)).rationalVectors.range)) [μ.IsAddRightInvariant]
  {θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ} {θ₀ : W.spaceOfData (pairSigns s' s₀) →L[ℂ] ℂ}
  (hθ : IsLatticeInvariant (V.hom T).rationalVectors θ)
  {ν₀ : Measure (((n' × n₀ → InfiniteAdeleRing E) × (n' × n₀ → 𝔸ᶠ[E])) ⧸
    (V₀.hom T).rationalVectors.range)}
  [IsFiniteMeasure ν₀] [ν₀.IsAddRightInvariant]
  (hθ₀ : IsThetaFunctional (V₀.hom T).rationalVectors ν₀ θ₀)
  (hT0 : (D.homSource T).slice W μ θ θ₀ 0 ≠ 0)
  (hκ : (D.homSource T).slice W μ θ θ₀ 0 (W.dataVacuum (pairSigns s' s)) = κ • W.dataVacuum _)
  (ξ : Matrix n' p E) (h : adelicUnitaryGroup E s')
  {x : InfinitePlace E × (n' × p) → ℂ} {y : n' × p → 𝔸ᶠ[E]}
  (hX : adelicUncurry E n' p
    ((((h : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).1⁻¹ : GL n' _) : Matrix n' n' _) *
        (((T.frame.1⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _)) *
          (m.1 : Matrix p p _),
      (((h : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).2⁻¹ : GL n' _) : Matrix n' n' _) *
        (((T.frame.2⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _)) *
          (m.2 : Matrix p p _)) = W.coordEquiv (x, y))
  (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns s' s)))
  [IsTopologicalRing F] (hχ : IsLocallyConstant χ)

include hκ hX in
/-- **The terms of the standard row datum.** Let `D` be a base-adapted splitting of `V` over `V₀`
along `p` with nonzero slice at `0`, let `π` read a set `A` of places disjoint from its conjugate,
let `L^∨` be the last dual rows of the adapted frame `(K | I | L)` over `O`, and let `χ` be a
locally constant character of `O`. Let `σ` order the columns of `V` as `p` followed by those of
`T`, let `e` identify the index set of `T` with `p ⊕ n₀`, and let `u ∈ Oˣ` be the determinant of
`(L | K | I)` in these orders. For a rational matrix `ξ` let `x` be the real and `y` the finite
coordinates of `h⁻¹ x_T⁻¹ ξ m`, and suppose that `π y` is the transpose of a matrix `y₀` over `O`.

Then the term of `ξ` at `(n(c, r) m(m, g₀), h)`, for the local datum of a Fock vector `v` and the
standard row datum `M ↦ χ⁻¹(det (L^∨; M))` and for the characters `a υ_1^{#p}`, `b`, is the product
of `ψ(½ tr(r ξ* J_T ξ))`, of `b_{#n′}(d)⁻¹ |d|^{#n′/2}` for `d = det m`, of the constant `κ` if `y`
is integral at all finite places and `0` otherwise, of `χ(u)`, and of the value of `θ₀` at the
translate by `ϱ(X c* ε₀) ω_{a,b}(g₀, h)`, with `X = x_T⁻¹ ξ`, of the local datum of `v[x]` and
`w ↦ χ⁻¹(det (π y | w))`. That last function on integral `n′ × n₀` matrices is again a standard row
datum, the one of `y₀`, transposed. Here `κ` is the factor by which the slice at `0` multiplies the
vacuum, `v[x]` is the value of `v` at `x` in the real mixed model, `θ` is invariant under the
rational vectors of `Hom(V, T)`, `θ₀` is a theta functional of `Hom(V₀, T)` for a right-invariant
finite measure on its core quotient, and `μ` is right-invariant. -/
theorem IsBaseAdapted.thetaTerm_standardRowDatum
    (hc : indicatorOne (K := E) A * star (indicatorOne (K := E) A) = 0) (hπ : ReadsAt O A π)
    (σ : p ⊕ n' ≃ n) (e : n' ≃ p ⊕ n₀) {z : Matrix p n O}
    (hz : z.map Subtype.val = (adaptedFrame hD hπ).dualL) {u : Oˣ}
    (hu : (u : F) = ((fromCols (adaptedFrame hD hπ).L
      ((fromCols (adaptedFrame hD hπ).K (adaptedFrame hD hπ).I).submatrix id e)).submatrix
        σ id).det)
    {y₀ : Matrix p n' O} (hy₀ : ∀ i j, (y₀ j i : F) = π (y (i, j))) :
    D.thetaTerm T W μ θ θ₀ (a * normOneAutomorphicRestriction W.υ ^ Fintype.card p) b h₄ h₇
        (W.localDatum _ hc hπ (O.standardRowSchwartzBruhat hπ.isOpen hπ.isCompact χ hχ σ z) v)
        (D.adelicUnipotent (j := Units.mk0 W.j W.j_ne_zero) W.star_j c r * D.adelicLevi (m, g₀))
          ξ h =
      (adeleAddChar E (⅟2 * (r.1 * (ξᴴ * T.gram * ξ).map (algebraMap E _)).trace,
        ⅟2 * (r.2 * (ξᴴ * T.gram * ξ).map (algebraMap E _)).trace) : ℂ) *
      ((((ofNormOneHom b * W.υ⁻¹ ^ Fintype.card n')
          (IdeleGroup.ofInfiniteIdele (𝓞 E) E (GeneralLinearGroup.det m.1) *
            IdeleGroup.ofFiniteIdele (𝓞 E) E (GeneralLinearGroup.det m.2)) : ℂ)⁻¹ *
        (√((ideleNorm (IdeleGroup.ofInfiniteIdele (𝓞 E) E (GeneralLinearGroup.det m.1) *
          IdeleGroup.ofFiniteIdele (𝓞 E) E (GeneralLinearGroup.det m.2)) : NNReal) : ℝ) : ℂ) ^
            Fintype.card n') *
      ((open scoped Classical in if ∀ q, y q ∈ integralAdeles (𝓞 E) E then κ else 0) * (χ u *
      θ₀ (W.dataHeisenbergRep (pairSigns s' s₀) (adelicUncurry E n' n₀
          ((((T.frame.1⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _)) * c.1ᴴ *
              diagonal (fun i ↦ ((s₀ i : ℤ) : InfiniteAdeleRing E)),
            (((T.frame.2⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _)) * c.2ᴴ))
        (W.pairWeilRep s₀ s' a b h₄ h₇ (g₀, h) (W.localDatum _ hc hπ
          (LocallyConstant.compactlySupported.congrLeftₗ ℂ ℂ
            (Homeomorph.piCongrLeft (Y := fun _ ↦ F) (Equiv.prodComm n₀ n'))
            (O.standardRowSchwartzBruhat hπ.isOpen hπ.isCompact χ hχ e.symm y₀))
          (((isAdapted_homSource D T hD).mixedModel W h₄ h₇
            ((D.homSource T).isMixedLaw_slice W μ hθ hθ₀) hT0).slice x v))))))) := by
  classical
  -- `Ψ` is standard in the adapted frame, for `G (M (K | I)) = χ(u) χ⁻¹(det (M (K | I)))`.
  rw [hD.thetaTerm_localDatum W μ a b h₄ h₇ hθ hθ₀ hT0 hc hπ hκ _
    (χ u • LocallyConstant.compactlySupported.congrLeftₗ ℂ ℂ
      (Homeomorph.piCongrLeft (Y := fun _ ↦ F) (Equiv.prodComm n₀ n'))
      (O.standardRowSchwartzBruhat hπ.isOpen hπ.isCompact χ hχ e.symm y₀))
    (fun M ↦ χ u * O.invExtend χ (M.submatrix id e).det) c r m g₀ ξ h hX (fun M _ ↦ ?_)
    (fun w ↦ ?_) v, localDatum_smul_left, map_smul, map_smul, map_smul, smul_eq_mul]
  · rw [← O.standardRowDatum_submatrix_eq_stdDatum χ _ σ e hz hu]
    exact O.standardRowSchwartzBruhat_apply hπ.isOpen hπ.isCompact χ hχ σ z _
  · have hy_col : (y₀.map Subtype.val)ᵀ = of fun i c ↦ π (y (i, c)) := by
      ext i j
      simp [hy₀]
    have h_val := O.standardRowDatum_submatrix_symm_eq_ite χ e y₀ (of fun d i ↦ w (i, d))
    have h_app : (LocallyConstant.compactlySupported.congrLeftₗ ℂ ℂ
        (Homeomorph.piCongrLeft (Y := fun _ ↦ F) (Equiv.prodComm n₀ n'))
        (O.standardRowSchwartzBruhat hπ.isOpen hπ.isCompact χ hχ e.symm y₀)).val w =
          O.standardRowDatum χ (y₀.submatrix id e.symm)
            ((of fun d i ↦ w (i, d)).submatrix id e.symm) := by
      simp only [LocallyConstant.compactlySupported.congrLeftₗ_apply,
        Subring.standardRowSchwartzBruhat_apply, Homeomorph.piCongrLeft_symm_apply,
        Equiv.prodComm_apply, Prod.swap_prod_mk]
      -- Both matrices have the entries `w (e⁻¹ j, d)` at `(d, j)`.
      rfl
    have h_all : (∀ i j, (of fun d i ↦ w (i, d) : Matrix n₀ n' F) i j ∈ O) ↔ ∀ q, w q ∈ O := by
      simp only [of_apply, Prod.forall]
      exact forall_comm
    rw [Submodule.coe_smul, _root_.smul_apply, h_app, h_val, hy_col, smul_eq_mul,
      mul_ite, mul_zero]
    exact if_congr h_all rfl rfl

include hθ hθ₀ hX in
/-- **Vanishing terms of the standard row datum.** Let `D` be a base-adapted splitting of `V` over
`V₀` along `p`, let `π` read a set `A` of places disjoint from its conjugate, let `L^∨` be the last
dual rows of the adapted frame over `O`, and let `χ` be a locally constant character of `O`. For a
rational matrix `ξ` let `y` be the finite coordinates of `h⁻¹ x_T⁻¹ ξ m`. If `y` is not integral at
all finite places, then the term of `ξ` at `(n(c, r) m(m, g₀), h)`, for the local datum of a Fock
vector `v` and the standard row datum `M ↦ χ⁻¹(det (L^∨; M))` and for the characters `a υ_1^{#p}`,
`b`, is `0`. No condition on `π y` or on the slice at `0` is needed. Here `θ` is invariant under the
rational vectors of `Hom(V, T)`, `θ₀` is a theta functional of `Hom(V₀, T)` for a right-invariant
finite measure on its core quotient, and `μ` is right-invariant. -/
theorem IsBaseAdapted.thetaTerm_standardRowDatum_eq_zero
    (hc : indicatorOne (K := E) A * star (indicatorOne (K := E) A) = 0) (hπ : ReadsAt O A π)
    (σ : p ⊕ n' ≃ n) {z : Matrix p n O}
    (hz : z.map Subtype.val = (adaptedFrame hD hπ).dualL)
    (hy : ¬ ∀ q, y q ∈ integralAdeles (𝓞 E) E) :
    D.thetaTerm T W μ θ θ₀ (a * normOneAutomorphicRestriction W.υ ^ Fintype.card p) b h₄ h₇
        (W.localDatum _ hc hπ (O.standardRowSchwartzBruhat hπ.isOpen hπ.isCompact χ hχ σ z) v)
        (D.adelicUnipotent (j := Units.mk0 W.j W.j_ne_zero) W.star_j c r * D.adelicLevi (m, g₀))
          ξ h = 0 := by
  classical
  -- If the slice at `0` vanishes, then so do all slices by the mixed law.
  by_cases hT0 : (D.homSource T).slice W μ θ θ₀ 0 = 0
  · rw [thetaTerm_def, homSlice_eq_slice_adelicMulVec,
      ← ((D.homSource T).isMixedLaw_slice W μ hθ hθ₀).apply_zero_dataHeisenbergRep_lVec, hT0,
      _root_.zero_apply, map_zero]
  -- Otherwise the slice at `0` maps the vacuum to a multiple `κ` of the vacuum.
  obtain ⟨κ₀, hκ₀⟩ := (isAdapted_homSource D T hD).exists_apply_dataWeilRep_dataVacuum_of_isMixedLaw
    W h₄ h₇ ((D.homSource T).isMixedLaw_slice W μ hθ hθ₀)
  have hκ := hκ₀ 0
  rw [map_one, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply] at hκ
  obtain ⟨e⟩ : Nonempty (n' ≃ p ⊕ n₀) := by
    refine Fintype.card_eq.1 ?_
    have h₁ := Fintype.card_congr σ
    have h₂ := D.card_eq
    simp only [Fintype.card_sum] at h₁ ⊢
    lia
  obtain ⟨u, hu⟩ := (adaptedFrame hD hπ).exists_unit_eq_det_submatrix σ e
  by_cases hπy : ∀ q, π (y q) ∈ O
  · rw [hD.thetaTerm_standardRowDatum W a b h₄ h₇ χ c r m g₀ μ hθ hθ₀ hT0 hκ ξ h hX v hχ hc hπ σ e
      hz hu (y₀ := of fun j i ↦ ⟨π (y (i, j)), hπy (i, j)⟩) (fun _ _ ↦ rfl), ite_eq_right hy,
      zero_mul, mul_zero, mul_zero]
  · -- `π y` is not integral, so the slice of the datum along the frame vanishes.
    let G (M : Matrix n' (p ⊕ n₀) F) : ℂ :=
      if ∀ i j, M i j ∈ O then χ u * O.invExtend χ (M.submatrix id e).det else 0
    rw [hD.thetaTerm_localDatum W μ a b h₄ h₇ hθ hθ₀ hT0 hc hπ hκ _ 0 G c r m g₀ ξ h hX
      (fun M _ ↦ ?_) (fun w ↦ ?_) v, ite_eq_right hy, zero_mul, mul_zero, mul_zero]
    · refine (O.standardRowSchwartzBruhat_apply hπ.isOpen hπ.isCompact χ hχ σ z _).trans
        ((O.standardRowDatum_submatrix_eq_stdDatum χ _ σ e hz hu M).trans ?_)
      rw [IntegralFrame.stdDatum_apply, IntegralFrame.stdDatum_apply]
      by_cases hM : ∀ i j, M i j ∈ O
      · rw [ite_eq_left hM, ite_eq_left hM]
        refine (ite_eq_left (Matrix.mul_apply_mem hM fun i j ↦ ?_)).symm
        rcases j with j | j <;> simp only [fromCols_apply_inl, fromCols_apply_inr,
          IntegralFrame.mem_K, IntegralFrame.mem_I]
      · rw [ite_eq_right hM, ite_eq_right hM]
    · have hG : ¬ ∀ i j, fromCols (of fun i c ↦ π (y (i, c))) (of fun i d ↦ w (i, d)) i j ∈ O :=
        fun hG ↦ hπy fun q ↦ hG q.1 (.inl q.2)
      simp only [G, ite_eq_right hG, ite_self]
      -- The function `0` has the value `0` at `w`.
      rfl

end Row

/-! ### Standard column data -/

section Col

variable {t : p → ℤˣ} {T : FramedHermitianSpace E t}
  (μ : Measure (((p × p → InfiniteAdeleRing E) × (p × p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (p × p)).rationalVectors.range)) [μ.IsAddRightInvariant]
  {θ : W.spaceOfData (pairSigns t s) →L[ℂ] ℂ} {θ₀ : W.spaceOfData (pairSigns t s₀) →L[ℂ] ℂ}
  (hθ : IsLatticeInvariant (V.hom T).rationalVectors θ)
  {ν₀ : Measure (((p × n₀ → InfiniteAdeleRing E) × (p × n₀ → 𝔸ᶠ[E])) ⧸
    (V₀.hom T).rationalVectors.range)}
  [IsFiniteMeasure ν₀] [ν₀.IsAddRightInvariant]
  (hθ₀ : IsThetaFunctional (V₀.hom T).rationalVectors ν₀ θ₀)
  (hT0 : (D.homSource T).slice W μ θ θ₀ 0 ≠ 0)
  (hκ : (D.homSource T).slice W μ θ θ₀ 0 (W.dataVacuum (pairSigns t s)) = κ • W.dataVacuum _)
  (ξ : Matrix p p E) (h : adelicUnitaryGroup E t)
  {x : InfinitePlace E × (p × p) → ℂ} {y : p × p → 𝔸ᶠ[E]}
  (hX : adelicUncurry E p p
    ((((h : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]).1⁻¹ : GL p _) : Matrix p p _) *
        (((T.frame.1⁻¹ : GL p _) : Matrix p p _) * ξ.map (algebraMap E _)) *
          (m.1 : Matrix p p _),
      (((h : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]).2⁻¹ : GL p _) : Matrix p p _) *
        (((T.frame.2⁻¹ : GL p _) : Matrix p p _) * ξ.map (algebraMap E _)) *
          (m.2 : Matrix p p _)) = W.coordEquiv (x, y))
  (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t s)))

include hκ hX in
/-- **The terms of the standard column datum.** Let `D` be a base-adapted splitting of `V` over `V₀`
along `p` with nonzero slice at `0`, let `π` read a set `A` of places disjoint from its conjugate,
let `L^∨` be the last dual rows of the adapted frame over `O`, let `T` have rank `#p`, and let
`Ψ(M) = χ⁻¹(det (L^∨ Mᵀ))` on integral `M` and `0` elsewhere, the transposed standard column datum
of `L^∨`. For a rational matrix `ξ` let `x` be the real and `y` the finite coordinates of
`h⁻¹ x_T⁻¹ ξ m`.

Then the term of `ξ` at `(n(c, r) m(m, g₀), h)`, for the local datum of a Fock vector `v` and `Ψ`
read through `π ∘ conj` at the conjugate places and for the characters `a υ_1^{#p}`, `b`, is the
product of `ψ(½ tr(r ξ* J_T ξ))`, of `b_{#p}(d)⁻¹ |d|^{#p/2}` for `d = det m`, of the constant `κ`
if `y` is integral at all finite places and `0` otherwise, of `χ⁻¹(det (π (conj y)))`, extended by
zero off `O`, and of the value of `θ₀` at the translate by `ϱ(X c* ε₀) ω_{a,b}(g₀, h)`, with
`X = x_T⁻¹ ξ`, of the real insertion `v[x] ⊗ vac` into the vacuum. So the datum at `A` enters only
through a scalar. The constant `κ`, the value `v[x]` and the hypotheses on `θ`, `θ₀` and the
measures are those of `TauCeti.IsotropicSplitting.IsBaseAdapted.thetaTerm_standardRowDatum`. -/
theorem IsBaseAdapted.thetaTerm_standardColDatum
    (hc : indicatorOne (K := E) (conjPlace ⁻¹' A) * star (indicatorOne (K := E) (conjPlace ⁻¹' A))
      = 0) (hπ : ReadsAt O A π) {z : Matrix p n O}
    (hz : z.map Subtype.val = (adaptedFrame hD hπ).dualL)
    {Ψ : LocallyConstant.compactlySupported ℂ (p × n → F) ℂ}
    (hΨ : ∀ M, Ψ.val M = O.standardColDatum χ z (of fun i j ↦ M (j, i))) :
    D.thetaTerm T W μ θ θ₀ (a * normOneAutomorphicRestriction W.υ ^ Fintype.card p) b h₄ h₇
        (W.localDatum _ hc hπ.comp_star Ψ v)
        (D.adelicUnipotent (j := Units.mk0 W.j W.j_ne_zero) W.star_j c r * D.adelicLevi (m, g₀))
          ξ h =
      (adeleAddChar E (⅟2 * (r.1 * (ξᴴ * T.gram * ξ).map (algebraMap E _)).trace,
        ⅟2 * (r.2 * (ξᴴ * T.gram * ξ).map (algebraMap E _)).trace) : ℂ) *
      ((((ofNormOneHom b * W.υ⁻¹ ^ Fintype.card p)
          (IdeleGroup.ofInfiniteIdele (𝓞 E) E (GeneralLinearGroup.det m.1) *
            IdeleGroup.ofFiniteIdele (𝓞 E) E (GeneralLinearGroup.det m.2)) : ℂ)⁻¹ *
        (√((ideleNorm (IdeleGroup.ofInfiniteIdele (𝓞 E) E (GeneralLinearGroup.det m.1) *
          IdeleGroup.ofFiniteIdele (𝓞 E) E (GeneralLinearGroup.det m.2)) : NNReal) : ℝ) : ℂ) ^
            Fintype.card p) *
      ((open scoped Classical in if ∀ q, y q ∈ integralAdeles (𝓞 E) E then κ else 0) *
        (O.invExtend χ (of fun i j ↦ π (star (y (i, j)))).det *
      θ₀ (W.dataHeisenbergRep (pairSigns t s₀) (adelicUncurry E p n₀
          ((((T.frame.1⁻¹ : GL p _) : Matrix p p _) * ξ.map (algebraMap E _)) * c.1ᴴ *
              diagonal (fun i ↦ ((s₀ i : ℤ) : InfiniteAdeleRing E)),
            (((T.frame.2⁻¹ : GL p _) : Matrix p p _) * ξ.map (algebraMap E _)) * c.2ᴴ))
        (W.pairWeilRep s₀ t a b h₄ h₇ (g₀, h) (W.realIntegrated (pairSigns t s₀)
          (((isAdapted_homSource D T hD).mixedModel W h₄ h₇
            ((D.homSource T).isMixedLaw_slice W μ hθ hθ₀) hT0).slice x v)
          (W.dataVacuum (pairSigns t s₀)))))))) := by
  classical
  have : T2Space F := hπ.isEmbedding_lift.t2Space
  -- The slice of the datum in the variable of `Hom(V₀, T)` is constant on integral matrices.
  let d : ℂ := O.invExtend χ (of fun i j ↦ π (star (y (i, j)))).det
  let B : TopologicalSpace.CompactOpens (p × n₀ → F) :=
    ⟨⟨Set.univ.pi fun _ ↦ (O : Set F), isCompact_univ_pi fun _ ↦ hπ.isCompact⟩,
      isOpen_set_pi Set.finite_univ fun _ _ ↦ hπ.isOpen⟩
  let Ψ₀ : LocallyConstant.compactlySupported ℂ (p × n₀ → F) ℂ :=
    ⟨LocallyConstant.compactOpenIndicator B d,
      LocallyConstant.compactOpenIndicator_mem_compactlySupported B d⟩
  have hB (w : p × n₀ → F) : w ∈ B ↔ ∀ q, w q ∈ O := Set.mem_univ_pi
  have hΨ₀ (w : p × n₀ → F) : Ψ₀.val w = if ∀ q, w q ∈ O then d else 0 := by
    split_ifs with hw
    · exact LocallyConstant.compactOpenIndicator_of_mem ((hB w).2 hw) d
    · exact LocallyConstant.compactOpenIndicator_of_notMem (mt (hB w).1 hw) d
  rw [hD.thetaTerm_localDatum W μ a b h₄ h₇ hθ hθ₀ hT0 hc hπ.comp_star hκ Ψ Ψ₀
    (fun M ↦ O.invExtend χ M.toCols₁.det) c r m g₀ ξ h hX (fun M _ ↦ ?_)
    (fun w ↦ by simp only [hΨ₀, d, toCols₁_fromCols, RingHom.comp_apply, starRingEnd_apply]) v,
    W.localDatum_eq_smul_realIntegrated_dataVacuum _ hc hπ.comp_star hΨ₀, map_smul, map_smul,
    map_smul, smul_eq_mul]
  have h_tr : (of fun i j ↦ M j i : Matrix n p F) = Mᵀ := rfl
  rw [hΨ, h_tr, IntegralFrame.stdDatum_apply]
  split_ifs with hM
  · obtain ⟨M₀, rfl⟩ : ∃ M₀ : Matrix p n O, M₀.map Subtype.val = M :=
      exists_map_subtype_val_eq (s := (O : Set F)) hM
    -- `L^∨` read through `π` is the transpose of `K` read through `π ∘ conj`.
    have h_det : ((M₀.map Subtype.val * fromCols (adaptedFrame hD hπ.comp_star).K
        (adaptedFrame hD hπ.comp_star).I).toCols₁).det = ((z * M₀ᵀ).det : O) := by
      have hK : (adaptedFrame hD hπ.comp_star).K = (z.map Subtype.val)ᵀ := by
        rw [hz, adaptedFrame_dualL_eq_transpose hD hπ, transpose_transpose]
      rw [mul_fromCols, toCols₁_fromCols, hK, ← det_transpose (z * M₀ᵀ), transpose_mul,
        transpose_transpose, ← Subring.coe_subtype, RingHom.map_det, RingHom.mapMatrix_apply,
        Matrix.map_mul, transpose_map, Subring.coe_subtype]
    rw [h_det, O.invExtend_coe, ← transpose_map, O.standardColDatum_map]
  · refine O.standardColDatum_eq_zero_of_not_integral χ z fun ⟨M₀, hM₀⟩ ↦ hM fun i j ↦ ?_
    rw [← transpose_apply M, ← hM₀]
    exact (M₀ j i).property

end Col

/-! ### Invariance under the integral finite points -/

section Level

variable {n' : Type*} [Fintype n'] [DecidableEq n'] {s' : n' → ℤˣ} (T : FramedHermitianSpace E s')
  (μ : Measure (((n' × p → InfiniteAdeleRing E) × (n' × p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (n' × p)).rationalVectors.range))
  (θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ) (θ₀ : W.spaceOfData (pairSigns s' s₀) →L[ℂ] ℂ)
  {w : InfinitePlace E → ℤ} {S : Finset (HeightOneSpectrum (𝓞 E))}
  {ψ : (v : S) → (IsLocalRing.ResidueField (v.val.adicCompletionIntegers E))ˣ →* Circle}
  {ν : normOneIdeles (maximalRealSubfield E) E →ₜ* Circle}

variable (D) in
/-- **The terms of the standard row datum are invariant under `K₀`.** Let `ν` be a character of the
norm-one ideles, trivial on the principal ones, with a weight and a tame part on a finite set `S`
that contains no place together with its conjugate. For the characters `ν⁻¹ υ_1^k` and `b`, with any
`k` and `b`, the terms of the local datum of a Fock vector `v` and of the standard row datum of `ν`
at a matrix `z` over `∏_{v ∈ S} 𝒪_v` do not change when `h` is multiplied on the right by an
integral finite point `u ∈ K₀`. No hypothesis on `D`, `θ` or `θ₀` is needed. -/
theorem thetaTerm_standardRowDatum_mul_ofFinite (hν : Φ.HasWeightTamePart w ψ ν)
    (hS : ∀ v ∈ S, v.conjPlace ∉ S)
    (hν₁ : ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → ν x = 1)
    (k : ℕ) (σ : p ⊕ n' ≃ n) (z : Matrix p n (piIntegers E (S : Set (HeightOneSpectrum (𝓞 E)))))
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns s' s)))
    (g : adelicUnitaryGroup E s) (ξ : Matrix n' p E) (h : adelicUnitaryGroup E s')
    {u : finiteAdelicUnitaryGroup E n'} (hu : u ∈ integralAdelicUnitaryGroup E n') :
    D.thetaTerm T W μ θ θ₀
        ((circleNormOneAutomorphicCharacter ν hν₁)⁻¹ * normOneAutomorphicRestriction W.υ ^ k) b
        h₄ h₇ (W.localDatum (pairSigns s' s) (indicatorOne_mul_star_eq_zero_iff.2 hS)
          (readsAt_restrictAt S.finite_toSet) (hν.standardRowDatum hS σ z) v) g ξ
        (h * ofFinite E s' u) =
      D.thetaTerm T W μ θ θ₀
        ((circleNormOneAutomorphicCharacter ν hν₁)⁻¹ * normOneAutomorphicRestriction W.υ ^ k) b
        h₄ h₇ (W.localDatum (pairSigns s' s) (indicatorOne_mul_star_eq_zero_iff.2 hS)
          (readsAt_restrictAt S.finite_toSet) (hν.standardRowDatum hS σ z) v) g ξ h := by
  have h_term := D.thetaTerm_pairWeilRep T W μ θ θ₀
    ((circleNormOneAutomorphicCharacter ν hν₁)⁻¹ * normOneAutomorphicRestriction W.υ ^ k) b h₄ h₇
    (W.localDatum (pairSigns s' s) (indicatorOne_mul_star_eq_zero_iff.2 hS)
      (readsAt_restrictAt S.finite_toSet) (hν.standardRowDatum hS σ z) v) g 1 ξ h (ofFinite E s' u)
  rwa [W.pairWeilRep_ofFinite_localDatum_standardRowDatum_eq_self h₄ h₇ hν hS hν₁ k b σ z hu v,
    mul_one, eq_comm] at h_term

end Level

end IsotropicSplitting

end TauCeti
