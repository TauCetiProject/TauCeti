/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.MixedModel
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Adapted.Vacuum
import TauCeti.Analysis.HeisenbergModel.Fock.Tensor
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FiniteRestriction
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.RealCoordinates.Matrix

/-!
# The real mixed model of an adapted point

Let `D` be an isotropic splitting of a framed hermitian space `V` over `V₀` along `p`, let `T_ξ`,
`ξ ∈ 𝔸^p`, be a family of bounded maps `𝒮(V) → 𝒮(V₀)` with the mixed law of `D` (for instance the
slices), and let `g` be adapted to `t ∈ GL_p(𝔸)`, with `F` the frames of `D` seen from `g` and
scaled by `t`. Write `v ⊗ f` for the real insertion of a Fock vector `v` of the real coordinates
into `f ∈ 𝒮(V)` and `pr_∞ f = e ⊗ f` for the real projection.

Since the real part of `F` is unitary, a real vector is `F` applied to its frame coordinates. The
mixed law in these coordinates and the Gaussian of the real vacuum compute `T_0(ω(g)(ϱ(y) e ⊗ f))`
for every real `y`, which gives a bounded map `L` between the Fock spaces of the real coordinates of
`V` and `V₀` with `T_0(ω(g)(v ⊗ f)) = L v ⊗ T_0(ω(g) pr_∞ f)` and `L e = e`. When `T_0 ≠ 0`, the
maps `v ↦ L(ϱ(Φ(F_l) a) v)` and the real matrices of the blocks of `F` form a mixed model, and in it
`T_{(t⁻¹)* x}(ω(g)(v ⊗ f)) = v[κ⁻¹ x_∞] ⊗ T_{(t⁻¹)*(0, x_f)}(ω(g) pr_∞ f)`: the slices separate into
a real part, read in the mixed model, and a finite part.

## Main definitions

* `TauCeti.IsotropicSplitting.IsAdapted.mixedModel`: the real mixed model of an adapted point.

## Main results

* `TauCeti.IsotropicSplitting.IsAdapted.realVec_eq_adelicMulVec_adelicFramesAt`: a real vector is
  `F` applied to the real vectors of its frame coordinates.
* `TauCeti.IsotropicSplitting.IsAdapted.apply_zero_dataWeilRep_dataHeisenbergRep_realVec_projReal`:
  the mixed law on `ϱ(realVec y) pr_∞ f` in the frame coordinates of `y`.
* `TauCeti.IsotropicSplitting.IsAdapted.exists_apply_zero_dataWeilRep_realIntegrated_eq`: there is
  `L` with `L e = e` and `T_0(ω(g)(v ⊗ f)) = L v ⊗ T_0(ω(g) pr_∞ f)`.
* `TauCeti.IsotropicSplitting.IsAdapted.eq_of_realIntegrated_apply_zero_dataWeilRep_projReal`:
  for `T_0 ≠ 0`, `v` is determined by the vectors `v ⊗ T_0(ω(g) pr_∞ f)`.
* `TauCeti.IsotropicSplitting.IsMixedLaw.apply_dataWeilRep_realIntegrated_of_forall`: for any such
  `L`, `T_{(t⁻¹)* x}(ω(g)(v ⊗ f)) = L(ϱ(Φ(F_l) κ⁻¹ x_∞) v) ⊗ T_{(t⁻¹)*(0, x_f)}(ω(g) pr_∞ f)`.
* `TauCeti.IsotropicSplitting.IsAdapted.apply_dataWeilRep_realIntegrated`,
  `TauCeti.IsotropicSplitting.IsAdapted.apply_zero_dataWeilRep_realIntegrated`: the slices and the
  zero point of `v ⊗ f` in the real mixed model.

## References

Ported from `New.Space.Splitting.IsAdapted.exists_apply_zero_omega_integrated_eq` in
`src/Lib/Weil/MixedModel/RealTheta.lean` and from `New.Exchange.eq_of_integrated_zeroTerm_eq`,
`New.Space.Splitting.IsAdapted.mixedModel`, `New.Exchange.zeroTerm_integrated` and
`New.Exchange.slice_integrated` in `src/Lib/Weil/MixedModel/Slices.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). The source states the mixed model for the
slices at the point `1`; here it holds for every family with the mixed law, nonzero at `0`, at
every adapted point. The equation `L e = e` is added here.
-/

public section
noncomputable section

open Matrix NumberField MeasureTheory
open scoped NumberField.AdeleRing ComplexConjugate

namespace TauCeti

namespace WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  [DecidableEq (InfinitePlace E)] {n n₀ p : Type*} [Fintype n₀] [Fintype p]

/-- For the blocks `M_l`, `M_k`, `M_ι` of an adelic matrix `M` on `(p ⊕ p) ⊕ n₀`, the real vector
of `Φ(M_l) a + Φ(M_ι) w + Φ(M_k) b` is `M` applied to the real vectors of `a`, `b` and `w` placed in
the three blocks. -/
theorem realVec_realMatrix_mulVec_add_add
    (M : Matrix n ((p ⊕ p) ⊕ n₀) (InfiniteAdeleRing E) × Matrix n ((p ⊕ p) ⊕ n₀) 𝔸ᶠ[E])
    (a b : InfinitePlace E × p → ℂ) (w : InfinitePlace E × n₀ → ℂ) :
    W.realVec (Φ.realMatrix (M.1.submatrix id (Sum.inl ∘ Sum.inl)) *ᵥ a +
        Φ.realMatrix (M.1.submatrix id Sum.inr) *ᵥ w +
        Φ.realMatrix (M.1.submatrix id (Sum.inl ∘ Sum.inr)) *ᵥ b) =
      M.adelicMulVec (Sum.elim (Sum.elim (W.realVec a).1 (W.realVec b).1) (W.realVec w).1,
        Sum.elim (Sum.elim (W.realVec a).2 (W.realVec b).2) (W.realVec w).2) := by
  simp only [realVec_apply, map_add, realCoord_realMatrix_mulVec, Prod.adelicMulVec_apply,
    Sum.elim_zero_zero, mulVec_zero]
  congr 1
  ext i : 1
  simp only [Pi.add_apply, mulVec, dotProduct, Fintype.sum_sum_type, submatrix_apply, id,
    Function.comp_apply, Sum.elim_inl, Sum.elim_inr]
  ring

end WeilData

namespace IsotropicSplitting

open WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n₀ p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p]
  {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
  {D : IsotropicSplitting V.gram V₀.gram p} {Φ : CMType E} (W : WeilData Φ)
  {g : adelicUnitaryGroup E s} {t : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]}

/-- **Frame coordinates of a real vector.** For `g` adapted to `t`, let `F` be the frames of `D`
seen from `g` and scaled by `t`, with blocks `F_l`, `F_k`, `F_ι`. A real vector `y` is `F` applied
to the real vectors of its frame coordinates `Φ(F_l)ᴴ y`, `Φ(F_k)ᴴ y` and `Φ(F_ι)ᴴ y`. -/
theorem IsAdapted.realVec_eq_adelicMulVec_adelicFramesAt (hg : D.IsAdapted g t)
    [DecidableEq (InfinitePlace E)] (y : InfinitePlace E × n → ℂ) :
    W.realVec y = (D.adelicFramesAt g t).adelicMulVec
      (Sum.elim (Sum.elim
          (W.realVec (Φ.realMatrix
            ((D.adelicFramesAt g t).1.submatrix id (Sum.inl ∘ Sum.inl))ᴴ *ᵥ y)).1
          (W.realVec (Φ.realMatrix
            ((D.adelicFramesAt g t).1.submatrix id (Sum.inl ∘ Sum.inr))ᴴ *ᵥ y)).1)
          (W.realVec (Φ.realMatrix ((D.adelicFramesAt g t).1.submatrix id Sum.inr)ᴴ *ᵥ y)).1,
        Sum.elim (Sum.elim
          (W.realVec (Φ.realMatrix
            ((D.adelicFramesAt g t).1.submatrix id (Sum.inl ∘ Sum.inl))ᴴ *ᵥ y)).2
          (W.realVec (Φ.realMatrix
            ((D.adelicFramesAt g t).1.submatrix id (Sum.inl ∘ Sum.inr))ᴴ *ᵥ y)).2)
          (W.realVec (Φ.realMatrix ((D.adelicFramesAt g t).1.submatrix id Sum.inr)ᴴ *ᵥ y)).2) := by
  have h_card : Fintype.card n = Fintype.card ((p ⊕ p) ⊕ n₀) := by
    rw [D.card_eq, Fintype.card_sum, Fintype.card_sum]
    ring
  have h_one : (D.adelicFramesAt g t).1 * (D.adelicFramesAt g t).1ᴴ = 1 :=
    (mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq h_card.symm)).1
      (isAdapted_iff.1 hg).conjTranspose_mul_self
  -- `y = Φ(F_∞) Φ(F_∞)ᴴ y`, and the coordinates `Φ(F_∞)ᴴ y` split into the three blocks
  conv_lhs => rw [← one_mulVec y, ← CMType.realMatrix_one, ← h_one, CMType.realMatrix_mul,
    ← mulVec_mulVec, realVec_realMatrix_mulVec W (D.adelicFramesAt g t)]
  congr 1
  ext ((i | i) | i) : 2 <;> simp only [realVec_apply, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply]
  all_goals
    funext w
    simp only [realCoord_apply, CMType.realMatrix_mulVec_apply, conjTranspose_apply,
      submatrix_apply, id, Function.comp_apply]

variable {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  {T : ((p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) → W.spaceOfData s →L[ℂ] W.spaceOfData s₀}
  [DecidableEq (InfinitePlace E)]

include h₄ h₇ in
/-- If `T` has the mixed law of `D`, `g` is adapted to `t` and `T_0 ≠ 0`, then a Fock vector `v`
is determined by the vectors `v ⊗ T_0(ω(g) pr_∞ f)`, `f ∈ 𝒮(V)`. -/
theorem IsAdapted.eq_of_realIntegrated_apply_zero_dataWeilRep_projReal (hT : D.IsMixedLaw W T)
    (hg : D.IsAdapted g t) (hT0 : T 0 ≠ 0)
    {v v' : Fock.FockSpace (Fock.blockSign (InfinitePlace E) s₀)}
    (h : ∀ f, W.realIntegrated s₀ v (T 0 (W.dataWeilRep s h₄ h₇ g (W.projReal s f))) =
      W.realIntegrated s₀ v' (T 0 (W.dataWeilRep s h₄ h₇ g (W.projReal s f)))) :
    v = v' := by
  obtain ⟨c, hc⟩ := hg.exists_apply_dataWeilRep_dataVacuum_of_isMixedLaw W h₄ h₇ hT
  have hc0 := hT.ne_zero_of_apply_dataWeilRep_dataVacuum W h₄ h₇ hT0 hc
  have h_vac : T 0 (W.dataWeilRep s h₄ h₇ g (W.projReal s (W.dataVacuum s))) =
      c • W.dataVacuum s₀ := by
    have h0 : W.adelicVacuum p 0 = 1 := by
      rw [← W.dataVacuum_apply (1 : p → ℤˣ), dataVacuum_eq, ReproducingModel.vacuum_apply_zero]
    rw [projReal_dataVacuum, hc, Prod.adelicMulVec_apply, Prod.fst_zero, Prod.snd_zero,
      mulVec_zero, mulVec_zero, Prod.mk_zero_zero, h0, norm_one, Complex.ofReal_one, one_pow,
      mul_one]
  refine sub_eq_zero.1 (W.eq_zero_of_realIntegrated_eq_zero s₀ (f := c • W.dataVacuum s₀) ?_ ?_)
  · rw [map_smul, projReal_dataVacuum]
    exact smul_ne_zero hc0 (W.dataVacuum_ne_zero s₀)
  · rw [map_sub, ← h_vac]
    exact sub_eq_zero.2 (h _)

include h₄ h₇ in
/-- **The mixed law on the real projection.** Let `T` have the mixed law of `D`, let `g` be adapted
to `t`, and let `c = Φ(F_l)ᴴ y`, `b = Φ(F_k)ᴴ y` and `w = Φ(F_ι)ᴴ y` be the frame coordinates of a
real vector `y`. Then
`T_0(ω(g) ϱ(realVec y) pr_∞ f) = β₁(c, b) e(c)² · ϱ(realVec w) pr_∞(T_0(ω(g) pr_∞ f))`, for the
Gaussian `e`. -/
theorem IsAdapted.apply_zero_dataWeilRep_dataHeisenbergRep_realVec_projReal
    (hT : D.IsMixedLaw W T) (hg : D.IsAdapted g t) (y : InfinitePlace E × n → ℂ)
    (f : W.spaceOfData s) :
    T 0 (W.dataWeilRep s h₄ h₇ g (W.dataHeisenbergRep s (W.realVec y) (W.projReal s f))) =
      (Fock.heisenbergDatum 1
          (Φ.realMatrix ((D.adelicFramesAt g t).1.submatrix id (Sum.inl ∘ Sum.inl))ᴴ *ᵥ y)
          (Φ.realMatrix ((D.adelicFramesAt g t).1.submatrix id (Sum.inl ∘ Sum.inr))ᴴ *ᵥ y) *
        Fock.gaussian _
          (Φ.realMatrix ((D.adelicFramesAt g t).1.submatrix id (Sum.inl ∘ Sum.inl))ᴴ *ᵥ y) ^ 2) •
        W.dataHeisenbergRep s₀
          (W.realVec (Φ.realMatrix ((D.adelicFramesAt g t).1.submatrix id Sum.inr)ᴴ *ᵥ y))
          (W.projReal s₀ (T 0 (W.dataWeilRep s h₄ h₇ g (W.projReal s f)))) := by
  have h_law := hT.apply_dataWeilRep_dataHeisenbergRep_adelicFramesAt D g t W h₄ h₇ 0
    (W.realVec (Φ.realMatrix ((D.adelicFramesAt g t).1.submatrix id (Sum.inl ∘ Sum.inl))ᴴ *ᵥ y))
    (W.realVec (Φ.realMatrix ((D.adelicFramesAt g t).1.submatrix id (Sum.inl ∘ Sum.inr))ᴴ *ᵥ y))
    (W.realVec (Φ.realMatrix ((D.adelicFramesAt g t).1.submatrix id Sum.inr)ᴴ *ᵥ y))
    (W.projReal s f)
  rw [← hg.realVec_eq_adelicMulVec_adelicFramesAt W, zero_add, zero_add,
    hg.apply_dataWeilRep_projReal_eq_smul W h₄ h₇ hT, adelicHeisenbergDatum_realVec,
    Fock.blockSign_one, map_smul, smul_smul] at h_law
  simpa only [Prod.adelicMulVec_apply, Prod.fst_zero, Prod.snd_zero, mulVec_zero,
    Prod.mk_zero_zero] using h_law

include h₄ h₇ in
/-- **The real insertion under a mixed law.** If `T` has the mixed law of `D` and `g` is adapted
to `t`, there is a bounded map `L` between the Fock spaces of the real coordinates of `V` and `V₀`
with `L e = e` and `T_0(ω(g)(v ⊗ f)) = L v ⊗ T_0(ω(g) pr_∞ f)` for all `v` and `f`. -/
theorem IsAdapted.exists_apply_zero_dataWeilRep_realIntegrated_eq (hT : D.IsMixedLaw W T)
    (hg : D.IsAdapted g t) :
    ∃ L : Fock.FockSpace (Fock.blockSign (InfinitePlace E) s) →L[ℂ]
        Fock.FockSpace (Fock.blockSign (InfinitePlace E) s₀),
      L ReproducingModel.vacuum = ReproducingModel.vacuum ∧
      ∀ v f, T 0 (W.dataWeilRep s h₄ h₇ g (W.realIntegrated s v f)) =
        W.realIntegrated s₀ (L v) (T 0 (W.dataWeilRep s h₄ h₇ g (W.projReal s f))) := by
  by_cases hT0 : T 0 = 0
  · refine ⟨(ReproducingModel.innerSL ReproducingModel.vacuum).smulRight
      ReproducingModel.vacuum, ?_, fun v f ↦ by simp [hT0]⟩
    rw [ContinuousLinearMap.smulRight_apply, ReproducingModel.innerSL_vacuum,
      ReproducingModel.vacuum_apply_zero, one_smul]
  -- `ϱ(y) e ↦ T_0(ω(g) ϱ(realVec y) pr_∞ f)`: write `y = F(c, b, w)` in the frames `F` seen from
  -- `g`; the mixed law and the Gaussian of the real vacuum give the image `K y ⊗ T_0(ω(g) pr_∞ f)`.
  set F := D.adelicFramesAt g t
  set c : (InfinitePlace E × n → ℂ) → InfinitePlace E × p → ℂ :=
    fun y ↦ Φ.realMatrix (F.1.submatrix id (Sum.inl ∘ Sum.inl))ᴴ *ᵥ y
  set b : (InfinitePlace E × n → ℂ) → InfinitePlace E × p → ℂ :=
    fun y ↦ Φ.realMatrix (F.1.submatrix id (Sum.inl ∘ Sum.inr))ᴴ *ᵥ y
  set w : (InfinitePlace E × n → ℂ) → InfinitePlace E × n₀ → ℂ :=
    fun y ↦ Φ.realMatrix (F.1.submatrix id Sum.inr)ᴴ *ᵥ y
  set K : (InfinitePlace E × n → ℂ) → Fock.FockSpace (Fock.blockSign (InfinitePlace E) s₀) :=
    fun y ↦ (Fock.heisenbergDatum 1 (c y) (b y) * Fock.gaussian _ (c y) ^ 2) •
      ReproducingModel.heisenbergRep (w y) ReproducingModel.vacuum
  have hK : Continuous K :=
    (((Fock.heisenbergDatum 1).continuous_apply_apply (by fun_prop) (by fun_prop)).mul
      ((Fock.continuous_gaussian.comp (by fun_prop : Continuous c)).pow 2)).smul
      (ReproducingModel.heisenbergRep.continuous_apply_apply (by fun_prop) continuous_const)
  have hKC (y) : ‖K y‖ ≤
      ‖(ReproducingModel.vacuum : Fock.FockSpace (Fock.blockSign (InfinitePlace E) s₀))‖ := by
    rw [norm_smul, HeisenbergDatum.Representation.norm_apply, norm_mul, HeisenbergDatum.norm_apply,
      one_mul, norm_pow, Fock.norm_gaussian]
    refine mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (Real.exp_nonneg _)
      (Real.exp_le_one_iff.2 ?_))
    have := Finset.sum_nonneg fun q (_ : q ∈ Finset.univ) ↦ sq_nonneg ‖c y q‖
    linarith
  obtain ⟨L, hL⟩ := ReproducingModel.exists_lift
    (β := Fock.heisenbergDatum (Fock.blockSign (InfinitePlace E) s))
    (μ := Fock.measure (InfinitePlace E × n)) (e := Fock.gaussian (InfinitePlace E × n))
    (Y := W.spaceOfData s₀) hK hKC
  have h_eq (v f) : T 0 (W.dataWeilRep s h₄ h₇ g (W.realIntegrated s v f)) =
      W.realIntegrated s₀ (L v) (T 0 (W.dataWeilRep s h₄ h₇ g (W.projReal s f))) := by
    refine (hL ((W.realIntegrated s₀).flip (T 0 (W.dataWeilRep s h₄ h₇ g (W.projReal s f))))
      (T 0 ∘L W.dataWeilRep s h₄ h₇ g ∘L (W.realIntegrated s).flip f) (fun y ↦ ?_) v).symm
    simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply, K]
    rw [realIntegrated_heisenbergRep, ← projReal_apply,
      hg.apply_zero_dataWeilRep_dataHeisenbergRep_realVec_projReal W h₄ h₇ hT, map_smul,
      smul_apply, realIntegrated_heisenbergRep, ← projReal_apply]
  refine ⟨L, hg.eq_of_realIntegrated_apply_zero_dataWeilRep_projReal W h₄ h₇ hT hT0 fun f ↦ ?_,
    h_eq⟩
  -- `T_0(ω(g) pr_∞ f)` is fixed by `pr_∞`, the real vacuum law at `a = 0`
  have h_fix := hg.apply_dataWeilRep_projReal_eq_smul W h₄ h₇ hT 0 f
  simp only [realVec_zero, Prod.adelicMulVec_apply, Prod.fst_zero, Prod.snd_zero, mulVec_zero,
    Prod.mk_zero_zero, Fock.gaussian_zero, one_pow, one_smul] at h_fix
  rw [← h_eq, ← projReal_apply, ← projReal_apply, ← h_fix]

include h₄ h₇ in
/-- **Slices of a real insertion.** Let `T` have the mixed law of `D`, let `g ∈ G(s)` and
`t ∈ GL_p(𝔸)`, and let `L` be a map with `T_0(ω(g)(v ⊗ f)) = L v ⊗ T_0(ω(g) pr_∞ f)` for all `v`
and `f`. For `x ∈ 𝔸^p` with real coordinates `a = κ⁻¹ x_∞`,
`T_{(t⁻¹)* x}(ω(g)(v ⊗ f)) = L(ϱ(Φ(F_l) a) v) ⊗ T_{(t⁻¹)*(0, x_f)}(ω(g) pr_∞ f)`, where `F_l` is the
`l`-block of the frames of `D` seen from `g` and scaled by `t`. -/
theorem IsMixedLaw.apply_dataWeilRep_realIntegrated_of_forall (hT : D.IsMixedLaw W T)
    {L : Fock.FockSpace (Fock.blockSign (InfinitePlace E) s) →L[ℂ]
        Fock.FockSpace (Fock.blockSign (InfinitePlace E) s₀)}
    (hL : ∀ v f, T 0 (W.dataWeilRep s h₄ h₇ g (W.realIntegrated s v f)) =
        W.realIntegrated s₀ (L v) (T 0 (W.dataWeilRep s h₄ h₇ g (W.projReal s f))))
    (x : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E]))
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) s)) (f : W.spaceOfData s) :
    T (((↑t.1⁻¹ : Matrix p p (InfiniteAdeleRing E))ᴴ, (↑t.2⁻¹ : Matrix p p 𝔸ᶠ[E])ᴴ).adelicMulVec x)
        (W.dataWeilRep s h₄ h₇ g (W.realIntegrated s v f)) =
      W.realIntegrated s₀ (L (ReproducingModel.heisenbergRep
          (Φ.realMatrix ((D.adelicFramesAt g t).1.submatrix id (Sum.inl ∘ Sum.inl)) *ᵥ
            W.realCoord.symm x.1) v))
        (T (((↑t.1⁻¹ : Matrix p p (InfiniteAdeleRing E))ᴴ,
          (↑t.2⁻¹ : Matrix p p 𝔸ᶠ[E])ᴴ).adelicMulVec (0, x.2))
            (W.dataWeilRep s h₄ h₇ g (W.projReal s f))) := by
  set F := D.adelicFramesAt g t
  set tInv := ((↑t.1⁻¹ : Matrix p p (InfiniteAdeleRing E))ᴴ, (↑t.2⁻¹ : Matrix p p 𝔸ᶠ[E])ᴴ)
  set a := W.realCoord.symm x.1
  -- moving `ϱ(F(a', 0, 0))` out of `ω(g)` translates the index by `a'`
  have h_move (ξ a' : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) (h : W.spaceOfData s) :
      T (tInv.adelicMulVec ξ) (W.dataWeilRep s h₄ h₇ g (W.dataHeisenbergRep s
        (F.adelicMulVec (Sum.elim (Sum.elim a'.1 0) 0, Sum.elim (Sum.elim a'.2 0) 0)) h)) =
      T (tInv.adelicMulVec (ξ + a')) (W.dataWeilRep s h₄ h₇ g h) := by
    simpa only [Prod.fst_zero, Prod.snd_zero, HeisenbergDatum.apply_zero, one_smul,
      HeisenbergDatum.Representation.zero_apply] using
      hT.apply_dataWeilRep_dataHeisenbergRep_adelicFramesAt D g t W h₄ h₇ ξ a' 0 0 h
  have hx : x = (0, x.2) + W.realVec a := by
    rw [realVec_apply, Prod.mk_add_mk, zero_add, add_zero, ContinuousAddEquiv.apply_symm_apply]
  have h_real : W.realVec (Φ.realMatrix (F.1.submatrix id (Sum.inl ∘ Sum.inl)) *ᵥ a) =
      F.adelicMulVec (Sum.elim (Sum.elim (W.realVec a).1 0) 0,
        Sum.elim (Sum.elim (W.realVec a).2 0) 0) := by
    simpa only [mulVec_zero, add_zero, realVec_zero, Prod.fst_zero, Prod.snd_zero] using
      W.realVec_realMatrix_mulVec_add_add F a 0 0
  -- the finite translate `X = F((0, x_f), 0, 0)` has real part `0`, so it acts on `f` only
  set X := F.adelicMulVec (Sum.elim (Sum.elim (0, x.2).1 0) 0, Sum.elim (Sum.elim (0, x.2).2 0) 0)
  have hX (u : Fock.FockSpace (Fock.blockSign (InfinitePlace E) s)) (h : W.spaceOfData s) :
      W.dataHeisenbergRep s X (W.realIntegrated s u h) =
        W.realIntegrated s u (W.dataHeisenbergRep s (0, X.2) h) := by
    have hX1 : X.1 = 0 := by
      simp only [X, Prod.adelicMulVec_apply, Sum.elim_zero_zero, mulVec_zero]
    rw [dataHeisenbergRep_realIntegrated, hX1, map_zero, HeisenbergDatum.Representation.zero_apply]
  have h_fin := h_move 0 (0, x.2)
  have h0 : tInv.adelicMulVec 0 = 0 := by
    simp only [Prod.adelicMulVec_apply, Prod.fst_zero, Prod.snd_zero, mulVec_zero,
      Prod.mk_zero_zero]
  rw [zero_add, h0] at h_fin
  conv_lhs => rw [hx]
  rw [← h_move, ← h_real, ← realIntegrated_heisenbergRep, ← h_fin, hX, hL, projReal_apply,
    projReal_apply, ← hX, h_fin]

include h₄ h₇ in
/-- The slices of a real insertion at real points: under the hypotheses of
`IsMixedLaw.apply_dataWeilRep_realIntegrated_of_forall`,
`T_{(t⁻¹)* realVec(a)}(ω(g)(v ⊗ f)) = L(ϱ(Φ(F_l) a) v) ⊗ T_0(ω(g) pr_∞ f)`. -/
theorem IsMixedLaw.apply_dataWeilRep_realVec_realIntegrated (hT : D.IsMixedLaw W T)
    (t : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E])
    {L : Fock.FockSpace (Fock.blockSign (InfinitePlace E) s) →L[ℂ]
        Fock.FockSpace (Fock.blockSign (InfinitePlace E) s₀)}
    (hL : ∀ v f, T 0 (W.dataWeilRep s h₄ h₇ g (W.realIntegrated s v f)) =
        W.realIntegrated s₀ (L v) (T 0 (W.dataWeilRep s h₄ h₇ g (W.projReal s f))))
    (a : InfinitePlace E × p → ℂ) (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) s))
    (f : W.spaceOfData s) :
    T (((↑t.1⁻¹ : Matrix p p (InfiniteAdeleRing E))ᴴ, (↑t.2⁻¹ : Matrix p p 𝔸ᶠ[E])ᴴ).adelicMulVec
        (W.realVec a)) (W.dataWeilRep s h₄ h₇ g (W.realIntegrated s v f)) =
      W.realIntegrated s₀ (L (ReproducingModel.heisenbergRep
          (Φ.realMatrix ((D.adelicFramesAt g t).1.submatrix id (Sum.inl ∘ Sum.inl)) *ᵥ a) v))
        (T 0 (W.dataWeilRep s h₄ h₇ g (W.projReal s f))) := by
  have h := hT.apply_dataWeilRep_realIntegrated_of_forall W h₄ h₇ (t := t) hL (W.realVec a) v f
  have h_real : W.realCoord.symm (W.realVec a).1 = a := by
    rw [realVec_apply, ContinuousAddEquiv.symm_apply_apply]
  have h_fin : ((↑t.1⁻¹ : Matrix p p (InfiniteAdeleRing E))ᴴ,
      (↑t.2⁻¹ : Matrix p p 𝔸ᶠ[E])ᴴ).adelicMulVec (0, (W.realVec a).2) = 0 := by
    rw [realVec_apply, Prod.adelicMulVec_apply, mulVec_zero, mulVec_zero, Prod.mk_zero_zero]
  rwa [h_real, h_fin] at h

include h₄ h₇ in
/-- **The real mixed model of an adapted point.** Let `T` have the mixed law of `D`, `T_0 ≠ 0`, and
let `g` be adapted to `t`, with `F` the frames of `D` seen from `g` and scaled by `t`. The real
matrices `Φ(F_l)`, `Φ(F_k)`, `Φ(F_ι)` of the blocks of `F` and the maps `v ↦ L(ϱ(Φ(F_l) a) v)`, with
`L` as in `IsAdapted.exists_apply_zero_dataWeilRep_realIntegrated_eq`, form a mixed model from the
Fock space of the real coordinates of `V` to that of `V₀`. -/
def IsAdapted.mixedModel (hT : D.IsMixedLaw W T) (hg : D.IsAdapted g t) (hT0 : T 0 ≠ 0) :
    Fock.MixedModel (InfinitePlace E × p) (Fock.blockSign (InfinitePlace E) s)
      (Fock.blockSign (InfinitePlace E) s₀) where
  L := Φ.realMatrix ((D.adelicFramesAt g t).1.submatrix id (Sum.inl ∘ Sum.inl))
  K := Φ.realMatrix ((D.adelicFramesAt g t).1.submatrix id (Sum.inl ∘ Sum.inr))
  I := Φ.realMatrix ((D.adelicFramesAt g t).1.submatrix id Sum.inr)
  slice a := (hg.exists_apply_zero_dataWeilRep_realIntegrated_eq W h₄ h₇ hT).choose ∘L
    ReproducingModel.heisenbergRep
      (Φ.realMatrix ((D.adelicFramesAt g t).1.submatrix id (Sum.inl ∘ Sum.inl)) *ᵥ a)
  exists_decomp := by
    refine ⟨Φ.realMatrix ((D.adelicFramesAt g t).1.submatrix id (Sum.inl ∘ Sum.inl))ᴴ,
      Φ.realMatrix ((D.adelicFramesAt g t).1.submatrix id Sum.inr)ᴴ,
      Φ.realMatrix ((D.adelicFramesAt g t).1.submatrix id (Sum.inl ∘ Sum.inr))ᴴ, fun y ↦ ?_⟩
    have h := (W.realVec_realMatrix_mulVec_add_add (D.adelicFramesAt g t) _ _ _).trans
      (hg.realVec_eq_adelicMulVec_adelicFramesAt W y).symm
    rw [realVec_apply, realVec_apply] at h
    exact W.realCoord.injective (congrArg Prod.fst h)
  slice_heisenbergRep a a' w b v := by
    obtain ⟨-, hL⟩ := (hg.exists_apply_zero_dataWeilRep_realIntegrated_eq W h₄ h₇ hT).choose_spec
    refine hg.eq_of_realIntegrated_apply_zero_dataWeilRep_projReal W h₄ h₇ hT hT0 fun f ↦ ?_
    rw [ContinuousLinearMap.comp_apply, ← hT.apply_dataWeilRep_realVec_realIntegrated W h₄ h₇ t hL,
      realIntegrated_heisenbergRep, realVec_realMatrix_mulVec_add_add,
      hT.apply_dataWeilRep_dataHeisenbergRep_adelicFramesAt, ← realVec_add, ← realVec_add,
      hT.apply_dataWeilRep_realVec_realIntegrated W h₄ h₇ t hL, ← realIntegrated_heisenbergRep,
      adelicHeisenbergDatum_realVec, Fock.blockSign_one, map_smul, smul_apply,
      ContinuousLinearMap.comp_apply, two_nsmul, add_assoc]
  slice_vacuum a := by
    obtain ⟨-, hL⟩ := (hg.exists_apply_zero_dataWeilRep_realIntegrated_eq W h₄ h₇ hT).choose_spec
    refine hg.eq_of_realIntegrated_apply_zero_dataWeilRep_projReal W h₄ h₇ hT hT0 fun f ↦ ?_
    rw [ContinuousLinearMap.comp_apply, ← hT.apply_dataWeilRep_realVec_realIntegrated W h₄ h₇ t hL,
      ← projReal_apply, hg.apply_dataWeilRep_projReal_eq_smul W h₄ h₇ hT, map_smul, smul_apply,
      projReal_apply, Fock.gaussian_eq_exp_star_dotProduct, sq, ← Complex.exp_add, add_halves]

/-- The directions of the real mixed model that translate the argument are the real matrix of
the `l`-block of the frames seen from `g`. -/
@[simp]
theorem IsAdapted.mixedModel_L (hT : D.IsMixedLaw W T) (hg : D.IsAdapted g t) (hT0 : T 0 ≠ 0) :
    (hg.mixedModel W h₄ h₇ hT hT0).L =
      Φ.realMatrix ((D.adelicFramesAt g t).1.submatrix id (Sum.inl ∘ Sum.inl)) :=
  (rfl)

/-- The directions of the real mixed model that multiply by a character are the real matrix of
the `k`-block of the frames seen from `g`. -/
@[simp]
theorem IsAdapted.mixedModel_K (hT : D.IsMixedLaw W T) (hg : D.IsAdapted g t) (hT0 : T 0 ≠ 0) :
    (hg.mixedModel W h₄ h₇ hT hT0).K =
      Φ.realMatrix ((D.adelicFramesAt g t).1.submatrix id (Sum.inl ∘ Sum.inr)) :=
  (rfl)

/-- The directions of the real mixed model that act on the values are the real matrix of the
core block of the frames seen from `g`. -/
@[simp]
theorem IsAdapted.mixedModel_I (hT : D.IsMixedLaw W T) (hg : D.IsAdapted g t) (hT0 : T 0 ≠ 0) :
    (hg.mixedModel W h₄ h₇ hT hT0).I =
      Φ.realMatrix ((D.adelicFramesAt g t).1.submatrix id Sum.inr) :=
  (rfl)

/-- The value of the real mixed model at `a` is `v ↦ L(ϱ(Φ(F_l) a) v)`. -/
theorem IsAdapted.mixedModel_slice (hT : D.IsMixedLaw W T) (hg : D.IsAdapted g t) (hT0 : T 0 ≠ 0)
    (a : InfinitePlace E × p → ℂ) :
    (hg.mixedModel W h₄ h₇ hT hT0).slice a =
      (hg.exists_apply_zero_dataWeilRep_realIntegrated_eq W h₄ h₇ hT).choose ∘L
        ReproducingModel.heisenbergRep
          (Φ.realMatrix ((D.adelicFramesAt g t).1.submatrix id (Sum.inl ∘ Sum.inl)) *ᵥ a) :=
  (rfl)

/-- **Slices in the real mixed model.** Let `T` have the mixed law of `D`, `T_0 ≠ 0`, and let `g`
be adapted to `t`. For `x ∈ 𝔸^p` with real coordinates `a = κ⁻¹ x_∞`,
`T_{(t⁻¹)* x}(ω(g)(v ⊗ f)) = v[a] ⊗ T_{(t⁻¹)*(0, x_f)}(ω(g) pr_∞ f)`, where `v[a]` is the value at
`a` of `v` in the real mixed model of `g`. -/
theorem IsAdapted.apply_dataWeilRep_realIntegrated (hT : D.IsMixedLaw W T) (hg : D.IsAdapted g t)
    (hT0 : T 0 ≠ 0) (x : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E]))
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) s)) (f : W.spaceOfData s) :
    T (((↑t.1⁻¹ : Matrix p p (InfiniteAdeleRing E))ᴴ, (↑t.2⁻¹ : Matrix p p 𝔸ᶠ[E])ᴴ).adelicMulVec x)
        (W.dataWeilRep s h₄ h₇ g (W.realIntegrated s v f)) =
      W.realIntegrated s₀ ((hg.mixedModel W h₄ h₇ hT hT0).slice (W.realCoord.symm x.1) v)
        (T (((↑t.1⁻¹ : Matrix p p (InfiniteAdeleRing E))ᴴ,
          (↑t.2⁻¹ : Matrix p p 𝔸ᶠ[E])ᴴ).adelicMulVec (0, x.2))
            (W.dataWeilRep s h₄ h₇ g (W.projReal s f))) := by
  simp only [mixedModel_slice, ContinuousLinearMap.comp_apply]
  exact hT.apply_dataWeilRep_realIntegrated_of_forall W h₄ h₇
    (hg.exists_apply_zero_dataWeilRep_realIntegrated_eq W h₄ h₇ hT).choose_spec.2 x v f

/-- **The zero point in the real mixed model.** Let `T` have the mixed law of `D`, `T_0 ≠ 0`, and
let `g` be adapted to `t`. Then `T_0(ω(g)(v ⊗ f)) = v[0] ⊗ T_0(ω(g) pr_∞ f)`, where `v[0]` is the
value at `0` of `v` in the real mixed model of `g`. -/
theorem IsAdapted.apply_zero_dataWeilRep_realIntegrated (hT : D.IsMixedLaw W T)
    (hg : D.IsAdapted g t) (hT0 : T 0 ≠ 0)
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) s)) (f : W.spaceOfData s) :
    T 0 (W.dataWeilRep s h₄ h₇ g (W.realIntegrated s v f)) =
      W.realIntegrated s₀ ((hg.mixedModel W h₄ h₇ hT hT0).slice 0 v)
        (T 0 (W.dataWeilRep s h₄ h₇ g (W.projReal s f))) := by
  simpa only [Prod.adelicMulVec_apply, Prod.fst_zero, Prod.snd_zero, mulVec_zero,
    Prod.mk_zero_zero, map_zero] using hg.apply_dataWeilRep_realIntegrated W h₄ h₇ hT hT0 0 v f

end IsotropicSplitting

end TauCeti
