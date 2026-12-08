/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.LerayProjection.BesselPotential
public import TauCeti.Analysis.Sobolev.BesselPotential.Algebra.Smul
public import TauCeti.Analysis.Sobolev.BesselPotential.Complexification
public import TauCeti.Analysis.Sobolev.BesselPotential.FourierTruncation
public import TauCeti.Analysis.Sobolev.BesselPotential.Operator
public import TauCeti.Analysis.Sobolev.BesselPotential.ZeroAtInfty
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.Fourier.Postcomposition
import TauCeti.Analysis.PDE.Incompressible.EnergyEstimate
import TauCeti.Analysis.PDE.Incompressible.LerayProjection.Basic
import TauCeti.Analysis.PDE.Incompressible.LerayProjection.Complex
import TauCeti.Analysis.PDE.Incompressible.Solenoidal
import TauCeti.Analysis.Sobolev.BesselPotential.Duality
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Basic

/-!
# Real fields, the convective term and the energy estimate in `Hˢ`

Velocity fields `u : E → E` are handled in the Hilbert Bessel-potential spaces `Hˢ(E; E_ℂ)` of
their complexifications, `E_ℂ = WithLp 2 (Complexification E)`. This file provides the operators of
the Fourier-truncated Euler and Navier–Stokes equations that are not Fourier multipliers.

**Real fields.** Complex conjugation of the values is a real-linear isometric involution of
`Hˢ(E; E_ℂ)` (`BesselPotentialSpace.complexConjCLM`), antiunitary for the inner product. The real
part `R u = (u + ū) / 2` (`BesselPotentialSpace.complexRealPartCLM`) is a projection, symmetric for
the real inner product `Re ⟪·, ·⟫`. A field fixed by conjugation has a real continuous
representative
(`BesselPotentialSpace.toZeroAtInfty_eq_complexificationOfReal_of_complexConjCLM_eq`). The Leray
projection, the Fourier truncations and the truncated Laplacian commute with conjugation.

**Solenoidal fields.** If the Leray projection fixes `u ∈ Hˢ`, `s > d / 2 + 1`, its real
continuous representative is divergence-free
(`BesselPotentialSpace.trace_fderiv_eq_zero_of_lerayProjectionCLM_eq_self`).

**The convective term.** For `s > d / 2`, `(u · ∇) v = ∑ᵢ uᵢ ∂ᵢ v` is a continuous bilinear map
`Hˢ × H^{s+1} → Hˢ` (`BesselPotentialSpace.convectiveCLM`). For real fields with continuous
representatives `U` and `V` it is the complexification of `x ↦ ∇V(x) U(x)`
(`BesselPotentialSpace.coeFn_inclusionLp_convectiveCLM_ae_eq`), so it is real
(`BesselPotentialSpace.complexConjCLM_convectiveCLM`).

**The energy estimate.** For a real band-limited field `u ∈ Hˢ`, `s > d / 2 + 1`, with continuous
representative `U` that is divergence-free and has `‖∇U‖ ≤ K`, the lift `P_N u ∈ H^{s+1}` of `u` and
the Kato–Ponce commutator estimate give
`|Re ⟪(u · ∇) u, u⟫_{Hˢ}| ≤ C K ‖u‖²_{Hˢ}` with `C` independent of `N`
(`BesselPotentialSpace.exists_abs_re_inner_convectiveCLM_le`).

## References

* T. Kato and G. Ponce, *Commutator estimates and the Euler and Navier–Stokes equations*, Comm.
  Pure Appl. Math. **41** (1988), 891–907.
* A. J. Majda and A. L. Bertozzi, *Vorticity and Incompressible Flow*, Cambridge University Press,
  2002, Section 3.2.
-/

public section

noncomputable section

open MeasureTheory Module WithLp TemperedDistribution
open FourierTransform
open scoped BesselPotentialSpace InnerProductSpace ComplexConjugate ENNReal NNReal

/-! ### Complex conjugation on the complexification -/

namespace TauCeti

section Conj

variable (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Complex conjugation on the Hilbert-space complexification, as a semilinear map. -/
private def complexificationConjₗ :
    WithLp 2 (Complexification X) →ₗ⋆[ℂ] WithLp 2 (Complexification X) where
  toFun z := toLp 2 (Complexification.conj X z.ofLp)
  map_add' z w := by simp only [ofLp_add, map_add, toLp_add]
  map_smul' c z := by simp only [ofLp_smul, map_smulₛₗ, toLp_smul]

private theorem norm_complexificationConjₗ (z : WithLp 2 (Complexification X)) :
    ‖complexificationConjₗ X z‖ = ‖z‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), complexification_norm_sq_eq,
    complexification_norm_sq_eq]
  simp [complexificationConjₗ]

/-- **Complex conjugation** `x + i y ↦ x - i y` on the Hilbert-space complexification
`WithLp 2 (Complexification X)`, a conjugate-linear isometric involution. -/
def complexificationConj : WithLp 2 (Complexification X) →L⋆[ℂ] WithLp 2 (Complexification X) :=
  (complexificationConjₗ X).mkContinuous 1 fun z ↦ by rw [norm_complexificationConjₗ, one_mul]

variable {X}

@[simp]
theorem complexificationConj_apply (z : WithLp 2 (Complexification X)) :
    complexificationConj X z = toLp 2 (Complexification.conj X z.ofLp) :=
  (rfl)

theorem norm_complexificationConj (z : WithLp 2 (Complexification X)) :
    ‖complexificationConj X z‖ = ‖z‖ :=
  norm_complexificationConjₗ X z

theorem complexificationConj_complexificationConj (z : WithLp 2 (Complexification X)) :
    complexificationConj X (complexificationConj X z) = z := by
  simp

theorem complexificationConj_toLp_ofReal (x : X) :
    complexificationConj X (toLp 2 (Complexification.ofReal x)) =
      toLp 2 (Complexification.ofReal x) := by
  simp

/-- Conjugation is antiunitary: `⟪conj z, conj w⟫ = conj ⟪z, w⟫`. -/
theorem inner_complexificationConj (z w : WithLp 2 (Complexification X)) :
    ⟪complexificationConj X z, complexificationConj X w⟫_ℂ = conj ⟪z, w⟫_ℂ := by
  apply Complex.ext
  · simp only [complexificationConj_apply, complexification_re_inner, Complexification.conj_re,
      Complexification.conj_im, inner_neg_right, inner_neg_left, neg_neg, inner_conj_symm,
      real_inner_comm z.ofLp.re, real_inner_comm z.ofLp.im]
  · simp only [complexificationConj_apply, complexification_im_inner, Complexification.conj_re,
      Complexification.conj_im, inner_neg_right, inner_neg_left, sub_neg_eq_add, inner_conj_symm,
      real_inner_comm z.ofLp.im, real_inner_comm z.ofLp.re]
    ring

/-- A vector fixed by conjugation is the complexification of its real part. -/
theorem complexificationOfRealₗᵢ_complexificationReCLM_of_complexificationConj_eq
    {z : WithLp 2 (Complexification X)} (h : complexificationConj X z = z) :
    complexificationOfRealₗᵢ X (complexificationReCLM X z) = z := by
  have him : z.ofLp.im = 0 := by
    have h' : -z.ofLp.im = z.ofLp.im := by
      simpa using congrArg (fun w : WithLp 2 (Complexification X) ↦ w.ofLp.im) h
    have h2 : (2 : ℝ) • z.ofLp.im = 0 := by
      rw [two_smul]; nth_rw 1 [← h']; exact neg_add_cancel _
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  rw [complexificationOfRealₗᵢ_apply, complexificationReCLM_apply]
  refine ofLp_injective 2 ?_
  ext <;> simp [him]

end Conj

/-! ### The Leray symbol and conjugation -/

section LeraySymbol

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The symbol of the Leray projection is even. -/
theorem lerayProjectionSymbol_neg (ξ : E) :
    lerayProjectionSymbol E (-ξ) = lerayProjectionSymbol E ξ := by
  have h : (toLp 2 (Complexification.ofReal (-ξ)) : WithLp 2 (Complexification E)) =
      -toLp 2 (Complexification.ofReal ξ) := by
    rw [← toLp_neg]
    congr 1
    ext <;> simp
  ext v
  simp only [lerayProjectionSymbol_apply, norm_neg, sub_right_inj]
  rw [h, inner_neg_left, neg_div, neg_smul, smul_neg, neg_neg]

/-- The symbol of the Leray projection commutes with conjugation. -/
theorem lerayProjectionSymbol_complexificationConj (ξ : E)
    (v : WithLp 2 (Complexification E)) :
    lerayProjectionSymbol E ξ (complexificationConj E v) =
      complexificationConj E (lerayProjectionSymbol E ξ v) := by
  have h := inner_complexificationConj (toLp 2 (Complexification.ofReal ξ)) v
  rw [complexificationConj_toLp_ofReal] at h
  rw [lerayProjectionSymbol_apply, lerayProjectionSymbol_apply, map_sub, map_smulₛₗ,
    complexificationConj_toLp_ofReal, h, map_div₀, map_pow, Complex.conj_ofReal]

end LeraySymbol

end TauCeti

namespace BesselPotentialSpace

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {r s : ℝ}

local notation "E_ℂ" => WithLp 2 (Complexification E)

/-! ### Conjugation and the real part on `Hˢ(E; E_ℂ)` -/

variable (s) in
/-- **Complex conjugation of fields** `u ∈ Hˢ(E; E_ℂ)`: the real-linear isometric involution
induced by the conjugation of the values. -/
def complexConjCLM : H^{s}(E, E_ℂ) →L[ℝ] H^{s}(E, E_ℂ) where
  toFun := conjPostcomp E s 2 (complexificationConj E)
  map_add' := map_add _
  map_smul' c u := by
    rw [RingHom.id_apply, ← Complex.coe_smul, map_smulₛₗ, Complex.conj_ofReal, Complex.coe_smul]
  cont := (conjPostcomp E s 2 (complexificationConj E)).continuous

theorem complexConjCLM_apply (u : H^{s}(E, E_ℂ)) :
    complexConjCLM s u = conjPostcomp E s 2 (complexificationConj E) u :=
  (rfl)

theorem toLp_complexConjCLM (u : H^{s}(E, E_ℂ)) :
    (complexConjCLM s u).toLp = (complexificationConj E).compLp u.toLp :=
  toLp_conjPostcomp _ u

@[simp]
theorem complexConjCLM_complexConjCLM (u : H^{s}(E, E_ℂ)) :
    complexConjCLM s (complexConjCLM s u) = u := by
  rw [complexConjCLM_apply, complexConjCLM_apply, conjPostcomp_conjPostcomp,
    show (complexificationConj E).comp (complexificationConj E) = ContinuousLinearMap.id ℂ E_ℂ from
      ContinuousLinearMap.ext complexificationConj_complexificationConj, postcomp_id,
    ContinuousLinearMap.id_apply]

theorem norm_complexConjCLM (u : H^{s}(E, E_ℂ)) : ‖complexConjCLM s u‖ = ‖u‖ :=
  norm_conjPostcomp_apply _ norm_complexificationConj u

/-- Conjugation is antiunitary on `Hˢ`: `⟪conj u, conj v⟫ = conj ⟪u, v⟫`. -/
theorem inner_complexConjCLM (u v : H^{s}(E, E_ℂ)) :
    ⟪complexConjCLM s u, complexConjCLM s v⟫_ℂ = conj ⟪u, v⟫_ℂ := by
  rw [← inner_toLp_toLp, ← inner_toLp_toLp, toLp_complexConjCLM, toLp_complexConjCLM,
    L2.inner_def, L2.inner_def, ← integral_conj]
  refine integral_congr_ae ?_
  filter_upwards [(complexificationConj E).coeFn_compLp u.toLp,
    (complexificationConj E).coeFn_compLp v.toLp] with x h₁ h₂
  rw [h₁, h₂, inner_complexificationConj]

theorem re_inner_complexConjCLM_left (u v : H^{s}(E, E_ℂ)) :
    (⟪complexConjCLM s u, v⟫_ℂ).re = (⟪u, complexConjCLM s v⟫_ℂ).re := by
  conv_lhs => rw [← complexConjCLM_complexConjCLM v, inner_complexConjCLM, Complex.conj_re]

variable (s) in
/-- The **real part** `R u = (u + ū) / 2` of a field `u ∈ Hˢ(E; E_ℂ)`. -/
def complexRealPartCLM : H^{s}(E, E_ℂ) →L[ℝ] H^{s}(E, E_ℂ) :=
  (2⁻¹ : ℝ) • (ContinuousLinearMap.id ℝ _ + complexConjCLM s)

theorem complexRealPartCLM_apply (u : H^{s}(E, E_ℂ)) :
    complexRealPartCLM s u = (2⁻¹ : ℝ) • (u + complexConjCLM s u) :=
  (rfl)

/-- The real action on `Hˢ(E; E_ℂ)` is restricted from the complex one. The two agree only up to
definitional unfolding, which `rw` does not see. -/
theorem real_smul_eq_coe_smul (a : ℝ) (u : H^{s}(E, E_ℂ)) : a • u = (a : ℂ) • u :=
  (Complex.coe_smul a u).symm

theorem complexConjCLM_complexRealPartCLM (u : H^{s}(E, E_ℂ)) :
    complexConjCLM s (complexRealPartCLM s u) = complexRealPartCLM s u := by
  rw [complexRealPartCLM_apply, map_smul, map_add, complexConjCLM_complexConjCLM, add_comm]

/-- A field is its own real part exactly when it is fixed by conjugation. -/
theorem complexRealPartCLM_eq_self_iff {u : H^{s}(E, E_ℂ)} :
    complexRealPartCLM s u = u ↔ complexConjCLM s u = u := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← h, complexConjCLM_complexRealPartCLM]
  · rw [complexRealPartCLM_apply, h, real_smul_eq_coe_smul, ← two_smul ℂ u, smul_smul]
    norm_num

theorem complexRealPartCLM_complexRealPartCLM (u : H^{s}(E, E_ℂ)) :
    complexRealPartCLM s (complexRealPartCLM s u) = complexRealPartCLM s u :=
  complexRealPartCLM_eq_self_iff.2 (complexConjCLM_complexRealPartCLM u)

/-- The real part is symmetric for the real inner product `Re ⟪·, ·⟫`. -/
theorem re_inner_complexRealPartCLM_left (u v : H^{s}(E, E_ℂ)) :
    (⟪complexRealPartCLM s u, v⟫_ℂ).re = (⟪u, complexRealPartCLM s v⟫_ℂ).re := by
  rw [complexRealPartCLM_apply, complexRealPartCLM_apply, real_smul_eq_coe_smul,
    real_smul_eq_coe_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul, inner_add_left, inner_add_right, Complex.add_re,
    Complex.add_re, re_inner_complexConjCLM_left]

theorem norm_complexRealPartCLM_apply_le (u : H^{s}(E, E_ℂ)) : ‖complexRealPartCLM s u‖ ≤ ‖u‖ := by
  rw [complexRealPartCLM_apply, real_smul_eq_coe_smul, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (by norm_num)]
  calc 2⁻¹ * ‖u + complexConjCLM s u‖ ≤ 2⁻¹ * (‖u‖ + ‖u‖) := by
        gcongr
        exact (norm_add_le _ _).trans_eq (by rw [norm_complexConjCLM])
    _ = ‖u‖ := by ring

/-! ### Operators commuting with conjugation -/

/-- A complex-linear map commuting with conjugation commutes with the real part. -/
theorem map_complexRealPartCLM {L : H^{s}(E, E_ℂ) →L[ℂ] H^{r}(E, E_ℂ)}
    (hL : ∀ u, L (complexConjCLM s u) = complexConjCLM r (L u)) (u : H^{s}(E, E_ℂ)) :
    L (complexRealPartCLM s u) = complexRealPartCLM r (L u) := by
  rw [complexRealPartCLM_apply, complexRealPartCLM_apply, real_smul_eq_coe_smul,
    real_smul_eq_coe_smul, map_smul, map_add, hL]

theorem truncationCLM_complexConjCLM (N : ℝ) (u : H^{s}(E, E_ℂ)) :
    truncationCLM N r s (complexConjCLM s u) = complexConjCLM r (truncationCLM N r s u) :=
  truncationCLM_conjPostcomp N _ u

theorem laplacianTruncationCLM_complexConjCLM (N : ℝ) (u : H^{s}(E, E_ℂ)) :
    laplacianTruncationCLM N s (complexConjCLM s u) =
      complexConjCLM s (laplacianTruncationCLM N s u) :=
  laplacianTruncationCLM_conjPostcomp N _ u

/-- The complex Leray projection on `L²` commutes with conjugation. -/
theorem complexLerayProjection_conj_compLp (f : Lp E_ℂ 2 (volume : Measure E)) :
    complexLerayProjection E ((complexificationConj E).compLp f) =
      (complexificationConj E).compLp (complexLerayProjection E f) := by
  set L := complexificationConj E
  have hneg {P : E → Prop} (h : ∀ᵐ ξ, P ξ) : ∀ᵐ ξ : E, P (-ξ) :=
    (Measure.measurePreserving_neg (volume : Measure E)).quasiMeasurePreserving.ae h
  rw [complexLerayProjection_eq_iff, Lp.fourier_conj_compLp, Lp.fourier_conj_compLp]
  filter_upwards [L.coeFn_compLp (𝓕⁻ f : Lp E_ℂ 2 (volume : Measure E)),
    L.coeFn_compLp (𝓕⁻ (complexLerayProjection E f) : Lp E_ℂ 2 (volume : Measure E)),
    Lp.coeFn_fourierInv f, Lp.coeFn_fourierInv (complexLerayProjection E f),
    hneg (coeFn_fourier_complexLerayProjection f)] with ξ h₁ h₂ h₃ h₄ h₅
  rw [h₁, h₂, h₃, h₄, h₅, lerayProjectionSymbol_neg, lerayProjectionSymbol_complexificationConj]

/-- **The Leray projection commutes with conjugation**, so it maps real fields to real fields. -/
theorem lerayProjectionCLM_complexConjCLM (u : H^{s}(E, E_ℂ)) :
    lerayProjectionCLM s (complexConjCLM s u) = complexConjCLM s (lerayProjectionCLM s u) := by
  refine injective_toLp E E_ℂ s 2 ?_
  rw [toLp_lerayProjectionCLM, toLp_complexConjCLM, toLp_complexConjCLM, toLp_lerayProjectionCLM,
    complexLerayProjection_conj_compLp]

/-! ### Real fields and their continuous representatives -/

theorem inclusionLp_complexConjCLM (hs : 0 ≤ s) (u : H^{s}(E, E_ℂ)) :
    inclusionLp hs (complexConjCLM s u) = (complexificationConj E).compLp (inclusionLp hs u) := by
  have h : inclusion hs (complexConjCLM s u) = complexConjCLM 0 (inclusion hs u) :=
    ext (by rw [toDistr_inclusion, complexConjCLM_apply, complexConjCLM_apply,
      toDistr_conjPostcomp, toDistr_conjPostcomp, toDistr_inclusion])
  rw [← toLp_inclusion, ← toLp_inclusion, h, toLp_complexConjCLM]

/-- The continuous representative of `ū` is the conjugate of that of `u`. -/
theorem toZeroAtInfty_complexConjCLM (hs : finrank ℝ E < 2 * s) (u : H^{s}(E, E_ℂ)) (x : E) :
    toZeroAtInfty hs (complexConjCLM s u) x = complexificationConj E (toZeroAtInfty hs u x) := by
  have h0 := nonneg_of_finrank_lt_two_mul hs
  have hae : ⇑(toZeroAtInfty hs (complexConjCLM s u)) =ᵐ[volume]
      fun x ↦ complexificationConj E (toZeroAtInfty hs u x) := by
    filter_upwards [(coeFn_inclusionLp_ae_eq_toZeroAtInfty (hs := hs) h0
        (complexConjCLM s u)).symm,
      (complexificationConj E).coeFn_compLp (inclusionLp h0 u),
      coeFn_inclusionLp_ae_eq_toZeroAtInfty (hs := hs) h0 u] with y h₁ h₂ h₃
    rw [h₁, inclusionLp_complexConjCLM, h₂, h₃]
  exact congrFun ((Continuous.ae_eq_iff_eq volume (toZeroAtInfty hs _).continuous
    ((complexificationConj E).continuous.comp (toZeroAtInfty hs u).continuous)).1 hae) x

/-- **A field fixed by conjugation is real**: its continuous representative is the
complexification of its real part. -/
theorem toZeroAtInfty_eq_complexificationOfReal_of_complexConjCLM_eq (hs : finrank ℝ E < 2 * s)
    {u : H^{s}(E, E_ℂ)} (hu : complexConjCLM s u = u) (x : E) :
    toZeroAtInfty hs u x =
      complexificationOfRealₗᵢ E (complexificationReCLM E (toZeroAtInfty hs u x)) :=
  (complexificationOfRealₗᵢ_complexificationReCLM_of_complexificationConj_eq
    (by rw [← toZeroAtInfty_complexConjCLM, hu])).symm

/-- **Fields fixed by the Leray projection are divergence-free.** If `ℙu = u` for `u ∈ Hˢ`,
`s > d / 2 + 1`, with real continuous representative `U`, then `div U = 0` everywhere. -/
theorem trace_fderiv_eq_zero_of_lerayProjectionCLM_eq_self
    (hs : (finrank ℝ E : ℝ) + 2 < 2 * s) {u : H^{s}(E, E_ℂ)} {U : E → E}
    (hu : ∀ x, toZeroAtInfty (by linarith) u x = complexificationOfRealₗᵢ E (U x))
    (hP : lerayProjectionCLM s u = u) (x : E) : LinearMap.trace ℝ E (fderiv ℝ U x) = 0 := by
  have hs0 : (finrank ℝ E : ℝ) < 2 * s := by linarith
  have h0 : 0 ≤ s := nonneg_of_finrank_lt_two_mul hs0
  have hU : ContDiff ℝ 1 U :=
    contDiff_of_toZeroAtInfty_eq_complexificationOfReal hs0 (by push_cast; linarith) hu
  have hU2 : MemLp U 2 volume := memLp_two_of_toZeroAtInfty_eq_complexificationOfReal hs0 hu
  have hL : inclusionLp h0 u = (complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume (hU2.toLp U) := by
    refine Lp.ext ?_
    filter_upwards [coeFn_inclusionLp_ae_eq_complexificationOfReal hs0 hu,
      (complexificationOfRealₗᵢ E).coeFn_compLpₗᵢ (hU2.toLp U), hU2.coeFn_toLp] with y h₁ h₂ h₃
    rw [h₁, h₂, h₃]
  have hsol : hU2.toLp U ∈ solenoidalLp E 2 volume := by
    rw [← lerayProjection_eq_self_iff]
    apply ((complexificationOfRealₗᵢ E).compLpₗᵢ 2 (volume : Measure E)).injective
    rw [← complexLerayProjection_compLpₗᵢ_complexificationOfRealₗᵢ, ← hL,
      ← inclusionLp_lerayProjectionCLM h0 u, hP]
  have hweak : IsSolenoidalOn volume ⊤ U := by
    rw [isSolenoidalOn_iff]
    refine ⟨(hU2.locallyIntegrable one_le_two).locallyIntegrableOn _, fun φ ↦ ?_⟩
    rw [mem_solenoidalLp_iff_integral_inner_eq_zero] at hsol
    rw [← hsol φ]
    refine integral_congr_ae ?_
    filter_upwards [hU2.coeFn_toLp] with y hy
    rw [hy]
  exact hU.contDiffOn.isSolenoidalOn_iff.1 hweak x (by simp)

/-! ### The convective term -/

/-- The component `uᵢ = ⟪bᵢ, u⟫` of a field along the `i`-th vector of the standard orthonormal
basis `(bᵢ)` of `E`. -/
def componentCLM (s : ℝ) (i : Fin (finrank ℝ E)) : H^{s}(E, E_ℂ) →L[ℂ] H^{s}(E) :=
  postcomp E s 2
    (innerSL ℂ (WithLp.toLp 2 (Complexification.ofReal (stdOrthonormalBasis ℝ E i))))

/-- **The convective term** `(u · ∇) v = ∑ᵢ uᵢ ∂ᵢ v` of `u ∈ Hˢ(E; E_ℂ)` and
`v ∈ H^{s+1}(E; E_ℂ)`, `s > d / 2`, where `uᵢ` are the components of `u` along the standard
orthonormal basis `(bᵢ)` of `E`: a continuous bilinear map with values in `Hˢ`. For real fields it
is the complexification of `x ↦ ∇V(x) U(x)`
(`BesselPotentialSpace.coeFn_inclusionLp_convectiveCLM_ae_eq`). -/
def convectiveCLM (hs : finrank ℝ E < 2 * s) :
    H^{s}(E, E_ℂ) →L[ℂ] H^{s + 1}(E, E_ℂ) →L[ℂ] H^{s}(E, E_ℂ) :=
  ∑ i, (smulCLM E_ℂ hs).bilinearComp (componentCLM s i)
    (lineDerivCLM ENNReal.one_lt_two ENNReal.ofNat_ne_top (stdOrthonormalBasis ℝ E i))

theorem convectiveCLM_apply (hs : finrank ℝ E < 2 * s) (u : H^{s}(E, E_ℂ))
    (v : H^{s + 1}(E, E_ℂ)) :
    convectiveCLM hs u v = ∑ i, smulCLM E_ℂ hs (componentCLM s i u)
      (lineDerivCLM ENNReal.one_lt_two ENNReal.ofNat_ne_top (stdOrthonormalBasis ℝ E i) v) := by
  simp [convectiveCLM]

/-- **The convective term of real fields.** If the continuous representatives of `u ∈ Hˢ` and
`v ∈ H^{s+1}` are the complexifications of real fields `U` and `V`, then `(u · ∇) v` is the
complexification of `x ↦ ∇V(x) U(x)`. -/
theorem coeFn_inclusionLp_convectiveCLM_ae_eq (hs : (finrank ℝ E : ℝ) < 2 * s)
    {u : H^{s}(E, E_ℂ)} {v : H^{s + 1}(E, E_ℂ)} {U V : E → E}
    (hu : ∀ x, toZeroAtInfty hs u x = complexificationOfRealₗᵢ E (U x))
    (hv : ∀ x, toZeroAtInfty (by linarith) v x = complexificationOfRealₗᵢ E (V x)) :
    ⇑(inclusionLp (nonneg_of_finrank_lt_two_mul hs) (convectiveCLM hs u v)) =ᵐ[volume]
      fun x ↦ complexificationOfRealₗᵢ E (fderiv ℝ V x (U x)) := by
  set b := stdOrthonormalBasis ℝ E
  have h0 := nonneg_of_finrank_lt_two_mul hs
  have hd (i) : ⇑(inclusionLp h0 (lineDerivCLM ENNReal.one_lt_two ENNReal.ofNat_ne_top (b i) v))
      =ᵐ[volume] fun x ↦ complexificationOfRealₗᵢ E (fderiv ℝ V x (b i)) := by
    refine Filter.EventuallyEq.trans ?_
      (coeFn_inclusionLp_lineDerivCLM_ae_eq_of_toZeroAtInfty_eq_complexificationOfReal
        (s := s + 1) (by linarith) (by linarith) hv (b i))
    exact (toDistr_eq_toDistr_iff_inclusionLp_ae_eq h0 _).1 (by
      rw [toDistr_lineDerivCLM, toDistr_lineDerivCLM, toDistr_inclusion])
  have hc (i) : ⇑(inclusionLp h0 (componentCLM s i u)) =ᵐ[volume]
      fun x ↦ ((⟪b i, U x⟫_ℝ : ℝ) : ℂ) := by
    rw [componentCLM, inclusionLp_postcomp]
    filter_upwards [(innerSL ℂ (WithLp.toLp 2 (Complexification.ofReal (b i)))).coeFn_compLp
        (inclusionLp h0 u), coeFn_inclusionLp_ae_eq_complexificationOfReal hs hu] with x h₁ h₂
    rw [h₁, h₂, innerSL_apply_apply, complexificationOfRealₗᵢ_apply,
      complexification_inner_toLp_ofReal]
  have hi (i) : ⇑(inclusionLp h0 (smulCLM E_ℂ hs (componentCLM s i u)
      (lineDerivCLM ENNReal.one_lt_two ENNReal.ofNat_ne_top (b i) v))) =ᵐ[volume]
        fun x ↦ ((⟪b i, U x⟫_ℝ : ℝ) : ℂ) • complexificationOfRealₗᵢ E (fderiv ℝ V x (b i)) := by
    filter_upwards [coeFn_inclusionLp_smulCLM hs h0 (componentCLM s i u)
        (lineDerivCLM ENNReal.one_lt_two ENNReal.ofNat_ne_top (b i) v), hc i, hd i]
      with x h₁ h₂ h₃
    rw [h₁, h₂, h₃]
  rw [convectiveCLM_apply]
  filter_upwards [coeFn_inclusionLp_sum_ae_eq h0 Finset.univ fun i _ ↦ hi i] with x hx
  rw [hx]
  conv_rhs => rw [← b.sum_repr' (U x)]
  simp only [map_sum, map_smul, Complex.coe_smul]

/-- **The convective term of real fields is real.** -/
theorem complexConjCLM_convectiveCLM (hs : (finrank ℝ E : ℝ) < 2 * s) {u : H^{s}(E, E_ℂ)}
    {v : H^{s + 1}(E, E_ℂ)} (hu : complexConjCLM s u = u) (hv : complexConjCLM (s + 1) v = v) :
    complexConjCLM s (convectiveCLM hs u v) = convectiveCLM hs u v := by
  have h0 := nonneg_of_finrank_lt_two_mul hs
  have hs₁ : (finrank ℝ E : ℝ) < 2 * (s + 1) := by linarith
  have hB := coeFn_inclusionLp_convectiveCLM_ae_eq hs
    (toZeroAtInfty_eq_complexificationOfReal_of_complexConjCLM_eq hs hu)
    (toZeroAtInfty_eq_complexificationOfReal_of_complexConjCLM_eq hs₁ hv)
  refine inclusionLp_injective h0 (Lp.ext ?_)
  rw [inclusionLp_complexConjCLM]
  filter_upwards [(complexificationConj E).coeFn_compLp (inclusionLp h0 (convectiveCLM hs u v)),
    hB] with x h₁ h₂
  rw [h₁, h₂, complexificationOfRealₗᵢ_apply, complexificationConj_toLp_ofReal]

/-- **The energy estimate for band-limited fields.** Let `s > d / 2 + 1`. There is `C` such that
for every band-limited field `u ∈ Hˢ`, `P_N u = u`, whose continuous representative is the
complexification of a divergence-free field `U` with `‖∇U‖ ≤ K`,
`|Re ⟪(u · ∇) P_N u, u⟫_{Hˢ}| ≤ C K ‖u‖²`, where `P_N u ∈ H^{s+1}` is the lift of `u`. -/
theorem exists_abs_re_inner_convectiveCLM_le (hs : (finrank ℝ E : ℝ) + 2 < 2 * s) :
    ∃ C, 0 ≤ C ∧ ∀ {N : ℝ} {K : ℝ≥0} {u : H^{s}(E, E_ℂ)} {U : E → E},
      truncationCLM N s s u = u →
      (∀ x, toZeroAtInfty (by linarith) u x = complexificationOfRealₗᵢ E (U x)) →
      (∀ x, ‖fderiv ℝ U x‖ ≤ K) → (∀ x, LinearMap.trace ℝ E (fderiv ℝ U x) = 0) →
      |(⟪convectiveCLM (by exact_mod_cast (by linarith : (finrank ℝ E : ℝ) < 2 * s)) u
        (truncationCLM N (s + 1) s u), u⟫_ℂ).re| ≤ C * K * ‖u‖ ^ 2 := by
  have hs0 : (finrank ℝ E : ℝ) < 2 * s := by linarith
  have hpos : 0 < s := by linarith [(Nat.cast_nonneg (finrank ℝ E) : (0 : ℝ) ≤ _)]
  have h0 : 0 ≤ s := hpos.le
  obtain ⟨C, hC, h⟩ := TauCeti.exists_toDistr_eq_and_abs_re_inner_le_of_contDiff (E := E) hpos
  refine ⟨C, hC, fun {N K u U} hN hu hK hdiv ↦ ?_⟩
  have hU : ContDiff ℝ 1 U :=
    contDiff_of_toZeroAtInfty_eq_complexificationOfReal hs0 (by push_cast; linarith) hu
  have hU2 : MemLp U 2 volume := memLp_two_of_toZeroAtInfty_eq_complexificationOfReal hs0 hu
  have hUi : MemLp U ∞ volume := memLp_top_of_bound hU.continuous.aestronglyMeasurable
    ‖toZeroAtInfty hs0 u‖ (.of_forall (norm_le_of_toZeroAtInfty_eq_complexificationOfReal hs0 hu))
  set w := truncationCLM N (s + 1) s u
  have hwu : w.toDistr = u.toDistr := toDistr_truncationCLM_eq_of_eq hN
  have hw' : toZeroAtInfty (s := s + 1) (by linarith) w = toZeroAtInfty hs0 u := by
    rw [toZeroAtInfty_eq_iff (by linarith) w]
    exact ((toDistr_eq_toDistr_iff_inclusionLp_ae_eq _ h0).1 hwu).trans
      (coeFn_inclusionLp_ae_eq_toZeroAtInfty h0 u)
  have hw (x : E) : toZeroAtInfty (s := s + 1) (by linarith) w x =
      complexificationOfRealₗᵢ E (U x) := by
    rw [hw', hu]
  set f : E → E_ℂ := fun x ↦ complexificationOfRealₗᵢ E (fderiv ℝ U x (U x))
  have hf : MemLp f ∞ volume := by
    refine memLp_top_of_bound (((complexificationOfRealₗᵢ E).continuous.comp
      ((hU.continuous_fderiv one_ne_zero).clm_apply hU.continuous)).aestronglyMeasurable)
      (K * ‖toZeroAtInfty hs0 u‖) (.of_forall fun x ↦ ?_)
    rw [LinearIsometry.norm_map]
    exact ((fderiv ℝ U x).le_opNorm _).trans (mul_le_mul (hK x)
      (norm_le_of_toZeroAtInfty_eq_complexificationOfReal hs0 hu x) (norm_nonneg _)
      K.coe_nonneg)
  obtain ⟨w', hw'N, hbound⟩ := h hU2 (W := u) (N := hf.toLp f) hU hK hdiv hUi hf.coeFn_toLp
    (by
      rw [← toTemperedDistribution_inclusionLp h0 u]
      congr 1
      refine Lp.ext ?_
      filter_upwards [coeFn_inclusionLp_ae_eq_complexificationOfReal hs0 hu,
        (complexificationOfRealₗᵢ E).toContinuousLinearMap.coeFn_compLp (hU2.toLp U),
        hU2.coeFn_toLp] with x h₁ h₂ h₃
      rw [h₁, h₂, h₃]
      rfl)
    (hwu ▸ w.memSobolev_toDistr)
  have hB : convectiveCLM (by exact_mod_cast hs0) u w = w' := by
    refine ext ?_
    rw [hw'N, ← toTemperedDistribution_inclusionLp h0,
      Lp.toTemperedDistribution_eq_toTemperedDistribution_iff]
    filter_upwards [coeFn_inclusionLp_convectiveCLM_ae_eq hs0 hu hw, hf.coeFn_toLp] with x h₁ h₂
    rw [h₁, h₂]
  rw [hB]
  exact hbound

end BesselPotentialSpace
