/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Haar.Quotient
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting
public import TauCeti.NumberTheory.NumberField.Global.Adeles.CompactQuotient.Matrix
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.MatrixQuotient
import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Matrix.MulMulConjTranspose
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Unipotent.Cocompact
import TauCeti.MeasureTheory.Measure.Haar.Quotient.Fubini

/-!
# Coefficients along the centre of a radical, and partial means

Let `E` be a CM field, `V` and `V₀` hermitian spaces with adelic frames of signs `s` and `s₀`
(`TauCeti.FramedHermitianSpace`) and `G(s)` the adelic unitary group.

Let `D` be a rational isotropic splitting of `V` over `V₀` along `p`, with adelic frame `k`.
Means are over adelic matrices modulo matrices over `E` (`AddSubgroup.quotientMean`).

* For `M ∈ M_p(𝔸)`, `z_D(M) = 1 + k (M - M*) k* ε` (`TauCeti.IsotropicSplitting.adelicCenter`,
  from `TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting`) is the element
  of the centre of the unipotent radical of the stabiliser of `k` that is, in each component, the
  shear by `M - M*`.
* The **Fourier coefficient** of `f` along `D` at `T ∈ M_p(E)`
  (`TauCeti.IsotropicSplitting.centerCoeff`) is
  `f_{D,T}(g) = mean over M ∈ M_p(𝔸) / M_p(E) of ψ(tr(T M)) f(z_D(M) g)`, with `ψ` the standard
  additive character of the adeles.
* For a column `u` of the core `V₀` over `E` and an adelic row `a`, the **line shift**
  `n_u(a) = n(x₀⁻¹ u a, 0)` (`TauCeti.IsotropicSplitting.adelicLineShift`, from the same file) is
  the adelic unipotent element with core displacement `u a`. For isotropic `u` it fixes `u` and
  moves a partner `v` with `u* J₀ v = 1` to `v + k a*`.
* The **partial mean** along `u` (`TauCeti.IsotropicSplitting.partialMean`) is
  `f⁺(g) = mean over b ∈ M_{1 × p}(𝔸) / M_{1 × p}(E) of f_{D,T}(n_u(b) g)`, and the **shifted
  mean** (`TauCeti.IsotropicSplitting.shiftedMean`) is `a ↦ f⁺(n_v(a) g)`. Exchanging `u` and `v`
  gives `f⁻` and its shifted mean.

The hyperbolic plane spanned by isotropic `u` and `v` lies in the core of `D`, as for
`TauCeti.IsotropicSplitting.lineShift`. In grh-lean the shifts are built instead from a splitting
off this plane composed with a splitting of its complement: its `n₋(b)`, moving `v` to `v - k b*`,
is `n_u(-b)`, and its `n₊(a)`, moving `u` to `u - k a*`, is `n_v(-a)` for `v* J₀ u = 1`. So its
`f⁺` is the partial mean here, and its `φ⁺_g(a)` is the shifted mean at `-a`.

## Main results

Let `f` be continuous and left invariant under the rational points `Γ_V`.

* `TauCeti.IsotropicSplitting.centerCoeff_adelicCenter_mul`: `f_{D,T}(z_D(N) g)` is
  `ψ(tr(-T N)) f_{D,T}(g)`, and `TauCeti.IsotropicSplitting.continuous_centerCoeff`: `f_{D,T}` is
  continuous.
* `TauCeti.IsotropicSplitting.centerCoeff_add`, `TauCeti.IsotropicSplitting.centerCoeff_smul`:
  `f_{D,T}(g)` is linear in `f`, and `TauCeti.IsotropicSplitting.centerCoeff_comp_mul_right`: the
  coefficient of a right translate is the coefficient at the translated point.
* `TauCeti.IsotropicSplitting.centerCoeff_mul_of_mem_rationalPoints`: rational points commuting with
  the centre, for instance the line shifts by rows over `E`
  (`TauCeti.IsotropicSplitting.centerCoeff_adelicLineShift_mul`), do not change `f_{D,T}`.
* `TauCeti.IsotropicSplitting.apply_adelicCenter_add_mul`: `f(z_D(M + γ) g) = f(z_D(M) g)` for `γ`
  over `E`.
* `TauCeti.IsotropicSplitting.centerCoeff_zero_adelicUnipotent_add`: `f_{D,0}(n(x₀⁻¹ c, 0) g)` is
  periodic in `c` under the matrices over `E`.
* `TauCeti.IsotropicSplitting.centerCoeff_rationalEmbedding_mul`: for a rational point `γ` with
  `γ k = k a`, `f_{D,T}(γ g) = f_{D, a* T a}(g)`.
* `TauCeti.IsotropicSplitting.centerCoeff_conjTranspose_mul_mul_adelicUnipotent_mul_adelicLevi`:
  for `a ∈ GL_p(E)`, `f_{D, a* T a}(n(c, b) m(q, g₀)) = f_{D,T}(n(c a*, a b a*) m(a q, g₀))`.
* `TauCeti.IsotropicSplitting.continuous_partialMean`: for isotropic `u`, `f⁺` is continuous.
* `TauCeti.IsotropicSplitting.partialMean_mul_of_forall_mul`: if `f` is right invariant under `h`,
  so is `f⁺`.
* `TauCeti.IsotropicSplitting.exists_centerCoeff_ne_zero_of_shiftedMean_ne_zero`: if
  `φ⁺_g(a) ≠ 0`, then `f_{D,T}(n_u(b) n_v(a) g) ≠ 0` for some `b`.

Let moreover `u`, `v` be isotropic with `u* J₀ v = 1`, and `det T ≠ 0`.

* `TauCeti.IsotropicSplitting.centerCoeff_eq_mul_of_shiftedMean_eq_smul`: if
  `φ⁺_{g'} = c φ⁺_g`, then `f_{D,T}(n_u(b) n_v(a) g') = c f_{D,T}(n_u(b) n_v(a) g)` for all adelic
  rows `a`, `b`, and `TauCeti.IsotropicSplitting.shiftedMean_symm_eq_smul`: `φ⁻_{g'} = c φ⁻_g`.
* `TauCeti.IsotropicSplitting.centerCoeff_eq_zero_of_shiftedMean_eq_zero`,
  `TauCeti.IsotropicSplitting.shiftedMean_symm_eq_zero`: if `φ⁺_g = 0`, then `f_{D,T}(g) = 0` and
  `φ⁻_g = 0`.
* `TauCeti.IsotropicSplitting.shiftedMean_add_eq_of_forall`: if `ψ(tr(-T a* b)) = 1` wherever
  `φ⁻_g(b) ≠ 0`, then `a` is a period of `φ⁺_g`. It rests on
  `TauCeti.IsotropicSplitting.shiftedMean_symm_adelicLineShift_mul`:
  `φ⁻_{n_v(a) g}(b) = ψ(tr(-T a* b)) φ⁻_g(b)`, while `φ⁺_{n_v(a) g}` is `φ⁺_g` translated by `a`
  (`TauCeti.IsotropicSplitting.shiftedMean_adelicLineShift_mul`).

## Attribution

The definitions follow `New.Space.Splitting.partialMean` and `New.Space.Splitting.shiftedMean`
in `grh/src/Lib/SiegelWeil/SingularForms/CentreCoefficients.lean`, and
`New.Space.Splitting.centreCoeff` in `grh/src/Lib/Adelic/Witt/IwasawaDecomposition.lean`, of
grh-lean at revision `72fead1`
(lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), where the adele ring is a single
ring; here the archimedean and finite components are separate.
The laws of the coefficients and partial means follow
`New.Space.Splitting.centreCoeff_add`, `New.Space.Splitting.centreCoeff_radicalCentre_mul`,
`New.Space.Splitting.centreCoeff_rat_mul`,
`New.Space.Splitting.continuous_centreCoeff`,
`New.Space.Splitting.shiftedMean_rat_add`,
`New.Space.Splitting.centreCoeff_eq_mul_of_shiftedMean_eq_smul`,
`New.Space.Splitting.shiftedMean_symm_eq_smul`,
`New.Space.Splitting.centreCoeff_eq_zero_of_shiftedMean_eq_zero` and
`New.Space.Splitting.shiftedMean_symm_eq_zero`,
`New.Space.Splitting.partialMean_radicalCentre_mul`,
`New.Space.Splitting.partialMean_lineShift_symm_mul`,
`New.Space.Splitting.shiftedMean_lineShift_mul` and
`New.Space.Splitting.shiftedMean_symm_lineShift_mul` in
`src/Lib/SiegelWeil/SingularForms/CentreCoefficients.lean` of
leanprover-community/riemann-hypothesis at revision `bc0e48a9c6` (Apache 2.0), which descends from
grh-lean. The periods of the shifted mean are the argument of
`New.Exchange.StraightPoint.shiftedMean_add_of_isIntMatrix` in
`src/Lib/SiegelWeil/SingularForms/UnimodularCoefficients.lean` of the same revision, separated
here from straight points and integrality.
-/

public section

noncomputable section

open Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {n n₀ p : Type*} [Fintype n] [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p]
  [DecidableEq p] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ}

namespace IsotropicSplitting

variable {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
  (D : IsotropicSplitting V.gram V₀.gram p)

/-! ### Fourier coefficients along the centre of the radical -/

/-- The **Fourier coefficient** of `f` along the centre of the radical of `D` at `T ∈ M_p(E)`:
`f_{D,T}(g)` is the mean over `M ∈ M_p(𝔸) / M_p(E)` of `ψ(tr(T M)) f(z_D(M) g)`, with `ψ` the
standard additive character of the adeles of `E`. -/
def centerCoeff (T : Matrix p p E) (f : adelicUnitaryGroup E s → ℂ)
    (g : adelicUnitaryGroup E s) : ℂ :=
  (GlobalNumberFields.principalMatrixProdSubgroup E p p).quotientMean fun M ↦
    (GlobalNumberFields.adeleAddChar E
        ((T.map (algebraMap E _) * M.1).trace, (T.map (algebraMap E _) * M.2).trace) : ℂ) *
      f (D.adelicCenter M * g)

/-- The definition of the Fourier coefficient `f_{D,T}`. -/
theorem centerCoeff_def (T : Matrix p p E) (f : adelicUnitaryGroup E s → ℂ)
    (g : adelicUnitaryGroup E s) :
    D.centerCoeff T f g =
      (GlobalNumberFields.principalMatrixProdSubgroup E p p).quotientMean fun M ↦
        (GlobalNumberFields.adeleAddChar E
            ((T.map (algebraMap E _) * M.1).trace, (T.map (algebraMap E _) * M.2).trace) : ℂ) *
          f (D.adelicCenter M * g) :=
  (rfl)

/-- The Fourier coefficient at `0` is the plain mean: `f_{D,0}(g)` is the mean of `f(z_D(M) g)`
over `M ∈ M_p(𝔸) / M_p(E)`. -/
theorem centerCoeff_zero (f : adelicUnitaryGroup E s → ℂ) (g : adelicUnitaryGroup E s) :
    D.centerCoeff 0 f g =
      (GlobalNumberFields.principalMatrixProdSubgroup E p p).quotientMean fun M ↦
        f (D.adelicCenter M * g) := by
  simp only [centerCoeff_def, Matrix.map_zero _ (map_zero _), Matrix.zero_mul, trace_zero,
    ← Prod.zero_eq_mk, AddChar.map_zero_eq_one, Circle.coe_one, one_mul]

/-- The coefficient of the right translate of `f` by `h` is the coefficient of `f` at the
translated point. -/
theorem centerCoeff_comp_mul_right (T : Matrix p p E) (f : adelicUnitaryGroup E s → ℂ)
    (g h : adelicUnitaryGroup E s) :
    D.centerCoeff T (fun y ↦ f (y * h)) g = D.centerCoeff T f (g * h) := by
  simp only [centerCoeff_def, mul_assoc]

/-- The coefficient `f_{D,T}(g)` is homogeneous in `f`. -/
theorem centerCoeff_smul (T : Matrix p p E) (c : ℂ) (f : adelicUnitaryGroup E s → ℂ)
    (g : adelicUnitaryGroup E s) :
    D.centerCoeff T (c • f) g = c * D.centerCoeff T f g := by
  rw [centerCoeff_def, centerCoeff_def, ← smul_eq_mul c, ← AddSubgroup.quotientMean_smul]
  congr with M
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-! ### Partial means -/

variable {j : Eˣ} (hj : star (j : E) = -j)

/-- The **partial mean** `f⁺(g)` along a column `u` of the core: the mean, over the adelic rows
`b` modulo the rows over `E`, of the coefficient `f_{D,T}(n_u(b) g)`. The case of interest is an
isotropic `u`. -/
def partialMean (u : Matrix n₀ Unit E) (T : Matrix p p E) (f : adelicUnitaryGroup E s → ℂ)
    (g : adelicUnitaryGroup E s) : ℂ :=
  (GlobalNumberFields.principalMatrixProdSubgroup E Unit p).quotientMean fun b ↦
    D.centerCoeff T f (D.adelicLineShift hj u b * g)

/-- The definition of the partial mean `f⁺`. -/
theorem partialMean_def (u : Matrix n₀ Unit E) (T : Matrix p p E)
    (f : adelicUnitaryGroup E s → ℂ) (g : adelicUnitaryGroup E s) :
    D.partialMean hj u T f g =
      (GlobalNumberFields.principalMatrixProdSubgroup E Unit p).quotientMean fun b ↦
        D.centerCoeff T f (D.adelicLineShift hj u b * g) :=
  (rfl)

/-- The partial mean of a function right invariant under `h` is right invariant under `h`. -/
theorem partialMean_mul_of_forall_mul (u : Matrix n₀ Unit E) (T : Matrix p p E)
    {f : adelicUnitaryGroup E s → ℂ} {h : adelicUnitaryGroup E s} (hh : ∀ x, f (x * h) = f x)
    (g : adelicUnitaryGroup E s) :
    D.partialMean hj u T f (g * h) = D.partialMean hj u T f g := by
  have hf : (fun y ↦ f (y * h)) = f := funext hh
  simp only [partialMean_def, ← mul_assoc, ← centerCoeff_comp_mul_right, hf]

/-- The **shifted mean** `f⁺(n_v(a) g)` of an adelic row `a`, where `f⁺` is the partial mean along
`u` and `n_v` the line shift along a second column `v` of the core; for isotropic `u` and `v` with
`v* J₀ u = 1` it is `φ⁺_g(-a)` in the conventions of grh-lean. -/
def shiftedMean (u v : Matrix n₀ Unit E) (T : Matrix p p E) (f : adelicUnitaryGroup E s → ℂ)
    (g : adelicUnitaryGroup E s)
    (a : Matrix Unit p (InfiniteAdeleRing E) × Matrix Unit p 𝔸ᶠ[E]) : ℂ :=
  D.partialMean hj u T f (D.adelicLineShift hj v a * g)

/-- The definition of the shifted mean `a ↦ f⁺(n_v(a) g)`. -/
theorem shiftedMean_def (u v : Matrix n₀ Unit E) (T : Matrix p p E)
    (f : adelicUnitaryGroup E s → ℂ) (g : adelicUnitaryGroup E s)
    (a : Matrix Unit p (InfiniteAdeleRing E) × Matrix Unit p 𝔸ᶠ[E]) :
    D.shiftedMean hj u v T f g a = D.partialMean hj u T f (D.adelicLineShift hj v a * g) :=
  (rfl)

/-- At the zero row the shifted mean is the partial mean. -/
@[simp]
theorem shiftedMean_zero (u v : Matrix n₀ Unit E) (T : Matrix p p E)
    (f : adelicUnitaryGroup E s → ℂ) (g : adelicUnitaryGroup E s) :
    D.shiftedMean hj u v T f g 0 = D.partialMean hj u T f g := by
  rw [shiftedMean_def, adelicLineShift_zero, one_mul]

/-- If the shifted mean `φ⁺_g(a) = f⁺(n_v(a) g)` does not vanish, then the Fourier coefficient
`f_{D,T}` does not vanish at some `n_u(b) n_v(a) g`: a mean of zeros is zero. -/
theorem exists_centerCoeff_ne_zero_of_shiftedMean_ne_zero (u v : Matrix n₀ Unit E)
    (T : Matrix p p E) (f : adelicUnitaryGroup E s → ℂ) (g : adelicUnitaryGroup E s)
    {a : Matrix Unit p (InfiniteAdeleRing E) × Matrix Unit p 𝔸ᶠ[E]}
    (ha : D.shiftedMean hj u v T f g a ≠ 0) :
    ∃ b, D.centerCoeff T f (D.adelicLineShift hj u b * (D.adelicLineShift hj v a * g)) ≠ 0 := by
  by_contra h
  push Not at h
  exact ha (by simp only [shiftedMean_def, partialMean_def, h, AddSubgroup.quotientMean_const])

/-! ### Laws of the Fourier coefficients along the centre

In this section `f` is continuous and left invariant under the rational points `Γ_V`, and
`ψ(T, M)` stands for `ψ(tr(T M))`, the standard adelic character of the trace pairing
`GlobalNumberFields.matrixProdTracePairing`. -/

open GlobalNumberFields

/-- **Rational central translations.** For `f` left invariant under the rational points,
`f(z_D(M + γ) g) = f(z_D(M) g)` for every matrix `γ` over `E`. -/
theorem apply_adelicCenter_add_mul {X : Type*} {f : adelicUnitaryGroup E s → X}
    (hΓ : ∀ γ ∈ V.rationalPoints, ∀ g, f (γ * g) = f g) (g : adelicUnitaryGroup E s)
    (M : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E])
    {γ : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]}
    (hγ : γ ∈ principalMatrixProdSubgroup E p p) :
    f (D.adelicCenter (M + γ) * g) = f (D.adelicCenter M * g) := by
  obtain ⟨q, rfl⟩ := (mem_principalMatrixProdSubgroup E).mp hγ
  rw [add_comm, adelicCenter_add, mul_assoc, hΓ _ (D.adelicCenter_mem_rationalPoints q)]

variable {f : adelicUnitaryGroup E s → ℂ} (hΓ : ∀ γ ∈ V.rationalPoints, ∀ g, f (γ * g) = f g)
include hΓ

/-- The integrand `M ↦ ψ(T, M) f(z_D(M) g)` of the coefficient `f_{D,T}(g)` is invariant under the
matrices over `E`. -/
private theorem centerCoeff_integrand_add (T : Matrix p p E) (g : adelicUnitaryGroup E s)
    (M h : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E])
    (hh : h ∈ principalMatrixProdSubgroup E p p) :
    (adeleAddChar E (matrixProdTracePairing T (M + h)) : ℂ) * f (D.adelicCenter (M + h) * g) =
      adeleAddChar E (matrixProdTracePairing T M) * f (D.adelicCenter M * g) := by
  rw [adeleAddChar_matrixProdTracePairing_add_of_mem T M hh, D.apply_adelicCenter_add_mul hΓ g M hh]

/-- **Translation by the centre.** `f_{D,T}(z_D(N) g) = ψ(-T, N) f_{D,T}(g)`. -/
theorem centerCoeff_adelicCenter_mul (T : Matrix p p E)
    (N : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) (g : adelicUnitaryGroup E s) :
    D.centerCoeff T f (D.adelicCenter N * g) =
      adeleAddChar E (matrixProdTracePairing (-T) N) * D.centerCoeff T f g := by
  have hF := D.centerCoeff_integrand_add hΓ T g
  simp only [centerCoeff_def, ← matrixProdTracePairing_apply]
  conv_rhs => rw [← AddSubgroup.quotientMean_comp_add_left _ (fun M h hh ↦ hF M h hh) N,
    ← smul_eq_mul, ← AddSubgroup.quotientMean_smul]
  congr with M
  have hψ : adeleAddChar E (matrixProdTracePairing (-T) N) *
      adeleAddChar E (matrixProdTracePairing T (N + M)) =
        adeleAddChar E (matrixProdTracePairing T M) := by
    rw [matrixProdTracePairing_neg, map_add, AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv,
      inv_mul_cancel_left]
  rw [Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← hψ, Circle.coe_mul, add_comm N,
    adelicCenter_add, mul_assoc]

/-- **Rational points commuting with the centre.** For a rational point `γ` commuting with every
`z_D(M)`, `f_{D,T}(γ g) = f_{D,T}(g)`. -/
theorem centerCoeff_mul_of_mem_rationalPoints {γ : adelicUnitaryGroup E s}
    (hγ : γ ∈ V.rationalPoints) (hcomm : ∀ M, Commute (D.adelicCenter M) γ)
    (T : Matrix p p E) (g : adelicUnitaryGroup E s) :
    D.centerCoeff T f (γ * g) = D.centerCoeff T f g := by
  rw [centerCoeff_def, centerCoeff_def]
  congr with M
  rw [← mul_assoc, (hcomm M).eq, mul_assoc, hΓ γ hγ]

/-- A line shift by a row over `E` does not change the coefficient:
`f_{D,T}(n_v(r) g) = f_{D,T}(g)`. -/
theorem centerCoeff_adelicLineShift_mul (v : Matrix n₀ Unit E) (r : Matrix Unit p E)
    (T : Matrix p p E) (g : adelicUnitaryGroup E s) :
    D.centerCoeff T f (D.adelicLineShift hj v (r.map (algebraMap E _), r.map (algebraMap E _)) *
      g) = D.centerCoeff T f g :=
  D.centerCoeff_mul_of_mem_rationalPoints hΓ (D.adelicLineShift_mem_rationalPoints hj v r)
    (fun M ↦ by rw [adelicLineShift_def]; exact D.commute_adelicCenter_adelicUnipotent hj ..) T g

/-- **The coefficient at `0` is periodic along the radical.** Translating `c` by a matrix over `E`
does not change `f_{D,0}(n(x₀⁻¹ c, 0) g)`: the two points differ by a rational unipotent element
`n(x₀⁻¹ q, 0)` on the left and an element `z_D(N)` of the centre. -/
theorem centerCoeff_zero_adelicUnipotent_add
    (c : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E])
    {γ : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E]}
    (hγ : γ ∈ principalMatrixProdSubgroup E n₀ p) (g : adelicUnitaryGroup E s) :
    D.centerCoeff 0 f (D.adelicUnipotent hj
        ((V₀.frame.1 : Matrix n₀ n₀ (InfiniteAdeleRing E))⁻¹ * (c + γ).1,
          (V₀.frame.2 : Matrix n₀ n₀ 𝔸ᶠ[E])⁻¹ * (c + γ).2) 0 * g) =
      D.centerCoeff 0 f (D.adelicUnipotent hj
        ((V₀.frame.1 : Matrix n₀ n₀ (InfiniteAdeleRing E))⁻¹ * c.1,
          (V₀.frame.2 : Matrix n₀ n₀ 𝔸ᶠ[E])⁻¹ * c.2) 0 * g) := by
  obtain ⟨q, rfl⟩ := (mem_principalMatrixProdSubgroup E).mp hγ
  set X₁ := (V₀.frame.1 : Matrix n₀ n₀ (InfiniteAdeleRing E))⁻¹
  set X₂ := (V₀.frame.2 : Matrix n₀ n₀ 𝔸ᶠ[E])⁻¹
  -- The central parameter of the product `n(x₀⁻¹ q, 0) n(x₀⁻¹ c, 0)`.
  set β := adelicUnipotentCocycle s₀ j
    (X₁ * q.map (algebraMap E (InfiniteAdeleRing E)), X₂ * q.map (algebraMap E 𝔸ᶠ[E]))
    (X₁ * c.1, X₂ * c.2)
  have h2j : -(2 * (j : E)) ≠ 0 := neg_ne_zero.2 (mul_ne_zero two_ne_zero j.ne_zero)
  have hz : D.adelicCenter (algebraMap E (InfiniteAdeleRing E) (-(2 * j))⁻¹ • β.1,
      algebraMap E 𝔸ᶠ[E] (-(2 * j))⁻¹ • β.2) = D.adelicUnipotent hj 0 β := by
    rw [D.adelicCenter_eq_adelicUnipotent_smul hj]
    simp only [smul_smul, ← map_mul, mul_inv_cancel₀ h2j, map_one, one_smul]
  have hmul : D.adelicUnipotent hj (X₁ * q.map (algebraMap E _), X₂ * q.map (algebraMap E _)) 0 *
      D.adelicUnipotent hj (X₁ * c.1, X₂ * c.2) 0 =
        D.adelicCenter (algebraMap E (InfiniteAdeleRing E) (-(2 * j))⁻¹ • β.1,
          algebraMap E 𝔸ᶠ[E] (-(2 * j))⁻¹ • β.2) *
          D.adelicUnipotent hj (X₁ * (c + (q.map (algebraMap E _), q.map (algebraMap E _))).1,
            X₂ * (c + (q.map (algebraMap E _), q.map (algebraMap E _))).2) 0 := by
    rw [hz, adelicUnipotent_zero_mul_adelicUnipotent, adelicUnipotent_mul_adelicUnipotent]
    simp only [adelicUnipotentCocycle_zero_left, add_zero, zero_add, β, X₁, X₂]
  rw [← D.centerCoeff_mul_of_mem_rationalPoints hΓ
    (D.adelicUnipotent_zero_mem_rationalPoints hj q)
    (fun M ↦ D.commute_adelicCenter_adelicUnipotent hj ..) 0
    (D.adelicUnipotent hj (X₁ * c.1, X₂ * c.2) 0 * g), ← mul_assoc, hmul, mul_assoc,
    D.centerCoeff_adelicCenter_mul hΓ]
  simp [matrixProdTracePairing_zero]

variable (hf : Continuous f)
include hf

/-- **Rational points preserving the span of the frame.** Let `γ` be a rational point acting on the
frame `k` of `D` by `a`, that is `γ k = k a`. Then `f_{D,T}(γ g) = f_{D, a* T a}(g)`. -/
theorem centerCoeff_rationalEmbedding_mul {γ : unitaryGroupOf V.gram} {a : Matrix p p E}
    (hγ : ((γ : GL n E) : Matrix n n E) * D.k = D.k * a) (T : Matrix p p E)
    (g : adelicUnitaryGroup E s) :
    D.centerCoeff T f (V.rationalEmbedding γ * g) = D.centerCoeff (aᴴ * T * a) f g := by
  obtain ⟨t, rfl⟩ := D.isUnit_of_mul_k hγ
  have hcont : Continuous fun M ↦ (adeleAddChar E (matrixProdTracePairing T M) : ℂ) *
      f (D.adelicCenter M * (V.rationalEmbedding γ * g)) :=
    (continuous_coe_adeleAddChar_matrixProdTracePairing T).mul
      (hf.comp (D.continuous_adelicCenter.mul continuous_const))
  simp only [centerCoeff_def, ← matrixProdTracePairing_apply]
  rw [← AddSubgroup.quotientMean_comp_of_surjective _ _ (continuous_matrixProdMulMulConjTranspose _)
    (principalMatrixProdSubgroup_le_comap_matrixProdMulMulConjTranspose _)
    (QuotientAddGroup.map_surjective_of_surjective _ _ _
      (QuotientAddGroup.mk_surjective.comp (matrixProdMulMulConjTranspose_surjective t)) _)
    (fun M h hh ↦ D.centerCoeff_integrand_add hΓ T _ M h hh) hcont]
  congr with M
  rw [matrixProdTracePairing_matrixProdMulMulConjTranspose, matrixProdMulMulConjTranspose_apply,
    ← mul_assoc, ← D.rationalEmbedding_mul_adelicCenter hγ, mul_assoc (V.rationalEmbedding γ),
    hΓ _ (V.rationalPoints_def ▸ ⟨γ, rfl⟩)]

/-- **Moving a rational matrix from the index to the point.** For `a ∈ GL_p(E)`, the coefficient at
`a* T a` at the point `n(c, b) m(q, g₀)` is the coefficient at `T` at `n(c a*, a b a*) m(a q, g₀)`,
which is the point `m(a, 1) n(c, b) m(q, g₀)`. -/
theorem centerCoeff_conjTranspose_mul_mul_adelicUnipotent_mul_adelicLevi (a : GL p E)
    (T : Matrix p p E) (c : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E])
    (b : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E])
    (q : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) (g₀ : adelicUnitaryGroup E s₀) :
    let a₁ := GeneralLinearGroup.map (algebraMap E (InfiniteAdeleRing E)) a
    let a₂ := GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) a
    D.centerCoeff ((a : Matrix p p E)ᴴ * T * a) f
        (D.adelicUnipotent hj c b * D.adelicLevi (q, g₀)) =
      D.centerCoeff T f (D.adelicUnipotent hj
        (c.1 * (a₁ : Matrix p p _)ᴴ, c.2 * (a₂ : Matrix p p _)ᴴ)
        ((a₁ : Matrix p p _) * b.1 * (a₁ : Matrix p p _)ᴴ,
          (a₂ : Matrix p p _) * b.2 * (a₂ : Matrix p p _)ᴴ) *
          D.adelicLevi ((a₁ * q.1, a₂ * q.2), g₀)) := by
  intro a₁ a₂
  have hconj := mul_inv_eq_iff_eq_mul.1
    (D.adelicLevi_mul_adelicUnipotent_mul_inv_adelicLevi hj ((a₁, a₂), 1) c b)
  have hlevi : D.adelicLevi ((a₁, a₂), 1) = V.rationalEmbedding (D.levi (a, 1)) := by
    rw [← D.adelicLevi_eq_rationalEmbedding, map_one]
  rw [← D.centerCoeff_rationalEmbedding_mul hΓ hf (D.levi_mul_k (a, 1)) T, ← hlevi, ← mul_assoc,
    hconj, mul_assoc, ← map_mul]
  simp [Prod.mul_def]

/-- The coefficient `f_{D,T}` is continuous. -/
theorem continuous_centerCoeff (T : Matrix p p E) : Continuous (D.centerCoeff T f) := by
  refine (AddSubgroup.continuous_quotientMean _
    (F := fun g M ↦ (adeleAddChar E (matrixProdTracePairing T M) : ℂ) * f (D.adelicCenter M * g))
    (fun g ↦ D.centerCoeff_integrand_add hΓ T g) ?_).congr fun g ↦ ?_
  · exact ((continuous_coe_adeleAddChar_matrixProdTracePairing T).comp continuous_snd).mul
      (hf.comp ((D.continuous_adelicCenter.comp continuous_snd).mul continuous_fst))
  · simp only [centerCoeff_def, matrixProdTracePairing_apply]

/-- The coefficient `f_{D,T}(g)` is additive in `f`, for `f` continuous and left invariant under the
rational points. -/
theorem centerCoeff_add {f' : adelicUnitaryGroup E s → ℂ}
    (hΓ' : ∀ γ ∈ V.rationalPoints, ∀ g, f' (γ * g) = f' g) (hf' : Continuous f')
    (T : Matrix p p E) (g : adelicUnitaryGroup E s) :
    D.centerCoeff T (f + f') g = D.centerCoeff T f g + D.centerCoeff T f' g := by
  -- The integrand of each coefficient is continuous.
  have hcont {f : adelicUnitaryGroup E s → ℂ} (hf : Continuous f) :
      Continuous fun M : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E] ↦
        (adeleAddChar E (matrixProdTracePairing T M) : ℂ) * f (D.adelicCenter M * g) :=
    (continuous_coe_adeleAddChar_matrixProdTracePairing T).mul
      (hf.comp (D.continuous_adelicCenter.mul continuous_const))
  simp only [centerCoeff_def, ← matrixProdTracePairing_apply, Pi.add_apply, mul_add]
  exact AddSubgroup.quotientMean_add_of_continuous _ (D.centerCoeff_integrand_add hΓ T g)
    (D.centerCoeff_integrand_add hΓ' T g) (hcont hf) (hcont hf')

/-! ### Laws of the partial means

In this section `u` and `v` are isotropic columns of the core with `u* J₀ v = 1`, `f⁺` is the
partial mean along `u` and `φ⁺_g(a) = f⁺(n_v(a) g)` its shifted mean; exchanging `u` and `v` gives
`f⁻` and `φ⁻_g`. -/

omit hΓ hf in
/-- The hermitian pairing of the core is symmetric on a pair with value `1`: `u* J₀ v = 1` gives
`v* J₀ u = 1`. -/
private theorem conjTranspose_mul_gram_mul_eq_one {u v : Matrix n₀ Unit E}
    (huv : uᴴ * V₀.gram * v = 1) : vᴴ * V₀.gram * u = 1 := by
  simpa [conjTranspose_mul, Matrix.mul_assoc, V₀.isHermitian_gram.eq] using
    congrArg conjTranspose huv

variable {u v : Matrix n₀ Unit E} (hu : uᴴ * V₀.gram * u = 0) (hv : vᴴ * V₀.gram * v = 0)
  (huv : uᴴ * V₀.gram * v = 1)

omit hf in
include hu in
/-- `b ↦ f_{D,T}(n_u(b) y)` is invariant under the rows over `E`. -/
private theorem centerCoeff_adelicLineShift_add (T : Matrix p p E) (y : adelicUnitaryGroup E s)
    (b h : Matrix Unit p (InfiniteAdeleRing E) × Matrix Unit p 𝔸ᶠ[E])
    (hh : h ∈ principalMatrixProdSubgroup E Unit p) :
    D.centerCoeff T f (D.adelicLineShift hj u (b + h) * y) =
      D.centerCoeff T f (D.adelicLineShift hj u b * y) := by
  obtain ⟨r, rfl⟩ := (mem_principalMatrixProdSubgroup E).mp hh
  rw [add_comm, D.adelicLineShift_add hj hu, mul_assoc, D.centerCoeff_adelicLineShift_mul hj hΓ]

/-- `b ↦ f_{D,T}(n_u(b) y)` is continuous. -/
private theorem continuous_centerCoeff_adelicLineShift_mul (T : Matrix p p E)
    (y : adelicUnitaryGroup E s) :
    Continuous fun b ↦ D.centerCoeff T f (D.adelicLineShift hj u b * y) :=
  (D.continuous_centerCoeff hΓ hf T).comp ((D.continuous_adelicLineShift hj u).mul continuous_const)

include hu in
/-- For isotropic `u`, the partial mean `f⁺` is continuous. -/
theorem continuous_partialMean (T : Matrix p p E) : Continuous (D.partialMean hj u T f) :=
  (AddSubgroup.continuous_quotientMean _
    (F := fun g b ↦ D.centerCoeff T f (D.adelicLineShift hj u b * g))
    (fun g ↦ D.centerCoeff_adelicLineShift_add hj hΓ hu T g)
    ((D.continuous_centerCoeff hΓ hf T).comp
      (((D.continuous_adelicLineShift hj u).comp continuous_snd).mul continuous_fst))).congr
    fun g ↦ (D.partialMean_def hj u T f g).symm

omit hf in
include hu hv huv in
/-- For a row `r` over `E`, `φ⁺_g(r + a)` is the Fourier coefficient at `-T r*` of
`b ↦ f_{D,T}(n_u(b) n_v(a) g)`. -/
private theorem shiftedMean_rat_add (T : Matrix p p E) (g : adelicUnitaryGroup E s)
    (r : Matrix Unit p E) (a : Matrix Unit p (InfiniteAdeleRing E) × Matrix Unit p 𝔸ᶠ[E]) :
    D.shiftedMean hj u v T f g ((r.map (algebraMap E _), r.map (algebraMap E _)) + a) =
      (principalMatrixProdSubgroup E Unit p).quotientMean fun b ↦
        (adeleAddChar E (matrixProdTracePairing (-(T * rᴴ)) b) : ℂ) *
          D.centerCoeff T f (D.adelicLineShift hj u b * (D.adelicLineShift hj v a * g)) := by
  have hvu := conjTranspose_mul_gram_mul_eq_one huv
  rw [shiftedMean_def, partialMean_def, D.adelicLineShift_add hj hv]
  congr with b
  rw [← mul_assoc, ← mul_assoc,
    D.adelicLineShift_mul_adelicLineShift_eq_adelicCenter_mul hj hv hu hvu]
  simp only [mul_assoc]
  rw [D.centerCoeff_adelicCenter_mul hΓ, D.centerCoeff_adelicLineShift_mul hj hΓ]
  congr 3
  simp only [matrixProdTracePairing_apply, ← conjTranspose_map _ fun x ↦ algebraMap_star_comm x]
  refine Prod.ext ?_ ?_ <;> dsimp only <;> rw [← Matrix.mul_assoc, ← Matrix.map_mul, Matrix.neg_mul]

include hu hv huv

/-- **The coefficients follow the shifted means.** Let `det T ≠ 0` and `φ⁺_{g'} = c φ⁺_g`. Then
`f_{D,T}(n_u(b) n_v(a) g') = c f_{D,T}(n_u(b) n_v(a) g)` for all adelic rows `a` and `b`. -/
theorem centerCoeff_eq_mul_of_shiftedMean_eq_smul {T : Matrix p p E} (hT : T.det ≠ 0)
    {g g' : adelicUnitaryGroup E s} {c : ℂ}
    (h : D.shiftedMean hj u v T f g' = c • D.shiftedMean hj u v T f g)
    (a b : Matrix Unit p (InfiniteAdeleRing E) × Matrix Unit p 𝔸ᶠ[E]) :
    D.centerCoeff T f (D.adelicLineShift hj u b * (D.adelicLineShift hj v a * g')) =
      c * D.centerCoeff T f (D.adelicLineShift hj u b * (D.adelicLineShift hj v a * g)) := by
  set F : adelicUnitaryGroup E s → Matrix Unit p (InfiniteAdeleRing E) × Matrix Unit p 𝔸ᶠ[E] →
      ℂ := fun x b ↦ D.centerCoeff T f (D.adelicLineShift hj u b * (D.adelicLineShift hj v a * x))
  have hper (x : adelicUnitaryGroup E s) :
      ∀ b, ∀ h ∈ principalMatrixProdSubgroup E Unit p, F x (b + h) = F x b :=
    fun b h hh ↦ D.centerCoeff_adelicLineShift_add hj hΓ hu T _ b h hh
  have hcont (x : adelicUnitaryGroup E s) : Continuous (F x) :=
    D.continuous_centerCoeff_adelicLineShift_mul hj hΓ hf T _
  -- all Fourier coefficients of `F g'` are `c` times those of `F g`, since `T` is invertible
  have hsmul := eq_smul_of_forall_quotientMean_adeleAddChar_matrixProdTracePairing_smul_eq_smul
    (hcont g') (hcont g) (hper g') (hper g) (c := c) fun R ↦ by
      obtain ⟨r, rfl⟩ : ∃ r : Matrix Unit p E, -(T * rᴴ) = R :=
        ⟨-(T⁻¹ * R)ᴴ, by simp [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hT.isUnit]⟩
      simp only [smul_eq_mul]
      rw [← D.shiftedMean_rat_add hj hΓ hu hv huv, ← D.shiftedMean_rat_add hj hΓ hu hv huv, h,
        Pi.smul_apply, smul_eq_mul]
  exact congrFun hsmul b

/-- **The shifted means pass to the opposite side.** Let `det T ≠ 0` and `φ⁺_{g'} = c φ⁺_g`.
Then `φ⁻_{g'} = c φ⁻_g`. -/
theorem shiftedMean_symm_eq_smul {T : Matrix p p E} (hT : T.det ≠ 0)
    {g g' : adelicUnitaryGroup E s} {c : ℂ}
    (h : D.shiftedMean hj u v T f g' = c • D.shiftedMean hj u v T f g) :
    D.shiftedMean hj v u T f g' = c • D.shiftedMean hj v u T f g := by
  funext b
  -- exchanging the two shifts multiplies the coefficient by a character not depending on the point
  have hpoint (a : Matrix Unit p (InfiniteAdeleRing E) × Matrix Unit p 𝔸ᶠ[E]) :
      D.centerCoeff T f (D.adelicLineShift hj v a * (D.adelicLineShift hj u b * g')) =
        c * D.centerCoeff T f (D.adelicLineShift hj v a * (D.adelicLineShift hj u b * g)) := by
    simp only [← mul_assoc, D.adelicLineShift_mul_adelicLineShift_eq_adelicCenter_mul hj hu hv huv]
    simp only [mul_assoc, D.centerCoeff_adelicCenter_mul hΓ,
      D.centerCoeff_eq_mul_of_shiftedMean_eq_smul hj hΓ hf hu hv huv hT h, mul_left_comm c]
  simp only [shiftedMean_def, partialMean_def, Pi.smul_apply, hpoint]
  rw [← AddSubgroup.quotientMean_smul, Pi.smul_def]
  simp only [smul_eq_mul]

/-- If `det T ≠ 0` and `φ⁺_g = 0`, then `f_{D,T}(g) = 0`. -/
theorem centerCoeff_eq_zero_of_shiftedMean_eq_zero {T : Matrix p p E} (hT : T.det ≠ 0)
    {g : adelicUnitaryGroup E s} (h : D.shiftedMean hj u v T f g = 0) :
    D.centerCoeff T f g = 0 := by
  simpa using D.centerCoeff_eq_mul_of_shiftedMean_eq_smul hj hΓ hf hu hv huv hT (g := g) (g' := g)
    (c := 0) (by simp [h]) 0 0

/-- If `det T ≠ 0` and `φ⁺_g = 0`, then `φ⁻_g = 0`. -/
theorem shiftedMean_symm_eq_zero {T : Matrix p p E} (hT : T.det ≠ 0)
    {g : adelicUnitaryGroup E s} (h : D.shiftedMean hj u v T f g = 0) :
    D.shiftedMean hj v u T f g = 0 := by
  simpa using D.shiftedMean_symm_eq_smul hj hΓ hf hu hv huv hT (g := g) (g' := g) (c := 0)
    (by simp [h])

/-! ### Periods of the shifted means -/

omit hf hu hv huv in
/-- **The centre passes through the partial mean.** For any column `u` of the core,
`f⁺(z_D(N) g) = ψ(-T, N) f⁺(g)`, as `z_D(N)` commutes with the line shifts. -/
theorem partialMean_adelicCenter_mul (u : Matrix n₀ Unit E) (T : Matrix p p E)
    (N : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) (g : adelicUnitaryGroup E s) :
    D.partialMean hj u T f (D.adelicCenter N * g) =
      adeleAddChar E (matrixProdTracePairing (-T) N) * D.partialMean hj u T f g := by
  have hcomm (b : Matrix Unit p (InfiniteAdeleRing E) × Matrix Unit p 𝔸ᶠ[E]) :
      D.adelicLineShift hj u b * (D.adelicCenter N * g) =
        D.adelicCenter N * (D.adelicLineShift hj u b * g) := by
    rw [← mul_assoc, ← mul_assoc, adelicLineShift_def,
      (D.commute_adelicCenter_adelicUnipotent hj N _ 0).eq]
  simp only [partialMean_def, hcomm, D.centerCoeff_adelicCenter_mul hΓ]
  rw [← smul_eq_mul, ← AddSubgroup.quotientMean_smul, Pi.smul_def]
  simp only [smul_eq_mul]

omit hf hv huv in
/-- **The partial mean absorbs its own line shifts.** `f⁺(n_u(a) g) = f⁺(g)` for every adelic
row `a`. -/
theorem partialMean_adelicLineShift_mul (T : Matrix p p E)
    (a : Matrix Unit p (InfiniteAdeleRing E) × Matrix Unit p 𝔸ᶠ[E])
    (g : adelicUnitaryGroup E s) :
    D.partialMean hj u T f (D.adelicLineShift hj u a * g) = D.partialMean hj u T f g := by
  simp only [partialMean_def, ← mul_assoc, ← D.adelicLineShift_add hj hu]
  exact AddSubgroup.quotientMean_comp_add_right _
    (F := fun b ↦ D.centerCoeff T f (D.adelicLineShift hj u b * g))
    (fun b h hh ↦ D.centerCoeff_adelicLineShift_add hj hΓ hu T g b h hh) a

omit hΓ hf hu huv in
/-- Translating `g` by `n_v(a)` translates the shifted mean: `φ⁺_{n_v(a) g}(y) = φ⁺_g(y + a)`. -/
theorem shiftedMean_adelicLineShift_mul (T : Matrix p p E)
    (a y : Matrix Unit p (InfiniteAdeleRing E) × Matrix Unit p 𝔸ᶠ[E])
    (g : adelicUnitaryGroup E s) :
    D.shiftedMean hj u v T f (D.adelicLineShift hj v a * g) y =
      D.shiftedMean hj u v T f g (y + a) := by
  rw [shiftedMean_def, shiftedMean_def, ← mul_assoc, ← D.adelicLineShift_add hj hv]

omit hf in
/-- Translating `g` by `n_v(a)` multiplies the opposite shifted mean by a character:
`φ⁻_{n_v(a) g}(b) = ψ(-T, a* b) φ⁻_g(b)`. -/
theorem shiftedMean_symm_adelicLineShift_mul (T : Matrix p p E)
    (a b : Matrix Unit p (InfiniteAdeleRing E) × Matrix Unit p 𝔸ᶠ[E])
    (g : adelicUnitaryGroup E s) :
    D.shiftedMean hj v u T f (D.adelicLineShift hj v a * g) b =
      adeleAddChar E (matrixProdTracePairing (-T) (a.1ᴴ * b.1, a.2ᴴ * b.2)) *
        D.shiftedMean hj v u T f g b := by
  have hvu := conjTranspose_mul_gram_mul_eq_one huv
  rw [shiftedMean_def, shiftedMean_def, ← mul_assoc,
    D.adelicLineShift_mul_adelicLineShift_eq_adelicCenter_mul hj hv hu hvu, mul_assoc, mul_assoc,
    D.partialMean_adelicCenter_mul hj hΓ, D.partialMean_adelicLineShift_mul hj hΓ hv]

/-- **Periods of the shifted mean.** Let `det T ≠ 0`. If `ψ(-T, a* b) = 1` at every `b` where
`φ⁻_g(b) ≠ 0`, then `a` is a period of `φ⁺_g`: `φ⁺_g(y + a) = φ⁺_g(y)` for every `y`. -/
theorem shiftedMean_add_eq_of_forall {T : Matrix p p E} (hT : T.det ≠ 0)
    {g : adelicUnitaryGroup E s} {a : Matrix Unit p (InfiniteAdeleRing E) × Matrix Unit p 𝔸ᶠ[E]}
    (ha : ∀ b, D.shiftedMean hj v u T f g b ≠ 0 →
      adeleAddChar E (matrixProdTracePairing (-T) (a.1ᴴ * b.1, a.2ᴴ * b.2)) = 1)
    (y : Matrix Unit p (InfiniteAdeleRing E) × Matrix Unit p 𝔸ᶠ[E]) :
    D.shiftedMean hj u v T f g (y + a) = D.shiftedMean hj u v T f g y := by
  have hvu := conjTranspose_mul_gram_mul_eq_one huv
  have h_minus : D.shiftedMean hj v u T f (D.adelicLineShift hj v a * g) =
      (1 : ℂ) • D.shiftedMean hj v u T f g := by
    funext b
    rw [D.shiftedMean_symm_adelicLineShift_mul hj hΓ hu hv huv, Pi.smul_apply, one_smul]
    rcases eq_or_ne (D.shiftedMean hj v u T f g b) 0 with hb | hb
    · rw [hb, mul_zero]
    · rw [ha b hb, Circle.coe_one, one_mul]
  have h_plus := D.shiftedMean_symm_eq_smul hj hΓ hf hv hu hvu hT h_minus
  rw [← D.shiftedMean_adelicLineShift_mul hj hv, h_plus, one_smul]

end IsotropicSplitting

end TauCeti
