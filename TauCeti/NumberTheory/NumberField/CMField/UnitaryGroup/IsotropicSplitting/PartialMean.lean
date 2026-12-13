/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Haar.Quotient
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting
public import TauCeti.NumberTheory.NumberField.Global.Adeles.AddChar
public import TauCeti.NumberTheory.NumberField.Global.Adeles.CompactQuotient.Matrix

/-!
# Coefficients along the centre of a radical, and partial means

Let `E` be a CM field, `V` and `V₀` hermitian spaces with adelic frames of signs `s` and `s₀`
(`TauCeti.FramedHermitianSpace`) and `G(s)` the adelic unitary group.

Let `D` be a rational isotropic splitting of `V` over `V₀` along `p`, with adelic frame `k`.
Means are over adelic matrices modulo matrices over `E` (`AddSubgroup.quotientMean`).

* For `M ∈ M_p(𝔸)`, `z_D(M) = 1 + k (M - M*) k* ε` (`TauCeti.IsotropicSplitting.adelicCenter`) is
  the element of the centre of the unipotent radical of the stabiliser of `k` that is, in each
  component, the shear by `M - M*`.
* The **Fourier coefficient** of `f` along `D` at `T ∈ M_p(E)`
  (`TauCeti.IsotropicSplitting.centerCoeff`) is
  `f_{D,T}(g) = mean over M ∈ M_p(𝔸) / M_p(E) of ψ(tr(T M)) f(z_D(M) g)`, with `ψ` the standard
  additive character of the adeles.
* For a column `u` of the core `V₀` over `E` and an adelic row `a`, the **line shift**
  `n_u(a) = n(x₀⁻¹ u a, 0)` (`TauCeti.IsotropicSplitting.adelicLineShift`) is the adelic unipotent
  element with core displacement `u a`. For isotropic `u` it fixes `u` and moves a partner `v`
  with `u* J₀ v = 1` to `v + k a*`.
* The **partial mean** along `u` (`TauCeti.IsotropicSplitting.partialMean`) is
  `f⁺(g) = mean over b ∈ M_{1 × p}(𝔸) / M_{1 × p}(E) of f_{D,T}(n_u(b) g)`, and the **shifted
  mean** (`TauCeti.IsotropicSplitting.shiftedMean`) is `a ↦ f⁺(n_v(a) g)`. Exchanging `u` and `v`
  gives `f⁻` and its shifted mean.

The hyperbolic plane spanned by isotropic `u` and `v` lies in the core of `D`, as for
`TauCeti.IsotropicSplitting.lineShift`. In grh-lean the shifts are built instead from a splitting
off this plane composed with a splitting of its complement: its `n₋(b)`, moving `v` to `v - k b*`,
is `n_u(-b)`, and its `n₊(a)`, moving `u` to `u - k a*`, is `n_v(-a)` for `v* J₀ u = 1`. So its
`f⁺` is the partial mean here, and its `φ⁺_g(a)` is the shifted mean at `-a`.

## Attribution

The definitions follow `New.Space.Splitting.lineShift`, `New.Space.Splitting.partialMean`
and `New.Space.Splitting.shiftedMean` in
`grh/src/Lib/SiegelWeil/SingularForms/CentreCoefficients.lean`, and
`New.Space.Splitting.centreCoeff` and `New.Space.Splitting.radicalCentre` in
`grh/src/Lib/Adelic/Witt/IwasawaDecomposition.lean`, of grh-lean at revision `72fead1`
(lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), where the adele ring is a single
ring; here the archimedean and finite components are separate.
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

/-! ### The centre of the radical and the Fourier coefficients along it -/

/-- The element `z_D(M) = 1 + k (M - M*) k* ε` of the centre of the unipotent radical of the
stabiliser of the adelic frame `k`, for `M ∈ M_p(𝔸)` given by its archimedean and finite
components: in each component the shear by the skew-hermitian matrix `M - M*`. -/
def adelicCenter (M : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) :
    adelicUnitaryGroup E s :=
  (Subgroup.prodEquiv _ _).symm
    (D.infiniteSplitting.shear (M.1 - M.1ᴴ) (by simp [neg_sub]),
      MulEquiv.subgroupCongr unitaryGroupOf_one
        (D.finiteSplitting.shear (M.2 - M.2ᴴ) (by simp [neg_sub])))

/-- The archimedean component of `z_D(M)` is the shear by `M_∞ - M_∞*` for the archimedean
adelic frames. -/
@[simp]
theorem adelicCenter_fst (M : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) :
    (D.adelicCenter M : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).1 =
      D.infiniteSplitting.shear (M.1 - M.1ᴴ) (by simp [neg_sub]) :=
  (rfl)

/-- The finite component of `z_D(M)` is the shear by `M_f - M_f*` for the finite adelic
frames. -/
@[simp]
theorem adelicCenter_snd (M : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) :
    (D.adelicCenter M : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).2 =
      D.finiteSplitting.shear (M.2 - M.2ᴴ) (by simp [neg_sub]) :=
  (rfl)

/-- `z_D(0)` is the identity. -/
@[simp]
theorem adelicCenter_zero : D.adelicCenter 0 = 1 := by
  refine Subtype.ext (Prod.ext ?_ ?_) <;> simp

/-- `z_D` is additive: `z_D(M + N) = z_D(M) z_D(N)`, componentwise the group law of the
shears. -/
theorem adelicCenter_add (M N : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) :
    D.adelicCenter (M + N) = D.adelicCenter M * D.adelicCenter N := by
  refine Subtype.ext (Prod.ext ?_ ?_)
  · rw [Subgroup.coe_mul, Prod.fst_mul, adelicCenter_fst, adelicCenter_fst, adelicCenter_fst,
      ← Subgroup.coe_mul, shear_mul_shear]
    congr 2
    simp only [Prod.fst_add, conjTranspose_add]
    abel
  · rw [Subgroup.coe_mul, Prod.snd_mul, adelicCenter_snd, adelicCenter_snd, adelicCenter_snd,
      ← Subgroup.coe_mul, shear_mul_shear]
    congr 2
    simp only [Prod.snd_add, conjTranspose_add]
    abel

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

/-! ### Line shifts and partial means -/

variable {j : Eˣ} (hj : star (j : E) = -j)

/-- The **line shift** `n_u(a)` along a column `u` of the core `V₀`, for an adelic row
`a ∈ M_{1 × p}(𝔸)`: the adelic unipotent element `n(x₀⁻¹ u a, 0)` with core displacement `u a`,
read in the adelic frame `x₀` of `V₀`. -/
def adelicLineShift (u : Matrix n₀ Unit E)
    (a : Matrix Unit p (InfiniteAdeleRing E) × Matrix Unit p 𝔸ᶠ[E]) : adelicUnitaryGroup E s :=
  D.adelicUnipotent hj
    ((V₀.frame.1 : Matrix n₀ n₀ (InfiniteAdeleRing E))⁻¹ * u.map (algebraMap E _) * a.1,
      (V₀.frame.2 : Matrix n₀ n₀ 𝔸ᶠ[E])⁻¹ * u.map (algebraMap E _) * a.2) 0

/-- The definition of the line shift `n_u(a) = n(x₀⁻¹ u a, 0)`. -/
theorem adelicLineShift_def (u : Matrix n₀ Unit E)
    (a : Matrix Unit p (InfiniteAdeleRing E) × Matrix Unit p 𝔸ᶠ[E]) :
    D.adelicLineShift hj u a = D.adelicUnipotent hj
      ((V₀.frame.1 : Matrix n₀ n₀ (InfiniteAdeleRing E))⁻¹ * u.map (algebraMap E _) * a.1,
        (V₀.frame.2 : Matrix n₀ n₀ 𝔸ᶠ[E])⁻¹ * u.map (algebraMap E _) * a.2) 0 :=
  (rfl)

/-- The line shift by the zero row is the identity. -/
@[simp]
theorem adelicLineShift_zero (u : Matrix n₀ Unit E) : D.adelicLineShift hj u 0 = 1 := by
  simp [adelicLineShift_def, ← Prod.zero_eq_mk]

/-- The line shift by a row over `E` is a rational point. -/
theorem adelicLineShift_mem_rationalPoints (u : Matrix n₀ Unit E) (r : Matrix Unit p E) :
    D.adelicLineShift hj u (r.map (algebraMap E _), r.map (algebraMap E _)) ∈
      V.rationalPoints := by
  have h := D.adelicUnipotent_mem_rationalPoints hj (u * r) 0
  simp only [Matrix.map_mul, Matrix.map_zero _ (map_zero _), ← Matrix.mul_assoc] at h
  simpa [adelicLineShift_def, ← Prod.zero_eq_mk] using h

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

end IsotropicSplitting

end TauCeti
