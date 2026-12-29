/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.CompactSupport
public import TauCeti.Geometry.Manifold.Riemannian.HodgeStar.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
import TauCeti.Algebra.Ring.NegOnePow
import TauCeti.Algebra.Ring.Parity
import TauCeti.Geometry.Manifold.DeRham.DegreeZero
import TauCeti.Geometry.Manifold.DifferentialForm.Squared
import TauCeti.Geometry.Manifold.Riemannian.VolumeForm.Divergence.Basic

/-!
# The codifferential and the Hodge Laplacian of an oriented Riemannian manifold

On an oriented Riemannian manifold `M` of dimension `m`, the codifferential of smooth real forms
of degree `j = k + 1` is

`d* = (-1) ^ (m (j + 1) + 1) ⋆ d ⋆ : Ω^(k+1)(M) → Ω^k(M)`,

built from the Hodge star `TauCeti.SmoothForm.hodgeStar` and the exterior derivative. With this
sign it is the formal adjoint of `d` for the pointwise inner product of forms integrated against
the Riemannian volume form (`TauCeti.Geometry.Manifold.Riemannian.Codifferential.Green`).

The codifferential does not depend on the orientation, since reversing it negates both stars,
it squares to zero, and it does not enlarge supports.

The Hodge Laplacian `Δ = d*d + dd*` of smooth `k`-forms (only `d*d` in degree `0` and only
`dd*` in the top degree) is the second-order operator of Hodge theory. It is the specialization to
`(d, d*)` of the general Laplacian `δD + Dδ` (`TauCeti.SmoothForm.laplacian`) of a family of
differentials `D` and codifferentials `δ`. The sign identities `⋆d*β = (-1) ^ (k + 1) d⋆β` and
`⋆dα = (-1) ^ (k + 1) d*⋆α` show that `Δ` commutes with the Hodge star, and on smooth functions
`Δf = -div grad f` agrees with minus the Laplace–Beltrami operator.

Commutators with smooth functions, the Koszul identity, and the principal symbols of `d*` and `Δ`
are in `TauCeti.Geometry.Manifold.Riemannian.Codifferential.Symbol`. The integrated `L²` pairing
of forms is in `TauCeti.Geometry.Manifold.Riemannian.HodgeStar.Pairing`, and Green's formulas,
formal adjointness, positivity, and the characterization of harmonic forms are in
`TauCeti.Geometry.Manifold.Riemannian.Codifferential.Green`.

## Main definitions

* `TauCeti.SmoothForm.codifferential`: the codifferential `d* = (-1) ^ (m (k + 2) + 1) ⋆ d ⋆` of
  smooth `(k + 1)`-forms.
* `TauCeti.SmoothForm.laplacian`: the Laplacian `δD + Dδ` of a family of differentials `D` and
  codifferentials `δ`, linear over any scalars acting on the coefficients.
* `TauCeti.SmoothForm.hodgeLaplacian`: the Hodge Laplacian `Δ = d*d + dd*` of smooth `k`-forms.
* `TauCeti.compactlySupportedForms.codifferential`,
  `TauCeti.compactlySupportedForms.hodgeLaplacian`: their restrictions to compactly supported
  forms.

## Main results

* `TauCeti.SmoothForm.hodgeStar_codifferential`: `⋆d*β = (-1) ^ (k + 1) d⋆β`.
* `TauCeti.SmoothForm.codifferential_neg_orientation`: `d*` does not depend on the orientation.
* `TauCeti.SmoothForm.codifferential_codifferential`: `d* d* = 0`.
* `TauCeti.SmoothForm.codifferential_hodgeStar_ofFunction_const`: `d* (c vol) = 0`.
* `TauCeti.SmoothForm.hodgeStar_mextDeriv`: `⋆dα = (-1) ^ (k + 1) d*⋆α`.
* `TauCeti.SmoothForm.codifferential_hodgeStar_of_mextDerivₗ_eq_zero`: `d*⋆α = 0` for a closed
  form `α`.
* `TauCeti.SmoothForm.codifferential_eq_of_add_hodgeStar_eq`: in the middle degree, a closed form
  `F` with `F + ⋆F = G` has `d*F = d*G`.
* `TauCeti.SmoothForm.codifferential_apply_eq_neg_divergence_metricDual`: on one-forms,
  `d*σ = -div σ♯`.
* `TauCeti.SmoothForm.laplacian_add_smul`: the Laplacian of `(D + t D', δ + t δ')` is a quadratic
  polynomial in `t`.
* `TauCeti.SmoothForm.map_laplacian`: a family of additive maps to forms of complementary
  degree, such as the Hodge star, intertwines two Laplacians when it intertwines their halves
  `δD` and `Dδ`, and `TauCeti.SmoothForm.hodgeStar_hodgeLaplacian`: `⋆Δ = Δ⋆`.
* `TauCeti.SmoothForm.hodgeLaplacian_eq_ofFunction_neg_laplaceBeltrami`: on functions,
  `Δf = -div grad f`.

## References

* F. W. Warner, *Foundations of Differentiable Manifolds and Lie Groups*, Graduate Texts in
  Mathematics 94, Springer (1983), §6.1–6.2.
-/

public section

noncomputable section

open Bundle Filter Set
open scoped Manifold ContDiff Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

namespace SmoothForm

section Codifferential

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {m k l : ℕ}

/-- The codifferential `d* = (-1) ^ (m (k + 2) + 1) ⋆ d ⋆` of smooth `(k + 1)`-forms on an
oriented Riemannian manifold of dimension `m = k + 1 + l`. For forms of degree `j = k + 1` the
sign is `(-1) ^ (m (j + 1) + 1)`, which makes `d*` the formal adjoint of the exterior derivative
(`TauCeti.SmoothForm.integralTopForm_inner_mextDeriv_eq_inner_codifferential`). -/
def codifferential (o : Manifold.Orientation I M (Fin m)) (hkl : k + 1 + l = m) :
    SmoothForm I M ℝ (k + 1) →ₗ[ℝ] SmoothForm I M ℝ k :=
  (-1 : ℝ) ^ (m * (k + 2) + 1) •
    hodgeStar o (show l + 1 + k = m by omega) ∘ₗ mextDerivₗ I l ∘ₗ hodgeStar o hkl

/-- The codifferential is `(-1) ^ (m (k + 2) + 1) ⋆ d ⋆`. -/
theorem codifferential_apply (o : Manifold.Orientation I M (Fin m)) (hkl : k + 1 + l = m)
    (hlk : l + 1 + k = m) (β : SmoothForm I M ℝ (k + 1)) :
    codifferential o hkl β =
      (-1 : ℝ) ^ (m * (k + 2) + 1) • hodgeStar o hlk (mextDerivₗ I l (hodgeStar o hkl β)) :=
  (rfl)

/-- The value of the codifferential at a point depends only on the germ of the form there. -/
theorem codifferential_congr_of_eventuallyEq (o : Manifold.Orientation I M (Fin m))
    (hkl : k + 1 + l = m) {α β : SmoothForm I M ℝ (k + 1)} {x : M}
    (h : ∀ᶠ y in 𝓝 x, α.val y = β.val y) :
    (codifferential o hkl α).val x = (codifferential o hkl β).val x := by
  have hstar : ∀ᶠ y in 𝓝 x,
      RoughForm.hodgeStar o hkl α.val y = RoughForm.hodgeStar o hkl β.val y :=
    h.mono fun y hy ↦ by rw [RoughForm.hodgeStar_apply, RoughForm.hodgeStar_apply, hy]
  have hd := mextDeriv_congr_of_eventuallyEq hstar
  have hlk : l + 1 + k = m := by omega
  rw [codifferential_apply o hkl hlk, codifferential_apply o hkl hlk]
  simp only [SetLike.val_smul, Pi.smul_apply, coe_hodgeStar, RoughForm.hodgeStar_apply,
    mextDerivₗ_apply, hd]

/-- **The Hodge star of the codifferential**: `⋆d*β = (-1) ^ (k + 1) d⋆β` for a
`(k + 1)`-form `β`. -/
theorem hodgeStar_codifferential (o : Manifold.Orientation I M (Fin m)) (hkl : k + 1 + l = m)
    (hkl' : k + (l + 1) = m) (β : SmoothForm I M ℝ (k + 1)) :
    hodgeStar o hkl' (codifferential o hkl β) =
      (-1 : ℝ) ^ (k + 1) • mextDerivₗ I l (hodgeStar o hkl β) := by
  rw [codifferential_apply o hkl (by omega : l + 1 + k = m), map_smul, hodgeStar_hodgeStar,
    smul_smul, neg_one_pow_mul_neg_one_pow_eq_neg_one_pow_add_one hkl]

/-- The codifferential does not depend on the orientation: reversing it negates both Hodge
stars. -/
@[simp]
theorem codifferential_neg_orientation (o : Manifold.Orientation I M (Fin m))
    (hkl : k + 1 + l = m) : codifferential (-o) hkl = codifferential o hkl := by
  have hlk : l + 1 + k = m := by omega
  ext β : 1
  simp only [codifferential_apply _ hkl hlk, hodgeStar_neg_orientation, map_neg, neg_neg]

/-- **The codifferential squares to zero**: `d* d* β = 0`, since `⋆⋆` is a sign and
`d d = 0`. -/
@[simp]
theorem codifferential_codifferential {l' : ℕ} (o : Manifold.Orientation I M (Fin m))
    (hkl : k + 1 + l = m) (hkl' : k + 1 + 1 + l' = m) (β : SmoothForm I M ℝ (k + 1 + 1)) :
    codifferential o hkl (codifferential o hkl' β) = 0 := by
  obtain rfl : l = l' + 1 := by omega
  rw [codifferential_apply o hkl (by omega), codifferential_apply o hkl' (by omega), map_smul,
    map_smul, hodgeStar_hodgeStar, map_smul, map_smul,
    ← LinearMap.comp_apply (mextDerivₗ I (l' + 1)) (mextDerivₗ I l'), mextDerivₗ_comp_mextDerivₗ]
  simp

/-- The codifferential squares to zero as a linear map: `d* ∘ d* = 0`. -/
@[simp]
theorem codifferential_comp_codifferential {l' : ℕ} (o : Manifold.Orientation I M (Fin m))
    (hkl : k + 1 + l = m) (hkl' : k + 1 + 1 + l' = m) :
    codifferential o hkl ∘ₗ codifferential o hkl' = 0 :=
  LinearMap.ext (codifferential_codifferential o hkl hkl')

/-- **Constant multiples of the volume form are coclosed**: `d* (c vol) = 0`, since
`⋆(c vol) = c` is constant and `d c = 0`. -/
@[simp]
theorem codifferential_hodgeStar_ofFunction_const (o : Manifold.Orientation I M (Fin m))
    (hkl : k + 1 + 0 = m) (hl : 0 + (k + 1) = m) (c : ℝ) :
    codifferential o hkl (hodgeStar o hl (ofFunction (ContMDiffMap.const c : C^∞⟮I, M; ℝ⟯))) =
      0 := by
  rw [codifferential_apply o hkl (by omega), hodgeStar_hodgeStar]
  simp only [map_smul, mextDerivₗ_ofFunction_const, smul_zero, map_zero]

/-- The codifferential does not enlarge supports. -/
theorem tsupport_codifferential_subset (o : Manifold.Orientation I M (Fin m))
    (hkl : k + 1 + l = m) (β : SmoothForm I M ℝ (k + 1)) :
    _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) (codifferential o hkl β).val ⊆
      _root_.tsupport (α := E [⋀^Fin (k + 1)]→L[ℝ] ℝ) β.val := by
  rw [codifferential_apply o hkl (by omega : l + 1 + k = m), Submodule.coe_smul, coe_hodgeStar,
    mextDerivₗ_apply, coe_hodgeStar]
  refine (RoughForm.tsupport_smul_subset _ _).trans ?_
  refine (RoughForm.tsupport_hodgeStar_subset o _ _).trans ?_
  refine (RoughForm.tsupport_mextDeriv_subset _).trans ?_
  exact RoughForm.tsupport_hodgeStar_subset o hkl β.val

/-- The codifferential of a compactly supported form is compactly supported. -/
theorem codifferential_mem_compactlySupportedForms (o : Manifold.Orientation I M (Fin m))
    (hkl : k + 1 + l = m) {β : SmoothForm I M ℝ (k + 1)}
    (hβ : β ∈ compactlySupportedForms I M (k + 1)) :
    codifferential o hkl β ∈ compactlySupportedForms I M k :=
  (mem_compactlySupportedForms I).2 (((mem_compactlySupportedForms I).1 hβ).of_isClosed_subset
    (_root_.isClosed_tsupport _) (tsupport_codifferential_subset o hkl β))

/-- `⋆dα = (-1) ^ (k + 1) d*⋆α` for a `k`-form `α`: the Hodge star of the exterior derivative is,
up to sign, the codifferential of the Hodge star. -/
theorem hodgeStar_mextDeriv (o : Manifold.Orientation I M (Fin m)) (hkl : k + (l + 1) = m)
    (hlk : l + 1 + k = m) (hkl' : k + 1 + l = m) (α : SmoothForm I M ℝ k) :
    hodgeStar o hkl' (mextDerivₗ I k α) =
      (-1 : ℝ) ^ (k + 1) • codifferential o hlk (hodgeStar o hkl α) := by
  rw [codifferential_apply o hlk hkl', hodgeStar_hodgeStar, map_smul, map_smul, smul_smul,
    smul_smul, neg_one_pow_mul_neg_one_pow_mul_neg_one_pow_eq_one hkl, one_smul]

/-- **The Hodge star of a closed form is coclosed**: `d*⋆α = 0` for a `k`-form `α` with `dα = 0`,
since `⋆dα = (-1) ^ (k + 1) d*⋆α`. -/
theorem codifferential_hodgeStar_of_mextDerivₗ_eq_zero (o : Manifold.Orientation I M (Fin m))
    (hkl : k + (l + 1) = m) (hlk : l + 1 + k = m) {α : SmoothForm I M ℝ k}
    (hα : mextDerivₗ I k α = 0) : codifferential o hlk (hodgeStar o hkl α) = 0 := by
  have h := hodgeStar_mextDeriv o hkl hlk (by omega) α
  rw [hα, map_zero, eq_comm, smul_eq_zero] at h
  exact h.resolve_left (pow_ne_zero _ (by norm_num))

/-- **Prescribing `F + ⋆F` prescribes the codifferential**: on an oriented Riemannian manifold of
dimension `2 (k + 1)`, a closed `(k + 1)`-form `F` with `F + ⋆F = G` has `d*F = d*G`, since `⋆F`
is coclosed. For the curvature `F` of a connection on a line bundle over a four-manifold, the
Seiberg–Witten curvature equation prescribes `F + ⋆F`, and with it `d*F`. -/
theorem codifferential_eq_of_add_hodgeStar_eq (o : Manifold.Orientation I M (Fin m))
    (hkl : k + 1 + (k + 1) = m) {F G : SmoothForm I M ℝ (k + 1)}
    (hF : mextDerivₗ I (k + 1) F = 0) (hG : F + hodgeStar o hkl F = G) :
    codifferential o hkl F = codifferential o hkl G := by
  rw [← hG, map_add, codifferential_hodgeStar_of_mextDerivₗ_eq_zero o hkl hkl hF, add_zero]

/-- **The codifferential of a one-form is minus the divergence of its metric dual**: on an
oriented Riemannian manifold of dimension `l + 1`, `d*σ = -div σ♯` for a smooth one-form `σ`. -/
theorem codifferential_apply_eq_neg_divergence_metricDual
    (o : Manifold.Orientation I M (Fin m)) (hkl : 0 + 1 + l = m) (σ : SmoothForm I M ℝ 1) (x : M) :
    (codifferential o hkl σ).val x 0 = -Manifold.divergence I (RoughForm.metricDual σ.val) x := by
  obtain rfl : m = l + 1 := by omega
  -- `d*σ = -⋆d⋆σ = -⋆d(ι_{σ♯} vol) = -⋆((div σ♯) vol) = -div σ♯`.
  rw [codifferential_apply o hkl (by omega)]
  simp only [SetLike.val_smul, coe_hodgeStar, mextDerivₗ_apply]
  rw [RoughForm.hodgeStar_eq_interior_metricDual o (by omega),
    mextDeriv_interior_riemannianVolumeForm o fun y ↦ σ.mdifferentiableAt_metricDual y,
    RoughForm.hodgeStar_smul_riemannianVolumeForm,
    Odd.neg_one_pow (n := (l + 1) * (0 + 2) + 1) ⟨l + 1, by ring⟩]
  simp

end Codifferential

/-! ### The Laplacian of a differential and a codifferential -/

section Laplacian

variable [IsManifold I 1 M] {m k l : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {S : Type*} [Semiring S] [Module S F] [ContinuousConstSMul S F] [SMulCommClass ℝ S F]
  (D : ∀ k, SmoothForm I M F k →ₗ[S] SmoothForm I M F (k + 1))
  (δ : ∀ {k l : ℕ}, k + 1 + l = m → SmoothForm I M F (k + 1) →ₗ[S] SmoothForm I M F k)

/-- The Laplacian `δD + Dδ` of smooth `F`-valued `k`-forms on a manifold of dimension `m = k + l`,
built from a family of `S`-linear differentials `D : Ω^k → Ω^(k+1)` and a family of `S`-linear
codifferentials `δ : Ω^(k+1) → Ω^k`, for scalars `S` acting on the coefficients. In degree `0`
only `δD` is present, and in the top degree `k = m` only `Dδ` is present; on a zero-dimensional
manifold it is zero. The Hodge Laplacian (`TauCeti.SmoothForm.hodgeLaplacian`) is the real case
`D = d`, `δ = d*`, and the Dolbeault Laplacian
(`TauCeti.SmoothAlmostComplexStructure.delBarLaplacian`) is the complex case `D = ∂bar`,
`δ = ∂bar*`. For real-valued forms, when `δ` is the formal adjoint of `D`, this Laplacian is
formally self-adjoint and nonnegative
(`TauCeti.SmoothForm.integralTopForm_inner_laplacian_eq_inner_laplacian`,
`TauCeti.SmoothForm.integralTopForm_inner_laplacian_self_nonneg`). -/
def laplacian : ∀ {k l : ℕ}, k + l = m → SmoothForm I M F k →ₗ[S] SmoothForm I M F k
  | 0, 0, _ => 0
  | 0, l + 1, hkl => δ (show 0 + 1 + l = m by omega) ∘ₗ D 0
  | k + 1, 0, hkl => D k ∘ₗ δ hkl
  | k + 1, l + 1, hkl => δ (show k + 1 + 1 + l = m by omega) ∘ₗ D (k + 1) + D k ∘ₗ δ hkl

/-- On a zero-dimensional manifold the Laplacian of functions is zero. -/
@[simp]
theorem laplacian_zero_zero (hkl : 0 + 0 = m) (f : SmoothForm I M F 0) :
    laplacian D δ hkl f = 0 :=
  (rfl)

/-- In positive dimension the Laplacian of functions is `δDf`. -/
theorem laplacian_zero_add_one (hkl : 0 + (l + 1) = m) (hkl' : 0 + 1 + l = m)
    (f : SmoothForm I M F 0) : laplacian D δ hkl f = δ hkl' (D 0 f) :=
  (rfl)

/-- In the top degree the Laplacian is `Dδα`. -/
theorem laplacian_add_one_zero (hkl : k + 1 + 0 = m) (α : SmoothForm I M F (k + 1)) :
    laplacian D δ hkl α = D k (δ hkl α) :=
  (rfl)

/-- Strictly between degree `0` and the top degree the Laplacian is `δDα + Dδα`. -/
theorem laplacian_add_one_add_one (hkl : k + 1 + (l + 1) = m) (hkl' : k + 1 + 1 + l = m)
    (α : SmoothForm I M F (k + 1)) :
    laplacian D δ hkl α = δ hkl' (D (k + 1) α) + D k (δ hkl α) :=
  (rfl)

/-- **The Laplacian of a deformed pair.** For the differentials `D + t D'` and the
codifferentials `δ + t δ'`, the Laplacian is the quadratic polynomial
`(δD + Dδ) + t ((δ'D + Dδ') + (δD' + D'δ)) + t² (δ'D' + D'δ')` in `t`, in every degree. -/
theorem laplacian_add_smul {R : Type*} [CommSemiring R] [Module R F] [ContinuousConstSMul R F]
    [SMulCommClass ℝ R F] (D : ∀ k, SmoothForm I M F k →ₗ[R] SmoothForm I M F (k + 1))
    (δ : ∀ {k l : ℕ}, k + 1 + l = m → SmoothForm I M F (k + 1) →ₗ[R] SmoothForm I M F k)
    (D' : ∀ k, SmoothForm I M F k →ₗ[R] SmoothForm I M F (k + 1))
    (δ' : ∀ {k l : ℕ}, k + 1 + l = m → SmoothForm I M F (k + 1) →ₗ[R] SmoothForm I M F k)
    (t : R) (hkl : k + l = m) :
    laplacian (fun k ↦ D k + t • D' k) (fun hkl ↦ δ hkl + t • δ' hkl) hkl =
      laplacian D δ hkl + t • (laplacian D δ' hkl + laplacian D' δ hkl) +
        t ^ 2 • laplacian D' δ' hkl := by
  ext α : 1
  rcases k with _ | k <;> rcases l with _ | l
  · simp
  · have h : 0 + 1 + l = m := by omega
    simp only [LinearMap.add_apply, LinearMap.smul_apply, laplacian_zero_add_one _ _ hkl h,
      map_add, map_smul, smul_add, pow_two, mul_smul]
    abel
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, laplacian_add_one_zero _ _ hkl,
      map_add, map_smul, smul_add, pow_two, mul_smul]
    abel
  · have h : k + 1 + 1 + l = m := by omega
    simp only [LinearMap.add_apply, LinearMap.smul_apply, laplacian_add_one_add_one _ _ hkl h,
      map_add, map_smul, smul_add, pow_two, mul_smul]
    abel

variable {D δ}

/-- **The Laplacian commutes with a square-zero differential**: if `D ∘ D = 0`, then
`Δ(Dα) = D(Δα)`, both sides being `DδDα`. -/
theorem laplacian_D (hD : ∀ k (α : SmoothForm I M F k), D (k + 1) (D k α) = 0)
    (hkl : k + 1 + l = m) (hkl' : k + (l + 1) = m) (α : SmoothForm I M F k) :
    laplacian D δ hkl (D k α) = D k (laplacian D δ hkl' α) := by
  rcases k with _ | k <;> rcases l with _ | l
  · rw [laplacian_add_one_zero D δ hkl, laplacian_zero_add_one D δ hkl' (by omega)]
  · rw [laplacian_add_one_add_one D δ hkl (by omega), laplacian_zero_add_one D δ hkl' (by omega)]
    simp [hD]
  · rw [laplacian_add_one_zero D δ hkl, laplacian_add_one_add_one D δ hkl' (by omega)]
    simp [hD]
  · rw [laplacian_add_one_add_one D δ hkl (by omega),
      laplacian_add_one_add_one D δ hkl' (by omega)]
    simp [hD]

/-- **The Laplacian commutes with a square-zero codifferential**: if `δ ∘ δ = 0`, then
`Δ(δβ) = δ(Δβ)`, both sides being `δDδβ`. -/
theorem laplacian_δ
    (hδ : ∀ {k l l' : ℕ} (hkl : k + 1 + l = m) (hkl' : k + 1 + 1 + l' = m)
      (β : SmoothForm I M F (k + 1 + 1)), δ hkl (δ hkl' β) = 0)
    (hkl : k + 1 + l = m) (hkl' : k + (l + 1) = m) (β : SmoothForm I M F (k + 1)) :
    laplacian D δ hkl' (δ hkl β) = δ hkl (laplacian D δ hkl β) := by
  rcases k with _ | k <;> rcases l with _ | l
  · rw [laplacian_zero_add_one D δ hkl' (by omega), laplacian_add_one_zero D δ hkl]
  · rw [laplacian_zero_add_one D δ hkl' (by omega), laplacian_add_one_add_one D δ hkl (by omega)]
    simp [hδ]
  · rw [laplacian_add_one_add_one D δ hkl' (by omega), laplacian_add_one_zero D δ hkl]
    simp [hδ]
  · rw [laplacian_add_one_add_one D δ hkl' (by omega),
      laplacian_add_one_add_one D δ hkl (by omega)]
    simp [hδ]

/-- If `D` and `δ` do not enlarge supports, then neither does their Laplacian. -/
theorem tsupport_laplacian_subset
    (hD : ∀ {k : ℕ} (α : SmoothForm I M F k),
      _root_.tsupport (α := E [⋀^Fin (k + 1)]→L[ℝ] F) (D k α).val ⊆
        _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] F) α.val)
    (hδ : ∀ {k l : ℕ} (hkl : k + 1 + l = m) (β : SmoothForm I M F (k + 1)),
      _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] F) (δ hkl β).val ⊆
        _root_.tsupport (α := E [⋀^Fin (k + 1)]→L[ℝ] F) β.val)
    (hkl : k + l = m) (α : SmoothForm I M F k) :
    _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] F) (laplacian D δ hkl α).val ⊆
      _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] F) α.val := by
  -- Both `δD` and `Dδ` do not enlarge supports.
  rcases k with _ | k <;> rcases l with _ | l
  · rw [laplacian_zero_zero D δ, ← zero_smul ℝ α, Submodule.coe_smul]
    exact RoughForm.tsupport_smul_subset (F := F) _ _
  · exact (hδ _ _).trans (hD α)
  · exact (hD _).trans (hδ hkl α)
  · rw [laplacian_add_one_add_one D δ hkl (by omega), Submodule.coe_add]
    exact (tsupport_add _ _).trans
      (union_subset ((hδ _ _).trans (hD α)) ((hD _).trans (hδ hkl α)))

/-- **A map to forms of complementary degree intertwines two Laplacians** `δD + Dδ` and
`δ'D' + D'δ'` as soon as it intertwines their two halves: if a family `T` of additive maps
from `k`-forms to `l`-forms, `k + l = m`, satisfies `TδDα = D'δ'Tα` and `TDδβ = δ'D'Tβ` in all
degrees, then `TΔα = Δ'Tα`. The Hodge star with `D = D' = d`, `δ = δ' = d*` is such a family
(`TauCeti.SmoothForm.hodgeStar_hodgeLaplacian`), and so are the complex-linear and the conjugate
Hodge stars for the Dolbeault Laplacians
(`TauCeti.SmoothAlmostComplexStructure.complexHodgeStar_delBarLaplacian`). -/
theorem map_laplacian {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] {S' : Type*}
    [Semiring S'] [Module S' F'] [ContinuousConstSMul S' F'] [SMulCommClass ℝ S' F']
    (T : ∀ {k l : ℕ}, k + l = m → SmoothForm I M F k →+ SmoothForm I M F' l)
    (D' : ∀ k, SmoothForm I M F' k →ₗ[S'] SmoothForm I M F' (k + 1))
    (δ' : ∀ {k l : ℕ}, k + 1 + l = m → SmoothForm I M F' (k + 1) →ₗ[S'] SmoothForm I M F' k)
    (hup : ∀ {k l : ℕ} (hkl : k + 1 + l = m) (hkl' : k + (l + 1) = m) (hlk : l + 1 + k = m)
      (α : SmoothForm I M F k), T hkl' (δ hkl (D k α)) = D' l (δ' hlk (T hkl' α)))
    (hdown : ∀ {k l : ℕ} (hkl : k + 1 + l = m) (hlk : l + 1 + k = m)
      (β : SmoothForm I M F (k + 1)), T hkl (D k (δ hkl β)) = δ' hlk (D' l (T hkl β)))
    (hkl : k + l = m) (hlk : l + k = m) (α : SmoothForm I M F k) :
    T hkl (laplacian D δ hkl α) = laplacian D' δ' hlk (T hkl α) := by
  rcases k with _ | k <;> rcases l with _ | l
  · simp
  · rw [laplacian_zero_add_one D δ hkl (by omega), laplacian_add_one_zero,
      hup (by omega) hkl hlk]
  · rw [laplacian_add_one_zero, laplacian_zero_add_one D' δ' hlk (by omega),
      hdown (l := 0) hkl (by omega)]
  · rw [laplacian_add_one_add_one D δ hkl (by omega),
      laplacian_add_one_add_one D' δ' hlk (by omega), map_add,
      hup (k := k + 1) (l := l) (by omega) (by omega) (by omega),
      hdown (k := k) (l := l + 1) (by omega) (by omega)]
    exact add_comm _ _

end Laplacian

section CompactSupport

variable [IsManifold I 1 M] {m k l : ℕ}
  {D : ∀ k, SmoothForm I M ℝ k →ₗ[ℝ] SmoothForm I M ℝ (k + 1)}
  {δ : ∀ {k l : ℕ}, k + 1 + l = m → SmoothForm I M ℝ (k + 1) →ₗ[ℝ] SmoothForm I M ℝ k}

/-- If `D` and `δ` preserve compact support, then so does their Laplacian. -/
theorem laplacian_mem_compactlySupportedForms
    (hD : ∀ {k : ℕ} {α : SmoothForm I M ℝ k},
      α ∈ compactlySupportedForms I M k → D k α ∈ compactlySupportedForms I M (k + 1))
    (hδ : ∀ {k l : ℕ} (hkl : k + 1 + l = m) {β : SmoothForm I M ℝ (k + 1)},
      β ∈ compactlySupportedForms I M (k + 1) → δ hkl β ∈ compactlySupportedForms I M k)
    (hkl : k + l = m) {α : SmoothForm I M ℝ k} (hα : α ∈ compactlySupportedForms I M k) :
    laplacian D δ hkl α ∈ compactlySupportedForms I M k := by
  rcases k with _ | k <;> rcases l with _ | l
  · simp
  · exact hδ _ (hD hα)
  · exact hD (hδ hkl hα)
  · exact add_mem (hδ _ (hD hα)) (hD (hδ hkl hα))

end CompactSupport

/-! ### The Hodge Laplacian -/

section HodgeLaplacian

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] {m k l : ℕ}

/-- The Hodge Laplacian `Δ = d*d + dd*` of smooth `k`-forms on an oriented Riemannian manifold of
dimension `m = k + l`. In degree `0` only `d*d` is present, and in the top degree `k = m` only
`dd*` is present, since there are no forms of negative degree and the `(m + 1)`-forms vanish; on
a zero-dimensional manifold it is zero. This is the nonnegative sign convention:
`0 ≤ ∫_M ⟨Δα, α⟩ vol` (`TauCeti.SmoothForm.integralTopForm_inner_hodgeLaplacian_self_nonneg`).
It is the Laplacian `TauCeti.SmoothForm.laplacian` of `D = d` and `δ = d*`. -/
def hodgeLaplacian (o : Manifold.Orientation I M (Fin m)) :
    ∀ {k l : ℕ}, k + l = m → SmoothForm I M ℝ k →ₗ[ℝ] SmoothForm I M ℝ k :=
  laplacian (mextDerivₗ I) fun hkl ↦ codifferential o hkl

/-- The Hodge Laplacian is the Laplacian of the pair `(d, d*)`. -/
theorem hodgeLaplacian_def (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) :
    hodgeLaplacian o hkl = laplacian (mextDerivₗ I) (fun hkl ↦ codifferential o hkl) hkl :=
  (rfl)

/-- On a zero-dimensional manifold the Hodge Laplacian of functions is zero. -/
@[simp]
theorem hodgeLaplacian_zero_zero (o : Manifold.Orientation I M (Fin m)) (hkl : 0 + 0 = m)
    (f : SmoothForm I M ℝ 0) : hodgeLaplacian o hkl f = 0 :=
  (rfl)

/-- In positive dimension the Hodge Laplacian of functions is `Δf = d*df`. -/
theorem hodgeLaplacian_zero_add_one (o : Manifold.Orientation I M (Fin m))
    (hkl : 0 + (l + 1) = m) (hkl' : 0 + 1 + l = m) (f : SmoothForm I M ℝ 0) :
    hodgeLaplacian o hkl f = codifferential o hkl' (mextDerivₗ I 0 f) :=
  (rfl)

/-- In the top degree the Hodge Laplacian is `Δα = dd*α`. -/
theorem hodgeLaplacian_add_one_zero (o : Manifold.Orientation I M (Fin m))
    (hkl : k + 1 + 0 = m) (α : SmoothForm I M ℝ (k + 1)) :
    hodgeLaplacian o hkl α = mextDerivₗ I k (codifferential o hkl α) :=
  (rfl)

/-- Strictly between degree `0` and the top degree the Hodge Laplacian is `Δα = d*dα + dd*α`. -/
theorem hodgeLaplacian_add_one_add_one (o : Manifold.Orientation I M (Fin m))
    (hkl : k + 1 + (l + 1) = m) (hkl' : k + 1 + 1 + l = m) (α : SmoothForm I M ℝ (k + 1)) :
    hodgeLaplacian o hkl α =
      codifferential o hkl' (mextDerivₗ I (k + 1) α) + mextDerivₗ I k (codifferential o hkl α) :=
  (rfl)

/-- In positive dimension the Hodge Laplacian of functions is `Δ = d* ∘ d`. -/
theorem hodgeLaplacian_zero_add_one_eq_comp (o : Manifold.Orientation I M (Fin m))
    (hkl : 0 + (l + 1) = m) (hkl' : 0 + 1 + l = m) :
    hodgeLaplacian o hkl = codifferential o hkl' ∘ₗ mextDerivₗ I 0 :=
  (rfl)

/-- In the top degree the Hodge Laplacian is `Δ = d ∘ d*`. -/
theorem hodgeLaplacian_add_one_zero_eq_comp (o : Manifold.Orientation I M (Fin m))
    (hkl : k + 1 + 0 = m) : hodgeLaplacian o hkl = mextDerivₗ I k ∘ₗ codifferential o hkl :=
  (rfl)

/-- Strictly between degree `0` and the top degree the Hodge Laplacian is
`Δ = d* ∘ d + d ∘ d*`. -/
theorem hodgeLaplacian_add_one_add_one_eq_comp_add_comp (o : Manifold.Orientation I M (Fin m))
    (hkl : k + 1 + (l + 1) = m) (hkl' : k + 1 + 1 + l = m) :
    hodgeLaplacian o hkl =
      codifferential o hkl' ∘ₗ mextDerivₗ I (k + 1) + mextDerivₗ I k ∘ₗ codifferential o hkl :=
  (rfl)

/-- **The Hodge Laplacian commutes with the exterior derivative**: `Δ(dα) = d(Δα)`. -/
theorem hodgeLaplacian_mextDerivₗ (o : Manifold.Orientation I M (Fin m)) (hkl : k + 1 + l = m)
    (hkl' : k + (l + 1) = m) (α : SmoothForm I M ℝ k) :
    hodgeLaplacian o hkl (mextDerivₗ I k α) = mextDerivₗ I k (hodgeLaplacian o hkl' α) :=
  laplacian_D (fun k α ↦ LinearMap.congr_fun (mextDerivₗ_comp_mextDerivₗ I k) α) hkl hkl' α

/-- **The Hodge Laplacian commutes with the codifferential**: `Δ(d*β) = d*(Δβ)`. -/
theorem hodgeLaplacian_codifferential (o : Manifold.Orientation I M (Fin m))
    (hkl : k + 1 + l = m) (hkl' : k + (l + 1) = m) (β : SmoothForm I M ℝ (k + 1)) :
    hodgeLaplacian o hkl' (codifferential o hkl β) =
      codifferential o hkl (hodgeLaplacian o hkl β) :=
  laplacian_δ (fun hkl hkl' β ↦ codifferential_codifferential o hkl hkl' β) hkl hkl' β

/-- The Hodge Laplacian does not depend on the orientation. -/
@[simp]
theorem hodgeLaplacian_neg_orientation (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) :
    hodgeLaplacian (-o) hkl = hodgeLaplacian o hkl := by
  ext α : 1
  rcases k with _ | k <;> rcases l with _ | l
  · simp
  · simp [hodgeLaplacian_zero_add_one _ hkl (by omega)]
  · simp [hodgeLaplacian_add_one_zero]
  · simp [hodgeLaplacian_add_one_add_one _ hkl (by omega)]

/-- The Hodge Laplacian does not enlarge supports. -/
theorem tsupport_hodgeLaplacian_subset (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (α : SmoothForm I M ℝ k) :
    _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) (hodgeLaplacian o hkl α).val ⊆
      _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) α.val :=
  tsupport_laplacian_subset
    (fun α ↦ by rw [mextDerivₗ_apply]; exact RoughForm.tsupport_mextDeriv_subset _)
    (tsupport_codifferential_subset o) hkl α

/-- The Hodge Laplacian of a compactly supported form is compactly supported. -/
theorem hodgeLaplacian_mem_compactlySupportedForms (o : Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) {α : SmoothForm I M ℝ k} (hα : α ∈ compactlySupportedForms I M k) :
    hodgeLaplacian o hkl α ∈ compactlySupportedForms I M k :=
  (mem_compactlySupportedForms I).2 (((mem_compactlySupportedForms I).1 hα).of_isClosed_subset
    (_root_.isClosed_tsupport _) (tsupport_hodgeLaplacian_subset o hkl α))

/-- **The Hodge star commutes with the Hodge Laplacian**: `⋆Δα = Δ⋆α`. -/
theorem hodgeStar_hodgeLaplacian (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (hlk : l + k = m) (α : SmoothForm I M ℝ k) :
    hodgeStar o hkl (hodgeLaplacian o hkl α) = hodgeLaplacian o hlk (hodgeStar o hkl α) := by
  -- `⋆d*d = dd*⋆` and `⋆dd* = d*d⋆`, by the sign identities for `⋆d` and `⋆d*`.
  refine map_laplacian (fun hkl ↦ (hodgeStar o hkl).toAddMonoidHom) _ _ (fun hkl hkl' hlk α ↦ ?_)
    (fun hkl hlk α ↦ ?_) hkl hlk α
  · rw [LinearMap.toAddMonoidHom_coe, hodgeStar_codifferential o hkl hkl',
      hodgeStar_mextDeriv o hkl' hlk hkl, map_smul, neg_one_pow_smul_neg_one_pow_smul]
  · rw [LinearMap.toAddMonoidHom_coe, hodgeStar_mextDeriv o (by omega) hlk hkl,
      hodgeStar_codifferential o hkl (by omega), map_smul, neg_one_pow_smul_neg_one_pow_smul]

/-! ### Functions -/

/-- **The Hodge Laplacian of a function is minus its Laplace–Beltrami operator**: for a smooth
`0`-form `f`, with underlying function `x ↦ f x 0`, `Δf = d*df = -div grad f`. -/
theorem hodgeLaplacian_eq_ofFunction_neg_laplaceBeltrami (o : Manifold.Orientation I M (Fin m))
    (hl : 0 + l = m) (f : SmoothForm I M ℝ 0) :
    (hodgeLaplacian o hl f : RoughForm I M ℝ 0) =
      RoughForm.ofFunction I (-Manifold.laplaceBeltrami I fun x ↦ f.val x 0) := by
  set g : M → ℝ := fun x ↦ f.val x 0
  have hf : f.val = RoughForm.ofFunction I g := RoughForm.eq_ofFunction _
  rcases l with _ | l
  · -- In dimension zero both sides vanish: the divergence is the trace of an endomorphism of the
    -- zero space.
    obtain rfl : m = 0 := by omega
    have : Subsingleton E := Module.finrank_zero_iff.1 (by simpa using o.card_eq.symm)
    funext x
    ext v
    have hA (A : Module.End ℝ (TangentSpace I x)) : A = 0 :=
      LinearMap.ext fun _ ↦ Subsingleton.elim (α := E) _ _
    rw [hodgeLaplacian_zero_zero, RoughForm.ofFunction_apply, Pi.neg_apply,
      Manifold.laplaceBeltrami_def, Manifold.divergence_def, hA (_ : _ →L[ℝ] _).toLinearMap,
      map_zero, neg_zero]
    simp
  · -- `Δf = d*df = -div (df)♯ = -div grad f`.
    rw [hodgeLaplacian_zero_add_one o hl (by omega)]
    funext x
    ext v
    rw [Subsingleton.elim v 0, codifferential_apply_eq_neg_divergence_metricDual, mextDerivₗ_apply,
      hf, RoughForm.metricDual_mextDeriv_ofFunction]
    simp [Manifold.laplaceBeltrami_def]

/-- The Hodge Laplacian of the `0`-form of a smooth function takes the value minus its
Laplace–Beltrami operator at each point. -/
theorem hodgeLaplacian_ofFunction_apply_zero (o : Manifold.Orientation I M (Fin m))
    (hl : 0 + l = m) (f : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯) (x : M) :
    (hodgeLaplacian o hl (ofFunction f)).val x 0 = -Manifold.laplaceBeltrami I f x := by
  have h := congrFun (hodgeLaplacian_eq_ofFunction_neg_laplaceBeltrami o hl (ofFunction f)) x
  rw [ofFunction_apply_zero] at h
  rw [h, RoughForm.ofFunction_apply, Pi.neg_apply]

end HodgeLaplacian

end SmoothForm

namespace compactlySupportedForms

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] {m k l : ℕ}

/-- The codifferential of compactly supported smooth forms, which does not enlarge supports. -/
def codifferential (o : Manifold.Orientation I M (Fin m)) (hkl : k + 1 + l = m) :
    compactlySupportedForms I M (k + 1) →ₗ[ℝ] compactlySupportedForms I M k :=
  (SmoothForm.codifferential o hkl).restrict fun _ ↦
    SmoothForm.codifferential_mem_compactlySupportedForms o hkl

/-- The codifferential of a compactly supported form is its codifferential as a smooth form. -/
@[simp]
theorem coe_codifferential (o : Manifold.Orientation I M (Fin m)) (hkl : k + 1 + l = m)
    (β : compactlySupportedForms I M (k + 1)) :
    (codifferential o hkl β : SmoothForm I M ℝ k) = SmoothForm.codifferential o hkl β :=
  (rfl)

/-- On a compact manifold, the codifferential of a smooth form, viewed as a compactly supported
form, is its codifferential as a smooth form. -/
@[simp]
theorem codifferential_ofCompactSpace [CompactSpace M] (o : Manifold.Orientation I M (Fin m))
    (hkl : k + 1 + l = m) (β : SmoothForm I M ℝ (k + 1)) :
    codifferential o hkl (ofCompactSpace I M (k + 1) β) =
      ofCompactSpace I M k (SmoothForm.codifferential o hkl β) :=
  Subtype.ext (by simp)

/-- The Hodge Laplacian of compactly supported smooth forms, which does not enlarge supports. -/
def hodgeLaplacian (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) :
    compactlySupportedForms I M k →ₗ[ℝ] compactlySupportedForms I M k :=
  (SmoothForm.hodgeLaplacian o hkl).restrict fun _ ↦
    SmoothForm.hodgeLaplacian_mem_compactlySupportedForms o hkl

/-- The Hodge Laplacian of a compactly supported form is its Hodge Laplacian as a smooth form. -/
@[simp]
theorem coe_hodgeLaplacian (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (α : compactlySupportedForms I M k) :
    (hodgeLaplacian o hkl α : SmoothForm I M ℝ k) = SmoothForm.hodgeLaplacian o hkl α :=
  (rfl)

/-- On a compact manifold, the Hodge Laplacian of a smooth form, viewed as a compactly supported
form, is its Hodge Laplacian as a smooth form. -/
@[simp]
theorem hodgeLaplacian_ofCompactSpace [CompactSpace M] (o : Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (α : SmoothForm I M ℝ k) :
    hodgeLaplacian o hkl (ofCompactSpace I M k α) =
      ofCompactSpace I M k (SmoothForm.hodgeLaplacian o hkl α) :=
  Subtype.ext (by simp)

end compactlySupportedForms

end TauCeti
