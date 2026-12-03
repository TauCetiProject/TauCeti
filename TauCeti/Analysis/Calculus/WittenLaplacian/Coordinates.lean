/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.WittenLaplacian.Basic
public import TauCeti.Analysis.Calculus.WittenLaplacian.DifferentialForm
public import TauCeti.Analysis.InnerProductSpace.AlternatingForm.Coordinates
import Mathlib.Analysis.Normed.Module.ContinuousInverse
import TauCeti.Analysis.Calculus.FDeriv.Comp

/-!
# The Witten operators on forms, read in the coordinates of an orthonormal frame

The Witten differential, codifferential and Laplacian are defined in two ways. On an oriented
finite-dimensional real inner product space `V` they act on differential forms
`ω : V → V [⋀^Fin k]→L[ℝ] ℝ`: `TauCeti.wittenExtDeriv` and `Orientation.wittenCodifferential`,
built from the exterior derivative and the Hodge star. On `ℝ^ι` they also act on forms written in
the coordinates of the exterior basis, as functions `φ : (ι → ℝ) → Finset ι → ℝ`:
`TauCeti.euclideanWittenExtDeriv`, `TauCeti.euclideanWittenCodifferential` and
`TauCeti.euclideanWittenLaplacian`, which are sums of the coordinate creation and contraction
operators applied to partial derivatives. This file identifies the two.

Fix an orthonormal basis `b = (eᵢ)` of `V`, indexed by a finite linearly ordered type `ι`, and
write `x ↦ ∑ᵢ xᵢ eᵢ` (`b.toBasis.equivFunL.symm`) for the linear coordinates it defines. A form
`ω` on `V` has the coordinate form

`φ(x) = b.alternatingFormCoeffs k (ω (∑ᵢ xᵢ eᵢ))`

on `ℝ^ι`, whose value at `x` is the vector of coordinates
(`OrthonormalBasis.alternatingFormCoeffs`) of the `k`-form `ω(∑ᵢ xᵢ eᵢ)`, and a function `f` on
`V` has the coordinate function `f ∘ b.toBasis.equivFunL.symm`. Then:

* the coordinate form of `d_t ω` is the coordinate Witten differential of the coordinate form of
  `ω` (`OrthonormalBasis.alternatingFormCoeffs_wittenExtDeriv`);
* the coordinate form of `δ_t ω` is the coordinate Witten codifferential of the coordinate form of
  `ω` (`OrthonormalBasis.alternatingFormCoeffs_wittenCodifferential`), and the coordinate Witten
  codifferential of the coordinate form of a function vanishes
  (`OrthonormalBasis.euclideanWittenCodifferential_alternatingFormCoeffs_zero`);
* so the coordinate Witten Laplacian of the coordinate form of `ω` is the coordinate form of the
  Witten Laplacian `Δ_t ω = δ_t d_t ω + d_t δ_t ω`, in every degree: intermediate
  (`OrthonormalBasis.euclideanWittenLaplacian_alternatingFormCoeffs`), zero, where
  `Δ_t = δ_t d_t`
  (`OrthonormalBasis.euclideanWittenLaplacian_alternatingFormCoeffs_of_degree_zero`), and top,
  where `Δ_t = d_t δ_t`
  (`OrthonormalBasis.euclideanWittenLaplacian_alternatingFormCoeffs_of_eq_finrank`).

These identities hold for all `f` and `ω`, with no differentiability hypothesis: the coordinates of
a form are a linear injection with a continuous left inverse, so they commute with the Fréchet
derivative whether or not it exists, and both sides are the same frame sums
(`TauCeti.wittenExtDeriv_eq_sum`, `Orientation.wittenCodifferential_eq_sum`). Since the coordinates
also carry the pointwise inner product of forms to the standard pairing of coordinate vectors
(`OrthonormalBasis.sum_alternatingFormCoeffs_mul`), the quadratic form `⟨Δ_t ω, ω⟩` of the Witten
Laplacian on forms is that of the coordinate Witten Laplacian on the coordinate form of `ω`
(`OrthonormalBasis.sum_euclideanWittenLaplacian_alternatingFormCoeffs_mul`). This is the pointwise
identification through which the estimates proved for the coordinate operators, such as the
harmonic-oscillator gap of `TauCeti.Analysis.Calculus.WittenLaplacian.Gap` and the low-energy
dimension bound of `TauCeti.Analysis.Calculus.WittenLaplacian.LowEnergy`, are read on forms on `V`;
integrating it also needs the change of variables along the linear coordinates, which is not done
here.

## References

* E. Witten, *Supersymmetry and Morse theory*, J. Differential Geom. **17** (1982), 661–692, §2.
* F. W. Warner, *Foundations of Differentiable Manifolds and Lie Groups*, Graduate Texts in
  Mathematics 94, Springer (1983), §2.2 and §6.1.
-/

public section

noncomputable section

open Module

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ι : Type*} [Fintype ι] [LinearOrder ι]

namespace OrthonormalBasis

open TauCeti

variable (b : OrthonormalBasis ι ℝ V) {k : ℕ}

/-- The coordinates of a form commute with the Fréchet derivative, with no differentiability
hypothesis: they are a linear injection with a continuous left inverse. -/
private theorem fderiv_alternatingFormCoeffs_comp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (ω : E → V [⋀^Fin k]→L[ℝ] ℝ) (x v : E) :
    fderiv ℝ (fun y ↦ b.alternatingFormCoeffs k (ω y)) x v =
      b.alternatingFormCoeffs k (fderiv ℝ ω x v) := by
  let Φ : (V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] Finset ι → ℝ :=
    LinearMap.toContinuousLinearMap (b.alternatingFormCoeffs k)
  obtain ⟨Ψ, hΨ⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional
    (f := Φ) (b.alternatingFormCoeffs_injective k)
  exact congr($(Φ.fderiv_comp_left_of_leftInverse Ψ hΨ ω x) v)

omit [FiniteDimensional ℝ V] in
/-- The partial derivative in the `i`-th linear coordinate of `b` is the derivative in the
direction `b i`. -/
private theorem fderiv_comp_equivFunL_symm_single {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (g : V → F) (x : ι → ℝ) (i : ι) :
    fderiv ℝ (fun y ↦ g (b.toBasis.equivFunL.symm y)) x (Pi.single i 1) =
      fderiv ℝ g (b.toBasis.equivFunL.symm x) (b i) := by
  classical
  have h := b.toBasis.equivFunL.symm.comp_right_fderiv (f := g) (x := x)
  rw [Function.comp_def] at h
  have hi : b.toBasis.equivFunL.symm (Pi.single i 1) = b i := by
    rw [ContinuousLinearEquiv.symm_apply_eq, ← OrthonormalBasis.coe_toBasis]
    funext j
    simp [Pi.single_apply, eq_comm]
  rw [h, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hi]

/-- **The Witten differential in coordinates**: the coordinate form of `d_t ω` is the coordinate
Witten differential `TauCeti.euclideanWittenExtDeriv` of the coordinate form of `ω`, for the
coordinate function of `f`. -/
theorem alternatingFormCoeffs_wittenExtDeriv (f : V → ℝ) (t : ℝ) (ω : V → V [⋀^Fin k]→L[ℝ] ℝ)
    (x : ι → ℝ) :
    b.alternatingFormCoeffs (k + 1) (wittenExtDeriv f t ω (b.toBasis.equivFunL.symm x)) =
      euclideanWittenExtDeriv (fun y ↦ f (b.toBasis.equivFunL.symm y)) t
        (fun y ↦ b.alternatingFormCoeffs k (ω (b.toBasis.equivFunL.symm y))) x := by
  rw [wittenExtDeriv_eq_sum b, map_sum, euclideanWittenExtDeriv_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [alternatingFormCoeffs_wedgeCovector,
    b.toBasis.exteriorCreation_eq_exteriorCreation (Pi.basisFun ℝ ι),
    b.fderiv_alternatingFormCoeffs_comp (fun y ↦ ω (b.toBasis.equivFunL.symm y)),
    b.fderiv_comp_equivFunL_symm_single, b.fderiv_comp_equivFunL_symm_single, map_add, map_smul]

/-- **The Witten codifferential in coordinates**: the coordinate form of `δ_t ω` is the coordinate
Witten codifferential `TauCeti.euclideanWittenCodifferential` of the coordinate form of `ω`, for
the coordinate function of `f`. -/
theorem alternatingFormCoeffs_wittenCodifferential {n : ℕ} [Fact (finrank ℝ V = n)]
    (o : Orientation ℝ V (Fin n)) {l : ℕ} (hkl : k + 1 + l = finrank ℝ V) (f : V → ℝ) (t : ℝ)
    (ω : V → V [⋀^Fin (k + 1)]→L[ℝ] ℝ) (x : ι → ℝ) :
    b.alternatingFormCoeffs k (o.wittenCodifferential hkl f t ω (b.toBasis.equivFunL.symm x)) =
      euclideanWittenCodifferential (fun y ↦ f (b.toBasis.equivFunL.symm y)) t
        (fun y ↦ b.alternatingFormCoeffs (k + 1) (ω (b.toBasis.equivFunL.symm y))) x := by
  rw [o.wittenCodifferential_eq_sum b, map_sum, euclideanWittenCodifferential_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [alternatingFormCoeffs_curryLeft,
    b.toBasis.exteriorContraction_eq_exteriorContraction (Pi.basisFun ℝ ι),
    b.fderiv_alternatingFormCoeffs_comp (fun y ↦ ω (b.toBasis.equivFunL.symm y)),
    b.fderiv_comp_equivFunL_symm_single, b.fderiv_comp_equivFunL_symm_single, map_add, map_neg,
    map_smul]

/-- **The Witten codifferential of a function vanishes in coordinates**: the coordinate Witten
codifferential of the coordinate form of a `0`-form is zero, as the codifferential of functions
is. -/
theorem euclideanWittenCodifferential_alternatingFormCoeffs_zero (f : V → ℝ) (t : ℝ)
    (ω : V → V [⋀^Fin 0]→L[ℝ] ℝ) :
    euclideanWittenCodifferential (fun y ↦ f (b.toBasis.equivFunL.symm y)) t
      (fun y ↦ b.alternatingFormCoeffs 0 (ω (b.toBasis.equivFunL.symm y))) = 0 := by
  funext x
  rw [euclideanWittenCodifferential_apply, Pi.zero_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [← b.toBasis.exteriorContraction_eq_exteriorContraction (Pi.basisFun ℝ ι),
    b.fderiv_alternatingFormCoeffs_comp (fun y ↦ ω (b.toBasis.equivFunL.symm y)), ← map_neg,
    ← map_smul, ← map_add, exteriorContraction_alternatingFormCoeffs_zero]

/-- **The Witten Laplacian in coordinates**, in intermediate degree: the coordinate Witten
Laplacian `TauCeti.euclideanWittenLaplacian` of the coordinate form of `ω`, for the coordinate
function of `f`, is the coordinate form of `Δ_t ω = δ_t d_t ω + d_t δ_t ω`. -/
theorem euclideanWittenLaplacian_alternatingFormCoeffs {n : ℕ} [Fact (finrank ℝ V = n)]
    (o : Orientation ℝ V (Fin n)) {l l' : ℕ} (hkl : k + 1 + l = finrank ℝ V)
    (hkl' : k + 1 + 1 + l' = finrank ℝ V) (f : V → ℝ) (t : ℝ)
    (ω : V → V [⋀^Fin (k + 1)]→L[ℝ] ℝ) (x : ι → ℝ) :
    euclideanWittenLaplacian (fun y ↦ f (b.toBasis.equivFunL.symm y)) t
        (fun y ↦ b.alternatingFormCoeffs (k + 1) (ω (b.toBasis.equivFunL.symm y))) x =
      b.alternatingFormCoeffs (k + 1)
        (o.wittenCodifferential hkl' f t (wittenExtDeriv f t ω) (b.toBasis.equivFunL.symm x) +
          wittenExtDeriv f t (o.wittenCodifferential hkl f t ω) (b.toBasis.equivFunL.symm x)) := by
  rw [map_add, b.alternatingFormCoeffs_wittenCodifferential, b.alternatingFormCoeffs_wittenExtDeriv,
    euclideanWittenLaplacian_def, Pi.add_apply, add_comm]
  congr 2 <;> funext y
  · exact (b.alternatingFormCoeffs_wittenExtDeriv f t ω y).symm
  · exact (b.alternatingFormCoeffs_wittenCodifferential o hkl f t ω y).symm

/-- **The Witten Laplacian in coordinates**, in degree zero: the coordinate Witten Laplacian of the
coordinate form of a function `ω` is the coordinate form of `Δ_t ω = δ_t d_t ω`. -/
theorem euclideanWittenLaplacian_alternatingFormCoeffs_of_degree_zero {n : ℕ}
    [Fact (finrank ℝ V = n)] (o : Orientation ℝ V (Fin n)) {l : ℕ} (hkl : 0 + 1 + l = finrank ℝ V)
    (f : V → ℝ) (t : ℝ) (ω : V → V [⋀^Fin 0]→L[ℝ] ℝ) (x : ι → ℝ) :
    euclideanWittenLaplacian (fun y ↦ f (b.toBasis.equivFunL.symm y)) t
        (fun y ↦ b.alternatingFormCoeffs 0 (ω (b.toBasis.equivFunL.symm y))) x =
      b.alternatingFormCoeffs 0
        (o.wittenCodifferential hkl f t (wittenExtDeriv f t ω) (b.toBasis.equivFunL.symm x)) := by
  rw [b.alternatingFormCoeffs_wittenCodifferential, euclideanWittenLaplacian_def, Pi.add_apply,
    euclideanWittenCodifferential_alternatingFormCoeffs_zero]
  have h₀ : euclideanWittenExtDeriv (fun y ↦ f (b.toBasis.equivFunL.symm y)) t 0 x = 0 := by
    simp [euclideanWittenExtDeriv_apply]
  rw [h₀]
  refine (zero_add _).trans ?_
  congr 1
  funext y
  exact (b.alternatingFormCoeffs_wittenExtDeriv f t ω y).symm

/-- **The Witten Laplacian in coordinates**, in the top degree: the coordinate Witten Laplacian of
the coordinate form of a form `ω` of degree `dim V` is the coordinate form of
`Δ_t ω = d_t δ_t ω`. -/
theorem euclideanWittenLaplacian_alternatingFormCoeffs_of_eq_finrank {n : ℕ}
    [Fact (finrank ℝ V = n)] (o : Orientation ℝ V (Fin n)) (hkl : k + 1 + 0 = finrank ℝ V)
    (f : V → ℝ) (t : ℝ) (ω : V → V [⋀^Fin (k + 1)]→L[ℝ] ℝ) (x : ι → ℝ) :
    euclideanWittenLaplacian (fun y ↦ f (b.toBasis.equivFunL.symm y)) t
        (fun y ↦ b.alternatingFormCoeffs (k + 1) (ω (b.toBasis.equivFunL.symm y))) x =
      b.alternatingFormCoeffs (k + 1)
        (wittenExtDeriv f t (o.wittenCodifferential hkl f t ω) (b.toBasis.equivFunL.symm x)) := by
  -- `d_t ω` is a form of degree `k + 2 > dim V`, so it vanishes.
  have h₀ : euclideanWittenExtDeriv (fun y ↦ f (b.toBasis.equivFunL.symm y)) t
      (fun y ↦ b.alternatingFormCoeffs (k + 1) (ω (b.toBasis.equivFunL.symm y))) = 0 := by
    funext y
    rw [← b.alternatingFormCoeffs_wittenExtDeriv,
      (wittenExtDeriv f t ω _).eq_zero_of_finrank_lt (by rw [Fintype.card_fin]; omega), map_zero,
      Pi.zero_apply]
  have h₁ : euclideanWittenCodifferential (fun y ↦ f (b.toBasis.equivFunL.symm y)) t 0 x = 0 := by
    simp [euclideanWittenCodifferential_apply]
  rw [b.alternatingFormCoeffs_wittenExtDeriv, euclideanWittenLaplacian_def, Pi.add_apply, h₀, h₁,
    add_zero]
  congr 1
  funext y
  exact (b.alternatingFormCoeffs_wittenCodifferential o hkl f t ω y).symm

/-- **The quadratic form of the Witten Laplacian in coordinates**, in intermediate degree: the
pointwise pairing `⟨Δ_t ω, ω⟩` of forms, for the inner product `TauCeti.alternatingFormInner`, is
the standard pairing of the coordinate Witten Laplacian of the coordinate form `φ` of `ω` with `φ`.
-/
theorem sum_euclideanWittenLaplacian_alternatingFormCoeffs_mul {n : ℕ} [Fact (finrank ℝ V = n)]
    (o : Orientation ℝ V (Fin n)) {l l' : ℕ} (hkl : k + 1 + l = finrank ℝ V)
    (hkl' : k + 1 + 1 + l' = finrank ℝ V) (f : V → ℝ) (t : ℝ)
    (ω : V → V [⋀^Fin (k + 1)]→L[ℝ] ℝ) (x : ι → ℝ) :
    ∑ s, euclideanWittenLaplacian (fun y ↦ f (b.toBasis.equivFunL.symm y)) t
        (fun y ↦ b.alternatingFormCoeffs (k + 1) (ω (b.toBasis.equivFunL.symm y))) x s *
          b.alternatingFormCoeffs (k + 1) (ω (b.toBasis.equivFunL.symm x)) s =
      alternatingFormInner V (k + 1)
        (o.wittenCodifferential hkl' f t (wittenExtDeriv f t ω) (b.toBasis.equivFunL.symm x) +
          wittenExtDeriv f t (o.wittenCodifferential hkl f t ω) (b.toBasis.equivFunL.symm x))
        (ω (b.toBasis.equivFunL.symm x)) := by
  rw [b.euclideanWittenLaplacian_alternatingFormCoeffs o hkl hkl', sum_alternatingFormCoeffs_mul]

end OrthonormalBasis
