/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import TauCeti.Topology.Algebra.Module.FiniteDimension

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.LinearAlgebra.Basis.Diagonal

/-!
# Analytic dependence of a simple eigenpair on the operator

Let `A` be an operator on a finite-dimensional real or complex normed space (`RCLike 𝕜`), with a
right eigenvector `v` (`A v = μ • v`), a left eigenvector `ℓ : E →L[𝕜] 𝕜` (`ℓ ∘L A = μ • ℓ`)
normalized by `ℓ v = 1`, and a one-dimensional `μ`-eigenspace (`∀ w, A w = μ • w → w ∈ 𝕜 ∙ v`).
Nothing is assumed about the rest of the spectrum, diagonalizability, or symmetry of `A`. Then the
eigenpair `(v, μ)` extends to an analytic map `B ↦ (r B, λ B)` on a neighbourhood of `A`, with
`B (r B) = λ B • r B` and `r B` normalized by `ℓ (r B) = 1`, and it is the only normalized
eigenpair of `B` near `(v, μ)` (`ContinuousLinearMap.exists_analyticEigenpair`). The eigenvalue
has the first variation `Dλ (A) H = ℓ (H v)`.

This is the local step in the proof that the eigenvalues and eigenvectors of a smooth strictly
hyperbolic matrix function depend smoothly on the state: compose `B ↦ (r B, λ B)` with the
Jacobian of the flux.

The pair solves `F (B, (w, λ)) = (0, 1)` for the polynomial map
`F (B, (w, λ)) = (B w - λ • w, ℓ w)`. Its partial derivative in `(w, λ)` at `(A, (v, μ))` is the
bordered map `(w, a) ↦ (A w - μ • w - a • v, ℓ w)` on `E × 𝕜`. If this map sends `(w, a)` to
`(0, 0)`, applying `ℓ` to the first component kills `A w - μ • w` (since `ℓ ∘L A = μ • ℓ`) and
leaves `-a = 0` (since `ℓ v = 1`), so `a = 0`; then `A w = μ • w` gives `w ∈ 𝕜 ∙ v`, and
`ℓ w = 0` forces `w = 0`. Injectivity on the finite-dimensional space `E × 𝕜` gives invertibility
(`ContinuousLinearMap.isInvertible_iff_injective_of_finrank_eq`), so Mathlib's implicit function
theorem `ContDiffAt.implicitFunction` applies. Applying `ℓ` to the first component of the
differentiated equation yields the first variation `Dλ (A) H = ℓ (H v)`.

## Main statements

* `ContinuousLinearMap.exists_analyticEigenpair`: over any `RCLike` field (real or complex), the
  basis-free analytic normalized eigenpair near a simple eigenvalue specified by right and left
  eigenvectors, its local uniqueness, and the first variation of the eigenvalue.
* `Module.Basis.exists_analyticEigenpair`: specialization to an operator with a finite basis of
  eigenvectors and one simple eigenvalue.
* `Module.Basis.exists_analyticEigenbasis`: over any `RCLike` field, near an operator with a basis
  of eigenvectors and distinct (`Function.Injective`) eigenvalues, the eigenpairs stay distinct and
  form a basis, with local uniqueness and the first variations of the eigenvalues.
* `Module.Basis.exists_analyticEigenbasis_of_strictMono`: near a real operator with a basis of
  eigenvectors and strictly increasing eigenvalues, the eigenpairs stay strictly ordered and form a
  basis, with local uniqueness and the first variations of the eigenvalues.

## Provenance

The bordered-equation setup and the eigenbasis specialization are adapted from
`normalizedEquation`, `bordered`, `exists_normalized_eigenpair` of PDEAtlas
(https://github.com/lean-dojo/PDEAtlas), commit `3109340`,
`PDE/Analysis/Calculus/SimpleEigenpair.lean`, and `exists_local_spectral_frame` of
`PDE/Analysis/Calculus/LocalSpectralFrame.lean`, Apache-2.0. The auxiliary maps are private here;
the basis-free formulation via right and left eigenvectors and injectivity, as well as the first
variation of the eigenvalue, are new.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., Graduate Studies in Mathematics 19,
  American Mathematical Society, 2010, §11.1.2, Theorem 2 and steps 1–3 of its proof.
* T. Kato, *Perturbation Theory for Linear Operators*, Springer, 1995, Chapter II, §§ 1–2.
-/

public section

noncomputable section

open Filter
open scoped ContDiff Topology

namespace ContinuousLinearMap

section RCLike

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The derivative in `(w, λ)` of the normalized eigenvalue equation at `(A, (v, μ))`:
`(w, a) ↦ (A w - μ • w - a • v, ℓ w)`. -/
private def bordered (A : E →L[𝕜] E) (v : E) (μ : 𝕜) (ℓ : E →L[𝕜] 𝕜) :
    E × 𝕜 →L[𝕜] E × 𝕜 :=
  ((A - μ • ContinuousLinearMap.id 𝕜 E).comp (ContinuousLinearMap.fst 𝕜 E 𝕜) -
    (ContinuousLinearMap.snd 𝕜 E 𝕜).smulRight v).prod
    (ℓ.comp (ContinuousLinearMap.fst 𝕜 E 𝕜))

@[simp]
private theorem bordered_apply (A : E →L[𝕜] E) (v : E) (μ : 𝕜) (ℓ : E →L[𝕜] 𝕜) (q : E × 𝕜) :
    bordered A v μ ℓ q = (A q.1 - μ • q.1 - q.2 • v, ℓ q.1) :=
  rfl

/-- The bordered map is invertible whenever `ℓ` is a left `μ`-eigenvector with `ℓ v = 1` and the
`μ`-eigenspace of `A` is contained in `𝕜 ∙ v`. -/
private theorem isInvertible_bordered [FiniteDimensional 𝕜 E] {A : E →L[𝕜] E} {v : E} {μ : 𝕜}
    {ℓ : E →L[𝕜] 𝕜} (hℓ : ℓ ∘L A = μ • ℓ) (hℓv : ℓ v = 1)
    (hker : ∀ w, A w = μ • w → w ∈ 𝕜 ∙ v) :
    (bordered A v μ ℓ).IsInvertible := by
  refine (ContinuousLinearMap.isInvertible_iff_injective_of_finrank_eq rfl).2 ?_
  rw [injective_iff_map_eq_zero]
  intro q hq
  rw [bordered_apply, Prod.mk_eq_zero] at hq
  have hℓA : ℓ (A q.1) = μ * ℓ q.1 := by
    simpa [ContinuousLinearMap.comp_apply, smul_eq_mul] using DFunLike.congr_fun hℓ q.1
  have hq2 : q.2 = 0 := by
    have h0 := congrArg ℓ hq.1
    simp only [map_sub, map_smul, map_zero, smul_eq_mul, hℓA, hℓv, hq.2, mul_zero, sub_self,
      mul_one, zero_sub, neg_eq_zero] at h0
    exact h0
  have hAw : A q.1 = μ • q.1 := by
    simpa [hq2, sub_eq_zero] using hq.1
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hker q.1 hAw)
  have hc0 : c = 0 := by
    simpa [← hc, map_smul, smul_eq_mul, hℓv] using hq.2
  exact Prod.ext (by simp [← hc, hc0]) hq2

/-- The normalized eigenvalue equation `(B, (w, λ)) ↦ (B w - λ • w, ℓ w)`. -/
private def eigenEquation (ℓ : E →L[𝕜] 𝕜) : (E →L[𝕜] E) × (E × 𝕜) → E × 𝕜 :=
  fun z ↦ (z.1 z.2.1 - z.2.2 • z.2.1, ℓ z.2.1)

private theorem contDiff_eigenEquation (ℓ : E →L[𝕜] 𝕜) :
    ContDiff 𝕜 ω (eigenEquation ℓ) :=
  ((contDiff_fst.clm_apply contDiff_snd.fst).sub (contDiff_snd.snd.smul contDiff_snd.fst)).prodMk
    (ℓ.contDiff.comp contDiff_snd.fst)

/-- The derivative of the normalized eigenvalue equation at `(A, (v, μ))`. -/
private theorem hasFDerivAt_eigenEquation (A : E →L[𝕜] E) (v : E) (μ : 𝕜) (ℓ : E →L[𝕜] 𝕜) :
    HasFDerivAt (eigenEquation ℓ)
      (((ContinuousLinearMap.apply 𝕜 E v).comp (ContinuousLinearMap.fst 𝕜 _ _)).prod 0 +
        (bordered A v μ ℓ).comp (ContinuousLinearMap.snd 𝕜 _ _)) (A, (v, μ)) := by
  set p : (E →L[𝕜] E) × (E × 𝕜) := (A, (v, μ))
  have h₁ : HasFDerivAt (fun z : (E →L[𝕜] E) × (E × 𝕜) ↦ z.1) (ContinuousLinearMap.fst 𝕜 _ _) p :=
    hasFDerivAt_fst
  have h₂ : HasFDerivAt (fun z : (E →L[𝕜] E) × (E × 𝕜) ↦ z.2.1)
      ((ContinuousLinearMap.fst 𝕜 E 𝕜).comp (ContinuousLinearMap.snd 𝕜 _ _)) p :=
    hasFDerivAt_snd.fst
  have h₃ : HasFDerivAt (fun z : (E →L[𝕜] E) × (E × 𝕜) ↦ z.2.2)
      ((ContinuousLinearMap.snd 𝕜 E 𝕜).comp (ContinuousLinearMap.snd 𝕜 _ _)) p :=
    hasFDerivAt_snd.snd
  have h := ((h₁.clm_apply h₂).sub (h₃.smul h₂)).prodMk (ℓ.hasFDerivAt.comp _ h₂)
  unfold eigenEquation
  refine h.congr_fderiv ?_
  ext z <;> simp [p]

/-- **Analytic dependence of a simple eigenpair.** Let `A` be a continuous linear operator on a
finite-dimensional space over an `RCLike` field, with right eigenvector `v` (`A v = μ • v`), left
eigenvector `ℓ` (`ℓ ∘L A = μ • ℓ`) normalized by `ℓ v = 1`, and `μ`-eigenspace contained in
`𝕜 ∙ v`. Nothing is assumed about the rest of the spectrum, diagonalizability, or symmetry of `A`.
Then there is a map `ψ = (r, λ)` from operators to pairs of a vector and a scalar with
`ψ A = (v, μ)`, analytic near `A`, such that near `A` the vector `r B` is an eigenvector of `B`
with eigenvalue `λ B`, normalized by `ℓ (r B) = 1`. Near `(A, (v, μ))` it is the only such
normalized eigenpair, and the eigenvalue has the first variation `H ↦ ℓ (H v)`. -/
theorem exists_analyticEigenpair [FiniteDimensional 𝕜 E] (A : E →L[𝕜] E) {v : E} {μ : 𝕜}
    {ℓ : E →L[𝕜] 𝕜} (hv : A v = μ • v) (hℓ : ℓ ∘L A = μ • ℓ) (hℓv : ℓ v = 1)
    (hker : ∀ w, A w = μ • w → w ∈ 𝕜 ∙ v) :
    ∃ ψ : (E →L[𝕜] E) → E × 𝕜, ψ A = (v, μ) ∧
      HasFDerivAt (fun B ↦ (ψ B).2) (ℓ.comp (ContinuousLinearMap.apply 𝕜 E v)) A ∧
      (∀ᶠ B in 𝓝 A, ContDiffAt 𝕜 ω ψ B ∧ B (ψ B).1 = (ψ B).2 • (ψ B).1 ∧ ℓ (ψ B).1 = 1) ∧
      ∀ᶠ z in 𝓝 (A, (v, μ)),
        (z.1 z.2.1 = z.2.2 • z.2.1 ∧ ℓ z.2.1 = 1) ↔ ψ z.1 = z.2 := by
  have : CompleteSpace E := FiniteDimensional.completeSpace 𝕜 E
  have hbase : eigenEquation ℓ (A, (v, μ)) = (0, 1) := by
    simp [eigenEquation, hv, hℓv]
  have hcd := (contDiff_eigenEquation ℓ).contDiffAt (x := (A, (v, μ)))
  have hn : (ω : ℕ∞ω) ≠ 0 := by simp
  have hD := (hasFDerivAt_eigenEquation A v μ ℓ).fderiv
  have hinr : fderiv 𝕜 (eigenEquation ℓ) (A, (v, μ)) ∘L
      ContinuousLinearMap.inr 𝕜 (E →L[𝕜] E) (E × 𝕜) = bordered A v μ ℓ := by
    rw [hD]
    ext <;> simp
  have hinvB : (bordered A v μ ℓ).IsInvertible := isInvertible_bordered hℓ hℓv hker
  have hinv : (fderiv 𝕜 (eigenEquation ℓ) (A, (v, μ)) ∘L
      ContinuousLinearMap.inr 𝕜 (E →L[𝕜] E) (E × 𝕜)).IsInvertible :=
    hinr ▸ hinvB
  set ψ := hcd.implicitFunction hn hinv
  have hψ : ContDiffAt 𝕜 ω ψ A := hcd.contDiffAt_implicitFunction hn hinv
  refine ⟨ψ, hcd.implicitFunction_apply_self hn hinv, ?_, ?_, ?_⟩
  · have hderiv := (hcd.hasStrictFDerivAt_implicitFunction hn hinv).hasFDerivAt.snd
    convert hderiv using 1
    rw [hinr, hD]
    ext H
    simp only [comp_apply, apply_apply, coe_snd', inl_apply, prod_apply, coe_fst',
      neg_apply, add_apply, zero_apply, map_zero, add_zero]
    set q : E × 𝕜 := (bordered A v μ ℓ).inverse (H v, 0)
    have hbq : bordered A v μ ℓ q = (H v, 0) := hinvB.self_apply_inverse (H v, 0)
    rw [bordered_apply, Prod.mk.injEq] at hbq
    have hℓA : ℓ (A q.1) = μ * ℓ q.1 := by
      simpa [ContinuousLinearMap.comp_apply, smul_eq_mul] using DFunLike.congr_fun hℓ q.1
    have hℓq := congrArg ℓ hbq.1
    simp only [map_sub, map_smul, smul_eq_mul, hℓA, hℓv, hbq.2, mul_zero, sub_self, mul_one,
      zero_sub] at hℓq
    exact hℓq.symm
  · filter_upwards [hcd.eventually_apply_implicitFunction hn hinv,
      hψ.eventually (by simp)] with B hB hs
    rw [hbase] at hB
    simp only [eigenEquation, Prod.mk.injEq, sub_eq_zero] at hB
    exact ⟨hs, hB⟩
  · filter_upwards [hcd.eventually_apply_eq_iff_implicitFunction hn hinv] with z hz
    rw [hbase] at hz
    simpa only [eigenEquation, Prod.mk.injEq, sub_eq_zero] using hz

end RCLike

end ContinuousLinearMap

namespace Module.Basis

section RCLike

variable {𝕜 ι E : Type*} [RCLike 𝕜] [Finite ι] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- **Analytic dependence of a simple eigenpair in an eigenbasis.** Specialization of
`ContinuousLinearMap.exists_analyticEigenpair` to an operator `A` with a finite basis `b` of
eigenvectors, `A (b j) = eig j • b j`, and an eigenvalue `eig k` different from the other
eigenvalues. -/
theorem exists_analyticEigenpair (b : Basis ι 𝕜 E) {A : E →L[𝕜] E} {eig : ι → 𝕜}
    (hA : ∀ j, A (b j) = eig j • b j) {k : ι} (hk : ∀ j, j ≠ k → eig j ≠ eig k) :
    ∃ ψ : (E →L[𝕜] E) → E × 𝕜, ψ A = (b k, eig k) ∧
      HasFDerivAt (fun B ↦ (ψ B).2) ((b.coordL k).comp (ContinuousLinearMap.apply 𝕜 E (b k))) A ∧
      (∀ᶠ B in 𝓝 A, ContDiffAt 𝕜 ω ψ B ∧ B (ψ B).1 = (ψ B).2 • (ψ B).1 ∧
        b.equivFun (ψ B).1 k = 1) ∧
      ∀ᶠ z in 𝓝 (A, (b k, eig k)),
        (z.1 z.2.1 = z.2.2 • z.2.1 ∧ b.equivFun z.2.1 k = 1) ↔ ψ z.1 = z.2 := by
  have : FiniteDimensional 𝕜 E := b.finiteDimensional_of_finite
  have hcoord (w : E) (j : ι) : b.repr (A w) j = eig j * b.repr w j :=
    b.repr_apply_eq_mul_of_apply_eq_smul b (g := A.toLinearMap) (w := eig) hA w j
  have hℓ : (b.coordL k).comp A = eig k • b.coordL k := by
    ext w
    simp [hcoord]
  have hker (w : E) (hw : A w = eig k • w) : w ∈ 𝕜 ∙ b k := by
    classical
    refine Submodule.mem_span_singleton.2 ⟨b.repr w k, b.ext_elem fun j ↦ ?_⟩
    by_cases hj : j = k
    · subst hj
      simp
    · have hEq : eig j * b.repr w j = eig k * b.repr w j := by
        calc eig j * b.repr w j = b.repr (A w) j := (hcoord w j).symm
          _ = b.repr (eig k • w) j := congrArg (fun x ↦ b.repr x j) hw
          _ = eig k * b.repr w j := by simp
      have hsub : (eig j - eig k) * b.repr w j = 0 := by
        rw [sub_mul, sub_eq_zero]
        exact hEq
      have h0 : b.repr w j = 0 := (mul_eq_zero.1 hsub).resolve_left (sub_ne_zero.2 (hk j hj))
      simp [hj, h0]
  simpa only [Basis.coordL_apply, Basis.equivFun_apply] using
    A.exists_analyticEigenpair (hA k) hℓ (by simp) hker

/-- **Analytic eigenbases.** Let `b` be a finite basis of eigenvectors of an operator `A` over an
`RCLike` field with distinct eigenvalues `eig`. Then there is a family of maps
`ψ k = (r k, λ k)` with `ψ k A = (b k, eig k)` such that: each `λ k` has first variation
`H ↦ b.coordL k (H (b k))` at `A`; at every operator `B` near `A`, the eigenvalues `λ k B`
remain distinct, each `ψ k` is analytic at `B` with `B (r k B) = λ k B • r k B` and
`b.equivFun (r k B) k = 1`, and the eigenvectors `r k B` form a basis; and near
`(A, (b k, eig k))`, `ψ k` gives the only normalized eigenpair. -/
theorem exists_analyticEigenbasis (b : Basis ι 𝕜 E) {A : E →L[𝕜] E}
    {eig : ι → 𝕜} (hA : ∀ j, A (b j) = eig j • b j) (heig : Function.Injective eig) :
    ∃ ψ : ι → (E →L[𝕜] E) → E × 𝕜,
      (∀ k, ψ k A = (b k, eig k)) ∧
      (∀ k, HasFDerivAt (fun B ↦ (ψ k B).2)
        ((b.coordL k).comp (ContinuousLinearMap.apply 𝕜 E (b k))) A) ∧
      (∀ᶠ B in 𝓝 A, Function.Injective (fun k ↦ (ψ k B).2) ∧
        (∀ k, ContDiffAt 𝕜 ω (ψ k) B ∧ B (ψ k B).1 = (ψ k B).2 • (ψ k B).1 ∧
          b.equivFun (ψ k B).1 k = 1) ∧
        ∃ c : Basis ι 𝕜 E, ∀ k, c k = (ψ k B).1) ∧
      ∀ k, ∀ᶠ z in 𝓝 (A, (b k, eig k)),
        (z.1 z.2.1 = z.2.2 • z.2.1 ∧ b.equivFun z.2.1 k = 1) ↔ ψ k z.1 = z.2 := by
  have : Fintype ι := Fintype.ofFinite ι
  have : FiniteDimensional 𝕜 E := b.finiteDimensional_of_finite
  choose ψ hbase hderiv hnear huniq using fun k ↦
    b.exists_analyticEigenpair hA (k := k) fun j hj ↦ heig.ne hj
  have hcont (k : ι) : ContinuousAt (fun B ↦ (ψ k B).2) A :=
    (hnear k).self_of_nhds.1.continuousAt.snd
  have hinj : ∀ᶠ B in 𝓝 A, Function.Injective (fun k ↦ (ψ k B).2) := by
    have h : ∀ᶠ B in 𝓝 A, ∀ i j : ι, i ≠ j → (ψ i B).2 ≠ (ψ j B).2 :=
      eventually_all.2 fun i ↦ eventually_all.2 fun j ↦ by
        by_cases hij : i = j
        · exact .of_forall fun _ h ↦ absurd hij h
        · exact (((hcont i).ne_iff_eventually_ne (hcont j)).1
            (by simpa [hbase] using heig.ne hij)).mono fun _ h _ ↦ h
    exact h.mono fun _ h i j hij ↦ by_contra fun hne ↦ h i j hne hij
  refine ⟨ψ, hbase, hderiv, ?_, huniq⟩
  filter_upwards [eventually_all.2 hnear, hinj] with B hB hBinj
  have heigen (k : ι) : Module.End.HasEigenvector B.toLinearMap (ψ k B).2 (ψ k B).1 :=
    ⟨Module.End.mem_eigenspace_iff.2 (hB k).2.1, fun h ↦ by simpa [h] using (hB k).2.2⟩
  have hlin : LinearIndependent 𝕜 fun k ↦ (ψ k B).1 :=
    Module.End.eigenvectors_linearIndependent' B.toLinearMap _ hBinj _ heigen
  exact ⟨hBinj, hB, basisOfLinearIndependentOfCardEqFinrank' _ hlin
    (Module.finrank_eq_card_basis b).symm, fun k ↦ by simp⟩

end RCLike

section Real

variable {ι E : Type*} [Finite ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Ordered real analytic eigenbases.** Let `b` be a finite basis of eigenvectors of a real
operator `A` with strictly increasing eigenvalues `eig`. Then there is a family of maps
`ψ k = (r k, λ k)` with `ψ k A = (b k, eig k)` such that: each `λ k` has first variation
`H ↦ b.coordL k (H (b k))` at `A`; at every operator `B` near `A`, the eigenvalues `λ k B`
are strictly increasing in `k`, each `ψ k` is analytic at `B` with `B (r k B) = λ k B • r k B`
and `b.equivFun (r k B) k = 1`, and the eigenvectors `r k B` form a basis; and near
`(A, (b k, eig k))`, `ψ k` gives the only normalized eigenpair. -/
theorem exists_analyticEigenbasis_of_strictMono [LinearOrder ι] (b : Basis ι ℝ E)
    {A : E →L[ℝ] E} {eig : ι → ℝ} (hA : ∀ j, A (b j) = eig j • b j) (heig : StrictMono eig) :
    ∃ ψ : ι → (E →L[ℝ] E) → E × ℝ,
      (∀ k, ψ k A = (b k, eig k)) ∧
      (∀ k, HasFDerivAt (fun B ↦ (ψ k B).2)
        ((b.coordL k).comp (ContinuousLinearMap.apply ℝ E (b k))) A) ∧
      (∀ᶠ B in 𝓝 A, StrictMono (fun k ↦ (ψ k B).2) ∧
        (∀ k, ContDiffAt ℝ ω (ψ k) B ∧ B (ψ k B).1 = (ψ k B).2 • (ψ k B).1 ∧
          b.equivFun (ψ k B).1 k = 1) ∧
        ∃ c : Basis ι ℝ E, ∀ k, c k = (ψ k B).1) ∧
      ∀ k, ∀ᶠ z in 𝓝 (A, (b k, eig k)),
        (z.1 z.2.1 = z.2.2 • z.2.1 ∧ b.equivFun z.2.1 k = 1) ↔ ψ k z.1 = z.2 := by
  obtain ⟨ψ, hbase, hderiv, hnear, huniq⟩ := b.exists_analyticEigenbasis hA heig.injective
  have hcont (k : ι) : ContinuousAt (fun B ↦ (ψ k B).2) A :=
    (hnear.self_of_nhds.2.1 k).1.continuousAt.snd
  have hord : ∀ᶠ B in 𝓝 A, StrictMono (fun k ↦ (ψ k B).2) := by
    have h : ∀ᶠ B in 𝓝 A, ∀ i j : ι, i < j → (ψ i B).2 < (ψ j B).2 :=
      eventually_all.2 fun i ↦ eventually_all.2 fun j ↦ by
        by_cases hij : i < j
        · exact ((hcont i).eventually_lt (hcont j) (by simpa [hbase] using heig hij)).mono
            fun _ h _ ↦ h
        · exact .of_forall fun _ h ↦ absurd h hij
    exact h.mono fun _ h i j ↦ h i j
  refine ⟨ψ, hbase, hderiv, ?_, huniq⟩
  filter_upwards [hnear, hord] with B hB hBord
  exact ⟨hBord, hB.2⟩

end Real

end Module.Basis
