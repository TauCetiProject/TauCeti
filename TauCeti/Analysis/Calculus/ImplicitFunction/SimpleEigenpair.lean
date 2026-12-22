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

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.LinearAlgebra.Basis.Diagonal
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Analytic dependence of a simple eigenpair on the operator

Let `A` be an operator on a real or complex normed space (`RCLike 𝕜`) with a finite basis `b` of
eigenvectors, `A (b j) = eig j • b j`, and let the eigenvalue `eig k` differ from the other
`eig j`. Nothing is assumed about the other eigenvalues, nor about symmetry of `A`. Then the
eigenpair `(b k, eig k)` extends to an analytic map `B ↦ (r B, λ B)` on a neighbourhood of `A`,
with `B (r B) = λ B • r B` and `r B` normalized by its `k`-th coordinate `b.equivFun (r B) k = 1`,
and it is the only normalized eigenpair of `B` near `(b k, eig k)`
(`Module.Basis.exists_analyticEigenpair`). The eigenvalue has the first variation
`Dλ (A) H = b.equivFun (H (b k)) k`, the `k`-th coordinate of `H (b k)`: it pairs `H` with the
right eigenvector `b k` and the left eigenvector `b.coord k`.

This is the local step in the proof that the eigenvalues and eigenvectors of a smooth strictly
hyperbolic matrix function depend smoothly on the state: compose `B ↦ (r B, λ B)` with the
Jacobian of the flux.

The pair solves `F (B, (v, μ)) = (0, 1)` for the polynomial map
`F (B, (v, μ)) = (B v - μ • v, b.equivFun v k)`. Its partial derivative in `(v, μ)` at
`(A, (b k, eig k))` is the bordered map `(v, a) ↦ (A v - eig k • v - a • b k, b.equivFun v k)`.
In the coordinates of `b` it is diagonal apart from one column, with the gaps `eig j - eig k`
on the diagonal, so it has an explicit inverse, and Mathlib's implicit function theorem
`ContDiffAt.implicitFunction` applies.

## Main statements

* `Module.Basis.exists_analyticEigenpair`: over any `RCLike` field (real or complex), the analytic
  normalized eigenpair near a simple eigenvalue, its local uniqueness, and the first variation of
  the eigenvalue.
* `Module.Basis.exists_analyticEigenbasis`: over any `RCLike` field, near an operator with a basis
  of eigenvectors and distinct (`Function.Injective`) eigenvalues, the eigenpairs stay distinct and
  form a basis, with local uniqueness and the first variations of the eigenvalues.
* `Module.Basis.exists_analyticEigenbasis_of_strictMono`: near a real operator with a basis of
  eigenvectors and strictly increasing eigenvalues, the eigenpairs stay strictly ordered and form a
  basis, with local uniqueness and the first variations of the eigenvalues.

## Provenance

Adapted from `bordered`, `borderedInverse`, `isInvertible_bordered`, `normalizedEquation` and
`exists_normalized_eigenpair` of PDEAtlas (https://github.com/lean-dojo/PDEAtlas), commit
`3109340`, `PDE/Analysis/Calculus/SimpleEigenpair.lean`, and
`exists_local_spectral_frame` of `PDE/Analysis/Calculus/LocalSpectralFrame.lean`, Apache-2.0.
The auxiliary maps are private here, and the first variation of the eigenvalue is new.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., Graduate Studies in Mathematics 19,
  American Mathematical Society, 2010, §11.1.2, Theorem 2 and steps 1–3 of its proof.
* T. Kato, *Perturbation Theory for Linear Operators*, Springer, 1995, Chapter II, §§ 1–2.
-/

public section

noncomputable section

open Filter
open scoped ContDiff Topology

namespace Module.Basis

section RCLike

variable {𝕜 ι E : Type*} [RCLike 𝕜] [Finite ι] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The `k`-th coordinate functional of `b`, as a continuous linear map. -/
private def coordL (b : Basis ι 𝕜 E) (k : ι) : E →L[𝕜] 𝕜 :=
  (ContinuousLinearMap.proj k).comp b.equivFunL.toContinuousLinearMap

private theorem coordL_apply (b : Basis ι 𝕜 E) (k : ι) (v : E) :
    b.coordL k v = b.equivFun v k := rfl

/-- The derivative in `(v, μ)` of the normalized eigenvalue equation at `(A, (b k, eig k))`:
`(v, a) ↦ (A v - eig k • v - a • b k, b.equivFun v k)`. -/
private def bordered (b : Basis ι 𝕜 E) (A : E →L[𝕜] E) (eig : ι → 𝕜) (k : ι) :
    E × 𝕜 →L[𝕜] E × 𝕜 :=
  ((A - eig k • ContinuousLinearMap.id 𝕜 E).comp (ContinuousLinearMap.fst 𝕜 E 𝕜) -
    (ContinuousLinearMap.snd 𝕜 E 𝕜).smulRight (b k)).prod
    ((b.coordL k).comp (ContinuousLinearMap.fst 𝕜 E 𝕜))

@[simp]
private theorem bordered_apply (b : Basis ι 𝕜 E) (A : E →L[𝕜] E) (eig : ι → 𝕜) (k : ι)
    (q : E × 𝕜) :
    bordered b A eig k q = (A q.1 - eig k • q.1 - q.2 • b k, b.equivFun q.1 k) :=
  rfl

open Classical in
/-- The inverse of `bordered`: the vector of `(w, c)` has `k`-th coordinate `c` and `j`-th
coordinate `b.equivFun w j / (eig j - eig k)` for `j ≠ k`; the scalar is `-b.equivFun w k`. -/
private def borderedInverse (b : Basis ι 𝕜 E) (eig : ι → 𝕜) (k : ι) : E × 𝕜 →L[𝕜] E × 𝕜 :=
  (b.equivFunL.symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi fun j ↦
      if j = k then ContinuousLinearMap.snd 𝕜 E 𝕜
      else (eig j - eig k)⁻¹ • (b.coordL j).comp (ContinuousLinearMap.fst 𝕜 E 𝕜))).prod
    (-(b.coordL k).comp (ContinuousLinearMap.fst 𝕜 E 𝕜))

open Classical in
private theorem borderedInverse_apply (b : Basis ι 𝕜 E) (eig : ι → 𝕜) (k : ι) (q : E × 𝕜) :
    borderedInverse b eig k q =
      (b.equivFunL.symm fun j ↦ if j = k then q.2 else (eig j - eig k)⁻¹ * b.equivFun q.1 j,
        -b.equivFun q.1 k) := by
  simp only [borderedInverse, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe]
  refine Prod.ext (congrArg b.equivFunL.symm (funext fun j ↦ ?_)) ?_
  · by_cases hj : j = k <;> simp [hj, coordL_apply]
  · simp [coordL_apply]

private theorem equivFun_borderedInverse_fst [DecidableEq ι] (b : Basis ι 𝕜 E) (eig : ι → 𝕜)
    (k : ι) (q : E × 𝕜) (j : ι) :
    b.equivFun (borderedInverse b eig k q).1 j =
      if j = k then q.2 else b.equivFun q.1 j / (eig j - eig k) := by
  rw [borderedInverse_apply, ← b.equivFunL_toLinearEquiv, ContinuousLinearEquiv.coe_toLinearEquiv,
    ContinuousLinearEquiv.apply_symm_apply]
  by_cases hj : j = k <;> simp [hj, div_eq_mul_inv, mul_comm]

private theorem equivFun_bordered_fst [DecidableEq ι] (b : Basis ι 𝕜 E) {A : E →L[𝕜] E}
    {eig : ι → 𝕜} (k : ι) (hA : ∀ j, A (b j) = eig j • b j) (q : E × 𝕜) (j : ι) :
    b.equivFun (bordered b A eig k q).1 j =
      (eig j - eig k) * b.equivFun q.1 j - if k = j then q.2 else 0 := by
  rw [bordered_apply]
  have hAq : b.equivFun (A q.1) j = eig j * b.equivFun q.1 j := by
    simpa [Basis.equivFun_apply] using
      b.repr_apply_eq_mul_of_apply_eq_smul b (g := A.toLinearMap) (w := eig) hA q.1 j
  simp only [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Basis.equivFun_self, hAq, sub_mul]
  split_ifs <;> simp

private theorem bordered_comp_borderedInverse (b : Basis ι 𝕜 E) {A : E →L[𝕜] E} {eig : ι → 𝕜}
    {k : ι} (hA : ∀ j, A (b j) = eig j • b j) (hk : ∀ j, j ≠ k → eig j ≠ eig k) :
    (bordered b A eig k).comp (borderedInverse b eig k) = .id 𝕜 (E × 𝕜) := by
  classical
  refine ContinuousLinearMap.ext fun q ↦ Prod.ext (b.equivFun.injective (funext fun j ↦ ?_)) ?_
  · rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      equivFun_bordered_fst b k hA, equivFun_borderedInverse_fst]
    by_cases hj : j = k
    · subst hj
      simp [borderedInverse_apply]
    · rw [ite_eq_right hj, ite_eq_right (Ne.symm hj), sub_zero,
        mul_div_cancel₀ _ (sub_ne_zero.2 (hk j hj))]
  · rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, bordered_apply,
      equivFun_borderedInverse_fst, ite_eq_left rfl]

/-- The normalized eigenvalue equation `(B, (v, μ)) ↦ (B v - μ • v, b.equivFun v k)`. -/
private def eigenEquation (b : Basis ι 𝕜 E) (k : ι) : (E →L[𝕜] E) × (E × 𝕜) → E × 𝕜 :=
  fun z ↦ (z.1 z.2.1 - z.2.2 • z.2.1, b.coordL k z.2.1)

private theorem contDiff_eigenEquation (b : Basis ι 𝕜 E) (k : ι) :
    ContDiff 𝕜 ω (eigenEquation b k) :=
  ((contDiff_fst.clm_apply contDiff_snd.fst).sub (contDiff_snd.snd.smul contDiff_snd.fst)).prodMk
    ((b.coordL k).contDiff.comp contDiff_snd.fst)

/-- The derivative of the normalized eigenvalue equation at `(A, (b k, eig k))`. -/
private theorem hasFDerivAt_eigenEquation (b : Basis ι 𝕜 E) (A : E →L[𝕜] E) (eig : ι → 𝕜)
    (k : ι) :
    HasFDerivAt (eigenEquation b k)
      (((ContinuousLinearMap.apply 𝕜 E (b k)).comp (ContinuousLinearMap.fst 𝕜 _ _)).prod 0 +
        (bordered b A eig k).comp (ContinuousLinearMap.snd 𝕜 _ _)) (A, (b k, eig k)) := by
  set p : (E →L[𝕜] E) × (E × 𝕜) := (A, (b k, eig k))
  have h₁ : HasFDerivAt (fun z : (E →L[𝕜] E) × (E × 𝕜) ↦ z.1) (ContinuousLinearMap.fst 𝕜 _ _) p :=
    hasFDerivAt_fst
  have h₂ : HasFDerivAt (fun z : (E →L[𝕜] E) × (E × 𝕜) ↦ z.2.1)
      ((ContinuousLinearMap.fst 𝕜 E 𝕜).comp (ContinuousLinearMap.snd 𝕜 _ _)) p :=
    hasFDerivAt_snd.fst
  have h₃ : HasFDerivAt (fun z : (E →L[𝕜] E) × (E × 𝕜) ↦ z.2.2)
      ((ContinuousLinearMap.snd 𝕜 E 𝕜).comp (ContinuousLinearMap.snd 𝕜 _ _)) p :=
    hasFDerivAt_snd.snd
  have h := ((h₁.clm_apply h₂).sub (h₃.smul h₂)).prodMk ((b.coordL k).hasFDerivAt.comp _ h₂)
  unfold eigenEquation
  refine h.congr_fderiv ?_
  ext z <;> simp [coordL_apply, p]

/-- **Analytic dependence of a simple eigenpair.** Let `b` be a finite basis of eigenvectors of
`A`, `A (b j) = eig j • b j`, with `eig k` different from the other eigenvalues. Then there is a
map `ψ = (r, λ)` from operators to pairs of a vector and a scalar with `ψ A = (b k, eig k)`,
analytic near `A`, such that near `A` the vector `r B` is an eigenvector of `B` with eigenvalue
`λ B`, normalized by `b.equivFun (r B) k = 1`. Near `(A, (b k, eig k))` it is the only such
normalized eigenpair, and the eigenvalue has the first variation `H ↦ b.equivFun (H (b k)) k`. -/
theorem exists_analyticEigenpair (b : Basis ι 𝕜 E) {A : E →L[𝕜] E} {eig : ι → 𝕜}
    (hA : ∀ j, A (b j) = eig j • b j) {k : ι} (hk : ∀ j, j ≠ k → eig j ≠ eig k) :
    ∃ ψ : (E →L[𝕜] E) → E × 𝕜, ψ A = (b k, eig k) ∧
      HasFDerivAt (fun B ↦ (ψ B).2)
        ((ContinuousLinearMap.proj k).comp
          (b.equivFunL.toContinuousLinearMap.comp (ContinuousLinearMap.apply 𝕜 E (b k)))) A ∧
      (∀ᶠ B in 𝓝 A, ContDiffAt 𝕜 ω ψ B ∧ B (ψ B).1 = (ψ B).2 • (ψ B).1 ∧
        b.equivFun (ψ B).1 k = 1) ∧
      ∀ᶠ z in 𝓝 (A, (b k, eig k)),
        (z.1 z.2.1 = z.2.2 • z.2.1 ∧ b.equivFun z.2.1 k = 1) ↔ ψ z.1 = z.2 := by
  have : FiniteDimensional 𝕜 E := b.finiteDimensional_of_finite
  have : CompleteSpace E := FiniteDimensional.completeSpace 𝕜 E
  have hbase : eigenEquation b k (A, (b k, eig k)) = (0, 1) := by
    simp [eigenEquation, hA, coordL_apply]
  have hcd := (contDiff_eigenEquation b k).contDiffAt (x := (A, (b k, eig k)))
  have hn : (ω : ℕ∞ω) ≠ 0 := by simp
  have hD := (hasFDerivAt_eigenEquation b A eig k).fderiv
  have hinr : fderiv 𝕜 (eigenEquation b k) (A, (b k, eig k)) ∘L
      ContinuousLinearMap.inr 𝕜 (E →L[𝕜] E) (E × 𝕜) = bordered b A eig k := by
    rw [hD]
    ext <;> simp
  have hright := bordered_comp_borderedInverse b hA hk
  have hleft : (borderedInverse b eig k).comp (bordered b A eig k) = .id 𝕜 (E × 𝕜) :=
    ContinuousLinearMap.comp_eq_one_comm.mp hright
  have hinv : (fderiv 𝕜 (eigenEquation b k) (A, (b k, eig k)) ∘L
      ContinuousLinearMap.inr 𝕜 (E →L[𝕜] E) (E × 𝕜)).IsInvertible := by
    rw [hinr]
    exact .of_inverse hright hleft
  set ψ := hcd.implicitFunction hn hinv
  have hψ : ContDiffAt 𝕜 ω ψ A := hcd.contDiffAt_implicitFunction hn hinv
  refine ⟨ψ, hcd.implicitFunction_apply_self hn hinv, ?_, ?_, ?_⟩
  · have hderiv := (hcd.hasStrictFDerivAt_implicitFunction hn hinv).hasFDerivAt.snd
    convert hderiv using 1
    rw [hinr, ContinuousLinearMap.inverse_eq hright hleft, hD]
    ext H
    simp [borderedInverse_apply]
  · filter_upwards [hcd.eventually_apply_implicitFunction hn hinv,
      hψ.eventually (by simp)] with B hB hs
    rw [hbase] at hB
    simp only [eigenEquation, Prod.mk.injEq, sub_eq_zero, coordL_apply] at hB
    exact ⟨hs, hB⟩
  · filter_upwards [hcd.eventually_apply_eq_iff_implicitFunction hn hinv] with z hz
    rw [hbase] at hz
    simpa only [eigenEquation, Prod.mk.injEq, sub_eq_zero, coordL_apply] using hz

/-- **Analytic eigenbases.** Let `b` be a finite basis of eigenvectors of an operator `A` over an
`RCLike` field with distinct eigenvalues `eig`. Then there is a family of maps
`ψ k = (r k, λ k)` with `ψ k A = (b k, eig k)` such that: each `λ k` has first variation
`H ↦ b.equivFun (H (b k)) k` at `A`; at every operator `B` near `A`, the eigenvalues `λ k B`
remain distinct, each `ψ k` is analytic at `B` with `B (r k B) = λ k B • r k B` and
`b.equivFun (r k B) k = 1`, and the eigenvectors `r k B` form a basis; and near
`(A, (b k, eig k))`, `ψ k` gives the only normalized eigenpair. -/
theorem exists_analyticEigenbasis (b : Basis ι 𝕜 E) {A : E →L[𝕜] E}
    {eig : ι → 𝕜} (hA : ∀ j, A (b j) = eig j • b j) (heig : Function.Injective eig) :
    ∃ ψ : ι → (E →L[𝕜] E) → E × 𝕜,
      (∀ k, ψ k A = (b k, eig k)) ∧
      (∀ k, HasFDerivAt (fun B ↦ (ψ k B).2)
        ((ContinuousLinearMap.proj k).comp
          (b.equivFunL.toContinuousLinearMap.comp (ContinuousLinearMap.apply 𝕜 E (b k)))) A) ∧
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
`H ↦ b.equivFun (H (b k)) k` at `A`; at every operator `B` near `A`, the eigenvalues `λ k B`
are strictly increasing in `k`, each `ψ k` is analytic at `B` with `B (r k B) = λ k B • r k B`
and `b.equivFun (r k B) k = 1`, and the eigenvectors `r k B` form a basis; and near
`(A, (b k, eig k))`, `ψ k` gives the only normalized eigenpair. -/
theorem exists_analyticEigenbasis_of_strictMono [LinearOrder ι] (b : Basis ι ℝ E)
    {A : E →L[ℝ] E} {eig : ι → ℝ} (hA : ∀ j, A (b j) = eig j • b j) (heig : StrictMono eig) :
    ∃ ψ : ι → (E →L[ℝ] E) → E × ℝ,
      (∀ k, ψ k A = (b k, eig k)) ∧
      (∀ k, HasFDerivAt (fun B ↦ (ψ k B).2)
        ((ContinuousLinearMap.proj k).comp
          (b.equivFunL.toContinuousLinearMap.comp (ContinuousLinearMap.apply ℝ E (b k)))) A) ∧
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
