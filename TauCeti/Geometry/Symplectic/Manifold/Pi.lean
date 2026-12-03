/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiff.Pi
public import TauCeti.Geometry.Manifold.MFDeriv.Pi
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm

/-!
# Finite products of smooth two-forms

Let `σ i` be a two-form on a manifold `M i` for every index `i` of a finite type `ι`. The product
manifold `∀ i, M i`, modelled on `ModelWithCorners.pi I`, carries the **product form**
`∑ i, prᵢ* σ i` (`TauCeti.SmoothTwoForm.pi σ`), the sum of the pullbacks of the `σ i` along the
coordinate projections. On the tangent space at `x`, which is the product `∀ i, E i` of the model
spaces, it pairs `v` with `w` to `∑ i, σ i (v i, w i)` (`TauCeti.SmoothTwoForm.eval₂_pi`).
Closedness and nondegeneracy are inherited from the factors, so a finite product of symplectic
manifolds is symplectic (`TauCeti.SmoothTwoForm.IsSymplectic.pi`).

The product form is natural: pulling it back along a product map `Pi.map f` gives the product of
the pullbacks (`TauCeti.SmoothTwoForm.mpullback_piMap_pi`), and pulling the product of the
reindexed forms `σ (e j)` back along the reindexing `x ↦ x ∘ e` by an equivalence `e` of the
index types gives the original product form `pi σ`
(`TauCeti.SmoothTwoForm.mpullback_precomp_pi`). In particular, when all factors are one
manifold `M` with one form `σ`, the product form on `Mⁿ = Fin n → M` is invariant under the
permutations of the factors. This is the form `σ ⊕ ⋯ ⊕ σ` on `Σⁿ` that descends, away from the
diagonals, to the symmetric power `Sym^n Σ` of a surface.

This is the finite-product analogue of the binary product form `TauCeti.SmoothTwoForm.prod`.

## Main declarations

* `TauCeti.SmoothTwoForm.pi`: the product form `∑ i, prᵢ* σ i` on `∀ i, M i`.
* `TauCeti.SmoothTwoForm.eval₂_pi`, `TauCeti.SmoothTwoForm.pi_apply`: its evaluation on two
  tangent vectors.
* `TauCeti.SmoothTwoForm.IsNondegenerate.pi`, `TauCeti.SmoothTwoForm.isClosed_pi`,
  `TauCeti.SmoothTwoForm.IsSymplectic.pi`: nondegenerate, closed, respectively symplectic factors
  give a product form of the same kind.
* `TauCeti.SmoothTwoForm.mpullback_piMap_pi`: the pullback of the product form along a product
  map is the product of the pullbacks.
* `TauCeti.SmoothTwoForm.mpullback_precomp_pi`: the product form is invariant under reindexing
  the factors.

## References

* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 3 (product symplectic forms).
* D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford, 2017,
  Section 3.1.
-/

public section

noncomputable section

open scoped Manifold ContDiff

namespace TauCeti.SmoothTwoForm

variable {ι : Type*} [Fintype ι]
  {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
  {H : ι → Type*} [∀ i, TopologicalSpace (H i)] {I : ∀ i, ModelWithCorners ℝ (E i) (H i)}
  {M : ι → Type*} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (H i) (M i)]
  [∀ i, IsManifold (I i) ∞ (M i)]

/-- The **product form** `∑ i, prᵢ* σ i` on a finite product `∀ i, M i` of manifolds carrying
two-forms `σ i`: the sum of the pullbacks of the `σ i` along the coordinate projections. -/
def pi (σ : ∀ i, SmoothTwoForm (I i) (M i)) :
    SmoothTwoForm (ModelWithCorners.pi I) (∀ i, M i) :=
  ∑ i, SmoothForm.mpullback (fun x : ∀ i, M i ↦ x i) contMDiff_apply (σ i)

/-- The product form is the sum of the pullbacks of the factor forms along the projections. -/
theorem pi_def (σ : ∀ i, SmoothTwoForm (I i) (M i)) :
    pi σ = ∑ i, SmoothForm.mpullback (fun x : ∀ i, M i ↦ x i) contMDiff_apply (σ i) := (rfl)

/-- **Evaluation of the product form.** The product form pairs two tangent vectors `v` and `w` of
`∀ i, M i` at `x` to the sum over `i` of `σ i` evaluated on their components `v i` and `w i`. -/
theorem eval₂_pi (σ : ∀ i, SmoothTwoForm (I i) (M i)) (x : ∀ i, M i)
    (v w : TangentSpace (ModelWithCorners.pi I) x) :
    SmoothBundleForm.eval₂ (pi σ) x v w =
      ∑ i, SmoothBundleForm.eval₂ (σ i) (x i) (v i) (w i) := by
  rw [pi_def, SmoothBundleForm.eval₂_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [SmoothForm.eval₂_mpullback, mfderiv_apply]
  -- `proj_apply` is stated on the model spaces, of which the tangent spaces are definitional
  -- copies, so it is applied with `exact` rather than rewritten.
  exact congrArg₂ _ (ContinuousLinearMap.proj_apply (R := ℝ) i v)
    (ContinuousLinearMap.proj_apply (R := ℝ) i w)

/-- Evaluation of the product form on a family `v` of two tangent vectors of `∀ i, M i` at `x`:
the sum over `i` of `σ i` evaluated on the `i`-th components of the `v k`. -/
@[simp]
theorem pi_apply (σ : ∀ i, SmoothTwoForm (I i) (M i)) (x : ∀ i, M i)
    (v : Fin 2 → TangentSpace (ModelWithCorners.pi I) x) :
    (pi σ).val x v = ∑ i, (σ i).val (x i) (fun k ↦ v k i) := by
  have hv : v = ![v 0, v 1] := by ext k; fin_cases k <;> rfl
  have h := eval₂_pi σ x (v 0) (v 1)
  rw [SmoothBundleForm.eval₂_apply, ← hv] at h
  rw [h]
  -- `eval₂_apply` is applied with `trans`, since the components `v k i` do not typecheck at the
  -- transparency used by `rw`.
  refine Finset.sum_congr rfl fun i _ ↦ (SmoothBundleForm.eval₂_apply _ _ _ _).trans ?_
  congr 1
  ext k; fin_cases k <;> rfl

/-- The product of the zero forms is the zero form. -/
@[simp]
theorem pi_zero : pi (fun i ↦ (0 : SmoothTwoForm (I i) (M i))) = 0 := by
  simp [pi_def]

variable {σ : ∀ i, SmoothTwoForm (I i) (M i)}

/-- Nondegenerate factors give a nondegenerate product form. -/
theorem IsNondegenerate.pi (hσ : ∀ i, (σ i).IsNondegenerate) :
    (pi σ).IsNondegenerate := by
  classical
  rw [isNondegenerate_iff_separatingLeft]
  intro x v hv
  funext j
  refine (isNondegenerate_iff_separatingLeft.1 (hσ j)) (x j) (v j) fun w ↦ ?_
  -- Pair `v` with the tangent vector which is `w` in the `j`-th factor and zero elsewhere.
  have h := (eval₂_pi σ x v (Pi.single j w : ∀ i, TangentSpace (I i) (x i))).symm.trans (hv _)
  rwa [Finset.sum_eq_single j (fun i _ hij ↦ by
      rw [Pi.single_eq_of_ne hij]
      exact SmoothBundleForm.eval₂_zero_right _ _ _) (by simp), Pi.single_eq_same] at h

/-- Closed factors give a closed product form. -/
theorem isClosed_pi (hσ : ∀ i, (σ i).IsClosed) : (pi σ).IsClosed :=
  SmoothForm.isClosed_sum fun i _ ↦ (hσ i).mpullback (fun x : ∀ i, M i ↦ x i) contMDiff_apply

/-- **A finite product of symplectic manifolds is symplectic.** -/
theorem IsSymplectic.pi (hσ : ∀ i, (σ i).IsSymplectic) : (pi σ).IsSymplectic :=
  ⟨isClosed_pi fun i ↦ (hσ i).isClosed, IsNondegenerate.pi fun i ↦ (hσ i).isNondegenerate⟩

/-- **Naturality of the product form.** Pulling `∑ i, prᵢ* σ i` back along a product map
`Pi.map f` gives the product of the pullbacks `(f i)* σ i`. -/
theorem mpullback_piMap_pi {E' : ι → Type*} [∀ i, NormedAddCommGroup (E' i)]
    [∀ i, NormedSpace ℝ (E' i)] {H' : ι → Type*} [∀ i, TopologicalSpace (H' i)]
    {I' : ∀ i, ModelWithCorners ℝ (E' i) (H' i)} {N : ι → Type*} [∀ i, TopologicalSpace (N i)]
    [∀ i, ChartedSpace (H' i) (N i)] [∀ i, IsManifold (I' i) ∞ (N i)] {f : ∀ i, N i → M i}
    (hf : ∀ i, ContMDiff (I' i) (I i) ∞ (f i)) (σ : ∀ i, SmoothTwoForm (I i) (M i)) :
    SmoothForm.mpullback (Pi.map f) (ContMDiff.piMap hf) (pi σ) =
      pi fun i ↦ SmoothForm.mpullback (f i) (hf i) (σ i) := by
  rw [pi_def, pi_def, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact SmoothForm.mpullback_mpullback_of_comp_eq (g := fun x : ∀ i, M i ↦ x i)
    (f' := fun y : ∀ i, N i ↦ y i) _ contMDiff_apply contMDiff_apply (hf i) rfl (σ i)

/-- **Reindexing the factors.** For an equivalence `e : ι' ≃ ι` of the index types, pulling the
product of the forms `σ (e j)` back along the reindexing `x ↦ (j ↦ x (e j))` gives the product of
the forms `σ i`. When all factors are one manifold with one form, this says that the product form
is invariant under the permutations of the factors. -/
theorem mpullback_precomp_pi {ι' : Type*} [Fintype ι'] (e : ι' ≃ ι)
    (σ : ∀ i, SmoothTwoForm (I i) (M i)) :
    SmoothForm.mpullback (fun x : ∀ i, M i ↦ fun j ↦ x (e j))
        (contMDiff_pi_iff.2 fun j ↦ contMDiff_apply) (pi fun j ↦ σ (e j)) = pi σ := by
  rw [pi_def, pi_def, map_sum]
  refine (Fintype.sum_equiv e _ _ fun j ↦ ?_)
  exact SmoothForm.mpullback_mpullback _ _ _ _ (σ (e j))

end TauCeti.SmoothTwoForm
