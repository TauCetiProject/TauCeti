/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Module.HilbertSum
import TauCeti.Algebra.Star.Projection.Add
import TauCeti.Analysis.Normed.Operator.Dense.Basic

/-!
# Internal Hilbert direct sums

Let `A` be a C⋆-algebra and let `V i : E i → F` be adjointable isometries of Hilbert `A`-modules
with pairwise orthogonal ranges, `(V i)* ∘ V i = id` and `(V i)* ∘ V j = 0` for `i ≠ j`. If the
ranges together span a dense subspace of the complete module `F`, then `F` is the Hilbert direct sum
of the modules `E i`.

## Main declarations

* `TauCeti.AdjointableMap.hasSum_apply_adjoint_apply`: every `y : F` is the sum of its components
  `V i ((V i)* y)`.
* `TauCeti.AdjointableMap.hasSum_inner_adjoint_apply`: Parseval's identity
  `⟪x, y⟫ = ∑ i, ⟪(V i)* x, (V i)* y⟫`.
* `TauCeti.hilbertSum.unitaryOfOrthogonal`: the unitary `y ↦ ((V i)* y)_i` from `F` onto the Hilbert
  direct sum of the `E i`.

## References

* E. Christopher Lance, *Hilbert C⋆-Modules: A Toolkit for Operator Algebraists*, Chapter 1.
-/

public section

open CStarModule Filter
open scoped InnerProductSpace

namespace TauCeti

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, NormedSpace ℂ (E i)] [∀ i, SMul A (E i)] [∀ i, CStarModule A (E i)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F] [CStarModule A F]
  {V : ∀ i, AdjointableMap A (E i) F}

omit [StarOrderedRing A] in
/-- For adjointable isometries `V i : E i → F` with pairwise orthogonal ranges, `(V j)* (V i x)` is
the `j`-th coordinate of the family with the single entry `x` at `i`. -/
private theorem AdjointableMap.adjoint_apply_apply_eq_single [DecidableEq ι]
    (hV : ∀ i, (V i).adjoint.comp (V i) = .id A (E i))
    (hV' : Pairwise fun i j ↦ (V i).adjoint.comp (V j) = 0) (i j : ι) (x : E i) :
    (V j).adjoint (V i x) = (Pi.single i x : ∀ j, E j) j := by
  obtain rfl | hij := eq_or_ne j i
  · simpa using DFunLike.congr_fun (hV j) x
  · simpa [hij] using DFunLike.congr_fun (hV' hij) x

/-- Let `V i : E i → F` be adjointable isometries with pairwise orthogonal ranges which together
span a dense subspace. Then every `y` is the sum of its components `V i ((V i)* y)`. -/
theorem AdjointableMap.hasSum_apply_adjoint_apply
    (hV : ∀ i, (V i).adjoint.comp (V i) = .id A (E i))
    (hV' : Pairwise fun i j ↦ (V i).adjoint.comp (V j) = 0)
    (hd : Dense (Submodule.span ℂ (⋃ i, Set.range (V i)) : Set F)) (y : F) :
    HasSum (fun i ↦ V i ((V i).adjoint y)) y := by
  let P (s : Finset ι) : AdjointableMap A F F := ∑ i ∈ s, (V i).comp (V i).adjoint
  have hp i := AdjointableMap.isStarProjection_self_comp_adjoint_of_adjoint_comp_self_eq_id (hV i)
  have hP (s : Finset ι) : IsStarProjection (P s) := by
    refine .sum_of_mul_eq_zero (fun i _ ↦ hp i) fun i _ j _ hij ↦ AdjointableMap.ext fun x ↦ ?_
    simpa [AdjointableMap.mul_def] using
      congrArg (V i) (DFunLike.congr_fun (hV' hij) ((V j).adjoint x))
  have hPV (y : F) (hy : y ∈ Submodule.span ℂ (⋃ i, Set.range (V i))) :
      HasSum (fun i ↦ V i ((V i).adjoint y)) y := by
    induction hy using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨j, x, rfl⟩ := Set.mem_iUnion.mp hx
      classical
      simp only [adjoint_apply_apply_eq_single hV hV']
      convert hasSum_single j fun i hi ↦ ?_ using 1
      · simp
      · simp [hi]
    | zero => simp
    | add _ _ _ _ hu hv => simpa using hu.add hv
    | smul c _ _ hu => simpa using hu.const_smul c
  have h := ContinuousLinearMap.tendsto_apply_of_dense hd (l := atTop) (C := 1)
    (f := fun s ↦ (P s).toContinuousLinearMap) (g := .id ℂ F)
    (.of_forall fun s ↦ ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      simpa using AdjointableMap.norm_apply_le_of_isStarProjection (hP s) x)
    (fun y hy ↦ by simpa [P, HasSum] using hPV y hy) y
  simpa [HasSum, P] using h

/-- **Parseval's identity** for adjointable isometries `V i : E i → F` with pairwise orthogonal
ranges which together span a dense subspace. -/
theorem AdjointableMap.hasSum_inner_adjoint_apply
    (hV : ∀ i, (V i).adjoint.comp (V i) = .id A (E i))
    (hV' : Pairwise fun i j ↦ (V i).adjoint.comp (V j) = 0)
    (hd : Dense (Submodule.span ℂ (⋃ i, Set.range (V i)) : Set F)) (x y : F) :
    HasSum (fun i ↦ ⟪(V i).adjoint x, (V i).adjoint y⟫_A) ⟪x, y⟫_A := by
  simpa [innerSL_apply, AdjointableMap.adjoint_inner_left] using
    (innerSL (A := A) x).hasSum (AdjointableMap.hasSum_apply_adjoint_apply hV hV' hd y)

variable [CompleteSpace F]

/-- **Internal Hilbert direct sums.** Let `V i : E i → F` be adjointable isometries into a complete
module, with pairwise orthogonal ranges which together span a dense subspace. Then `F` is the
Hilbert direct sum of the `E i`, through the unitary `y ↦ ((V i)* y)_i`, whose inverse restricts to
`V i` on the `i`-th summand. -/
noncomputable def hilbertSum.unitaryOfOrthogonal
    (hV : ∀ i, (V i).adjoint.comp (V i) = .id A (E i))
    (hV' : Pairwise fun i j ↦ (V i).adjoint.comp (V j) = 0)
    (hd : Dense (Submodule.span ℂ (⋃ i, Set.range (V i)) : Set F)) :
    CStarModuleUnitary A F (hilbertSum A E) :=
  have hs := AdjointableMap.hasSum_inner_adjoint_apply hV hV' hd
  let U : F →ₗ[ℂ] hilbertSum A E :=
    { toFun y := ⟨fun i ↦ (V i).adjoint y, mem_hilbertSum_iff.mpr (hs y y).summable⟩
      map_add' _ _ := hilbertSum.ext fun _ ↦ by simp
      map_smul' _ _ := hilbertSum.ext fun _ ↦ by simp }
  have hU (x y : F) : ⟪U x, U y⟫_A = ⟪x, y⟫_A := (inner_def _ _).trans (hs x y).tsum_eq
  have hc : IsClosed (U.range : Set (hilbertSum A E)) :=
    (AddMonoidHomClass.isometry_of_norm U fun x ↦
      norm_eq_of_inner_self_eq (A := A) (hU x x)).isClosedEmbedding.isClosed_range
  .ofSurjective U (LinearMap.range_eq_top.mp <| by
    classical
    refine eq_top_of_isClosed_of_single_mem hc fun i x ↦ ⟨V i x, hilbertSum.ext fun j ↦ ?_⟩
    simp [U, AdjointableMap.adjoint_apply_apply_eq_single hV hV']) hU

@[simp]
theorem hilbertSum.unitaryOfOrthogonal_apply (hV : ∀ i, (V i).adjoint.comp (V i) = .id A (E i))
    (hV' : Pairwise fun i j ↦ (V i).adjoint.comp (V j) = 0)
    (hd : Dense (Submodule.span ℂ (⋃ i, Set.range (V i)) : Set F)) (y : F) (i : ι) :
    unitaryOfOrthogonal hV hV' hd y i = (V i).adjoint y := by
  simp [hilbertSum.unitaryOfOrthogonal]

@[simp]
theorem hilbertSum.unitaryOfOrthogonal_symm_single [DecidableEq ι]
    (hV : ∀ i, (V i).adjoint.comp (V i) = .id A (E i))
    (hV' : Pairwise fun i j ↦ (V i).adjoint.comp (V j) = 0)
    (hd : Dense (Submodule.span ℂ (⋃ i, Set.range (V i)) : Set F)) (i : ι) (x : E i) :
    (unitaryOfOrthogonal hV hV' hd).symm (single A E i x) = V i x := by
  have h : hilbertSum.unitaryOfOrthogonal hV hV' hd (V i x) = hilbertSum.single A E i x :=
    hilbertSum.ext fun j ↦ by simp [AdjointableMap.adjoint_apply_apply_eq_single hV hV']
  rw [← h, CStarModuleUnitary.symm_apply_apply]

end TauCeti
