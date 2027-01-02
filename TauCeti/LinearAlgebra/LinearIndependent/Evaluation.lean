/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Ideal.Maps
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Flat.Stability
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Evaluation determinants and linear independence of functions

A finite family of functions from an arbitrary set to a domain is linearly independent exactly when
some square evaluation matrix has a nonzero determinant. The set need not be finite.

Linear independence of functions passes between rings through a common ring of values: if
`v i : X → R` and `f : R →+* k`, `f' : R →+* L` are homomorphisms to a nontrivial commutative ring
and to a domain with `ker f' ≤ ker f`, then independence of the `f ∘ v i` over `k` gives
independence of the `f' ∘ v i` over `L` (`LinearIndependent.map_of_ker_le`). This is how linear
independence of characters in positive characteristic lifts to linear independence of Brauer
characters in characteristic zero.

In particular, let `L` be a bilinear pairing of modules over a ring `R` with values in `R`, which is
injective in the first variable, and embed `R` in a domain `K`. Then linearly independent elements
`v i` of the first module give functions `w ↦ L (v i) w` which are linearly independent over `K`
(`LinearIndependent.algebraMap_pairing`). The modules need not be finitely generated.

If `K` is a field, no pairing is needed: for linearly independent elements `v i` of any `R`-module
`V`, the evaluations `f ↦ f (v i)` are linearly independent functionals on the space of `R`-linear
maps `V → K` (`LinearIndependent.applyₗ'`).

## Provenance

`TauCeti.det_eval_eq_zero_iff_not_linearIndependent` adapts
`New.det_eval_eq_zero_iff_not_linearIndependent` in
`src/Lib/General/LinearAlgebra/MatrixPolynomials.lean` in grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0,
Copyright 2026 Anthropic, PBC).

## References

This is the usual criterion for the linear independence of the rows of a matrix by its maximal
minors, applied to the matrix of values of the functions.
-/

public section

open Matrix Function Module
open scoped TensorProduct

/-- Functions `v j : X → k` to a domain, indexed by the finite type `n`, are linearly dependent if
and only if, for every family of points `x : n → X`, the determinant of the square evaluation
matrix `of (flip v ∘ x)`, with entries `v j (x i)`, is zero. -/
theorem TauCeti.det_eval_eq_zero_iff_not_linearIndependent {k n : Type*} [CommRing k]
    [IsDomain k] [Fintype n] [DecidableEq n] {X : Type*} {v : n → X → k} :
    (∀ x : n → X, det (of (flip v ∘ x)) = 0) ↔ ¬LinearIndependent k v := by
  refine ⟨fun h_det h_indep ↦ ?_, fun h_dep x ↦ ?_⟩
  · -- If `v` is independent, the matrix with columns `v j` has a nonzero maximal minor, and this
    -- minor is the determinant of an evaluation matrix.
    obtain ⟨e, he⟩ := h_indep.exists_det_submatrix_ne_zero_of_col (A := of (flip v))
    exact he (h_det e)
  · -- A relation among the `v i` is a relation among the columns.
    exact det_eq_zero_of_not_linearIndependent_cols fun h_cols ↦
      h_dep (.of_comp (LinearMap.funLeft k k x) h_cols)

/-- **Linear independence descends along ring homomorphisms with nested kernels.** Let
`v i : X → R` be functions to a commutative ring, `f : R →+* k` a homomorphism to a nontrivial
commutative ring and `f' : R →+* L` one to a domain, with every element killed by `f'` also killed
by `f`. If the reductions `f ∘ v i` are linearly independent over `k`, then the images `f' ∘ v i`
are linearly independent over `L`. -/
theorem LinearIndependent.map_of_ker_le {R k L ι X : Type*} [CommRing R] [CommRing k] [Nontrivial k]
    [CommRing L] [IsDomain L] {f : R →+* k} {f' : R →+* L} (hker : RingHom.ker f' ≤ RingHom.ker f)
    {v : ι → X → R} (hv : LinearIndependent k fun i x ↦ f (v i x)) :
    LinearIndependent L fun i x ↦ f' (v i x) := by
  classical
  rw [linearIndependent_iff_linearIndepOn_finset] at hv ⊢
  intro s
  -- Finitely many independent reductions have a nonzero maximal minor, the image under `f` of a
  -- determinant over `R`; that one is then not killed by `f'` either.
  obtain ⟨e, he⟩ := (hv s).linearIndependent.exists_det_submatrix_ne_zero
    (A := (of fun (i : s) x ↦ v i x).map f)
  rw [← f.map_det_submatrix] at he
  have he' : f' ((of fun (i : s) x ↦ v i x).submatrix id e).det ≠ 0 := fun h ↦ he (hker h)
  rw [f'.map_det_submatrix] at he'
  exact .of_comp (LinearMap.funLeft L L e) (linearIndependent_rows_of_det_ne_zero he')

/-- **Independent elements pair by independent functions, over a domain containing the ring.** Let
`L` be a bilinear pairing of modules over `R`, injective in the first variable, and let `K` be a
domain which is a faithful `R`-algebra. If the elements `v i` are linearly independent over `R`,
then the functions `w ↦ L (v i) w` with values in `K` are linearly independent over `K`. -/
theorem LinearIndependent.algebraMap_pairing {R K κ V W : Type*} [CommRing R] [CommRing K]
    [IsDomain K] [Algebra R K] [FaithfulSMul R K] [AddCommMonoid V] [Module R V] [AddCommMonoid W]
    [Module R W] {L : V →ₗ[R] W →ₗ[R] R} (hL : Function.Injective L) {v : κ → V}
    (hv : LinearIndependent R v) : LinearIndependent K fun i w ↦ algebraMap R K (L (v i) w) := by
  have : Nontrivial R := (algebraMap R K).domain_nontrivial
  have h : LinearIndependent R fun i ↦ ⇑(L (v i)) :=
    hv.map_injOn (LinearMap.ltoFun R W R R ∘ₗ L) (DFunLike.coe_injective.comp hL).injOn
  refine h.map_of_ker_le (f := .id R) (f' := algebraMap R K) ?_
  rw [(RingHom.injective_iff_ker_eq_bot _).mp (FaithfulSMul.algebraMap_injective R K)]
  exact bot_le

/-- **Evaluations at independent elements are independent, over a field containing the ring.** Let
`V` be a module over `R`, and let `K` be a field which is a faithful `R`-algebra. If the elements
`v i` of `V` are linearly independent over `R`, then the evaluations `f ↦ f (v i)` on the space of
`R`-linear maps `V → K` are linearly independent over `K`. -/
theorem LinearIndependent.applyₗ' {R K κ V : Type*} [CommRing R] [Field K] [Algebra R K]
    [FaithfulSMul R K] [AddCommMonoid V] [Module R V] {v : κ → V} (hv : LinearIndependent R v) :
    LinearIndependent K fun i ↦ (LinearMap.applyₗ' K (v i) : (V →ₗ[R] K) →ₗ[K] K) := by
  have := IsDomain.of_faithfulSMul R K
  let _ : Algebra (FractionRing R) K := FractionRing.liftAlgebra R K
  have := FractionRing.isScalarTower_liftAlgebra R K
  have : Module.Flat R K := .trans R (FractionRing R) K
  -- The evaluations come from the vectors `1 ⊗ v i` of `K ⊗[R] V` and its double dual.
  refine .of_comp (LinearMap.liftBaseChangeEquiv K).symm.toLinearMap.dualMap ?_
  convert (Module.Flat.linearIndependent_one_tmul (S := K) hv).map' (Dual.eval K (K ⊗[R] V))
    (eval_ker K _) using 1
  ext i f
  simp
