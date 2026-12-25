/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.Algebra.TemperleyLieb.Quotient.PathAlgebra
public import TauCeti.Algebra.TemperleyLieb.Positivity
public import TauCeti.Algebra.TemperleyLieb.TypeA
import Mathlib.Analysis.Matrix.Order
import TauCeti.Combinatorics.SimpleGraph.EndpointWalk.Harmonic
import TauCeti.LinearAlgebra.Matrix.Trace.Pi
/-! # Positive path traces and Jones quotients

Over `ℂ` with self-adjoint weights `r : V → ℂ`, `pathAlgebraTrace` on `PathAlgebra ℂ G v₀ n` is a
positive tracial functional (and faithful when every `r v ≠ 0`), identifying `htr.traceRadical n`
with the kernel of `pathAlgebraStarRep` for weights satisfying the eigenvector equation up to
depth `n`, and descending under an injective unit-step height to
`htr.Quotient n ≃⋆ₐ[ℂ] PathAlgebra ℂ G v₀ n` (`quotientPathAlgebraEquiv`), yielding multimatrix
decompositions across `δ = 2 cos (π / m)` (`m ≥ 2`) and `δ ≥ 2`, and the existence classification of
positive semidefinite Markov traces across `δ = 0 ∨ δ ∈ jonesLoopParameters`. On a finite graph
whose walk-endpoint tower mixes, `eq_inv_pow_mul_pathAlgebraTrace` shows that `δ⁻ⁿ pathAlgebraTrace`
is the only compatible family of positive normalised tracial forms (Perron–Frobenius uniqueness).

## References

* V. F. R. Jones, *Index for subfactors*, Invent. Math. 72 (1983), 1–25 (positivity of Markov traces
  and the discrete and continuous Jones index spectrum).
* F. M. Goodman, P. de la Harpe, V. F. R. Jones, *Coxeter Graphs and Towers of Algebras*, MSRI
  Publications 14, Springer (1989) (multimatrix path-algebra quotients on `A_(m-1)` and `A_∞`;
  §2.7 for the uniqueness of the Perron–Frobenius trace). -/
public section
noncomputable section
open scoped ComplexOrder
namespace TauCeti.TemperleyLieb
section WalkPositiveTrace
variable {V : Type*} {r : V → ℂ} {G : SimpleGraph V} [DecidableEq V] [G.LocallyFinite] {v₀ : V}
/-- For self-adjoint `r : V → ℂ`, `pathAlgebraTrace` is positive semidefinite on
`PathAlgebra ℂ G v₀ n`. -/
theorem pathAlgebraTrace_star_mul_self_nonneg (hrs : ∀ v, IsSelfAdjoint (r v)) {n : ℕ}
    (X : PathAlgebra ℂ G v₀ n) : 0 ≤ pathAlgebraTrace G v₀ r (star X * X) := by
  rw [pathAlgebraTrace_apply]
  exact Finset.sum_nonneg fun v _ ↦ mul_nonneg ((hrs v.val).div (hrs v₀)).sq_nonneg <| by
    rw [Pi.mul_apply, Pi.star_apply, Matrix.star_eq_conjTranspose]
    exact (Matrix.posSemidef_conjTranspose_mul_self (X v)).trace_nonneg
/-- For nonzero self-adjoint `r : V → ℂ`, `pathAlgebraTrace` is faithful on
`PathAlgebra ℂ G v₀ n`. -/
@[simp] theorem pathAlgebraTrace_star_mul_self_eq_zero_iff (hr : ∀ v, r v ≠ 0)
    (hrs : ∀ v, IsSelfAdjoint (r v)) {n : ℕ} (X : PathAlgebra ℂ G v₀ n) :
    pathAlgebraTrace G v₀ r (star X * X) = 0 ↔ X = 0 := by
  refine ⟨fun h ↦ funext fun v ↦ ?_, fun h ↦ by simp [h]⟩
  rw [pathAlgebraTrace_apply] at h
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦ mul_nonneg
    ((hrs w.val).div (hrs v₀)).sq_nonneg <| by
      simpa [Matrix.star_eq_conjTranspose] using
        (Matrix.posSemidef_conjTranspose_mul_self (X w)).trace_nonneg).1 h v (Finset.mem_univ v)
  simpa [Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose_mul_self_eq_zero_iff,
    pow_ne_zero 2 (div_ne_zero (hr v.val) (hr v₀))] using h0
variable (G v₀) in
/-- `pathAlgebraTrace` bundled as a `StarPositiveFunctional` for self-adjoint weights `r`. -/
def pathAlgebraPositiveTrace (hrs : ∀ v, IsSelfAdjoint (r v)) (n : ℕ) :
    StarPositiveFunctional (PathAlgebra ℂ G v₀ n) :=
  ⟨pathAlgebraTrace G v₀ r, pathAlgebraTrace_star_mul_self_nonneg hrs⟩
@[simp] theorem pathAlgebraPositiveTrace_apply (hrs : ∀ v, IsSelfAdjoint (r v)) {n : ℕ}
    (X : PathAlgebra ℂ G v₀ n) :
    pathAlgebraPositiveTrace G v₀ hrs n X = pathAlgebraTrace G v₀ r X := (rfl)
/-- For nonzero self-adjoint weights `r`, `pathAlgebraPositiveTrace` has trivial null submodule. -/
@[simp] theorem nullSubmodule_pathAlgebraPositiveTrace (hr : ∀ v, r v ≠ 0)
    (hrs : ∀ v, IsSelfAdjoint (r v)) (n : ℕ) :
    (pathAlgebraPositiveTrace G v₀ hrs n).nullSubmodule = ⊥ := by
  ext; simp [StarPositiveFunctional.mem_nullSubmodule_iff_apply_star_mul_self_eq_zero,
    pathAlgebraTrace_star_mul_self_eq_zero_iff hr hrs]
end WalkPositiveTrace
section WalkTracialUnique
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V} [DecidableEq V] [G.LocallyFinite] {v₀ : V} {n : ℕ}
/-- A tracial linear form on `PathAlgebra ℂ G v₀ n` is a combination of the block traces, with
coefficient `c v` its value on any diagonal matrix unit of the block `v`. -/
private theorem exists_eq_sum_mul_trace_blockAt (τ : PathAlgebra ℂ G v₀ n →ₗ[ℂ] ℂ)
    (hcomm : ∀ X Y, τ (X * Y) = τ (Y * X)) :
    ∃ c : V → ℂ, (∀ v (hv : v ∈ G.walkEndpoints v₀ n) (p : G.EndpointWalk v₀ n v),
        τ (PathAlgebra.blockSingle ⟨v, hv⟩ p p 1) = c v) ∧
      ∀ X, τ X = ∑ v ∈ G.walkEndpoints v₀ n, c v * (PathAlgebra.blockAt v X).trace := by
  obtain ⟨c, h1, h2⟩ := τ.exists_apply_eq_sum_mul_trace_of_map_mul_comm hcomm
  refine ⟨fun v ↦ if hv : v ∈ G.walkEndpoints v₀ n then c ⟨v, hv⟩ else 0,
    fun v hv p ↦ by
      rw [PathAlgebra.blockSingle_eq_piSingle, h1]; simp [hv], fun X ↦ ?_⟩
  rw [h2, ← (G.walkEndpoints v₀ n).sum_attach, Finset.univ_eq_attach]
  exact Finset.sum_congr rfl fun v _ ↦ by simp [v.property]
/-- The diagonal matrix unit `blockSingle t p p 1` is a projection, `star P * P = P`. -/
private theorem star_blockSingle_mul_self (t : G.walkEndpoints v₀ n)
    (p : G.EndpointWalk v₀ n t.val) :
    star (PathAlgebra.blockSingle t p p (1 : ℂ)) * PathAlgebra.blockSingle t p p 1 =
      PathAlgebra.blockSingle t p p 1 := by
  rw [PathAlgebra.blockSingle_eq_piSingle, ← Pi.single_star, ← Pi.single_mul,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_single, star_one,
    Matrix.single_mul_single_same, mul_one]
/-- The block traces of a diagonal matrix unit. -/
private theorem trace_blockAt_blockSingle {u : V} (hu : u ∈ G.walkEndpoints v₀ n)
    (p : G.EndpointWalk v₀ n u) (v : V) :
    (PathAlgebra.blockAt v (PathAlgebra.blockSingle ⟨u, hu⟩ p p (1 : ℂ))).trace =
      if v = u then 1 else 0 := by
  by_cases hvu : v = u
  · subst hvu; simp [PathAlgebra.blockAt_of_mem hu]
  by_cases hv : v ∈ G.walkEndpoints v₀ n
  · rw [PathAlgebra.blockAt_of_mem hv, PathAlgebra.blockSingle_apply_of_ne
      (fun h ↦ hvu (congrArg Subtype.val h)), ite_eq_right hvu, Matrix.trace_zero]
  · rw [PathAlgebra.blockAt_of_notMem hv, ite_eq_right hvu, Matrix.trace_zero]
variable [Finite V] {r : V → ℂ} (hr : ∀ v, r v ≠ 0) (hrs : ∀ v, IsSelfAdjoint (r v)) {δ : ℝ}
  (heig : ∀ v, ∑ u ∈ G.neighborFinset v, r u ^ 2 = (δ : ℂ) * r v ^ 2) (K : ℕ)
  (hK : ∀ n, ∀ x ∈ G.walkEndpoints v₀ n, G.walkEndpoints v₀ (n + K) ⊆ G.walkEndpoints x K)
  {φ : ∀ n, PathAlgebra ℂ G v₀ n →ₗ[ℂ] ℂ} (hcomm : ∀ n X Y, φ n (X * Y) = φ n (Y * X))
  (hpos : ∀ n X, 0 ≤ φ n (star X * X))
  (hext : ∀ n X, φ (n + 1) (pathAlgebraExtend G v₀ X) = φ n X) (hone : φ 0 1 = 1)
include hr hrs heig hK hcomm hpos hext hone
/-- **Uniqueness of the normalised trace on the path algebras of a finite graph.** Let `r` be a
nowhere-zero real weight whose square is an eigenvector of the adjacency operator of a finite
graph `G` with eigenvalue `δ`, and suppose that from every `n`-step endpoint of `v₀`, walks with
`K` steps reach every `(n + K)`-step endpoint. Then a family of positive tracial linear forms on
the path algebras `PathAlgebra ℂ G v₀ n`, compatible with `pathAlgebraExtend` and normalised at
level `0`, is the normalised path trace `δ⁻ⁿ pathAlgebraTrace`. -/
theorem eq_inv_pow_mul_pathAlgebraTrace (X : PathAlgebra ℂ G v₀ n) :
    φ n X = ((δ : ℂ) ^ n)⁻¹ * pathAlgebraTrace G v₀ r X := by
  choose c hc1 hc2 using fun n ↦ exists_eq_sum_mul_trace_blockAt (φ n) (hcomm n)
  -- The coefficients are nonnegative reals, since diagonal matrix units are projections.
  have hcpos {n : ℕ} {v : V} (hv : v ∈ G.walkEndpoints v₀ n) : 0 ≤ c n v := by
    obtain ⟨p⟩ := (G.mem_walkEndpoints_iff v₀).1 hv
    rw [← hc1 n v hv p, ← star_blockSingle_mul_self]
    exact hpos n _
  have hcre {n : ℕ} {v : V} (hv : v ∈ G.walkEndpoints v₀ n) : c n v = ((c n v).re : ℂ) :=
    Complex.eq_re_of_ofReal_le (hcpos hv)
  -- They are harmonic on the walk-endpoint tower.
  have hharm (n : ℕ) (u : V) (hu : u ∈ G.walkEndpoints v₀ n) :
      c n u = ∑ v ∈ G.neighborFinset u, c (n + 1) v := by
    obtain ⟨p⟩ := (G.mem_walkEndpoints_iff v₀).1 hu
    rw [← hc1 n u hu p, ← hext, hc2, Finset.sum_congr rfl fun v hv ↦ by
        rw [trace_blockAt_pathAlgebraExtend hv, Finset.mul_sum],
      G.sum_walkEndpoints_succ v₀ n _ fun v u' hu' ↦ by
        rw [PathAlgebra.blockAt_of_notMem hu', Matrix.trace_zero, mul_zero]]
    simp_rw [trace_blockAt_blockSingle hu, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single u (fun u' _ hu' ↦ by simp [hu']) (fun h ↦ (h hu).elim)]
    simp
  -- The squared weights are a positive real eigenvector.
  have hr2 (v : V) : r v ^ 2 = (((r v).re ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_pow, Complex.conj_eq_iff_re.mp (hrs v)]
  have hμ (v : V) : 0 < (r v).re ^ 2 := by
    have : (r v).re ≠ 0 := fun h ↦ hr v (by rw [← Complex.conj_eq_iff_re.mp (hrs v), h,
      Complex.ofReal_zero])
    positivity
  have heigR (v : V) : ∑ u ∈ G.neighborFinset v, (r u).re ^ 2 = δ * (r v).re ^ 2 := by
    have := heig v
    simp_rw [hr2] at this
    exact_mod_cast this
  have hval {n : ℕ} {v : V} (hv : v ∈ G.walkEndpoints v₀ n) :=
    eq_div_mul_pow_of_harmonic (c := fun n v ↦ (c n v).re) hμ heigR (fun n v hv ↦ by
      simpa using (Complex.le_def.1 (hcpos hv)).1)
      (fun n u hu ↦ by rw [hharm n u hu, Complex.re_sum]) (by
        have h := hc2 0 1
        simp only [hone, walkEndpoints_zero, Finset.sum_singleton, _root_.map_one,
          Matrix.trace_one, card_endpointWalk_zero, ite_true, Nat.cast_one, mul_one] at h
        rw [← h, Complex.one_re]) K hK hv
  rw [hc2, pathAlgebraTrace_eq_sum_walkEndpoints, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  rw [hcre hv, hval hv, div_pow, hr2, hr2]
  push_cast
  ring
end WalkTracialUnique
/-- Algebraic positivity of `pathAlgebraExpect`: `pathAlgebraExpect (star Y * Y)` is a finite sum
of squares. -/
theorem exists_sum_star_mul_self_pathAlgebraExpect_star_mul_self {V : Type*} {G : SimpleGraph V}
    [DecidableEq V] [G.LocallyFinite] {v₀ : V} {r : V → ℂ} (hrs : ∀ v, IsSelfAdjoint (r v))
    {δ : ℝ} (hδ₀ : 0 < δ) {n : ℕ} (Y : PathAlgebra ℂ G v₀ (n + 1)) :
    ∃ (m : ℕ) (Z : Fin m → PathAlgebra ℂ G v₀ n),
      pathAlgebraExpect G v₀ r (δ : ℂ) (star Y * Y) = ∑ i : Fin m, star (Z i) * Z i := by
  classical
  let α (u v : V) : ℂ := ((√(δ⁻¹ * ((r v).re / (r u).re) ^ 2) : ℝ) : ℂ)
  have hα (u v : V) : star (α u v) * α u v = (δ : ℂ)⁻¹ * (r v / r u) ^ 2 := by
    rw [IsSelfAdjoint.star_eq (Complex.conj_ofReal _), ← Complex.ofReal_mul,
      Real.mul_self_sqrt (by positivity)]
    push_cast; rw [Complex.conj_eq_iff_re.mp (hrs v), Complex.conj_eq_iff_re.mp (hrs u)]
  let ι := Σ (u : G.walkEndpoints v₀ n) (v : G.neighborFinset u.val),
    G.EndpointWalk v₀ (n + 1) v.val
  let Z₀ (idx : ι) : PathAlgebra ℂ G v₀ n := Pi.single idx.1 <| Matrix.of fun p' q ↦
    if p' = Classical.arbitrary (G.EndpointWalk v₀ n idx.1.val) then
      α idx.1.val idx.2.1.val * PathAlgebra.blockAt idx.2.1.val Y idx.2.2
        (q.snoc ((G.mem_neighborFinset idx.1.val idx.2.1.val).1 idx.2.1.property)) else 0
  refine ⟨Fintype.card ι, fun i ↦ Z₀ ((Fintype.equivFin ι).symm i), ?_⟩
  rw [(Fintype.equivFin ι).symm.sum_comp (g := fun idx ↦ star (Z₀ idx) * Z₀ idx)]
  ext u p q; simp only [pathAlgebraExpect_apply, Finset.sum_apply, Matrix.sum_apply]
  rw [← Finset.univ_sigma_univ, Finset.sum_sigma,
    Finset.sum_eq_single u (fun _ _ hu' ↦ Finset.sum_eq_zero fun _ _ ↦ by
      simp [Z₀, Pi.single_eq_of_ne hu'.symm]) (fun h ↦ (h (Finset.mem_univ _)).elim),
    ← Finset.univ_sigma_univ, Finset.sum_sigma, Finset.mul_sum, Finset.univ_eq_attach]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hv : v.val ∈ G.walkEndpoints v₀ (n + 1) :=
    (G.mem_walkEndpoints_iff v₀).2 ⟨p.snoc ((G.mem_neighborFinset u.val v.val).1 v.property)⟩
  rw [PathAlgebra.blockAt_of_mem hv, Pi.mul_apply, Pi.star_apply, Matrix.star_eq_conjTranspose,
    Matrix.mul_apply, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  simp only [Z₀, Pi.mul_apply, Pi.star_apply, Pi.single_eq_same, Matrix.star_eq_conjTranspose,
    Matrix.mul_apply]
  rw [Finset.sum_eq_single (Classical.arbitrary (G.EndpointWalk v₀ n u.val))
    (fun _ _ hp' ↦ by simp [hp']) (fun h ↦ (h (Finset.mem_univ _)).elim)]
  simp only [Matrix.conjTranspose_apply, Matrix.of_apply, ↓reduceIte, PathAlgebra.blockAt_of_mem hv,
    star_mul]; rw [← mul_assoc, ← hα u.val v.val]; ring
namespace IsMarkovTrace
section GraphModel
variable {V : Type*} (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj] [G.LocallyFinite]
  (v₀ : V) {r : V → ℂ} (hr : ∀ v, r v ≠ 0) (hrs : ∀ v, IsSelfAdjoint (r v))
  {δ : ℂ} [Fact (IsSelfAdjoint δ)] {n : ℕ} (hδ : IsPathEigenvectorUpTo G v₀ r δ n)
  {tr : ∀ n : ℕ, TemperleyLieb ℂ δ n →ₗ[ℂ] ℂ} (htr : IsMarkovTrace ℂ δ tr)
/-- For nonzero self-adjoint complex weights, the trace radical equals the kernel of
`pathAlgebraStarRep` even when the representation is not surjective. -/
theorem traceRadical_eq_ker_pathAlgebraStarRep :
    htr.traceRadical n = RingHom.ker
      (pathAlgebraStarRep G v₀ hr hδ hrs (n := n) : TemperleyLieb ℂ δ n →+* PathAlgebra ℂ G v₀ n) :=
  (tr n).traceRadical_eq_ker_of_nullSubmodule_eq_bot (htr.map_mul_comm n)
    (pathAlgebraPositiveTrace G v₀ hrs n) (nullSubmodule_pathAlgebraPositiveTrace hr hrs n)
    (pathAlgebraStarRep G v₀ hr hδ hrs) fun a ↦ by
      rw [pathAlgebraPositiveTrace_apply, ← StarAlgHom.coe_toAlgHom,
        pathAlgebraStarRep_toAlgHom hr hδ hrs]
      exact (htr.apply_eq_pathAlgebraTrace_pathAlgebraRep G v₀ hr hδ a).symm
/-- `pathAlgebraStarRep` descended to a `⋆`-homomorphism
`htr.Quotient n →⋆ₐ[ℂ] PathAlgebra ℂ G v₀ n`. -/
def quotientToPathAlgebra : htr.Quotient n →⋆ₐ[ℂ] PathAlgebra ℂ G v₀ n :=
  { Ideal.Quotient.liftₐ (htr.traceRadical n) (pathAlgebraRep G v₀ hr hδ) fun a ha ↦ by
      rwa [htr.traceRadical_eq_ker_pathAlgebraStarRep G v₀ hr hrs hδ, RingHom.mem_ker,
        RingHom.coe_coe, ← StarAlgHom.coe_toAlgHom,
        pathAlgebraStarRep_toAlgHom hr hδ hrs] at ha with
    map_star' x := by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x; rw [Ideal.Quotient.star_mk]
      exact pathAlgebraRep_star hr hδ hrs a }
@[simp] theorem quotientToPathAlgebra_mk (x : TemperleyLieb ℂ δ n) :
    htr.quotientToPathAlgebra G v₀ hr hrs hδ (Ideal.Quotient.mk (htr.traceRadical n) x) =
      pathAlgebraRep G v₀ hr hδ x := (rfl)
/-- The descended `⋆`-homomorphism `quotientToPathAlgebra` is injective. -/
theorem quotientToPathAlgebra_injective :
    Function.Injective (htr.quotientToPathAlgebra G v₀ hr hrs hδ) := fun x y hxy ↦ by
  rcases Ideal.Quotient.mk_surjective x, Ideal.Quotient.mk_surjective y with ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
  rwa [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem,
    htr.traceRadical_eq_ker_pathAlgebraStarRep G v₀ hr hrs hδ, RingHom.mem_ker,
    RingHom.coe_coe, map_sub, sub_eq_zero, ← StarAlgHom.coe_toAlgHom,
    pathAlgebraStarRep_toAlgHom hr hδ hrs]
variable {f : V → ℕ} (hf : Function.Injective f) (hf₀ : f v₀ = 0)
  (hadj : ∀ {x y}, G.Adj x y → f x + 1 = f y ∨ f y + 1 = f x)
/-- **Multimatrix decomposition of a positive trace quotient** via an injective unit-step height. -/
def quotientPathAlgebraEquiv : htr.Quotient n ≃⋆ₐ[ℂ] PathAlgebra ℂ G v₀ n :=
  StarAlgEquiv.ofAlgEquiv (htr.quotientPathAlgebraEquivOfSurjective G v₀ hr hδ
      (pathAlgebraRep_surjective hr hf hf₀ hadj hδ)) fun x ↦ by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.star_mk, quotientPathAlgebraEquivOfSurjective_mk,
      quotientPathAlgebraEquivOfSurjective_mk, pathAlgebraRep_star hr hδ hrs]
@[simp] theorem quotientPathAlgebraEquiv_mk (x : TemperleyLieb ℂ δ n) :
    htr.quotientPathAlgebraEquiv G v₀ hr hrs hδ hf hf₀ hadj
        (Ideal.Quotient.mk (htr.traceRadical n) x) = pathAlgebraRep G v₀ hr hδ x :=
  htr.quotientPathAlgebraEquivOfSurjective_mk G v₀ hr hδ
    (pathAlgebraRep_surjective hr hf hf₀ hadj hδ) x
/-- `quotientPathAlgebraEquiv` intertwines `pathAlgebraTrace` with the quotient trace of `tr n`. -/
@[simp] theorem pathAlgebraTrace_quotientPathAlgebraEquiv (x : htr.Quotient n) :
    pathAlgebraTrace G v₀ r (htr.quotientPathAlgebraEquiv G v₀ hr hrs hδ hf hf₀ hadj x) =
      (tr n).quotientTrace (htr.map_mul_comm n) x := by
  obtain ⟨_, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [quotientPathAlgebraEquiv_mk]
  exact (htr.apply_eq_pathAlgebraTrace_pathAlgebraRep G v₀ hr hδ _).symm.trans
    (LinearMap.quotientTrace_mk _ _ _).symm
/-- `quotientPathAlgebraEquiv` intertwines `quotientStrandIncl` with `pathAlgebraExtend`. -/
theorem quotientPathAlgebraEquiv_quotientStrandIncl
    (hδ : IsPathEigenvectorUpTo G v₀ r δ (n + 1)) (x : htr.Quotient n) :
    htr.quotientPathAlgebraEquiv G v₀ hr hrs hδ hf hf₀ hadj (htr.quotientStrandIncl n x) =
      pathAlgebraExtend G v₀
        (htr.quotientPathAlgebraEquiv G v₀ hr hrs (hδ.mono (Nat.le_succ n)) hf hf₀ hadj x) := by
  obtain ⟨_, rfl⟩ := Ideal.Quotient.mk_surjective x; simp
end GraphModel
section
variable {V : Type*} (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj] [G.LocallyFinite]
  (v₀ : V) {r : V → ℂ} (hr : ∀ v, r v ≠ 0) (hrs : ∀ v, IsSelfAdjoint (r v))
  {δ : ℝ} [Fact (IsSelfAdjoint (δ : ℂ))]
  {n : ℕ} (hδ : IsPathEigenvectorUpTo G v₀ r (δ : ℂ) n)
  {f : V → ℕ} (hf : Function.Injective f) (hf₀ : f v₀ = 0)
  (hadj : ∀ {x y}, G.Adj x y → f x + 1 = f y ∨ f y + 1 = f x)
  {tr : ∀ n : ℕ, TemperleyLieb ℂ (δ : ℂ) n →ₗ[ℂ] ℂ} (htr : IsMarkovTrace ℂ (δ : ℂ) tr)
/-- `quotientStarPositiveFunctional` computes as `pathAlgebraTrace ∘ quotientPathAlgebraEquiv`. -/
theorem quotientStarPositiveFunctional_eq_pathAlgebraTrace_quotientPathAlgebraEquiv
    (hδloop : δ ∈ jonesLoopParameters) (x : htr.Quotient n) :
    htr.quotientStarPositiveFunctional hδloop n x =
      pathAlgebraTrace G v₀ r (htr.quotientPathAlgebraEquiv G v₀ hr hrs hδ hf hf₀ hadj x) :=
  (htr.quotientStarPositiveFunctional_apply hδloop n x).trans
    (htr.pathAlgebraTrace_quotientPathAlgebraEquiv G v₀ hr hrs hδ hf hf₀ hadj x).symm
end
end IsMarkovTrace
namespace IsMarkovTrace
section JonesQuotients
open Real SimpleGraph
variable {δ : ℝ} [Fact (IsSelfAdjoint (δ : ℂ))]
  {tr : ∀ n : ℕ, TemperleyLieb ℂ (δ : ℂ) n →ₗ[ℂ] ℂ} (htr : IsMarkovTrace ℂ (δ : ℂ) tr)
/-- **Discrete Jones quotient decomposition** at `δ = 2 cos (π / m)` (`m ≥ 2`) on `A_(m-1)`. -/
def discreteQuotientEquiv {m : ℕ} (hm : 2 ≤ m) (hδ : δ = 2 * cos (π / m)) (n : ℕ) :
    htr.Quotient n ≃⋆ₐ[ℂ] PathAlgebra ℂ (pathGraph (m - 1)) ⟨0, Nat.sub_pos_of_lt (by omega)⟩ n :=
  htr.quotientPathAlgebraEquiv (pathGraph (m - 1)) ⟨0, Nat.sub_pos_of_lt (by omega)⟩
    discretePathWeight_ne_zero (isSelfAdjoint_discretePathWeight m)
    (.of_forall (fun v ↦ by rw [hδ]; exact sum_neighborFinset_discretePathWeight_sq v) n)
    Fin.val_injective rfl (fun h ↦ pathGraph_adj.1 h)
/-- Unfolding equation for `discreteQuotientEquiv` as a `quotientPathAlgebraEquiv`. -/
theorem discreteQuotientEquiv_eq {m : ℕ} (hm : 2 ≤ m) (hδ : δ = 2 * cos (π / m)) (n : ℕ) :
    htr.discreteQuotientEquiv hm hδ n =
      htr.quotientPathAlgebraEquiv (pathGraph (m - 1)) ⟨0, Nat.sub_pos_of_lt (by omega)⟩
        discretePathWeight_ne_zero (isSelfAdjoint_discretePathWeight m)
        (.of_forall (fun v ↦ by rw [hδ]; exact sum_neighborFinset_discretePathWeight_sq v) n)
        Fin.val_injective rfl (fun h ↦ pathGraph_adj.1 h) := (rfl)
/-- Evaluating `discreteQuotientEquiv` on a quotient class computes `pathAlgebraRep` on
`A_(m-1)`. -/
@[simp] theorem discreteQuotientEquiv_mk {m : ℕ} (hm : 2 ≤ m) (hδ : δ = 2 * cos (π / m))
    {n : ℕ} (x : TemperleyLieb ℂ (δ : ℂ) n) :
    htr.discreteQuotientEquiv hm hδ n (Ideal.Quotient.mk (htr.traceRadical n) x) =
      pathAlgebraRep (pathGraph (m - 1)) ⟨0, Nat.sub_pos_of_lt (by omega)⟩
        discretePathWeight_ne_zero
        (.of_forall (fun v ↦ by rw [hδ]; exact sum_neighborFinset_discretePathWeight_sq v) n)
        x := by rw [discreteQuotientEquiv_eq, quotientPathAlgebraEquiv_mk]
/-- **Generic Jones quotient decomposition** for `δ ≥ 2` on `A_∞` (`hasse ℕ`). -/
def genericQuotientEquiv (hδ : 2 ≤ δ) (n : ℕ) :
    htr.Quotient n ≃⋆ₐ[ℂ] PathAlgebra ℂ (hasse ℕ) 0 n :=
  htr.quotientPathAlgebraEquiv (hasse ℕ) 0 (genericPathWeight_ne_zero hδ)
    (isSelfAdjoint_genericPathWeight δ)
    (.of_forall (sum_neighborFinset_genericPathWeight_sq hδ) n)
    Function.injective_id rfl (fun h ↦ hasse_adj_iff_add_one_eq.1 h)
/-- Unfolding equation for `genericQuotientEquiv` as a `quotientPathAlgebraEquiv`. -/
theorem genericQuotientEquiv_eq (hδ : 2 ≤ δ) (n : ℕ) :
    htr.genericQuotientEquiv hδ n =
      htr.quotientPathAlgebraEquiv (hasse ℕ) 0 (genericPathWeight_ne_zero hδ)
        (isSelfAdjoint_genericPathWeight δ)
        (.of_forall (sum_neighborFinset_genericPathWeight_sq hδ) n)
        Function.injective_id rfl (fun h ↦ hasse_adj_iff_add_one_eq.1 h) := (rfl)
/-- Evaluating `genericQuotientEquiv` on a quotient class computes `pathAlgebraRep` on `A_∞`. -/
@[simp] theorem genericQuotientEquiv_mk (hδ : 2 ≤ δ) {n : ℕ} (x : TemperleyLieb ℂ (δ : ℂ) n) :
    htr.genericQuotientEquiv hδ n (Ideal.Quotient.mk (htr.traceRadical n) x) =
      pathAlgebraRep (hasse ℕ) 0 (genericPathWeight_ne_zero hδ)
        (.of_forall (sum_neighborFinset_genericPathWeight_sq hδ) n) x := by
  rw [genericQuotientEquiv_eq, quotientPathAlgebraEquiv_mk]
end JonesQuotients
end IsMarkovTrace
/-- **Existence classification of positive semidefinite Markov traces over `ℂ`**: one exists iff
`δ = 0` (`A_1`) or `δ ∈ jonesLoopParameters` (`A_(m-1)` / `A_∞`). -/
theorem exists_isMarkovTrace_forall_nonneg_iff_eq_zero_or_mem_jonesLoopParameters {δ : ℝ}
    [Fact (IsSelfAdjoint (δ : ℂ))] :
    (∃ tr : ∀ n : ℕ, TemperleyLieb ℂ (δ : ℂ) n →ₗ[ℂ] ℂ, IsMarkovTrace ℂ (δ : ℂ) tr ∧
      ∀ (n : ℕ) (x : TemperleyLieb ℂ (δ : ℂ) n), 0 ≤ tr n (star x * x)) ↔
      δ = 0 ∨ δ ∈ jonesLoopParameters := by
  refine ⟨fun ⟨_, htr, hpos⟩ ↦
    htr.forall_map_star_mul_self_nonneg_iff_eq_zero_or_mem.1 hpos, fun hδ ↦ ?_⟩
  suffices ∃ tr : ∀ n, TemperleyLieb ℂ (δ : ℂ) n →ₗ[ℂ] ℂ, IsMarkovTrace ℂ (δ : ℂ) tr by
    obtain ⟨_, htr⟩ := this
    exact ⟨_, htr, htr.forall_map_star_mul_self_nonneg_iff_eq_zero_or_mem.2 hδ⟩
  have hcase : (∃ m : ℕ, 2 ≤ m ∧ δ = 2 * Real.cos (Real.pi / m)) ∨ 2 ≤ δ :=
    hδ.elim (fun h0 ↦ Or.inl ⟨2, le_rfl, by simp [h0]⟩) fun hJ ↦
      (mem_jonesLoopParameters.1 hJ).imp (fun ⟨m, _, hm⟩ ↦ ⟨m, by omega, hm⟩) id
  rcases hcase with ⟨m, hm, hδm⟩ | h2
  · exact ⟨_, isMarkovTrace_pathAlgebraTrace (δ := (δ : ℂ)) (SimpleGraph.pathGraph (m - 1))
      ⟨0, Nat.sub_pos_of_lt (by omega)⟩ discretePathWeight_ne_zero
      fun v ↦ hδm ▸ sum_neighborFinset_discretePathWeight_sq v⟩
  · exact ⟨_, isMarkovTrace_pathAlgebraTrace (δ := (δ : ℂ)) (SimpleGraph.hasse ℕ) 0
      (genericPathWeight_ne_zero h2) (sum_neighborFinset_genericPathWeight_sq h2)⟩
end TauCeti.TemperleyLieb
