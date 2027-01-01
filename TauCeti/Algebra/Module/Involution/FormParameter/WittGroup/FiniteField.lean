/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.Algebra.CharP.Two
public import TauCeti.Algebra.Module.Involution.FormParameter.WittGroup.Quadratic
public import TauCeti.LinearAlgebra.QuadraticForm.Arf.Basic
import Mathlib.RingTheory.Trace.Basic
import TauCeti.LinearAlgebra.QuadraticForm.Arf.FiniteField

/-!
# The quadratic Witt group of a finite field of characteristic two

Let `k` be a finite field of characteristic two. The Witt group of quadratic forms over `k` is the
quotient of the monoid of isometry classes of quadratic forms with nondegenerate polar form by the
metabolic forms, which vanish on a subspace equal to its own orthogonal. The Arf invariant, composed
with the absolute trace `k → 𝔽₂`, is an isomorphism from this group to `ℤ/2`: it is additive, and it
vanishes exactly on the metabolic forms. The nonzero class is that of the plane
`a x² + x y + b y²` for every `a`, `b` with `Tr (a b) = 1`; over `𝔽₂` this is the anisotropic plane
`x² + x y + y²`.

## Main definitions

In the namespace `TauCeti.ModuleWithInvolution.FormParameter.WittGroup`:

* `traceArfEquiv k`: the isomorphism from the quadratic Witt group of a finite field `k` of
  characteristic two to `ZMod 2`.
* `arfEquiv`: the isomorphism for `k = ZMod 2`, given by the Arf invariant.

## Main results

* `isMetabolic_iff_traceArf_eq_zero`: a quadratic form is metabolic if and only if its Arf invariant
  vanishes.
* `traceArfEquiv_symm_one`, `arfEquiv_symm_one`: the generators.

## References

* C. Arf, *Untersuchungen über quadratische Formen in Körpern der Charakteristik 2 (Teil I)*, J.
  Reine Angew. Math. **183** (1941), 148--167.
* B. Calmès, E. Dotto, Y. Harpaz, F. Hebestreit, M. Land, K. Moi, D. Nardin, T. Nikolaus and
  W. Steimle, *Hermitian K-theory for stable ∞-categories III: Grothendieck–Witt groups of
  rings*, arXiv:2009.07225v4, Remark 1.2.4 and the proof of Corollary 2.3.10.
-/

public section

noncomputable section

universe u

attribute [local instance] TauCeti.charP_two_of_algebra_zmod_two

namespace TauCeti.ModuleWithInvolution.FormParameter

namespace NonsingularHermitianForm

variable {k : Type u} [Field k]

/-- The nonsingular hermitian form of a quadratic form with nondegenerate polar form on a
finite-dimensional vector space. -/
-- The body is exposed because the type of `form` depends on `carrier`.
@[expose, implicit_reducible] def ofQuadraticForm {V : Type u} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (q : QuadraticForm k V) (hq : q.polarBilin.Nondegenerate) :
    (quadratic (trivial k k)).NonsingularHermitianForm :=
  ofQuadraticMap q <| by
    have h : q.polarBilin = (LinearMap.BilinForm.toDual _ hq).toLinearMap := by
      ext; simp [LinearMap.BilinForm.toDual_def]
    rw [h]
    exact LinearEquiv.bijective _

/-- The quadratic map of the form of a quadratic form `q` is isometric to `q`. -/
theorem equivalent_toQuadraticMap_ofQuadraticForm {V : Type u} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (q : QuadraticForm k V) (hq : q.polarBilin.Nondegenerate) :
    (ofQuadraticForm q hq).toQuadraticMap.Equivalent q :=
  equivalent_toQuadraticMap_ofQuadraticMap q _

variable [Finite k] [Algebra (ZMod 2) k]

/-- Over a finite field of characteristic two, a nonsingular quadratic form is **metabolic** if and
only if its Arf invariant vanishes. -/
theorem isMetabolic_iff_traceArf_eq_zero
    {X : (quadratic (trivial k k)).NonsingularHermitianForm} :
    X.IsMetabolic ↔ X.toQuadraticMap.traceArf = 0 := by
  rw [X.toQuadraticMap.traceArf_eq_zero_iff_exists_isTotallyIsotropic_orthogonal_eq
    X.nondegenerate_polarBilin_toQuadraticMap, isMetabolic_iff_exists_isTotallyIsotropic]
  refine exists_congr fun L ↦ (and_iff_right (exists_isCompl L)).trans <| and_congr_right fun _ ↦ ?_
  rw [SetLike.ext_iff]
  refine forall_congr' fun v ↦ iff_comm.trans ?_
  simp [LinearMap.BilinForm.mem_orthogonal_iff, QuadraticMap.polar_comm _ v]

end NonsingularHermitianForm

open NonsingularHermitianForm

namespace WittGroup

section FiniteField

variable (k : Type u) [Field k] [Finite k] [Algebra (ZMod 2) k]

/-- **The quadratic Witt group of a finite field `k` of characteristic two** is `ℤ/2`, by the Arf
invariant composed with the absolute trace. -/
def traceArfEquiv : (quadratic (trivial k k)).WittGroup ≃+ ZMod 2 :=
  AddEquiv.ofBijective
    (lift (fun X ↦ X.toQuadraticMap.traceArf)
      (fun X Y ↦ by
        rw [toQuadraticMap_orthogonalSum]
        exact QuadraticMap.traceArf_prod X.nondegenerate_polarBilin_toQuadraticMap
          Y.nondegenerate_polarBilin_toQuadraticMap)
      fun _ ↦ isMetabolic_iff_traceArf_eq_zero.1) <| by
    refine ⟨(injective_iff_map_eq_zero _).2 <| mk_surjective.forall.2 fun X hX ↦
      mk_eq_zero_of_isMetabolic <| isMetabolic_iff_traceArf_eq_zero.2 <| by rwa [lift_mk] at hX,
      fun x ↦ ?_⟩
    obtain ⟨a, rfl⟩ := Algebra.trace_surjective (ZMod 2) k x
    exact ⟨mk (ofQuadraticForm (binaryQuadraticForm k 1 a)
      (nondegenerate_polarBilin_binaryQuadraticForm 1 a)), by
        rw [lift_mk, (equivalent_toQuadraticMap_ofQuadraticForm _ _).traceArf_eq]
        simp⟩

/-- The isomorphism takes the class of a quadratic form to its Arf invariant. -/
@[simp]
theorem traceArfEquiv_mk (X : (quadratic (trivial k k)).NonsingularHermitianForm) :
    traceArfEquiv k (mk X) = X.toQuadraticMap.traceArf :=
  lift_mk ..

variable {k} in
/-- The isomorphism takes the class of the form of a quadratic form `q` to the Arf invariant of
`q`. -/
theorem traceArfEquiv_mk_ofQuadraticForm {V : Type u} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (q : QuadraticForm k V) (hq : q.polarBilin.Nondegenerate) :
    traceArfEquiv k (mk (ofQuadraticForm q hq)) = q.traceArf := by
  rw [traceArfEquiv_mk, (equivalent_toQuadraticMap_ofQuadraticForm q hq).traceArf_eq]

variable {k} in
/-- The nonzero class is that of the plane `a x² + x y + b y²`, for every `a` and `b` with
`Tr (a b) = 1`. -/
theorem traceArfEquiv_symm_one {a b : k} (h : Algebra.trace (ZMod 2) k (a * b) = 1) :
    (traceArfEquiv k).symm 1 = mk (ofQuadraticForm (binaryQuadraticForm k a b)
      (nondegenerate_polarBilin_binaryQuadraticForm a b)) := by
  rw [AddEquiv.symm_apply_eq, traceArfEquiv_mk_ofQuadraticForm, traceArf_binaryQuadraticForm, h]

end FiniteField

/-- **The quadratic Witt group of `𝔽₂`** is `ℤ/2`, by the Arf invariant. -/
def arfEquiv : (quadratic (trivial (ZMod 2) (ZMod 2))).WittGroup ≃+ ZMod 2 :=
  traceArfEquiv (ZMod 2)

/-- The isomorphism takes the class of a quadratic form over `𝔽₂` to its Arf invariant. -/
@[simp]
theorem arfEquiv_mk (X : (quadratic (trivial (ZMod 2) (ZMod 2))).NonsingularHermitianForm) :
    arfEquiv (mk X) = X.toQuadraticMap.arf :=
  (traceArfEquiv_mk _ X).trans X.toQuadraticMap.traceArf_eq_arf

/-- The nonzero class of the quadratic Witt group of `𝔽₂` is that of the anisotropic plane
`x² + x y + y²`. -/
theorem arfEquiv_symm_one :
    arfEquiv.symm 1 = mk (ofQuadraticForm (binaryQuadraticForm (ZMod 2) 1 1)
      (nondegenerate_polarBilin_binaryQuadraticForm 1 1)) :=
  traceArfEquiv_symm_one (by simp)

end WittGroup

end TauCeti.ModuleWithInvolution.FormParameter
