/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.QuadraticOrthogonal.DetKernel
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Basic
import TauCeti.Algebra.AlgebraicGroup.QuadraticOrthogonal.Reductive
import TauCeti.Algebra.AlgebraicGroup.Reductive.CompleteReducibility
import TauCeti.LinearAlgebra.QuadraticForm.Radical
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.CompactQuotient.SemiInvariant
import TauCeti.Topology.Algebra.GroupAction.Quotient

/-!
# The special orthogonal group of an anisotropic quadratic form has compact adelic quotient

Let `q` be an anisotropic quadratic form in `n` variables over a number field `K`, and let
`G = SO(q)` be the subgroup of the orthogonal group on which the determinant is `1`. Then
`G(K)\G(𝔸_K)` is compact. There is no condition on `n`; for `n = 2` the group is an anisotropic
torus.

The group is reductive and `q` is an invariant polynomial that vanishes at no nonzero vector of
`Kⁿ`, so the results on semi-invariant polynomials apply with the trivial character.

## Main results

* `TauCeti.AdelicPoints.compactSpace_detKernel_quotient_range_diagonal_of_anisotropic`: compactness
  of `G(𝔸_K) / G(K)`.

## References

* A. Borel, *Some finiteness properties of adele groups over number fields*, Publ. Math. IHÉS 16
  (1963), 5–30, Theorem 5.8, p. 22.
-/

public section

open Matrix MvPolynomial NumberField Set TauCeti.PointTopology QuadraticForm
open scoped NumberField.AdeleRing

namespace TauCeti.AdelicPoints

open GeneralLinear GlobalNumberFields QuadraticOrthogonal

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} {q : QuadraticForm K (Fin n → K)}

/-- **The adelic quotient of `SO(q)` is compact for an anisotropic quadratic form `q`** over a
number field `K`: for `G = SO(q)`, the space `G(𝔸_K) / G(K)` of left cosets is compact. -/
theorem compactSpace_detKernel_quotient_range_diagonal_of_anisotropic (hq : q.Anisotropic) :
    CompactSpace (AdelicPoints (𝓞 K) K (detKernelCoordinateHopfAlgebra K n q) ⧸
      (diagonal (𝓞 K) K (detKernelCoordinateHopfAlgebra K n q)).range) := by
  have hred := (reductiveCommHopfAlgProperty_finiteTypeDetKernelCoordinateHopfAlgebra
    (QuadraticMap.nondegenerate_iff_radical_eq_bot.2 hq.radical_eq_bot)).linearlyReductive
  rw [finiteTypeDetKernelCoordinateHopfAlgebra_obj,
    linearlyReductiveCommHopfAlgProperty_iff] at hred
  let e : ClosedImmersion K (detKernelCoordinateHopfAlgebra K n q) :=
    ⟨n, (CommHopfAlgCat.mkQuotient _ (detKernelHopfIdeal K n q)).hom, Ideal.Quotient.mk_surjective⟩
  have hmem (y : AdelicPoints (𝓞 K) K (detKernelCoordinateHopfAlgebra K n q)) :
      e.onPoints 𝔸[K] y ∈ detKernelPointsSubgroup K n q 𝔸[K] := by
    have h := detKernelPointsMulEquiv_coe K n q 𝔸[K] y
    rw [CommHopfAlgCat.coe_quotientPointsHom] at h
    rw [e.onPoints_eq]
    exact h ▸ SetLike.coe_mem _
  -- the polynomial `f` with `f(v) = q(v)`
  let f : MvPolynomial (Fin n) K := baseChangeForm q (MvPolynomial (Fin n) K) X
  have hf (A : Type _) [CommRing A] [Algebra K A] (v : Fin n → A) :
      aeval v f = baseChangeForm q A v := by
    rw [← baseChangeForm_algHom_comp]
    exact congrArg _ (funext fun i ↦ aeval_X v i)
  have hfK (ξ : Fin n → K) : eval ξ f = q ξ := by
    rw [← coe_aeval_eq_eval, RingHom.coe_coe, hf, baseChangeForm_self]
  have hmain := exists_isCompact_subset_range_diagonal_mul_of_aeval (e := e) (S := univ)
    hred fun ξ hξ ↦ ⟨f, 1, ?_, ?_, by simp, fun y η ↦ ?_⟩
  · obtain ⟨C, hC, h⟩ := hmain
    exact QuotientGroup.compactSpace_of_isCompact_subgroup_mul_eq_univ hC (univ_subset_iff.1 h)
  · rw [← eval_zero, hfK, map_zero]
  · rw [hfK]
    exact fun h ↦ hξ (hq ξ h)
  · rw [GroupLike.characterValue_one, Units.val_one, one_mul, hfK, ← baseChangeForm_algebraMap_comp,
      hf]
    exact (mem_pointsSubgroup_iff _).1 ((mem_detKernelPointsSubgroup_iff_det_eq_one _).1
      (hmem y)).1 _

end TauCeti.AdelicPoints
