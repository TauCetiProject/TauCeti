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
import TauCeti.LinearAlgebra.QuadraticForm.ExtendScalars
import TauCeti.LinearAlgebra.QuadraticForm.Radical
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.CompactQuotient.SemiInvariant

/-!
# The special orthogonal group of an anisotropic quadratic form has compact adelic quotient

Let `q` be an anisotropic quadratic form in `n` variables over a number field `K`, and let
`G = SO(q)` be the subgroup of the orthogonal group on which the determinant is `1`. Then
`G(K)\G(𝔸_K)` is compact. There is no condition on `n`; for `n = 2` the group is an anisotropic
torus.

The group is reductive and `q` is an invariant polynomial that vanishes at no nonzero vector of
`Kⁿ`, so `TauCeti.AdelicPoints.compactSpace_quotient_range_diagonal_of_aeval` applies.

## Main results

* `TauCeti.AdelicPoints.compactSpace_detKernel_quotient_range_diagonal_of_anisotropic`: compactness
  of `G(𝔸_K) / G(K)`.

## References

* A. Borel, *Some finiteness properties of adele groups over number fields*, Publ. Math. IHÉS 16
  (1963), 5–30, Theorem 5.8, p. 22.
-/

public section

open Matrix NumberField QuadraticForm TauCeti.PointTopology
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
    ⟨n, (CommHopfAlgCat.mkQuotient _ (detKernelHopfIdeal K n q)).hom,
      CommHopfAlgCat.mkQuotient_surjective _ _⟩
  have hmem (y : AdelicPoints (𝓞 K) K (detKernelCoordinateHopfAlgebra K n q)) :
      e.onPoints 𝔸[K] y ∈ detKernelPointsSubgroup K n q 𝔸[K] := by
    have h := detKernelPointsMulEquiv_coe K n q 𝔸[K] y
    rw [CommHopfAlgCat.coe_quotientPointsHom] at h
    rw [e.onPoints_eq]
    exact h ▸ SetLike.coe_mem _
  -- the coordinate polynomial of `q` is invariant
  refine compactSpace_quotient_range_diagonal_of_aeval (e := e) hred fun ξ hξ ↦
    ⟨q.toMvPolynomial, q.constantCoeff_toMvPolynomial, ?_, fun y η ↦ ?_⟩
  · rw [QuadraticMap.eval_toMvPolynomial]
    exact fun h ↦ hξ (hq ξ h)
  · rw [← extendScalars_apply_eq_aeval,
      ← (eq_extendScalars_iff 𝔸[K]).2 (baseChangeForm_algebraMap_comp q 𝔸[K]),
      QuadraticMap.eval_toMvPolynomial, ← baseChangeForm_algebraMap_comp]
    exact (mem_pointsSubgroup_iff _).1 ((mem_detKernelPointsSubgroup_iff_det_eq_one _).1
      (hmem y)).1 _

end TauCeti.AdelicPoints
