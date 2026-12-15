/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Ideles.Basic

/-!
# Determinants of rational matrices as ideles

For a Dedekind domain `R` with fraction field `K` and `a ∈ GL_n(K)`, the idele whose infinite
component is the determinant of the image of `a` in `GL_n(K_∞)` and whose finite component is the
determinant of its image in `GL_n(𝔸_{K,f})` is the principal idele of `det a`.

## Main results

* `NumberField.IdeleGroup.ofInfiniteIdele_det_map_mul_ofFiniteIdele_det_map`.
* `NumberField.IdeleClassGroup.coe_ofInfiniteIdele_det_map_mul_coe_ofFiniteIdele_det_map`: its
  idele class is trivial.

## References

Ported from the determinant computation behind `New.pairWeil_of_mem_Gamma` in
`src/Lib/Weil/DualPair/WeilAction.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean).
-/

public section

open IsDedekindDomain Matrix

namespace NumberField.IdeleGroup

variable (R : Type*) [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K] {n : Type*} [Fintype n] [DecidableEq n]

/-- For `a ∈ GL_n(K)`, the idele with infinite component `det a` and finite component `det a` is
the principal idele of `det a`. -/
theorem ofInfiniteIdele_det_map_mul_ofFiniteIdele_det_map (a : GL n K) :
    ofInfiniteIdele R K
        (GeneralLinearGroup.det (GeneralLinearGroup.map (algebraMap K (InfiniteAdeleRing K)) a)) *
      ofFiniteIdele R K
        (GeneralLinearGroup.det (GeneralLinearGroup.map (algebraMap K (FiniteAdeleRing R K)) a)) =
      unitEmbedding R K (GeneralLinearGroup.det a) := by
  refine Units.ext (Prod.ext ?_ ?_) <;> simp [GeneralLinearGroup.map_det]

end NumberField.IdeleGroup

namespace NumberField.IdeleClassGroup

variable (R : Type*) [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K] {n : Type*} [Fintype n] [DecidableEq n]

/-- For `a ∈ GL_n(K)`, the idele class of the idele with infinite component `det a` and finite
component `det a` is trivial, so every character of the idele class group is `1` there. -/
theorem coe_ofInfiniteIdele_det_map_mul_coe_ofFiniteIdele_det_map (a : GL n K) :
    (IdeleGroup.ofInfiniteIdele R K
        (GeneralLinearGroup.det (GeneralLinearGroup.map (algebraMap K (InfiniteAdeleRing K)) a)) :
        IdeleClassGroup R K) *
      (IdeleGroup.ofFiniteIdele R K
        (GeneralLinearGroup.det (GeneralLinearGroup.map (algebraMap K (FiniteAdeleRing R K)) a)) :
        IdeleClassGroup R K) = 1 := by
  rw [← QuotientGroup.mk_mul, IdeleGroup.ofInfiniteIdele_det_map_mul_ofFiniteIdele_det_map,
    QuotientGroup.eq_one_iff]
  exact MonoidHom.mem_range.2 ⟨_, rfl⟩

end NumberField.IdeleClassGroup
