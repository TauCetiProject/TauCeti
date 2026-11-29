/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Charpoly.SemisimpleConjugacy
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugation
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import TauCeti.GroupTheory.GroupAction.ConjAct

/-!
# Conjugacy of semisimple matrices

`Matrix.mem_orbit_conjAct_iff_charpoly_eq_of_isSemisimple` transports the semisimple
endomorphism classification to square matrices via
`Matrix.mem_orbit_conjAct_iff_exists_linearEquiv_conj`.
`Matrix.map_mem_orbit_conjAct_iff_charpoly_eq_of_isSemisimple` gives the same criterion
after mapping along any ring homomorphism to a nontrivial commutative ring, using
`Matrix.charpoly_map`. The `Matrix.GeneralLinearGroup.isConj_iff_charpoly_eq_of_isSemisimple`
and `Matrix.GeneralLinearGroup.isConj_map_iff_charpoly_eq_of_isSemisimple` results specialize
these criteria to conjugacy in the general linear group.
-/

public section

namespace Matrix

variable {n K : Type*} [Fintype n] [DecidableEq n] [Field K]

/-- Semisimple square matrices over a field lie in the same general linear group conjugation
orbit exactly when their characteristic polynomials agree. -/
theorem mem_orbit_conjAct_iff_charpoly_eq_of_isSemisimple {A B : Matrix n n K}
    (hA : Module.End.IsSemisimple A.toLin') (hB : Module.End.IsSemisimple B.toLin') :
    B ∈ MulAction.orbit (ConjAct (GL n K)) A ↔ A.charpoly = B.charpoly := by
  refine ⟨charpoly_eq_of_mem_orbit_conjAct, fun hpoly ↦
    mem_orbit_conjAct_iff_exists_linearEquiv_conj.mpr
      (hA.exists_linearEquiv_conj_eq_of_charpoly_eq hB ?_)⟩
  simpa only [charpoly_toLin'] using hpoly

/-- After mapping to a nontrivial commutative algebra, two semisimple square matrices lie in the
same conjugation orbit exactly when their characteristic polynomials over the base field agree. -/
theorem map_mem_orbit_conjAct_iff_charpoly_eq_of_isSemisimple {A B : Matrix n n K}
    {S : Type*} [CommRing S] [Nontrivial S] (i : K →+* S)
    (hA : Module.End.IsSemisimple A.toLin') (hB : Module.End.IsSemisimple B.toLin') :
    B.map i ∈ MulAction.orbit (ConjAct (GL n S)) (A.map i) ↔ A.charpoly = B.charpoly := by
  constructor
  · intro h
    apply Polynomial.map_injective i i.injective
    simpa only [charpoly_map] using charpoly_eq_of_mem_orbit_conjAct h
  · intro h
    obtain ⟨c, hc⟩ := MulAction.mem_orbit_iff.mp
      ((mem_orbit_conjAct_iff_charpoly_eq_of_isSemisimple hA hB).mpr h)
    refine MulAction.mem_orbit_iff.mpr ⟨ConjAct.toConjAct
      (GeneralLinearGroup.map i (ConjAct.ofConjAct c)), ?_⟩
    simpa only [ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct, ← map_inv,
      GeneralLinearGroup.val_map_apply, Matrix.map_mul] using congrArg (fun M ↦ M.map i) hc

namespace GeneralLinearGroup

/-- Semisimple elements of `GLₙ(K)` are conjugate over `K` exactly when their characteristic
polynomials agree. Semisimplicity is taken in the sense of `Module.End.IsSemisimple`, so no
splitting or separability of the characteristic polynomial is required. -/
theorem isConj_iff_charpoly_eq_of_isSemisimple {g h : GL n K}
    (hg : Module.End.IsSemisimple (g : Matrix n n K).toLin')
    (hh : Module.End.IsSemisimple (h : Matrix n n K).toLin') :
    IsConj g h ↔ (g : Matrix n n K).charpoly = (h : Matrix n n K).charpoly :=
  (Units.isConj_iff_mem_orbit_conjAct _ _).trans
    (mem_orbit_conjAct_iff_charpoly_eq_of_isSemisimple hg hh)

/-- After mapping to a nontrivial commutative `K`-algebra, two semisimple elements of `GLₙ(K)`
are conjugate exactly when their characteristic polynomials over `K` agree. -/
theorem isConj_map_iff_charpoly_eq_of_isSemisimple {g h : GL n K}
    {S : Type*} [CommRing S] [Nontrivial S] (i : K →+* S)
    (hg : Module.End.IsSemisimple (g : Matrix n n K).toLin')
    (hh : Module.End.IsSemisimple (h : Matrix n n K).toLin') :
    IsConj (map i g) (map i h) ↔ (g : Matrix n n K).charpoly = (h : Matrix n n K).charpoly := by
  rw [Units.isConj_iff_mem_orbit_conjAct, val_map_apply, val_map_apply]
  exact map_mem_orbit_conjAct_iff_charpoly_eq_of_isSemisimple i hg hh

end GeneralLinearGroup

end Matrix
