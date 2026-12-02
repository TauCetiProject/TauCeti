/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGNerve.InitialVertex
public import TauCeti.AlgebraicTopology.DGNerve.TerminalVertex
public import TauCeti.AlgebraicTopology.Quasicategory.ZeroVertex
public import TauCeti.Algebra.Homology.Homotopy
public import TauCeti.Algebra.Homology.LinearHomComplex.Homotopy
public import TauCeti.Algebra.Homology.LinearHomComplex.Zero
public import TauCeti.CategoryTheory.DG.CochainComplex.Basic

/-!
# Zero complexes are zero objects of the dg nerve

A zero cochain complex is both an initial and a terminal vertex of the dg nerve of
complexes in a linear preadditive category. This is a statement about the enhancement,
not just its homotopy category: all simplex boundaries with that vertex as first or last
vertex admit fillers. It supplies the zero objects needed for stability of the enhancement.

The Hom complexes with a zero argument vanish in every degree, so the initial and terminal
criteria apply directly. No abelian or boundedness hypothesis is needed. Consequently a zero
complex is a zero vertex, and the dg nerve of complexes has a zero vertex (is pointed) whenever
the underlying category has a zero object. More generally, a contractible complex is a zero vertex,
because its Hom complexes are contractible.

## References

* J. Lurie, *Higher Algebra*, Definition 1.1.1.9 and §1.3.2.
-/

public section

open CategoryTheory Limits CochainComplex

namespace TauCeti.dgNerve

universe v u

variable (R : Type v) [CommRing R] {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]

/-- A zero cochain complex is an initial vertex of the dg nerve of complexes. -/
theorem isInitialVertex_cochainComplex_of_isZero {K : CochainComplex C ℤ} (hK : IsZero K) :
    (dgNerve R (CochainComplex C ℤ)).IsInitialVertex
      ((dgNerveEquiv R (CochainComplex C ℤ)).symm K) :=
  isInitialVertex_of_isZero fun _ ↦
    isZero_linearHomComplex_of_isZero_left R hK

/-- A zero cochain complex is a terminal vertex of the dg nerve of complexes. -/
theorem isTerminalVertex_cochainComplex_of_isZero {K : CochainComplex C ℤ} (hK : IsZero K) :
    (dgNerve R (CochainComplex C ℤ)).IsTerminalVertex
      ((dgNerveEquiv R (CochainComplex C ℤ)).symm K) :=
  isTerminalVertex_of_isZero fun _ ↦
    isZero_linearHomComplex_of_isZero_right R hK

/-- A zero cochain complex is a zero vertex of the dg nerve of complexes. -/
theorem isZeroVertex_cochainComplex_of_isZero {K : CochainComplex C ℤ} (hK : IsZero K) :
    (dgNerve R (CochainComplex C ℤ)).IsZeroVertex
      ((dgNerveEquiv R (CochainComplex C ℤ)).symm K) :=
  (SSet.isZeroVertex_iff _).2
    ⟨isInitialVertex_cochainComplex_of_isZero R hK, isTerminalVertex_cochainComplex_of_isZero R hK⟩

/-- A contractible cochain complex is a zero vertex of the dg nerve of complexes. -/
theorem isZeroVertex_cochainComplex_of_homotopy_id_zero {K : CochainComplex C ℤ}
    (h : Homotopy (𝟙 K) 0) :
    (dgNerve R (CochainComplex C ℤ)).IsZeroVertex
      ((dgNerveEquiv R (CochainComplex C ℤ)).symm K) := by
  -- The Hom complexes into and out of `K` are contractible, hence exact.
  refine (SSet.isZeroVertex_iff _).2
    ⟨isInitialVertex_of_exactAt fun L d _ ↦ Homotopy.acyclic (K := linearHomComplex R K L) ?_ d,
      (isTerminalVertex_iff K).2 fun L d _ ↦
        Homotopy.acyclic (K := linearHomComplex R L K) ?_ d⟩
  · exact (Homotopy.ofEq (linearHomComplexPrecomp_id R K L).symm).trans
      ((linearHomComplexPrecompHomotopy R h L).trans (Homotopy.ofEq (by
        ext n (z : ModuleCat.of R (HomComplex.Cochain K L n))
        rw [linearHomComplexPrecomp_f_apply]
        simp)))
  · exact (Homotopy.ofEq (linearHomComplexPostcomp_id R L K).symm).trans
      ((linearHomComplexPostcompHomotopy R L h).trans (Homotopy.ofEq (by
        ext n (z : ModuleCat.of R (HomComplex.Cochain L K n))
        rw [linearHomComplexPostcomp_f_apply]
        simp)))

/-- The dg nerve of complexes in a linear category with a zero object has a zero vertex: it is
pointed. -/
theorem hasZeroVertex_cochainComplex [HasZeroObject C] :
    (dgNerve R (CochainComplex C ℤ)).HasZeroVertex :=
  let ⟨_, hK⟩ := HasZeroObject.zero (C := CochainComplex C ℤ)
  SSet.hasZeroVertex_iff.2 ⟨_, isZeroVertex_cochainComplex_of_isZero R hK⟩

end TauCeti.dgNerve
