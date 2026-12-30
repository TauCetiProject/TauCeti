/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.TotalComplex
public import TauCeti.Algebra.Homology.ComplexShape.Signs

/-!
# Total differentials of integer-graded chain bicomplexes

On a summand in bidegree `(p, q)` the differential in the direct-sum totalization of a chain
bicomplex is the horizontal differential plus `(-1)^p` times the vertical differential.
-/

public section

open CategoryTheory Preadditive

namespace HomologicalComplex₂

local notation "c" => ComplexShape.down ℤ

variable {C : Type*} [Category* C] [Preadditive C] (K : HomologicalComplex₂ C c c) [K.HasTotal c]

/-- On a summand, the total differential is the sum of the outer differential and the inner
differential multiplied by the sign of the outer degree. -/
@[reassoc]
lemma ιTotal_total_d_down_int {p q p' q' i j : ℤ} (hi : p + q = i) (hj : j = i - 1)
    (hp : p' = p - 1) (hq : q' = q - 1) :
    ιTotal K c p q i (by simpa using hi) ≫ (HomologicalComplex₂.total K c).d i j =
      (K.d p p').f q ≫ ιTotal K c p' q j (by simp; omega) +
        p.negOnePow • ((K.X p).d q q' ≫ ιTotal K c p q' j (by simp; omega)) := by
  subst j p' q'
  rw [HomologicalComplex₂.total_d, comp_add, ι_D₁, ι_D₂,
    d₁_eq K c (by simp : (c).Rel p (p - 1)) q _ (by simp; omega),
    d₂_eq K c p (by simp : (c).Rel q (q - 1)) _ (by simp; omega)]
  simp [ComplexShape.ε₁_def, ComplexShape.ε₂_def]

end HomologicalComplex₂
