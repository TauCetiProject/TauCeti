/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.BaseChange
public import TauCeti.AlgebraicGeometry.Cohomology.Basic
import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange

/-!
# Cohomology on an abelian variety and extension of the base field

Let `A` be an abelian variety over a field `K`, `K'` an extension of `K` and `M` a quasi-coherent
sheaf on `A`. By flat base change `H^q(A_{K'}, M_{K'}) = H^q(A, M) ⊗ K'`, so one side vanishes
exactly when the other does
(`TauCeti.AlgebraicGeometry.AbelianVariety.subsingleton_cohomology_pullback_baseChangeπ_iff`). This
reduces vanishing statements to an algebraically closed base field.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Proposition III.9.3.
-/

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

variable {K : Type u} [Field K]

/-- The cohomology of a quasi-coherent sheaf on an abelian variety vanishes in a given degree
exactly when that of its pullback along an extension of the base field does. -/
@[simp]
theorem subsingleton_cohomology_pullback_baseChangeπ_iff (A : AbelianVariety K) (K' : Type u)
    [Field K'] [Algebra K K'] (M : A.toScheme.Modules) [M.IsQuasicoherent] (q : ℕ) :
    Subsingleton (Cohomology ((Scheme.Modules.pullback (A.baseChangeπ K')).obj M) q) ↔
      Subsingleton (Cohomology M q) := by
  let _ : A.toScheme.Over (Spec (.of K)) := ⟨A.toOver.hom⟩
  let _ : (A.baseChange K').toScheme.Over (Spec (.of K')) := ⟨(A.baseChange K').toOver.hom⟩
  have : QuasiSeparatedSpace A.toScheme := quasiSeparatedSpace_of_quasiSeparated A.toOver.hom
  exact subsingleton_cohomology_pullback_iff_of_isPullback (R := K) (R' := K')
    (A.isPullback_baseChangeπ K') M q

end TauCeti.AlgebraicGeometry.AbelianVariety
