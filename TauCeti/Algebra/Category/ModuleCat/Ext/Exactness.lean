/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Ext.Basic
public import Mathlib.RingTheory.Finiteness.Defs
public import TauCeti.Algebra.Homology.CochainComplex.ExtExactness
import TauCeti.Algebra.Category.ModuleCat.Ext.Basic

/-!
# Testing exactness of finite projective cochains using regular coefficients

Vanishing of `Ext^j(M, R)` implies vanishing of `Ext^j(M, P)` for every finitely generated
projective `P` (`TauCeti.subsingleton_ext_of_subsingleton_ext_generator`). Hence a nonnegative
cochain complex of finitely generated projectives is exact through degree `n` if `Ext^j(H^i, R)`
vanishes whenever `j ≤ i ≤ n`.
In the dominant-dimension argument the complex is the regular dual of a projective resolution,
and the modules `H^i` are the regular-coefficient Ext groups on the opposite side.

## References

* M. Hoshino, *On dominant dimension of Noetherian rings*, Osaka J. Math. 26 (1989), 275–280,
  Lemma 2.1 and the final induction on p. 277.
-/

public section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

universe u

namespace CochainComplex

/-- A nonnegative cochain complex of left modules with finitely generated projective terms
through degree `n` is exact through degree `n` if `Ext^j(H^i, R)` vanishes whenever
`j ≤ i ≤ n`. The condition at `j = 0` means that `H^i` has zero regular dual. -/
theorem exactAt_of_subsingleton_ext_homology_regular {R : Type u} [Ring R]
    (K : CochainComplex (ModuleCat.{u} R) ℕ) {n : ℕ}
    (hfinite : ∀ i ≤ n, Module.Finite R (K.X i)) (hproj : ∀ i ≤ n, Projective (K.X i))
    (h : ∀ i ≤ n, ∀ j ≤ i, Subsingleton (Ext (K.homology i) (ModuleCat.of R R) j)) :
    ∀ i ≤ n, K.ExactAt i := by
  apply K.exactAt_of_subsingleton_ext_homology
  intro i hi j hj
  have := hfinite j (hj.trans hi)
  have := hproj j (hj.trans hi)
  exact TauCeti.subsingleton_ext_of_subsingleton_ext_generator (h i hi (i - j) (Nat.sub_le ..))

end CochainComplex
