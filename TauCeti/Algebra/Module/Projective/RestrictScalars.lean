/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective

/-!
# Splitting scalar multiplication on projective modules

If multiplication by an element of a ring extension splits over the smaller ring on the
extension itself, it also splits on every projective module over the extension. In particular,
a central monic polynomial acts by a split injection over the coefficient ring on every projective
polynomial module. This is the splitting input for descending projectivity from a polynomial
ring in the presence of a monic annihilator.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, proof of Lemma 4.18.
-/

public section

namespace Module.Projective

variable {R S P : Type*} [Semiring R] [Semiring S] [Module R S] [IsScalarTower R S S]
  [AddCommMonoid P] [Module S P] [Module R P] [IsScalarTower R S P]

/-- A scalar whose multiplication on `S` admits an `R`-linear left inverse also has an
`R`-linear left inverse on every projective `S`-module. Neither ring need be commutative. -/
theorem exists_leftInverse_smul [Projective S P] (s : S) (l : S →ₗ[R] S)
    (hl : ∀ a : S, l (s * a) = a) :
    ∃ r : P →ₗ[R] P, ∀ x : P, r (s • x) = x := by
  obtain ⟨i, hi⟩ := (Module.projective_def' (R := S) (P := P)).mp inferInstance
  let π := Finsupp.linearCombination S (id : P → P)
  let L : (P →₀ S) →ₗ[R] P →₀ S := Finsupp.mapRange.linearMap l
  refine ⟨(π.restrictScalars R).comp (L.comp (i.restrictScalars R)), fun x => ?_⟩
  have hL (v : P →₀ S) : L (s • v) = v := by
    ext a
    exact hl (v a)
  simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, map_smul, hL]
  exact LinearMap.congr_fun hi x

end Module.Projective
