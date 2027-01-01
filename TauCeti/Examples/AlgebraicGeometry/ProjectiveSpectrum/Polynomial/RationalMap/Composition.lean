/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.RationalMap.Composition.Iterate
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.RationalMap.Cremona
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.RationalMap.Composition.Degree
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.RationalMap.Morphism

/-!
# Examples: degrees of composites of rational maps of projective spaces

* The power map `[x_0 ^ a : ⋯ : x_d ^ a]` of `ℙ^d`, for `a ≥ 1` and `d ≥ 1`, is dominant, defined
  everywhere and of degree `a`, and its `n`-th iterate is defined everywhere and has degree `a ^ n`.
* Following the squaring map of `ℙ²` by the Cremona map `σ` gives a map of degree `4 = 2 * 2`.
* The square of `σ` has degree `1`, not `4`. In particular `σ` is not a morphism, although its
  square is defined everywhere.
* Dominance is needed to compose: the forms of `σ` vanish identically at the constant forms
  `(0, 0, 1)`.
-/

public section

open AlgebraicGeometry AlgebraicGeometry.Proj AlgebraicGeometry.Scheme
open TauCeti (IsJointlyRelPrime)

namespace TauCeti.Examples.RationalMapComposition

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

variable (I k : Type u) [Field k]

/-- The forms `x_i ^ a`. -/
noncomputable def powerForm (a : ℕ) (i : I) : MvPolynomial.homogeneousSubmodule I k a :=
  ⟨MvPolynomial.X i ^ a, by simpa using (MvPolynomial.isHomogeneous_X k i).pow a⟩

theorem coe_powerForm (a : ℕ) (i : I) :
    (powerForm I k a i : MvPolynomial I k) = MvPolynomial.X i ^ a := (rfl)

/-- The power forms have no common factor. -/
theorem isJointlyRelPrime_powerForm [Nontrivial I] (a : ℕ) :
    IsJointlyRelPrime fun i ↦ (powerForm I k a i : MvPolynomial I k) := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne I
  refine TauCeti.isJointlyRelPrime_of_isRelPrime (i := i) (j := j) ?_
  simp only [coe_powerForm]
  exact IsRelPrime.pow (MvPolynomial.prime_X.irreducible.isRelPrime_iff_not_dvd.mpr
    fun h ↦ hij (MvPolynomial.X_dvd_X.mp h))

theorem formsDomain_powerForm {a : ℕ} (ha : 0 < a) : formsDomain (powerForm I k a) = ⊤ := by
  rw [← formsDomain_X, formsDomain_def, formsDomain_def]
  simp only [coe_powerForm, basicOpen_pow _ _ _ ha]

/-- The power map `[x_i ^ a]`. -/
noncomputable def powerMap [Nontrivial I] (a : ℕ) :
    Proj (MvPolynomial.homogeneousSubmodule I k) ⤏ Proj (MvPolynomial.homogeneousSubmodule I k) :=
  rationalMapOfForms (powerForm I k a)
    (dense_formsDomain_of_isJointlyRelPrime (isJointlyRelPrime_powerForm I k a))

instance isOver_powerMap [Nontrivial I] (a : ℕ) : (powerMap I k a).IsOver
    (Proj (MvPolynomial.homogeneousSubmodule I k) ↘ Spec (.of k))
    (Proj (MvPolynomial.homogeneousSubmodule I k) ↘ Spec (.of k)) :=
  isOver_rationalMapOfForms _ _

theorem formsDegree_powerMap [Nontrivial I] (a : ℕ) : (powerMap I k a).formsDegree = a :=
  RationalMap.formsDegree_rationalMapOfForms (isJointlyRelPrime_powerForm I k a)

variable [Finite I] [Nontrivial I]

theorem domain_powerMap {a : ℕ} (ha : 0 < a) : (powerMap I k a).domain = ⊤ :=
  (domain_rationalMapOfForms (isJointlyRelPrime_powerForm I k a)).trans
    (formsDomain_powerForm I k ha)

theorem isDominant_powerMap {a : ℕ} (ha : 0 < a) : (powerMap I k a).IsDominant :=
  (powerMap I k a).isDominant_of_domain_eq_top_of_formsDegree_pos le_rfl (domain_powerMap I k ha)
    (by rwa [formsDegree_powerMap])

/-- The `n`-th iterate of the power map of degree `a ≥ 1` has degree `a ^ n`. -/
example {a : ℕ} (ha : 0 < a) (n : ℕ) :
    have := isDominant_powerMap I k ha
    ((powerMap I k a).iterate n).formsDegree = a ^ n := by
  have := isDominant_powerMap I k ha
  simp only [RationalMap.formsDegree_iterate_of_domain_eq_top _ (domain_powerMap I k ha),
    formsDegree_powerMap]

/-- The iterates of the power map are defined everywhere. -/
example {a : ℕ} (ha : 0 < a) (n : ℕ) :
    have := isDominant_powerMap I k ha
    ((powerMap I k a).iterate n).domain = ⊤ :=
  have := isDominant_powerMap I k ha
  RationalMap.domain_iterate_eq_top (domain_powerMap I k ha) n

section Cremona

variable (K : Type) [Field K]

theorem dense_formsDomain_cremonaForm : Dense (formsDomain (cremonaForm (Fin 3) K) :
    Set (Proj (MvPolynomial.homogeneousSubmodule (Fin 3) K))) :=
  dense_formsDomain_of_isJointlyRelPrime (isJointlyRelPrime_cremonaForm (Fin 3) K)

/-- The Cremona map of the plane. -/
noncomputable abbrev cremona : Proj (MvPolynomial.homogeneousSubmodule (Fin 3) K) ⤏
    Proj (MvPolynomial.homogeneousSubmodule (Fin 3) K) :=
  rationalMapOfForms (cremonaForm (Fin 3) K) (dense_formsDomain_cremonaForm K)

/-- Following the squaring map of the plane by the Cremona map gives a map of degree `4`. -/
example :
    have := isDominant_powerMap (Fin 3) K (a := 2) two_pos
    ((powerMap (Fin 3) K 2).comp (cremona K)).formsDegree = 4 := by
  have := isDominant_powerMap (Fin 3) K (a := 2) two_pos
  simp [RationalMap.formsDegree_comp_of_domain_left_eq_top _ _
    (domain_powerMap (Fin 3) K two_pos), formsDegree_powerMap]

/-- The square of the Cremona map has degree `1`, not `4`. -/
example : ((cremona K).iterate 2).formsDegree = 1 := by
  rw [RationalMap.iterate_succ, RationalMap.iterate_one,
    rationalMapOfForms_cremonaForm_comp_self, RationalMap.formsDegree_id]

/-- The Cremona map of the plane is not defined everywhere. -/
example : (cremona K).domain ≠ ⊤ := fun h ↦ by
  have h2 := RationalMap.formsDegree_iterate_of_domain_eq_top (cremona K) h 2
  rw [RationalMap.iterate_succ, RationalMap.iterate_one,
    rationalMapOfForms_cremonaForm_comp_self, RationalMap.formsDegree_id] at h2
  simp at h2

/-- The square of the Cremona map of the plane is defined everywhere, although the Cremona map is
not. -/
example : ((cremona K).iterate 2).domain = ⊤ := by
  rw [RationalMap.iterate_succ, RationalMap.iterate_one,
    rationalMapOfForms_cremonaForm_comp_self, Scheme.Hom.domain_toRationalMap]

/-- The forms of the Cremona map of the plane vanish identically at the constant forms
`(0, 0, 1)`, so the constant map to the point `[0 : 0 : 1]` cannot be followed by it. -/
example (i : Fin 3) : compForms (J := Fin 3) (a := 0)
    (fun l ↦ if l = 2 then ⟨1, MvPolynomial.isHomogeneous_one _ _⟩ else 0)
    (cremonaForm (Fin 3) K) i = 0 := by
  refine Subtype.ext ?_
  rw [coe_compForms, coe_cremonaForm, map_prod]
  obtain ⟨j, hji, hj⟩ : ∃ j, j ≠ i ∧ j ≠ 2 := by decide +revert
  exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩) (by simp [hj])

end Cremona

end TauCeti.Examples.RationalMapComposition
