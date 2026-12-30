/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.Algebra.MonoidAlgebra.Defs
public import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.Convolution

/-!
# The Hecke algebra of a discrete group

For counting volume, the Hecke algebra is the group algebra. Compact support becomes
finite support, and the convolution formula has the same order of factors as
`MonoidAlgebra.coeff_mul_apply_left`. Thus a point mass at `g` corresponds to the
basis element indexed by `g`, even for infinite noncommutative groups.
-/

public section

open TopologicalSpace LocallyConstant

namespace TauCeti.HeckeAlgebra

variable {A G : Type*} [CommSemiring A] [Group G] [TopologicalSpace G] [DiscreteTopology G]
  (μ : HaarMeasureWithValues A G)

/-- With counting volume, taking the values of a Hecke function as coefficients gives
an algebra isomorphism to the group algebra. -/
noncomputable def monoidAlgebraEquiv
    (hμ : μ ⟨⟨{1}, isCompact_singleton⟩, isOpen_discrete _⟩ = 1) :
    HeckeAlgebra μ ≃ₐ[A] MonoidAlgebra A G where
  toFun f := MonoidAlgebra.ofCoeff <| Finsupp.ofSupportFinite f.toCompactlySupported.val
    (hasCompactSupport_iff_isCompact_support.mp
      (mem_compactlySupported.mp f.toCompactlySupported.property)).finite_of_discrete
  invFun a := ofCompactlySupported ⟨⟨a.coeff, IsLocallyConstant.of_discrete _⟩,
    mem_compactlySupported.mpr (hasCompactSupport_iff_isCompact_support.mpr
      a.coeff.hasFiniteSupport.isCompact)⟩
  left_inv f := by ext; simp [Finsupp.ofSupportFinite_coe]
  right_inv a := by ext; simp [Finsupp.ofSupportFinite_coe]
  map_add' f g := by ext; simp [Finsupp.ofSupportFinite_coe]
  map_smul' c f := by ext; simp [Finsupp.ofSupportFinite_coe]
  map_mul' f g := by
    ext x
    rw [MonoidAlgebra.coeff_mul_apply_left, Finsupp.sum]
    simp only [Finsupp.ofSupportFinite_coe, toCompactlySupported_mul,
      HaarMeasureWithValues.convolution_apply]
    set a := Finsupp.ofSupportFinite f.toCompactlySupported.val _ with ha
    rw [μ.integral_eq_smul_sum_of_support_subset _ (s := a.support) ?_, hμ, one_smul]
    · simp
    rw [ha]
    intro y hy
    rw [Function.mem_support, compactlySupported.sliceRight_apply,
      HaarMeasureWithValues.convolutionKernel_apply] at hy
    simp only [Finset.mem_coe, Finsupp.mem_support_iff, Finsupp.ofSupportFinite_coe]
    exact left_ne_zero_of_mul hy

variable (hμ : μ ⟨⟨{1}, isCompact_singleton⟩, isOpen_discrete _⟩ = 1)

@[simp]
theorem coeff_monoidAlgebraEquiv (f : HeckeAlgebra μ) (x : G) :
    (monoidAlgebraEquiv μ hμ f).coeff x = f.toCompactlySupported.val x := by
  simp [monoidAlgebraEquiv, Finsupp.ofSupportFinite_coe]

@[simp]
theorem monoidAlgebraEquiv_symm_apply (a : MonoidAlgebra A G) (x : G) :
    ((monoidAlgebraEquiv μ hμ).symm a).toCompactlySupported.val x = a.coeff x := by
  rw [← coeff_monoidAlgebraEquiv μ hμ, AlgEquiv.apply_symm_apply]

/-- A point mass with weight `a` goes to the corresponding monomial. -/
@[simp]
theorem monoidAlgebraEquiv_ofCompactlySupported_compactOpenIndicator_singleton (g : G) (a : A) :
    monoidAlgebraEquiv μ hμ (ofCompactlySupported
      ⟨compactOpenIndicator ⟨⟨{g}, isCompact_singleton⟩, isOpen_discrete _⟩ a,
        compactOpenIndicator_mem_compactlySupported _ a⟩) = MonoidAlgebra.single g a := by
  classical
  ext x
  rw [coeff_monoidAlgebraEquiv, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  simp [coe_compactOpenIndicator, Set.indicator]

end TauCeti.HeckeAlgebra
