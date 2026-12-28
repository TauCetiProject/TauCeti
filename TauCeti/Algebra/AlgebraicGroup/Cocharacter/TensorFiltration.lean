/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.TensorFiltration.Induced
import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight.Bounds
import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight.Exact
import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight.TensorProduct
import TauCeti.Algebra.Coalgebra.Comodule.Finite.Cover

/-!
# The tensor filtration defined by a cocharacter

Let `H` be a bialgebra over a field `k`, for instance the coordinate ring of an affine group `G`. A
cocharacter `μ` of `G`, with coordinate map `H →ₐc[k] LaurentPolynomial k`, grades every
representation by weights. The filtrations by the sums of the weight spaces of weight at least `a`
form a tensor filtration `TauCeti.TensorFiltration.ofCocharacter μ`.

Tensor filtrations of this form are called *split* (`TauCeti.TensorFiltration.IsSplit`). If `k` has
characteristic `0`, every tensor filtration for an affine group over `k` is split. This fails over
every non-perfect field `k`: Saavedra Rivano constructs a group scheme `G` over `k` and a filtered
fibre functor from the finite representations of `G` to filtered `k`-vector spaces that becomes
splittable only over a non-separable extension of `k`. Its underlying fibre functor `ω` need not be
the forgetful functor of `G`. By Tannakian duality it is the forgetful functor of the affine group
scheme of tensor automorphisms of `ω`, which therefore has a tensor filtration that is not split.

## Main definitions

* `TauCeti.TensorFiltration.ofCocharacter`: the tensor filtration defined by a cocharacter.
* `TauCeti.TensorFiltration.IsSplit`: a tensor filtration is defined by some cocharacter.

## Main results

* `TauCeti.TensorFiltration.weightFiltration_eq_of_ofCocharacter_eq`: two cocharacters that define
  the same tensor filtration have the same weight filtration on every comodule, finite or not.
* `BialgHom.induced_ofCocharacter`: for a homomorphism of affine groups `K → G`, the
  tensor filtration of a cocharacter of `K` induces the one of the composite cocharacter of `G`.

## References

* P. Ziegler, *Graded and filtered fiber functors on Tannakian categories*, arXiv:1111.1981v4, §4.1
  for the filtration defined by a grading, Theorem 4.15 and the discussion of its hypothesis for the
  splitting in characteristic `0`, and p. 24 for the example of Saavedra Rivano.
* N. Saavedra Rivano, *Catégories tannakiennes*, Lecture Notes in Mathematics 265, Springer, 1972,
  IV.2.2.3.1, for the example, as cited by Ziegler.
-/

public section

namespace TauCeti.TensorFiltration

universe u v w

variable {k : Type u} {H : Type v} [Field k] [Semiring H] [Bialgebra k H]

/-- The tensor filtration defined by a cocharacter: the step `a` of a finite comodule is the sum of
its weight spaces of weight at least `a`. -/
noncomputable def ofCocharacter (μ : H →ₐc[k] LaurentPolynomial k) : TensorFiltration k H where
  step M := μ.weightFiltration M
  step_antitone M := μ.weightFiltration_antitone M
  iSup_step M := μ.iSup_weightFiltration_eq_top M
  iInf_step M := μ.iInf_weightFiltration_eq_bot M
  isStrict g := μ.isStrict_weightFiltration g.hom
  -- The monoidal product of `M` and `N` is `M ⊗[k] N` with the coaction `Comodule.tensor`.
  step_tensorObj M N := μ.weightFiltration_tensor_eq_iSup M N

/-- The steps of the tensor filtration defined by a cocharacter are those of its weight
filtrations. -/
@[simp]
theorem step_ofCocharacter (μ : H →ₐc[k] LaurentPolynomial k) (M : FGComoduleCat.{u, v, u} k H)
    (a : ℤ) : (ofCocharacter μ).step M a = μ.weightFiltration M a :=
  (rfl)

/-- If two cocharacters define the same tensor filtration, then their weight filtrations agree on
every comodule `M`. Here `M` need not be finite and its carrier can be in any universe, while a
tensor filtration only has steps for finite comodules with carrier in the universe of `k`. -/
theorem weightFiltration_eq_of_ofCocharacter_eq {μ ν : H →ₐc[k] LaurentPolynomial k}
    (h : ofCocharacter μ = ofCocharacter ν) (M : Type*) [AddCommMonoid M] [Module k M]
    [Comodule k H M] (a : ℤ) :
    μ.weightFiltration M a = ν.weightFiltration M a := by
  -- As a vector space over `k`, the bialgebra `H` is an additive group, hence projective.
  let _ : AddCommGroup H := Module.addCommMonoidToAddCommGroup k
  have : Module.Projective k H := inferInstance
  ext m
  -- `m` lies in the range of an injective morphism `i : Y → M`, with `Y` finite and its carrier in
  -- the universe of `k`.
  obtain ⟨Y, i, hi, hY⟩ := Comodule.exists_fgComoduleCat_injective_hom.{u, v, _, u} (C := H)
    (Submodule.span k {m}) (Submodule.fg_span_singleton m)
  obtain ⟨y, rfl⟩ := hY (Submodule.mem_span_singleton_self m)
  have hstep := congrArg (fun F ↦ F.step Y a) h
  rw [step_ofCocharacter, step_ofCocharacter, μ.weightFiltration_eq_comap_of_injective i hi,
    ν.weightFiltration_eq_comap_of_injective i hi] at hstep
  exact SetLike.ext_iff.mp hstep y

/-- A tensor filtration is split if it is defined by a cocharacter. -/
def IsSplit (F : TensorFiltration k H) : Prop := ∃ μ, ofCocharacter μ = F

/-- A tensor filtration is split exactly when it is defined by some cocharacter. -/
theorem isSplit_iff {F : TensorFiltration k H} : F.IsSplit ↔ ∃ μ, ofCocharacter μ = F := Iff.rfl

/-- The tensor filtration defined by a cocharacter is split. -/
@[simp]
theorem isSplit_ofCocharacter (μ : H →ₐc[k] LaurentPolynomial k) : (ofCocharacter μ).IsSplit :=
  ⟨μ, rfl⟩

section Induced

variable {K : Type w} [Semiring K] [Bialgebra k K]

/-- The tensor filtration induced by that of a cocharacter `μ` is the one of the composite
cocharacter. -/
@[simp]
theorem _root_.BialgHom.induced_ofCocharacter (μ : K →ₐc[k] LaurentPolynomial k) (f : H →ₐc[k] K) :
    (ofCocharacter μ).induced f = ofCocharacter (μ.comp f) := by
  ext1
  funext M a
  rw [step_induced, step_ofCocharacter, step_ofCocharacter]
  -- The bundled corestriction of `M` is `M` with the comodule structure `Comodule.Corestrict`.
  exact BialgHom.weightFiltration_corestrict (M := M) μ f a

/-- A tensor filtration induced by a split one is split. -/
theorem IsSplit.induced {F : TensorFiltration k K} (hF : F.IsSplit) (f : H →ₐc[k] K) :
    (F.induced f).IsSplit := by
  obtain ⟨μ, rfl⟩ := isSplit_iff.mp hF
  exact isSplit_iff.mpr ⟨μ.comp f, (μ.induced_ofCocharacter f).symm⟩

end Induced

end TauCeti.TensorFiltration
