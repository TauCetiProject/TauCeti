/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.TensorFiltration
public import TauCeti.Algebra.AlgebraicGroup.Connected.Comultiplication
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.WeightFiltration.Comparison
import TauCeti.Algebra.AlgebraicGroup.Dynamic.ClosedImmersion.WeightFiltration
import TauCeti.Data.Set.Function

/-!
# Filtrations of representations and the identity component

Let `G = Spec H` be an affine group of finite type over a field `k`, with identity component `G°`.
Since `𝔾ₘ` is connected, every cocharacter of `G` factors through `G°`, uniquely. This is
`TauCeti.HopfAlgebra.identityComponentHomEquiv H (LaurentPolynomial k)`, a bijection between the
cocharacters of `G°` and those of `G`.

Two cocharacters of `G` define the same filtration on every finite representation of `G` exactly
when, seen as cocharacters of `G°`, they are conjugate by a rational point of the dynamic parabolic
in `G°` (`BialgHom.forall_weightFiltration_eq_iff_exists_mem_parabolic_identityComponent`).

By `BialgHom.forall_weightFiltration_comp_eq_iff` this also holds exactly when they define the same
filtration on every finite representation of `G°`. That theorem is about every closed subgroup,
while the bijection of cocharacters fails for general closed subgroups. So the bijection descends to
one between the filtrations of the representations of `G°` that are defined by cocharacters, and
those of `G`.

A tensor filtration of the finite representations of `G°` induces one for `G`. By
`TauCeti.TensorFiltration.induced_injective` this is injective on all tensor filtrations, because
`G°` is closed in `G`. A tensor filtration is split if it is defined by a cocharacter. Since every
cocharacter of `G` comes from `G°`, a tensor filtration for `G°` is split exactly when the induced
one is, and induction is a bijection from the split filtrations for `G°` to those for `G`.

This proves Lemma 5.42 of Lawrence and Sawin for split filtrations, over any field and for any `G`
of finite type. They treat all tensor filtrations, in characteristic 0 with `G°` reductive, where
every tensor filtration is split. That fact is not proved here.

## Main results

* `BialgHom.forall_weightFiltration_eq_iff_exists_mem_parabolic_identityComponent`: two cocharacters
  of `G` define the same filtrations exactly when, as cocharacters of `G°`, they are conjugate by a
  rational point of the dynamic parabolic in `G°`.
* `TauCeti.TensorFiltration.bijOn_induced_identityComponent`: induction from `G°` to `G` is a
  bijection on split filtrations.
* `TauCeti.TensorFiltration.isSplit_induced_identityComponent_iff`: a tensor filtration for `G°` is
  split exactly when the induced one for `G` is.

## References

* B. Lawrence and W. Sawin, *The Shafarevich conjecture for hypersurfaces in abelian varieties*,
  arXiv:2004.09046v5, Definition 5.41 and Lemma 5.42.
-/

public section

open TauCeti TauCeti.Cocharacter TauCeti.HopfAlgebra

namespace BialgHom

universe u v

variable {k : Type u} {H : Type v} [Field k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H]

/-- **Conjugacy in the identity component.** Two cocharacters `l` and `l'` of `G` define the same
filtration on every finite representation of `G` exactly when a rational point of `G°`, lying in the
dynamic parabolic of `l` in `G°`, conjugates `l` to `l'` as cocharacters of `G°`. -/
theorem forall_weightFiltration_eq_iff_exists_mem_parabolic_identityComponent
    (l l' : H →ₐc[k] LaurentPolynomial k) :
    (∀ (M : FGComoduleCat.{u, v, v} k H) (a : ℤ),
      l.weightFiltration M a = l'.weightFiltration M a) ↔
      ∃ p ∈ parabolic k ((identityComponentHomEquiv H (LaurentPolynomial k)).symm l),
        ((identityComponentHomEquiv H (LaurentPolynomial k)).symm l).conjCocharacter p =
          (identityComponentHomEquiv H (LaurentPolynomial k)).symm l' := by
  rw [← forall_weightFiltration_comp_eq_iff_exists_mem_parabolic_conjCocharacter_eq
    (Bialgebra.Quotient.mkBialgHom_surjective _)]
  simp only [identityComponentHomEquiv_symm_comp_mkBialgHom]

end BialgHom

namespace TauCeti.TensorFiltration

universe u v

variable {k : Type u} {H : Type v} [Field k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H]

variable (k H) in
/-- **Split filtrations for `G` and for `G°`.** Inducing tensor filtrations from the identity
component `G°` to `G` is a bijection from the split ones for `G°` to the split ones for `G`. -/
theorem bijOn_induced_identityComponent :
    Set.BijOn (fun F : TensorFiltration k
        (H ⧸ (identityComponentHopfIdeal (k := k) (H := H)).toIdeal) ↦
          F.induced (Bialgebra.Quotient.mkBialgHom _)) {F | F.IsSplit} {F | F.IsSplit} := by
  refine ⟨fun F hF ↦ hF.induced _,
    (induced_injective (Bialgebra.Quotient.mkBialgHom_surjective _)).injOn, fun F hF ↦ ?_⟩
  obtain ⟨l, rfl⟩ := isSplit_iff.mp hF
  obtain ⟨μ, rfl⟩ := (identityComponentHomEquiv H (LaurentPolynomial k)).surjective l
  exact ⟨ofCocharacter μ, isSplit_ofCocharacter μ, by
    simp only [BialgHom.induced_ofCocharacter, identityComponentHomEquiv_apply]⟩

/-- A tensor filtration for the identity component `G°` is split exactly when the induced tensor
filtration for `G` is. -/
@[simp]
theorem isSplit_induced_identityComponent_iff
    {F : TensorFiltration k (H ⧸ (identityComponentHopfIdeal (k := k) (H := H)).toIdeal)} :
    (F.induced (Bialgebra.Quotient.mkBialgHom _)).IsSplit ↔ F.IsSplit := by
  have h := (bijOn_induced_identityComponent k H).preimage_eq_of_injective
    (induced_injective (Bialgebra.Quotient.mkBialgHom_surjective _))
  simpa only [Set.mem_preimage, Set.mem_ofPred_eq] using Set.ext_iff.mp h F

end TauCeti.TensorFiltration
