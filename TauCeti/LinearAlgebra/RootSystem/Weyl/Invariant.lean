/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Ring.Action.Invariant
public import TauCeti.LinearAlgebra.RootSystem.Flip
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Alternating
public import TauCeti.LinearAlgebra.RootSystem.Weyl.GroupAlgebra

/-!
# Weyl-invariant elements of the group algebra of a weight space

An element `f` of the integral group algebra `ℤ[M]` of the weight space of a root pairing is
**Weyl-invariant** when it is fixed by the *linear* action of the Weyl group through the exponents,
`w • e^x = e^{w x}`, equivalently when its coefficients are constant on the Weyl orbits,
`[e^{w x}] f = [e^x] f`. The formal character of a finite-dimensional module over a semisimple Lie
algebra is the motivating example.

The action is the instance `RootPairing.weylGroupMulSemiringAction` of
`TauCeti/LinearAlgebra/RootSystem/Weyl/GroupAlgebra.lean`, and the invariants are its subring of
fixed points `FixedPoints.subring`, so they are closed under the ring operations for free. The
point of this file is how they interact with the *alternating* elements of
`TauCeti/LinearAlgebra/RootSystem/Weyl/Alternating.lean`, which transform by the sign character
under the shifted **dot** action `w ⬝ x = w(x + ρ) - ρ`: multiplying an alternating element by an
invariant one leaves it alternating (`TauCeti.IsWeylInvariant.mul_isDotAlternating`). That is the
step by which the Weyl character formula gets started, since the product `ch M · Δ` of a formal
character with the Weyl denominator is exactly such a product, and
`TauCeti.IsDotAlternating.eq_weylNumerator` can then identify it as a Weyl numerator from its
coefficients on the open dot chamber alone.

## The two actions

The mismatch between the linear and the dot action is only a translation, and that is what makes
the multiplication statement work. An invariant element is a fixed point of every `w •`, whereas an
alternating element satisfies `e^{wρ - ρ} · (w • g) = sgn(w) · g`. Since `w •` is a ring
homomorphism, the twisted operator `h ↦ e^{wρ - ρ} · (w • h)` is linear over the invariants, and
multiplying the first identity into the second is the whole proof. The twisted operator
`h ↦ e^c · (w • h)` is `TauCeti.twistedWeylReindex`, and its linearity over the elements fixed by
`w` is `TauCeti.twistedWeylReindex_mul_of_smul_eq`.

## Main definitions

* `TauCeti.IsWeylInvariant`: membership in the fixed-point subring of the Weyl action.
  `TauCeti.isWeylInvariant_iff` is the preferred way to introduce it and
  `TauCeti.IsWeylInvariant.coeff_smul` the preferred way to eliminate it in terms of coefficients.

## Main results

* `TauCeti.isWeylInvariant_of_forall_coeff_reflection`: invariance under the simple reflections of
  a base is Weyl invariance.
* `TauCeti.IsWeylInvariant.mul_isDotAlternating`: **an invariant element times an alternating
  element is alternating.**

## References

This is the step of the proof of the Weyl character formula showing that a product of a
Weyl-invariant and an alternating element is alternating. As with `TauCeti.weylNumerator` and
`TauCeti.weylDenominator`, nothing here needs a Lie algebra, so it is stated for an abstract root
pairing and the Lie-algebra statement is a specialization rather than a rebuild.

* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, GTM 9, Ch. VI, §24.2.
* J.-P. Serre, *Complex Semisimple Lie Algebras*, Ch. VII, §7.
-/

public section

namespace TauCeti

universe u v w x

variable {ι : Type u} {R : Type v} {M : Type w} {N : Type x}
  [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : _root_.RootPairing ι R M N)

/-! ### Weyl invariance -/

/-- An element of the integral group algebra of the weight space is **Weyl-invariant** when it is
fixed by the linear action of the Weyl group, that is, when it lies in the subring
`FixedPoints.subring` of fixed points; so its closure properties are those of a subring
(`add_mem`, `mul_mem`, `sum_mem`, …). Equivalently its coefficients are constant on the Weyl
orbits, `[e^{w x}] f = [e^x] f` (`TauCeti.isWeylInvariant_iff`).

The linear action is used here, not the dot action `w ⬝ x = w(x + ρ) - ρ` of
`TauCeti.IsDotAlternating`: it is the linear action that the weight multiplicity function of a
finite-dimensional module is invariant under. -/
abbrev IsWeylInvariant (f : AddMonoidAlgebra ℤ M) : Prop :=
  f ∈ FixedPoints.subring (AddMonoidAlgebra ℤ M) P.weylGroup

/-- Weyl invariance in terms of coefficients: this is the preferred way to introduce the
predicate, and `TauCeti.IsWeylInvariant.coeff_smul` the preferred way to eliminate it.

Not a `simp` lemma: unfolding the predicate would dissolve `IsWeylInvariant` out of the goals its
own API is stated about. -/
lemma isWeylInvariant_iff (f : AddMonoidAlgebra ℤ M) :
    IsWeylInvariant P f ↔ ∀ (w : P.weylGroup) (x : M), f.coeff (w • x) = f.coeff x :=
  FixedPoints.mem_subring.trans <| forall_congr' fun w ↦ AddMonoidAlgebra.comapSMul_eq_self_iff w f

variable {P} in
/-- The defining identity of an invariant element in terms of coefficients, as an elimination
rule. -/
@[simp]
theorem IsWeylInvariant.coeff_smul {f : AddMonoidAlgebra ℤ M} (hf : IsWeylInvariant P f)
    (w : P.weylGroup) (x : M) : f.coeff (w • x) = f.coeff x :=
  (isWeylInvariant_iff P f).mp hf w x

variable {P} in
open AddMonoidAlgebra in
/-- Specializing a Weyl-invariant character along a coweight depends only on its Weyl orbit. -/
theorem IsWeylInvariant.mapDomain_toLinearMap_flip {f : AddMonoidAlgebra ℤ M}
    (hf : IsWeylInvariant P f) (w : P.weylGroup) (y : N) :
    mapDomain (P.toLinearMap.flip (P.weylGroupFlipEquiv w • y)) f =
      mapDomain (P.toLinearMap.flip y) f := by
  have hw := FixedPoints.mem_subring.mp hf w
  rw [comapSMul_eq_mapDomain] at hw
  conv_lhs => rw [← hw, mapDomain_mapDomain]
  exact congrArg (mapDomain · f) (funext fun x ↦ P.toLinearMap_smul_weylGroupFlipEquiv_smul w x y)

/-! ### Invariance under the simple reflections -/

section Reflections

variable [Finite ι] [CharZero R] [IsDomain R] [P.IsCrystallographic] [P.IsReduced] (b : P.Base)

/-- **Invariance under the simple reflections is Weyl invariance**: the simple reflections of a
base generate the Weyl group, so coefficients constant along each simple reflection are constant
along every Weyl orbit. -/
theorem isWeylInvariant_of_forall_coeff_reflection {f : AddMonoidAlgebra ℤ M}
    (hf : ∀ i ∈ b.support, ∀ x, f.coeff (P.reflection i x) = f.coeff x) :
    IsWeylInvariant P f := by
  refine (isWeylInvariant_iff P f).mpr fun w ↦ ?_
  obtain ⟨l, rfl⟩ := exists_wordProd_eq P b w
  induction l with
  | nil => simp
  | cons i l ih =>
    intro x
    rw [wordProd_cons, mul_smul, RootPairing.weylGroup.ofIdx_smul,
      RootPairing.Equiv.reflection_smul, hf i i.property, ih]

end Reflections

/-! ### Invariant multiples of alternating elements -/

section Alternating

variable [Finite ι] [CharZero R] [IsDomain R] [Invertible (2 : R)] [P.IsCrystallographic]
  [P.IsReduced] (b : P.Base)

/-- The reindexing of `ℤ[M]` along the dot action of a Weyl-group element: the twisted reindexing
`TauCeti.twistedWeylReindex` by the translation `e^{wρ - ρ}` that turns the linear action into
the dot action. -/
private noncomputable def dotReindex (f : AddMonoidAlgebra ℤ M) (w : P.weylGroup) :
    AddMonoidAlgebra ℤ M :=
  twistedWeylReindex P (w • weylVector P b - weylVector P b) w f

omit [IsDomain R] [P.IsCrystallographic] [P.IsReduced] in
/-- The defining property of `TauCeti.dotReindex`: its coefficient at `x` is the coefficient of
`f` at `w⁻¹ ⬝ x`. -/
private lemma coeff_dotReindex (f : AddMonoidAlgebra ℤ M) (w : P.weylGroup) (y : M) :
    (dotReindex P b f w).coeff y = f.coeff (dotAction P b w⁻¹ y) := by
  have hy : w⁻¹ • (y - (w • weylVector P b - weylVector P b)) = dotAction P b w⁻¹ y := by
    simp only [dotAction_def, smul_add, smul_sub, inv_smul_smul]
    abel
  rw [dotReindex, coeff_twistedWeylReindex, hy]

variable {P b} {f g : AddMonoidAlgebra ℤ M}

/-- `TauCeti.dotReindex` at `w⁻¹` carries an alternating element to its `sgn(w)`-multiple. -/
private lemma dotReindex_inv_eq_zsmul_of_isDotAlternating (hg : IsDotAlternating P b g)
    (w : P.weylGroup) : dotReindex P b g w⁻¹ = ((weylSign P b w : ℤ)) • g :=
  AddMonoidAlgebra.ext (Finsupp.ext fun y ↦ by
    rw [coeff_dotReindex, inv_inv, hg.coeff_dotAction w y, AddMonoidAlgebra.coeff_smul_apply,
      smul_eq_mul])

/-- **A Weyl-invariant element times an alternating element is alternating.**

This is the mechanism that starts the Weyl character formula: the formal character of a
finite-dimensional module is invariant and the Weyl denominator is alternating
(`TauCeti.isDotAlternating_weylDenominator`), so their product is alternating, which is the
hypothesis `TauCeti.IsDotAlternating.eq_weylNumerator` consumes. -/
theorem IsWeylInvariant.mul_isDotAlternating (hf : IsWeylInvariant P f)
    (hg : IsDotAlternating P b g) : IsDotAlternating P b (f * g) := by
  have hmul : ∀ w : P.weylGroup,
      dotReindex P b (f * g) w = f * dotReindex P b g w := fun w ↦
    twistedWeylReindex_mul_of_smul_eq (FixedPoints.mem_subring.mp hf w) _ g
  refine (isDotAlternating_iff P b _).mpr fun w x ↦ ?_
  calc (f * g).coeff (dotAction P b w x)
      = (dotReindex P b (f * g) w⁻¹).coeff x := by rw [coeff_dotReindex, inv_inv]
    _ = (f * (((weylSign P b w : ℤ)) • g)).coeff x := by
        rw [hmul, dotReindex_inv_eq_zsmul_of_isDotAlternating hg]
    _ = ((weylSign P b w : ℤ)) * (f * g).coeff x := by
        rw [mul_smul_comm, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]

end Alternating

end TauCeti
