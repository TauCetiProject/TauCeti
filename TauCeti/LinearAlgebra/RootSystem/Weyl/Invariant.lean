/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Operations
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Alternating
import TauCeti.Algebra.MonoidAlgebra.MapDomain

/-!
# Weyl-invariant elements of the group algebra of a weight space

An element `f` of the integral group algebra `ℤ[M]` of the weight space of a root pairing is
**Weyl-invariant** when it is fixed by the *linear* action of the Weyl group through the exponents,
`w • e^x = e^{w x}`, equivalently when its coefficients are constant on the Weyl orbits,
`[e^{w x}] f = [e^x] f`. The formal character of a finite-dimensional module over a semisimple Lie
algebra is the motivating example.

The action is Mathlib's `AddMonoidAlgebra.comapMulSemiringAction`, declared here as an instance for
`P.weylGroup` on `ℤ[M]`, and the invariants are its subring of fixed points `FixedPoints.subring`,
so they are closed under the ring operations for free. The point of this file is how they
interact with the *alternating* elements of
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
`h ↦ e^c · (w • h)` is `TauCeti.twistedWeylReindex`, with the translation `c` a parameter so that
it also serves root data in which `ρ` is not a weight.

## Main definitions

* The instance `MulSemiringAction P.weylGroup (AddMonoidAlgebra ℤ M)`: the linear Weyl action
  through the exponents.
* `TauCeti.twistedWeylReindex`: the twisted reindexing `f ↦ e^c · (w • f)`, as a `ℤ`-linear map.
* `TauCeti.IsWeylInvariant`: membership in the fixed-point subring of the Weyl action.
  `TauCeti.isWeylInvariant_iff` is the preferred way to introduce it and
  `TauCeti.IsWeylInvariant.coeff_smul` the preferred way to eliminate it in terms of coefficients.

## Main results

* `TauCeti.isWeylInvariant_of_forall_coeff_reflection`: invariance under the simple reflections of
  a base is Weyl invariance.
* `TauCeti.weylGroup_ofIdx_smul`: a simple reflection `sᵢ` acts by the domain reindexing along
  `P.reflection i`, the form used by the Demazure operators.
* `RootPairing.mapDomainRingEquiv_reflection_mapDomain_smul`: over any coefficient semiring,
  reindexing along `w` and then along the reflection `sᵢ` is reindexing along `sᵢ w`.
* `TauCeti.IsWeylInvariant.twistedWeylReindex_mul`: the twisted reindexing is linear over the
  invariants.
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

/-! ### The linear Weyl action on the group algebra -/

/-- The Weyl group acts on `ℤ[M]` by ring automorphisms through the exponents,
`w • e^x = e^{w x}`: this is Mathlib's `AddMonoidAlgebra.comapMulSemiringAction` for the linear
action of `P.weylGroup` on `M`, so `AddMonoidAlgebra.coeff_comapSMul` and
`AddMonoidAlgebra.comapSMul_single` compute it.

Mathlib does not make `AddMonoidAlgebra.comapMulSemiringAction` an instance because, for a group
acting on the coefficients as well, the two actions would conflict. Neither the Weyl group nor
`RootPairing.Aut P` acts on the coefficients `ℤ` or on `ℤ[M]` otherwise, so for `P.weylGroup` on
`ℤ[M]` it is the only action. -/
noncomputable instance weylGroupMulSemiringAction :
    MulSemiringAction P.weylGroup (AddMonoidAlgebra ℤ M) :=
  AddMonoidAlgebra.comapMulSemiringAction

/-- The action of `w` is `AddMonoidAlgebra.mapDomain` along the action of `w` on `M`. -/
lemma weylGroup_smul_eq_mapDomain (w : P.weylGroup) (f : AddMonoidAlgebra ℤ M) :
    w • f = AddMonoidAlgebra.mapDomain (w • ·) f := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => rw [smul_add, hf, hg, AddMonoidAlgebra.mapDomain_add]
  | single x c => simp

/-- The action of a simple reflection `sᵢ`, in the form used by the Demazure operators: the domain
reindexing along the reflection `P.reflection i`. -/
lemma weylGroup_ofIdx_smul (i : ι) (f : AddMonoidAlgebra ℤ M) :
    RootPairing.weylGroup.ofIdx P i • f =
      AddMonoidAlgebra.mapDomainRingEquiv ℤ (P.reflection i).toAddEquiv f := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [smul_add, map_add, hf, hg]
  | single x c => simp

variable {P} in
/-- Reindexing along `w` and then along `sᵢ` is reindexing along `sᵢ w`, for the domain
reindexings of a group algebra over any coefficient semiring. -/
@[simp]
theorem _root_.RootPairing.mapDomainRingEquiv_reflection_mapDomain_smul {S : Type*} [Semiring S]
    (i : ι) (w : P.weylGroup) (f : AddMonoidAlgebra S M) :
    AddMonoidAlgebra.mapDomainRingEquiv S (P.reflection i).toAddEquiv
        (AddMonoidAlgebra.mapDomain (w • ·) f) =
      AddMonoidAlgebra.mapDomain ((RootPairing.weylGroup.ofIdx P i * w) • ·) f := by
  rw [AddMonoidAlgebra.mapDomainRingEquiv_eq_mapDomain, AddMonoidAlgebra.mapDomain_mapDomain]
  refine congrArg (AddMonoidAlgebra.mapDomain · f) (funext fun m ↦ ?_)
  rw [Function.comp_apply, mul_smul, RootPairing.weylGroup.ofIdx_smul,
    RootPairing.Equiv.reflection_smul, LinearEquiv.coe_toAddEquiv, LinearEquiv.coe_addEquiv_apply]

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
    IsWeylInvariant P f ↔ ∀ (w : P.weylGroup) (x : M), f.coeff (w • x) = f.coeff x := by
  refine ⟨fun hf w x ↦ ?_, fun hf w ↦ AddMonoidAlgebra.ext (Finsupp.ext fun x ↦ ?_)⟩
  · rw [← congr(($(hf w)).coeff (w • x)), AddMonoidAlgebra.coeff_comapSMul, inv_smul_smul]
  · rw [AddMonoidAlgebra.coeff_comapSMul, ← hf w⁻¹ x]

variable {P} in
/-- The defining identity of an invariant element in terms of coefficients, as an elimination
rule. -/
theorem IsWeylInvariant.coeff_smul {f : AddMonoidAlgebra ℤ M} (hf : IsWeylInvariant P f)
    (w : P.weylGroup) (x : M) : f.coeff (w • x) = f.coeff x :=
  (isWeylInvariant_iff P f).mp hf w x

/-! ### The twisted reindexing -/

/-- The Weyl action `w •` twisted by the translation `e^c`, `f ↦ e^c · (w • f)`. With
`c = wρ - ρ` it is the reindexing of `ℤ[M]` along the dot action `w ⬝ x = w(x + ρ) - ρ`,
under which the alternating elements transform by the sign. The translation is a parameter so that
the same map serves a root datum, where `ρ` need not be a weight but `ρ - wρ` is. -/
noncomputable def twistedWeylReindex (c : M) (w : P.weylGroup) :
    AddMonoidAlgebra ℤ M →ₗ[ℤ] AddMonoidAlgebra ℤ M :=
  LinearMap.mulLeft ℤ (AddMonoidAlgebra.single c 1) ∘ₗ AddMonoidHom.toIntLinearMap
    (MulSemiringAction.toRingHom P.weylGroup (AddMonoidAlgebra ℤ M) w).toAddMonoidHom

/-- The defining formula of `TauCeti.twistedWeylReindex`. -/
lemma twistedWeylReindex_apply (c : M) (w : P.weylGroup) (f : AddMonoidAlgebra ℤ M) :
    twistedWeylReindex P c w f = AddMonoidAlgebra.single c 1 * (w • f) := by
  simp [twistedWeylReindex]

/-- The coefficient of `e^c · (w • f)` at `y` is the coefficient of `f` at `w⁻¹ (y - c)`. -/
lemma coeff_twistedWeylReindex (c : M) (w : P.weylGroup) (f : AddMonoidAlgebra ℤ M) (y : M) :
    (twistedWeylReindex P c w f).coeff y = f.coeff (w⁻¹ • (y - c)) := by
  rw [twistedWeylReindex_apply, ← add_sub_cancel c y, AddMonoidAlgebra.coeff_single_mul_add,
    one_mul, AddMonoidAlgebra.coeff_comapSMul, add_sub_cancel_left]

variable {P} in
/-- **The twisted reindexing is linear over the Weyl-invariant elements**:
`e^c · (w • (g f)) = g · e^c · (w • f)` for invariant `g`. -/
theorem IsWeylInvariant.twistedWeylReindex_mul {g : AddMonoidAlgebra ℤ M}
    (hg : IsWeylInvariant P g) (c : M) (w : P.weylGroup) (f : AddMonoidAlgebra ℤ M) :
    twistedWeylReindex P c w (g * f) = g * twistedWeylReindex P c w f := by
  rw [twistedWeylReindex_apply, twistedWeylReindex_apply, smul_mul', hg w, mul_left_comm]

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
    hf.twistedWeylReindex_mul _ _ g
  refine (isDotAlternating_iff P b _).mpr fun w x ↦ ?_
  calc (f * g).coeff (dotAction P b w x)
      = (dotReindex P b (f * g) w⁻¹).coeff x := by rw [coeff_dotReindex, inv_inv]
    _ = (f * (((weylSign P b w : ℤ)) • g)).coeff x := by
        rw [hmul, dotReindex_inv_eq_zsmul_of_isDotAlternating hg]
    _ = ((weylSign P b w : ℤ)) * (f * g).coeff x := by
        rw [mul_smul_comm, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]

end Alternating

end TauCeti
