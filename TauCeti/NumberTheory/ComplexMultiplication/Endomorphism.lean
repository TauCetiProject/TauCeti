/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ComplexMultiplication.CurveClass
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Period.Endomorphism

/-!
# Algebraic endomorphisms of CM curves

For a CM curve with embedded multiplier order `σ(O)`, `CMCurve.orderEquivHom` identifies `O`
with the full ring of algebraic endomorphisms of its actual Weierstrass model. An element
`x ∈ O` acts on invariant differentials by `σ(x)` and has degree `Complex.normSq (σ x)`.
The differential formula determines the equivalence uniquely and characterizes its inverse.

Conversely, existence of such an algebraic endomorphism equivalence characterizes the period
multiplier order. This gives an algebraic characterization of the carrier `CMCurve`, including
nonmaximal orders and curves with extra automorphisms. The specified embedding is essential:
an abstract endomorphism-ring isomorphism alone does not record the complex orientation.

## References

* J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, §II.1,
  Proposition 1.2.
* D. A. Cox, *Primes of the Form x² + ny²*, 2nd ed., §10.C.
-/

public noncomputable section

open TauCeti.Isogeny WeierstrassCurve.Affine

namespace TauCeti.GlobalNumberFields.CMCurve

variable {K : Type*} [Field K] [NumberField K] {O : NumberFieldOrder K} {σ : K →+* ℂ}

/-- The full algebraic endomorphism ring of a CM curve is its prescribed order, with the
complex orientation fixed by its action on invariant differentials. -/
def orderEquivHom (E : CMCurve O σ) :
    O.toSubalgebra ≃+* Hom E.curve.toAffine E.curve.toAffine :=
  ((Subalgebra.equivMapOfInjective O.toSubalgebra σ.toIntAlgHom σ.injective).toRingEquiv.trans
    (Subalgebra.equivOfEq _ _ E.leftOrder_eq.symm).toRingEquiv).trans
      E.curve.periodLatticeEquivHom

/-- The period multiplier of the algebraic endomorphism of `x` is its specified embedding. -/
@[simp]
theorem coe_periodLatticeEquivHom_symm_orderEquivHom (E : CMCurve O σ)
    (x : O.toSubalgebra) :
    ((E.curve.periodLatticeEquivHom.symm (E.orderEquivHom x) :
      E.curve.periodLattice.leftOrder) : ℂ) = σ x := by
  simp only [orderEquivHom, RingEquiv.trans_apply, RingEquiv.symm_apply_apply,
    AlgEquiv.coe_toRingEquiv, Subalgebra.equivOfEq_apply,
    Subalgebra.coe_equivMapOfInjective_apply O.toSubalgebra σ.toIntAlgHom σ.injective,
    RingHom.toIntAlgHom_apply]

/-- The endomorphism of `x` pulls the invariant differential back by the scalar `σ x`. -/
@[simp]
theorem pullbackDifferential_orderEquivHom_invariantDifferential (E : CMCurve O σ)
    (x : O.toSubalgebra) :
    (E.orderEquivHom x).pullbackDifferential (invariantDifferential E.curve.toAffine) =
      σ x • invariantDifferential E.curve.toAffine := by
  rw [E.curve.pullbackDifferential_invariantDifferential_eq,
    E.coe_periodLatticeEquivHom_symm_orderEquivHom]

/-- The degree of the endomorphism of an order element is its squared complex norm. -/
@[simp]
theorem degree_orderEquivHom (E : CMCurve O σ) (x : O.toSubalgebra) :
    ((E.orderEquivHom x).degree : ℝ) = Complex.normSq (σ x) := by
  simpa only [RingEquiv.apply_symm_apply, coe_periodLatticeEquivHom_symm_orderEquivHom] using
    E.curve.degree_periodLatticeEquivHom (E.curve.periodLatticeEquivHom.symm (E.orderEquivHom x))

/-- The action on invariant differentials determines the full CM endomorphism equivalence. -/
theorem orderEquivHom_unique (E : CMCurve O σ)
    (e : O.toSubalgebra ≃+* Hom E.curve.toAffine E.curve.toAffine)
    (he : ∀ x, (e x).pullbackDifferential (invariantDifferential E.curve.toAffine) =
      σ x • invariantDifferential E.curve.toAffine) : e = E.orderEquivHom := by
  apply RingEquiv.ext
  intro x
  exact E.curve.endomorphism_ext ((he x).trans
    (E.pullbackDifferential_orderEquivHom_invariantDifferential x).symm)

/-- The inverse dictionary recovers an order element from the scalar of its endomorphism on
invariant differentials. -/
theorem orderEquivHom_symm_apply_eq_iff (E : CMCurve O σ)
    (f : Hom E.curve.toAffine E.curve.toAffine) (x : O.toSubalgebra) :
    E.orderEquivHom.symm f = x ↔
      f.pullbackDifferential (invariantDifferential E.curve.toAffine) =
        σ x • invariantDifferential E.curve.toAffine := by
  rw [RingEquiv.symm_apply_eq]
  refine ⟨fun h ↦ by rw [h]; simp, fun h ↦ ?_⟩
  exact E.curve.endomorphism_ext
    (h.trans (E.pullbackDifferential_orderEquivHom_invariantDifferential x).symm)

end TauCeti.GlobalNumberFields.CMCurve

namespace WeierstrassCurve

open TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]

/-- A complex elliptic curve has embedded multiplier order `σ(O)` exactly when its full
algebraic endomorphism ring is `O` via an equivalence acting on invariant differentials by `σ`.
Thus the analytic CM carrier is characterized by its oriented algebraic endomorphisms. -/
theorem leftOrder_periodLattice_eq_iff_exists_orderEquivHom
    (E : WeierstrassCurve ℂ) [E.IsElliptic] (O : NumberFieldOrder K) (σ : K →+* ℂ) :
    E.periodLattice.leftOrder = O.toSubalgebra.map σ.toIntAlgHom ↔
      ∃ e : O.toSubalgebra ≃+* Hom E.toAffine E.toAffine,
        ∀ x, (e x).pullbackDifferential (invariantDifferential E.toAffine) =
          σ x • invariantDifferential E.toAffine := by
  refine ⟨fun h ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
  · let X : CMCurve O σ := ⟨E, h⟩
    exact ⟨X.orderEquivHom, X.pullbackDifferential_orderEquivHom_invariantDifferential⟩
  · ext α
    rw [E.mem_leftOrder_periodLattice_iff]
    constructor
    · rintro ⟨f, hf⟩
      obtain ⟨x, rfl⟩ := e.surjective f
      have hα : σ x = α :=
        smul_left_injective ℂ (invariantDifferential_ne_zero E.toAffine) ((he x).symm.trans hf)
      exact ⟨x, x.property, hα⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨e ⟨x, hx⟩, he ⟨x, hx⟩⟩

end WeierstrassCurve
