/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.Isogeny
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Period.Lattice
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Conjugation

/-!
# Algebraic endomorphisms and period multipliers

For any complex elliptic Weierstrass curve, its algebraic endomorphism ring is the multiplier
ring of its period lattice. The identification is normalized by invariant differentials:
the endomorphism associated to `α` pulls the invariant differential back to `α` times itself.
Its degree is `Complex.normSq α`. Thus the identification records the actual complex embedding
of the endomorphism ring, rather than only its abstract ring isomorphism class.

`WeierstrassCurve.periodLatticeEquivHom` extends `PeriodPair.leftOrderEquivHom` from lattice
Weierstrass models to every Weierstrass model over `ℂ`; on the curve of a lattice the two agree
(`PeriodPair.periodLatticeEquivHom_eq_leftOrderEquivHom`). Its differential formula determines the
equivalence uniquely, independently of the chosen period basis and change of variables.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], VI.4, Theorem VI.4.1.
* J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, §II.1.
-/

public noncomputable section

open TauCeti.Isogeny WeierstrassCurve.Affine

namespace WeierstrassCurve

variable (E : WeierstrassCurve ℂ) [E.IsElliptic]

private theorem exists_periodLatticeEquivHom :
    ∃ e : E.periodLattice.leftOrder ≃+* Hom E.toAffine E.toAffine,
      (∀ α, (e α).pullbackDifferential (invariantDifferential E.toAffine) =
        (α : ℂ) • invariantDifferential E.toAffine) ∧
      (∀ α, ((e α).degree : ℝ) = Complex.normSq (α : ℂ)) := by
  obtain ⟨L, hL⟩ := E.exists_periodPair_lattice_eq_periodLattice
  obtain ⟨C, -, hC⟩ := periodLattice_eq_iff.mp hL.symm
  let e₀ := (Subalgebra.equivOfEq _ _
    (congrArg (fun Λ : Submodule ℤ ℂ ↦ Λ.leftOrder) hL.symm)).toRingEquiv
  have hα (α : E.periodLattice.leftOrder) : (e₀ α : ℂ) = α := by
    simp only [e₀, AlgEquiv.coe_toRingEquiv, Subalgebra.equivOfEq_apply]
  refine ⟨(e₀.trans L.leftOrderEquivHom).trans (C.endRingEquiv hC), ?_, ?_⟩
  · intro α
    simpa only [RingEquiv.trans_apply, hα] using
      C.pullbackDifferential_endRingEquiv_invariantDifferential hC _
        (L.pullbackDifferential_leftOrderEquivHom_invariantDifferential (e₀ α))
  · intro α
    simpa only [RingEquiv.trans_apply, VariableChange.degree_endRingEquiv, hα] using
      L.degree_leftOrderEquivHom (e₀ α)

/-- The algebraic endomorphism ring of a complex elliptic curve is the multiplier ring of its
period lattice, with a multiplier acting by the same scalar on invariant differentials. -/
def periodLatticeEquivHom : E.periodLattice.leftOrder ≃+* Hom E.toAffine E.toAffine :=
  (exists_periodLatticeEquivHom E).choose

/-- A period multiplier acts on invariant differentials by that complex scalar. -/
@[simp]
theorem pullbackDifferential_periodLatticeEquivHom_invariantDifferential
    (α : E.periodLattice.leftOrder) :
    (E.periodLatticeEquivHom α).pullbackDifferential (invariantDifferential E.toAffine) =
      (α : ℂ) • invariantDifferential E.toAffine :=
  (exists_periodLatticeEquivHom E).choose_spec.1 α

/-- The degree of the endomorphism of a period multiplier is its squared complex norm. -/
@[simp]
theorem degree_periodLatticeEquivHom (α : E.periodLattice.leftOrder) :
    ((E.periodLatticeEquivHom α).degree : ℝ) = Complex.normSq (α : ℂ) :=
  (exists_periodLatticeEquivHom E).choose_spec.2 α

/-- An endomorphism acts on invariant differentials by its period multiplier. -/
theorem pullbackDifferential_invariantDifferential_eq (f : Hom E.toAffine E.toAffine) :
    f.pullbackDifferential (invariantDifferential E.toAffine) =
      ((E.periodLatticeEquivHom.symm f : E.periodLattice.leftOrder) : ℂ) •
        invariantDifferential E.toAffine := by
  simpa only [RingEquiv.apply_symm_apply] using
    E.pullbackDifferential_periodLatticeEquivHom_invariantDifferential
      (E.periodLatticeEquivHom.symm f)

/-- The inverse endomorphism dictionary reads off the scalar on invariant differentials. -/
theorem pullbackDifferential_eq_smul_iff (f : Hom E.toAffine E.toAffine) (α : ℂ) :
    f.pullbackDifferential (invariantDifferential E.toAffine) =
      α • invariantDifferential E.toAffine ↔
        ((E.periodLatticeEquivHom.symm f : E.periodLattice.leftOrder) : ℂ) = α := by
  rw [E.pullbackDifferential_invariantDifferential_eq]
  exact (smul_left_injective ℂ (invariantDifferential_ne_zero E.toAffine)).eq_iff

/-- Endomorphisms of a complex elliptic curve are determined by their invariant-differential
pullbacks. -/
theorem endomorphism_ext {f g : Hom E.toAffine E.toAffine}
    (h : f.pullbackDifferential (invariantDifferential E.toAffine) =
      g.pullbackDifferential (invariantDifferential E.toAffine)) : f = g := by
  apply E.periodLatticeEquivHom.symm.injective
  apply Subtype.ext
  exact (E.pullbackDifferential_eq_smul_iff f _).mp
    (h.trans (E.pullbackDifferential_invariantDifferential_eq g))

/-- The invariant-differential normalization uniquely specifies the endomorphism dictionary. -/
theorem periodLatticeEquivHom_unique
    (e : E.periodLattice.leftOrder ≃+* Hom E.toAffine E.toAffine)
    (he : ∀ α, (e α).pullbackDifferential (invariantDifferential E.toAffine) =
      (α : ℂ) • invariantDifferential E.toAffine) : e = E.periodLatticeEquivHom := by
  apply RingEquiv.ext
  intro α
  exact E.endomorphism_ext ((he α).trans
    (E.pullbackDifferential_periodLatticeEquivHom_invariantDifferential α).symm)

/-- A complex number is a period multiplier exactly when it occurs as the scalar on invariant
differentials of an algebraic endomorphism. -/
theorem mem_leftOrder_periodLattice_iff (α : ℂ) :
    α ∈ E.periodLattice.leftOrder ↔ ∃ f : Hom E.toAffine E.toAffine,
      f.pullbackDifferential (invariantDifferential E.toAffine) =
        α • invariantDifferential E.toAffine := by
  refine ⟨fun hα ↦ ⟨E.periodLatticeEquivHom ⟨α, hα⟩, by simp⟩, fun ⟨f, hf⟩ ↦ ?_⟩
  exact (E.pullbackDifferential_eq_smul_iff f α).mp hf ▸
    (E.periodLatticeEquivHom.symm f).property

end WeierstrassCurve

/-- On the Weierstrass curve of a lattice `Λ`, the endomorphism of a multiplier `α` given by
`WeierstrassCurve.periodLatticeEquivHom` is the one given by `PeriodPair.leftOrderEquivHom`. -/
theorem PeriodPair.periodLatticeEquivHom_eq_leftOrderEquivHom (L : PeriodPair)
    (α : L.weierstrassCurve.periodLattice.leftOrder) (hα : (α : ℂ) ∈ L.lattice.leftOrder) :
    L.weierstrassCurve.periodLatticeEquivHom α = L.leftOrderEquivHom ⟨α, hα⟩ :=
  L.weierstrassCurve.endomorphism_ext (by simp)
