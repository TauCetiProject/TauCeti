/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ComplexMultiplication.IdealClass.Action
import Mathlib.AlgebraicGeometry.EllipticCurve.IsomOfJ

/-!
# Isomorphism classes of complex elliptic curves with a prescribed CM order

Fix an order `O` of an imaginary quadratic field and an embedding `σ : K →+* ℂ`.
`CMCurve O σ` is a complex elliptic Weierstrass curve whose period lattice has multiplier
order exactly `σ(O)`. Its isomorphism classes are taken with respect to actual changes of
Weierstrass variables, including the curves with extra automorphisms.

The period lattice identifies these curve classes with the homothety classes of lattices
with multiplier order `σ(O)` (`CMCurveClass.homothetyClassEquiv`). Composing with
`NumberFieldOrder.picEquivHomothetyClass` gives `NumberFieldOrder.picEquivCMCurveClass`:
every curve class comes from exactly one invertible ideal class. Its `j`-invariant is the
existing Picard invariant, so equality of `j`-invariants detects equality of curve classes.
The Picard action agrees with multiplication of ideal lattices and is simply transitive.

The embedding is part of the parameters: the multiplier order is an actual subalgebra of
`ℂ`, rather than only an abstract ring isomorphic to `O`. The carrier uses the period lattice;
the algebraic endomorphism comparison for its lattice model is
`NumberFieldOrder.orderEquivHom` in
`TauCeti.NumberTheory.ComplexMultiplication.Ideal.Endomorphism`.

## References

* J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, Graduate Texts in
  Mathematics 151, Springer, 1994, §II.1, Proposition 1.2.
* D. A. Cox, *Primes of the Form x² + ny²*, 2nd ed., Wiley, 2013, §10.C.
-/

public noncomputable section

open NumberField WeierstrassCurve

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]

/-- A complex elliptic curve whose period lattice has complex multiplier order `σ(O)`. -/
@[ext]
structure CMCurve (O : NumberFieldOrder K) (σ : K →+* ℂ) where
  /-- The Weierstrass model. -/
  curve : WeierstrassCurve ℂ
  /-- The model is nonsingular. -/
  [isElliptic : curve.IsElliptic]
  /-- The specified order is the full multiplier order of the period lattice. -/
  leftOrder_eq : curve.periodLattice.leftOrder = O.toSubalgebra.map σ.toIntAlgHom

attribute [instance] CMCurve.isElliptic

namespace CMCurve

variable {O : NumberFieldOrder K} {σ : K →+* ℂ}

/-- The CM curve of a period pair with the specified multiplier order. -/
def _root_.PeriodPair.toCMCurve (L : PeriodPair)
    (hL : L.lattice.leftOrder = O.toSubalgebra.map σ.toIntAlgHom) : CMCurve O σ where
  curve := L.weierstrassCurve
  leftOrder_eq := by rwa [L.periodLattice_weierstrassCurve]

/-- The curve attached to a period pair is its Weierstrass curve. -/
@[simp]
theorem _root_.PeriodPair.curve_toCMCurve (L : PeriodPair)
    (hL : L.lattice.leftOrder = O.toSubalgebra.map σ.toIntAlgHom) :
    (L.toCMCurve hL).curve = L.weierstrassCurve := (rfl)

/-- Isomorphism of CM curves means a change of Weierstrass variables. -/
private def isomorphismSetoid (O : NumberFieldOrder K) (σ : K →+* ℂ) :
    Setoid (CMCurve O σ) :=
  Setoid.comap CMCurve.curve (MulAction.orbitRel (VariableChange ℂ) (WeierstrassCurve ℂ))

/-- The homothety class of the period lattice of a CM curve, with its multiplier order. -/
def homothetyClass (E : CMCurve O σ) :
    {x : PeriodPairHomothetyClass // x.leftOrder = O.toSubalgebra.map σ.toIntAlgHom} :=
  ⟨.mk E.curve.exists_periodPair_lattice_eq_periodLattice.choose, by
    rw [PeriodPairHomothetyClass.leftOrder_mk,
      E.curve.exists_periodPair_lattice_eq_periodLattice.choose_spec, E.leftOrder_eq]⟩

/-- The period lattice of a CM curve has the `j`-invariant of that curve. -/
@[simp]
theorem j_homothetyClass (E : CMCurve O σ) :
    (E.homothetyClass : PeriodPairHomothetyClass).j = E.curve.j := by
  rw [homothetyClass, PeriodPairHomothetyClass.j_mk, PeriodPair.weierstrassCurve_j]
  exact (E.curve.j_eq_of_periodLattice_eq
    E.curve.exists_periodPair_lattice_eq_periodLattice.choose_spec.symm).symm

/-- Any period pair spanning the period lattice computes its homothety class. -/
theorem homothetyClass_eq_mk (E : CMCurve O σ) {L : PeriodPair}
    (hL : L.lattice = E.curve.periodLattice) :
    (E.homothetyClass : PeriodPairHomothetyClass) = .mk L := by
  apply PeriodPairHomothetyClass.j_injective
  rw [j_homothetyClass, PeriodPairHomothetyClass.j_mk, PeriodPair.weierstrassCurve_j]
  exact E.curve.j_eq_of_periodLattice_eq hL.symm

/-- The curve of a period pair recovers its lattice homothety class. -/
@[simp]
theorem _root_.PeriodPair.homothetyClass_toCMCurve (L : PeriodPair)
    (hL : L.lattice.leftOrder = O.toSubalgebra.map σ.toIntAlgHom) :
    (L.toCMCurve hL).homothetyClass =
      ⟨PeriodPairHomothetyClass.mk L, (PeriodPairHomothetyClass.leftOrder_mk L).trans hL⟩ := by
  apply Subtype.ext
  exact homothetyClass_eq_mk _ L.periodLattice_weierstrassCurve.symm

end CMCurve

/-- Isomorphism classes of complex elliptic curves with period multiplier order `σ(O)`.
The equivalence relation is existence of a change of Weierstrass variables. -/
def CMCurveClass (O : NumberFieldOrder K) (σ : K →+* ℂ) : Type :=
  Quotient (CMCurve.isomorphismSetoid O σ)

namespace CMCurveClass

variable {O : NumberFieldOrder K} {σ : K →+* ℂ}

/-- The isomorphism class of a CM curve. -/
def mk (E : CMCurve O σ) : CMCurveClass O σ := Quotient.mk _ E

/-- Every CM curve class has a Weierstrass representative. -/
theorem mk_surjective : Function.Surjective (mk (O := O) (σ := σ)) := Quotient.mk_surjective

/-- Two CM curves define the same class exactly when a change of variables relates them. -/
theorem mk_eq_mk_iff {E F : CMCurve O σ} :
    mk E = mk F ↔ ∃ C : VariableChange ℂ, C • E.curve = F.curve := by
  refine Quotient.eq.trans ?_
  exact (MulAction.mem_orbit_symm (G := VariableChange ℂ)).trans MulAction.mem_orbit_iff

/-- Lift an isomorphism-invariant function on CM Weierstrass models to curve classes. -/
def lift {α : Sort*} (f : CMCurve O σ → α)
    (hf : ∀ E F, (∃ C : VariableChange ℂ, C • E.curve = F.curve) → f E = f F) :
    CMCurveClass O σ → α :=
  Quotient.lift f fun E F h ↦ hf E F (mk_eq_mk_iff.mp (Quotient.sound h))

/-- A lifted function is evaluated on a representative. -/
@[simp]
theorem lift_mk {α : Sort*} (f : CMCurve O σ → α)
    (hf : ∀ E F, (∃ C : VariableChange ℂ, C • E.curve = F.curve) → f E = f F)
    (E : CMCurve O σ) : lift f hf (mk E) = f E := (rfl)

/-- The `j`-invariant of a CM curve class. -/
def j : CMCurveClass O σ → ℂ :=
  lift (fun E ↦ E.curve.j) fun E _ ⟨C, hC⟩ ↦ by simp only [← hC, variableChange_j]

/-- On representatives, the class invariant is the usual elliptic invariant. -/
@[simp]
theorem j_mk (E : CMCurve O σ) : (mk E).j = E.curve.j := (rfl)

/-- The `j`-invariant distinguishes CM curve classes, including exceptional automorphisms. -/
theorem j_injective : Function.Injective (j (O := O) (σ := σ)) := by
  intro x y h
  obtain ⟨E, rfl⟩ := mk_surjective x
  obtain ⟨F, rfl⟩ := mk_surjective y
  exact mk_eq_mk_iff.mpr (exists_variableChange_of_j_eq E.curve F.curve h)

/-- The homothety class of the period lattice descends to curve classes. -/
def homothetyClass : CMCurveClass O σ →
    {x : PeriodPairHomothetyClass // x.leftOrder = O.toSubalgebra.map σ.toIntAlgHom} :=
  lift CMCurve.homothetyClass fun E F ⟨C, hC⟩ ↦ Subtype.ext <|
    PeriodPairHomothetyClass.j_injective <| by
      rw [CMCurve.j_homothetyClass, CMCurve.j_homothetyClass]
      simp only [← hC, variableChange_j]

/-- On representatives, the lattice class is that of the period lattice. -/
@[simp]
theorem homothetyClass_mk (E : CMCurve O σ) : (mk E).homothetyClass = E.homothetyClass := (rfl)

/-- The curve-class and lattice-class invariants agree. -/
@[simp]
theorem j_homothetyClass (x : CMCurveClass O σ) :
    (x.homothetyClass : PeriodPairHomothetyClass).j = x.j := by
  obtain ⟨E, rfl⟩ := mk_surjective x
  exact E.j_homothetyClass

/-- Curve classes with multiplier order `σ(O)` are exactly the lattice homothety classes
with that multiplier order. -/
def homothetyClassEquiv : CMCurveClass O σ ≃
    {x : PeriodPairHomothetyClass // x.leftOrder = O.toSubalgebra.map σ.toIntAlgHom} :=
  Equiv.ofBijective homothetyClass ⟨fun _ _ h ↦ j_injective <| by
    simpa only [Function.comp_apply, j_homothetyClass] using
      congrArg (PeriodPairHomothetyClass.j ∘ Subtype.val) h,
    fun ⟨x, hx⟩ ↦ by
      obtain ⟨L, rfl⟩ := PeriodPairHomothetyClass.mk_surjective x
      exact ⟨mk (L.toCMCurve ((PeriodPairHomothetyClass.leftOrder_mk L).symm.trans hx)),
        L.homothetyClass_toCMCurve _⟩⟩

/-- The classification equivalence sends a curve class to its period lattice class. -/
@[simp]
theorem homothetyClassEquiv_apply (x : CMCurveClass O σ) :
    homothetyClassEquiv x = x.homothetyClass := (rfl)

/-- The inverse classification takes a lattice to the class of its Weierstrass curve. -/
@[simp]
theorem _root_.PeriodPair.homothetyClassEquiv_symm_mk (L : PeriodPair)
    (hL : L.lattice.leftOrder = O.toSubalgebra.map σ.toIntAlgHom) :
    homothetyClassEquiv.symm
      ⟨PeriodPairHomothetyClass.mk L, (PeriodPairHomothetyClass.leftOrder_mk L).trans hL⟩ =
        mk (L.toCMCurve hL) := by
  apply homothetyClassEquiv.symm_apply_eq.mpr
  exact (L.homothetyClass_toCMCurve hL).symm

section Action

variable [Algebra.IsQuadraticExtension ℚ K] [IsTotallyComplex K]

/-- The Picard action on curve classes, transported from its action on period lattices.
The convention is `[𝔞] • [ℂ/Λ] = [ℂ/(σ(𝔞) Λ)]`. -/
instance instMulActionPic : MulAction (Pic O) (CMCurveClass O σ) :=
  homothetyClassEquiv.mulAction (Pic O)

/-- Taking the period lattice intertwines the Picard actions on curves and lattices. -/
@[simp]
theorem homothetyClass_smul (c : Pic O) (x : CMCurveClass O σ) :
    (c • x).homothetyClass = c • x.homothetyClass := by
  exact homothetyClassEquiv.apply_symm_apply _

/-- The Picard action is transitive on CM curve classes. -/
instance instIsPretransitivePic : MulAction.IsPretransitive (Pic O) (CMCurveClass O σ) where
  exists_smul_eq x y := by
    obtain ⟨c, hc⟩ := MulAction.exists_smul_eq (Pic O) x.homothetyClass y.homothetyClass
    exact ⟨c, homothetyClassEquiv.injective (by simpa using hc)⟩

/-- The Picard action on CM curve classes is free, so ideal classes can be cancelled. -/
instance instIsCancelSMulPic : IsCancelSMul (Pic O) (CMCurveClass O σ) := by
  apply isCancelSMul_iff_stabilizer_eq_bot.mpr
  intro x
  apply le_antisymm _ bot_le
  intro c hc
  have h := congrArg homothetyClass (MulAction.mem_stabilizer_iff.mp hc)
  rw [homothetyClass_smul] at h
  have hc' : c ∈ MulAction.stabilizer (Pic O) x.homothetyClass :=
    MulAction.mem_stabilizer_iff.mpr h
  simpa only [NumberFieldOrder.stabilizer_pic_eq_bot] using hc'

end Action

end CMCurveClass

namespace NumberFieldOrder

variable {O : NumberFieldOrder K} {σ : K →+* ℂ}

/-- **The CM curve dictionary.** Invertible ideal classes of `O` correspond to complex elliptic
curves with period multiplier order `σ(O)`, up to changes of Weierstrass variables. -/
def picEquivCMCurveClass (hK : Module.finrank ℚ K = 2)
    (hσ : ¬ ComplexEmbedding.IsReal σ) : Pic O ≃ CMCurveClass O σ :=
  (picEquivHomothetyClass hK hσ).trans CMCurveClass.homothetyClassEquiv.symm

/-- The curve-class dictionary has the existing ideal-lattice dictionary as its period lattice. -/
@[simp]
theorem homothetyClass_picEquivCMCurveClass (hK : Module.finrank ℚ K = 2)
    (hσ : ¬ ComplexEmbedding.IsReal σ) (c : Pic O) :
    (picEquivCMCurveClass hK hσ c).homothetyClass = picEquivHomothetyClass hK hσ c :=
  CMCurveClass.homothetyClassEquiv.apply_symm_apply _

/-- The elliptic invariant of the curve of an ideal class is its Picard invariant. -/
@[simp]
theorem j_picEquivCMCurveClass (hK : Module.finrank ℚ K = 2)
    (hσ : ¬ ComplexEmbedding.IsReal σ) (c : Pic O) :
    (picEquivCMCurveClass hK hσ c).j = IdealClassMonoid.picJInvariant hK hσ c := by
  rw [← CMCurveClass.j_homothetyClass, homothetyClass_picEquivCMCurveClass,
    j_picEquivHomothetyClass]

/-- The curve of an invertible ideal represents its Picard class in the curve dictionary. -/
theorem picEquivCMCurveClass_mkPic (hK : Module.finrank ℚ K = 2)
    (hσ : ¬ ComplexEmbedding.IsReal σ) (I : O.invertibleProperFractionalIdeals) {L : PeriodPair}
    (hL : (L.lattice : Set ℂ) = σ '' (I : FractionalIdeal (nonZeroDivisors O.toSubalgebra) K)) :
    picEquivCMCurveClass hK hσ (O.mkPic I) =
      CMCurveClass.mk (L.toCMCurve
        (leftOrder_lattice_eq_map_of_isProper (O.invertible_isProper I) hL)) := by
  apply CMCurveClass.j_injective
  simp only [j_picEquivCMCurveClass, CMCurveClass.j_mk, PeriodPair.curve_toCMCurve,
    IdealClassMonoid.picJInvariant_mkPic]
  exact jInvariant_eq (O := O) hK hσ ⟨I, I.isUnit.mem_nonZeroDivisors⟩ (L := L) hL

/-- There are exactly `#Pic(O)` isomorphism classes of complex elliptic curves with the
specified multiplier order. -/
theorem natCard_cmCurveClass (hK : Module.finrank ℚ K = 2)
    (hσ : ¬ ComplexEmbedding.IsReal σ) : Nat.card (CMCurveClass O σ) = Nat.card (Pic O) :=
  (Nat.card_congr (picEquivCMCurveClass hK hσ)).symm

section Action

variable [Algebra.IsQuadraticExtension ℚ K] [IsTotallyComplex K]

/-- The ideal-class/curve-class dictionary is equivariant. -/
@[simp]
theorem picEquivCMCurveClass_mul (hK : Module.finrank ℚ K = 2)
    (hσ : ¬ ComplexEmbedding.IsReal σ) (c d : Pic O) :
    picEquivCMCurveClass hK hσ (c * d) = c • picEquivCMCurveClass hK hσ d := by
  apply CMCurveClass.homothetyClassEquiv.injective
  simp

/-- Multiplying a CM period lattice by an invertible ideal realizes the Picard action on
isomorphism classes of its Weierstrass curve. -/
theorem mkPic_smul_cmCurveClass_of_lattice_eq_mul {𝔞 : O.invertibleProperFractionalIdeals}
    {A L L' : PeriodPair}
    (hA : (A.lattice : Set ℂ) = σ '' (𝔞 : FractionalIdeal (nonZeroDivisors O.toSubalgebra) K))
    (hL : L.lattice.leftOrder = O.toSubalgebra.map σ.toIntAlgHom)
    (hL' : L'.lattice.leftOrder = O.toSubalgebra.map σ.toIntAlgHom)
    (hmul : L'.lattice = A.lattice * L.lattice) :
    O.mkPic 𝔞 • CMCurveClass.mk (L.toCMCurve hL) =
      CMCurveClass.mk (L'.toCMCurve hL') := by
  apply CMCurveClass.homothetyClassEquiv.injective
  apply Subtype.ext
  simpa only [CMCurveClass.homothetyClassEquiv_apply, CMCurveClass.homothetyClass_smul,
    CMCurveClass.homothetyClass_mk, PeriodPair.homothetyClass_toCMCurve] using
      coe_mkPic_smul_of_lattice_eq_mul hA hL hmul

end Action

end NumberFieldOrder

end TauCeti.GlobalNumberFields
