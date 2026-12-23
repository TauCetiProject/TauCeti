/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.Isogeny
public import TauCeti.NumberTheory.ComplexMultiplication.Ideal.Lattice
import TauCeti.Analysis.SpecialFunctions.Elliptic.LatticeClassification
import TauCeti.NumberTheory.ComplexMultiplication.LatticeClass

/-!
# Principal rescalings of CM ideal curves

For a fixed complex embedding, multiplication by a nonzero field element taking
one fractional ideal to another induces an isomorphism of their Weierstrass curves.
Every degree-one isogeny between these curves arises uniquely in this way.
This describes the possible maps at each end of a diagram of ideal isogenies.

## References

* B. H. Gross, *Heegner points on X₀(N)*, in *Modular forms (Durham, 1983)*,
  Ellis Horwood, 1984, §§I.1–I.2.
-/

public noncomputable section

open TauCeti.Isogeny FractionalIdeal

namespace TauCeti.GlobalNumberFields.NumberFieldOrder

variable {K : Type*} [Field K] [NumberField K] {O : NumberFieldOrder K}
  {σ : K →+* ℂ} {I J : FractionalIdeal (nonZeroDivisors O.toSubalgebra) K}
  {L M : PeriodPair}
  (hL : (L.lattice : Set ℂ) = σ '' I) (hM : (M.lattice : Set ℂ) = σ '' J)
  (x : Kˣ) (hx : spanSingleton (nonZeroDivisors O.toSubalgebra) (x : K) * I = J)

/-- The canonical isomorphism of ideal curves induced by a principal rescaling `J = x I`. -/
def idealHomothety : TauCeti.Isogeny L.weierstrassCurve.toAffine M.weierstrassCurve.toAffine :=
  PeriodPair.scalarIsogeny (Units.map σ.toMonoidHom x) fun z hz ↦ by
    rwa [lattice_eq_smul_of_spanSingleton_mul hL hM x hx, PeriodPair.mul_mem_lattice_smul_iff]

/-- The scalar of a principal rescaling is the image of its generator. -/
theorem idealHomothety_def :
    idealHomothety hL hM x hx = PeriodPair.scalarIsogeny (Units.map σ.toMonoidHom x)
      (fun z hz ↦ by
        rwa [lattice_eq_smul_of_spanSingleton_mul hL hM x hx,
          PeriodPair.mul_mem_lattice_smul_iff]) :=
  (rfl)

/-- On uniformizing parameters the isomorphism is multiplication by `σ x`. -/
@[simp]
theorem toPointHom_idealHomothety_weierstrassPoint (z : ℂ) :
    (idealHomothety hL hM x hx).toPointHom (L.weierstrassPoint z) =
      M.weierstrassPoint (σ x * z) := by
  simp [idealHomothety_def]

/-- A principal rescaling is an isomorphism. -/
@[simp]
theorem degree_idealHomothety : (idealHomothety hL hM x hx).degree = 1 := by
  rw [idealHomothety_def, PeriodPair.degree_scalarIsogeny,
    lattice_eq_smul_of_spanSingleton_mul hL hM x hx, AddSubgroup.relIndex_self]

/-- Rescaling by one on the same lattice presentation is the identity. -/
@[simp]
theorem idealHomothety_one :
    idealHomothety hL hL 1 (by simp) = TauCeti.Isogeny.id L.weierstrassCurve.toAffine := by
  simp [idealHomothety_def]

/-- Composition of principal rescalings multiplies the two generators. -/
@[simp]
theorem idealHomothety_comp {P : PeriodPair}
    {A : FractionalIdeal (nonZeroDivisors O.toSubalgebra) K}
    (hP : (P.lattice : Set ℂ) = σ '' A) (y : Kˣ)
    (hy : spanSingleton (nonZeroDivisors O.toSubalgebra) (y : K) * J = A) :
    (idealHomothety hM hP y hy).comp (idealHomothety hL hM x hx) =
      idealHomothety hL hP (y * x) (by rw [Units.val_mul, map_mul, mul_assoc, hx, hy]) := by
  simp [idealHomothety_def]

/-- Principal rescalings between fixed ideal curves determine their generators. -/
@[simp]
theorem idealHomothety_inj {y : Kˣ}
    (hy : spanSingleton (nonZeroDivisors O.toSubalgebra) (y : K) * I = J) :
    idealHomothety hL hM x hx = idealHomothety hL hM y hy ↔ x = y := by
  rw [idealHomothety_def, idealHomothety_def, PeriodPair.scalarIsogeny_inj]
  exact (Units.map_injective (f := σ.toMonoidHom) σ.injective).eq_iff

/-- **Isomorphisms of ideal curves are principal rescalings.** The two lattices are
oriented by the same embedding, so the rescaling comes from the field. -/
theorem exists_idealHomothety_eq_of_degree_eq_one
    (f : TauCeti.Isogeny L.weierstrassCurve.toAffine M.weierstrassCurve.toAffine)
    (hf : f.degree = 1) :
    ∃ (a : Kˣ) (ha : spanSingleton (nonZeroDivisors O.toSubalgebra) (a : K) * I = J),
      idealHomothety hL hM a ha = f := by
  obtain ⟨C, hC, rfl⟩ := exists_variableChangeIsogeny_eq_of_degree_eq_one f hf
  obtain ⟨a, ha, hIJ⟩ := exists_eq_spanSingleton_mul_of_lattice_eq_smul hL hM C.u
    (PeriodPair.lattice_eq_smul_of_variableChange_smul_eq hC)
  refine ⟨a, hIJ, ?_⟩
  rw [idealHomothety_def, PeriodPair.variableChangeIsogeny_eq_scalarIsogeny hC,
    PeriodPair.scalarIsogeny_inj]
  exact Units.ext ha

end TauCeti.GlobalNumberFields.NumberFieldOrder
