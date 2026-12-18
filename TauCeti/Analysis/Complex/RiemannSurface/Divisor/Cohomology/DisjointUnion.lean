/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Divisor.Cohomology.Map
public import TauCeti.Analysis.Complex.RiemannSurface.Divisor.RiemannRoch
public import TauCeti.Analysis.Complex.RiemannSurface.Divisor.Sheaf.DisjointUnion
public import TauCeti.Topology.Sheaves.Cech.ClosedEmbedding
public import TauCeti.Geometry.Manifold.Instances.Sigma
import TauCeti.Analysis.Complex.RiemannSurface.Divisor.Sheaf.Sigma
import TauCeti.Topology.Sheaves.Cech.DisjointUnion

/-!
# Divisor cohomology on a disjoint union

For a divisor `D` on `X ⊕ Y`, restriction to `Y` splits in every degree of Čech cohomology.
The splitting extends sections by zero on `X`. It works for arbitrary coefficients of `D` on
both summands because the preferred charts on `Y` compute the same meromorphic orders before
and after the inclusion.

If `D` is supported on `X`, this exhibits `H¹(Y, 𝒪)` as a summand of `H¹(X ⊕ Y, 𝒪(D))`.
In particular, if `Y` has positive analytic genus, no multiple of a point of `X` kills
first cohomology. This is why a high-twist vanishing theorem needs a divisor meeting
every component.

For an arbitrary disjoint union, vanishing of first cohomology on every summand
implies vanishing on the union by `subsingleton_divisorCechCohomology_one_sigma`.

## Main declarations

* `TauCeti.RiemannSurface.divisorSheafInrRetract` splits restriction of the divisor
  presheaf along `Sum.inr`.
* `TauCeti.RiemannSurface.divisorCechCohomologyInrRetract` gives the induced splitting
  in all degrees, with retraction the Čech pullback along `Sum.inr`.
* `TauCeti.RiemannSurface.finrank_range_holomorphicCechCohomologyInrRetract` computes
  the `Module.finrank` of the summand for a divisor missing `Y`. This equals the analytic genus
  of `Y`, with both finranks zero when its first structure-sheaf cohomology is infinite-dimensional.
* `TauCeti.RiemannSurface.nontrivial_divisorCechCohomology_one_of_inr_eq_zero`
  gives nonvanishing for any divisor supported on `X` when `Y` has positive genus.
* `TauCeti.RiemannSurface.nontrivial_divisorCechCohomology_one_nsmul_ofPoint_inl`
  gives persistent nonvanishing for a point divisor on `X`.

## References

* O. Forster, *Lectures on Riemann Surfaces*, §16 (divisor sheaves and analytic genus).
-/

public noncomputable section

open CategoryTheory Filter Opposite TopologicalSpace Topology
open TauCeti.Topology TauCeti.AlgebraicGeometry
open scoped Manifold

namespace TauCeti.RiemannSurface

section

variable {ι : Type} {X : ι → Type} [∀ i, TopologicalSpace (X i)] [∀ i, ChartedSpace ℂ (X i)]

/-- If the restriction of a divisor to each summand has vanishing first cohomology,
so does the divisor on the disjoint union. -/
theorem subsingleton_divisorCechCohomology_one_sigma {A : WeilDivisor (Σ i, X i)}
    (h : ∀ i, Subsingleton (divisorCechCohomology
      (WeilDivisor.pullback (f := Sigma.mk i) sigma_mk_injective A) 1)) :
    Subsingleton (divisorCechCohomology A 1) :=
  ModuleCat.isZero_iff_subsingleton.mp <|
    isZero_cechCohomology_one_sigma (divisorSheaf A) fun i ↦
      (ModuleCat.isZero_iff_subsingleton.mpr (h i)).of_iso
        ((cechCohomology (TopCat.of (X i)) (ModuleCat.{0} ℂ) 1).mapIso
          (divisorSheafSigmaRestrictIso A i))

end

variable {X Y : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] (D : WeilDivisor (X ⊕ Y))

/-- In every degree, restriction to `Y` exhibits the cohomology of the restricted divisor
as a retract of the cohomology of `D`. This also applies when `Y` is empty. -/
def divisorCechCohomologyInrRetract (n : ℕ) :
    Retract (divisorCechCohomology (WeilDivisor.pullback Sum.inr_injective D) n)
      (divisorCechCohomology D n) :=
  let e := cechCohomologyPushforwardIsoOfSheaf
    (f := (TopCat.binaryCofan (TopCat.of X) (TopCat.of Y)).inr)
    IsEmbedding.inr.isInducing isClosed_range_inr n
    (divisorSheaf (WeilDivisor.pullback Sum.inr_injective D))
  (Retract.ofIso e.symm).trans
    ((divisorSheafInrRetract D).map
      (cechCohomology (TopCat.of (X ⊕ Y)) (ModuleCat.{0} ℂ) n))

/-- The inclusion is induced by extension by zero via the comparison with the cohomology
of the pushforward. -/
theorem divisorCechCohomologyInrRetract_i (n : ℕ) :
    (divisorCechCohomologyInrRetract D n).i =
      (cechCohomologyPushforwardIsoOfSheaf
        (f := (TopCat.binaryCofan (TopCat.of X) (TopCat.of Y)).inr)
        IsEmbedding.inr.isInducing isClosed_range_inr n
        (divisorSheaf (WeilDivisor.pullback Sum.inr_injective D))).inv ≫
      (cechCohomology (TopCat.of (X ⊕ Y)) (ModuleCat.{0} ℂ) n).map
        (divisorSheafInrRetract D).i := by
  simp only [divisorCechCohomologyInrRetract, Retract.trans, Retract.map, Retract.ofIso,
    Iso.symm_hom]

/-- The retraction is the Čech pullback along the inclusion, with coefficients given
by restriction of sections. -/
theorem divisorCechCohomologyInrRetract_r (n : ℕ) :
    (divisorCechCohomologyInrRetract D n).r =
      TopCat.Hom.cechCohomologyPullback (TopCat.binaryCofan (TopCat.of X) (TopCat.of Y)).inr n
        (divisorSheafInrRetract D).r := by
  simp only [divisorCechCohomologyInrRetract, Retract.trans, Retract.map, Retract.ofIso,
    Iso.symm_inv]
  erw [cechCohomologyPushforwardIsoOfSheaf_hom]
  refine (TopCat.Hom.cechCohomologyPullback_naturality
    (TopCat.binaryCofan (TopCat.of X) (TopCat.of Y)).inr n
    (divisorSheafInrRetract D).r (𝟙 _) (divisorSheafInrRetract D).r (𝟙 _) (by simp)).trans ?_
  rw [(cechCohomology (TopCat.of Y) (ModuleCat.{0} ℂ) n).map_id, Category.comp_id]

/-- Extension from an empty right summand is zero in every degree. -/
@[simp]
theorem divisorCechCohomologyInrRetract_i_of_isEmpty [IsEmpty Y] (n : ℕ) :
    (divisorCechCohomologyInrRetract D n).i = 0 :=
  (isZero_cechCohomology_obj_of_isEmpty (TopCat.of Y) (ModuleCat.{0} ℂ) n
    (divisorSheaf (WeilDivisor.pullback Sum.inr_injective D)).obj).eq_of_src _ _

/-- Restriction to an empty right summand is zero in every degree. -/
@[simp]
theorem divisorCechCohomologyInrRetract_r_of_isEmpty [IsEmpty Y] (n : ℕ) :
    (divisorCechCohomologyInrRetract D n).r = 0 :=
  (isZero_cechCohomology_obj_of_isEmpty (TopCat.of Y) (ModuleCat.{0} ℂ) n
    (divisorSheaf (WeilDivisor.pullback Sum.inr_injective D)).obj).eq_of_tgt _ _

variable {D} {E : WeilDivisor (X ⊕ Y)}

/-- The split injection on Čech cohomology is natural under divisor inclusions. -/
theorem divisorCechCohomologyInrRetract_i_naturality (h : D ≤ E) (n : ℕ) :
    divisorCechCohomologyMapOfLE h n ∘ₗ (divisorCechCohomologyInrRetract D n).i.hom =
      (divisorCechCohomologyInrRetract E n).i.hom ∘ₗ
        divisorCechCohomologyMapOfLE (WeilDivisor.pullback_mono Sum.inr_injective h) n := by
  rw [divisorCechCohomologyMapOfLE_def, divisorCechCohomologyMapOfLE_def,
    ← ModuleCat.hom_comp, ← ModuleCat.hom_comp]
  apply congrArg ModuleCat.Hom.hom
  erw [divisorCechCohomologyInrRetract_i, divisorCechCohomologyInrRetract_i, Category.assoc,
    ← Functor.map_comp, divisorSheafInrRetract_i_naturality, Functor.map_comp]
  exact (cechCohomologyPushforwardIsoOfSheaf_inv_naturality_assoc _ _ n _ _ _).symm

/-- The Čech retraction is natural under divisor inclusions. -/
theorem divisorCechCohomologyInrRetract_r_naturality (h : D ≤ E) (n : ℕ) :
    (divisorCechCohomologyInrRetract E n).r.hom ∘ₗ divisorCechCohomologyMapOfLE h n =
      divisorCechCohomologyMapOfLE (WeilDivisor.pullback_mono Sum.inr_injective h) n ∘ₗ
      (divisorCechCohomologyInrRetract D n).r.hom := by
  rw [divisorCechCohomologyMapOfLE_def, divisorCechCohomologyMapOfLE_def,
    ← ModuleCat.hom_comp, ← ModuleCat.hom_comp, divisorCechCohomologyInrRetract_r,
    divisorCechCohomologyInrRetract_r]
  exact congrArg ModuleCat.Hom.hom
    (TopCat.Hom.cechCohomologyPullback_naturality
      (TopCat.binaryCofan (TopCat.of X) (TopCat.of Y)).inr n _ _ _ _
      (divisorSheafInrRetract_r_naturality h))

/-- If `D` misses the right summand, the cohomology of its structure sheaf splits off. -/
def holomorphicCechCohomologyInrRetract (hD : ∀ y, D (.inr y) = 0) (n : ℕ) :
    Retract ((cechCohomology (TopCat.of Y) (ModuleCat.{0} ℂ) n).obj
      (holomorphicStructureSheafModules 𝓘(ℂ) Y).obj) (divisorCechCohomology D n) :=
  (Retract.ofIso (divisorCechCohomologyZeroIso Y n).symm).trans
    ((Retract.ofIso (eqToIso
      (congrArg (fun E ↦ divisorCechCohomology E n)
        ((WeilDivisor.pullback_eq_zero_iff Sum.inr_injective).mpr hD)).symm)).trans
      (divisorCechCohomologyInrRetract D n))

/-- The inclusion first identifies structure-sheaf cohomology with zero-divisor cohomology,
then uses the inclusion for the restricted divisor. -/
theorem holomorphicCechCohomologyInrRetract_i (hD : ∀ y, D (.inr y) = 0) (n : ℕ) :
    (holomorphicCechCohomologyInrRetract hD n).i =
      (divisorCechCohomologyZeroIso Y n).inv ≫
        eqToHom (congrArg (fun E ↦ divisorCechCohomology E n)
          ((WeilDivisor.pullback_eq_zero_iff Sum.inr_injective).mpr hD)).symm ≫
          (divisorCechCohomologyInrRetract D n).i := by
  simp only [holomorphicCechCohomologyInrRetract, Retract.trans_i, Retract.ofIso, Iso.symm_hom,
    eqToIso.hom]

/-- The retraction restricts to the right summand and identifies its zero-divisor
cohomology with structure-sheaf cohomology. -/
theorem holomorphicCechCohomologyInrRetract_r (hD : ∀ y, D (.inr y) = 0) (n : ℕ) :
    (holomorphicCechCohomologyInrRetract hD n).r =
      (divisorCechCohomologyInrRetract D n).r ≫
        eqToHom (congrArg (fun E ↦ divisorCechCohomology E n)
          ((WeilDivisor.pullback_eq_zero_iff Sum.inr_injective).mpr hD)) ≫
          (divisorCechCohomologyZeroIso Y n).hom := by
  simp only [holomorphicCechCohomologyInrRetract, Retract.trans_r, Retract.ofIso, Iso.symm_inv,
    eqToIso.inv, Category.assoc]

/-- The `Module.finrank` of the image from the missed summand equals its analytic genus. Both
finranks are zero when the first cohomology of its structure sheaf is infinite-dimensional. -/
@[simp]
theorem finrank_range_holomorphicCechCohomologyInrRetract (hD : ∀ y, D (.inr y) = 0) :
    Module.finrank ℂ (holomorphicCechCohomologyInrRetract hD 1).i.hom.range = analyticGenus Y := by
  rw [analyticGenus_def]
  exact LinearMap.finrank_range_of_inj
    ((ModuleCat.mono_iff_injective (holomorphicCechCohomologyInrRetract hD 1).i).mp inferInstance)

/-- If a divisor misses a summand of positive analytic genus, its first cohomology
is nontrivial. -/
theorem nontrivial_divisorCechCohomology_one_of_inr_eq_zero (hD : ∀ y, D (.inr y) = 0)
    (hY : 0 < analyticGenus Y) : Nontrivial (divisorCechCohomology D 1) := by
  rw [analyticGenus_def] at hY
  have := Module.nontrivial_of_finrank_pos hY
  exact ((ModuleCat.mono_iff_injective (holomorphicCechCohomologyInrRetract hD 1).i).mp
    inferInstance).nontrivial

/-- If the right summand has positive analytic genus, the first cohomology of every
nonnegative multiple of a point divisor on the left summand is nontrivial. -/
theorem nontrivial_divisorCechCohomology_one_nsmul_ofPoint_inl (x : X) (n : ℕ)
    (hY : 0 < analyticGenus Y) :
    Nontrivial (divisorCechCohomology (n • WeilDivisor.ofPoint (Sum.inl x : X ⊕ Y)) 1) := by
  refine nontrivial_divisorCechCohomology_one_of_inr_eq_zero (fun y ↦ ?_) hY
  rw [← WeilDivisor.coeff_eq_apply, WeilDivisor.coeff_nsmul,
    WeilDivisor.coeff_ofPoint_of_ne Sum.inr_ne_inl, mul_zero]

end TauCeti.RiemannSurface
