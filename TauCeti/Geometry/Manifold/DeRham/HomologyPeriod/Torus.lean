/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Torus.FirstHomology
public import TauCeti.Geometry.Manifold.DeRham.HomologyPeriod
public import TauCeti.Geometry.Manifold.DeRham.Torus

/-!
# The first de Rham cohomology of a torus

Let `Tⁱ = ∀ i, AddCircle (p i)` be the torus with positive periods `p i`, and let `dt_j` be its
coordinate time forms (`TauCeti.torusTimeForm p j`). The first integral homology of `Tⁱ` is `ℤⁱ`
(`TauCeti.torusFirstHomologyEquiv`), the class of `n` being that of the straight loop
`TauCeti.torusLoop p n` winding `n i` times around the `i`-th circle. The period of `dt_j` on this
class is

`∮_n dt_j = n j * p j`

(`TauCeti.homologyPeriodHom_torusTimeForm_torusFirstHomologyEquiv_symm`). A de Rham class of degree
one is determined by its periods on first homology
(`TauCeti.deRhamCohomology.homologyPeriod_injective`), hence by its periods on the coordinate
circles, and the classes `∑ j, (v j / p j) [dt_j]` realize every family `v` of periods. So the
periods on the coordinate circles identify

`H¹_dR(Tⁱ) ≃ₗ[ℝ] ℝⁱ` (`TauCeti.deRhamCohomology.torusPeriodEquiv`),

with `[dt_j]` going to `p j` times the `j`-th standard basis vector, and **the first Betti number
of the torus `Tⁱ` is the number of circles** (`TauCeti.finrank_deRhamCohomology_torus_one`). For
the two-torus this is `b₁(T²) = 2`.

## Main definitions

* `TauCeti.deRhamCohomology.torusPeriodEquiv p`: the periods on the coordinate circles, a linear
  equivalence `H¹_dR(Tⁱ) ≃ₗ[ℝ] ℝⁱ`.

## Main results

* `TauCeti.pathClassIntegral_torusTimeForm_torusLoop_single`: the integral of `dt_j` around the
  `i`-th coordinate circle is `p i` if `i = j` and `0` otherwise.
* `TauCeti.homologyPeriodHom_torusTimeForm_torusFirstHomologyEquiv_symm`: the period of `dt_j` on
  the class of `n` is `n j * p j`.
* `TauCeti.deRhamCohomology.torusPeriodEquiv_mk_torusTimeClosedForm`: the class `[dt_j]` has
  periods `p j` around the `j`-th circle and `0` around the others.
* `TauCeti.deRhamCohomology.torusPeriodEquiv_symm_apply`: the class with periods `v` is
  `∑ j, (v j / p j) [dt_j]`.
* `TauCeti.finrank_deRhamCohomology_torus_one`: `dim H¹_dR(Tⁱ)` is the number of circles.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, second edition, Graduate Texts in
  Mathematics 218, Springer, 2013, Chapter 17 (de Rham cohomology of the torus) and Chapter 18
  (the de Rham theorem).
-/

public section

noncomputable section

open CategoryTheory Function TauCeti.HurewiczOne
open scoped Manifold ContDiff

namespace TauCeti

variable {ι : Type} [Fintype ι] (p : ι → ℝ) [∀ i, Fact (0 < p i)]

/-- **The integral of a coordinate time form around a coordinate circle.** Around the straight
loop `TauCeti.torusLoop p (Pi.single i 1)`, which winds once around the `i`-th circle of the
torus, the coordinate time form `dt_j` integrates to `p i` when `j = i` and to `0` otherwise. -/
theorem pathClassIntegral_torusTimeForm_torusLoop_single [DecidableEq ι] (i j : ι) :
    pathClassIntegral (torusTimeForm p j).val (.mk (torusLoop p (Pi.single i 1))) =
      Pi.single (M := fun _ ↦ ℝ) i (p i) j := by
  have hφ := (torusTimeForm p j).isSmoothForm
  have hclosed : mextDeriv (torusTimeForm p j).val = 0 :=
    (SmoothForm.isClosed_def _).1 (isClosed_torusTimeForm p j)
  -- The coordinate circle through `0`, run at speed `p i`.
  have hc : ContMDiff 𝓘(ℝ, ℝ) (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) 1
      (fun t : ℝ ↦ update (0 : ∀ i, AddCircle (p i)) i (t : AddCircle (p i))) :=
    (contMDiff_update _ i).comp (AddCircle.contMDiff_coe (p i) 1)
  rw [pathClassIntegral_mk_eq_pathIntegral (hφ.of_le (by simp)) hclosed
      (c := fun t ↦ update (0 : ∀ i, AddCircle (p i)) i ((p i * t + 0 : ℝ) : AddCircle (p i)))
      (hc.comp ((contMDiff_id.const_smul (p i)).add contMDiff_const)) fun t ↦ ?_,
    pathIntegral_comp_mul_add (hφ.of_le (by simp)) hc]
  · rcases eq_or_ne j i with rfl | hji
    · simp
    · simp [pathIntegral_torusTimeForm_update_of_ne p _ hji, hji]
  · funext k
    rcases eq_or_ne k i with rfl | hki
    · simp [mul_comm]
    · simp [hki]

/-- **The periods of a coordinate time form.** The period of `dt_j` on the class of `n ∈ ℤⁱ` in
the first homology of the torus, the class of the straight loop `TauCeti.torusLoop p n`, is
`n j * p j`. -/
theorem homologyPeriodHom_torusTimeForm_torusFirstHomologyEquiv_symm (hp : ∀ i, p i ≠ 0)
    (n : ι → ℤ) (j : ι) :
    homologyPeriodHom (torusTimeForm p j).val ((torusFirstHomologyEquiv p hp).symm n) =
      n j * p j := by
  classical
  -- Both sides are additive in `n`; compare them on the coordinate circles.
  have h := DFunLike.congr_fun (torusFirstHomology_addMonoidHom_ext p hp
    (f := homologyPeriodHom (torusTimeForm p j).val)
    (g := (torusFirstHomologyAddMonoidHomEquiv p hp ℝ).symm (Pi.single j (p j))) fun i ↦ by
      rw [torusFirstHomologyAddMonoidHomEquiv_symm_apply, LinearEquiv.apply_symm_apply,
        torusFirstHomologyEquiv_symm_apply, homologyPeriodHom_loopClass,
        pathClassIntegral_torusTimeForm_torusLoop_single]
      rcases eq_or_ne j i with rfl | hji
      · simp [Pi.single_apply]
      · simp [Pi.single_apply, hji])
    ((torusFirstHomologyEquiv p hp).symm n)
  rw [h, torusFirstHomologyAddMonoidHomEquiv_symm_apply, LinearEquiv.apply_symm_apply]
  simp [Pi.single_apply]

namespace deRhamCohomology

variable [DecidableEq ι]

/-- The periods of a first de Rham class of the torus around its coordinate circles. -/
private def torusPeriods :
    deRhamCohomology (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (∀ i, AddCircle (p i)) 1 →ₗ[ℝ]
      (ι → ℝ) where
  toFun c i :=
    homologyPeriod c ((torusFirstHomologyEquiv p fun i ↦ (Fact.out : 0 < p i).ne').symm
      (Pi.single i 1))
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

private theorem torusPeriods_apply
    (c : deRhamCohomology (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (∀ i, AddCircle (p i)) 1)
    (i : ι) (hp : ∀ i, p i ≠ 0) :
    torusPeriods p c i = homologyPeriod c ((torusFirstHomologyEquiv p hp).symm (Pi.single i 1)) :=
  (rfl)

/-- The class `[dt_j]` has period `p j` around the `j`-th circle and `0` around the others. -/
private theorem torusPeriods_mk_torusTimeClosedForm (j : ι) :
    torusPeriods p (mk _ 1 (torusTimeClosedForm p j)) = Pi.single j (p j) := by
  funext i
  rw [torusPeriods_apply p _ i fun i ↦ (Fact.out : 0 < p i).ne', homologyPeriod_mk,
    coe_torusTimeClosedForm, homologyPeriodHom_torusTimeForm_torusFirstHomologyEquiv_symm]
  rcases eq_or_ne i j with rfl | hij
  · simp
  · simp [hij]

private theorem torusPeriods_bijective : Bijective (torusPeriods p) := by
  have hp : ∀ i, p i ≠ 0 := fun i ↦ (Fact.out : 0 < p i).ne'
  refine ⟨(injective_iff_map_eq_zero _).2 fun c hc ↦ homologyPeriod_injective ?_, fun v ↦ ?_⟩
  · -- The periods of `c` vanish on the coordinate circles, hence on all of `H₁(Tⁱ; ℤ)`.
    rw [map_zero]
    exact torusFirstHomology_addMonoidHom_ext p hp fun i ↦ by
      simpa [torusPeriods_apply p c i hp] using congr_fun hc i
  · -- The class `∑ j, (v j / p j) [dt_j]` has the periods `v`.
    refine ⟨∑ j, (v j / p j) • mk _ 1 (torusTimeClosedForm p j), ?_⟩
    funext i
    simp [map_sum, torusPeriods_mk_torusTimeClosedForm, Pi.single_apply, div_mul_cancel₀ _ (hp i)]

/-- **The first de Rham cohomology of a torus.** The periods around the coordinate circles
identify `H¹_dR(Tⁱ)` with `ℝⁱ`. -/
def torusPeriodEquiv :
    deRhamCohomology (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (∀ i, AddCircle (p i)) 1 ≃ₗ[ℝ]
      (ι → ℝ) :=
  LinearEquiv.ofBijective (torusPeriods p) (torusPeriods_bijective p)

/-- The coordinates of a first de Rham class of the torus are its periods around the coordinate
circles, the classes of the straight loops `TauCeti.torusLoop p (Pi.single i 1)`. -/
theorem torusPeriodEquiv_apply (hp : ∀ i, p i ≠ 0)
    (c : deRhamCohomology (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (∀ i, AddCircle (p i)) 1)
    (i : ι) :
    torusPeriodEquiv p c i =
      homologyPeriod c ((torusFirstHomologyEquiv p hp).symm (Pi.single i 1)) :=
  (rfl)

/-- The class of the coordinate time form `dt_j` goes to `p j` times the `j`-th standard basis
vector. -/
@[simp]
theorem torusPeriodEquiv_mk_torusTimeClosedForm (j : ι) :
    torusPeriodEquiv p (mk _ 1 (torusTimeClosedForm p j)) = Pi.single j (p j) :=
  torusPeriods_mk_torusTimeClosedForm p j

/-- The class with periods `v` around the coordinate circles is `∑ j, (v j / p j) [dt_j]`. -/
theorem torusPeriodEquiv_symm_apply (v : ι → ℝ) :
    (torusPeriodEquiv p).symm v = ∑ j, (v j / p j) • mk _ 1 (torusTimeClosedForm p j) := by
  rw [LinearEquiv.symm_apply_eq]
  funext i
  simp [Pi.single_apply, div_mul_cancel₀ _ (Fact.out : 0 < p i).ne']

end deRhamCohomology

/-- **The first Betti number of a torus is the number of its circles.** -/
theorem finrank_deRhamCohomology_torus_one :
    Module.finrank ℝ
        (deRhamCohomology (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (∀ i, AddCircle (p i)) 1) =
      Fintype.card ι := by
  classical
  rw [(deRhamCohomology.torusPeriodEquiv p).finrank_eq, Module.finrank_fintype_fun_eq_card]

end TauCeti
