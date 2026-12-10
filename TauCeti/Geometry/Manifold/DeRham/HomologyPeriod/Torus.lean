/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Torus.FirstHomology
public import TauCeti.Geometry.Manifold.DeRham.PrescribedPeriods
public import TauCeti.Geometry.Manifold.DeRham.Torus

/-!
# The first de Rham cohomology of a torus

Let `Tⁱ = ∀ i, AddCircle (p i)` be the torus with positive periods `p i`, and let `dt_j` be its
coordinate time forms (`TauCeti.torusTimeForm p j`). The first integral homology of `Tⁱ` is `ℤⁱ`
(`TauCeti.torusFirstHomologyEquiv`), the class of `n` being that of the straight loop
`TauCeti.torusLoop p n` winding `n i` times around the `i`-th circle. The period of `dt_j` on this
class is

`∮_n dt_j = n j * p j`

(`TauCeti.homologyPeriodHom_torusTimeForm_torusFirstHomologyEquiv_symm`). By the de Rham theorem
in degree one (`TauCeti.deRhamCohomology.homologyPeriodEquiv`) a de Rham class of degree one is
the same as a homomorphism `H₁(Tⁱ; ℤ) → ℝ`, and such a homomorphism is the same as its values on
the coordinate circles (`TauCeti.torusFirstHomologyAddMonoidHomEquiv`). So the periods on the
coordinate circles identify

`H¹_dR(Tⁱ) ≃ₗ[ℝ] ℝⁱ` (`TauCeti.deRhamCohomology.torusPeriodEquiv`),

with `[dt_j]` going to `p j` times the `j`-th standard basis vector and the family `v` coming from
the class `∑ j, (v j / p j) [dt_j]`, and **the first Betti number
of the torus `Tⁱ` is the number of circles** (`TauCeti.finrank_deRhamCohomology_torus_one`). For
the two-torus this is `b₁(T²) = 2`.

## Main definitions

* `TauCeti.deRhamCohomology.torusPeriodEquiv p`: the periods on the coordinate circles, a linear
  equivalence `H¹_dR(Tⁱ) ≃ₗ[ℝ] ℝⁱ`.

## Main results

* `TauCeti.homologyPeriodHom_torusFirstHomologyEquiv_symm`: the period of a `1`-form on the class
  of `n ∈ ℤⁱ` is its integral around the straight loop `TauCeti.torusLoop p n`.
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

/-- The period of a `1`-form on the class of `n ∈ ℤⁱ` in the first homology of the torus is its
integral around the straight loop `TauCeti.torusLoop p n`, which winds `n i` times around the
`i`-th circle. -/
theorem homologyPeriodHom_torusFirstHomologyEquiv_symm (hp : ∀ i, p i ≠ 0)
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (φ : RoughForm (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (∀ i, AddCircle (p i)) F 1)
    (n : ι → ℤ) :
    homologyPeriodHom φ ((torusFirstHomologyEquiv p hp).symm n) =
      pathClassIntegral φ (.mk (torusLoop p n)) := by
  rw [torusFirstHomologyEquiv_symm_apply, homologyPeriodHom_loopClass]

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
    (g := (torusFirstHomologyAddMonoidHomEquiv p hp ℝ ℝ).symm (Pi.single j (p j))) fun i ↦ by
      rw [torusFirstHomologyAddMonoidHomEquiv_symm_apply, LinearEquiv.apply_symm_apply,
        homologyPeriodHom_torusFirstHomologyEquiv_symm,
        pathClassIntegral_torusTimeForm_torusLoop_single]
      rcases eq_or_ne j i with rfl | hji
      · simp [Pi.single_apply]
      · simp [Pi.single_apply, hji])
    ((torusFirstHomologyEquiv p hp).symm n)
  rw [h, torusFirstHomologyAddMonoidHomEquiv_symm_apply, LinearEquiv.apply_symm_apply]
  simp [Pi.single_apply]

namespace deRhamCohomology

variable [DecidableEq ι]

/-- **The first de Rham cohomology of a torus.** The periods around the coordinate circles
identify `H¹_dR(Tⁱ)` with `ℝⁱ`: this is the de Rham theorem in degree one
(`TauCeti.deRhamCohomology.homologyPeriodEquiv`) followed by `Hom(H₁(Tⁱ; ℤ), ℝ) ≃ ℝⁱ`
(`TauCeti.torusFirstHomologyAddMonoidHomEquiv`). -/
def torusPeriodEquiv :
    deRhamCohomology (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (∀ i, AddCircle (p i)) 1 ≃ₗ[ℝ]
      (ι → ℝ) :=
  (homologyPeriodEquiv _ _).trans
    (torusFirstHomologyAddMonoidHomEquiv p (fun i ↦ (Fact.out : 0 < p i).ne') ℝ ℝ)

/-- The coordinates of a first de Rham class of the torus are its periods around the coordinate
circles, the classes of the straight loops `TauCeti.torusLoop p (Pi.single i 1)`. -/
@[simp]
theorem torusPeriodEquiv_apply
    (c : deRhamCohomology (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (∀ i, AddCircle (p i)) 1)
    (i : ι) :
    torusPeriodEquiv p c i = homologyPeriod c
      ((torusFirstHomologyEquiv p fun i ↦ (Fact.out : 0 < p i).ne').symm (Pi.single i 1)) := by
  rw [torusPeriodEquiv, LinearEquiv.trans_apply, homologyPeriodEquiv_apply,
    torusFirstHomologyAddMonoidHomEquiv_apply]

/-- The coordinates of the class of a closed `1`-form `φ` are the integrals of `φ` around the
coordinate circles, the straight loops `TauCeti.torusLoop p (Pi.single i 1)`. -/
theorem torusPeriodEquiv_mk_apply
    (φ : closedForms (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (∀ i, AddCircle (p i)) 1) (i : ι) :
    torusPeriodEquiv p (mk _ 1 φ) i =
      pathClassIntegral φ.val.val (.mk (torusLoop p (Pi.single i 1))) := by
  rw [torusPeriodEquiv_apply, homologyPeriod_mk, homologyPeriodHom_torusFirstHomologyEquiv_symm]

/-- The class of the coordinate time form `dt_j` goes to `p j` times the `j`-th standard basis
vector. -/
@[simp]
theorem torusPeriodEquiv_mk_torusTimeClosedForm (j : ι) :
    torusPeriodEquiv p (mk _ 1 (torusTimeClosedForm p j)) = Pi.single j (p j) := by
  funext i
  rw [torusPeriodEquiv_apply, homologyPeriod_mk,
    coe_torusTimeClosedForm, homologyPeriodHom_torusTimeForm_torusFirstHomologyEquiv_symm]
  rcases eq_or_ne i j with rfl | hij
  · simp
  · simp [hij]

/-- The class with periods `v` around the coordinate circles is `∑ j, (v j / p j) [dt_j]`. -/
@[simp]
theorem torusPeriodEquiv_symm_apply (v : ι → ℝ) :
    (torusPeriodEquiv p).symm v = ∑ j, (v j / p j) • mk _ 1 (torusTimeClosedForm p j) := by
  rw [LinearEquiv.symm_apply_eq]
  funext i
  simp [homologyPeriodHom_torusTimeForm_torusFirstHomologyEquiv_symm, Pi.single_apply,
    div_mul_cancel₀ _ (Fact.out : 0 < p i).ne']

end deRhamCohomology

/-- **The first Betti number of a torus is the number of its circles.** -/
theorem finrank_deRhamCohomology_torus_one :
    Module.finrank ℝ
        (deRhamCohomology (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (∀ i, AddCircle (p i)) 1) =
      Fintype.card ι := by
  classical
  rw [(deRhamCohomology.torusPeriodEquiv p).finrank_eq, Module.finrank_fintype_fun_eq_card]

end TauCeti
