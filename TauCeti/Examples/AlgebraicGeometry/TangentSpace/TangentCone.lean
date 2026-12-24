/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Scheme.Normal
public import TauCeti.AlgebraicGeometry.TangentSpace.FormalCurve.TangentCone
public import TauCeti.Examples.AlgebraicGeometry.TangentSpace.FormalCurve
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import TauCeti.Algebra.Squarefree
import TauCeti.RingTheory.MvPolynomial.Ideal

/-!
# A tangent cone obstruction on a reduced surface

At the origin of `x² + xyz = 0`, the two components `x = 0` and `x + yz = 0` have a
common tangent plane. The surface is reduced, but its tangent cone has a nonzero
square-zero linear form. Its rational points are precisely the plane `x = 0`, and
each is the derivative of a line. Thus the curve span has dimension two inside a
three-dimensional tangent space, over any field.

This continues the computation in `TauCeti.Examples.AlgebraicGeometry.TangentSpace.FormalCurve`.

## References

* M. Kisin, G. Pappas, R. Zhou, *Integral models of Shimura varieties with parahoric
  level structure, II*, Forum of Mathematics, Pi 14 (2026), e14, Remark 4.1.5.
-/

public section

open AlgebraicGeometry TauCeti.AlgebraicGeometry IsLocalRing

universe u

namespace TauCeti.FormalCurveExamples

variable (k : Type u) [Field k]

local notation "S" => Spec (CommRingCat.of (HypersurfaceRing (surface k)))
local notation "o" => AlgHom.kernelPoint (surfaceOrigin k)
local notation "d" => AlgHom.kernelPointDifferential (surfaceOrigin k)
local notation "T" => Module.Dual k (ZariskiCotangentSpace S o)

/-- The polynomial cuts out a reduced scheme, in all characteristics. -/
theorem isReduced_surface : AlgebraicGeometry.IsReduced S := by
  apply (affine_isReduced_iff _).mpr
  apply (Ideal.isRadical_iff_quotient_reduced (Ideal.span {surface k})).mp
  apply isRadical_iff_span_singleton.mp
  apply Squarefree.isRadical
  let e := MvPolynomial.finSuccEquiv k 2
  let b := (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) k)
  -- Express the last two indices as successors for the coordinate formulas of finSuccEquiv.
  have he : e (surface k) = Polynomial.X * (Polynomial.X - Polynomial.C (-b)) := by
    simp only [e, surface, map_add, map_mul, map_pow, MvPolynomial.finSuccEquiv_X_zero,
      show (1 : Fin 3) = (0 : Fin 2).succ from rfl,
      show (2 : Fin 3) = (1 : Fin 2).succ from rfl, MvPolynomial.finSuccEquiv_X_succ,
      b, map_neg]
    ring
  rw [← TauCeti.squarefree_map_iff e, he, squarefree_mul_iff]
  refine ⟨Polynomial.irreducible_X.isRelPrime_iff_not_dvd.mpr ?_,
    Polynomial.irreducible_X.squarefree, (Polynomial.prime_X_sub_C _).irreducible.squarefree⟩
  simp [Polynomial.X_dvd_iff, b, MvPolynomial.X_ne_zero]

private theorem surface_relation :
    coord (surface k) 0 ^ 2 + coord (surface k) 0 * coord (surface k) 1 *
      coord (surface k) 2 = 0 := by
  simpa only [surface, map_add, map_mul, map_pow] using Ideal.Quotient.mk_singleton_self (surface k)

/-- The differential of the first coordinate is nonzero in the cotangent space. -/
@[simp]
theorem surface_dx_ne_zero : d (coord _ 0) ≠ 0 := by
  intro h
  exact formalCurveSpan_surface_ne_top k ((Submodule.eq_top_iff').mpr fun v ↦
    (mem_formalCurveSpan_surface_iff k).mpr (by rw [h, map_zero]))

/-- Both factors vanish at the origin and have the same nonzero differential, so
their germs are nonzero zero divisors. -/
theorem not_isDomain_stalk_surface : ¬ IsDomain ((S).presheaf.stalk o) := by
  intro h
  let g := StructureSheaf.toStalkAlgHom k (.of (HypersurfaceRing (surface k))) o
  have hg {a} (ha : surfaceOrigin k a = 0) (hda : d a ≠ 0) : g a ≠ 0 := by
    intro hz
    apply hda
    rw [AlgHom.kernelPointDifferential_apply, Ideal.toCotangent_eq_zero]
    dsimp only [g] at hz
    simp [ha, hz]
  have hmul : g (coord _ 0) * g (coord _ 0 + coord _ 1 * coord _ 2) = 0 := by
    rw [← map_mul, mul_add, ← pow_two, ← mul_assoc, surface_relation, map_zero]
  refine mul_ne_zero (hg (by simp) (surface_dx_ne_zero k)) (hg ?_ ?_) hmul
  · simp
  · simp [AlgHom.kernelPointDifferential_mul]

/-- The reduced surface is reducible. -/
theorem not_irreducibleSpace_surface : ¬ IrreducibleSpace S := by
  intro h
  have : AlgebraicGeometry.IsIntegral S :=
    (isIntegral_iff_irreducibleSpace_and_isReduced _).mpr ⟨h, isReduced_surface k⟩
  exact not_isDomain_stalk_surface k inferInstance

/-- The surface fails normality at the origin. -/
theorem not_isNormalScheme_surface : ¬ IsNormalScheme S := by
  intro h
  exact not_isDomain_stalk_surface k inferInstance

/-- The degree-one class of `x` has square zero in the tangent cone because `x² = -xyz`. -/
@[simp]
theorem ofCotangent_surface_dx_sq :
    Ideal.AssociatedGraded.ofCotangent (maximalIdeal ((S).presheaf.stalk o)) (d (coord _ 0)) ^ 2 =
      0 := by
  let g := StructureSheaf.toStalkAlgHom k (.of (HypersurfaceRing (surface k))) o
  have hm (i : Fin 3) : g (coord _ i) ∈ maximalIdeal ((S).presheaf.stalk o) :=
    ((surfaceOrigin k).toStalkAlgHom_kernelPoint_mem_maximalIdeal_iff _).mpr
      (by simp)
  rw [AlgHom.kernelPointDifferential_apply, Ideal.AssociatedGraded.ofCotangent_toCotangent,
    Ideal.AssociatedGraded.mk_pow, Ideal.AssociatedGraded.mk_eq_zero_iff]
  dsimp only
  simp only [surfaceOrigin, origin, solution_coord, Pi.zero_apply, map_zero, sub_zero]
  rw [← map_pow,
    eq_neg_of_add_eq_zero_left (surface_relation k), map_neg, map_mul, map_mul]
  rw [neg_mem_iff, Nat.mul_one, pow_succ, pow_two]
  exact Ideal.mul_mem_mul (Ideal.mul_mem_mul (hm 0) (hm 1)) (hm 2)

/-- Every vector in the plane `x = 0` is realized by a line in the first component. -/
private theorem exists_mem_formalCurveDerivatives_surface (b : Fin 2 → k) :
    ∃ v ∈ formalCurveDerivatives k S o, ∀ i : Fin 2, v (d (coord _ i.succ)) = b i := by
  let a : Fin 3 → PowerSeries k := ![0, PowerSeries.C (b 0) * PowerSeries.X,
    PowerSeries.C (b 1) * PowerSeries.X]
  have ha : MvPolynomial.aeval a (surface k) = 0 := by simp [surface, a]
  have h : (PowerSeries.constantCoeffAlgHom k).comp (solution _ ha) = surfaceOrigin k :=
    AlgHom.ext_of_adjoin_eq_top (Ideal.span {surface k}).adjoin_range_quotient_mk_X_eq_top <|
      Set.forall_mem_range.mpr fun i ↦ by fin_cases i <;> simp [a, surfaceOrigin, origin]
  obtain ⟨v, hv, he⟩ := exists_mem_formalCurveDerivatives_kernelPoint (ρ := surfaceOrigin k)
    (solution _ ha) fun x ↦ by rw [← h, AlgHom.comp_apply, PowerSeries.constantCoeffAlgHom_apply]
  refine ⟨v, hv, fun i ↦ ?_⟩
  rw [he, solution_coord]
  fin_cases i <;> simp [a]

/-- On this surface every vector in the curve span is itself a derivative. -/
theorem formalCurveDerivatives_surface_eq_formalCurveSpan :
    formalCurveDerivatives k S o = (formalCurveSpan k S o : Set T) := by
  refine Set.Subset.antisymm formalCurveDerivatives_subset_formalCurveSpan fun v hv ↦ ?_
  obtain ⟨w, hw, h⟩ := exists_mem_formalCurveDerivatives_surface k
    (fun i ↦ v (d (coord _ i.succ)))
  have h0 := (mem_formalCurveSpan_surface_iff k).mp hv
  have hw0 := (mem_formalCurveSpan_surface_iff k).mp
    (formalCurveDerivatives_subset_formalCurveSpan hw)
  have he : w = v := dual_ext_coord fun i ↦ Fin.cases (hw0.trans h0.symm) h i
  rwa [← he]

/-- The reduced tangent cone has exactly the points of the plane `x = 0`. -/
@[simp]
theorem mem_tangentConePoints_surface_iff {v : T} :
    v ∈ tangentConePoints k ((S).presheaf.stalk o) ↔ v (d (coord _ 0)) = 0 := by
  refine ⟨fun hv ↦ apply_eq_zero_of_mem_tangentConePoints_of_isNilpotent hv
    ⟨2, ofCotangent_surface_dx_sq k⟩, fun hv ↦ ?_⟩
  apply formalCurveDerivatives_subset_tangentConePoints (X := S) (x := o)
  rw [formalCurveDerivatives_surface_eq_formalCurveSpan]
  exact (mem_formalCurveSpan_surface_iff k).mpr hv

private noncomputable def surfaceTangentCoordinates : T →ₗ[k] Fin 3 → k :=
  LinearMap.pi fun i ↦ Module.Dual.eval k _ (d (coord _ i))

private theorem surfaceTangentCoordinates_injective :
    Function.Injective (surfaceTangentCoordinates k) :=
  fun _ _ h ↦ dual_ext_coord (congrFun h)

/-- The tangent space at the origin has dimension three, but the curve span has
dimension two. -/
theorem finrank_tangent_and_formalCurveSpan_surface :
    Module.finrank k T = 3 ∧ Module.finrank k (formalCurveSpan k S o) = 2 := by
  have hp := surfaceTangentCoordinates_injective k
  have := Module.Finite.of_injective _ hp
  have hle : Module.finrank k T ≤ 3 := by
    simpa using LinearMap.finrank_le_finrank_of_injective hp
  let q : formalCurveSpan k S o →ₗ[k] Fin 2 → k :=
    LinearMap.pi fun i ↦ (Module.Dual.eval k _ (d (coord _ i.succ))).comp
      (formalCurveSpan k S o).subtype
  have hq : Function.Surjective q := by
    intro b
    obtain ⟨v, hv, h⟩ := exists_mem_formalCurveDerivatives_surface k b
    exact ⟨⟨v, formalCurveDerivatives_subset_formalCurveSpan hv⟩, funext h⟩
  have hge : 2 ≤ Module.finrank k (formalCurveSpan k S o) := by
    simpa using LinearMap.finrank_le_finrank_of_surjective hq
  have hlt := Submodule.finrank_lt (formalCurveSpan_surface_ne_top k)
  omega

/-- The three coordinate differentials identify the tangent space at the origin with `k³`. -/
noncomputable def surfaceTangentEquiv : T ≃ₗ[k] Fin 3 → k :=
  have hp := surfaceTangentCoordinates_injective k
  have := Module.Finite.of_injective _ hp
  (surfaceTangentCoordinates k).linearEquivOfInjective hp
    (by simp [(finrank_tangent_and_formalCurveSpan_surface k).1])

/-- The coordinates of a tangent vector are its values on `dx`, `dy` and `dz`. -/
@[simp]
theorem surfaceTangentEquiv_apply (v : T) (i : Fin 3) :
    surfaceTangentEquiv k v i = v (d (coord _ i)) := by
  simp [surfaceTangentEquiv, surfaceTangentCoordinates]

/-- In the coordinate identification the curve span is the plane `x = 0`. -/
@[simp]
theorem surfaceTangentEquiv_symm_mem_formalCurveSpan_iff (b : Fin 3 → k) :
    (surfaceTangentEquiv k).symm b ∈ formalCurveSpan k S o ↔ b 0 = 0 := by
  rw [mem_formalCurveSpan_surface_iff, ← surfaceTangentEquiv_apply, LinearEquiv.apply_symm_apply]

end TauCeti.FormalCurveExamples
