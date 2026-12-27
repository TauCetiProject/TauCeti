/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import TauCeti.Algebra.Coalgebra.Comodule.Dual
public import TauCeti.Algebra.Coalgebra.Comodule.MonoidAlgebra.Basic
import TauCeti.Algebra.MonoidAlgebra.Antipode

/-!
# Weights of the dual of a comodule over a group algebra

Let `G` be a group and `V` a comodule over the group algebra `R[G]` that is finite projective over
the commutative semiring `R`. The antipode of `R[G]` inverts the elements of `G`, so the weights of
the dual comodule are the inverses of the weights of `V`. This file proves this for weight spaces,
for weight projections and for bases of weight vectors.

## Main results

* `TauCeti.Comodule.mem_weightSpace_dual_iff`: a functional has weight `g` on the dual comodule
  exactly when it kills every weight space other than that of `g⁻¹`.
* `TauCeti.Comodule.weightProj_dual`: the projection of the dual comodule onto weight `g` is the
  transpose of the projection of `V` onto weight `g⁻¹`.
* `Module.Basis.dualBasis_mem_comoduleWeightSpace`: the dual basis of a basis of weight vectors
  consists of weight vectors, with inverted weights.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed. (2003), Part I, §2.11 (weight
  decompositions for diagonalizable groups).
-/

public section

open Module

namespace TauCeti.Comodule

universe u v w

variable {R : Type u} {G : Type v} [CommSemiring R]
variable {V : Type w} [AddCommMonoid V] [Module R V] [Comodule R (MonoidAlgebra R G) V]
variable [Group G] [Module.Finite R V] [Module.Projective R V]

attribute [local instance] Comodule.dual

/-- On a vector of weight `h`, the coaction of a functional on the dual comodule evaluates to a
multiple of `h⁻¹`. -/
private theorem dualTensorHom_coact_of_mem_weightSpace (φ : Module.Dual R V) {h : G} {v : V}
    (hv : v ∈ weightSpace R G V h) :
    dualTensorHom R V (MonoidAlgebra R G)
        (coact (R := R) (C := MonoidAlgebra R G) (M := Module.Dual R V) φ) v =
      MonoidAlgebra.single h⁻¹ (φ v) := by
  rw [dual_coact, dualTensorHom_dualCoact_apply, matrixCoefficient_of_mem_weightSpace hv]
  simp

/-- **Weights negate in the dual.** A functional on a finite projective comodule over `R[G]` has
weight `g` for the dual coaction exactly when it vanishes on every weight space of `V` other than
the `g⁻¹`-weight space. -/
theorem mem_weightSpace_dual_iff {φ : Module.Dual R V} {g : G} :
    φ ∈ weightSpace R G (Module.Dual R V) g ↔
      ∀ h : G, h ≠ g⁻¹ → ∀ v ∈ weightSpace R G V h, φ v = 0 := by
  constructor
  · intro hφ h hne v hv
    have key := dualTensorHom_coact_of_mem_weightSpace φ hv
    rw [mem_weightSpace.mp hφ] at key
    simpa [MonoidAlgebra.single_inj, ← inv_eq_iff_eq_inv, hne.symm] using key
  · intro hφ
    rw [mem_weightSpace]
    apply (dualTensorHomEquiv R V (MonoidAlgebra R G)).injective
    refine LinearMap.ext fun v ↦ ?_
    have hv : v ∈ ⨆ h : G, weightSpace R G V h := by
      rw [iSup_weightSpace_eq_top]
      exact Submodule.mem_top
    induction hv using Submodule.iSup_induction' with
    | mem h v hv =>
      rw [← LinearEquiv.coe_toLinearMap, toLinearMap_dualTensorHomEquiv,
        dualTensorHom_coact_of_mem_weightSpace φ hv]
      by_cases hh : h = g⁻¹
      · simp [hh]
      · simp [hφ h hh v hv]
    | zero => simp
    | add v₁ v₂ _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂]

/-- **Weight projections of the dual are transposes.** For a finite projective comodule `V` over
`R[G]`, the projection of the dual comodule onto its `g`-weight component is the transpose of the
projection of `V` onto its `g⁻¹`-weight component.

The `simp` lemma is the evaluated form `TauCeti.Comodule.weightProj_dual_apply`. As a `simp` lemma,
this equality of maps would rewrite a projection before `weightProj_weightProj_self`,
`weightProj_weightProj_of_ne` and `Hom.map_weightProj` apply. -/
theorem weightProj_dual (g : G) :
    weightProj R G (Module.Dual R V) g = (weightProj R G V g⁻¹).dualMap := by
  -- The antipode of `R[G]` inverts group elements.
  have h : monoidCoeff R G g ∘ₗ HopfAlgebra.antipode R = monoidCoeff R G g⁻¹ :=
    LinearMap.ext fun x ↦ by simp
  ext φ v
  rw [LinearMap.dualMap_apply, weightProj_apply, weightProj_apply, ← coactComponent_apply,
    ← coactComponent_apply, LinearMap.coactComponent_dual_apply, h]

/-- The projection of a functional `φ` onto weight `g` in the dual comodule sends a vector `v` to
the value of `φ` at the projection of `v` onto weight `g⁻¹`. -/
@[simp]
theorem weightProj_dual_apply (g : G) (φ : Module.Dual R V) (v : V) :
    weightProj R G (Module.Dual R V) g φ v = φ (weightProj R G V g⁻¹ v) := by
  rw [weightProj_dual, LinearMap.dualMap_apply]

/-- **The dual basis of a weight basis is a weight basis, with inverted weights.** -/
theorem _root_.Module.Basis.dualBasis_mem_comoduleWeightSpace {ι : Type*} [Finite ι]
    [DecidableEq ι] (b : Basis ι R V) (wt : ι → G) (hb : ∀ i, b i ∈ weightSpace R G V (wt i))
    (i : ι) : b.dualBasis i ∈ weightSpace R G (Module.Dual R V) (wt i)⁻¹ := by
  rw [mem_weightSpace_dual_iff, inv_inv]
  intro h hne v hv
  have hle : weightSpace R G V h ≤ LinearMap.ker (b.dualBasis i) := by
    rw [b.comoduleWeightSpace_eq_span wt hb h, Submodule.span_le]
    rintro _ ⟨j, hj, rfl⟩
    have hji : j ≠ i := fun hji ↦ hne (hji ▸ hj).symm
    simp [hji]
  exact hle hv

end TauCeti.Comodule
