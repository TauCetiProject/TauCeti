/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Intertwining
public import Mathlib.RepresentationTheory.Submodule
public import TauCeti.Algebra.AlgebraicGroup.Hopf.PointFunctions
public import TauCeti.Algebra.AlgebraicGroup.Representation.Comodule.Dual
public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Hom
public import TauCeti.Algebra.AlgebraicGroup.Representation.TensorProduct
public import TauCeti.RepresentationTheory.HasCoefficientsIn
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.MultiplicativeMatrix
import TauCeti.Algebra.AlgebraicGroup.Representation.Comodule.Coordinate
import TauCeti.RingTheory.FiniteType.Tensor.PointSeparation

/-!
# The comodule of a representation of the group of points

Let `H` be the coordinate Hopf algebra of an affine algebraic group over an algebraically closed
field `k`, reduced and of finite type, and let `e : G ≃* (H →ₐ[k] k)` identify an abstract group `G`
with its group of `k`-points. An element of `H` is then a function on `G`, and these functions form
the algebra `TauCeti.HopfAlgebra.pointFunctions e`.

A finite-dimensional representation `ρ` of `G` whose matrix coefficients are such functions
(`Representation.HasCoefficientsIn`) comes from exactly one representation of the algebraic group:
there is a unique `H`-comodule structure on the carrier on which the point `e g` acts by `ρ g`. This
file constructs it, `Representation.HasCoefficientsIn.comodule`, and reads the subspaces, fixed
vectors and morphisms of `ρ` in the comodule.

## Main definitions

* `Representation.HasCoefficientsIn.comodule`: the comodule of a representation of `G` with
  coefficients in the coordinate functions.

## Main results

* `Representation.HasCoefficientsIn.basePointsRepresentation_comodule` and
  `Representation.HasCoefficientsIn.eq_comodule`: the comodule integrates `ρ`, and is the only one
  that does.
* `Representation.hasCoefficientsIn_pointFunctions_iff`: the representations with coefficients in
  the coordinate functions are the finite-dimensional ones that some comodule integrates.
* `Representation.HasCoefficientsIn.mem_invtSubmodule_iff_exists_subcomodule`,
  `Representation.HasCoefficientsIn.mem_invariants_iff_coact_eq` and
  `Representation.HasCoefficientsIn.isIntertwiningMap_iff_map_coact`: invariant subspaces are
  subcomodules, fixed vectors are coinvariants, and intertwiners are comodule morphisms.
* `Representation.HasCoefficientsIn.comodule_tprod` and
  `Representation.HasCoefficientsIn.comodule_dual`: tensor products and duals.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, Part I, Chapter 2.
* J. S. Milne, *Algebraic Groups* (2017), Chapter 4.
-/

public section

open TauCeti TensorProduct WithConv

namespace Representation

open TauCeti.HopfAlgebra

section OfComodule

variable {k G H W : Type*} [CommSemiring k] [Group G] [CommRing H] [HopfAlgebra k H]
  {e : G ≃* WithConv (H →ₐ[k] k)} [AddCommMonoid W] [Module k W] {ρ : Representation k G W}

/-- A finitely generated representation of `G` that a comodule integrates has coefficients in the
coordinate functions. -/
theorem hasCoefficientsIn_pointFunctions_of_comodule [Module.Finite k W] [Comodule k H W]
    (h : ∀ g, Comodule.basePointsRepresentation (H := H) W (e g) = ρ g) :
    ρ.HasCoefficientsIn (pointFunctions e) :=
  ⟨inferInstance, fun f w ↦ mem_pointFunctions.mpr
    ⟨Comodule.matrixCoefficient (C := H) f w, fun g ↦ by
      rw [Comodule.apply_matrixCoefficient, h, matrixCoefficient_apply]⟩⟩

end OfComodule

variable {k G H W V : Type*} [Field k] [Group G] [CommRing H] [HopfAlgebra k H]
  {e : G ≃* WithConv (H →ₐ[k] k)} [AddCommGroup W] [Module k W] [AddCommGroup V] [Module k V]
  {ρ : Representation k G W} {σ : Representation k G V}
  [IsAlgClosed k] [Algebra.FiniteType k H] [IsReduced H]

namespace HasCoefficientsIn

/-- A representation with coefficients in the coordinate functions is integrated by a comodule: in
a basis, the coordinate functions giving its matrix entries are multiplicative, because points
separate the elements of `H ⊗ H`. -/
private theorem exists_comodule (h : ρ.HasCoefficientsIn (pointFunctions e)) :
    ∃ c : Comodule k H W, ∀ g, (letI := c; Comodule.basePointsRepresentation (H := H) W (e g)) =
      ρ g := by
  have := h.finite
  let b := Module.finBasis k W
  choose Y hY using fun i j ↦
    mem_pointFunctions.mp ((hasCoefficientsIn_iff_toMatrix_mem b).mp h i j)
  have hcomul (i j) : Coalgebra.comul (R := k) (Y i j) = ∑ l, Y i l ⊗ₜ[k] Y l j := by
    refine tensor_eq_of_forall_lift_algHom_eq fun p q ↦ ?_
    obtain ⟨g, rfl⟩ := (ofConv_surjective.comp e.surjective) p
    obtain ⟨g', rfl⟩ := (ofConv_surjective.comp e.surjective) q
    simp only [Function.comp_apply]
    rw [← AlgHom.convMul_apply, ← map_mul, hY, map_sum, map_mul, LinearMap.toMatrix_mul,
      Matrix.mul_apply]
    simp [hY]
  have hcounit : (Matrix.of Y).map (Bialgebra.counitAlgHom k H) = 1 := by
    ext i j
    have h1 := hY i j 1
    rw [map_one, map_one, LinearMap.toMatrix_one] at h1
    simpa using h1
  have hcomul' := (Comodule.map_comul_iff k (Matrix.of Y)).mpr hcomul
  let φ := GeneralLinear.coordinateBialgHomOfMultiplicative k _ (Matrix.of Y) hcomul' hcounit
  refine ⟨b.comoduleOfCoordinateBialgHom φ, fun g ↦ ?_⟩
  -- The point `e g` acts by the matrix `(e g) (Y i j)`, which is the matrix of `ρ g`.
  have hφ : (GeneralLinear.pointToGeneralLinear _ (BialgHom.mapDomain φ (e g)) :
      Matrix _ _ k) = LinearMap.toMatrix b b (ρ g) := by
    ext i j
    rw [GeneralLinear.pointToGeneralLinear_apply, BialgHom.mapDomain_apply_apply,
      GeneralLinear.coordinateBialgHomOfMultiplicative_X]
    exact hY i j g
  rw [b.basePointsRepresentation_comoduleOfCoordinateBialgHom, hφ, Matrix.toLin_toMatrix]

/-- **The comodule of a representation of the group of points**: the unique `H`-comodule structure
on the carrier of `ρ` on which the point `e g` acts by `ρ g`, for each `g`. See
`Representation.HasCoefficientsIn.basePointsRepresentation_comodule` and
`Representation.HasCoefficientsIn.eq_comodule`. -/
@[instance_reducible]
noncomputable def comodule (h : ρ.HasCoefficientsIn (pointFunctions e)) : Comodule k H W :=
  h.exists_comodule.choose

/-- **The comodule of `ρ` integrates it**: the point `e g` acts by `ρ g`. -/
@[simp]
theorem basePointsRepresentation_comodule (h : ρ.HasCoefficientsIn (pointFunctions e)) (g : G) :
    letI := h.comodule
    Comodule.basePointsRepresentation (H := H) W (e g) = ρ g :=
  h.exists_comodule.choose_spec g

/-- A point `p` acts on the comodule of `ρ` by `ρ` of the group element it names. -/
theorem basePointsRepresentation_comodule_apply_symm (h : ρ.HasCoefficientsIn (pointFunctions e))
    (p : WithConv (H →ₐ[k] k)) :
    letI := h.comodule
    Comodule.basePointsRepresentation (H := H) W p = ρ (e.symm p) := by
  simpa using h.basePointsRepresentation_comodule (e.symm p)

/-- **Only one comodule integrates `ρ`.** -/
theorem eq_comodule (h : ρ.HasCoefficientsIn (pointFunctions e)) (c : Comodule k H W)
    (hc : ∀ g, (letI := c; Comodule.basePointsRepresentation (H := H) W (e g)) = ρ g) :
    c = h.comodule :=
  Comodule.ext_of_basePointsRepresentation_eq fun p ↦ by
    rw [← e.apply_symm_apply p, hc, h.basePointsRepresentation_comodule]

end HasCoefficientsIn

/-- **Representations of the algebraic group**: a representation of `G` has coefficients in the
coordinate functions exactly when it is finite-dimensional and a comodule integrates it. -/
theorem hasCoefficientsIn_pointFunctions_iff :
    ρ.HasCoefficientsIn (pointFunctions e) ↔ Module.Finite k W ∧ ∃ c : Comodule k H W,
      ∀ g, (letI := c; Comodule.basePointsRepresentation (H := H) W (e g)) = ρ g :=
  ⟨fun h ↦ ⟨h.finite, h.comodule, h.basePointsRepresentation_comodule⟩,
    fun ⟨_, c, hc⟩ ↦ letI := c; hasCoefficientsIn_pointFunctions_of_comodule hc⟩

namespace HasCoefficientsIn

/-- **Invariant subspaces are subcomodules.** -/
theorem mem_invtSubmodule_iff_exists_subcomodule (h : ρ.HasCoefficientsIn (pointFunctions e))
    (U : Submodule k W) :
    letI := h.comodule
    U ∈ ρ.invtSubmodule ↔ ∃ N : Subcomodule k H W, N.toSubmodule = U := by
  let _ := h.comodule
  rw [mem_invtSubmodule]
  constructor
  · intro hU
    refine ⟨Subcomodule.ofBasePointsStable U fun p m hm ↦ ?_,
      Subcomodule.ofBasePointsStable_toSubmodule _ _⟩
    rw [h.basePointsRepresentation_comodule_apply_symm]
    exact hU _ hm
  · rintro ⟨N, rfl⟩ g w hw
    have hN := Comodule.basePointsRepresentation_mem N (e g) hw
    rwa [h.basePointsRepresentation_comodule] at hN

/-- **Fixed vectors are coinvariants.** -/
theorem mem_invariants_iff_coact_eq (h : ρ.HasCoefficientsIn (pointFunctions e)) (w : W) :
    letI := h.comodule
    w ∈ ρ.invariants ↔ Comodule.coact (R := k) (C := H) w = w ⊗ₜ 1 := by
  let _ := h.comodule
  rw [mem_invariants, Comodule.coact_eq_tmul_one_iff_forall_basePointsRepresentation_eq,
    e.surjective.forall]
  simp only [h.basePointsRepresentation_comodule]

/-- **Intertwiners are comodule morphisms.** -/
theorem isIntertwiningMap_iff_map_coact (hρ : ρ.HasCoefficientsIn (pointFunctions e))
    (hσ : σ.HasCoefficientsIn (pointFunctions e)) (f : W →ₗ[k] V) :
    letI := hρ.comodule
    letI := hσ.comodule
    IsIntertwiningMap ρ σ f ↔ TensorProduct.map f LinearMap.id ∘ₗ
      Comodule.coact (R := k) (C := H) = Comodule.coact (R := k) (C := H) ∘ₗ f := by
  let _ := hρ.comodule
  let _ := hσ.comodule
  rw [f.map_coact_iff_map_basePointsRepresentation, isIntertwiningMap_iff, e.surjective.forall]
  simp only [basePointsRepresentation_comodule]

/-- **The comodule of a tensor product** is the diagonal tensor product of the comodules. -/
theorem comodule_tprod (hρ : ρ.HasCoefficientsIn (pointFunctions e))
    (hσ : σ.HasCoefficientsIn (pointFunctions e)) :
    (hρ.tprod hσ).comodule =
      (letI := hρ.comodule; letI := hσ.comodule; Comodule.tensor k H W V) := by
  let _ := hρ.comodule
  let _ := hσ.comodule
  refine ((hρ.tprod hσ).eq_comodule (Comodule.tensor k H W V) fun g ↦
    TensorProduct.ext' fun w v ↦ ?_).symm
  rw [Comodule.basePointsRepresentation_tensor_tmul, basePointsRepresentation_comodule,
    basePointsRepresentation_comodule, tprod_apply, TensorProduct.map_tmul]

/-- **The comodule of a dual representation** is the dual comodule. -/
theorem comodule_dual (hρ : ρ.HasCoefficientsIn (pointFunctions e)) :
    (hρ.dual fun _ ↦ comp_inv_mem_pointFunctions).comodule =
      (letI := hρ.comodule; haveI := hρ.finite; Comodule.dual k H W) := by
  let _ := hρ.comodule
  have := hρ.finite
  refine ((hρ.dual fun _ ↦ comp_inv_mem_pointFunctions).eq_comodule (Comodule.dual k H W) fun g ↦
    LinearMap.ext fun φ ↦ LinearMap.ext fun w ↦ ?_).symm
  rw [Comodule.basePointsRepresentation_dual_apply, ← map_inv, basePointsRepresentation_comodule,
    dual_apply, Module.Dual.transpose_apply, LinearMap.comp_apply]

end HasCoefficientsIn

end Representation
