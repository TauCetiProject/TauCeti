/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Intertwining
public import Mathlib.RepresentationTheory.Submodule
public import TauCeti.Algebra.AlgebraicGroup.Representation.Comodule.Dual
public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Hom
public import TauCeti.Algebra.AlgebraicGroup.Representation.TensorProduct
public import TauCeti.RepresentationTheory.HasCoefficientsIn
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.FromMatrix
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

* `TauCeti.HopfAlgebra.pointFunctions`: the coordinate functions, as functions on `G`.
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

namespace TauCeti

namespace HopfAlgebra

variable {k G H : Type*} [Field k] [Group G] [CommRing H] [HopfAlgebra k H]

/-- **The coordinate functions on a group of points**: for `e : G ≃* (H →ₐ[k] k)`, the functions
`g ↦ x(e g)` on `G` given by elements `x` of `H`. -/
noncomputable def pointFunctions (e : G ≃* WithConv (H →ₐ[k] k)) : Subalgebra k (G → k) :=
  (AlgHom.pi fun g ↦ (e g).ofConv).range

variable {e : G ≃* WithConv (H →ₐ[k] k)}

/-- A function on `G` is a coordinate function when an element of `H` takes its values. -/
theorem mem_pointFunctions {a : G → k} :
    a ∈ pointFunctions e ↔ ∃ x : H, ∀ g, (e g).ofConv x = a g := by
  simp [pointFunctions, funext_iff]

/-- An element of `H` gives a coordinate function. -/
theorem apply_mem_pointFunctions (x : H) : (fun g ↦ (e g).ofConv x) ∈ pointFunctions e :=
  mem_pointFunctions.mpr ⟨x, fun _ ↦ rfl⟩

/-- The coordinate functions are stable under inversion on the group, by the antipode. -/
theorem comp_inv_mem_pointFunctions {a : G → k} (ha : a ∈ pointFunctions e) :
    (fun g ↦ a g⁻¹) ∈ pointFunctions e := by
  obtain ⟨x, hx⟩ := mem_pointFunctions.mp ha
  exact mem_pointFunctions.mpr ⟨HopfAlgebra.antipode k x, fun g ↦ by
    rw [← hx, map_inv, WithConv.algHom_inv_def, ofConv_toConv, AlgHom.antipodeComp_apply]⟩

end HopfAlgebra

end TauCeti

namespace LinearMap

variable {k H M N : Type*} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [IsReduced H] [AddCommGroup M] [Module k M] [Comodule k H M]
  [AddCommGroup N] [Module k N] [Comodule k H N]

/-- **Points detect comodule morphisms.** Over an algebraically closed field, a linear map between
representations of a reduced affine group of finite type is a morphism of comodules exactly when
it commutes with the action of each base-valued point. -/
theorem map_coact_iff_map_basePointsRepresentation (f : M →ₗ[k] N) :
    TensorProduct.map f LinearMap.id ∘ₗ Comodule.coact (R := k) (C := H) =
        Comodule.coact (R := k) (C := H) ∘ₗ f ↔
      ∀ (g : WithConv (H →ₐ[k] k)) (m : M),
        f (Comodule.basePointsRepresentation (H := H) M g m) =
          Comodule.basePointsRepresentation (H := H) N g (f m) := by
  refine ⟨fun h ↦ Comodule.Hom.map_basePointsRepresentation ⟨f, h⟩, fun h ↦ ?_⟩
  refine LinearMap.ext fun m ↦ (TensorProduct.comm k N H).injective ?_
  refine tensor_eq_of_forall_map_algHom_eq (K := k) fun p ↦ ?_
  have hp := h (toConv p) m
  simp only [Comodule.basePointsRepresentation_apply_eq_tensorComponent,
    LinearMap.tensorComponent_def, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hp
  have hf (t : M ⊗[k] H) : f (TensorProduct.rid k M (p.toLinearMap.lTensor M t)) =
      TensorProduct.rid k N (p.toLinearMap.lTensor N (TensorProduct.map f LinearMap.id t)) := by
    induction t with
    | tmul m h => simp
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [hf] at hp
  rw [LinearMap.comp_apply, LinearMap.comp_apply, map_comm, map_comm,
    ← LinearMap.lTensor_def, (TensorProduct.rid k N).injective hp]

end LinearMap

namespace TauCeti.Comodule

variable {k H M : Type*} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [IsReduced H] [AddCommGroup M] [Module k M]

/-- Over an algebraically closed field, two representations of a reduced affine group of finite
type on the same vector space coincide if their base-valued points act alike. -/
theorem ext_of_basePointsRepresentation_eq {c₁ c₂ : Comodule k H M}
    (h : ∀ g : WithConv (H →ₐ[k] k),
      (letI := c₁; basePointsRepresentation (H := H) M g) =
        (letI := c₂; basePointsRepresentation (H := H) M g)) : c₁ = c₂ := by
  have hcoact := (@LinearMap.map_coact_iff_map_basePointsRepresentation
    k H M M _ _ _ _ _ _ _ _ c₁ _ _ c₂ LinearMap.id).mpr fun g m ↦ LinearMap.congr_fun (h g) m
  ext m
  simpa only [TensorProduct.map_id, LinearMap.id_comp, LinearMap.comp_id] using
    LinearMap.congr_fun hcoact m

end TauCeti.Comodule

namespace Representation

open TauCeti.HopfAlgebra

variable {k G H W V : Type*} [Field k] [Group G] [CommRing H] [HopfAlgebra k H]
  {e : G ≃* WithConv (H →ₐ[k] k)} [AddCommGroup W] [Module k W] [AddCommGroup V] [Module k V]
  {ρ : Representation k G W} {σ : Representation k G V}

/-- A finite-dimensional representation of `G` that a comodule integrates has coefficients in the
coordinate functions. -/
theorem hasCoefficientsIn_pointFunctions_of_comodule [Module.Finite k W] [Comodule k H W]
    (h : ∀ g, Comodule.basePointsRepresentation (H := H) W (e g) = ρ g) :
    ρ.HasCoefficientsIn (pointFunctions e) :=
  ⟨inferInstance, fun f w ↦ mem_pointFunctions.mpr
    ⟨Comodule.matrixCoefficient (C := H) f w, fun g ↦ by
      rw [Comodule.apply_matrixCoefficient, h, matrixCoefficient_apply]⟩⟩

variable [IsAlgClosed k] [Algebra.FiniteType k H] [IsReduced H]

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
  have hcounit (i j) : Coalgebra.counit (R := k) (Y i j) =
      (Pi.basisFun k _).repr ((Pi.basisFun k _) j) i := by
    have h1 := hY i j 1
    rw [map_one, map_one, LinearMap.toMatrix_one] at h1
    simpa [Matrix.one_apply, Pi.single_apply, eq_comm] using h1
  have hY' := (Comodule.map_comul_iff k (Matrix.of Y)).mpr hcomul
  let _ := Comodule.matrixComodule k (Matrix.of Y) hY' hcounit
  let c : Comodule k H W := Comodule.Transport b.equivFun.symm
  refine ⟨c, fun g ↦ b.ext fun j ↦ ?_⟩
  have hb : b.equivFun (b j) = Pi.basisFun k _ j := by
    ext l
    simp [Pi.basisFun_apply, Pi.single_apply, eq_comm]
  rw [Comodule.basePointsRepresentation_apply_eq_tensorComponent, Comodule.transport_coact_apply,
    LinearEquiv.symm_symm, hb, Comodule.matrixComodule_coact k (Matrix.of Y) hY' hcounit,
    Comodule.matrixCoact_apply_basisFun,
    ← b.sum_repr (ρ g (b j))]
  simp only [map_sum, TensorProduct.map_tmul, LinearMap.tensorComponent_tmul]
  simp [hY, LinearMap.toMatrix_apply]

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
