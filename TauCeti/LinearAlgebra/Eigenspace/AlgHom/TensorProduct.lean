/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Eigenspace.AlgHom
public import TauCeti.LinearAlgebra.Eigenspace.Transport
public import TauCeti.RingTheory.GradedAlgebra.MulEquiv

/-!
# Multiplication of eigenspaces of an algebra endomorphism

For an algebra endomorphism `f`, multiplication sends the tensor product of its `a`- and
`b`-eigenspaces to its `a * b`-eigenspace. The map commutes with equivariant algebra maps.
For unit scalars, `AlgHom.eigenspaceMulTensorEquiv` applies `TauCeti.gradedTensorEquivMul`
when the first space contains a unit and all fixed elements are scalars.

This gives the degree-one tensor step in the change of uniformizer of Fargues–Fontaine,
*Courbes et fibrés vectoriels en théorie de Hodge p-adique*, Astérisque 406, §6.1.
-/

public noncomputable section

open TensorProduct Module.End TauCeti

namespace AlgHom

variable {R A B : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- Equivariant algebra maps preserve multiplication of eigenspaces. -/
theorem eigenspaceMulTensorMap_naturality [Ring B] [Algebra R B] (g : A →ₐ[R] B)
    {f : A →ₐ[R] A} {k : B →ₐ[R] B} (h : g.comp f = k.comp g) (a b : R) :
    let hc : k.toLinearMap.comp g.toLinearMap = g.toLinearMap.comp f.toLinearMap := by
      simpa only [comp_toLinearMap] using congrArg AlgHom.toLinearMap h.symm
    (g.toLinearMap.eigenspaceMapOfCommute hc (a * b)).comp
      (gradedMulMap (fun r : Additive R ↦ eigenspace f.toLinearMap r.toMul)
        (.ofMul a) (.ofMul b)) =
      (gradedMulMap (fun r : Additive R ↦ eigenspace k.toLinearMap r.toMul)
        (.ofMul a) (.ofMul b)).comp
        (TensorProduct.map (g.toLinearMap.eigenspaceMapOfCommute hc a)
          (g.toLinearMap.eigenspaceMapOfCommute hc b)) := by
  dsimp only
  apply TensorProduct.ext'
  intro x y
  apply Subtype.ext
  simp only [LinearMap.comp_apply, map_tmul, LinearMap.coe_eigenspaceMapOfCommute_apply,
    coe_gradedMulMap_tmul, toLinearMap_apply, map_mul]

/-- For unit scalars, multiplication is an equivalence if the first eigenspace contains
a unit and the fixed elements are scalars. The graded inverse uses the single pair
`(u, u⁻¹)`. -/
def eigenspaceMulTensorEquiv (f : A →ₐ[R] A) {a : Rˣ} {u : Aˣ}
    (hu : f u = (a : R) • (u : A)) (h : ∀ x : A, f x = x → ∃ r : R, algebraMap R A r = x)
    (b : Rˣ) : eigenspace f.toLinearMap (a : R) ⊗[R] eigenspace f.toLinearMap (b : R) ≃ₗ[R]
      eigenspace f.toLinearMap (↑(a * b) : R) := by
  let E := fun r : Additive Rˣ ↦ eigenspace f.toLinearMap (r.toMul : R)
  have h₀ : E 0 ≤ 1 := by
    intro x hx
    change x ∈ eigenspace f.toLinearMap 1 at hx
    apply Submodule.mem_one.mpr
    apply h
    simpa only [toLinearMap_apply, one_smul] using mem_eigenspace_iff.mp hx
  have huinv : f ↑u⁻¹ = (↑a⁻¹ : R) • (↑u⁻¹ : A) := by
    simpa only [zpow_neg_one] using f.map_units_zpow_eq_smul hu (-1)
  let e : Unit → E (.ofMul a) := fun _ ↦ ⟨u, mem_eigenspace_iff.mpr hu⟩
  let v : Unit → E (-(Additive.ofMul a)) := fun _ ↦ ⟨↑u⁻¹, mem_eigenspace_iff.mpr huinv⟩
  exact gradedTensorEquivMul E (e := e) (f := v) h₀ (by simp [e, v]) (.ofMul b)

end AlgHom
