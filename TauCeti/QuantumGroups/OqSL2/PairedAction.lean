/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Algebra.Coalgebra.Comodule.Convolution.Monoidal
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Convolution
public import TauCeti.Algebra.Coalgebra.Comodule.Unitary.Basic
public import TauCeti.QuantumGroups.OqSL2.Pairing
public import TauCeti.QuantumGroups.UqSl2.ComulPow

/-!
# `O_q(SL₂)`-comodules as `U_q(sl₂)`-modules

Contracting a right `O_q(SL₂)`-coaction against the Hopf pairing
`TauCeti.UqSl2.hopfPairing hq β` turns every right comodule `M` of `O_q(SL₂)` into a module over
`U_q(sl₂)`:

`x • m = ∑ ⟨x, m₁⟩ m₀`,

where `m ↦ ∑ m₀ ⊗ m₁` is the coaction. In a basis `(eⱼ)` of a finite comodule with coefficient
matrix `u`, so that `eⱼ ↦ ∑ᵢ eᵢ ⊗ u_ij`, the element `x` acts by the matrix `(⟨x, u_ij⟩)`.
On the fundamental comodule this is the fundamental representation
(`TauCeti.UqSl2.pairedAction_fundamentalComodule`).

The Hopf pairing equations make this assignment compatible with all the structure of comodules:

* it is an algebra map `U_q(sl₂) → End(M)`, because `⟨x y, f⟩ = ∑ ⟨x, f₍₁₎⟩ ⟨y, f₍₂₎⟩` and
  `⟨1, f⟩ = ε(f)`;
* comodule morphisms are `U_q(sl₂)`-linear;
* on the tensor product comodule `M ⊗ N` it is the tensor product representation through the
  coproduct of `U_q(sl₂)`, because `⟨x, f g⟩ = ∑ ⟨x₍₁₎, f⟩ ⟨x₍₂₎, g⟩`;
* on the trivial comodule `x` acts by its counit, because `⟨x, 1⟩ = ε(x)`;
* on the dual of a finite comodule it is the contragredient action `(x • φ)(m) = φ(S(x) • m)`,
  because `⟨S x, f⟩ = ⟨x, S f⟩`;
* for real `q` and a unitary normalization `β`, on a unitary comodule the adjoint of the action
  of `x` is the action of `x*` for the compact real form of `U_q(sl₂)`, because
  `⟨x*, f⟩ = conj ⟨x, S(f)*⟩` and the antipode of a unitary coefficient matrix is its conjugate
  transpose.

## Main definitions

* `TauCeti.UqSl2.hopfPairingConvAlgHom`: the algebra map `x ↦ ⟨x, -⟩` from `U_q(sl₂)` to the
  convolution algebra of linear functionals on `O_q(SL₂)`.
* `TauCeti.UqSl2.pairedAction`: the action of `U_q(sl₂)` on a right `O_q(SL₂)`-comodule.

## Main results

* `TauCeti.UqSl2.toMatrix_pairedAction`: the matrix of the action in a basis is the pairing
  applied to the coefficient matrix.
* `TauCeti.Comodule.Hom.map_pairedAction`: comodule morphisms intertwine the actions.
* `TauCeti.UqSl2.pairedAction_tensor_tmul`, `TauCeti.UqSl2.pairedAction_tensor`: the action on a
  tensor product of comodules is the tensor product action through the coproduct.
* `TauCeti.UqSl2.pairedAction_trivial`: the action on the trivial comodule is the counit.
* `TauCeti.UqSl2.pairedAction_dual`: the action on the dual comodule is the contragredient action
  through the antipode.
* `TauCeti.UqSl2.adjoint_pairedAction`: on a unitary comodule the action is a star
  representation of the compact real form.

## References

* A. Klimyk and K. Schmüdgen, *Quantum Groups and Their Representations*, Springer, 1997,
  Section 1.3 for unitary corepresentations and Chapter 4 for the dual pairing of `U_q(sl₂)` and
  `O(SL_q(2))`.
* C. Kassel, *Quantum Groups*, Graduate Texts in Mathematics 155, Section VII.4, for the duality
  between `U_q(sl₂)` and `SL_q(2)`.
-/

public section

open scoped TensorProduct InnerProductSpace
open Module

namespace TauCeti.UqSl2

variable {q : ℂ} (hq : q - q⁻¹ ≠ 0) (β : ℂˣ) [Fact (q ≠ 0)]

/-- The Hopf pairing as the algebra map `x ↦ ⟨x, -⟩` from `U_q(sl₂)` to the convolution algebra of
linear functionals on `O_q(SL₂)`. It is multiplicative because
`⟨x y, f⟩ = ∑ ⟨x, f₍₁₎⟩ ⟨y, f₍₂₎⟩` and unital because `⟨1, f⟩ = ε(f)`. -/
noncomputable def hopfPairingConvAlgHom : UqSl2 q →ₐ[ℂ] WithConv (OqSL2 q →ₗ[ℂ] ℂ) :=
  AlgHom.ofLinearMap
    ((WithConv.linearEquiv ℂ (OqSL2 q →ₗ[ℂ] ℂ)).symm.toLinearMap ∘ₗ hopfPairing hq β)
    (WithConv.ext <| LinearMap.ext fun f ↦ by simp)
    fun x y ↦ WithConv.ext <| LinearMap.ext fun f ↦ by simp [hopfPairing_mul_left]

/-- The functional underlying `hopfPairingConvAlgHom hq β x` is `⟨x, -⟩`. -/
@[simp]
theorem ofConv_hopfPairingConvAlgHom (x : UqSl2 q) :
    (hopfPairingConvAlgHom hq β x).ofConv = hopfPairing hq β x := by
  simp [hopfPairingConvAlgHom]

section Action

variable {M : Type*} [AddCommMonoid M] [Module ℂ M] [Comodule ℂ (OqSL2 q) M]

/-- **The `U_q(sl₂)`-action on an `O_q(SL₂)`-comodule** obtained from the Hopf pairing:
`x • m = ∑ ⟨x, m₁⟩ m₀`, where `m ↦ ∑ m₀ ⊗ m₁` is the coaction. -/
noncomputable def pairedAction : UqSl2 q →ₐ[ℂ] Module.End ℂ M :=
  (Comodule.convolutionAction (R := ℂ) (C := OqSL2 q) (M := M)).comp (hopfPairingConvAlgHom hq β)

/-- The module obtained by restriction of scalars along the paired action. -/
noncomputable abbrev pairedActionModule : Module (UqSl2 q) M :=
  Module.compHom M (pairedAction hq β (M := M)).toRingHom

/-- Scalar multiplication in the restricted module is the paired action. -/
theorem pairedActionModule_smul (x : UqSl2 q) (m : M) :
    letI := pairedActionModule hq β (M := M)
    x • m = pairedAction hq β x m := rfl

/-- The restricted module action is compatible with the original complex scalars. -/
theorem pairedActionModule_isScalarTower :
    let := pairedActionModule hq β (M := M)
    IsScalarTower ℂ (UqSl2 q) M := by
  let := pairedActionModule hq β (M := M)
  exact ⟨fun c x m => by simp only [pairedActionModule_smul, map_smul,
    LinearMap.smul_apply]⟩

/-- The paired action of `x` is the convolution action of the functional `⟨x, -⟩`. -/
theorem pairedAction_eq_convolutionAction (x : UqSl2 q) :
    pairedAction hq β (M := M) x =
      Comodule.convolutionAction (R := ℂ) (C := OqSL2 q) (M := M) (hopfPairingConvAlgHom hq β x) :=
  AlgHom.comp_apply _ _ x

/-- `x • m = ∑ ⟨x, m₁⟩ m₀`: the action contracts the coaction against `⟨x, -⟩`. -/
theorem pairedAction_apply (x : UqSl2 q) (m : M) :
    pairedAction hq β x m =
      LinearMap.tensorComponent (hopfPairing hq β x)
        (Comodule.coact (R := ℂ) (C := OqSL2 q) m) := by
  rw [pairedAction_eq_convolutionAction, Comodule.convolutionAction_apply,
    ofConv_hopfPairingConvAlgHom]

/-- **The matrix of the paired action.** In a finite basis `b` of a comodule, `x` acts by the
matrix `(⟨x, u_ij⟩)`, where `u` is the coefficient matrix of `b`. -/
@[simp]
theorem toMatrix_pairedAction {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℂ M)
    (x : UqSl2 q) :
    LinearMap.toMatrix b b (pairedAction hq β x) =
      (Comodule.coefficientMatrix (C := OqSL2 q) b).map (hopfPairing hq β x) := by
  rw [pairedAction_eq_convolutionAction, b.toMatrix_convolutionAction,
    ofConv_hopfPairingConvAlgHom]

end Action

end TauCeti.UqSl2

namespace TauCeti.Comodule.Hom

variable {q : ℂ} (hq : q - q⁻¹ ≠ 0) (β : ℂˣ) [Fact (q ≠ 0)]
variable {M N : Type*} [AddCommMonoid M] [Module ℂ M] [Comodule ℂ (OqSL2 q) M]
  [AddCommMonoid N] [Module ℂ N] [Comodule ℂ (OqSL2 q) N]

/-- Comodule morphisms of `O_q(SL₂)`-comodules are `U_q(sl₂)`-linear for the paired actions. -/
@[simp]
theorem map_pairedAction (f : Hom ℂ (OqSL2 q) M N) (x : UqSl2 q) (m : M) :
    f (UqSl2.pairedAction hq β x m) = UqSl2.pairedAction hq β x (f m) :=
  f.map_convolutionAction _ m

end TauCeti.Comodule.Hom

namespace TauCeti.UqSl2

variable {q : ℂ} (hq : q - q⁻¹ ≠ 0) (β : ℂˣ) [Fact (q ≠ 0)]

section Tensor

variable {M N : Type*} [AddCommMonoid M] [Module ℂ M] [Comodule ℂ (OqSL2 q) M]
  [AddCommMonoid N] [Module ℂ N] [Comodule ℂ (OqSL2 q) N]

/-- **The paired action on a tensor product of comodules** is the tensor product action through the
coproduct: for any representation `Δ x = ∑ᵢ x'ᵢ ⊗ x''ᵢ`,
`x • (m ⊗ n) = ∑ᵢ (x'ᵢ • m) ⊗ (x''ᵢ • n)`. -/
theorem pairedAction_tensor_tmul {x : UqSl2 q} {ι : Type*} (r : Coalgebra.Repr ℂ x ι)
    (m : M) (n : N) :
    letI : Comodule ℂ (OqSL2 q) (M ⊗[ℂ] N) := Comodule.tensor ℂ (OqSL2 q) M N
    pairedAction hq β x (m ⊗ₜ[ℂ] n) =
      ∑ i ∈ r.index, pairedAction hq β (r.left i) m ⊗ₜ[ℂ] pairedAction hq β (r.right i) n := by
  let : Comodule ℂ (OqSL2 q) (M ⊗[ℂ] N) := Comodule.tensor ℂ (OqSL2 q) M N
  simp only [pairedAction_eq_convolutionAction]
  refine Comodule.convolutionAction_tensor_tmul r.index (fun f g ↦ ?_) m n
  rw [ofConv_hopfPairingConvAlgHom, hopfPairing_mul_right, ← r.eq]
  simp [map_sum]

/-- **The paired action on a tensor product of comodules**, as an equality of algebra maps: the
action on `M ⊗ N` is the coproduct of `U_q(sl₂)` followed by the actions on `M` and on `N`. -/
theorem pairedAction_tensor :
    letI : Comodule ℂ (OqSL2 q) (M ⊗[ℂ] N) := Comodule.tensor ℂ (OqSL2 q) M N
    pairedAction hq β (M := M ⊗[ℂ] N) =
      (Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ)).comp
        ((Algebra.TensorProduct.map (pairedAction hq β) (pairedAction hq β)).comp
          (Bialgebra.comulAlgHom ℂ (UqSl2 q))) := by
  let : Comodule ℂ (OqSL2 q) (M ⊗[ℂ] N) := Comodule.tensor ℂ (OqSL2 q) M N
  refine AlgHom.ext fun x ↦ TensorProduct.ext' fun m n ↦ ?_
  let r := Coalgebra.Repr.arbitrary ℂ x
  rw [pairedAction_tensor_tmul hq β r, AlgHom.comp_apply, AlgHom.comp_apply,
    Bialgebra.comulAlgHom_apply, ← r.eq]
  simp [map_sum, Module.endTensorEndAlgHom_apply]

attribute [local instance] Comodule.tensor

/-- The paired action of `E` on a tensor product of comodules: `Δ E = E ⊗ 1 + K ⊗ E`. -/
theorem pairedAction_e_tmul (x : M) (y : N) :
    pairedAction hq β (e q) (x ⊗ₜ[ℂ] y) =
      pairedAction hq β (e q) x ⊗ₜ[ℂ] y +
        pairedAction hq β (k q) x ⊗ₜ[ℂ] pairedAction hq β (e q) y := by
  rw [pairedAction_tensor]
  simp [Module.endTensorEndAlgHom_apply]

/-- The paired action of `F` on a tensor product of comodules: `Δ F = F ⊗ K⁻¹ + 1 ⊗ F`. -/
theorem pairedAction_f_tmul (x : M) (y : N) :
    pairedAction hq β (f q) (x ⊗ₜ[ℂ] y) =
      pairedAction hq β (f q) x ⊗ₜ[ℂ] pairedAction hq β (kInv q) y +
        x ⊗ₜ[ℂ] pairedAction hq β (f q) y := by
  rw [pairedAction_tensor]
  simp [Module.endTensorEndAlgHom_apply]

/-- The paired action of `K` on a tensor product of comodules. -/
theorem pairedAction_k_tmul (x : M) (y : N) :
    pairedAction hq β (k q) (x ⊗ₜ[ℂ] y) =
      pairedAction hq β (k q) x ⊗ₜ[ℂ] pairedAction hq β (k q) y := by
  rw [pairedAction_tensor]
  simp [Module.endTensorEndAlgHom_apply]

/-- The paired action of `K⁻¹` on a tensor product of comodules. -/
theorem pairedAction_kInv_tmul (x : M) (y : N) :
    pairedAction hq β (kInv q) (x ⊗ₜ[ℂ] y) =
      pairedAction hq β (kInv q) x ⊗ₜ[ℂ] pairedAction hq β (kInv q) y := by
  rw [pairedAction_tensor]
  simp [Module.endTensorEndAlgHom_apply]

/-- The paired action of `F^r` on a tensor product of comodules, from the `q`-binomial expansion
`TauCeti.UqSl2.comul_f_pow`. -/
theorem pairedAction_f_pow_tmul (r : ℕ) (x : M) (y : N) :
    pairedAction hq β (f q ^ r) (x ⊗ₜ[ℂ] y) = ∑ s ∈ Finset.range (r + 1),
      (q ^ (s * (r - s)) * quantumBinomial q r s) •
        (pairedAction hq β (f q ^ (r - s)) x ⊗ₜ[ℂ]
          pairedAction hq β (f q ^ s * kInv q ^ (r - s)) y) := by
  rw [pairedAction_tensor, AlgHom.comp_apply, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply,
    comul_f_pow]
  simp only [map_sum, map_smul, Algebra.TensorProduct.map_tmul, Module.endTensorEndAlgHom_apply,
    LinearMap.sum_apply, LinearMap.smul_apply, TensorProduct.AlgebraTensorModule.map_tmul]

end Tensor

/-- On the trivial comodule, `x` acts by its counit `ε(x)`. -/
@[simp]
theorem pairedAction_trivial {M : Type*} [AddCommMonoid M] [Module ℂ M] (x : UqSl2 q) (m : M) :
    letI : Comodule ℂ (OqSL2 q) M := Comodule.trivial
    pairedAction hq β x m = Coalgebra.counit (R := ℂ) x • m := by
  let : Comodule ℂ (OqSL2 q) M := Comodule.trivial
  rw [pairedAction_eq_convolutionAction, Comodule.convolutionAction_trivial,
    ofConv_hopfPairingConvAlgHom, hopfPairing_one_right]

/-- **The paired action on the dual comodule** is the contragredient action through the antipode:
`(x • φ)(m) = φ(S(x) • m)`, because `⟨x, S f⟩ = ⟨S x, f⟩`. -/
theorem pairedAction_dual {M : Type*} [AddCommGroup M] [Module ℂ M] [Module.Finite ℂ M]
    [Comodule ℂ (OqSL2 q) M] (x : UqSl2 q) :
    letI : Comodule ℂ (OqSL2 q) (Module.Dual ℂ M) := Comodule.dual ℂ (OqSL2 q) M
    pairedAction hq β (M := Module.Dual ℂ M) x =
      (pairedAction hq β (HopfAlgebra.antipode ℂ x)).dualMap := by
  let : Comodule ℂ (OqSL2 q) (Module.Dual ℂ M) := Comodule.dual ℂ (OqSL2 q) M
  refine LinearMap.ext fun φ ↦ LinearMap.ext fun m ↦ ?_
  rw [pairedAction_eq_convolutionAction, Comodule.convolutionAction_dual_apply,
    LinearMap.dualMap_apply, pairedAction_eq_convolutionAction]
  congr 3
  exact WithConv.ext <| LinearMap.ext fun f ↦ by simp [hopfPairing_antipode]

section Unitary

variable [Fact (IsSelfAdjoint q)]
variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M] [FiniteDimensional ℂ M]
  [Comodule ℂ (OqSL2 q) M]

/-- **The paired action on a unitary comodule is a star representation.** For real `q` and a
unitary normalization `β`, the adjoint of the action of `x` on a unitary `O_q(SL₂)`-comodule is
the action of `x*` for the compact real form of `U_q(sl₂)`. -/
theorem adjoint_pairedAction (hβ : star (β : ℂ) = q⁻¹ * (β : ℂ)⁻¹)
    (hM : Comodule.IsUnitary ℂ (OqSL2 q) M) (x : UqSl2 q) :
    LinearMap.adjoint (pairedAction hq β (M := M) x) = pairedAction hq β (star x) := by
  let b := stdOrthonormalBasis ℂ M
  -- In an orthonormal basis, `⟪bᵢ, y • bⱼ⟫` is the `(i, j)` matrix entry `⟨y, u_ij⟩`.
  have hentry (y : UqSl2 q) (i j) : ⟪b i, pairedAction hq β y (b j)⟫_ℂ =
      hopfPairing hq β y (Comodule.coefficientMatrix (C := OqSL2 q) b.toBasis i j) := by
    have h := congrFun (congrFun (toMatrix_pairedAction hq β b.toBasis y) i) j
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_toBasis] at h
    simpa using h
  symm
  refine (LinearMap.eq_adjoint_iff_basis b.toBasis b.toBasis _ _).2 fun i j ↦ ?_
  simp only [OrthonormalBasis.coe_toBasis]
  rw [← inner_conj_symm, hentry, hentry, hopfPairing_star_left hq β hβ,
    hM.antipode_coefficientMatrix, star_star]
  simp

/-- On a unitary comodule, `⟪x • v, w⟫ = ⟪v, x* • w⟫` for the compact real form. -/
theorem inner_pairedAction_left (hβ : star (β : ℂ) = q⁻¹ * (β : ℂ)⁻¹)
    (hM : Comodule.IsUnitary ℂ (OqSL2 q) M) (x : UqSl2 q) (v w : M) :
    ⟪pairedAction hq β x v, w⟫_ℂ = ⟪v, pairedAction hq β (star x) w⟫_ℂ := by
  rw [← adjoint_pairedAction hq β hβ hM, LinearMap.adjoint_inner_right]

end Unitary

end TauCeti.UqSl2
