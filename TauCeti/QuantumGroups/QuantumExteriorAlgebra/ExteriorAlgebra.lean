/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import TauCeti.QuantumGroups.QuantumExteriorAlgebra.Grading
import Mathlib.LinearAlgebra.QuadraticForm.Basis

/-!
# The quantum exterior algebra at `q = 1`

At `q = 1` the relations `xᵢ² = 0` and `xⱼ xᵢ = -xᵢ xⱼ` of the quantum exterior algebra are those
of the exterior algebra: for a free `R`-module `M` with basis `b` indexed by `ι`, the quantum
exterior algebra `Λ_1(R^ι)` is isomorphic to Mathlib's `ExteriorAlgebra R M`, with `xᵢ ↦ b i`
(`Module.Basis.quantumExteriorAlgebraEquivExteriorAlgebra`). For `M = Fin n → ℤ` with its standard
basis this is the specialization `v ↦ 1` of the integral quantum exterior algebra over
`ℤ[v, v⁻¹]`. The isomorphism carries the ordered monomial `x_S` to the basis vector
`b.ExteriorAlgebra S` of Mathlib's monomial basis
(`Module.Basis.quantumExteriorAlgebraEquivExteriorAlgebra_monomial`), and the `k`-th quantum
exterior power `Λ^k_1(R^ι)` onto `⋀[R]^k M`
(`Module.Basis.map_quantumExteriorAlgebraEquivExteriorAlgebra_exteriorPower`).

## Implementation notes

The inverse map comes from the universal property of `ExteriorAlgebra`, which needs `m ∧ m = 0`
for every `m`, not only for basis vectors. This follows from the relations on a basis in every
characteristic, through the expansion of the quadratic map `m ↦ f m * f m` in the basis
(`QuadraticMap.sum_polar_sub_repr_sq`): its values on the basis vanish since `xᵢ² = 0`, and its
polar form vanishes on pairs of basis vectors since distinct generators anticommute.
-/

public section

noncomputable section

namespace TauCeti.QuantumExteriorAlgebra

variable {R : Type*} [CommRing R] {ι : Type*} [LinearOrder ι]
  {M : Type*} [AddCommGroup M] [Module R M]

/-- Distinct generators of the quantum exterior algebra at `q = 1` anticommute. -/
private theorem x_mul_x_add_x_mul_x_one (i j : ι) :
    x (1 : R) i * x 1 j + x 1 j * x 1 i = 0 := by
  rcases lt_trichotomy i j with h | rfl | h
  · simp [x_mul_x_of_lt _ h]
  · rw [x_mul_x_self, add_zero]
  · simp [x_mul_x_of_lt _ h]

/-- The linear map `M → Λ_1(R^ι)` sending `b i` to `xᵢ` squares to zero. -/
private theorem constr_mul_self (b : Module.Basis ι R M) (m : M) :
    b.constr R (x (1 : R)) m * b.constr R (x 1) m = 0 := by
  let Q := LinearMap.BilinMap.toQuadraticMap <|
    (LinearMap.mul R (QuantumExteriorAlgebra (1 : R) ι)).compl₁₂ (b.constr R (x 1))
      (b.constr R (x 1))
  have hpolar : QuadraticMap.polarSym2 Q ∘ Sym2.map b = 0 := by
    ext p
    induction p using Sym2.ind with
    | _ i j =>
      simp [Q, LinearMap.BilinMap.polar_toQuadraticMap, x_mul_x_add_x_mul_x_one]
  have hsq : Q ∘ b = 0 := by
    ext i
    simp [Q]
  have := QuadraticMap.sum_polar_sub_repr_sq Q b m
  simp only [hpolar, hsq, Finsupp.linearCombination_zero, LinearMap.zero_apply, sub_self] at this
  simpa [Q] using this.symm

end TauCeti.QuantumExteriorAlgebra

namespace Module.Basis

open TauCeti TauCeti.QuantumExteriorAlgebra

variable {R : Type*} [CommRing R] {ι : Type*} [LinearOrder ι]
  {M : Type*} [AddCommGroup M] [Module R M]

/-- **The quantum exterior algebra at `q = 1` is the exterior algebra**: for a basis `b` of `M`
indexed by `ι`, the quantum exterior algebra `Λ_1(R^ι)` is isomorphic to `ExteriorAlgebra R M` by
the algebra map sending `xᵢ` to `b i`. -/
def quantumExteriorAlgebraEquivExteriorAlgebra (b : Module.Basis ι R M) :
    QuantumExteriorAlgebra (1 : R) ι ≃ₐ[R] _root_.ExteriorAlgebra R M :=
  AlgEquiv.ofAlgHom
    (lift (fun i ↦ ExteriorAlgebra.ι R (b i)) (fun i ↦ ExteriorAlgebra.ι_sq_zero _)
      fun i j _ ↦ by
        rw [neg_smul, one_smul]
        exact eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _))
    (ExteriorAlgebra.lift R ⟨b.constr R (x 1), constr_mul_self b⟩)
    (ExteriorAlgebra.hom_ext <| b.ext fun i ↦ by simp)
    (algHom_ext fun i ↦ by simp)

/-- `Module.Basis.quantumExteriorAlgebraEquivExteriorAlgebra` sends `xᵢ` to `b i`. -/
@[simp]
theorem quantumExteriorAlgebraEquivExteriorAlgebra_x (b : Module.Basis ι R M) (i : ι) :
    b.quantumExteriorAlgebraEquivExteriorAlgebra (x 1 i) = ExteriorAlgebra.ι R (b i) := by
  simp [quantumExteriorAlgebraEquivExteriorAlgebra]

/-- The inverse of `Module.Basis.quantumExteriorAlgebraEquivExteriorAlgebra` sends `b i` to
`xᵢ`. -/
@[simp]
theorem quantumExteriorAlgebraEquivExteriorAlgebra_symm_ι (b : Module.Basis ι R M) (i : ι) :
    b.quantumExteriorAlgebraEquivExteriorAlgebra.symm (ExteriorAlgebra.ι R (b i)) = x 1 i := by
  rw [AlgEquiv.symm_apply_eq, quantumExteriorAlgebraEquivExteriorAlgebra_x]

/-- `Module.Basis.quantumExteriorAlgebraEquivExteriorAlgebra` sends the ordered monomial `x_S` to
the vector `b.ExteriorAlgebra S` of the basis of `ExteriorAlgebra R M` induced by `b`. -/
@[simp]
theorem quantumExteriorAlgebraEquivExteriorAlgebra_monomial (b : Module.Basis ι R M)
    (S : Finset ι) :
    b.quantumExteriorAlgebraEquivExteriorAlgebra (monomial 1 S) = b.ExteriorAlgebra S := by
  rw [monomial_def, map_orderedProd, ExteriorAlgebra.basis_apply_ofCard b rfl,
    ExteriorAlgebra.ιMulti_family, ExteriorAlgebra.ιMulti_apply, orderedProd_def]
  simp only [quantumExteriorAlgebraEquivExteriorAlgebra_x, Function.comp_apply,
    Set.powersetCard.ofFinEmbEquiv_symm_apply, Set.powersetCard.val_ofCard]
  congr 1
  refine List.ext_get (by simp) fun n _ _ ↦ ?_
  simp [Finset.orderEmbOfFin_apply]

/-- `Module.Basis.quantumExteriorAlgebraEquivExteriorAlgebra` maps the `k`-th quantum exterior
power `Λ^k_1(R^ι)` onto the `k`-th exterior power `⋀[R]^k M`. -/
theorem map_quantumExteriorAlgebraEquivExteriorAlgebra_exteriorPower (b : Module.Basis ι R M)
    (k : ℕ) :
    (QuantumExteriorAlgebra.exteriorPower 1 ι k).map
      b.quantumExteriorAlgebraEquivExteriorAlgebra.toLinearMap = ⋀[R]^k M := by
  have h := Submodule.map_pow (M := Submodule.span R (Set.range (x (1 : R) : ι → _)))
    b.quantumExteriorAlgebraEquivExteriorAlgebra.toAlgHom k
  rw [AlgEquiv.toAlgHom_toLinearMap] at h
  rw [exteriorPower_def, h, ExteriorAlgebra.exteriorPower, Submodule.map_span, ← Set.range_comp,
    LinearMap.range_eq_map, ← b.span_eq, Submodule.map_span, ← Set.range_comp]
  congr 3 with i
  exact quantumExteriorAlgebraEquivExteriorAlgebra_x b i

end Module.Basis
