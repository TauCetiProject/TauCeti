/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Functoriality
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.IrreducibleIntegrable.ChangeOfDatum
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.WeylLattice.Basic
public import TauCeti.RingTheory.TensorProduct.CentralBaseChange.Basic
import TauCeti.LinearAlgebra.LinearMap.Ker

/-!
# The Weyl lattices under change of root datum

Let `φ : D → D'` be a morphism of Cartan data, with transpose `φ^* : X' → X` on weights, and let
`λ ∈ X'`. The map `V(φ^* λ) → V(λ)` of `Module/IrreducibleIntegrable/ChangeOfDatum.lean` carries the
lattice `V_A(φ^* λ)` onto `V_A(λ)`, so `V_A(φ^* λ)` is the restriction of `V_A(λ)` along
`U_A(D) → U_A(D')`. The weight `λ` need not be dominant, the map `φ^*` need not be injective or
surjective, and the parameter `v` can be a root of unity. The parameter is the image of the
invertible element `T` of `ℤ[T;T⁻¹]`, so it is never zero.

It follows that, for every commutative `A`-algebra `R` with `A = ℤ[T;T⁻¹]`, the module
`R ⊗_A V_A(φ^* λ)` is the restriction of `R ⊗_A V_A(λ)` along `R ⊗_A U_A(D) → R ⊗_A U_A(D')`.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.weylLatticeWeightMapHom`: the map `V_A(φ^* λ) → V_A(λ)`.
* `TauCeti.QuantizedEnvelopingAlgebra.baseChangeWeylLatticeWeightMapEquiv`: the isomorphism
  `R ⊗_A V_A(φ^* λ) ≃ R ⊗_A V_A(λ)`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.weylLatticeWeightMapHom_bijective`: the map is bijective.
* `TauCeti.QuantizedEnvelopingAlgebra.baseChangeWeylLatticeWeightMapEquiv_smul`: the isomorphism
  over `R` carries the action of `x ∈ R ⊗_A U_A(D)` to the action of its image in `R ⊗_A U_A(D')`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §3.1 and §3.5.
-/

public section

open LaurentPolynomial
open scoped TensorProduct

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y X' Y' K : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X']
  [AddCommGroup Y'] [Field K] [DecidableEq ι] {D : CartanDatum ι X Y} {D' : CartanDatum ι X' Y'}
  (φ : CartanDatum.Hom D D')

variable [Algebra ℤ[T;T⁻¹] K]

local notation "v" => laurentParameter K

open IrreducibleIntegrable

/-- The map `V(φ^* λ) → V(λ)` carries `V_A(φ^* λ)` into `V_A(λ)`. -/
theorem weightMapHom_mem_weylLattice {lam : X'} {m : IrreducibleIntegrable D v (φ.weightMap lam)}
    (hm : m ∈ weylLattice D K (φ.weightMap lam)) :
    weightMapHom φ v lam m ∈ weylLattice D' K lam := by
  obtain ⟨x, hx, rfl⟩ := mem_weylLattice_iff.mp hm
  rw [weightMapHom_smul, weightMapHom_highestVector]
  exact smul_mem_weylLattice (map_mem_integralForm φ hx) highestVector_mem_weylLattice

variable (K) in
/-- The map `V_A(φ^* λ) → V_A(λ)`, `x v_(φ^* λ) ↦ φ(x) v_λ`, of a morphism `φ : D → D'` of Cartan
data. -/
noncomputable def weylLatticeWeightMapHom (lam : X') :
    weylLattice D K (φ.weightMap lam) →ₗ[ℤ[T;T⁻¹]] weylLattice D' K lam :=
  ((weightMapHom φ v lam).restrictScalars ℤ[T;T⁻¹]).restrict
    (p := (weylLattice D K (φ.weightMap lam)).restrictScalars ℤ[T;T⁻¹])
    (q := (weylLattice D' K lam).restrictScalars ℤ[T;T⁻¹])
    fun _ hm => weightMapHom_mem_weylLattice φ hm

variable {lam : X'}

@[simp]
theorem coe_weylLatticeWeightMapHom (m : weylLattice D K (φ.weightMap lam)) :
    (weylLatticeWeightMapHom K φ lam m : IrreducibleIntegrable D' v lam) =
      weightMapHom φ v lam m :=
  -- The elements of the lattices do not change when the scalars are restricted to `ℤ[T;T⁻¹]`.
  (LinearMap.coe_restrict_apply (f := (weightMapHom φ v lam).restrictScalars ℤ[T;T⁻¹])
    (p := (weylLattice D K (φ.weightMap lam)).restrictScalars ℤ[T;T⁻¹])
    (q := (weylLattice D' K lam).restrictScalars ℤ[T;T⁻¹])
    (fun _ hm => weightMapHom_mem_weylLattice φ hm) m).trans (LinearMap.restrictScalars_apply ..)

/-- The map `V_A(φ^* λ) → V_A(λ)` sends the highest vector to the highest vector. -/
@[simp]
theorem weylLatticeWeightMapHom_highestVector :
    weylLatticeWeightMapHom K φ lam (weylLatticeHighestVector D K (φ.weightMap lam)) =
      weylLatticeHighestVector D' K lam :=
  Subtype.ext (by simp)

-- Not a `simp` lemma: on the left side, `simp` first tries general lemmas on scalar multiplication,
-- and their search for an action of `U_A(D)` on `V_A(λ)` times out.
/-- The map `V_A(φ^* λ) → V_A(λ)` carries the action of `x ∈ U_A(D)` to the action of `φ(x)`. -/
theorem weylLatticeWeightMapHom_smul (x : integralForm D K)
    (m : weylLattice D K (φ.weightMap lam)) :
    weylLatticeWeightMapHom K φ lam (x • m) =
      integralFormMap K φ x • weylLatticeWeightMapHom K φ lam m :=
  Subtype.ext (by simp [Subalgebra.smul_def])

/-- **`V_A(φ^* λ)` is the restriction of `V_A(λ)`** along `U_A(D) → U_A(D')`, for every weight `λ`
and every `v`. -/
theorem weylLatticeWeightMapHom_bijective :
    Function.Bijective (weylLatticeWeightMapHom K φ lam) := by
  refine ⟨LinearMap.injective_restrict
    (f := (weightMapHom φ v lam).restrictScalars ℤ[T;T⁻¹])
    (weightMapHom_bijective φ (laurentParameter_ne_zero K)).injective _, fun ⟨w, hw⟩ => ?_⟩
  -- The negative part of `U_A(D')` is contained in the image of `U_A(D)`.
  obtain ⟨x, hx, rfl⟩ := mem_weylLattice_iff_negative.mp hw
  have hle : integralFormNegative D' K ≤
      (integralForm D K).map ((map φ v).restrictScalars ℤ[T;T⁻¹]) :=
    integralFormNegative_le_iff.mpr fun i n =>
      ⟨_, quantumDividedPower_f_mem_integralForm i n, by
        simp [map_quantumDividedPower, φ.symmetrizer_eq]⟩
  obtain ⟨y, hy, rfl⟩ := hle hx
  exact ⟨⟨y • highestVector D v (φ.weightMap lam),
    smul_mem_weylLattice hy highestVector_mem_weylLattice⟩, Subtype.ext (by simp)⟩

/-! ### Scalar extensions -/

section BaseChange

attribute [local instance low] CentralBaseChange.module

variable (K) (R : Type*) [CommRing R] [Algebra ℤ[T;T⁻¹] R]

/-- **`R ⊗_A V_A(φ^* λ)` is the restriction of `R ⊗_A V_A(λ)`** along
`R ⊗_A U_A(D) → R ⊗_A U_A(D')`, for `A = ℤ[T;T⁻¹]`, every commutative `A`-algebra `R` and every
weight `λ`. -/
noncomputable def baseChangeWeylLatticeWeightMapEquiv (lam : X') :
    R ⊗[ℤ[T;T⁻¹]] weylLattice D K (φ.weightMap lam) ≃ₗ[R] R ⊗[ℤ[T;T⁻¹]] weylLattice D' K lam :=
  (LinearEquiv.ofBijective _ (weylLatticeWeightMapHom_bijective φ)).baseChange ℤ[T;T⁻¹] R _ _

variable {K R}

/-- The isomorphism `R ⊗_A V_A(φ^* λ) ≃ R ⊗_A V_A(λ)` is the scalar extension of the map
`V_A(φ^* λ) → V_A(λ)`. -/
@[simp]
theorem baseChangeWeylLatticeWeightMapEquiv_tmul (r : R)
    (w : weylLattice D K (φ.weightMap lam)) :
    baseChangeWeylLatticeWeightMapEquiv K φ R lam (r ⊗ₜ[ℤ[T;T⁻¹]] w) =
      r ⊗ₜ[ℤ[T;T⁻¹]] weylLatticeWeightMapHom K φ lam w := by
  rw [baseChangeWeylLatticeWeightMapEquiv, LinearEquiv.baseChange_tmul,
    LinearEquiv.ofBijective_apply]

/-- The isomorphism `R ⊗_A V_A(φ^* λ) ≃ R ⊗_A V_A(λ)` maps `1 ⊗ v_(φ^* λ)` to `1 ⊗ v_λ`. -/
theorem baseChangeWeylLatticeWeightMapEquiv_one_tmul_highestVector :
    baseChangeWeylLatticeWeightMapEquiv K φ R lam
        ((1 : R) ⊗ₜ[ℤ[T;T⁻¹]] weylLatticeHighestVector D K (φ.weightMap lam)) =
      (1 : R) ⊗ₜ[ℤ[T;T⁻¹]] weylLatticeHighestVector D' K lam := by
  simp

-- Not a `simp` lemma, for the same reason as `weylLatticeWeightMapHom_smul`.
/-- The isomorphism `R ⊗_A V_A(φ^* λ) ≃ R ⊗_A V_A(λ)` carries the action of `x ∈ R ⊗_A U_A(D)` to
the action of its image in `R ⊗_A U_A(D')`. -/
theorem baseChangeWeylLatticeWeightMapEquiv_smul (x : R ⊗[ℤ[T;T⁻¹]] integralForm D K)
    (m : R ⊗[ℤ[T;T⁻¹]] weylLattice D K (φ.weightMap lam)) :
    baseChangeWeylLatticeWeightMapEquiv K φ R lam (x • m) =
      Algebra.TensorProduct.map (AlgHom.id R R) (integralFormMap K φ) x •
        baseChangeWeylLatticeWeightMapEquiv K φ R lam m := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [add_smul, map_add, hx, hy]
  | tmul r x =>
    induction m using TensorProduct.inductionOn with
    | add m n hm hn => simp only [smul_add, map_add, hm, hn]
    | tmul s w =>
      simp only [CentralBaseChange.tmul_smul_tmul, baseChangeWeylLatticeWeightMapEquiv_tmul,
        weylLatticeWeightMapHom_smul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]

end BaseChange

end TauCeti.QuantizedEnvelopingAlgebra
