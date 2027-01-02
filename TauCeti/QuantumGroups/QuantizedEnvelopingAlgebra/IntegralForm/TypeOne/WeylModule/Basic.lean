/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.Primitive
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Weight.Space
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.WeylLattice.BaseChange
import TauCeti.Algebra.Module.GradedModule.BaseChange
import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Constructions
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.Graded
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.WeylLattice.Rank
import TauCeti.RingTheory.TensorProduct.CentralBaseChange.Cyclic

/-!
# The Weyl modules `Δ(λ) = k ⊗_A V_A(λ)`

Let `A = ℤ[v, v⁻¹]`, let `k` be a field with an `A`-algebra structure (so with a parameter
`q ∈ kˣ`, the image of `v`), and let `U_k = k ⊗_A U_A` (`IntegralFormBaseChange`). For a weight `λ`
let `V_A(λ) = U_A · v_λ` be the Weyl lattice in the highest-weight module `V(λ)` over `ℚ(v)`
(`weylLattice`). The **Weyl module** is `Δ(λ) = k ⊗_A V_A(λ)`, a `U_k`-module by
`(r ⊗ x) (s ⊗ w) = r s ⊗ x w`. This file constructs it, its weight grading and its highest vector.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.weylModule`: the Weyl module `Δ(λ)`.
* `TauCeti.QuantizedEnvelopingAlgebra.weylModuleHighestVector`: its highest vector `1 ⊗ v_λ`.
* `TauCeti.QuantizedEnvelopingAlgebra.weylModuleGrading`: the weight grading
  `Δ(λ)_μ = k ⊗_A V_A(λ)_μ`.
* `TauCeti.QuantizedEnvelopingAlgebra.weylModuleHomPrimitive`: the `k`-linear map
  `f ↦ f (1 ⊗ v_λ)` from `Hom(Δ(λ), M)` to the primitive vectors of weight `λ`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.satisfiesWeightLaws_weylModule`: `Δ(λ)` is type-1. By
  `SatisfiesWeightLaws.unique` its weight grading is the only type-1 grading.
* `TauCeti.QuantizedEnvelopingAlgebra.span_weylModuleHighestVector`: `1 ⊗ v_λ` generates `Δ(λ)`.
* `TauCeti.QuantizedEnvelopingAlgebra.weylModuleHighestVector_ne_zero`: `1 ⊗ v_λ ≠ 0` for `λ`
  dominant; `TauCeti.QuantizedEnvelopingAlgebra.subsingleton_weylModule_of_not_isDominant`:
  `Δ(λ) = 0` for the other `λ`.
* `TauCeti.QuantizedEnvelopingAlgebra.weylModuleHighestVector_mem_toralWeightSpace`: `1 ⊗ v_λ` has
  weight `λ`.
* `TauCeti.QuantizedEnvelopingAlgebra.weylModuleGrading_piece_self`: `Δ(λ)_λ = k (1 ⊗ v_λ)`.
* `TauCeti.QuantizedEnvelopingAlgebra.bijective_algebraMap_end_weylModule`: `End Δ(λ) = k` for `λ`
  dominant.
* `TauCeti.QuantizedEnvelopingAlgebra.weylModuleHomPrimitive_injective`: a `U_k`-linear map from
  `Δ(λ)` to a type-1 module is determined by the image of `1 ⊗ v_λ`, which is a vector of weight `λ`
  killed by every `Eᵢ^(r)`, `r > 0`.
* `TauCeti.QuantizedEnvelopingAlgebra.finrank_weylModule_of_subsingleton`: in rank one, with
  `⟨λ, hᵢ⟩ = n ≥ 0`, the dimension of `Δ(λ)` is `n + 1`.
* `TauCeti.QuantizedEnvelopingAlgebra.finrank_weylModuleGrading_piece` and
  `TauCeti.QuantizedEnvelopingAlgebra.finrank_weylModuleGrading_piece_of_charZero`: the weight
  multiplicities of `Δ(λ)` are those of `V(λ)` when the kernel of `A → k` is not maximal, for
  instance in characteristic zero.

The multiplicities are not computed here when `k` has positive characteristic and `q` is a root of
unity; they would follow from the freeness of the `V_A(λ)_μ`. The other half of the universal
property is not proved either: that in finite type every primitive vector of weight `λ` in a
finite-dimensional type-1 module is the image of `1 ⊗ v_λ`. It needs the presentation of `V_A(λ)` by
generators and relations (compare Andersen, Polo and Wen, §1.20 and Proposition 1.22). It fails for
type-1 modules in general: in a Verma module over `ℚ(v)` with `λ` dominant the highest vector is
primitive, but it is not killed by any `Fᵢ^(n)`.

## References

* G. Lusztig, *Quantum groups at roots of 1*, Geom. Dedicata 35 (1990), 89–113.
* H. H. Andersen, P. Polo, K. Wen, *Representations of quantum algebras*, Invent. Math. 104
  (1991), 1–59.
-/

public section

open LaurentPolynomial _root_.Module
open scoped TensorProduct

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] {D : CartanDatum ι X Y}

attribute [local instance low] CentralBaseChange.module

/-! ### The Weyl module -/

variable {k : Type*} [Field k] [Algebra ℤ[T;T⁻¹] k] {lam : X}

variable (D k) in
/-- **The Weyl module** `Δ(λ) = k ⊗_A V_A(λ)` over a field `k` with an `A = ℤ[v, v⁻¹]`-algebra
structure, the scalar extension of the Weyl lattice `V_A(λ)` in `V(λ)` over `ℚ(v)`. -/
abbrev weylModule (lam : X) : Type _ :=
  k ⊗[ℤ[T;T⁻¹]] weylLattice D (FractionRing ℤ[T;T⁻¹]) lam

/-- `Δ(λ)` is a module over `U_k = k ⊗_A U_A`, by `(r ⊗ x) (s ⊗ w) = r s ⊗ x w`. -/
noncomputable instance : Module (IntegralFormBaseChange D k) (weylModule D k lam) :=
  CentralBaseChange.module _ _ _ _

instance : IsScalarTower k (IntegralFormBaseChange D k) (weylModule D k lam) :=
  inferInstanceAs (IsScalarTower k (k ⊗[ℤ[T;T⁻¹]] integralForm D (FractionRing ℤ[T;T⁻¹]))
    (k ⊗[ℤ[T;T⁻¹]] weylLattice D (FractionRing ℤ[T;T⁻¹]) lam))

/-! ### The highest vector -/

variable (D k lam) in
/-- The image `1 ⊗ v_λ ∈ Δ(λ)` of the highest vector. -/
noncomputable def weylModuleHighestVector : weylModule D k lam :=
  (1 : k) ⊗ₜ weylLatticeHighestVector D (FractionRing ℤ[T;T⁻¹]) lam

variable (D k lam) in
theorem weylModuleHighestVector_def : weylModuleHighestVector D k lam =
    (1 : k) ⊗ₜ weylLatticeHighestVector D (FractionRing ℤ[T;T⁻¹]) lam :=
  (rfl)

/-- **`1 ⊗ v_λ` generates `Δ(λ)`** as a `U_k`-module. -/
@[simp]
theorem span_weylModuleHighestVector :
    Submodule.span (IntegralFormBaseChange D k) {weylModuleHighestVector D k lam} = ⊤ := by
  refine eq_top_iff.mpr fun w _ => Submodule.mem_span_singleton.mpr ?_
  rw [weylModuleHighestVector_def]
  refine CentralBaseChange.exists_smul_one_tmul_eq (fun w => ?_) w
  rw [← Submodule.mem_span_singleton, span_weylLatticeHighestVector]
  exact Submodule.mem_top

/-- **`1 ⊗ v_λ` is primitive**: `Eᵢ^(r) (1 ⊗ v_λ) = 0` for `r > 0`. -/
@[simp]
theorem specializedDividedE_succ_smul_weylModuleHighestVector_eq_zero (i : ι) (r : ℕ) :
    specializedDividedE D k i (r + 1) • weylModuleHighestVector D k lam = 0 := by
  rw [specializedDividedE_def, weylModuleHighestVector]
  exact one_tmul_quantumDividedPower_e_succ_smul_weylLatticeHighestVector_eq_zero k i r

/-- **`Fᵢ^(n) (1 ⊗ v_λ) = 0`** for `n > max(⟨λ, hᵢ⟩, 0)`. -/
theorem specializedDividedF_smul_weylModuleHighestVector_eq_zero {i : ι} {n : ℕ}
    (hn : (D.coweight lam i).toNat < n) :
    specializedDividedF D k i n • weylModuleHighestVector D k lam = 0 := by
  rw [specializedDividedF_def, weylModuleHighestVector]
  exact one_tmul_quantumDividedPower_f_smul_weylLatticeHighestVector_eq_zero k hn

/-! ### The weight grading -/

section Grading

variable [DecidableEq X]

variable (D k lam) in
/-- The weight grading `Δ(λ) = ⊕_μ k ⊗_A V_A(λ)_μ`. -/
noncomputable def weylModuleGrading : InternalGrading k (weylModule D k lam) X :=
  (weylLatticeGrading D lam
    (isGenericQuantumParameter_laurentParameter (FractionRing ℤ[T;T⁻¹]))).baseChange k

theorem weylModuleGrading_piece (mu : X) :
    (weylModuleGrading D k lam).piece mu =
      ((weylLatticeGrading D lam
        (isGenericQuantumParameter_laurentParameter
          (FractionRing ℤ[T;T⁻¹]))).piece mu).baseChange k := by
  rw [weylModuleGrading, InternalGrading.baseChange_piece]

@[simp]
theorem weylModuleHighestVector_mem_weylModuleGrading_piece :
    weylModuleHighestVector D k lam ∈ (weylModuleGrading D k lam).piece lam := by
  rw [weylModuleGrading_piece, weylModuleHighestVector_def]
  exact one_tmul_weylLatticeHighestVector_mem_baseChange_weylLatticeGrading_piece k _

/-- **The highest weight space is a line**: `Δ(λ)_λ = k (1 ⊗ v_λ)`. -/
theorem weylModuleGrading_piece_self :
    (weylModuleGrading D k lam).piece lam = k ∙ weylModuleHighestVector D k lam := by
  rw [weylModuleGrading_piece, weylLatticeGrading_piece_self, Submodule.baseChange_span,
    Set.image_singleton, weylModuleHighestVector_def, TensorProduct.mk_apply]

/-- **`Δ(λ)` is type-1**: its weight grading satisfies the weight laws. -/
theorem satisfiesWeightLaws_weylModule :
    SatisfiesWeightLaws D (weylModule D k lam) (weylModuleGrading D k lam).piece where
  k_smul {mu m} hm y := by
    rw [weylModuleGrading_piece] at hm
    rw [specializedK_def, ← algebraMap_T_eq_laurentParameter_zpow]
    exact one_tmul_k_smul_of_mem_baseChange_weylLatticeGrading_piece k hm y
  toralBinomial_smul {mu m} hm y c n := by
    rw [weylModuleGrading_piece] at hm
    rw [specializedToralBinomial_def]
    exact one_tmul_toralBinomial_smul_of_mem_baseChange_weylLatticeGrading_piece k hm y c n
  simpleToralBinomial_smul {mu m} hm i n := by
    rw [weylModuleGrading_piece] at hm
    rw [specializedSimpleToralBinomial_def, ← zpow_natCast,
      ← laurentEval_comp_mapDomainAlgHom_mulRight, AlgHom.comp_apply,
      ← algebraMap_eq_laurentEval_laurentParameter]
    exact one_tmul_simpleToralBinomial_smul_of_mem_baseChange_weylLatticeGrading_piece k hm i n
  dividedE_smul_mem {mu m} hm i r := by
    rw [weylModuleGrading_piece] at hm ⊢
    rw [specializedDividedE_def]
    exact one_tmul_quantumDividedPower_e_smul_mem_baseChange_weylLatticeGrading_piece k hm i r
  dividedF_smul_mem {mu m} hm i r := by
    rw [weylModuleGrading_piece] at hm ⊢
    rw [specializedDividedF_def]
    exact one_tmul_quantumDividedPower_f_smul_mem_baseChange_weylLatticeGrading_piece k hm i r

end Grading

/-- The highest vector `1 ⊗ v_λ` of `Δ(λ)` has weight `λ`. -/
@[simp]
theorem weylModuleHighestVector_mem_toralWeightSpace :
    weylModuleHighestVector D k lam ∈ toralWeightSpace D k (weylModule D k lam) lam := by
  classical
  rw [← satisfiesWeightLaws_weylModule.piece_eq_toralWeightSpace]
  exact weylModuleHighestVector_mem_weylModuleGrading_piece

/-- **`1 ⊗ v_λ ≠ 0`** in `Δ(λ)`, for `λ` dominant, over every field `k` and every `q`. -/
theorem weylModuleHighestVector_ne_zero (hlam : D.IsDominant lam) :
    weylModuleHighestVector D k lam ≠ 0 := by
  rw [weylModuleHighestVector_def]
  exact one_tmul_weylLatticeHighestVector_ne_zero k hlam

/-- `Δ(λ) ≠ 0` for `λ` dominant. -/
theorem nontrivial_weylModule (hlam : D.IsDominant lam) : Nontrivial (weylModule D k lam) :=
  ⟨_, 0, weylModuleHighestVector_ne_zero hlam⟩

/-- `Δ(λ) = 0` for `λ` not dominant. -/
theorem subsingleton_weylModule_of_not_isDominant (hlam : ¬ D.IsDominant lam) :
    Subsingleton (weylModule D k lam) :=
  have := subsingleton_irreducibleIntegrable_of_not_isDominant
    (isGenericQuantumParameter_laurentParameter (FractionRing ℤ[T;T⁻¹])) hlam
  inferInstance

/-- `dim Δ(λ)_λ = 1` for `λ` dominant. -/
theorem finrank_weylModuleGrading_piece_self [DecidableEq X] (hlam : D.IsDominant lam) :
    finrank k ((weylModuleGrading D k lam).piece lam) = 1 := by
  rw [weylModuleGrading_piece_self, finrank_span_singleton (weylModuleHighestVector_ne_zero hlam)]

/-- **The weight multiplicities of `Δ(λ)`** are those of the module `V(λ)` over `ℚ(v)`, if the
kernel of `ℤ[v, v⁻¹] → k` is not a maximal ideal. -/
theorem finrank_weylModuleGrading_piece [DecidableEq X]
    (hk : ¬ (RingHom.ker (algebraMap ℤ[T;T⁻¹] k)).IsMaximal) (mu : X) :
    finrank k ((weylModuleGrading D k lam).piece mu) =
      finrank (FractionRing ℤ[T;T⁻¹]) (weightSpace D (laurentParameter (FractionRing ℤ[T;T⁻¹]))
        (IrreducibleIntegrable D (laurentParameter (FractionRing ℤ[T;T⁻¹])) lam) mu) := by
  rw [weylModuleGrading_piece]
  exact finrank_baseChange_weylLatticeGrading_piece _ mu k hk

/-- **In characteristic zero the weight multiplicities of `Δ(λ)`** are those of the module `V(λ)`
over `ℚ(v)`, at every `q`, roots of unity included. -/
theorem finrank_weylModuleGrading_piece_of_charZero [DecidableEq X] [CharZero k] (mu : X) :
    finrank k ((weylModuleGrading D k lam).piece mu) =
      finrank (FractionRing ℤ[T;T⁻¹]) (weightSpace D (laurentParameter (FractionRing ℤ[T;T⁻¹]))
        (IrreducibleIntegrable D (laurentParameter (FractionRing ℤ[T;T⁻¹])) lam) mu) := by
  rw [weylModuleGrading_piece]
  exact finrank_baseChange_weylLatticeGrading_piece_of_charZero _ mu k

/-- **Rank one**: with one simple root `i` and `⟨λ, hᵢ⟩ = n ≥ 0`, `dim Δ(λ) = n + 1` over every
field `k` and every `q`. -/
theorem finrank_weylModule_of_subsingleton [Subsingleton ι] (i : ι) {n : ℕ}
    (hn : D.coweight lam i = n) : finrank k (weylModule D k lam) = n + 1 :=
  finrank_baseChange_weylLattice_of_subsingleton k i hn

/-- `Δ(λ)` is finite-dimensional when `V(λ)` is. -/
instance [FiniteDimensional (FractionRing ℤ[T;T⁻¹])
      (IrreducibleIntegrable D (laurentParameter (FractionRing ℤ[T;T⁻¹])) lam)] :
    Module.Finite k (weylModule D k lam) :=
  Module.Finite.base_change _ _ _

/-! ### Maps out of `Δ(λ)` -/

/-- A `U_k`-linear map out of `Δ(λ)` is determined by the image of `1 ⊗ v_λ`. -/
@[ext high]
theorem weylModule_hom_ext {M : Type*} [AddCommGroup M] [Module (IntegralFormBaseChange D k) M]
    {f g : weylModule D k lam →ₗ[IntegralFormBaseChange D k] M}
    (h : f (weylModuleHighestVector D k lam) = g (weylModuleHighestVector D k lam)) : f = g :=
  LinearMap.ext_on span_weylModuleHighestVector (Set.eqOn_singleton.mpr h)

section Primitive

variable [DecidableEq X]

/-- `1 ⊗ v_λ` is a primitive vector of weight `λ` of `Δ(λ)`. -/
theorem weylModuleHighestVector_mem_primitiveVectors :
    weylModuleHighestVector D k lam ∈ primitiveVectors D (weylModuleGrading D k lam) lam :=
  mem_primitiveVectors.mpr ⟨weylModuleHighestVector_mem_weylModuleGrading_piece,
    specializedDividedE_succ_smul_weylModuleHighestVector_eq_zero⟩

variable {M : Type*} [AddCommGroup M] [Module k M]
  [Module (IntegralFormBaseChange D k) M] [IsScalarTower k (IntegralFormBaseChange D k) M]
  {G : InternalGrading k M X}

variable (lam) in
/-- The image of `1 ⊗ v_λ` under a `U_k`-linear map `Δ(λ) → M` to a type-1 module is a primitive
vector of weight `λ`. This is the `k`-linear map `f ↦ f (1 ⊗ v_λ)`. -/
noncomputable def weylModuleHomPrimitive (hG : SatisfiesWeightLaws D M G.piece) :
    (weylModule D k lam →ₗ[IntegralFormBaseChange D k] M) →ₗ[k] primitiveVectors D G lam where
  toFun f := ⟨f (weylModuleHighestVector D k lam),
    satisfiesWeightLaws_weylModule.map_mem_primitiveVectors hG f
      weylModuleHighestVector_mem_primitiveVectors⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem coe_weylModuleHomPrimitive (hG : SatisfiesWeightLaws D M G.piece)
    (f : weylModule D k lam →ₗ[IntegralFormBaseChange D k] M) :
    (weylModuleHomPrimitive lam hG f : M) = f (weylModuleHighestVector D k lam) :=
  (rfl)

/-- **The easy half of the universal property of `Δ(λ)`**: `Hom(Δ(λ), M)` injects into the
primitive vectors of `M_λ`, for every type-1 module `M`. -/
theorem weylModuleHomPrimitive_injective (hG : SatisfiesWeightLaws D M G.piece) :
    Function.Injective (weylModuleHomPrimitive lam hG) :=
  fun f g h => weylModule_hom_ext <| by
    rw [← coe_weylModuleHomPrimitive hG f, h, coe_weylModuleHomPrimitive]

end Primitive

/-- Every endomorphism of `Δ(λ)` is a scalar, as `Δ(λ)_λ` is spanned by the generator
`1 ⊗ v_λ`. -/
theorem exists_eq_algebraMap_end_weylModule
    (f : Module.End (IntegralFormBaseChange D k) (weylModule D k lam)) :
    ∃ c : k, algebraMap k _ c = f := by
  classical
  have h := satisfiesWeightLaws_weylModule.map_mem_piece satisfiesWeightLaws_weylModule f
    (weylModuleHighestVector_mem_weylModuleGrading_piece (D := D) (k := k) (lam := lam))
  rw [weylModuleGrading_piece_self, Submodule.mem_span_singleton] at h
  obtain ⟨c, hc⟩ := h
  exact ⟨c, weylModule_hom_ext (by rw [Module.algebraMap_end_apply, hc])⟩

variable (D k) in
/-- **`End Δ(λ) = k`** for `λ` dominant, over every field `k` and every `q`. -/
theorem bijective_algebraMap_end_weylModule (hlam : D.IsDominant lam) :
    Function.Bijective
      (algebraMap k (Module.End (IntegralFormBaseChange D k) (weylModule D k lam))) :=
  have := nontrivial_weylModule (k := k) hlam
  ⟨(algebraMap k _).injective, exists_eq_algebraMap_end_weylModule⟩

/-- `End Δ(λ)` is one-dimensional for `λ` dominant. -/
theorem finrank_end_weylModule (hlam : D.IsDominant lam) :
    finrank k (Module.End (IntegralFormBaseChange D k) (weylModule D k lam)) = 1 :=
  Module.finrank_of_bijective_algebraMap (bijective_algebraMap_end_weylModule D k hlam)

/-! ### Checks on `A₁` -/

section A₁

/-- Simply connected `A₁`, with `X = ℤω`: `dim Δ(nω) = n + 1` over every
field `k` and every `q`, the image of `v` under the `ℤ[v, v⁻¹]`-algebra structure of `k`. -/
example (n : ℕ) (k : Type*) [Field k] [Algebra ℤ[T;T⁻¹] k] :
    let D₁ := CartanDatum.rankOne (2 • LinearMap.id : Module.Dual ℤ ℤ) 1 (by simp)
    finrank k (weylModule D₁ k (n • LinearMap.id)) = n + 1 := by
  intro D₁
  exact finrank_weylModule_of_subsingleton () (by simp [D₁, CartanDatum.coweight_def])

/-- `A₁` with a central direction, `X = ℤω ⊕ ℤ`: again `dim Δ(nω) = n + 1` for every `k` and
`q`. -/
example (n : ℕ) (k : Type*) [Field k] [Algebra ℤ[T;T⁻¹] k] :
    let D₂ := CartanDatum.rankOne
      (2 • LinearMap.proj (R := ℤ) (φ := fun _ : Fin 2 ↦ ℤ) 0 : Module.Dual ℤ (Fin 2 → ℤ))
      (Pi.single 0 1) (by simp)
    let ω : Module.Dual ℤ (Fin 2 → ℤ) := LinearMap.proj 0
    finrank k (weylModule D₂ k (n • ω)) = n + 1 := by
  intro D₂ ω
  exact finrank_weylModule_of_subsingleton () (by simp [D₂, ω, CartanDatum.coweight_def])

end A₁

end TauCeti.QuantizedEnvelopingAlgebra
