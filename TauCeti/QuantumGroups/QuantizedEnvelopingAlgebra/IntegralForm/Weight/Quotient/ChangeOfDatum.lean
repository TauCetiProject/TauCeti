/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.SimpleModule.Basic
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Functoriality
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Weight.Grading
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Weight.Quotient
import Mathlib.Algebra.Algebra.Subalgebra.Pointwise
import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.WeightMap
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Weight.Degree
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Weight.Quotient.BaseChange
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Weight.Quotient.Generic

/-!
# The modules `U_R 1_μ` and morphisms of Cartan data

Let `A = ℤ[v, v⁻¹]`, let `R` be a commutative `A`-algebra, and let `φ : D → D'` be a morphism of
Cartan data, with transpose `φ^* : X' → X` on weights. The induced map `U_R(D) → U_R(D')` is in
general neither injective nor surjective. This file shows that it induces an isomorphism
`U_R(D) 1_(φ^* μ) ≃ U_R(D') 1_μ`, `u 1 ↦ φ(u) 1`, for every weight `μ` of `D'`. The isomorphism
carries the action of `u ∈ U_R(D)` to the action of `φ(u)`.

The proof reduces to `R = A` by base change. The left ideal defining `U_A 1_μ` is the intersection
of `U_A` with the left ideal of `μ` in `U_v`, and these left ideals of `U_v(D)` and `U_v(D')`
correspond to each other, which gives injectivity. Every element of `U_A 1_μ` is `w 1_μ` for some
`w ∈ U_A⁻ U_A⁺`, and `U_A⁻ U_A⁺` does not depend on the lattices of the datum, which gives
surjectivity.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.weightQuotientMap`: the map
  `U_R(D) 1_(φ^* μ) → U_R(D') 1_μ`.
* `TauCeti.QuantizedEnvelopingAlgebra.weightQuotientMapEquiv`: the map as an isomorphism.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.weightQuotientMap_smul`: compatibility with the actions.
* `TauCeti.QuantizedEnvelopingAlgebra.weightQuotientMap_bijective`: the map is bijective.
* `TauCeti.QuantizedEnvelopingAlgebra.exists_sub_specializedFormMap_mem_integralFormWeightIdeal`:
  every element of `U_R(D')` is congruent to the image of an element of `U_R(D)` modulo the left
  ideal of a weight.
* `TauCeti.QuantizedEnvelopingAlgebra.map_mem_toralWeightSpace_weightMap`: an `R`-linear map
  `π : P → M` that carries the action of `φ(u)` to the action of `u` sends weight `μ` to weight
  `φ^* μ`.
* `TauCeti.QuantizedEnvelopingAlgebra.map_smul_eq_zero_of_injOn_weightMap`: if moreover `P` has a
  weight grading and `φ^*` is injective on its support, the set of `μ` with `P_μ ≠ 0`, then the
  kernel of `π` is stable under `U_R(D')`.
* `TauCeti.QuantizedEnvelopingAlgebra.IsWeightGrading.isSimpleModule_iff_of_specializedFormMap`: a
  `U_R(D')`-module with a weight grading is simple if and only if its restriction to `U_R(D)` is.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §23.1 and §23.2.
-/

public section

open LaurentPolynomial
open scoped TensorProduct

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y X' Y' : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X'] [AddCommGroup Y']
  [DecidableEq ι] {D : CartanDatum ι X Y} {D' : CartanDatum ι X' Y'}

local notation "A" => ℤ[T;T⁻¹]
local notation "K₀" => FractionRing ℤ[T;T⁻¹]
local notation "v" => laurentParameter (FractionRing ℤ[T;T⁻¹])

/-! ### The map of a morphism of Cartan data -/

section Map

variable (R : Type*) [CommRing R] [Algebra ℤ[T;T⁻¹] R] (φ : CartanDatum.Hom D D') (μ : X')

variable {φ μ} in
/-- The map `U_R(D) → U_R(D')` sends the left ideal of `φ^* μ` into the left ideal of `μ`. -/
theorem specializedFormMap_mem_integralFormWeightIdeal {u : IntegralFormBaseChange D R}
    (hu : u ∈ integralFormWeightIdeal D R (φ.weightMap μ)) :
    specializedFormMap R φ u ∈ integralFormWeightIdeal D' R μ := by
  suffices h : integralFormWeightIdeal D R (φ.weightMap μ) ≤
      (integralFormWeightIdeal D' R μ).comap (specializedFormMap R φ) from h hu
  rw [integralFormWeightIdeal_def, integralFormWeightIdeal_def, Ideal.span_le]
  rintro _ (⟨y, rfl⟩ | ⟨p, rfl⟩) <;> refine Ideal.mem_comap.2 (Ideal.subset_span ?_)
  · exact Or.inl ⟨φ.toLinearMap y, by simp⟩
  · exact Or.inr ⟨(φ.toLinearMap p.1, p.2.1, p.2.2), by simp⟩

/-- **The map `U_R(D) 1_(φ^* μ) → U_R(D') 1_μ`**, `u 1 ↦ φ(u) 1`, for a morphism `φ : D → D'` of
Cartan data and a weight `μ` of `D'`. -/
noncomputable def weightQuotientMap :
    WeightQuotient D R (φ.weightMap μ) →ₗ[R] WeightQuotient D' R μ :=
  ((integralFormWeightIdeal D R (φ.weightMap μ)).restrictScalars R).liftQ
      ((integralFormWeightIdeal D' R μ).mkQ.restrictScalars R ∘ₗ
        (specializedFormMap R φ).toLinearMap)
      (fun _ hu => (Submodule.Quotient.mk_eq_zero _).2
        (specializedFormMap_mem_integralFormWeightIdeal R hu)) ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv R _).symm.toLinearMap

variable {R φ μ}

@[simp]
theorem weightQuotientMap_mk (u : IntegralFormBaseChange D R) :
    weightQuotientMap R φ μ (Submodule.Quotient.mk u) =
      Submodule.Quotient.mk (specializedFormMap R φ u) := (rfl)

@[simp]
theorem weightQuotientMap_weightGenerator :
    weightQuotientMap R φ μ (weightGenerator D R (φ.weightMap μ)) = weightGenerator D' R μ := by
  rw [weightGenerator_def, weightQuotientMap_mk, map_one, weightGenerator_def]

-- Not a `simp` lemma: on the left side, `simp` first tries general lemmas on scalar multiplication,
-- and their search for an action of `U_R(D)` on `U_R(D') 1_μ` times out.
/-- The map `U_R(D) 1_(φ^* μ) → U_R(D') 1_μ` carries the action of `u ∈ U_R(D)` to the action of
`φ(u)`. -/
theorem weightQuotientMap_smul (u : IntegralFormBaseChange D R)
    (x : WeightQuotient D R (φ.weightMap μ)) :
    weightQuotientMap R φ μ (u • x) = specializedFormMap R φ u • weightQuotientMap R φ μ x := by
  obtain ⟨u', rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [← Submodule.Quotient.mk_smul, weightQuotientMap_mk, weightQuotientMap_mk,
    ← Submodule.Quotient.mk_smul, smul_eq_mul, smul_eq_mul, map_mul]

/-! ### Bijectivity -/

private theorem weightQuotientMap_injective_laurent :
    Function.Injective (weightQuotientMap A φ μ) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨u, rfl⟩ :=
    TensorProduct.mk_surjective A (integralForm D K₀) A Function.surjective_id u
  rwa [TensorProduct.mk_apply, weightQuotientMap_mk, Submodule.Quotient.mk_eq_zero,
    specializedFormMap_tmul, one_tmul_mem_integralFormWeightIdeal_iff,
    coe_integralFormMap, map_mem_weightLeftIdeal_iff φ (laurentParameter_ne_zero K₀),
    ← one_tmul_mem_integralFormWeightIdeal_iff, ← Submodule.Quotient.mk_eq_zero] at hx

/-- The products `x⁻ x⁺` with `x^± ∈ U_A^±(D')` are in the image of `U_A(D)`: the divided powers of
the `Eᵢ` and `Fᵢ` do not depend on the lattices of the datum. -/
private theorem mem_range_integralFormMap (φ : CartanDatum.Hom D D') {w : integralForm D' K₀}
    (hw : (w : QuantizedEnvelopingAlgebra D' v) ∈
      Subalgebra.toSubmodule (integralFormNegative D' K₀) *
        Subalgebra.toSubmodule (integralFormPositive D' K₀)) :
    ∃ u, integralFormMap K₀ φ u = w := by
  let S := ((integralForm D' K₀).val.comp (integralFormMap K₀ φ)).range
  have hN : integralFormNegative D' K₀ ≤ S := integralFormNegative_le_iff.2 fun i n =>
    ⟨⟨_, quantumDividedPower_f_mem_integralForm i n⟩, by
      simp [map_quantumDividedPower, φ.symmetrizer_eq]⟩
  have hP : integralFormPositive D' K₀ ≤ S := integralFormPositive_le_iff.2 fun i n =>
    ⟨⟨_, quantumDividedPower_e_mem_integralForm i n⟩, by
      simp [map_quantumDividedPower, φ.symmetrizer_eq]⟩
  obtain ⟨u, hu⟩ := ((mul_le_mul' (Subalgebra.toSubmodule.monotone hN)
    (Subalgebra.toSubmodule.monotone hP)).trans
      (Subalgebra.isIdempotentElem_toSubmodule S).eq.le) hw
  exact ⟨u, Subtype.ext hu⟩

private theorem weightQuotientMap_surjective_laurent :
    Function.Surjective (weightQuotientMap A φ μ) := fun x => by
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨u, rfl⟩ :=
    TensorProduct.mk_surjective A (integralForm D' K₀) A Function.surjective_id u
  obtain ⟨w, hw, h⟩ := exists_mem_mul_mk_one_tmul_eq μ u
  obtain ⟨u', rfl⟩ := mem_range_integralFormMap φ hw
  refine ⟨Submodule.Quotient.mk ((1 : A) ⊗ₜ[A] u'), ?_⟩
  rw [weightQuotientMap_mk, specializedFormMap_tmul, h, TensorProduct.mk_apply]

variable (R φ μ)

/-- The maps for `A = ℤ[v, v⁻¹]` and for `R` correspond to each other under base change. -/
private theorem weightQuotientMap_comp_baseChangeEquiv :
    weightQuotientMap R φ μ ∘ₗ (weightQuotientBaseChangeEquiv D A R (φ.weightMap μ)).toLinearMap =
      (weightQuotientBaseChangeEquiv D' A R μ).toLinearMap ∘ₗ
        (weightQuotientMap A φ μ).baseChange R := by
  refine TensorProduct.AlgebraTensorModule.ext fun r x => ?_
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨u, rfl⟩ :=
    TensorProduct.mk_surjective A (integralForm D K₀) A Function.surjective_id u
  simp only [TensorProduct.mk_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearMap.baseChange_tmul, weightQuotientMap_mk, weightQuotientBaseChangeEquiv_tmul_mk,
    specializedFormMap_tmul, specializedMap_tmul, map_smul, Submodule.Quotient.mk_smul, map_one]

/-- **Change of root datum identifies the modules `U_R 1_μ`**: the map
`U_R(D) 1_(φ^* μ) → U_R(D') 1_μ` is bijective, for every commutative `ℤ[v, v⁻¹]`-algebra `R`. -/
theorem weightQuotientMap_bijective : Function.Bijective (weightQuotientMap R φ μ) := by
  let e := LinearEquiv.ofBijective (weightQuotientMap A φ μ)
    ⟨weightQuotientMap_injective_laurent, weightQuotientMap_surjective_laurent⟩
  have h : weightQuotientMap R φ μ =
      ((weightQuotientBaseChangeEquiv D A R (φ.weightMap μ)).symm ≪≫ₗ e.baseChange A R _ _ ≪≫ₗ
        weightQuotientBaseChangeEquiv D' A R μ).toLinearMap := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨x, rfl⟩ := (weightQuotientBaseChangeEquiv D A R (φ.weightMap μ)).surjective x
    rw [LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
      LinearEquiv.symm_apply_apply]
    exact LinearMap.congr_fun (weightQuotientMap_comp_baseChangeEquiv R φ μ) x
  rw [h]
  exact LinearEquiv.bijective _

/-- **The isomorphism `U_R(D) 1_(φ^* μ) ≃ U_R(D') 1_μ`**, `u 1 ↦ φ(u) 1`, for a morphism
`φ : D → D'` of Cartan data and a weight `μ` of `D'`. -/
noncomputable def weightQuotientMapEquiv :
    WeightQuotient D R (φ.weightMap μ) ≃ₗ[R] WeightQuotient D' R μ :=
  LinearEquiv.ofBijective (weightQuotientMap R φ μ) (weightQuotientMap_bijective R φ μ)

variable {R φ μ}

@[simp]
theorem weightQuotientMapEquiv_apply (x : WeightQuotient D R (φ.weightMap μ)) :
    weightQuotientMapEquiv R φ μ x = weightQuotientMap R φ μ x := (rfl)

@[simp]
theorem weightQuotientMapEquiv_symm_mk_specializedFormMap (u : IntegralFormBaseChange D R) :
    (weightQuotientMapEquiv R φ μ).symm (Submodule.Quotient.mk (specializedFormMap R φ u)) =
      Submodule.Quotient.mk u := by
  rw [LinearEquiv.symm_apply_eq, weightQuotientMapEquiv_apply, weightQuotientMap_mk]

@[simp]
theorem weightQuotientMapEquiv_symm_weightGenerator :
    (weightQuotientMapEquiv R φ μ).symm (weightGenerator D' R μ) =
      weightGenerator D R (φ.weightMap μ) := by
  rw [LinearEquiv.symm_apply_eq, weightQuotientMapEquiv_apply, weightQuotientMap_weightGenerator]

-- Not a `simp` lemma: on the left side, `simp` first tries general lemmas on scalar multiplication,
-- and their search for an action of `U_R(D')` on `U_R(D) 1_(φ^* μ)` times out.
/-- The inverse isomorphism carries the action of `φ(u)` to the action of `u ∈ U_R(D)`. -/
theorem weightQuotientMapEquiv_symm_smul (u : IntegralFormBaseChange D R)
    (y : WeightQuotient D' R μ) :
    (weightQuotientMapEquiv R φ μ).symm (specializedFormMap R φ u • y) =
      u • (weightQuotientMapEquiv R φ μ).symm y := by
  rw [LinearEquiv.symm_apply_eq, weightQuotientMapEquiv_apply, weightQuotientMap_smul,
    ← weightQuotientMapEquiv_apply, LinearEquiv.apply_symm_apply]

/-- The left ideal of `φ^* μ` in `U_R(D)` is the preimage of the left ideal of `μ` in `U_R(D')`. -/
theorem specializedFormMap_mem_integralFormWeightIdeal_iff {u : IntegralFormBaseChange D R} :
    specializedFormMap R φ u ∈ integralFormWeightIdeal D' R μ ↔
      u ∈ integralFormWeightIdeal D R (φ.weightMap μ) := by
  rw [← Submodule.Quotient.mk_eq_zero, ← weightQuotientMap_mk,
    map_eq_zero_iff _ (weightQuotientMap_bijective R φ μ).injective, Submodule.Quotient.mk_eq_zero]

end Map

/-! ### Modules -/

section Module

variable {R : Type*} [CommRing R] [Algebra ℤ[T;T⁻¹] R]

/-- Every element of `U_R(D')` is congruent to the image of an element of `U_R(D)` modulo the left
ideal of `μ`. So the two act in the same way on vectors of weight `μ`. -/
theorem exists_sub_specializedFormMap_mem_integralFormWeightIdeal (φ : CartanDatum.Hom D D')
    (μ : X') (u' : IntegralFormBaseChange D' R) :
    ∃ u, u' - specializedFormMap R φ u ∈ integralFormWeightIdeal D' R μ := by
  obtain ⟨x, hx⟩ := (weightQuotientMap_bijective R φ μ).surjective (Submodule.Quotient.mk u')
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [weightQuotientMap_mk] at hx
  exact ⟨u, (Submodule.Quotient.eq _).mp hx.symm⟩

variable {M : Type*} [AddCommGroup M] [Module R M] [Module (IntegralFormBaseChange D R) M]
  [IsScalarTower R (IntegralFormBaseChange D R) M]
  {P : Type*} [AddCommGroup P] [Module R P] [Module (IntegralFormBaseChange D' R) P]
  [IsScalarTower R (IntegralFormBaseChange D' R) P] {φ : CartanDatum.Hom D D'} {π : P →ₗ[R] M}

/-- An `R`-linear map `π : P → M` that carries the action of `φ(u)` to the action of `u` sends
vectors of weight `μ` for `D'` to vectors of weight `φ^* μ` for `D`. -/
theorem map_mem_toralWeightSpace_weightMap
    (hπ : ∀ u p, π (specializedFormMap R φ u • p) = u • π p) {μ : X'} {p : P}
    (hp : p ∈ toralWeightSpace D' R P μ) : π p ∈ toralWeightSpace D R M (φ.weightMap μ) := by
  refine integralFormWeightIdeal_le_ker_toSpanSingleton_iff.mp fun u hu => ?_
  have h := integralFormWeightIdeal_le_ker_toSpanSingleton_iff.mpr hp
    (specializedFormMap_mem_integralFormWeightIdeal R hu)
  rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply] at h ⊢
  rw [← hπ, h, map_zero]

/-- Let `P` be a `U_R(D')`-module with a weight grading, and let `π : P → M` be an `R`-linear map
that carries the action of `φ(u)` to the action of `u`. If the transpose `φ^*` is injective on the
support of the grading, the set of `μ` with `P_μ ≠ 0`, then the kernel of `π` is stable under
`U_R(D')`. -/
theorem map_smul_eq_zero_of_injOn_weightMap [DecidableEq X'] {G : InternalGrading R P X'}
    (hG : IsWeightGrading D' G) (hφ : Set.InjOn φ.weightMap {μ | G.piece μ ≠ ⊥})
    (hπ : ∀ u p, π (specializedFormMap R φ u • p) = u • π p) (u' : IntegralFormBaseChange D' R)
    {p : P} (hp : π p = 0) : π (u' • p) = 0 := by
  classical
  let x (μ : X') : P := DirectSum.decompose G.piece p μ
  let S := (DirectSum.decompose G.piece p).support
  have hx (μ : X') : x μ ∈ G.piece μ := (DirectSum.decompose G.piece p μ).property
  have hsum : ∑ μ ∈ S, x μ = p := DirectSum.sum_support_decompose G.piece p
  have hS : Set.InjOn φ.weightMap (S : Set X') := hφ.mono fun μ hμ =>
    (Submodule.ne_bot_iff _).mpr ⟨x μ, hx μ, (DirectSum.mem_support_decompose_iff G.piece).mp hμ⟩
  have hinj : Function.Injective fun μ : S => φ.weightMap μ := hS.injective
  -- The components of `p` are in the kernel, since their images have different weights.
  have h0 (μ : X') (hμ : μ ∈ S) : π (x μ) = 0 :=
    (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp
      ((iSupIndep_toralWeightSpace D R M).comp hinj) Finset.univ (fun ν => π (x ν))
      (fun ν _ => map_mem_toralWeightSpace_weightMap hπ (hG.piece_le ν (hx ν)))
      (by rw [Finset.sum_coe_sort S fun ν => π (x ν), ← map_sum, hsum, hp]) ⟨μ, hμ⟩
      (Finset.mem_univ _)
  rw [← hsum, Finset.smul_sum, map_sum]
  refine Finset.sum_eq_zero fun μ hμ => ?_
  obtain ⟨u, hu⟩ := exists_sub_specializedFormMap_mem_integralFormWeightIdeal φ μ u'
  have h := integralFormWeightIdeal_le_ker_toSpanSingleton_iff.mpr (hG.piece_le μ (hx μ)) hu
  rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, sub_smul, sub_eq_zero] at h
  rw [h, hπ, h0 μ hμ, smul_zero]

/-- **A `U_R(D')`-module with a weight grading is simple if and only if its restriction to `U_R(D)`
is simple**, for every morphism `φ : D → D'` of Cartan data and every commutative
`ℤ[v, v⁻¹]`-algebra `R`. The hypothesis `hφ` says that `e` identifies `M` with the restriction of
`P`. The weights of a simple module lie in one coset of the root lattice, and the transpose `φ^*` is
injective on each coset, although it need not be injective. -/
theorem IsWeightGrading.isSimpleModule_iff_of_specializedFormMap [DecidableEq X']
    {G : InternalGrading R P X'} (hG : IsWeightGrading D' G) (φ : CartanDatum.Hom D D')
    (e : M ≃ₗ[R] P) (hφ : ∀ u m, e (u • m) = specializedFormMap R φ u • e m) :
    IsSimpleModule (IntegralFormBaseChange D R) M ↔
      IsSimpleModule (IntegralFormBaseChange D' R) P := by
  constructor <;> intro h
  · have := IsSimpleModule.nontrivial (IntegralFormBaseChange D R) M
    have := e.symm.toEquiv.nontrivial
    let g : M →ₛₗ[(specializedFormMap R φ).toRingHom] P :=
      { toFun := e, map_add' := map_add e, map_smul' := hφ }
    have hg (N : Submodule (IntegralFormBaseChange D' R) P) (p : P) :
        e.symm p ∈ N.comap g ↔ p ∈ N := by
      -- By definition, `g m = e m`.
      have hp : g (e.symm p) = p := e.apply_symm_apply p
      rw [Submodule.mem_comap, hp]
    refine (isSimpleModule_iff _ _).mpr ⟨fun N => ?_⟩
    refine (eq_bot_or_eq_top (N.comap g)).imp (fun h => ?_) fun h => ?_
    · refine (Submodule.eq_bot_iff _).mpr fun p hp => ?_
      have hp' := (hg N p).mpr hp
      rwa [h, Submodule.mem_bot, LinearEquiv.map_eq_zero_iff] at hp'
    · exact (Submodule.eq_top_iff').mpr fun p => (hg N p).mp (h ▸ Submodule.mem_top)
  · have := IsSimpleModule.nontrivial (IntegralFormBaseChange D' R) P
    have := e.toEquiv.nontrivial
    refine (isSimpleModule_iff _ _).mpr ⟨fun N => ?_⟩
    obtain ⟨c, hc⟩ := exists_forall_eq_of_isSimpleModule (R := R) (M := P) D'.rootCoset_root
    -- The image `N'` of `N` in `P` is the kernel of `P ≃ M → M ⧸ N`, so it is stable under
    -- `U_R(D')`.
    let π : P →ₗ[R] M ⧸ N := N.mkQ.restrictScalars R ∘ₗ e.symm.toLinearMap
    have hπ (u : IntegralFormBaseChange D R) (p : P) :
        π (specializedFormMap R φ u • p) = u • π p := by
      have hu : e.symm (specializedFormMap R φ u • p) = u • e.symm p := by
        rw [LinearEquiv.symm_apply_eq, hφ, LinearEquiv.apply_symm_apply]
      simp [π, hu]
    let N' : Submodule (IntegralFormBaseChange D' R) P :=
      { LinearMap.ker π with
        smul_mem' := fun u p hp => map_smul_eq_zero_of_injOn_weightMap hG
          ((φ.injOn_weightMap_rootCoset c).mono fun μ hμ =>
            hc μ (ne_bot_of_le_ne_bot hμ (hG.piece_le μ))) hπ u hp }
    have hN' (m : M) : e m ∈ N' ↔ m ∈ N := by
      -- By definition, `p ∈ N'` means `π p = 0`.
      change π (e m) = 0 ↔ m ∈ N
      simp [π]
    refine (eq_bot_or_eq_top N').imp (fun h => ?_) fun h => ?_
    · refine (Submodule.eq_bot_iff _).mpr fun m hm => ?_
      simpa [h] using (hN' m).mpr hm
    · exact (Submodule.eq_top_iff').mpr fun m => (hN' m).mp (h ▸ Submodule.mem_top)

end Module

end TauCeti.QuantizedEnvelopingAlgebra
