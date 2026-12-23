/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Frobenius.Basic
public import TauCeti.NumberTheory.LocalField.Unramified.Factorization
public import TauCeti.LinearAlgebra.End.SemilinearCentralizer
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import TauCeti.Algebra.Module.LinearMap.CompHom

/-!
# Frobenius centralizers in an unramified tower

Let `L/K` be an unramified extension of nonarchimedean local fields with
intermediate field `M`. No topology or valuation on `M` is required.
If `σ` is the arithmetic Frobenius of `L/K`, then `σ ^ [M : K]` has fixed field `M`.
For a `σ`-semilinear map `φ`, the centralizer of the corresponding iterate
contains the centralizer of `φ`. When `φ` is surjective, the dimension over
`M` of the larger centralizer is at least the original dimension over `K`.
In finite dimension it equals the dimension over `L` of the centralizer of the linear
iterate of exponent `[M : K] * [L : M]` and is at most the square of the dimension of
`V` over `L`. The comparison applies the semilinear descent formula
`rank_semilinearCentralizer_iterate_eq_rank_centralizer_linearIterate` to arithmetic
Frobenius over `M`.

## References

* B. Lawrence and A. Venkatesh, *Diophantine problems and p-adic period mappings*,
  §6, proof of Lemma 6.2.
-/

public section

open Module ValuativeRel Function

namespace TauCeti

attribute [local instance] finite_of_valuativeExtension IsUnramified.isGalois

variable (K M : Type*) {L : Type*}
  [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field M]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [IsUnramified K L]
  [Algebra K M] [Algebra M L] [IsScalarTower K M L]

variable {V : Type*} [AddCommMonoid V] [Module L V]
  (φ : V →ₛₗ[(frobeniusAlgEquiv (K := K) (L := L) : L →+* L)] V)

-- Match the two scalar twists as ring homomorphisms for `LinearMap.semilinearIterate`.
private theorem frobeniusIterate_twist :
    ((frobeniusAlgEquiv (K := K) (L := L) : L →+* L) : L → L)^[finrank K M] =
      ((frobeniusAlgEquivOver K M (L := L) : L →+* L) : L → L) := by
  funext x
  rw [RingHom.coe_coe, RingHom.coe_coe, frobeniusAlgEquivOver_apply, AlgEquiv.coe_pow]

/-- The `[M : K]`-fold iterate of a Frobenius-semilinear map, semilinear over the
arithmetic Frobenius over `M`. No local field structure on `M` is needed. -/
noncomputable def frobeniusIterate : V →ₛₗ[(frobeniusAlgEquivOver K M (L := L) : L →+* L)] V :=
  φ.semilinearIterate (τ := (frobeniusAlgEquivOver K M (L := L) : L →+* L))
    (frobeniusIterate_twist K M)

@[simp] theorem coe_frobeniusIterate :
    ⇑(frobeniusIterate K M φ) = φ^[finrank K M] := by
  rw [frobeniusIterate, LinearMap.coe_semilinearIterate]

@[simp↓] theorem frobeniusIterate_apply (v : V) :
    frobeniusIterate K M φ v = φ^[finrank K M] v :=
  congrFun (coe_frobeniusIterate K M φ) v

local notation "σ₀" => frobeniusAlgEquiv (K := K) (L := L)
local notation "τ₀" => frobeniusAlgEquivOver K M (L := L)

/-- The arithmetic Frobenius acts trivially after the product of the two tower degrees. -/
theorem frobeniusAlgEquiv_iterate_finrank_mul_finrank_eq_id :
    (((σ₀) : L →+* L) : L → L)^[finrank K M * finrank M L] = id := by
  rw [RingHom.coe_coe, finrank_mul_finrank, ← IsUnramified.inertiaDegree_eq_finrank,
    ← orderOf_frobeniusAlgEquiv, AlgEquiv.iterate_orderOf_eq_id]

/-- For finite-dimensional `V` over `L`, the centralizer of the linear iterate of `φ`
of exponent `[M : K] * [L : M]` has dimension at most `(finrank L V) ^ 2` over `L`.
This holds for every `φ`, including nonsurjective maps
(Lawrence–Venkatesh, §6, proof of Lemma 6.2). -/
theorem finrank_centralizer_linearIterate_le_finrank_sq [Module.Finite L V] :
    finrank L (Subalgebra.centralizer L
      {φ.linearIterate (n := finrank K M * finrank M L)
        (frobeniusAlgEquiv_iterate_finrank_mul_finrank_eq_id K M)}) ≤ finrank L V ^ 2 := by
  let := Module.addCommMonoidToAddCommGroup L (M := V)
  rw [← Subalgebra.finrank_toSubmodule]
  refine (Submodule.finrank_le _).trans_eq ?_
  rw [Module.finrank_linearMap, sq]

variable [Module M V] [IsScalarTower M L V]

local notation "B" =>
  semilinearCentralizer M _ (AlgEquiv.commutes (τ₀)) (frobeniusIterate K M φ)

/-- In finite dimension the centralizer of the Frobenius iterate is finite over `M`,
even when the semilinear map is not surjective. -/
theorem finite_semilinearCentralizer_frobeniusIterate [Module.Finite L V] :
    Module.Finite M B := by
  let := Module.addCommMonoidToAddCommGroup L (M := V)
  have := FiniteDimensional.right K M L
  have := FiniteDimensional.trans M L (Module.End L V)
  infer_instance

variable [Module K V] [IsScalarTower K L V]

local notation "A" => semilinearCentralizer K _ (AlgEquiv.commutes (σ₀)) φ

/-- The centralizer of `φ` is contained in the centralizer of its `[M : K]`-fold iterate.
No dimension or surjectivity hypothesis is needed. -/
theorem semilinearCentralizer_subset_semilinearCentralizer_frobeniusIterate :
    (A : Set (Module.End L V)) ⊆ B :=
  semilinearCentralizer_subset_semilinearCentralizer_iterate
    (σ := ((σ₀) : L →+* L)) (τ := ((τ₀) : L →+* L)) (σ₀).commutes (τ₀).commutes φ
    (frobeniusIterate_twist K M)

/-- For surjective `φ`, passing to its Frobenius iterate and changing the base from
`K` to `M` cannot decrease the centralizer dimension. -/
theorem finrank_semilinearCentralizer_le_finrank_semilinearCentralizer_frobeniusIterate
    [Module.Finite L V] (hφ : Surjective φ) : finrank K A ≤ finrank M B := by
  have hK (x : L) (hx : (σ₀) x = x) : x ∈ (algebraMap K L).range :=
    (frobeniusAlgEquiv_apply_eq_self_iff K x).mp hx
  have := finite_semilinearCentralizer_frobeniusIterate K M φ
  apply Module.finrank_le_of_rank_le
  rw [Module.finrank_eq_rank]
  exact rank_semilinearCentralizer_le_rank_semilinearCentralizer_iterate
    (σ := ((σ₀) : L →+* L)) (τ := ((τ₀) : L →+* L)) (σ₀).commutes (τ₀).commutes
    (frobeniusIterate_twist K M) hK (by rw [hφ.range_eq, Submodule.span_univ])

/-- For surjective `φ`, the dimension of the iterate's centralizer over `M` equals that
of the full linear iterate's centralizer over `L` (Lawrence–Venkatesh, §6, proof of Lemma 6.2). -/
theorem finrank_semilinearCentralizer_frobeniusIterate_eq_finrank_centralizer_linearIterate
    [Module.Finite L V] (hφ : Surjective φ) :
    finrank M B = finrank L (Subalgebra.centralizer L
      {φ.linearIterate (n := finrank K M * finrank M L)
        (frobeniusAlgEquiv_iterate_finrank_mul_finrank_eq_id K M)}) := by
  let := Module.addCommMonoidToAddCommGroup L (M := V)
  have := FiniteDimensional.trans K L V
  have := FiniteDimensional.right K M L
  let u : Module.End K V := φ.toLinearMapOfMapAlgebraMap (σ₀).commutes
  have hu : ⇑u = φ := LinearMap.coe_toLinearMapOfMapAlgebraMap φ (σ₀).commutes
  have hb : Bijective φ :=
    ⟨hu ▸ (LinearMap.injective_iff_surjective (f := u)).mpr (hu ▸ hφ), hφ⟩
  have hM (x : L) : (τ₀) x = x → x ∈ (algebraMap M L).range :=
    (frobeniusAlgEquivOver_apply_eq_self_iff K M x).mp
  apply congrArg Cardinal.toNat
  refine (rank_semilinearCentralizer_iterate_eq_rank_centralizer_linearIterate
    (τ₀) φ (frobeniusIterate_twist K M) (isOfFinOrder_of_finite _) hM hb).trans ?_
  apply congrArg (fun t : Module.End L V ↦ Module.rank L (Subalgebra.centralizer L {t}))
  ext x
  rw [LinearMap.linearIterate_apply, LinearMap.linearIterate_apply, orderOf_frobeniusAlgEquivOver]

end TauCeti
