/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
public import Mathlib.RingTheory.Bialgebra.SymmetricAlgebra
public import Mathlib.RingTheory.Bialgebra.TensorProduct
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Functoriality
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Semilinear

/-!
# Base change of symmetric bialgebras

For a commutative semiring extension `k → K` and a `k`-module `M`, scalar extension of the
symmetric bialgebra on `M` is canonically the symmetric bialgebra on the scalar extension of `M`:

```text
K ⊗[k] SymmetricAlgebra k M ≃ₐc[K] SymmetricAlgebra K (K ⊗[k] M).
```

The equivalence preserves the counit and comultiplication and is characterized in both directions
on pure-tensor generators. Its restriction to `1 ⊗ SymmetricAlgebra k M` is the extension of scalars
of polynomial functions, `SymmetricAlgebra.baseChangeHom`.

In rank one this is the coordinate-bialgebra calculation behind base change of the additive
group, in `TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.BaseChange`.

## Main declarations

* `SymmetricAlgebra.scalarTensorBialgEquiv`: scalar extension of a symmetric bialgebra is
  the symmetric bialgebra on the scalar-extended module.
* `SymmetricAlgebra.scalarTensorBialgEquiv_tmul_ι`: the equivalence on pure-tensor
  generators.
* `SymmetricAlgebra.scalarTensorBialgEquiv_symm_ι_tmul`: the inverse on pure-tensor
  generators.
* `SymmetricAlgebra.scalarTensorBialgEquiv_tmul_one`: the equivalence on scalar copies.
* `SymmetricAlgebra.baseChangeHom`: the map `Sym M → Sym (S ⊗ M)`, with
  `SymmetricAlgebra.coe_baseChangeHom_eq_mapₛₗ` (comparison with `SymmetricAlgebra.mapₛₗ`) and
  `SymmetricAlgebra.baseChangeHom_map` (naturality).
* `SymmetricAlgebra.scalarTensorBialgEquiv_tmul`: the equivalence on pure tensors.
* `SymmetricAlgebra.lift_baseChangeHom`: the values of the extended polynomial function.
* `SymmetricAlgebra.instNoZeroDivisorsTensorProduct` and
  `SymmetricAlgebra.instIsDomainTensorProduct`: the scalar extension of the symmetric algebra of a
  free module to a domain is a domain.

* `LinearMap.scalarTensorBialgEquiv_comp_map`: naturality under linear maps.

## References

The construction follows W. C. Waterhouse, *Introduction to Affine Group Schemes*, §1. It uses
Mathlib's `AlgHom.liftEquiv`, `SymmetricAlgebra.lift`, and
`BialgEquiv.ofAlgEquiv`, together with the bialgebra structures from
`Mathlib.RingTheory.Bialgebra.SymmetricAlgebra` and
`Mathlib.RingTheory.Bialgebra.TensorProduct`.
-/

public section

open scoped TensorProduct

namespace SymmetricAlgebra

universe u v w

variable {k : Type u} {K : Type v} {M : Type w}
variable [CommSemiring k] [CommSemiring K] [Algebra k K]
variable [AddCommMonoid M] [Module k M]

/-- The algebra map from the symmetric algebra on the scalar-extended module back to the scalar
extension of the original symmetric algebra. -/
private noncomputable def toScalarTensor :
    SymmetricAlgebra K (K ⊗[k] M) →ₐ[K] K ⊗[k] SymmetricAlgebra k M :=
  lift <| LinearMap.baseChange K (ι k M)

/-- The algebra map from the scalar extension of the symmetric algebra to the symmetric algebra
on the scalar-extended module. -/
private noncomputable def fromScalarTensor :
    K ⊗[k] SymmetricAlgebra k M →ₐ[K] SymmetricAlgebra K (K ⊗[k] M) :=
  AlgHom.liftEquiv k K (SymmetricAlgebra k M) (SymmetricAlgebra K (K ⊗[k] M)) <|
    lift <| (ι K (K ⊗[k] M)).restrictScalars k ∘ₗ TensorProduct.mk k K M 1

@[simp]
private theorem fromScalarTensor_tmul_ι (s : K) (m : M) :
    fromScalarTensor (k := k) (K := K) (M := M) (s ⊗ₜ[k] ι k M m) =
      ι K (K ⊗[k] M) (s ⊗ₜ[k] m) := by
  simp only [fromScalarTensor, AlgHom.liftEquiv_tmul, lift_ι_apply, LinearMap.comp_apply,
    LinearMap.coe_restrictScalars, TensorProduct.mk_apply]
  rw [← map_smul, TensorProduct.smul_tmul']
  simp only [smul_eq_mul, mul_one]

@[simp]
private theorem toScalarTensor_ι_tmul (s : K) (m : M) :
    toScalarTensor (k := k) (K := K) (M := M) (ι K (K ⊗[k] M) (s ⊗ₜ[k] m)) =
      s ⊗ₜ[k] ι k M m := by
  simp [toScalarTensor]

private theorem toScalarTensor_comp_fromScalarTensor :
    (toScalarTensor (k := k) (K := K) (M := M)).comp
        (fromScalarTensor (k := k) (K := K) (M := M)) = AlgHom.id K _ := by
  apply Algebra.TensorProduct.ext
  · apply AlgHom.ext
    intro s
    simp [fromScalarTensor, toScalarTensor, Algebra.smul_def,
      Algebra.TensorProduct.algebraMap_apply]
  · apply algHom_ext
    apply LinearMap.ext
    intro m
    have h :
        toScalarTensor (k := k) (K := K) (M := M)
            (fromScalarTensor (k := k) (K := K) (M := M) (1 ⊗ₜ[k] ι k M m)) =
          1 ⊗ₜ[k] ι k M m := by
      rw [fromScalarTensor_tmul_ι, toScalarTensor_ι_tmul]
    exact h

private theorem fromScalarTensor_comp_toScalarTensor :
    (fromScalarTensor (k := k) (K := K) (M := M)).comp
        (toScalarTensor (k := k) (K := K) (M := M)) = AlgHom.id K _ := by
  apply algHom_ext
  apply LinearMap.ext
  intro z
  suffices h :
      fromScalarTensor (k := k) (K := K) (M := M)
          (toScalarTensor (k := k) (K := K) (M := M) (ι K (K ⊗[k] M) z)) =
        ι K (K ⊗[k] M) z by
    exact h
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simpa using congrArg₂ (· + ·) hx hy
  | tmul s m => rw [toScalarTensor_ι_tmul, fromScalarTensor_tmul_ι]

/-- The underlying algebra equivalence for scalar extension of a symmetric algebra. -/
private noncomputable def scalarTensorAlgEquiv :
    K ⊗[k] SymmetricAlgebra k M ≃ₐ[K] SymmetricAlgebra K (K ⊗[k] M) :=
  AlgEquiv.ofAlgHom
    (fromScalarTensor (k := k) (K := K) (M := M))
    (toScalarTensor (k := k) (K := K) (M := M))
    (fromScalarTensor_comp_toScalarTensor (k := k) (K := K) (M := M))
    (toScalarTensor_comp_fromScalarTensor (k := k) (K := K) (M := M))

@[simp]
private theorem scalarTensorAlgEquiv_tmul_ι (s : K) (m : M) :
    scalarTensorAlgEquiv (k := k) (K := K) (M := M) (s ⊗ₜ[k] ι k M m) =
      ι K (K ⊗[k] M) (s ⊗ₜ[k] m) :=
  fromScalarTensor_tmul_ι (k := k) (K := K) (M := M) s m

private theorem scalarTensorAlgEquiv_counit_tmul_ι (m : M) :
    (Bialgebra.counitAlgHom K (SymmetricAlgebra K (K ⊗[k] M)))
        (scalarTensorAlgEquiv (k := k) (K := K) (M := M) (1 ⊗ₜ[k] ι k M m)) =
      (Bialgebra.counitAlgHom K (K ⊗[k] SymmetricAlgebra k M)) (1 ⊗ₜ[k] ι k M m) := by
  rw [scalarTensorAlgEquiv_tmul_ι, counitAlgHom_eq]
  simpa using algebraMapInv_ι (R := K) (M := K ⊗[k] M) (1 ⊗ₜ[k] m)

private theorem scalarTensorAlgEquiv_counit_comp :
    (Bialgebra.counitAlgHom K (SymmetricAlgebra K (K ⊗[k] M))).comp
        (scalarTensorAlgEquiv (k := k) (K := K) (M := M)).toAlgHom =
      Bialgebra.counitAlgHom K (K ⊗[k] SymmetricAlgebra k M) := by
  apply Algebra.TensorProduct.ext
  · apply AlgHom.ext
    intro s
    have hs :
        (Algebra.TensorProduct.includeLeft : K →ₐ[K] K ⊗[k] SymmetricAlgebra k M) s =
          algebraMap K (K ⊗[k] SymmetricAlgebra k M) s := by
      rw [Algebra.TensorProduct.includeLeft_apply,
        Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply]
    simp only [AlgHom.comp_apply]
    rw [hs]
    exact (congrArg
        (Bialgebra.counitAlgHom K (SymmetricAlgebra K (K ⊗[k] M)))
        (AlgEquiv.commutes (scalarTensorAlgEquiv (k := k) (K := K) (M := M)) s)).trans <|
      (AlgHom.commutes (Bialgebra.counitAlgHom K (SymmetricAlgebra K (K ⊗[k] M))) s).trans <|
      (AlgHom.commutes (Bialgebra.counitAlgHom K (K ⊗[k] SymmetricAlgebra k M)) s).symm
  · apply algHom_ext
    apply LinearMap.ext
    intro m
    exact scalarTensorAlgEquiv_counit_tmul_ι (k := k) (K := K) (M := M) m

private theorem scalarTensorAlgEquiv_comul_tmul_ι (m : M) :
    (Algebra.TensorProduct.map
        (scalarTensorAlgEquiv (k := k) (K := K) (M := M)).toAlgHom
        (scalarTensorAlgEquiv (k := k) (K := K) (M := M)).toAlgHom)
        (Coalgebra.comul (R := K) (A := K ⊗[k] SymmetricAlgebra k M) (1 ⊗ₜ[k] ι k M m)) =
      Coalgebra.comul (R := K) (A := SymmetricAlgebra K (K ⊗[k] M))
        (scalarTensorAlgEquiv (k := k) (K := K) (M := M) (1 ⊗ₜ[k] ι k M m)) := by
  rw [scalarTensorAlgEquiv_tmul_ι, TensorProduct.comul_tmul, Bialgebra.comul_one, comul_ι]
  simp only [TensorProduct.tmul_add, map_add, Algebra.TensorProduct.one_def,
    TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_tmul,
    Algebra.TensorProduct.map_tmul]
  have hι :
      (scalarTensorAlgEquiv (k := k) (K := K) (M := M)).toAlgHom (1 ⊗ₜ[k] ι k M m) =
        ι K (K ⊗[k] M) (1 ⊗ₜ[k] m) := by
    simpa only [AlgEquiv.coe_toAlgHom] using
      scalarTensorAlgEquiv_tmul_ι (k := k) (K := K) (M := M) 1 m
  have h_one :
      (scalarTensorAlgEquiv (k := k) (K := K) (M := M)).toAlgHom (1 ⊗ₜ[k] 1) = 1 := by
    simpa only [Algebra.TensorProduct.one_def] using
      map_one (scalarTensorAlgEquiv (k := k) (K := K) (M := M)).toAlgHom
  rw [hι, h_one, comul_ι]

private theorem scalarTensorAlgEquiv_map_comp_comul :
    (Algebra.TensorProduct.map
        (scalarTensorAlgEquiv (k := k) (K := K) (M := M)).toAlgHom
        (scalarTensorAlgEquiv (k := k) (K := K) (M := M)).toAlgHom).comp
        (Bialgebra.comulAlgHom K (K ⊗[k] SymmetricAlgebra k M)) =
      (Bialgebra.comulAlgHom K (SymmetricAlgebra K (K ⊗[k] M))).comp
        (scalarTensorAlgEquiv (k := k) (K := K) (M := M)).toAlgHom := by
  apply Algebra.TensorProduct.ext
  · apply AlgHom.ext
    intro s
    have hs :
        (Algebra.TensorProduct.includeLeft : K →ₐ[K] K ⊗[k] SymmetricAlgebra k M) s =
          algebraMap K (K ⊗[k] SymmetricAlgebra k M) s := by
      rw [Algebra.TensorProduct.includeLeft_apply,
        Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply]
    simp only [AlgHom.comp_apply]
    rw [hs]
    exact (congrArg
        (Algebra.TensorProduct.map
          (scalarTensorAlgEquiv (k := k) (K := K) (M := M)).toAlgHom
          (scalarTensorAlgEquiv (k := k) (K := K) (M := M)).toAlgHom)
        (AlgHom.commutes (Bialgebra.comulAlgHom K (K ⊗[k] SymmetricAlgebra k M)) s)).trans <|
      (AlgHom.commutes (Algebra.TensorProduct.map
        (scalarTensorAlgEquiv (k := k) (K := K) (M := M)).toAlgHom
        (scalarTensorAlgEquiv (k := k) (K := K) (M := M)).toAlgHom) s).trans <|
      (AlgHom.commutes (Bialgebra.comulAlgHom K (SymmetricAlgebra K (K ⊗[k] M))) s).symm.trans <|
      congrArg (Bialgebra.comulAlgHom K (SymmetricAlgebra K (K ⊗[k] M)))
        (AlgEquiv.commutes (scalarTensorAlgEquiv (k := k) (K := K) (M := M)) s).symm
  · apply algHom_ext
    apply LinearMap.ext
    intro m
    exact scalarTensorAlgEquiv_comul_tmul_ι (k := k) (K := K) (M := M) m

/-- **Symmetric bialgebras commute with scalar extension.**

The equivalence sends `s ⊗ ι(m)` to the generator `ι(s ⊗ m)` of the symmetric algebra on the
scalar-extended module. -/
noncomputable def scalarTensorBialgEquiv :
    K ⊗[k] SymmetricAlgebra k M ≃ₐc[K] SymmetricAlgebra K (K ⊗[k] M) :=
  BialgEquiv.ofAlgEquiv (scalarTensorAlgEquiv (k := k) (K := K) (M := M))
    (scalarTensorAlgEquiv_counit_comp (k := k) (K := K) (M := M))
    (scalarTensorAlgEquiv_map_comp_comul (k := k) (K := K) (M := M))

/-- The scalar-extension equivalence sends `s ⊗ ι(m)` to `ι(s ⊗ m)`. -/
@[simp]
theorem scalarTensorBialgEquiv_tmul_ι (s : K) (m : M) :
    scalarTensorBialgEquiv (k := k) (K := K) (M := M) (s ⊗ₜ[k] ι k M m) =
      ι K (K ⊗[k] M) (s ⊗ₜ[k] m) :=
  scalarTensorAlgEquiv_tmul_ι (k := k) (K := K) (M := M) s m

/-- The inverse scalar-extension equivalence sends the generator indexed by `s ⊗ m` to
`s ⊗ ι(m)`. -/
@[simp]
theorem scalarTensorBialgEquiv_symm_ι_tmul (s : K) (m : M) :
    (scalarTensorBialgEquiv (k := k) (K := K) (M := M)).symm (ι K (K ⊗[k] M) (s ⊗ₜ[k] m)) =
      s ⊗ₜ[k] ι k M m := by
  rw [← scalarTensorBialgEquiv_tmul_ι]
  exact BialgEquiv.symm_apply_apply _ _

/-- The scalar-extension equivalence identifies the scalar copy of `K` on both sides. -/
@[simp]
theorem scalarTensorBialgEquiv_tmul_one (s : K) :
    scalarTensorBialgEquiv (k := k) (K := K) (M := M) (s ⊗ₜ[k] 1) =
      algebraMap K (SymmetricAlgebra K (K ⊗[k] M)) s := by
  calc
    _ = scalarTensorBialgEquiv (k := k) (K := K) (M := M)
        (algebraMap K (K ⊗[k] SymmetricAlgebra k M) s) := by
      rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply]
    _ = _ := AlgEquiv.commutes
      (scalarTensorBialgEquiv (k := k) (K := K) (M := M) :
        (K ⊗[k] SymmetricAlgebra k M) ≃ₐ[K] SymmetricAlgebra K (K ⊗[k] M)) s

section BaseChangeHom

variable {R M : Type*} (S : Type*) [CommSemiring R] [CommSemiring S] [Algebra R S]
  [AddCommMonoid M] [Module R M]

variable (R M) in
/-- The extension of scalars of polynomial functions: the algebra map `Sym M → Sym (S ⊗ M)` that
sends the linear function `m` to `1 ⊗ m`. -/
noncomputable def baseChangeHom : SymmetricAlgebra R M →ₐ[R] SymmetricAlgebra S (S ⊗[R] M) :=
  lift ((ι S (S ⊗[R] M)).restrictScalars R ∘ₗ TensorProduct.mk R S M 1)

/-- The extension of the linear function `m` is the linear function `1 ⊗ m`. -/
@[simp]
theorem baseChangeHom_ι (m : M) :
    baseChangeHom R M S (ι R M m) = ι S (S ⊗[R] M) (1 ⊗ₜ m) := by
  simp [baseChangeHom]

/-- The extension of scalars is the ring homomorphism induced by the semilinear map
`m ↦ 1 ⊗ m`. -/
theorem coe_baseChangeHom_eq_mapₛₗ {f : M →ₛₗ[algebraMap R S] S ⊗[R] M}
    (hf : ∀ m, f m = 1 ⊗ₜ m) :
    (baseChangeHom R M S : SymmetricAlgebra R M →+* SymmetricAlgebra S (S ⊗[R] M)) = mapₛₗ f := by
  ext x <;> simp [hf, IsScalarTower.algebraMap_apply R S (SymmetricAlgebra S (S ⊗[R] M))]

/-- The extension of scalars is natural in the module. -/
theorem baseChangeHom_map {N : Type*} [AddCommMonoid N] [Module R N] (f : M →ₗ[R] N)
    (p : SymmetricAlgebra R M) :
    baseChangeHom R N S (map R f p) = map S (f.baseChange S) (baseChangeHom R M S p) := by
  have h : (baseChangeHom R N S).comp (map R f) =
      ((map S (f.baseChange S)).restrictScalars R).comp (baseChangeHom R M S) :=
    algHom_ext (LinearMap.ext fun m ↦ by simp)
  simpa using AlgHom.congr_fun h p

/-- The isomorphism `S ⊗ Sym M ≃ Sym (S ⊗ M)` sends `s ⊗ p` to `s` times the extension of `p`. -/
theorem scalarTensorBialgEquiv_tmul (s : S) (p : SymmetricAlgebra R M) :
    scalarTensorBialgEquiv (k := R) (K := S) (M := M) (s ⊗ₜ[R] p) = s • baseChangeHom R M S p := by
  have h : (scalarTensorBialgEquiv (k := R) (K := S) (M := M)).toAlgEquiv.toAlgHom =
      AlgHom.liftEquiv R S _ _ (baseChangeHom R M S) :=
    Algebra.TensorProduct.ext (by ext) (algHom_ext (LinearMap.ext fun m ↦ by simp))
  simpa using AlgHom.congr_fun h (s ⊗ₜ p)

/-- The value at the origin of the extension of a polynomial function. -/
@[simp]
theorem algebraMapInv_baseChangeHom (p : SymmetricAlgebra R M) :
    algebraMapInv (baseChangeHom R M S p) = algebraMap R S (algebraMapInv p) := by
  have h : (algebraMapInv.restrictScalars R).comp (baseChangeHom R M S) =
      (Algebra.ofId R S).comp algebraMapInv :=
    algHom_ext (LinearMap.ext fun m ↦ by simp [algebraMapInv_ι])
  simpa [Algebra.ofId_apply] using AlgHom.congr_fun h p

/-- The value of the extension of `p` at a point `ψ` of `Spec (Sym (S ⊗ M))` is the value of `p` at
the restriction of `ψ` to `M`. -/
@[simp]
theorem lift_baseChangeHom {A : Type*} [CommSemiring A] [Algebra R A] [Algebra S A]
    [IsScalarTower R S A] (ψ : S ⊗[R] M →ₗ[S] A) (p : SymmetricAlgebra R M) :
    lift ψ (baseChangeHom R M S p) =
      lift (ψ.restrictScalars R ∘ₗ TensorProduct.mk R S M 1) p := by
  have h : ((lift ψ).restrictScalars R).comp (baseChangeHom R M S) =
      lift (ψ.restrictScalars R ∘ₗ TensorProduct.mk R S M 1) :=
    algHom_ext (LinearMap.ext fun m ↦ by simp)
  simpa using AlgHom.congr_fun h p

end BaseChangeHom

/-- The scalar extension of the symmetric algebra of a free module to a commutative semiring with
no zero-divisors has no zero-divisors: it is the symmetric algebra of a free module over the
extension. -/
instance instNoZeroDivisorsTensorProduct [NoZeroDivisors K] [Module.Free k M] :
    NoZeroDivisors (K ⊗[k] SymmetricAlgebra k M) :=
  (scalarTensorBialgEquiv (k := k) (K := K) (M := M)).toMulEquiv.noZeroDivisors

/-- The scalar extension of the symmetric algebra of a free module to an integral domain is a
domain. In rank one this says that the additive group stays integral after every extension of
scalars to a domain. -/
instance instIsDomainTensorProduct {k : Type u} {K : Type v} {M : Type w} [CommRing k]
    [CommRing K] [Algebra k K] [AddCommGroup M] [Module k M] [IsDomain K] [Module.Free k M] :
    IsDomain (K ⊗[k] SymmetricAlgebra k M) :=
  (scalarTensorBialgEquiv (k := k) (K := K) (M := M)).toMulEquiv.isDomain _

end SymmetricAlgebra

namespace LinearMap

open SymmetricAlgebra

variable {R S M : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
  [AddCommMonoid M] [Module R M]

/-- The scalar-extension comparison commutes with maps induced by linear maps. -/
theorem scalarTensorBialgEquiv_comp_map {N : Type*} [AddCommMonoid N] [Module R N]
    (f : M →ₗ[R] N) :
    (scalarTensorBialgEquiv (k := R) (K := S) (M := N)).toAlgEquiv.toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id S S) (SymmetricAlgebra.map R f)) =
      (SymmetricAlgebra.map S (f.baseChange S)).comp
        (scalarTensorBialgEquiv (k := R) (K := S) (M := M)).toAlgEquiv.toAlgHom := by
  apply Algebra.TensorProduct.ext
  · ext
  · apply SymmetricAlgebra.algHom_ext
    ext m
    simp

end LinearMap
