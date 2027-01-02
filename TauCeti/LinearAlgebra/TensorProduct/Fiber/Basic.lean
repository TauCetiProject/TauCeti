/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.RingTheory.Ideal.Quotient.ChineseRemainder
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import TauCeti.Algebra.GroupAction.AlgHom.Stabilizer
public import TauCeti.LinearAlgebra.TensorProduct.SemilinearTensor

import TauCeti.RingTheory.Ideal.Operations

/-!
# Fibres of modules at points, and modules over split algebras

Let `A` be a commutative `k`-algebra. A *point* of `A` is a `k`-algebra map `ψ : A →ₐ[k] k`; the
points form the set `Σ_A`. The *fibre* of an `A`-module `V` at `ψ` is the extension of scalars
`V_ψ = κ(ψ) ⊗_A V` along the residue ring `κ(ψ) = A ⧸ ker ψ`, which `ψ` identifies with `k`
(`Ideal.quotientKerAlgEquivOfSurjective`); so `V_ψ` is the module `k ⊗_{A,ψ} V`, and `a ∈ A` acts
on it as the scalar `ψ a ∈ k` (`AlgHom.smul_fiber_eq_apply_smul`). The map `v ↦ 1 ⊗ v` is the
`A`-linear map `AlgHom.toFiber ψ V : V → V_ψ`; it is surjective with kernel `(ker ψ) • V`.

If a group `G` acts on `A` by `k`-algebra automorphisms, it acts on `Σ_A` on the right by
precomposition (`AlgHom.mulActionMulOpposite`), with stabilizer `G_ψ = AlgHom.stabilizer G ψ`.
The stabilizer acts on `κ(ψ)`, trivially, as the action induced from `A`
(`AlgHom.stabilizer_smul_mk`). If `G` also acts on `V` semilinearly,
`g • (a • v) = (g • a) • (g • v)`, then `G_ψ` acts on `V_ψ` diagonally and `AlgHom.toFiber ψ V`
is `G_ψ`-equivariant; a general `g ∈ G` carries the kernel of the map to the fibre at `ψ ∘ g` to
the kernel of the map to the fibre at `ψ` (`AlgHom.toFiber_smul_eq_zero_iff`).

Call `A` *split* when it is the algebra of `k`-valued functions on finitely many points: the set
`Σ_A` is finite and evaluation `A → (Σ_A → k)`, `a ↦ (ψ a)_ψ`, is bijective. For a field `k`
this says that `A ≅ kⁿ` as `k`-algebras: then `Σ_A` is finite by `Finite.algHom` and evaluation is
bijective by `Algebra.IsFiniteSplit.pi_id_bijective`. Every module over a split algebra is the
product of its fibres, `V ≅ ∏_{ψ ∈ Σ_A} V_ψ` (`AlgHom.pi_toFiber_bijective`): the kernels
`ker ψ` are pairwise coprime with zero intersection, so this is Mathlib's Chinese remainder
theorem for modules.

## Main definitions

* `AlgHom.Fiber ψ V`: the fibre `κ(ψ) ⊗_A V` of `V` at a point `ψ`.
* `AlgHom.toFiber ψ V`: the map `V → κ(ψ) ⊗_A V`, `v ↦ 1 ⊗ v`, to the fibre at a point `ψ`.

## Main results

* `AlgHom.toFiber_surjective`, `AlgHom.toFiber_eq_zero_iff`: the map to a fibre is surjective
  with kernel `(ker ψ) • V`.
* `AlgHom.smul_fiber_eq_apply_smul`, `AlgHom.toFiber_smul_eq_apply_smul`: `A` acts on the fibre
  at `ψ` through `ψ`.
* `AlgHom.toFiber_smul`: the map to the fibre at `ψ` is `G_ψ`-equivariant.
* `AlgHom.toFiber_smul_eq_zero_iff`: `g • v` vanishes in the fibre at `ψ` if and only if `v`
  vanishes in the fibre at `ψ ∘ g`.
* `AlgHom.pi_toFiber_bijective`: a module over a split algebra is the product of its fibres.

## References

* L. A. Betts and J. Stix, *Galois sections and p-adic period mappings*, Annals of Mathematics
  201 (2025); arXiv:2204.13674v1, Example 4.5 and §6.1.
-/

public section

open TauCeti

namespace AlgHom

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]

section Residue

variable {G : Type*} [Group G] [MulSemiringAction G A] [SMulCommClass G k A] (ψ : A →ₐ[k] k)

/-- The stabilizer `G_ψ` of a point `ψ` acts on the residue ring `κ(ψ) = A ⧸ ker ψ` trivially.
This is the action induced from `A` (`AlgHom.stabilizer_smul_mk`), and under the
identification `κ(ψ) ≅ k` by `ψ` it is the trivial action on `k`. -/
instance : MulSemiringAction (ψ.stabilizer G) (A ⧸ RingHom.ker (ψ : A →+* k)) where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  smul_one _ := rfl
  smul_mul _ _ _ := rfl

/-- The stabilizer of a point acts trivially on its residue ring. -/
@[simp]
theorem stabilizer_smul_residue (g : ψ.stabilizer G) (x : A ⧸ RingHom.ker (ψ : A →+* k)) :
    g • x = x :=
  (rfl)

/-- The action of the stabilizer of a point on its residue ring is induced from `A`. -/
theorem stabilizer_smul_mk (g : ψ.stabilizer G) (a : A) :
    g • Ideal.Quotient.mk (RingHom.ker (ψ : A →+* k)) a =
      Ideal.Quotient.mk (RingHom.ker (ψ : A →+* k)) (g • a) := by
  rw [stabilizer_smul_residue]
  exact Ideal.Quotient.eq.2 (by simp [RingHom.mem_ker])

/-- The structure map `A → κ(ψ)` is equivariant for the stabilizer of `ψ`. -/
instance : SMulDistribClass (ψ.stabilizer G) A (A ⧸ RingHom.ker (ψ : A →+* k)) where
  smul_distrib_smul g a x := by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    simp only [stabilizer_smul_residue, Algebra.smul_def, Ideal.Quotient.algebraMap_eq]
    rw [← stabilizer_smul_mk, stabilizer_smul_residue]

end Residue

section Fiber

variable (ψ : A →ₐ[k] k) (V : Type*) [AddCommGroup V] [Module A V]

/-- The **fibre** `κ(ψ) ⊗_A V` of an `A`-module `V` at a point `ψ` of `A`: the extension of scalars
along the residue ring `κ(ψ) = A ⧸ ker ψ`, which `ψ` identifies with `k`. It is a module over
`κ(ψ)`, over `k` and, through `A → κ(ψ)`, over `A`, and the stabilizer of `ψ` acts on it
diagonally when `G` acts semilinearly on `V`. -/
abbrev Fiber : Type _ :=
  SemilinearTensor A (A ⧸ RingHom.ker (ψ : A →+* k)) V

/-- The map `v ↦ 1 ⊗ v` from an `A`-module `V` to its **fibre** `κ(ψ) ⊗_A V` at a point `ψ` of
`A`, where `κ(ψ) = A ⧸ ker ψ` is identified with `k` by `ψ`. -/
noncomputable def toFiber : V →ₗ[A] ψ.Fiber V :=
  SemilinearTensor.mk A (A ⧸ RingHom.ker (ψ : A →+* k)) V 1

variable {V}

@[simp]
theorem toFiber_apply (v : V) : ψ.toFiber V v = SemilinearTensor.tmul A 1 v :=
  SemilinearTensor.mk_apply A 1 v

/-- Under the identification `SemilinearTensor.equiv` of the fibre with `κ(ψ) ⊗[A] V`, the map to
the fibre is Mathlib's `TensorProduct.mk A κ(ψ) V 1`. -/
theorem equiv_toFiber (v : V) :
    SemilinearTensor.equiv A (A ⧸ RingHom.ker (ψ : A →+* k)) V A (ψ.toFiber V v) =
      TensorProduct.mk A (A ⧸ RingHom.ker (ψ : A →+* k)) V 1 v := by
  simp

variable (V) in
/-- Every element of the fibre `κ(ψ) ⊗_A V` is of the form `1 ⊗ v`. -/
theorem toFiber_surjective : Function.Surjective (ψ.toFiber V) := by
  intro z
  obtain ⟨v, hv⟩ := TensorProduct.mk_surjective A V (A ⧸ RingHom.ker (ψ : A →+* k))
    Ideal.Quotient.mk_surjective (SemilinearTensor.equiv A _ V A z)
  exact ⟨v, (SemilinearTensor.equiv A _ V A).injective ((equiv_toFiber ψ v).trans hv)⟩

/-- The kernel of the map to the fibre at `ψ` is `(ker ψ) • V`. -/
theorem toFiber_eq_zero_iff {v : V} :
    ψ.toFiber V v = 0 ↔ v ∈ RingHom.ker (ψ : A →+* k) • (⊤ : Submodule A V) := by
  rw [← LinearMap.ker_tensorProductMk, LinearMap.mem_ker, ← equiv_toFiber,
    LinearEquiv.map_eq_zero_iff]

/-- An element `a` of `A` acts on the fibre at `ψ` as the scalar `ψ a ∈ k`. -/
@[simp]
theorem smul_fiber_eq_apply_smul (a : A) (z : ψ.Fiber V) : a • z = ψ a • z := by
  rw [← algebraMap_smul A (ψ a) z]
  induction z using SemilinearTensor.induction_on with
  | tmul b v =>
    rw [← SemilinearTensor.smul_tmul_left, ← SemilinearTensor.smul_tmul_left]
    congr 1
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    simp only [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul]
    exact Ideal.Quotient.eq.2 (by simp [RingHom.mem_ker, ← sub_mul])
  | add z z' hz hz' => rw [smul_add, smul_add, hz, hz']

/-- The map to the fibre at `ψ` is semilinear along `ψ`. -/
theorem toFiber_smul_eq_apply_smul (a : A) (v : V) :
    ψ.toFiber V (a • v) = ψ a • ψ.toFiber V v := by
  rw [map_smul, smul_fiber_eq_apply_smul]

variable {G : Type*} [Group G] [MulSemiringAction G A] [SMulCommClass G k A]
  [DistribMulAction G V] [SMulDistribClass G A V]

/-- The map to the fibre at `ψ` is equivariant for the stabilizer `G_ψ` of `ψ`, acting diagonally
on the fibre. -/
theorem toFiber_smul (g : ψ.stabilizer G) (v : V) : ψ.toFiber V (g • v) = g • ψ.toFiber V v := by
  simp [Subgroup.smul_def]

/-- A translate `g • v` vanishes in the fibre at `ψ` if and only if `v` vanishes in the fibre at
`ψ ∘ g`. -/
theorem toFiber_smul_eq_zero_iff (g : G) (v : V) :
    ψ.toFiber V (g • v) = 0 ↔ (MulOpposite.op g • ψ).toFiber V v = 0 := by
  -- translation by `h` carries `(ker φ) • V` into `(ker (φ ∘ h⁻¹)) • V`
  have key (h : G) (φ : A →ₐ[k] k) :
      RingHom.ker (φ : A →+* k) • (⊤ : Submodule A V) ≤
        (RingHom.ker ((MulOpposite.op h⁻¹ • φ : A →ₐ[k] k) : A →+* k) • ⊤ : Submodule A V).comap
          (DistribMulAction.toSemilinearMap A V h) :=
    Submodule.smul_top_le_comap_smul_topₛₗ (Ideal.map_le_iff_le_comap.2 fun a ha ↦ by
      rw [RingHom.mem_ker, AlgHom.coe_toRingHom] at ha
      rw [Ideal.mem_comap, MulSemiringAction.toRingHom_apply, RingHom.mem_ker,
        AlgHom.coe_toRingHom, op_smul_apply, inv_smul_smul, ha]) _
  simp only [toFiber_eq_zero_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa using key g⁻¹ _ h
  · simpa [smul_smul, ← MulOpposite.op_mul] using key g _ h

end Fiber

section Split

variable {V : Type*} [AddCommGroup V] [Module A V] [_root_.Finite (A →ₐ[k] k)]

/-- **A module over a split algebra is the product of its fibres**: if `Σ_A` is finite and
evaluation `A → (Σ_A → k)` is bijective, then `v ↦ (1 ⊗ v)_ψ` is an isomorphism from `V` onto
`∏_{ψ ∈ Σ_A} κ(ψ) ⊗_A V`. This is Mathlib's Chinese remainder theorem for modules
(`Ideal.pi_tensorProductMk_quotient_surjective`, `Ideal.ker_tensorProductMk_quotient`): the
kernels of the points are pairwise coprime with zero intersection. -/
theorem pi_toFiber_bijective (hA : Function.Bijective (AlgHom.pi fun ψ : A →ₐ[k] k ↦ ψ)) :
    Function.Bijective (LinearMap.pi fun ψ : A →ₐ[k] k ↦ ψ.toFiber V) := by
  classical
  let I (ψ : A →ₐ[k] k) : Ideal A := RingHom.ker (ψ : A →+* k)
  have hI : Pairwise (Function.onFun IsCoprime I) := fun ψ ψ' h ↦ by
    obtain ⟨e, he⟩ := hA.2 (Pi.single ψ 1)
    have he' (ψ'' : A →ₐ[k] k) : ψ'' e = (Pi.single ψ 1 : (A →ₐ[k] k) → k) ψ'' := by
      rw [← he, AlgHom.pi_apply]
    refine Ideal.isCoprime_iff_exists.2 ⟨1 - e, ?_, e, ?_, sub_add_cancel 1 e⟩
    · simp [I, RingHom.mem_ker, he']
    · simp [I, RingHom.mem_ker, he', Ne.symm h]
  have hbot : (⨅ ψ, I ψ) = ⊥ := eq_bot_iff.2 fun a ha ↦ (Submodule.mem_bot A).2 <|
    hA.1 (funext fun ψ ↦ by simpa [I, RingHom.mem_ker] using Submodule.mem_iInf _ |>.1 ha ψ)
  refine ⟨(injective_iff_map_eq_zero _).2 fun v hv ↦ ?_, fun z ↦ ?_⟩
  · have hv₀ (ψ : A →ₐ[k] k) : ψ.toFiber V v = 0 := by
      simpa only [LinearMap.pi_apply, Pi.zero_apply] using congr_fun hv ψ
    have hv' : v ∈ LinearMap.ker (LinearMap.pi fun ψ ↦ TensorProduct.mk A (A ⧸ I ψ) V 1) := by
      refine LinearMap.mem_ker.2 (funext fun ψ ↦ ?_)
      rw [LinearMap.pi_apply, Pi.zero_apply, ← equiv_toFiber, hv₀, map_zero]
    rwa [Ideal.ker_tensorProductMk_quotient V I hI, hbot, Submodule.bot_smul,
      Submodule.mem_bot] at hv'
  · obtain ⟨v, hv⟩ := Ideal.pi_tensorProductMk_quotient_surjective V I hI
      fun ψ ↦ SemilinearTensor.equiv A _ V A (z ψ)
    refine ⟨v, funext fun ψ ↦ (SemilinearTensor.equiv A _ V A).injective ?_⟩
    simpa only [LinearMap.pi_apply, equiv_toFiber] using congr_fun hv ψ

end Split

end AlgHom
