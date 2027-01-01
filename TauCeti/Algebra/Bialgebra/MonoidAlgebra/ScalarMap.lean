/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.MonoidAlgebra.BaseChange
import TauCeti.Algebra.Bialgebra.BaseChange

/-!
# Extension of scalars of morphisms to a monoid algebra

Let `G = Spec H` be an affine group over `k`, let `X` be a commutative group and let `D(X)` be the
diagonalizable group with character group `X`. For a commutative `k`-algebra `L`, a homomorphism
`D(X)_L → G_L` is given by its coordinate map `f : L ⊗[k] H →ₐc[L] L[X]`. A homomorphism
`ι : L → M` of `k`-algebras carries it to a homomorphism `D(X)_M → G_M`, whose coordinate map
`BialgHom.mapScalars ι f` is obtained by applying `ι` to the coefficients of the elements
`f (1 ⊗ h)`.

This is functorial in `ι`. For an automorphism `σ` of `L` over `k` it is the action of `σ` on the
homomorphisms `D(X)_L → G_L`. It fixes the homomorphisms that are defined over `k`.

## Main definitions

* `BialgHom.mapScalars`: the extension of scalars of `f` along `ι`.

## Main results

* `BialgHom.mapScalars_id`, `BialgHom.mapScalars_mapScalars`: functoriality in `ι`.
* `BialgHom.mapScalars_comp_map`: naturality in `G`.
* `BialgHom.exists_mapScalars_eq_iff`: descent along an injective homomorphism `ι`.
* `BialgHom.mapScalars_monoidAlgebraBaseChange`: the extension of scalars of the base change to `L`
  of a morphism over `k` is its base change to `M`.
-/

public section

open scoped TensorProduct

namespace BialgHom

variable {k L M N H X : Type*} [CommSemiring k] [CommSemiring L] [CommSemiring M] [CommSemiring N]
  [Algebra k L] [Algebra k M] [Algebra k N] [Semiring H] [Bialgebra k H] [CommMonoid X]

/-- Two morphisms of bialgebras out of `L ⊗[k] H` are equal if they agree on the elements
`1 ⊗ h`. -/
theorem ext_one_tmul {B : Type*} [Semiring B] [Bialgebra L B] [Algebra k B]
    [IsScalarTower k L B] {f f' : L ⊗[k] H →ₐc[L] B}
    (h : ∀ x : H, f (1 ⊗ₜ x) = f' (1 ⊗ₜ x)) : f = f' :=
  coe_toAlgHom_injective (Algebra.TensorProduct.ext_ring (AlgHom.ext h))

/-- The extension of scalars of a morphism `f : L ⊗[k] H → L[X]` along a homomorphism `ι : L → M` of
`k`-algebras. It is the morphism `M ⊗[k] H → M[X]` whose value at `1 ⊗ h` is obtained from
`f (1 ⊗ h)` by applying `ι` to the coefficients. -/
noncomputable def mapScalars (ι : L →ₐ[k] M) (f : L ⊗[k] H →ₐc[L] MonoidAlgebra L X) :
    M ⊗[k] H →ₐc[M] MonoidAlgebra M X :=
  letI := ι.toRingHom.toAlgebra
  haveI : IsScalarTower k L M := .of_algebraMap_eq fun x ↦ (ι.commutes x).symm
  (f.monoidAlgebraBaseChange M).comp
    (TauCeti.Bialgebra.TensorProduct.baseChangeTowerBialgEquiv k L H M).symm.toBialgHom

/-- The value of an extension of scalars on a pure tensor. -/
@[simp]
theorem mapScalars_tmul (ι : L →ₐ[k] M) (f : L ⊗[k] H →ₐc[L] MonoidAlgebra L X) (m : M) (h : H) :
    mapScalars ι f (m ⊗ₜ h) = m • MonoidAlgebra.mapAlgHom X ι (f (1 ⊗ₜ h)) := by
  let := ι.toRingHom.toAlgebra
  have : IsScalarTower k L M := .of_algebraMap_eq fun x ↦ (ι.commutes x).symm
  rw [mapScalars, comp_apply, BialgEquiv.coe_toBialgHom,
    TauCeti.Bialgebra.TensorProduct.baseChangeTowerBialgEquiv_symm_tmul,
    monoidAlgebraBaseChange_tmul]
  -- the structure map `L → M` is `ι` by definition of the algebra structure
  congr 1

/-- The extension of scalars of `f` along `ι` is the only morphism whose values at the elements
`1 ⊗ h` are obtained from those of `f` by applying `ι` to the coefficients. -/
theorem mapScalars_eq_iff {ι : L →ₐ[k] M} {f : L ⊗[k] H →ₐc[L] MonoidAlgebra L X}
    {F : M ⊗[k] H →ₐc[M] MonoidAlgebra M X} :
    mapScalars ι f = F ↔ ∀ h, F (1 ⊗ₜ h) = MonoidAlgebra.mapAlgHom X ι (f (1 ⊗ₜ h)) :=
  ⟨fun h x ↦ by simp [← h], fun h ↦ ext_one_tmul fun x ↦ by simp [h]⟩

/-- Extension of scalars along the identity changes nothing. -/
@[simp]
theorem mapScalars_id (f : L ⊗[k] H →ₐc[L] MonoidAlgebra L X) :
    mapScalars (AlgHom.id k L) f = f :=
  ext_one_tmul fun h ↦ by ext; simp

/-- Extension of scalars in two steps. -/
@[simp]
theorem mapScalars_mapScalars (κ : M →ₐ[k] N) (ι : L →ₐ[k] M)
    (f : L ⊗[k] H →ₐc[L] MonoidAlgebra L X) :
    mapScalars κ (mapScalars ι f) = mapScalars (κ.comp ι) f :=
  ext_one_tmul fun h ↦ by ext; simp

/-- Extension of scalars along an injective homomorphism is injective. -/
theorem mapScalars_injective {ι : L →ₐ[k] M} (hι : Function.Injective ι) :
    Function.Injective (mapScalars ι : (L ⊗[k] H →ₐc[L] MonoidAlgebra L X) → _) :=
  fun f f' h ↦ ext_one_tmul fun x ↦ by
    ext g
    simpa [hι.eq_iff] using congrArg (·.coeff g) (DFunLike.congr_fun h (1 ⊗ₜ x))

/-- Extension of scalars is compatible with composition with a homomorphism `G → G'` over `k`. -/
theorem mapScalars_comp_map {H' : Type*} [Semiring H'] [Bialgebra k H'] (ι : L →ₐ[k] M)
    (f : L ⊗[k] H →ₐc[L] MonoidAlgebra L X) (φ : H' →ₐc[k] H) :
    mapScalars ι (f.comp (Bialgebra.TensorProduct.map (.id L L) φ)) =
      (mapScalars ι f).comp (Bialgebra.TensorProduct.map (.id M M) φ) :=
  ext_one_tmul fun h ↦ by simp

/-- The extension of scalars of the base change to `L` of a morphism over `k` is its base change to
`M`. In particular the automorphisms of `L` over `k` fix the morphisms defined over `k`. -/
@[simp]
theorem mapScalars_monoidAlgebraBaseChange (ι : L →ₐ[k] M) (f : H →ₐc[k] MonoidAlgebra k X) :
    mapScalars ι (f.monoidAlgebraBaseChange L) = f.monoidAlgebraBaseChange M :=
  ext_one_tmul fun h ↦ by ext; simp [Algebra.ofId_apply]

/-- **Descent along an extension of scalars.** Let `ι : L → M` be injective. A morphism
`F : M ⊗[k] H → M[X]` is the extension of scalars of a morphism `L ⊗[k] H → L[X]` exactly when the
elements `F (1 ⊗ h)` have their coefficients in the image of `ι`. -/
theorem exists_mapScalars_eq_iff {ι : L →ₐ[k] M} (hι : Function.Injective ι)
    {F : M ⊗[k] H →ₐc[M] MonoidAlgebra M X} :
    (∃ f : L ⊗[k] H →ₐc[L] MonoidAlgebra L X, mapScalars ι f = F) ↔
      ∀ h x, (F (1 ⊗ₜ h)).coeff x ∈ Set.range ι := by
  refine ⟨?_, fun hF ↦ ?_⟩
  · rintro ⟨f, rfl⟩ h x
    simp
  let := ι.toRingHom.toAlgebra
  have : IsScalarTower k L M := .of_algebraMap_eq fun x ↦ (ι.commutes x).symm
  let e := TauCeti.Bialgebra.TensorProduct.baseChangeTowerBialgEquiv k L H M
  obtain ⟨f, hf⟩ := (exists_monoidAlgebraBaseChange_eq_iff (k := L) (K := M) hι
      (F := F.comp e.toBialgHom)).2 fun c x ↦ by
    -- the structure map `L → M` is `ι` by definition of the algebra structure
    change _ ∈ ι.range
    induction c with
    | add a b ha hb =>
      rw [TensorProduct.tmul_add, map_add, MonoidAlgebra.coeff_add]
      exact add_mem ha hb
    | tmul l h =>
      have h1 : e (1 ⊗ₜ (l ⊗ₜ h)) = ι l • (1 : M) ⊗ₜ[k] h := by
        rw [TauCeti.Bialgebra.TensorProduct.baseChangeTowerBialgEquiv_tmul,
          TensorProduct.smul_tmul', Algebra.smul_def, smul_eq_mul, RingHom.algebraMap_toAlgebra]
        simp
      rw [comp_apply, BialgEquiv.coe_toBialgHom, h1, map_smul, MonoidAlgebra.coeff_smul]
      exact mul_mem ⟨l, rfl⟩ (hF h x)
  refine ⟨f, ?_⟩
  rw [mapScalars, hf, comp_assoc]
  exact BialgHom.ext fun x ↦ congrArg F (e.apply_symm_apply x)

end BialgHom
