/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Epi
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Restriction of scalars to the base ring of an epi algebra

Let `B` be an epi algebra over a commutative ring `A` (`Algebra.IsEpi A B`), that is, the
multiplication `B ⊗[A] B → B` is injective. Then every `A`-linear map between `B`-modules is
`B`-linear, so restriction of scalars from `B`-modules to `A`-modules is full
(`ModuleCat.full_restrictScalars_of_isEpi`). This applies to every localization `B` of `A`, by
`IsLocalization.isEpi`. For surjective ring homomorphisms see `RingHom.full_restrictScalars`.
-/

public section

open CategoryTheory

universe v

namespace ModuleCat

/-- **Restriction of scalars to the base ring of an epi algebra is full**: if `B` is epi over `A`,
then every `A`-linear map between `B`-modules is `B`-linear. -/
instance full_restrictScalars_of_isEpi {A B : Type*} [CommRing A] [Ring B] [Algebra A B]
    [Algebra.IsEpi A B] : (restrictScalars.{v} (algebraMap A B)).Full where
  map_surjective {M N} g := by
    let _ : Module A M := Module.compHom M (algebraMap A B)
    let _ : Module A N := Module.compHom N (algebraMap A B)
    have : IsScalarTower A B M := .of_algebraMap_smul fun _ _ ↦ rfl
    have : IsScalarTower A B N := .of_algebraMap_smul fun _ _ ↦ rfl
    -- The `A`-module structures of the restrictions of `M` and `N` are these, by definition.
    let g' : M →ₗ[A] N := g.hom
    refine ⟨ofHom { g' with map_smul' := fun b m ↦ ?_ }, rfl⟩
    -- Apply the bilinear map `(x, y) ↦ x • g (y • m)` to `1 ⊗ b = b ⊗ 1`.
    let Φ : B →ₗ[A] B →ₗ[A] N :=
      LinearMap.mk₂ A (fun x y ↦ x • g' (y • m)) (fun _ _ _ ↦ add_smul ..)
        (fun _ _ _ ↦ smul_assoc ..) (fun _ _ _ ↦ by simp [add_smul]) (fun a x y ↦ by
          rw [smul_assoc, map_smul, smul_comm])
    simpa [Φ] using congr(TensorProduct.lift Φ
      $((Algebra.isEpi_iff_forall_one_tmul_eq A B).1 ‹_› b))

end ModuleCat
