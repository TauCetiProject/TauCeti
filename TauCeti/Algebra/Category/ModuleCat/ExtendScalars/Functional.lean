/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.Algebra.Category.ModuleCat.ExtendScalars.Comp

import Mathlib.LinearAlgebra.Dual.BaseChange
import TauCeti.LinearAlgebra.Dual.FiniteProjective

/-!
# Extension of scalars of linear functionals, and gluing of morphisms

Let `f : A →+* B` be a homomorphism of commutative rings and `N` an `A`-module. A linear functional
`ε : N → A` extends to the `B`-linear functional `b ⊗ n ↦ b * f (ε n)` on `B ⊗_A N`
(`ModuleCat.extendScalarsFunctional`). If `N` is finitely generated and projective, these
functionals for a dual basis of `N` are coordinates on every `B ⊗_A N`, with values in `B`.

This reduces questions about morphisms into `N` to questions about the ring. Let `rᵢ : A →+* Bᵢ` be
a family of ring homomorphisms such that `a ↦ (rᵢ a)ᵢ` identifies `A` with a subset `s` of `∏ Bᵢ`;
for a sheaf of rings and a covering, `s` consists of the families which agree on the overlaps. Then
morphisms `M ⟶ N` are the families of morphisms `Bᵢ ⊗_A M ⟶ Bᵢ ⊗_A N` whose coordinates lie in `s`
(`ModuleCat.existsUnique_extendScalars_map_eq`). The module `M` is arbitrary, and no flatness is
assumed.

## Main declarations

* `ModuleCat.extendScalarsFunctional`: the extension of scalars of a functional, semilinear in the
  functional.
* `ModuleCat.sum_extendScalarsFunctional_smul`: the extension of scalars of a dual basis.
* `ModuleCat.extendScalarsFunctional_conj_extendScalarsComp'`: the coordinates of the pullback of a
  morphism along `g : B →+* C` are the images under `g` of its coordinates.
* `ModuleCat.existsUnique_extendScalars_map_eq`: gluing of morphisms into a finitely generated
  projective module.
-/

public section

universe u v w

open CategoryTheory
open scoped ChangeOfRings TensorProduct

namespace ModuleCat

section Functional

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B] {N : ModuleCat.{w} A} (f : A →+* B)

-- With `f.toAlgebra`, `(extendScalars f).obj N` is by definition `B ⊗[A] N`.
private noncomputable def extendScalarsFunctionalFun (ε : N →ₗ[A] A) :
    (extendScalars f).obj N →ₗ[B] B :=
  letI := f.toAlgebra
  Module.Dual.baseChange B ε

private theorem extendScalarsFunctionalFun_tmul (ε : N →ₗ[A] A) (b : B) (n : N) :
    extendScalarsFunctionalFun f ε (b ⊗ₜ[A,f] n) = b * f (ε n) := by
  let := f.toAlgebra
  -- With `f.toAlgebra`, `(extendScalars f).obj N` is by definition `B ⊗[A] N` and `b ⊗ₜ[A,f] n`
  -- is `b ⊗ₜ[A] n`.
  change Module.Dual.baseChange B ε (b ⊗ₜ[A] n) = b * f (ε n)
  rw [Module.Dual.baseChange_apply_tmul, Algebra.smul_def, mul_comm, RingHom.algebraMap_toAlgebra]

private theorem extendScalarsFunctionalFun_oneTmul (ε : N →ₗ[A] A) (n : N) :
    extendScalarsFunctionalFun f ε (ExtendScalars.oneTmul f N n) = f (ε n) := by
  rw [ExtendScalars.oneTmul_apply]
  exact (extendScalarsFunctionalFun_tmul f ε 1 n).trans (one_mul _)

/-- The extension of scalars of a linear functional `ε : N → A` along `f : A →+* B`: the functional
`b ⊗ n ↦ b * f (ε n)` on `B ⊗_A N`, bundled as an `f`-semilinear map in `ε`. -/
noncomputable def extendScalarsFunctional :
    (N →ₗ[A] A) →ₛₗ[f] ((extendScalars f).obj N →ₗ[B] B) where
  toFun := extendScalarsFunctionalFun f
  map_add' ε ε' := ExtendScalars.linearMap_ext f fun n ↦ by
    simp [extendScalarsFunctionalFun_oneTmul]
  map_smul' a ε := ExtendScalars.linearMap_ext f fun n ↦ by
    simp [extendScalarsFunctionalFun_oneTmul]

@[simp]
theorem extendScalarsFunctional_tmul (ε : N →ₗ[A] A) (b : B) (n : N) :
    extendScalarsFunctional f ε (b ⊗ₜ[A,f] n) = b * f (ε n) :=
  extendScalarsFunctionalFun_tmul f ε b n

@[simp]
theorem extendScalarsFunctional_oneTmul (ε : N →ₗ[A] A) (n : N) :
    extendScalarsFunctional f ε (ExtendScalars.oneTmul f N n) = f (ε n) :=
  extendScalarsFunctionalFun_oneTmul f ε n

/-- **Extension of scalars of a dual basis.** If `n = ∑ⱼ εⱼ(n) • eⱼ` for all `n : N`, then
`y = ∑ⱼ (B ⊗ εⱼ)(y) • (1 ⊗ eⱼ)` for all `y : B ⊗_A N`. -/
theorem sum_extendScalarsFunctional_smul {ι : Type*} [Fintype ι] {e : ι → N}
    {ε : ι → N →ₗ[A] A} (h : ∀ n, ∑ j, ε j n • e j = n) (y : (extendScalars f).obj N) :
    ∑ j, extendScalarsFunctional f (ε j) y • ExtendScalars.oneTmul f N (e j) = y := by
  suffices ∑ j, (extendScalarsFunctional f (ε j)).smulRight (ExtendScalars.oneTmul f N (e j)) =
      LinearMap.id by simpa using LinearMap.congr_fun this y
  refine ExtendScalars.linearMap_ext f fun n ↦ ?_
  simp_rw [LinearMap.sum_apply, LinearMap.smulRight_apply, extendScalarsFunctional_oneTmul,
    ← map_smulₛₗ, ← map_sum, h, LinearMap.id_apply]

end Functional

variable {A B C : Type u} [CommRing A] [CommRing B] [CommRing C] {M N : ModuleCat.{u} A}

/-- The functionals `extendScalarsFunctional` are compatible with composition of ring maps: under
`C ⊗_B (B ⊗_A N) ≅ C ⊗_A N`, the value of the extension of `ε` to `C` at `1 ⊗ y` is the image in
`C` of the value at `y` of the extension of `ε` to `B`. -/
theorem extendScalarsFunctional_extendScalarsComp'_inv_app (f : A →+* B) (g : B →+* C)
    (gf : A →+* C) (h : gf = g.comp f) (ε : N →ₗ[A] A) (y : (extendScalars.{u, u, u} f).obj N) :
    extendScalarsFunctional gf ε (((extendScalarsComp' f g gf h).inv.app N).hom
      (ExtendScalars.oneTmul g _ y)) = g (extendScalarsFunctional f ε y) := by
  let L : (extendScalars.{u, u, u} f).obj N →ₛₗ[g] C :=
    (extendScalarsFunctional gf ε ∘ₗ ((extendScalarsComp' f g gf h).inv.app N).hom).comp
      (ExtendScalars.oneTmul g ((extendScalars f).obj N))
  suffices L = g.toSemilinearMap.comp (extendScalarsFunctional f ε) from
    LinearMap.congr_fun this y
  refine LinearMap.ext_on_range (ExtendScalars.span_range_oneTmul f N) fun n ↦ ?_
  have hn : ((extendScalarsComp' f g gf h).inv.app N).hom
      (ExtendScalars.oneTmul g _ (ExtendScalars.oneTmul f N n)) = ExtendScalars.oneTmul gf N n := by
    rw [ExtendScalars.oneTmul_apply, ExtendScalars.oneTmul_apply, ExtendScalars.oneTmul_apply]
    exact extendScalarsComp'_inv_app_one_tmul f g gf h N n
  simp only [L, LinearMap.comp_apply, hn, extendScalarsFunctional_oneTmul,
    RingHom.coe_toSemilinearMap, h, RingHom.comp_apply]

/-- **Coordinates of the pullback of a morphism.** Let `φ : B ⊗ M ⟶ B ⊗ N` be a morphism between
extensions of scalars along `f₁ : A₁ →+* B` and `f₂ : A₂ →+* B`, and `g : B →+* C`. The value of a
functional of `N` on the pullback of `φ` along `g`, taken at `1 ⊗ m`, is the image under `g` of its
value on `φ (1 ⊗ m)`. -/
theorem extendScalarsFunctional_conj_extendScalarsComp' {A₁ A₂ : Type u} [CommRing A₁] [CommRing A₂]
    {M : ModuleCat.{u} A₁} {N : ModuleCat.{u} A₂} (f₁ : A₁ →+* B) (f₂ : A₂ →+* B) (g : B →+* C)
    (gf₁ : A₁ →+* C) (gf₂ : A₂ →+* C) (h₁ : gf₁ = g.comp f₁) (h₂ : gf₂ = g.comp f₂)
    (φ : (extendScalars.{u, u, u} f₁).obj M ⟶ (extendScalars.{u, u, u} f₂).obj N)
    (ε : N →ₗ[A₂] A₂) (m : M) :
    extendScalarsFunctional gf₂ ε (((extendScalarsComp' f₁ g gf₁ h₁).hom.app M ≫
      (extendScalars g).map φ ≫ (extendScalarsComp' f₂ g gf₂ h₂).inv.app N).hom
        (ExtendScalars.oneTmul gf₁ M m)) =
      g (extendScalarsFunctional f₂ ε (φ.hom (ExtendScalars.oneTmul f₁ M m))) := by
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply,
    ← extendScalarsFunctional_extendScalarsComp'_inv_app f₂ g gf₂ h₂]
  have hm : ((extendScalarsComp' f₁ g gf₁ h₁).hom.app M).hom (ExtendScalars.oneTmul gf₁ M m) =
      ExtendScalars.oneTmul g _ (ExtendScalars.oneTmul f₁ M m) := by
    rw [ExtendScalars.oneTmul_apply, ExtendScalars.oneTmul_apply, ExtendScalars.oneTmul_apply]
    exact extendScalarsComp'_hom_app_one_tmul f₁ g gf₁ h₁ M m
  exact congrArg (fun z ↦ extendScalarsFunctional gf₂ ε
    (((extendScalarsComp' f₂ g gf₂ h₂).inv.app N).hom z))
      ((congrArg ((extendScalars g).map φ).hom hm).trans (ExtendScalars.map_oneTmul g φ _))

variable {ι : Type*} {B : ι → Type u} [∀ i, CommRing (B i)]

/-- **Gluing of morphisms into a finitely generated projective module.** Let `rᵢ : A →+* Bᵢ` be a
family of ring homomorphisms such that `a ↦ (rᵢ a)ᵢ` is a bijection from `A` to a subset `s` of
`∏ Bᵢ`. Let `gᵢ : Bᵢ ⊗_A M ⟶ Bᵢ ⊗_A N` be a family of morphisms, with `N` finitely generated and
projective, such that for every functional `ε` of `N` and every `m : M` the family of the
`(Bᵢ ⊗ ε) (gᵢ (1 ⊗ m))` lies in `s`. Then there is a unique `φ : M ⟶ N` whose extension of scalars
along each `rᵢ` is `gᵢ`. -/
theorem existsUnique_extendScalars_map_eq [Module.Finite A N] [Module.Projective A N]
    (r : ∀ i, A →+* B i) (s : Set (∀ i, B i)) (hs : Set.BijOn (fun a i ↦ r i a) Set.univ s)
    (g : ∀ i, (extendScalars.{u, u, u} (r i)).obj M ⟶ (extendScalars.{u, u, u} (r i)).obj N)
    (hg : ∀ (ε : N →ₗ[A] A) (m : M), (fun i ↦ extendScalarsFunctional (r i) ε
      ((g i).hom (ExtendScalars.oneTmul (r i) M m))) ∈ s) :
    ∃! φ : M ⟶ N, ∀ i, (extendScalars (r i)).map φ = g i := by
  obtain ⟨k, e, ε, h⟩ := TauCeti.exists_sum_dual_smul_eq (R := A) (M := N)
  -- An element of `N` is determined by its images in the `Bᵢ ⊗ N`, since its coordinates are.
  have hinj (n n' : N) (hn : ∀ i, ExtendScalars.oneTmul (r i) N n =
      ExtendScalars.oneTmul (r i) N n') : n = n' := by
    rw [← h n, ← h n']
    refine Finset.sum_congr rfl fun j _ ↦ congrArg (· • e j) <|
      hs.injOn (Set.mem_univ _) (Set.mem_univ _) (funext fun i ↦ ?_)
    simpa using congrArg (extendScalarsFunctional (r i) (ε j)) (hn i)
  -- The coordinates of the `gᵢ (1 ⊗ m)` glue to elements `a m j` of `A`.
  choose a _ ha using fun (m : M) (j : Fin k) ↦ hs.surjOn (hg (ε j) m)
  have hφ (m : M) (i : ι) : ExtendScalars.oneTmul (r i) N (∑ j, a m j • e j) =
      (g i).hom (ExtendScalars.oneTmul (r i) M m) := by
    rw [map_sum, ← sum_extendScalarsFunctional_smul (r i) h ((g i).hom _)]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smulₛₗ, ← congrFun (ha m j) i]
  refine ⟨ofHom
    { toFun m := ∑ j, a m j • e j
      map_add' m m' := hinj _ _ fun i ↦ by simp only [map_add, hφ]
      map_smul' b m := hinj _ _ fun i ↦ by simp only [map_smulₛₗ, hφ, RingHom.id_apply] },
    fun i ↦ hom_ext (LinearMap.ext_on_range (ExtendScalars.span_range_oneTmul (r i) M) fun m ↦ ?_),
    fun ψ hψ ↦ hom_ext (LinearMap.ext fun m ↦ hinj _ _ fun i ↦ ?_)⟩
  · rw [ExtendScalars.map_oneTmul]
    exact hφ m i
  · rw [← ExtendScalars.map_oneTmul, hψ i]
    exact (hφ m i).symm

end ModuleCat
