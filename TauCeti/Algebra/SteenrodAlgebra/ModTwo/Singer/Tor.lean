/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.BalancedTor.Basic
public import TauCeti.Algebra.SteenrodAlgebra.ModTwo.Singer.Coinvariants
import TauCeti.Algebra.Homology.BalancedTor.LongExact
import TauCeti.Algebra.SteenrodAlgebra.ModTwo.Singer.Flat
import TauCeti.LinearAlgebra.TensorProduct.Balanced.Cyclic
import TauCeti.RingTheory.Flat.Balanced.Closure
import TauCeti.RingTheory.Flat.Balanced.Dimension
import TauCeti.RingTheory.Flat.Balanced.Projective

/-!
# The Singer augmentation is a `Tor`-equivalence

Let `A` be the mod 2 Steenrod algebra with augmentation ideal `I`, and let `M` be any `A`-module.
This file proves that the augmentation `ε : R₊(M) → M` of the Singer construction induces
isomorphisms

  `Tor_n^A(𝔽₂, R₊(M)) ≅ Tor_n^A(𝔽₂, M)`

for all `n`. More generally, `𝔽₂` can be replaced by any right `A`-module `K` with `K I = 0`. No
condition is imposed on `M`, and no grading is used.

## Main results

* `TauCeti.SingerModule.ModTwo.isZero_balancedTor_ker_augmentation`: `Tor_n^A(K, ker ε)` vanishes
  for all `n`.
* `TauCeti.SingerModule.ModTwo.isIso_balancedTor_map_augmentation`: `ε` induces an isomorphism on
  `Tor_n^A(K, -)` for all `n`.
* `TauCeti.SingerModule.ModTwo.isIso_balancedTor_map_augmentation_restrictScalars_counit`: the case
  of a vector space `K` over `𝔽₂` on which `A` acts through its augmentation, such as `𝔽₂` itself.

## The proof

By the long exact sequence, it suffices that `Tor_n^A(K, ker ε)` vanishes for all `n`. For `n = 0`
this follows from `I • ker ε = ker ε`. If `M` is free, then `ε` is a surjection between flat
modules, so that `ker ε` is flat and the claim holds for all `n`. In general, let
`0 → Z → F → M → 0` be exact with `F` free. As `R₊` is exact, the kernels of the augmentations form
an exact sequence `0 → ker ε_Z → ker ε_F → ker ε_M → 0`, and the claim for `M` in degree `n + 1`
follows from the claim for `Z` in degree `n`.

## References

* J. F. Adams, J. H. Gunawardena and H. Miller, *The Segal conjecture for elementary abelian
  p-groups*, Topology 24 (1985), 435–460, Theorem 1.3 and Section 2.
* S. Lunøe-Nielsen and J. Rognes, *The topological Singer construction*, Documenta Mathematica 17
  (2012), 861–909, Section 3.1.1.
-/

public section

noncomputable section

open CategoryTheory Limits MulOpposite

universe v t

namespace TauCeti.SingerModule.ModTwo

open ModTwoSteenrodAlgebra

/-! ### Functoriality of the kernel of the augmentation -/

section KerMap

variable {M N P : Type*} [AddCommGroup M] [Module ModTwoSteenrodAlgebra M] [AddCommGroup N]
  [Module ModTwoSteenrodAlgebra N] [AddCommGroup P] [Module ModTwoSteenrodAlgebra P]
  {f : M →ₗ[ModTwoSteenrodAlgebra] N} {g : N →ₗ[ModTwoSteenrodAlgebra] P}

/-- The map between the kernels of the augmentations `R₊(M) → M` and `R₊(N) → N` induced by a linear
map `M → N`. -/
private def kerMap (f : M →ₗ[ModTwoSteenrodAlgebra] N) :
    LinearMap.ker (augmentation (M := M)) →ₗ[ModTwoSteenrodAlgebra]
      LinearMap.ker (augmentation (M := N)) :=
  (map f).restrict fun v hv ↦ by
    rw [LinearMap.mem_ker, augmentation_map, LinearMap.mem_ker.1 hv, map_zero]

@[simp]
private theorem coe_kerMap (v : LinearMap.ker (augmentation (M := M))) :
    (kerMap f v : SingerModule N) = map f v :=
  LinearMap.coe_restrict_apply ..

private theorem kerMap_injective (hf : Function.Injective f) : Function.Injective (kerMap f) :=
  fun v w h ↦ Subtype.ext <| map_injective hf <| by rw [← coe_kerMap, h, coe_kerMap]

private theorem kerMap_surjective (hf : Function.Surjective f) : Function.Surjective (kerMap f) :=
  fun v ↦
    have ⟨w, hw, hwv⟩ := exists_mem_ker_augmentation_map_eq hf v.property
    ⟨⟨w, hw⟩, Subtype.ext (by rw [coe_kerMap, hwv])⟩

private theorem kerMap_exact (hf : Function.Injective f) (h : Function.Exact f g) :
    Function.Exact (kerMap f) (kerMap g) := by
  refine fun v ↦ ⟨fun hv ↦ ?_, ?_⟩
  · obtain ⟨w, hw⟩ := (map_exact h v.val).1 (by rw [← coe_kerMap, hv, ZeroMemClass.coe_zero])
    have hw₀ : w ∈ LinearMap.ker augmentation :=
      LinearMap.mem_ker.2 (hf (by rw [← augmentation_map, hw, v.property, map_zero]))
    exact ⟨⟨w, hw₀⟩, Subtype.ext (by rw [coe_kerMap, hw])⟩
  · rintro ⟨w, rfl⟩
    refine Subtype.ext ?_
    rw [coe_kerMap, coe_kerMap, (map_exact h).apply_apply_eq_zero, ZeroMemClass.coe_zero]

end KerMap

/-! ### `Tor` -/

variable (R : Type t) [CommRing R] [Algebra R ModTwoSteenrodAlgebra]
  {K : ModuleCat.{v} ModTwoSteenrodAlgebraᵐᵒᵖ}
  (hK : ∀ a ∈ augmentationIdeal, ∀ x : K, op a • x = 0)

include hK

/-- Let `K` be a right module over the mod 2 Steenrod algebra `A` which is killed by the
augmentation ideal, and let `ε : R₊(M) → M` be the augmentation of the Singer construction. Then
`Tor_n^A(K, ker ε)` vanishes for all `n`. -/
theorem isZero_balancedTor_ker_augmentation (M : Type v) [AddCommGroup M]
    [Module ModTwoSteenrodAlgebra M] (n : ℕ) :
    IsZero (((BalancedTor.{v} R ModTwoSteenrodAlgebra n).obj K).obj
      (.of ModTwoSteenrodAlgebra (LinearMap.ker (augmentation (M := M))))) := by
  let C (M : Type v) [AddCommGroup M] [Module ModTwoSteenrodAlgebra M] :
      ModuleCat.{v} ModTwoSteenrodAlgebra := .of _ (LinearMap.ker (augmentation (M := M)))
  induction n generalizing M with
  | zero =>
    refine IsZero.of_iso ?_
      (((asIso (fromBalancedTorZero.{v} R ModTwoSteenrodAlgebra)).app K).app (C M))
    rw [BalancedTensorProduct.functor_obj_obj, ModuleCat.isZero_iff_subsingleton]
    let := BalancedTensorProduct.moduleRight R K
    let := BalancedTensorProduct.moduleLeft R (C M)
    refine BalancedTensorProduct.subsingleton_of_smul_top_eq_top R hK ?_
    refine Submodule.map_injective_of_injective
      (LinearMap.ker (augmentation (M := M))).injective_subtype ?_
    rw [Submodule.map_smul'', Submodule.map_subtype_top, augmentationIdeal_smul_ker_augmentation]
  | succ n ih =>
    -- Choose a surjection `p` from a free module, and compare the kernels of the augmentations.
    let p := Finsupp.linearCombination ModTwoSteenrodAlgebra (id : M → M)
    have hp : Function.Surjective p := Finsupp.linearCombination_id_surjective _ M
    have hi := (LinearMap.ker p).injective_subtype
    have hip : Function.Exact (LinearMap.ker p).subtype p := LinearMap.exact_subtype_ker_map p
    have h := kerMap_exact (M := LinearMap.ker p) hi hip
    have hS := ModuleCat.shortComplex_shortExact
      (ModuleCat.shortComplexOfCompEqZero _ _ h.linearMap_comp_eq_zero) h
      (kerMap_injective hi) (kerMap_surjective hp)
    have : Module.BalancedFlat ModTwoSteenrodAlgebra (C (M →₀ ModTwoSteenrodAlgebra)) :=
      (Module.balancedFlat_iff_of_exact (Submodule.injective_subtype _) augmentation_surjective
        (LinearMap.exact_subtype_ker_map _)).1 inferInstance
    exact hS.isZero_balancedTor_succ_X₃
      (HasFlatDimensionLT.isZero_balancedTor R (M := C (M →₀ ModTwoSteenrodAlgebra)) (n := 1)
        (Nat.le_add_left 1 n) K) (ih (LinearMap.ker p))

/-- **The Singer augmentation is a `Tor`-equivalence.** Let `K` be a right module over the mod 2
Steenrod algebra `A` which is killed by the augmentation ideal, for example `𝔽₂`. Then, for every
`A`-module `M`, the augmentation `R₊(M) → M` of the Singer construction induces an isomorphism from
`Tor_n^A(K, R₊(M))` to `Tor_n^A(K, M)` for all `n`. -/
theorem isIso_balancedTor_map_augmentation (M : Type v) [AddCommGroup M]
    [Module ModTwoSteenrodAlgebra M] (n : ℕ) :
    IsIso (((BalancedTor.{v} R ModTwoSteenrodAlgebra n).obj K).map
      (ModuleCat.ofHom (augmentation (M := M)))) := by
  have h : Function.Exact (LinearMap.ker (augmentation (M := M))).subtype augmentation :=
    LinearMap.exact_subtype_ker_map _
  exact (ModuleCat.shortComplex_shortExact
    (ModuleCat.shortComplexOfCompEqZero _ _ h.linearMap_comp_eq_zero) h
    (Submodule.injective_subtype _) augmentation_surjective).isIso_balancedTor_map_g
      fun k _ _ ↦ isZero_balancedTor_ker_augmentation R hK M k

omit hK in
/-- Let `V` be a vector space over `𝔽₂`, regarded as a right module over the mod 2 Steenrod algebra
`A` through the augmentation `A → 𝔽₂`. Then, for every `A`-module `M`, the augmentation `R₊(M) → M`
of the Singer construction induces an isomorphism from `Tor_n^A(V, R₊(M))` to `Tor_n^A(V, M)` for
all `n`. -/
theorem isIso_balancedTor_map_augmentation_restrictScalars_counit
    (V : ModuleCat.{v} (ZMod 2)ᵐᵒᵖ) (M : Type v) [AddCommGroup M]
    [Module ModTwoSteenrodAlgebra M] (n : ℕ) :
    IsIso (((BalancedTor.{v} R ModTwoSteenrodAlgebra n).obj
      ((ModuleCat.restrictScalars counit.toRingHom.op).obj V)).map
        (ModuleCat.ofHom (augmentation (M := M)))) :=
  isIso_balancedTor_map_augmentation R (fun a ha x ↦ by
    have h : counit.toRingHom.op (op a) = 0 := by simp [mem_augmentationIdeal_iff.1 ha]
    rw [ModuleCat.restrictScalars.smul_def, h]
    exact zero_smul _ _) M n

end TauCeti.SingerModule.ModTwo
