/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.TensorProduct
public import TauCeti.Algebra.Lie.Cohomology.Relative.StandardComplex.Basic
import TauCeti.Algebra.Lie.Cohomology.Relative.StandardComplex.Exact
import TauCeti.Algebra.Module.Projective.Complement
import TauCeti.LinearAlgebra.Exact

/-!
# The relative standard resolution of a Lie module

Let `H` be a Lie subalgebra of a Lie algebra `L` over a commutative ring `R`, and let `V` be a Lie
module over `L`. Tensoring the relative standard complex `U(L) ⊗_{U(H)} ⋀•(L/H)` of the pair
`(L, H)` with `V`, with `L` acting diagonally, gives a complex of Lie modules over `L`
`⋯ → V ⊗ (U(L) ⊗_{U(H)} (L/H)) → V ⊗ (U(L) ⊗_{U(H)} ⋀⁰(L/H)) → V`,
augmented by `v ⊗ z ↦ ε(z) v` for the augmentation `ε` of the relative standard complex. The
augmented complex is exact in degree zero. When `H` has a complement in `L` which is a Lie
subalgebra, both free as `R`-modules, it is exact in every degree: it is then a resolution of `V`.
No flatness of `V` is needed, since the augmented relative standard complex is then an exact complex
of free `R`-modules resolving `R`, so it splits over `R` and stays exact after tensoring.

By the tensor identity `LieSubalgebra.balancedExtensionTensorEquiv`, the term
`V ⊗ (U(L) ⊗_{U(H)} ⋀ᵏ(L/H))` is the module `U(L) ⊗_{U(H)} (V ⊗ ⋀ᵏ(L/H))` induced from the diagonal
action of `H`. For a Borel subalgebra of a semisimple Lie algebra and a finite-dimensional
irreducible module `V`, the weak Bernstein–Gelfand–Gelfand resolution of `V` is cut out of this
resolution by a central character
(`TauCeti.exact_generalizedCharacterMap_tensorD`).

## Main definitions

* `TauCeti.LieAlgebra.relativeStandardComplex.tensorD`: the differential
  `V ⊗ (U(L) ⊗_{U(H)} ⋀ᵏ⁺¹(L/H)) → V ⊗ (U(L) ⊗_{U(H)} ⋀ᵏ(L/H))`.
* `TauCeti.LieAlgebra.relativeStandardComplex.tensorε`: the augmentation
  `V ⊗ (U(L) ⊗_{U(H)} ⋀⁰(L/H)) → V`.

## Main results

* `TauCeti.LieAlgebra.relativeStandardComplex.exact_tensorD_zero_tensorε`,
  `TauCeti.LieAlgebra.relativeStandardComplex.tensorε_surjective`: the augmented complex is exact
  in degree zero.
* `TauCeti.LieAlgebra.relativeStandardComplex.tensorε_comp_tensorD`: the augmentation vanishes on
  the image of the differential.
* `TauCeti.LieAlgebra.relativeStandardComplex.exact_tensorD`: it is exact in positive degrees.

## References

* J. E. Humphreys, *Representations of Semisimple Lie Algebras in the BGG Category `O`*, GSM 94,
  §6.1.
* A. W. Knapp and D. A. Vogan, Jr., *Cohomological Induction and Unitary Representations*,
  Princeton University Press, 1995, Chapter II, §7.
-/

public section

open TensorProduct TauCeti

open scoped exteriorPower.LieAction BalancedExtension.LieAction

namespace TauCeti.LieAlgebra.relativeStandardComplex

universe u v w

variable {R : Type u} {L : Type v} [CommRing R] [LieRing L] [LieAlgebra R L]
  (H : LieSubalgebra R L) (V : Type w) [AddCommGroup V] [Module R V] [LieRingModule L V]
  [LieModule R L V]

local notation "Φ" => RingHomClass.toRingHom (UniversalEnvelopingAlgebra.map R H.incl)
local notation "Q" => L ⧸ H.toLieSubmodule

open scoped relativeStandardComplex

/-- The differential `V ⊗ (U(L) ⊗_{U(H)} ⋀ᵏ⁺¹(L/H)) → V ⊗ (U(L) ⊗_{U(H)} ⋀ᵏ(L/H))` of the relative
standard complex tensored with a Lie module `V`: the identity of `V` tensored with the differential
`TauCeti.LieAlgebra.relativeStandardComplex.d`, a homomorphism of Lie modules for the diagonal
action of `L`. -/
noncomputable def tensorD (k : ℕ) :
    V ⊗[R] BalancedExtension Φ (⋀[R]^(k + 1) Q) →ₗ⁅R,L⁆ V ⊗[R] BalancedExtension Φ (⋀[R]^k Q) :=
  TensorProduct.LieModule.map LieModuleHom.id
    ((UniversalEnvelopingAlgebra.lieModuleHomEquiv BalancedExtension.LieAction.ι_smul
      BalancedExtension.LieAction.ι_smul).symm (d R H k))

variable {H V}

/-- The differential of the relative standard complex tensored with `V` sends `v ⊗ z` to
`v ⊗ d z`. -/
@[simp]
theorem tensorD_tmul (k : ℕ) (v : V) (z : BalancedExtension Φ (⋀[R]^(k + 1) Q)) :
    tensorD H V k (v ⊗ₜ z) = v ⊗ₜ d R H k z := by
  simp [tensorD]

variable (H V) in
/-- The differential of the relative standard complex tensored with `V` is `id ⊗ d`. -/
theorem toLinearMap_tensorD (k : ℕ) :
    (tensorD H V k : V ⊗[R] BalancedExtension Φ (⋀[R]^(k + 1) Q) →ₗ[R] _) =
      ((d R H k).restrictScalars R).lTensor V :=
  TensorProduct.ext' fun _ _ ↦ by simp

variable (H V) in
/-- **The differential of the relative standard complex tensored with `V` squares to zero.** -/
@[simp]
theorem tensorD_comp_tensorD (k : ℕ) : (tensorD H V k).comp (tensorD H V (k + 1)) = 0 := by
  ext m
  induction m using TensorProduct.inductionOn with
  | tmul v z =>
    rw [LieModuleHom.comp_apply, tensorD_tmul, tensorD_tmul, ← LinearMap.comp_apply, d_comp_d]
    simp
  | add m m' hm hm' => rw [map_add, hm, hm', ← map_add]

variable (H V) in
/-- The augmentation `V ⊗ (U(L) ⊗_{U(H)} ⋀⁰(L/H)) → V`, `v ⊗ z ↦ ε(z) v`, of the relative standard
complex tensored with a Lie module `V`, for the augmentation `ε` of the relative standard complex.
It is a homomorphism of Lie modules for the diagonal action of `L` on the source. -/
noncomputable def tensorε : V ⊗[R] BalancedExtension Φ (⋀[R]^0 Q) →ₗ⁅R,L⁆ V where
  toLinearMap := TensorProduct.rid R V ∘ₗ (ε R H).lTensor V
  map_lie' {x m} := by
    induction m using TensorProduct.inductionOn with
    | tmul v z =>
      -- `L` acts on `U(L) ⊗_{U(H)} ⋀⁰(L/H)` by left multiplication, which the augmentation turns
      -- into multiplication by the counit, zero on `L`.
      have hz : ε R H ⁅x, z⁆ = 0 := by
        rw [← BalancedExtension.LieAction.ι_smul, ε_smul, UniversalEnvelopingAlgebra.counit_ι,
          zero_mul]
      simp [LieModule.lie_tmul_right, hz, lie_smul]
    | add m m' hm hm' =>
      simp only [LinearMap.toFun_eq_coe, lie_add, map_add] at hm hm' ⊢
      rw [hm, hm']

/-- The augmentation of the relative standard complex tensored with `V` sends `v ⊗ z` to
`ε(z) v`. -/
@[simp]
theorem tensorε_tmul (v : V) (z : BalancedExtension Φ (⋀[R]^0 Q)) :
    tensorε H V (v ⊗ₜ z) = ε R H z • v := by
  simp [tensorε]

/-- The augmentation of the relative standard complex tensored with `V` vanishes on the image of
the differential. -/
@[simp]
theorem tensorε_tensorD (m : V ⊗[R] BalancedExtension Φ (⋀[R]^1 Q)) :
    tensorε H V (tensorD H V 0 m) = 0 := by
  induction m using TensorProduct.inductionOn with
  | tmul v z => rw [tensorD_tmul, tensorε_tmul, ε_d, zero_smul]
  | add m m' hm hm' => rw [map_add, map_add, hm, hm', add_zero]

variable (H V) in
/-- **The augmentation of the relative standard complex tensored with `V` composes to zero with the
differential.** -/
@[simp]
theorem tensorε_comp_tensorD : (tensorε H V).comp (tensorD H V 0) = 0 :=
  LieModuleHom.ext tensorε_tensorD

variable (H V) in
/-- The augmentation of the relative standard complex tensored with `V` is surjective. -/
theorem tensorε_surjective : Function.Surjective (tensorε H V) := fun v ↦ by
  obtain ⟨z, hz⟩ := ε_surjective R H 1
  exact ⟨v ⊗ₜ z, by rw [tensorε_tmul, hz, one_smul]⟩

variable (H V) in
/-- **The relative standard complex tensored with `V` is exact in degree zero**: the kernel of the
augmentation `V ⊗ (U(L) ⊗_{U(H)} ⋀⁰(L/H)) → V` is the image of `V ⊗ (U(L) ⊗_{U(H)} (L/H))`. This
holds for every Lie subalgebra `H` and every Lie module `V`. -/
theorem exact_tensorD_zero_tensorε : Function.Exact (tensorD H V 0) (tensorε H V) := by
  have h := lTensor_exact V (f := (d R H 0).restrictScalars R) (exact_d_zero_ε R H)
    (ε_surjective R H)
  rw [← toLinearMap_tensorD] at h
  exact h.comp_injective _ (TensorProduct.rid R V).injective (map_zero _)

section Free

variable {N : LieSubalgebra R L} [Module.Free R N] [Module.Free R H]

/-- The image of each differential of the relative standard complex is a direct summand of the
`R`-module it lies in, when `H` has a complement in `L` which is a Lie subalgebra, both free as
`R`-modules: the augmented complex is an exact complex of free modules resolving `R`. -/
private theorem isComplemented_range_d (hNH : IsCompl N.toSubmodule H.toSubmodule) (k : ℕ) :
    IsComplemented (LinearMap.range ((d R H k).restrictScalars R)) := by
  induction k with
  | zero =>
    -- The image of `d 0` is the kernel of the augmentation, a surjection onto `R`.
    rw [(exact_d_zero_ε R H).linearMap_ker_eq.symm]
    exact LinearMap.isComplemented_ker_of_surjective _ (ε_surjective R H)
  | succ k ih =>
    -- The image of `d (k + 1)` is the kernel of `d k` onto its image, a summand of a free module.
    have := free_of_isCompl H hNH k
    have := Module.Projective.of_isCompl ih.choose_spec
    rw [((exact_d hNH k).rangeRestrict (f := (d R H (k + 1)).restrictScalars R)
      (g := (d R H k).restrictScalars R)).linearMap_ker_eq.symm]
    exact LinearMap.isComplemented_ker_of_surjective _ (LinearMap.surjective_rangeRestrict _)

variable (V) in
/-- **The relative standard complex tensored with a Lie module is exact in positive degrees**, when
`H` has a complement in `L` which is a Lie subalgebra, both free as `R`-modules. No flatness of `V`
is needed: the augmented relative standard complex is split exact over `R`. -/
theorem exact_tensorD (hNH : IsCompl N.toSubmodule H.toSubmodule) (k : ℕ) :
    Function.Exact (tensorD H V (k + 1)) (tensorD H V k) := by
  set g := (d R H k).restrictScalars R
  have h := lTensor_exact V (f := (d R H (k + 1)).restrictScalars R)
    ((exact_d hNH k).rangeRestrict (g := g)) g.surjective_rangeRestrict
  -- Tensoring with `V` keeps the inclusion of the image of `d k` injective, as it is split.
  obtain ⟨p, hp⟩ := isComplemented_range_d hNH k
  have hinj : Function.Injective ((LinearMap.range g).subtype.lTensor V) :=
    Function.LeftInverse.injective (g := ((LinearMap.range g).projectionOnto p hp).lTensor V)
      fun x ↦ by
        rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp,
          show (LinearMap.range g).projectionOnto p hp ∘ₗ (LinearMap.range g).subtype = .id by
            ext; simp,
          LinearMap.lTensor_id, LinearMap.id_apply]
  have h' := h.comp_injective _ hinj (map_zero _)
  rwa [← LinearMap.coe_comp, ← LinearMap.lTensor_comp, LinearMap.subtype_comp_rangeRestrict,
    ← toLinearMap_tensorD, ← toLinearMap_tensorD] at h'

end Free

end TauCeti.LieAlgebra.relativeStandardComplex
