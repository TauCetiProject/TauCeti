/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Unramified.Inertia.Finite
import TauCeti.Algebra.Group.Hom.Lift.Subgroup

/-!
# Factoring inertia through a finite level

Let `K` be a nonarchimedean local field with absolute Galois group `G_K` and inertia subgroup `I_K`,
and let `f` be a homomorphism out of `G_K`. Let `L` be a finite Galois subextension of `K^{alg}/K`
such that `f` is trivial on the elements of `I_K` that restrict to the identity of `L`. Then:

* The restriction of `f` to `I_K` factors uniquely through the surjection `I_K → G_0(L/K)` onto the
  zeroth lower ramification group of `L/K`
  (`MonoidHom.existsUnique_forall_mem_inertiaSubgroup_apply_eq`).
* The factored map has the same image as `I_K` (`range_eq_image_inertiaSubgroup`), and it
  intertwines conjugation by `Gal(L/K)` with conjugation by lifts in `G_K`
  (`apply_mul_apply_eq_apply_conj_mul_apply_inertiaSubgroup`).
* Every finite Galois `L' ⊇ L` has the same property (`ker_restrictNormalHom_inf_le_of_le` in
  `TauCeti.FieldTheory.Galois.FiniteLevel.Kernel`), and the factorization through `G_0(L'/K)` is
  restriction to `L` followed by the one through `G_0(L/K)`
  (`apply_eq_apply_restrictNormalHom_inclusion_inertiaSubgroup`).
* The image `f (I_K)` is finite (`finite_image_inertiaSubgroup`).

The analogous factorization of the restriction of `f` to the wild inertia subgroup, through
`G_1(L/K)`, is in `TauCeti.NumberTheory.LocalField.WildInertia.Factorization`.

## References

* J.-P. Serre, *Local Fields*, Chapter IV, §§1–2.
-/

public section

namespace TauCeti

open LocalFieldsRamification

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {H : Type*} [Monoid H] {f : Field.absoluteGaloisGroup K →* H}
  {L : FiniteGaloisIntermediateField K (AlgebraicClosure K)}

/-- **The inertial part of `f` factors through `G_0(L/K)`.** If `f` is trivial on the elements of
inertia that restrict to the identity of `L`, there is a unique homomorphism `g` out of the
lower ramification group `G_0(L/K)` with `g (σ|_L) = f σ` for every `σ ∈ I_K`. -/
theorem _root_.MonoidHom.existsUnique_forall_mem_inertiaSubgroup_apply_eq
    (f : Field.absoluteGaloisGroup K →* H)
    (hf : (AlgEquiv.restrictNormalHom L).ker ⊓ inertiaSubgroup K ≤ f.ker) :
    ∃! g : finiteGaloisLowerRamificationGroup K L 0 →* H,
      ∀ σ (hσ : σ ∈ inertiaSubgroup K),
        g ⟨AlgEquiv.restrictNormalHom L σ,
          restrictNormalHom_mem_finiteGaloisLowerRamificationGroup_zero hσ⟩ = f σ :=
  f.existsUnique_forall_mem_apply_eq _ (map_inertiaSubgroup_restrictNormalHom_finiteGalois L) hf

/-- **The inertial image is finite.** If a finite Galois subextension kills the kernel of `f` on
`I_K`, then `f` takes finitely many values on `I_K`. -/
theorem finite_image_inertiaSubgroup
    (hf : (AlgEquiv.restrictNormalHom L).ker ⊓ inertiaSubgroup K ≤ f.ker) :
    (f '' inertiaSubgroup K).Finite :=
  MonoidHom.finite_image_of_map_eq (map_inertiaSubgroup_restrictNormalHom_finiteGalois L) hf

section

variable {g : finiteGaloisLowerRamificationGroup K L 0 →* H}
  (hg : ∀ σ (hσ : σ ∈ inertiaSubgroup K),
      g ⟨AlgEquiv.restrictNormalHom L σ,
        restrictNormalHom_mem_finiteGaloisLowerRamificationGroup_zero hσ⟩ = f σ)
include hg

/-- The factorization of the inertial part of `f` through `G_0(L/K)` has the same image as `I_K`. -/
theorem range_eq_image_inertiaSubgroup : Set.range g = f '' inertiaSubgroup K :=
  MonoidHom.range_eq_image_of_map_eq (map_inertiaSubgroup_restrictNormalHom_finiteGalois L) hg

/-- **The factorization through `G_0(L/K)` is equivariant.** Conjugation by `w|_L` on `G_0(L/K)`
corresponds to conjugation by `f w`: for the factorization `g` of the inertial part of `f`, and `τ`
in `G_0(L/K)`, `f w * g τ = g (w|_L * τ * (w|_L)⁻¹) * f w`. -/
theorem apply_mul_apply_eq_apply_conj_mul_apply_inertiaSubgroup
    (w : Field.absoluteGaloisGroup K) (τ : finiteGaloisLowerRamificationGroup K L 0) :
    f w * g τ = g ⟨AlgEquiv.restrictNormalHom L w * τ * (AlgEquiv.restrictNormalHom L w)⁻¹,
      (inferInstance : (finiteGaloisLowerRamificationGroup K L 0).Normal).conj_mem _ τ.property _⟩ *
        f w :=
  MonoidHom.apply_mul_apply_eq_apply_conj_mul_apply (hS := inertiaSubgroup_normal K)
    (map_inertiaSubgroup_restrictNormalHom_finiteGalois L) hg w τ _

/-- **Change of level.** For finite Galois subextensions `L ⊆ L'`, the factorization of the inertial
part of `f` through `G_0(L'/K)` is the one through `G_0(L/K)` composed with restriction to `L`. -/
theorem apply_eq_apply_restrictNormalHom_inclusion_inertiaSubgroup
    {L' : FiniteGaloisIntermediateField K (AlgebraicClosure K)} (hLL' : L ≤ L')
    {g' : finiteGaloisLowerRamificationGroup K L' 0 →* H}
    (hg' : ∀ σ (hσ : σ ∈ inertiaSubgroup K),
      g' ⟨AlgEquiv.restrictNormalHom L' σ,
        restrictNormalHom_mem_finiteGaloisLowerRamificationGroup_zero hσ⟩ = f σ)
    (τ : finiteGaloisLowerRamificationGroup K L' 0) :
    g' τ = g ⟨(IntermediateField.inclusion
      ((FiniteGaloisIntermediateField.le_iff L L').mp hLL')).restrictNormalHom τ,
        restrictNormalHom_inclusion_mem_finiteGaloisLowerRamificationGroup_zero hLL' τ.property⟩ :=
  MonoidHom.apply_eq_apply_of_map_eq (map_inertiaSubgroup_restrictNormalHom_finiteGalois L) hg
    (map_inertiaSubgroup_restrictNormalHom_finiteGalois L') hg'
    (fun σ _ ↦ IntermediateField.restrictNormalHom_inclusion _ σ) τ _

end

end TauCeti
