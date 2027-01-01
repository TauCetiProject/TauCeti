/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Unramified.Inertia.Finite
public import TauCeti.NumberTheory.LocalField.WildInertia.Basic
import TauCeti.Algebra.Group.Hom.Lift.Subgroup

/-!
# Factoring inertia and wild inertia through a finite level

Let `K` be a nonarchimedean local field with residue characteristic `p`, absolute Galois group
`G_K`, inertia subgroup `I_K` and wild inertia subgroup `P_K`, and let `f` be a homomorphism out of
`G_K`. Say that a finite Galois subextension `L` of `K^{alg}/K` **kills the wild kernel** of `f` if
`f` is trivial on the elements of `P_K` that restrict to the identity of `L`. Then:

* The restriction of `f` to `P_K` factors uniquely through the surjection `P_K → G_1(L/K)` onto the
  first lower ramification group of `L/K`
  (`MonoidHom.existsUnique_forall_mem_wildInertiaSubgroup_apply_eq`).
* The factored map has the same image as `P_K` (`range_eq_image_wildInertiaSubgroup`), and it
  intertwines conjugation by `Gal(L/K)` with conjugation by lifts in `G_K`
  (`apply_mul_apply_eq_apply_conj_mul_apply_wildInertiaSubgroup`).
* Every finite Galois `L' ⊇ L` also kills the wild kernel (`ker_restrictNormalHom_inf_le_of_le` in
  `TauCeti.FieldTheory.Galois.FiniteLevel.Kernel`), and the factorization through `G_1(L'/K)` is
  restriction to `L` followed by the one through `G_1(L/K)`
  (`apply_eq_apply_restrictNormalHom_inclusion_wildInertiaSubgroup`).
* The image `f (P_K)` is finite and every element of it has `p`-power order
  (`finite_image_wildInertiaSubgroup`, `exists_pow_ringChar_pow_eq_one_of_mem_wildInertiaSubgroup`).

If `f` is trivial on the elements of `I_K` restricting to the identity of `L`, the same statements,
except the one about `p`-power orders, hold for the surjection `I_K → G_0(L/K)`, starting with
`MonoidHom.existsUnique_forall_mem_inertiaSubgroup_apply_eq`.

## References

* D. Ulmer, *Conductors of `ℓ`-adic representations*, Proc. Amer. Math. Soc. 144 (2016), §4.
* J.-P. Serre, *Local Fields*, Chapter IV, §§1–2.
-/

public section

open ValuativeRel

namespace TauCeti

open LocalFieldsRamification

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {H : Type*} [Monoid H] {f : Field.absoluteGaloisGroup K →* H}
  {L : FiniteGaloisIntermediateField K (AlgebraicClosure K)}

/-! ### Wild inertia -/

/-- **The wild part of `f` factors through `G_1(L/K)`.** If `f` is trivial on the elements of
wild inertia that restrict to the identity of `L`, there is a unique homomorphism `g` out of the
lower ramification group `G_1(L/K)` with `g (σ|_L) = f σ` for every `σ ∈ P_K`. -/
theorem _root_.MonoidHom.existsUnique_forall_mem_wildInertiaSubgroup_apply_eq
    (f : Field.absoluteGaloisGroup K →* H)
    (hf : (AlgEquiv.restrictNormalHom L).ker ⊓ wildInertiaSubgroup K ≤ f.ker) :
    ∃! g : finiteGaloisLowerRamificationGroup K L 1 →* H,
      ∀ σ (hσ : σ ∈ wildInertiaSubgroup K),
        g ⟨AlgEquiv.restrictNormalHom L σ,
          restrictNormalHom_mem_finiteGaloisLowerRamificationGroup_one hσ⟩ = f σ :=
  f.existsUnique_forall_mem_apply_eq _ (map_wildInertiaSubgroup_restrictNormalHom_finiteGalois L) hf

/-- **The wild image is finite.** If a finite Galois subextension kills the kernel of `f` on
`P_K`, then `f` takes finitely many values on `P_K`. -/
theorem finite_image_wildInertiaSubgroup
    (hf : (AlgEquiv.restrictNormalHom L).ker ⊓ wildInertiaSubgroup K ≤ f.ker) :
    (f '' wildInertiaSubgroup K).Finite :=
  MonoidHom.finite_image_of_map_eq (map_wildInertiaSubgroup_restrictNormalHom_finiteGalois L) hf

section

variable {g : finiteGaloisLowerRamificationGroup K L 1 →* H}
  (hg : ∀ σ (hσ : σ ∈ wildInertiaSubgroup K),
      g ⟨AlgEquiv.restrictNormalHom L σ,
        restrictNormalHom_mem_finiteGaloisLowerRamificationGroup_one hσ⟩ = f σ)
include hg

/-- The factorization of the wild part of `f` through `G_1(L/K)` has the same image as `P_K`. -/
theorem range_eq_image_wildInertiaSubgroup : Set.range g = f '' wildInertiaSubgroup K :=
  MonoidHom.range_eq_image_of_map_eq (map_wildInertiaSubgroup_restrictNormalHom_finiteGalois L) hg

/-- **The factorization through `G_1(L/K)` is equivariant.** Conjugation by `w|_L` on `G_1(L/K)`
corresponds to conjugation by `f w`: for the factorization `g` of the wild part of `f`, and `τ` in
`G_1(L/K)`, `f w * g τ = g (w|_L * τ * (w|_L)⁻¹) * f w`. -/
theorem apply_mul_apply_eq_apply_conj_mul_apply_wildInertiaSubgroup
    (w : Field.absoluteGaloisGroup K) (τ : finiteGaloisLowerRamificationGroup K L 1) :
    f w * g τ = g ⟨AlgEquiv.restrictNormalHom L w * τ * (AlgEquiv.restrictNormalHom L w)⁻¹,
      (inferInstance : (finiteGaloisLowerRamificationGroup K L 1).Normal).conj_mem _ τ.property _⟩ *
        f w :=
  MonoidHom.apply_mul_apply_eq_apply_conj_mul_apply (hS := wildInertiaSubgroup_normal K)
    (map_wildInertiaSubgroup_restrictNormalHom_finiteGalois L) hg w τ _

/-- **Change of level.** For finite Galois subextensions `L ⊆ L'`, the factorization of the wild
part of `f` through `G_1(L'/K)` is the one through `G_1(L/K)` composed with restriction to `L`. -/
theorem apply_eq_apply_restrictNormalHom_inclusion_wildInertiaSubgroup
    {L' : FiniteGaloisIntermediateField K (AlgebraicClosure K)} (hLL' : L ≤ L')
    {g' : finiteGaloisLowerRamificationGroup K L' 1 →* H}
    (hg' : ∀ σ (hσ : σ ∈ wildInertiaSubgroup K),
      g' ⟨AlgEquiv.restrictNormalHom L' σ,
        restrictNormalHom_mem_finiteGaloisLowerRamificationGroup_one hσ⟩ = f σ)
    (τ : finiteGaloisLowerRamificationGroup K L' 1) :
    g' τ = g ⟨(IntermediateField.inclusion
      ((FiniteGaloisIntermediateField.le_iff L L').mp hLL')).restrictNormalHom τ,
        restrictNormalHom_inclusion_mem_finiteGaloisLowerRamificationGroup_one hLL' τ.property⟩ :=
  MonoidHom.apply_eq_apply_of_map_eq (map_wildInertiaSubgroup_restrictNormalHom_finiteGalois L) hg
    (map_wildInertiaSubgroup_restrictNormalHom_finiteGalois L') hg'
    (fun σ _ ↦ IntermediateField.restrictNormalHom_inclusion _ σ) τ _

end

/-- **The wild image is a `p`-group.** If a finite Galois subextension kills the wild kernel of
`f`, then for every `σ ∈ P_K` some power `p ^ n` of the residue characteristic `p` has
`f σ ^ p ^ n = 1`. -/
theorem exists_pow_ringChar_pow_eq_one_of_mem_wildInertiaSubgroup
    (hf : (AlgEquiv.restrictNormalHom L).ker ⊓ wildInertiaSubgroup K ≤ f.ker)
    {σ : Field.absoluteGaloisGroup K} (hσ : σ ∈ wildInertiaSubgroup K) :
    ∃ n : ℕ, f σ ^ ringChar 𝓀[K] ^ n = 1 := by
  -- `P_K` is pro-`p`, so its image in the finite quotient of `G_K` by the kernel of restriction
  -- to `L` is a `p`-group.
  let U : OpenNormalSubgroup (Field.absoluteGaloisGroup K) :=
    { toSubgroup := (AlgEquiv.restrictNormalHom L).ker
      isOpen' := (isOpen_discrete {1}).preimage
        (InfiniteGalois.restrictNormalHom_continuous L.toIntermediateField)
      isNormal' := MonoidHom.normal_ker _ }
  obtain ⟨n, hn⟩ := (isProP_wildInertiaSubgroup K (ringChar 𝓀[K])).isPGroup_map_mk' U
    ⟨_, σ, hσ, rfl⟩
  have := U.isNormal'
  have hmem : σ ^ ringChar 𝓀[K] ^ n ∈ U.toSubgroup := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]
    simpa using congrArg Subtype.val hn
  exact ⟨n, by
    rw [← map_pow]
    exact hf ⟨hmem, (wildInertiaSubgroup K).pow_mem hσ _⟩⟩

/-! ### Inertia -/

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
