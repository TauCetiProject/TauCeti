/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GaloisRepresentation.GrothendieckMonodromy
public import TauCeti.NumberTheory.LocalField.FiniteGalois
public import TauCeti.NumberTheory.LocalField.WildInertia.Basic
import TauCeti.Algebra.Group.Hom.Lift
import TauCeti.FieldTheory.Galois.FiniteLevel
import TauCeti.NumberTheory.LocalField.Unramified.Inertia.Finite

/-!
# Finite wild image

Let `K` be a nonarchimedean local field with residue characteristic `p`, absolute Galois group
`G_K`, inertia subgroup `I_K` and wild inertia subgroup `P_K`. The Swan and Artin conductors of a
representation `ρ` of `G_K` are computed from the lower ramification groups of a finite Galois
extension `L/K` through which the wild part of `ρ` factors. This file produces such an `L`.

Say that `L` **kills the wild kernel** of a homomorphism `f` out of `G_K` if `f` is trivial on the
elements of `P_K` that restrict to the identity of `L`. Then:

* A representation of `G_K`, continuous in each vector, on a finite-dimensional vector space over a
  normed extension `E` of `ℚ_ℓ` with `ℓ ≠ p`, such as a finite extension of `ℚ_ℓ` or an algebraic
  closure of `ℚ_ℓ`, is trivial on the wild elements of a neighbourhood of `1`
  (`exists_mem_nhds_forall_mem_wildInertiaSubgroup_apply_eq_one`): on a small open subgroup of
  inertia it factors through the `ℓ`-adic tame character, which is trivial on `P_K`. Hence a
  finite Galois `L` kills its wild kernel
  (`exists_ker_restrictNormalHom_inf_wildInertiaSubgroup_le_ker_of_continuous`).
* If `L` kills the wild kernel of `f`, then the restriction of `f` to `P_K` factors uniquely
  through the surjection `P_K → G_1(L/K)` onto the first lower ramification group of `L/K`
  (`existsUnique_forall_mem_wildInertiaSubgroup_apply_eq`). The factored map has the same image
  as `P_K` (`range_eq_image_wildInertiaSubgroup`), and it intertwines conjugation by `Gal(L/K)`
  with conjugation by lifts in `G_K` (`apply_mul_eq_mul_apply_of_wildInertiaSubgroup`).
* Consequently `f (P_K)` is finite and every element of it has `p`-power order
  (`finite_image_wildInertiaSubgroup`, `exists_pow_ringChar_pow_eq_one`): the image of `P_K` is a
  finite `p`-group. For the `ℓ`-adic representations above see
  `finite_image_wildInertiaSubgroup_of_continuous` and
  `exists_pow_ringChar_pow_eq_one_of_continuous`.

The same factorization holds for inertia: if `f` is trivial on the elements of `I_K` restricting to
the identity of `L`, the restriction of `f` to `I_K` factors through `I_K → G_0(L/K)`
(`existsUnique_forall_mem_inertiaSubgroup_apply_eq`). Such an `L` exists as soon as a
representation, continuous in each vector on a `T₁` module, takes finitely many values on `I_K`
(`exists_ker_restrictNormalHom_inf_inertiaSubgroup_le_ker_of_finite_image`).

## References

* D. Ulmer, *Conductors of `ℓ`-adic representations*, Proc. Amer. Math. Soc. 144 (2016),
  §§4–5.
* J.-P. Serre, *Local Fields*, Chapter IV, §§1–2, and Chapter VI, §2.
-/

public section

open Topology ValuativeRel

namespace TauCeti

open LocalFieldsRamification

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-! ### Finite-level images of inertia and wild inertia -/

section FiniteLevel

variable (L : FiniteGaloisIntermediateField K (AlgebraicClosure K))

/-- **Wild inertia maps onto `G_1(L/K)`**, for the local-field structure on a finite Galois
subextension `L` induced from `K`. -/
@[simp]
theorem map_wildInertiaSubgroup_restrictNormalHom_finiteGalois :
    (wildInertiaSubgroup K).map (AlgEquiv.restrictNormalHom L) =
      finiteGaloisLowerRamificationGroup K L 1 := by
  let := finiteIntermediateFieldValuativeRel K (AlgebraicClosure K) L.toIntermediateField
  let := finiteIntermediateFieldTopology K (AlgebraicClosure K) L.toIntermediateField
  have := finiteIntermediateField_valuativeExtension K (AlgebraicClosure K) L.toIntermediateField
  have := finiteIntermediateField_isNonarchimedeanLocalField K (AlgebraicClosure K)
    L.toIntermediateField
  rw [finiteGaloisLowerRamificationGroup_def]
  exact map_wildInertiaSubgroup_restrictNormalHom L.toIntermediateField

/-- **Inertia maps onto `G_0(L/K)`**, for the local-field structure on a finite Galois subextension
`L` induced from `K`. -/
@[simp]
theorem map_inertiaSubgroup_restrictNormalHom_finiteGalois :
    (inertiaSubgroup K).map (AlgEquiv.restrictNormalHom L) =
      finiteGaloisLowerRamificationGroup K L 0 := by
  let := finiteIntermediateFieldValuativeRel K (AlgebraicClosure K) L.toIntermediateField
  let := finiteIntermediateFieldTopology K (AlgebraicClosure K) L.toIntermediateField
  have := finiteIntermediateField_valuativeExtension K (AlgebraicClosure K) L.toIntermediateField
  have := finiteIntermediateField_isNonarchimedeanLocalField K (AlgebraicClosure K)
    L.toIntermediateField
  rw [finiteGaloisLowerRamificationGroup_def]
  exact map_inertiaSubgroup_restrictNormalHom L.toIntermediateField

variable {L}

/-- The restriction to `L` of an element of inertia lies in `G_0(L/K)`. -/
theorem restrictNormalHom_mem_finiteGaloisLowerRamificationGroup_zero
    {σ : Field.absoluteGaloisGroup K} (hσ : σ ∈ inertiaSubgroup K) :
    AlgEquiv.restrictNormalHom L σ ∈ finiteGaloisLowerRamificationGroup K L 0 := by
  rw [← map_inertiaSubgroup_restrictNormalHom_finiteGalois]
  exact ⟨σ, hσ, rfl⟩

end FiniteLevel

/-! ### Factoring through a finite level -/

section Factor

variable {H : Type*} [Monoid H] (f : Field.absoluteGaloisGroup K →* H)
  {L : FiniteGaloisIntermediateField K (AlgebraicClosure K)}

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- If `f` is trivial on the elements of a subgroup `S` of `G_K` restricting to the identity of
`L`, and `S` maps onto `T ≤ Gal(L/K)`, then `f` restricted to `S` factors uniquely through
`S → T`. -/
private theorem existsUnique_forall_mem_apply_eq {S : Subgroup (Field.absoluteGaloisGroup K)}
    {T : Subgroup Gal(L/K)} (hST : S.map (AlgEquiv.restrictNormalHom L) = T)
    (hf : (AlgEquiv.restrictNormalHom L).ker ⊓ S ≤ f.ker) :
    ∃! g : T →* H, ∀ σ (hσ : σ ∈ S),
      g ⟨AlgEquiv.restrictNormalHom L σ, hST ▸ Subgroup.mem_map_of_mem _ hσ⟩ = f σ := by
  -- The surjection `S → T` given by restriction to `L`.
  let r : S →* T := (MulEquiv.subgroupCongr hST).toMonoidHom.comp
    ((AlgEquiv.restrictNormalHom L).subgroupMap S)
  have hr (σ : S) : r σ = ⟨AlgEquiv.restrictNormalHom L (σ : Field.absoluteGaloisGroup K),
      hST ▸ Subgroup.mem_map_of_mem _ σ.property⟩ := rfl
  have hrs : Function.Surjective r :=
    (MulEquiv.subgroupCongr hST).surjective.comp
      ((AlgEquiv.restrictNormalHom L).subgroupMap_surjective S)
  have hker : r.ker ≤ (f.comp S.subtype).ker := fun σ hσ ↦ by
    have h1 : AlgEquiv.restrictNormalHom L (σ : Field.absoluteGaloisGroup K) = 1 := by
      simpa [hr, Subtype.ext_iff] using hσ
    exact hf ⟨h1, σ.property⟩
  obtain ⟨g, hg, huniq⟩ := (MonoidHom.existsUnique_comp_eq_iff_ker_le _ r hrs).2 hker
  refine ⟨g, fun σ hσ ↦ ?_, fun g' hg' ↦ huniq g' (MonoidHom.ext fun σ ↦ ?_)⟩
  · rw [← hr ⟨σ, hσ⟩, ← MonoidHom.comp_apply, hg]
    rfl
  · rw [MonoidHom.comp_apply, hr]
    exact hg' σ σ.property

/-- **The wild part of `f` factors through `G_1(L/K)`.** If `f` is trivial on the elements of
wild inertia that restrict to the identity of `L`, there is a unique homomorphism `g` from the
first lower ramification group `G_1(L/K)` with `g (σ|_L) = f σ` for every `σ ∈ P_K`. -/
theorem existsUnique_forall_mem_wildInertiaSubgroup_apply_eq
    (hf : (AlgEquiv.restrictNormalHom L).ker ⊓ wildInertiaSubgroup K ≤ f.ker) :
    ∃! g : finiteGaloisLowerRamificationGroup K L 1 →* H,
      ∀ σ (hσ : σ ∈ wildInertiaSubgroup K),
        g ⟨AlgEquiv.restrictNormalHom L σ,
        (mem_wildInertiaSubgroup_iff_forall_restrictNormal_mem_finiteGaloisLowerRamificationGroup.1
          hσ L)⟩ = f σ :=
  existsUnique_forall_mem_apply_eq f
    (map_wildInertiaSubgroup_restrictNormalHom_finiteGalois L) hf

/-- **The inertial part of `f` factors through `G_0(L/K)`.** If `f` is trivial on the elements
of inertia that restrict to the identity of `L`, there is a unique homomorphism `g` from the
inertia group `G_0(L/K)` with `g (σ|_L) = f σ` for every `σ ∈ I_K`. -/
theorem existsUnique_forall_mem_inertiaSubgroup_apply_eq
    (hf : (AlgEquiv.restrictNormalHom L).ker ⊓ inertiaSubgroup K ≤ f.ker) :
    ∃! g : finiteGaloisLowerRamificationGroup K L 0 →* H,
      ∀ σ (hσ : σ ∈ inertiaSubgroup K),
        g ⟨AlgEquiv.restrictNormalHom L σ,
          restrictNormalHom_mem_finiteGaloisLowerRamificationGroup_zero hσ⟩ = f σ :=
  existsUnique_forall_mem_apply_eq f
    (map_inertiaSubgroup_restrictNormalHom_finiteGalois L) hf

variable {f} {g : finiteGaloisLowerRamificationGroup K L 1 →* H}

/-- The factorization of the wild part of `f` through `G_1(L/K)` has the same image as `P_K`. -/
theorem range_eq_image_wildInertiaSubgroup
    (hg : ∀ σ (hσ : σ ∈ wildInertiaSubgroup K),
      g ⟨AlgEquiv.restrictNormalHom L σ,
      (mem_wildInertiaSubgroup_iff_forall_restrictNormal_mem_finiteGaloisLowerRamificationGroup.1
        hσ L)⟩ = f σ) :
    Set.range g = f '' wildInertiaSubgroup K := by
  refine Set.ext fun x ↦ ⟨?_, ?_⟩
  · rintro ⟨τ, rfl⟩
    have hτ : (τ : Gal(L/K)) ∈ (wildInertiaSubgroup K).map (AlgEquiv.restrictNormalHom L) := by
      rw [map_wildInertiaSubgroup_restrictNormalHom_finiteGalois]
      exact τ.property
    obtain ⟨σ, hσ, hστ⟩ := hτ
    exact ⟨σ, hσ, by rw [← hg σ hσ]; exact congrArg g (Subtype.ext hστ)⟩
  · rintro ⟨σ, hσ, rfl⟩
    exact ⟨_, hg σ hσ⟩

/-- **The factorization through `G_1(L/K)` is equivariant.** Conjugation by `w|_L` on `G_1(L/K)`
corresponds to conjugation by `f w`: for the factorization `g` of the wild part of `f`, and `τ` in
`G_1(L/K)`, `f w * g τ = g (w|_L * τ * (w|_L)⁻¹) * f w`. -/
theorem apply_mul_eq_mul_apply_of_wildInertiaSubgroup
    (hg : ∀ σ (hσ : σ ∈ wildInertiaSubgroup K),
      g ⟨AlgEquiv.restrictNormalHom L σ,
      (mem_wildInertiaSubgroup_iff_forall_restrictNormal_mem_finiteGaloisLowerRamificationGroup.1
        hσ L)⟩ = f σ)
    (w : Field.absoluteGaloisGroup K) (τ : finiteGaloisLowerRamificationGroup K L 1) :
    f w * g τ = g ⟨AlgEquiv.restrictNormalHom L w * τ * (AlgEquiv.restrictNormalHom L w)⁻¹,
      (inferInstance : (finiteGaloisLowerRamificationGroup K L 1).Normal).conj_mem _ τ.property _⟩ *
        f w := by
  have hτ : (τ : Gal(L/K)) ∈ (wildInertiaSubgroup K).map (AlgEquiv.restrictNormalHom L) := by
    rw [map_wildInertiaSubgroup_restrictNormalHom_finiteGalois]
    exact τ.property
  obtain ⟨σ, hσ, hστ⟩ : ∃ σ : Field.absoluteGaloisGroup K,
    σ ∈ wildInertiaSubgroup K ∧ AlgEquiv.restrictNormalHom L σ = τ := hτ
  have hconj : w * σ * w⁻¹ ∈ wildInertiaSubgroup K :=
    (wildInertiaSubgroup_normal K).conj_mem σ hσ w
  have h1 : g τ = f σ := by rw [← hg σ hσ]; exact congrArg g (Subtype.ext hστ.symm)
  have h2 : g ⟨AlgEquiv.restrictNormalHom L w * τ * (AlgEquiv.restrictNormalHom L w)⁻¹,
      (inferInstance : (finiteGaloisLowerRamificationGroup K L 1).Normal).conj_mem _ τ.property _⟩ =
        f (w * σ * w⁻¹) := by
    have hL : AlgEquiv.restrictNormalHom L (w * σ * w⁻¹) =
        AlgEquiv.restrictNormalHom L w * τ * (AlgEquiv.restrictNormalHom L w)⁻¹ := by
      -- `w * σ * w⁻¹` is formed in `Field.absoluteGaloisGroup K`, whose group structure is that
      -- of `Gal(K^{alg}/K)` only up to unfolding, so `map_mul` and `map_inv` are applied as terms.
      have h := (map_mul (AlgEquiv.restrictNormalHom L) (w * σ) w⁻¹).trans
        (congrArg (· * _) (map_mul (AlgEquiv.restrictNormalHom L) w σ))
      have hinv : AlgEquiv.restrictNormalHom L w⁻¹ = (AlgEquiv.restrictNormalHom L w)⁻¹ :=
        map_inv (AlgEquiv.restrictNormalHom L) w
      refine h.trans ?_
      rw [← hστ]
      exact congrArg (AlgEquiv.restrictNormalHom L w * AlgEquiv.restrictNormalHom L σ * ·) hinv
    rw [← hg _ hconj]
    exact congrArg g (Subtype.ext hL.symm)
  rw [h1, h2, map_mul f (w * σ), mul_assoc, ← map_mul f w⁻¹ w, inv_mul_cancel, map_one, mul_one,
    map_mul]

end Factor

/-! ### The wild image -/

section WildImage

variable {H : Type*} [Monoid H] {f : Field.absoluteGaloisGroup K →* H}
  {L : FiniteGaloisIntermediateField K (AlgebraicClosure K)}
  (hf : (AlgEquiv.restrictNormalHom L).ker ⊓ wildInertiaSubgroup K ≤ f.ker)
include hf

/-- **The wild image is finite.** If a finite Galois subextension kills the wild kernel of `f`,
then `f` takes finitely many values on `P_K`. -/
theorem finite_image_wildInertiaSubgroup : (f '' wildInertiaSubgroup K).Finite := by
  obtain ⟨g, hg, -⟩ := existsUnique_forall_mem_wildInertiaSubgroup_apply_eq f hf
  rw [← range_eq_image_wildInertiaSubgroup hg]
  exact Set.finite_range g

/-- **The wild image is a `p`-group.** If a finite Galois subextension kills the wild kernel of
`f`, then for every `σ ∈ P_K` some power `p ^ n` of the residue characteristic `p` has
`f σ ^ p ^ n = 1`. -/
theorem exists_pow_ringChar_pow_eq_one {σ : Field.absoluteGaloisGroup K}
    (hσ : σ ∈ wildInertiaSubgroup K) : ∃ n : ℕ, f σ ^ ringChar 𝓀[K] ^ n = 1 := by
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
    exact congrArg Subtype.val hn
  exact ⟨n, by
    rw [← map_pow]
    exact hf ⟨hmem, (wildInertiaSubgroup K).pow_mem hσ _⟩⟩

end WildImage

/-! ### Finite inertial image -/

section FiniteInertialImage

variable {k V : Type*} [CommSemiring k] [AddCommMonoid V] [Module k V] [TopologicalSpace V]
  [T1Space V] {ρ : Representation k (Field.absoluteGaloisGroup K) V}

/-- **Finite inertial image is seen at a finite level.** Let `ρ` be a representation of `G_K` on a
`T₁` module, continuous in each vector. If `ρ` takes finitely many values on the inertia
subgroup `I_K`, then some finite Galois subextension `L` of `K^{alg}/K` has `ρ σ = 1` for every
`σ ∈ I_K` restricting to the identity of `L`. The restriction of `ρ` to `I_K` then factors through
`G_0(L/K)` (`existsUnique_forall_mem_inertiaSubgroup_apply_eq`). -/
theorem exists_ker_restrictNormalHom_inf_inertiaSubgroup_le_ker_of_finite_image
    (hρ : ∀ v, Continuous (ρ · v)) (hfin : (ρ '' inertiaSubgroup K).Finite) :
    ∃ L : FiniteGaloisIntermediateField K (AlgebraicClosure K),
      (AlgEquiv.restrictNormalHom L).ker ⊓ inertiaSubgroup K ≤ ρ.ker := by
  -- The kernel `N` of `ρ` on `I_K` is closed, and of finite index since `ρ (I_K)` is finite, so
  -- it is open in `I_K`.
  set φ := ρ.comp (inertiaSubgroup K).subtype
  have : Finite φ.toHomUnits.range := by
    have := hfin.to_subtype
    refine Finite.of_injective (β := ρ '' inertiaSubgroup K) (fun u ↦ ⟨u.val, ?_⟩) fun u v h ↦
      Subtype.ext (Units.ext (congrArg Subtype.val h))
    obtain ⟨σ, hσ⟩ := u.property
    exact ⟨σ, σ.property, by rw [← hσ]; rfl⟩
  have hclosed : IsClosed (φ.toHomUnits.ker : Set (inertiaSubgroup K)) := by
    have hset : (φ.toHomUnits.ker : Set (inertiaSubgroup K)) = ⋂ v, (φ · v) ⁻¹' {v} := by
      ext σ
      simp only [SetLike.mem_coe, MonoidHom.ker_toHomUnits, MonoidHom.mem_ker, Set.mem_iInter,
        Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun h v ↦ by rw [h]; rfl, fun h ↦ LinearMap.ext h⟩
    rw [hset]
    exact isClosed_iInter fun v ↦
      isClosed_singleton.preimage ((hρ v).comp continuous_subtypeVal)
  have hopen := φ.toHomUnits.ker.isOpen_of_isClosed_of_finiteIndex hclosed
  rw [MonoidHom.ker_toHomUnits] at hopen
  obtain ⟨t, ht, htN⟩ := isOpen_induced_iff.1 hopen
  have h1 : (1 : Field.absoluteGaloisGroup K) ∈ t := by
    have : (1 : inertiaSubgroup K) ∈ (Subtype.val ⁻¹' t) := by rw [htN]; exact φ.ker.one_mem
    exact this
  obtain ⟨L, hL⟩ :=
    exists_ker_restrictNormalHom_subset (K := K) (L := AlgebraicClosure K) (ht.mem_nhds h1)
  refine ⟨L, fun σ ⟨hσL, hσ⟩ ↦ ?_⟩
  have hσN : (⟨σ, hσ⟩ : inertiaSubgroup K) ∈ (φ.ker : Set (inertiaSubgroup K)) := by
    rw [← htN]
    exact hL hσL
  exact hσN

end FiniteInertialImage

/-! ### `ℓ`-adic representations -/

section Adic

variable {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : ℓ.Coprime (ringChar 𝓀[K]))
  {E V : Type*} [NormedField E] [NormedAlgebra ℚ_[ℓ] E] [AddCommGroup V] [Module E V]
  [FiniteDimensional E V] [TopologicalSpace V] [IsModuleTopology E V]
  {ρ : Representation E (Field.absoluteGaloisGroup K) V}
include hℓ

/-- **Wild inertia acts trivially near the identity.** Let `ρ` be a representation of `G_K` on a
finite-dimensional vector space over a normed extension `E` of `ℚ_ℓ`, with `ℓ` different from the
residue characteristic, continuous in each vector. Some neighbourhood of `1` in `G_K` has all of
its wild inertia elements in the kernel of `ρ`. -/
theorem exists_mem_nhds_forall_mem_wildInertiaSubgroup_apply_eq_one
    (hρ : ∀ v, Continuous (ρ · v)) :
    ∃ U ∈ 𝓝 (1 : Field.absoluteGaloisGroup K), ∀ σ ∈ U, σ ∈ wildInertiaSubgroup K → ρ σ = 1 := by
  obtain ⟨J, hJo, hJ⟩ := exists_isOpen_forall_apply_eq_one_of_inertiaPadicTameCharacter_eq_one hℓ
    (ρ := ρ.comp (inertiaSubgroup K).subtype) fun v ↦ (hρ v).comp continuous_subtypeVal
  obtain ⟨t, ht, htJ⟩ := isOpen_induced_iff.1 hJo
  have h1 : (1 : Field.absoluteGaloisGroup K) ∈ t := by
    have : (1 : inertiaSubgroup K) ∈ (Subtype.val ⁻¹' t) := by rw [htJ]; exact J.one_mem
    exact this
  refine ⟨t, ht.mem_nhds h1, fun σ hσt hσ ↦ ?_⟩
  have hσI := wildInertiaSubgroup_le_inertiaSubgroup K hσ
  have : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
  have hσJ : (⟨σ, hσI⟩ : inertiaSubgroup K) ∈ (J : Set (inertiaSubgroup K)) := by
    rw [← htJ]
    exact hσt
  refine hJ ⟨σ, hσI⟩ hσJ ?_
  rw [inertiaPadicTameCharacter_apply, (inertiaTameCharacter_eq_one_iff hσI).2 hσ, map_one]

/-- **An `ℓ`-adic representation has finite wild image: a finite Galois extension kills its wild
kernel.** For `ρ` as in `exists_mem_nhds_forall_mem_wildInertiaSubgroup_apply_eq_one`, some finite
Galois subextension `L` of `K^{alg}/K` has `ρ σ = 1` for every `σ ∈ P_K` restricting to the
identity of `L`. -/
theorem exists_ker_restrictNormalHom_inf_wildInertiaSubgroup_le_ker_of_continuous
    (hρ : ∀ v, Continuous (ρ · v)) :
    ∃ L : FiniteGaloisIntermediateField K (AlgebraicClosure K),
      (AlgEquiv.restrictNormalHom L).ker ⊓ wildInertiaSubgroup K ≤ ρ.ker := by
  obtain ⟨U, hU, hUρ⟩ := exists_mem_nhds_forall_mem_wildInertiaSubgroup_apply_eq_one hℓ hρ
  obtain ⟨L, hL⟩ := exists_ker_restrictNormalHom_subset (K := K) (L := AlgebraicClosure K) hU
  exact ⟨L, fun σ ⟨hσL, hσ⟩ ↦ hUρ σ (hL hσL) hσ⟩

/-- **The wild image of an `ℓ`-adic representation is finite.** For `ρ` as in
`exists_mem_nhds_forall_mem_wildInertiaSubgroup_apply_eq_one`, `ρ (P_K)` is finite. -/
theorem finite_image_wildInertiaSubgroup_of_continuous (hρ : ∀ v, Continuous (ρ · v)) :
    (ρ '' wildInertiaSubgroup K).Finite := by
  obtain ⟨L, hL⟩ := exists_ker_restrictNormalHom_inf_wildInertiaSubgroup_le_ker_of_continuous hℓ hρ
  exact finite_image_wildInertiaSubgroup hL

/-- **The wild image of an `ℓ`-adic representation is a `p`-group.** For `ρ` as in
`exists_mem_nhds_forall_mem_wildInertiaSubgroup_apply_eq_one` and `σ ∈ P_K`, some power `p ^ n` of
the residue characteristic `p` has `ρ σ ^ p ^ n = 1`. -/
theorem exists_pow_ringChar_pow_eq_one_of_continuous (hρ : ∀ v, Continuous (ρ · v))
    {σ : Field.absoluteGaloisGroup K} (hσ : σ ∈ wildInertiaSubgroup K) :
    ∃ n : ℕ, ρ σ ^ ringChar 𝓀[K] ^ n = 1 := by
  obtain ⟨L, hL⟩ := exists_ker_restrictNormalHom_inf_wildInertiaSubgroup_le_ker_of_continuous hℓ hρ
  exact exists_pow_ringChar_pow_eq_one hL hσ

end Adic

end TauCeti
