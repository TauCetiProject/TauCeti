/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Tame.Coordinate
public import TauCeti.RepresentationTheory.Exp.Monodromy
import Mathlib.Analysis.Matrix.Normed
import TauCeti.GroupTheory.Index.PowRoot
import TauCeti.LinearAlgebra.Eigenspace.ConjugatePow
import TauCeti.NumberTheory.Padics.SmallHom
import TauCeti.NumberTheory.LocalField.Unramified.Inertia.Cyclotomic
import TauCeti.RepresentationTheory.Exp.PadicInt
import TauCeti.Topology.Algebra.Module.ModuleTopology

/-!
# Grothendieck's `ℓ`-adic monodromy theorem

Let `K` be a nonarchimedean local field and `ℓ` a prime different from its residue characteristic.
Let `E` be a normed field extension of `ℚ_ℓ`, for example a finite extension, the completion `ℂ_ℓ`
of an algebraic closure, or a complete field with infinite residue field. Let `ρ` be a continuous
representation of the absolute Galois group `G_K` on a finite-dimensional `E`-vector space `V`.
After a choice of an isomorphism `T : ℤ_ℓ(1) ≃ ℤ_ℓ`, the `ℓ`-adic tame character is a homomorphism
`t : I_K → ℤ_ℓ`.

**Theorem** (Grothendieck). There is a unique nilpotent endomorphism `N` of `V` with
`ρ σ = exp (t σ • N)` on an open subgroup of the inertia group `I_K`. It satisfies
`ρ w N ρ(w)⁻¹ = χ(w) N` for each `w ∈ G_K`, where `χ` is the `ℓ`-adic cyclotomic character.

No completeness of `E` is needed.

## The proof

On a small open subgroup of inertia the values of `ρ` are matrices close to `1`. There wild
inertia acts trivially, as it is pro-`p` with `p ≠ ℓ`, and so does the kernel of `t`, because its
image in the tame quotient consists of infinitely `ℓ`-divisible elements
(`TauCeti.NumberTheory.Padics.SmallHom`). A Frobenius element conjugates `ρ σ`, for `σ` in a small
subgroup of inertia, to its `q`-th power, so `ρ σ` is quasi-unipotent
(`Module.End.exists_pos_isNilpotent_pow_sub_one_of_mul_eq_mul_pow`). So the small subgroup of
inertia acts through its image in `ℤ_ℓ`, by quasi-unipotent operators, and
`Representation.exists_hasExpMonodromy` gives `N`.

The argument uses `ρ` only on inertia and at one Frobenius element. We state it for a representation
of `I_K` with an automorphism of `V` that intertwines it with its Frobenius conjugate
(`TauCeti.exists_hasExpMonodromy_of_semiconjBy`), so that it also applies to the Weil group.

## Main results

* `TauCeti.exists_isOpen_forall_apply_eq_one`: an open subgroup of inertia acts through the `ℓ`-adic
  tame character.
* `TauCeti.exists_hasExpMonodromy_of_semiconjBy`: existence of the monodromy operator for a
  representation of inertia with a Frobenius intertwiner.
* `TauCeti.exists_hasExpMonodromy_inertiaSubgroup`: existence of the monodromy operator.
* `Representation.HasExpMonodromy.unique_inertiaPadicTameCharacter`: its uniqueness, from the
  nonvanishing of the tame character on open subgroups of inertia
  (`TauCeti.exists_isUnit_algebraMap_inertiaPadicTameCharacter`).
* `Representation.HasExpMonodromy.comp_eq_localCyclotomicCharacter_smul_comp`: the conjugation
  relation with the cyclotomic character.
* `TauCeti.existsUnique_isNilpotent_forall_apply_eq_sum`: the theorem, with the exponential written
  as a finite sum (`Representation.hasExpMonodromy_iff_exists_isOpen_sum`).

## References

* P. Deligne, *Les constantes des équations fonctionnelles des fonctions L*, in
  *Modular functions of one variable II*, Lecture Notes in Math. 349 (1973), §8.1, Theorem 8.2 and
  §8.4.2, pp. 566-569.
-/

public section

open Filter Topology ValuativeRel

namespace TauCeti

open PadicTateTwist

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : ℓ.Coprime (ringChar 𝓀[K]))

/-! ### Small open subgroups -/

section Small

variable {A : Type*} [NormedRing A] [NormedAlgebra ℚ_[ℓ] A]

/-- Let `f` be a continuous homomorphism from `I_K` to the multiplicative monoid of a normed
`ℚ_ℓ`-algebra, with values within `1 / (4 ℓ)` of `1` on a subgroup `J`. Then `f` is trivial on
the wild inertia elements of `J`. -/
private theorem apply_eq_one_of_mem_wildInertiaSubgroup (hℓ : ℓ.Coprime (ringChar 𝓀[K]))
    {f : inertiaSubgroup K →* A} (hf : Continuous f)
    {J : Subgroup (inertiaSubgroup K)} (hJ : ∀ σ ∈ J, ‖f σ - 1‖ ≤ 1 / (4 * ℓ))
    {σ : inertiaSubgroup K} (hσJ : σ ∈ J)
    (hσ : (σ : Field.absoluteGaloisGroup K) ∈ wildInertiaSubgroup K) : f σ = 1 := by
  have : CompactSpace (wildInertiaSubgroup K) :=
    isCompact_iff_compactSpace.1 (isClosed_wildInertiaSubgroup K).isCompact
  have hlim := (isProP_wildInertiaSubgroup (K := K) (ringChar 𝓀[K])).tendsto_pow_pow ⟨σ, hσ⟩
  refine (f.comp J.subtype).apply_eq_one_of_tendsto_pow_pow (hf.comp continuous_subtypeVal) le_rfl
    (fun g ↦ hJ g g.property) hℓ.symm (x := ⟨σ, hσJ⟩) ?_
  rw [tendsto_subtype_rng] at hlim ⊢
  rw [tendsto_subtype_rng]
  simpa using hlim

/-- Let `f` be as in `apply_eq_one_of_mem_wildInertiaSubgroup`, with `J` open. Then `f` is trivial
on the elements of `J` with trivial `ℓ`-adic tame character. -/
private theorem apply_eq_one_of_inertiaPadicTameCharacter_eq_one
    {f : inertiaSubgroup K →* A} (hf : Continuous f) {J : Subgroup (inertiaSubgroup K)}
    (hJo : IsOpen (J : Set (inertiaSubgroup K))) (hJ : ∀ σ ∈ J, ‖f σ - 1‖ ≤ 1 / (4 * ℓ))
    {σ : inertiaSubgroup K} (hσJ : σ ∈ J) (hσ : inertiaPadicTameCharacter K hℓ σ = 1) :
    f σ = 1 := by
  have : CompactSpace (inertiaSubgroup K) :=
    isCompact_iff_compactSpace.1 (isClosed_inertiaSubgroup K).isCompact
  set s := (inertiaTameCharacter K).toMonoidHom with hs
  have : Finite (inertiaSubgroup K ⧸ J) := J.quotient_finite_of_isOpen hJo
  have hfin : (J.map s).FiniteIndex := ⟨ne_zero_of_dvd_ne_zero J.index_ne_zero_of_finite
    (J.index_map_dvd (inertiaTameCharacter_surjective K))⟩
  -- The tame character of `σ` has an `ℓ ^ n`-th root, also in the image of `J`.
  rw [inertiaPadicTameCharacter_apply] at hσ
  refine (f.comp J.subtype).apply_eq_one_of_forall_exists_pow (ℓ := ℓ) le_rfl
    (fun g ↦ hJ g g.property) (x := ⟨σ, hσJ⟩) fun n ↦ ?_
  obtain ⟨_, ⟨τ, hτ, rfl⟩, hτσ⟩ := (J.map s).exists_mem_pow_pow_eq (x := s σ) ⟨σ, hσJ, rfl⟩
    (PrimeToPTateModule.exists_pow_pow_eq_of_toPadicTateTwist_eq_one hσ) n
  refine ⟨⟨τ, hτ⟩, ?_⟩
  -- Two elements of `J` with the same tame character differ by a wild inertia element.
  have hwild : ((τ ^ ℓ ^ n * σ⁻¹ : inertiaSubgroup K) : Field.absoluteGaloisGroup K) ∈
      wildInertiaSubgroup K := by
    refine (inertiaTameCharacter_eq_one_iff (τ ^ ℓ ^ n * σ⁻¹).property).1 ?_
    have h : s (τ ^ ℓ ^ n * σ⁻¹) = 1 := by rw [map_mul, map_pow, map_inv, hτσ, mul_inv_cancel]
    rwa [hs, ContinuousMonoidHom.coe_toMonoidHom, MonoidHom.coe_ofClass] at h
  have h1 : f (τ ^ ℓ ^ n * σ⁻¹) = 1 := apply_eq_one_of_mem_wildInertiaSubgroup hℓ hf hJ
    (J.mul_mem (J.pow_mem hτ _) (J.inv_mem hσJ)) hwild
  calc f (τ ^ ℓ ^ n) = f (τ ^ ℓ ^ n * σ⁻¹) * f σ := by rw [← map_mul, inv_mul_cancel_right]
    _ = f σ := by rw [h1, one_mul]

end Small

variable (T : PadicTateTwist ℓ (AlgebraicClosure K) ≃ₗ[ℤ_[ℓ]] ℤ_[ℓ])

/-! ### Uniqueness of the monodromy and the conjugation relation -/

section Unique

variable {E V : Type*} [CommRing E] [Algebra ℚ_[ℓ] E]

/-- The `ℓ`-adic tame character, followed by `T : ℤ_ℓ(1) ≃ ℤ_ℓ` and the map to `E`, takes a unit
value on each open subgroup of inertia. -/
theorem exists_isUnit_algebraMap_inertiaPadicTameCharacter (J : Subgroup (inertiaSubgroup K))
    (hJ : IsOpen (J : Set (inertiaSubgroup K))) :
    ∃ σ ∈ J, IsUnit (algebraMap ℚ_[ℓ] E (T (inertiaPadicTameCharacter K hℓ σ).toAdd : ℤ_[ℓ])) := by
  obtain ⟨σ, hσ, h⟩ := exists_toAdd_inertiaTameCoordinate_ne_zero hℓ T hJ
  rw [toAdd_inertiaTameCoordinate] at h
  exact ⟨σ, hσ, (IsUnit.mk0 _ (PadicInt.coe_ne_zero.2 h)).map (algebraMap ℚ_[ℓ] E)⟩

variable [AddCommGroup V] [Module E V] [Module ℚ V]

/-- **Uniqueness of the monodromy.** A representation of the inertia group has at most one
exponential monodromy for the `ℓ`-adic tame character. -/
theorem _root_.Representation.HasExpMonodromy.unique_inertiaPadicTameCharacter
    {ρ : Representation E (inertiaSubgroup K) V} {N N' : Module.End E V}
    (hN : ρ.HasExpMonodromy
      (fun σ ↦ algebraMap ℚ_[ℓ] E (T (inertiaPadicTameCharacter K hℓ σ).toAdd : ℤ_[ℓ])) N)
    (hN' : ρ.HasExpMonodromy
      (fun σ ↦ algebraMap ℚ_[ℓ] E (T (inertiaPadicTameCharacter K hℓ σ).toAdd : ℤ_[ℓ])) N') :
    N = N' :=
  hN.unique hN' (exists_isUnit_algebraMap_inertiaPadicTameCharacter hℓ T)

/-- **The conjugation relation.** If the restriction of `ρ` to inertia has exponential monodromy `N`
for the `ℓ`-adic tame character, then `ρ w N = χ(w) N ρ w` for each `w ∈ G_K`, where `χ` is the
`ℓ`-adic cyclotomic character. -/
theorem _root_.Representation.HasExpMonodromy.comp_eq_localCyclotomicCharacter_smul_comp
    {ρ : Representation E (Field.absoluteGaloisGroup K) V} {N : Module.End E V}
    (hN : Representation.HasExpMonodromy (ρ.comp (inertiaSubgroup K).subtype)
      (fun σ ↦ algebraMap ℚ_[ℓ] E (T (inertiaPadicTameCharacter K hℓ σ).toAdd : ℤ_[ℓ])) N)
    (w : Field.absoluteGaloisGroup K) :
    ρ w ∘ₗ N = algebraMap ℚ_[ℓ] E (localCyclotomicCharacter ℓ K w : ℤ_[ℓ]) • (N ∘ₗ ρ w) := by
  rw [← LinearMap.smul_comp]
  refine hN.comp_eq_smul_comp hN (φ := (MulAut.conjNormal w).toMonoidHom) ?_ (fun σ ↦ ?_)
    fun J hJ ↦ ?_
  · exact ((continuous_const.mul continuous_subtypeVal).mul continuous_const).subtype_mk _
  · simp [← Module.End.mul_eq_comp, ← map_mul]
  · obtain ⟨σ, hσ, hu⟩ := exists_isUnit_algebraMap_inertiaPadicTameCharacter (E := E) hℓ T J hJ
    refine ⟨σ, hσ, hu, ?_⟩
    have h := congrArg (fun x : ℤ_[ℓ] ↦ algebraMap ℚ_[ℓ] E x)
      (toAdd_inertiaTameCoordinate_conjNormal hℓ T w σ)
    simpa only [PadicInt.coe_mul, map_mul, toAdd_inertiaTameCoordinate,
      MulEquiv.coe_toMonoidHom] using h

end Unique

/-! ### The monodromy theorem -/

variable {E V : Type*} [NormedField E] [NormedAlgebra ℚ_[ℓ] E] [AddCommGroup V] [Module E V]
  [FiniteDimensional E V] [TopologicalSpace V] [IsModuleTopology E V]

/-- **Inertia acts through the `ℓ`-adic tame character on a small subgroup.** Let `ρ` be a
representation of `I_K` on a finite-dimensional vector space over a normed extension of `ℚ_ℓ`,
continuous in each vector. There is an open subgroup `J` of `I_K` such that `ρ σ = 1` for each
`σ ∈ J` with trivial `ℓ`-adic tame character. -/
theorem exists_isOpen_forall_apply_eq_one {ρ : Representation E (inertiaSubgroup K) V}
    (hρ : ∀ v, Continuous (ρ · v)) :
    ∃ J : Subgroup (inertiaSubgroup K), IsOpen (J : Set (inertiaSubgroup K)) ∧
      ∀ σ ∈ J, inertiaPadicTameCharacter K hℓ σ = 1 → ρ σ = 1 := by
  classical
  have : CompactSpace (inertiaSubgroup K) :=
    isCompact_iff_compactSpace.1 (isClosed_inertiaSubgroup K).isCompact
  let b := Module.finBasis E V
  let _ : NormedRing (Matrix (Fin (Module.finrank E V)) (Fin (Module.finrank E V)) E) :=
    Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℚ_[ℓ] (Matrix (Fin (Module.finrank E V)) (Fin (Module.finrank E V)) E) :=
    Matrix.linftyOpNormedAlgebra
  let f : inertiaSubgroup K →* Matrix _ _ E :=
    (LinearMap.toMatrixAlgEquiv b).toAlgHom.toRingHom.toMonoidHom.comp ρ
  have hfρ (g) : f g = LinearMap.toMatrixAlgEquiv b (ρ g) := rfl
  have hf : Continuous f := continuous_matrix fun i j ↦ by
    simp only [hfρ, LinearMap.toMatrixAlgEquiv_apply]
    exact (IsModuleTopology.continuous_of_linearMap (b.coord i)).comp (hρ (b j))
  have hε : (0 : ℝ) < 1 / (4 * ℓ) := by
    have : (0 : ℝ) < ℓ := by exact_mod_cast (Fact.out : ℓ.Prime).pos
    positivity
  have h1 : 1 ∈ f ⁻¹' Metric.ball 1 (1 / (4 * ℓ)) := by
    rw [Set.mem_preimage, map_one]
    exact Metric.mem_ball_self hε
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (Metric.isOpen_ball.preimage hf) h1
  refine ⟨U.toSubgroup, U.isOpen', fun σ hσU hσ ↦ (LinearMap.toMatrixAlgEquiv b).injective ?_⟩
  rw [map_one]
  exact apply_eq_one_of_inertiaPadicTameCharacter_eq_one hℓ hf U.isOpen'
    (fun g hg ↦ (mem_ball_iff_norm.1 (hU hg)).le) hσU hσ

/-- **Existence in Grothendieck's monodromy theorem, for representations of inertia.** Let `ρ` be a
representation of `I_K` on a finite-dimensional vector space over a normed extension of `ℚ_ℓ`,
continuous in each vector. Suppose that an automorphism `F` of `V` intertwines `ρ` with its
conjugate by an arithmetic Frobenius lift `φ`. Then `ρ` has exponential monodromy for the `ℓ`-adic
tame character. This applies to the restriction to inertia of a representation of the Galois group
and of a representation of the Weil group. -/
theorem exists_hasExpMonodromy_of_semiconjBy [Module ℚ V]
    {ρ : Representation E (inertiaSubgroup K) V} (hρ : ∀ v, Continuous (ρ · v))
    {φ : Field.absoluteGaloisGroup K} (hφ : IsArithFrobeniusLift K φ) (F : (Module.End E V)ˣ)
    (hF : ∀ σ, SemiconjBy (F : Module.End E V) (ρ σ) (ρ (MulAut.conjNormal φ σ))) :
    ∃ N : Module.End E V, ρ.HasExpMonodromy
      (fun σ ↦ algebraMap ℚ_[ℓ] E (T (inertiaPadicTameCharacter K hℓ σ).toAdd : ℤ_[ℓ])) N := by
  have : CompactSpace (inertiaSubgroup K) :=
    isCompact_iff_compactSpace.1 (isClosed_inertiaSubgroup K).isCompact
  have := IsModuleTopology.toContinuousSMul E V
  have := IsModuleTopology.toContinuousAdd E V
  have : T2Space V := ModuleTopology.t2Space (Module.finBasis E V)
  obtain ⟨J, hJ, hJρ⟩ := exists_isOpen_forall_apply_eq_one hℓ hρ
  have hker : ∀ σ ∈ J, inertiaTameCoordinate K hℓ T σ = 1 → ρ σ = 1 := fun σ hσ h ↦
    hJρ σ hσ ((inertiaTameCoordinate_eq_one_iff hℓ T).1 h)
  have hc : Continuous (MulAut.conjNormal φ : inertiaSubgroup K ≃* inertiaSubgroup K) :=
    ((continuous_const.mul continuous_subtypeVal).mul continuous_const).subtype_mk _
  simp only [← toAdd_inertiaTameCoordinate hℓ T]
  -- Shrink `J` to the elements whose conjugate by `φ` is also in `J`.
  refine Representation.exists_hasExpMonodromy (t := inertiaTameCoordinate K hℓ T)
    (J := J ⊓ J.comap (MulAut.conjNormal φ).toMonoidHom) hρ (inertiaTameCoordinate_surjective hℓ T)
    (hJ.inter (hJ.preimage hc)) (fun σ hσ ↦ hker σ hσ.1) fun σ hσ ↦ ?_
  -- Conjugation by a Frobenius lift is the `q`-th power map modulo the kernel of `t`.
  have hτ : ρ (MulAut.conjNormal φ σ * (σ ^ Nat.card 𝓀[K])⁻¹) = 1 := by
    refine hker _ (J.mul_mem hσ.2 (J.inv_mem (J.pow_mem hσ.1 _)))
      (Multiplicative.toAdd.injective ?_)
    rw [map_mul, map_inv, map_pow, toAdd_mul, toAdd_inv, toAdd_pow,
      toAdd_inertiaTameCoordinate_conjNormal,
      hφ.coe_localCyclotomicCharacter ℓ hℓ, nsmul_eq_mul, toAdd_one,
      add_neg_cancel]
  have hpow : ρ (MulAut.conjNormal φ σ) = ρ σ ^ Nat.card 𝓀[K] := by
    rw [← inv_mul_cancel_right (MulAut.conjNormal φ σ) (σ ^ Nat.card 𝓀[K]), map_mul, hτ, one_mul,
      map_pow]
  have hrel : ρ σ * (F⁻¹ : (Module.End E V)ˣ) =
      (F⁻¹ : (Module.End E V)ˣ) * ρ σ ^ Nat.card 𝓀[K] := by
    rw [← hpow]
    exact (hF σ).units_inv_symm_left.eq.symm
  obtain ⟨m, hm, -, hnil⟩ := Module.End.exists_pos_isNilpotent_pow_sub_one_of_mul_eq_mul_pow (ρ σ)
    (Finite.one_lt_card (α := 𝓀[K])) hrel ((Module.End.isUnit_iff _).1 F⁻¹.isUnit).injective
    (ρ.apply_bijective σ).injective
  exact Units.isQuasiUnipotent_iff.2 ⟨m, hm.ne', by simpa using hnil⟩

variable {ρ : Representation E (Field.absoluteGaloisGroup K) V}

/-- **Existence in Grothendieck's monodromy theorem.** The restriction to inertia of a
representation of `G_K` on a finite-dimensional vector space over a normed extension of `ℚ_ℓ`,
continuous in each vector, has exponential monodromy for the `ℓ`-adic tame character. -/
theorem exists_hasExpMonodromy_inertiaSubgroup [Module ℚ V] (hρ : ∀ v, Continuous (ρ · v)) :
    ∃ N : Module.End E V,
      Representation.HasExpMonodromy (ρ.comp (inertiaSubgroup K).subtype)
      (fun σ ↦ algebraMap ℚ_[ℓ] E (T (inertiaPadicTameCharacter K hℓ σ).toAdd : ℤ_[ℓ])) N := by
  obtain ⟨φ, hφ⟩ := exists_isArithFrobeniusLift K
  refine exists_hasExpMonodromy_of_semiconjBy hℓ T (fun v ↦ (hρ v).comp continuous_subtypeVal) hφ
    (ρ.toHomUnits φ) fun σ ↦ ?_
  simp [SemiconjBy, ← map_mul]

/-- **Grothendieck's `ℓ`-adic monodromy theorem.** Let `K` be a nonarchimedean local field, `ℓ` a
prime different from its residue characteristic and `ρ` a representation of `G_K` on a
finite-dimensional vector space `V` over a normed extension of `ℚ_ℓ`, continuous in each vector. Fix
an isomorphism `T : ℤ_ℓ(1) ≃ ℤ_ℓ` and let `t = T ∘ t_ℓ`. There is a unique nilpotent endomorphism
`N` of `V` with `ρ w N = χ(w) N ρ w` for all `w ∈ G_K`, where `χ` is the `ℓ`-adic cyclotomic
character, and `ρ σ = ∑_{i < dim V} (t σ) ^ i / i! • N ^ i` on an open subgroup of inertia. -/
theorem existsUnique_isNilpotent_forall_apply_eq_sum (hρ : ∀ v, Continuous (ρ · v)) :
    ∃! N : Module.End E V, IsNilpotent N ∧
      (∀ w, ρ w ∘ₗ N =
        algebraMap ℚ_[ℓ] E (localCyclotomicCharacter ℓ K w : ℤ_[ℓ]) • (N ∘ₗ ρ w)) ∧
      ∃ J : Subgroup (inertiaSubgroup K), IsOpen (J : Set (inertiaSubgroup K)) ∧
        ∀ σ ∈ J, ρ (σ : Field.absoluteGaloisGroup K) =
          ∑ i ∈ Finset.range (Module.finrank E V),
            ((algebraMap ℚ_[ℓ] E (T (inertiaPadicTameCharacter K hℓ σ).toAdd : ℤ_[ℓ])) ^ i /
              (i.factorial : E)) • N ^ i := by
  let _ : Algebra ℚ E := ((algebraMap ℚ_[ℓ] E).comp (algebraMap ℚ ℚ_[ℓ])).toAlgebra
  let _ : Module ℚ V := .compHom V (algebraMap ℚ E)
  obtain ⟨N, hN⟩ := exists_hasExpMonodromy_inertiaSubgroup hℓ T hρ
  refine ⟨N, ⟨hN.isNilpotent, hN.comp_eq_localCyclotomicCharacter_smul_comp hℓ T,
    (Representation.hasExpMonodromy_iff_exists_isOpen_sum hN.isNilpotent).1 hN⟩,
    fun N' ⟨hN', _, hJ⟩ ↦ ?_⟩
  exact ((Representation.hasExpMonodromy_iff_exists_isOpen_sum
    (ρ := ρ.comp (inertiaSubgroup K).subtype) hN').2 hJ).unique_inertiaPadicTameCharacter hℓ T hN

end TauCeti
