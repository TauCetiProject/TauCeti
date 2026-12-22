/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Character
public import TauCeti.NumberTheory.LocalField.Tame.PadicCharacter
public import TauCeti.RepresentationTheory.Exp.Monodromy
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Eigenspace.Zero
import TauCeti.GroupTheory.Index.PowRoot
import TauCeti.LinearAlgebra.End.Exp
import TauCeti.LinearAlgebra.Eigenspace.ConjugatePow
import TauCeti.NumberTheory.Padics.SmallHom
import TauCeti.RepresentationTheory.Exp.PadicInt
import TauCeti.Topology.Algebra.Module.AutomaticContinuity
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

On a small open normal subgroup of `G_K` the values of `ρ` are matrices close to `1`. There wild
inertia acts trivially, as it is pro-`p` with `p ≠ ℓ`, and so does the kernel of `t`, because its
image in the tame quotient consists of infinitely `ℓ`-divisible elements
(`TauCeti.NumberTheory.Padics.SmallHom`). A Frobenius element conjugates `ρ σ`, for `σ` in the small
subgroup of inertia, to its `q`-th power, so `ρ σ` is quasi-unipotent
(`Module.End.exists_pos_isNilpotent_pow_sub_one_of_mul_eq_mul_pow`). So the small subgroup of
inertia acts through its image in `ℤ_ℓ`, by quasi-unipotent operators, and
`Representation.exists_hasExpMonodromy` gives `N`.

## Main results

* `TauCeti.exists_openNormalSubgroup_forall_apply_eq_one`: on an open normal subgroup, inertia acts
  through the `ℓ`-adic tame character.
* `TauCeti.exists_hasExpMonodromy_inertiaSubgroup`: existence of the monodromy operator.
* `Representation.HasExpMonodromy.unique_inertiaPadicTameCharacter`: its uniqueness, from the
  nonvanishing of the tame character on open subgroups of inertia
  (`TauCeti.exists_isUnit_algebraMap_inertiaPadicTameCharacter`).
* `Representation.HasExpMonodromy.comp_eq_localCyclotomicCharacter_smul_comp`: the conjugation
  relation with the cyclotomic character.
* `TauCeti.existsUnique_isNilpotent_forall_apply_eq_sum`: the theorem, with the exponential written
  as a finite sum (`TauCeti.hasExpMonodromy_inertiaSubgroup_iff`).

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

/-- Let `f` be a continuous homomorphism from `G_K` to the multiplicative monoid of a normed
`ℚ_ℓ`-algebra, with values within `1 / (4 ℓ)` of `1` on a subgroup `U`. Then `f` is trivial on
the wild inertia elements of `U`. -/
private theorem apply_eq_one_of_mem_wildInertiaSubgroup (hℓ : ℓ.Coprime (ringChar 𝓀[K]))
    {f : Field.absoluteGaloisGroup K →* A} (hf : Continuous f)
    {U : Subgroup (Field.absoluteGaloisGroup K)} (hU : ∀ g ∈ U, ‖f g - 1‖ ≤ 1 / (4 * ℓ))
    {σ : Field.absoluteGaloisGroup K} (hσU : σ ∈ U) (hσ : σ ∈ wildInertiaSubgroup K) :
    f σ = 1 := by
  have : CompactSpace (wildInertiaSubgroup K) :=
    isCompact_iff_compactSpace.1 (isClosed_wildInertiaSubgroup K).isCompact
  have hlim := (isProP_wildInertiaSubgroup (K := K) (ringChar 𝓀[K])).tendsto_pow_pow ⟨σ, hσ⟩
  refine (f.comp U.subtype).apply_eq_one_of_tendsto_pow_pow (hf.comp continuous_subtypeVal) le_rfl
    (fun g ↦ hU g g.property) hℓ.symm (x := ⟨σ, hσU⟩) ?_
  rw [tendsto_subtype_rng] at hlim ⊢
  simpa using hlim

/-- Let `f` be as in `apply_eq_one_of_mem_wildInertiaSubgroup`, with `U` open. Then `f` is trivial
on the inertia elements of `U` with trivial `ℓ`-adic tame character. -/
private theorem apply_eq_one_of_inertiaPadicTameCharacter_eq_one
    {f : Field.absoluteGaloisGroup K →* A} (hf : Continuous f)
    {U : Subgroup (Field.absoluteGaloisGroup K)}
    (hUo : IsOpen (U : Set (Field.absoluteGaloisGroup K)))
    (hU : ∀ g ∈ U, ‖f g - 1‖ ≤ 1 / (4 * ℓ)) {σ : inertiaSubgroup K}
    (hσU : (σ : Field.absoluteGaloisGroup K) ∈ U)
    (hσ : inertiaPadicTameCharacter K hℓ σ = 1) : f σ = 1 := by
  have : CompactSpace (inertiaSubgroup K) :=
    isCompact_iff_compactSpace.1 (isClosed_inertiaSubgroup K).isCompact
  set s := (inertiaTameCharacter K).toMonoidHom with hs
  let J := U.subgroupOf (inertiaSubgroup K)
  have : Finite (inertiaSubgroup K ⧸ J) :=
    J.quotient_finite_of_isOpen (hUo.preimage continuous_subtypeVal)
  have hfin : (J.map s).FiniteIndex := ⟨ne_zero_of_dvd_ne_zero J.index_ne_zero_of_finite
    (J.index_map_dvd (inertiaTameCharacter_surjective K))⟩
  -- The tame character of `σ` has an `ℓ ^ n`-th root, also in the image of `U ∩ I_K`.
  rw [inertiaPadicTameCharacter_apply] at hσ
  refine (f.comp U.subtype).apply_eq_one_of_forall_exists_pow (ℓ := ℓ) le_rfl
    (fun g ↦ hU g g.property) (x := ⟨σ, hσU⟩) fun n ↦ ?_
  obtain ⟨_, ⟨τ, hτ, rfl⟩, hτσ⟩ := (J.map s).exists_mem_pow_pow_eq (x := s σ) ⟨σ, hσU, rfl⟩
    (PrimeToPTateModule.exists_pow_pow_eq_of_toPadicTateTwist_eq_one hσ) n
  refine ⟨⟨τ, hτ⟩, ?_⟩
  -- Two elements of `U ∩ I_K` with the same tame character differ by a wild inertia element.
  have hwild : ((τ ^ ℓ ^ n * σ⁻¹ : inertiaSubgroup K) : Field.absoluteGaloisGroup K) ∈
      wildInertiaSubgroup K := by
    refine (inertiaTameCharacter_eq_one_iff (τ ^ ℓ ^ n * σ⁻¹).property).1 ?_
    have h : s (τ ^ ℓ ^ n * σ⁻¹) = 1 := by rw [map_mul, map_pow, map_inv, hτσ, mul_inv_cancel]
    rwa [hs, ContinuousMonoidHom.coe_toMonoidHom, MonoidHom.coe_ofClass] at h
  have h1 : f ((τ ^ ℓ ^ n * σ⁻¹ : inertiaSubgroup K) : Field.absoluteGaloisGroup K) = 1 :=
    apply_eq_one_of_mem_wildInertiaSubgroup hℓ hf hU
      (U.mul_mem (U.pow_mem hτ _) (U.inv_mem hσU)) hwild
  calc f ((τ : Field.absoluteGaloisGroup K) ^ ℓ ^ n)
      = f (((τ ^ ℓ ^ n * σ⁻¹ : inertiaSubgroup K) : Field.absoluteGaloisGroup K)) * f σ := by
        rw [← map_mul]; simp
    _ = f σ := by rw [h1, one_mul]

end Small

/-! ### The tame coordinate -/

variable (T : PadicTateTwist ℓ (AlgebraicClosure K) ≃ₗ[ℤ_[ℓ]] ℤ_[ℓ])

/-- The `ℓ`-adic tame character followed by an isomorphism `T : ℤ_ℓ(1) ≃ ℤ_ℓ`. -/
private noncomputable def tameCoordinate : inertiaSubgroup K →ₜ* Multiplicative ℤ_[ℓ] where
  toMonoidHom := (AddMonoidHom.toMultiplicative (T : _ →+ ℤ_[ℓ])).comp
    (inertiaPadicTameCharacter K hℓ).toMonoidHom
  continuous_toFun := by
    have : Module.Finite ℤ_[ℓ] (PadicTateTwist ℓ (AlgebraicClosure K)) :=
      Module.Finite.equiv T.symm
    exact continuous_ofAdd.comp <| T.toLinearMap.continuous_of_finite_of_compactSpace.comp <|
      continuous_toAdd.comp (inertiaPadicTameCharacter K hℓ).continuous

private theorem toAdd_tameCoordinate (σ : inertiaSubgroup K) :
    (tameCoordinate hℓ T σ).toAdd = T (inertiaPadicTameCharacter K hℓ σ).toAdd :=
  rfl

private theorem tameCoordinate_surjective : Function.Surjective (tameCoordinate hℓ T) :=
  fun y ↦ by
    obtain ⟨σ, hσ⟩ := inertiaPadicTameCharacter_surjective K hℓ (.ofAdd (T.symm y.toAdd))
    exact ⟨σ, Multiplicative.toAdd.injective <| by simp [toAdd_tameCoordinate, hσ]⟩

private theorem toAdd_tameCoordinate_conj (w : Field.absoluteGaloisGroup K)
    (σ : inertiaSubgroup K) :
    (tameCoordinate hℓ T (MulAut.conjNormal w σ)).toAdd =
      (localCyclotomicCharacter ℓ K w : ℤ_[ℓ]) * (tameCoordinate hℓ T σ).toAdd := by
  have h : MulAut.conjNormal w σ =
      ⟨w * σ * w⁻¹, (inertiaSubgroup_normal K).conj_mem σ σ.property w⟩ :=
    Subtype.ext (MulAut.conjNormal_apply w σ)
  have h' := inertiaPadicTameCharacter_conj (hℓ := hℓ) w σ.property
  rw [toAdd_tameCoordinate, h]
  refine (congrArg (fun x ↦ T (Multiplicative.toAdd x)) h').trans ?_
  refine (congrArg T (galoisRepresentation_apply_eq_smul (F := K) _ _)).trans ?_
  rw [map_smul, smul_eq_mul, toAdd_tameCoordinate, localCyclotomicCharacter_apply]

private theorem tameCoordinate_conj_of_isArithFrobeniusLift {φ : Field.absoluteGaloisGroup K}
    (hφ : IsArithFrobeniusLift K φ) (σ : inertiaSubgroup K) :
    tameCoordinate hℓ T (MulAut.conjNormal φ σ) = tameCoordinate hℓ T (σ ^ Nat.card 𝓀[K]) := by
  have h : MulAut.conjNormal φ σ =
      ⟨φ * σ * φ⁻¹, (inertiaSubgroup_normal K).conj_mem σ σ.property φ⟩ :=
    Subtype.ext (MulAut.conjNormal_apply φ σ)
  refine Multiplicative.toAdd.injective ?_
  rw [toAdd_tameCoordinate, h, toAdd_tameCoordinate, map_pow]
  exact congrArg (fun x ↦ T (Multiplicative.toAdd x))
    (hφ.inertiaPadicTameCharacter_conj (hℓ := hℓ) σ.property)

/-! ### Uniqueness of the monodromy and the conjugation relation -/

section Unique

variable {E V : Type*} [CommRing E] [Algebra ℚ_[ℓ] E]

/-- The `ℓ`-adic tame character, followed by `T : ℤ_ℓ(1) ≃ ℤ_ℓ` and the map to `E`, takes a unit
value on each open subgroup of inertia. -/
theorem exists_isUnit_algebraMap_inertiaPadicTameCharacter (J : Subgroup (inertiaSubgroup K))
    (hJ : IsOpen (J : Set (inertiaSubgroup K))) :
    ∃ σ ∈ J, IsUnit (algebraMap ℚ_[ℓ] E (T (inertiaPadicTameCharacter K hℓ σ).toAdd : ℤ_[ℓ])) := by
  have : CompactSpace (inertiaSubgroup K) :=
    isCompact_iff_compactSpace.1 (isClosed_inertiaSubgroup K).isCompact
  have : Finite (inertiaSubgroup K ⧸ J) := J.quotient_finite_of_isOpen hJ
  obtain ⟨σ, hσ⟩ := tameCoordinate_surjective hℓ T (.ofAdd 1)
  obtain ⟨n, hn, -, hσn⟩ := Subgroup.exists_pow_mem_of_index_ne_zero J.index_ne_zero_of_finite σ
  refine ⟨σ ^ n, hσn, (IsUnit.mk0 _ ?_).map (algebraMap ℚ_[ℓ] E)⟩
  rw [← toAdd_tameCoordinate, map_pow, hσ, toAdd_pow, toAdd_ofAdd, nsmul_one,
    PadicInt.coe_natCast]
  exact Nat.cast_ne_zero.2 hn.ne'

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
    have h := congrArg (fun x : ℤ_[ℓ] ↦ algebraMap ℚ_[ℓ] E x) (toAdd_tameCoordinate_conj hℓ T w σ)
    simpa only [PadicInt.coe_mul, map_mul, toAdd_tameCoordinate, MulEquiv.coe_toMonoidHom] using h

end Unique

/-- For nilpotent `N`, the restriction of `ρ` to inertia has exponential monodromy `N` for the
`ℓ`-adic tame character `t` if and only if `ρ σ = ∑_{i < dim V} (t σ) ^ i / i! • N ^ i` on an
open subgroup of inertia. -/
theorem hasExpMonodromy_inertiaSubgroup_iff {E V : Type*} [Field E] [Algebra ℚ_[ℓ] E]
    [AddCommGroup V] [Module E V] [FiniteDimensional E V] [Module ℚ V]
    {ρ : Representation E (Field.absoluteGaloisGroup K) V} {N : Module.End E V}
    (hN : IsNilpotent N) :
    Representation.HasExpMonodromy (ρ.comp (inertiaSubgroup K).subtype)
        (fun σ ↦ algebraMap ℚ_[ℓ] E (T (inertiaPadicTameCharacter K hℓ σ).toAdd : ℤ_[ℓ])) N ↔
      ∃ J : Subgroup (inertiaSubgroup K), IsOpen (J : Set (inertiaSubgroup K)) ∧
        ∀ σ ∈ J, ρ (σ : Field.absoluteGaloisGroup K) =
          ∑ i ∈ Finset.range (Module.finrank E V),
            ((algebraMap ℚ_[ℓ] E (T (inertiaPadicTameCharacter K hℓ σ).toAdd : ℤ_[ℓ])) ^ i /
              (i.factorial : E)) • N ^ i := by
  simp only [← hN.exp_smul_eq_sum_range_finrank]
  exact ⟨fun h ↦ h.exists_isOpen, fun h ↦ ⟨hN, h⟩⟩

/-! ### The monodromy theorem -/

variable {E V : Type*} [NormedField E] [NormedAlgebra ℚ_[ℓ] E] [AddCommGroup V] [Module E V]
  [FiniteDimensional E V] [TopologicalSpace V] [IsModuleTopology E V]
  {ρ : Representation E (Field.absoluteGaloisGroup K) V}

/-- **Inertia acts through the `ℓ`-adic tame character on a small subgroup.** Let `ρ` be a
representation of `G_K` on a finite-dimensional vector space over a normed extension of `ℚ_ℓ`,
continuous in each vector. There is an open normal subgroup `U` of `G_K` such that `ρ σ = 1` for
each `σ ∈ U ∩ I_K` with trivial `ℓ`-adic tame character. -/
theorem exists_openNormalSubgroup_forall_apply_eq_one (hρ : ∀ v, Continuous (ρ · v)) :
    ∃ U : OpenNormalSubgroup (Field.absoluteGaloisGroup K), ∀ σ : inertiaSubgroup K,
      (σ : Field.absoluteGaloisGroup K) ∈ U → inertiaPadicTameCharacter K hℓ σ = 1 →
        ρ σ = 1 := by
  classical
  let b := Module.finBasis E V
  let _ : NormedRing (Matrix (Fin (Module.finrank E V)) (Fin (Module.finrank E V)) E) :=
    Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℚ_[ℓ] (Matrix (Fin (Module.finrank E V)) (Fin (Module.finrank E V)) E) :=
    Matrix.linftyOpNormedAlgebra
  let f : Field.absoluteGaloisGroup K →* Matrix _ _ E :=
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
  refine ⟨U, fun σ hσU hσ ↦ (LinearMap.toMatrixAlgEquiv b).injective ?_⟩
  rw [map_one]
  exact apply_eq_one_of_inertiaPadicTameCharacter_eq_one hℓ hf U.isOpen'
    (fun g hg ↦ (mem_ball_iff_norm.1 (hU hg)).le) hσU hσ

/-- **Existence in Grothendieck's monodromy theorem.** The restriction to inertia of a
representation of `G_K` on a finite-dimensional vector space over a normed extension of `ℚ_ℓ`,
continuous in each vector, has exponential monodromy for the `ℓ`-adic tame character. -/
theorem exists_hasExpMonodromy_inertiaSubgroup [Module ℚ V] (hρ : ∀ v, Continuous (ρ · v)) :
    ∃ N : Module.End E V,
      Representation.HasExpMonodromy (ρ.comp (inertiaSubgroup K).subtype)
      (fun σ ↦ algebraMap ℚ_[ℓ] E (T (inertiaPadicTameCharacter K hℓ σ).toAdd : ℤ_[ℓ])) N := by
  have : CompactSpace (inertiaSubgroup K) :=
    isCompact_iff_compactSpace.1 (isClosed_inertiaSubgroup K).isCompact
  have := IsModuleTopology.toContinuousSMul E V
  have := IsModuleTopology.toContinuousAdd E V
  have : T2Space V := ModuleTopology.t2Space (Module.finBasis E V)
  obtain ⟨U, hU⟩ := exists_openNormalSubgroup_forall_apply_eq_one hℓ hρ
  let J := U.toSubgroup.subgroupOf (inertiaSubgroup K)
  have hker : ∀ σ ∈ J, tameCoordinate hℓ T σ = 1 → ρ σ = 1 := fun σ hσ h ↦ hU σ hσ <|
    Multiplicative.toAdd.injective <| T.injective <| by
      rw [← toAdd_tameCoordinate, h, toAdd_one, toAdd_one, map_zero]
  obtain ⟨φ, hφ⟩ := exists_isArithFrobeniusLift K
  have hcont (v : V) :
      Continuous fun σ : inertiaSubgroup K ↦ ρ (σ : Field.absoluteGaloisGroup K) v :=
    (hρ v).comp continuous_subtypeVal
  refine Representation.exists_hasExpMonodromy (t := tameCoordinate hℓ T) (J := J) hcont
    (tameCoordinate_surjective hℓ T)
    (U.isOpen'.preimage continuous_subtypeVal) hker fun σ hσ ↦ ?_
  -- Conjugation by a Frobenius lift is the `q`-th power map modulo the kernel of `t`.
  set τ : inertiaSubgroup K := MulAut.conjNormal φ σ * (σ ^ Nat.card 𝓀[K])⁻¹
  have hτ : ρ τ = 1 := hker τ (J.mul_mem (U.isNormal'.conj_mem _ hσ φ)
    (J.inv_mem (J.pow_mem hσ _))) <| by
      rw [map_mul, map_inv, tameCoordinate_conj_of_isArithFrobeniusLift hℓ T hφ, mul_inv_cancel]
  have hrel : ρ σ * ρ φ⁻¹ = ρ φ⁻¹ * ρ σ ^ Nat.card 𝓀[K] := by
    calc ρ σ * ρ φ⁻¹ = ρ φ⁻¹ * (ρ τ * ρ (σ ^ Nat.card 𝓀[K])) := by
          rw [← map_mul, ← map_mul, ← map_mul]
          congr 1
          simp [τ, mul_assoc]
      _ = ρ φ⁻¹ * ρ σ ^ Nat.card 𝓀[K] := by rw [hτ, one_mul, map_pow]
  obtain ⟨m, hm, -, hnil⟩ := Module.End.exists_pos_isNilpotent_pow_sub_one_of_mul_eq_mul_pow (ρ σ)
    (Finite.one_lt_card (α := 𝓀[K])) hrel (ρ.apply_bijective φ⁻¹).injective
    (ρ.apply_bijective σ).injective
  exact Units.isQuasiUnipotent_iff.2 ⟨m, hm.ne', by simpa using hnil⟩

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
    (hasExpMonodromy_inertiaSubgroup_iff hℓ T hN.isNilpotent).1 hN⟩, fun N' ⟨hN', _, hJ⟩ ↦ ?_⟩
  exact ((hasExpMonodromy_inertiaSubgroup_iff hℓ T hN').2 hJ).unique_inertiaPadicTameCharacter hℓ T
    hN

end TauCeti
