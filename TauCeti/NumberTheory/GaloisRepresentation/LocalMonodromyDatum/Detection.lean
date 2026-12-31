/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.SeparableDegree
public import TauCeti.NumberTheory.GaloisRepresentation.LocalMonodromyDatum.Purity
public import TauCeti.NumberTheory.GaloisRepresentation.LocalMonodromyDatum.Restriction
public import TauCeti.NumberTheory.GaloisRepresentation.LocalMonodromyDatum.Standard
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Map
import TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop
import TauCeti.NumberTheory.GaloisRepresentation.GrothendieckMonodromy
import TauCeti.NumberTheory.GaloisRepresentation.LocalMonodromyDatum.Frobenius
import TauCeti.NumberTheory.LocalField.Tame.RootTower

/-!
# Weight–monodromy purity is detected on highly ramified closed subgroups

Let `D` be a local monodromy datum on a profinite group `H` and `φ : G →ₜ* H` a continuous
homomorphism from a profinite group that is admissible for `D`: the image of `G` in `H ⧸ I` is open
and the tame character does not vanish on `φ⁻¹(I)`. A representation `ρ` of `H` that has a
monodromy operator `N` for `D` is weight–monodromy pure of weight `w` for `D` exactly when `ρ ∘ φ`
is for the restricted datum `D.comap φ`. Indeed `N` is still the monodromy operator of `ρ ∘ φ`, and
a Frobenius element of the restricted datum lies over the `f`-th power of the Frobenius class of
`D`, for `f` the residue index; its eigenvalues on a graded piece are Weil `q ^ f`-numbers of weight
`n` exactly when those of a Frobenius element of `D` are Weil `q`-numbers of weight `n`.

The hypothesis that `ρ` has a monodromy operator for `D` is not automatic for a representation of an
arbitrary profinite group. For the
Galois group `G_K` of a nonarchimedean local field with its standard datum, Grothendieck's monodromy
theorem provides the operator for every continuous finite-dimensional `ℓ`-adic representation. So
purity of such a representation is detected on every closed subgroup, or more generally along every
continuous homomorphism `G →ₜ* G_K`, that is admissible for the standard datum.

Here are the admissible homomorphisms that this file provides.

* The map `G_L → G_K` for an algebraic extension `L/K` of finite separable degree: a finite
  extension, separable or not, or a finite extension of the perfection of a finite extension.
* Homomorphisms whose image contains the subgroup fixing an `a`-power root tower of a uniformizer
  `π`, for `a` prime to `ℓ`, for example the map `G_L → G_K` for `L = K(π^{1/p^∞})`. The residue
  index is then `1`, and the tame character has the same image on the inertia of the restricted
  datum as on `I_K`. The extension `K(π^{1/p^∞})` has infinite ramification index and is the
  starting point of Scholze's proof of the weight–monodromy conjecture for complete intersections.

For the tower `K(π^{1/ℓ^∞})` the tame character vanishes on the inertia that remains, and the
homomorphism is not admissible.

## Main results

* `TauCeti.LocalMonodromyDatum.IsMonodromyOperator.comap`: a monodromy operator for `D` is one for
  the restricted datum.
* `TauCeti.LocalMonodromyDatum.IsMonodromyOperator.isWeightMonodromyPure_comap_iff`: purity is
  detected along an admissible homomorphism, for a representation with a monodromy operator.
* `TauCeti.LocalMonodromyDatum.exists_isMonodromyOperator_standard`: Grothendieck's monodromy
  theorem for the standard datum.
* `TauCeti.LocalMonodromyDatum.isWeightMonodromyPure_comap_standard_iff`: purity of a continuous
  `ℓ`-adic representation of `G_K` is detected along every admissible homomorphism.
* `TauCeti.LocalMonodromyDatum.isAdmissible_mapOfAlgebra`,
  `TauCeti.LocalMonodromyDatum.isAdmissible_mapOfAlgebra_of_isPurelyInseparable`: the map
  `G_L → G_K` is admissible for `L/K` of finite separable degree.
* `TauCeti.LocalMonodromyDatum.isAdmissible_standard_of_rootTower`,
  `TauCeti.LocalMonodromyDatum.residueIndex_eq_one_of_rootTower`,
  `TauCeti.LocalMonodromyDatum.range_comap_standard_tame_of_rootTower`: admissibility, residue index
  and tame character for root towers of a uniformizer.
* `TauCeti.LocalMonodromyDatum.isAdmissible_standard_mapOfAlgebra_of_adjoin_eq_top`,
  `TauCeti.LocalMonodromyDatum.residueIndex_mapOfAlgebra_eq_one_of_adjoin_eq_top`,
  `TauCeti.LocalMonodromyDatum.range_comap_standard_mapOfAlgebra_tame_of_adjoin_eq_top`: the same
  for the map `G_L → G_K` with `L = K(π^{1/a^∞})`.
* `TauCeti.LocalMonodromyDatum.not_isAdmissible_standard_of_forall_apply_eq`: a homomorphism whose
  image fixes an `ℓ`-power root tower is not admissible, and
  `TauCeti.LocalMonodromyDatum.IsMonodromyOperator.exists_isOpen_apply_eq_one_of_forall_apply_eq`:
  an open subgroup of the inertia that remains acts trivially.

## References

* P. Scholze, *Perfectoid spaces*, Publ. Math. IHÉS 116 (2012), §9, the remark after
  Conjecture 9.3 and the proof of Theorem 9.6.
-/

public section

open Module

namespace TauCeti

namespace LocalMonodromyDatum

universe u v

/-! ### Detection along an admissible homomorphism -/

section Comap

variable {ℓ : ℕ} [Fact ℓ.Prime]
  {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [T2Space H]
  [TotallyDisconnectedSpace H]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [TotallyDisconnectedSpace G] {D : LocalMonodromyDatum ℓ H} {φ : G →ₜ* H}
  {E V : Type*} [Field E] [Algebra ℚ_[ℓ] E] [AddCommGroup V] [Module E V] [Module ℚ V]
  {ρ : Representation E H V} {N : End E V}

/-- **Monodromy operators restrict**: a monodromy operator `N` of `ρ` for `D` is a monodromy
operator of `ρ ∘ φ` for the restriction of `D` along an admissible homomorphism `φ`. -/
theorem IsMonodromyOperator.comap (h : D.IsMonodromyOperator ρ N) (hφ : D.IsAdmissible φ) :
    (D.comap φ hφ).IsMonodromyOperator (ρ.comp (φ : G →* H)) N := by
  let f : (D.comap φ hφ).inertia →* D.inertia :=
    ((φ : G →* H).comp (D.comap φ hφ).inertia.subtype).codRestrict D.inertia
      fun σ ↦ (comap_inertia D φ hφ).le σ.property
  have hf : Continuous f := (φ.continuous.comp continuous_subtypeVal).subtype_mk _
  -- Both representations of the restricted inertia are `σ ↦ ρ (φ σ)`, and both functions are
  -- `σ ↦ t(φ σ)`.
  convert Representation.HasExpMonodromy.comp h hf using 2 with σ
  · rfl
  · rw [comap_tame_apply D φ hφ σ σ.property]
    rfl

variable [CharZero E] [FiniteDimensional E V] {w : ℤ}

/-- **Purity is detected along an admissible homomorphism** `φ`, for a representation `ρ` that has
a monodromy operator for `D`: `ρ ∘ φ` is weight–monodromy pure of weight `w` relative to the
restricted datum exactly when `ρ` is pure of weight `w` relative to `D`. -/
theorem IsMonodromyOperator.isWeightMonodromyPure_comap_iff (h : D.IsMonodromyOperator ρ N)
    (hφ : D.IsAdmissible φ) :
    (D.comap φ hφ).IsWeightMonodromyPure (ρ.comp (φ : G →* H)) w ↔
      D.IsWeightMonodromyPure ρ w := by
  obtain ⟨Φ, hΦ⟩ := D.frobenius_nonempty
  obtain ⟨Ψ, hΨ⟩ := (D.comap φ hφ).frobenius_nonempty
  rw [isWeightMonodromyPure_iff_of_isMonodromyOperator_of_mem_frobenius h hΦ,
    isWeightMonodromyPure_iff_of_isMonodromyOperator_of_mem_frobenius (h.comap hφ) hΨ, comap_q,
    Nat.cast_pow]
  exact h.isGradedPure_iff_of_coe_eq_frobClass_pow hφ.residueIndex_pos.ne' hΦ
    ((mem_comap_frobenius D φ hφ).1 hΨ)

/-- **Purity restricts along an admissible homomorphism.** The converse holds when `ρ` has a
monodromy operator for `D` (`IsMonodromyOperator.isWeightMonodromyPure_comap_iff`). -/
theorem IsWeightMonodromyPure.comap (h : D.IsWeightMonodromyPure ρ w) (hφ : D.IsAdmissible φ) :
    (D.comap φ hφ).IsWeightMonodromyPure (ρ.comp (φ : G →* H)) w :=
  have ⟨_, hN, _⟩ := isWeightMonodromyPure_iff.1 h
  (hN.isWeightMonodromyPure_comap_iff hφ).2 h

end Comap

/-! ### Representations of the Galois group of a local field -/

section Standard

open _root_.ValuativeRel

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {ℓ : ℕ} [Fact ℓ.Prime] {hℓ : ℓ.Coprime (ringChar 𝓀[K])}
  {T : PadicTateTwist ℓ (AlgebraicClosure K) ≃ₗ[ℤ_[ℓ]] ℤ_[ℓ]}

section Representation

variable {E V : Type*} [NormedField E] [NormedAlgebra ℚ_[ℓ] E] [AddCommGroup V] [Module E V]
  [FiniteDimensional E V] [Module ℚ V] [TopologicalSpace V] [IsModuleTopology E V]
  {ρ : Representation E (Field.absoluteGaloisGroup K) V}

variable (hℓ T) in
/-- **Grothendieck's monodromy theorem for the standard datum**: every continuous representation
of `G_K` on a finite-dimensional vector space over a normed extension of `ℚ_ℓ` has a monodromy
operator for the standard local monodromy datum. -/
theorem exists_isMonodromyOperator_standard (hρ : ∀ v, Continuous (ρ · v)) :
    ∃ N : End E V, (standard K hℓ T).IsMonodromyOperator ρ N := by
  obtain ⟨N, hN⟩ := exists_hasExpMonodromy_inertiaSubgroup hℓ T hρ
  refine ⟨N, ?_⟩
  -- The inertia of the standard datum is `I_K`, and its tame character is the tame coordinate.
  convert hN.comp (φ := Subgroup.inclusion (standard_inertia K hℓ T).le)
    (continuous_inclusion (standard_inertia K hℓ T).le) using 2 with σ
  · rfl
  · rw [toAdd_standard_tame]
    rfl

variable [CharZero E] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  {φ : G →ₜ* Field.absoluteGaloisGroup K} {w : ℤ}

/-- **Weight–monodromy purity is detected on highly ramified closed subgroups.** Let `ρ` be a
continuous finite-dimensional `ℓ`-adic representation of the absolute Galois group `G_K` of a
nonarchimedean local field, and let `φ : G →ₜ* G_K` be admissible for the standard datum, for
example the inclusion of a closed subgroup with open image in `G_K ⧸ I_K` on whose inertia the tame
character is not zero. Then `ρ ∘ φ` is weight–monodromy pure of weight `w` relative to the
restricted datum exactly when `ρ` is pure of weight `w` relative to the standard datum. -/
theorem isWeightMonodromyPure_comap_standard_iff (hρ : ∀ v, Continuous (ρ · v))
    (hφ : (standard K hℓ T).IsAdmissible φ) :
    ((standard K hℓ T).comap φ hφ).IsWeightMonodromyPure
        (ρ.comp (φ : G →* Field.absoluteGaloisGroup K)) w ↔
      (standard K hℓ T).IsWeightMonodromyPure ρ w :=
  have ⟨_, hN⟩ := exists_isMonodromyOperator_standard hℓ T hρ
  hN.isWeightMonodromyPure_comap_iff hφ

end Representation

/-! ### Root towers of a uniformizer -/

section RootTower

variable {G : Type v} [Group G] [TopologicalSpace G] {φ : G →ₜ* Field.absoluteGaloisGroup K}
  {π : Kˣ} {a : ℕ} {x : ℕ → AlgebraicClosure K}

/-- If the image of `φ` contains the automorphisms fixing an `a`-power root tower of a uniformizer,
with `a` prime to `ℓ`, it meets every coset of inertia. -/
private theorem residueRange_eq_top_of_rootTower (hπ : IsUniformizer K π) (ha : a.Coprime ℓ)
    (hx0 : x 0 = algebraMap K (AlgebraicClosure K) π) (hx : ∀ n, x (n + 1) ^ a = x n)
    (hφ : ∀ g : Gal(AlgebraicClosure K/K), (∀ n, g (x n) = x n) → g ∈ Set.range φ) :
    (standard K hℓ T).residueRange φ = ⊤ := by
  refine (Subgroup.eq_top_iff' _).2 fun y ↦ ?_
  induction y using QuotientGroup.induction_on with | H g => ?_
  -- Some `τ` in inertia moves the tower as `g` does, so `τ⁻¹ g` fixes the tower.
  let g' : Gal(AlgebraicClosure K/K) := g
  obtain ⟨τ, hτ, -, h⟩ := exists_inertiaPadicTameCharacter_eq_and_forall_apply_eq hℓ hπ ha hx0 hx
    (x' := fun n ↦ g' (x n)) (by rw [hx0, AlgEquiv.commutes])
    (fun n ↦ by rw [← map_pow, hx]) (inertiaSubgroup K).one_mem
  obtain ⟨k, hk⟩ := hφ (τ⁻¹ * g') fun n ↦ by
    rw [AlgEquiv.mul_apply, ← h, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
  -- `Field.absoluteGaloisGroup K` is `Gal(AlgebraicClosure K/K)` by definition.
  let τ' : Field.absoluteGaloisGroup K := τ
  have hk' : φ k = τ'⁻¹ * g := hk
  refine mem_residueRange.2 ⟨k, QuotientGroup.eq.2 ?_⟩
  simpa [hk', mul_assoc] using (standard K hℓ T).normal_inertia.conj_mem τ'
    ((standard_inertia K hℓ T).ge hτ) g⁻¹

/-- If the image of `φ` contains the automorphisms fixing an `a`-power root tower of a uniformizer,
with `a` prime to `ℓ`, then the tame character has the same values on `φ⁻¹(I_K)` as on `I_K`. -/
private theorem exists_tame_eq_of_rootTower (hπ : IsUniformizer K π) (ha : a.Coprime ℓ)
    (hx0 : x 0 = algebraMap K (AlgebraicClosure K) π) (hx : ∀ n, x (n + 1) ^ a = x n)
    (hφ : ∀ g : Gal(AlgebraicClosure K/K), (∀ n, g (x n) = x n) → g ∈ Set.range φ)
    (σ : (standard K hℓ T).inertia) :
    ∃ (k : G) (hk : φ k ∈ (standard K hℓ T).inertia),
      (standard K hℓ T).tame ⟨φ k, hk⟩ = (standard K hℓ T).tame σ := by
  obtain ⟨σ, hσ⟩ := σ
  have hσ' := (standard_inertia K hℓ T).le hσ
  obtain ⟨τ, hτ, hτσ, h⟩ :=
    exists_inertiaPadicTameCharacter_eq_and_forall_apply_eq hℓ hπ ha hx0 hx hx0 hx hσ'
  obtain ⟨k, rfl⟩ := hφ τ h
  refine ⟨k, (standard_inertia K hℓ T).ge hτ, Multiplicative.toAdd.injective ?_⟩
  rw [toAdd_standard_tame, toAdd_standard_tame, toAdd_inertiaTameCoordinate,
    toAdd_inertiaTameCoordinate, hτσ]

/-- **Root towers of a uniformizer are admissible.** Let `x` be an `a`-power root tower of a
uniformizer of `K`, with `a` prime to `ℓ`. A homomorphism to `G_K` whose image contains every
automorphism that fixes the tower is admissible for the standard datum. For `a` the residue
characteristic `p`, this applies to the Galois group of the Kummer tower `K(π^{1/p^∞})`. -/
theorem isAdmissible_standard_of_rootTower (hπ : IsUniformizer K π) (ha : a.Coprime ℓ)
    (hx0 : x 0 = algebraMap K (AlgebraicClosure K) π) (hx : ∀ n, x (n + 1) ^ a = x n)
    (hφ : ∀ g : Gal(AlgebraicClosure K/K), (∀ n, g (x n) = x n) → g ∈ Set.range φ) :
    (standard K hℓ T).IsAdmissible φ where
  isOpen_residueRange := by
    rw [residueRange_eq_top_of_rootTower hπ ha hx0 hx hφ]
    exact isOpen_univ
  exists_tame_ne_one := by
    obtain ⟨σ, hσ⟩ := (standard K hℓ T).exists_toAdd_tame_ne_zero
    obtain ⟨k, hk, h⟩ := exists_tame_eq_of_rootTower hπ ha hx0 hx hφ σ
    exact ⟨k, hk, fun h1 ↦ hσ (by rw [← h, h1, toAdd_one])⟩

/-- **Root towers of a uniformizer have residue index `1`**, for `a`-power root towers with `a`
prime to `ℓ`: the restriction of the standard datum has the same `q`. -/
theorem residueIndex_eq_one_of_rootTower [CompactSpace G] (hπ : IsUniformizer K π)
    (ha : a.Coprime ℓ) (hx0 : x 0 = algebraMap K (AlgebraicClosure K) π)
    (hx : ∀ n, x (n + 1) ^ a = x n)
    (hφ : ∀ g : Gal(AlgebraicClosure K/K), (∀ n, g (x n) = x n) → g ∈ Set.range φ)
    (h : (standard K hℓ T).IsAdmissible φ) : h.residueIndex = 1 := by
  rw [h.residueIndex_eq_one_iff, residueRange_eq_top_of_rootTower hπ ha hx0 hx hφ]
  exact Subgroup.mem_top _

/-- **The tame character on a root tower of a uniformizer**, for an `a`-power root tower with `a`
prime to `ℓ`, has the same values on the inertia of the restricted datum as on `I_K`. -/
theorem range_comap_standard_tame_of_rootTower [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] (hπ : IsUniformizer K π) (ha : a.Coprime ℓ)
    (hx0 : x 0 = algebraMap K (AlgebraicClosure K) π) (hx : ∀ n, x (n + 1) ^ a = x n)
    (hφ : ∀ g : Gal(AlgebraicClosure K/K), (∀ n, g (x n) = x n) → g ∈ Set.range φ)
    (h : (standard K hℓ T).IsAdmissible φ) :
    Set.range ((standard K hℓ T).comap φ h).tame = Set.range (standard K hℓ T).tame := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨k, hk⟩, rfl⟩
    exact ⟨_, (comap_tame_apply _ φ h k hk).symm⟩
  · rintro _ ⟨σ, rfl⟩
    obtain ⟨k, hk, hkσ⟩ := exists_tame_eq_of_rootTower hπ ha hx0 hx hφ σ
    exact ⟨⟨k, (comap_inertia _ φ h).ge hk⟩, (comap_tame_apply _ φ h k _).trans hkσ⟩

/-- If the image of `φ` fixes an `ℓ`-power root tower of a uniformizer, the tame character vanishes
on `φ⁻¹(I_K)`. -/
private theorem tame_eq_one_of_forall_apply_eq (hπ : IsUniformizer K π)
    (hx0 : x 0 = algebraMap K (AlgebraicClosure K) π) (hx : ∀ n, x (n + 1) ^ ℓ = x n)
    (hφ : ∀ k n, DFunLike.coe (F := Gal(AlgebraicClosure K/K)) (φ k) (x n) = x n) (k : G)
    (hk : φ k ∈ (standard K hℓ T).inertia) : (standard K hℓ T).tame ⟨φ k, hk⟩ = 1 := by
  refine Multiplicative.toAdd.injective ?_
  rw [toAdd_standard_tame, toAdd_inertiaTameCoordinate,
    (inertiaPadicTameCharacter_eq_one_iff_forall_apply_eq hπ hx0 hx _).2 (hφ k)]
  simp

/-- **The `ℓ`-power root tower is not admissible.** The tame character vanishes on every element of
inertia that fixes an `ℓ`-power root tower of a uniformizer, so a homomorphism whose image fixes the
tower is not admissible for the standard datum. -/
theorem not_isAdmissible_standard_of_forall_apply_eq (hπ : IsUniformizer K π)
    (hx0 : x 0 = algebraMap K (AlgebraicClosure K) π) (hx : ∀ n, x (n + 1) ^ ℓ = x n)
    (hφ : ∀ k n, DFunLike.coe (F := Gal(AlgebraicClosure K/K)) (φ k) (x n) = x n) :
    ¬ (standard K hℓ T).IsAdmissible φ :=
  fun ⟨_, k, hk, hne⟩ ↦ hne (tame_eq_one_of_forall_apply_eq hπ hx0 hx hφ k hk)

/-- **The `ℓ`-power root tower does not see the monodromy.** Let `ρ` be a representation of `G_K`
with a monodromy operator for the standard datum. If the image of `φ` fixes an `ℓ`-power root tower
of a uniformizer, then an open subgroup of `φ⁻¹(I_K)` acts trivially through `ρ ∘ φ`, whatever the
monodromy operator of `ρ` is. -/
theorem IsMonodromyOperator.exists_isOpen_apply_eq_one_of_forall_apply_eq {E V : Type*} [Field E]
    [Algebra ℚ_[ℓ] E] [AddCommGroup V] [Module E V] [Module ℚ V]
    {ρ : Representation E (Field.absoluteGaloisGroup K) V} {N : End E V}
    (h : (standard K hℓ T).IsMonodromyOperator ρ N) (hπ : IsUniformizer K π)
    (hx0 : x 0 = algebraMap K (AlgebraicClosure K) π) (hx : ∀ n, x (n + 1) ^ ℓ = x n)
    (hφ : ∀ k n, DFunLike.coe (F := Gal(AlgebraicClosure K/K)) (φ k) (x n) = x n) :
    ∃ U : Subgroup ((standard K hℓ T).inertia.comap (φ : G →* Field.absoluteGaloisGroup K)),
      IsOpen (U : Set ((standard K hℓ T).inertia.comap (φ : G →* Field.absoluteGaloisGroup K))) ∧
        ∀ k ∈ U, ρ (φ k) = 1 := by
  obtain ⟨U, hU, hρ⟩ := h.exists_isOpen
  let f := φ.subgroupComap (standard K hℓ T).inertia
  refine ⟨U.comap f.toMonoidHom, hU.preimage f.continuous, fun k hk ↦ ?_⟩
  have hfk : (f k : Field.absoluteGaloisGroup K) = φ k := φ.subgroupComap_apply_coe _ k
  have hk' : φ k ∈ (standard K hℓ T).inertia := hfk ▸ (f k).property
  have ht : (standard K hℓ T).tame (f k) = 1 :=
    (congrArg _ (Subtype.ext hfk)).trans (tame_eq_one_of_forall_apply_eq hπ hx0 hx hφ k hk')
  rw [← hfk, hρ (f k) hk, ht, toAdd_one, map_zero, zero_smul, IsNilpotent.exp_zero]

end RootTower

end Standard

/-! ### Extensions of the base field -/

section Extension

variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
  [Algebra (AlgebraicClosure K) (AlgebraicClosure L)]
  [IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure L)] {ℓ : ℕ} [Fact ℓ.Prime]

/-- **Extensions of finite separable degree are admissible**: if `Field.finSepDegree K L` is not
zero, which means that `L/K` is algebraic of finite separable degree, the map `G_L → G_K` is
admissible for every local monodromy datum on `G_K`, because its image is open. This applies to
every finite extension `L/K`, separable or not. -/
theorem isAdmissible_mapOfAlgebra (D : LocalMonodromyDatum ℓ (Field.absoluteGaloisGroup K))
    [NeZero (Field.finSepDegree K L)] :
    D.IsAdmissible (Field.absoluteGaloisGroup.mapOfAlgebra K L) := by
  have : Algebra.IsAlgebraic K L := by
    by_contra h
    have := Algebra.transcendental_iff_not_isAlgebraic.2 h
    exact NeZero.ne _ (Field.finSepDegree_eq_zero_of_transcendental K L)
  exact .of_isOpen_range ((isOpen_range_absoluteGaloisGroup_mapOfAlgebra_iff K L).2 (NeZero.ne _))

/-- **Finite extensions of the perfection of a finite extension are admissible**: if `F/K` is
finite, `P/F` is purely inseparable, for example the perfect closure of `F`, and `L/P` is finite,
then the map `G_L → G_K` is admissible for every local monodromy datum on `G_K`. -/
theorem isAdmissible_mapOfAlgebra_of_isPurelyInseparable
    (D : LocalMonodromyDatum ℓ (Field.absoluteGaloisGroup K)) (F P : Type*) [Field F] [Field P]
    [Algebra K F] [Algebra F P] [Algebra K P] [IsScalarTower K F P] [Algebra P L]
    [IsScalarTower K P L] [FiniteDimensional K F] [IsPurelyInseparable F P]
    [FiniteDimensional P L] : D.IsAdmissible (Field.absoluteGaloisGroup.mapOfAlgebra K L) := by
  have : Algebra.IsAlgebraic K P := .trans K F P
  have : Algebra.IsAlgebraic K L := .trans K P L
  have : NeZero (Field.finSepDegree K L) := ⟨by
    rw [← Field.finSepDegree_mul_finSepDegree_of_isAlgebraic K P L,
      ← Field.finSepDegree_mul_finSepDegree_of_isAlgebraic K F P,
      IsPurelyInseparable.finSepDegree_eq_one F P, mul_one]
    exact mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
  exact isAdmissible_mapOfAlgebra D

/-- If `L/K` is generated by an `a`-power root tower of `π`, with `a ≠ 0`, then the image of `G_L`
in `G_K` contains every automorphism that fixes an `a`-power root tower of `π` in `Kᵃˡᵍ`. -/
private theorem exists_rootTower_forall_mem_range_mapOfAlgebra {π : K} {a : ℕ} {y : ℕ → L}
    (ha : a ≠ 0) (hy0 : y 0 = algebraMap K L π) (hy : ∀ n, y (n + 1) ^ a = y n)
    (htop : IntermediateField.adjoin K (Set.range y) = ⊤) :
    ∃ x : ℕ → AlgebraicClosure K, x 0 = algebraMap K (AlgebraicClosure K) π ∧
      (∀ n, x (n + 1) ^ a = x n) ∧ ∀ g : Gal(AlgebraicClosure K/K), (∀ n, g (x n) = x n) →
        g ∈ Set.range (Field.absoluteGaloisGroup.mapOfAlgebra K L) := by
  have hint (n : ℕ) : IsIntegral K (y n) := by
    induction n with
    | zero => exact hy0 ▸ isIntegral_algebraMap
    | succ n ih => exact .of_pow (Nat.pos_of_ne_zero ha) (hy n ▸ ih)
  have : Algebra.IsAlgebraic K L :=
    IntermediateField.isAlgebraic_of_adjoin_eq_top htop (Set.forall_mem_range.2 hint)
  refine ⟨fun n ↦ (algebraicClosureAlgEquiv K L).symm (algebraMap L (AlgebraicClosure L) (y n)),
    ?_, fun n ↦ ?_, fun g hg ↦ ?_⟩
  · simp only [hy0, ← IsScalarTower.algebraMap_apply, AlgEquiv.commutes]
  · simp only [← map_pow, hy]
  · exact (mem_range_absoluteGaloisGroup_mapOfAlgebra_iff_of_adjoin_eq_top K L htop).2
      (Set.forall_mem_range.2 hg)

section RootTower

open _root_.ValuativeRel

variable [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {hℓ : ℓ.Coprime (ringChar 𝓀[K])} {T : PadicTateTwist ℓ (AlgebraicClosure K) ≃ₗ[ℤ_[ℓ]] ℤ_[ℓ]}
  {π : Kˣ} {a : ℕ} {y : ℕ → L}

/-- **The tower `L = K(π^{1/a^∞})` is admissible** for the standard datum of a nonarchimedean local
field `K`, for `π` a uniformizer and `a` prime to `ℓ`: the map `G_L → G_K` is admissible. For `a`
the residue characteristic `p`, this is the Kummer tower `K(π^{1/p^∞})`. -/
theorem isAdmissible_standard_mapOfAlgebra_of_adjoin_eq_top (hπ : IsUniformizer K π)
    (ha : a.Coprime ℓ) (hy0 : y 0 = algebraMap K L π) (hy : ∀ n, y (n + 1) ^ a = y n)
    (htop : IntermediateField.adjoin K (Set.range y) = ⊤) :
    (standard K hℓ T).IsAdmissible (Field.absoluteGaloisGroup.mapOfAlgebra K L) :=
  have ⟨_, hx0, hx, h⟩ :=
    exists_rootTower_forall_mem_range_mapOfAlgebra
      (Nat.Coprime.ne_zero_of_ne_one ha.symm (Fact.out : ℓ.Prime).ne_one) hy0 hy htop
  isAdmissible_standard_of_rootTower hπ ha hx0 hx h

/-- **The tower `L = K(π^{1/a^∞})` has residue index `1`**, for `π` a uniformizer and `a` prime to
`ℓ`. -/
theorem residueIndex_mapOfAlgebra_eq_one_of_adjoin_eq_top (hπ : IsUniformizer K π)
    (ha : a.Coprime ℓ) (hy0 : y 0 = algebraMap K L π) (hy : ∀ n, y (n + 1) ^ a = y n)
    (htop : IntermediateField.adjoin K (Set.range y) = ⊤)
    (h : (standard K hℓ T).IsAdmissible (Field.absoluteGaloisGroup.mapOfAlgebra K L)) :
    h.residueIndex = 1 :=
  have ⟨_, hx0, hx, hL⟩ :=
    exists_rootTower_forall_mem_range_mapOfAlgebra
      (Nat.Coprime.ne_zero_of_ne_one ha.symm (Fact.out : ℓ.Prime).ne_one) hy0 hy htop
  residueIndex_eq_one_of_rootTower hπ ha hx0 hx hL h

/-- **The tame character on the tower `L = K(π^{1/a^∞})`**, for `π` a uniformizer and `a` prime to
`ℓ`, has the same values on the inertia of the restricted datum on `G_L` as on `I_K`. -/
theorem range_comap_standard_mapOfAlgebra_tame_of_adjoin_eq_top (hπ : IsUniformizer K π)
    (ha : a.Coprime ℓ) (hy0 : y 0 = algebraMap K L π) (hy : ∀ n, y (n + 1) ^ a = y n)
    (htop : IntermediateField.adjoin K (Set.range y) = ⊤)
    (h : (standard K hℓ T).IsAdmissible (Field.absoluteGaloisGroup.mapOfAlgebra K L)) :
    Set.range ((standard K hℓ T).comap (Field.absoluteGaloisGroup.mapOfAlgebra K L) h).tame =
      Set.range (standard K hℓ T).tame :=
  have ⟨_, hx0, hx, hL⟩ :=
    exists_rootTower_forall_mem_range_mapOfAlgebra
      (Nat.Coprime.ne_zero_of_ne_one ha.symm (Fact.out : ℓ.Prime).ne_one) hy0 hy htop
  range_comap_standard_tame_of_rootTower hπ ha hx0 hx hL h

end RootTower

end Extension

end LocalMonodromyDatum

end TauCeti
