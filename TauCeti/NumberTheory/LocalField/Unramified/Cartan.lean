/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.BruhatTits.Unramified
public import TauCeti.NumberTheory.LocalField.Unramified.Frobenius
import TauCeti.Algebra.Ring.Frobenius.Lift
import TauCeti.RingTheory.LocalRing.DifferenceEquation
import TauCeti.RingTheory.LocalRing.Frobenius.Lift

/-!
# The Iwasawa and Cartan decompositions of unramified groups

Let `E` be a nonarchimedean local field, and let `𝒪[Breve E]` be the ring of integers of its
completed maximal unramified extension, with Frobenius `φ`. Let `𝒢` be the split simply connected
Chevalley group of Dynkin type `t`, and let `σ` be a symmetry of the Dynkin diagram with graph
automorphism `γ_σ`. The unramified simply connected group of type `t` on whose Dynkin diagram the
Frobenius acts by `σ` has the group of `E`-points `G = 𝒢(Breve E)^F`, where `F = γ_σ ∘ 𝒢(φ)`, and it
has the hyperspecial subgroup `G₀ = 𝒢(𝒪[Breve E])^F`. The results of this file are stated for these
groups of fixed points. They are the decomposition `G = B(Breve E)^F G₀` and the bijection of
`G₀ \ G / G₀` with the dominant cocharacters invariant under `σ`.

The Frobenius satisfies the hypotheses of
`TauCeti.Algebra.AlgebraicGroup.Chevalley.BruhatTits.Unramified` by Lang's theorem for the additive
group and for the units of `𝒪[Breve E]`: the residue field is algebraically closed, and
`𝒪[Breve E]` is complete.

## Main results

* `TauCeti.MaxUnramifiedCompletion.surjective_sub_iterate_integerFrobenius` and
  `TauCeti.MaxUnramifiedCompletion.surjective_commutatorMap_iterate_integerFrobenius`: Lang's
  theorem for the additive group and for the units of `𝒪[Breve E]`.
* `TauCeti.DynkinType.exists_mem_borelSubgroup_mul_map_eq_of_chevalleyGraphAut_frobenius_eq`: the
  Iwasawa decomposition.
* `TauCeti.DynkinType.existsUnique_dominantCocharacters_mem_doubleCoset_of_chevalleyGraphAut_frobenius_eq`:
  the Cartan decomposition.

## References

* F. Bruhat, J. Tits, *Groupes réductifs sur un corps local. I*, Publ. Math. IHÉS 41 (1972),
  Proposition 4.4.3, p. 80.
* J. Tits, *Reductive groups over local fields*, in *Automorphic forms, representations and
  L-functions*, Proc. Sympos. Pure Math. 33, Part 1 (1979), §3.3.
* [J.-P. Serre, *Corps Locaux*][serre1968], Chapter XIII, §2.
-/

public section

open ValuativeRel

namespace TauCeti.MaxUnramifiedCompletion

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E]

/-- **Lang's theorem for the additive group of `𝒪[Breve E]`**: for `n ≠ 0`, every element of
`𝒪[Breve E]` has the form `x - σⁿ x`. -/
theorem surjective_sub_iterate_integerFrobenius {n : ℕ} (hn : n ≠ 0) :
    Function.Surjective fun x ↦ x - (integerFrobenius E : 𝒪[Breve E] →+* 𝒪[Breve E])^[n] x := by
  obtain ⟨p, f, _, _, hf, hφ⟩ := exists_residue_integerFrobenius_eq_pow E
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[E]
  have h := IsLocalRing.surjective_sum_mul_iterate
    (φ := (integerFrobenius E : 𝒪[Breve E] →+* 𝒪[Breve E])) hf hφ
    hπ.algebraMap_integer_breve.maximalIdeal_eq (by simp) {0, n}
    (fun i ↦ if i = 0 then 1 else -1) ⟨0, by simp⟩
  simpa [Finset.sum_pair hn.symm, hn, sub_eq_add_neg] using h

/-- **Lang's theorem for the units of `𝒪[Breve E]`**: for `n ≠ 0`, every unit of `𝒪[Breve E]` has
the form `x / σⁿ x` for a unit `x`. -/
theorem surjective_commutatorMap_iterate_integerFrobenius {n : ℕ} (hn : n ≠ 0) :
    Function.Surjective (MonoidHom.commutatorMap (Units.map
      ((integerFrobenius E : 𝒪[Breve E] →+* 𝒪[Breve E]) : 𝒪[Breve E] →* 𝒪[Breve E]))^[n]) := by
  obtain ⟨p, f, _, _, hf, hφ⟩ := exists_residue_integerFrobenius_eq_pow E
  intro u
  obtain ⟨x, hx⟩ := IsLocalRing.exists_units_map_eq_mul
    (φ := (integerFrobenius E : 𝒪[Breve E] →+* 𝒪[Breve E]) ^ n) (IsNoetherian.noetherian _)
    (mul_ne_zero hf hn) (fun r ↦ by
      rw [(IsLocalRing.residue 𝒪[Breve E]).map_pow_endomorphism_apply hφ, ← pow_mul]) u⁻¹
  refine ⟨x, ?_⟩
  have hval : Function.Semiconj Units.val (Units.map
      ((integerFrobenius E : 𝒪[Breve E] →+* 𝒪[Breve E]) : 𝒪[Breve E] →* 𝒪[Breve E]))
      (integerFrobenius E : 𝒪[Breve E] →+* 𝒪[Breve E]) := fun _ ↦ by
    rw [Units.coe_map, MonoidHom.coe_ofClass]
  rw [MonoidHom.commutatorMap_apply, div_eq_iff_eq_mul, ← inv_mul_eq_iff_eq_mul]
  refine Units.ext ?_
  rw [(hval.iterate_right n).eq, ← RingHom.coe_pow, hx, Units.val_mul]

variable (E) in
/-- The Frobenius of `𝒪[Breve E]` is the restriction of the Frobenius of `Breve E`. -/
private theorem frobenius_algebraMap (x : 𝒪[Breve E]) :
    (frobenius E : Breve E →+* Breve E) (algebraMap 𝒪[Breve E] (Breve E) x) =
      algebraMap 𝒪[Breve E] (Breve E) ((integerFrobenius E : 𝒪[Breve E] →+* 𝒪[Breve E]) x) := by
  simp [Algebra.algebraMap_ofSubsemiring_apply]

end TauCeti.MaxUnramifiedCompletion

namespace TauCeti.DynkinType

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E]

open MaxUnramifiedCompletion

variable {t : DynkinType} (ht : t.Valid) {σ : Equiv.Perm (Fin t.rank)}
  (hσ : σ ∈ t.diagramSymmetry)

/-- The Frobenius `γ_σ ∘ 𝒢(φ)` on the points over `A`. -/
local notation "Φ[" A ", " φ "]" => MonoidHom.comp
  (MulEquiv.toMonoidHom (chevalleyGraphAut ht hσ A))
  (GeneralLinear.IntegralPointsPresentation.map (ChevalleyDatum.pointsPresentation
    (scChevalleyDatum t ht) A) (ChevalleyDatum.pointsPresentation (scChevalleyDatum t ht) A)
    (RingHomClass.toRingHom φ))

/-- The map `𝒢(𝒪[Breve E]) → 𝒢(Breve E)`. -/
local notation "ι" => GeneralLinear.IntegralPointsPresentation.map
  (ChevalleyDatum.pointsPresentation (scChevalleyDatum t ht) 𝒪[Breve E])
  (ChevalleyDatum.pointsPresentation (scChevalleyDatum t ht) (Breve E))
  (algebraMap 𝒪[Breve E] (Breve E))

/-- **The Iwasawa decomposition of an unramified group.** Every point `g` of `𝒢(Breve E)` fixed by
`F = γ_σ ∘ 𝒢(φ)` is a product `b k` with `b` in the Borel subgroup and `k ∈ 𝒢(𝒪[Breve E])` fixed by
`F`. Then `b = g k⁻¹` is fixed by `F` too. -/
theorem exists_mem_borelSubgroup_mul_map_eq_of_chevalleyGraphAut_frobenius_eq
    {g : (t.scChevalleyDatum ht).points (Breve E)}
    (hg : Φ[Breve E, MaxUnramifiedCompletion.frobenius E] g = g) :
    ∃ b ∈ (t.scChevalleyDatum ht).borelSubgroup (Breve E),
      ∃ k, Φ[𝒪[Breve E], integerFrobenius E] k = k ∧ b * ι k = g :=
  t.exists_mem_borelSubgroup_mul_map_eq_of_chevalleyGraphAut_map_eq ht hσ (O := 𝒪[Breve E])
    (frobenius_algebraMap E) (pow_orderOf_eq_one σ)
    (surjective_sub_iterate_integerFrobenius (E := E) (orderOf_pos σ).ne')
    (surjective_commutatorMap_iterate_integerFrobenius (E := E) (orderOf_pos σ).ne') hg

/-- **The Cartan decomposition of an unramified group.** Let `π` be the image in `Breve E` of a
uniformizer of `E`. Every point of `𝒢(Breve E)` fixed by `F = γ_σ ∘ 𝒢(φ)` lies in the double coset
`G₀ T(π^l) G₀`, with `G₀ = 𝒢(𝒪[Breve E])^F`, of exactly one dominant cocharacter `l` invariant
under `σ`. -/
theorem existsUnique_dominantCocharacters_mem_doubleCoset_of_chevalleyGraphAut_frobenius_eq
    {p : 𝒪[E]} (hp : Irreducible p) {π : (Breve E)ˣ} (hπ : (π : Breve E) = algebraMap E (Breve E) p)
    {g : (t.scChevalleyDatum ht).points (Breve E)}
    (hg : Φ[Breve E, MaxUnramifiedCompletion.frobenius E] g = g) :
    ∃! l : {l // l ∈ (t.scChevalleyDatum ht).dominantCocharacters ∧ ∀ i, l (σ i) = l i},
      g ∈ DoubleCoset.doubleCoset
        ((t.scChevalleyDatum ht).torusPoints (Breve E) fun i ↦ π ^ (l : Fin t.rank → ℤ) i)
        ((fixedSubgroup Φ[𝒪[Breve E], integerFrobenius E]).map ι)
        ((fixedSubgroup Φ[𝒪[Breve E], integerFrobenius E]).map ι) :=
  t.existsUnique_dominantCocharacters_mem_doubleCoset_of_chevalleyGraphAut_map_eq ht hσ
    (frobenius_algebraMap E) hp.algebraMap_integer_breve (by simp)
    (hπ.trans (algebraMap_algebraMap_integer_breve p).symm) (pow_orderOf_eq_one σ)
    (surjective_sub_iterate_integerFrobenius (E := E) (orderOf_pos σ).ne')
    (surjective_commutatorMap_iterate_integerFrobenius (E := E) (orderOf_pos σ).ne') hg

end TauCeti.DynkinType
