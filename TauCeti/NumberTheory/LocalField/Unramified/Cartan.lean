/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.BruhatTits.Unramified
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Involution
public import TauCeti.NumberTheory.LocalField.Unramified.Frobenius
public import TauCeti.RepresentationTheory.HeckeAlgebra.FunctionAlgebra
import TauCeti.Algebra.AlgebraicGroup.Chevalley.BruhatTits.Involution
import TauCeti.GroupTheory.DoubleCoset.Map

/-!
# The Iwasawa and Cartan decompositions of unramified groups

Let `E` be a nonarchimedean local field, and let `𝒪[Breve E]` be the ring of integers of its
completed maximal unramified extension, with Frobenius `φ`. Let `𝒢` be the split simply connected
Chevalley group of Dynkin type `t`, and let `σ` be a symmetry of the Dynkin diagram with graph
automorphism `γ_σ`. The unramified simply connected group of type `t` on whose Dynkin diagram the
Frobenius acts by `σ` has the group of `E`-points `G = 𝒢(Breve E)^F`, where `F = γ_σ ∘ 𝒢(φ)`, and it
has the hyperspecial subgroup `G₀ = 𝒢(𝒪[Breve E])^F`. The results of this file are stated for these
groups of fixed points: `G = B(Breve E)^F G₀`, and, for a uniformizer `π` of `E`, every point of `G`
lies in the double coset `G₀ T(π^l) G₀` of exactly one dominant cocharacter `l` invariant under `σ`.
It follows that the Chevalley involution of `𝒢(Breve E)` satisfies the condition of Gelfand's trick
for the pair `(G, G₀)`, and the Hecke algebra of this pair is commutative. The Cartan decomposition
and the commutativity are also stated for a group with a subgroup which an isomorphism identifies
with `(G, G₀)`.

The Frobenius satisfies the hypotheses of
`TauCeti.Algebra.AlgebraicGroup.Chevalley.BruhatTits.Unramified` by Lang's theorem for the additive
group and for the units of `𝒪[Breve E]`
(`TauCeti.MaxUnramifiedCompletion.surjective_sub_iterate_integerFrobenius` and
`TauCeti.MaxUnramifiedCompletion.surjective_commutatorMap_iterate_integerFrobenius`).

## Main results

* `TauCeti.DynkinType.exists_mem_borelSubgroup_mul_map_eq_of_chevalleyGraphAut_map_frobenius_eq`:
  the Iwasawa decomposition.
* `TauCeti.DynkinType.existsUnique_dominantCocharacters_mem_doubleCoset_of_chevalleyGraphAut_map_frobenius_eq`:
  the Cartan decomposition.
* `TauCeti.DynkinType.map_fixedSubgroup_chevalleyGraphAut_comp_map_integerFrobenius`:
  `G₀ = G ∩ 𝒢(𝒪[Breve E])`.
* `TauCeti.DynkinType.chevalleyGraphAut_map_frobenius_torusPoints_zpow_eq_iff`: `T(π^l)` lies in `G`
  exactly when `l` is invariant under `σ`.
* `TauCeti.DynkinType.exists_chevalleyInvolution_inv_eq_mul_mul_of_chevalleyGraphAut_map_frobenius_eq`:
  the Chevalley involution sends `g⁻¹` into `G₀ g G₀` for every `g ∈ G`.
* `TauCeti.DynkinType.existsUnique_dominantCocharacters_mem_doubleCoset_of_map_eq_map_fixedSubgroup`:
  the Cartan decomposition for a pair isomorphic to `(G, G₀)`.
* `TauCeti.DynkinType.isMulCommutative_heckeFunctionAlgebra_of_map_eq_map_fixedSubgroup`: the
  commutativity of the Hecke algebra for such a pair.

## References

* F. Bruhat, J. Tits, *Groupes réductifs sur un corps local. I*, Publ. Math. IHÉS 41 (1972),
  Proposition 4.4.3, p. 80.
* J. Tits, *Reductive groups over local fields*, in *Automorphic forms, representations and
  L-functions*, Proc. Sympos. Pure Math. 33, Part 1 (1979), §3.3.
-/

public section

open ValuativeRel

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
theorem exists_mem_borelSubgroup_mul_map_eq_of_chevalleyGraphAut_map_frobenius_eq
    {g : (t.scChevalleyDatum ht).points (Breve E)}
    (hg : Φ[Breve E, MaxUnramifiedCompletion.frobenius E] g = g) :
    ∃ b ∈ (t.scChevalleyDatum ht).borelSubgroup (Breve E),
      ∃ k, Φ[𝒪[Breve E], integerFrobenius E] k = k ∧ b * ι k = g :=
  t.exists_mem_borelSubgroup_mul_map_eq_of_chevalleyGraphAut_map_eq ht hσ (O := 𝒪[Breve E])
    (by simp [Algebra.algebraMap_ofSubsemiring_apply]) (pow_orderOf_eq_one σ)
    (surjective_sub_iterate_integerFrobenius (E := E) (orderOf_pos σ).ne')
    (surjective_commutatorMap_iterate_integerFrobenius (E := E) (orderOf_pos σ).ne') hg

/-- **The Cartan decomposition of an unramified group.** Let `π` be the image in `Breve E` of a
uniformizer of `E`. Every point of `𝒢(Breve E)` fixed by `F = γ_σ ∘ 𝒢(φ)` lies in the double coset
`G₀ T(π^l) G₀`, with `G₀ = 𝒢(𝒪[Breve E])^F`, of exactly one dominant cocharacter `l` invariant
under `σ`. -/
theorem existsUnique_dominantCocharacters_mem_doubleCoset_of_chevalleyGraphAut_map_frobenius_eq
    {p : 𝒪[E]} (hp : Irreducible p) {π : (Breve E)ˣ} (hπ : (π : Breve E) = algebraMap E (Breve E) p)
    {g : (t.scChevalleyDatum ht).points (Breve E)}
    (hg : Φ[Breve E, MaxUnramifiedCompletion.frobenius E] g = g) :
    ∃! l : {l // l ∈ (t.scChevalleyDatum ht).dominantCocharacters ∧ ∀ i, l (σ i) = l i},
      g ∈ DoubleCoset.doubleCoset
        ((t.scChevalleyDatum ht).torusPoints (Breve E) fun i ↦ π ^ (l : Fin t.rank → ℤ) i)
        ((fixedSubgroup Φ[𝒪[Breve E], integerFrobenius E]).map ι)
        ((fixedSubgroup Φ[𝒪[Breve E], integerFrobenius E]).map ι) :=
  t.existsUnique_dominantCocharacters_mem_doubleCoset_of_chevalleyGraphAut_map_eq ht hσ
    (by simp [Algebra.algebraMap_ofSubsemiring_apply]) hp.algebraMap_integer_breve (by simp)
    (hπ.trans (algebraMap_algebraMap_integer_breve p).symm) (pow_orderOf_eq_one σ)
    (surjective_sub_iterate_integerFrobenius (E := E) (orderOf_pos σ).ne')
    (surjective_commutatorMap_iterate_integerFrobenius (E := E) (orderOf_pos σ).ne') hg

/-- The integral points `G₀ = 𝒢(𝒪[Breve E])^F` of an unramified group are the points of
`G = 𝒢(Breve E)^F` which lie in `𝒢(𝒪[Breve E])`. -/
theorem map_fixedSubgroup_chevalleyGraphAut_comp_map_integerFrobenius :
    (fixedSubgroup Φ[𝒪[Breve E], integerFrobenius E]).map ι =
      (ι).range ⊓ fixedSubgroup Φ[Breve E, MaxUnramifiedCompletion.frobenius E] :=
  t.map_fixedSubgroup_chevalleyGraphAut_comp_map_of_injective ht hσ
    (by simp [Algebra.algebraMap_ofSubsemiring_apply]) Subtype.val_injective

/-- Let `π` be the image in `Breve E` of a nonunit of `𝒪[E]`. The torus point `T(π^l)` lies in the
unramified group `𝒢(Breve E)^F` exactly when the cocharacter `l` is invariant under `σ`. -/
theorem chevalleyGraphAut_map_frobenius_torusPoints_zpow_eq_iff {p : 𝒪[E]} (hp : ¬IsUnit p)
    {π : (Breve E)ˣ} (hπ : (π : Breve E) = algebraMap E (Breve E) p) (l : Fin t.rank → ℤ) :
    Φ[Breve E, MaxUnramifiedCompletion.frobenius E]
        ((t.scChevalleyDatum ht).torusPoints (Breve E) fun i ↦ π ^ l i) =
          (t.scChevalleyDatum ht).torusPoints (Breve E) (fun i ↦ π ^ l i) ↔
      ∀ i, l (σ i) = l i :=
  have := IsFractionRing.instFaithfulSMul 𝒪[Breve E] (Breve E)
  have hp' : ¬IsUnit (algebraMap 𝒪[E] 𝒪[Breve E] p) := mt (isUnit_of_map_unit _ p) hp
  t.chevalleyGraphAut_map_torusPoints_zpow_eq_iff_of_not_isUnit ht hσ
    (φ := RingHomClass.toRingHom (integerFrobenius E))
    (by simp [Algebra.algebraMap_ofSubsemiring_apply]) hp' (by simp)
    (hπ.trans (algebraMap_algebraMap_integer_breve p).symm) l

/-- **Gelfand's double coset condition for an unramified group.** For every point `g` of
`𝒢(Breve E)` fixed by `F = γ_σ ∘ 𝒢(φ)`, the Chevalley involution sends `g⁻¹` into the double coset
`G₀ g G₀`, where `G₀ = 𝒢(𝒪[Breve E])^F`. -/
theorem exists_chevalleyInvolution_inv_eq_mul_mul_of_chevalleyGraphAut_map_frobenius_eq
    {g : (t.scChevalleyDatum ht).points (Breve E)}
    (hg : Φ[Breve E, MaxUnramifiedCompletion.frobenius E] g = g) :
    ∃ a ∈ (fixedSubgroup Φ[𝒪[Breve E], integerFrobenius E]).map ι,
      ∃ b ∈ (fixedSubgroup Φ[𝒪[Breve E], integerFrobenius E]).map ι,
        (t.scChevalleyDatum ht).chevalleyInvolution (Breve E) g⁻¹ = a * g * b := by
  obtain ⟨p, hp⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[E]
  exact t.exists_chevalleyInvolution_inv_eq_mul_mul_of_chevalleyGraphAut_map_eq ht hσ
    (by simp [Algebra.algebraMap_ofSubsemiring_apply]) hp.algebraMap_integer_breve (by simp)
    (pow_orderOf_eq_one σ)
    (surjective_sub_iterate_integerFrobenius (E := E) (orderOf_pos σ).ne')
    (surjective_commutatorMap_iterate_integerFrobenius (E := E) (orderOf_pos σ).ne') hg

/-! ### Groups isomorphic to an unramified group -/

section Identification

variable {G : Type*} [Group G] {U : Subgroup G}

/-- **The Cartan decomposition of a group isomorphic to an unramified group.** Let `Ψ` be an
isomorphism of `G` with `𝒢(Breve E)^F` which carries `U` onto `G₀ = 𝒢(𝒪[Breve E])^F`, and let `π` be
the image in `Breve E` of a uniformizer of `E`. Every point of `G` lies in the double coset
`U Ψ⁻¹(T(π^l)) U` of exactly one dominant cocharacter `l` invariant under `σ`. -/
theorem existsUnique_dominantCocharacters_mem_doubleCoset_of_map_eq_map_fixedSubgroup
    (Ψ : G ≃* fixedSubgroup Φ[Breve E, MaxUnramifiedCompletion.frobenius E])
    (hU : U.map ((fixedSubgroup Φ[Breve E, MaxUnramifiedCompletion.frobenius E]).subtype.comp
      Ψ.toMonoidHom) = (fixedSubgroup Φ[𝒪[Breve E], integerFrobenius E]).map ι)
    {p : 𝒪[E]} (hp : Irreducible p) {π : (Breve E)ˣ}
    (hπ : (π : Breve E) = algebraMap E (Breve E) p) (g : G) :
    ∃! l : {l // l ∈ (t.scChevalleyDatum ht).dominantCocharacters ∧ ∀ i, l (σ i) = l i},
      g ∈ DoubleCoset.doubleCoset
        (Ψ.symm ⟨(t.scChevalleyDatum ht).torusPoints (Breve E) fun i ↦ π ^ (l : Fin t.rank → ℤ) i,
          (t.chevalleyGraphAut_map_frobenius_torusPoints_zpow_eq_iff ht hσ hp.not_isUnit hπ l).mpr
            l.property.2⟩) U U := by
  let f := (fixedSubgroup Φ[Breve E, MaxUnramifiedCompletion.frobenius E]).subtype.comp
    Ψ.toMonoidHom
  have hf : Function.Injective f := Subtype.val_injective.comp Ψ.injective
  refine (existsUnique_congr fun l ↦ ?_).mp
    (t.existsUnique_dominantCocharacters_mem_doubleCoset_of_chevalleyGraphAut_map_frobenius_eq ht hσ
      hp hπ (Ψ g).property)
  rw [← hU, ← DoubleCoset.map_mem_doubleCoset_map_iff (φ := f)
    ((f.ker_eq_bot_iff.mpr hf).trans_le bot_le)]
  simp only [f, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, Ψ.apply_symm_apply,
    Subgroup.coe_subtype]

/-- **The Hecke algebra of a group isomorphic to an unramified group is commutative.** Let `Ψ` be an
isomorphism of `G` with `𝒢(Breve E)^F` which carries `U` onto `𝒢(𝒪[Breve E])^F`. The Hecke algebra
of `(G, U)` is commutative, for every commutative semiring of coefficients. -/
theorem isMulCommutative_heckeFunctionAlgebra_of_map_eq_map_fixedSubgroup
    (Ψ : G ≃* fixedSubgroup Φ[Breve E, MaxUnramifiedCompletion.frobenius E])
    (hU : U.map ((fixedSubgroup Φ[Breve E, MaxUnramifiedCompletion.frobenius E]).subtype.comp
      Ψ.toMonoidHom) = (fixedSubgroup Φ[𝒪[Breve E], integerFrobenius E]).map ι)
    (A : Type*) [CommSemiring A] : IsMulCommutative (U.HeckeFunctionAlgebra A) := by
  let f := (fixedSubgroup Φ[Breve E, MaxUnramifiedCompletion.frobenius E]).subtype.comp
    Ψ.toMonoidHom
  have hf : Function.Injective f := Subtype.val_injective.comp Ψ.injective
  -- Transport the Chevalley involution of the fixed points to `G`.
  let τ := (t.scChevalleyDatum ht).chevalleyInvolution (Breve E)
  have hτ : (τ : _ →* _).comp Φ[Breve E, MaxUnramifiedCompletion.frobenius E] =
      Φ[Breve E, MaxUnramifiedCompletion.frobenius E].comp τ :=
    MonoidHom.ext (t.chevalleyInvolution_chevalleyGraphAut_comp_map ht hσ _)
  let θ := (Ψ.trans (fixedSubgroupCongr τ hτ)).trans Ψ.symm
  have hθ (g) : f (θ g) = τ (f g) := by
    simp only [f, θ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.trans_apply,
      Ψ.apply_symm_apply, Subgroup.coe_subtype, coe_fixedSubgroupCongr_apply]
  refine ⟨⟨Subgroup.HeckeFunctionAlgebra.commute_of_inv_mem_doubleCoset θ fun g ↦ ?_⟩⟩
  obtain ⟨a, ha, b, hb, h⟩ :=
    t.exists_chevalleyInvolution_inv_eq_mul_mul_of_chevalleyGraphAut_map_frobenius_eq ht hσ
      (Ψ g).property
  rw [← hU] at ha hb
  obtain ⟨a, ha, rfl⟩ := ha
  obtain ⟨b, hb, rfl⟩ := hb
  have hfg : f g = Ψ g := by
    simp only [f, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, Subgroup.coe_subtype]
  exact ⟨a, ha, b, hb, hf (by rw [hθ, map_inv, map_mul, map_mul, hfg]; exact h)⟩

end Identification

end TauCeti.DynkinType
