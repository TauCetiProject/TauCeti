/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Chebotarev.Density.Chebotarev
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Frobenius.Basic
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Inertia.Basic
public import TauCeti.NumberTheory.NumberField.FiniteGaloisIntermediateField
import TauCeti.NumberTheory.ArithmeticDirichletSeries.DirichletDensity.Negligible

/-!
# Density of Frobenius elements in the absolute Galois group of a number field

Let `F` be a number field, `G_F` its absolute Galois group and `O` the integral closure of `𝓞 F` in
`F^alg`. For a set `Pl` of finite places of `F`, the **Frobenius set** `frobeniusSet Pl ⊆ G_F`
(`TauCeti.GaloisRep.frobeniusSet`, defined in
`TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Frobenius.Basic`) is the set of
arithmetic Frobenius lifts (`TauCeti.GaloisRep.IsArithFrobAtIntegralPrime`) at the maximal ideals
of `O` above the places in `Pl`.

The main result is that the Frobenius set of a set of places of Dirichlet density one is dense in
`G_F` (`TauCeti.GaloisRep.dense_frobeniusSet`). It is the Chebotarev density theorem read in the
profinite group `G_F`. Every open normal subgroup of `G_F` is the fixing subgroup of a finite
Galois subextension `E` of `F^alg / F`, so a coset of it is a fibre of the restriction map
`G_F → Gal(E/F)`. At a place `v` unramified in `E` all Frobenius lifts at a maximal ideal `Q`
above `v` differ by elements of the inertia group `I_Q`, which fixes `E`; so they all restrict to
the same element of `Gal(E/F)`, an arithmetic Frobenius at the prime `Q ∩ 𝓞 E`. Conversely,
every arithmetic Frobenius at a prime of `𝓞 E` above `v` arises in this way, after moving `Q` by
an element of `G_F`. Therefore the places `v` of `Pl`, unramified in `E`, above which some `Q` has
all its Frobenius lifts in a given fibre over `τ ∈ Gal(E/F)` are the places of `Pl` in the
Chebotarev set of the conjugacy class `C` of `τ`. When `Pl` has density one they have Dirichlet
density `#C / #Gal(E/F) > 0`
(`TauCeti.GaloisRep.hasDirichletDensity_setOf_forall_isArithFrobAtIntegralPrime`), so every coset
of every open normal subgroup meets the Frobenius set.

Density is what makes Frobenius elements determine continuous objects on `G_F`: two continuous
maps from `G_F` to a Hausdorff space agreeing on `frobeniusSet Pl` agree everywhere
(`Continuous.ext_on`). This is the input from Chebotarev to the recognition of Galois
representations by their Frobenius characteristic polynomials.

## Main results

* `TauCeti.GaloisRep.mem_frobeniusPrimeSet_restrictNormalHom_iff`: a place `v` lies in the
  Chebotarev set of the class of `g|_E` exactly when it is unramified in `E` and all Frobenius
  lifts at some maximal ideal above `v` restrict to `g|_E`.
* `TauCeti.GaloisRep.mem_frobeniusPrimeSet_restrictNormalHom_iff_forall_isConj`: a place `v`
  unramified in `E` lies in the Chebotarev set of the class of `g|_E` exactly when every
  Frobenius lift at every maximal ideal above `v` restricts to a conjugate of `g|_E`.
* `TauCeti.GaloisRep.hasDirichletDensity_setOf_forall_isArithFrobAtIntegralPrime`: those places
  of a set `Pl` of density one have Dirichlet density `#C / #Gal(E/F)`.
* `NumberField.Set.HasDirichletDensity.exists_forall_isArithFrobAtIntegralPrime_mem`: every
  neighbourhood of any `g ∈ G_F` contains all Frobenius lifts at some maximal ideal above a place of
  such a set.
* `TauCeti.GaloisRep.exists_frobeniusPrimeSet_forall_isArithFrobAtIntegralPrime_mem_of_isOpen`:
  for an open subgroup `U` and `g ∈ G_F`, the places of some Chebotarev set have a maximal ideal
  above them whose inertia group lies in `U` and whose Frobenius lifts lie in `g U`.
* `TauCeti.GaloisRep.dense_frobeniusSet`: the Frobenius set of a set of places of Dirichlet
  density one is dense in `G_F`.

## References

* P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. ENS 7 (1974), 6.12.
* J.-P. Serre, *Quelques applications du théorème de densité de Chebotarev*, Publ. Math. IHÉS 54
  (1981), §2.1, Théorème 1.
* H. Darmon, F. Diamond and R. Taylor, *Fermat's Last Theorem*, Theorem 2.3.
-/

public section

noncomputable section

open NumberField IsDedekindDomain Pointwise Topology

namespace TauCeti.GaloisRep

variable {F : Type*} [Field F]

variable {Pl Pl' : Set (HeightOneSpectrum (𝓞 F))} {σ : Field.absoluteGaloisGroup F}

/-! ### Frobenius lifts and finite Galois subextensions -/

variable [NumberField F]

/-- **A Frobenius lift witnesses the Chebotarev set of its restriction.** If `σ ∈ G_F` is an
arithmetic Frobenius at an ideal `Q` of `O` above a place `v` unramified in a finite Galois
subextension `E` of `F^alg / F`, then `v` lies in the Chebotarev set of the conjugacy class of the
restriction of `σ` to `E`. -/
theorem mem_frobeniusPrimeSet_restrictNormalHom (E : IntermediateField F (AlgebraicClosure F))
    [NumberField E] [IsGalois F E] {Q : Ideal (integralClosure (𝓞 F) (AlgebraicClosure F))}
    {v : HeightOneSpectrum (𝓞 F)} (hQv : Q.under (𝓞 F) = v.asIdeal)
    (hv : v ∉ Chebotarev.ramifiedPrimes F E) (hσ : IsArithFrobAtIntegralPrime σ Q) :
    v ∈ Chebotarev.frobeniusPrimeSet F E (ConjClasses.mk (AlgEquiv.restrictNormalHom E σ)) := by
  rw [Chebotarev.mem_ramifiedPrimes_iff, not_not] at hv
  have : Q.LiesOver v.asIdeal := ⟨hQv.symm⟩
  have := Ideal.comap_liesOver Q v.asIdeal (ringOfIntegersToIntegralClosure E)
  exact Chebotarev.mem_frobeniusPrimeSet_mk_of_isArithFrobAt hv _ (hσ.restrictNormalHom E)

/-- **The Chebotarev set of a restriction, in terms of Frobenius lifts.** Let `E` be a finite
Galois subextension of `F^alg / F` and `g ∈ G_F`. A finite place `v` of `F` lies in the Chebotarev
set of the conjugacy class of `g|_E` in `Gal(E/F)` exactly when `v` is unramified in `E` and has a
maximal ideal `Q` of `O` above it at which every arithmetic Frobenius lift restricts to `g|_E`,
that is, lies in the coset `g G_E`. -/
theorem mem_frobeniusPrimeSet_restrictNormalHom_iff
    (E : IntermediateField F (AlgebraicClosure F)) [NumberField E] [IsGalois F E]
    (g : Field.absoluteGaloisGroup F) (v : HeightOneSpectrum (𝓞 F)) :
    v ∈ Chebotarev.frobeniusPrimeSet F E (ConjClasses.mk (AlgEquiv.restrictNormalHom E g)) ↔
      v ∉ Chebotarev.ramifiedPrimes F E ∧
        ∃ Q : Ideal (integralClosure (𝓞 F) (AlgebraicClosure F)), Q.IsMaximal ∧
          Q.under (𝓞 F) = v.asIdeal ∧ ∀ σ : Field.absoluteGaloisGroup F,
            IsArithFrobAtIntegralPrime σ Q →
              AlgEquiv.restrictNormalHom E σ = AlgEquiv.restrictNormalHom E g := by
  refine ⟨fun hg ↦ ?_, fun ⟨hv, Q, hQ, hQv, h⟩ ↦ ?_⟩
  · have hv : v ∉ Chebotarev.ramifiedPrimes F E := fun h ↦
      Chebotarev.frobeniusPrimeSet_subset_compl_ramifiedPrimes _ hg (Finset.mem_coe.2 h)
    refine ⟨hv, ?_⟩
    -- a Frobenius lift `σ₀` at any `Q₀` above `v` restricts into the class of `g|_E`
    obtain ⟨Q₀, hQ₀, hQ₀v⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral
      (S := integralClosure (𝓞 F) (AlgebraicClosure F)) v.asIdeal
    have hQ₀v : Q₀.under (𝓞 F) = v.asIdeal := ((Ideal.liesOver_iff _ _).1 hQ₀v).symm
    have := hQ₀.isPrime
    have : Q₀.LiesOver v.asIdeal := ⟨hQ₀v.symm⟩
    obtain ⟨σ₀, hσ₀⟩ := exists_isArithFrobAtIntegralPrime_of_ne_bot Q₀
      (Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q₀)
    have hclass : ConjClasses.mk (AlgEquiv.restrictNormalHom E σ₀) =
        ConjClasses.mk (AlgEquiv.restrictNormalHom E g) := by
      by_contra hne
      exact Set.disjoint_left.1 (Chebotarev.disjoint_frobeniusPrimeSet hne)
        (mem_frobeniusPrimeSet_restrictNormalHom E hQ₀v hv hσ₀) hg
    -- conjugating by a lift `γ` of the conjugating element moves `Q₀` to the required `Q`
    obtain ⟨c, hc⟩ := isConj_iff.1 (ConjClasses.mk_eq_mk_iff_isConj.1 hclass)
    obtain ⟨γ, rfl⟩ : ∃ γ : Field.absoluteGaloisGroup F, AlgEquiv.restrictNormalHom E γ = c :=
      AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure F) c
    refine ⟨γ • Q₀, ?_, by rw [Ideal.under_smul, hQ₀v], fun σ hσ ↦ ?_⟩
    · rw [Ideal.pointwise_smul_eq_comap]
      exact Ideal.comap_isMaximal_of_surjective _ (RingEquiv.surjective _)
    · rw [restrictNormalHom_eq_of_isArithFrobAtIntegralPrime E (by rw [Ideal.under_smul, hQ₀v]) hv
        hσ (hσ₀.conj γ), ← hc]
      -- `rw [map_mul]` fails here: `G_F` is `Gal(F^alg/F)` only up to unfolding a definition
      exact (map_mul _ _ _).trans (congrArg₂ (· * ·) (map_mul _ _ _) (map_inv _ _))
  · have := hQ.isPrime
    have : Q.LiesOver v.asIdeal := ⟨hQv.symm⟩
    obtain ⟨σ, hσ⟩ := exists_isArithFrobAtIntegralPrime_of_ne_bot Q
      (Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q)
    rw [← h σ hσ]
    exact mem_frobeniusPrimeSet_restrictNormalHom E hQv hv hσ

/-- **The Chebotarev set of a restriction, for every Frobenius lift.** Let `E` be a finite Galois
subextension of `F^alg / F`, `g ∈ G_F` and `v` a finite place of `F` unramified in `E`. Then `v`
lies in the Chebotarev set of the conjugacy class of `g|_E` in `Gal(E/F)` exactly when every
arithmetic Frobenius lift at every maximal ideal of `O` above `v` restricts to a conjugate of
`g|_E`. -/
theorem mem_frobeniusPrimeSet_restrictNormalHom_iff_forall_isConj
    (E : IntermediateField F (AlgebraicClosure F)) [NumberField E] [IsGalois F E]
    (g : Field.absoluteGaloisGroup F) {v : HeightOneSpectrum (𝓞 F)}
    (hv : v ∉ Chebotarev.ramifiedPrimes F E) :
    v ∈ Chebotarev.frobeniusPrimeSet F E (ConjClasses.mk (AlgEquiv.restrictNormalHom E g)) ↔
      ∀ Q : Ideal (integralClosure (𝓞 F) (AlgebraicClosure F)), Q.IsMaximal →
        Q.under (𝓞 F) = v.asIdeal → ∀ σ : Field.absoluteGaloisGroup F,
          IsArithFrobAtIntegralPrime σ Q →
            IsConj (AlgEquiv.restrictNormalHom E σ) (AlgEquiv.restrictNormalHom E g) := by
  refine ⟨fun hg Q hQ hQv σ hσ ↦ ?_, fun h ↦ ?_⟩
  · have := hQ.isPrime
    rw [← ConjClasses.mk_eq_mk_iff_isConj]
    by_contra hne
    exact Set.disjoint_left.1 (Chebotarev.disjoint_frobeniusPrimeSet hne)
      (mem_frobeniusPrimeSet_restrictNormalHom E hQv hv hσ) hg
  · -- test the condition at one Frobenius lift above `v`
    obtain ⟨Q, hQ, hQo⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral
      (S := integralClosure (𝓞 F) (AlgebraicClosure F)) v.asIdeal
    have hQv : Q.under (𝓞 F) = v.asIdeal := ((Ideal.liesOver_iff _ _).1 hQo).symm
    have := hQ.isPrime
    obtain ⟨σ, hσ⟩ := exists_isArithFrobAtIntegralPrime_of_ne_bot Q
      (Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q)
    rw [← ConjClasses.mk_eq_mk_iff_isConj.2 (h Q hQ hQv σ hσ)]
    exact mem_frobeniusPrimeSet_restrictNormalHom E hQv hv hσ

/-- **Chebotarev density for Frobenius lifts in `G_F`.** Let `Pl` be a set of finite places of `F`
of Dirichlet density one, `E` a finite Galois subextension of `F^alg / F` and `g ∈ G_F`. The places
`v ∈ Pl`, unramified in `E`, with a maximal ideal of `O` above them at which every arithmetic
Frobenius lift lies in the coset `g G_E` (that is, restricts to `g|_E`), have Dirichlet density
`#C / #Gal(E/F)`, where `C` is the conjugacy class of `g|_E`. -/
theorem hasDirichletDensity_setOf_forall_isArithFrobAtIntegralPrime
    (E : IntermediateField F (AlgebraicClosure F)) [NumberField E] [Normal F E]
    (hPl : NumberField.Set.HasDirichletDensity Pl 1) (g : Field.absoluteGaloisGroup F) :
    NumberField.Set.HasDirichletDensity
      {v | v ∈ Pl ∧ v ∉ Chebotarev.ramifiedPrimes F E ∧
        ∃ Q : Ideal (integralClosure (𝓞 F) (AlgebraicClosure F)), Q.IsMaximal ∧
          Q.under (𝓞 F) = v.asIdeal ∧ ∀ σ : Field.absoluteGaloisGroup F,
            IsArithFrobAtIntegralPrime σ Q →
              AlgEquiv.restrictNormalHom E σ = AlgEquiv.restrictNormalHom E g}
      ((Nat.card (ConjClasses.mk (AlgEquiv.restrictNormalHom E g)).carrier : ℝ) /
        (Nat.card (E ≃ₐ[F] E) : ℝ)) := by
  have : IsGalois F E := {}
  have hset : {v | v ∈ Pl ∧ v ∉ Chebotarev.ramifiedPrimes F E ∧
      ∃ Q : Ideal (integralClosure (𝓞 F) (AlgebraicClosure F)), Q.IsMaximal ∧
        Q.under (𝓞 F) = v.asIdeal ∧ ∀ σ : Field.absoluteGaloisGroup F,
          IsArithFrobAtIntegralPrime σ Q →
            AlgEquiv.restrictNormalHom E σ = AlgEquiv.restrictNormalHom E g} =
      Chebotarev.frobeniusPrimeSet F E (ConjClasses.mk (AlgEquiv.restrictNormalHom E g)) ∩ Pl := by
    ext v
    rw [Set.mem_ofPred_eq, Set.mem_inter_iff, mem_frobeniusPrimeSet_restrictNormalHom_iff,
      and_comm]
  rw [hset]
  exact (Chebotarev.hasDirichletDensity_frobeniusPrimeSet F E _).inter_of_hasDirichletDensity_one
    hPl

/-- **Chebotarev for one fibre.** For a set `Pl` of finite places of `F` of Dirichlet density one
and a neighbourhood `W` of `g ∈ G_F`, some place `v ∈ Pl` has a maximal ideal `Q` of `O` above it at
which every arithmetic Frobenius lift lies in `W`. The set `W` contains a coset `g G_E` of the
fixing subgroup of a finite Galois subextension `E`, and by Chebotarev the places of `Pl` with a
maximal ideal above them whose Frobenius lifts all restrict to `g|_E` have positive density. -/
theorem _root_.NumberField.Set.HasDirichletDensity.exists_forall_isArithFrobAtIntegralPrime_mem
    (hPl : NumberField.Set.HasDirichletDensity Pl 1) {W : Set (Field.absoluteGaloisGroup F)}
    {g : Field.absoluteGaloisGroup F} (hW : W ∈ 𝓝 g) :
    ∃ v ∈ Pl, ∃ Q : Ideal (integralClosure (𝓞 F) (AlgebraicClosure F)), Q.IsMaximal ∧
      Q.under (𝓞 F) = v.asIdeal ∧
      ∀ σ : Field.absoluteGaloisGroup F, IsArithFrobAtIntegralPrime σ Q → σ ∈ W := by
  -- `g G_E ⊆ W` for a finite normal subextension `E`
  have h1 : (fun x : Field.absoluteGaloisGroup F ↦ g * x) ⁻¹' W ∈
      𝓝 (1 : Field.absoluteGaloisGroup F) :=
    (continuous_const_mul g).continuousAt.preimage_mem_nhds (by rwa [mul_one])
  obtain ⟨E, _, _, hEW⟩ := (krullTopology_mem_nhds_one_iff_of_normal F (AlgebraicClosure F)
    ((fun x : Field.absoluteGaloisGroup F ↦ g * x) ⁻¹' W)).1 h1
  have : NumberField E := NumberField.of_module_finite F E
  -- some place of `Pl` has a maximal ideal above it whose Frobenius lifts lie in `g G_E`
  have hpos : (Nat.card (ConjClasses.mk (AlgEquiv.restrictNormalHom E g)).carrier : ℝ) /
      (Nat.card (E ≃ₐ[F] E) : ℝ) ≠ 0 := by
    have : Nonempty (ConjClasses.mk (AlgEquiv.restrictNormalHom E g)).carrier :=
      ⟨⟨_, ConjClasses.mem_carrier_mk⟩⟩
    exact div_ne_zero (Nat.cast_ne_zero.2 Nat.card_pos.ne') (Nat.cast_ne_zero.2 Nat.card_pos.ne')
  obtain ⟨v, hv, -, Q, hQ, hQv, h⟩ :=
    ((TauCeti.GaloisRep.hasDirichletDensity_setOf_forall_isArithFrobAtIntegralPrime E hPl
      g).infinite hpos).nonempty
  refine ⟨v, hv, Q, hQ, hQv, fun σ hσ ↦ ?_⟩
  have hmem : g⁻¹ * σ ∈ E.fixingSubgroup :=
    E.restrictNormalHom_ker ▸ (MonoidHom.eq_iff _).1 (h σ hσ)
  have hσW := Set.mem_preimage.1 (hEW hmem)
  rwa [mul_inv_cancel_left] at hσW

/-- **Chebotarev sets inside an open subgroup.** For an open subgroup `U` of `G_F` and `g ∈ G_F`
there are a finite Galois subextension `L` of `F^alg / F` and a conjugacy class `C` of
`Gal(L/F)` such that every place `v` in the Chebotarev set of `C` has a maximal ideal `Q` of `O`
above it with `I_Q ≤ U` and all of whose arithmetic Frobenius lifts lie in the coset `g U`. -/
theorem exists_frobeniusPrimeSet_forall_isArithFrobAtIntegralPrime_mem_of_isOpen
    {U : Subgroup (Field.absoluteGaloisGroup F)}
    (hU : IsOpen (U : Set (Field.absoluteGaloisGroup F))) (g : Field.absoluteGaloisGroup F) :
    ∃ (L : FiniteGaloisIntermediateField F (AlgebraicClosure F)) (C : ConjClasses (L ≃ₐ[F] L)),
      ∀ v ∈ Chebotarev.frobeniusPrimeSet F L C,
        ∃ Q : Ideal (integralClosure (𝓞 F) (AlgebraicClosure F)), Q.IsMaximal ∧
          Q.under (𝓞 F) = v.asIdeal ∧ inertiaGroup F Q ≤ U ∧
          ∀ σ, IsArithFrobAtIntegralPrime σ Q → g⁻¹ * σ ∈ U := by
  obtain ⟨E, _, _, hE⟩ := (krullTopology_mem_nhds_one_iff_of_normal F (AlgebraicClosure F)
    (U : Set (Field.absoluteGaloisGroup F))).1 (hU.mem_nhds U.one_mem)
  have : NumberField E := NumberField.of_module_finite F E
  have : IsGalois F E := {}
  refine ⟨⟨E⟩, ConjClasses.mk (AlgEquiv.restrictNormalHom E g), fun v hv ↦ ?_⟩
  obtain ⟨hram, Q, hQ, hQv, h⟩ := (mem_frobeniusPrimeSet_restrictNormalHom_iff E g v).1 hv
  have := hQ.isPrime
  refine ⟨Q, hQ, hQv, (inertiaGroup_le_fixingSubgroup E hQv hram).trans hE, fun σ hσ ↦ ?_⟩
  have hmem : g⁻¹ * σ ∈ E.fixingSubgroup := by
    rw [← E.restrictNormalHom_ker]
    exact (MonoidHom.eq_iff _).1 (h σ hσ)
  exact hE hmem

/-- **Frobenius elements are dense.** The Frobenius set of a set of finite places of `F` of
Dirichlet density one is dense in `G_F`: every nonempty open set contains all Frobenius lifts at
some maximal ideal above a place of the set
(`NumberField.Set.HasDirichletDensity.exists_forall_isArithFrobAtIntegralPrime_mem`), and
there is such a lift. -/
theorem dense_frobeniusSet (hPl : NumberField.Set.HasDirichletDensity Pl 1) :
    Dense (frobeniusSet Pl) := by
  refine dense_iff_inter_open.2 fun W hW ⟨g, hgW⟩ ↦ ?_
  obtain ⟨v, hv, Q, hQ, hQv, h⟩ :=
    hPl.exists_forall_isArithFrobAtIntegralPrime_mem (hW.mem_nhds hgW)
  have := hQ.isPrime
  have : Q.LiesOver v.asIdeal := ⟨hQv.symm⟩
  obtain ⟨σ, hσ⟩ := exists_isArithFrobAtIntegralPrime_of_ne_bot Q
    (Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q)
  exact ⟨σ, h σ hσ, mem_frobeniusSet.2 ⟨v, hv, Q, hQ, hQv, hσ⟩⟩

end TauCeti.GaloisRep
