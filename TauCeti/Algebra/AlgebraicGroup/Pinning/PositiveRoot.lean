/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Pinning.Basic
import TauCeti.Algebra.AlgebraicGroup.Borel.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Borel.Centralizer
import TauCeti.Algebra.AlgebraicGroup.Borel.Dynamic
import TauCeti.Algebra.AlgebraicGroup.Borel.FieldExtension
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Smooth.LieAlgebra
import TauCeti.Algebra.AlgebraicGroup.Pinning.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Reductive.OppositeRoot
import TauCeti.Algebra.AlgebraicGroup.Tangent.Rigidity

/-!
# Positive roots are sums of simple roots

Let `G` be a reductive group over a domain `R` of characteristic zero, `T` a split maximal
torus of `G` and `B` a Borel subgroup containing `T`. The positive roots
(`TauCeti.SplitMaximalTorus.IsPositiveRoot`) are the roots whose root space lies in `Lie B`, and the
simple roots (`TauCeti.SplitMaximalTorus.IsSimpleRoot`) are the positive roots which are not sums of
two positive roots. This file shows that these definitions have the properties expected from a
system of positive roots.

Over an algebraic closure of the fraction field, `B` is the subgroup `P(ψ)` attracted by a regular
cocharacter `ψ` of `T`, so the positive roots are the roots `α` with `⟨α, ψ⟩ > 0`. Roots and
positive roots do not change under base change along an injective map, so the same `ψ` describes the
positive roots over `R`. A positive root which is not simple is a sum of two positive roots, at
which `ψ` takes smaller positive values. Hence every positive root is reached from the simple roots
by adding positive roots.

## Main declarations

* `TauCeti.SplitMaximalTorus.exists_isPositiveRoot_iff_pos`: some additive function on the
  characters is nonzero at every root, and a root is positive exactly when the function is positive
  at it.
* `TauCeti.SplitMaximalTorus.isPositiveRoot_neg_iff`: of two opposite roots exactly one is positive.
* `TauCeti.SplitMaximalTorus.IsPositiveRoot.induction`: induction on positive roots, starting from
  the simple roots.
* `TauCeti.SplitMaximalTorus.IsPositiveRoot.mem_closure_isSimpleRoot`: a positive root is a sum of
  simple roots.
* `TauCeti.SplitMaximalTorus.IsPositiveRoot.add`: a root which is a sum of two positive roots is
  positive, also for a closed subgroup which is not a Borel subgroup.
* `TauCeti.SplitMaximalTorus.IsPositiveRoot.of_isSimpleRoot_imp`: a closed subgroup for which the
  simple roots are positive has all positive roots.
* `TauCeti.SplitMaximalTorus.borel_eq_of_isSimpleRoot_imp`: the simple roots determine the Borel
  subgroup.
* `TauCeti.SplitMaximalTorus.hom_mem_of_isSimpleRoot`: over a field of characteristic zero, a
  homomorphism from a reductive group maps the Borel subgroup into a closed subgroup `I` if it maps
  the torus into `I` and its differential maps the simple root spaces into the Lie algebra of `I`.
* `TauCeti.SplitMaximalTorus.eq_top_of_adjointWeightSpace_le`: over a field of characteristic zero,
  the torus and the root spaces of the simple roots and of their negatives generate the Lie algebra.

## References

* J. S. Milne, *Algebraic Groups* (2017), §21.d.
* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory* (1972), §10.1.
-/

public section

open CategoryTheory Module

namespace TauCeti.SplitMaximalTorus

universe u

private theorem exists_isPositiveRoot_iff_pos_of_isAlgClosed {k : Type u} [Field k] [CharZero k]
    [IsAlgClosed k] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] {r : ℕ}
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) {B : HopfIdeal k H} (hB : B.IsBorelOver k H)
    (hBT : B ≤ T.definingIdeal) :
    ∃ ht : (ULift.{u} (Fin r) →₀ ℤ) →+ ℤ, ∀ α : ULift.{u} (Fin r) →₀ ℤ,
      Multiplicative.ofAdd α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom →
        ht α ≠ 0 ∧ (T.IsPositiveRoot B α ↔ 0 < ht α) := by
  obtain ⟨ψ, hψ, rfl⟩ :=
    HopfIdeal.IsBorelOverAlgClosed.exists_eq_parabolicDefiningHopfIdeal_cocharacter
      ((HopfIdeal.isBorelOver_iff_isBorelOverAlgClosed ..).mp hB) hH T hBT
  refine ⟨AddMonoidHom.toMultiplicative.symm ψ, fun α hα ↦ ?_⟩
  have h : AddMonoidHom.toMultiplicative.symm ψ α =
      DiagonalizableGroup.pairing (Multiplicative.ofAdd α) ψ := by
    rw [DiagonalizableGroup.pairing_def, AddMonoidHom.toMultiplicative_symm_apply_apply]
  rw [h]
  refine ⟨hψ _ hα, ?_⟩
  rw [T.isPositiveRoot_parabolicDefiningHopfIdeal_cocharacter_iff, and_iff_right hα]
  exact (lt_iff_le_and_ne.trans (and_iff_left (hψ _ hα).symm)).symm

variable {R : Type u} [CommRing R] [IsDomain R] [CharZero R] {H : CommHopfAlgCat.{u} R}
  [Algebra.FiniteType R H] [Module.Projective R (Bialgebra.CotangentSpace R H)] {r : ℕ}

/-- **Positive roots are the roots on one side of a hyperplane.** For a Borel subgroup `B`
containing a split maximal torus of a reductive group over a domain of characteristic zero, there is
an additive function on the character lattice which vanishes at no root, and a root is positive
exactly when the function takes a positive value at it. -/
theorem exists_isPositiveRoot_iff_pos
    (hH : reductiveCommHopfAlgPropertyOver R (FiniteTypeCommHopfAlgCat.of R H))
    (T : SplitMaximalTorus R H r) {B : HopfIdeal R H} (hB : B.IsBorelOver R H)
    (hBT : B ≤ T.definingIdeal) :
    ∃ ht : (ULift.{u} (Fin r) →₀ ℤ) →+ ℤ, ∀ α : ULift.{u} (Fin r) →₀ ℤ,
      Multiplicative.ofAdd α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom →
        ht α ≠ 0 ∧ (T.IsPositiveRoot B α ↔ 0 < ht α) := by
  have : Algebra.Smooth R H := hH.smooth
  let K := AlgebraicClosure (FractionRing R)
  have : FaithfulSMul R K := FaithfulSMul.trans R (FractionRing R) K
  have : CharZero K := charZero_of_injective_algebraMap (FaithfulSMul.algebraMap_injective R K)
  obtain ⟨ht, h⟩ := (T.baseChange K).exists_isPositiveRoot_iff_pos_of_isAlgClosed
    (hH.baseChange K).reductiveCommHopfAlgProperty (hB.baseChange K) (by
      rw [definingIdeal_baseChange]
      exact CommHopfAlgCat.baseChangeHopfIdeal_mono hBT)
  refine ⟨ht, fun α hα ↦ ?_⟩
  have h' := h α (by rwa [nontrivialAdjointWeights_baseChange])
  rwa [isPositiveRoot_baseChange_iff] at h'

/-- **Of two opposite roots exactly one is positive**, for a Borel subgroup containing a split
maximal torus of a reductive group over a domain of characteristic zero. -/
theorem isPositiveRoot_neg_iff
    (hH : reductiveCommHopfAlgPropertyOver R (FiniteTypeCommHopfAlgCat.of R H))
    (T : SplitMaximalTorus R H r) {B : HopfIdeal R H} (hB : B.IsBorelOver R H)
    (hBT : B ≤ T.definingIdeal) {α : ULift.{u} (Fin r) →₀ ℤ}
    (hα : Multiplicative.ofAdd α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom) :
    T.IsPositiveRoot B (-α) ↔ ¬ T.IsPositiveRoot B α := by
  obtain ⟨ht, h⟩ := T.exists_isPositiveRoot_iff_pos hH hB hBT
  have hα' := (T.ofAdd_neg_mem_nontrivialAdjointWeights_iff_of_isDomain hH).mpr hα
  rw [(h α hα).2, (h _ hα').2, map_neg]
  have := (h α hα).1
  omega

/-- **Induction on positive roots.** Let `B` be a Borel subgroup containing a split maximal torus of
a reductive group over a domain of characteristic zero. A property of positive roots holds for all
of them if it holds for the simple roots and passes from positive roots `β` and `γ` to `β + γ`
whenever `β + γ` is a positive root. -/
@[elab_as_elim]
theorem IsPositiveRoot.induction
    (hH : reductiveCommHopfAlgPropertyOver R (FiniteTypeCommHopfAlgCat.of R H))
    {T : SplitMaximalTorus R H r} {B : HopfIdeal R H} (hB : B.IsBorelOver R H)
    (hBT : B ≤ T.definingIdeal) {p : ∀ α, T.IsPositiveRoot B α → Prop}
    (simple : ∀ α (hα : T.IsSimpleRoot B α), p α hα.isPositiveRoot)
    (add : ∀ β γ (hβ : T.IsPositiveRoot B β) (hγ : T.IsPositiveRoot B γ)
      (hβγ : T.IsPositiveRoot B (β + γ)), p β hβ → p γ hγ → p (β + γ) hβγ)
    {α : ULift.{u} (Fin r) →₀ ℤ} (hα : T.IsPositiveRoot B α) : p α hα := by
  obtain ⟨ht, h⟩ := T.exists_isPositiveRoot_iff_pos hH hB hBT
  have hpos {β} (hβ : T.IsPositiveRoot B β) : 0 < ht β :=
    (h β ((T.isPositiveRoot_iff B β).mp hβ).1).2.mp hβ
  induction hn : (ht α).toNat using Nat.strong_induction_on generalizing α with
  | _ n ih =>
    by_cases hs : T.IsSimpleRoot B α
    · exact simple α hs
    · rw [isSimpleRoot_iff] at hs
      push Not at hs
      obtain ⟨β, γ, hβ, hγ, rfl⟩ := hs hα
      have h₁ := hpos hβ
      have h₂ := hpos hγ
      rw [map_add] at hn
      exact add β γ hβ hγ hα (ih _ (by omega) hβ rfl) (ih _ (by omega) hγ rfl)

/-- **A positive root is a sum of simple roots**, for a Borel subgroup containing a split maximal
torus of a reductive group over a domain of characteristic zero. -/
theorem IsPositiveRoot.mem_closure_isSimpleRoot
    (hH : reductiveCommHopfAlgPropertyOver R (FiniteTypeCommHopfAlgCat.of R H))
    {T : SplitMaximalTorus R H r} {B : HopfIdeal R H} (hB : B.IsBorelOver R H)
    (hBT : B ≤ T.definingIdeal) {α : ULift.{u} (Fin r) →₀ ℤ} (hα : T.IsPositiveRoot B α) :
    α ∈ AddSubmonoid.closure {β | T.IsSimpleRoot B β} :=
  hα.induction hH hB hBT
    (fun _ h ↦ AddSubmonoid.subset_closure h) fun _ _ _ _ _ ↦ add_mem

/-- **A root which is a sum of two positive roots is positive**, in a reductive group over a domain
of characteristic zero. The positive roots may be taken for any closed subgroup `B`. -/
theorem IsPositiveRoot.add
    (hH : reductiveCommHopfAlgPropertyOver R (FiniteTypeCommHopfAlgCat.of R H))
    {T : SplitMaximalTorus R H r} {B : HopfIdeal R H} {α β : ULift.{u} (Fin r) →₀ ℤ}
    (hα : T.IsPositiveRoot B α) (hβ : T.IsPositiveRoot B β)
    (hαβ : Multiplicative.ofAdd (α + β) ∈
      Derivation.nontrivialAdjointWeights T.coordinateMap.hom) :
    T.IsPositiveRoot B (α + β) := by
  have : Algebra.Smooth R H := hH.smooth
  let K := FractionRing R
  have : CharZero K := charZero_of_injective_algebraMap (FaithfulSMul.algebraMap_injective R K)
  rw [← isPositiveRoot_baseChange_iff K] at hα hβ ⊢
  rw [← nontrivialAdjointWeights_baseChange K] at hαβ
  rw [isPositiveRoot_iff] at hα hβ ⊢
  -- The Lie algebra of `B`, as a subalgebra of the dual of the cotangent space.
  let S := (CommHopfAlgCat.baseChangeHopfIdeal (K := K) B).lieSubalgebra.comap
    (Derivation.cotangentDualLieEquiv (R := K)).toLieHom
  have hS (x) : x ∈ S.toSubmodule ↔ Derivation.cotangentLinearEquiv (B := K) x ∈
      (CommHopfAlgCat.baseChangeHopfIdeal (K := K) B).lieSubalgebra := by
    simp [S]
  simp only [← hS] at hα hβ ⊢
  have hmem := Derivation.mem_nontrivialAdjointWeights.mp hαβ
  exact ⟨hαβ, (T.baseChange K).adjointWeightSpace_add_le (S := S)
    (hH.baseChange K).reductiveCommHopfAlgProperty (fun h ↦ hmem.1 (ofAdd_eq_one.mpr h))
    (Derivation.mem_nontrivialAdjointWeights.mp hα.1).2
    (Derivation.mem_nontrivialAdjointWeights.mp hβ.1).2 hα.2 hβ.2⟩

/-- **The simple roots determine the positive roots**: if the simple roots for a Borel subgroup `B`
containing the split maximal torus are positive for a closed subgroup `B'`, then all positive roots
for `B` are positive for `B'`. -/
theorem IsPositiveRoot.of_isSimpleRoot_imp
    (hH : reductiveCommHopfAlgPropertyOver R (FiniteTypeCommHopfAlgCat.of R H))
    {T : SplitMaximalTorus R H r} {B B' : HopfIdeal R H} (hB : B.IsBorelOver R H)
    (hBT : B ≤ T.definingIdeal) (h : ∀ α, T.IsSimpleRoot B α → T.IsPositiveRoot B' α)
    {α : ULift.{u} (Fin r) →₀ ℤ} (hα : T.IsPositiveRoot B α) : T.IsPositiveRoot B' α :=
  hα.induction hH hB hBT h fun β γ _ _ hβγ h₁ h₂ ↦
    h₁.add hH h₂ ((T.isPositiveRoot_iff B (β + γ)).mp hβγ).1

/-- `borel_eq_of_isSimpleRoot_imp` over a field. -/
private theorem borel_eq_of_isSimpleRoot_imp_of_field {k : Type u} [Field k] [CharZero k]
    {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] {r : ℕ}
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) {B B' : HopfIdeal k H} (hB : B.IsBorelOver k H)
    (hBT : B ≤ T.definingIdeal) (hB' : B'.IsBorelOver k H) (hBT' : B' ≤ T.definingIdeal)
    (h : ∀ α, T.IsSimpleRoot B α → T.IsPositiveRoot B' α) : B = B' := by
  have hH' := reductiveCommHopfAlgPropertyOver_iff_reductiveCommHopfAlgProperty.mpr hH
  have himp {α} : T.IsPositiveRoot B α → T.IsPositiveRoot B' α :=
    .of_isSimpleRoot_imp hH' hB hBT h
  -- If `α` is positive only for `B'`, then `-α` is positive for `B`, hence also for `B'`.
  have hpos (α) : T.IsPositiveRoot B α ↔ T.IsPositiveRoot B' α := by
    refine ⟨himp, fun hα ↦ by_contra fun hα' ↦ ?_⟩
    have hroot := ((T.isPositiveRoot_iff B' α).mp hα).1
    exact (T.isPositiveRoot_neg_iff hH' hB' hBT' hroot).mp
      (himp ((T.isPositiveRoot_neg_iff hH' hB hBT hroot).mpr hα')) hα
  refine HopfIdeal.eq_of_lieSubalgebra_eq_of_geometricallyConnected
    hB.isBorel.isBorelCandidate.geometricallyConnected
    hB'.isBorel.isBorelCandidate.geometricallyConnected ?_
  rw [← LieSubalgebra.toSubmodule_inj, T.lieSubalgebra_eq_sup_iSup_isPositiveRoot hH hBT,
    T.lieSubalgebra_eq_sup_iSup_isPositiveRoot hH hBT']
  simp only [hpos]

/-- **A Borel subgroup containing a split maximal torus is determined by its simple roots**, in a
reductive group over a domain of characteristic zero. It is enough that the simple roots for `B` are
positive for `B'`. -/
theorem borel_eq_of_isSimpleRoot_imp
    (hH : reductiveCommHopfAlgPropertyOver R (FiniteTypeCommHopfAlgCat.of R H))
    (T : SplitMaximalTorus R H r) {B B' : HopfIdeal R H} (hB : B.IsBorelOver R H)
    (hBT : B ≤ T.definingIdeal) (hB' : B'.IsBorelOver R H) (hBT' : B' ≤ T.definingIdeal)
    (h : ∀ α, T.IsSimpleRoot B α → T.IsPositiveRoot B' α) : B = B' := by
  let K := FractionRing R
  have hinj := FaithfulSMul.algebraMap_injective R K
  have : CharZero K := charZero_of_injective_algebraMap hinj
  have : Algebra.Smooth R H := hH.smooth
  have hle {I : HopfIdeal R H} (hI : I ≤ T.definingIdeal) :
      CommHopfAlgCat.baseChangeHopfIdeal (K := K) I ≤ (T.baseChange K).definingIdeal := by
    rw [definingIdeal_baseChange]
    exact CommHopfAlgCat.baseChangeHopfIdeal_mono hI
  have hK := (T.baseChange K).borel_eq_of_isSimpleRoot_imp_of_field
    (hH.baseChange K).reductiveCommHopfAlgProperty (hB.baseChange K) (hle hBT) (hB'.baseChange K)
    (hle hBT') fun α ↦ by
      rw [isSimpleRoot_baseChange_iff, isPositiveRoot_baseChange_iff]
      exact h α
  -- The quotients by `B` and `B'` are smooth, so they are flat and embed in their generic fibers.
  have := hB.smooth
  have := hB'.smooth
  have := Algebra.Smooth.flat R (CommHopfAlgCat.quotient H B)
  have := Algebra.Smooth.flat R (CommHopfAlgCat.quotient H B')
  exact le_antisymm ((CommHopfAlgCat.baseChangeHopfIdeal_le_iff hinj).mp hK.le)
    ((CommHopfAlgCat.baseChangeHopfIdeal_le_iff hinj).mp hK.ge)

/-- **A homomorphism maps a Borel subgroup into a closed subgroup as soon as it does so on the torus
and on the root spaces of the simple roots.** Let `B` be a Borel subgroup containing a split maximal
torus `T` of a reductive group over a field of characteristic zero, and let `f` be the coordinate
map of a homomorphism to an affine group scheme with a closed subgroup `I`. If `T` maps into `I`,
and the differential maps the root spaces of the simple roots into the Lie algebra of `I`, then `B`
maps into `I`. -/
theorem hom_mem_of_isSimpleRoot {k : Type u} [Field k] [CharZero k]
    {H L : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] {r : ℕ}
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) {B : HopfIdeal k H} (hB : B.IsBorelOver k H)
    (hBT : B ≤ T.definingIdeal) {f : L ⟶ H} {I : HopfIdeal k L}
    (htorus : ∀ x ∈ I, f.hom x ∈ T.definingIdeal)
    (hsimple : ∀ α, T.IsSimpleRoot B α →
      ∀ y ∈ Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd α),
        Derivation.cotangentLinearEquiv (B := k) (Derivation.dualCotangentMap f.hom y) ∈
          I.lieSubalgebra (B := k))
    {x : L} (hx : x ∈ I) : f.hom x ∈ B := by
  -- The vectors whose image lies in the Lie algebra of `I`.
  let S := (I.lieSubalgebra (B := k)).comap
    ((derivationCompLieHom (B := k) f.hom).comp Derivation.cotangentDualLieEquiv.toLieHom)
  have hS (y) : y ∈ S.toSubmodule ↔ Derivation.cotangentLinearEquiv (B := k)
      (Derivation.dualCotangentMap f.hom y) ∈ I.lieSubalgebra (B := k) := by
    rw [Derivation.cotangentLinearEquiv_dualCotangentMap]
    simp [S]
  have hpos {α : ULift.{u} (Fin r) →₀ ℤ} (hα : T.IsPositiveRoot B α) :
      Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd α) ≤
        S.toSubmodule := by
    refine hα.induction (reductiveCommHopfAlgPropertyOver_iff_reductiveCommHopfAlgProperty.mpr hH)
      hB hBT (fun α hα y hy ↦ (hS y).mpr (hsimple α hα y hy)) fun β γ hβ hγ hβγ h₁ h₂ ↦ ?_
    have hbot {δ : ULift.{u} (Fin r) →₀ ℤ} (hδ : T.IsPositiveRoot B δ) :=
      Derivation.mem_nontrivialAdjointWeights.mp ((T.isPositiveRoot_iff B δ).mp hδ).1
    exact T.adjointWeightSpace_add_le hH hβγ.ne_zero (hbot hβ).2 (hbot hγ).2 h₁ h₂
  have hle : B.lieSubalgebra (B := k) ≤
      (I.lieSubalgebra (B := k)).comap (derivationCompLieHom (B := k) f.hom) := by
    rw [← LieSubalgebra.toSubmodule_le_toSubmodule,
      T.lieSubalgebra_eq_sup_iSup_isPositiveRoot hH hBT, sup_le_iff, Submodule.map_le_iff_le_comap]
    refine ⟨fun d hd ↦ ?_, iSup₂_le fun α hα y hy ↦ ?_⟩
    · rw [LieSubalgebra.mem_toSubmodule, lieSubalgebra_definingIdeal, LieHom.mem_range] at hd
      obtain ⟨d, rfl⟩ := hd
      have := HopfIdeal.derivationComp_mem_lieSubalgebra_of_forall_eq_zero (I := I)
        (f := T.coordinateMap.hom.comp f.hom)
        (fun x hx ↦ (T.mem_definingIdeal _).mp (htorus x hx)) d
      rwa [← derivationCompLieHom_apply, derivationCompLieHom_comp, LieHom.comp_apply] at this
    · have := (hS y).mp (hpos hα hy)
      rw [Derivation.cotangentLinearEquiv_dualCotangentMap] at this
      simpa using this
  obtain ⟨g, hg⟩ := (HopfIdeal.exists_mkQuotient_comp_eq_iff_range_derivationCompLieHom_le
    hB.isBorel.isBorelCandidate.geometricallyConnected I
      (f ≫ CommHopfAlgCat.mkQuotient H B)).mpr <| by
    rintro _ ⟨d, rfl⟩
    rw [_root_.CommHopfAlgCat.hom_comp, derivationCompLieHom_comp]
    refine hle (?_ : derivationCompLieHom (B := k) (CommHopfAlgCat.mkQuotient H B).hom d ∈ _)
    have := HopfIdeal.derivationComp_mem_lieSubalgebra_of_forall_eq_zero (I := B)
      (f := (CommHopfAlgCat.mkQuotient H B).hom)
      (fun x hx ↦ (CommHopfAlgCat.mkQuotient_eq_zero_iff H B x).mpr hx) d
    rwa [← derivationCompLieHom_apply] at this
  rw [← CommHopfAlgCat.mkQuotient_eq_zero_iff H B, ← BialgHom.comp_apply,
    ← _root_.CommHopfAlgCat.hom_comp, ← hg, _root_.CommHopfAlgCat.hom_comp, BialgHom.comp_apply,
    (CommHopfAlgCat.mkQuotient_eq_zero_iff L I x).mpr hx, map_zero]

/-- **The Lie algebra of a reductive group is generated by the torus and the root spaces of the
simple roots and of their negatives**, over a field of characteristic zero. -/
theorem eq_top_of_adjointWeightSpace_le {k : Type u} [Field k] [CharZero k]
    {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] {r : ℕ}
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) {B : HopfIdeal k H} (hB : B.IsBorelOver k H)
    (hBT : B ≤ T.definingIdeal) {S : LieSubalgebra k (Dual k (Bialgebra.CotangentSpace k H))}
    (htorus : Derivation.adjointWeightSpace T.coordinateMap.hom 1 ≤ S.toSubmodule)
    (hsimple : ∀ α, T.IsSimpleRoot B α →
      Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd α) ≤ S.toSubmodule ∧
        Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd (-α)) ≤
          S.toSubmodule) : S = ⊤ := by
  have hH' := reductiveCommHopfAlgPropertyOver_iff_reductiveCommHopfAlgProperty.mpr hH
  have hpos {α : ULift.{u} (Fin r) →₀ ℤ} (hα : T.IsPositiveRoot B α) :
      Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd α) ≤ S.toSubmodule ∧
        Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd (-α)) ≤
          S.toSubmodule := by
    refine hα.induction hH' hB hBT hsimple fun β γ hβ hγ hβγ h₁ h₂ ↦ ?_
    have hbot {δ : ULift.{u} (Fin r) →₀ ℤ} (hδ : T.IsPositiveRoot B δ) :=
      Derivation.mem_nontrivialAdjointWeights.mp ((T.isPositiveRoot_iff B δ).mp hδ).1
    have hbot' {δ : ULift.{u} (Fin r) →₀ ℤ} (hδ : T.IsPositiveRoot B δ) :=
      Derivation.mem_nontrivialAdjointWeights.mp <|
        (T.ofAdd_neg_mem_nontrivialAdjointWeights_iff hH).mpr ((T.isPositiveRoot_iff B δ).mp hδ).1
    refine ⟨T.adjointWeightSpace_add_le hH hβγ.ne_zero (hbot hβ).2 (hbot hγ).2 h₁.1 h₂.1, ?_⟩
    rw [neg_add]
    exact T.adjointWeightSpace_add_le hH (neg_add β γ ▸ neg_ne_zero.mpr hβγ.ne_zero)
      (hbot' hβ).2 (hbot' hγ).2 h₁.2 h₂.2
  rw [← LieSubalgebra.toSubmodule_inj, LieSubalgebra.top_toSubmodule, eq_top_iff,
    ← Derivation.sup_iSup_adjointWeightSpace_eq_top T.coordinateMap.hom]
  refine sup_le htorus (iSup₂_le fun χ hχ ↦ ?_)
  obtain ⟨(α : ULift.{u} (Fin r) →₀ ℤ), rfl⟩ := Multiplicative.ofAdd.surjective χ
  by_cases hα : T.IsPositiveRoot B α
  · exact (hpos hα).1
  · simpa only [neg_neg] using
      (hpos ((T.isPositiveRoot_neg_iff hH' hB hBT hχ).mpr hα)).2

end TauCeti.SplitMaximalTorus
