/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Frobenius.Partial.Basic
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
public import TauCeti.AlgebraicGeometry.RelativeSpec.Coequalizer
import TauCeti.AlgebraicGeometry.Morphisms.Affine.Pullback
import TauCeti.AlgebraicGeometry.Morphisms.Flat.SchemeTheoreticallyDominant
import TauCeti.AlgebraicGeometry.Pullback.Carrier
import TauCeti.AlgebraicGeometry.Scheme.Opens
import TauCeti.RingTheory.Etale.PartialFrobenius.Descent

/-!
# Functions fixed by the partial Frobenius

Let `K` be a finite field with `q` elements, `X` a scheme over `K`, `Ω` a `K`-algebra and
`P = X ×_K Spec Ω`. The partial Frobenius `id × Frob_Ω` of `P` raises the functions coming from `Ω`
to the power `q` and fixes those coming from `X`. If the spectrum of `Ω` is connected, for instance
if `Ω` is a field, the functions fixed by the partial Frobenius are exactly the functions on `X`.
In other words `X` is the quotient of `P` by the partial Frobenius among the schemes affine over
`X`.

## Main results

* `AlgebraicGeometry.Scheme.partialFrobenius_appLE_eq_self_iff`: over every open of `X`, the
  functions on `P` fixed by the partial Frobenius are the functions on `X`.
* `AlgebraicGeometry.Scheme.isIso_relativeCoequalizerToBase_partialFrobenius`: the relative
  coequalizer over `X` of the partial Frobenius and the identity of `P` is `X`.

## References

* V. G. Drinfeld, *Moduli varieties of `F`-sheaves*, Funct. Anal. Appl. 21 (1987), 107–122.
* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), 719–891, §8.
-/

public section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.Scheme

variable {p : ℕ} [Fact p.Prime] {K Ω : Type u} [Field K] [CharP K p] [CommRing Ω] {P X : Scheme.{u}}
  {fst : P ⟶ X} {f : X ⟶ Spec (.of K)} {g : Spec (.of Ω) ⟶ Spec (.of K)} {a : ℕ}

/-- The partial Frobenius of `X ×_K Spec Ω` raises the functions coming from `Ω` to the power
`q`. -/
theorem partialFrobenius_appLE_baseRingToStructurePresheaf [P.Over (Spec (.of Ω))]
    (h : IsPullback fst (P ↘ Spec (.of Ω)) f g) (ha : Nat.card K = p ^ a) {V V' : P.Opens}
    (e : V' ≤ partialFrobenius h ha ⁻¹ᵁ V) (c : Ω) :
    (partialFrobenius h ha).appLE V V' e ((P.baseRingToStructurePresheaf Ω).app (op V) c) =
      (P.baseRingToStructurePresheaf Ω).app (op V') (c ^ Nat.card K) := by
  have hF : (qPowerFrobenius K g a ha).appLE ⊤ ⊤ (Hom.preimage_top _).ge
      ((ΓSpecIso (.of Ω)).inv c) =
      (ΓSpecIso (.of Ω)).inv c ^ Nat.card K :=
    (congr($(Hom.appLE_eq_app _) _)).trans (qPowerFrobenius_appTop_apply K g a ha _)
  have hP (W : P.Opens) : (P.baseRingToStructurePresheaf Ω).app (op W) =
      (ΓSpecIso (.of Ω)).inv ≫ (P ↘ Spec (.of Ω)).appLE ⊤ W
        (le_top.trans_eq (Hom.preimage_top _).symm) :=
    baseRingToStructurePresheaf_app_eq_appLE Ω P W
  have hc : (P ↘ Spec (.of Ω)).appLE ⊤ V (le_top.trans_eq (Hom.preimage_top _).symm) ≫
      (partialFrobenius h ha).appLE V V' e =
      (qPowerFrobenius K g a ha).appLE ⊤ ⊤ (Hom.preimage_top _).ge ≫
        (P ↘ Spec (.of Ω)).appLE ⊤ V' (le_top.trans_eq (Hom.preimage_top _).symm) := by
    rw [Hom.appLE_comp_appLE, Hom.appLE_comp_appLE]
    exact Hom.congr_appLE _ (partialFrobenius_snd h ha) _ _ _ _
  rw [hP, hP, map_pow, ← CommRingCat.comp_apply, Category.assoc, hc]
  simp only [CommRingCat.comp_apply, hF, map_pow]

variable {snd : P ⟶ Spec (.of Ω)} (h : IsPullback fst snd f g) (ha : Nat.card K = p ^ a)

/-- The case of an affine open of `partialFrobenius_appLE_eq_self_iff`. -/
private theorem partialFrobenius_appLE_eq_self_iff_of_isAffineOpen
    [PreconnectedSpace (PrimeSpectrum Ω)] {U : X.Opens} (hU : IsAffineOpen U)
    (e : fst ⁻¹ᵁ U ≤ partialFrobenius h ha ⁻¹ᵁ fst ⁻¹ᵁ U) (s : Γ(P, fst ⁻¹ᵁ U)) :
    (partialFrobenius h ha).appLE _ _ e s = s ↔ s ∈ Set.range (fst.app U) := by
  obtain ⟨γ, rfl⟩ := Spec.map_surjective g
  let : X.Over (Spec (.of K)) := ⟨f⟩
  let : P.Over (Spec (.of Ω)) := ⟨snd⟩
  let : Algebra K Ω := γ.hom.toAlgebra
  let : Algebra K Γ(X, U) := X.algebraOfOver K U
  let : Algebra Ω Γ(P, fst ⁻¹ᵁ U) := P.algebraOfOver Ω (fst ⁻¹ᵁ U)
  let : Algebra Γ(X, U) Γ(P, fst ⁻¹ᵁ U) := (fst.app U).hom.toAlgebra
  let : Algebra K Γ(P, fst ⁻¹ᵁ U) := ((fst.app U).hom.comp (algebraMap K Γ(X, U))).toAlgebra
  have : IsScalarTower K Γ(X, U) Γ(P, fst ⁻¹ᵁ U) := .of_algebraMap_eq' rfl
  have : IsScalarTower K Ω Γ(P, fst ⁻¹ᵁ U) :=
    Modules.isScalarTower_baseRingToStructurePresheaf_app fst U h.toCommSq
  have : Algebra.IsPushout K Ω Γ(X, U) Γ(P, fst ⁻¹ᵁ U) :=
    algebraIsPushout_baseRingToStructurePresheaf_of_isAffineOpen h hU
  let φ : Γ(P, fst ⁻¹ᵁ U) →ₐ[Γ(X, U)] Γ(P, fst ⁻¹ᵁ U) :=
    { ((partialFrobenius h ha).appLE _ _ e).hom with
      commutes' := app_comp_partialFrobenius_appLE_apply h ha U e }
  exact TauCeti.PartialFrobenius.apply_eq_self_iff_mem_range φ
    (partialFrobenius_appLE_baseRingToStructurePresheaf h ha e) s

/-- **The quotient by the partial Frobenius.** Let `P = X ×_K Spec Ω` for a finite field `K` and a
`K`-algebra `Ω` with connected spectrum. The relative coequalizer over `X` of the partial Frobenius
and the identity of `P` is `X`. -/
theorem isIso_relativeCoequalizerToBase_partialFrobenius [ConnectedSpace (PrimeSpectrum Ω)]
    [IsAffineHom fst] :
    IsIso (Hom.relativeCoequalizerToBase (partialFrobenius h ha) (𝟙 P) fst (by simp)) := by
  have : Nonempty (Spec (.of Ω)) := inferInstanceAs (Nonempty (PrimeSpectrum Ω))
  have : Flat fst := MorphismProperty.of_isPullback h.flip inferInstance
  have : Surjective fst := Pullback.surjective_fst_of_isPullback_of_subsingleton h
  refine isIso_of_forall_isIso_app_preimage _ (𝟙 X) fun U ↦ ?_
  rw [Hom.id_preimage, ConcreteCategory.isIso_iff_bijective]
  have hπ (x) := Hom.relativeCoequalizerToBase_app_comp_relativeCoequalizerπ_appLE_apply
    (partialFrobenius h ha) (𝟙 P) fst (by simp) U.val
    (by rw [← Hom.comp_preimage, Hom.relativeCoequalizerπ_toBase]) x
  refine ⟨fun x y hxy ↦ fst.app_injective _ ((hπ x).symm.trans (hxy ▸ hπ y)), fun y ↦ ?_⟩
  obtain ⟨x, hx⟩ := (partialFrobenius_appLE_eq_self_iff_of_isAffineOpen h ha U.property _ _).mp
    ((Hom.mem_range_relativeCoequalizerπ_id_appLE fst (partialFrobenius h ha) (by simp) U.val
      (by rw [← Hom.comp_preimage, partialFrobenius_fst])).mp ⟨y, rfl⟩)
  exact ⟨x, Hom.relativeCoequalizerπ_appLE_injective _ _ fst _ U.val ((hπ x).trans hx)⟩

/-- **Functions fixed by the partial Frobenius.** Let `P = X ×_K Spec Ω` for a finite field `K` and
a `K`-algebra `Ω` with connected spectrum. Over every open of `X`, the functions on `P` fixed by the
partial Frobenius are the functions on `X`. -/
theorem partialFrobenius_appLE_eq_self_iff [PreconnectedSpace (PrimeSpectrum Ω)] (U : X.Opens)
    (e : fst ⁻¹ᵁ U ≤ partialFrobenius h ha ⁻¹ᵁ fst ⁻¹ᵁ U) (s : Γ(P, fst ⁻¹ᵁ U)) :
    (partialFrobenius h ha).appLE _ _ e s = s ↔ s ∈ Set.range (fst.app U) := by
  cases isEmpty_or_nonempty (PrimeSpectrum Ω) with
  | inl hΩ =>
    -- `P` is empty, so its functions form the zero ring.
    have : IsEmpty (Spec (.of Ω)) := hΩ
    have : IsEmpty P := Function.isEmpty snd
    exact iff_of_true (Subsingleton.elim _ _) ⟨0, Subsingleton.elim _ _⟩
  | inr hΩ =>
    have : ConnectedSpace (PrimeSpectrum Ω) := { toNonempty := hΩ }
    have : IsAffineHom fst :=
      MorphismProperty.of_isPullback (P := @IsAffineHom) h.flip inferInstance
    have := isIso_relativeCoequalizerToBase_partialFrobenius h ha
    refine ⟨fun hs ↦ ?_, ?_⟩
    · obtain ⟨y, rfl⟩ := (Hom.mem_range_relativeCoequalizerπ_id_appLE fst (partialFrobenius h ha)
        (by simp) U e).mpr hs
      obtain ⟨x, rfl⟩ := (ConcreteCategory.bijective_of_isIso ((Hom.relativeCoequalizerToBase
        (partialFrobenius h ha) (𝟙 P) fst (by simp)).app U)).surjective y
      exact ⟨x, by simp⟩
    · rintro ⟨x, rfl⟩
      simp

end AlgebraicGeometry.Scheme
