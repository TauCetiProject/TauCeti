/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import TauCeti.NumberTheory.NumberField.CMType.InfinitePlace
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.CM
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Residue
import TauCeti.Analysis.Complex.Circle.Basic
import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne
import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.RayRestriction
import TauCeti.NumberTheory.NumberField.Global.Ideles.Ray.ConjugateUnits

/-!
# Finiteness of norm-one critical pairs

Bounded critical weights and a fixed finite set of tame places give finitely many pairs of an
automorphic character and a critical point. After pullback by idelic Hilbert 90, agreement of
weights implies agreement on a common ordinary ray subgroup: its finite components kill the
residue characters. Thus no enumeration of the possible tame characters is needed.

The finiteness statement follows `New.Data.finite_criticalPair` in
`New/Derivatives/Field/ChosenPlaces.lean` of lsernau/grh-lean (revision `72fead1`).
-/

public section

open IsDedekindDomain NumberField FiniteAdeleRing Set

namespace TauCeti.GlobalNumberFields

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

/-- For a CM type and a fixed finite tame support, there are only finitely many pairs of a
principal-trivial norm-one character and a critical point `j` with `1 ≤ j ≤ t`, of weight
`-c` with `j ≤ c(v) ≤ B` at every infinite place. The residue-character presentation is
an existence condition, not part of the pair. -/
theorem finite_normOneCriticalPairs (Φ : CMType E) (Q : Finset (HeightOneSpectrum (𝓞 E)))
    (t B : ℕ) :
    {p : (cmNormOneIdeles E →ₜ* Circle) × ℕ | p.2 ∈ Icc 1 t ∧
      (∀ x : cmNormOneIdeles E, x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → p.1 x = 1) ∧
      ∃ c : InfinitePlace E → ℕ, (∀ v, c v ∈ Icc p.2 B) ∧
        ∃ η : ∀ w : Q, (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E))ˣ →* Circle,
        ∀ (x : cmNormOneIdeles E)
          (hx : IdeleGroup.toFiniteIdele (𝓞 E) E x.val ∈ integralUnits (𝓞 E) E),
          (p.1 x : ℂ) = (∏ v, Φ.completionEmbedding v (v.ideleInfiniteCoord x.val) ^ (-(c v : ℤ))) *
            ∏ w : Q, (η w (w.val.integralUnitsReduction ⟨_, hx⟩) : ℂ)}.Finite := by
  obtain ⟨𝔪, h𝔪⟩ := exists_ideleCongruenceSubgroup_divConj Q
  let W := InfinitePlace E → Iic B
  have : Finite W := Pi.finite
  let A (c : W) (x : cmNormOneIdeles E) : ℂ :=
    ∏ v, Φ.completionEmbedding v (v.ideleInfiniteCoord x.val) ^ (-((c v : ℕ) : ℤ))
  let S (c : W) : Set (cmNormOneIdeles E →ₜ* Circle) :=
    {χ | (∀ x : cmNormOneIdeles E, x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → χ x = 1) ∧
      ∀ y ∈ ideleCongruenceSubgroup 𝔪, (χ (ideleDivConj y) : ℂ) = A c (ideleDivConj y)}
  have hS (c : W) : (S c).Finite := by
    by_cases h : (S c).Nonempty
    · obtain ⟨ψ, hψ⟩ := h
      let inc : Circle →ₜ* ℂˣ := ⟨Circle.toUnits, Circle.continuous_toUnits⟩
      let pull (χ : S c) : HeckeCharacter E := HeckeCharacter.ofNormOne
        (inc.comp χ.val) (by
          intro x hx
          exact (congrArg Circle.toUnits (χ.property.1 x hx)).trans (map_one _))
      have hpull_apply (χ : S c) (y : IdeleGroup (𝓞 E) E) :
          (pull χ (QuotientGroup.mk y) : ℂ) = (χ.val (ideleDivConj y) : ℂ) :=
        congrArg (fun u : ℂˣ ↦ (u : ℂ))
          (HeckeCharacter.ofNormOne_apply_mk (inc.comp χ.val) _ y)
      have hpull : Function.Injective pull := by
        intro χ χ' he
        apply Subtype.ext
        ext x
        obtain ⟨y, rfl⟩ := ideleDivConj_surjective x
        have he' := DFunLike.congr_fun he (QuotientGroup.mk y)
        simpa only [hpull_apply] using congrArg (fun u : ℂˣ ↦ (u : ℂ)) he'
      let F : raySubgroup 𝔪 → ℂˣ := fun z ↦ pull ⟨ψ, hψ⟩ z
      have hF (χ : S c) (z : raySubgroup 𝔪) : pull χ z = F z := by
        obtain ⟨y, hy, he⟩ := mem_raySubgroup_iff.mp z.property
        dsimp only [F]
        rw [← he]
        apply Units.ext
        -- The ray-subgroup membership lemma uses the bundled quotient map.
        change (pull χ (QuotientGroup.mk y) : ℂ) = pull ⟨ψ, hψ⟩ (QuotientGroup.mk y)
        rw [hpull_apply, hpull_apply]
        exact (χ.property.2 y hy).trans (hψ.2 y hy).symm
      have := (HeckeCharacter.finite_setOf_eqOn_raySubgroup 𝔪 F).to_subtype
      exact Set.finite_coe_iff.mp (Finite.of_injective
        (fun χ : S c ↦ (⟨pull χ, hF χ⟩ : {χ : HeckeCharacter E | ∀ z : raySubgroup 𝔪, χ z = F z}))
        (fun χ χ' hχ ↦ hpull (congrArg Subtype.val hχ)))
    · exact (not_nonempty_iff_eq_empty.mp h).symm ▸ finite_empty
  refine ((finite_iUnion hS).prod (finite_Icc 1 t)).subset ?_
  rintro ⟨χ, j⟩ ⟨hj, hχ, c, hc, η, hη⟩
  let c' : W := fun v ↦ ⟨c v, (hc v).2⟩
  refine ⟨mem_iUnion.mpr ⟨c', hχ, fun y hy ↦ ?_⟩, hj⟩
  obtain ⟨hint, hred⟩ := h𝔪 y hy
  have hprod : ∏ w : Q, (η w (w.val.integralUnitsReduction ⟨_, hint⟩) : ℂ) = 1 :=
    Finset.prod_eq_one fun w _ ↦ by rw [hred w w.property, map_one]; rfl
  simpa only [hprod, mul_one, A, c'] using hη (ideleDivConj y) hint

end TauCeti.GlobalNumberFields
