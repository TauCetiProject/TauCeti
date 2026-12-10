/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PrincipalLevel
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Support
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitPlace.Basic
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Residue.Level

/-!
# Reduction of `K₀` modulo an ideal prime to its conjugate

Let `E` be a CM field, `G_f = U(1_n)(𝔸_f)` its finite adelic unitary group,
`K₀ = G_f ∩ GL_n(Ô)` its integral subgroup and `N` an ideal of `𝓞_E` such that no prime divides both
`N` and its conjugate (an ideal prime to its conjugate). Then reduction modulo `NÔ`,
`K₀ → GL_n(Ô ⧸ NÔ)` (`TauCeti.integralAdelicUnitaryReduction`), is surjective, and every element of
`GL_n(Ô ⧸ NÔ)` has a preimage whose components are `1` outside the places dividing `N` and their
conjugates. Consequently the index of the principal level `K(N)` in `K₀` is the order of
`GL_n(Ô ⧸ NÔ)`.

The places `w` dividing `N` are split and pairwise non-conjugate, so a lift of the residue matrix
to `GL_n(𝒪_w)` can be prescribed independently at each of them
(`TauCeti.integralAdelicUnitaryGroup.exists_mem_supportedOn_integralProj_eq`); congruence modulo
`NÔ` only sees the components at these places
(`IsDedekindDomain.FiniteAdeleRing.mem_completedIdeal_of_forall_integralProj_eq_zero`).

## Main results

* `TauCeti.exists_mem_supportedOn_integralAdelicUnitaryReduction_eq`: every element of
  `GL_n(Ô ⧸ NÔ)` is the reduction of an element of `K₀` supported on the places dividing `N` and
  their conjugates.
* `TauCeti.integralAdelicUnitaryReduction_surjective`: reduction `K₀ → GL_n(Ô ⧸ NÔ)` is surjective.
* `TauCeti.relIndex_principalUnitaryLevel`: `[K₀ : K(N)] = |GL_n(Ô ⧸ NÔ)|`.

## Attribution

Ported from leanprover-community/riemann-hypothesis at bc0e48a9c6,
`src/Lib/ClassField/HeckeCharacter/TameModulus.lean` (`New.Rows.exists_reductionGL_eq`,
`New.Rows.reductionGL_surjective`, `New.Modulus.stdLevelIndex_levelOfSubgroup`) (Apache-2.0;
descends from lsernau/grh-lean).
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IsDedekindDomain.FiniteAdeleRing
open IsLocalRing Matrix NumberField NumberField.IsCMField

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {N : Ideal (𝓞 E)}

open integralAdelicUnitaryGroup finiteAdelicUnitaryGroup

/-- Let `N` be an ideal of `𝓞_E` such that no place divides both `N` and its conjugate. Every
element of `GL_n(Ô ⧸ NÔ)` is the reduction modulo `NÔ` of an element of `K₀` whose components are
`1` outside the places dividing `N` and their conjugates. -/
theorem exists_mem_supportedOn_integralAdelicUnitaryReduction_eq
    (hN : ∀ w : HeightOneSpectrum (𝓞 E), N ≤ w.asIdeal → ¬N ≤ w.conjPlace.asIdeal)
    (x : GL ι (integralAdeles (𝓞 E) E ⧸ completedIdeal E N)) :
    ∃ g : integralAdelicUnitaryGroup E ι,
      (g : finiteAdelicUnitaryGroup E ι) ∈
          supportedOn E ι {w | N ≤ w.asIdeal ∨ N ≤ w.conjPlace.asIdeal} ∧
        integralAdelicUnitaryReduction E ι N g = x := by
  choose M hM using fun i j ↦ Ideal.Quotient.mk_surjective
    ((x : Matrix ι ι (integralAdeles (𝓞 E) E ⧸ completedIdeal E N)) i j)
  -- At a place `w` dividing `N`, the residue matrix of `M` is the image of `x`, hence invertible.
  have hunit (w : {w : HeightOneSpectrum (𝓞 E) // N ≤ w.asIdeal}) :
      IsUnit ((Matrix.of M).map (integralProj E w.val)) := by
    let φ : integralAdeles (𝓞 E) E ⧸ completedIdeal E N →+*
        ResidueField (w.val.adicCompletionIntegers E) :=
      Ideal.Quotient.lift _ ((residue _).comp (integralProj E w.val)) fun a ha ↦
        (w.val.residue_integralProj_eq_zero_iff a).2 (completedIdeal_mono E w.property ha)
    have hφ : ((Matrix.of M).map (integralProj E w.val)).map (residue _) =
        (GeneralLinearGroup.map φ x : Matrix ι ι _) := by
      ext i j
      simp [φ, ← hM i j]
    rw [← Matrix.isUnit_map_iff (residue _), hφ]
    exact Units.isUnit _
  obtain ⟨g, hsupp, hproj⟩ := exists_mem_supportedOn_integralProj_eq (ι := ι)
    (w := Subtype.val) Subtype.val_injective
    (fun i j h ↦ hN i.val i.property (by rw [h]; exact j.property))
    fun w ↦ (hunit w).unit
  refine ⟨g, supportedOn_mono ?_ hsupp, ?_⟩
  · simp only [Set.iUnion_subset_iff, Set.insert_subset_iff, Set.singleton_subset_iff,
      Set.mem_ofPred_eq, conjPlace_conjPlace]
    exact fun w ↦ ⟨.inl w.property, .inr w.property⟩
  -- The entries of the integral matrix of `g` agree with `M` at every place dividing `N`.
  obtain ⟨h, rfl⟩ := (integralAdelicUnitaryGroupEquiv E ι).surjective g
  refine GeneralLinearGroup.ext fun i j ↦ ?_
  rw [integralAdelicUnitaryReduction_apply, MulEquiv.symm_apply_apply,
    GeneralLinearGroup.map_apply, ← hM i j, Ideal.Quotient.eq]
  refine mem_completedIdeal_of_forall_integralProj_eq_zero fun v hv ↦ ?_
  have hv' := (GeneralLinearGroup.ext_iff _ _).1 (hproj ⟨v, hv⟩) i j
  simp only [integralProj_integralAdelicUnitaryGroupEquiv, GeneralLinearGroup.map_apply,
    IsUnit.unit_spec, Matrix.map_apply, Matrix.of_apply] at hv'
  rw [map_sub, hv', sub_self]

/-- For an ideal `N` of `𝓞_E` such that no place divides both `N` and its conjugate, reduction
`K₀ → GL_n(Ô ⧸ NÔ)` modulo `NÔ` is surjective. -/
theorem integralAdelicUnitaryReduction_surjective
    (hN : ∀ w : HeightOneSpectrum (𝓞 E), N ≤ w.asIdeal → ¬N ≤ w.conjPlace.asIdeal) :
    Function.Surjective (integralAdelicUnitaryReduction E ι N) := fun x ↦
  (exists_mem_supportedOn_integralAdelicUnitaryReduction_eq hN x).imp fun _ ↦ And.right

/-- For an ideal `N` of `𝓞_E` such that no place divides both `N` and its conjugate, the index of
the principal level `K(N)` in `K₀` is the order of `GL_n(Ô ⧸ NÔ)`. -/
theorem relIndex_principalUnitaryLevel
    (hN : ∀ w : HeightOneSpectrum (𝓞 E), N ≤ w.asIdeal → ¬N ≤ w.conjPlace.asIdeal) :
    (principalUnitaryLevel E ι N).relIndex (integralAdelicUnitaryGroup E ι) =
      Nat.card (GL ι (integralAdeles (𝓞 E) E ⧸ completedIdeal E N)) := by
  rw [Subgroup.relIndex, ← ker_integralAdelicUnitaryReduction, Subgroup.index_ker,
    MonoidHom.range_eq_top_of_surjective _ (integralAdelicUnitaryReduction_surjective hN),
    Subgroup.card_top]

end TauCeti
