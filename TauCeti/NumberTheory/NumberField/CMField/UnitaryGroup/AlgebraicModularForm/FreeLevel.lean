/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FixedSubmodule
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.Centralizer
public import TauCeti.RepresentationTheory.Coinduced.FreeLevel
import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.GroupTheory.DoubleCoset.Mass

/-!
# Evaluation of algebraic modular forms at a free character level

At a level with trivial rational stabilizers, evaluation identifies the algebraic modular
forms with a product of coefficient spaces. Here the character is allowed to be nontrivial:
its kernel must be open in the ambient finite adelic group so that the reconstructed
coinduced forms are smooth. This gives unrestricted class coordinates for class-sum
pairings and an exact dimension formula. In particular, if a centralizing translation
adjoins a finite cyclic quotient to a trivial-character level and the enlarged level is
free, the fixed space has dimension divided by that relative index.

See Gross, *Algebraic modular forms*, §§4–6, and `New.freeLevelEquiv` and
`New.finrank_levelSpace_smoothFormRep` in `grh/src/Lib/Adelic/AutomorphicForms/HeckeEigenforms.lean`
of [grh-lean](https://github.com/lsernau/grh-lean) at `72fead1`. The fixed-space comparison
is the one in `New.Data.finrank_ker_one_sub_scalingGenerator_le` in
`grh/src/New/UpperBound/Size/ShortColumns.lean`.
-/

public section

open NumberField Representation MulAction

namespace TauCeti.FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {s : ι → ℤˣ} (V : FramedHermitianSpace E s)
  {A W : Type*} [CommSemiring A] [AddCommMonoid W] [Module A W]
  (ρ : Representation A (infiniteAdelicUnitaryGroup E s) W)
  {K : Subgroup (finiteAdelicUnitaryGroup E ι)} (χ : K →* A)

/-- If the level character has open kernel in the ambient group, every coinduced vector of
that character level is smooth. -/
theorem algebraicModularFormsOfLevel_eq_weightSpace_of_isOpen_ker
    (hχ : IsOpen (χ.ker.map K.subtype : Set (finiteAdelicUnitaryGroup E ι))) :
    V.algebraicModularFormsOfLevel ρ K χ =
      weightSpace ((coind V.finiteRationalEmbedding (V.coefficientRep ρ)).comp K.subtype) χ := by
  rw [V.algebraicModularFormsOfLevel_def]
  refine inf_eq_right.mpr fun f hf ↦ (V.mem_algebraicModularForms_iff ρ).mpr ⟨⟨_, hχ⟩, ?_⟩
  rintro _ ⟨k, hk, rfl⟩ g
  simpa only [Subgroup.subtype_apply, χ.mem_ker.mp hk, one_smul] using
    mem_weightSpace_coind_comp_subtype_iff.mp hf k g

variable (c : DoubleCoset.Quotient (V.finiteRationalEmbedding.range :
  Set (finiteAdelicUnitaryGroup E ι)) (K : Set (finiteAdelicUnitaryGroup E ι)) →
    finiteAdelicUnitaryGroup E ι)

variable (hc : ∀ q, DoubleCoset.mk V.finiteRationalEmbedding.range K (c q) = q)
  (hfree : ∀ q, mackeySubgroup (c q) K V.finiteRationalEmbedding.range = ⊥)
  (hχ : IsOpen (χ.ker.map K.subtype : Set (finiteAdelicUnitaryGroup E ι)))

include hc hfree hχ in
/-- At a free character level with open kernel, every tuple of coefficients at the chosen
class representatives is realized by a unique algebraic modular form. -/
noncomputable def algebraicModularFormsOfLevelEvalEquiv :
    V.algebraicModularFormsOfLevel ρ K χ ≃ₗ[A]
      (DoubleCoset.Quotient (V.finiteRationalEmbedding.range :
        Set (finiteAdelicUnitaryGroup E ι)) K → W) :=
  (LinearEquiv.ofEq _ _
    (V.algebraicModularFormsOfLevel_eq_weightSpace_of_isOpen_ker ρ χ hχ)).trans
    (weightSpaceCoindEvalEquiv (V.coefficientRep ρ) V.finiteRationalEmbedding χ c
      V.finiteRationalEmbedding_injective hc hfree)

/-- The free-level equivalence reads off values at the chosen representatives. -/
@[simp↓] theorem algebraicModularFormsOfLevelEvalEquiv_apply
    (f : V.algebraicModularFormsOfLevel ρ K χ)
    (q : DoubleCoset.Quotient (V.finiteRationalEmbedding.range :
      Set (finiteAdelicUnitaryGroup E ι)) K) :
    V.algebraicModularFormsOfLevelEvalEquiv ρ χ c hc hfree hχ f q = f.val.val (c q) := by
  simp only [algebraicModularFormsOfLevelEvalEquiv, LinearEquiv.trans_apply,
    weightSpaceCoindEvalEquiv_apply, LinearEquiv.coe_ofEq_apply]

/-- At a free character level with open kernel, the `finrank` is the number of classes times
the coefficient `finrank`. For an infinite class set the `finrank` is zero. -/
theorem finrank_algebraicModularFormsOfLevel_of_free {k M : Type*} [Field k]
    [AddCommGroup M] [Module k M]
    (σ : Representation k (infiniteAdelicUnitaryGroup E s) M) (ψ : K →* k)
    (hψ : IsOpen (ψ.ker.map K.subtype : Set (finiteAdelicUnitaryGroup E ι)))
    (hK : ∀ g, mackeySubgroup g K V.finiteRationalEmbedding.range = ⊥) :
    Module.finrank k (V.algebraicModularFormsOfLevel σ K ψ) =
      Nat.card (DoubleCoset.Quotient (V.finiteRationalEmbedding.range :
        Set (finiteAdelicUnitaryGroup E ι)) K) * Module.finrank k M := by
  classical
  rw [(V.algebraicModularFormsOfLevelEvalEquiv σ ψ (fun q ↦ q.out) DoubleCoset.out_eq'
    (fun q ↦ hK q.out) hψ).finrank_eq]
  generalize DoubleCoset.Quotient (V.finiteRationalEmbedding.range :
    Set (finiteAdelicUnitaryGroup E ι)) K = C
  cases finite_or_infinite C
  · let _ := Fintype.ofFinite C
    rw [Module.finrank, rank_fun_eq_lift_mul, Cardinal.toNat_mul, Cardinal.toNat_lift,
      Nat.card_eq_fintype_card]
    simp only [Cardinal.toNat_natCast, Module.finrank]
  · -- The infinite-coordinate case uses the zero convention for both `finrank` and `Nat.card`.
    rw [Nat.card_eq_zero_of_infinite, zero_mul]
    cases subsingleton_or_nontrivial M
    · exact Module.finrank_zero_of_subsingleton
    · obtain ⟨v, hv⟩ := exists_ne (0 : M)
      exact (Pi.linearIndependent_single_of_ne_zero (R := k) (ι := C)
        (v := fun _ ↦ v) (fun _ ↦ hv)).finrank_eq_zero_of_infinite

/-- At nested free levels of finite relative index, the dimension upstairs is the relative
index times the dimension downstairs. The character upstairs is the restriction of the
character downstairs. -/
theorem relIndex_mul_finrank_algebraicModularFormsOfLevel {k M : Type*} [Field k]
    [AddCommGroup M] [Module k M]
    (σ : Representation k (infiniteAdelicUnitaryGroup E s) M) (ψ : K →* k)
    {J : Subgroup (finiteAdelicUnitaryGroup E ι)} (hle : J ≤ K) [J.IsFiniteRelIndex K]
    (hψ : IsOpen (ψ.ker.map K.subtype : Set (finiteAdelicUnitaryGroup E ι)))
    (hJ : IsOpen (J : Set (finiteAdelicUnitaryGroup E ι)))
    (hK : ∀ g, mackeySubgroup g K V.finiteRationalEmbedding.range = ⊥) :
    J.relIndex K * Module.finrank k (V.algebraicModularFormsOfLevel σ K ψ) =
      Module.finrank k (V.algebraicModularFormsOfLevel σ J (ψ.comp (Subgroup.inclusion hle))) := by
  have hopen : IsOpen (((ψ.comp (Subgroup.inclusion hle)).ker.map J.subtype :
      Subgroup (finiteAdelicUnitaryGroup E ι)) : Set (finiteAdelicUnitaryGroup E ι)) := by
    convert hψ.inter hJ using 1
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨Subgroup.inclusion hle y, hy, rfl⟩, y.property⟩
    · rintro ⟨⟨y, hy, rfl⟩, hx⟩
      exact ⟨⟨y, hx⟩, hy, rfl⟩
  have hfree (g : finiteAdelicUnitaryGroup E ι) :
      mackeySubgroup g J V.finiteRationalEmbedding.range = ⊥ := by
    refine le_bot_iff.mp (le_trans ?_ (hK g).le)
    intro x hx
    exact mem_mackeySubgroup_iff.mpr ((mem_mackeySubgroup_iff.mp hx).imp_right fun hy ↦ hle hy)
  have hcard := orbitMass_eq_relIndex_mul_of_le (α :=
    (finiteAdelicUnitaryGroup E ι : Type _) ⧸ V.finiteRationalEmbedding.range) hle
  rw [orbitMass_eq_natCard_of_mackeySubgroup_eq_bot hfree,
    orbitMass_eq_natCard_of_mackeySubgroup_eq_bot hK] at hcard
  have hcard' : J.relIndex K * Nat.card (DoubleCoset.Quotient
      (V.finiteRationalEmbedding.range : Set (finiteAdelicUnitaryGroup E ι)) K) =
      Nat.card (DoubleCoset.Quotient (V.finiteRationalEmbedding.range :
        Set (finiteAdelicUnitaryGroup E ι)) J) := by exact_mod_cast hcard.symm
  rw [V.finrank_algebraicModularFormsOfLevel_of_free σ ψ hψ hK,
    V.finrank_algebraicModularFormsOfLevel_of_free σ _ hopen hfree, ← mul_assoc, hcard']

/-- The fixed forms of a centralizing right translation, at trivial character, are exactly
the forms at the level generated by the old level and the translating element. -/
theorem fixedSubmodule_algebraicModularFormsOfLevelCentralizerAction_eq_comap
    (z : Subgroup.centralizer (K : Set (finiteAdelicUnitaryGroup E ι))) :
    (V.algebraicModularFormsOfLevelCentralizerAction ρ (1 : K →* A) z).fixedSubmodule =
      (V.algebraicModularFormsOfLevel ρ (K ⊔ Subgroup.zpowers z.val) 1).comap
        (V.algebraicModularFormsOfLevel ρ K 1).subtype := by
  ext f
  rw [LinearMap.mem_fixedSubmodule_iff, Submodule.mem_comap, Submodule.subtype_apply]
  rw [V.mem_algebraicModularFormsOfLevel_iff ρ]
  have hf := (V.mem_algebraicModularFormsOfLevel_iff ρ).mp f.property
  simp only [MonoidHom.one_apply, one_smul] at hf ⊢
  refine ⟨fun h ↦ ⟨hf.1, ?_⟩, fun h ↦ ?_⟩
  · have hK : K ≤ rightTranslationStabilizer f.val.val :=
      fun g hg ↦ mem_rightTranslationStabilizer.mpr (hf.2 ⟨g, hg⟩)
    have hz : z.val ∈ rightTranslationStabilizer f.val.val := by
      apply mem_rightTranslationStabilizer.mpr
      intro g
      rw [← algebraicModularFormsOfLevelCentralizerAction_apply, h]
    exact fun u ↦ mem_rightTranslationStabilizer.mp
      (sup_le hK (Subgroup.zpowers_le.mpr hz) u.property)
  · refine Subtype.ext (Subtype.ext (funext fun g ↦ ?_))
    rw [algebraicModularFormsOfLevelCentralizerAction_apply]
    exact h.2 ⟨z.val, (le_sup_right : Subgroup.zpowers z.val ≤ _) (Subgroup.mem_zpowers _)⟩ g

/-- The dimension of the fixed forms of a centralizing right translation, multiplied by the
index of the old level in the enlarged free level, is the dimension of all forms at the old
trivial-character level. -/
theorem relIndex_mul_finrank_fixedSubmodule_algebraicModularFormsOfLevelCentralizerAction
    {k M : Type*} [Field k] [AddCommGroup M] [Module k M]
    (σ : Representation k (infiniteAdelicUnitaryGroup E s) M)
    (z : Subgroup.centralizer (K : Set (finiteAdelicUnitaryGroup E ι)))
    [K.IsFiniteRelIndex (K ⊔ Subgroup.zpowers z.val)]
    (hK : IsOpen (K : Set (finiteAdelicUnitaryGroup E ι)))
    (hfree : ∀ g, mackeySubgroup g (K ⊔ Subgroup.zpowers z.val)
      V.finiteRationalEmbedding.range = ⊥) :
    K.relIndex (K ⊔ Subgroup.zpowers z.val) * Module.finrank k
      (V.algebraicModularFormsOfLevelCentralizerAction σ (1 : K →* k) z).fixedSubmodule =
        Module.finrank k (V.algebraicModularFormsOfLevel σ K 1) := by
  have hle : K ≤ K ⊔ Subgroup.zpowers z.val := le_sup_left
  have hforms : V.algebraicModularFormsOfLevel σ (K ⊔ Subgroup.zpowers z.val) 1 ≤
      V.algebraicModularFormsOfLevel σ K 1 := by
    simpa only [MonoidHom.one_comp] using V.algebraicModularFormsOfLevel_mono σ hle 1
  have hopen : IsOpen ((1 : (K ⊔ Subgroup.zpowers z.val :
      Subgroup (finiteAdelicUnitaryGroup E ι)) →* k).ker.map
        (K ⊔ Subgroup.zpowers z.val).subtype : Set (finiteAdelicUnitaryGroup E ι)) := by
    simpa only [MonoidHom.ker_one, Subgroup.map_top, Subgroup.range_subtype] using
      Subgroup.isOpen_mono hle hK
  rw [V.fixedSubmodule_algebraicModularFormsOfLevelCentralizerAction_eq_comap σ z,
    (Submodule.comapSubtypeEquivOfLe hforms).finrank_eq]
  simpa only [MonoidHom.one_comp] using
    V.relIndex_mul_finrank_algebraicModularFormsOfLevel σ 1 hle hopen hK hfree

end TauCeti.FramedHermitianSpace
