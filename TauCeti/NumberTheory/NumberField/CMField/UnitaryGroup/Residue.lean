/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PrincipalLevel
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Residue
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map

/-!
# Simultaneous residue reduction of integral adelic unitary matrices

The reductions at selected places form a single group homomorphism. For finitely many places,
its kernel is the principal level of their product ideal, viewed inside the integral group.
In particular, two integral lifts of the same residue tuple differ by the principal level.

The residue group and its use in translating principal-level forms follow `New.Data.chosenGL`
and `New.Data.principalRep` in `New/UpperBound/Objects/{LabelsAndIndexTypes,Rows}.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh).
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti

variable (E : Type*) [Field E] [NumberField E] [IsCMField E]
variable (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- Reduce an integral adelic unitary matrix at the places in `S`. The map does not
require the places to split; splitting is relevant to surjectivity, not to reduction. -/
noncomputable def integralAdelicUnitaryResidueReduction (S : Set (HeightOneSpectrum (𝓞 E))) :
    integralAdelicUnitaryGroup E ι →*
      (∀ v : S, GL ι (IsLocalRing.ResidueField (v.val.adicCompletionIntegers E))) :=
  MonoidHom.pi fun v ↦
    (GeneralLinearGroup.map ((IsLocalRing.residue _).comp (integralProj E v.val))).comp
      ((unitarySubgroup _).subtype.comp (integralAdelicUnitaryGroupEquiv E ι).symm.toMonoidHom)

/-- The residue component is entrywise reduction of the integral matrix coordinate. -/
@[simp] theorem integralAdelicUnitaryResidueReduction_apply
    (S : Set (HeightOneSpectrum (𝓞 E))) (g : integralAdelicUnitaryGroup E ι) (v : S) :
    integralAdelicUnitaryResidueReduction E ι S g v =
      GeneralLinearGroup.map ((IsLocalRing.residue _).comp (integralProj E v.val))
        (((integralAdelicUnitaryGroupEquiv E ι).symm g : unitarySubgroup _) :
          GL ι (integralAdeles (𝓞 E) E)) := (rfl)

/-- The residue component can be computed from any integral matrix representing the projection
of the original finite adelic matrix to the local field. -/
theorem integralAdelicUnitaryResidueReduction_apply_of_local_lift
    (S : Set (HeightOneSpectrum (𝓞 E))) (g : integralAdelicUnitaryGroup E ι) (v : S)
    (b : GL ι (v.val.adicCompletionIntegers E))
    (hb : GeneralLinearGroup.map (v.val.adicCompletionIntegers E).subtype b =
      GeneralLinearGroup.map (proj E v.val).toRingHom
        ((g : finiteAdelicUnitaryGroup E ι) : GL ι 𝔸ᶠ[E])) :
    integralAdelicUnitaryResidueReduction E ι S g v =
      GeneralLinearGroup.map (IsLocalRing.residue _) b := by
  let a := (((integralAdelicUnitaryGroupEquiv E ι).symm g : unitarySubgroup _) :
    GL ι (integralAdeles (𝓞 E) E))
  have ha : integralGL E ι a = ((g : finiteAdelicUnitaryGroup E ι) : GL ι 𝔸ᶠ[E]) := by
    rw [← coe_integralAdelicUnitaryGroupEquiv, MulEquiv.apply_symm_apply]
  have heq : GeneralLinearGroup.map (integralProj E v.val) a = b := by
    apply GeneralLinearGroup.map_injective (f := (v.val.adicCompletionIntegers E).subtype)
      Subtype.val_injective
    rw [hb, ← ha]
    ext i j
    simp [GeneralLinearGroup.map_apply, integralGL_def]
  rw [integralAdelicUnitaryResidueReduction_apply, GeneralLinearGroup.map_comp,
    GeneralLinearGroup.map_comp_apply, heq]

/-- For a finite set of places, reduction is trivial precisely at the principal level of
their product ideal. This also covers the empty set, whose principal level is the full
integral group. -/
@[simp] theorem ker_integralAdelicUnitaryResidueReduction
    (S : Finset (HeightOneSpectrum (𝓞 E))) :
    (integralAdelicUnitaryResidueReduction E ι (S : Set _)).ker =
      (principalUnitaryLevel E ι (∏ v ∈ S, v.asIdeal)).subgroupOf
        (integralAdelicUnitaryGroup E ι) := by
  ext g
  let a := (((integralAdelicUnitaryGroupEquiv E ι).symm g : unitarySubgroup _) :
    GL ι (integralAdeles (𝓞 E) E))
  have ha : integralGL E ι a = ((g : finiteAdelicUnitaryGroup E ι) : GL ι 𝔸ᶠ[E]) := by
    rw [← coe_integralAdelicUnitaryGroupEquiv, MulEquiv.apply_symm_apply]
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, mem_principalUnitaryLevel_iff, ← ha]
  simp only [(integralGL_injective E ι).eq_iff, exists_eq_left]
  rw [completedIdeal_prod_eq_iInf E (fun v _ w _ hvw ↦ v.isCoprime_of_ne w hvw)]
  simp only [funext_iff, Pi.one_apply, integralAdelicUnitaryResidueReduction_apply,
    Submodule.mem_iInf, ← ker_residue_comp_integralProj, RingHom.mem_ker, map_sub, sub_eq_zero]
  -- Check the reduction one place and one matrix entry at a time.
  have hentry (v : (S : Set _)) :
      GeneralLinearGroup.map ((IsLocalRing.residue _).comp (integralProj E v.val)) a = 1 ↔
        ∀ i j, ((IsLocalRing.residue _).comp (integralProj E v.val)) (a i j) =
          ((IsLocalRing.residue _).comp (integralProj E v.val)) ((1 : GL ι _) i j) := by
    conv_lhs => rw [← map_one (GeneralLinearGroup.map
      ((IsLocalRing.residue _).comp (integralProj E v.val))), GeneralLinearGroup.ext_iff]
    simp only [GeneralLinearGroup.map_apply]
  exact ⟨fun h i j v hv ↦ (hentry ⟨v, hv⟩).mp (h ⟨v, hv⟩) i j,
    fun h v ↦ (hentry v).mpr (fun i j ↦ h i j v.val v.property)⟩

end TauCeti
