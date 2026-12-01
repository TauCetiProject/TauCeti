/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Ideles.Congruence
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.CM
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Residue
import TauCeti.NumberTheory.NumberField.Global.Ideles.Ray.OpenSubgroup
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.PrincipalUnits
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Topology

/-!
# Congruence subgroups under division by conjugation

On a sufficiently deep ordinary congruence subgroup, idelic Hilbert 90 takes values in integral
norm-one ideles with trivial reductions at a prescribed finite set of places. This lets ordinary
ray class groups control the finite data of tame norm-one characters.
-/

public section

open IsDedekindDomain NumberField FiniteAdeleRing

namespace TauCeti.GlobalNumberFields

/-- An ordinary congruence subgroup whose image under division by conjugation is integral and
has trivial reductions at the prescribed places. The modulus can be chosen independently of
any weight or character. -/
theorem exists_ideleCongruenceSubgroup_divConj {E : Type} [Field E] [NumberField E] [IsCMField E]
    (Q : Finset (HeightOneSpectrum (𝓞 E))) :
    ∃ 𝔪 : Modulus E, ∀ y ∈ ideleCongruenceSubgroup 𝔪,
      ∃ hy : IdeleGroup.toFiniteIdele (𝓞 E) E (ideleDivConj y).val ∈ integralUnits (𝓞 E) E,
        ∀ w ∈ Q, w.integralUnitsReduction ⟨_, hy⟩ = 1 := by
  let f : IdeleGroup (𝓞 E) E →* (FiniteAdeleRing (𝓞 E) E)ˣ :=
    (IdeleGroup.toFiniteIdele (𝓞 E) E).comp ((cmNormOneIdeles E).subtype.comp
      ideleDivConj.toMonoidHom)
  have hf : Continuous f := (IdeleGroup.continuous_toFiniteIdele _ _).comp
    (continuous_subtypeVal.comp ideleDivConj.continuous)
  let U := (integralUnits (𝓞 E) E).comap f ⊓
    ⨅ w : Q, (unitFiltration (w.val.adicCompletion E) 1).comap
      ((unitsProj E w.val).comp f)
  have hU : IsOpen (U : Set (IdeleGroup (𝓞 E) E)) := by
    simp only [U, Subgroup.coe_inf, Subgroup.coe_iInf, Subgroup.coe_comap]
    exact ((isOpen_integralUnits _ _).preimage hf).inter
      (isOpen_iInter_of_finite fun w ↦ (isOpen_unitFiltration 1).preimage
        ((continuous_unitsProj w.val).comp hf))
  obtain ⟨𝔪, h𝔪⟩ := (isOpen_iff_exists_ideleCongruenceSubgroup_le U).mp hU
  refine ⟨𝔪, fun y hy ↦ ?_⟩
  obtain ⟨hi, hQ⟩ := Subgroup.mem_inf.mp (h𝔪 hy)
  refine ⟨hi, fun w hw ↦ (w.integralUnitsReduction_eq_one_iff _).mpr ?_⟩
  exact Subgroup.mem_iInf.mp hQ ⟨w, hw⟩

end TauCeti.GlobalNumberFields
