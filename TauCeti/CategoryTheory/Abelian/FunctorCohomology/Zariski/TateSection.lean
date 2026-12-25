/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.Grp.TateSection
public import TauCeti.Algebra.Homology.Ext.EquivFor.Basic
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Zariski.Excision
import TauCeti.Algebra.Category.Grp.Preadditive

/-!
# Tensoring torsion coefficients with a cyclotomic Tate section is an `Ext`-equivalence

Let `ι : C ⥤ CommRingCat` be a ring-valued functor and `ε` a compatible family of cyclotomic
systems of roots of unity of order `n` in the rings `ι.obj c`, packaged as the section
`CategoryTheory.Functor.tateSectionOfCyclotomic` of the Tate module functor
`𝕋 = (ι ⋙ CommRingCat.additiveUnits).tateFunctor`.

Suppose that the localization of every `ι.obj c` at every maximal ideal is a domain in which `n`
is nonzero (for instance, `n` is a unit in every `ι.obj c` and these localizations are domains).
Then for every functor `S : C ⥤ AddCommGrpCat` killed by `n` and every coefficient functor `F`
with Zariski descent for `ι`, the natural map `S ⟶ S ⊗ 𝕋`, `s ↦ s ⊗ₜ ε`, induces bijections on
`Extᵏ(-, F)` in every degree `k`
(`CategoryTheory.Functor.isExtEquivFor_tensorSectionNatTrans_tateSectionOfCyclotomic`).

The proof combines the pointwise injectivity and the Zariski-local surjectivity of `S ⟶ S ⊗ 𝕋`
proved in `TauCeti.Algebra.Category.Grp.TateSection`: its kernel vanishes and its cokernel is
Zariski-locally zero, so Zariski excision (`CategoryTheory.isExtEquivFor_of_isZariskiLocallyZero`)
applies.

Consequently every functor `M` killed by `n` with Zariski descent for `ι` carries a unique action
`μ_M : M ⊗ 𝕋 ⟶ M` of the Tate module, a retraction of `s ↦ s ⊗ₜ ε`
(`CategoryTheory.Functor.existsUnique_tensorSectionNatTrans_app_comp_eq_id`), and every class in
`Extᵏ(K, M)` from a functor `K` killed by `n` commutes with these actions
(`CategoryTheory.Functor.mk₀_comp_eq_mapExactFunctor_comp_mk₀_of_tateSectionOfCyclotomic`).

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/Cohomology/ProjectiveLine/ChernClass.lean`
(`New.Variety.isCohomEquiv_tensorPoint_tateGen`), generalized from functors to tests over an
absolutely integrally closed local ring with `n` invertible to arbitrary ring-valued functors whose
localizations at maximal ideals are domains in which `n` is nonzero. The action of the Tate module
and its commutation with classes are adapted from `New.Variety.TorsionCoeff.tateAction` and
`New.Variety.TorsionCoeff.tateAction_comm` in the same file, as in
leanprover-community/riemann-hypothesis at `bc0e48a9c6`, for a single category `C`.
-/

public section

open CategoryTheory Limits

universe t w v u

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] (ι : C ⥤ CommRingCat.{max u v w}) {n : ℕ}
  (ε : ∀ c : C, Multiplicative ℚ →* (ι.obj c)ˣ)
  (hε_nat : ∀ {c d : C} (f : c ⟶ d),
    (Units.map (ι.map f).hom.toMonoidHom).comp (ε c) = ε d)
  (hε_root : ∀ c : C,
    (Polynomial.cyclotomic n (ι.obj c)).IsRoot ((ε c) (Multiplicative.ofAdd (n : ℚ)⁻¹) : ι.obj c))

/-- Let `ε` be a compatible family of cyclotomic systems of roots of unity of order `n` along
`ι`, such that every localization of every `ι.obj c` at a maximal ideal is a domain in which `n` is
nonzero. If `S` is killed by `n` and `F` has Zariski descent for `ι`, then `S ⟶ S ⊗ 𝕋`,
`s ↦ s ⊗ₜ ε`, is an `Ext`-equivalence for `F`. -/
theorem isExtEquivFor_tensorSectionNatTrans_tateSectionOfCyclotomic
    [HasExt.{t} (C ⥤ AddCommGrpCat.{max u v w})]
    (hdom : ∀ (c : C) (m : Ideal (ι.obj c)) [m.IsMaximal], IsDomain (Localization.AtPrime m))
    (hn : ∀ (c : C) (m : Ideal (ι.obj c)) [m.IsMaximal], (n : Localization.AtPrime m) ≠ 0)
    {F : C ⥤ AddCommGrpCat.{max u v w}} (hF : HasZariskiDescent.{t} ι F)
    {S : C ⥤ AddCommGrpCat.{max u v w}} (hS : ∀ (c : C) (s : S.obj c), n • s = 0) :
    IsExtEquivFor.{t} F ((tensorSectionNatTrans (ι.tateSectionOfCyclotomic ε hε_root)
      (ι.tateSectionOfCyclotomic_naturality ε hε_nat hε_root)).app S) := by
  set α := (tensorSectionNatTrans (ι.tateSectionOfCyclotomic ε hε_root)
    (ι.tateSectionOfCyclotomic_naturality ε hε_nat hε_root)).app S
  refine isExtEquivFor_of_isZariskiLocallyZero ι hF α
    ((isZariskiLocallyZero_def ι _).mpr fun c k m hm ↦ ?_)
    ((isZariskiLocallyZero_def ι _).mpr fun c x m hm ↦ ?_)
  · -- The kernel vanishes: `S ⟶ S ⊗ 𝕋` is injective at `c`, through the localization at `m`.
    have := hdom c m
    have : NeZero (n : Localization.AtPrime m) := ⟨hn c m⟩
    have hk : (kernel.ι α).app c k = 0 :=
      ι.tensorSectionNatTrans_tateSectionOfCyclotomic_app_app_injective ε hε_nat hε_root (hS c)
        (algebraMap (ι.obj c) (Localization.AtPrime m))
        ((NatTrans.app_apply_eq_zero_of_comp_eq_zero (kernel.condition α) c k).trans
          (map_zero _).symm)
    obtain rfl : k = 0 :=
      (AddCommGrpCat.mono_iff_injective ((kernel.ι α).app c)).mp inferInstance
        (hk.trans (map_zero _).symm)
    exact ⟨1, (Ideal.ne_top_iff_one m).mp hm.ne_top, fun d f _ ↦ map_zero _⟩
  · -- The cokernel is Zariski-locally zero, by local surjectivity of `S ⟶ S ⊗ 𝕋` at `m`.
    have := hdom c m
    have : NeZero (n : Localization.AtPrime m) := ⟨hn c m⟩
    obtain ⟨y, rfl⟩ :=
      (AddCommGrpCat.epi_iff_surjective ((cokernel.π α).app c)).mp inferInstance x
    obtain ⟨a, ha, hsurj⟩ :=
      ι.exists_notMem_mem_range_tensorSectionNatTrans_tateSectionOfCyclotomic_app_app
        ε hε_nat hε_root (hS c) y m
    refine ⟨a, ha, fun d f hfa ↦ ?_⟩
    obtain ⟨s, hs⟩ := hsurj d f hfa
    rw [← NatTrans.naturality_apply (cokernel.π α)]
    exact (congrArg ((cokernel.π α).app d) hs).symm.trans
      (NatTrans.app_apply_eq_zero_of_comp_eq_zero (cokernel.condition α) d s)

variable [HasExt.{t} (C ⥤ AddCommGrpCat.{max u v w})]
  (hdom : ∀ (c : C) (m : Ideal (ι.obj c)) [m.IsMaximal], IsDomain (Localization.AtPrime m))
  (hn : ∀ (c : C) (m : Ideal (ι.obj c)) [m.IsMaximal], (n : Localization.AtPrime m) ≠ 0)

include hdom hn in
/-- Let `ε` be a compatible family of cyclotomic systems of roots of unity of order `n` along
`ι`, such that every localization of every `ι.obj c` at a maximal ideal is a domain in which `n` is
nonzero. If `M` is killed by `n` and has Zariski descent for `ι`, there is a unique morphism
`μ : M ⊗ 𝕋 ⟶ M` whose composite with `s ↦ s ⊗ₜ ε` is the identity of `M`: the action of the Tate
module `𝕋` on `M`. -/
theorem existsUnique_tensorSectionNatTrans_app_comp_eq_id {M : C ⥤ AddCommGrpCat.{max u v w}}
    (hM : HasZariskiDescent.{t} ι M) (hMn : ∀ (c : C) (s : M.obj c), n • s = 0) :
    ∃! μ : ((objectwiseTensor C).flip.obj (ι ⋙ CommRingCat.additiveUnits).tateFunctor).obj M ⟶ M,
      (tensorSectionNatTrans (ι.tateSectionOfCyclotomic ε hε_root)
        (ι.tateSectionOfCyclotomic_naturality ε hε_nat hε_root)).app M ≫ μ = 𝟙 M := by
  have h := isExtEquivFor_tensorSectionNatTrans_tateSectionOfCyclotomic ι ε hε_nat hε_root hdom hn
    hM hMn
  exact h.bijective_precomp.existsUnique (𝟙 M)

include hdom hn in
/-- Let `ε` be a compatible family of cyclotomic systems of roots of unity of order `n` along
`ι`, such that every localization of every `ι.obj c` at a maximal ideal is a domain in which `n` is
nonzero. Every class `T ∈ Extᵏ(K, M)`, from a functor `K` killed by `n` to a functor `M` with
Zariski descent for `ι`, commutes with actions `μ_K`, `μ_M` of the Tate module `𝕋` (morphisms whose
composites with `s ↦ s ⊗ₜ ε` are the identities): `μ_K` followed by `T` is `T ⊗ 𝕋` followed by
`μ_M`. -/
theorem mk₀_comp_eq_mapExactFunctor_comp_mk₀_of_tateSectionOfCyclotomic
    {K M : C ⥤ AddCommGrpCat.{max u v w}} (hKn : ∀ (c : C) (s : K.obj c), n • s = 0)
    (hM : HasZariskiDescent.{t} ι M)
    {μK : ((objectwiseTensor C).flip.obj (ι ⋙ CommRingCat.additiveUnits).tateFunctor).obj K ⟶ K}
    (hμK : (tensorSectionNatTrans (ι.tateSectionOfCyclotomic ε hε_root)
        (ι.tateSectionOfCyclotomic_naturality ε hε_nat hε_root)).app K ≫ μK = 𝟙 K)
    {μM : ((objectwiseTensor C).flip.obj (ι ⋙ CommRingCat.additiveUnits).tateFunctor).obj M ⟶ M}
    (hμM : (tensorSectionNatTrans (ι.tateSectionOfCyclotomic ε hε_root)
        (ι.tateSectionOfCyclotomic_naturality ε hε_nat hε_root)).app M ≫ μM = 𝟙 M)
    {k : ℕ} (T : Abelian.Ext.{t} K M k) :
    (Abelian.Ext.mk₀ μK).comp T (zero_add k) =
      (T.mapExactFunctor ((objectwiseTensor C).flip.obj
        (ι ⋙ CommRingCat.additiveUnits).tateFunctor)).comp (Abelian.Ext.mk₀ μM) (add_zero k) := by
  have h := isExtEquivFor_tensorSectionNatTrans_tateSectionOfCyclotomic ι ε hε_nat hε_root hdom hn
    hM hKn
  exact Abelian.Ext.mk₀_comp_eq_mapExactFunctor_comp_mk₀ _ h hμK hμM T

end CategoryTheory.Functor
