/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.FlatBaseChange
public import TauCeti.AlgebraicGeometry.Modules.BaseStalk
public import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
import TauCeti.AlgebraicGeometry.Cohomology.FiberVanishing
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.VectorBundle.Stalk

/-!
# Degree-zero base change from fibre vanishing for proper families

For a proper scheme morphism over a locally Noetherian base and a coherent
coefficient sheaf flat over the base, vanishing of first cohomology on the fibres
gives finite locally free sections. Their canonical comparison under arbitrary
base change is an isomorphism. The proof works on affine charts of the base,
using the affine fibre-vanishing criterion for cohomology.
-/

public section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits TensorProduct
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry

noncomputable section

variable {X S : Scheme.{u}} (f : X ⟶ S) (M : X.Modules)

/-- On each affine open of the base, the stalks of the restricted coefficient sheaf
are flat over the coordinate ring of that open. -/
@[expose]
def flatStalksOnAffineOpens : Prop :=
  ∀ (U : S.Opens) (hU : IsAffineOpen U),
    let W := f ⁻¹ᵁ U
    let R := Γ(S, U)
    let N := (Scheme.Modules.pullback W.ι).obj M
    let : W.toScheme.Over (Spec (.of R)) := ⟨f.resLE U W le_rfl ≫ hU.isoSpec.hom⟩
    ∀ x : W.toScheme,
      let : Module R (N.presheaf.stalk x) := N.stalkBaseModule x R
      Module.Flat R (N.presheaf.stalk x)

/-- On each affine open of the base, the first cohomology vanishes on the fibres
over its closed points. -/
@[expose]
def subsingletonCohomologyOneOnAffineClosedFibers : Prop :=
  ∀ (U : S.Opens) (hU : IsAffineOpen U),
    ∀ (I : Ideal Γ(S, U)) [I.IsMaximal],
      Subsingleton (Cohomology ((Scheme.Modules.pullback (pullback.fst
        (f.resLE U (f ⁻¹ᵁ U) le_rfl ≫ hU.isoSpec.hom)
        (Spec.map (CommRingCat.ofHom (algebraMap Γ(S, U) I.ResidueField))))).obj
          ((Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).obj M)) 1)

private theorem isProper_resLE_comp_isoSpec [IsProper f] {U : S.Opens} (hU : IsAffineOpen U) :
    IsProper (f.resLE U (f ⁻¹ᵁ U) le_rfl ≫ hU.isoSpec.hom) := by
  have : IsProper (f.resLE U (f ⁻¹ᵁ U) le_rfl) := by
    rw [Scheme.Hom.resLE_eq_morphismRestrict]
    infer_instance
  infer_instance

variable [IsProper f] [IsLocallyNoetherian S] [M.IsFinitePresentation]
  (hM : flatStalksOnAffineOpens f M) (h₁ : subsingletonCohomologyOneOnAffineClosedFibers f M)

include hM h₁ in
/-- When first cohomology vanishes on the closed fibres of each affine chart, the
zeroth higher direct image is finite locally free. -/
theorem isFiniteLocallyFree_higherDirectImage_zero_of_fiberVanishing :
    isFiniteLocallyFree S ((f.higherDirectImage 0).obj M) := by
  refine (((f.higherDirectImage 0).obj M).isFiniteLocallyFree_iff_forall_isAffineOpen).2 ?_
  intro U hU
  let R := Γ(S, U)
  let W := f ⁻¹ᵁ U
  let N := (Scheme.Modules.pullback W.ι).obj M
  let : W.toScheme.Over (Spec (.of R)) := ⟨f.resLE U W le_rfl ≫ hU.isoSpec.hom⟩
  have : IsProper (W.toScheme ↘ Spec (.of R)) := isProper_resLE_comp_isoSpec f hU
  have : IsNoetherianRing R := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have : CompactSpace W :=
    QuasiCompact.compactSpace_of_compactSpace (W.toScheme ↘ Spec (.of R))
  have : W.toScheme.IsSeparated := Scheme.IsSeparated.of_isSeparated (W.toScheme ↘ Spec (.of R))
  have hfin := finite_cohomology_of_isProper R N
  have := hfin 0
  have := projective_cohomology_zero_of_forall_subsingleton_cohomology_one_fiber
    N (hM U hU) hfin (h₁ U hU)
  let e := (f.higherDirectImageSectionsLinearEquiv M 0 hU).trans
    (cohomologyOnTopBaseLinearEquiv N R 0)
  exact ⟨Module.Finite.equiv e.symm, Module.Projective.of_equiv e.symm⟩

include hM h₁ in
/-- With the same fibre vanishing hypothesis the zeroth higher direct image
commutes with arbitrary base change. -/
theorem isIso_higherDirectImageBaseChange_zero_of_fiberVanishing
    {S' X' : Scheme.{u}} {g : S' ⟶ S} {f' : X' ⟶ S'} {g' : X' ⟶ X}
    (H : IsPullback g' f' f g) : IsIso ((higherDirectImageBaseChange H.w 0).app M) := by
  refine H.isIso_higherDirectImageBaseChange_app_of_affineOpens 0 M ?_
  intro U hU V hV hVU
  let R := Γ(S, U)
  let A := Γ(S', V)
  let W := f ⁻¹ᵁ U
  let W' := f' ⁻¹ᵁ V
  let N := (Scheme.Modules.pullback W.ι).obj M
  let : Algebra R A := (g.appLE U V hVU).hom.toAlgebra
  let : W.toScheme.Over (Spec (.of R)) := ⟨f.resLE U W le_rfl ≫ hU.isoSpec.hom⟩
  let : W'.toScheme.Over (Spec (.of A)) := ⟨f'.resLE V W' le_rfl ≫ hV.isoSpec.hom⟩
  have hle := (f'.preimage_mono hVU).trans (preimage_preimage_eq_of_comp_eq H.w U).le
  let H₀ := H.isPullback_resLE_preimage hU hV hVU hle
  have : IsProper (W.toScheme ↘ Spec (.of R)) := isProper_resLE_comp_isoSpec f hU
  have : IsNoetherianRing R := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have : CompactSpace W :=
    QuasiCompact.compactSpace_of_compactSpace (W.toScheme ↘ Spec (.of R))
  have : W.toScheme.IsSeparated := Scheme.IsSeparated.of_isSeparated (W.toScheme ↘ Spec (.of R))
  have hb := bijective_cohomologyBaseChange_zero_of_forall_subsingleton_cohomology_one_fiber
    N (hM U hU) (finite_cohomology_of_isProper R N) (h₁ U hU) H₀
  let eX := cohomologyOnTopBaseLinearEquiv N R 0
  let eY := cohomologyOnTopBaseLinearEquiv ((Scheme.Modules.pullback (g'.resLE W W' hle)).obj N) A 0
  have hcomp : Function.Bijective (eY.toLinearMap ∘ₗ cohomologyOnBaseChange H₀ N 0 ⊤) := by
    rw [cohomologyOnTopBaseLinearEquiv_comp_cohomologyOnBaseChange H₀ N 0]
    exact hb.comp (eX.baseChange R A _ _).bijective
  exact (eY.bijective.of_comp_iff' _).mp hcomp

include hM h₁ in
/-- On an affine chart, the rank of the zeroth higher direct image at a prime
is the dimension of zeroth cohomology on its residue-field fibre. -/
theorem rank_higherDirectImage_zero_of_fiberVanishing {U : S.Opens} (hU : IsAffineOpen U)
    (p : PrimeSpectrum Γ(S, U)) :
    let K := p.asIdeal.ResidueField
    let W := f ⁻¹ᵁ U
    let r := f.resLE U W le_rfl ≫ hU.isoSpec.hom
    let a := Spec.map (CommRingCat.ofHom (algebraMap Γ(S, U) K))
    let F := Limits.pullback r a
    let : F.Over (Spec (.of K)) := ⟨pullback.snd r a⟩
    let E : FiniteLocallyFreeSheaf S := ⟨(f.higherDirectImage 0).obj M,
      isFiniteLocallyFree_higherDirectImage_zero_of_fiberVanishing f M hM h₁⟩
    FiniteLocallyFreeSheaf.rank E (hU.fromSpec p) = Module.finrank K
      (Cohomology ((Scheme.Modules.pullback (pullback.fst r a)).obj
        ((Scheme.Modules.pullback W.ι).obj M)) 0) := by
  dsimp only
  let R := Γ(S, U)
  let W := f ⁻¹ᵁ U
  let N := (Scheme.Modules.pullback W.ι).obj M
  let E : FiniteLocallyFreeSheaf S := ⟨_,
    isFiniteLocallyFree_higherDirectImage_zero_of_fiberVanishing f M hM h₁⟩
  let : W.toScheme.Over (Spec (.of R)) := ⟨f.resLE U W le_rfl ≫ hU.isoSpec.hom⟩
  have : IsProper (W.toScheme ↘ Spec (.of R)) := isProper_resLE_comp_isoSpec f hU
  have : IsNoetherianRing R := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have : CompactSpace W :=
    QuasiCompact.compactSpace_of_compactSpace (W.toScheme ↘ Spec (.of R))
  have : W.toScheme.IsSeparated := Scheme.IsSeparated.of_isSeparated (W.toScheme ↘ Spec (.of R))
  have hfin := finite_cohomology_of_isProper R N
  have := hfin 0
  have := projective_cohomology_zero_of_forall_subsingleton_cohomology_one_fiber
    N (hM U hU) hfin (h₁ U hU)
  let K := p.asIdeal.ResidueField
  let a := Spec.map (CommRingCat.ofHom (algebraMap R K))
  let F := Limits.pullback (W.toScheme ↘ Spec (.of R)) a
  let : F.Over (Spec (.of K)) := ⟨pullback.snd (W.toScheme ↘ Spec (.of R)) a⟩
  let hF := IsPullback.of_hasPullback (W.toScheme ↘ Spec (.of R)) a
  have hbc := bijective_cohomologyBaseChange_zero_of_forall_subsingleton_cohomology_one_fiber
    N (hM U hU) hfin (h₁ U hU) (R' := K) (Y := F)
    (g := pullback.fst (W.toScheme ↘ Spec (.of R)) a) hF
  have hr := (LinearEquiv.ofBijective _ hbc).finrank_eq
  rw [Ideal.finrank_fiber_eq_rankAtStalk] at hr
  let e := (f.higherDirectImageSectionsLinearEquiv M 0 hU).trans
    (cohomologyOnTopBaseLinearEquiv N R 0)
  exact (E.rankAtStalk_sections hU p).symm.trans
    ((congrFun (Module.rankAtStalk_eq_of_equiv e) p).trans hr)

end

end TauCeti.AlgebraicGeometry
