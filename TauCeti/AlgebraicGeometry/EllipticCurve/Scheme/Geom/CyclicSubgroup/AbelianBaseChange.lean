/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.CyclicSubgroup.AbelianQuotient
public import TauCeti.AlgebraicGeometry.ResidueField
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.GlobalSections
import TauCeti.AlgebraicGeometry.Morphisms.Flat.SchemeTheoreticallyDominant
import TauCeti.AlgebraicGeometry.Rigidity.GroupScheme

/-!
# Base change of the quotient as an abelian scheme

The natural isomorphism between the quotient of a base change and the base change of the
quotient identifies the zero sections and the descended group laws. Rigidity applies since
the functions on the quotient over every open of the base come from that open.
-/

public section

open CategoryTheory Limits MonObj AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.EllipticCurveGeom.CyclicQuotient

variable {S : Scheme.{u}} {E : EllipticCurveGeom S} {I : E.carrier.IdealSheafData} {N : ℕ}
  (Q : E.CyclicQuotient I N)

/-- The structure morphism of the quotient induces an isomorphism on the sections over
every open of the base. -/
instance isIso_structureMap_app (U : S.Opens) : IsIso (Q.structureMap.app U) := by
  have : IsIso ((Q.π ≫ Q.structureMap).app U) := by rw [π_structureMap]; infer_instance
  have e := ConcreteCategory.bijective_of_isIso ((Q.π ≫ Q.structureMap).app U)
  change Function.Bijective ((Q.π.app _) ∘ Q.structureMap.app U) at e
  exact (ConcreteCategory.isIso_iff_bijective _).2
    ⟨e.1.of_comp, e.2.of_comp_left (Q.π.app_injective _)⟩

variable {S' : Scheme.{u}} {E' : EllipticCurveGeom S'} {g : E'.carrier ⟶ E.carrier}
  {f : S' ⟶ S} (hg : IsPullback g E'.structureMap E.structureMap f)
  (h₀ : E'.zero ≫ g = f ≫ E.zero) (Q' : E'.CyclicQuotient (I.comap g) N)

/-- The comparison of quotient schemes carries the zero section of the new family to the
pullback of the original zero section. -/
@[reassoc]
theorem zero_baseChangeIso_hom :
    Q'.zero ≫ (Q.baseChangeIso hg h₀ Q').hom =
      pullback.lift (f ≫ Q.zero) (𝟙 S') (by simp) := by
  apply pullback.hom_ext
  · simp only [zero, Category.assoc, π_baseChangeIso_hom_assoc, pullback.lift_fst]
    rw [← reassoc_of% h₀]
  · simp

variable (hn : ∀ s : S, (N : S.residueField s) ≠ 0)

/-- Pulling back the quotient abelian scheme along a morphism of bases agrees with taking
the quotient of the pulled-back family. The order stays invertible on the new base. The
comparison on schemes is the unique map respecting the two quotient projections. -/
noncomputable def baseChangeAbelianSchemeIso :
    Q'.toAbelianScheme (fun s ↦ f.natCast_residueField_ne_zero_iff.2 (hn (f s))) ≅
      (Q.toAbelianScheme hn).baseChange f := by
  have hn' (s : S') : (N : S'.residueField s) ≠ 0 :=
    f.natCast_residueField_ne_zero_iff.2 (hn (f s))
  let A := Q'.toAbelianScheme hn'
  let B := (Q.toAbelianScheme hn).baseChange f
  let e : A.toOver ≅ B.toOver :=
    Over.isoMk (Q.baseChangeIso hg h₀ Q') (Q.baseChangeIso_hom_snd hg h₀ Q')
  have : GeometricallyIntegral A.toOver.hom := (Q'.geometry hn').2.2
  have : IsMonHom e.hom := by
    apply isMonHom_of_one_hom_of_flat (fun V ↦ Q'.isIso_structureMap_app V.val) e.hom
    apply Over.OverMorphism.ext
    change A.zeroSection ≫ (Q.baseChangeIso hg h₀ Q').hom = B.zeroSection
    exact (congrArg (· ≫ (Q.baseChangeIso hg h₀ Q').hom)
      (Q'.toAbelianScheme_zeroSection hn')).trans ((Q.zero_baseChangeIso_hom hg h₀ Q').trans
        (by
          refine Eq.trans ?_ ((Q.toAbelianScheme hn).zeroSection_baseChange f).symm
          apply pullback.hom_ext
          · exact (pullback.lift_fst _ _ _).trans
              ((congrArg (f ≫ ·) (Q.toAbelianScheme_zeroSection hn).symm).trans
                (pullback.lift_fst _ _ _).symm)
          · exact (pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm))
  exact AbelianScheme.isoMk e

/-- The abelian-scheme base-change isomorphism has the canonical underlying scheme map. -/
@[simp]
theorem baseChangeAbelianSchemeIso_hom_left :
    (AbelianScheme.toOverHom (Q.baseChangeAbelianSchemeIso hg h₀ Q' hn).hom).left =
      (Q.baseChangeIso hg h₀ Q').hom := by
  simp only [baseChangeAbelianSchemeIso, AbelianScheme.toOverHom_isoMk_hom]
  exact Over.isoMk_hom_left _ _

end TauCeti.AlgebraicGeometry.EllipticCurveGeom.CyclicQuotient
