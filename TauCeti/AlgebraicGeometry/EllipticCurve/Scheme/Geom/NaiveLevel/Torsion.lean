/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.NaiveLevel
public import TauCeti.AlgebraicGeometry.GroupScheme.Constant.Discrete
import TauCeti.Algebra.Module.ZMod.Exponent
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Torsion.Etale.Locus

/-!
# Naive full level structures trivialize the torsion group scheme

A homomorphism `(ℤ/Nℤ)² → E(S)` which is injective on every fibre, for `N ≠ 0`, gives an
isomorphism from the constant group scheme `(ℤ/Nℤ)²_S` to `E[N]`. In particular this identifies
all of the torsion scheme, including over nonreduced bases, rather than only its geometric
points. Such a trivialization transports subgroups of `(ℤ/Nℤ)²` to subgroup schemes of `E[N]`.

The constant group scheme is `TauCeti.AlgebraicGeometry.sigmaConstOver`, with the group law
of `TauCeti.GroupScheme.grpObjSigmaConstOver`. The isomorphism is characterized by its values
on the constant sections. The proof uses the local expression of torsion sections in a naive
basis and the fact that `E[N]` is étale wherever a naive basis exists.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, §2.3 and Theorem 3.7.1.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open scoped MonObj

universe u

namespace TauCeti.AlgebraicGeometry.EllipticCurveGeom

variable {S : Scheme.{u}} {E : EllipticCurveGeom S} {N : ℕ}

/-- A full level homomorphism, viewed as sections of the torsion group scheme. -/
noncomputable def fullLevelTorsionSections
    (φ : Multiplicative (ZMod N × ZMod N) →* (𝟙_ (Over S) ⟶ Over.mk E.structureMap)) :
    Multiplicative (ZMod N × ZMod N) →* (𝟙_ (Over S) ⟶ (E.torsion N).X) :=
  (E.torsionPointsMulEquiv N _).symm.toMonoidHom.comp
    (φ.codRestrict _ fun a ↦ E.range_le_ker_mulBy φ ⟨a, rfl⟩)

/-- The lifted sections recover the original full level homomorphism in the curve. -/
@[reassoc (attr := simp)]
theorem fullLevelTorsionSections_torsionι
    (φ : Multiplicative (ZMod N × ZMod N) →* (𝟙_ (Over S) ⟶ Over.mk E.structureMap))
    (a : Multiplicative (ZMod N × ZMod N)) :
    fullLevelTorsionSections φ a ≫ E.torsionι N = φ a := by
  simp [fullLevelTorsionSections]

/-- Every point of the torsion scheme lies on one of the sections of a naive full level
structure. This holds over arbitrary bases. -/
private theorem IsFiberwiseInjective.exists_fullLevelTorsionSections_apply_eq [NeZero N]
    {φ : Multiplicative (ZMod N × ZMod N) →* (𝟙_ (Over S) ⟶ Over.mk E.structureMap)}
    (hφ : E.IsFiberwiseInjective φ) (z : (E.torsion N).X.left) :
    ∃ s a, (fullLevelTorsionSections φ a).left s = z := by
  let T := (E.torsion N).X.left
  let f : T ⟶ S := (E.torsion N).X.hom
  let E' := E.baseChange f
  -- Express the tautological torsion point locally in the pulled-back basis.
  let e := EllipticCurveGeom.pointsBaseChangeEquiv (E.isPullback_baseChange f) (by simp)
  let ψ := e.symm.toMonoidHom.comp (E.torsionPointHom N)
  have hψ (a : Multiplicative (ZMod N)) : ψ a ^ N = 1 := by
    rw [← map_pow, Multiplicative.pow_eq_one_of_module_zmod a, map_one]
  obtain ⟨U, χ, hz, hχ⟩ :=
    (hφ.pointsPullback (E.isPullback_baseChange f) (by simp)).exists_opens_ι_comp_eq (ψ := ψ) hψ z
  let zU : U := ⟨z, hz⟩
  have hzU : U.ι zU = z := rfl
  have h := congrArg (fun k : U.toScheme ⟶ E'.carrier ↦
    k ≫ (E.baseChangeIso f).hom ≫ pullback.fst _ _) (hχ (.ofAdd 1))
  have hψ₁ : (ψ (.ofAdd 1)).left ≫ (E.baseChangeIso f).hom ≫ pullback.fst _ _ =
      (E.torsionι N).left := by
    dsimp only [ψ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, e]
    rw [pointsBaseChangeEquiv_symm_apply_left_comp, torsionPointHom_ofAdd_one]
  simp only [Category.assoc, hψ₁, MonoidHom.comp_apply, pointsPullback_left_comp] at h
  have hz' := congrArg (fun k : U.toScheme ⟶ E.carrier ↦ k zU) h
  -- Equality in the curve determines equality in its closed torsion subscheme.
  have hinj := (E.torsionι N).left.isClosedEmbedding.injective
  refine ⟨f z, χ (.ofAdd 1), hinj ?_⟩
  rw [← Scheme.Hom.comp_apply, ← Over.comp_left, fullLevelTorsionSections_torsionι]
  have hz'' : (φ (χ (.ofAdd 1))).left (f (U.ι zU)) = (E.torsionι N).left (U.ι zU) := hz'.symm
  simpa only [hzU] using hz''

/-- A naive full level structure splits `E[N]` as the disjoint union of its `N²` sections.
No reducedness or connectedness assumption on the base is needed. -/
theorem IsFiberwiseInjective.isSplitBy_fullLevelTorsionSections [NeZero N]
    {φ : Multiplicative (ZMod N × ZMod N) →* (𝟙_ (Over S) ⟶ Over.mk E.structureMap)}
    (hφ : E.IsFiberwiseInjective φ) :
    GroupScheme.IsSplitBy (fullLevelTorsionSections φ) := by
  have := E.etale_torsion_hom_of_forall_intCast_ne_zero
    (n := N) (by exact_mod_cast hφ.natCast_residueField_ne_zero)
  refine GroupScheme.isSplitBy_of_unramified (fun a s hs ↦ hφ.left_apply_injective s ?_) fun z ↦ ?_
  · have h := congrArg (fun z ↦ (E.torsionι N).left z) hs
    simpa only [← Scheme.Hom.comp_apply, ← Over.comp_left,
      fullLevelTorsionSections_torsionι, MonObj.one_comp, map_one] using h
  · obtain ⟨s, a, h⟩ := hφ.exists_fullLevelTorsionSections_apply_eq z
    exact ⟨a, s, h⟩

/-- The morphism from the constant group scheme to the torsion scheme determined by a full
level homomorphism. It is an isomorphism when the homomorphism is injective on every fibre. -/
noncomputable def fullLevelTorsionHom
    (φ : Multiplicative (ZMod N × ZMod N) →* (𝟙_ (Over S) ⟶ Over.mk E.structureMap)) :
    sigmaConstOver (S := S) (Multiplicative (ZMod N × ZMod N)) ⟶ (E.torsion N).X :=
  (GroupScheme.isSplitBy_sigmaConstOverSection S _).desc (fullLevelTorsionSections φ)

/-- The morphism of torsion schemes is a group homomorphism. -/
instance isMonHom_fullLevelTorsionHom
    (φ : Multiplicative (ZMod N × ZMod N) →* (𝟙_ (Over S) ⟶ Over.mk E.structureMap)) :
    IsMonHom (fullLevelTorsionHom φ) :=
  (GroupScheme.isSplitBy_sigmaConstOverSection S _).isMonHom_desc _

/-- On a constant section, the morphism to the torsion scheme is the corresponding lifted
section of the full level structure. -/
@[reassoc (attr := simp)]
theorem sigmaConstOverSection_fullLevelTorsionHom
    (φ : Multiplicative (ZMod N × ZMod N) →* (𝟙_ (Over S) ⟶ Over.mk E.structureMap))
    (a : Multiplicative (ZMod N × ZMod N)) :
    GroupScheme.sigmaConstOverSection S _ a ≫ fullLevelTorsionHom φ =
      fullLevelTorsionSections φ a :=
  (GroupScheme.isSplitBy_sigmaConstOverSection S _).comp_desc _ a

/-- A naive full level structure gives an isomorphism of the constant scheme with `E[N]`. -/
theorem IsFiberwiseInjective.isIso_fullLevelTorsionHom [NeZero N]
    {φ : Multiplicative (ZMod N × ZMod N) →* (𝟙_ (Over S) ⟶ Over.mk E.structureMap)}
    (hφ : E.IsFiberwiseInjective φ) : IsIso (fullLevelTorsionHom φ) := by
  let e : sigmaConstOver (S := S) (Multiplicative (ZMod N × ZMod N)) ≅ (E.torsion N).X :=
    { hom := fullLevelTorsionHom φ
      inv := hφ.isSplitBy_fullLevelTorsionSections.desc (GroupScheme.sigmaConstOverSection S _)
      hom_inv_id := (GroupScheme.isSplitBy_sigmaConstOverSection S _).hom_ext fun a ↦ by simp
      inv_hom_id := hφ.isSplitBy_fullLevelTorsionSections.hom_ext fun a ↦ by simp }
  exact e.isIso_hom

/-- A full level homomorphism gives an isomorphism with the constant torsion scheme exactly
when it is injective on every fibre. -/
@[simp]
theorem isIso_fullLevelTorsionHom_iff [NeZero N]
    (φ : Multiplicative (ZMod N × ZMod N) →* (𝟙_ (Over S) ⟶ Over.mk E.structureMap)) :
    IsIso (fullLevelTorsionHom φ) ↔ E.IsFiberwiseInjective φ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.isIso_fullLevelTorsionHom⟩
  rw [isFiberwiseInjective_iff]
  intro a ha s hs
  have hι (b : Multiplicative (ZMod N × ZMod N)) :
      (E.torsionι N).left ((fullLevelTorsionSections φ b).left s) = (φ b).left s := by
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, fullLevelTorsionSections_torsionι]
  have h' : (fullLevelTorsionSections φ a).left s =
      (fullLevelTorsionSections φ 1).left s := by
    apply (E.torsionι N).left.isClosedEmbedding.injective
    rw [hι, hι]
    simpa [hom_one_left] using hs
  have h'' : (GroupScheme.sigmaConstOverSection S _ a).left s =
      (GroupScheme.sigmaConstOverSection S _ (1 : Multiplicative (ZMod N × ZMod N))).left s := by
    apply (fullLevelTorsionHom φ).left.isOpenEmbedding.injective
    simpa only [← Scheme.Hom.comp_apply, ← Over.comp_left,
      sigmaConstOverSection_fullLevelTorsionHom] using h'
  have hlabel (b : Multiplicative (ZMod N × ZMod N)) :
      sigmaIndex (fun _ : Multiplicative (ZMod N × ZMod N) ↦ S)
        ((GroupScheme.sigmaConstOverSection S _ b).left s) = b := by
    have hb := congrArg (fun k : LocallyConstant (𝟙_ (Over S)).left
      (Multiplicative (ZMod N × ZMod N)) ↦ k s)
      (GroupScheme.sigmaConstOverMulEquiv_section S _ b)
    simpa only [GroupScheme.sigmaConstOverMulEquiv_apply, sigmaConstOverHomEquiv_apply,
      LocallyConstant.coe_const, Function.const_apply] using hb
  exact ha ((hlabel a).symm.trans ((congrArg (sigmaIndex _) h'').trans (hlabel 1)))

/-- The lifted torsion sections commute with arbitrary base change. -/
@[reassoc (attr := simp)]
theorem fullLevelTorsionSections_pointsPullback_left_comp
    {S' : Scheme.{u}} {E' : EllipticCurveGeom S'}
    {g : E'.carrier ⟶ E.carrier} {f : S' ⟶ S}
    (hg : IsPullback g E'.structureMap E.structureMap f) (h0 : E'.zero ≫ g = f ≫ E.zero)
    (φ : Multiplicative (ZMod N × ZMod N) →* (𝟙_ (Over S) ⟶ Over.mk E.structureMap))
    (a : Multiplicative (ZMod N × ZMod N)) :
    (fullLevelTorsionSections ((pointsPullback hg h0).comp φ) a).left ≫ torsionMap N hg h0 =
      f ≫ (fullLevelTorsionSections φ a).left := by
  rw [← cancel_mono (E.torsionι N).left]
  rw [Category.assoc, torsionMap_torsionι, ← Category.assoc,
    ← Over.comp_left, fullLevelTorsionSections_torsionι]
  rw [Category.assoc, ← Over.comp_left, fullLevelTorsionSections_torsionι]
  exact pointsPullback_left_comp hg h0 _

/-- **A naive full level structure is a trivialization of the torsion group scheme.**
The constant group scheme `(ℤ/Nℤ)²_S` maps isomorphically to `E[N]`, carrying each constant
section to its prescribed value. -/
noncomputable def IsFiberwiseInjective.fullLevelTorsionIso [NeZero N]
    {φ : Multiplicative (ZMod N × ZMod N) →* (𝟙_ (Over S) ⟶ Over.mk E.structureMap)}
    (hφ : E.IsFiberwiseInjective φ) :
    Grp.mk (sigmaConstOver (S := S) (Multiplicative (ZMod N × ZMod N))) ≅ E.torsion N :=
  have := hφ.isIso_fullLevelTorsionHom
  Grp.mkIso' (asIso (fullLevelTorsionHom φ))

/-- The forward map of the trivialization is the morphism specified by the full level structure. -/
@[simp]
theorem IsFiberwiseInjective.fullLevelTorsionIso_hom_hom_hom [NeZero N]
    {φ : Multiplicative (ZMod N × ZMod N) →* (𝟙_ (Over S) ⟶ Over.mk E.structureMap)}
    (hφ : E.IsFiberwiseInjective φ) :
    hφ.fullLevelTorsionIso.hom.hom.hom = fullLevelTorsionHom φ :=
  (rfl)

end TauCeti.AlgebraicGeometry.EllipticCurveGeom
