/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.NaiveLevel
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Torsion.Constant
import TauCeti.Algebra.Module.ZMod.Exponent
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Torsion.Etale.Basic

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

/-- Every point of the torsion scheme lies on one of the sections of a naive full level
structure. This holds over arbitrary bases. -/
private theorem IsFiberwiseInjective.exists_torsionSections_apply_eq [NeZero N]
    {φ : Multiplicative (ZMod N × ZMod N) →* (𝟙_ (Over S) ⟶ Over.mk E.structureMap)}
    (hφ : E.IsFiberwiseInjective φ) (z : (E.torsion N).X.left) :
    ∃ s a, (E.torsionSections N _ φ (E.range_le_ker_mulBy φ) a).left s = z := by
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
  rw [← Scheme.Hom.comp_apply, ← Over.comp_left, torsionSections_torsionι]
  -- The evaluation uses `E.carrier`, while the goal uses `(Over.mk E.structureMap).left`.
  -- `erw` crosses that definitional wrapper so the explicit evaluation lemmas match.
  erw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, Scheme.Opens.ι_apply] at hz'
  exact hz'.symm

/-- A naive full level structure splits `E[N]` as the disjoint union of its `N²` sections.
No reducedness or connectedness assumption on the base is needed. -/
theorem IsFiberwiseInjective.isSplitBy_torsionSections [NeZero N]
    {φ : Multiplicative (ZMod N × ZMod N) →* (𝟙_ (Over S) ⟶ Over.mk E.structureMap)}
    (hφ : E.IsFiberwiseInjective φ) :
    GroupScheme.IsSplitBy (E.torsionSections N _ φ (E.range_le_ker_mulBy φ)) := by
  have := E.etale_torsion_hom_of_forall_intCast_ne_zero
    (n := N) (by exact_mod_cast hφ.natCast_residueField_ne_zero)
  refine GroupScheme.isSplitBy_of_unramified (fun a s hs ↦ hφ.left_apply_injective s ?_) fun z ↦ ?_
  · have h := congrArg (fun z ↦ (E.torsionι N).left z) hs
    simpa only [← Scheme.Hom.comp_apply, ← Over.comp_left,
      torsionSections_torsionι, MonObj.one_comp, map_one] using h
  · obtain ⟨s, a, h⟩ := hφ.exists_torsionSections_apply_eq z
    exact ⟨a, s, h⟩

/-- A naive full level structure gives an isomorphism from `(ℤ/Nℤ)²_S` to `E[N]`
for `N ≠ 0`. -/
theorem IsFiberwiseInjective.isIso_torsionHom [NeZero N]
    {φ : Multiplicative (ZMod N × ZMod N) →* (𝟙_ (Over S) ⟶ Over.mk E.structureMap)}
    (hφ : E.IsFiberwiseInjective φ) :
    IsIso (torsionHom φ (E.range_le_ker_mulBy φ)) :=
  (isIso_torsionHom_iff _ _).mpr hφ.isSplitBy_torsionSections

/-- A homomorphism whose induced morphism `A_S ⟶ E[n]` is an isomorphism is injective
on every fibre. The group and integer level are arbitrary. -/
theorem isFiberwiseInjective_of_isIso_torsionHom
    {A : Type*} [Group A] [Small.{u} A] {n : ℤ}
    (φ : A →* (𝟙_ (Over S) ⟶ Over.mk E.structureMap))
    (hφ : φ.range ≤ (IsMonHom.monoidHom (E.mulBy n) _).ker)
    [IsIso (torsionHom φ hφ)] : E.IsFiberwiseInjective φ := by
  have hsplit := (isIso_torsionHom_iff φ hφ).mp inferInstance
  rw [isFiberwiseInjective_iff]
  intro a ha s hs
  apply ha
  apply hsplit.left_apply_injective s
  apply (E.torsionι n).left.isClosedEmbedding.injective
  simp only [← Scheme.Hom.comp_apply, ← Over.comp_left, torsionSections_torsionι]
  simpa [hom_one_left] using hs

/-- For `N ≠ 0`, the morphism from the constant group scheme `(ℤ/Nℤ)²_S` to `E[N]`
is an isomorphism exactly when the full level homomorphism is injective on every fibre. -/
@[simp]
theorem isIso_torsionHom_iff_isFiberwiseInjective [NeZero N]
    (φ : Multiplicative (ZMod N × ZMod N) →* (𝟙_ (Over S) ⟶ Over.mk E.structureMap)) :
    IsIso (torsionHom φ (E.range_le_ker_mulBy φ)) ↔ E.IsFiberwiseInjective φ :=
  ⟨fun _ ↦ isFiberwiseInjective_of_isIso_torsionHom φ (E.range_le_ker_mulBy φ),
    fun h ↦ h.isIso_torsionHom⟩

/-- **A naive full level structure is a trivialization of the torsion group scheme.**
The constant group scheme `(ℤ/Nℤ)²_S` maps isomorphically to `E[N]`, carrying each constant
section to its prescribed value. -/
noncomputable def IsFiberwiseInjective.fullLevelTorsionIso [NeZero N]
    {φ : Multiplicative (ZMod N × ZMod N) →* (𝟙_ (Over S) ⟶ Over.mk E.structureMap)}
    (hφ : E.IsFiberwiseInjective φ) :
    Grp.mk (sigmaConstOver (S := S) (Multiplicative (ZMod N × ZMod N))) ≅ E.torsion N :=
  have := hφ.isIso_torsionHom
  Grp.mkIso' (asIso (torsionHom φ (E.range_le_ker_mulBy φ)))

/-- The forward map of the trivialization is the morphism specified by the full level structure. -/
@[simp]
theorem IsFiberwiseInjective.fullLevelTorsionIso_hom_hom_hom [NeZero N]
    {φ : Multiplicative (ZMod N × ZMod N) →* (𝟙_ (Over S) ⟶ Over.mk E.structureMap)}
    (hφ : E.IsFiberwiseInjective φ) :
    hφ.fullLevelTorsionIso.hom.hom.hom = torsionHom φ (E.range_le_ker_mulBy φ) :=
  (rfl)

/-- The inverse trivialization reads the prescribed coordinate from each lifted section. -/
@[reassoc (attr := simp)]
theorem IsFiberwiseInjective.torsionSections_fullLevelTorsionIso_inv [NeZero N]
    {φ : Multiplicative (ZMod N × ZMod N) →* (𝟙_ (Over S) ⟶ Over.mk E.structureMap)}
    (hφ : E.IsFiberwiseInjective φ) (a : Multiplicative (ZMod N × ZMod N)) :
    E.torsionSections N _ φ (E.range_le_ker_mulBy φ) a ≫
      hφ.fullLevelTorsionIso.inv.hom.hom = GroupScheme.sigmaConstOverSection S _ a := by
  have he := congrArg (fun k ↦ k.hom.hom) hφ.fullLevelTorsionIso.hom_inv_id
  simp only [Grp.comp_hom_hom, Grp.id_hom_hom, fullLevelTorsionIso_hom_hom_hom] at he
  rw [← sigmaConstOverSection_torsionHom φ (E.range_le_ker_mulBy φ) a,
    Category.assoc, he]
  simp

end TauCeti.AlgebraicGeometry.EllipticCurveGeom
