/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Diagonalizable
import TauCeti.AlgebraicGeometry.GroupScheme.BaseChange
import TauCeti.CategoryTheory.Comma.Over.Pullback

/-!
# The group scheme `μ_N` of roots of unity over a base

For a scheme `S` and an integer `N ≥ 1`, the group scheme `μ_{N,S}` of `N`-th roots of unity is the
diagonalizable group scheme `D_S(ℤ/Nℤ)`, the spectrum of `O_S[t]/(t^N - 1)`
(`TauCeti.GroupScheme.mu`). For `a ∈ ℤ/Nℤ` the power map `[a] : ζ ↦ ζ^a` is the homomorphism
induced by multiplication by `a` on the character group `ℤ/Nℤ` (`TauCeti.GroupScheme.muPow`);
`[1]` is the identity and `[ab] = [a] ≫ [b]`, so `[a]` is an automorphism when `a` is a unit.

A morphism `f : S' ⟶ S` induces the morphism `μ_{N,S'} ⟶ μ_{N,S}`
(`TauCeti.GroupScheme.muBaseChangeMap`): the identification of `μ_{N,S'}` with the base change of
`μ_{N,S}` along `f` (`TauCeti.GroupScheme.diagonalizableBaseChangeIso`), followed by the projection.
It exhibits `μ_{N,S'}` as the base change of `μ_{N,S}`, is compatible with the group laws, is
functorial in `f` and commutes with the power maps. These are the facts used to pull back
homomorphisms `μ_{N,S} ⟶ E[N]` along base change.

## Main declarations

* `TauCeti.GroupScheme.mu S N`: the group scheme `μ_{N,S}`.
* `TauCeti.GroupScheme.muPow S N a`: the power map `[a]` of `μ_{N,S}`, with `muPow_one`,
  `muPow_mul` and, for a unit `a`, the automorphism `muPowIso` (`muPowIso_hom`, `muPowIso_inv`).
* `TauCeti.GroupScheme.muBaseChangeMap N f`: the morphism `μ_{N,S'} ⟶ μ_{N,S}` over
  `f : S' ⟶ S`, with `isPullback_muBaseChangeMap`, `mul_left_muBaseChangeMap`,
  `one_left_muBaseChangeMap`, `muBaseChangeMap_id`, `muBaseChangeMap_comp` and
  `muPow_left_muBaseChangeMap`.

## Implementation notes

The base change `(Over.pullback f).mapGrp.obj (mu S N)` agrees with `pullback (mu S N).X.hom f`
only at default transparency, since `Functor.mapGrp` is not reducible. So `rw` and `simp` cannot
rewrite the unfolded `muBaseChangeMap`, and its basic lemmas are proved by unification instead.
-/

public section

open CategoryTheory Limits AlgebraicGeometry
open scoped MonObj

namespace TauCeti.GroupScheme

universe u

variable (S : Scheme.{u}) (N : ℕ) [NeZero N]

/-- **The group scheme `μ_{N,S}` of `N`-th roots of unity** over a scheme `S`: the diagonalizable
group scheme `D_S(ℤ/Nℤ)`, the spectrum of `O_S[t]/(t^N - 1)`. -/
noncomputable abbrev mu : Grp (Over S) :=
  diagonalizable S (ULift.{u} (ZMod N))

/-- **The power map `[a] : ζ ↦ ζ^a`** of `μ_{N,S}`, for `a ∈ ℤ/Nℤ`: the homomorphism induced by
multiplication by `a` on the character group `ℤ/Nℤ`. -/
noncomputable def muPow (a : ZMod N) : mu S N ⟶ mu S N :=
  diagonalizableMap S (AddMonoidHom.mulLeft (ULift.up a))

/-- The power map `[1]` is the identity. -/
@[simp]
theorem muPow_one : muPow S N 1 = 𝟙 _ := by
  have : AddMonoidHom.mulLeft (ULift.up (1 : ZMod N)) = AddMonoidHom.id (ULift.{u} (ZMod N)) :=
    AddMonoidHom.ext fun x ↦ ULift.ext (by simp)
  rw [muPow, this, diagonalizableMap_id]

/-- The power maps compose by multiplying exponents: `[ab] = [a] ≫ [b]`. -/
theorem muPow_mul (a b : ZMod N) : muPow S N (a * b) = muPow S N a ≫ muPow S N b := by
  have : AddMonoidHom.mulLeft (ULift.up (a * b)) =
      (AddMonoidHom.mulLeft (ULift.up a)).comp (AddMonoidHom.mulLeft (ULift.up.{u} b)) :=
    AddMonoidHom.ext fun x ↦ ULift.ext (by simp [mul_assoc])
  rw [muPow, this, diagonalizableMap_comp, muPow, muPow]

/-- For a unit `a` of `ℤ/Nℤ`, the power map `[a]` is an automorphism of `μ_{N,S}`, with inverse
`[a⁻¹]`. -/
noncomputable def muPowIso (a : (ZMod N)ˣ) : mu S N ≅ mu S N where
  hom := muPow S N a
  inv := muPow S N ↑a⁻¹
  hom_inv_id := by rw [← muPow_mul, Units.mul_inv, muPow_one]
  inv_hom_id := by rw [← muPow_mul, Units.inv_mul, muPow_one]

/-- The automorphism `muPowIso S N a` is the power map `[a]`. -/
@[simp]
theorem muPowIso_hom (a : (ZMod N)ˣ) : (muPowIso S N a).hom = muPow S N a :=
  (rfl)

/-- The inverse of the automorphism `muPowIso S N a` is the power map `[a⁻¹]`. -/
@[simp]
theorem muPowIso_inv (a : (ZMod N)ˣ) : (muPowIso S N a).inv = muPow S N ↑a⁻¹ :=
  (rfl)

/-- For a unit `a` of `ℤ/Nℤ`, the power map `[a]` is an isomorphism of schemes. -/
instance isIso_muPow_left (a : (ZMod N)ˣ) : IsIso (muPow S N a).hom.hom.left :=
  inferInstanceAs <| IsIso ((Grp.forget _ ⋙ Over.forget _).map (muPowIso S N a).hom)

section BaseChange

variable {S} {S' S'' : Scheme.{u}}

/-- The morphism `μ_{N,S'} ⟶ μ_{N,S}` induced by `f : S' ⟶ S`: the identification of `μ_{N,S'}`
with the base change of `μ_{N,S}` along `f` (`diagonalizableBaseChangeIso`), followed by the
projection to `μ_{N,S}`. -/
noncomputable def muBaseChangeMap (f : S' ⟶ S) : (mu S' N).X.left ⟶ (mu S N).X.left :=
  (diagonalizableBaseChangeIso _ f).inv.hom.hom.left ≫ pullback.fst _ _

/-- The morphism `μ_{N,S'} ⟶ μ_{N,S}` lies over `f`. -/
@[reassoc]
theorem muBaseChangeMap_hom (f : S' ⟶ S) :
    muBaseChangeMap N f ≫ (mu S N).X.hom = (mu S' N).X.hom ≫ f :=
  (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) pullback.condition).trans <|
    Over.w_assoc (diagonalizableBaseChangeIso _ f).inv.hom.hom f

/-- **`μ_{N,S'}` is the base change of `μ_{N,S}` along `f : S' ⟶ S`.** -/
theorem isPullback_muBaseChangeMap (f : S' ⟶ S) :
    IsPullback (muBaseChangeMap N f) (mu S' N).X.hom (mu S N).X.hom f :=
  .of_iso_pullback ⟨muBaseChangeMap_hom N f⟩
    ((Grp.forget _ ⋙ Over.forget _).mapIso (diagonalizableBaseChangeIso _ f).symm) rfl
    (Over.w (diagonalizableBaseChangeIso _ f).inv.hom.hom)

/-- The morphism `μ_{N,S'} ⟶ μ_{N,S}` is the identity on the factor `μ_N` of
`μ_{N,S'} = μ_N ×_{Spec ℤ} S'` and `μ_{N,S} = μ_N ×_{Spec ℤ} S`. -/
private theorem muBaseChangeMap_fst (f : S' ⟶ S) :
    muBaseChangeMap N f ≫ pullback.fst _ (specULiftZIsTerminal.from S) =
      pullback.fst _ (specULiftZIsTerminal.from S') := by
  have h : (diagonalizableBaseChangeIso (ULift.{u} (ZMod N)) f).inv.hom.hom =
      (Over.pullbackCompIsoOfEq (specULiftZIsTerminal.hom_ext (f ≫ specULiftZIsTerminal.from S)
        (specULiftZIsTerminal.from S'))).inv.app _ := by
    rw [Over.pullbackCompIsoOfEq_inv_app]
    exact Over.mapGrpPullbackCompOfEq_inv_app_hom_hom _ _ _
  exact (Category.assoc _ _ _).trans <|
    (congrArg (fun φ ↦ φ.left ≫ pullback.fst (mu S N).X.hom f ≫ pullback.fst _ _) h).trans <|
      Over.pullbackCompIsoOfEq_inv_app_left_fst_fst _ _

/-- The morphism `μ_{N,S'} ⟶ μ_{N,S}` carries the multiplication of `μ_{N,S'}` to that of
`μ_{N,S}`. -/
@[reassoc]
theorem mul_left_muBaseChangeMap (f : S' ⟶ S) :
    μ[(mu S' N).X].left ≫ muBaseChangeMap N f =
      pullback.map _ _ _ _ (muBaseChangeMap N f) (muBaseChangeMap N f) f
          (muBaseChangeMap_hom N f).symm (muBaseChangeMap_hom N f).symm ≫ μ[(mu S N).X].left := by
  -- `μ` is the product of the two projections, and the base-change isomorphism is multiplicative
  have h := pullback_mapGrp_mul_left_fst f (mu S N) _
    (CartesianMonoidalCategory.fst (mu S' N).X (mu S' N).X ≫
      (diagonalizableBaseChangeIso _ f).inv.hom.hom)
    (CartesianMonoidalCategory.snd (mu S' N).X (mu S' N).X ≫
      (diagonalizableBaseChangeIso _ f).inv.hom.hom)
  rw [← MonObj.mul_comp, ← MonObj.mul_eq_mul] at h
  refine (Category.assoc _ _ _).symm.trans (h.trans (congrArg (· ≫ _) ?_))
  exact pullback.hom_ext
    ((pullback.lift_fst _ _ _).trans ((Category.assoc _ _ _).trans (pullback.lift_fst _ _ _).symm))
    ((pullback.lift_snd _ _ _).trans ((Category.assoc _ _ _).trans (pullback.lift_snd _ _ _).symm))

open MonoidalCategory in
/-- The morphism `μ_{N,S'} ⟶ μ_{N,S}` carries the identity of `μ_{N,S'}` to that of `μ_{N,S}`. -/
@[reassoc]
theorem one_left_muBaseChangeMap (f : S' ⟶ S) :
    η[(mu S' N).X].left ≫ muBaseChangeMap N f = f ≫ η[(mu S N).X].left := by
  have h := pullback_mapGrp_one_left_fst f (mu S N) (𝟙_ (Over S'))
  rw [← MonObj.one_comp (diagonalizableBaseChangeIso _ f).inv.hom.hom, ← MonObj.one_eq_one,
    Over.tensorUnit_hom] at h
  exact (Category.assoc _ _ _).symm.trans (h.trans (Category.id_comp _))

/-- The morphism induced by the identity of `S` is the identity. -/
@[simp]
theorem muBaseChangeMap_id : muBaseChangeMap N (𝟙 S) = 𝟙 _ :=
  pullback.hom_ext ((muBaseChangeMap_fst N (𝟙 S)).trans (Category.id_comp _).symm)
    ((muBaseChangeMap_hom N (𝟙 S)).trans ((Category.comp_id _).trans (Category.id_comp _).symm))

/-- The morphism induced by a composite is the composite of the induced morphisms. -/
@[reassoc]
theorem muBaseChangeMap_comp (f' : S'' ⟶ S') (f : S' ⟶ S) :
    muBaseChangeMap N (f' ≫ f) = muBaseChangeMap N f' ≫ muBaseChangeMap N f := by
  have h : muBaseChangeMap N (f' ≫ f) ≫ (mu S N).X.hom =
      (muBaseChangeMap N f' ≫ muBaseChangeMap N f) ≫ (mu S N).X.hom := by
    simp [muBaseChangeMap_hom, muBaseChangeMap_hom_assoc]
  exact pullback.hom_ext ((muBaseChangeMap_fst N (f' ≫ f)).trans <|
    (muBaseChangeMap_fst N f').symm.trans <|
      (congrArg (_ ≫ ·) (muBaseChangeMap_fst N f)).symm.trans (Category.assoc _ _ _).symm) h

/-- The morphisms `μ_{N,S'} ⟶ μ_{N,S}` commute with the power maps. -/
@[reassoc]
theorem muPow_left_muBaseChangeMap (a : ZMod N) (f : S' ⟶ S) :
    (muPow S' N a).hom.hom.left ≫ muBaseChangeMap N f =
      muBaseChangeMap N f ≫ (muPow S N a).hom.hom.left := by
  have h := diagonalizableBaseChangeIso_hom_naturality f (AddMonoidHom.mulLeft (ULift.up.{u} a))
  rw [← Iso.eq_comp_inv, Category.assoc, ← Iso.inv_comp_eq] at h
  have h' := congrArg (fun φ ↦ φ.hom.hom.left ≫ pullback.fst (mu S N).X.hom f) h
  exact (Category.assoc _ _ _).symm.trans <| h'.symm.trans <| (Category.assoc _ _ _).trans <|
    (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans (Category.assoc _ _ _).symm

end BaseChange

end TauCeti.GroupScheme
