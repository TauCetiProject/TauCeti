/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.SheafPoints
public import TauCeti.AlgebraicGeometry.Sites.Etale.Galois.Descent
import TauCeti.AlgebraicGeometry.Sites.Fpqc
import TauCeti.CategoryTheory.Sites.Whiskering
import TauCeti.RingTheory.Etale.Torsor.Basic

/-!
# Points of the relative Picard sheaf as Galois-invariant line-bundle classes

Let `f : X ⟶ S` be a morphism of schemes, `g : Spec k ⟶ S` a point of `S` with values in a field,
and `L/k` a finite Galois extension with Galois group `G` (`IsGaloisGroup G k L`). Write
`X_L = Spec L ×_S X` for the fibre of `f` over `Spec L ⟶ Spec k ⟶ S`. Each `σ ∈ G` acts on
`Spec L` over `Spec k`, hence on `X_L` over `X`, and pullback along this automorphism is an action
of `G` on the Picard group `Pic(X_L)`.

**If `X_L` is integral, universally closed and quasi-separated over `L` and has an `L`-rational
point, then the sections of the relative Picard fppf sheaf `Pic_{X/S}` over `g` are the
`G`-invariant line-bundle classes on `X_L`**
(`TauCeti.AlgebraicGeometry.relativePicardFppfSheafObjMulEquivGaloisInvariants`):
`Pic_{X/S}(k) ≅ Pic(X_L)^G`. For `S = Spec k` and `g` the identity, the left side is
`picardSheafPoints f = Pic_{X/k}(k)`
(`TauCeti.AlgebraicGeometry.picardSheafPointsMulEquivGaloisInvariants`), and this is the
description of the `k`-rational divisor
classes of a curve as the Galois-invariant classes over an extension where the curve has a rational
point (Poonen–Stoll, Section 2). The curve itself need not have a `k`-rational point: for the
pointless real conic and `L = ℂ`, the invariant classes are all of `Pic(X_ℂ) = ℤ`, whereas
`Pic(X) = 2ℤ`.

The proof combines Galois descent for sheaves on the big étale site, which applies to fppf sheaves
(`AlgebraicGeometry.Scheme.sheafSectionsEquivInvariants`: the sections over `Spec k` are the
`G`-invariant sections over `Spec L`) with the identification of the sections over `Spec L` with
`Pic(X_L)` in the presence of a rational point
(`TauCeti.AlgebraicGeometry.relativePicardFppfSheafObjMulEquivOfSection`), under which restriction
along `σ` is pullback of line-bundle classes along the automorphism of `X_L`
(`TauCeti.AlgebraicGeometry.relativePicardFppfSheaf_map_toFppfSheaf_mk`).

## Main declarations

* `TauCeti.AlgebraicGeometry.lineBundleClassGaloisInvariants`: the subgroup `Pic(X_L)^G` of
  line-bundle classes on `X_L` fixed by every `σ ∈ G`;
* `TauCeti.AlgebraicGeometry.relativePicardFppfSheafObjMulEquivGaloisInvariants`: the sections of
  the relative Picard sheaf over `g` form the group `Pic(X_L)^G`;
* `TauCeti.AlgebraicGeometry.picardSheafPointsMulEquivGaloisInvariants`: for `Y` over `k`, the
  `k`-points `Pic_{Y/k}(k)` form the group `Pic(Y_L)^G`.

## References

* B. Poonen, M. Stoll, *The Cassels–Tate pairing on polarized abelian varieties*, Ann. of Math.
  150 (1999), Section 2.
* S. Kleiman, *The Picard scheme*, in *Fundamental Algebraic Geometry: Grothendieck's FGA
  Explained*, Section 9.2.
-/

public section

open CategoryTheory Limits Opposite TauCeti.Algebra

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe v u

noncomputable section

variable {S X : Scheme.{u}} (f : X ⟶ S) {k : Type u} (L : Type u) [Field k] [Field L]
  [Algebra k L] (G : Type v) [Group G] [MulSemiringAction G L] [SMulCommClass G k L]
  (g : Spec (.of k) ⟶ S)

/-- The subgroup `Pic(X_L)^G` of line-bundle classes on the fibre `X_L = Spec L ×_S X` of
`f : X ⟶ S` over `Spec L ⟶ Spec k ⟶ S` that are fixed by every `σ ∈ G`, where `σ` acts on `X_L`
over `X` through its action on `Spec L` over `Spec k`. -/
def lineBundleClassGaloisInvariants :
    Subgroup (LineBundleClass (pullback (Spec.algebraMap k L ≫ g) f)) where
  carrier := {a | ∀ σ : G,
    LineBundleClass.pullback ((Over.pullback f).map (Scheme.specComapOverHom g σ)).left a = a}
  mul_mem' ha hb σ := by rw [LineBundleClass.pullback_mul, ha σ, hb σ]
  one_mem' σ := LineBundleClass.pullback_one _
  inv_mem' ha σ := by rw [LineBundleClass.pullback_inv, ha σ]

variable {L G f g} in
@[simp]
lemma mem_lineBundleClassGaloisInvariants
    {a : LineBundleClass (pullback (Spec.algebraMap k L ≫ g) f)} :
    a ∈ lineBundleClassGaloisInvariants f L G g ↔ ∀ σ : G,
      LineBundleClass.pullback ((Over.pullback f).map (Scheme.specComapOverHom g σ)).left a = a :=
  Iff.rfl

section RationalPoint

variable [Finite G] [IsGaloisGroup G k L]
  [IsIntegral (pullback (Spec.algebraMap k L ≫ g) f)]
  [UniversallyClosed (pullback.fst (Spec.algebraMap k L ≫ g) f)]
  [QuasiSeparated (pullback.fst (Spec.algebraMap k L ≫ g) f)]
  (s : Spec (.of L) ⟶ pullback (Spec.algebraMap k L ≫ g) f)
  (hs : s ≫ pullback.fst (Spec.algebraMap k L ≫ g) f = 𝟙 _)

omit [Finite G] [IsGaloisGroup G k L] in
/-- Under the identification of the sections of the relative Picard sheaf over `Spec L` with
`Pic(X_L)`, restriction along `σ ∈ G` is pullback along the automorphism of `X_L` induced by `σ`;
so a section is fixed by `σ` exactly when its line-bundle class is. -/
private lemma map_specComapOverHom_eq_self_iff
    (x : (relativePicardFppfSheaf f).obj.obj (op (Over.mk (Spec.algebraMap k L ≫ g)))) (σ : G) :
    (relativePicardFppfSheaf f).obj.map (Scheme.specComapOverHom g σ).op x = x ↔
      LineBundleClass.pullback ((Over.pullback f).map (Scheme.specComapOverHom g σ)).left
          (relativePicardFppfSheafObjMulEquivOfSection f _ s hs (Multiplicative.ofAdd x)) =
        relativePicardFppfSheafObjMulEquivOfSection f _ s hs (Multiplicative.ofAdd x) := by
  set e := relativePicardFppfSheafObjMulEquivOfSection f _ s hs
  -- The section corresponding to a class `b` is the image of `b` in the sheafification.
  have he (b) : (e.symm b).toAdd = (relativePicardToFppfSheaf f).app _
      (relativePicardAddPresheafMk f (op (Over.mk (Spec.algebraMap k L ≫ g))) b) := by
    simp [e]
  obtain ⟨a, rfl⟩ : ∃ a, (e.symm a).toAdd = x := ⟨e (.ofAdd x), by simp⟩
  -- Restriction along `σ` pulls back the representing class; then compare classes through `e`.
  rw [ofAdd_toAdd, MulEquiv.apply_symm_apply, he, relativePicardFppfSheaf_map_toFppfSheaf_mk]
  simp only [← he, Multiplicative.toAdd.injective.eq_iff, e.symm.injective.eq_iff]

/-- **The relative Picard sheaf at a field-valued point as Galois-invariant classes.** Let
`g : Spec k ⟶ S` be a point of `S` with values in a field and `L/k` a finite Galois extension with
Galois group `G`. If the fibre `X_L = Spec L ×_S X` is integral, universally closed and
quasi-separated over `L` and has an `L`-rational point `s`, then the sections of the relative
Picard fppf sheaf of `X` over `g`, written multiplicatively, form the group `Pic(X_L)^G` of
`G`-invariant line-bundle classes on `X_L`. A section is sent to the class on `X_L` representing
its restriction to `Spec L`.

For `S = Spec k` and `g = 𝟙`, this identifies the `k`-points `picardSheafPoints f = Pic_{X/k}(k)`,
the `k`-rational divisor classes, with `Pic(X_L)^G`, although `X` need not have a `k`-rational
point. -/
def relativePicardFppfSheafObjMulEquivGaloisInvariants :
    Multiplicative ((relativePicardFppfSheaf f).obj.obj (op (Over.mk g))) ≃*
      lineBundleClassGaloisInvariants f L G g :=
  have : IsFiniteEtaleTorsor G k L := IsFiniteEtaleTorsor.iff_isGaloisGroup.mpr inferInstance
  let e := relativePicardFppfSheafObjMulEquivOfSection f _ s hs
  let φ := Scheme.sheafSectionsEquivInvariants (B := L) (G := G) g
    Scheme.etaleTopology_le_fppfTopology
    ((relativePicardFppfSheaf f).isSheaf_obj_comp (forget AddCommGrpCat))
  have hφ (y) : (φ y).val = (relativePicardFppfSheaf f).obj.map
      (Over.homMk (Spec.algebraMap k L) : Over.mk (Spec.algebraMap k L ≫ g) ⟶ Over.mk g).op y :=
    Scheme.coe_sheafSectionsEquivInvariants_apply g _ _ y
  { toFun x := ⟨e (.ofAdd (φ x.toAdd).val), fun σ ↦
      (map_specComapOverHom_eq_self_iff f L G g s hs _ σ).1 ((φ x.toAdd).property σ)⟩
    invFun a := .ofAdd (φ.symm ⟨(e.symm a.val).toAdd, fun σ ↦
      (map_specComapOverHom_eq_self_iff f L G g s hs _ σ).2
        (by rw [ofAdd_toAdd, MulEquiv.apply_symm_apply]; exact a.property σ)⟩)
    left_inv x := by simp
    right_inv a := Subtype.ext (by simp)
    map_mul' x y := Subtype.ext <| by
      simp only [hφ, toAdd_mul, map_add, ofAdd_add, map_mul, Subgroup.coe_mul] }

/-- `relativePicardFppfSheafObjMulEquivGaloisInvariants` sends a section over `g` to the
line-bundle class on `X_L` representing its restriction to `Spec L`. -/
@[simp]
lemma coe_relativePicardFppfSheafObjMulEquivGaloisInvariants_apply
    (x : Multiplicative ((relativePicardFppfSheaf f).obj.obj (op (Over.mk g)))) :
    (relativePicardFppfSheafObjMulEquivGaloisInvariants f L G g s hs x :
        LineBundleClass (pullback (Spec.algebraMap k L ≫ g) f)) =
      relativePicardFppfSheafObjMulEquivOfSection f _ s hs (Multiplicative.ofAdd
        ((relativePicardFppfSheaf f).obj.map
          (Over.homMk (Spec.algebraMap k L) : Over.mk (Spec.algebraMap k L ≫ g) ⟶ Over.mk g).op
          x.toAdd)) := by
  simp only [relativePicardFppfSheafObjMulEquivGaloisInvariants, MulEquiv.coe_mk,
    Equiv.coe_fn_mk, Scheme.coe_sheafSectionsEquivInvariants_apply]
  -- The descent equivalence restricts through `forget AddCommGrpCat`, which acts on the
  -- underlying sets by the same function.
  rfl

/-- The section over `g` corresponding to a `G`-invariant line-bundle class `a` on `X_L` restricts
over `Spec L` to the section represented by `a`. -/
@[simp]
lemma map_relativePicardFppfSheafObjMulEquivGaloisInvariants_symm_apply
    (a : lineBundleClassGaloisInvariants f L G g) :
    (relativePicardFppfSheaf f).obj.map
        (Over.homMk (Spec.algebraMap k L) : Over.mk (Spec.algebraMap k L ≫ g) ⟶ Over.mk g).op
        ((relativePicardFppfSheafObjMulEquivGaloisInvariants f L G g s hs).symm a).toAdd =
      (relativePicardToFppfSheaf f).app (op (Over.mk (Spec.algebraMap k L ≫ g)))
        (relativePicardAddPresheafMk f _ a.val) := by
  have h := coe_relativePicardFppfSheafObjMulEquivGaloisInvariants_apply f L G g s hs
    ((relativePicardFppfSheafObjMulEquivGaloisInvariants f L G g s hs).symm a)
  rw [MulEquiv.apply_symm_apply] at h
  rw [h, relativePicardToFppfSheaf_app_mk_relativePicardFppfSheafObjMulEquivOfSection,
    toAdd_ofAdd]

end RationalPoint

section GroundField

variable {Y : Scheme.{u}} (p : Y ⟶ Spec (.of k)) [Finite G] [IsGaloisGroup G k L]
  [IsIntegral (pullback (Spec.algebraMap k L) p)]
  [UniversallyClosed (pullback.fst (Spec.algebraMap k L) p)]
  [QuasiSeparated (pullback.fst (Spec.algebraMap k L) p)]
  (s : Spec (.of L) ⟶ pullback (Spec.algebraMap k L) p)
  (hs : s ≫ pullback.fst (Spec.algebraMap k L) p = 𝟙 _)

/-! The fibre of `p` over `Spec L ⟶ Spec k ⟶ Spec k` is `pullback (Spec.algebraMap k L ≫ 𝟙 _) p`.
The following local instances transport the hypotheses on `Y_L = pullback (Spec.algebraMap k L) p`
to it along `Category.comp_id`. -/

/-- `Y_L` is integral, read on the fibre over `Spec.algebraMap k L ≫ 𝟙 _`. -/
local instance isIntegral_pullback_algebraMap_comp_id :
    IsIntegral (pullback (Spec.algebraMap k L ≫ 𝟙 _) p) := by
  rw [Category.comp_id]
  infer_instance

/-- `Y_L` is universally closed over `L`, read on the fibre over `Spec.algebraMap k L ≫ 𝟙 _`. -/
local instance universallyClosed_fst_algebraMap_comp_id :
    UniversallyClosed (pullback.fst (Spec.algebraMap k L ≫ 𝟙 _) p) := by
  rw [Category.comp_id]
  infer_instance

/-- `Y_L` is quasi-separated over `L`, read on the fibre over `Spec.algebraMap k L ≫ 𝟙 _`. -/
local instance quasiSeparated_fst_algebraMap_comp_id :
    QuasiSeparated (pullback.fst (Spec.algebraMap k L ≫ 𝟙 _) p) := by
  rw [Category.comp_id]
  infer_instance

/-- **The `k`-points of the relative Picard sheaf as Galois-invariant classes.** Let
`p : Y ⟶ Spec k` and `L/k` a finite Galois extension with Galois group `G`. If
`Y_L = Spec L ×_k Y` is integral, universally closed and quasi-separated over `L` and has an
`L`-rational point `s`, then the `k`-points `picardSheafPoints p = Pic_{Y/k}(k)`, the `k`-rational
divisor classes, written multiplicatively, form the group `Pic(Y_L)^G` of `G`-invariant
line-bundle classes on `Y_L`, although `Y` need not have a `k`-rational point. This is
`relativePicardFppfSheafObjMulEquivGaloisInvariants` at `g = 𝟙 (Spec k)`: the points
`picardSheafPoints p` are the sections over `𝟙 (Spec k)` (`picardSheafPoints_eq`), and the rational
point `s` of `Y_L` is one of the fibre over `Spec.algebraMap k L ≫ 𝟙 _`, which is `Y_L` since
composing scheme morphisms with an identity is the identity on underlying data. -/
def picardSheafPointsMulEquivGaloisInvariants :
    Multiplicative (picardSheafPoints p) ≃* lineBundleClassGaloisInvariants p L G (𝟙 _) :=
  relativePicardFppfSheafObjMulEquivGaloisInvariants p L G (𝟙 _) s hs

/-- `picardSheafPointsMulEquivGaloisInvariants` sends a `k`-point of the relative Picard sheaf to
the line-bundle class on `Y_L` representing its restriction to `Spec L`. -/
@[simp]
lemma coe_picardSheafPointsMulEquivGaloisInvariants_apply
    (x : Multiplicative (picardSheafPoints p)) :
    (picardSheafPointsMulEquivGaloisInvariants L G p s hs x :
        LineBundleClass (pullback (Spec.algebraMap k L ≫ 𝟙 _) p)) =
      relativePicardFppfSheafObjMulEquivOfSection p (Spec.algebraMap k L ≫ 𝟙 (Spec (.of k))) s hs
        (Multiplicative.ofAdd ((relativePicardFppfSheaf p).obj.map
          (Over.homMk (Spec.algebraMap k L) :
            Over.mk (Spec.algebraMap k L ≫ 𝟙 _) ⟶ Over.mk (𝟙 _)).op x.toAdd)) :=
  coe_relativePicardFppfSheafObjMulEquivGaloisInvariants_apply p L G (𝟙 _) s hs x

/-- The `k`-point of the relative Picard sheaf corresponding to a `G`-invariant line-bundle class
`a` on `Y_L` restricts over `Spec L` to the section represented by `a`. -/
@[simp]
lemma map_picardSheafPointsMulEquivGaloisInvariants_symm_apply
    (a : lineBundleClassGaloisInvariants p L G (𝟙 _)) :
    (relativePicardFppfSheaf p).obj.map
        (Over.homMk (Spec.algebraMap k L) :
          Over.mk (Spec.algebraMap k L ≫ 𝟙 _) ⟶ Over.mk (𝟙 _)).op
        ((picardSheafPointsMulEquivGaloisInvariants L G p s hs).symm a).toAdd =
      (relativePicardToFppfSheaf p).app (op (Over.mk (Spec.algebraMap k L ≫ 𝟙 _)))
        (relativePicardAddPresheafMk p _ a.val) :=
  map_relativePicardFppfSheafObjMulEquivGaloisInvariants_symm_apply p L G (𝟙 _) s hs a

/-- **Line bundles on `Y` go to their pullbacks.** For `p : Y ⟶ Spec k`, the `k`-point of the
relative Picard sheaf given by a line-bundle class `a` on `Y` corresponds, under
`picardSheafPointsMulEquivGaloisInvariants`, to the pullback of `a` to `Y_L`. So the inclusion
`Pic(Y) ⊆ Pic_{Y/k}(k)` becomes pullback `Pic(Y) → Pic(Y_L)^G`. Not `@[simp]`: its left-hand side
is rewritten by `coe_picardSheafPointsMulEquivGaloisInvariants_apply`. -/
lemma coe_picardSheafPointsMulEquivGaloisInvariants_ofLineBundleClass (a : LineBundleClass Y) :
    (picardSheafPointsMulEquivGaloisInvariants L G p s hs
        (.ofAdd (picardSheafPoints.ofLineBundleClass p (.ofMul a))) :
        LineBundleClass (pullback (Spec.algebraMap k L ≫ 𝟙 _) p)) =
      LineBundleClass.pullback (pullback.snd (Spec.algebraMap k L ≫ 𝟙 _) p) a := by
  rw [coe_picardSheafPointsMulEquivGaloisInvariants_apply, toAdd_ofAdd,
    picardSheafPoints.map_ofLineBundleClass, toMul_ofMul,
    ← relativePicardFppfSheafObjMulEquivOfSection_symm_apply p (Spec.algebraMap k L ≫ 𝟙 _) s hs,
    MulEquiv.apply_symm_apply]
  dsimp only [unop_op, Over.mk_hom]

end GroundField

end

end TauCeti.AlgebraicGeometry
