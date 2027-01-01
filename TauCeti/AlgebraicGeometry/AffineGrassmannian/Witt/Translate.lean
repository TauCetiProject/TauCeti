/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Perfect
public import TauCeti.RingTheory.AffineGrassmannian.Lattice.Cartan
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.RingTheory.WittVector.MapEquiv

/-!
# Translations of the Witt vector affine Grassmannian

Let `k` be a commutative ring and `p` a prime. An element `h` of `GL_n(W(k)[1/p])` acts on the
`W(S)`-lattices in `W(S)[1/p]ⁿ`, for every perfect `k`-algebra `S` of characteristic `p`, through
its image in `GL_n(W(S)[1/p])`. This gives an automorphism of the Witt vector affine Grassmannian
over perfect `k`-algebras.

## Main definitions

* `TauCeti.AffineGrassmannian.wittMapGL`: base change of `g ∈ GL_ι(W(k)[1/p])` to
  `GL_ι(W(S)[1/p])`.
* `TauCeti.AffineGrassmannian.wittTranslateHom`: the translation `Λ ↦ h Λ` of the affine
  Grassmannian.

## Main results

* `TauCeti.AffineGrassmannian.wittMapGL_scalar_zpow`: base change preserves the scalar matrix
  `p ^ c`.
* `TauCeti.AffineGrassmannian.wittMapGL_injective`: base change along an injective map is injective.
* `TauCeti.AffineGrassmannian.compLeft_wittMapGL_mulVec`: the action of `GL_ι` on vectors commutes
  with base change.
* `TauCeti.AffineGrassmannian.awayNatCastBaseChange_map_algebraMap`: the base change of a lattice
  over `W(k)` is functorial in the `k`-algebra.
* `TauCeti.AffineGrassmannian.awayNatCastBaseChange_GL_smul_standard`,
  `TauCeti.AffineGrassmannian.awayNatCastBaseChange_GL_smul_diagonal`: the base changes of the
  lattices `g W(k)^ι` and `g diag(p ^ a) W(k)^ι`.
* `TauCeti.AffineGrassmannian.wittTranslateHom_comp`: the composite of two translations.
* `TauCeti.AffineGrassmannian.inv_wittTranslateHom`: the inverse of the translation by `h` is the
  translation by `h⁻¹`.
-/

public section

open CategoryTheory Matrix

namespace TauCeti.AffineGrassmannian

open ProjectiveLattice

universe w u

variable {p : ℕ} [Fact p.Prime]

local notation "𝕎" => WittVector p

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : Type u} [CommRing k]

/-- The base change `GL_ι(W(k)[1/p]) → GL_ι(W(S)[1/p])` along the structure map `k → S`. -/
noncomputable def wittMapGL (S : Type*) [CommRing S] [Algebra k S] :
    GL ι (Localization.Away (p : 𝕎 k)) →* GL ι (Localization.Away (p : 𝕎 S)) :=
  GeneralLinearGroup.map (Localization.awayNatCastMap p (WittVector.map (algebraMap k S)))

/-- Unfolds `TauCeti.AffineGrassmannian.wittMapGL`. -/
theorem wittMapGL_def (S : Type*) [CommRing S] [Algebra k S] :
    (wittMapGL S : GL ι (Localization.Away (p : 𝕎 k)) →* GL ι (Localization.Away (p : 𝕎 S))) =
      GeneralLinearGroup.map (Localization.awayNatCastMap p (WittVector.map (algebraMap k S))) :=
  (rfl)

/-- The entries of the base change of `g` are the images of the entries of `g`. -/
@[simp]
theorem wittMapGL_apply (S : Type*) [CommRing S] [Algebra k S]
    (g : GL ι (Localization.Away (p : 𝕎 k))) (i j : ι) :
    wittMapGL S g i j =
      Localization.awayNatCastMap p (WittVector.map (algebraMap k S)) (g i j) :=
  GeneralLinearGroup.map_apply _ _ _ _

/-- Base change along `k → S` commutes with the determinant. -/
theorem det_wittMapGL (S : Type*) [CommRing S] [Algebra k S]
    (g : GL ι (Localization.Away (p : 𝕎 k))) :
    GeneralLinearGroup.det (wittMapGL S g) =
      Units.map (Localization.awayNatCastMap p (WittVector.map (p := p) (algebraMap k S)) : _ →* _)
        (GeneralLinearGroup.det g) :=
  GeneralLinearGroup.map_det _ _

/-- Base change along `k → S` carries the scalar matrix `p ^ c` to the scalar matrix `p ^ c`. Not
`@[simp]`: the left side is not in simp normal form, since `map_zpow` moves the power out of the
scalar matrix. -/
theorem wittMapGL_scalar_zpow (S : Type*) [CommRing S] [Algebra k S] (c : ℤ) :
    wittMapGL S (GeneralLinearGroup.scalar ι ((IsLocalization.Away.algebraMap_isUnit
        (S := Localization.Away (p : 𝕎 k)) (p : 𝕎 k)).unit ^ c)) =
      GeneralLinearGroup.scalar ι ((IsLocalization.Away.algebraMap_isUnit
        (S := Localization.Away (p : 𝕎 S)) (p : 𝕎 S)).unit ^ c) := by
  rw [wittMapGL, GeneralLinearGroup.map_scalar, map_zpow, Localization.unitsMap_awayNatCastMap_unit]

/-- Base change along the identity of `k` does nothing. -/
@[simp]
theorem wittMapGL_self (g : GL ι (Localization.Away (p : 𝕎 k))) : wittMapGL k g = g := by
  ext i j
  simp [WittVector.map_id, Localization.awayNatCastMap_id]

/-- Base change along `k → S` followed by a `k`-algebra map `S → T` is base change along `k → T`. -/
@[simp]
theorem map_wittMapGL {S T : Type*} [CommRing S] [CommRing T] [Algebra k S] [Algebra k T]
    (f : S →ₐ[k] T) (b : GL ι (Localization.Away (p : 𝕎 k))) :
    GeneralLinearGroup.map (Localization.awayNatCastMap p (WittVector.map (f : S →+* T)))
      (wittMapGL S b) = wittMapGL T b := by
  rw [wittMapGL, wittMapGL, ← GeneralLinearGroup.map_comp_apply, ← GeneralLinearGroup.map_comp,
    ← Localization.awayNatCastMap_comp, ← WittVector.map_comp, f.comp_algebraMap]

/-- Base change along `k → S` and then along `S → T` is base change along `k → T`. -/
@[simp]
theorem wittMapGL_wittMapGL {S : Type*} (T : Type*) [CommRing S] [CommRing T] [Algebra k S]
    [Algebra k T] [Algebra S T] [IsScalarTower k S T] (b : GL ι (Localization.Away (p : 𝕎 k))) :
    wittMapGL T (wittMapGL S b) = wittMapGL T b := by
  rw [← map_wittMapGL (IsScalarTower.toAlgHom k S T) b, wittMapGL_def T,
    IsScalarTower.coe_toAlgHom]

/-- Base change along a `k`-algebra map commutes with the action of `GL_ι(W(k)[1/p])` on
vectors. -/
theorem compLeft_wittMapGL_mulVec {S T : Type*} [CommRing S] [CommRing T] [Algebra k S]
    [Algebra k T] (f : S →ₐ[k] T) (g : GL ι (Localization.Away (p : 𝕎 k)))
    (v : ι → Localization.Away (p : 𝕎 S)) :
    (Localization.awayNatCastMap p (WittVector.map (f : S →+* T))).compLeft ι
        ((wittMapGL S g).val *ᵥ v) = (wittMapGL T g).val *ᵥ
      (Localization.awayNatCastMap p (WittVector.map (f : S →+* T))).compLeft ι v := by
  rw [← map_wittMapGL f g, GeneralLinearGroup.val_map_apply]
  exact funext fun i ↦ RingHom.map_mulVec _ _ _ _

omit [Fintype ι] [DecidableEq ι] in
/-- The base change of a lattice along `k → S`, followed by the base change along a `k`-algebra map
`S → T`, is its base change along `k → T`. -/
@[simp]
theorem awayNatCastBaseChange_map_algebraMap [Finite ι] {S T : Type*} [CommRing S] [CommRing T]
    [Algebra k S] [Algebra k T] [FaithfulSMul (𝕎 S) (Localization.Away (p : 𝕎 S))]
    [FaithfulSMul (𝕎 T) (Localization.Away (p : 𝕎 T))] (f : S →ₐ[k] T)
    (Λ : ProjectiveLattice (𝕎 k) (Localization.Away (p : 𝕎 k))
      (ι → Localization.Away (p : 𝕎 k))) :
    (Λ.awayNatCastBaseChange (WittVector.map (algebraMap k S))).awayNatCastBaseChange
        (WittVector.map (f : S →+* T)) =
      Λ.awayNatCastBaseChange (WittVector.map (algebraMap k T)) := by
  rw [← awayNatCastBaseChange_comp, ← WittVector.map_comp, f.comp_algebraMap]

/-- The base change of the lattice `g W(k)^ι` along `k → S` is `g W(S)^ι`. -/
theorem awayNatCastBaseChange_GL_smul_standard {S : Type*} [CommRing S] [Algebra k S]
    [FaithfulSMul (𝕎 k) (Localization.Away (p : 𝕎 k))]
    [FaithfulSMul (𝕎 S) (Localization.Away (p : 𝕎 S))]
    (g : GL ι (Localization.Away (p : 𝕎 k))) :
    (g • standard (𝕎 k) (Localization.Away (p : 𝕎 k)) ι).awayNatCastBaseChange
        (WittVector.map (algebraMap k S)) =
      wittMapGL S g • standard (𝕎 S) (Localization.Away (p : 𝕎 S)) ι := by
  rw [awayNatCastBaseChange_GL_smul, awayNatCastBaseChange_standard, wittMapGL_def]

/-- The base change of the lattice `g diag(p ^ a) W(k)^ι` along `k → S` is
`g diag(p ^ a) W(S)^ι`. -/
theorem awayNatCastBaseChange_GL_smul_diagonal {S : Type*} [CommRing S] [Algebra k S]
    [FaithfulSMul (𝕎 k) (Localization.Away (p : 𝕎 k))]
    [FaithfulSMul (𝕎 S) (Localization.Away (p : 𝕎 S))]
    (g : GL ι (Localization.Away (p : 𝕎 k))) (a : ι → ℤ)
    (hk : IsUnit (algebraMap (𝕎 k) (Localization.Away (p : 𝕎 k)) p))
    (hS : IsUnit (algebraMap (𝕎 S) (Localization.Away (p : 𝕎 S)) p)) :
    (g • ProjectiveLattice.diagonal a hk).awayNatCastBaseChange
        (WittVector.map (algebraMap k S)) =
      wittMapGL S g • ProjectiveLattice.diagonal a hS := by
  rw [awayNatCastBaseChange_GL_smul, awayNatCastBaseChange_diagonal _ _ _ hS, wittMapGL_def]

/-- Base change along an injective structure map `k → S` is injective. -/
theorem wittMapGL_injective (S : Type*) [CommRing S] [Algebra k S] [FaithfulSMul k S] :
    Function.Injective
      (wittMapGL S : GL ι (Localization.Away (p : 𝕎 k)) →* GL ι (Localization.Away (p : 𝕎 S))) := by
  rw [wittMapGL_def]
  exact GeneralLinearGroup.map_injective <| Localization.awayNatCastMap_injective p <|
    WittVector.map_injective _ (FaithfulSMul.algebraMap_injective k S)

variable {n : ℕ} {S : (CommAlgCat.isPerfectFpAlgebra.{w} (R := k) p).FullSubcategory}

/-- The translation `Λ ↦ h Λ` of the Witt vector affine Grassmannian over perfect `k`-algebras by an
element `h` of `GL_n(W(k)[1/p])`. -/
noncomputable def wittTranslateHom (h : GL (Fin n) (Localization.Away (p : 𝕎 k))) :
    perfectAlgebraWittLatticeFunctor.{u, w} p n k ⟶ perfectAlgebraWittLatticeFunctor p n k where
  app S := ↾fun Λ : ProjectiveLattice (𝕎 S.obj) (Localization.Away (p : 𝕎 S.obj))
      (Fin n → Localization.Away (p : 𝕎 S.obj)) ↦
    wittMapGL S.obj h • Λ
  naturality S T f := by
    apply ConcreteCategory.hom_ext
    intro Λ
    simp only [ConcreteCategory.comp_apply, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk]
    rw [perfectAlgebraWittLatticeFunctor_map_apply, perfectAlgebraWittLatticeFunctor_map_apply,
      awayNatCastBaseChange_GL_smul, map_wittMapGL]

/-- The translation by `h` sends `Λ` to `h Λ`. -/
@[simp]
theorem wittTranslateHom_app (h : GL (Fin n) (Localization.Away (p : 𝕎 k))) :
    (wittTranslateHom h).app S =
      ↾fun Λ : ProjectiveLattice (𝕎 S.obj) (Localization.Away (p : 𝕎 S.obj))
        (Fin n → Localization.Away (p : 𝕎 S.obj)) ↦
        wittMapGL S.obj h • Λ :=
  (rfl)

/-- The component of `TauCeti.AffineGrassmannian.wittTranslateHom` at `S`, applied to a lattice. -/
theorem wittTranslateHom_app_apply (h : GL (Fin n) (Localization.Away (p : 𝕎 k)))
    (Λ : ProjectiveLattice (𝕎 S.obj) (Localization.Away (p : 𝕎 S.obj))
      (Fin n → Localization.Away (p : 𝕎 S.obj))) :
    (wittTranslateHom h).app S Λ = wittMapGL S.obj h • Λ :=
  (rfl)

/-- The translation by `1` is the identity. -/
@[simp]
theorem wittTranslateHom_one :
    wittTranslateHom.{w} (1 : GL (Fin n) (Localization.Away (p : 𝕎 k))) = 𝟙 _ := by
  refine NatTrans.ext (funext fun S ↦ ConcreteCategory.hom_ext _ _ fun Λ ↦ ?_)
  rw [wittTranslateHom_app_apply, map_one, one_smul, NatTrans.id_app, ConcreteCategory.id_apply]

/-- The translation by `h` followed by the translation by `g` is the translation by `g h`. -/
@[reassoc (attr := simp)]
theorem wittTranslateHom_comp (g h : GL (Fin n) (Localization.Away (p : 𝕎 k))) :
    wittTranslateHom.{w} h ≫ wittTranslateHom g = wittTranslateHom (g * h) := by
  refine NatTrans.ext (funext fun S ↦ ConcreteCategory.hom_ext _ _ fun Λ ↦ ?_)
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply, wittTranslateHom_app_apply,
    wittTranslateHom_app_apply, wittTranslateHom_app_apply, map_mul, mul_smul]

/-- Translations are automorphisms of the affine Grassmannian. -/
instance (h : GL (Fin n) (Localization.Away (p : 𝕎 k))) : IsIso (wittTranslateHom.{w} h) :=
  ⟨wittTranslateHom h⁻¹, by simp, by simp⟩

/-- The inverse of the translation by `h` is the translation by `h⁻¹`. -/
@[simp]
theorem inv_wittTranslateHom (h : GL (Fin n) (Localization.Away (p : 𝕎 k))) :
    inv (wittTranslateHom.{w} h) = wittTranslateHom h⁻¹ :=
  IsIso.inv_eq_of_hom_inv_id (by simp)

end TauCeti.AffineGrassmannian
