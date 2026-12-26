/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Sections
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections
import TauCeti.Algebra.Category.ModuleCat.Sheaf.OpensBasis
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.LineBundle.Affine.Basic
import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Quasicoherent
import TauCeti.AlgebraicGeometry.Modules.Sheaf
import TauCeti.AlgebraicGeometry.Modules.Tensor.AffineSections
import TauCeti.LinearAlgebra.ExteriorPower.Invertible
import TauCeti.LinearAlgebra.ExteriorPower.Twist

/-!
# Exterior powers of a twist by a line bundle

Let `M` be a quasi-coherent module and `L` an invertible sheaf on a scheme `X`. Then

`⋀ⁿ(M ⊗ L) ≅ ⋀ⁿ M ⊗ Lⁿ`,

through the isomorphism sending `(m₁ ⊗ l₁) ∧ ⋯ ∧ (mₙ ⊗ lₙ)` to
`(m₁ ∧ ⋯ ∧ mₙ) ⊗ (l₁ ⊗ ⋯ ⊗ lₙ)`. It is natural in `M` and `L`.

Over an affine open `U` the sections of both sides are the corresponding constructions on the
`Γ(X, U)`-modules `Γ(M, U)` and `Γ(L, U)`, and `Γ(L, U)` is an invertible module, so the isomorphism
of sections is `exteriorPower.tensorLineEquiv`. The formula on wedges shows that these isomorphisms
commute with restriction, and they are glued over the basis of affine opens.

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.exteriorPowerTensorLineIso`: the isomorphism
  `⋀ⁿ(M ⊗ L) ≅ ⋀ⁿ M ⊗ Lⁿ`;
* `AlgebraicGeometry.Scheme.Modules.exteriorPowerTensorLineIso_hom_app` and
  `AlgebraicGeometry.Scheme.Modules.exteriorPowerTensorLineIso_inv_app`: its values on wedges;
* `AlgebraicGeometry.Scheme.Modules.exteriorPower_tensor_line_hom_ext`: morphisms out of
  `⋀ⁿ(M ⊗ L)` are determined by the wedges of pure tensors over affine opens;
* `AlgebraicGeometry.Scheme.Modules.exteriorPowerTensorLineIso_hom_naturality`: naturality.
-/

public section

open CategoryTheory MonoidalCategory Opposite TopologicalSpace
open TauCeti (tensorPow tensorPowMap)
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open scoped TensorProduct

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

local notation "D[" d ", " A "]" => Functor.obj (exteriorPower (X := X) d) A

variable (M : X.Modules) (L : InvertibleSheaf X) (n : ℕ) {U V : X.Opens}

/-- The section `(m₁ ⊗ l₁) ∧ ⋯ ∧ (mₙ ⊗ lₙ)` of `⋀ⁿ(M ⊗ L)`. -/
private def wedgeTmul {n : ℕ} (m : Fin n → Γ(M, U)) (l : Fin n → Γ(L.obj, U)) :
    Γ(D[n, M ⊗ L.obj], U) :=
  (M ⊗ L.obj).exteriorPowerSections U n
    (ModuleCat.exteriorPower.mk fun i ↦ tmulRight M (l i) (m i))

/-- The section `(m₁ ∧ ⋯ ∧ mₙ) ⊗ (l₁ ⊗ ⋯ ⊗ lₙ)` of `⋀ⁿ M ⊗ Lⁿ`. -/
private def tmulWedge {n : ℕ} (m : Fin n → Γ(M, U)) (l : Fin n → Γ(L.obj, U)) :
    Γ(D[n, M] ⊗ tensorPow L.obj n, U) :=
  tmulRight D[n, M] (tensorPowProdSection l)
    (M.exteriorPowerSections U n (ModuleCat.exteriorPower.mk m))

variable {M L n}

private lemma map_wedgeTmul (j : V ⟶ U) (m : Fin n → Γ(M, U)) (l : Fin n → Γ(L.obj, U)) :
    D[n, M ⊗ L.obj].presheaf.map j.op (wedgeTmul M L m l) =
      wedgeTmul M L (M.presheaf.map j.op ∘ m) (L.obj.presheaf.map j.op ∘ l) := by
  refine ((M ⊗ L.obj).exteriorPowerSections_restrict_mk j n _).trans ?_
  exact congrArg (fun w ↦ (M ⊗ L.obj).exteriorPowerSections V n (ModuleCat.exteriorPower.mk w))
    (funext fun i ↦ map_tmulRight M j (l i) (m i))

private lemma map_tmulWedge (j : V ⟶ U) (m : Fin n → Γ(M, U)) (l : Fin n → Γ(L.obj, U)) :
    (D[n, M] ⊗ tensorPow L.obj n).presheaf.map j.op (tmulWedge M L m l) =
      tmulWedge M L (M.presheaf.map j.op ∘ m) (L.obj.presheaf.map j.op ∘ l) := by
  refine (map_tmulRight D[n, M] j _ _).trans ?_
  exact congrArg₂ (tmulRight D[n, M] · ·) (map_tensorPowProdSection j l)
    (M.exteriorPowerSections_restrict_mk j n m)

section Affine

variable [M.IsQuasicoherent] (hU : IsAffineOpen U)

variable (M L n) in
/-- Over an affine open, the sections of `⋀ⁿ(M ⊗ L)` are `⋀ⁿ(Γ(M, U) ⊗ Γ(L, U))`. -/
private def wedgeTmulEquiv :
    (⋀[Γ(X, U)]^n (Γ(M, U) ⊗[Γ(X, U)] Γ(L.obj, U))) ≃ₗ[Γ(X, U)] Γ(D[n, M ⊗ L.obj], U) :=
  ((ModuleCat.exteriorPower.functor Γ(X, U) n).mapIso
    (LinearEquiv.ofBijective _ (bijective_μ_sectionsFunctor M L.obj hU)).toModuleIso).toLinearEquiv
    ≪≫ₗ (M ⊗ L.obj).exteriorPowerSectionsEquiv hU n

private theorem wedgeTmulEquiv_ιMulti (m : Fin n → Γ(M, U)) (l : Fin n → Γ(L.obj, U)) :
    wedgeTmulEquiv M L n hU (exteriorPower.ιMulti Γ(X, U) n fun i ↦ m i ⊗ₜ[Γ(X, U)] l i) =
      wedgeTmul M L m l := by
  let μ := LinearEquiv.ofBijective _ (bijective_μ_sectionsFunctor M L.obj hU)
  -- On underlying modules, the functor `ModuleCat.exteriorPower.functor` is `exteriorPower.map` by
  -- definition.
  refine (congrArg ((M ⊗ L.obj).exteriorPowerSectionsEquiv hU n)
    ((exteriorPower.map_apply_ιMulti μ.toLinearMap _).trans ?_)).trans
      ((M ⊗ L.obj).exteriorPowerSectionsEquiv_apply hU n _)
  exact congrArg _ (funext fun i ↦ (tmulRight_apply _ _ _).symm)

variable (M L n) in
/-- Over an affine open, the sections of `⋀ⁿ M ⊗ Lⁿ` are `⋀ⁿ Γ(M, U) ⊗ Γ(L, U)ⁿ`. -/
private def tmulWedgeEquiv :
    ((⋀[Γ(X, U)]^n Γ(M, U)) ⊗[Γ(X, U)] (⨂[Γ(X, U)]^n Γ(L.obj, U))) ≃ₗ[Γ(X, U)]
      Γ(D[n, M] ⊗ tensorPow L.obj n, U) :=
  TensorProduct.congr (M.exteriorPowerSectionsEquiv hU n) (L.obj.tensorPowSectionsEquiv hU n) ≪≫ₗ
    LinearEquiv.ofBijective _ (bijective_μ_sectionsFunctor D[n, M] (tensorPow L.obj n) hU)

private theorem tmulWedgeEquiv_tmul (m : Fin n → Γ(M, U)) (l : Fin n → Γ(L.obj, U)) :
    tmulWedgeEquiv M L n hU (exteriorPower.ιMulti Γ(X, U) n m ⊗ₜ PiTensorProduct.tprod _ l) =
      tmulWedge M L m l := by
  refine .trans ?_ (tmulRight_apply _ _ _).symm
  -- A term, because the tensor map of the sections functor starts at the monoidal product of
  -- `ModuleCat`, which `rw` does not identify with the tensor product of modules.
  exact congrArg (Functor.LaxMonoidal.μ (sectionsFunctor U) D[n, M] (tensorPow L.obj n)).hom
    (congrArg₂ (· ⊗ₜ[Γ(X, U)] ·) (M.exteriorPowerSectionsEquiv_apply hU n _)
      (L.obj.tensorPowSectionsEquiv_tprod hU l))

variable (M L n) in
/-- The isomorphism `Γ(⋀ⁿ(M ⊗ L), U) ≃ Γ(⋀ⁿ M ⊗ Lⁿ, U)` over an affine open `U`. -/
private def twistSectionsEquiv :
    Γ(D[n, M ⊗ L.obj], U) ≃ₗ[Γ(X, U)] Γ(D[n, M] ⊗ tensorPow L.obj n, U) :=
  have := L.invertible_sections_of_isAffineOpen hU
  (wedgeTmulEquiv M L n hU).symm ≪≫ₗ
    exteriorPower.tensorLineEquiv Γ(X, U) Γ(M, U) Γ(L.obj, U) n ≪≫ₗ tmulWedgeEquiv M L n hU

private theorem twistSectionsEquiv_wedgeTmul (m : Fin n → Γ(M, U)) (l : Fin n → Γ(L.obj, U)) :
    twistSectionsEquiv M L n hU (wedgeTmul M L m l) = tmulWedge M L m l := by
  have := L.invertible_sections_of_isAffineOpen hU
  simp only [twistSectionsEquiv, LinearEquiv.trans_apply, ← wedgeTmulEquiv_ιMulti hU,
    LinearEquiv.symm_apply_apply, exteriorPower.tensorLineEquiv_ιMulti, tmulWedgeEquiv_tmul]

variable (M L n) in
include hU in
/-- Over an affine open, the wedges `(m₁ ⊗ l₁) ∧ ⋯ ∧ (mₙ ⊗ lₙ)` span the sections of
`⋀ⁿ(M ⊗ L)`. -/
private theorem span_range_wedgeTmul_eq_top :
    Submodule.span Γ(X, U) (Set.range fun p : (Fin n → Γ(M, U)) × (Fin n → Γ(L.obj, U)) ↦
      wedgeTmul M L p.1 p.2) = ⊤ := by
  -- The wedges of pure tensors span `⋀ⁿ(Γ(M, U) ⊗ Γ(L, U))`, and `wedgeTmulEquiv` is surjective.
  have h := congrArg (Submodule.map (wedgeTmulEquiv M L n hU).toLinearMap)
    (exteriorPower.ιMulti_span_of_span Γ(X, U) n _
      (TensorProduct.span_tmul_eq_top Γ(X, U) Γ(M, U) Γ(L.obj, U)))
  rw [Submodule.map_top, LinearEquiv.range, Submodule.map_span] at h
  refine top_unique (h.ge.trans (Submodule.span_mono ?_))
  rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
  choose m l h using fun i ↦ hw ⟨i, rfl⟩
  obtain rfl : (fun i ↦ m i ⊗ₜ l i) = w := funext h
  exact ⟨(m, l), (wedgeTmulEquiv_ιMulti hU m l).symm⟩

private lemma twistSectionsEquiv_naturality (hV : IsAffineOpen V) (j : V ⟶ U)
    (s : Γ(D[n, M ⊗ L.obj], U)) :
    twistSectionsEquiv M L n hV (D[n, M ⊗ L.obj].presheaf.map j.op s) =
      (D[n, M] ⊗ tensorPow L.obj n).presheaf.map j.op (twistSectionsEquiv M L n hU s) := by
  have hs := (span_range_wedgeTmul_eq_top M L n hU).ge (Submodule.mem_top (x := s))
  induction hs using Submodule.span_induction with
  | mem s hs =>
    obtain ⟨⟨m, l⟩, rfl⟩ := hs
    rw [map_wedgeTmul, twistSectionsEquiv_wedgeTmul, twistSectionsEquiv_wedgeTmul, map_tmulWedge]
  | zero => simp only [map_zero]
  | add s t _ _ hs ht => simp only [map_add, hs, ht]
  | smul r s _ hs => simp only [Scheme.Modules.map_smul, LinearEquiv.map_smul, hs]

end Affine

variable [M.IsQuasicoherent]

variable (M L n) in
/-- The morphism `⋀ⁿ(M ⊗ L) ⟶ ⋀ⁿ M ⊗ Lⁿ` glued from the isomorphisms over the affine opens. -/
private def exteriorPowerTensorLineHom : D[n, M ⊗ L.obj] ⟶ D[n, M] ⊗ tensorPow L.obj n :=
  TauCeti.SheafOfModules.homOfIsBasis X.isBasis_range_affineOpens
    (fun U ↦ (twistSectionsEquiv M L n U.property).toLinearMap)
    (fun {U V} j ↦ twistSectionsEquiv_naturality V.property U.property j)

private lemma exteriorPowerTensorLineHom_app (U : X.affineOpens)
    (s : Γ(D[n, M ⊗ L.obj], U.val)) :
    (exteriorPowerTensorLineHom M L n).app U.val s = twistSectionsEquiv M L n U.property s :=
  TauCeti.SheafOfModules.homOfIsBasis_app X.isBasis_range_affineOpens _
    (fun {U V} j ↦ twistSectionsEquiv_naturality V.property U.property j) U s

variable (M L n) in
/-- **Exterior powers of a twist.** For a quasi-coherent module `M` and an invertible sheaf `L`, the
isomorphism `⋀ⁿ(M ⊗ L) ≅ ⋀ⁿ M ⊗ Lⁿ` sending `(m₁ ⊗ l₁) ∧ ⋯ ∧ (mₙ ⊗ lₙ)` to
`(m₁ ∧ ⋯ ∧ mₙ) ⊗ (l₁ ⊗ ⋯ ⊗ lₙ)` (`exteriorPowerTensorLineIso_hom_app`). -/
def exteriorPowerTensorLineIso :
    (exteriorPower n).obj (M ⊗ L.obj) ≅ (exteriorPower n).obj M ⊗ tensorPow L.obj n := by
  have : IsIso (exteriorPowerTensorLineHom M L n) := by
    refine Hom.isIso_of_isBasis _ X.isBasis_range_affineOpens fun U ↦ ?_
    refine (ConcreteCategory.isIso_iff_bijective _).2 ?_
    have he : ⇑((exteriorPowerTensorLineHom M L n).app U.val) =
        ⇑(twistSectionsEquiv M L n U.property) :=
      funext (exteriorPowerTensorLineHom_app U)
    rw [he]
    exact (twistSectionsEquiv M L n U.property).bijective
  exact asIso (exteriorPowerTensorLineHom M L n)

/-- Over any open `U`, `exteriorPowerTensorLineIso` sends `(m₁ ⊗ l₁) ∧ ⋯ ∧ (mₙ ⊗ lₙ)` to
`(m₁ ∧ ⋯ ∧ mₙ) ⊗ (l₁ ⊗ ⋯ ⊗ lₙ)`. -/
@[simp↓] -- Apply the formula before converting the wedges to `exteriorPowerMk`.
theorem exteriorPowerTensorLineIso_hom_app (m : Fin n → Γ(M, U)) (l : Fin n → Γ(L.obj, U)) :
    (exteriorPowerTensorLineIso M L n).hom.app U
        ((M ⊗ L.obj).exteriorPowerSections U n
          (ModuleCat.exteriorPower.mk fun i ↦ tmulRight M (l i) (m i))) =
      tmulRight ((exteriorPower n).obj M) (tensorPowProdSection l)
        (M.exteriorPowerSections U n (ModuleCat.exteriorPower.mk m)) := by
  -- Both sides are sections of a sheaf; compare them on the affine opens in `U`.
  refine TopCat.Presheaf.IsSheaf.section_ext (D[n, M] ⊗ tensorPow L.obj n).isSheaf fun x hx ↦ ?_
  obtain ⟨_, ⟨V, rfl⟩, hxV, hVU⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_range_affineOpens hx
  refine ⟨V.val, hVU, hxV, ?_⟩
  let j : V.val ⟶ U := homOfLE hVU
  refine (Hom.naturality_apply (exteriorPowerTensorLineIso M L n).hom j _).symm.trans ?_
  refine (congrArg _ (map_wedgeTmul j m l)).trans ?_
  exact (exteriorPowerTensorLineHom_app V _).trans
    ((twistSectionsEquiv_wedgeTmul V.property _ _).trans (map_tmulWedge j m l).symm)

/-- Over any open `U`, the inverse of `exteriorPowerTensorLineIso` sends
`(m₁ ∧ ⋯ ∧ mₙ) ⊗ (l₁ ⊗ ⋯ ⊗ lₙ)` to `(m₁ ⊗ l₁) ∧ ⋯ ∧ (mₙ ⊗ lₙ)`. -/
@[simp↓] -- Apply the formula before converting the wedges to `exteriorPowerMk`.
theorem exteriorPowerTensorLineIso_inv_app (m : Fin n → Γ(M, U)) (l : Fin n → Γ(L.obj, U)) :
    (exteriorPowerTensorLineIso M L n).inv.app U
        (tmulRight ((exteriorPower n).obj M) (tensorPowProdSection l)
          (M.exteriorPowerSections U n (ModuleCat.exteriorPower.mk m))) =
      (M ⊗ L.obj).exteriorPowerSections U n
        (ModuleCat.exteriorPower.mk fun i ↦ tmulRight M (l i) (m i)) := by
  rw [← exteriorPowerTensorLineIso_hom_app m l]
  exact (exteriorPowerTensorLineIso M L n).modules_hom_inv_id_app_apply U _

/-- Two morphisms out of `⋀ⁿ(M ⊗ L)` are equal if they agree on the wedges
`(m₁ ⊗ l₁) ∧ ⋯ ∧ (mₙ ⊗ lₙ)` of sections over the affine opens. -/
theorem exteriorPower_tensor_line_hom_ext {P : X.Modules}
    {f g : (exteriorPower n).obj (M ⊗ L.obj) ⟶ P}
    (h : ∀ U : X.Opens, IsAffineOpen U → ∀ (m : Fin n → Γ(M, U)) (l : Fin n → Γ(L.obj, U)),
      f.app U ((M ⊗ L.obj).exteriorPowerSections U n
          (ModuleCat.exteriorPower.mk fun i ↦ tmulRight M (l i) (m i))) =
        g.app U ((M ⊗ L.obj).exteriorPowerSections U n
          (ModuleCat.exteriorPower.mk fun i ↦ tmulRight M (l i) (m i)))) :
    f = g := by
  refine TauCeti.SheafOfModules.hom_ext_of_isBasis X.isBasis_range_affineOpens fun U s ↦ ?_
  have := LinearMap.ext_on_range (f := f.appₗ U.val) (g := g.appₗ U.val)
    (span_range_wedgeTmul_eq_top M L n U.property) fun p ↦ by
      rw [Hom.coe_appₗ, Hom.coe_appₗ]
      exact h U.val U.property p.1 p.2
  exact (f.appₗ_apply U.val s).symm.trans
    ((LinearMap.congr_fun this s).trans (g.appₗ_apply U.val s))

/-- `exteriorPowerTensorLineIso` is natural in the module and in the line bundle. -/
@[reassoc]
theorem exteriorPowerTensorLineIso_hom_naturality {M' : X.Modules} [M'.IsQuasicoherent]
    {L' : InvertibleSheaf X} (f : M ⟶ M') (g : L ⟶ L') :
    (exteriorPower n).map (f ⊗ₘ g.hom) ≫ (exteriorPowerTensorLineIso M' L' n).hom =
      (exteriorPowerTensorLineIso M L n).hom ≫
        ((exteriorPower n).map f ⊗ₘ tensorPowMap g.hom n) := by
  refine exteriorPower_tensor_line_hom_ext fun U _ m l ↦ ?_
  let Γₛ := sectionsFunctor U ⋙ ModuleCat.equivalenceSemimoduleCat.functor
  have h₁ : (tensorPowMap g.hom n).app U (tensorPowProdSection l) =
      tensorPowProdSection (g.hom.app U ∘ l) := by
    rw [tensorPowProdSection_eq_mapTensorPowMk, tensorPowProdSection_eq_mapTensorPowMk]
    refine (sectionsFunctor_comp_equivalenceSemimoduleCat_map_apply _ _).symm.trans ?_
    exact (Γₛ.map_tensorPowMap_mapTensorPowMk g.hom n l).trans (congrArg _ (funext fun i ↦
      sectionsFunctor_comp_equivalenceSemimoduleCat_map_apply g.hom (l i)))
  have h₂ : ((exteriorPower n).map (f ⊗ₘ g.hom)).app U ((M ⊗ L.obj).exteriorPowerSections U n
      (ModuleCat.exteriorPower.mk fun i ↦ tmulRight M (l i) (m i))) =
      (M' ⊗ L'.obj).exteriorPowerSections U n
        (ModuleCat.exteriorPower.mk fun i ↦
          tmulRight M' ((g.hom.app U ∘ l) i) ((f.app U ∘ m) i)) :=
    (exteriorPower_map_app_exteriorPowerSections_mk _ _ U _).trans <|
      congrArg (fun w ↦ (M' ⊗ L'.obj).exteriorPowerSections U n (ModuleCat.exteriorPower.mk w))
        (funext fun i ↦ tensorHom_app_tmulRight M f g.hom (l i) (m i))
  rw [Hom.comp_app, Hom.comp_app]
  -- Both sides are values of composites of module maps, evaluated here one map at a time.
  refine (congrArg ((exteriorPowerTensorLineIso M' L' n).hom.app U) h₂).trans <|
    (exteriorPowerTensorLineIso_hom_app _ _).trans <| .trans ?_
      (congrArg (((exteriorPower n).map f ⊗ₘ tensorPowMap g.hom n).app U)
        (exteriorPowerTensorLineIso_hom_app m l)).symm
  refine .trans ?_ (tensorHom_app_tmulRight ((exteriorPower n).obj M) _ _ _ _).symm
  exact congrArg₂ (tmulRight ((exteriorPower n).obj M') · ·) h₁.symm
    (exteriorPower_map_app_exteriorPowerSections_mk M f U m).symm

end AlgebraicGeometry.Scheme.Modules
