/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Endomorphisms
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
public import TauCeti.AlgebraicGeometry.Modules.Algebra.Pushforward.Basic
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
public import TauCeti.AlgebraicGeometry.Modules.Pullback.TensorSections
import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Basic

/-!
# Lifts of a morphism of schemes to global sections

Let `f : X' ⟶ X` be a morphism of schemes, `M` a sheaf of modules on `X` and `M'` one on `X'`. A map
`Φ : Γ(X, M) → Γ(X', M')` is a *lift of `f`* if it is pull-back of sections along `f` followed by an
isomorphism `f^* M ≅ M'`. For line bundles `L` and `L'` this is how a morphism acts on sections
when `L'` is only known to be isomorphic to `f^* L`: lifts of a translation of a group scheme to
the sections of a line bundle are the action of its theta group.

A lift is additive and semilinear over pull-back of global functions, so it is linear over a
common base ring. Lifts compose, and a lift of a composite `g ≫ f` factors through any lift of
`f`. Two lifts to a line bundle differ by a unit global function of the
source, since an automorphism of a line bundle is multiplication by such a unit; so they are
proportional by an element of the base ring `R` when every global function of the source comes
from `R`. They are equal once they agree on sections whose images have no common
zero. For line bundles, a lift from `L` to `L'` exists exactly when the
class of `L'` is the pull-back of the class of `L`, and a lift along a quasi-compact
scheme-theoretically dominant morphism is injective, because pull-back of sections of a line
bundle along such a morphism is
(`AlgebraicGeometry.Scheme.Hom.pullbackSections_injective_of_isSchemeTheoreticallyDominant`).

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.IsSectionLift`: `f.IsSectionLift M M' Φ` says that `Φ` is pull-back
  of global sections along `f` followed by an isomorphism `f^* M ≅ M'`.
* `AlgebraicGeometry.Scheme.Hom.IsSectionLift.linearMap`: a lift of a morphism over `Spec R` as an
  `R`-linear map.

## Main results

* `AlgebraicGeometry.Scheme.Hom.isSectionLift_id`,
  `AlgebraicGeometry.Scheme.Hom.IsSectionLift.comp`: the identity map is a lift of the identity
  morphism, and lifts compose.
* `AlgebraicGeometry.Scheme.Hom.linearMap_isSectionLift_of_iso_pullbackId`,
  `AlgebraicGeometry.Scheme.Hom.linearMap_isSectionLift_of_iso_comp`: the same for the linear maps
  given by chosen isomorphisms `f^* M ≅ M'`.
* `AlgebraicGeometry.Scheme.Hom.IsSectionLift.of_eq`: a lift of a morphism is a lift of every
  morphism equal to it.
* `AlgebraicGeometry.Scheme.Hom.IsSectionLift.exists_isSectionLift_comp_eq`: a lift of a composite
  `g ≫ f` is a lift of `f` followed by a lift of `g`, for any given lift of `f`.
* `AlgebraicGeometry.Scheme.Hom.IsSectionLift.exists_iso`: two lifts of `f` from the same sheaf
  differ by an isomorphism of their targets.
* `AlgebraicGeometry.Scheme.Hom.IsSectionLift.isInvertible`: the target of a lift from an
  invertible sheaf is invertible.
* `AlgebraicGeometry.Scheme.Hom.isSectionLift_appTop`: pull-back of global functions is a lift
  between the structure sheaves.
* `AlgebraicGeometry.Scheme.Hom.IsSectionLift.exists_isSectionLift_tensorObj`,
  `AlgebraicGeometry.Scheme.Hom.IsSectionLift.exists_isSectionLift_tensorObj_unit`: two lifts of
  `f`, from `M` to `M'` and from `N` to `N'`, give a lift from `M ⊗ N` to `M' ⊗ N'` which is their
  product on products of global sections; for lifts to the structure sheaf, a lift from `M ⊗ N`
  to the structure sheaf which is the product of functions.
* `AlgebraicGeometry.Scheme.Hom.IsSectionLift.exists_isSectionLift_tensorPow`: a lift of `f` from
  `M` to `M'` gives a lift from `Mᵐ` to `M'ᵐ` which sends each product of `m` global sections to
  the product of their images.
* `AlgebraicGeometry.Scheme.Hom.IsSectionLift.map_smul`,
  `AlgebraicGeometry.Scheme.Hom.IsSectionLift.map_base_smul_of_comp_eq`,
  `AlgebraicGeometry.Scheme.Hom.IsSectionLift.map_base_smul`: a lift of `f` is semilinear over
  `f.appTop`, semilinear over `φ : R → K` when `f` is a morphism over `Spec φ`, and linear over
  `R` when `f` is a morphism over `Spec R`.
* `AlgebraicGeometry.Scheme.Hom.IsSectionLift.injective`: a lift along a quasi-compact
  scheme-theoretically dominant morphism, from an invertible sheaf, is injective.
* `AlgebraicGeometry.Scheme.Hom.IsSectionLift.apply_eq_appLE_smul`: if `f` maps into an open `U`
  on which `t = r • s` for a function `r` on `U`, then `Φ t` is `Φ s` times the pull-back of `r`.
* `AlgebraicGeometry.Scheme.Hom.IsSectionLift.exists_units_eq_smul`,
  `AlgebraicGeometry.Scheme.Hom.IsSectionLift.isSectionLift_iff_exists_units_eq_smul`,
  `AlgebraicGeometry.Scheme.Hom.IsSectionLift.exists_eq_base_smul`: two lifts to an invertible
  sheaf differ by a unit global function of the source, and by an element of `R` when the source is
  a scheme over `Spec R` all of whose global functions come from `R`.
* `AlgebraicGeometry.Scheme.Hom.IsSectionLift.exists_apply_eq_base_smul_of_comp_eq`: lifts of two
  endomorphisms compatible with `f` are compatible with a lift of `f` up to an element of `R`.
* `AlgebraicGeometry.Scheme.Hom.IsSectionLift.map_smul_eq_mul`,
  `AlgebraicGeometry.Scheme.Hom.IsSectionLift.exists_units_eq_mul`: for lifts to the structure
  sheaf of the source, the action of a function is multiplication by its pull-back, and two such
  lifts differ by multiplication with a unit global function of the source.
* `AlgebraicGeometry.Scheme.Hom.IsSectionLift.nonvanishingLocus_apply`: for a lift `Φ` of `f`
  between invertible sheaves, the nonvanishing locus of `Φ s` is the preimage under `f` of that of
  `s`.
* `AlgebraicGeometry.Scheme.Hom.IsSectionLift.eq_of_apply_eq`: two lifts to an invertible sheaf
  agreeing on sections whose images have no common zero are equal.
* `TauCeti.AlgebraicGeometry.exists_isSectionLift_iff`: a lift of `f` from a line bundle `L` to a
  line bundle `L'` exists exactly when `[L'] = f^* [L]`.
* `TauCeti.AlgebraicGeometry.exists_linearMap_isSectionLift_iff`: for `f` over `Spec R`, an
  `R`-linear lift exists under the same condition.

## References

* D. Mumford, *On the equations defining abelian varieties I*, Invent. Math. 1 (1966), §1, for
  lifts of translations to the sections of a line bundle.
* Compare `New.Variety.IsSectionLift`, `New.Variety.exists_isSectionLift`,
  `New.Variety.IsSectionLift.picClass_eq`, `New.Variety.IsSectionLift.injective`,
  `New.Variety.IsSectionLift.exists_eq_smul` and `New.Variety.IsSectionLift.comp`
  (`Lib/Shimura/ThetaGroup`, in the folder `grh` of
  https://github.com/lsernau/grh-lean, commit 72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0,
  Copyright 2026 Anthropic, PBC), cited for lifts of a morphism to sections of line bundles.
* `AlgebraicGeometry.Scheme.Hom.IsSectionLift.exists_apply_eq_base_smul_of_comp_eq` is adapted from
  a step of `New.ThetaObject.IsPullbackAlong.translationLift_comm_coordSection` in
  `src/Lib/Shimura/ThetaModuli/ThetaFamilyRigidity.lean` of
  https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0).
  `AlgebraicGeometry.Scheme.Hom.IsSectionLift.exists_isSectionLift_tensorPow` is adapted from the
  lifts of translations to tensor powers of the line bundle of an object in the same file
  (Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-! ### Lifts of a morphism to global sections -/

variable {X X' X'' : Scheme.{u}}

/-- **A lift of a morphism to global sections.** For a morphism `f : X' ⟶ X` of schemes and
sheaves of modules `M` on `X` and `M'` on `X'`, a map `Φ : Γ(X, M) → Γ(X', M')` is a lift of `f` if
it is pull-back of sections along `f` followed by an isomorphism `f^* M ≅ M'`. -/
def IsSectionLift (f : X' ⟶ X) (M : X.Modules) (M' : X'.Modules) (Φ : Γ(M, ⊤) → Γ(M', ⊤)) :
    Prop :=
  ∃ e : (Scheme.Modules.pullback f).obj M ≅ M',
    ∀ s, Φ s = e.hom.app ⊤ (f.pullbackSectionsLE M ⊤ ⊤ f.preimage_top.ge s)

/-- A map is a lift of `f` exactly when it is pull-back of sections along `f` followed by an
isomorphism `f^* M ≅ M'`. -/
theorem isSectionLift_iff {f : X' ⟶ X} {M : X.Modules} {M' : X'.Modules}
    {Φ : Γ(M, ⊤) → Γ(M', ⊤)} :
    f.IsSectionLift M M' Φ ↔ ∃ e : (Scheme.Modules.pullback f).obj M ≅ M',
      ∀ s, Φ s = e.hom.app ⊤ (f.pullbackSectionsLE M ⊤ ⊤ f.preimage_top.ge s) :=
  Iff.rfl

/-- Pull-back of sections along `f` followed by an isomorphism `f^* M ≅ M'` is a lift of `f`. -/
theorem isSectionLift_of_iso (f : X' ⟶ X) {M : X.Modules} {M' : X'.Modules}
    (e : (Scheme.Modules.pullback f).obj M ≅ M') :
    f.IsSectionLift M M'
      fun s ↦ e.hom.app ⊤ (f.pullbackSectionsLE M ⊤ ⊤ f.preimage_top.ge s) :=
  ⟨e, fun _ ↦ rfl⟩

/-- The identity map of the global sections of `M` is a lift of the identity morphism. -/
theorem isSectionLift_id (M : X.Modules) : IsSectionLift (𝟙 X) M M id :=
  ⟨(Scheme.Modules.pullbackId X).app M, fun s ↦ by
    rw [pullbackSectionsLE_top]
    exact (pullbackSections_id M ⊤ s).symm⟩

open MonoidalCategory in
/-- Pull-back of global functions along a morphism `f` is a lift of `f` from the structure sheaf to
the structure sheaf. -/
theorem isSectionLift_appTop (f : X' ⟶ X) :
    f.IsSectionLift (𝟙_ X.Modules) (𝟙_ X'.Modules) f.appTop := by
  refine isSectionLift_iff.2 ⟨Scheme.Modules.pullbackObjUnitIso f, fun r ↦ ?_⟩
  rw [pullbackSectionsLE_top]
  -- by definition the sections of `𝟙_ X.Modules` are the functions, `f.appTop` is `f.app ⊤`, and
  -- `f ⁻¹ᵁ ⊤` is `⊤`
  exact (f.pullbackObjUnitIso_hom_app_pullbackSections ⊤ r).symm

namespace IsSectionLift

variable {f : X' ⟶ X} {M : X.Modules} {M' : X'.Modules} {Φ : Γ(M, ⊤) → Γ(M', ⊤)}

/-- A lift of a morphism is a lift of every morphism equal to it. -/
theorem of_eq {f' : X' ⟶ X} (hΦ : f.IsSectionLift M M' Φ) (h : f = f') :
    f'.IsSectionLift M M' Φ :=
  h ▸ hΦ

/-- **Lifts compose.** A lift of `f` followed by a lift of `g` is a lift of `g ≫ f`. -/
theorem comp {g : X'' ⟶ X'} {M'' : X''.Modules} {Ψ : Γ(M', ⊤) → Γ(M'', ⊤)}
    (hΦ : f.IsSectionLift M M' Φ) (hΨ : g.IsSectionLift M' M'' Ψ) :
    (g ≫ f).IsSectionLift M M'' (Ψ ∘ Φ) := by
  obtain ⟨e, he⟩ := hΦ
  obtain ⟨e', he'⟩ := hΨ
  obtain ⟨d, hd⟩ := exists_pullbackIso_comp_of_pullback f M ⊤ g ⊤ f.preimage_top.ge e id Φ
    (fun s ↦ (he s).symm) g.preimage_top.ge
  refine ⟨d ≪≫ e', fun s ↦ ?_⟩
  rw [Function.comp_apply, he', ← hd, Iso.trans_hom, Scheme.Modules.Hom.comp_app,
    ConcreteCategory.comp_apply, id_eq]

/-- **A lift of a composite factors through a lift of its second morphism.** If `Φ` is a lift of
`f` from `M` to `M'` and `Θ` is a lift of `g ≫ f` from `M` to `M''`, then `Θ` is `Φ` followed by a
lift of `g` from `M'` to `M''`. -/
theorem exists_isSectionLift_comp_eq {g : X'' ⟶ X'} {M'' : X''.Modules}
    {Θ : Γ(M, ⊤) → Γ(M'', ⊤)} (hΦ : f.IsSectionLift M M' Φ)
    (hΘ : (g ≫ f).IsSectionLift M M'' Θ) :
    ∃ Ψ : Γ(M', ⊤) → Γ(M'', ⊤), g.IsSectionLift M' M'' Ψ ∧ ∀ s, Ψ (Φ s) = Θ s := by
  obtain ⟨e, he⟩ := hΦ
  obtain ⟨e', he'⟩ := hΘ
  obtain ⟨d, hd⟩ := exists_pullbackIso_comp_of_pullback f M ⊤ g ⊤ f.preimage_top.ge e id Φ
    (fun s ↦ (he s).symm) g.preimage_top.ge
  refine ⟨_, isSectionLift_of_iso g (d.symm ≪≫ e'), fun s ↦ ?_⟩
  -- `d⁻¹` carries the pull-back of `Φ s` along `g` back to the pull-back of `s` along `g ≫ f`
  rw [he', ← hd]
  simp [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app]

open MonoidalCategory in
/-- **Lifts to a tensor product.** For lifts `Φ` and `Ψ` of `f`, from `M` to `M'` and from `N` to
`N'`, there is a lift of `f` from `M ⊗ N` to `M' ⊗ N'` which sends every product `s ⊗ t` of
global sections to `Φ s ⊗ Ψ t`. -/
theorem exists_isSectionLift_tensorObj {N : X.Modules} {N' : X'.Modules}
    {Ψ : Γ(N, ⊤) → Γ(N', ⊤)} (hΦ : f.IsSectionLift M M' Φ) (hΨ : f.IsSectionLift N N' Ψ) :
    ∃ Θ : Γ(M ⊗ N, ⊤) → Γ(M' ⊗ N', ⊤), f.IsSectionLift (M ⊗ N) (M' ⊗ N') Θ ∧
      ∀ s t, Θ (Scheme.Modules.tmulRight M t s) = Scheme.Modules.tmulRight M' (Ψ t) (Φ s) := by
  obtain ⟨a, ha⟩ := hΦ
  obtain ⟨b, hb⟩ := hΨ
  -- The isomorphism `f^* (M ⊗ N) ≅ f^* M ⊗ f^* N ≅ M' ⊗ N'`.
  refine ⟨_, isSectionLift_of_iso f
    ((Functor.Monoidal.μIso (Scheme.Modules.pullback f) M N).symm ≪≫ (a ⊗ᵢ b)), fun s t ↦ ?_⟩
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.Monoidal.μIso_inv, tensorIso_hom,
    Scheme.Modules.Hom.comp_app, CategoryTheory.comp_apply]
  -- Pull-back of sections is multiplicative, and `a ⊗ b` acts factorwise on products.
  rw [δ_app_pullbackSectionsLE_tmulRight, Scheme.Modules.tensorHom_app_tmulRight, ha, hb]

/-- **Lifts to tensor powers.** A lift `Φ` of `f` from `M` to `M'` induces a lift of `f` from `Mᵐ`
to `M'ᵐ` sending each product of `m` sections `e i` to the product of the `Φ (e i)`. -/
theorem exists_isSectionLift_tensorPow (hΦ : f.IsSectionLift M M' Φ) (m : ℕ) :
    ∃ Θ : Γ(TauCeti.tensorPow M m, ⊤) → Γ(TauCeti.tensorPow M' m, ⊤),
      f.IsSectionLift (TauCeti.tensorPow M m) (TauCeti.tensorPow M' m) Θ ∧
      ∀ e : Fin m → Γ(M, ⊤), Θ (Scheme.Modules.tensorPowProdSection e) =
        Scheme.Modules.tensorPowProdSection (Φ ∘ e) := by
  induction m with
  | zero => exact ⟨f.appTop, isSectionLift_appTop f, fun _ ↦ by
      rw [Scheme.Modules.tensorPowProdSection_zero, Scheme.Modules.tensorPowProdSection_zero]
      exact f.appTop.hom.map_one⟩
  | succ m ih =>
    obtain ⟨Θ, hΘ, h⟩ := ih
    obtain ⟨Θ', hΘ', h'⟩ := hΦ.exists_isSectionLift_tensorObj hΘ
    refine ⟨Θ', hΘ', fun e ↦ ?_⟩
    rw [Scheme.Modules.tensorPowProdSection_succ, Scheme.Modules.tensorPowProdSection_succ, h', h,
      Fin.comp_tail, Function.comp_apply]

/-- A lift of `f` followed by the map on global sections of an isomorphism of the target sheaf is
a lift of `f`. -/
theorem comp_iso {M'' : X'.Modules} (hΦ : f.IsSectionLift M M' Φ) (e : M' ≅ M'') :
    f.IsSectionLift M M'' fun s ↦ e.hom.app ⊤ (Φ s) := by
  obtain ⟨a, ha⟩ := hΦ
  exact ⟨a ≪≫ e, fun s ↦ by
    rw [Iso.trans_hom, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, ← ha]⟩

/-- **Two lifts of a morphism differ by an isomorphism of their targets.** For lifts `Φ` and `Ψ` of
`f` from `M`, to `M'` and to `M''`, some isomorphism `M' ≅ M''` sends each `Φ s` to `Ψ s`. -/
theorem exists_iso {M'' : X'.Modules} {Ψ : Γ(M, ⊤) → Γ(M'', ⊤)} (hΦ : f.IsSectionLift M M' Φ)
    (hΨ : f.IsSectionLift M M'' Ψ) : ∃ e : M' ≅ M'', ∀ s, e.hom.app ⊤ (Φ s) = Ψ s := by
  obtain ⟨a, ha⟩ := hΦ
  obtain ⟨b, hb⟩ := hΨ
  refine ⟨a.symm ≪≫ b, fun s ↦ ?_⟩
  rw [ha, hb, ← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, Iso.trans_hom,
    Iso.symm_hom, Iso.hom_inv_id_assoc]

open MonoidalCategory in
/-- **Lifts of a tensor product to the structure sheaf.** For lifts `Φ` and `Ψ` of `f` from `M` and
from `N` to the structure sheaf of the source, there is a lift of `f` from `M ⊗ N` to the
structure sheaf which sends every product `s ⊗ t` of global sections to the product `Φ s * Ψ t`
of functions. -/
theorem exists_isSectionLift_tensorObj_unit {N : X.Modules} {Φ : Γ(M, ⊤) → Γ(X', ⊤)}
    {Ψ : Γ(N, ⊤) → Γ(X', ⊤)} (hΦ : f.IsSectionLift M (𝟙_ X'.Modules) Φ)
    (hΨ : f.IsSectionLift N (𝟙_ X'.Modules) Ψ) :
    ∃ Θ : Γ(M ⊗ N, ⊤) → Γ(X', ⊤), f.IsSectionLift (M ⊗ N) (𝟙_ X'.Modules) Θ ∧
      ∀ s t, Θ (Scheme.Modules.tmulRight M t s) = Φ s * Ψ t := by
  obtain ⟨Θ, hΘ, h⟩ := hΦ.exists_isSectionLift_tensorObj hΨ
  refine ⟨_, hΘ.comp_iso (λ_ (𝟙_ X'.Modules)), fun s t ↦ ?_⟩
  -- The left unitor `𝒪 ⊗ 𝒪 ≅ 𝒪` sends a product of two functions to their product. The steps
  -- are composed as terms: `Γ(X', ⊤)` and `Γ(𝟙_ X'.Modules, ⊤)` agree only up to unfolding, so
  -- rewriting does not find them.
  exact (congrArg ((λ_ (𝟙_ X'.Modules)).hom.app ⊤)
    ((h s t).trans (Scheme.Modules.tmulRight_apply _ _ _))).trans
      (Scheme.leftUnitor_hom_app_μ_tmul ⊤ (Φ s) (Ψ t))

/-- The target of a lift from an invertible sheaf is invertible: it is isomorphic to the pull-back
of the source. -/
theorem isInvertible [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M]
    (hΦ : f.IsSectionLift M M' Φ) :
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X' M' := by
  obtain ⟨e, -⟩ := hΦ
  exact (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X').prop_of_iso e inferInstance

/-- A lift of a morphism is additive. -/
theorem map_add (hΦ : f.IsSectionLift M M' Φ) (s t : Γ(M, ⊤)) : Φ (s + t) = Φ s + Φ t := by
  obtain ⟨e, he⟩ := hΦ
  rw [he, he, he, _root_.map_add, _root_.map_add]

/-- A lift of a morphism maps the zero section to the zero section. -/
theorem map_zero (hΦ : f.IsSectionLift M M' Φ) : Φ 0 = 0 := by
  obtain ⟨e, he⟩ := hΦ
  rw [he, _root_.map_zero, _root_.map_zero]

/-- A lift of `f` is semilinear over pull-back of global functions along `f`. -/
theorem map_smul (hΦ : f.IsSectionLift M M' Φ) (r : Γ(X, ⊤)) (s : Γ(M, ⊤)) :
    Φ (r • s) = f.appTop r • Φ s := by
  obtain ⟨e, he⟩ := hΦ
  rw [he, he, map_smulₛₗ, Scheme.Modules.Hom.app_smul]
  exact congrArg (fun ψ : Γ(X, ⊤) ⟶ Γ(X', ⊤) ↦ ψ r • _) f.appLE_eq_app

open MonoidalCategory in
/-- A lift `Φ` of `f` to the structure sheaf of the source maps the product `r • s` of a section
with a global function `r` to the product of functions `f.appTop r * Φ s`. -/
theorem map_smul_eq_mul {Φ : Γ(M, ⊤) → Γ(X', ⊤)} (hΦ : f.IsSectionLift M (𝟙_ X'.Modules) Φ)
    (r : Γ(X, ⊤)) (s : Γ(M, ⊤)) : Φ (r • s) = f.appTop r * Φ s :=
  -- the action of functions on the structure sheaf is multiplication
  (hΦ.map_smul r s).trans (Scheme.Modules.unit_smul_eq_mul _ _ _ _)

/-- **A lift along a quasi-compact scheme-theoretically dominant morphism is injective.** A lift
of a quasi-compact scheme-theoretically dominant morphism `f`, from an invertible sheaf, is
injective. -/
theorem injective [QuasiCompact f] [IsSchemeTheoreticallyDominant f]
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M]
    (hΦ : f.IsSectionLift M M' Φ) : Function.Injective Φ := by
  obtain ⟨e, he⟩ := hΦ
  intro s t hst
  rw [he, he] at hst
  have h := (ConcreteCategory.bijective_of_isIso (e.hom.app ⊤)).1 hst
  rw [pullbackSectionsLE_top, pullbackSectionsLE_top] at h
  exact f.pullbackSections_injective_of_isSchemeTheoreticallyDominant M ⊤ h

/-- **A lift is semilinear over the functions on an open through which the morphism factors.**
Let `Φ` be a lift of `f`, and let `U` be an open of `X` whose preimage under `f` is all of `X'`. If
two global sections `s` and `t` of `M` satisfy `t = r • s` on `U` for a function `r` on `U`, then
`Φ t` is `Φ s` multiplied by the pull-back of `r` along `f`. -/
theorem apply_eq_appLE_smul (hΦ : f.IsSectionLift M M' Φ) {U : X.Opens} (hU : ⊤ ≤ f ⁻¹ᵁ U)
    {r : Γ(X, U)} {s t : Γ(M, ⊤)}
    (h : M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op t =
      r • M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op s) :
    Φ t = f.appLE U ⊤ hU r • Φ s := by
  obtain ⟨e, he⟩ := hΦ
  have hres := f.pullbackSectionsLE_map M ⊤ ⊤ f.preimage_top.ge (homOfLE le_top : U ⟶ ⊤) hU
  rw [he, he, ← hres t, ← hres s, h, map_smulₛₗ, Scheme.Modules.Hom.app_smul]

/-- A lift of a morphism multiplied by a unit global function of the source is a lift. -/
theorem units_smul (hΦ : f.IsSectionLift M M' Φ) (u : Γ(X', ⊤)ˣ) :
    f.IsSectionLift M M' fun s ↦ (u : Γ(X', ⊤)) • Φ s := by
  simpa only [asIso_hom, Scheme.Modules.globalSectionsSmul_app_top_apply] using
    hΦ.comp_iso (asIso (M'.globalSectionsSmul u))

/-- **Two lifts are proportional.** Two lifts of a morphism to an invertible sheaf differ by a
unit global function of the source: the two isomorphisms `f^* M ≅ M'` differ by an automorphism of
`M'`, which is multiplication by a unit. -/
theorem exists_units_eq_smul [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X' M']
    {Ψ : Γ(M, ⊤) → Γ(M', ⊤)} (hΦ : f.IsSectionLift M M' Φ) (hΨ : f.IsSectionLift M M' Ψ) :
    ∃ u : Γ(X', ⊤)ˣ, ∀ s, Ψ s = (u : Γ(X', ⊤)) • Φ s := by
  -- the automorphism `e` of `M'` with `e ∘ Φ = Ψ` is multiplication by the unit attached to it
  obtain ⟨e, he⟩ := hΦ.exists_iso hΨ
  have h := Scheme.Modules.globalSectionsSmul_unitsGlobalSectionsMulEquivAut_symm M' (.of e)
  exact ⟨(Scheme.Modules.unitsGlobalSectionsMulEquivAut M').symm (.of e), fun s ↦
    ((he s).symm.trans congr($(h.symm).app ⊤ (Φ s))).trans
      (M'.globalSectionsSmul_app_top_apply _ _)⟩

/-- Given a lift `Φ` of a morphism to an invertible sheaf, the lifts of the morphism are the
multiples of `Φ` by the unit global functions of the source. -/
theorem isSectionLift_iff_exists_units_eq_smul
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X' M'] {Ψ : Γ(M, ⊤) → Γ(M', ⊤)}
    (hΦ : f.IsSectionLift M M' Φ) :
    f.IsSectionLift M M' Ψ ↔ ∃ u : Γ(X', ⊤)ˣ, ∀ s, Ψ s = (u : Γ(X', ⊤)) • Φ s := by
  refine ⟨hΦ.exists_units_eq_smul, ?_⟩
  rintro ⟨u, hu⟩
  obtain rfl : Ψ = _ := funext hu
  exact hΦ.units_smul u

open MonoidalCategory in
/-- **Two lifts to the structure sheaf are proportional.** Two lifts of a morphism to the
structure sheaf of the source differ by multiplication with a unit global function of the
source. -/
theorem exists_units_eq_mul {Φ Ψ : Γ(M, ⊤) → Γ(X', ⊤)}
    (hΦ : f.IsSectionLift M (𝟙_ X'.Modules) Φ) (hΨ : f.IsSectionLift M (𝟙_ X'.Modules) Ψ) :
    ∃ u : Γ(X', ⊤)ˣ, ∀ s, Ψ s = u * Φ s := by
  obtain ⟨u, hu⟩ := hΦ.exists_units_eq_smul hΨ
  -- the action of functions on the structure sheaf is multiplication
  exact ⟨u, fun s ↦ (hu s).trans (Scheme.Modules.unit_smul_eq_mul _ _ _ _)⟩

/-- A lift `Φ` of a morphism `f` between invertible sheaves pulls nonvanishing loci back: the locus
where `Φ s` does not vanish is the preimage under `f` of the locus where `s` does not vanish. -/
theorem nonvanishingLocus_apply [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M]
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X' M']
    (hΦ : f.IsSectionLift M M' Φ) (s : Γ(M, ⊤)) :
    M'.nonvanishingLocus (Φ s) = f ⁻¹ᵁ M.nonvanishingLocus s := by
  obtain ⟨e, he⟩ := isSectionLift_iff.1 hΦ
  rw [he, Scheme.Modules.nonvanishingLocus_hom_app,
    Scheme.Hom.nonvanishingLocus_pullbackSectionsLE, top_inf_eq]

/-- **Lifts are determined by sections without common zero.** Two lifts of the same morphism to an
invertible sheaf that agree on a family of sections whose images have no common zero are equal:
they differ by a unit global function, which fixes these images. -/
theorem eq_of_apply_eq [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X' M']
    {Ψ : Γ(M, ⊤) → Γ(M', ⊤)} (hΦ : f.IsSectionLift M M' Φ) (hΨ : f.IsSectionLift M M' Ψ)
    {ι : Type*} {s : ι → Γ(M, ⊤)} (hs : ⨆ i, M'.nonvanishingLocus (Φ (s i)) = ⊤)
    (h : ∀ i, Ψ (s i) = Φ (s i)) : Ψ = Φ := by
  obtain ⟨u, hu⟩ := hΦ.exists_units_eq_smul hΨ
  have h1 : M'.globalSectionsSmul u = 𝟙 M' :=
    TauCeti.AlgebraicGeometry.hom_ext_of_iSup_nonvanishingLocus_eq_top hs _ _ fun i ↦ by
      rw [Scheme.Modules.globalSectionsSmul_app_top_apply, ← hu, h]
      simp
  funext t
  rw [hu, ← Scheme.Modules.globalSectionsSmul_app_top_apply, h1]
  simp

section Proportional

open Scheme.Modules

variable {R : Type u} [CommRing R] [X'.Over (Spec (.of R))]

/-- Two lifts of a morphism to an invertible sheaf on a scheme `X'` over `Spec R` are proportional
by an element of `R`, when every global function on `X'` comes from `R`. -/
theorem exists_eq_base_smul [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X' M']
    {Ψ : Γ(M, ⊤) → Γ(M', ⊤)} (hR : Function.Surjective (baseRingToGlobalSections R X'))
    (hΦ : f.IsSectionLift M M' Φ) (hΨ : f.IsSectionLift M M' Ψ) :
    ∃ c : R, ∀ s, Ψ s = c • Φ s := by
  obtain ⟨u, hu⟩ := hΦ.exists_units_eq_smul hΨ
  obtain ⟨c, hc⟩ := hR u
  exact ⟨c, fun s ↦ by rw [hu, base_smul_globalSections, hc]⟩

/-- **Lifts of compatible endomorphisms are compatible up to a scalar.** Let `Φ` be a lift of
`f : X' ⟶ X` to an invertible sheaf on a scheme `X'` over `Spec R` all of whose global functions
come from `R`. If `a' ≫ f = f ≫ a` for endomorphisms `a` of `X` and `a'` of `X'`, then lifts `Ψ` of
`a` and `Ψ'` of `a'` satisfy `Ψ' (Φ s) = c • Φ (Ψ s)` for one `c : R` and all sections `s`. -/
theorem exists_apply_eq_base_smul_of_comp_eq
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X' M']
    (hR : Function.Surjective (baseRingToGlobalSections R X')) (hΦ : f.IsSectionLift M M' Φ)
    {a : X ⟶ X} {a' : X' ⟶ X'} (ha : a' ≫ f = f ≫ a) {Ψ : Γ(M, ⊤) → Γ(M, ⊤)}
    {Ψ' : Γ(M', ⊤) → Γ(M', ⊤)} (hΨ : a.IsSectionLift M M Ψ) (hΨ' : a'.IsSectionLift M' M' Ψ') :
    ∃ c : R, ∀ s, Ψ' (Φ s) = c • Φ (Ψ s) := by
  have h := hΦ.comp hΨ'
  rw [ha] at h
  exact (hΨ.comp hΦ).exists_eq_base_smul hR h

end Proportional

section Semilinear

open Scheme.Modules

variable {R K : Type u} [CommRing R] [CommRing K] [X.Over (Spec (.of R))]
  [X'.Over (Spec (.of K))]

/-- A lift of a morphism `f : X' ⟶ X` over a ring homomorphism `φ : R → K` is semilinear over
`φ`. -/
theorem map_base_smul_of_comp_eq {φ : R →+* K} (hΦ : f.IsSectionLift M M' Φ)
    (hf : f ≫ X ↘ Spec (.of R) = X' ↘ Spec (.of K) ≫ Spec.map (CommRingCat.ofHom φ))
    (r : R) (s : Γ(M, ⊤)) : Φ (r • s) = φ r • Φ s := by
  -- `f` carries the function given by `r : R` to the function given by `φ r`
  have hr : f.appTop (baseRingToGlobalSections R X r) = baseRingToGlobalSections K X' (φ r) := by
    rw [baseRingToGlobalSections_apply, baseRingToGlobalSections_apply,
      ← CommRingCat.comp_apply, ← comp_appTop, hf, comp_appTop, CommRingCat.comp_apply,
      ← CommRingCat.comp_apply (ΓSpecIso _).inv, ← Scheme.ΓSpecIso_inv_naturality,
      CommRingCat.comp_apply, CommRingCat.ofHom_apply]
  rw [base_smul_globalSections, hΦ.map_smul, hr, base_smul_globalSections]

end Semilinear

section Base

open Scheme.Modules

variable {R : Type u} [CommRing R] [X.Over (Spec (.of R))] [X'.Over (Spec (.of R))]
  [f.IsOver (Spec (.of R))]

/-- A lift of a morphism over `Spec R` is linear over `R`. -/
theorem map_base_smul (hΦ : f.IsSectionLift M M' Φ) (r : R) (s : Γ(M, ⊤)) :
    Φ (r • s) = r • Φ s :=
  hΦ.map_base_smul_of_comp_eq (φ := RingHom.id R)
    (by rw [CommRingCat.ofHom_id, Spec.map_id, Category.comp_id, HomIsOver.comp_over]) r s

variable (R) in
/-- A lift of a morphism over `Spec R`, as an `R`-linear map of global sections. -/
def linearMap (hΦ : f.IsSectionLift M M' Φ) : Γ(M, ⊤) →ₗ[R] Γ(M', ⊤) where
  toFun := Φ
  map_add' := hΦ.map_add
  map_smul' := hΦ.map_base_smul

/-- The linear map of a lift is the lift. -/
@[simp]
theorem coe_linearMap (hΦ : f.IsSectionLift M M' Φ) : ⇑(hΦ.linearMap R) = Φ :=
  (rfl)

/-- The linear map of a lift of `f` is semilinear over pull-back of global functions along `f`. -/
theorem linearMap_smul (hΦ : f.IsSectionLift M M' Φ) (r : Γ(X, ⊤)) (s : Γ(M, ⊤)) :
    hΦ.linearMap R (r • s) = f.appTop r • hΦ.linearMap R s := by
  rw [coe_linearMap, hΦ.map_smul]

end Base

end IsSectionLift

section LinearMapOfIso

variable (R : Type u) [CommRing R] [X.Over (Spec (.of R))] [X'.Over (Spec (.of R))]
  [X''.Over (Spec (.of R))]

/-- Pull-back of sections along the identity, followed by the canonical isomorphism
`(𝟙 X)^* M ≅ M`, is the identity. -/
theorem linearMap_isSectionLift_of_iso_pullbackId (M : X.Modules) :
    (isSectionLift_of_iso (𝟙 X) ((Scheme.Modules.pullbackId X).app M)).linearMap R =
      LinearMap.id := by
  ext s
  rw [IsSectionLift.coe_linearMap, pullbackSectionsLE_top, Iso.app_hom, LinearMap.id_apply,
    pullbackSections_id]

/-- **Pull-back of sections along isomorphisms is functorial.** For `e : g^* M ≅ M'` and
`e' : f^* M' ≅ M''`, pull-back along `f ≫ g`, with the composite isomorphism
`(f ≫ g)^* M ≅ f^* g^* M ≅ f^* M' ≅ M''`, is pull-back along `g` and then along `f`. -/
theorem linearMap_isSectionLift_of_iso_comp (f : X'' ⟶ X') (g : X' ⟶ X)
    [f.IsOver (Spec (.of R))] [g.IsOver (Spec (.of R))] {M : X.Modules} {M' : X'.Modules}
    {M'' : X''.Modules} (e : (Scheme.Modules.pullback g).obj M ≅ M')
    (e' : (Scheme.Modules.pullback f).obj M' ≅ M'') :
    ((f ≫ g).isSectionLift_of_iso (((Scheme.Modules.pullbackComp f g).app M).symm ≪≫
        (Scheme.Modules.pullback f).mapIso e ≪≫ e')).linearMap R =
      (f.isSectionLift_of_iso e').linearMap R ∘ₗ (g.isSectionLift_of_iso e).linearMap R := by
  ext s
  simp only [LinearMap.comp_apply, IsSectionLift.coe_linearMap, Iso.trans_hom, Iso.symm_hom,
    Iso.app_inv, Functor.mapIso_hom, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  rw [pullbackSectionsLE_comp g _ ⊤ f ⊤ g.preimage_top.ge f.preimage_top.ge,
    pullbackSectionsLE_naturality]

end LinearMapOfIso

end AlgebraicGeometry.Scheme.Hom

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

variable {X X' : Scheme.{u}} {f : X' ⟶ X} {L : InvertibleSheaf X} {L' : InvertibleSheaf X'}

/-- If a lift of `f` from a line bundle `L` to a line bundle `L'` exists, the class of `L'` is the
pull-back along `f` of the class of `L`. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.IsSectionLift.mk_eq_pullback_mk
    {Φ : Γ(L.obj, ⊤) → Γ(L'.obj, ⊤)} (hΦ : f.IsSectionLift L.obj L'.obj Φ) :
    LineBundleClass.mk L' = LineBundleClass.pullback f (LineBundleClass.mk L) := by
  obtain ⟨e, -⟩ := hΦ
  rw [LineBundleClass.pullback_mk, LineBundleClass.mk_eq_mk_iff]
  exact ⟨e.symm⟩

/-- **Existence of lifts.** A lift of `f` from a line bundle `L` to a line bundle `L'` exists
exactly when the class of `L'` is the pull-back along `f` of the class of `L`. -/
theorem exists_isSectionLift_iff :
    (∃ Φ : Γ(L.obj, ⊤) → Γ(L'.obj, ⊤), f.IsSectionLift L.obj L'.obj Φ) ↔
      LineBundleClass.mk L' = LineBundleClass.pullback f (LineBundleClass.mk L) := by
  refine ⟨fun ⟨_, hΦ⟩ ↦ hΦ.mk_eq_pullback_mk, fun h ↦ ?_⟩
  rw [LineBundleClass.pullback_mk, LineBundleClass.mk_eq_mk_iff] at h
  obtain ⟨e⟩ := h
  exact ⟨_, f.isSectionLift_of_iso e.symm⟩

/-- **Existence of linear lifts.** For a morphism `f` over `Spec R`, an `R`-linear lift of `f` from
a line bundle `L` to a line bundle `L'` exists exactly when the class of `L'` is the pull-back
along `f` of the class of `L`. -/
theorem exists_linearMap_isSectionLift_iff {R : Type u} [CommRing R] [X.Over (Spec (.of R))]
    [X'.Over (Spec (.of R))] [f.IsOver (Spec (.of R))] :
    (∃ Φ : Γ(L.obj, ⊤) →ₗ[R] Γ(L'.obj, ⊤), f.IsSectionLift L.obj L'.obj Φ) ↔
      LineBundleClass.mk L' = LineBundleClass.pullback f (LineBundleClass.mk L) :=
  ⟨fun ⟨_, hΦ⟩ ↦ hΦ.mk_eq_pullback_mk,
    fun h ↦ (exists_isSectionLift_iff.mpr h).elim fun _ hΦ ↦ ⟨hΦ.linearMap R, hΦ⟩⟩

end TauCeti.AlgebraicGeometry
