/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.PullHom
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.DescentDatum
import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
import TauCeti.RingTheory.Flat.Equalizer

/-!
# Descent data on sheaves of modules over a descent datum

Let `p : S' ⟶ S` be a morphism of schemes and `D` a descent datum relative to `p` on a scheme
`π : X ⟶ S'`, in action form `D.act : S' ×_S X ⟶ X`, `(s, x) ↦ s · x`, with second projection
`pr₂ : S' ×_S X ⟶ X`. A descent datum on a sheaf of modules `M` on `X`, compatible with `D`
(`TauCeti.DescentDatum.ModuleDatum`), is an isomorphism `φ : D.act^* M ≅ pr₂^* M`, identifying
the fibre of `M` at `s · x` with its fibre at `x`, subject to

* the cocycle condition on `S' ×_S (S' ×_S X)`: at `(s₁, (s₂, x))`, the composite
  `M(s₁ · (s₂ · x)) ≅ M(s₂ · x) ≅ M(x)` is the identification `M(s₁ · x) ≅ M(x)`, the two
  source points agreeing by the cocycle condition of `D`;
* the unit condition: along `x ↦ (π x, x)`, where both `D.act` and `pr₂` restrict to the
  identity of `X`, the isomorphism `φ` restricts to the identity of `M`.

As for linearisations (`TauCeti.SchemeAction.Linearization`), the restrictions of `φ` are
Mathlib's `Pseudofunctor.LocallyDiscreteOpToCat.pullHom` for the pseudofunctor of sheaves of
modules, so both conditions are plain equations of morphisms of sheaves of modules. The structure
sheaf carries the trivial datum `D.act^* 𝒪_X ≅ 𝒪 ≅ pr₂^* 𝒪_X`
(`TauCeti.DescentDatum.ModuleDatum.trivial`).

A global section `s` of `M` is *invariant* under `φ` when `φ (D.act^* s) = pr₂^* s`
(`TauCeti.DescentDatum.ModuleDatum.invariants`). The main result is that invariant sections
exist in abundance when the bases are affine:
if `S` and `S'` are affine, `p` is flat, `X` is quasi-compact and quasi-separated and `M` is
quasi-coherent, then the invariant global sections span `Γ(X, M)` over `Γ(X, 𝒪_X)`
(`TauCeti.DescentDatum.ModuleDatum.span_invariants_eq_top`). This is the input that produces,
from a compatibly descended line bundle, the invariant sections along which a polarised scheme
descends (SGA 1, Exposé VIII, §7).

The proof is faithfully flat descent for the module `Γ(X, M)` over `Γ(S', 𝒪)`. Write
`α s = φ (D.act^* s)` and `β s = pr₂^* s`, two maps `Γ(X, M) ⟶ Γ(S' ×_S X, pr₂^* M)` whose
equalizer is the module of invariant sections. Since `S' ×_S X ⟶ X` and
`S' ×_S (S' ×_S X) ⟶ S' ×_S X` are base changes of `p`, flat base change of sections
(`AlgebraicGeometry.Scheme.Hom.isBaseChange_pullbackSectionsLEBaseLinear_of_isQuasiSeparated`)
identifies the base changes of `α` and `β` along `Γ(S, 𝒪) ⟶ Γ(S', 𝒪)` with maps defined by
pulling back along `(s₁, (s₂, x)) ↦ (s₁, s₂ · x)` and `(s₁, (s₂, x)) ↦ (s₁, x)`. Equalizers commute
with flat base change (`IsBaseChange.eqLocus_eq_span_image_of_flat`), and the cocycle condition
says that `α t` is equalised by these maps for every global section `t`. So `α t` is a
`Γ(S', 𝒪)`-linear combination of pullbacks `pr₂^* m` of invariant sections `m`. Restricting along
`x ↦ (π x, x)` and using the unit condition writes `t` as a combination of the `m`.

## Main declarations

* `TauCeti.DescentDatum.ModuleDatum D M`: a descent datum on the sheaf of modules `M`, compatible
  with the descent datum `D` on `X`.
* `TauCeti.DescentDatum.ModuleDatum.trivial`: the trivial descent datum on the structure sheaf.
* `TauCeti.DescentDatum.ModuleDatum.invariants`: its invariant global sections.
* `TauCeti.DescentDatum.ModuleDatum.span_invariants_eq_top`: over affine bases with `p` flat,
  the invariant global sections of a quasi-coherent sheaf on a quasi-compact quasi-separated `X`
  span its global sections.

## References

* A. Grothendieck, *Revêtements étales et groupe fondamental* (SGA 1), Exposé VIII, §1 and §7.
* The Stacks Project, Chapter *Descent*, Sections *Descent of quasi-coherent sheaves* and
  *Descent data for schemes over schemes*.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite
  Pseudofunctor.LocallyDiscreteOpToCat TauCeti.AlgebraicGeometry.Descent

universe u

namespace TauCeti.DescentDatum

variable {S S' : Scheme.{u}} {p : S' ⟶ S} {X : Over S'}

/-- The first projection `S' ×_S X ⟶ S'`, `(s, x) ↦ s`. -/
local notation "pr₁" => pullback.fst p (X.hom ≫ p)
/-- The second projection `S' ×_S X ⟶ X`, `(s, x) ↦ x`. -/
local notation "pr₂" => pullback.snd p (X.hom ≫ p)
/-- The first projection `S' ×_S (S' ×_S X) ⟶ S'`, `(s₁, (s₂, x)) ↦ s₁`. -/
local notation "q₁" => pullback.fst p (pullback.fst p (X.hom ≫ p) ≫ p)
/-- The second projection `S' ×_S (S' ×_S X) ⟶ S' ×_S X`, `(s₁, (s₂, x)) ↦ (s₂, x)`. -/
local notation "q₂" => pullback.snd p (pullback.fst p (X.hom ≫ p) ≫ p)
/-- On `S' ×_S (S' ×_S X)`, the points `s₁` and `s₂ · x` lie over the same point of `S`. -/
theorem fst_comp_eq_snd_act_comp (D : DescentDatum p X) : q₁ ≫ p = (q₂ ≫ D.act) ≫ X.hom ≫ p := by
  rw [Category.assoc, D.act_hom_assoc]
  exact pullback.condition

variable (p X) in
/-- On `S' ×_S (S' ×_S X)`, the points `s₁` and `x` lie over the same point of `S`. -/
theorem fst_comp_eq_snd_snd_comp : q₁ ≫ p = (q₂ ≫ pr₂) ≫ X.hom ≫ p := by
  rw [Category.assoc, ← pullback.condition (f := p) (g := X.hom ≫ p)]
  exact pullback.condition

/-- The face map `S' ×_S (S' ×_S X) ⟶ S' ×_S X`, `(s₁, (s₂, x)) ↦ (s₁, s₂ · x)`. -/
local notation "μ[" D "]" => pullback.lift q₁ (q₂ ≫ DescentDatum.act D)
  (DescentDatum.fst_comp_eq_snd_act_comp D)
/-- The face map `S' ×_S (S' ×_S X) ⟶ S' ×_S X`, `(s₁, (s₂, x)) ↦ (s₁, x)`. -/
local notation "ρ" => pullback.lift q₁ (q₂ ≫ pr₂) (DescentDatum.fst_comp_eq_snd_snd_comp p X)
/-- The section `X ⟶ S' ×_S X`, `x ↦ (π x, x)`. -/
local notation "ε" => pullback.lift X.hom (𝟙 X.left) (Eq.symm (Category.id_comp (X.hom ≫ p)))

/-- A descent datum on a sheaf of modules `M` on `X`, compatible with a descent datum `D` on `X`
relative to `p : S' ⟶ S`: an isomorphism `φ : D.act^* M ≅ pr₂^* M` of sheaves of modules on
`S' ×_S X`, identifying the fibre of `M` at `s · x` with its fibre at `x`, satisfying the cocycle
condition on `S' ×_S (S' ×_S X)` and the unit condition along the section `x ↦ (π x, x)` of
`pr₂`.

The restrictions of `φ` are `Pseudofunctor.LocallyDiscreteOpToCat.pullHom` for the pseudofunctor
of sheaves of modules: the restriction of `φ` along `d : T ⟶ S' ×_S X` is a morphism
`(d ≫ D.act)^* M ⟶ (d ≫ pr₂)^* M`. The cocycle condition says that at `(s₁, (s₂, x))` the
restriction along `(s₁, (s₂, x)) ↦ (s₁, s₂ · x)` followed by the restriction along
`(s₁, (s₂, x)) ↦ (s₂, x)` is the restriction along `(s₁, (s₂, x)) ↦ (s₁, x)`. -/
structure ModuleDatum (D : DescentDatum p X) (M : X.left.Modules) where
  /-- The isomorphism `D.act^* M ≅ pr₂^* M` on `S' ×_S X`. -/
  iso : (Scheme.Modules.pullback D.act).obj M ≅ (Scheme.Modules.pullback pr₂).obj M
  /-- The cocycle condition on `S' ×_S (S' ×_S X)`. -/
  cocycle :
    pullHom (F := modulesPseudofunctor) (X₁ := X.left) (X₂ := X.left) iso.hom μ[D]
        (μ[D] ≫ D.act) (μ[D] ≫ pr₂) rfl rfl ≫
      pullHom (F := modulesPseudofunctor) (X₁ := X.left) (X₂ := X.left) iso.hom q₂
        (μ[D] ≫ pr₂) (q₂ ≫ pr₂) (pullback.lift_snd _ _ _).symm rfl =
    pullHom (F := modulesPseudofunctor) (X₁ := X.left) (X₂ := X.left) iso.hom ρ
      (μ[D] ≫ D.act) (q₂ ≫ pr₂) D.act_assoc.symm (pullback.lift_snd _ _ _)
  /-- The unit condition along `x ↦ (π x, x)`. -/
  unit :
    pullHom (F := modulesPseudofunctor) (X₁ := X.left) (X₂ := X.left) iso.hom ε (𝟙 X.left)
      (𝟙 X.left) D.lift_act (pullback.lift_snd _ _ _) = 𝟙 _

section RestrictSection

variable {Y Z T : Scheme.{u}}

/-- The restriction `pullHom φ g` of `φ : f₁^* M ⟶ f₂^* M` along `g`, as a morphism of sheaves of
modules `gf₁^* M ⟶ gf₂^* M` on `T`. -/
private def pullHomModules {f₁ f₂ : Y ⟶ Z} {M : Z.Modules}
    (φ : (Scheme.Modules.pullback f₁).obj M ⟶ (Scheme.Modules.pullback f₂).obj M) (g : T ⟶ Y)
    (gf₁ gf₂ : T ⟶ Z) (h₁ : g ≫ f₁ = gf₁) (h₂ : g ≫ f₂ = gf₂) :
    (Scheme.Modules.pullback gf₁).obj M ⟶ (Scheme.Modules.pullback gf₂).obj M :=
  pullHom (F := modulesPseudofunctor) (X₁ := Z) (X₂ := Z) φ g gf₁ gf₂ h₁ h₂

/-- The pullback along `g : T ⟶ Y` of a global section of `f^* M`, read as a global section of
`gf^* M` through `g^* f^* M ≅ (g ≫ f)^* M = gf^* M`. -/
private def restrictSection (f : Y ⟶ Z) (M : Z.Modules) (g : T ⟶ Y) (gf : T ⟶ Z)
    (h : g ≫ f = gf) :
    Γ((Scheme.Modules.pullback f).obj M, ⊤) →ₛₗ[(g.appLE ⊤ ⊤ g.preimage_top.ge).hom]
      Γ((Scheme.Modules.pullback gf).obj M, ⊤) :=
  (((Scheme.Modules.pullbackComp g f).hom.app M ≫
    (Scheme.Modules.pullbackCongr h).hom.app M).appₗ ⊤).comp
      (g.pullbackSectionsLE _ ⊤ ⊤ g.preimage_top.ge)

/-- Restricting a pulled-back section gives the pulled-back section. -/
private theorem restrictSection_pullbackSectionsLE (f : Y ⟶ Z) (M : Z.Modules) (g : T ⟶ Y)
    (gf : T ⟶ Z) (h : g ≫ f = gf) (s : Γ(M, ⊤)) :
    restrictSection f M g gf h (f.pullbackSectionsLE M ⊤ ⊤ f.preimage_top.ge s) =
      gf.pullbackSectionsLE M ⊤ ⊤ gf.preimage_top.ge s := by
  subst h
  simp only [restrictSection, LinearMap.coe_comp, Function.comp_apply,
    Scheme.Modules.Hom.coe_appₗ, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    Scheme.Modules.pullbackCongr_refl, Iso.refl_hom, NatTrans.id_app,
    Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]
  exact Scheme.Hom.pullbackSectionsLE_comp_hom _ _ _ _ _ _ _ _

/-- Restricting the image of a section under `φ : f₁^* M ⟶ f₂^* M` is applying the restriction
`pullHom φ g` of `φ` to the restricted section. -/
private theorem restrictSection_app {f₁ f₂ : Y ⟶ Z} {M : Z.Modules}
    (φ : (Scheme.Modules.pullback f₁).obj M ⟶ (Scheme.Modules.pullback f₂).obj M) (g : T ⟶ Y)
    (gf₁ gf₂ : T ⟶ Z) (h₁ : g ≫ f₁ = gf₁) (h₂ : g ≫ f₂ = gf₂)
    (u : Γ((Scheme.Modules.pullback f₁).obj M, ⊤)) :
    restrictSection f₂ M g gf₂ h₂ (φ.app ⊤ u) =
      (pullHomModules φ g gf₁ gf₂ h₁ h₂).app ⊤ (restrictSection f₁ M g gf₁ h₁ u) := by
  subst h₁ h₂
  rw [pullHomModules, modulesPseudofunctor_pullHom]
  -- Composition in the categories of `modulesPseudofunctor` is, by definition, composition of
  -- morphisms of sheaves of modules on `T`; the ascription selects the latter.
  change _ = ((Scheme.Modules.pullbackComp g f₁).inv.app M ≫ (Scheme.Modules.pullback g).map φ ≫
      (Scheme.Modules.pullbackComp g f₂).hom.app M :
        (Scheme.Modules.pullback (g ≫ f₁)).obj M ⟶ (Scheme.Modules.pullback (g ≫ f₂)).obj M).app ⊤
      (restrictSection f₁ M g (g ≫ f₁) rfl u)
  simp only [restrictSection, LinearMap.coe_comp, Function.comp_apply,
    Scheme.Modules.Hom.coe_appₗ, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    Scheme.Modules.pullbackCongr_refl, Iso.refl_hom, NatTrans.id_app, Category.comp_id]
  rw [← Iso.app_hom (Scheme.Modules.pullbackComp g f₁) M,
    ← Iso.app_inv (Scheme.Modules.pullbackComp g f₁) M, Iso.modules_hom_inv_id_app_apply,
    Scheme.Hom.pullbackSectionsLE_naturality]

/-- If the restrictions of `φ` along `g` and then along `g'` compose to its restriction along
`g''`, then applying the first two in turn on global sections is applying the third. -/
private theorem app_pullHom_app_pullHom {f₁ f₂ : Y ⟶ Z} {M : Z.Modules}
    (φ : (Scheme.Modules.pullback f₁).obj M ⟶ (Scheme.Modules.pullback f₂).obj M)
    {g g' g'' : T ⟶ Y} {gf₁ gf gf₂ : T ⟶ Z} {h₁ : g ≫ f₁ = gf₁} {h₂ : g ≫ f₂ = gf}
    {h₃ : g' ≫ f₁ = gf} {h₄ : g' ≫ f₂ = gf₂} {h₅ : g'' ≫ f₁ = gf₁} {h₆ : g'' ≫ f₂ = gf₂}
    (hc : pullHom (F := modulesPseudofunctor) (X₁ := Z) (X₂ := Z) φ g gf₁ gf h₁ h₂ ≫
        pullHom (F := modulesPseudofunctor) (X₁ := Z) (X₂ := Z) φ g' gf gf₂ h₃ h₄ =
      pullHom (F := modulesPseudofunctor) (X₁ := Z) (X₂ := Z) φ g'' gf₁ gf₂ h₅ h₆)
    (x : Γ((Scheme.Modules.pullback gf₁).obj M, ⊤)) :
    (pullHomModules φ g' gf gf₂ h₃ h₄).app ⊤ ((pullHomModules φ g gf₁ gf h₁ h₂).app ⊤ x) =
      (pullHomModules φ g'' gf₁ gf₂ h₅ h₆).app ⊤ x := by
  rw [pullHomModules, pullHomModules, pullHomModules, ← hc]
  -- Composition in the categories of `modulesPseudofunctor` is, by definition, composition of
  -- morphisms of sheaves of modules on `T`.
  rfl

/-- If the restriction of `φ` along `g` is the identity, it acts as the identity on global
sections. -/
private theorem app_pullHom_of_eq_id {f₁ f₂ : Y ⟶ Z} {M : Z.Modules}
    (φ : (Scheme.Modules.pullback f₁).obj M ⟶ (Scheme.Modules.pullback f₂).obj M)
    {g : T ⟶ Y} {gf : T ⟶ Z} {h₁ : g ≫ f₁ = gf} {h₂ : g ≫ f₂ = gf}
    (hc : pullHom (F := modulesPseudofunctor) (X₁ := Z) (X₂ := Z) φ g gf gf h₁ h₂ = 𝟙 _)
    (x : Γ((Scheme.Modules.pullback gf).obj M, ⊤)) :
    (pullHomModules φ g gf gf h₁ h₂).app ⊤ x = x := by
  rw [pullHomModules, hc]
  -- The identity of `modulesPseudofunctor.obj T` is, by definition, that of sheaves of modules.
  rfl

/-- Undoing the composition comparison of a restriction along `g` gives the iterated pullback. -/
private theorem pullbackComp_inv_restrictSection (f : Y ⟶ Z) (M : Z.Modules) (g : T ⟶ Y)
    (u : Γ((Scheme.Modules.pullback f).obj M, ⊤)) :
    ((Scheme.Modules.pullbackComp g f).inv.app M).app ⊤ (restrictSection f M g (g ≫ f) rfl u) =
      g.pullbackSectionsLE _ ⊤ ⊤ g.preimage_top.ge u := by
  simp only [restrictSection, LinearMap.coe_comp, Function.comp_apply,
    Scheme.Modules.Hom.coe_appₗ, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    Scheme.Modules.pullbackCongr_refl, Iso.refl_hom, NatTrans.id_app,
    Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]
  rw [← Iso.app_hom, ← Iso.app_inv, Iso.modules_hom_inv_id_app_apply]

/-- Pulling functions back along `b` and then along `a` is pulling them back along `a ≫ b`. -/
private theorem appLE_top_appLE_top {a : T ⟶ Y} {b : Y ⟶ Z} {c : T ⟶ Z} (h : a ≫ b = c)
    (r : Γ(Z, ⊤)) :
    a.appLE ⊤ ⊤ a.preimage_top.ge (b.appLE ⊤ ⊤ b.preimage_top.ge r) =
      c.appLE ⊤ ⊤ c.preimage_top.ge r := by
  subst h
  rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]

end RestrictSection

namespace ModuleDatum

variable {D : DescentDatum p X} {M : X.left.Modules}

/-- A descent datum on a sheaf of modules is determined by its isomorphism. -/
@[ext]
theorem ext {φ ψ : D.ModuleDatum M} (h : φ.iso.hom = ψ.iso.hom) : φ = ψ := by
  obtain ⟨φ, _, _⟩ := φ
  obtain ⟨ψ, _, _⟩ := ψ
  obtain rfl : φ = ψ := Iso.ext h
  rfl

variable (D) in
/-- The trivial descent datum on the structure sheaf, `D.act^* 𝒪_X ≅ 𝒪 ≅ pr₂^* 𝒪_X`. -/
def trivial : D.ModuleDatum (𝟙_ X.left.Modules) where
  iso := Scheme.Modules.pullbackObjUnitIso D.act ≪≫ (Scheme.Modules.pullbackObjUnitIso pr₂).symm
  cocycle := Scheme.Modules.pullHom_pullbackObjUnitIso_comp_pullHom _ _ _ _ _ _ _ _ _ _ _ _ _ _
  unit := (Scheme.Modules.pullHom_pullbackObjUnitIso _ _ _ _ _ _ _).trans (Iso.hom_inv_id _)

variable (D) in
/-- The isomorphism of the trivial descent datum is `D.act^* 𝒪_X ≅ 𝒪 ≅ pr₂^* 𝒪_X`. -/
@[simp]
lemma trivial_iso :
    (trivial D).iso =
      Scheme.Modules.pullbackObjUnitIso D.act ≪≫ (Scheme.Modules.pullbackObjUnitIso pr₂).symm :=
  (rfl)

/-- The global sections of `M` invariant under a descent datum `φ` on `M`: those `s` with
`φ (D.act^* s) = pr₂^* s`, that is, whose value at `s · x` is identified by `φ` with their value at
`x`. -/
def invariants (φ : D.ModuleDatum M) : AddSubgroup Γ(M, ⊤) :=
  AddMonoidHom.eqLocus
    ((φ.iso.hom.app ⊤).hom.comp (D.act.pullbackSections M ⊤).toAddMonoidHom)
    (Scheme.Hom.pullbackSections pr₂ M ⊤).toAddMonoidHom

@[simp]
theorem mem_invariants_iff {φ : D.ModuleDatum M} {s : Γ(M, ⊤)} :
    s ∈ φ.invariants ↔
      φ.iso.hom.app ⊤ (D.act.pullbackSections M ⊤ s) = Scheme.Hom.pullbackSections pr₂ M ⊤ s :=
  Iff.rfl

end ModuleDatum

section Sections

variable {D : DescentDatum p X} {M : X.left.Modules} (φ : D.ModuleDatum M)

/-- The cocycle condition on sections: restricting `φ (D.act^* t)` along
`(s₁, (s₂, x)) ↦ (s₁, s₂ · x)` and then applying the restriction of `φ` along
`(s₁, (s₂, x)) ↦ (s₂, x)` is restricting `φ (D.act^* t)` along `(s₁, (s₂, x)) ↦ (s₁, x)`. -/
private theorem pullHom_restrictSection_app_pullbackSectionsLE (t : Γ(M, ⊤)) :
    (pullHomModules φ.iso.hom q₂ (μ[D] ≫ pr₂) (q₂ ≫ pr₂) (pullback.lift_snd _ _ _).symm rfl).app ⊤
      (restrictSection pr₂ M μ[D] (μ[D] ≫ pr₂) rfl
        (φ.iso.hom.app ⊤ (D.act.pullbackSectionsLE M ⊤ ⊤ D.act.preimage_top.ge t))) =
    restrictSection pr₂ M ρ (q₂ ≫ pr₂) (pullback.lift_snd _ _ _)
      (φ.iso.hom.app ⊤ (D.act.pullbackSectionsLE M ⊤ ⊤ D.act.preimage_top.ge t)) := by
  rw [restrictSection_app φ.iso.hom μ[D] (μ[D] ≫ D.act) (μ[D] ≫ pr₂) rfl rfl,
    restrictSection_app φ.iso.hom ρ (μ[D] ≫ D.act) (q₂ ≫ pr₂) D.act_assoc.symm
      (pullback.lift_snd _ _ _),
    restrictSection_pullbackSectionsLE, restrictSection_pullbackSectionsLE]
  rw [app_pullHom_app_pullHom φ.iso.hom φ.cocycle]

/-- Restricting `pr₂^* s` along `(s₁, (s₂, x)) ↦ (s₁, s₂ · x)` and applying the restriction of `φ`
along `(s₁, (s₂, x)) ↦ (s₂, x)` is restricting `φ (D.act^* s)` along `(s₁, (s₂, x)) ↦ (s₂, x)`. -/
private theorem pullHom_restrictSection_pullbackSectionsLE (s : Γ(M, ⊤)) :
    (pullHomModules φ.iso.hom q₂ (μ[D] ≫ pr₂) (q₂ ≫ pr₂) (pullback.lift_snd _ _ _).symm rfl).app ⊤
      (restrictSection pr₂ M μ[D] (μ[D] ≫ pr₂) rfl
        (Scheme.Hom.pullbackSectionsLE pr₂ M ⊤ ⊤ (Scheme.Hom.preimage_top pr₂).ge s)) =
    restrictSection pr₂ M q₂ (q₂ ≫ pr₂) rfl
      (φ.iso.hom.app ⊤ (D.act.pullbackSectionsLE M ⊤ ⊤ D.act.preimage_top.ge s)) := by
  rw [restrictSection_app φ.iso.hom q₂ (μ[D] ≫ pr₂) (q₂ ≫ pr₂)
      (pullback.lift_snd _ _ _).symm rfl,
    restrictSection_pullbackSectionsLE, restrictSection_pullbackSectionsLE]

/-- The unit condition on sections: restricting `φ (D.act^* t)` along `x ↦ (π x, x)` gives back
`t`. -/
private theorem pullbackId_restrictSection_app_pullbackSectionsLE (t : Γ(M, ⊤)) :
    ((Scheme.Modules.pullbackId X.left).hom.app M).app ⊤
      (restrictSection pr₂ M ε (𝟙 X.left) (pullback.lift_snd _ _ _)
        (φ.iso.hom.app ⊤ (D.act.pullbackSectionsLE M ⊤ ⊤ D.act.preimage_top.ge t))) = t := by
  rw [restrictSection_app φ.iso.hom ε (𝟙 X.left) (𝟙 X.left) D.lift_act (pullback.lift_snd _ _ _),
    restrictSection_pullbackSectionsLE]
  rw [app_pullHom_of_eq_id φ.iso.hom φ.unit, Scheme.Hom.pullbackSectionsLE_top,
    Scheme.Hom.pullbackSections_id]

/-- If `φ (D.act^* t)` is a combination of pullbacks `pr₂^* m` of invariant sections `m`, then `t`
is a combination of the `m`: restrict along `x ↦ (π x, x)`. -/
private theorem mem_span_invariants_of_mem_span (t : Γ(M, ⊤))
    (h : φ.iso.hom.app ⊤ (D.act.pullbackSectionsLE M ⊤ ⊤ D.act.preimage_top.ge t) ∈
      Submodule.span Γ(pullback p (X.hom ≫ p), ⊤)
        (Scheme.Hom.pullbackSectionsLE pr₂ M ⊤ ⊤ (Scheme.Hom.preimage_top pr₂).ge ''
          φ.invariants)) :
    t ∈ Submodule.span Γ(X.left, ⊤) (φ.invariants : Set Γ(M, ⊤)) := by
  let e := (((Scheme.Modules.pullbackId X.left).hom.app M).appₗ ⊤).comp
    (restrictSection pr₂ M ε (𝟙 X.left) (pullback.lift_snd _ _ _))
  have he (v : Γ((Scheme.Modules.pullback pr₂).obj M, ⊤)) : e v =
      ((Scheme.Modules.pullbackId X.left).hom.app M).app ⊤
        (restrictSection pr₂ M ε (𝟙 X.left) (pullback.lift_snd _ _ _) v) := by
    simp only [e, LinearMap.coe_comp, Function.comp_apply, Scheme.Modules.Hom.coe_appₗ]
  rw [← pullbackId_restrictSection_app_pullbackSectionsLE φ t, ← he]
  refine Submodule.span_induction
    (p := fun v _ ↦ e v ∈ Submodule.span Γ(X.left, ⊤) (φ.invariants : Set Γ(M, ⊤)))
    ?_ (by simp) (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact add_mem hx hy) ?_ h
  · rintro _ ⟨m, hm, rfl⟩
    rw [he, restrictSection_pullbackSectionsLE, Scheme.Hom.pullbackSectionsLE_top,
      Scheme.Hom.pullbackSections_id]
    exact Submodule.subset_span hm
  · intro c v _ hv
    rw [map_smulₛₗ]
    exact Submodule.smul_mem _ _ hv

end Sections

section Span

variable [IsAffine S] [IsAffine S'] [Flat p] [CompactSpace X.left] [QuasiSeparatedSpace X.left]
  {D : DescentDatum p X} {M : X.left.Modules} [M.IsQuasicoherent]

/-- **Invariant sections span.** Let `p : S' ⟶ S` be a flat morphism of affine schemes, `D` a
descent datum relative to `p` on a quasi-compact quasi-separated scheme `X` over `S'`, and `φ` a
compatible descent datum on a quasi-coherent sheaf `M` on `X`. Then the global sections of `M`
invariant under `φ` span `Γ(X, M)` over `Γ(X, 𝒪_X)`. -/
theorem ModuleDatum.span_invariants_eq_top (φ : D.ModuleDatum M) :
    Submodule.span Γ(X.left, ⊤) (φ.invariants : Set Γ(M, ⊤)) = ⊤ := by
  -- `S' ×_S X ⟶ X` and `S' ×_S (S' ×_S X) ⟶ S' ×_S X` are base changes of `p`.
  have H₁ : IsPullback pr₂ pr₁ (X.hom ≫ p) p := (IsPullback.of_hasPullback p (X.hom ≫ p)).flip
  have H₂ : IsPullback q₂ q₁ (pr₁ ≫ p) p := (IsPullback.of_hasPullback p (pr₁ ≫ p)).flip
  have hS := isAffineOpen_top S
  have hS' := isAffineOpen_top S'
  -- The rings of functions and the modules of sections, as modules over `Γ(S)` and `Γ(S')`.
  let : Algebra Γ(S, ⊤) Γ(S', ⊤) := (p.appLE ⊤ ⊤ p.preimage_top.ge).hom.toAlgebra
  have : Module.Flat Γ(S, ⊤) Γ(S', ⊤) := p.flat_appLE hS hS' _
  let : Algebra Γ(S, ⊤) Γ(X.left, ⊤) :=
    ((X.hom ≫ p).appLE ⊤ ⊤ (X.hom ≫ p).preimage_top.ge).hom.toAlgebra
  let : Algebra Γ(S', ⊤) Γ(pullback p (X.hom ≫ p), ⊤) :=
    (Scheme.Hom.appLE pr₁ ⊤ ⊤ (Scheme.Hom.preimage_top pr₁).ge).hom.toAlgebra
  let : Algebra Γ(S, ⊤) Γ(pullback p (X.hom ≫ p), ⊤) :=
    ((pr₁ ≫ p).appLE ⊤ ⊤ (pr₁ ≫ p).preimage_top.ge).hom.toAlgebra
  let : Algebra Γ(S', ⊤) Γ(pullback p (pr₁ ≫ p), ⊤) :=
    (Scheme.Hom.appLE q₁ ⊤ ⊤ (Scheme.Hom.preimage_top q₁).ge).hom.toAlgebra
  let : Module Γ(S, ⊤) Γ(M, ⊤) := Module.compHom _ (algebraMap Γ(S, ⊤) Γ(X.left, ⊤))
  let : Module Γ(S', ⊤) Γ((Scheme.Modules.pullback pr₂).obj M, ⊤) :=
    Module.compHom _ (algebraMap Γ(S', ⊤) Γ(pullback p (X.hom ≫ p), ⊤))
  let : Module Γ(S, ⊤) Γ((Scheme.Modules.pullback pr₂).obj M, ⊤) :=
    Module.compHom _ (algebraMap Γ(S, ⊤) Γ(S', ⊤))
  let : Module Γ(S', ⊤)
      Γ((Scheme.Modules.pullback q₂).obj ((Scheme.Modules.pullback pr₂).obj M), ⊤) :=
    Module.compHom _ (algebraMap Γ(S', ⊤) Γ(pullback p (pr₁ ≫ p), ⊤))
  let : Module Γ(S, ⊤)
      Γ((Scheme.Modules.pullback q₂).obj ((Scheme.Modules.pullback pr₂).obj M), ⊤) :=
    Module.compHom _ (algebraMap Γ(S, ⊤) Γ(S', ⊤))
  have : IsScalarTower Γ(S, ⊤) Γ(X.left, ⊤) Γ(M, ⊤) := .of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower Γ(S', ⊤) Γ(pullback p (X.hom ≫ p), ⊤)
      Γ((Scheme.Modules.pullback pr₂).obj M, ⊤) := .of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower Γ(S, ⊤) Γ(S', ⊤) Γ((Scheme.Modules.pullback pr₂).obj M, ⊤) :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower Γ(S, ⊤) Γ(pullback p (X.hom ≫ p), ⊤)
      Γ((Scheme.Modules.pullback pr₂).obj M, ⊤) := .of_algebraMap_smul fun r x ↦ by
    rw [← IsScalarTower.algebraMap_smul Γ(S', ⊤) r x,
      ← IsScalarTower.algebraMap_smul Γ(pullback p (X.hom ≫ p), ⊤) (algebraMap _ Γ(S', ⊤) r) x]
    exact congrArg (· • x) (appLE_top_appLE_top rfl r).symm
  have : IsScalarTower Γ(S', ⊤) Γ(pullback p (pr₁ ≫ p), ⊤)
      Γ((Scheme.Modules.pullback q₂).obj ((Scheme.Modules.pullback pr₂).obj M), ⊤) :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower Γ(S, ⊤) Γ(S', ⊤)
      Γ((Scheme.Modules.pullback q₂).obj ((Scheme.Modules.pullback pr₂).obj M), ⊤) :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  -- Flat base change of global sections along the two squares.
  have hi := Scheme.Hom.isBaseChange_pullbackSectionsLEBaseLinear_of_isQuasiSeparated pr₂ M H₁
    hS hS' p.preimage_top.ge (X.hom ≫ p).preimage_top.ge (by simpa using isCompact_univ)
    (by simpa using isQuasiSeparated_univ) (UY := ⊤) (by simp)
  have := quasiSeparatedSpace_of_quasiSeparated pr₂
  have hj := Scheme.Hom.isBaseChange_pullbackSectionsLEBaseLinear_of_isQuasiSeparated q₂
    ((Scheme.Modules.pullback pr₂).obj M) H₂ hS hS' p.preimage_top.ge
    (pr₁ ≫ p).preimage_top.ge (by simpa using isCompact_univ)
    (by simpa using isQuasiSeparated_univ) (UY := ⊤) (by simp)
  obtain ⟨i, hi, hiv⟩ : ∃ i : Γ(M, ⊤) →ₗ[Γ(S, ⊤)] Γ((Scheme.Modules.pullback pr₂).obj M, ⊤),
      IsBaseChange Γ(S', ⊤) i ∧ ∀ s,
        i s = Scheme.Hom.pullbackSectionsLE pr₂ M ⊤ ⊤ (Scheme.Hom.preimage_top pr₂).ge s :=
    ⟨_, hi, Scheme.Hom.pullbackSectionsLEBaseLinear_apply _ _ _ _ _ _ _⟩
  obtain ⟨j, hj, hjv⟩ : ∃ j : Γ((Scheme.Modules.pullback pr₂).obj M, ⊤) →ₗ[Γ(S, ⊤)]
      Γ((Scheme.Modules.pullback q₂).obj ((Scheme.Modules.pullback pr₂).obj M), ⊤),
      IsBaseChange Γ(S', ⊤) j ∧ ∀ u,
        j u = Scheme.Hom.pullbackSectionsLE q₂ _ ⊤ ⊤ (Scheme.Hom.preimage_top q₂).ge u :=
    ⟨_, hj, Scheme.Hom.pullbackSectionsLEBaseLinear_apply _ _ _ _ _ _ _⟩
  -- The invariant sections are the equalizer of `α = φ ∘ D.act^*` and `i = pr₂^*`.
  let α : Γ(M, ⊤) →ₗ[Γ(S, ⊤)] Γ((Scheme.Modules.pullback pr₂).obj M, ⊤) :=
    { toFun t := φ.iso.hom.app ⊤ (D.act.pullbackSectionsLE M ⊤ ⊤ D.act.preimage_top.ge t)
      map_add' _ _ := by simp only [map_add]
      map_smul' r t := by
        rw [← IsScalarTower.algebraMap_smul Γ(X.left, ⊤) r t, map_smulₛₗ,
          Scheme.Modules.Hom.app_smul, RingHom.id_apply,
          ← IsScalarTower.algebraMap_smul Γ(pullback p (X.hom ≫ p), ⊤) r]
        exact congrArg (· • _) (appLE_top_appLE_top (D.act_hom_assoc p) r) }
  -- Their base changes along `Γ(S) ⟶ Γ(S')`, read on `S' ×_S (S' ×_S X)`.
  let Φ₁ := (((Scheme.Modules.pullbackComp q₂ pr₂).inv.app M).appₗ ⊤).comp
    (((pullHomModules φ.iso.hom q₂ (μ[D] ≫ pr₂) (q₂ ≫ pr₂)
      (pullback.lift_snd _ _ _).symm rfl).appₗ ⊤).comp
      (restrictSection pr₂ M μ[D] (μ[D] ≫ pr₂) rfl))
  let ψ₁ : Γ((Scheme.Modules.pullback pr₂).obj M, ⊤) →ₗ[Γ(S', ⊤)]
      Γ((Scheme.Modules.pullback q₂).obj ((Scheme.Modules.pullback pr₂).obj M), ⊤) :=
    { toFun := Φ₁
      map_add' := Φ₁.map_add
      map_smul' c u := by
        rw [← IsScalarTower.algebraMap_smul Γ(pullback p (X.hom ≫ p), ⊤) c u, map_smulₛₗ,
          RingHom.id_apply, ← IsScalarTower.algebraMap_smul Γ(pullback p (pr₁ ≫ p), ⊤) c]
        exact congrArg (· • _) (appLE_top_appLE_top (pullback.lift_fst _ _ _) c) }
  let Φ₂ := (((Scheme.Modules.pullbackComp q₂ pr₂).inv.app M).appₗ ⊤).comp
    (restrictSection pr₂ M ρ (q₂ ≫ pr₂) (pullback.lift_snd _ _ _))
  let ψ₂ : Γ((Scheme.Modules.pullback pr₂).obj M, ⊤) →ₗ[Γ(S', ⊤)]
      Γ((Scheme.Modules.pullback q₂).obj ((Scheme.Modules.pullback pr₂).obj M), ⊤) :=
    { toFun := Φ₂
      map_add' := Φ₂.map_add
      map_smul' c u := by
        rw [← IsScalarTower.algebraMap_smul Γ(pullback p (X.hom ≫ p), ⊤) c u, map_smulₛₗ,
          RingHom.id_apply, ← IsScalarTower.algebraMap_smul Γ(pullback p (pr₁ ≫ p), ⊤) c]
        exact congrArg (· • _) (appLE_top_appLE_top (pullback.lift_fst _ _ _) c) }
  -- `ψ₁` and `ψ₂` restrict along `i` to `j ∘ α` and `j ∘ i`, and the cocycle condition says that
  -- they agree on the image of `α`.
  have hf (s : Γ(M, ⊤)) : ψ₁ (i s) = j (α s) := by
    rw [hiv, hjv, ← pullbackComp_inv_restrictSection]
    simp only [ψ₁, Φ₁, α, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.coe_comp,
      Function.comp_apply, Scheme.Modules.Hom.coe_appₗ]
    rw [← pullHom_restrictSection_pullbackSectionsLE φ s]
  have hg (s : Γ(M, ⊤)) : ψ₂ (i s) = j (i s) := by
    rw [hiv, hjv, ← pullbackComp_inv_restrictSection]
    simp only [ψ₂, Φ₂, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.coe_comp,
      Function.comp_apply, Scheme.Modules.Hom.coe_appₗ]
    rw [restrictSection_pullbackSectionsLE, restrictSection_pullbackSectionsLE]
  have hspan (t : Γ(M, ⊤)) : α t ∈ Submodule.span Γ(S', ⊤) (i '' LinearMap.eqLocus α i) := by
    rw [← hi.eqLocus_eq_span_image_of_flat hj hf hg, LinearMap.mem_eqLocus]
    simp only [ψ₁, Φ₁, ψ₂, Φ₂, α, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.coe_comp,
      Function.comp_apply, Scheme.Modules.Hom.coe_appₗ]
    rw [pullHom_restrictSection_app_pullbackSectionsLE φ t]
  -- So `α t` is a combination of pullbacks of invariant sections, and so `t` is a combination of
  -- invariant sections.
  refine eq_top_iff.mpr fun t _ ↦ mem_span_invariants_of_mem_span φ t ?_
  refine Submodule.span_le_restrictScalars Γ(S', ⊤) Γ(pullback p (X.hom ≫ p), ⊤) _
    (Submodule.span_mono ?_ (hspan t))
  rintro _ ⟨m, hm, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_eqLocus, hiv] at hm
  refine ⟨m, ?_, (hiv m).symm⟩
  simpa only [SetLike.mem_coe, ModuleDatum.mem_invariants_iff, α, LinearMap.coe_mk,
    AddHom.coe_mk, Scheme.Hom.pullbackSectionsLE_top] using hm

end Span

end TauCeti.DescentDatum
