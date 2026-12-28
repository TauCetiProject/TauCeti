/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Descent.ModuleDatum
public import TauCeti.CategoryTheory.EffectiveEpi.Refinement
public import TauCeti.CategoryTheory.Sites.Descent.PullHomMapObj

/-!
# Pulling back descent data on sheaves of modules

Let `D` be a descent datum relative to `p : S' ⟶ S` on a scheme `X ⟶ S'`, and
`φ : D.act^* M ≅ pr₂^* M` a descent datum on a sheaf of modules `M` on `X`, compatible with `D`
(`TauCeti.DescentDatum.ModuleDatum`). This file pulls `φ` back along a morphism of descent data:
a commutative square `σ ≫ p = p₁ ≫ τ` from another cover `p₁ : S'₁ ⟶ S₁`, a descent datum `D₁`
relative to `p₁` on `X₁ ⟶ S'₁`, and a morphism `g : X₁ ⟶ X` over `σ` intertwining the two actions.
The map `c : S'₁ ×_{S₁} X₁ ⟶ S' ×_S X`, `(s, x) ↦ (σ s, g x)`, of action spaces satisfies
`c ≫ D.act = D₁.act ≫ g` and commutes with the second projections to `X₁` and `X`. So restricting
`φ` along `c` gives an isomorphism `(D₁.act ≫ g)^* M ≅ (pr₂ ≫ g)^* M`, that is,
`D₁.act^* (g^* M) ≅ pr₂^* (g^* M)` (`TauCeti.DescentDatum.ModuleDatum.comap`). Its cocycle and
unit conditions are those of `φ`, restricted along the induced map of twice-iterated action spaces
and along `g` respectively.

The two instances used to reduce effective descent to affine covers are the refinement of `D`
along `q : T ⟶ S'` (`TauCeti.DescentDatum.ModuleDatum.refine`, along `X ×_{S'} T ⟶ X`) and the
base change of `D` along `q : T ⟶ S` (`TauCeti.DescentDatum.ModuleDatum.pullbackAlong`, along
`X ×_{S'} (T ×_S S') ⟶ X`). With them, a compatibly descended invertible sheaf on `X` stays a
compatibly descended invertible sheaf after replacing `S` by an affine open and `S'` by an affine
scheme covering it, which is how polarised descent over an arbitrary base reduces to affine bases
(`TauCeti.DescentDatum.exists_baseChange_hom_isIso_of_invertibleSheaf_of_isRelativelyAmple`).

## Main declarations

* `TauCeti.DescentDatum.ModuleDatum.comap`: the pullback of a compatible descent datum on a sheaf of
  modules along a morphism of descent data.
* `TauCeti.DescentDatum.ModuleDatum.refine` and `TauCeti.DescentDatum.ModuleDatum.pullbackAlong`:
  its instances for the refinement and the base change of a descent datum.
* `TauCeti.DescentDatum.ModuleDatum.comapHom`: its instance for a morphism of descent data
  relative to the same cover.

## References

* A. Grothendieck, *Revêtements étales et groupe fondamental* (SGA 1), Exposé VIII, §1.
* The Stacks Project, Chapter *Descent*, Section *Descent of quasi-coherent sheaves*.
-/

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite
  Pseudofunctor.LocallyDiscreteOpToCat TauCeti.AlgebraicGeometry.Descent

universe u

namespace TauCeti.DescentDatum.ModuleDatum

variable {S S' S₁ S'₁ : Scheme.{u}} {p : S' ⟶ S} {p₁ : S'₁ ⟶ S₁} {X : Over S'} {X₁ : Over S'₁}
  {D : DescentDatum p X} {D₁ : DescentDatum p₁ X₁} {M : X.left.Modules}

/-- The first projection `S' ×_S X ⟶ S'`. -/
local notation "pr₁" => pullback.fst p (X.hom ≫ p)
/-- The second projection `S' ×_S X ⟶ X`. -/
local notation "pr₂" => pullback.snd p (X.hom ≫ p)
/-- The first projection `S' ×_S (S' ×_S X) ⟶ S'`. -/
local notation "q₁" => pullback.fst p (pullback.fst p (X.hom ≫ p) ≫ p)
/-- The second projection `S' ×_S (S' ×_S X) ⟶ S' ×_S X`. -/
local notation "q₂" => pullback.snd p (pullback.fst p (X.hom ≫ p) ≫ p)
/-- The first projection `S'₁ ×_{S₁} X₁ ⟶ S'₁`. -/
local notation "pr₁'" => pullback.fst p₁ (X₁.hom ≫ p₁)
/-- The second projection `S'₁ ×_{S₁} X₁ ⟶ X₁`. -/
local notation "pr₂'" => pullback.snd p₁ (X₁.hom ≫ p₁)
/-- The first projection `S'₁ ×_{S₁} (S'₁ ×_{S₁} X₁) ⟶ S'₁`. -/
local notation "q₁'" => pullback.fst p₁ (pullback.fst p₁ (X₁.hom ≫ p₁) ≫ p₁)
/-- The second projection `S'₁ ×_{S₁} (S'₁ ×_{S₁} X₁) ⟶ S'₁ ×_{S₁} X₁`. -/
local notation "q₂'" => pullback.snd p₁ (pullback.fst p₁ (X₁.hom ≫ p₁) ≫ p₁)
/-- The face map `(s₁, (s₂, x)) ↦ (s₁, s₂ · x)` for `D`. -/
local notation "μ" => pullback.lift q₁ (q₂ ≫ DescentDatum.act D)
  (DescentDatum.fst_comp_eq_snd_act_comp D)
/-- The face map `(s₁, (s₂, x)) ↦ (s₁, x)` for `D`. -/
local notation "ρ" => pullback.lift q₁ (q₂ ≫ pr₂) (DescentDatum.fst_comp_eq_snd_snd_comp p X)
/-- The section `x ↦ (π x, x)` for `D`. -/
local notation "ε" => pullback.lift X.hom (𝟙 X.left) (Eq.symm (Category.id_comp (X.hom ≫ p)))
/-- The face map `(s₁, (s₂, x)) ↦ (s₁, s₂ · x)` for `D₁`. -/
local notation "μ'" => pullback.lift q₁' (q₂' ≫ DescentDatum.act D₁)
  (DescentDatum.fst_comp_eq_snd_act_comp D₁)
/-- The face map `(s₁, (s₂, x)) ↦ (s₁, x)` for `D₁`. -/
local notation "ρ'" => pullback.lift q₁' (q₂' ≫ pr₂') (DescentDatum.fst_comp_eq_snd_snd_comp p₁ X₁)
/-- The section `x ↦ (π x, x)` for `D₁`. -/
local notation "ε'" => pullback.lift X₁.hom (𝟙 X₁.left)
  (Eq.symm (Category.id_comp (X₁.hom ≫ p₁)))

section Comparison

variable (σ : S'₁ ⟶ S') (τ : S₁ ⟶ S) (hστ : σ ≫ p = p₁ ≫ τ) (g : X₁.left ⟶ X.left)
  (hg : g ≫ X.hom = X₁.hom ≫ σ) (c : pullback p₁ (X₁.hom ≫ p₁) ⟶ pullback p (X.hom ≫ p))
  (hc₁ : c ≫ pullback.fst p (X.hom ≫ p) = pullback.fst p₁ (X₁.hom ≫ p₁) ≫ σ)
  (hc₂ : c ≫ pullback.snd p (X.hom ≫ p) = pullback.snd p₁ (X₁.hom ≫ p₁) ≫ g)

/-- The comparison of twice-iterated action spaces, `(s₁, (s₂, x₁)) ↦ (σ s₁, c (s₂, x₁))`. -/
private def comparison₂ : pullback p₁ (pr₁' ≫ p₁) ⟶ pullback p (pr₁ ≫ p) :=
  pullback.lift (q₁' ≫ σ) (q₂' ≫ c) (by
    rw [Category.assoc, hστ, Category.assoc, reassoc_of% hc₁, hστ, pullback.condition_assoc,
      Category.assoc])

include hc₂ in
/-- The comparison of twice-iterated action spaces is compatible with the face maps
`(s₁, (s₂, x)) ↦ (s₁, s₂ · x)`. -/
private lemma comp_comparison₂_μ (hact : D₁.act ≫ g = c ≫ D.act) :
    μ' ≫ c = comparison₂ σ τ hστ c hc₁ ≫ μ := by
  apply pullback.hom_ext
  · simp [comparison₂, hc₁]
  · simp [comparison₂, hc₂, hact]

/-- The comparison of twice-iterated action spaces is compatible with the projections
`(s₁, (s₂, x)) ↦ (s₂, x)`. -/
private lemma comp_comparison₂_q₂ : q₂' ≫ c = comparison₂ σ τ hστ c hc₁ ≫ q₂ :=
  (pullback.lift_snd _ _ _).symm

include hc₂ in
/-- The comparison of twice-iterated action spaces is compatible with the face maps
`(s₁, (s₂, x)) ↦ (s₁, x)`. -/
private lemma comp_comparison₂_ρ : ρ' ≫ c = comparison₂ σ τ hστ c hc₁ ≫ ρ := by
  apply pullback.hom_ext
  · simp [comparison₂, hc₁]
  · simp [comparison₂, hc₂]

include hg hc₁ hc₂ in
/-- The comparison of action spaces is compatible with the sections `x ↦ (π x, x)`. -/
private lemma ε_comp : ε' ≫ c = g ≫ ε := by
  apply pullback.hom_ext
  · simp [hc₁, hg]
  · simp [hc₂]

include hστ hg hc₁ in
/-- **Pulling back a descent datum on a sheaf of modules.** Let `D` be a descent datum relative to
`p : S' ⟶ S` on `X ⟶ S'` and `D₁` one relative to `p₁ : S'₁ ⟶ S₁` on `X₁ ⟶ S'₁`, and let
`σ : S'₁ ⟶ S'`, `τ : S₁ ⟶ S` form a commutative square `σ ≫ p = p₁ ≫ τ`. Let `g : X₁ ⟶ X` lie
over `σ`, let `c : S'₁ ×_{S₁} X₁ ⟶ S' ×_S X` be the induced map of action spaces,
`(s, x) ↦ (σ s, g x)`, and suppose that `g` intertwines the actions: `g (s · x) = σ s · g x`. Then
a descent datum `φ` on a sheaf of modules `M` on `X`, compatible with `D`, pulls back to a descent
datum on `g^* M`, compatible with `D₁`. Its isomorphism `D₁.act^* g^* M ≅ pr₂^* g^* M` is the
restriction of `φ` along `c`, read on the pullbacks along `g`
(`CategoryTheory.Pseudofunctor.pullHomMapObj`). -/
def comap (hact : D₁.act ≫ g = c ≫ D.act) (φ : D.ModuleDatum M) :
    D₁.ModuleDatum ((Scheme.Modules.pullback g).obj M) where
  iso := Pseudofunctor.pullHomMapObjIso (F := modulesPseudofunctor) (M := M) (N := M)
    (f₁ := D.act) (f₂ := pr₂) g φ.iso c D₁.act pr₂' hact.symm hc₂
  cocycle := by
    have hμ := comp_comparison₂_μ σ τ hστ g c hc₁ hc₂ hact
    have hq := comp_comparison₂_q₂ σ τ hστ c hc₁
    have hρ := comp_comparison₂_ρ σ τ hστ g c hc₁ hc₂
    have hA : comparison₂ σ τ hστ c hc₁ ≫ μ ≫ D.act = (μ' ≫ D₁.act) ≫ g := by
      rw [← reassoc_of% hμ, ← hact, Category.assoc]
    have hB : comparison₂ σ τ hστ c hc₁ ≫ μ ≫ pr₂ = (μ' ≫ pr₂') ≫ g := by
      rw [← reassoc_of% hμ, hc₂, Category.assoc]
    have hC : comparison₂ σ τ hστ c hc₁ ≫ q₂ ≫ pr₂ = (q₂' ≫ pr₂') ≫ g := by
      rw [← reassoc_of% hq, hc₂, Category.assoc]
    -- Restrict the cocycle condition of `φ` along the comparison of twice-iterated action spaces,
    -- and compare each restriction of the pulled-back isomorphism with a restriction of `φ`.
    have H := congrArg (fun t ↦ Pseudofunctor.pullHomMapObj (F := modulesPseudofunctor) g t
      (comparison₂ σ τ hστ c hc₁) (μ' ≫ D₁.act) (q₂' ≫ pr₂') hA hC) φ.cocycle
    refine Eq.trans ?_ ((Pseudofunctor.pullHomMapObj_comp (F := modulesPseudofunctor) g _ _
      (comparison₂ σ τ hστ c hc₁) (μ' ≫ D₁.act) (μ' ≫ pr₂') (q₂' ≫ pr₂') hA hB hC).trans
        (H.trans ?_))
    -- After restricting, replace each composite map of iterated action spaces by its
    -- factorisation through the comparison of twice-iterated action spaces (`simp only [hμ]`
    -- and so on). In the first two factors, the closing `rfl` identifies the projection `D₁.1`
    -- with `D₁.act` and the limit cone projection with `pullback.snd`, which unification leaves
    -- unfolded in the restricted maps.
    · exact congrArg₂ (· ≫ ·)
        (((Pseudofunctor.pullHom_pullHomMapObj _ _ _ _ _ _ _ _ _ _ rfl rfl).trans
          (by simp only [hμ]; rfl)).trans
          (Pseudofunctor.pullHomMapObj_pullHom _ _ _ _ _ _ _ _ hA hB).symm)
        (((Pseudofunctor.pullHom_pullHomMapObj _ _ _ _ _ _ _ _ _ _
          (pullback.lift_snd _ _ _).symm rfl).trans (by simp only [hq]; rfl)).trans
          (Pseudofunctor.pullHomMapObj_pullHom _ _ _ _ _ _ _ _ hB hC).symm)
    · exact (Pseudofunctor.pullHomMapObj_pullHom _ _ _ _ _ _ _ _ hA hC).trans
        (((Pseudofunctor.pullHom_pullHomMapObj _ _ _ _ _ _ _ _ _ _ D₁.act_assoc.symm
          (pullback.lift_snd _ _ _)).trans (by simp only [hρ])).symm)
  unit := by
    have hε := ε_comp σ g hg c hc₁ hc₂
    have h : g ≫ 𝟙 X.left = 𝟙 X₁.left ≫ g := by simp
    have H := congrArg (fun t ↦ Pseudofunctor.pullHomMapObj (F := modulesPseudofunctor) g t g
      (𝟙 X₁.left) (𝟙 X₁.left) h h) φ.unit
    exact ((Pseudofunctor.pullHom_pullHomMapObj _ _ _ _ _ _ _ _ _ _ D₁.lift_act
      (pullback.lift_snd _ _ _)).trans (by simp only [hε])).trans
        ((Pseudofunctor.pullHomMapObj_pullHom _ _ _ _ _ _ _ _ h h).symm.trans
          (H.trans (Pseudofunctor.pullHomMapObj_id _ _ _ _)))

/-- The isomorphism of `TauCeti.DescentDatum.ModuleDatum.comap` is the restriction of that of `φ`
along the map of action spaces, read on the pullbacks along `g`. -/
@[simp]
lemma comap_iso_hom (hact : D₁.act ≫ g = c ≫ D.act) (φ : D.ModuleDatum M) :
    (comap σ τ hστ g hg c hc₁ hc₂ hact φ).iso.hom =
      Pseudofunctor.pullHomMapObj (F := modulesPseudofunctor) (M := M) (N := M)
        (f₁ := D.act) (f₂ := pr₂) g φ.iso.hom c D₁.act pr₂' hact.symm hc₂ :=
  (rfl)

end Comparison

variable {T : Scheme.{u}}

/-- **Refining a descent datum on a sheaf of modules.** A descent datum `φ` on `M`, compatible with
a descent datum `D` relative to `p : S' ⟶ S`, pulls back along the projection
`X ×_{S'} T ⟶ X` to a descent datum compatible with the refinement `D.refine q` of `D` along
`q : T ⟶ S'`. -/
def refine (q : T ⟶ S') (φ : D.ModuleDatum M) :
    (D.refine q).ModuleDatum ((Scheme.Modules.pullback (pullback.fst X.hom q)).obj M) :=
  comap (D₁ := D.refine q) q (𝟙 S) (Category.comp_id _).symm (pullback.fst X.hom q)
    pullback.condition (refineActionComparison q X) (refineActionComparison_fst q X)
    (refineActionComparison_snd q X) (D.refine_act_fst q) φ

/-- The isomorphism of the refined descent datum is the restriction of that of `φ` along the map
of action spaces of the refinement. -/
@[simp]
lemma refine_iso_hom (q : T ⟶ S') (φ : D.ModuleDatum M) :
    (φ.refine q).iso.hom =
      Pseudofunctor.pullHomMapObj (F := modulesPseudofunctor) (M := M) (N := M)
        (f₁ := D.act) (f₂ := pr₂) (pullback.fst X.hom q) φ.iso.hom (refineActionComparison q X)
        (D.refine q).act (pullback.snd (q ≫ p) (((Over.pullback q).obj X).hom ≫ q ≫ p))
        (D.refine_act_fst q).symm (refineActionComparison_snd q X) :=
  (rfl)

/-- **Base change of a descent datum on a sheaf of modules.** A descent datum `φ` on `M`,
compatible with a descent datum `D` relative to `p : S' ⟶ S`, pulls back along the projection
`X ×_{S'} (T ×_S S') ⟶ X` to a descent datum compatible with the base change `D.pullbackAlong q`
of `D` along `q : T ⟶ S`. -/
def pullbackAlong (q : T ⟶ S) (φ : D.ModuleDatum M) :
    (D.pullbackAlong q).ModuleDatum
      ((Scheme.Modules.pullback (pullback.fst X.hom (pullback.snd q p))).obj M) :=
  comap (D₁ := D.pullbackAlong q) (pullback.snd q p) q pullback.condition.symm
    (pullback.fst X.hom (pullback.snd q p)) pullback.condition (pullbackAlongActionComparison q X)
    (pullbackAlongActionComparison_fst q X) (pullbackAlongActionComparison_snd q X)
    (D.pullbackAlong_act_fst q) φ

/-- The isomorphism of the base-changed descent datum is the restriction of that of `φ` along the
map of action spaces of the base change. -/
@[simp]
lemma pullbackAlong_iso_hom (q : T ⟶ S) (φ : D.ModuleDatum M) :
    (φ.pullbackAlong q).iso.hom =
      Pseudofunctor.pullHomMapObj (F := modulesPseudofunctor) (M := M) (N := M)
        (f₁ := D.act) (f₂ := pr₂) (pullback.fst X.hom (pullback.snd q p)) φ.iso.hom
        (pullbackAlongActionComparison q X) (D.pullbackAlong q).act
        (pullback.snd (pullback.fst q p)
          ((pullbackAlongObj (p := p) q X).hom ≫ pullback.fst q p))
        (D.pullbackAlong_act_fst q).symm (pullbackAlongActionComparison_snd q X) :=
  (rfl)

/-- The base change `φ.pullbackAlong q` of a module datum is its pullback `comap` along the
morphism of action spaces from `D.pullbackAlong q` to `D`. -/
lemma pullbackAlong_eq_comap (q : T ⟶ S) (φ : D.ModuleDatum M) :
    φ.pullbackAlong q =
      comap (D₁ := D.pullbackAlong q) (pullback.snd q p) q pullback.condition.symm
        (pullback.fst X.hom (pullback.snd q p)) pullback.condition
        (pullbackAlongActionComparison q X) (pullbackAlongActionComparison_fst q X)
        (pullbackAlongActionComparison_snd q X) (D.pullbackAlong_act_fst q) φ :=
  (rfl)

section Hom

variable {Z : Over S'} {F : DescentDatum p Z} (h : DescentDatum.Hom F D)

/-- **Pulling back a descent datum on a sheaf of modules along a morphism of descent data.** A
morphism `h : F ⟶ D` of descent data relative to the same `p : S' ⟶ S` intertwines the actions, so
a descent datum `φ` on `M`, compatible with `D`, pulls back to a descent datum on `h^* M`,
compatible with `F`. It is `comap` for the identity square of `p` and the map of action spaces
`(s, z) ↦ (s, h z)` (`comapHom_eq_comap`). -/
def comapHom (φ : D.ModuleDatum M) :
    F.ModuleDatum ((Scheme.Modules.pullback h.hom.left).obj M) :=
  comap (𝟙 S') (𝟙 S) (by simp) h.hom.left (by simp)
    (pullback.map p (Z.hom ≫ p) p (X.hom ≫ p) (𝟙 S') h.hom.left (𝟙 S) (by simp) (by simp))
    (by simp) (by simp) h.map_act.symm φ

/-- The isomorphism of `comapHom h φ` is the restriction of that of `φ` along the map of action
spaces `(s, z) ↦ (s, h z)`, read on the pullbacks along `h`. -/
@[simp]
lemma comapHom_iso_hom (φ : D.ModuleDatum M) :
    (φ.comapHom h).iso.hom =
      Pseudofunctor.pullHomMapObj (F := modulesPseudofunctor) (M := M) (N := M)
        (f₁ := D.act) (f₂ := pr₂) h.hom.left φ.iso.hom
        (pullback.map p (Z.hom ≫ p) p (X.hom ≫ p) (𝟙 S') h.hom.left (𝟙 S) (by simp) (by simp))
        F.act (pullback.snd p (Z.hom ≫ p)) h.map_act (by simp) :=
  (rfl)

/-- The pullback `φ.comapHom h` of a module datum along a morphism of descent data is its pullback
`comap` along the map of action spaces `(s, z) ↦ (s, h z)`. -/
lemma comapHom_eq_comap (φ : D.ModuleDatum M) :
    φ.comapHom h =
      comap (𝟙 S') (𝟙 S) (by simp) h.hom.left (by simp)
        (pullback.map p (Z.hom ≫ p) p (X.hom ≫ p) (𝟙 S') h.hom.left (𝟙 S) (by simp) (by simp))
        (by simp) (by simp) h.map_act.symm φ :=
  (rfl)

end Hom

end TauCeti.DescentDatum.ModuleDatum
