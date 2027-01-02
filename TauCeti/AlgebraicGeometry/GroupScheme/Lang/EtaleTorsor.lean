/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Lang.Etale
public import TauCeti.AlgebraicGeometry.GroupScheme.Lang.Surjective
public import TauCeti.AlgebraicGeometry.Sites.Etale.ConstantSheaf.Torsor
import TauCeti.AlgebraicGeometry.Limits.Coproduct.Constant
import TauCeti.AlgebraicGeometry.Limits.Coproduct.KernelPair

/-!
# The Lang torsor as an étale torsor under the constant group of rational points

Let `k` be a finite field and `G` a commutative group scheme over `k`, locally of finite
presentation, with Lang map `L = F − id : G ⟶ G`. The group `A = G(k)` of `k`-rational points acts
on the source of `L` by translation, `x · g` for `x ∈ A`, over the target, since rational points are
fixed by Frobenius and so are killed by `L`. This action is simply transitive on the fibres of `L`:
two points `g`, `g'` of `G` with `L g = L g'` differ by a point of the kernel of `L`, which is the
constant group `A`, so by a unique locally constant function with values in `A`. In other words
`∐_A G ≅ G ×_{L, G, L} G` through `(x, g) ↦ (x · g, g)`
(`TauCeti.GroupScheme.isPullback_sigmaDesc_langTranslation`).

When `G` is moreover geometrically connected, `L` is étale and surjective (Lang's theorem), so its
sheaf of sections on the small étale site of `G` is a torsor under the constant étale sheaf of
groups `A` (`TauCeti.GroupScheme.langTorsor`). This is the Lang torsor from which the character
sheaves of `G` are built, as contracted products with characters of `A`
(`CategoryTheory.Sheaf.Torsor.characterSheaf`).

## Main declarations

* `TauCeti.GroupScheme.langEtale k a ha G`: the Lang map, as an étale scheme over `G`.
* `TauCeti.GroupScheme.langTranslation k a ha G`: the action of the rational points of `G` on the
  source of the Lang map by translation.
* `TauCeti.GroupScheme.isPullback_sigmaDesc_langTranslation`: the action is simply transitive on the
  fibres of the Lang map.
* `TauCeti.GroupScheme.langTorsor k a ha G`: the Lang torsor, the sheaf of sections of the Lang map
  as a torsor under the constant étale sheaf of groups `G(k)`; `TauCeti.GroupScheme.langTorsor_def`
  unfolds it to `AlgebraicGeometry.Scheme.Etale.sectionsTorsor`.
* `TauCeti.GroupScheme.langTorsorSectionEquiv`: the sections of the Lang torsor over `U` are the
  morphisms from `U` to the source of the Lang map over `G`; restriction is precomposition
  (`TauCeti.GroupScheme.langTorsorSectionEquiv_map`), and a locally constant function acts by
  translation (`TauCeti.GroupScheme.langTorsorSectionEquiv_smul_left`,
  `TauCeti.GroupScheme.comp_langTorsorSectionEquiv_smul_left`).

## References

* S. Lang, *Algebraic groups over finite fields*, Amer. J. Math. 78 (1956), 555–563.
* P. Deligne, *Sommes trig.*, in SGA 4½, Lecture Notes in Math. 569, Springer, 1977, §1.
* G. Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
  Weil*, Publ. Math. IHÉS 65 (1987), §1.1.3.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
open AlgebraicGeometry AlgebraicGeometry.Scheme

namespace TauCeti.GroupScheme

universe u

variable (k : Type u) [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] (a : ℕ)
  (ha : Nat.card k = p ^ a) (G : CommGrp (Over (Spec (CommRingCat.of k))))

variable [LocallyOfFinitePresentation G.X.hom]

/-- The Lang map of `G`, as an étale scheme over `G`. -/
noncomputable abbrev langEtale : G.X.left.Etale :=
  Scheme.Etale.mk (langMap k a ha G).hom.hom.hom.left

/-- **The action of the rational points on the Lang torsor.** A `k`-rational point `x` of `G` acts
on the source of the Lang map by translation `g ↦ x · g`, over the target of the Lang map. -/
noncomputable def langTranslation :
    (𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ G.X) →* End (langEtale k a ha G) where
  toFun x := .of (MorphismProperty.Over.homMk (MonObj.mulLeft x).left
    (congrArg (·.left) (mulLeft_comp_langMap_hom_hom_hom k a ha x)))
  -- The underlying morphisms of the unit and of products in `End (langEtale k a ha G)` are the
  -- identity and composites, by definition of the slice category; the identities are then checked
  -- in `Over (Spec k)`.
  map_one' := by
    ext : 3
    change (MonObj.mulLeft (1 : 𝟙_ _ ⟶ G.X)).left = Over.Hom.left (𝟙 G.X)
    rw [MonObj.mulLeft_one]
  map_mul' x y := by
    ext : 3
    change (MonObj.mulLeft (x * y)).left = (MonObj.mulLeft y ≫ MonObj.mulLeft x).left
    rw [MonObj.mulLeft_comp_mulLeft]

/-- The translation by a rational point `x` is left multiplication `g ↦ x · g` on underlying
schemes. -/
@[simp]
theorem langTranslation_asHom_left (x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ G.X) :
    (langTranslation k a ha G x).asHom.left = (MonObj.mulLeft x).left :=
  (rfl)

/-- On a morphism `j : V ⟶ T`, a point `x` of `G` is the translate of a point `y` by a rational
point `b` exactly when the quotient `x / y` is `b`. -/
private theorem comp_eq_comp_langTranslation_iff {T : Over (Spec (CommRingCat.of k))}
    (x y : T ⟶ G.X) {V : Scheme.{u}} (j : V ⟶ T.left)
    (b : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ G.X) :
    j ≫ x.left = j ≫ y.left ≫ (langTranslation k a ha G b).asHom.left ↔
      j ≫ (x / y).left = j ≫ T.hom ≫ b.left := by
  -- Work in `Over (Spec k)`, with `j` as a morphism over `Spec k`; the underlying morphisms of
  -- composites and of `toUnit` are composites and the structure morphism, by definition.
  let j' : Over.mk (j ≫ T.hom) ⟶ T := Over.homMk j
  have e₁ : j ≫ x.left = (j' ≫ x).left := rfl
  have e₂ : j ≫ y.left ≫ (langTranslation k a ha G b).asHom.left =
      ((toUnit (Over.mk (j ≫ T.hom)) ≫ b) * (j' ≫ y)).left := by
    rw [langTranslation_asHom_left, ← MonObj.comp_mulLeft, Over.comp_left, Over.comp_left,
      Category.assoc]
    -- `j'.left` is `j` by definition of `Over.homMk`.
    rfl
  have e₃ : j ≫ (x / y).left = ((j' ≫ x) / (j' ≫ y)).left := by
    rw [← GrpObj.comp_div]
    rfl
  have e₄ : j ≫ T.hom ≫ b.left = (toUnit (Over.mk (j ≫ T.hom)) ≫ b).left := rfl
  rw [e₁, e₂, e₃, e₄, ← Over.OverMorphism.ext_iff, ← Over.OverMorphism.ext_iff,
    div_eq_iff_eq_mul]

/-- **Points of the kernel of the Lang map are locally constant rational points.** A point `d` of
`G` killed by the Lang map is given by a unique locally constant function `f` with values in the
rational points of `G`: on every morphism `j` along which `f` is constant with value `b`, the
point `d` is `b`. -/
private theorem existsUnique_locallyConstant_of_comp_langMap_eq_one
    {T : Over (Spec (CommRingCat.of k))} (d : T ⟶ G.X)
    (hd : d ≫ (langMap k a ha G).hom.hom.hom = 1) :
    ∃! f : LocallyConstant T.left (𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ G.X),
      ∀ ⦃V : Scheme.{u}⦄ (j : V ⟶ T.left) (b : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ G.X),
        (∀ v, f (j v) = b) → j ≫ d.left = j ≫ T.hom ≫ b.left := by
  obtain ⟨z, rfl⟩ := (exists_comp_langKernelι_iff_comp_langMap k a ha d).2 hd
  -- The kernel of the Lang map is the disjoint union of copies of `Spec k` indexed by `G(k)`,
  -- through `D`; the maps from `T` to that disjoint union over `Spec k` are the locally constant
  -- functions `T → G(k)` (`sigmaConstOverHomEquiv`).
  let D : (∐ fun _ : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ G.X ↦ Spec (CommRingCat.of k)) ⟶
      (langKernel k a ha G).X.left :=
    Sigma.desc fun x ↦ (langKernelLift k a ha x (by simp)).left
  have : IsIso D := isIso_sigmaDesc_langKernelLift k a ha G
  let Ω := TauCeti.AlgebraicGeometry.sigmaConstOver (S := Spec (CommRingCat.of k))
    (𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ G.X)
  let D' : Ω ⟶ (langKernel k a ha G).X := Over.homMk D (by
    rw [TauCeti.AlgebraicGeometry.sigmaConstOver_hom]
    exact sigmaDesc_langKernelLift_comp_hom k a ha G)
  have : Mono D' := Over.mono_of_mono_left (k := D') (hk := (inferInstance : Mono D))
  let e : (T ⟶ Ω) ≃ LocallyConstant T.left (𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ G.X) :=
    TauCeti.AlgebraicGeometry.sigmaConstOverHomEquiv T
  -- The point of `G` given by a locally constant function `g`; `D'.left` is `D` by definition.
  have hcomp (g : LocallyConstant T.left (𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ G.X)) :
      (e.symm g ≫ D' ≫ langKernelι k a ha G).left =
        g.toSigma T.hom ≫ D ≫ (langKernelι k a ha G).left := by
    rw [Over.comp_left, Over.comp_left]
    exact congrArg (· ≫ D ≫ (langKernelι k a ha G).left)
      (TauCeti.AlgebraicGeometry.sigmaConstOverHomEquiv_symm_apply_left g)
  -- On a morphism along which `g` takes the value `b`, that point is `b`.
  have key (g : LocallyConstant T.left (𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ G.X))
      ⦃V : Scheme.{u}⦄ (j : V ⟶ T.left) (b : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ G.X)
      (hj : ∀ v, g (j v) = b) :
      j ≫ g.toSigma T.hom ≫ D ≫ (langKernelι k a ha G).left = j ≫ T.hom ≫ b.left := by
    rw [g.comp_toSigma_of_forall_eq_assoc _ j hj, Sigma.ι_comp_desc_assoc, ← Over.comp_left,
      langKernelLift_ι]
  -- The point `z` of the kernel comes from the disjoint union.
  have hw : (z.left ≫ inv D) ≫ Ω.hom = T.hom := by
    rw [TauCeti.AlgebraicGeometry.sigmaConstOver_hom, Category.assoc,
      (IsIso.inv_comp_eq D).2 (sigmaDesc_langKernelLift_comp_hom k a ha G).symm]
    exact Over.w z
  let w : T ⟶ Ω := Over.homMk _ hw
  have hwz : w ≫ D' = z := Over.OverMorphism.ext <| by
    rw [Over.comp_left]
    -- `w.left` and `D'.left` are `z.left ≫ inv D` and `D` by definition of `Over.homMk`.
    exact (Category.assoc _ _ _).trans
      ((congrArg (z.left ≫ ·) (IsIso.inv_hom_id D)).trans (Category.comp_id _))
  refine ⟨e w, fun V j b hj ↦ ?_, fun g hg ↦ e.symm.injective ?_⟩
  · rw [← key _ j b hj, ← hcomp, Equiv.symm_apply_apply, reassoc_of% hwz]
  · rw [Equiv.symm_apply_apply, ← cancel_mono (D' ≫ langKernelι k a ha G), reassoc_of% hwz]
    refine Over.OverMorphism.ext ((hcomp g).trans (g.hom_ext_fiberClopens fun b ↦ ?_))
    rw [key g _ b (g.apply_ι_fiberClopens b), hg _ b (g.apply_ι_fiberClopens b)]

/-- **The Lang map is a pseudo-torsor under the constant group of rational points.** The square with
upper map `(x, g) ↦ x · g` from the disjoint union of copies of `G` indexed by the rational points
of `G`, left map the codiagonal, and right and lower maps the Lang map, is cartesian:
`∐_{G(k)} G ≅ G ×_{L, G, L} G`. -/
theorem isPullback_sigmaDesc_langTranslation :
    IsPullback (Sigma.desc fun x ↦ (langTranslation k a ha G x).asHom.left)
      (Sigma.desc fun _ : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ G.X ↦ 𝟙 G.X.left)
      (langMap k a ha G).hom.hom.hom.left (langMap k a ha G).hom.hom.hom.left := by
  refine (isPullback_sigmaDesc_iff _ _ fun x ↦
    congrArg Over.Hom.left (mulLeft_comp_langMap_hom_hom_hom k a ha x)).2 ?_
  intro T x y hxy
  -- Regard `x` and `y` as points of `G` over `Spec k`; they have the same image under `L`.
  have hxG : x ≫ G.X.hom = y ≫ G.X.hom := by
    rw [← Over.w (langMap k a ha G).hom.hom.hom, reassoc_of% hxy]
  let T' : Over (Spec (CommRingCat.of k)) := Over.mk (y ≫ G.X.hom)
  let x' : T' ⟶ G.X := Over.homMk x hxG
  let y' : T' ⟶ G.X := Over.homMk y
  have hx' : x'.left = x := Over.homMk_left _ _
  have hy' : y'.left = y := Over.homMk_left _ _
  have hd : (x' / y') ≫ (langMap k a ha G).hom.hom.hom = 1 := by
    rw [GrpObj.div_comp, div_eq_one]
    exact Over.OverMorphism.ext hxy
  -- A locally constant function translates `y` to `x` exactly when it describes `x / y`.
  have key (g : LocallyConstant T (𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ G.X)) :
      g.toSigma y ≫ Sigma.desc (fun b ↦ (langTranslation k a ha G b).asHom.left) = x ↔
        ∀ ⦃V : Scheme.{u}⦄ (j : V ⟶ T) (b : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ G.X),
          (∀ v, g (j v) = b) → j ≫ (x' / y').left = j ≫ T'.hom ≫ b.left := by
    refine ⟨fun h V j b hj ↦ ?_, fun h ↦ g.hom_ext_fiberClopens fun b ↦ ?_⟩
    · refine (comp_eq_comp_langTranslation_iff k a ha G x' y' j b).1 ?_
      rw [hx', hy', ← h, g.comp_toSigma_of_forall_eq_assoc _ j hj, Sigma.ι_comp_desc]
    · rw [g.comp_toSigma_of_forall_eq_assoc _ _ (g.apply_ι_fiberClopens b), Sigma.ι_comp_desc]
      have e := (comp_eq_comp_langTranslation_iff k a ha G x' y' _ b).2
        (h (Scheme.Opens.ι (g.fiberClopens b).toOpens) b (g.apply_ι_fiberClopens b))
      rw [hx', hy'] at e
      exact e.symm
  obtain ⟨f, hf, hfu⟩ := existsUnique_locallyConstant_of_comp_langMap_eq_one k a ha G _ hd
  exact ⟨f, (key f).2 hf, fun g hg ↦ hfu g ((key g).1 hg)⟩

variable [GeometricallyConnected G.X.hom]

/-- The Lang map of a geometrically connected `G` is surjective, by Lang's theorem
`TauCeti.GroupScheme.surjective_langMap`. -/
instance surjective_langEtale_hom : Surjective (langEtale k a ha G).hom :=
  surjective_langMap k a ha G

/-- **The Lang torsor.** For a geometrically connected commutative group scheme `G` locally of
finite presentation over a finite field `k`, the sheaf of sections of the Lang map `L : G ⟶ G` on
the small étale site of `G` is a torsor under the constant étale sheaf of groups `G(k)`, acting by
translation. Its sections over `U` are the morphisms `t : U ⟶ G` with `L ∘ t` the structure
morphism of `U`, and a locally constant function `f : U → G(k)` acts by `t ↦ f · t`. -/
noncomputable def langTorsor :
    Sheaf.Torsor (etaleLocallyConstantGrpSheaf G.X.left
      (𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ G.X)) :=
  Scheme.Etale.sectionsTorsor (langEtale k a ha G) (langTranslation k a ha G)
    (isPullback_sigmaDesc_langTranslation k a ha G)

/-- The Lang torsor is the torsor of sections of the Lang map with the translation action of the
rational points; its sections and action are described by
`AlgebraicGeometry.Scheme.Etale.sectionsTorsorSectionEquiv` and
`AlgebraicGeometry.Scheme.Etale.sectionsTorsorSectionEquiv_smul_left`. -/
theorem langTorsor_def :
    langTorsor k a ha G = Scheme.Etale.sectionsTorsor (langEtale k a ha G)
      (langTranslation k a ha G) (isPullback_sigmaDesc_langTranslation k a ha G) :=
  (rfl)

/-- The sections of the Lang torsor over an étale scheme `U` over `G` are the morphisms from `U` to
the source of the Lang map over `G`, that is, the morphisms `t : U ⟶ G` with `L ∘ t` the structure
morphism of `U`. -/
noncomputable def langTorsorSectionEquiv (U : G.X.left.Etaleᵒᵖ) :
    (langTorsor k a ha G).sheaf.obj.obj U ≃ (U.unop ⟶ langEtale k a ha G) :=
  Scheme.Etale.sectionsTorsorSectionEquiv _ _ (isPullback_sigmaDesc_langTranslation k a ha G) U

/-- Restriction of sections of the Lang torsor is precomposition. -/
@[simp]
theorem langTorsorSectionEquiv_map {U V : G.X.left.Etaleᵒᵖ} (t : U ⟶ V)
    (s : (langTorsor k a ha G).sheaf.obj.obj U) :
    langTorsorSectionEquiv k a ha G V ((langTorsor k a ha G).sheaf.obj.map t s) =
      t.unop ≫ langTorsorSectionEquiv k a ha G U s :=
  Scheme.Etale.sectionsTorsorSectionEquiv_map _ _ _ t s

/-- **The action on the Lang torsor.** A locally constant function `f : U → G(k)` acts on a section
`t` of the Lang torsor over `U` by translation: on the fibre of `f` over `x`, the section `f • t` is
`g ↦ x · t(g)`. -/
@[simp]
theorem langTorsorSectionEquiv_smul_left {U : G.X.left.Etaleᵒᵖ}
    (f : LocallyConstant U.unop.left (𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ G.X))
    (s : (langTorsor k a ha G).sheaf.obj.obj U) :
    (langTorsorSectionEquiv k a ha G U
        ((show (etaleLocallyConstantGrpSheaf G.X.left
          (𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ G.X)).obj.obj U from f) • s)).left =
      f.toSigma (langTorsorSectionEquiv k a ha G U s).left ≫
        Sigma.desc fun x ↦ (MonObj.mulLeft x).left :=
  Scheme.Etale.sectionsTorsorSectionEquiv_smul_left _ _ _ f s

/-- On a morphism `j` into `U` along which the locally constant function `f` takes the value `x`,
the section `f • t` of the Lang torsor is `t` followed by left multiplication by `x`. -/
theorem comp_langTorsorSectionEquiv_smul_left {U : G.X.left.Etaleᵒᵖ}
    (f : LocallyConstant U.unop.left (𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ G.X))
    (s : (langTorsor k a ha G).sheaf.obj.obj U) {V : Scheme.{u}} (j : V ⟶ U.unop.left)
    {x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ G.X} (hj : ∀ v, f (j v) = x) :
    j ≫ (langTorsorSectionEquiv k a ha G U
        ((show (etaleLocallyConstantGrpSheaf G.X.left
          (𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ G.X)).obj.obj U from f) • s)).left =
      j ≫ (langTorsorSectionEquiv k a ha G U s).left ≫ (MonObj.mulLeft x).left :=
  Scheme.Etale.comp_sectionsTorsorSectionEquiv_smul_left _ _ _ f s j hj

end TauCeti.GroupScheme
