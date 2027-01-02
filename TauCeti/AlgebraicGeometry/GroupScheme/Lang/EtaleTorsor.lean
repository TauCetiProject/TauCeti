/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Lang.Etale
public import TauCeti.AlgebraicGeometry.GroupScheme.Lang.Surjective
public import TauCeti.AlgebraicGeometry.Sites.Etale.ConstantSheaf.Torsor
import TauCeti.AlgebraicGeometry.RationalPoint.Basic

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

/-- The Lang map kills the `k`-rational points of `G`, which are fixed by Frobenius. -/
@[reassoc]
theorem comp_langMap_hom_hom_hom_of_rationalPoint (x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ G.X) :
    x ≫ (langMap k a ha G).hom.hom.hom = 1 := by
  obtain ⟨y, rfl⟩ := exists_comp_langKernelι k a ha x
  rw [Category.assoc, langKernelι_comp_langMap_hom_hom_hom, comp_one]

/-- Translation by a rational point `x` of `G`, the endomorphism `g ↦ x · g`, commutes with the Lang
map. -/
theorem toUnit_comp_mul_comp_langMap_hom_hom_hom (x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ G.X) :
    ((toUnit G.X ≫ x) * 𝟙 G.X) ≫ (langMap k a ha G).hom.hom.hom =
      (langMap k a ha G).hom.hom.hom := by
  rw [mul_comp, Category.assoc, comp_langMap_hom_hom_hom_of_rationalPoint, comp_one, _root_.one_mul,
    Category.id_comp]

variable [LocallyOfFinitePresentation G.X.hom]

/-- The Lang map of `G`, as an étale scheme over `G`. -/
noncomputable abbrev langEtale : G.X.left.Etale :=
  Scheme.Etale.mk (langMap k a ha G).hom.hom.hom.left

/-- **The action of the rational points on the Lang torsor.** A `k`-rational point `x` of `G` acts
on the source of the Lang map by translation `g ↦ x · g`, over the target of the Lang map. -/
noncomputable def langTranslation :
    (𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ G.X) →* End (langEtale k a ha G) where
  toFun x := .of (MorphismProperty.Over.homMk ((toUnit G.X ≫ x) * 𝟙 G.X).left
    (congrArg (·.left) (toUnit_comp_mul_comp_langMap_hom_hom_hom k a ha G x)))
  -- The underlying morphisms of the unit and of products in `End (langEtale k a ha G)` are the
  -- identity and composites, by definition of the slice category; the identities are then checked
  -- in `Over (Spec k)`.
  map_one' := by
    ext : 3
    change ((toUnit G.X ≫ 1) * 𝟙 G.X).left = Over.Hom.left (𝟙 G.X)
    rw [comp_one, _root_.one_mul]
  map_mul' x y := by
    ext : 3
    change ((toUnit G.X ≫ (x * y)) * 𝟙 G.X).left =
      (((toUnit G.X ≫ y) * 𝟙 G.X) ≫ ((toUnit G.X ≫ x) * 𝟙 G.X)).left
    rw [comp_mul, comp_mul, ← Category.assoc, comp_toUnit, Category.comp_id, _root_.mul_assoc]

/-- The translation by a rational point `x` is `g ↦ x · g` on underlying schemes. -/
theorem langTranslation_asHom_left (x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ G.X) :
    (langTranslation k a ha G x).asHom.left = ((toUnit G.X ≫ x) * 𝟙 G.X).left :=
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
    change (j' ≫ y ≫ ((toUnit G.X ≫ b) * 𝟙 G.X)).left = _
    simp only [comp_mul, comp_toUnit_assoc, Category.comp_id]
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
  -- The kernel of the Lang map is the disjoint union of copies of `Spec k` indexed by `G(k)`.
  let D := Sigma.desc fun x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ G.X ↦
    (langKernelLift k a ha x (by simp)).left
  have : IsIso D := isIso_sigmaDesc_langKernelLift k a ha G
  let m := z.left ≫ inv D
  have hD : inv D ≫ Sigma.desc (fun _ ↦ 𝟙 _) = (langKernel k a ha G).X.hom :=
    (IsIso.inv_comp_eq D).2 (sigmaDesc_langKernelLift_comp_hom k a ha G).symm
  have hm : m ≫ Sigma.desc (fun _ ↦ 𝟙 _) = T.hom := by
    rw [Category.assoc, hD]
    exact Over.w z
  let f := (TauCeti.AlgebraicGeometry.sigmaIndex _).comap m.base.hom
  have hf : f.toSigma T.hom = m := hm ▸ LocallyConstant.toSigma_comap_sigmaIndex m
  have hfd : ∀ ⦃V : Scheme.{u}⦄ (j : V ⟶ T.left) (b : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ G.X),
      (∀ v, f (j v) = b) → j ≫ (z ≫ langKernelι k a ha G).left = j ≫ T.hom ≫ b.left := by
    intro V j b hj
    have hz : z.left = m ≫ D := by simp [m]
    rw [Over.comp_left, hz, ← hf, Category.assoc, f.comp_toSigma_of_forall_eq_assoc _ j hj,
      Sigma.ι_comp_desc_assoc, ← Over.comp_left, langKernelLift_ι]
  -- The value of such a function at a point is read off from the value of `d` there.
  have hval (g : LocallyConstant T.left (𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ G.X))
      (hg : ∀ ⦃V : Scheme.{u}⦄ (j : V ⟶ T.left) (b : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ G.X),
        (∀ v, g (j v) = b) → j ≫ (z ≫ langKernelι k a ha G).left = j ≫ T.hom ≫ b.left)
      (t : T.left) : (z ≫ langKernelι k a ha G).left t = (g t).left (T.hom t) := by
    obtain ⟨t', ht⟩ := (g.mem_range_ι_fiberClopens (g t)).2 rfl
    have h := congrArg
      (fun φ : Scheme.Opens.toScheme (g.fiberClopens (g t)).toOpens ⟶ G.X.left ↦ φ t')
      (hg (Scheme.Opens.ι (g.fiberClopens (g t)).toOpens) (g t) (g.apply_ι_fiberClopens _))
    simpa only [Scheme.Hom.comp_apply, ht] using h
  exact ⟨f, hfd, fun g hg ↦ LocallyConstant.ext fun t ↦
    (TauCeti.AlgebraicGeometry.left_apply_eq_iff_eq _ _ _).1
      ((hval g hg t).symm.trans (hval f hfd t))⟩

/-- **The Lang map is a pseudo-torsor under the constant group of rational points.** The square with
upper map `(x, g) ↦ x · g` from the disjoint union of copies of `G` indexed by the rational points
of `G`, left map the codiagonal, and right and lower maps the Lang map, is cartesian:
`∐_{G(k)} G ≅ G ×_{L, G, L} G`. -/
theorem isPullback_sigmaDesc_langTranslation :
    IsPullback (Sigma.desc fun x ↦ (langTranslation k a ha G x).asHom.left)
      (Sigma.desc fun _ : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ G.X ↦ 𝟙 G.X.left)
      (langMap k a ha G).hom.hom.hom.left (langMap k a ha G).hom.hom.hom.left := by
  refine (isPullback_sigmaDesc_iff _ _ fun x ↦
    congrArg Over.Hom.left (toUnit_comp_mul_comp_langMap_hom_hom_hom k a ha G x)).2 ?_
  intro T x y hxy
  -- Regard `x` and `y` as points of `G` over `Spec k`; they have the same image under `L`.
  have hxG : x ≫ G.X.hom = y ≫ G.X.hom := by
    rw [← Over.w (langMap k a ha G).hom.hom.hom, reassoc_of% hxy]
  let T' : Over (Spec (CommRingCat.of k)) := Over.mk (y ≫ G.X.hom)
  let x' : T' ⟶ G.X := Over.homMk x hxG
  let y' : T' ⟶ G.X := Over.homMk y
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
      change j ≫ x = j ≫ y ≫ _
      rw [← h, g.comp_toSigma_of_forall_eq_assoc _ j hj, Sigma.ι_comp_desc]
    · rw [g.comp_toSigma_of_forall_eq_assoc _ _ (g.apply_ι_fiberClopens b), Sigma.ι_comp_desc]
      exact ((comp_eq_comp_langTranslation_iff k a ha G x' y' _ b).2
        (h _ b (g.apply_ι_fiberClopens b))).symm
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

end TauCeti.GroupScheme
