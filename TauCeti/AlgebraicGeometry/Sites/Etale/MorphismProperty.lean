/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import TauCeti.AlgebraicGeometry.Descent.Fppf.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Unramified.Basic
public import TauCeti.AlgebraicGeometry.Sites.MorphismProperty
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.Tactic.Algebraize
import TauCeti.AlgebraicGeometry.Descent.LocallyQuasiFinite
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.SourceDescent
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.SourceDescent
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.SourceDescent
import TauCeti.AlgebraicGeometry.Morphisms.StalkMap
import TauCeti.AlgebraicGeometry.Morphisms.Unramified.SourceDescent
import TauCeti.AlgebraicGeometry.Sites.Etale.Covering

/-!
# Properties of morphisms étale local on the source and the target

Let `P` be a property of morphisms of schemes which is local at the source and local at the target
for the étale precoverage `Scheme.etalePrecoverage`, and stable under postcomposition with open
immersions (`P.RespectsRight @IsOpenImmersion`). Then `P` is stable under precomposition and
postcomposition with étale morphisms and under base change along étale morphisms, and for a
commutative square

```
U --h--> V
|        |
q        e
v        v
X --f--> Y
```

with `q` and `e` étale, `P f` implies `P h`, and conversely when `q` is surjective (Stacks,
Lemma 35.32.6 (04R2)). So `P` is étale local on the source-and-target in the sense of Stacks,
Definition 35.32.3 (04QZ). This is what makes a property of morphisms of schemes extend to
morphisms of algebraic spaces through étale charts, independently of the charts.

The two localities alone do not suffice (Stacks, Example 35.32.2 (04QY)); the stability under
postcomposition with open immersions is used for postcomposition with étale morphisms.

Smooth, flat, étale, unramified and locally quasi-finite morphisms, and morphisms locally of finite
presentation or locally of finite type, satisfy the three hypotheses. The locality at the target
comes from fppf descent, through
`CategoryTheory.MorphismProperty.isLocalAtTarget_precoverage_of_descendsAlong`, and the locality at
the source from the descent of these properties along surjective flat, smooth or étale morphisms of
the source.

## Main results

* `CategoryTheory.MorphismProperty.respects_etale_of_isLocal`: stability under precomposition
  and postcomposition with étale morphisms.
* `CategoryTheory.MorphismProperty.isStableUnderBaseChangeAgainst_etale_of_isLocalAtTarget`:
  stability under base change along étale morphisms.
* `CategoryTheory.MorphismProperty.of_etale_commSq` and
  `CategoryTheory.MorphismProperty.iff_of_etale_surjective_commSq`: the two implications for a
  commutative square with étale vertical sides.
* the instances `MorphismProperty.IsLocalAtSource P Scheme.etalePrecoverage`,
  `MorphismProperty.IsLocalAtTarget P Scheme.etalePrecoverage` and
  `MorphismProperty.RespectsRight P @IsOpenImmersion` for `P` smooth, flat, étale, unramified,
  locally quasi-finite, locally of finite presentation and locally of finite type. For `P` étale,
  locally of finite presentation or locally of finite type, the two-sided
  `MorphismProperty.Respects P @IsOpenImmersion` is also recorded, as Mathlib does for smooth and
  flat morphisms.

## Implementation notes

Postcomposition with an étale morphism `e : V ⟶ Y` is the substantial part. Locally on `V` and `Y`,
`e` is standard étale (`Algebra.IsEtaleAt.exists_isStandardEtale`), so separated with geometric
fibres of bounded cardinality. By induction on that bound, factor `e` through its open image
`O ⊆ Y` and use locality at the target along the étale covering `e' : V ⟶ O`: the base change of
`h ≫ e'` along `e'` is checked on the open and closed diagonal of `V ×_O V`, where it is a base
change of `h`, and on its complement, over which the bound drops by one.

This bounded-geometric-fibres induction and the statements of
`CategoryTheory.MorphismProperty.respects_etale_of_isLocal`,
`CategoryTheory.MorphismProperty.of_etale_commSq` and
`CategoryTheory.MorphismProperty.iff_of_etale_surjective_commSq` are adapted from the closed
Tau Ceti GitHub PR #42682 (branch `roadmap/isalgebraicspace-pullback-worker-60` of
`mo271/TauCeti`, commit `198e214`), by another Tau Ceti contributor.

## References

* [Stacks Project, Definition 35.32.3](https://stacks.math.columbia.edu/tag/04QZ)
* [Stacks Project, Example 35.32.2](https://stacks.math.columbia.edu/tag/04QY)
* [Stacks Project, Lemma 35.32.6](https://stacks.math.columbia.edu/tag/04R2)
-/

public section

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace CategoryTheory.MorphismProperty

variable {P : MorphismProperty Scheme.{u}}

/-- A property of morphisms of schemes which is local at the target, stable under base change along
étale morphisms and descends along étale surjections is local at the target for the étale
precoverage. -/
theorem isLocalAtTarget_etalePrecoverage_of_descendsAlong (P : MorphismProperty Scheme.{u})
    [IsZariskiLocalAtTarget P] [P.IsStableUnderBaseChangeAgainst @Etale]
    [P.DescendsAlong (@Surjective ⊓ @Etale)] :
    P.IsLocalAtTarget Scheme.etalePrecoverage :=
  have : IsZariskiLocalAtSource @Etale.{u} := HasRingHomProperty.instIsZariskiLocalAtSource
  -- `Scheme.etalePrecoverage` is defined as `Scheme.precoverage @Etale`.
  Scheme.etalePrecoverage.eq_def ▸ isLocalAtTarget_precoverage_of_descendsAlong P @Etale

/-- A property of morphisms of schemes local at the source for the étale precoverage is stable
under precomposition with étale morphisms. -/
theorem respectsLeft_etale_of_isLocalAtSource [P.IsLocalAtSource Scheme.etalePrecoverage] :
    P.RespectsLeft @Etale :=
  -- `Scheme.etalePrecoverage` is defined as `Scheme.precoverage @Etale`.
  have : P.IsLocalAtSource (Scheme.precoverage @Etale) := Scheme.etalePrecoverage.eq_def ▸ ‹_›
  have : ContainsIdentities @Etale.{u} := IsMultiplicative.toContainsIdentities
  respectsLeft_of_isLocalAtSource_precoverage P @Etale

/-- A property of morphisms of schemes local at the target for the étale precoverage is stable
under base change along étale morphisms. -/
theorem isStableUnderBaseChangeAgainst_etale_of_isLocalAtTarget
    [P.IsLocalAtTarget Scheme.etalePrecoverage] : P.IsStableUnderBaseChangeAgainst @Etale :=
  -- `Scheme.etalePrecoverage` is defined as `Scheme.precoverage @Etale`.
  have : P.IsLocalAtTarget (Scheme.precoverage @Etale) := Scheme.etalePrecoverage.eq_def ▸ ‹_›
  have : ContainsIdentities @Etale.{u} := IsMultiplicative.toContainsIdentities
  isStableUnderBaseChangeAgainst_of_isLocalAtTarget_precoverage P @Etale

/-- Base change of a morphism with a property local at the target for the étale precoverage along
an étale morphism, for a pullback square. -/
private theorem of_isPullback_of_etale_of_isLocalAtTarget
    [P.IsLocalAtTarget Scheme.etalePrecoverage] {W X V Y : Scheme.{u}} {fst : W ⟶ X}
    {snd : W ⟶ V} {f : X ⟶ Y} {e : V ⟶ Y} [Etale e]
    (sq : IsPullback fst snd f e) (hf : P f) : P snd :=
  have := isStableUnderBaseChangeAgainst_etale_of_isLocalAtTarget (P := P)
  (IsStableUnderBaseChangeAgainst.isStableUnderBaseChangeAlong (P := P) e ‹_›).of_isPullback sq hf

/-- **Stacks, Lemma 35.32.6 (04R2), descent to an étale square.** Let `q ≫ f = h ≫ e` be a
commutative square of schemes with `q` and `e` étale. If `P` is local at the source and at the
target for the étale precoverage, then `P f` implies `P h`. -/
@[stacks 04R2 "from the bottom to the top of an étale square"]
theorem of_etale_commSq [P.IsLocalAtSource Scheme.etalePrecoverage]
    [P.IsLocalAtTarget Scheme.etalePrecoverage] {U V X Y : Scheme.{u}} {f : X ⟶ Y} {h : U ⟶ V}
    (q : U ⟶ X) (e : V ⟶ Y) [Etale q] [Etale e] (w : q ≫ f = h ≫ e) (hf : P f) : P h := by
  -- `h` is the composite of the étale morphism `U ⟶ X ×_Y V` with the base change of `f`.
  have hs : pullback.lift q h w ≫ pullback.fst f e = q := pullback.lift_fst q h w
  have : Etale (pullback.lift q h w ≫ pullback.fst f e) := hs.symm ▸ ‹Etale q›
  have : Etale (pullback.lift q h w) := Etale.of_comp _ (pullback.fst f e)
  have := respectsLeft_etale_of_isLocalAtSource (P := P)
  simpa using RespectsLeft.precomp (Q := @Etale) _ ‹Etale (pullback.lift q h w)› _
    (of_isPullback_of_etale_of_isLocalAtTarget (.of_hasPullback f e) hf)

/-- Geometric fibres of `e : V ⟶ Y` of cardinality at most `d`: for every field `Ω` in the universe
of the schemes and every `Ω`-point `y` of `Y`, the `Ω`-points of `V` over `y` are at most `d`. -/
private def BoundedGeometricFibers {V Y : Scheme.{u}} (e : V ⟶ Y) (d : ℕ) : Prop :=
  ∀ (Ω : Type u) [Field Ω] (y : Spec (.of Ω) ⟶ Y),
    Finite {v : Spec (.of Ω) ⟶ V // v ≫ e = y} ∧
      Nat.card {v : Spec (.of Ω) ⟶ V // v ≫ e = y} ≤ d

/-- A standard étale morphism of affine schemes has bounded geometric fibres: a point over a field
`Ω` is a root in `Ω` of the monic polynomial of a standard étale presentation. -/
private lemma boundedGeometricFibers_of_isStandardEtale {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.IsStandardEtale R S] :
    ∃ d, BoundedGeometricFibers (Spec.algebraMap R S) d := by
  have Q : StandardEtalePresentation R S := Nonempty.some inferInstance
  refine ⟨Q.P.f.natDegree, fun Ω _ y ↦ ?_⟩
  classical
  obtain ⟨φ, rfl⟩ := Spec.map_surjective y
  algebraize [φ.hom]
  have hφ : Spec.map φ = Spec.algebraMap R Ω := by
    rw [Spec.algebraMap, RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom]
  rw [hφ]
  let p : Polynomial Ω := Q.P.f.map φ.hom
  have hp : p ≠ 0 := (Q.P.monic_f.map φ.hom).ne_zero
  let evalX (v : {v : Spec (.of Ω) ⟶ Spec (.of S) //
      v ≫ Spec.algebraMap R S = Spec.algebraMap R Ω}) : p.roots.toFinset :=
    ⟨Spec.homEquivAlgHom v Q.x, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr (by
      have hx : Polynomial.aeval (Spec.homEquivAlgHom v Q.x) Q.P.f = 0 := by
        rw [Polynomial.aeval_algHom_apply, Q.hasMap.1, map_zero]
      simpa [p, Polynomial.aeval_def, Polynomial.eval_map, RingHom.algebraMap_toAlgebra] using hx))⟩
  have hinj : Function.Injective evalX := fun v₁ v₂ h ↦
    Spec.homEquivAlgHom.injective (Q.hom_ext (congrArg Subtype.val h))
  refine ⟨Finite.of_injective evalX hinj, (Nat.card_le_card_of_injective evalX hinj).trans ?_⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  exact (Multiset.toFinset_card_le p.roots).trans
    ((Polynomial.card_roots' p).trans Polynomial.natDegree_map_le)

/-- Off the diagonal of `V ×_O V`, the second projection to `V` has geometric fibres bounded by one
less than those of `e' : V ⟶ O`: the point of the diagonal is missing from each fibre. -/
private lemma boundedGeometricFibers_compl_diagonal {V O : Scheme.{u}} (e' : V ⟶ O)
    {d : ℕ} (hb : BoundedGeometricFibers e' (d + 1))
    (W₂ : (pullback e' e').Opens)
    (hW₂ : (W₂ : Set ↑(pullback e' e')) = (Set.range (pullback.diagonal e'))ᶜ) :
    BoundedGeometricFibers (W₂.ι ≫ pullback.snd e' e') d := by
  intro Ω _ y
  obtain ⟨hfin, hcard⟩ := hb Ω (y ≫ e')
  let y₀ : {v : Spec (.of Ω) ⟶ V // v ≫ e' = y ≫ e'} := ⟨y, rfl⟩
  -- A point of `W₂` over `y` is sent to its first projection, a point of `V` over `y ≫ e'`
  -- other than `y`.
  let φ : {w : Spec (.of Ω) ⟶ W₂.toScheme // w ≫ (W₂.ι ≫ pullback.snd e' e') = y} →
      {v : {v : Spec (.of Ω) ⟶ V // v ≫ e' = y ≫ e'} // v ≠ y₀} := fun w ↦
    ⟨⟨w.val ≫ W₂.ι ≫ pullback.fst e' e', by
        simp only [Category.assoc, pullback.condition, ← w.property]⟩,
      fun heq ↦ by
        have hw : w.val ≫ W₂.ι = y ≫ pullback.diagonal e' := by
          apply pullback.hom_ext
          · have h₁ : w.val ≫ W₂.ι ≫ pullback.fst e' e' = y := congrArg Subtype.val heq
            simpa using h₁
          · simpa using w.property
        have hmem : W₂.ι (w.val default) ∈ (W₂ : Set ↑(pullback e' e')) :=
          W₂.range_ι ▸ Set.mem_range_self (w.val default)
        rw [hW₂] at hmem
        exact hmem ⟨y default, by
          simpa only [← Scheme.Hom.comp_apply] using
            congrArg (fun k : Spec (.of Ω) ⟶ pullback e' e' ↦ k default) hw.symm⟩⟩
  have hinj : Function.Injective φ := by
    intro w₁ w₂ h
    ext1
    refine (cancel_mono W₂.ι).1 (pullback.hom_ext ?_ ?_)
    · simpa only [Category.assoc] using congrArg (fun z ↦ z.val.val) h
    · simpa only [Category.assoc] using w₁.property.trans w₂.property.symm
  let _ := Fintype.ofFinite {v : Spec (.of Ω) ⟶ V // v ≫ e' = y ≫ e'}
  classical
  refine ⟨Finite.of_injective φ hinj, (Nat.card_le_card_of_injective φ hinj).trans ?_⟩
  have hsub : Fintype.card {v : {v : Spec (.of Ω) ⟶ V // v ≫ e' = y ≫ e'} // v ≠ y₀} =
      (Finset.univ.erase y₀).card :=
    Fintype.card_of_subtype (Finset.univ.erase y₀) (by simp)
  have herase : (Finset.univ.erase y₀).card + 1 =
      Fintype.card {v : Spec (.of Ω) ⟶ V // v ≫ e' = y ≫ e'} := by
    simpa only [Finset.card_univ] using Finset.card_erase_add_one (Finset.mem_univ y₀)
  rw [Nat.card_eq_fintype_card] at hcard ⊢
  omega

/-- An étale separated morphism `e : V ⟶ Y` with geometric fibres bounded by `d` factors through
its open image `O ⊆ Y` as an étale, separated, surjective morphism `e' : V ⟶ O` with the same
bound. -/
private lemma exists_etale_surjective_factorization {V Y : Scheme.{u}} (e : V ⟶ Y)
    [Etale e] [IsSeparated e] {d : ℕ} (hb : BoundedGeometricFibers e d) :
    ∃ (O : Y.Opens) (e' : V ⟶ O.toScheme),
      Etale e' ∧ IsSeparated e' ∧ Surjective e' ∧ e' ≫ O.ι = e ∧ BoundedGeometricFibers e' d := by
  let O : Y.Opens := ⟨Set.range e, e.isOpenMap.isOpen_range⟩
  have hO : Set.range e ⊆ Set.range O.ι := O.range_ι.ge
  let e' : V ⟶ O.toScheme := IsOpenImmersion.lift O.ι e hO
  have he' : e' ≫ O.ι = e := IsOpenImmersion.lift_fac O.ι e hO
  have : Etale (e' ≫ O.ι) := he'.symm ▸ ‹Etale e›
  have : IsSeparated (e' ≫ O.ι) := he'.symm ▸ ‹IsSeparated e›
  have hsurj : Surjective e' := ⟨fun y ↦ by
    obtain ⟨v, hv⟩ : y.val ∈ Set.range e := y.property
    refine ⟨v, O.ι.isOpenEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, he', hv]
    exact (O.ι_apply y).symm⟩
  refine ⟨O, e', Etale.of_comp e' O.ι, IsSeparated.of_comp e' O.ι, hsurj, he', fun Ω _ y ↦ ?_⟩
  obtain ⟨hfin, hcard⟩ := hb Ω (y ≫ O.ι)
  let ψ : {v : Spec (.of Ω) ⟶ V // v ≫ e' = y} → {v : Spec (.of Ω) ⟶ V // v ≫ e = y ≫ O.ι} :=
    fun v ↦ ⟨v.val, by rw [← he', ← Category.assoc, v.property]⟩
  have hinj : Function.Injective ψ := fun _ _ h ↦ Subtype.ext (congrArg (fun z ↦ z.val) h)
  exact ⟨Finite.of_injective ψ hinj, (Nat.card_le_card_of_injective ψ hinj).trans hcard⟩

/-- Postcomposition with an étale separated morphism with bounded geometric fibres, by induction on
the bound `d`. -/
private lemma comp_of_boundedGeometricFibers [IsZariskiLocalAtSource P]
    [P.IsLocalAtTarget Scheme.etalePrecoverage] [P.RespectsRight @IsOpenImmersion] :
    ∀ (d : ℕ) {U V Y : Scheme.{u}} (h : U ⟶ V) (e : V ⟶ Y) [Etale e] [IsSeparated e],
      BoundedGeometricFibers e d → P h → P (h ≫ e)
  | 0, U, V, _, h, e, _, _, hb, _ => by
      -- A bound `0` forces `V`, hence `U`, to be empty.
      have : IsEmpty V := ⟨fun v ↦ by
        obtain ⟨hfin, hle⟩ := hb (V.residueField v) (V.fromSpecResidueField v ≫ e)
        have := @Nat.card_pos _ ⟨⟨V.fromSpecResidueField v, rfl⟩⟩ hfin
        omega⟩
      have : IsEmpty U := Function.isEmpty h.base
      exact of_isEmpty_of_isLocalAtSource_precoverage @IsOpenImmersion (h ≫ e)
  | d + 1, _, V, _, h, e, _, _, hb, hh => by
      obtain ⟨O, e', _, _, hsurj, he', hb'⟩ := exists_etale_surjective_factorization e hb
      have : P.IsLocalAtTarget (Scheme.precoverage @Etale) := Scheme.etalePrecoverage.eq_def ▸ ‹_›
      rw [← he', ← Category.assoc]
      refine RespectsRight.postcomp (Q := @IsOpenImmersion) O.ι inferInstance (h ≫ e') ?_
      -- Check `h ≫ e'` after base change along the étale covering `e'`.
      refine IsLocalAtTarget.of_forall_pullbackSnd
        ((Scheme.singleton_mem_precoverage_iff (P := @Etale) e').2 ⟨hsurj.surj, inferInstance⟩) ?_
      rintro _ _ _ ⟨⟩
      -- The diagonal of `e'` is an open immersion with closed image; `W₂` is its complement.
      let Δ : V ⟶ pullback e' e' := pullback.diagonal e'
      let W₂ : (pullback e' e').Opens := ⟨(Set.range Δ)ᶜ, Δ.isClosedMap.isClosed_range.isOpen_compl⟩
      let q : pullback (h ≫ e') e' ⟶ pullback e' e' :=
        pullback.map (h ≫ e') e' e' e' h (𝟙 V) (𝟙 O.toScheme) (by simp) (by simp)
      refine of_isPullback_pair_of_isLocalAtSource_precoverage (Q := @IsOpenImmersion)
        (e₁ := Δ) (e₂ := W₂.ι) inferInstance inferInstance
        (fun z ↦ (em (z ∈ Set.range Δ)).imp_right fun hz ↦ W₂.range_ι.ge hz)
        (.of_hasPullback q Δ) (.of_hasPullback q W₂.ι) ?_ ?_
      · -- Over the diagonal, the base change is a base change of `h`.
        have sq₁ := (pullback_lift_diagonal_isPullback h e').flip
        rw [← P.cancel_left_of_respectsIso sq₁.isoPullback.hom, ← Category.assoc,
          sq₁.isoPullback_hom_fst]
        simpa using hh
      · -- Off the diagonal, the base change is `h` base changed, followed by a morphism with
        -- smaller geometric fibres.
        have sq_q : IsPullback q (pullback.fst (h ≫ e') e') (pullback.fst e' e') h :=
          IsPullback.of_right (by simpa [q] using (IsPullback.of_hasPullback (h ≫ e') e').flip)
            (by simp [q]) (IsPullback.of_hasPullback e' e').flip
        have sq₂ : IsPullback (pullback.fst q W₂.ι ≫ pullback.fst (h ≫ e') e')
            (pullback.snd q W₂.ι) h (W₂.ι ≫ pullback.fst e' e') :=
          ((IsPullback.of_hasPullback q W₂.ι).flip.paste_vert sq_q).flip
        have hfac₂ : pullback.fst q W₂.ι ≫ pullback.snd (h ≫ e') e' =
            pullback.snd q W₂.ι ≫ (W₂.ι ≫ pullback.snd e' e') := by
          have hqsnd : q ≫ pullback.snd e' e' = pullback.snd (h ≫ e') e' := by simp [q]
          rw [← hqsnd, ← Category.assoc, pullback.condition, Category.assoc]
        rw [hfac₂]
        exact comp_of_boundedGeometricFibers d (pullback.snd q W₂.ι)
          (W₂.ι ≫ pullback.snd e' e') (boundedGeometricFibers_compl_diagonal e' hb' W₂ rfl)
          (of_isPullback_of_etale_of_isLocalAtTarget sq₂ hh)

/-- Around every point of the source of an étale morphism `e : V ⟶ Y` there are open subschemes of
`V` and `Y` between which `e` restricts to a standard étale morphism of affine schemes, which is
separated with bounded geometric fibres. -/
private lemma exists_standardEtale_open_nhds {V Y : Scheme.{u}} (e : V ⟶ Y) [Etale e] (v : V) :
    ∃ (W_V W_Y : Scheme.{u}) (jV : W_V ⟶ V) (_ : IsOpenImmersion jV) (jY : W_Y ⟶ Y)
      (e₀ : W_V ⟶ W_Y) (d : ℕ),
      IsOpenImmersion jY ∧ Etale e₀ ∧ IsSeparated e₀ ∧
        v ∈ jV.opensRange ∧ jV ≫ e = e₀ ≫ jY ∧ BoundedGeometricFibers e₀ d := by
  obtain ⟨_, ⟨U_Y, hUY, rfl⟩, hvY, -⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (e v)) isOpen_univ
  obtain ⟨_, ⟨U_V, hUV, rfl⟩, hvV, hle : U_V ≤ e ⁻¹ᵁ U_Y⟩ :=
    V.isBasis_affineOpens.exists_subset_of_mem_open hvY (e ⁻¹ᵁ U_Y).is_open'
  replace hUY : IsAffineOpen U_Y := hUY
  replace hUV : IsAffineOpen U_V := hUV
  have het : (e.appLE U_Y U_V hle).hom.Etale := e.etale_appLE hUY hUV hle
  algebraize [(e.appLE U_Y U_V hle).hom]
  have : Algebra.Etale Γ(Y, U_Y) Γ(V, U_V) := RingHom.etale_algebraMap.mp het
  have : Algebra.IsEtaleAt Γ(Y, U_Y) (hUV.primeIdealOf ⟨v, hvV⟩).asIdeal :=
    Algebra.FormallyEtale.comp Γ(Y, U_Y) Γ(V, U_V)
      (Localization.AtPrime (hUV.primeIdealOf ⟨v, hvV⟩).asIdeal)
  obtain ⟨g, hg, _⟩ := Algebra.IsEtaleAt.exists_isStandardEtale
    (R := Γ(Y, U_Y)) (hUV.primeIdealOf ⟨v, hvV⟩).asIdeal
  let jg : Spec (.of (Localization.Away g)) ⟶ Spec Γ(V, U_V) :=
    Spec.algebraMap Γ(V, U_V) (Localization.Away g)
  have : IsOpenImmersion jg :=
    inferInstanceAs (IsOpenImmersion (Spec.algebraMap Γ(V, U_V) (Localization.Away g)))
  let jV : Spec (.of (Localization.Away g)) ⟶ V := jg ≫ hUV.fromSpec
  have hjV_mem : v ∈ jV.opensRange := by
    obtain ⟨z, hz⟩ : hUV.primeIdealOf ⟨v, hvV⟩ ∈ jg.opensRange := by
      rw [Scheme.Hom.opensRange_localizationAway]; exact hg
    exact ⟨z, by rw [Scheme.Hom.comp_apply, hz, hUV.fromSpec_primeIdealOf]⟩
  let e₀ : Spec (.of (Localization.Away g)) ⟶ Spec Γ(Y, U_Y) :=
    Spec.algebraMap Γ(Y, U_Y) (Localization.Away g)
  have he₀ : Etale e₀ :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.etale_algebraMap.mpr inferInstance)
  obtain ⟨d, hd⟩ := boundedGeometricFibers_of_isStandardEtale
    (R := Γ(Y, U_Y)) (S := Localization.Away g)
  have hcomm : jV ≫ e = e₀ ≫ hUY.fromSpec := by
    rw [Category.assoc, ← IsAffineOpen.SpecMap_appLE_fromSpec e hUY hUV hle, ← Category.assoc]
    congr 1
    -- `algebraMap Γ(Y, U_Y) (Localization.Away g)` factors through `Γ(V, U_V)` by the scalar tower.
    dsimp only [jg, e₀]
    rw [← Spec.map_comp, Spec.algebraMap,
      IsScalarTower.algebraMap_eq Γ(Y, U_Y) Γ(V, U_V) (Localization.Away g),
      CommRingCat.ofHom_comp (algebraMap Γ(Y, U_Y) Γ(V, U_V)), RingHom.algebraMap_toAlgebra,
      CommRingCat.ofHom_hom]
  exact ⟨_, _, jV, inferInstance, hUY.fromSpec, e₀, d, inferInstance, he₀, inferInstance,
    hjV_mem, hcomm, hd⟩

/-- **Stacks, Lemma 35.32.6 (04R2), postcomposition with étale morphisms.** If `P` is local at the
source for the Zariski precoverage, local at the target for the étale precoverage, and stable under
postcomposition with open immersions, then `P` is stable under postcomposition with étale
morphisms. -/
@[stacks 04R2 "postcomposition with étale morphisms"]
theorem respectsRight_etale_of_isLocal [IsZariskiLocalAtSource P]
    [P.IsLocalAtTarget Scheme.etalePrecoverage] [P.RespectsRight @IsOpenImmersion] :
    P.RespectsRight @Etale where
  postcomp {U _ _} e _ h hh := by
    -- Locally on `U`, the composite is a base change of `h` followed by a standard étale
    -- morphism and an open immersion.
    have hloc : ∀ u : U, ∃ (W_U : Scheme.{u}) (p : W_U ⟶ U),
        IsOpenImmersion p ∧ u ∈ Set.range p ∧ P (p ≫ h ≫ e) := fun u ↦ by
      obtain ⟨_, _, jV, _, jY, e₀, d, _, _, _, hjV_mem, hcomm, hd⟩ :=
        exists_standardEtale_open_nhds e (h u)
      refine ⟨pullback h jV, pullback.fst h jV, inferInstance, ?_, ?_⟩
      · simpa [← Scheme.Hom.coe_opensRange, Scheme.Hom.opensRange_pullbackFst] using hjV_mem
      · rw [← Category.assoc, pullback.condition, Category.assoc, hcomm, ← Category.assoc]
        exact RespectsRight.postcomp (Q := @IsOpenImmersion) jY inferInstance _
          (comp_of_boundedGeometricFibers d (pullback.snd h jV) e₀ hd
            (of_isPullback_of_etale_of_isLocalAtTarget (.of_hasPullback h jV) hh))
    choose W_U p _ hmem hP using hloc
    exact IsZariskiLocalAtSource.of_openCover
      (Scheme.Cover.mkOfCovers U W_U p fun u ↦ ⟨u, hmem u⟩) hP

/-- **Stacks, Lemma 35.32.6 (04R2), composition with étale morphisms.** If `P` is local at the
source and at the target for the étale precoverage and stable under postcomposition with open
immersions, then `P` is stable under precomposition and postcomposition with étale morphisms. -/
@[stacks 04R2]
theorem respects_etale_of_isLocal [P.IsLocalAtSource Scheme.etalePrecoverage]
    [P.IsLocalAtTarget Scheme.etalePrecoverage] [P.RespectsRight @IsOpenImmersion] :
    P.Respects @Etale :=
  have : IsZariskiLocalAtSource P :=
    IsLocalAtSource.of_le Scheme.zariskiPrecoverage_le_etalePrecoverage
  { toRespectsLeft := respectsLeft_etale_of_isLocalAtSource
    toRespectsRight := respectsRight_etale_of_isLocal }

/-- **Stacks, Lemma 35.32.6 (04R2), descent from an étale square.** Let `q ≫ f = h ≫ e` be a
commutative square of schemes with `q` étale and surjective and `e` étale. If `P` is local at the
source and at the target for the étale precoverage and stable under postcomposition with open
immersions, then `P h` implies `P f`. -/
@[stacks 04R2 "from the top to the bottom of an étale square"]
theorem of_etale_surjective_commSq [P.IsLocalAtSource Scheme.etalePrecoverage]
    [P.IsLocalAtTarget Scheme.etalePrecoverage] [P.RespectsRight @IsOpenImmersion]
    {U V X Y : Scheme.{u}} {f : X ⟶ Y} {h : U ⟶ V} (q : U ⟶ X) (e : V ⟶ Y)
    [Etale q] [Surjective q] [Etale e] (w : q ≫ f = h ≫ e) (hh : P h) : P f := by
  have : IsZariskiLocalAtSource P :=
    IsLocalAtSource.of_le Scheme.zariskiPrecoverage_le_etalePrecoverage
  have : P.IsLocalAtSource (Scheme.precoverage @Etale) := Scheme.etalePrecoverage.eq_def ▸ ‹_›
  have hqf : P (q ≫ f) := w ▸ (respectsRight_etale_of_isLocal (P := P)).postcomp e ‹_› h hh
  exact IsLocalAtSource.of_forall_comp
    ((Scheme.singleton_mem_precoverage_iff (P := @Etale) q).2 ⟨‹Surjective q›.surj, ‹_›⟩)
    (by rintro _ _ ⟨⟩; exact hqf)

/-- **Stacks, Lemma 35.32.6 (04R2).** Let `q ≫ f = h ≫ e` be a commutative square of schemes with
`q` étale and surjective and `e` étale. If `P` is local at the source and at the target for the
étale precoverage and stable under postcomposition with open immersions, then `P f ↔ P h`. -/
@[stacks 04R2]
theorem iff_of_etale_surjective_commSq (P : MorphismProperty Scheme.{u})
    [P.IsLocalAtSource Scheme.etalePrecoverage] [P.IsLocalAtTarget Scheme.etalePrecoverage]
    [P.RespectsRight @IsOpenImmersion] {U V X Y : Scheme.{u}} {f : X ⟶ Y} {h : U ⟶ V}
    (q : U ⟶ X) (e : V ⟶ Y) [Etale q] [Surjective q] [Etale e] (w : q ≫ f = h ≫ e) :
    P f ↔ P h :=
  ⟨of_etale_commSq q e w, of_etale_surjective_commSq q e w⟩

end CategoryTheory.MorphismProperty

/-! ### Smooth, flat, étale, unramified and locally quasi-finite morphisms, and morphisms locally of
finite presentation or type

Instance search does not apply the instances stated for a bundled `MorphismProperty` to the
predicates `@Smooth`, `@Flat`, `@Etale`, `@LocallyOfFinitePresentation` and so on, whose binders
differ, so each instance below names its property as a `MorphismProperty` first. -/

namespace AlgebraicGeometry

open MorphismProperty

/-- Locality at the source for the étale precoverage of a property which holds for étale
morphisms, is stable under composition and descends along étale surjections of the source. -/
private theorem isLocalAtSource_etalePrecoverage_of_comp_surjective
    (P : MorphismProperty Scheme.{u}) [IsZariskiLocalAtSource P] [P.IsStableUnderComposition]
    [P.HasOfPrecompProperty (@Surjective ⊓ @Etale)]
    (hP : (@Etale : MorphismProperty Scheme.{u}) ≤ P) : P.IsLocalAtSource Scheme.etalePrecoverage :=
  let E : MorphismProperty Scheme.{u} := @Etale
  have : IsZariskiLocalAtSource E := HasRingHomProperty.instIsZariskiLocalAtSource
  have : P.RespectsLeft E := ⟨fun g hg f hf ↦ P.comp_mem g f (hP _ _ g hg) hf⟩
  -- `Scheme.etalePrecoverage` is defined as `Scheme.precoverage @Etale`.
  Scheme.etalePrecoverage.eq_def ▸ isLocalAtSource_precoverage_of_comp_surjective (Q := E)

/-- Smoothness is local at the source for the étale precoverage: it descends along étale
surjections of the source, through local finite presentation. -/
instance Smooth.isLocalAtSource_etalePrecoverage :
    IsLocalAtSource @Smooth.{u} Scheme.etalePrecoverage :=
  let S : MorphismProperty Scheme.{u} := @Smooth
  have : IsZariskiLocalAtSource S := HasRingHomProperty.instIsZariskiLocalAtSource
  have : S.HasOfPrecompProperty (@Surjective ⊓ @Etale) :=
    ⟨fun g f ⟨_, (_ : Etale g)⟩ (_ : Smooth (g ≫ f)) ↦
      have : LocallyOfFinitePresentation f := .of_comp_surjective g f
      Smooth.of_comp_surjective g f⟩
  isLocalAtSource_etalePrecoverage_of_comp_surjective S fun _ _ f (_ : Etale f) ↦ inferInstance

/-- Smoothness is local at the target for the étale precoverage, by fpqc descent. -/
instance Smooth.isLocalAtTarget_etalePrecoverage :
    IsLocalAtTarget @Smooth.{u} Scheme.etalePrecoverage :=
  let S : MorphismProperty Scheme.{u} := @Smooth
  have : IsZariskiLocalAtTarget S := HasRingHomProperty.instIsZariskiLocalAtTarget _
  have : S.DescendsAlong (@Surjective ⊓ @Flat ⊓ @QuasiCompact) := inferInstance
  have := descendsAlong_surjective_inf_flat_inf_locallyOfFinitePresentation S
  have := descendsAlong_surjective_inf_etale S
  have : S.IsStableUnderBaseChangeAgainst @Etale := ⟨fun _ _ _ _ ↦ inferInstance⟩
  isLocalAtTarget_etalePrecoverage_of_descendsAlong S

/-- Smoothness is stable under postcomposition with open immersions. -/
instance Smooth.respectsRight_isOpenImmersion :
    RespectsRight @Smooth.{u} @IsOpenImmersion :=
  Respects.toRespectsRight

/-- Étaleness is local at the source for the étale precoverage: it descends along étale surjections
of the source, through local finite presentation. -/
instance Etale.isLocalAtSource_etalePrecoverage :
    IsLocalAtSource @Etale.{u} Scheme.etalePrecoverage :=
  let E : MorphismProperty Scheme.{u} := @Etale
  have : IsZariskiLocalAtSource E := HasRingHomProperty.instIsZariskiLocalAtSource
  have : E.IsStableUnderComposition := IsMultiplicative.toIsStableUnderComposition
  have : E.HasOfPrecompProperty (@Surjective ⊓ @Etale) :=
    ⟨fun g f ⟨_, (_ : Etale g)⟩ (_ : Etale (g ≫ f)) ↦
      have : LocallyOfFinitePresentation f := .of_comp_surjective g f
      Etale.of_comp_surjective g f⟩
  isLocalAtSource_etalePrecoverage_of_comp_surjective E le_rfl

/-- Étaleness is local at the target for the étale precoverage, by fpqc descent. -/
instance Etale.isLocalAtTarget_etalePrecoverage :
    IsLocalAtTarget @Etale.{u} Scheme.etalePrecoverage :=
  let E : MorphismProperty Scheme.{u} := @Etale
  have : IsZariskiLocalAtTarget E := HasRingHomProperty.instIsZariskiLocalAtTarget _
  have : E.DescendsAlong (@Surjective ⊓ @Flat ⊓ @QuasiCompact) := inferInstance
  have := descendsAlong_surjective_inf_flat_inf_locallyOfFinitePresentation E
  have := descendsAlong_surjective_inf_etale E
  have : E.IsStableUnderBaseChangeAgainst @Etale := ⟨fun _ _ _ _ ↦ inferInstance⟩
  isLocalAtTarget_etalePrecoverage_of_descendsAlong E

/-- Étaleness is stable under precomposition and postcomposition with open immersions. -/
instance Etale.respects_isOpenImmersion : Respects @Etale.{u} @IsOpenImmersion :=
  let E : MorphismProperty Scheme.{u} := @Etale
  have : IsZariskiLocalAtSource E := HasRingHomProperty.instIsZariskiLocalAtSource
  { toRespectsLeft := inferInstanceAs (E.RespectsLeft @IsOpenImmersion)
    postcomp _ _ _ _ := inferInstance }

/-- Étaleness is stable under postcomposition with open immersions. -/
instance Etale.respectsRight_isOpenImmersion :
    RespectsRight @Etale.{u} @IsOpenImmersion :=
  Respects.toRespectsRight

/-- Flatness is local at the source for the étale precoverage: it descends along flat surjections
of the source. -/
instance Flat.isLocalAtSource_etalePrecoverage :
    IsLocalAtSource @Flat.{u} Scheme.etalePrecoverage :=
  let F : MorphismProperty Scheme.{u} := @Flat
  have : IsZariskiLocalAtSource F := HasRingHomProperty.instIsZariskiLocalAtSource
  have : F.HasOfPrecompProperty (@Surjective ⊓ @Etale) :=
    ⟨fun g f ⟨_, (_ : Etale g)⟩ (_ : Flat (g ≫ f)) ↦ Flat.of_comp_surjective g f⟩
  isLocalAtSource_etalePrecoverage_of_comp_surjective F fun _ _ f (_ : Etale f) ↦ inferInstance

/-- Flatness is local at the target for the étale precoverage, by fppf descent. -/
instance Flat.isLocalAtTarget_etalePrecoverage :
    IsLocalAtTarget @Flat.{u} Scheme.etalePrecoverage :=
  let F : MorphismProperty Scheme.{u} := @Flat
  have : IsZariskiLocalAtTarget F := HasRingHomProperty.instIsZariskiLocalAtTarget _
  have : F.DescendsAlong (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) :=
    Flat.descendsAlong_surjective_inf_flat_inf_locallyOfFinitePresentation
  have := descendsAlong_surjective_inf_etale F
  have : F.IsStableUnderBaseChangeAgainst @Etale := ⟨fun _ _ _ _ ↦ inferInstance⟩
  isLocalAtTarget_etalePrecoverage_of_descendsAlong F

/-- Flatness is stable under postcomposition with open immersions. -/
instance Flat.respectsRight_isOpenImmersion :
    RespectsRight @Flat.{u} @IsOpenImmersion :=
  Respects.toRespectsRight

/-- Being locally of finite presentation is local at the source for the étale precoverage: it
descends along smooth surjections of the source. -/
instance LocallyOfFinitePresentation.isLocalAtSource_etalePrecoverage :
    IsLocalAtSource @LocallyOfFinitePresentation.{u} Scheme.etalePrecoverage :=
  let L : MorphismProperty Scheme.{u} := @LocallyOfFinitePresentation
  have : IsZariskiLocalAtSource L := HasRingHomProperty.instIsZariskiLocalAtSource
  have : L.HasOfPrecompProperty (@Surjective ⊓ @Etale) :=
    ⟨fun g f ⟨_, (_ : Etale g)⟩ (_ : LocallyOfFinitePresentation (g ≫ f)) ↦
      LocallyOfFinitePresentation.of_comp_surjective g f⟩
  isLocalAtSource_etalePrecoverage_of_comp_surjective L fun _ _ f (_ : Etale f) ↦ inferInstance

/-- Being locally of finite presentation is local at the target for the étale precoverage, by fppf
descent. -/
instance LocallyOfFinitePresentation.isLocalAtTarget_etalePrecoverage :
    IsLocalAtTarget @LocallyOfFinitePresentation.{u} Scheme.etalePrecoverage :=
  let L : MorphismProperty Scheme.{u} := @LocallyOfFinitePresentation
  have : IsZariskiLocalAtTarget L := HasRingHomProperty.instIsZariskiLocalAtTarget _
  have : L.DescendsAlong (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) :=
    LocallyOfFinitePresentation.descendsAlong_surjective_inf_flat_inf_locallyOfFinitePresentation
  have := descendsAlong_surjective_inf_etale L
  have : L.IsStableUnderBaseChangeAgainst @Etale := ⟨fun _ _ _ _ ↦ inferInstance⟩
  isLocalAtTarget_etalePrecoverage_of_descendsAlong L

/-- Being locally of finite presentation is stable under precomposition and postcomposition with
open immersions. -/
instance LocallyOfFinitePresentation.respects_isOpenImmersion :
    Respects @LocallyOfFinitePresentation.{u} @IsOpenImmersion :=
  let L : MorphismProperty Scheme.{u} := @LocallyOfFinitePresentation
  have : IsZariskiLocalAtSource L := HasRingHomProperty.instIsZariskiLocalAtSource
  { toRespectsLeft := inferInstanceAs (L.RespectsLeft @IsOpenImmersion)
    postcomp _ _ _ _ := inferInstance }

/-- Being locally of finite presentation is stable under postcomposition with open immersions. -/
instance LocallyOfFinitePresentation.respectsRight_isOpenImmersion :
    RespectsRight @LocallyOfFinitePresentation.{u} @IsOpenImmersion :=
  Respects.toRespectsRight

/-- Being locally of finite type is local at the source for the étale precoverage: it descends along
smooth surjections of the source. -/
instance LocallyOfFiniteType.isLocalAtSource_etalePrecoverage :
    IsLocalAtSource @LocallyOfFiniteType.{u} Scheme.etalePrecoverage :=
  let L : MorphismProperty Scheme.{u} := @LocallyOfFiniteType
  have : IsZariskiLocalAtSource L := HasRingHomProperty.instIsZariskiLocalAtSource
  have : L.HasOfPrecompProperty (@Surjective ⊓ @Etale) :=
    ⟨fun g f ⟨_, (_ : Etale g)⟩ (_ : LocallyOfFiniteType (g ≫ f)) ↦
      LocallyOfFiniteType.of_comp_surjective g f⟩
  isLocalAtSource_etalePrecoverage_of_comp_surjective L fun _ _ f (_ : Etale f) ↦ inferInstance

/-- Being locally of finite type is local at the target for the étale precoverage, by fpqc
descent. -/
instance LocallyOfFiniteType.isLocalAtTarget_etalePrecoverage :
    IsLocalAtTarget @LocallyOfFiniteType.{u} Scheme.etalePrecoverage :=
  let L : MorphismProperty Scheme.{u} := @LocallyOfFiniteType
  have : IsZariskiLocalAtTarget L := HasRingHomProperty.instIsZariskiLocalAtTarget _
  have : L.DescendsAlong (@Surjective ⊓ @Flat ⊓ @QuasiCompact) := inferInstance
  have := descendsAlong_surjective_inf_flat_inf_locallyOfFinitePresentation L
  have := descendsAlong_surjective_inf_etale L
  have : L.IsStableUnderBaseChangeAgainst @Etale := ⟨fun _ _ _ _ ↦ inferInstance⟩
  isLocalAtTarget_etalePrecoverage_of_descendsAlong L

/-- Being locally of finite type is stable under precomposition and postcomposition with open
immersions. -/
instance LocallyOfFiniteType.respects_isOpenImmersion :
    Respects @LocallyOfFiniteType.{u} @IsOpenImmersion :=
  let L : MorphismProperty Scheme.{u} := @LocallyOfFiniteType
  have : IsZariskiLocalAtSource L := HasRingHomProperty.instIsZariskiLocalAtSource
  { toRespectsLeft := inferInstanceAs (L.RespectsLeft @IsOpenImmersion)
    postcomp _ _ _ _ := inferInstance }

/-- Being locally of finite type is stable under postcomposition with open immersions. -/
instance LocallyOfFiniteType.respectsRight_isOpenImmersion :
    RespectsRight @LocallyOfFiniteType.{u} @IsOpenImmersion :=
  Respects.toRespectsRight

/-- Being locally quasi-finite is local at the source for the étale precoverage: it descends along
flat open surjections of the source, such as étale surjections. -/
instance LocallyQuasiFinite.isLocalAtSource_etalePrecoverage :
    IsLocalAtSource @LocallyQuasiFinite.{u} Scheme.etalePrecoverage :=
  let L : MorphismProperty Scheme.{u} := @LocallyQuasiFinite
  have : IsZariskiLocalAtSource L := HasRingHomProperty.instIsZariskiLocalAtSource
  have : L.HasOfPrecompProperty (@Surjective ⊓ @Etale) :=
    ⟨fun g f ⟨_, (_ : Etale g)⟩ (_ : LocallyQuasiFinite (g ≫ f)) ↦
      LocallyQuasiFinite.of_comp_surjective g f g.isOpenMap⟩
  isLocalAtSource_etalePrecoverage_of_comp_surjective L fun _ _ f (_ : Etale f) ↦ inferInstance

/-- Being locally quasi-finite is local at the target for the étale precoverage: it descends along
surjections. -/
instance LocallyQuasiFinite.isLocalAtTarget_etalePrecoverage :
    IsLocalAtTarget @LocallyQuasiFinite.{u} Scheme.etalePrecoverage :=
  let L : MorphismProperty Scheme.{u} := @LocallyQuasiFinite
  have : IsZariskiLocalAtTarget L := HasRingHomProperty.instIsZariskiLocalAtTarget _
  have : L.DescendsAlong @Surjective := LocallyQuasiFinite.descendsAlong_surjective
  have : L.DescendsAlong (@Surjective ⊓ @Etale) := .of_le inf_le_left
  have : L.IsStableUnderBaseChangeAgainst @Etale := ⟨fun _ _ _ _ ↦ inferInstance⟩
  isLocalAtTarget_etalePrecoverage_of_descendsAlong L

/-- Being locally quasi-finite is stable under postcomposition with open immersions. -/
instance LocallyQuasiFinite.respectsRight_isOpenImmersion :
    RespectsRight @LocallyQuasiFinite.{u} @IsOpenImmersion :=
  Respects.toRespectsRight

/-! The intersection of being locally of finite type and locally quasi-finite, which is the Stacks
Project's notion of a locally quasi-finite morphism. Instance search does not apply the instances
for `⊓` to it, so they are stated for it directly. -/

/-- Being locally of finite type and locally quasi-finite is local at the source for the étale
precoverage. -/
instance isLocalAtSource_etalePrecoverage_locallyOfFiniteType_inf_locallyQuasiFinite :
    IsLocalAtSource (@LocallyOfFiniteType.{u} ⊓ @LocallyQuasiFinite.{u}) Scheme.etalePrecoverage :=
  .inf _ _

/-- Being locally of finite type and locally quasi-finite is local at the target for the étale
precoverage. -/
instance isLocalAtTarget_etalePrecoverage_locallyOfFiniteType_inf_locallyQuasiFinite :
    IsLocalAtTarget (@LocallyOfFiniteType.{u} ⊓ @LocallyQuasiFinite.{u}) Scheme.etalePrecoverage :=
  .inf _ _

/-- Being locally of finite type and locally quasi-finite is stable under postcomposition with open
immersions. -/
instance respectsRight_isOpenImmersion_locallyOfFiniteType_inf_locallyQuasiFinite :
    RespectsRight (@LocallyOfFiniteType.{u} ⊓ @LocallyQuasiFinite.{u}) @IsOpenImmersion :=
  .inf _ _ _

end AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.Unramified

open _root_.AlgebraicGeometry MorphismProperty

/-- Unramifiedness is local at the source for the étale precoverage: it descends along étale
surjections of the source. -/
instance isLocalAtSource_etalePrecoverage :
    IsLocalAtSource @Unramified.{u} Scheme.etalePrecoverage :=
  let N : MorphismProperty Scheme.{u} := @Unramified
  have : IsZariskiLocalAtSource N := HasRingHomProperty.instIsZariskiLocalAtSource
  have : N.HasOfPrecompProperty (@Surjective ⊓ @Etale) :=
    ⟨fun g f ⟨_, (_ : Etale g)⟩ (_ : Unramified (g ≫ f)) ↦
      have : LocallyOfFiniteType f := LocallyOfFiniteType.of_comp_surjective g f
      Unramified.of_comp_surjective g f⟩
  isLocalAtSource_etalePrecoverage_of_comp_surjective N fun _ _ f (_ : Etale f) ↦ inferInstance

/-- Unramifiedness is local at the target for the étale precoverage, by fpqc descent. -/
instance isLocalAtTarget_etalePrecoverage :
    IsLocalAtTarget @Unramified.{u} Scheme.etalePrecoverage :=
  let N : MorphismProperty Scheme.{u} := @Unramified
  have : IsZariskiLocalAtTarget N := HasRingHomProperty.instIsZariskiLocalAtTarget _
  have : N.DescendsAlong (@Surjective ⊓ @Flat ⊓ @QuasiCompact) := inferInstance
  have := descendsAlong_surjective_inf_flat_inf_locallyOfFinitePresentation N
  have := descendsAlong_surjective_inf_etale N
  have : N.IsStableUnderBaseChangeAgainst @Etale := ⟨fun _ _ _ _ ↦ inferInstance⟩
  isLocalAtTarget_etalePrecoverage_of_descendsAlong N

/-- Unramifiedness is stable under postcomposition with open immersions. -/
instance respectsRight_isOpenImmersion : RespectsRight @Unramified.{u} @IsOpenImmersion :=
  ⟨fun g (_ : IsOpenImmersion g) f (_ : Unramified f) ↦ (inferInstance : Unramified (f ≫ g))⟩

end TauCeti.AlgebraicGeometry.Unramified
