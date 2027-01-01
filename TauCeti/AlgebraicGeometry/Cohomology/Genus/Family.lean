/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.BaseChange.Rank
public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.BaseChange.Universal
public import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.Cohomology.Fiber.StructureSheaf
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.FlatBaseChange
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Proper.StructureSheaf
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Spec
import TauCeti.AlgebraicGeometry.Cohomology.PushforwardAcyclic.FirstCohomology
import TauCeti.AlgebraicGeometry.Descent.QuasiCompact

/-!
# The genus of a morphism

A morphism `f : X ⟶ S` **has genus `g`** (`AlgebraicGeometry.Scheme.Hom.HasGenus`) if
`R¹ f_* 𝒪_X` is a vector bundle of rank `g` and its formation commutes with every base change
`S' ⟶ S`. The predicate is stable under base change (`HasGenus.of_isPullback`), and on every fibre
of a morphism of genus `g` the finrank of `H¹(X_s, 𝒪)` over `κ(s)` is `g`
(`HasGenus.fiberCohomologyFinrank_eq`). A quasi-compact quasi-separated scheme `X` over a field `k`
with finite-dimensional `H¹(X, 𝒪_X)` has genus `g` over `Spec k` exactly when its genus
`X.genus k = dim_k H¹(X, 𝒪_X)` is `g` (`AlgebraicGeometry.Scheme.hasGenus_iff_genus_eq`); in
particular a proper scheme over `k` has genus `X.genus k`
(`AlgebraicGeometry.Scheme.hasGenus_genus`).
A contraction `c : C ⟶ D` with `R¹ c_* 𝒪_C = 0` preserves the genus, if the formation of the first
direct images of `𝒪_D` and of `𝒪_C` on `S` commutes with every base change (`hasGenus_comp_iff`).

For a proper flat morphism to a locally Noetherian scheme whose fibres have `H²(X_s, 𝒪) = 0` and
`dim_{κ(s)} H⁰(X_s, 𝒪) = 1`, the following are equivalent:

* `f` has genus `g`;
* `dim_{κ(s)} H¹(X_s, 𝒪) = g` for every point `s` of `S`
  (`hasGenus_iff_forall_fiberCohomologyFinrank_eq`);
* `dim_Ω H¹(Y, 𝒪_Y) = g` for every geometric fibre `Y = X ×_S Spec Ω`
  (`hasGenus_iff_forall_finrank_cohomology_geometricFiber_eq`);
* `dim_Ω H⁰(Y, 𝒪_Y) - dim_Ω H¹(Y, 𝒪_Y) = 1 - g` for every geometric fibre `Y`
  (`hasGenus_iff_forall_eulerCharBelow_geometricFiber_eq`).

The left side of the last form is the Euler characteristic truncated below degree two. It is the
full Euler characteristic `χ(Y, 𝒪_Y)` if the cohomology of `𝒪_Y` vanishes in every degree at least
two, for instance if `Y` is a curve. The hypothesis on `H⁰` cannot be dropped from this form: two
disjoint projective lines over a field have genus `0` and `χ = 2`.

Under the same hypotheses the genus can be tested after a surjective base change
(`hasGenus_iff_of_isPullback_of_surjective`), and `f` has a genus if the base is preconnected
(`exists_hasGenus`). The two hypotheses on the fibres hold for families of curves with
geometrically reduced and geometrically connected fibres; see
`TauCeti.AlgebraicGeometry.Curves.Genus.Family` for the statements over a locally Noetherian base.
If the base change of a morphism to a locally Noetherian scheme is proper and flat, then it has
genus `g` as soon as the fibres over the image satisfy these hypotheses and have
`dim_{κ(s)} H¹(X_s, 𝒪) = g`
(`hasGenus_of_isPullback_of_forall_fiberCohomologyFinrank_eq`).

## References

* [The Stacks Project, Lemma 0E1J](https://stacks.math.columbia.edu/tag/0E1J) and
  [Lemma 0E6K](https://stacks.math.columbia.edu/tag/0E6K): for a proper flat family whose fibres
  have dimension one and satisfy `H⁰(X_s, 𝒪) = κ(s)`, the genus of the fibres is locally constant
  on the base, and the family has genus `g` exactly when its geometric fibres do. There having
  genus `g` includes these conditions on the fibres; `HasGenus` does not ask them, and here they
  appear, weakened to `H²(X_s, 𝒪) = 0` and `dim H⁰(X_s, 𝒪) = 1`, as hypotheses of the theorems.
-/

public section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}}

/-- A morphism `f : X ⟶ S` **has genus `g`** if `R¹ f_* 𝒪_X` is a vector bundle of rank `g` and its
formation commutes with every base change `S' ⟶ S`. -/
@[mk_iff]
structure HasGenus (f : X ⟶ S) (g : ℕ) : Prop where
  /-- `R¹ f_* 𝒪_X` is a vector bundle of rank `g`. -/
  isVectorBundleOfRank :
    isVectorBundleOfRank S g ((f.higherDirectImage 1).obj (InvertibleSheaf.trivial X).obj)
  /-- The formation of `R¹ f_* 𝒪_X` commutes with every base change. -/
  commutesWithBaseChange :
    f.HigherDirectImageCommutesWithBaseChange (InvertibleSheaf.trivial X).obj 1

namespace HasGenus

variable {f : X ⟶ S} {g : ℕ}

/-- On every fibre of a morphism of genus `g`, the finrank of `H¹(X_s, 𝒪)` over `κ(s)` is `g`. -/
theorem fiberCohomologyFinrank_eq (h : f.HasGenus g) (s : S) :
    fiberCohomologyFinrank (InvertibleSheaf.trivial X).obj f 1 s = g := by
  obtain ⟨hf, hr⟩ := isVectorBundleOfRank_iff.1 h.isVectorBundleOfRank
  exact (f.rank_higherDirectImage_eq_fiberCohomologyFinrank _ 1 s hf
    (h.commutesWithBaseChange.isIso
      (IsPullback.of_hasPullback f (S.fromSpecResidueField s)))).symm.trans
    ((FiniteLocallyFreeSheaf.isConstantRank_iff _ g).1 hr s)

/-- The genus of a morphism to a nonempty scheme is unique. -/
theorem unique [Nonempty S] {g' : ℕ} (h : f.HasGenus g) (h' : f.HasGenus g') : g = g' :=
  (h.fiberCohomologyFinrank_eq (Classical.arbitrary S)).symm.trans
    (h'.fiberCohomologyFinrank_eq _)

/-- **Having genus `g` is stable under base change.** If `f` has genus `g`, so does every base
change `f'` of `f`. -/
theorem of_isPullback (h : f.HasGenus g) {S' X' : Scheme.{u}} {b : S' ⟶ S} {f' : X' ⟶ S'}
    {b' : X' ⟶ X} (H : IsPullback b' f' f b) : f'.HasGenus g := by
  have := h.commutesWithBaseChange.isIso H
  let e := InvertibleSheaf.pullbackTrivialObjIso b'
  -- `R¹ f'_* 𝒪_{X'}` is the pullback of `R¹ f_* 𝒪_X`. This is the argument of
  -- `isVectorBundleOfRank_higherDirectImage_of_isPullback` in Forgejo pull request
  -- [#22770](https://git.taucetiproject.org/TauCetiProject/TauCeti/pulls/22770), there for
  -- `R^q f_* M`, here for the structure sheaf in degree one.
  exact ⟨(Scheme.Modules.isVectorBundleOfRank S' g).prop_of_iso
    (asIso ((higherDirectImageBaseChange H.w 1).app _) ≪≫ (f'.higherDirectImage 1).mapIso e)
    (isVectorBundleOfRank_pullback b h.isVectorBundleOfRank),
    (h.commutesWithBaseChange.of_isPullback H).of_iso e⟩

/-- Having genus `g` is stable under base change, as a property of morphisms. -/
instance isStableUnderBaseChange (g : ℕ) : MorphismProperty.IsStableUnderBaseChange
    (fun _ _ f ↦ HasGenus f g : MorphismProperty Scheme.{u}) :=
  ⟨fun H h ↦ h.of_isPullback H⟩

end HasGenus

/-- **The genus along a composite.** Let `c : C ⟶ D` be an isomorphism on functions over every open
of `D` with `R¹ c_* 𝒪_C = 0`. If the formation of `R¹ p_* 𝒪_D` and of `R¹ (c ≫ p)_* 𝒪_C` commutes
with every base change `S' ⟶ S`, then `c ≫ p` has genus `g` exactly when `p : D ⟶ S` does. -/
theorem hasGenus_comp_iff {C D S : Scheme.{u}} (c : C ⟶ D) (hf : ∀ U, IsIso (c.app U))
    (hc : IsZero ((c.higherDirectImage 1).obj (InvertibleSheaf.trivial C).obj)) (p : D ⟶ S)
    (hp : p.HigherDirectImageCommutesWithBaseChange (InvertibleSheaf.trivial D).obj 1)
    (hcp : (c ≫ p).HigherDirectImageCommutesWithBaseChange (InvertibleSheaf.trivial C).obj 1)
    (g : ℕ) : (c ≫ p).HasGenus g ↔ p.HasGenus g :=
  let e := c.higherDirectImageOneTrivialCompIso hf hc p
  ⟨fun h ↦ ⟨(isVectorBundleOfRank S g).prop_of_iso e h.isVectorBundleOfRank, hp⟩,
    fun h ↦ ⟨(isVectorBundleOfRank S g).prop_of_iso e.symm h.isVectorBundleOfRank, hcp⟩⟩

/-- **The genus over a field.** Let `X` be a quasi-compact quasi-separated scheme over a field `k`
with finite-dimensional `H¹(X, 𝒪_X)`, for instance a proper one. Then `X` has genus `g` over
`Spec k` exactly when `X.genus k = dim_k H¹(X, 𝒪_X)` is `g`. -/
theorem _root_.AlgebraicGeometry.Scheme.hasGenus_iff_genus_eq (k : Type u) [Field k]
    (X : Scheme.{u}) [X.Over (Spec (.of k))] [CompactSpace X] [QuasiSeparatedSpace X]
    [FiniteDimensional k (Cohomology (InvertibleSheaf.trivial X).obj 1)] (g : ℕ) :
    (X ↘ Spec (.of k)).HasGenus g ↔ X.genus k = g := by
  let M : X.Modules := (InvertibleSheaf.trivial X).obj
  rw [Scheme.genus_def]
  refine ⟨fun h ↦ (fiberCohomologyFinrank_eq_finrank_cohomology M default 1).symm.trans
    (h.fiberCohomologyFinrank_eq _), fun h ↦ ?_⟩
  have : QuasiCompact (X ↘ Spec (.of k)) := (quasiCompact_iff_compactSpace _).mpr inferInstance
  have : QuasiSeparated (X ↘ Spec (.of k)) :=
    (quasiSeparated_iff_quasiSeparatedSpace _).mpr inferInstance
  have hf := (isFiniteLocallyFree_higherDirectImage_Spec_iff M k 1).2 ⟨inferInstance, inferInstance⟩
  -- Every base change to `Spec k` is flat.
  have hb := ((X ↘ Spec (.of k)).higherDirectImageCommutesWithBaseChange_iff M 1).2
    fun _ _ _ _ _ H ↦ H.isIso_higherDirectImageBaseChange_app 1 M
  refine ⟨isVectorBundleOfRank_iff.2 ⟨hf, (FiniteLocallyFreeSheaf.isConstantRank_iff _ g).2
    fun s ↦ ?_⟩, hb⟩
  exact (((X ↘ Spec (.of k)).rank_higherDirectImage_eq_fiberCohomologyFinrank M 1 s hf
    (hb.isIso (IsPullback.of_hasPullback _ _))).trans
      (fiberCohomologyFinrank_eq_finrank_cohomology M s 1)).trans h

/-- A proper scheme `X` over a field `k` has genus `X.genus k` over `Spec k`. -/
theorem _root_.AlgebraicGeometry.Scheme.hasGenus_genus (k : Type u) [Field k] (X : Scheme.{u})
    [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))] :
    (X ↘ Spec (.of k)).HasGenus (X.genus k) :=
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of k))
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated (X ↘ Spec (.of k))
  (Scheme.hasGenus_iff_genus_eq k X _).2 rfl

section Forms

variable (f : X ⟶ S) [IsProper f] [Flat f] [IsLocallyNoetherian S]
  (hvan : ∀ s : S, Subsingleton
    (Cohomology ((Scheme.Modules.pullback (f.fiberι s)).obj (InvertibleSheaf.trivial X).obj) 2))
  (h : ∀ s : S, fiberCohomologyFinrank (InvertibleSheaf.trivial X).obj f 0 s = 1)

include hvan h in
/-- **The fibrewise form of the genus.** Let `f : X ⟶ S` be a proper flat morphism to a locally
Noetherian scheme with `H²(X_s, 𝒪) = 0` and `dim_{κ(s)} H⁰(X_s, 𝒪) = 1` on the fibre at every
point `s` of `S`. Then `f` has genus `g` exactly when `dim_{κ(s)} H¹(X_s, 𝒪) = g` for every
`s`. -/
theorem hasGenus_iff_forall_fiberCohomologyFinrank_eq (g : ℕ) :
    f.HasGenus g ↔ ∀ s : S, fiberCohomologyFinrank (InvertibleSheaf.trivial X).obj f 1 s = g :=
  ⟨fun hg ↦ hg.fiberCohomologyFinrank_eq, fun hg ↦
    ⟨isVectorBundleOfRank_iff.2 ⟨f.isFiniteLocallyFree_higherDirectImage_one_trivial hvan h,
        (FiniteLocallyFreeSheaf.isConstantRank_iff _ g).2 fun s ↦
          (f.rank_higherDirectImage_one_trivial hvan h s).trans (hg s)⟩,
      (f.higherDirectImageCommutesWithBaseChange_iff _ 1).2 fun _ _ _ _ _ H ↦
        f.isIso_higherDirectImageBaseChange_one_trivial hvan H⟩⟩

include hvan h in
/-- **The geometric-fibre form of the genus.** Let `f : X ⟶ S` be a proper flat morphism to a
locally Noetherian scheme with `H²(X_s, 𝒪) = 0` and `dim_{κ(s)} H⁰(X_s, 𝒪) = 1` on the fibre at
every point `s` of `S`. Then `f` has genus `g` exactly when `dim_Ω H¹(Y, 𝒪_Y) = g` for every
algebraically closed field `Ω`, every point `x : Spec Ω ⟶ S` and every fibre `Y = X ×_S Spec Ω`
of `f` at `x`. -/
theorem hasGenus_iff_forall_finrank_cohomology_geometricFiber_eq (g : ℕ) :
    f.HasGenus g ↔ ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ S)
      (Y : Scheme.{u}) [Y.Over (Spec (.of Ω))] (y : Y ⟶ X),
      IsPullback y (Y ↘ Spec (.of Ω)) f x →
        Module.finrank Ω (Cohomology (InvertibleSheaf.trivial Y).obj 1) = g := by
  rw [f.hasGenus_iff_forall_fiberCohomologyFinrank_eq hvan h]
  refine ⟨fun hg Ω _ _ x Y _ y H ↦ ?_, fun hg s ↦ ?_⟩
  · rw [H.finrank_cohomology_trivial_eq_fiberCohomologyFinrank 1 (x := default) rfl]
    exact hg _
  · -- Test on the fibre over an algebraic closure of the residue field of `s`.
    let x := S.fromSpecAlgebraicClosure s
    let : (pullback f x).Over (Spec (.of (AlgebraicClosure (S.residueField s)))) :=
      ⟨pullback.snd f x⟩
    rw [← hg _ x _ _ (IsPullback.of_hasPullback f x),
      IsPullback.finrank_cohomology_trivial_eq_fiberCohomologyFinrank
        (IsPullback.of_hasPullback f x) 1 (S.fromSpecAlgebraicClosure_apply s default)]

include hvan h in
/-- **The truncated Euler-characteristic form of the genus.** Let `f : X ⟶ S` be a proper flat
morphism to a locally Noetherian scheme with `H²(X_s, 𝒪) = 0` and `dim_{κ(s)} H⁰(X_s, 𝒪) = 1` on
the fibre at every point `s` of `S`. Then `f` has genus `g` exactly when
`dim_Ω H⁰(Y, 𝒪_Y) - dim_Ω H¹(Y, 𝒪_Y) = 1 - g` for every algebraically closed field `Ω`, every
point `x : Spec Ω ⟶ S` and every fibre `Y = X ×_S Spec Ω` of `f` at `x`. -/
theorem hasGenus_iff_forall_eulerCharBelow_geometricFiber_eq (g : ℕ) :
    f.HasGenus g ↔ ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ S)
      (Y : Scheme.{u}) [Y.Over (Spec (.of Ω))] (y : Y ⟶ X),
      IsPullback y (Y ↘ Spec (.of Ω)) f x →
        eulerCharBelow Ω Y (InvertibleSheaf.trivial Y).obj 2 = 1 - (g : ℤ) := by
  rw [f.hasGenus_iff_forall_finrank_cohomology_geometricFiber_eq hvan h]
  refine forall₃_congr fun Ω _ _ ↦ forall₅_congr fun x Y _ y H ↦ ?_
  rw [eulerCharBelow_two,
    H.finrank_cohomology_trivial_eq_fiberCohomologyFinrank 0 (x := default) rfl, h]
  omega

omit [IsProper f] [Flat f] [IsLocallyNoetherian S] in
/-- **The base change to a locus of constant genus has that genus.** Let `f : X ⟶ S` be a morphism
whose base change `f'` along `b : S' ⟶ S` is proper and flat, with `S'` locally Noetherian. If
`H²(X_s, 𝒪) = 0`, `dim_{κ(s)} H⁰(X_s, 𝒪) = 1` and `dim_{κ(s)} H¹(X_s, 𝒪) = g` at every point `s` in
the image of `b`, then `f'` has genus `g`. -/
theorem hasGenus_of_isPullback_of_forall_fiberCohomologyFinrank_eq {g : ℕ} {S' X' : Scheme.{u}}
    [IsLocallyNoetherian S'] {b : S' ⟶ S} {f' : X' ⟶ S'} [IsProper f'] [Flat f']
    {b' : X' ⟶ X} (H : IsPullback b' f' f b)
    (hvan : ∀ s' : S', Subsingleton (Cohomology ((Scheme.Modules.pullback (f.fiberι (b s'))).obj
      (InvertibleSheaf.trivial X).obj) 2))
    (h : ∀ s' : S', fiberCohomologyFinrank (InvertibleSheaf.trivial X).obj f 0 (b s') = 1)
    (hg : ∀ s' : S', fiberCohomologyFinrank (InvertibleSheaf.trivial X).obj f 1 (b s') = g) :
    f'.HasGenus g := by
  -- The fibre of `f'` at `s'` is the base change of the fibre of `f` at `b s'` to a larger field.
  -- It is quasi-compact and quasi-separated, and both properties descend.
  have hr (s' : S') : (@Surjective ⊓ @QuasiCompact) (Spec.map (b.residueFieldMap s')) :=
    ⟨⟨Function.surjective_to_subsingleton _⟩, inferInstance⟩
  have (s' : S') : CompactSpace (f.fiber (b s')) := by
    have := QuasiCompact.descendsAlong_surjective_inf_quasiCompact.{u}
    have : QuasiCompact (f.fiberToSpecResidueField (b s')) :=
      MorphismProperty.of_isPullback_of_descendsAlong (H.isPullback_fiberBaseChangeMap s').flip
        (hr s') inferInstance
    exact QuasiCompact.compactSpace_of_compactSpace (f.fiberToSpecResidueField (b s'))
  have (s' : S') : QuasiSeparatedSpace (f.fiber (b s')) := by
    have := QuasiSeparated.descendsAlong_surjective_inf_quasiCompact.{u}
    have : QuasiSeparated (f.fiberToSpecResidueField (b s')) :=
      MorphismProperty.of_isPullback_of_descendsAlong (H.isPullback_fiberBaseChangeMap s').flip
        (hr s') inferInstance
    exact quasiSeparatedSpace_of_quasiSeparated (f.fiberToSpecResidueField (b s'))
  refine (f'.hasGenus_iff_forall_fiberCohomologyFinrank_eq (fun s' ↦ ?_) (fun s' ↦ ?_) g).mpr
    fun s' ↦ ?_
  · exact (subsingleton_cohomology_congr ((Scheme.Modules.pullback (f'.fiberι s')).mapIso
      (InvertibleSheaf.pullbackTrivialObjIso b')) 2).mp
        ((H.subsingleton_cohomology_fiber_baseChange_iff _ 2 s').mpr (hvan _))
  · rw [H.fiberCohomologyFinrank_trivial_baseChange 0 s']
    exact h _
  · rw [H.fiberCohomologyFinrank_trivial_baseChange 1 s']
    exact hg s'

include hvan h in
/-- **The genus can be tested after a surjective base change.** Let `f : X ⟶ S` be a proper flat
morphism to a locally Noetherian scheme with `H²(X_s, 𝒪) = 0` and `dim_{κ(s)} H⁰(X_s, 𝒪) = 1`
on the fibre at every point `s` of `S`, and let `f'` be the base change of `f` along a surjective
morphism `b : S' ⟶ S`. Then `f'` has genus `g` exactly when `f` does. -/
theorem hasGenus_iff_of_isPullback_of_surjective (g : ℕ) {S' X' : Scheme.{u}} {b : S' ⟶ S}
    [Surjective b] {f' : X' ⟶ S'} {b' : X' ⟶ X} (H : IsPullback b' f' f b) :
    f'.HasGenus g ↔ f.HasGenus g := by
  refine ⟨fun hg ↦ (f.hasGenus_iff_forall_fiberCohomologyFinrank_eq hvan h g).mpr fun s ↦ ?_,
    fun hg ↦ hg.of_isPullback H⟩
  obtain ⟨s', rfl⟩ := b.surjective s
  rw [← H.fiberCohomologyFinrank_trivial_baseChange 1 s']
  exact hg.fiberCohomologyFinrank_eq s'

include hvan h in
/-- **A family over a preconnected base has a genus.** Let `f : X ⟶ S` be a proper flat morphism
to a preconnected locally Noetherian scheme, possibly empty, with `H²(X_s, 𝒪) = 0` and
`dim_{κ(s)} H⁰(X_s, 𝒪) = 1` on the fibre at every point `s` of `S`. Then `f` has genus `g` for
some `g`. -/
theorem exists_hasGenus [PreconnectedSpace S] : ∃ g : ℕ, f.HasGenus g := by
  obtain ⟨g, hg⟩ :=
    (f.isLocallyConstant_fiberCohomologyFinrank_one_trivial hvan h).exists_eq_const
  exact ⟨g, (f.hasGenus_iff_forall_fiberCohomologyFinrank_eq hvan h g).mpr (congrFun hg)⟩

end Forms

end AlgebraicGeometry.Scheme.Hom
