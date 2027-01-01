/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FiniteEtale.EtaleLocallySplit
public import TauCeti.AlgebraicGeometry.Sites.Big.Pushforward
public import TauCeti.AlgebraicGeometry.Sites.Fpqc
public import TauCeti.CategoryTheory.Sites.LocallyNonempty
import TauCeti.AlgebraicGeometry.Sites.Big.DisjointCover
import TauCeti.CategoryTheory.Extensive
import TauCeti.CategoryTheory.Sites.Grothendieck

/-!
# Direct images along finite étale morphisms on big sites

Let `f : Y ⟶ X` be a finite étale morphism of schemes and `J` a topology on schemes finer than the
étale topology, such as the étale, fppf or fpqc topology. This file shows that the direct image
`f.bigPushforward J A`, which sends a sheaf `F` on `Y`-schemes to `T ↦ F(T ×_X Y)`, preserves
locally surjective morphisms of sheaves. Consequently it preserves locally nonempty sheaves of
sets. Base change along `f` is not cocontinuous in general: a covering of `T ×_X Y` need not be
refined by the base change of a covering of `T`, already when `Y` is a disjoint union of two copies
of `X`.

The geometric input is that, locally on `T` for `J`, the scheme `T ×_X Y` is a finite coproduct of
schemes that factor through a given covering of `T ×_X Y`
(`AlgebraicGeometry.Scheme.Hom.exists_cofan_mem_sieve`).

## Main results

* `AlgebraicGeometry.Scheme.Hom.isLocallySurjective_bigPushforward_map`: the direct image along a
  finite étale morphism preserves locally surjective morphisms.
* `AlgebraicGeometry.Scheme.Hom.preservesLocallyNonempty_overPullback`: base change along a finite
  étale morphism preserves locally nonempty sheaves of sets. It is an instance for the étale and
  the fppf topology.

## References

* [Stacks Project, Proposition 59.55.2](https://stacks.math.columbia.edu/tag/03QP), for the
  exactness of direct images along finite morphisms on small étale sites.
-/

public section

open CategoryTheory Limits Opposite

universe w u

namespace AlgebraicGeometry.Scheme

variable {J : GrothendieckTopology Scheme.{u}} (hJ : etaleTopology ≤ J) {X Y : Scheme.{u}}
  (f : Y ⟶ X) [IsFinite f] [Etale f]

include hJ

/-- Let `f : Y ⟶ X` be finite étale and `S` a covering sieve of `T ×_X Y`, for a topology finer than
the étale topology. Then `T` has a covering by schemes `W` such that `W ×_X Y` is a finite coproduct
of schemes whose maps to `T ×_X Y` belong to `S`. -/
theorem Hom.exists_cofan_mem_sieve {T : Over X} {S : Sieve ((Over.pullback f).obj T)}
    (hS : S ∈ (J.over Y) _) :
    ∃ R ∈ (J.over X) T, ∀ ⦃W : Over X⦄ (h : W ⟶ T), R h →
      ∃ (M : Type u) (_ : Finite M) (V : M → Over Y) (c : ∀ m, V m ⟶ (Over.pullback f).obj W),
        Nonempty (IsColimit (Cofan.mk _ c)) ∧ ∀ m, S (c m ≫ (Over.pullback f).map h) := by
  let p : pullback T.hom f ⟶ T.left := pullback.fst T.hom f
  choose A g hg hgt M hM σ hσ hc using p.exists_sections_etaleLocally
  have hcov : Sieve.ofArrows (fun t ↦ Spec (A t)) g ∈ etaleTopology T.left :=
    Precoverage.generate_mem_toGrothendieck
      ((ofArrows_mem_precoverage_iff _).2 ⟨fun t ↦ ⟨t, hgt t⟩, hg⟩)
  let S' := Sieve.overEquiv _ S
  let R (t : T.left) : Sieve (Spec (A t)) := ⨅ m, S'.pullback (σ t m ≫ pullback.fst p (g t))
  have hR (t : T.left) : R t ∈ J (Spec (A t)) := J.iInf_mem fun m ↦ J.pullback_stable _ hS
  refine ⟨(Sieve.overEquiv T).symm
      (Sieve.generate (Presieve.bindOfArrows _ g fun t ↦ (R t).arrows)),
    J.overEquiv_symm_mem_over _ _ (J.bindOfArrows (hJ _ hcov) fun t ↦
      (Sieve.generate_sieve (R t)).symm ▸ hR t), fun W h hh ↦ ?_⟩
  rw [Sieve.overEquiv_symm_iff] at hh
  obtain ⟨_, a, _, ⟨t, b, hb⟩, hab⟩ := hh
  let k : W.left ⟶ Spec (A t) := a ≫ b
  have hk : k ≫ g t = h.left := (Category.assoc _ _ _).trans hab
  have sq := Over.isPullback_pullback_map_left f h
  have sq' : IsPullback (pullback.lift ((Over.pullback f).map h).left (pullback.fst W.hom f ≫ k)
      (by simp [p, hk])) (pullback.fst W.hom f) (pullback.snd p (g t)) k := by
    refine IsPullback.of_right ?_ (by simp) (IsPullback.of_hasPullback p (g t))
    rw [pullback.lift_fst, hk]
    exact sq
  obtain ⟨hcof⟩ := FinitaryPreExtensive.nonempty_isColimit_cofan_lift (hc t).some (hσ t) sq'
  have hbm (m : M t) : S' (k ≫ σ t m ≫ pullback.fst p (g t)) := by
    have hm : S' (b ≫ σ t m ≫ pullback.fst p (g t)) := iInf_le
      (fun m ↦ S'.pullback (σ t m ≫ pullback.fst p (g t))) m _ hb
    simpa only [k, Category.assoc] using S'.downward_closed hm a
  let s (m : M t) : W.left ⟶ pullback W.hom f := sq'.lift (k ≫ σ t m) (𝟙 _) (by simp [hσ])
  let c (m : M t) : Over.mk (s m ≫ pullback.snd W.hom f) ⟶ (Over.pullback f).obj W :=
    Over.homMk (s m) rfl
  -- The underlying cofan of schemes is the one of `hcof`, by definition of `c`.
  have hc' : IsColimit (Cofan.mk ((Over.forget _).obj ((Over.pullback f).obj W)) fun m ↦
    (Over.forget _).map (c m)) := hcof
  refine ⟨M t, hM t, _, c, ⟨isColimitOfIsColimitCofanMkObj (Over.forget _) _ c hc'⟩, fun m ↦ ?_⟩
  have hsm : s m ≫ ((Over.pullback f).map h).left = k ≫ σ t m ≫ pullback.fst p (g t) := by
    rw [← pullback.lift_fst (f := p) (g := g t) ((Over.pullback f).map h).left
      (pullback.fst W.hom f ≫ k) (by simp [p, hk]), sq'.lift_fst_assoc, Category.assoc]
  rw [← (Sieve.overEquiv _).symm_apply_apply S, Sieve.overEquiv_symm_iff]
  have hm := hbm m
  rw [← hsm] at hm
  exact hm

/-- The case of sheaves of sets of `isLocallySurjective_bigPushforward_map`. -/
private theorem Hom.isLocallySurjective_bigPushforward_map_types
    {F G : Sheaf (J.over Y) (Type w)} (φ : F ⟶ G) [Sheaf.IsLocallySurjective φ] :
    Sheaf.IsLocallySurjective ((f.bigPushforward J (Type w)).map φ) where
  imageSieve_mem {T} (s : G.obj.obj (op ((Over.pullback f).obj T))) := by
    obtain ⟨R, hR, hRS⟩ := f.exists_cofan_mem_sieve hJ
      (Presheaf.imageSieve_mem (J.over Y) φ.hom s)
    refine (J.over X).superset_covering (fun W h hh ↦ ?_) hR
    obtain ⟨M, _, V, c, ⟨hc⟩, hS⟩ := hRS h hh
    choose t ht using hS
    have hZ := zariskiTopology_le_etaleTopology.trans hJ
    have hF := isLimitSectionsOfIsColimitCofan hc hZ F
    have hG := isLimitSectionsOfIsColimitCofan hc hZ G
    let t' : PUnit.{w + 1} ⟶ F.obj.obj (op ((Over.pullback f).obj W)) :=
      Fan.IsLimit.lift hF fun m ↦ ↾fun _ ↦ t m
    have ht' (m : M) : F.obj.map (c m).op (t' PUnit.unit) = t m :=
      ConcreteCategory.congr_hom (Fan.IsLimit.fac hF (fun m ↦ ↾fun _ ↦ t m) m) PUnit.unit
    refine ⟨t' PUnit.unit, ?_⟩
    have key : t' ≫ φ.hom.app _ = ↾fun _ ↦ G.obj.map ((Over.pullback f).map h).op s :=
      Fan.IsLimit.hom_ext hG _ _ fun m ↦ by
        refine ConcreteCategory.ext_apply fun _ ↦ ?_
        have := NatTrans.naturality_apply φ.hom (c m).op (t' PUnit.unit)
        rw [ht', ht m, op_comp, Functor.map_comp, ConcreteCategory.comp_apply] at this
        exact this.symm
    exact ConcreteCategory.congr_hom key PUnit.unit

/-- **The direct image along a finite étale morphism preserves locally surjective morphisms** of
sheaves on big sites, for every topology finer than the étale topology. -/
theorem Hom.isLocallySurjective_bigPushforward_map
    {A : Type*} [Category* A] {FA : A → A → Type*} {CA : A → Type w}
    [∀ M N, FunLike (FA M N) (CA M) (CA N)] [ConcreteCategory A FA]
    [(J.over Y).HasSheafCompose (CategoryTheory.forget A)]
    {F G : Sheaf (J.over Y) A} (φ : F ⟶ G) [Sheaf.IsLocallySurjective φ] :
    Sheaf.IsLocallySurjective ((f.bigPushforward J A).map φ) := by
  have : Sheaf.IsLocallySurjective ((sheafCompose (J.over Y) (CategoryTheory.forget A)).map φ) :=
    inferInstanceAs (Presheaf.IsLocallySurjective _
      (Functor.whiskerRight φ.hom (CategoryTheory.forget A)))
  exact (Presheaf.isLocallySurjective_iff_whisker_forget _ _).2
    (f.isLocallySurjective_bigPushforward_map_types hJ
      ((sheafCompose (J.over Y) (CategoryTheory.forget A)).map φ))

/-- Base change along a finite étale morphism preserves locally nonempty sheaves of sets on big
sites, for every topology finer than the étale topology. -/
theorem Hom.preservesLocallyNonempty_overPullback :
    Functor.PreservesLocallyNonempty.{w} (Over.pullback f) (J.over X) (J.over Y) :=
  .of_isLocallySurjective fun φ _ ↦ f.isLocallySurjective_bigPushforward_map hJ φ

omit hJ

instance : Functor.PreservesLocallyNonempty.{w} (Over.pullback f) (etaleTopology.over X)
    (etaleTopology.over Y) :=
  f.preservesLocallyNonempty_overPullback le_rfl

instance : Functor.PreservesLocallyNonempty.{w} (Over.pullback f) (fppfTopology.over X)
    (fppfTopology.over Y) :=
  f.preservesLocallyNonempty_overPullback etaleTopology_le_fppfTopology

end AlgebraicGeometry.Scheme
