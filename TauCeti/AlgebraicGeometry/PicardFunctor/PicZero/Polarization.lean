/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import TauCeti.AlgebraicGeometry.GroupScheme.Mumford.Ample
public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.Mumford.PointMap
import TauCeti.AlgebraicGeometry.Fibers.MorphismProperties
import TauCeti.AlgebraicGeometry.GroupScheme.BaseChange.Group
import TauCeti.AlgebraicGeometry.Morphisms.Integral.FieldPoints
import TauCeti.AlgebraicGeometry.Normalization.SpecIntegralClosure
import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.Mumford.Surjective
import TauCeti.AlgebraicGeometry.ResidueField.GeometricPoint
import TauCeti.CategoryTheory.MorphismProperty.Limits

/-!
# Polarizations

Let `A` be an abelian scheme over `S`, with dual `A^∨`. A polarization of `A` is a homomorphism
`λ : A ⟶ A^∨` whose restriction to every geometric fibre `A_s` is the Mumford map
`φ_L : x ↦ t_x^*L ⊗ L⁻¹` of an ample line bundle `L` on `A_s`. The line bundle `L` is only asked to
exist on the geometric fibres: it need not come from a line bundle on `A`, even when `S` is the
spectrum of a field.

The dual represents the translation-invariant rigidified Picard functor `Pic⁰` of `A`
(`TauCeti.GroupScheme.rigidifiedPicardZeroFunctor`). By the Yoneda lemma, a morphism `A ⟶ A^∨` is
therefore a natural map from the points of `A` to `Pic⁰`. The definition
`TauCeti.GroupScheme.IsPolarization` is stated for such maps. It does not use a representing
scheme, and it makes sense for every monoid scheme `G`. Representing schemes are the subject of
`TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.Polarization.Represented`.

## Main definitions

* `TauCeti.GroupScheme.IsPolarization`: a map from the points of `G` to `Pic⁰` is a polarization.

## Main results

* `TauCeti.GroupScheme.isPolarization_iff`: the definition in terms of line-bundle classes on
  `G ×_S G`.
* `TauCeti.GroupScheme.isPolarization_mumfordPicardZeroMap`: the Mumford map of a relatively ample
  line bundle with trivial cube class is a polarization. On an abelian scheme over a locally
  Noetherian base every cube class is trivial (`LineBundleClass.cubeClass_eq_one`).
* `TauCeti.GroupScheme.IsPolarization.baseChange`, `TauCeti.GroupScheme.IsPolarization.pullback`:
  polarizations are stable under base change and under pullback `f^∨ ∘ λ ∘ f` along affine
  homomorphisms `f`, for instance closed immersions and isogenies.
* `TauCeti.GroupScheme.isPolarization_iff_exists_eq_mumfordPicardZeroMap`: over an algebraically
  closed field, the polarizations are the Mumford maps of the ample line bundles with trivial cube
  class.
* `TauCeti.GroupScheme.isPolarization_iff_forall_fromSpecAlgebraicClosure`,
  `TauCeti.GroupScheme.isPolarization_iff_exists_baseChangePointMap_eq_mumfordPicardZeroMap`: it is
  enough to consider one geometric point over each point of `S`. In particular a homomorphism over
  a field is a polarization exactly when, over an algebraic closure, it is the Mumford map of an
  ample line bundle with trivial cube class.
* `TauCeti.GroupScheme.IsPolarization.app_mk_surjective`: on an abelian scheme, a polarization is
  surjective on geometric points.
* `TauCeti.GroupScheme.IsPolarization.isFinite_hom_of_forall_app_eq_one`: on a proper group scheme
  the trivial homomorphism is a polarization only if the group scheme is finite, so never on an
  abelian scheme of positive relative dimension over a nonempty base.

## References

* D. Mumford, J. Fogarty and F. Kirwan, *Geometric Invariant Theory*, Chapter 6, §2,
  Definition 6.3.
* J. S. Milne, *Abelian Varieties* (2008), I, §11.
* D. Mumford, *Abelian Varieties*, §8, Theorem 1, and §13.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace TauCeti.GroupScheme

noncomputable section

attribute [local instance] baseChangeMonObj

variable {S : Scheme.{u}} {G : Over S} [MonObj G]

/-- **Polarizations.** A map `φ` from the points of `G` to the translation-invariant rigidified
Picard functor `Pic⁰` is a *polarization* if it is a homomorphism and, for every point
`s : Spec Ω ⟶ S` with `Ω` algebraically closed, its base change to the geometric fibre `G_s` is the
Mumford map `φ_L` of an ample line bundle `L` on `G_s`. For an abelian scheme `A` with dual `A^∨`,
these are the polarizations `A ⟶ A^∨`. -/
structure IsPolarization
    (φ : uliftYoneda.{u + 1}.obj G ⟶ rigidifiedPicardZeroFunctor G ⋙ forget CommGrpCat) :
    Prop where
  /-- A polarization is a homomorphism on points. -/
  protected map_mul {T : Over S} (a b : T ⟶ G) :
    φ.app (op T) ⟨a * b⟩ =
      (φ.app (op T) ⟨a⟩ : (rigidifiedPicardZeroFunctor G).obj (op T)) * φ.app (op T) ⟨b⟩
  /-- On every geometric fibre a polarization is the Mumford map of an ample line bundle. -/
  exists_isAmple (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ S) :
    ∃ L : InvertibleSheaf (pullback s G.hom), (LineBundleClass.mk L).IsAmple ∧
      baseChangePointMap φ s ≫ Functor.whiskerRight
        (rigidifiedPicardZeroFunctorι (Over.mk (pullback.fst s G.hom))) (forget CommGrpCat) =
      mumfordPicardMap (G := Over.mk (pullback.fst s G.hom)) L

variable {φ : uliftYoneda.{u + 1}.obj G ⟶ rigidifiedPicardZeroFunctor G ⋙ forget CommGrpCat}

/-- A polarization on `T`-points, as a monoid homomorphism from the monoid of `T`-points of `G` to
`Pic⁰(T)`. -/
def IsPolarization.pointHom (hφ : IsPolarization φ) (T : Over S) :
    (T ⟶ G) →* (rigidifiedPicardZeroFunctor G).obj (op T) :=
  MonoidHom.mk' (fun a ↦ φ.app (op T) ⟨a⟩) hφ.map_mul

/-- The homomorphism on `T`-points given by a polarization evaluates it. -/
@[simp]
theorem IsPolarization.pointHom_apply (hφ : IsPolarization φ) {T : Over S} (a : T ⟶ G) :
    hφ.pointHom T a = φ.app (op T) ⟨a⟩ :=
  (rfl)

/-- A polarization sends the unit point to the trivial class. -/
protected theorem IsPolarization.map_one (hφ : IsPolarization φ) {T : Over S} :
    φ.app (op T) ⟨(1 : T ⟶ G)⟩ = (1 : (rigidifiedPicardZeroFunctor G).obj (op T)) := by
  rw [← hφ.pointHom_apply, _root_.map_one]

/-- A polarization of a group scheme sends the inverse of a point to the inverse class. -/
protected theorem IsPolarization.map_inv {G : Over S} [GrpObj G]
    {φ : uliftYoneda.{u + 1}.obj G ⟶ rigidifiedPicardZeroFunctor G ⋙ forget CommGrpCat}
    (hφ : IsPolarization φ) {T : Over S} (a : T ⟶ G) :
    φ.app (op T) ⟨(a⁻¹ : T ⟶ G)⟩ =
      (φ.app (op T) ⟨a⟩ : (rigidifiedPicardZeroFunctor G).obj (op T))⁻¹ := by
  rw [← hφ.pointHom_apply, ← hφ.pointHom_apply, _root_.map_inv]

/-- A homomorphism `φ` from the points of `G` to `Pic⁰` is a polarization exactly when, for every
geometric point `s` of the base, the restriction of its class on `G ×_S G` to `G_s × G_s` is the
normalized Mumford class of an ample class on `G_s`. -/
theorem isPolarization_iff :
    IsPolarization φ ↔
      (∀ (T : Over S) (a b : T ⟶ G), φ.app (op T) ⟨a * b⟩ =
        (φ.app (op T) ⟨a⟩ : (rigidifiedPicardZeroFunctor G).obj (op T)) * φ.app (op T) ⟨b⟩) ∧
      ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ S),
        ∃ c : LineBundleClass (pullback s G.hom), c.IsAmple ∧
          LineBundleClass.pullback
            (pullback.map (pullback.fst s G.hom) (pullback.fst s G.hom) G.hom G.hom
              (pullback.snd s G.hom) (pullback.snd s G.hom) s pullback.condition
              pullback.condition) (pointMapClass φ) =
            mumfordClass (Over.mk (pullback.fst s G.hom)) c := by
  have h (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ S)
      (L : InvertibleSheaf (pullback s G.hom)) :=
    comp_ι_eq_mumfordPicardMap_iff (G := Over.mk (pullback.fst s G.hom))
      (φ := baseChangePointMap φ s) (L := L)
  simp only [pointMapClass_baseChangePointMap] at h
  refine ⟨fun hφ ↦ ⟨fun T ↦ hφ.map_mul, fun Ω _ _ s ↦ ?_⟩,
    fun hφ ↦ ⟨hφ.1 _, fun Ω _ _ s ↦ ?_⟩⟩
  · obtain ⟨L, hL, hs⟩ := hφ.exists_isAmple Ω s
    exact ⟨_, hL, (h Ω s L).mp hs⟩
  · obtain ⟨c, hc, hs⟩ := hφ.2 Ω s
    obtain ⟨L, rfl⟩ := LineBundleClass.mk_surjective c
    exact ⟨L, hc, (h Ω s L).mpr hs⟩

/-- **The Mumford map of a relatively ample line bundle is a polarization.** Here the cube class of
`L` is assumed to be trivial, which is automatic on an abelian scheme over a locally Noetherian
base. -/
theorem isPolarization_mumfordPicardZeroMap {L : InvertibleSheaf G.left}
    (hc : LineBundleClass.cubeClass (LineBundleClass.mk L) = 1)
    (ha : (LineBundleClass.mk L).IsRelativelyAmple G.hom) :
    IsPolarization (mumfordPicardZeroMap hc) := by
  refine isPolarization_iff.mpr ⟨fun T ↦ mumfordPicardZeroMap_app_mul hc, fun Ω _ _ s ↦
    ⟨LineBundleClass.pullback (pullback.snd s G.hom) (LineBundleClass.mk L),
      (ha.of_isPullback (IsPullback.of_hasPullback s G.hom).flip).isAmple, ?_⟩⟩
  rw [pointMapClass_mumfordPicardZeroMap, pullback_map_mumfordClass_snd]

/-- Let `e : G ≅ H` be an isomorphism of monoid schemes and `ψ` a map from the points of `H` to
`Pic⁰` of `H`. The class of `ψ` is the normalized Mumford class of an ample class on `H` exactly
when the class of the conjugate `e^∨ ∘ ψ ∘ e` is the normalized Mumford class of an ample class on
`G`. -/
private theorem exists_isAmple_pointMapClass_conj_iff {H : Over S} [MonObj H] (e : G ≅ H)
    [IsMonHom e.hom]
    (ψ : uliftYoneda.{u + 1}.obj H ⟶ rigidifiedPicardZeroFunctor H ⋙ forget CommGrpCat) :
    (∃ c : LineBundleClass G.left, c.IsAmple ∧
      pointMapClass (uliftYoneda.{u + 1}.map e.hom ≫ ψ ≫
        Functor.whiskerRight e.hom.rigidifiedPicardZeroFunctorPullback (forget CommGrpCat)) =
        mumfordClass G c) ↔
    ∃ c : LineBundleClass H.left, c.IsAmple ∧ pointMapClass ψ = mumfordClass H c := by
  refine (LineBundleClass.pullbackEquiv ((Over.forget S).mapIso e)).surjective.exists.trans
    (exists_congr fun c ↦ ?_)
  rw [LineBundleClass.pullbackEquiv_apply, Functor.mapIso_hom, Over.forget_map,
    LineBundleClass.isAmple_pullback_iff_of_isIso,
    pointMapClass_uliftYoneda_map_comp_comp_rigidifiedPicardZeroFunctorPullback,
    ← pullback_mumfordClass e.hom]
  refine and_congr_right fun _ ↦ ?_
  simpa only [LineBundleClass.pullbackEquiv_apply, asIso_hom] using
    (LineBundleClass.pullbackEquiv (asIso (e.hom ⊗ₘ e.hom).left)).injective.eq_iff
      (a := pointMapClass ψ)

/-- The fibre condition in the definition of a polarization, for the base change of `φ` along `g`
and a geometric point `s` of the new base, is the condition for `φ` at the composite `s ≫ g`. -/
private theorem exists_isAmple_baseChangePointMap_iff {S₁ S₂ : Scheme.{u}} (g : S₁ ⟶ S)
    (s : S₂ ⟶ S₁) :
    (∃ c : LineBundleClass (pullback s (pullback.fst g G.hom)), c.IsAmple ∧
      pointMapClass (baseChangePointMap (baseChangePointMap φ g) s) =
        mumfordClass (Over.mk (pullback.fst s (Over.mk (pullback.fst g G.hom)).hom)) c) ↔
    ∃ c : LineBundleClass (pullback (s ≫ g) G.hom), c.IsAmple ∧
      pointMapClass (baseChangePointMap φ (s ≫ g)) =
        mumfordClass (Over.mk (pullback.fst (s ≫ g) G.hom)) c := by
  rw [baseChangePointMap_baseChangePointMap]
  -- The lemma speaks of classes on `(Over.mk _).left`, which unfolds to the pullbacks here.
  exact exists_isAmple_pointMapClass_conj_iff (Over.pullbackLeftCompIso G g s) _

/-- **Polarizations are stable under base change.** -/
protected theorem IsPolarization.baseChange (hφ : IsPolarization φ) {S' : Scheme.{u}} (g : S' ⟶ S) :
    IsPolarization (baseChangePointMap φ g) := by
  refine isPolarization_iff.mpr ⟨fun T a b ↦ ?_, fun Ω _ _ s ↦ ?_⟩
  · have h := congrArg ((rigidifiedPicardZeroFunctorBaseChangeIso G g).inv.app (op T))
      (hφ.map_mul (baseChangePointToBase G.hom g a) (baseChangePointToBase G.hom g b))
    rw [map_mul] at h
    simpa only [baseChangePointMap_app, baseChangePointToBase_mul] using h
  · simpa only [Over.mk_hom, pointMapClass_baseChangePointMap] using
      (exists_isAmple_baseChangePointMap_iff g s).mpr <| by
        simpa only [pointMapClass_baseChangePointMap] using (isPolarization_iff.mp hφ).2 Ω (s ≫ g)

/-- **Checking polarizations after base change.** Let `g i : S' i ⟶ S` be morphisms through which
every geometric point of `S` factors. A homomorphism `φ` is a polarization exactly when its base
changes along all the `g i` are polarizations. -/
theorem isPolarization_iff_forall_baseChange {I : Type*} {S' : I → Scheme.{u}}
    (g : ∀ i, S' i ⟶ S) (hg : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ S),
      ∃ (i : I) (t : Spec (.of Ω) ⟶ S' i), t ≫ g i = s)
    (hφ : ∀ (T : Over S) (a b : T ⟶ G), φ.app (op T) ⟨a * b⟩ =
      (φ.app (op T) ⟨a⟩ : (rigidifiedPicardZeroFunctor G).obj (op T)) * φ.app (op T) ⟨b⟩) :
    IsPolarization φ ↔ ∀ i, IsPolarization (baseChangePointMap φ (g i)) := by
  refine ⟨fun h i ↦ h.baseChange (g i), fun h ↦ isPolarization_iff.mpr ⟨hφ, fun Ω _ _ s ↦ ?_⟩⟩
  obtain ⟨i, t, rfl⟩ := hg Ω s
  simpa only [pointMapClass_baseChangePointMap] using
    (exists_isAmple_baseChangePointMap_iff (g i) t).mp <| by
      simpa only [Over.mk_hom, pointMapClass_baseChangePointMap] using
        (isPolarization_iff.mp (h i)).2 Ω t

/-- **One geometric point over each point of the base is enough.** A homomorphism `φ` is a
polarization exactly when it is one over an algebraic closure of the residue field of every point
of `S`. -/
theorem isPolarization_iff_forall_fromSpecAlgebraicClosure
    (hφ : ∀ (T : Over S) (a b : T ⟶ G), φ.app (op T) ⟨a * b⟩ =
      (φ.app (op T) ⟨a⟩ : (rigidifiedPicardZeroFunctor G).obj (op T)) * φ.app (op T) ⟨b⟩) :
    IsPolarization φ ↔
      ∀ x : S, IsPolarization (baseChangePointMap φ (S.fromSpecAlgebraicClosure x)) :=
  isPolarization_iff_forall_baseChange _
    (fun _ _ _ s ↦ s.exists_comp_fromSpecAlgebraicClosure_eq) hφ

/-- **Pullback of polarizations.** If `ψ` is a polarization of `H` and `f : G ⟶ H` is a homomorphism
whose underlying morphism is affine, then `f^∨ ∘ ψ ∘ f` is a polarization of `G`. For instance `f`
can be the inclusion of an abelian subscheme or an isogeny. -/
protected theorem IsPolarization.pullback {H : Over S} [MonObj H]
    {ψ : uliftYoneda.{u + 1}.obj H ⟶ rigidifiedPicardZeroFunctor H ⋙ forget CommGrpCat}
    (hψ : IsPolarization ψ) (f : G ⟶ H) [IsMonHom f] [IsAffineHom f.left] :
    IsPolarization (uliftYoneda.{u + 1}.map f ≫ ψ ≫
      Functor.whiskerRight f.rigidifiedPicardZeroFunctorPullback (forget CommGrpCat)) := by
  refine isPolarization_iff.mpr ⟨fun T a b ↦ ?_, fun Ω _ _ s ↦ ?_⟩
  · have h := congrArg (f.rigidifiedPicardZeroFunctorPullback.app (op T))
      (hψ.map_mul (a ≫ f) (b ≫ f))
    rw [map_mul, ← MonObj.mul_comp] at h
    simpa using h
  · obtain ⟨c, hc, hs⟩ := (isPolarization_iff.mp hψ).2 Ω s
    let f' := Over.pullbackLeftHom s f
    have : MorphismProperty.RespectsIso (@IsAffineHom.{u} : MorphismProperty Scheme.{u}) :=
      MorphismProperty.IsStableUnderBaseChange.respectsIso
    have : IsAffineHom f'.left := by
      rw [Over.pullbackLeftHom_left, Over.pullbackLeftMap_def,
        MorphismProperty.pullbackMap_iff_overPullbackMap @IsAffineHom]
      exact MorphismProperty.overPullbackMap s f ‹_›
    refine ⟨LineBundleClass.pullback f'.left c, hc.pullback _, ?_⟩
    rw [← pointMapClass_baseChangePointMap, baseChangePointMap_uliftYoneda_map_comp,
      baseChangePointMap_comp_rigidifiedPicardZeroFunctorPullback,
      pointMapClass_uliftYoneda_map_comp_comp_rigidifiedPicardZeroFunctorPullback,
      pointMapClass_baseChangePointMap, hs, pullback_mumfordClass f']

/-- **Polarizations over an algebraically closed field** are exactly the Mumford maps `φ_L` of ample
line bundles `L` with trivial cube class. -/
theorem isPolarization_iff_exists_eq_mumfordPicardZeroMap {K : Type u} [Field K] [IsAlgClosed K]
    {G : Over (Spec (.of K))} [MonObj G]
    {φ : uliftYoneda.{u + 1}.obj G ⟶ rigidifiedPicardZeroFunctor G ⋙ forget CommGrpCat} :
    IsPolarization φ ↔ ∃ (L : InvertibleSheaf G.left)
      (hc : LineBundleClass.cubeClass (LineBundleClass.mk L) = 1),
      (LineBundleClass.mk L).IsAmple ∧ φ = mumfordPicardZeroMap hc := by
  refine ⟨fun hφ ↦ ?_, ?_⟩
  · have hs := (isPolarization_iff.mp hφ).2 K (𝟙 _)
    simp only [← pointMapClass_baseChangePointMap, baseChangePointMap_id] at hs
    -- Here `hs` speaks of classes on `pullback (𝟙 _) G.hom`, to which `(Over.mk _).left` unfolds.
    obtain ⟨c, hc, hm⟩ :=
      (exists_isAmple_pointMapClass_conj_iff (Over.pullbackLeftIdIso G) φ).mp hs
    obtain ⟨L, rfl⟩ := LineBundleClass.mk_surjective c
    have hcube : LineBundleClass.cubeClass (LineBundleClass.mk L) = 1 := by
      refine (cubeClass_eq_one_iff_mumfordPicardMap_app_mul L).mpr fun T a b ↦ ?_
      have h := comp_ι_eq_mumfordPicardMap_iff.mpr hm
      have hmul := congrArg ((rigidifiedPicardZeroFunctorι G).app (op T)) (hφ.map_mul a b)
      rw [map_mul] at hmul
      rw [← h]
      simpa using hmul
    refine ⟨L, hcube, hc, pointMapClass_injective ?_⟩
    rw [hm, pointMapClass_mumfordPicardZeroMap]
  · rintro ⟨L, hc, ha, rfl⟩
    exact isPolarization_mumfordPicardZeroMap hc (ha.isRelativelyAmple _)

/-- **Polarizations over a field.** Let `E` be an algebraic closure of the field `K`. A homomorphism
`φ` over `K` is a polarization exactly when its base change to `E` is the Mumford map of an ample
line bundle with trivial cube class over `E`. -/
theorem isPolarization_iff_exists_baseChangePointMap_eq_mumfordPicardZeroMap {K E : Type u}
    [Field K] [Field E] [Algebra K E] [IsAlgClosure K E] {G : Over (Spec (.of K))} [MonObj G]
    {φ : uliftYoneda.{u + 1}.obj G ⟶ rigidifiedPicardZeroFunctor G ⋙ forget CommGrpCat}
    (hφ : ∀ (T : Over (Spec (.of K))) (a b : T ⟶ G), φ.app (op T) ⟨a * b⟩ =
      (φ.app (op T) ⟨a⟩ : (rigidifiedPicardZeroFunctor G).obj (op T)) * φ.app (op T) ⟨b⟩) :
    IsPolarization φ ↔
      ∃ (L : InvertibleSheaf (pullback (Spec.map (CommRingCat.ofHom (algebraMap K E))) G.hom))
        (hc : LineBundleClass.cubeClass (G := Over.mk (pullback.fst
          (Spec.map (CommRingCat.ofHom (algebraMap K E))) G.hom)) (LineBundleClass.mk L) = 1),
        (LineBundleClass.mk L).IsAmple ∧
          baseChangePointMap φ (Spec.map (CommRingCat.ofHom (algebraMap K E))) =
            mumfordPicardZeroMap hc := by
  have := IsAlgClosure.isAlgClosed K (K := E)
  have := IsAlgClosure.isAlgebraic (R := K) (K := E)
  exact (isPolarization_iff_forall_baseChange (I := Unit)
    (fun _ ↦ Spec.map (CommRingCat.ofHom (algebraMap K E)))
    (fun Ω _ _ s ↦ ⟨(), Scheme.Hom.exists_comp_eq_of_isIntegralHom _ s⟩) hφ).trans
    -- The lemma speaks of line bundles on `(Over.mk _).left`, which unfolds to the pullback here.
    ((forall_const _).trans isPolarization_iff_exists_eq_mumfordPicardZeroMap)

section Group

attribute [local instance] baseChangeGrpObj

variable {G : Over S} [GrpObj G]
  {φ : uliftYoneda.{u + 1}.obj G ⟶ rigidifiedPicardZeroFunctor G ⋙ forget CommGrpCat}

/-- The geometric fibres of `G` are finite if a polarization of `G` is trivial. -/
private theorem IsPolarization.isFinite_pullback_fst_of_forall_app_eq_one [IsProper G.hom]
    (hφ : IsPolarization φ) (h : ∀ (T : Over S) (a : T ⟶ G),
      φ.app (op T) ⟨a⟩ = (1 : (rigidifiedPicardZeroFunctor G).obj (op T)))
    (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ S) :
    IsFinite (pullback.fst s G.hom) := by
  obtain ⟨c, hc, hs⟩ := (isPolarization_iff.mp hφ).2 Ω s
  rw [pointMapClass_eq_one_iff.mpr h, LineBundleClass.pullback_one] at hs
  have : IsProper (Over.mk (pullback.fst s G.hom)).hom := by
    simp only [Over.mk_hom]
    infer_instance
  simpa only [Over.mk_hom] using isFinite_hom_of_isRelativelyAmple_of_mem_ker_mumfordClass
    (G := Over.mk (pullback.fst s G.hom)) (hc.isRelativelyAmple _) (MonoidHom.mem_ker.mpr hs.symm)

/-- **The trivial homomorphism is rarely a polarization.** If a polarization of a proper group
scheme `G` sends every point to the trivial class, then `G` is finite over `S`. So on an abelian
scheme of positive relative dimension over a nonempty base the trivial homomorphism is not a
polarization. -/
theorem IsPolarization.isFinite_hom_of_forall_app_eq_one [IsProper G.hom] (hφ : IsPolarization φ)
    (h : ∀ (T : Over S) (a : T ⟶ G),
      φ.app (op T) ⟨a⟩ = (1 : (rigidifiedPicardZeroFunctor G).obj (op T))) :
    IsFinite G.hom :=
  G.hom.isFinite_iff_forall_pullback_fromSpecAlgebraicClosure.mpr fun _ ↦
    hφ.isFinite_pullback_fst_of_forall_app_eq_one h _ _

/-- **Polarizations are surjective on geometric points.** Let `φ` be a polarization of a group
scheme `G` over `S`, and let `s` be a geometric point of `S` such that the fibre `G_s` is proper and
geometrically integral, which holds for every `s` when `G` is an abelian scheme. Then every
translation-invariant class on `G_s` is the value of `φ` at a point of `G` over `s`. -/
theorem IsPolarization.app_mk_surjective (hφ : IsPolarization φ) {Ω : Type u} [Field Ω]
    [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ S) [IsProper (pullback.fst s G.hom)]
    [GeometricallyIntegral (pullback.fst s G.hom)] :
    Function.Surjective (φ.app (op (Over.mk s))) := by
  intro y
  let G' := Over.mk (pullback.fst s G.hom)
  have : IsProper G'.hom := by
    simp only [G', Over.mk_hom]
    infer_instance
  have : GeometricallyIntegral G'.hom := by
    simp only [G', Over.mk_hom]
    infer_instance
  obtain ⟨L, hc, ha, hL⟩ := isPolarization_iff_exists_eq_mumfordPicardZeroMap.mp (hφ.baseChange s)
  -- `Spec Ω` as a scheme over itself, seen over `S`, is the point `s`.
  let e : (Over.map s).obj (Over.mk (𝟙 (Spec (.of Ω)))) ≅ Over.mk s :=
    Over.isoMk (Iso.refl _) (by simp)
  let F := rigidifiedPicardZeroFunctorBaseChangeIso G s
  obtain ⟨a, h⟩ := mumfordPicardZeroHom_surjective_of_isAmple (G := G') hc (𝟙 _)
    ((LineBundleClass.isAmple_pullback_iff_of_isIso _ _).mpr ha)
    (F.inv.app _ ((rigidifiedPicardZeroFunctor G).map e.hom.op y))
  rw [mumfordPicardZeroHom_apply, ← hL, baseChangePointMap_app] at h
  have h' := congrArg (F.hom.app _) h
  simp only [F, Iso.inv_hom_id_app_apply] at h'
  refine ⟨⟨e.inv ≫ baseChangePointToBase G.hom s a⟩, ?_⟩
  have he : φ.app (op (Over.mk s)) ⟨e.inv ≫ baseChangePointToBase G.hom s a⟩ =
      (rigidifiedPicardZeroFunctor G).map e.inv.op
        (φ.app _ ⟨baseChangePointToBase G.hom s a⟩) := by
    simpa using NatTrans.naturality_apply φ e.inv.op ⟨baseChangePointToBase G.hom s a⟩
  rw [he, h', ← ConcreteCategory.comp_apply,
    ← Functor.map_comp, ← op_comp, e.inv_hom_id, op_id, CategoryTheory.Functor.map_id,
    ConcreteCategory.id_apply]

end Group

end

end TauCeti.GroupScheme
