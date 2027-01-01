/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianScheme.Basic
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import TauCeti.AlgebraicGeometry.AbelianScheme.BaseChange
import TauCeti.AlgebraicGeometry.AbelianScheme.InfinitesimalRigidity
import TauCeti.AlgebraicGeometry.AbelianScheme.Rigidity.Basic
import TauCeti.AlgebraicGeometry.ResidueField
import TauCeti.CategoryTheory.EffectiveEpi.GrpObj
import TauCeti.CategoryTheory.Monoidal.Cartesian.Mon

/-!
# Descent of homomorphisms of abelian schemes

Let `A` and `B` be abelian schemes over `S`, and let `p : S' ⟶ S` be a morphism all of whose base
changes are effective epimorphisms, for instance a flat surjective morphism that is quasi-compact or
locally of finite presentation. A homomorphism `f` between the base changes of `A` and `B` to `S'`
is the base change of a homomorphism `A ⟶ B` if and only if the two pullbacks of `f` to `S' ×_S S'`
agree. As a morphism of schemes `f` descends because the base change of `p` to `A` is an effective
epimorphism, and the descended morphism is a homomorphism because base change along `p` is faithful.

Over a field `K` the condition is much weaker than it looks. For every scheme `T` over `K` the
functions on `A_T` are the functions on `T`, so rigidity applies to homomorphisms over `T`, whether
or not `T` is reduced: they agree on a clopen subset of `T`, and there it is enough to compare
fibres. Consequently a homomorphism over a `K`-scheme `S'` descends to `K` as soon as its two
pullbacks agree at the field-valued points of `S' ×_K S'`, and with no condition at all if
`S' ×_K S'` is connected and nonempty. Here `S'` need not be quasi-compact, because it is enough to
descend the restriction to one point of `S'`.

The condition is stated with `AbelianScheme.baseChangeHomOfComp`, the pullback of homomorphisms
between base changes.

## Main results

* `AbelianScheme.exists_baseChangeFunctor_map_eq_iff`: descent of homomorphisms along a
  morphism all of whose base changes are effective epimorphisms, such as an fpqc or fppf cover.
* `AbelianScheme.exists_baseChangeFunctor_map_eq_iff_forall`: over a field, the descent condition
  can be checked at the field-valued points of `S' ×_K S'`.
* `AbelianScheme.baseChangeFunctor_map_bijective_of_preconnectedSpace_pullback`: over a field, every
  homomorphism over `S'` descends if `S' ×_K S'` is connected.

## References

* S. Bosch, W. Lütkebohmert, M. Raynaud, *Néron Models* (1990), Section 6.1, Theorem 6.
* B. Conrad, *Chow's `K/k`-image and `K/k`-trace, and the Lang-Néron theorem*, L'Enseignement
  Math. 52 (2006), Section 3.
-/

public section

open CategoryTheory Limits AlgebraicGeometry MonObj
open scoped CategoryTheory.Obj

namespace TauCeti.AlgebraicGeometry.AbelianScheme

universe u

variable {S S' : Scheme.{u}}

/-- **Descent of homomorphisms of abelian schemes.** Let `p : S' ⟶ S` be a morphism all of whose
base changes are effective epimorphisms. This holds if `p` is flat, surjective, and quasi-compact or
locally of finite presentation. A homomorphism `f : A_{S'} ⟶ B_{S'}` is the base change of a
homomorphism `A ⟶ B` if and only if its pullbacks along the two projections `S' ×_S S' ⟶ S'`
agree. -/
theorem exists_baseChangeFunctor_map_eq_iff {A B : AbelianScheme S} (p : S' ⟶ S)
    [∀ {Z : Scheme.{u}} (q : Z ⟶ S), EffectiveEpi (pullback.fst q p)]
    (f : A.baseChange p ⟶ B.baseChange p) :
    (∃ g : A ⟶ B, (baseChangeFunctor p).map g = f) ↔
      baseChangeHomOfComp f (pullback.fst p p) rfl rfl =
        baseChangeHomOfComp f (pullback.snd p p) pullback.condition.symm
          pullback.condition.symm := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨g, rfl⟩
    -- As a term, since `(baseChangeFunctor p).obj A` is `A.baseChange p` only by definition
    -- (`baseChangeFunctor_obj`). The same holds for the other uses of this lemma below.
    exact (baseChangeHomOfComp_map ..).trans (baseChangeHomOfComp_map ..).symm
  -- Read `f` as a morphism between pullbacks in the category of schemes over `S'`; by definition,
  -- `(A.baseChange p).toOver` is `(Over.pullback p).obj A.toOver` (`baseChange_toOver`).
  let φ : (Over.pullback p).obj A.toOver ⟶ (Over.pullback p).obj B.toOver := toOverHom f
  have : IsMonHom φ := inferInstanceAs (IsMonHom (toOverHom f))
  have h' := congr((toOverHom $h).left ≫ B.baseChangeπ _)
  rw [baseChangeHomOfComp_left_baseChangeπ, baseChangeHomOfComp_left_baseChangeπ,
    baseChangeMap_def, baseChangeMap_def, baseChangeπ_def] at h'
  exact ⟨(homEquivIsMonHom A B).symm ⟨descendHom (X := A.toOver) (Y := B.toOver) p φ h',
      isMonHom_descendHom p φ h'⟩,
    toOverHom_injective <| (toOverHom_baseChangeFunctor_map p _).trans <|
      (congrArg (Over.pullback p).map (toOverHom_homEquivIsMonHom_symm_apply _)).trans
        (pullback_map_descendHom p φ h')⟩

section Field

variable {K : Type u} [Field K] {A B : AbelianScheme (Spec (.of K))} {T : Scheme.{u}}

variable (p : T ⟶ Spec (.of K))

/-- The pointwise criterion for descent from the spectrum of a residue field. The general
case is `AbelianScheme.exists_baseChangeFunctor_map_eq_iff_forall`. -/
private theorem exists_baseChangeFunctor_map_eq_of_residueField {t : T}
    (p : Spec (T.residueField t) ⟶ Spec (.of K)) (f : A.baseChange p ⟶ B.baseChange p)
    (h : ∀ (k : Type u) [Field k] (x y : Spec (.of k) ⟶ Spec (T.residueField t))
      (hxy : x ≫ p = y ≫ p),
      baseChangeHomOfComp f x rfl rfl = baseChangeHomOfComp f y hxy.symm hxy.symm) :
    ∃ g : A ⟶ B, (baseChangeFunctor p).map g = f := by
  refine (exists_baseChangeFunctor_map_eq_iff p f).mpr <|
    eq_of_baseChange_eq_on_connectedComponents_of_isIso_app
      (fun V ↦ isIso_app_baseChange_toOver_hom A (pullback.fst p p ≫ p) V.val) _ _
      fun s ↦ ⟨s, mem_connectedComponent, ?_⟩
  rw [← baseChangeHomOfComp_eq_iff _ (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm,
    baseChangeHomOfComp_baseChangeHomOfComp, baseChangeHomOfComp_baseChangeHomOfComp]
  exact h _ _ _ ((Category.assoc ..).trans <|
    congr(_ ≫ $(pullback.condition)).trans (Category.assoc ..).symm)

/-- **Over a field, descent of homomorphisms can be checked at points.** Let `T` be a scheme
over `K`. A homomorphism `f : A_T ⟶ B_T` is the base change of a homomorphism `A ⟶ B` over
`K` if and only if any two points of `T` with values in the same field over `K` pull `f` back to the
same homomorphism. Neither `T` nor `T ×_K T` need be reduced, and `T` need not be quasi-compact. -/
theorem exists_baseChangeFunctor_map_eq_iff_forall (f : A.baseChange p ⟶ B.baseChange p) :
    (∃ g : A ⟶ B, (baseChangeFunctor p).map g = f) ↔
      ∀ (k : Type u) [Field k] (x y : Spec (.of k) ⟶ T) (hxy : x ≫ p = y ≫ p),
        baseChangeHomOfComp f x rfl rfl = baseChangeHomOfComp f y hxy.symm hxy.symm := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨g, rfl⟩ k _ x y hxy
    exact (baseChangeHomOfComp_map ..).trans (baseChangeHomOfComp_map ..).symm
  have hT (V : T.affineOpens) := isIso_app_baseChange_toOver_hom A p V.val
  obtain hempty | ⟨⟨t⟩⟩ := isEmpty_or_nonempty T
  -- Over the empty scheme all homomorphisms agree, so the trivial homomorphism descends `f`.
  · exact ⟨homMk 1 (IsMonHom.one_hom _) (IsMonHom.mul_hom _),
      eq_of_baseChange_eq_on_connectedComponents_of_isIso_app hT _ _ isEmptyElim⟩
  -- Otherwise descend the restriction of `f` to a point `t` of `T`.
  let i := T.fromSpecResidueField t
  obtain ⟨g, hg⟩ := exists_baseChangeFunctor_map_eq_of_residueField (i ≫ p)
    (baseChangeHomOfComp f i rfl rfl) fun k _ x y hxy ↦ by
      rw [baseChangeHomOfComp_baseChangeHomOfComp, baseChangeHomOfComp_baseChangeHomOfComp]
      exact h k (x ≫ i) (y ≫ i) (by simpa using hxy)
  -- The result agrees with `f` at every point `s` of `T`, as `s` and `t` have a common extension.
  refine ⟨g, eq_of_baseChange_eq_on_connectedComponents_of_isIso_app hT _ _ fun s ↦ ?_⟩
  let j := T.fromSpecResidueField s
  obtain ⟨k, _, _, _, y, hy⟩ := (i ≫ p).exists_comp_eq_specMap_comp_of_surjective
    (Ω := T.residueField s) (j ≫ p)
  let x := Spec.map (CommRingCat.ofHom (algebraMap (T.residueField s) k)) ≫ j
  have hxy : x ≫ p = (y ≫ i) ≫ p := by simpa only [x, Category.assoc] using hy.symm
  refine ⟨x (IsLocalRing.closedPoint _), ?_,
    (baseChangeFunctor_map_eq_iff_fromSpecResidueField x _ _).mp ?_⟩
  · have hs : x (IsLocalRing.closedPoint _) = s :=
      (Scheme.Hom.comp_apply _ j _).trans (T.fromSpecResidueField_apply s _)
    rw [hs]
    exact mem_connectedComponent
  refine (baseChangeHomOfComp_eq_iff x rfl rfl).mp <| (baseChangeHomOfComp_map ..).trans <|
    (baseChangeHomOfComp_map g (i ≫ p) y ((Category.assoc ..).symm.trans hxy.symm)).symm.trans ?_
  rw [hg, baseChangeHomOfComp_baseChangeHomOfComp]
  exact (h _ x (y ≫ i) hxy).symm

/-- **Homomorphisms of abelian varieties do not change along geometrically connected base change.**
Let `T` be a nonempty scheme over `K` such that `T ×_K T` is connected. Then every homomorphism
`A_T ⟶ B_T` is the base change of a unique homomorphism `A ⟶ B` over `K`. -/
theorem baseChangeFunctor_map_bijective_of_preconnectedSpace_pullback [Surjective p]
    [PreconnectedSpace ↥(pullback p p)] :
    Function.Bijective ((baseChangeFunctor p).map : (A ⟶ B) → _) := by
  obtain ⟨t, -⟩ := p.surjective (IsLocalRing.closedPoint K)
  let i := T.fromSpecResidueField t
  refine ⟨baseChangeFunctor_map_injective_of_isIso_app A p fun V ↦
      A.toOver.hom.isIso_app_of_universallyClosed_of_geometricallyIntegral V.val,
    fun f ↦ (exists_baseChangeFunctor_map_eq_iff_forall p f).mpr fun k _ x y hxy ↦ ?_⟩
  -- The two pullbacks of `f` to `T ×_K T` agree at a point of the diagonal, so everywhere by
  -- rigidity.
  have h : baseChangeHomOfComp f (pullback.fst p p) rfl rfl =
      baseChangeHomOfComp f (pullback.snd p p) pullback.condition.symm
        pullback.condition.symm := by
    apply injective_baseChange_map_of_field_of_isIso_app
      (fun V ↦ isIso_app_baseChange_toOver_hom A (pullback.fst p p ≫ p) V.val)
      (i ≫ pullback.diagonal p)
    refine (baseChangeHomOfComp_eq_iff _ rfl rfl).mp <|
      (baseChangeHomOfComp_baseChangeHomOfComp ..).trans
        (.trans ?_ (baseChangeHomOfComp_baseChangeHomOfComp ..).symm)
    congr 1
    exact (Category.assoc ..).trans <| .trans
      (by rw [pullback.diagonal_fst, pullback.diagonal_snd]) (Category.assoc ..).symm
  have h' := congr(baseChangeHomOfComp $h (pullback.lift x y hxy) (q' := x ≫ p) (g' := x ≫ p)
    (by simp) (by simp))
  convert (baseChangeHomOfComp_baseChangeHomOfComp ..).symm.trans
    (h'.trans (baseChangeHomOfComp_baseChangeHomOfComp ..)) using 1 <;> congr 1 <;> simp

end Field

end TauCeti.AlgebraicGeometry.AbelianScheme
