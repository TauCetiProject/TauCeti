/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.GroupPairing
public import TauCeti.AlgebraicGeometry.Morphisms.FpqcCover
public import TauCeti.AlgebraicGeometry.PicardFunctor.Rigidity
import TauCeti.AlgebraicGeometry.PicardFunctor.Rigidified.Sheaf

/-!
# Descent of pairings of line bundle classes along fpqc covers

Let `A'` be a monoid object of `Over S`, for instance an abelian scheme over `S`, such that line
bundles rigidified along the unit section of `A'` have no nontrivial automorphisms, over any base
change. Let `f : A ⟶ A₁` be a morphism over `S` which is an fpqc cover.

* `LineBundleClass.eq_of_pullback_whiskerRight_eq`: a class on `A₁ × A'` is determined by its
  pullbacks along `f × 1 : A × A' ⟶ A₁ × A'` and along the unit section `x ↦ (x, 1)`.
* `LineBundleClass.pullback_whiskerLeft_one_eq_self`: a class `c` on `A₁ × A'` that
  becomes trivial on `A × A'` is the pullback of its restriction to the unit section.
* `LineBundleClass.pairing_eq_of_isFpqcCover`: an identity between two pairings, evaluated at points
  of `A₁` and `A'`, holds if it holds at the points of `A₁` that come from `A`.
* `LineBundleClass.pairing_eq_of_pullback_eq`: two classes on a commutative monoid object with the
  same pullback along a homomorphism that is an fpqc cover have the same pairing.

## References

* The statements follow `New.Variety.eq_pull_zero_section` and
  `New.Variety.pairing_eq_of_fpqc_cover` in `src/Lib/Shimura/AbelianScheme/Pairings.lean`, and
  `pairing_smul_eq_of_comp_eq_smul` in `src/Lib/Shimura/CongruenceRelation/HeckeNeighbours.lean`, of
  https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, which descends
  from https://github.com/lsernau/grh-lean. There they are proved with frames of cocycles, and here
  with the sheaf property of the rigidified Picard functor.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj

open scoped CategoryTheory.MonObj

namespace TauCeti

namespace AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

namespace LineBundleClass

variable {S : Scheme.{u}} {A A₁ A' : Over S} [MonObj A']

/-- Let `f : A ⟶ A₁` be an fpqc cover over `S`, and `A'` a monoid object over `S` for which
rigidified line bundles have trivial automorphisms. Two classes on `A₁ × A'` are equal if their
pullbacks along `f × 1 : A × A' ⟶ A₁ × A'` are equal and their restrictions to the unit section
`x ↦ (x, 1)` are equal. -/
theorem eq_of_pullback_whiskerRight_eq
    (hA' : HasTrivialRigidifiedAutomorphisms A'.hom η[A'].left
      (η[A'].w.trans Over.tensorUnit_hom))
    (f : A ⟶ A₁) [IsFpqcCover f.left] {c d : LineBundleClass (A₁ ⊗ A').left}
    (hcover : pullback (f ▷ A').left c = pullback (f ▷ A').left d)
    (hunit : pullback (CartesianMonoidalCategory.lift (𝟙 A₁) 1).left c =
      pullback (CartesianMonoidalCategory.lift (𝟙 A₁) 1).left d) : c = d := by
  let hη := η[A'].w.trans Over.tensorUnit_hom
  have hsec (T : Over S) :
      baseChangeSection A'.hom η[A'].left hη T =
        (CartesianMonoidalCategory.lift (𝟙 T) (1 : T ⟶ A')).left := by
    rw [baseChangeSection_eq_lift_left, Hom.one_def]
  -- It suffices that a class with trivial pullbacks is trivial.
  suffices key : ∀ e : LineBundleClass (A₁ ⊗ A').left, pullback (f ▷ A').left e = 1 →
      pullback (CartesianMonoidalCategory.lift (𝟙 A₁) 1).left e = 1 → e = 1 from
    div_eq_one.1 (key (c / d) (by rw [pullback_div, hcover, div_self'])
      (by rw [pullback_div, hunit, div_self']))
  intro e he hes
  -- `e` is the class of a line bundle rigidified along the unit section.
  obtain ⟨a, ha⟩ : e ∈ Set.range (RigidifiedLineBundleClass.toLineBundleClass
      (s := baseChangeSection A'.hom η[A'].left hη A₁)) :=
    (Set.ext_iff.1 RigidifiedLineBundleClass.range_toLineBundleClass e).2
      ((congrArg (fun s ↦ pullback s e) (hsec A₁)).trans hes)
  -- The rigidified class is trivial on the cover, hence trivial.
  have hsheaf := (isSheaf_iff_isSheaf_of_type _ _).1
    ((Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget CommGrpCat)).1
      (isSheaf_rigidifiedPicardFunctor_fpqc_of_hasTrivialRigidifiedAutomorphisms
        A'.hom η[A'].left hη hA'))
  have hmem : Sieve.ofArrows (fun _ : Unit ↦ A) (fun _ ↦ f) ∈ Scheme.fpqcTopology.over S A₁ := by
    rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows, Sieve.ofArrows,
      Presieve.ofArrows_pUnit.{0}]
    exact Precoverage.generate_mem_toGrothendieck
      ((isFpqcCover_iff_singleton_mem_fpqcPrecoverage f.left).1 ‹_›)
  have hone : RigidifiedLineBundleClass.toLineBundleClass
      (1 : RigidifiedLineBundleClass (baseChangeSection A'.hom η[A'].left hη A)) = 1 :=
    RigidifiedLineBundleClass.toLineBundleClass_one
  have hf : (rigidifiedPicardFunctor A'.hom η[A'].left hη).map f.op a = 1 := by
    refine RigidifiedLineBundleClass.toLineBundleClass_injective_of_comp_eq_id
      (baseChangeSection_fst A'.hom η[A'].left hη A) ?_
    rw [rigidifiedPicardFunctor_map_apply, RigidifiedLineBundleClass.toLineBundleClass_pullback]
    exact ((congrArg _ ha).trans he).trans hone.symm
  have ha₁ : a = 1 := (hsheaf.isSeparated _ hmem).ext fun Y g hg ↦ by
    obtain ⟨Z, k, l, ⟨⟩, rfl⟩ := hg
    rw [op_comp, Functor.map_comp]
    exact congrArg ((rigidifiedPicardFunctor A'.hom η[A'].left hη).map k.op).hom
      (hf.trans (map_one ((rigidifiedPicardFunctor A'.hom η[A'].left hη).map f.op).hom).symm)
  rw [← ha, ha₁, RigidifiedLineBundleClass.toLineBundleClass_one]

/-- Let `f : A ⟶ A₁` be an fpqc cover over `S`, and `A'` a monoid object over `S` for which
rigidified line bundles have trivial automorphisms. A class `c` on `A₁ × A'` whose pullback to
`A × A'` is trivial is its own pullback along `(x, y) ↦ (x, 1)`. -/
theorem pullback_whiskerLeft_one_eq_self
    (hA' : HasTrivialRigidifiedAutomorphisms A'.hom η[A'].left
      (η[A'].w.trans Over.tensorUnit_hom))
    (f : A ⟶ A₁) [IsFpqcCover f.left] {c : LineBundleClass (A₁ ⊗ A').left}
    (hc : pullback (f ▷ A').left c = 1) : pullback (A₁ ◁ (1 : A' ⟶ A')).left c = c := by
  refine eq_of_pullback_whiskerRight_eq hA' f ?_ ?_
  · rw [pullback_comp, ← Over.comp_left, ← whisker_exchange, Over.comp_left, ← pullback_comp, hc,
      pullback_one]
  · rw [pullback_comp, ← Over.comp_left, lift_whiskerLeft, MonObj.comp_one]

/-- **Descent of pairings.** Let `f : A ⟶ A₁` be an fpqc cover over `S`, and `A'` a monoid object
over `S` for which rigidified line bundles have trivial automorphisms. Let `c` and `c'` be classes
on monoid objects `B` and `B'`, let `a : A₁ ⟶ B` and `a' : A₁ ⟶ B'` be morphisms over `S`, and let
`b : A' ⟶ B` and `b' : A' ⟶ B'` be homomorphisms. If `⟨a (f x), b y⟩_c = ⟨a' (f x), b' y⟩_{c'}`
for all points `x` of `A` and `y` of `A'`, then `⟨a x, b y⟩_c = ⟨a' x, b' y⟩_{c'}` for all points
`x` of `A₁` and `y` of `A'`. -/
theorem pairing_eq_of_isFpqcCover {B B' : Over S} [MonObj B] [MonObj B']
    (hA' : HasTrivialRigidifiedAutomorphisms A'.hom η[A'].left
      (η[A'].w.trans Over.tensorUnit_hom))
    (f : A ⟶ A₁) [IsFpqcCover f.left] {c : LineBundleClass B.left} {c' : LineBundleClass B'.left}
    (a : A₁ ⟶ B) (b : A' ⟶ B) [IsMonHom b] (a' : A₁ ⟶ B') (b' : A' ⟶ B') [IsMonHom b']
    (hcover : ∀ ⦃T : Over S⦄ (x : T ⟶ A) (y : T ⟶ A'),
      pairing c (x ≫ f ≫ a) (y ≫ b) = pairing c' (x ≫ f ≫ a') (y ≫ b'))
    ⦃T : Over S⦄ (x : T ⟶ A₁) (y : T ⟶ A') :
    pairing c (x ≫ a) (y ≫ b) = pairing c' (x ≫ a') (y ≫ b') := by
  -- It suffices to compare the pairings at the universal point of `A₁ × A'`.
  suffices huniv : pairing c (fst A₁ A' ≫ a) (snd A₁ A' ≫ b) =
      pairing c' (fst A₁ A' ≫ a') (snd A₁ A' ≫ b') by
    simpa only [pullback_pairing, lift_fst_assoc, lift_snd_assoc] using
      congrArg (pullback (CartesianMonoidalCategory.lift x y).left) huniv
  refine eq_of_pullback_whiskerRight_eq hA' f ?_ ?_
  · simpa only [pullback_pairing, whiskerRight_fst_assoc, whiskerRight_snd_assoc] using
      hcover (fst A A') (snd A A')
  · simp only [pullback_pairing, lift_snd_assoc, MonObj.one_comp, pairing_one_right]

/-- Let `g : G₀ ⟶ G` and `g' : G₀ ⟶ G'` be homomorphisms of monoid objects over `S` such that `g` is
an fpqc cover, and suppose that rigidified line bundles for `G₀` have trivial automorphisms. Let `c`
and `c'` be classes on `G` and `G'` with the same pullback to `G₀`. If `e : G ⟶ G` and
`j : G ⟶ G'` satisfy `e (g z) = g (e₀ z)` and `j (g z) = g' (e₀ z)` for a morphism `e₀ : G₀ ⟶ G₀`,
then `⟨e u, g v⟩_c = ⟨j u, g' v⟩_{c'}` for all points `u` of `G` and `v` of `G₀`. -/
theorem pairing_comp_eq_of_pullback_eq {G₀ G G' : Over S} [MonObj G₀] [MonObj G] [MonObj G']
    (hG₀ : HasTrivialRigidifiedAutomorphisms G₀.hom η[G₀].left
      (η[G₀].w.trans Over.tensorUnit_hom))
    (g : G₀ ⟶ G) [IsMonHom g] [IsFpqcCover g.left] (g' : G₀ ⟶ G') [IsMonHom g']
    {c : LineBundleClass G.left} {c' : LineBundleClass G'.left}
    (hc : pullback g.left c = pullback g'.left c') {e₀ : G₀ ⟶ G₀} {e : G ⟶ G} {j : G ⟶ G'}
    (he : g ≫ e = e₀ ≫ g) (hj : g ≫ j = e₀ ≫ g') ⦃T : Over S⦄ (u : T ⟶ G) (v : T ⟶ G₀) :
    pairing c (u ≫ e) (v ≫ g) = pairing c' (u ≫ j) (v ≫ g') :=
  pairing_eq_of_isFpqcCover hG₀ g e g j g' (fun T x y ↦ by
    simpa only [he, hj, pairing_pullback, Category.assoc] using
      congrArg (fun d ↦ pairing d (x ≫ e₀) y) hc) u v

/-- Let `g : G₀ ⟶ G` be a homomorphism of monoid objects over `S`, with `G` commutative, that is an
fpqc cover, and suppose that rigidified line bundles for `G₀` and for `G` have trivial
automorphisms. Two classes on `G` with the same pullback along `g` have the same pairing. -/
theorem pairing_eq_of_pullback_eq {G₀ G : Over S} [MonObj G₀] [MonObj G] [IsCommMonObj G]
    (hG₀ : HasTrivialRigidifiedAutomorphisms G₀.hom η[G₀].left
      (η[G₀].w.trans Over.tensorUnit_hom))
    (hG : HasTrivialRigidifiedAutomorphisms G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom))
    (g : G₀ ⟶ G) [IsMonHom g] [IsFpqcCover g.left] {c d : LineBundleClass G.left}
    (hcd : pullback g.left c = pullback g.left d) ⦃T : Over S⦄ (u v : T ⟶ G) :
    pairing c u v = pairing d u v := by
  -- Descend along `g` in one variable, exchange the variables, and descend in the other one.
  have h := pairing_eq_of_isFpqcCover hG g (𝟙 G) (𝟙 G) (𝟙 G) (𝟙 G) (c := c) (c' := d)
    fun T x y ↦ by
      simpa only [Category.comp_id, pairing_comm _ (x ≫ g)] using
        pairing_comp_eq_of_pullback_eq hG₀ g g hcd (e₀ := 𝟙 G₀) (e := 𝟙 G) (j := 𝟙 G)
          (by simp) (by simp) y x
  simpa only [Category.comp_id] using h u v

end LineBundleClass

end AlgebraicGeometry

end TauCeti
