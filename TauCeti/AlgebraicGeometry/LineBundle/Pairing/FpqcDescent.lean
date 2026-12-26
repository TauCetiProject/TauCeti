/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Pairing.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.FpqcCover
public import TauCeti.AlgebraicGeometry.PicardFunctor.Rigidity
import TauCeti.AlgebraicGeometry.PicardFunctor.Rigidified.Sheaf
import TauCeti.CategoryTheory.Comma.Over.Pullback

/-!
# Descent of pairings of line bundle classes along fpqc covers

Let `A'` be a monoid object of `Over S`, for instance an abelian scheme over `S`, such that line
bundles rigidified along the unit section of `A'` have no nontrivial automorphisms, over any base
change. Let `f : A ⟶ A₁` be a morphism over `S` which is an fpqc cover.

* `LineBundleClass.eq_of_pullback_whiskerRight_eq`: a class on `A₁ × A'` is determined by its
  pullbacks along `f × 1 : A × A' ⟶ A₁ × A'` and along the unit section `x ↦ (x, 1)`.
* `LineBundleClass.pullback_whiskerLeft_one_eq_self`: a class `c` on `A₁ × A'` that
  becomes trivial on `A × A'` is the pullback of its restriction to the unit section.
* `LineBundleClass.pairing_eq_of_isFpqcCover`: for morphisms `a`, `a'` from `A₁` and homomorphisms
  `b`, `b'` from `A'`, the identity `⟨a x, b y⟩_c = ⟨a' x, b' y⟩_{c'}` holds for all points `x` of
  `A₁` and `y` of `A'` if it holds for the points `x` that come from `A`.
* `LineBundleClass.pairing_comp_eq_of_pullback_eq`: the case where the identity on `A` holds because
  `c` and `c'` have the same pullback along homomorphisms from one monoid object.
* `LineBundleClass.pairing_eq_of_pullback_eq`: two classes on a monoid object `G` with the same
  pullback along a homomorphism `G₀ ⟶ G` that is an fpqc cover have the same pairing, if
  rigidified line bundles for `G₀` have trivial automorphisms.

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
  have hmap := Over.pullback_map_left_eq_whiskerRight_left A' f
  have hsec : baseChangeSection A'.hom η[A'].left (η[A'].w.trans Over.tensorUnit_hom) A₁ =
      (CartesianMonoidalCategory.lift (𝟙 A₁) (1 : A₁ ⟶ A')).left := by
    rw [baseChangeSection_eq_lift_left, Hom.one_def]
  exact eq_of_pullback_map_eq _ _ _ hA' f (by rw [hmap]; exact hcover) (by rw [hsec]; exact hunit)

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

/-- Let `g : G₀ ⟶ G` and `g' : G₀ ⟶ G'` be homomorphisms of monoid objects over `S`, and suppose
that rigidified line bundles for `G₀` have trivial automorphisms. Let `c` and `c'` be classes on `G`
and `G'` with the same pullback to `G₀`. Let `f : A ⟶ A₁` be an fpqc cover over `S`. If
`e : A₁ ⟶ G` and `j : A₁ ⟶ G'` satisfy `e (f z) = g (e₀ z)` and `j (f z) = g' (e₀ z)` for a morphism
`e₀ : A ⟶ G₀`, then `⟨e u, g v⟩_c = ⟨j u, g' v⟩_{c'}` for all points `u` of `A₁` and `v` of
`G₀`. -/
theorem pairing_comp_eq_of_pullback_eq {G₀ G G' : Over S} [MonObj G₀] [MonObj G] [MonObj G']
    (hG₀ : HasTrivialRigidifiedAutomorphisms G₀.hom η[G₀].left
      (η[G₀].w.trans Over.tensorUnit_hom))
    (g : G₀ ⟶ G) [IsMonHom g] (g' : G₀ ⟶ G') [IsMonHom g']
    {c : LineBundleClass G.left} {c' : LineBundleClass G'.left}
    (hc : pullback g.left c = pullback g'.left c') (f : A ⟶ A₁) [IsFpqcCover f.left]
    {e₀ : A ⟶ G₀} {e : A₁ ⟶ G} {j : A₁ ⟶ G'} (he : f ≫ e = e₀ ≫ g) (hj : f ≫ j = e₀ ≫ g')
    ⦃T : Over S⦄ (u : T ⟶ A₁) (v : T ⟶ G₀) :
    pairing c (u ≫ e) (v ≫ g) = pairing c' (u ≫ j) (v ≫ g') :=
  pairing_eq_of_isFpqcCover hG₀ f e g j g' (fun T x y ↦ by
    simpa only [he, hj, pairing_pullback, Category.assoc] using
      congrArg (fun d ↦ pairing d (x ≫ e₀) y) hc) u v

/-- Let `g : G₀ ⟶ G` be a homomorphism of monoid objects over `S` that is an fpqc cover, and
suppose that rigidified line bundles for `G₀` have trivial automorphisms. Two classes on `G` with
the same pullback along `g` have the same pairing. -/
theorem pairing_eq_of_pullback_eq {G₀ G : Over S} [MonObj G₀] [MonObj G]
    (hG₀ : HasTrivialRigidifiedAutomorphisms G₀.hom η[G₀].left
      (η[G₀].w.trans Over.tensorUnit_hom))
    (g : G₀ ⟶ G) [IsMonHom g] [IsFpqcCover g.left] {c d : LineBundleClass G.left}
    (hcd : pullback g.left c = pullback g.left d) ⦃T : Over S⦄ (u v : T ⟶ G) :
    pairing c u v = pairing d u v := by
  -- Rigidified line bundles for `G` also have trivial automorphisms, by descent along `g`.
  have hG : HasTrivialRigidifiedAutomorphisms G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom) :=
    hG₀.of_flat_of_surjective g.left (Over.w g) _ _
  -- The pairings agree when the second point comes from `G₀`, by descent in the first variable.
  -- Descend in the second variable, which is the first factor of `G × G` here.
  have h : pairing c (snd G G) (fst G G) = pairing d (snd G G) (fst G G) := by
    refine eq_of_pullback_whiskerRight_eq hG g ?_ ?_
    · simpa only [pullback_pairing, whiskerRight_fst, whiskerRight_snd, Category.comp_id] using
        pairing_comp_eq_of_pullback_eq hG₀ g g hcd g (e₀ := 𝟙 G₀) (e := 𝟙 G) (j := 𝟙 G)
          (by simp) (by simp) (snd G₀ G) (fst G₀ G)
    · simp only [pullback_pairing, lift_snd, pairing_one_left]
  simpa only [pullback_pairing, lift_fst, lift_snd] using
    congrArg (pullback (CartesianMonoidalCategory.lift v u).left) h

end LineBundleClass

end AlgebraicGeometry

end TauCeti
