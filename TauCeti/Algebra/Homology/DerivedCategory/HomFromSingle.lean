/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
public import TauCeti.Algebra.Homology.Ext.Basic
import TauCeti.Algebra.Homology.DerivedCategory.TStructure

/-!
# Maps from an object of finite projective dimension

For an object `S` of projective dimension less than `d` in an abelian category, write `S[-n]`
for `S` placed in degree `n`. The finite range below allows one to compare maps from `S[-n]`
into unbounded complexes when testing compactness.

* `DerivedCategory.isIso_coyoneda_map_truncGEπ`: the projection to the truncation in degrees
  at least `p` induces a bijection on maps from `S[-n]` if `p - 1 + d ≤ n`.
* `DerivedCategory.isIso_coyoneda_map_of_isIso_homologyFunctor_map`: a morphism that induces
  isomorphisms on cohomology in degrees `n - d < i ≤ n` induces a bijection on maps from `S[-n]`.

## References

* P. Scholze, *Étale cohomology of diamonds*, proof of Proposition 20.17, p. 121,
  for the use of a uniform cohomological bound in the compactness argument.
-/

public section

open CategoryTheory Limits Opposite Pretriangulated

universe w v u

namespace DerivedCategory

open TStructure

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
  (S : C) (d : ℕ) [HasProjectiveDimensionLT S d]

/-- If the projective dimension of `S` is less than `d` and `p - 1 + d ≤ n`, the projection
to the truncation in degrees at least `p` induces a bijection on maps from `S` in degree `n`. -/
lemma isIso_coyoneda_map_truncGEπ (X : DerivedCategory C) (p n : ℤ) (h : p - 1 + d ≤ n) :
    IsIso ((coyoneda.obj (op ((singleFunctor C n).obj S))).map ((t.truncGEπ p).app X)) := by
  have hT := t.triangleLTGE_distinguished p X
  suffices Function.Bijective (fun f : (singleFunctor C n).obj S ⟶ X ↦
      f ≫ (t.truncGEπ p).app X) from (CategoryTheory.isIso_iff_bijective _).2 this
  refine ⟨fun f g hfg ↦ ?_, fun f ↦ ?_⟩
  · have hz : (f - g) ≫ (t.truncGEπ p).app X = 0 := by
      rw [Preadditive.sub_comp, sub_eq_zero]
      exact hfg
    obtain ⟨a, ha⟩ := Triangle.coyoneda_exact₂ _ hT (f - g) hz
    have ha' := singleFunctor_hom_eq_zero_of_hasProjectiveDimensionLT S d (p := p - 1) h a
    rw [ha', zero_comp] at ha
    exact sub_eq_zero.mp ha
  · have := t.isLE_shift ((t.triangleLTGE p).obj X).obj₁ (p - 1) 1 (p - 2)
    obtain ⟨a, ha⟩ := Triangle.coyoneda_exact₃ _ hT f
      (singleFunctor_hom_eq_zero_of_hasProjectiveDimensionLT S d (p := p - 2) (by lia) _)
    exact ⟨a, ha.symm⟩

/-- If the projective dimension of `S` is less than `d`, a morphism inducing isomorphisms
on cohomology in all degrees `n - d < i ≤ n` induces a bijection on maps from `S` in degree `n`. -/
theorem isIso_coyoneda_map_of_isIso_homologyFunctor_map (n : ℤ) {X Y : DerivedCategory C}
    (f : X ⟶ Y) (hf : ∀ i : ℤ, n - d < i → i ≤ n → IsIso ((homologyFunctor C i).map f)) :
    IsIso ((coyoneda.obj (op ((singleFunctor C n).obj S))).map f) := by
  -- The two naturality squares compare the same map before and after each truncation.
  let F := coyoneda.obj (op ((singleFunctor C n).obj S))
  let p := n - d + 1
  have hπ (Z : DerivedCategory C) : IsIso (F.map ((t.truncGEπ p).app Z)) :=
    isIso_coyoneda_map_truncGEπ S d Z p n (by dsimp [p]; lia)
  have hι (Z : DerivedCategory C) : IsIso (F.map ((t.truncLTι (n + 1)).app Z)) := by
    have : t.IsLE ((singleFunctor C n).obj S) (n + 1 - 1) :=
      t.isLE_of_le _ n _ (by lia)
    exact (CategoryTheory.isIso_iff_bijective _).2
      ⟨fun _ _ h ↦ t.to_truncLT_obj_ext h,
        fun g ↦ ⟨t.liftTruncLT g n (n + 1) rfl, t.liftTruncLT_ι g n (n + 1) rfl⟩⟩
  have e := congr(F.map $((t.truncLTι (n + 1)).naturality f))
  rw [Functor.map_comp, Functor.map_comp, Functor.id_map] at e
  rw [← isIso_comp_left_iff (F.map ((t.truncLTι (n + 1)).app X)), ← e, isIso_comp_right_iff]
  have e' := congr(F.map $((t.truncGEπ p).naturality ((t.truncLT (n + 1)).map f)))
  rw [Functor.map_comp, Functor.map_comp, Functor.id_map] at e'
  rw [← isIso_comp_right_iff _ (F.map ((t.truncGEπ p).app ((t.truncLT (n + 1)).obj Y))),
    e', isIso_comp_left_iff]
  suffices IsIso ((t.truncGE p).map ((t.truncLT (n + 1)).map f)) by infer_instance
  refine (isIso_truncGE_map_iff_isIso_homologyFunctor_map _ p).2 fun i hi ↦ ?_
  rcases le_or_gt i n with h | h
  · have hi' : i < n + 1 := by lia
    have := isIso_homologyFunctor_map_truncLTι_app X hi'
    have := isIso_homologyFunctor_map_truncLTι_app Y hi'
    have := hf i (by dsimp [p] at hi; lia) h
    have eq := congr((homologyFunctor C i).map $((t.truncLTι (n + 1)).naturality f))
    rw [Functor.map_comp, Functor.map_comp, Functor.id_map] at eq
    rw [← isIso_comp_right_iff _ ((homologyFunctor C i).map ((t.truncLTι (n + 1)).app Y)), eq]
    infer_instance
  · exact (isZero_of_isLE _ n i h).isIso (isZero_of_isLE _ n i h) _

end DerivedCategory
