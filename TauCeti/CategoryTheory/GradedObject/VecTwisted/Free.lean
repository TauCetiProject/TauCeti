/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.Module
public import TauCeti.CategoryTheory.GradedObject.VecTwisted.Biproducts
public import TauCeti.CategoryTheory.Linear.SplitSimpleFamily
import TauCeti.CategoryTheory.ObjectProperty.Biproducts

/-!
# The free objects of `Vec^ω_G`

Let `R` be a commutative ring and `ω` a normalized `3`-cocycle on a monoid `G`. The objects of
`VecTwisted R G c` have finite projective components in finitely many degrees. Those with free
components (`TauCeti.VecTwisted.free`) are closed under tensor products and finite direct sums, so
they form a monoidal `R`-linear category with finite biproducts. Over a local ring, in particular
over a field, every object is free
(`TauCeti.VecTwisted.free_eq_top`).

The free objects `δ_g` of rank one are a split simple family of this category
(`TauCeti.VecTwisted.isSplitSimpleFamily_freeDelta`): a basis of each nonzero component of `X`
writes `X` as a finite direct sum of the objects `δ_g`.

## Main definitions

* `TauCeti.VecTwisted.free`: the free objects of `Vec^ω_G`, a full monoidal subcategory.
* `TauCeti.VecTwisted.freeDelta`: the object `δ_g` of this subcategory.

## Main results

* `TauCeti.VecTwisted.isSplitSimpleFamily_freeDelta`: the objects `δ_g` are a split simple family.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], Example 2.3.8.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory

universe u

namespace TauCeti.VecTwisted

variable {R G : Type u} [CommRing R] [Monoid G] (c : GradedObject.TwistingCocycle (Additive G) R)

/-- The free objects of `Vec^ω_G`: every homogeneous component is a free module. -/
def free : ObjectProperty (VecTwisted R G c) := fun X ↦ ∀ n, Module.Free R (X.obj n)

variable {c}

/-- An object is free exactly when all its homogeneous components are free modules. -/
theorem free_iff (X : VecTwisted R G c) : free c X ↔ ∀ n, Module.Free R (X.obj n) := Iff.rfl

/-- The free objects are closed under isomorphism. -/
instance : (free c).IsClosedUnderIsomorphisms where
  of_iso {X Y} i hX := (free_iff Y).mpr fun n ↦
    have := (free_iff X).mp hX n
    let l : X.obj n ≃ₗ[R] Y.obj n :=
      ((CategoryTheory.GradedObject.eval n).mapIso ((forget c).mapIso i)).toLinearEquiv
    .of_equiv l

/-- A finite product of free objects is free. -/
theorem free_pi {J : Type} [Finite J] (X : J → VecTwisted R G c) (h : ∀ j, free c (X j)) :
    free c (pi X) := (free_iff _).mpr fun n ↦ by
  have (j : J) := (free_iff _).mp (h j) n
  rw [pi_obj]
  exact inferInstanceAs (Module.Free R (∀ j, (X j).obj n))

/-- The free objects are closed under finite products. -/
instance : (free c).IsClosedUnderFiniteProducts :=
  ObjectProperty.isClosedUnderFiniteProducts_of_prop_biproduct _ fun _ _ X h ↦
    (free c).prop_of_iso (biproduct.uniqueUpToIso X (piBiconeIsBilimit X))
      (by simpa only [piBicone_pt] using free_pi X h)

/-- The free objects of `Vec^ω_G` have finite biproducts. -/
instance : HasFiniteBiproducts (free c).FullSubcategory := .of_hasFiniteProducts

/-- Over a local ring, in particular over a field, every object of `Vec^ω_G` is free, because finite
projective modules are. -/
@[simp]
theorem free_eq_top [IsLocalRing R] : free c = ⊤ := by
  ext X
  exact iff_of_true ((free_iff X).mpr fun _ ↦ Module.free_of_flat_of_isLocalRing) trivial

variable [DecidableEq G]

/-- The object `δ_g` is free. -/
theorem free_delta (g : G) : free c (delta g) :=
  (free_iff _).mpr fun n ↦ by
    rw [delta_obj]
    exact CategoryTheory.GradedObject.free_single_obj _ (ModuleCat.of R R) n

/-- The unit is free, and tensor products of free objects are free. -/
instance : (free c).IsMonoidal where
  -- The unit and the tensor product of `Vec^ω_G` are by definition those of graded modules
  -- (`TwistedGradedObject.tensorUnit_eq` and `TwistedGradedObject.tensorObj_eq`).
  prop_unit := (free_iff _).mpr fun n ↦
    CategoryTheory.GradedObject.free_single_obj 0 (𝟙_ (ModuleCat R)) n
  prop_tensor X Y hX hY := (free_iff _).mpr fun n ↦
    have := (free_iff _).mp hX
    have := (free_iff _).mp hY
    CategoryTheory.GradedObject.free_tensorObj X.obj Y.obj n

/-- The object `δ_g` as a free object of `Vec^ω_G`. -/
abbrev freeDelta (g : G) : (free c).FullSubcategory := ⟨delta g, free_delta g⟩

/-- The morphisms from the lines `δ_g` given by basis vectors and the coordinate morphisms to these
lines are dual to each other. -/
private theorem deltaHom_basis_comp_toDelta_coord (X : VecTwisted R G c) {s : Set G}
    {κ : s → Type*} (b : ∀ g : s, Module.Basis (κ g) R (X.obj (Additive.ofMul g.val)))
    [DecidableEq (Σ g, κ g)] (j k : Σ g, κ g) :
    deltaHom X j.fst.val (b j.fst j.snd) ≫ toDelta X k.fst.val ((b k.fst).coord k.snd) =
      if h : j = k then eqToHom (by rw [h]) else 0 := by
  obtain rfl | hjk := eq_or_ne j k
  · rw [deltaHom_comp_toDelta]
    simp
  · rw [dite_eq_right hjk]
    obtain ⟨g, m⟩ := j
    obtain ⟨g', m'⟩ := k
    obtain rfl | hg := eq_or_ne g g'
    · have hm : m ≠ m' := fun h ↦ hjk (by rw [h])
      rw [deltaHom_comp_toDelta]
      simp [Finsupp.single_eq_of_ne hm.symm]
    · exact delta_hom_eq_zero (Subtype.coe_injective.ne hg) _

/-- For bases of the nonzero components of `X`, the identity of `X` is the sum of the coordinate
morphisms to the lines `δ_g` followed by the morphisms from `δ_g` given by the basis vectors. -/
private theorem sum_toDelta_comp_deltaHom (X : VecTwisted R G c) (s : Set G) [Fintype s]
    (hs : ∀ g ∉ s, IsZero (X.obj (Additive.ofMul g))) {κ : s → Type*} [∀ g, Fintype (κ g)]
    (b : ∀ g : s, Module.Basis (κ g) R (X.obj (Additive.ofMul g.val))) :
    ∑ k : Σ g, κ g, toDelta X k.fst.val ((b k.fst).coord k.snd) ≫
      deltaHom X k.fst.val (b k.fst k.snd) = 𝟙 X := by
  classical
  refine hom_ext_deltaHom fun g x ↦ ?_
  rw [Preadditive.comp_sum, Category.comp_id, Fintype.sum_sigma]
  by_cases hg : g ∈ s
  · rw [Fintype.sum_eq_single ⟨g, hg⟩ fun h hne ↦ Finset.sum_eq_zero fun k _ ↦ by
      rw [← Category.assoc, delta_hom_eq_zero (fun e ↦ hne (Subtype.ext e.symm))
        (deltaHom X g x ≫ _), Limits.zero_comp]]
    simp only [deltaHom_comp_toDelta_assoc, Linear.smul_comp, Category.id_comp,
      Module.Basis.coord_apply]
    simp only [← deltaHomEquiv_symm_apply, ← map_smul, ← map_sum]
    exact congrArg _ ((b ⟨g, hg⟩).sum_repr x)
  · have := ModuleCat.isZero_iff_subsingleton.mp (hs g hg)
    rw [Subsingleton.elim x 0, ← deltaHomEquiv_symm_apply, map_zero]
    simp

/-- **The lines `δ_g` are a split simple family of free objects of `Vec^ω_G`**: they have scalar
endomorphisms, there are no nonzero morphisms between different ones, and every object with free
components is a finite direct sum of them. -/
theorem isSplitSimpleFamily_freeDelta : IsSplitSimpleFamily R (freeDelta (c := c)) where
  bijective_algebraMap g := by
    -- The inclusion is fully faithful, so it identifies the endomorphisms of `δ_g`.
    have h : (free c).ι.mapEndAlgHom R (freeDelta g) ∘ algebraMap R (End (freeDelta g)) =
        algebraMap R (End (delta (c := c) g)) :=
      funext ((free c).ι.mapEndAlgHom R (freeDelta g)).commutes
    refine (Function.Bijective.of_comp_iff' (((free c).ι.mapEndAlgHom_bijective_iff R _).mpr
      ⟨(free c).ι.map_injective, (free c).ι.map_surjective⟩) _).mp ?_
    rw [h]
    exact bijective_algebraMap_delta g
  homOrthogonal g h hgh := ⟨fun f f' ↦ ObjectProperty.hom_ext _ <|
    (delta_hom_eq_zero hgh f.hom).trans (delta_hom_eq_zero hgh f'.hom).symm⟩
  exists_iso_biproduct X := by
    classical
    let s : Set G := {g | Additive.ofMul g ∈ X.obj.obj.support}
    have hs : s.Finite := ((CategoryTheory.GradedObject.hasFiniteSupport_iff_finite _).mp
      X.obj.hasFiniteSupport).preimage Additive.ofMul.injective.injOn
    have := hs.fintype
    have := (free_iff _).mp X.property
    let b (g : s) := Module.Free.chooseBasis R (X.obj.obj (Additive.ofMul g.val))
    let e := Fintype.equivFin (Σ g : s, Module.Free.ChooseBasisIndex R
      (X.obj.obj (Additive.ofMul g.val)))
    have hsum := sum_toDelta_comp_deltaHom X.obj s
      (fun g hg ↦ not_not.mp (mt (CategoryTheory.GradedObject.mem_support _ _).mpr hg)) b
    let p (k) : X ⟶ freeDelta (e.symm k).fst.val :=
      ObjectProperty.homMk (toDelta X.obj _ ((b _).coord (e.symm k).snd))
    let i (k) : freeDelta (e.symm k).fst.val ⟶ X :=
      ObjectProperty.homMk (deltaHom X.obj _ (b _ (e.symm k).snd))
    have hip (j k) : i j ≫ p k = if h : j = k then eqToHom (by rw [h]) else 0 := by
      refine ObjectProperty.hom_ext _ ((deltaHom_basis_comp_toDelta_coord X.obj b _ _).trans ?_)
      obtain rfl | h := eq_or_ne j k
      · simp
      · simp [h]
    let B : Bicone fun k ↦ freeDelta (c := c) (e.symm k).fst.val :=
      { pt := X, π := p, ι := i, ι_π := fun j k ↦ (hip j k).trans (by congr) }
    have htotal : ∑ k, B.π k ≫ B.ι k = 𝟙 B.pt := by
      refine ObjectProperty.hom_ext _ (((free c).ι.map_sum _ _).trans ?_)
      exact (e.symm.sum_comp fun k ↦ toDelta X.obj k.fst.val ((b k.fst).coord k.snd) ≫
        deltaHom X.obj k.fst.val (b k.fst k.snd)).trans hsum
    exact ⟨Fin _, inferInstance, fun k ↦ (e.symm k).fst.val,
      ⟨biproduct.uniqueUpToIso _ (isBilimitOfTotal B htotal)⟩⟩

end TauCeti.VecTwisted
