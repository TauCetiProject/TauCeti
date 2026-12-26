/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.GradedObject.VecTwisted.Linear
public import TauCeti.CategoryTheory.Linear.SplitSimpleFamily

/-!
# The free objects of `Vec^ω_G`

Let `R` be a commutative ring and `ω` a normalized `3`-cocycle on a monoid `G`. The objects of
`VecTwisted R G c` have finite projective components in finitely many degrees. Those with free
components (`TauCeti.VecTwisted.free`) are closed under tensor products and finite direct sums, so
they form a monoidal `R`-linear category with finite biproducts. Over a field every object is free
(`TauCeti.VecTwisted.free_eq_top`).

The free objects `δ_g` of rank one are a split simple family of this category
(`TauCeti.VecTwisted.isSplitSimpleFamily_freeDelta`): a basis of each nonzero component of `X`
writes `X` as a finite direct sum of the objects `δ_g`.

## Main definitions

* `TauCeti.VecTwisted.free`: the free objects of `Vec^ω_G`, a full monoidal subcategory.
* `TauCeti.VecTwisted.freeDelta`: the object `δ_g` of this subcategory.
* `TauCeti.VecTwisted.toDelta`: the morphism `X ⟶ δ_g` given by a linear functional on the
  component of `X` in degree `g`.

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
instance : (free c).IsClosedUnderFiniteProducts where
  isClosedUnderLimitsOfShape J _ :=
    { limitsOfShape_le := by
        rintro X ⟨p⟩
        exact (free c).prop_of_iso (p.isLimit.conePointsIsoOfNatIso
          (piBiconeIsBilimit fun j ↦ p.diag.obj ⟨j⟩).isLimit Discrete.natIsoFunctor).symm
          (by simpa only [Bicone.toCone_pt, piBicone_pt] using
            free_pi _ fun j ↦ p.prop_diag_obj ⟨j⟩) }

/-- The free objects of `Vec^ω_G` have finite biproducts. -/
instance : HasFiniteBiproducts (free c).FullSubcategory := .of_hasFiniteProducts

section Field

variable {k : Type u} [Field k] {c : GradedObject.TwistingCocycle (Additive G) k}

/-- Over a field every object of `Vec^ω_G` is free. -/
@[simp]
theorem free_eq_top : free c = ⊤ := by
  ext X
  exact iff_of_true ((free_iff X).mpr fun _ ↦ inferInstance) trivial

end Field

variable [DecidableEq G]

/-- The object `δ_g` is free. -/
theorem free_delta (g : G) : free c (delta g) :=
  (free_iff _).mpr fun n ↦ by
    rw [delta_obj]
    exact CategoryTheory.GradedObject.free_single_obj _ (ModuleCat.of R R) n

/-- The unit is free, and tensor products of free objects are free. -/
instance : (free c).IsMonoidal where
  prop_unit := (free_iff _).mpr fun n ↦
    CategoryTheory.GradedObject.free_single_obj 0 (𝟙_ (ModuleCat R)) n
  prop_tensor X Y hX hY := (free_iff _).mpr fun n ↦
    have := (free_iff _).mp hX
    have := (free_iff _).mp hY
    CategoryTheory.GradedObject.free_tensorObj X.obj Y.obj n

/-- Two morphisms out of `X` agree as soon as they agree on homogeneous elements. -/
theorem hom_ext_deltaHom {X Y : VecTwisted R G c} {f f' : X ⟶ Y}
    (h : ∀ g x, deltaHom X g x ≫ f = deltaHom X g x ≫ f') : f = f' :=
  ObjectProperty.hom_ext _ <| CategoryTheory.GradedObject.hom_ext _ _ fun n ↦ by
    obtain ⟨g, rfl⟩ := Additive.ofMul.surjective n
    refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ (deltaHomEquiv Y g).symm.injective ?_)
    simpa only [deltaHom_comp, deltaHomEquiv_symm_apply] using h g x

/-- There are no nonzero morphisms between the lines in distinct degrees. -/
theorem delta_hom_eq_zero {g h : G} (hgh : g ≠ h) (f : delta (c := c) g ⟶ delta h) : f = 0 :=
  hom_ext_delta <| by
    rw [(isZero_delta_obj_of_ne (c := c) h (Additive.ofMul.injective.ne hgh)).eq_of_tgt
      (f.hom (Additive.ofMul g)) ((0 : delta g ⟶ delta h).hom (Additive.ofMul g))]

/-- The morphism `X ⟶ δ_g` given by a linear functional on the component of `X` in degree `g`. -/
def toDelta (X : VecTwisted R G c) (g : G) (f : X.obj (Additive.ofMul g) →ₗ[R] R) :
    X ⟶ delta g :=
  ObjectProperty.homMk fun n ↦ if h : n = Additive.ofMul g then
      eqToHom (congrArg X.obj h) ≫ ModuleCat.ofHom f ≫ (deltaObjIso g n h).inv
    else 0

/-- The components of `VecTwisted.toDelta`: the functional in degree `g`, and zero elsewhere. -/
theorem toDelta_hom (X : VecTwisted R G c) (g : G) (f : X.obj (Additive.ofMul g) →ₗ[R] R)
    (n : Additive G) :
    (toDelta X g f).hom n = if h : n = Additive.ofMul g then
      eqToHom (congrArg X.obj h) ≫ ModuleCat.ofHom f ≫ (deltaObjIso g n h).inv
    else 0 := (rfl)

/-- `VecTwisted.toDelta X g f` sends `x` in degree `g` to the multiple by `f x` of the element of
`δ_g` corresponding to `1`. -/
theorem toDelta_hom_apply (X : VecTwisted R G c) (g : G) (f : X.obj (Additive.ofMul g) →ₗ[R] R)
    (x : X.obj (Additive.ofMul g)) :
    ((toDelta X g f).hom (Additive.ofMul g)).hom x =
      f x • (deltaObjIso (c := c) g (Additive.ofMul g) rfl).inv.hom 1 := by
  rw [← map_smul, smul_eq_mul, mul_one]
  simp [toDelta_hom]

/-- The morphism `δ_g ⟶ X` given by `x`, followed by the morphism `X ⟶ δ_g` given by a functional
`f`, is multiplication by `f x`. -/
@[reassoc]
theorem deltaHom_comp_toDelta (X : VecTwisted R G c) (g : G)
    (f : X.obj (Additive.ofMul g) →ₗ[R] R) (x : X.obj (Additive.ofMul g)) :
    deltaHom X g x ≫ toDelta X g f = f x • 𝟙 (delta g) :=
  hom_ext_delta <| by
    rw [deltaHom_comp, deltaHom_apply, toDelta_hom_apply]
    simp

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
    obtain ⟨hi, hs⟩ := bijective_algebraMap_delta (c := c) g
    refine ⟨fun r s h ↦ hi (End.ext ?_), fun f ↦ ?_⟩
    · simpa [Algebra.algebraMap_eq_smul_one] using congr(($h).asHom.hom)
    · obtain ⟨r, hr⟩ := hs (End.of f.asHom.hom)
      refine ⟨r, End.ext (ObjectProperty.hom_ext _ ?_)⟩
      simpa [Algebra.algebraMap_eq_smul_one] using congr(($hr).asHom)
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
    refine ⟨Fin _, inferInstance, fun k ↦ (e.symm k).fst.val,
      ⟨⟨biproduct.lift p, biproduct.desc i, ?_, ?_⟩⟩⟩
    · rw [biproduct.lift_desc]
      refine ObjectProperty.hom_ext _ (((free c).ι.map_sum _ _).trans ?_)
      exact (e.symm.sum_comp fun k ↦ toDelta X.obj k.fst.val ((b k.fst).coord k.snd) ≫
        deltaHom X.obj k.fst.val (b k.fst k.snd)).trans hsum
    · refine biproduct.hom_ext' _ _ fun j ↦ biproduct.hom_ext _ _ fun k ↦ ?_
      simp [hip, biproduct.ι_π]

end TauCeti.VecTwisted
