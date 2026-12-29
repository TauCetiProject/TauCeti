/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Algebra.Homology.Refinements
public import Mathlib.Algebra.Homology.Augment
public import TauCeti.Algebra.Homology.HomotopyCofiber
public import TauCeti.AlgebraicTopology.CyclicObject.Precyclic

/-!
# The norm cone of a precyclic object

Let `X` be a precyclic object of a preadditive category, with Hochschild boundary `b`, bar boundary
`b'` and norm `N : (X, b) ⟶ (X, b')`. Its norm cone is the chain complex

```text
D₀ = X₁,    Dₙ = Xₙ₊₁ ⊕ Xₙ for n > 0,    d (x, y) = (b' x - N y, - b y),
```

the mapping cone of `-N` between the complexes `(X, b)` and `(X, b')` with their terms of degree `0`
removed. If the bar complex `(X, b')` is acyclic, as it is for the ordered configurations of an
infinite set, then the norm cone is quasi-isomorphic to `(X, b)`, by the chain map which is `b'` in
degree `0` and `(x, y) ↦ (-1)ⁿ y` in degree `n > 0`.

Compared with `(X, b)`, the norm cone has a summand `Xₙ₊₁` in degree `n`, so that a chain map out of
it can use one point more. Weibel uses the norm cone of the points of the projective plane in
general position to map the third homology of `GL₃` of a field to its pre-Bloch group.

This is not `TauCeti.PrecyclicObject.mixedCone`, the mapping cone of `1 - T : (X, b') ⟶ (X, b)`.

## Main definitions

* `TauCeti.PrecyclicObject.normCone`: the norm cone.
* `TauCeti.PrecyclicObject.normConeInBar`, `TauCeti.PrecyclicObject.normConeInHochschild`: the
  inclusions of `Xₙ₊₁` in the terms of degrees `n` and `n + 1`.
* `TauCeti.PrecyclicObject.normConeXZeroIso`, `TauCeti.PrecyclicObject.normConeXSuccIso`: the terms
  of the norm cone.
* `TauCeti.PrecyclicObject.normConeFunctor`: the norm cone as a functor.
* `TauCeti.PrecyclicObject.normConeToHochschild`: the chain map from the norm cone to `(X, b)`.

## Main results

* `TauCeti.PrecyclicObject.quasiIso_normConeToHochschild`: the map to `(X, b)` is a
  quasi-isomorphism when `(X, b')` is acyclic.

## References

* C. A. Weibel, *The K-book: an introduction to algebraic K-theory*, Graduate Studies in
  Mathematics 145, AMS, 2013, Definition VI.5.9 and (5.9.1).
-/

public section

open CategoryTheory Limits HomologicalComplex homotopyCofiber

namespace TauCeti

universe v u

namespace PrecyclicObject

section Preadditive

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]
  (X : PrecyclicObject C) {Y Z : PrecyclicObject C} (n : ℕ)

/-- The norm cone of a precyclic object `X`: the mapping cone of `-N : (X, b) ⟶ (X, b')`, after
removal of the terms of degree `0` of both complexes. Its term is `X₁` in degree `0` and
`Xₙ₊₁ ⊕ Xₙ` in degree `n > 0`, and its differential is `(x, y) ↦ (b' x - N y, - b y)`. -/
noncomputable def normCone : ChainComplex C ℕ :=
  homotopyCofiber (-(ChainComplex.truncate.map X.cyclicNormHom))

/-- The inclusion of `Xₙ₊₁`, as a term of the bar complex, in the term of degree `n` of the norm
cone. -/
noncomputable def normConeInBar : X.obj (n + 1) ⟶ X.normCone.X n :=
  inrX (-(ChainComplex.truncate.map X.cyclicNormHom)) n

/-- The inclusion of `Xₙ₊₁`, as a term of the Hochschild complex, in the term of degree `n + 1` of
the norm cone. -/
noncomputable def normConeInHochschild : X.obj (n + 1) ⟶ X.normCone.X (n + 1) :=
  inlX (-(ChainComplex.truncate.map X.cyclicNormHom)) n (n + 1) rfl

instance : Mono (X.normConeInBar n) :=
  have : SplitMono (X.normConeInBar n) := ⟨sndX _ n, inrX_sndX _ n⟩
  this.mono

/-! ### The differential -/

/-- On the summands of the bar complex, the differential of the norm cone is `b'`. -/
@[reassoc (attr := simp)]
lemma normConeInBar_d :
    X.normConeInBar (n + 1) ≫ X.normCone.d (n + 1) n =
      X.barBoundary (n + 1) ≫ X.normConeInBar n := by
  simp only [normCone, normConeInBar, homotopyCofiber_d, inrX_d, ChainComplex.truncate_obj_d,
    barComplex_d]

/-- On `X₁` in degree `1`, the differential of the norm cone is `-N`. -/
@[reassoc (attr := simp)]
lemma normConeInHochschild_zero_d :
    X.normConeInHochschild 0 ≫ X.normCone.d 1 0 =
      -((X.cyclicNorm 1).asHom ≫ X.normConeInBar 0) := by
  refine (inlX_d' (-(ChainComplex.truncate.map X.cyclicNormHom)) 1 0 rfl (by simp)).trans ?_
  simp only [neg_f_apply, ChainComplex.truncate_map_f, cyclicNormHom_f, Preadditive.neg_comp,
    normConeInBar]
  -- the terms of the truncated complexes are those of `X` by definition
  rfl

/-- On the summands of the Hochschild complex, the differential of the norm cone is `(-N, -b)`. -/
@[reassoc (attr := simp)]
lemma normConeInHochschild_succ_d :
    X.normConeInHochschild (n + 1) ≫ X.normCone.d (n + 1 + 1) (n + 1) =
      -((X.cyclicNorm (n + 1 + 1)).asHom ≫ X.normConeInBar (n + 1)) -
        X.hochschildBoundary (n + 1) ≫ X.normConeInHochschild n := by
  refine (inlX_d (-(ChainComplex.truncate.map X.cyclicNormHom)) (n + 1 + 1) (n + 1) n rfl
    rfl).trans ?_
  simp only [neg_f_apply, ChainComplex.truncate_map_f, cyclicNormHom_f, ChainComplex.truncate_obj_d,
    hochschildComplex_d, Preadditive.neg_comp, normConeInBar, normConeInHochschild, sub_eq_neg_add]
  -- the terms of the truncated complexes are those of `X` by definition
  rfl

/-! ### The terms -/

/-- The term of degree `0` of the norm cone is `X₁`. -/
noncomputable def normConeXZeroIso : X.normCone.X 0 ≅ X.obj 1 where
  hom := sndX (-(ChainComplex.truncate.map X.cyclicNormHom)) 0
  inv := X.normConeInBar 0
  hom_inv_id := sndX_inrX _ 0 (by simp)
  inv_hom_id := inrX_sndX _ 0

@[simp]
lemma normConeXZeroIso_inv : X.normConeXZeroIso.inv = X.normConeInBar 0 := (rfl)

@[reassoc (attr := simp)]
lemma normConeInBar_zero_normConeXZeroIso_hom :
    X.normConeInBar 0 ≫ X.normConeXZeroIso.hom = 𝟙 _ :=
  X.normConeXZeroIso.inv_hom_id

/-- The term of degree `n + 1` of the norm cone is `Xₙ₊₂ ⊞ Xₙ₊₁`. -/
noncomputable def normConeXSuccIso :
    X.normCone.X (n + 1) ≅ X.obj (n + 1 + 1) ⊞ X.obj (n + 1) :=
  XIsoBiprod (-(ChainComplex.truncate.map X.cyclicNormHom)) (n + 1) n rfl ≪≫ biprod.braiding _ _

@[reassoc (attr := simp)]
lemma normConeInBar_normConeXSuccIso_hom :
    X.normConeInBar (n + 1) ≫ (X.normConeXSuccIso n).hom = biprod.inl := by
  ext <;> simp [normCone, normConeInBar, normConeXSuccIso]

@[reassoc (attr := simp)]
lemma normConeInHochschild_normConeXSuccIso_hom :
    X.normConeInHochschild n ≫ (X.normConeXSuccIso n).hom = biprod.inr := by
  ext <;> simp [normCone, normConeInHochschild, normConeXSuccIso]

@[reassoc (attr := simp)]
lemma inl_normConeXSuccIso_inv :
    biprod.inl ≫ (X.normConeXSuccIso n).inv = X.normConeInBar (n + 1) := by
  rw [Iso.comp_inv_eq, normConeInBar_normConeXSuccIso_hom]

@[reassoc (attr := simp)]
lemma inr_normConeXSuccIso_inv :
    biprod.inr ≫ (X.normConeXSuccIso n).inv = X.normConeInHochschild n := by
  rw [Iso.comp_inv_eq, normConeInHochschild_normConeXSuccIso_hom]

variable {X} in
/-- Morphisms out of the term of degree `0` of the norm cone agree if they agree on `X₁`. -/
lemma normCone_X_zero_hom_ext {A : C} {f g : X.normCone.X 0 ⟶ A}
    (h : X.normConeInBar 0 ≫ f = X.normConeInBar 0 ≫ g) : f = g := by
  rwa [← cancel_epi X.normConeXZeroIso.inv, normConeXZeroIso_inv]

variable {X n} in
/-- Morphisms out of the term of degree `n + 1` of the norm cone agree if they agree on both
summands. -/
lemma normCone_X_succ_hom_ext {A : C} {f g : X.normCone.X (n + 1) ⟶ A}
    (h₁ : X.normConeInBar (n + 1) ≫ f = X.normConeInBar (n + 1) ≫ g)
    (h₂ : X.normConeInHochschild n ≫ f = X.normConeInHochschild n ≫ g) : f = g := by
  rw [← cancel_epi (X.normConeXSuccIso n).inv]
  ext <;> simpa

variable {X} in
/-- Chain maps out of the norm cone agree if they agree on the two families of summands. -/
lemma normCone_hom_ext {K : ChainComplex C ℕ} {f g : X.normCone ⟶ K}
    (h₁ : ∀ n, X.normConeInBar n ≫ f.f n = X.normConeInBar n ≫ g.f n)
    (h₂ : ∀ n, X.normConeInHochschild n ≫ f.f (n + 1) = X.normConeInHochschild n ≫ g.f (n + 1)) :
    f = g := by
  ext (_ | n)
  · exact normCone_X_zero_hom_ext (h₁ 0)
  · exact normCone_X_succ_hom_ext (h₁ (n + 1)) (h₂ n)

/-! ### Functoriality -/

variable {X}

/-- The chain map of norm cones induced by a morphism of precyclic objects. -/
noncomputable def normConeMap (f : X ⟶ Y) : X.normCone ⟶ Y.normCone :=
  mapArrowHom _ _ (fun j ↦ ⟨j + 1, rfl⟩)
    (Arrow.homMk (ChainComplex.truncate.map (hochschildComplexMap f))
      (ChainComplex.truncate.map (barComplexMap f)) (by
        simp only [Arrow.mk_hom, Preadditive.comp_neg, Preadditive.neg_comp, ← Functor.map_comp,
          hochschildComplexMap_comp_cyclicNormHom]))

@[reassoc (attr := simp)]
lemma normConeInBar_normConeMap (f : X ⟶ Y) :
    X.normConeInBar n ≫ (normConeMap f).f n = f.app (n + 1) ≫ Y.normConeInBar n := by
  simp only [normCone, normConeInBar, normConeMap, inrX_mapArrowHom_f, Arrow.homMk_right,
    ChainComplex.truncate_map_f, barComplexMap_f]

@[reassoc (attr := simp)]
lemma normConeInHochschild_normConeMap (f : X ⟶ Y) :
    X.normConeInHochschild n ≫ (normConeMap f).f (n + 1) =
      f.app (n + 1) ≫ Y.normConeInHochschild n := by
  simp only [normCone, normConeInHochschild, normConeMap, inlX_mapArrowHom_f, Arrow.homMk_left,
    ChainComplex.truncate_map_f, hochschildComplexMap_f]

@[simp]
lemma normConeMap_id : normConeMap (𝟙 X) = 𝟙 _ :=
  normCone_hom_ext (by simp) (by simp)

@[reassoc]
lemma normConeMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    normConeMap (f ≫ g) = normConeMap f ≫ normConeMap g :=
  normCone_hom_ext (by simp) (by simp)

variable (C) in
/-- The norm cone as a functor from precyclic objects to chain complexes. -/
@[expose, simps]
noncomputable def normConeFunctor : PrecyclicObject C ⥤ ChainComplex C ℕ where
  obj X := X.normCone
  map f := normConeMap f
  map_comp := normConeMap_comp

/-! ### The map to the Hochschild complex -/

variable (X)

/-- The chain map from `(X, b')` without its term of degree `0` to `(X, b)` which is `b'` in degree
`0` and vanishes in the other degrees. -/
private def truncateBarToHochschild :
    ChainComplex.truncate.obj X.barComplex ⟶ X.hochschildComplex where
  f
    | 0 => X.barBoundary 0
    | _ + 1 => 0
  comm' := by
    rintro _ (_ | n) rfl <;> simp

omit [HasBinaryBiproducts C] in
/-- In degree `0`, `truncateBarToHochschild` is `b'`. -/
private lemma truncateBarToHochschild_f_zero :
    X.truncateBarToHochschild.f 0 = X.barBoundary 0 := rfl

omit [HasBinaryBiproducts C] in
/-- In positive degrees, `truncateBarToHochschild` vanishes. -/
private lemma truncateBarToHochschild_f_succ : X.truncateBarToHochschild.f (n + 1) = 0 := rfl

/-- The homotopy defining the chain map from the norm cone to `(X, b)`: up to sign, the identity of
`Xₙ₊₁`. -/
private def truncateNormHomotopy :
    Homotopy ((-(ChainComplex.truncate.map X.cyclicNormHom)) ≫ X.truncateBarToHochschild) 0 where
  hom i j := if h : i + 1 = j then (-1 : ℤ) ^ (i + 1) • eqToHom (congrArg X.obj h) else 0
  zero i j h := dite_eq_right h
  comm n := by
    rw [prevD_eq _ (show (ComplexShape.down ℕ).Rel (n + 1) n from rfl)]
    cases n with
    | zero =>
      have h : (X.cyclicNorm 1).asHom ≫ X.barBoundary 0 = X.hochschildBoundary 0 := by
        rw [cyclicNorm_comp_barBoundary, cyclicNorm_def]
        simp
      rw [dNext_eq_zero _ _ (by simp)]
      simp [truncateBarToHochschild_f_zero, h]
    | succ n =>
      rw [dNext_eq _ (show (ComplexShape.down ℕ).Rel (n + 1) n from rfl)]
      simp [truncateBarToHochschild_f_succ, pow_succ]

/-- The chain map from the norm cone of `X` to its Hochschild complex `(X, b)`: it is
`b' : X₁ ⟶ X₀` in degree `0`, and in degree `n > 0` it is `(-1)ⁿ` times the projection of
`Xₙ₊₁ ⊕ Xₙ` to `Xₙ`. -/
noncomputable def normConeToHochschild : X.normCone ⟶ X.hochschildComplex :=
  desc _ X.truncateBarToHochschild X.truncateNormHomotopy

/-- In degree `0`, the map from the norm cone to the Hochschild complex is `b'`. -/
@[reassoc (attr := simp)]
lemma normConeInBar_zero_normConeToHochschild :
    X.normConeInBar 0 ≫ X.normConeToHochschild.f 0 = X.barBoundary 0 := by
  simp only [normCone, normConeInBar, normConeToHochschild, inrX_desc_f,
    truncateBarToHochschild_f_zero]

/-- In positive degrees, the map from the norm cone to the Hochschild complex vanishes on the
summands of the bar complex. -/
@[reassoc (attr := simp)]
lemma normConeInBar_succ_normConeToHochschild :
    X.normConeInBar (n + 1) ≫ X.normConeToHochschild.f (n + 1) = 0 := by
  simp only [normCone, normConeInBar, normConeToHochschild, inrX_desc_f,
    truncateBarToHochschild_f_succ]

/-- On the summands of the Hochschild complex, the map from the norm cone to the Hochschild complex
is the identity up to sign. -/
@[reassoc (attr := simp)]
lemma normConeInHochschild_normConeToHochschild :
    X.normConeInHochschild n ≫ X.normConeToHochschild.f (n + 1) =
      (-1 : ℤ) ^ (n + 1) • 𝟙 (X.obj (n + 1)) := by
  simp [normCone, normConeInHochschild, normConeToHochschild, truncateNormHomotopy]

variable {X} in
/-- The map from the norm cone to the Hochschild complex is natural. -/
@[reassoc]
lemma normConeMap_comp_normConeToHochschild (f : X ⟶ Y) :
    normConeMap f ≫ Y.normConeToHochschild =
      X.normConeToHochschild ≫ hochschildComplexMap f := by
  refine normCone_hom_ext (fun n ↦ ?_) (by simp)
  cases n <;> simp

end Preadditive

/-! ### Comparison when the bar complex is acyclic -/

section Abelian

variable {C : Type u} [Category.{v} C] [Abelian C] (X : PrecyclicObject C)

/-- In every degree, the map from the norm cone to the Hochschild complex is an epimorphism, if the
bar complex is exact in degree `0`. -/
private lemma epi_normConeToHochschild_f (h : X.barComplex.ExactAt 0) (n : ℕ) :
    Epi (X.normConeToHochschild.f n) := by
  cases n with
  | zero =>
    have : Epi (X.barBoundary 0) := by
      have := (X.barComplex.exactAt_iff' 1 0 0 (by simp) (by simp)).1 h
      rw [← barComplex_d]
      exact (ShortComplex.exact_iff_epi _ (by simp)).1 this
    exact epi_of_epi_fac X.normConeInBar_zero_normConeToHochschild
  | succ n =>
    have : Epi ((-1 : ℤ) ^ (n + 1) • 𝟙 (X.obj (n + 1))) := by
      rcases neg_one_pow_eq_or ℤ (n + 1) with h | h
      · rw [h, one_smul]
        infer_instance
      · rw [h, neg_one_zsmul]
        infer_instance
    exact epi_of_epi_fac (X.normConeInHochschild_normConeToHochschild n)

/-- A cycle of the norm cone in the kernel of the map to the Hochschild complex comes from a cycle
of the bar complex. -/
private lemma exists_comp_normConeInBar_eq {n : ℕ} {A : C} (z : A ⟶ X.normCone.X n)
    (hz : z ≫ X.normConeToHochschild.f n = 0)
    (hd : z ≫ X.normCone.d n ((ComplexShape.down ℕ).next n) = 0) :
    ∃ y : A ⟶ X.obj (n + 1), y ≫ X.normConeInBar n = z ∧ y ≫ X.barBoundary n = 0 := by
  cases n with
  | zero =>
    have hy : (z ≫ X.normConeXZeroIso.hom) ≫ X.normConeInBar 0 = z := by
      rw [← normConeXZeroIso_inv, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    refine ⟨_, hy, ?_⟩
    rw [← normConeInBar_zero_normConeToHochschild, ← Category.assoc, hy, hz]
  | succ n =>
    -- `z = (y, u)`, and the map to the Hochschild complex sends `z` to `u`, up to sign
    obtain ⟨y, u, rfl⟩ : ∃ (y : A ⟶ X.obj (n + 1 + 1)) (u : A ⟶ X.obj (n + 1)),
        z = y ≫ X.normConeInBar (n + 1) + u ≫ X.normConeInHochschild n := by
      -- the norm cone and its inclusions are those of the mapping cone of `-N` by definition
      obtain ⟨p, q, h⟩ : ∃ (p : X.normCone.X (n + 1) ⟶ X.obj (n + 1 + 1))
          (q : X.normCone.X (n + 1) ⟶ X.obj (n + 1)),
          p ≫ X.normConeInBar (n + 1) + q ≫ X.normConeInHochschild n = 𝟙 _ :=
        ⟨_, _, (add_comm _ _).trans <| fstX_inlX_add_sndX_inrX
          (-(ChainComplex.truncate.map X.cyclicNormHom)) (n + 1) n rfl⟩
      refine ⟨z ≫ p, z ≫ q, ?_⟩
      rw [Category.assoc, Category.assoc, ← Preadditive.comp_add, h, Category.comp_id]
    have hu : u = 0 := by
      rcases neg_one_pow_eq_or ℤ (n + 1) with h | h <;> simpa [h] using hz
    refine ⟨y, by simp [hu], ?_⟩
    rw [ChainComplex.next_nat_succ, hu, zero_comp, add_zero, Category.assoc, normConeInBar_d,
      ← Category.assoc] at hd
    exact (cancel_mono (X.normConeInBar n)).1 (hd.trans zero_comp.symm)

/-- **The norm cone computes the homology of the Hochschild complex** when the bar complex is
acyclic: the map from the norm cone of `X` to `(X, b)` is then a quasi-isomorphism. -/
theorem quasiIso_normConeToHochschild (h : X.barComplex.Acyclic) :
    QuasiIso X.normConeToHochschild := by
  have hepi (n : ℕ) : Epi (X.normConeToHochschild.f n) := X.epi_normConeToHochschild_f (h 0) n
  have : Epi X.normConeToHochschild := HomologicalComplex.epi_of_epi_f _ hepi
  let S := ShortComplex.mk (kernel.ι X.normConeToHochschild) X.normConeToHochschild
    (kernel.condition _)
  have hS : S.ShortExact := { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel _) }
  have hSn := (HomologicalComplex.shortExact_iff_degreewise_shortExact S).1 hS
  have hf (n : ℕ) : S.f.f n ≫ S.g.f n = 0 := (S.map (HomologicalComplex.eval C _ n)).zero
  -- the kernel is acyclic, as its cycles are those of the bar complex; below, `S.X₂` and `S.g` are
  -- the norm cone and its map to `(X, b)` by definition of `S`
  refine hS.quasiIso_g_iff.2 fun n ↦
    (S.X₁.exactAt_iff_exact_up_to_refinements (n + 1) n _ (by simp) rfl).2 fun A x hx ↦ ?_
  obtain ⟨y, hy, hyb⟩ := X.exists_comp_normConeInBar_eq (x ≫ S.f.f n)
    (by rw [Category.assoc]; exact (x ≫= hf n).trans comp_zero)
    (by rw [Category.assoc]; exact (x ≫= S.f.comm _ _).trans (by rw [reassoc_of% hx, zero_comp]))
  obtain ⟨A', π, hπ, w, hw⟩ := (X.barComplex.exactAt_iff_exact_up_to_refinements
    (n + 1 + 1) (n + 1) n (by simp) (by simp)).1 (h (n + 1)) y (by rwa [barComplex_d])
  rw [barComplex_d] at hw
  have := (hSn (n + 1)).mono_f
  have := (hSn n).mono_f
  obtain ⟨l, hl⟩ : ∃ l : A' ⟶ S.X₁.X (n + 1), l ≫ S.f.f (n + 1) = w ≫ X.normConeInBar (n + 1) :=
    ⟨_, (hSn (n + 1)).exact.lift_f _ ((Category.assoc ..).trans
      ((w ≫= X.normConeInBar_succ_normConeToHochschild n).trans comp_zero))⟩
  refine ⟨A', π, hπ, l, (cancel_mono (S.f.f n)).1 ?_⟩
  calc (π ≫ x) ≫ S.f.f n = (w ≫ X.barBoundary (n + 1)) ≫ X.normConeInBar n := by
        rw [Category.assoc, ← hy, ← hw, Category.assoc]
    _ = (w ≫ X.normConeInBar (n + 1)) ≫ X.normCone.d (n + 1) n := by
        rw [Category.assoc, Category.assoc, normConeInBar_d]
    _ = (l ≫ S.f.f (n + 1)) ≫ S.X₂.d (n + 1) n := hl.symm =≫ _
    _ = (l ≫ S.X₁.d (n + 1) n) ≫ S.f.f n := by
        rw [Category.assoc, S.f.comm, Category.assoc]

end Abelian

end PrecyclicObject

end TauCeti
