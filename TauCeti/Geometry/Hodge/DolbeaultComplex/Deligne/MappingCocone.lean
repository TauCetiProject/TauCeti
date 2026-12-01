/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.HomotopyCategory.MappingCocone.Relative
public import TauCeti.Geometry.Hodge.DolbeaultComplex.Deligne.Cone
public import TauCeti.Geometry.Hodge.DolbeaultComplex.Filtration

/-!
# The Deligne cone as a mapping cocone

For a real Dolbeault complex `A` and an integer `p`, the Deligne arrow is the map of real cochain
complexes

`φ : A_ℝ(p) ⊞ FᵖA ⟶ A`, `(r, f) ↦ f - r`,

from the biproduct of the twisted real part `A_ℝ(p)` and the Hodge filtration step `FᵖA` to `A`
(`TauCeti.Hodge.DolbeaultComplex.twistComplex`,
`TauCeti.Hodge.DolbeaultComplex.hodgeFiltrationComplex`,
`TauCeti.Hodge.DolbeaultComplex.totalComplex`). The real Deligne complex in twist `p` is its
homotopy fibre. This file identifies the explicit Deligne cone
`TauCeti.Hodge.DolbeaultComplex.deligneCone`, with terms `(r, f, ω)` and differential
`(r, f, ω) ↦ (d r, d f, f - r - d ω)`, with Mathlib's mapping cocone of `φ`, the mapping cone
`CochainComplex.mappingCone φ` shifted by `-1`. In degree `n` the isomorphism sends `(r, f, ω)` to
the vector whose relative coordinates
(`CochainComplex.mappingCocone.relativeCoordinates`) are `((r, f), ω)`; in these coordinates the
differential of the mapping cocone is `(a, b) ↦ (d a, φ a - d b)`.

Through this isomorphism the Deligne cone, and hence the small Deligne complex `D(A, p)` which is
homotopy equivalent to it, inherits the distinguished triangles of Mathlib's mapping cones. The
isomorphism is natural in morphisms of real Dolbeault complexes: a morphism induces a commutative
square of Deligne arrows, and the isomorphism carries the induced map of Deligne cones
`TauCeti.Hodge.DolbeaultComplex.deligneConeMap` to the shifted mapping cone map of that square.

## Main definitions

* `TauCeti.Hodge.DolbeaultComplex.deligneArrowSource`: the biproduct `A_ℝ(p) ⊞ FᵖA`.
* `TauCeti.Hodge.DolbeaultComplex.deligneArrow`: the Deligne arrow `A_ℝ(p) ⊞ FᵖA ⟶ A`.
* `TauCeti.Hodge.DolbeaultComplex.deligneConeIsoMappingCocone`: the isomorphism of the Deligne
  cone with the mapping cocone of the Deligne arrow.

## Main results

* `TauCeti.Hodge.DolbeaultComplex.deligneArrow_f_apply`: the Deligne arrow is `(r, f) ↦ f - r`.
* `TauCeti.Hodge.DolbeaultComplex.relativeCoordinates_deligneConeIsoMappingCocone_hom_f`: the
  relative coordinates of the image of `(r, f, ω)` are `((r, f), ω)`.
* `TauCeti.Hodge.DolbeaultComplex.Hom.deligneArrow_comp_totalMap`: the Deligne arrows commute with
  the maps induced by a morphism of real Dolbeault complexes.
* `TauCeti.Hodge.DolbeaultComplex.deligneConeMap_comp_deligneConeIsoMappingCocone_hom`: the
  isomorphism is natural.

## References

* J. I. Burgos Gil, J. Kramer, U. Kühn, *Cohomological arithmetic Chow rings*, J. Inst. Math.
  Jussieu 6 (2007), §5.1 and Definition 5.9.
-/

public section

open CategoryTheory Limits HomologicalComplex
open CochainComplex (mappingCocone mappingCone)
open CochainComplex.mappingCocone (relativeCoordinates)

namespace TauCeti.Hodge

universe u

namespace DolbeaultComplex

variable {A : Type u} [AddCommGroup A] [Module ℂ A] {𝒜 : ℤ × ℤ → Submodule ℂ A}
  (X : DolbeaultComplex 𝒜)

/-! ### The Deligne arrow -/

/-- The biproduct `A_ℝ(p) ⊞ FᵖA` of the twisted real part and the Hodge filtration step of a real
Dolbeault complex: the source of the Deligne arrow. -/
noncomputable abbrev deligneArrowSource (p : ℤ) : CochainComplex (ModuleCat.{u} ℝ) ℤ :=
  X.twistComplex p ⊞ X.hodgeFiltrationComplex p

/-- The Deligne arrow `A_ℝ(p) ⊞ FᵖA ⟶ A`, `(r, f) ↦ f - r`, the difference of the inclusions of the
Hodge filtration step and of the twisted real part. -/
noncomputable def deligneArrow (p : ℤ) : X.deligneArrowSource p ⟶ X.totalComplex :=
  biprod.desc (-X.twistToTotal p) (X.hodgeFiltrationToTotal p)

/-- On the twisted real part, the Deligne arrow is minus the inclusion. -/
@[reassoc (attr := simp)]
theorem inl_deligneArrow (p : ℤ) : biprod.inl ≫ X.deligneArrow p = -X.twistToTotal p :=
  biprod.inl_desc _ _

/-- On the Hodge filtration step, the Deligne arrow is the inclusion. -/
@[reassoc (attr := simp)]
theorem inr_deligneArrow (p : ℤ) :
    biprod.inr ≫ X.deligneArrow p = X.hodgeFiltrationToTotal p :=
  biprod.inr_desc _ _

/-- The Deligne arrow is `(r, f) ↦ f - r`. -/
theorem deligneArrow_f_apply (p n : ℤ) (x : (X.deligneArrowSource p).X n) :
    Subtype.val (p := (· ∈ totalPiece 𝒜 n)) ((X.deligneArrow p).f n x) =
      Subtype.val (p := (· ∈ hodgeFiltrationPiece 𝒜 p n))
          ((biprod.snd : X.deligneArrowSource p ⟶ _).f n x) -
        Subtype.val (p := (· ∈ X.twistPiece p n))
          ((biprod.fst : X.deligneArrowSource p ⟶ _).f n x) := by
  have hx := elementwise_of% biprod_total_f (X.twistComplex p) (X.hodgeFiltrationComplex p) n
  simp only [ModuleCat.hom_add, LinearMap.add_apply, ConcreteCategory.comp_apply] at hx
  rw [← hx x]
  simp only [deligneArrow, map_add,
    elementwise_of% biprod_inl_desc_f (-X.twistToTotal p) (X.hodgeFiltrationToTotal p) n,
    elementwise_of% biprod_inr_desc_f (-X.twistToTotal p) (X.hodgeFiltrationToTotal p) n,
    elementwise_of% biprod_inl_fst_f (X.twistComplex p) (X.hodgeFiltrationComplex p) n,
    elementwise_of% biprod_inl_snd_f (X.twistComplex p) (X.hodgeFiltrationComplex p) n,
    elementwise_of% biprod_inr_fst_f (X.twistComplex p) (X.hodgeFiltrationComplex p) n,
    elementwise_of% biprod_inr_snd_f (X.twistComplex p) (X.hodgeFiltrationComplex p) n,
    ModuleCat.hom_zero, LinearMap.zero_apply, add_zero, zero_add, neg_f_apply,
    ModuleCat.hom_neg, LinearMap.neg_apply]
  -- The terms of `totalComplex` are only definitionally the subtypes `totalPiece 𝒜 n`, so the
  -- coercion lemmas of submodules are applied up to that unfolding.
  refine (Submodule.coe_add (p := totalPiece 𝒜 n) _ _).trans ?_
  rw [sub_eq_neg_add]
  exact congrArg₂ (· + ·) ((Submodule.coe_neg (p := totalPiece 𝒜 n) _).trans
    (congrArg Neg.neg (X.twistToTotal_f_apply p n _))) (X.hodgeFiltrationToTotal_f_apply p n _)

/-- The term `Kⁿ` of the Deligne cone is the product of the terms of `A_ℝ(p)` and `FᵖA` in degree
`n` and of `A` in degree `n - 1`. -/
theorem deligneConePiece_eq_prod (p n : ℤ) :
    X.deligneConePiece p n =
      (X.twistPiece p n).prod ((hodgeFiltrationPiece 𝒜 p n).prod (totalPiece 𝒜 (n - 1))) := by
  ext x
  rw [Submodule.mem_prod, Submodule.mem_prod, mem_deligneConePiece, mem_twistPiece,
    mem_totalPiece, mem_hodgeFiltrationPiece, mem_totalPiece]

/-! ### Pair coordinates on the Deligne cone -/

section Coordinates

variable {X}

/-- The component `r` of a vector `(r, f, ω)` of the Deligne cone, in `A_ℝ(p)`. -/
private noncomputable def coneTwist (p n : ℤ) :
    X.deligneConePiece p n →ₗ[ℝ] (X.twistComplex p).X n :=
  (LinearMap.fst ℝ A (A × A)).restrict (p := X.deligneConePiece p n) (q := X.twistPiece p n)
    fun _ hx ↦ ((X.deligneConePiece_eq_prod p n).le hx).1

/-- The component `f` of a vector `(r, f, ω)` of the Deligne cone, in `FᵖA`. -/
private noncomputable def coneHodge (p n : ℤ) :
    X.deligneConePiece p n →ₗ[ℝ] (X.hodgeFiltrationComplex p).X n :=
  (LinearMap.fst ℝ A A ∘ₗ LinearMap.snd ℝ A (A × A)).restrict (p := X.deligneConePiece p n)
    (q := hodgeFiltrationPiece 𝒜 p n) fun _ hx ↦ ((X.deligneConePiece_eq_prod p n).le hx).2.1

/-- The component `ω` of a vector `(r, f, ω)` of the Deligne cone in degree `n`, in `Aᵠ` for
`q = n - 1`. -/
private noncomputable def coneTotal (p n q : ℤ) (hq : n - 1 = q) :
    X.deligneConePiece p n →ₗ[ℝ] (X.totalComplex).X q :=
  (LinearMap.snd ℝ A A ∘ₗ LinearMap.snd ℝ A (A × A)).restrict (p := X.deligneConePiece p n)
    (q := totalPiece 𝒜 q) fun _ hx ↦ hq ▸ ((X.deligneConePiece_eq_prod p n).le hx).2.2

private theorem coe_coneTwist (p n : ℤ) (x : X.deligneConePiece p n) :
    Subtype.val (p := (· ∈ X.twistPiece p n)) (coneTwist p n x) = x.val.1 :=
  (rfl)

private theorem coe_coneHodge (p n : ℤ) (x : X.deligneConePiece p n) :
    Subtype.val (p := (· ∈ hodgeFiltrationPiece 𝒜 p n)) (coneHodge p n x) = x.val.2.1 :=
  (rfl)

private theorem coe_coneTotal (p n q : ℤ) (hq : n - 1 = q) (x : X.deligneConePiece p n) :
    Subtype.val (p := (· ∈ totalPiece 𝒜 q)) (coneTotal p n q hq x) = x.val.2.2 :=
  (rfl)

/-- The pair coordinates `((r, f), ω)` of a vector `(r, f, ω)` of the Deligne cone. -/
private noncomputable def toPair (p n q : ℤ) (hq : n - 1 = q) :
    X.deligneConePiece p n →ₗ[ℝ] (X.deligneArrowSource p).X n × (X.totalComplex).X q :=
  (((biprod.inl : _ ⟶ X.deligneArrowSource p).f n).hom ∘ₗ coneTwist p n +
    ((biprod.inr : _ ⟶ X.deligneArrowSource p).f n).hom ∘ₗ coneHodge p n).prod
      (coneTotal p n q hq)

private theorem toPair_apply (p n q : ℤ) (hq : n - 1 = q) (x : X.deligneConePiece p n) :
    toPair p n q hq x =
      ((biprod.inl : _ ⟶ X.deligneArrowSource p).f n (coneTwist p n x) +
        (biprod.inr : _ ⟶ X.deligneArrowSource p).f n (coneHodge p n x), coneTotal p n q hq x) :=
  (rfl)

/-- The first projection of the pair `(r, f)` is `r`. -/
private theorem fst_inl_add_inr (p n : ℤ) (a : (X.twistComplex p).X n)
    (b : (X.hodgeFiltrationComplex p).X n) :
    (biprod.fst : X.deligneArrowSource p ⟶ _).f n
      ((biprod.inl : _ ⟶ X.deligneArrowSource p).f n a +
        (biprod.inr : _ ⟶ X.deligneArrowSource p).f n b) = a := by
  simp only [map_add,
    elementwise_of% biprod_inl_fst_f (X.twistComplex p) (X.hodgeFiltrationComplex p) n,
    elementwise_of% biprod_inr_fst_f (X.twistComplex p) (X.hodgeFiltrationComplex p) n,
    ModuleCat.hom_zero, LinearMap.zero_apply, add_zero]

/-- The second projection of the pair `(r, f)` is `f`. -/
private theorem snd_inl_add_inr (p n : ℤ) (a : (X.twistComplex p).X n)
    (b : (X.hodgeFiltrationComplex p).X n) :
    (biprod.snd : X.deligneArrowSource p ⟶ _).f n
      ((biprod.inl : _ ⟶ X.deligneArrowSource p).f n a +
        (biprod.inr : _ ⟶ X.deligneArrowSource p).f n b) = b := by
  simp only [map_add,
    elementwise_of% biprod_inl_snd_f (X.twistComplex p) (X.hodgeFiltrationComplex p) n,
    elementwise_of% biprod_inr_snd_f (X.twistComplex p) (X.hodgeFiltrationComplex p) n,
    ModuleCat.hom_zero, LinearMap.zero_apply, zero_add]

/-- The vector of the Deligne cone with pair coordinates `((r, f), ω)`. -/
private noncomputable def ofPair (p n q : ℤ) (hq : n - 1 = q) :
    (X.deligneArrowSource p).X n × (X.totalComplex).X q →ₗ[ℝ] X.deligneConePiece p n :=
  let K := (X.deligneArrowSource p).X n
  let L := (X.totalComplex).X q
  LinearMap.codRestrict (X.deligneConePiece p n)
    (((X.twistPiece p n).subtype ∘ₗ ((biprod.fst : X.deligneArrowSource p ⟶ _).f n).hom ∘ₗ
        LinearMap.fst ℝ K L).prod
      (((hodgeFiltrationPiece 𝒜 p n).subtype ∘ₗ
          ((biprod.snd : X.deligneArrowSource p ⟶ _).f n).hom ∘ₗ LinearMap.fst ℝ K L).prod
        ((totalPiece 𝒜 q).subtype ∘ₗ LinearMap.snd ℝ K L)))
    fun y ↦ (X.deligneConePiece_eq_prod p n).ge
      ⟨((biprod.fst : X.deligneArrowSource p ⟶ _).f n y.1).property,
        ((biprod.snd : X.deligneArrowSource p ⟶ _).f n y.1).property, hq ▸ y.2.property⟩

private theorem coe_ofPair (p n q : ℤ) (hq : n - 1 = q)
    (y : (X.deligneArrowSource p).X n × (X.totalComplex).X q) :
    (ofPair p n q hq y : A × A × A) =
      (Subtype.val (p := (· ∈ X.twistPiece p n))
          ((biprod.fst : X.deligneArrowSource p ⟶ _).f n y.1),
        Subtype.val (p := (· ∈ hodgeFiltrationPiece 𝒜 p n))
          ((biprod.snd : X.deligneArrowSource p ⟶ _).f n y.1),
        Subtype.val (p := (· ∈ totalPiece 𝒜 q)) y.2) :=
  (rfl)

private theorem ofPair_toPair (p n q : ℤ) (hq : n - 1 = q) (x : X.deligneConePiece p n) :
    ofPair p n q hq (toPair p n q hq x) = x := by
  apply Subtype.ext
  rw [coe_ofPair, toPair_apply, fst_inl_add_inr, snd_inl_add_inr]
  rfl

private theorem toPair_ofPair (p n q : ℤ) (hq : n - 1 = q)
    (y : (X.deligneArrowSource p).X n × (X.totalComplex).X q) :
    toPair p n q hq (ofPair p n q hq y) = y := by
  have hy := elementwise_of% biprod_total_f (X.twistComplex p) (X.hodgeFiltrationComplex p) n
  simp only [ModuleCat.hom_add, LinearMap.add_apply, ConcreteCategory.comp_apply] at hy
  rw [toPair_apply]
  exact Prod.ext (hy y.1) rfl

private theorem d_coneTwist (p n : ℤ) (x : X.deligneConePiece p n) :
    (X.twistComplex p).d n (n + 1) (coneTwist p n x) =
      coneTwist p (n + 1) ((X.deligneCone p).d n (n + 1) x) := by
  -- The terms of the complexes are only definitionally the subtypes, so the values are
  -- compared through the value lemmas rather than by rewriting.
  exact Subtype.ext ((X.realSubcomplex_d_apply rfl (coneTwist p n x)).trans
    ((congrArg X.d (coe_coneTwist p n x)).trans ((coe_coneTwist p (n + 1) _).trans
      (congrArg Prod.fst ((deligneCone_d_apply X p rfl x).trans
        (deligneConeDiff_apply X _)))).symm))

private theorem d_coneHodge (p n : ℤ) (x : X.deligneConePiece p n) :
    (X.hodgeFiltrationComplex p).d n (n + 1) (coneHodge p n x) =
      coneHodge p (n + 1) ((X.deligneCone p).d n (n + 1) x) := by
  -- As in `d_coneTwist`, the values are compared through the value lemmas.
  exact Subtype.ext ((X.realSubcomplex_d_apply rfl (coneHodge p n x)).trans
    ((congrArg X.d (coe_coneHodge p n x)).trans ((coe_coneHodge p (n + 1) _).trans
      (congrArg (fun y : A × A × A ↦ y.2.1)
        ((deligneCone_d_apply X p rfl x).trans (deligneConeDiff_apply X _)))).symm))

/-- In pair coordinates the differential of the Deligne cone is the differential
`(a, b) ↦ (d a, φ a - d b)` of the mapping cocone of the Deligne arrow `φ`. -/
private theorem toPair_d (p n q : ℤ) (hq : n - 1 = q) (x : X.deligneConePiece p n) :
    toPair p (n + 1) n (by omega) ((X.deligneCone p).d n (n + 1) x) =
      ((X.deligneArrowSource p).d n (n + 1) (toPair p n q hq x).1,
        (X.deligneArrow p).f n (toPair p n q hq x).1 -
          (X.totalComplex).d q n (toPair p n q hq x).2) := by
  refine (toPair_apply p (n + 1) n _ _).trans ?_
  rw [toPair_apply]
  refine Prod.ext ?_ ?_
  · simp only [map_add, elementwise_of% (biprod.inl : _ ⟶ X.deligneArrowSource p).comm n (n + 1),
      elementwise_of% (biprod.inr : _ ⟶ X.deligneArrowSource p).comm n (n + 1), d_coneTwist,
      d_coneHodge]
  · -- The terms of the complexes are only definitionally the subtypes, so the values are
    -- compared through the value lemmas rather than by rewriting.
    refine Subtype.ext ((coe_coneTotal p (n + 1) n _ _).trans ?_)
    refine (congrArg (fun y : A × A × A ↦ y.2.2)
      ((deligneCone_d_apply X p rfl x).trans (deligneConeDiff_apply X _))).trans ?_
    refine Eq.trans ?_ (Submodule.coe_sub (p := totalPiece 𝒜 n) _ _).symm
    refine congrArg₂ (· - ·) ((X.deligneArrow_f_apply p n _).trans ?_).symm
      ((X.realSubcomplex_d_apply (by omega) _).trans
        (congrArg X.d (coe_coneTotal p n q hq x))).symm
    rw [fst_inl_add_inr, snd_inl_add_inr]
    exact congrArg₂ (· - ·) (coe_coneHodge p n x) (coe_coneTwist p n x)

variable (X) in
/-- The term `Kⁿ` of the Deligne cone is the term in degree `n` of the mapping cocone of the
Deligne arrow, through the pair coordinates `((r, f), ω)` of `(r, f, ω)`. -/
private noncomputable def coneXEquiv (p n q : ℤ) (hq : n + -1 = q) :
    X.deligneConePiece p n ≃ₗ[ℝ] (mappingCocone (X.deligneArrow p)).X n :=
  LinearEquiv.ofLinearMap (toPair p n q (by omega)) (ofPair p n q (by omega))
      (LinearMap.ext (toPair_ofPair p n q _)) (LinearMap.ext (ofPair_toPair p n q _)) ≪≫ₗ
    (relativeCoordinates (X.deligneArrow p) n q hq).symm

private theorem relativeCoordinates_coneXEquiv (p n q : ℤ) (hq : n + -1 = q)
    (x : X.deligneConePiece p n) :
    relativeCoordinates (X.deligneArrow p) n q hq (coneXEquiv X p n q hq x) =
      toPair p n q (by omega) x := by
  simp [coneXEquiv]

private theorem coneXEquiv_congr (p n q q' : ℤ) (hq : n + -1 = q) (hq' : n + -1 = q') :
    coneXEquiv X p n q hq = coneXEquiv X p n q' hq' := by
  obtain rfl : q = q' := by omega
  rfl

/-- The pair coordinates intertwine the differentials of the Deligne cone and of the mapping
cocone. -/
private theorem coneXEquiv_d (p n : ℤ) (x : X.deligneConePiece p n) :
    (mappingCocone (X.deligneArrow p)).d n (n + 1) (coneXEquiv X p n (n + -1) rfl x) =
      coneXEquiv X p (n + 1) (n + 1 + -1) rfl ((X.deligneCone p).d n (n + 1) x) := by
  apply (relativeCoordinates (X.deligneArrow p) (n + 1) n (by omega)).injective
  refine (CochainComplex.mappingCocone.relativeCoordinates_d _ n (n + -1) rfl _).trans ?_
  rw [relativeCoordinates_coneXEquiv, coneXEquiv_congr p (n + 1) _ n _ (by omega)]
  -- The terms of the Deligne cone are only definitionally the subtypes `deligneConePiece`, so
  -- the coordinates of the differential are applied up to that unfolding.
  exact (toPair_d p n (n + -1) (by omega) x).symm.trans
    (relativeCoordinates_coneXEquiv p (n + 1) n (by omega) _).symm

end Coordinates

/-! ### The isomorphism with the mapping cocone -/

/-- The Deligne cone `fib(A_ℝ(p) ⊕ FᵖA → A)` is Mathlib's mapping cocone, the mapping cone shifted
by `-1`, of the Deligne arrow `TauCeti.Hodge.DolbeaultComplex.deligneArrow`. In degree `n` it
sends `(r, f, ω)` to the vector with relative coordinates `((r, f), ω)`. -/
noncomputable def deligneConeIsoMappingCocone (p : ℤ) :
    X.deligneCone p ≅ mappingCocone (X.deligneArrow p) :=
  Hom.isoOfComponents (fun n ↦ (coneXEquiv X p n (n + -1) rfl).toModuleIso) fun n m h ↦ by
    obtain rfl : n + 1 = m := h
    ext x
    -- The terms of the Deligne cone are only definitionally the subtypes `deligneConePiece`, so
    -- the componentwise identity is applied up to that unfolding.
    exact coneXEquiv_d p n x

private theorem deligneConeIsoMappingCocone_hom_f_apply (p n q : ℤ) (hq : n + -1 = q)
    (x : X.deligneConePiece p n) :
    (X.deligneConeIsoMappingCocone p).hom.f n x = coneXEquiv X p n q hq x := by
  rw [coneXEquiv_congr p n q (n + -1) hq rfl]
  rfl

/-- The relative coordinates of the image of a vector of the Deligne cone are its pair
coordinates. -/
private theorem relativeCoordinates_hom_f (p n q : ℤ) (hq : n + -1 = q)
    (x : X.deligneConePiece p n) :
    relativeCoordinates (X.deligneArrow p) n q hq ((X.deligneConeIsoMappingCocone p).hom.f n x) =
      toPair p n q (by omega) x := by
  rw [deligneConeIsoMappingCocone_hom_f_apply X p n q hq, relativeCoordinates_coneXEquiv]

/-- The relative coordinates of the image of `(r, f, ω)` in the mapping cocone of the Deligne
arrow are `((r, f), ω)`. -/
@[simp]
theorem relativeCoordinates_deligneConeIsoMappingCocone_hom_f (p n q : ℤ) (hq : n + -1 = q)
    (x : X.deligneConePiece p n) :
    relativeCoordinates (X.deligneArrow p) n q hq ((X.deligneConeIsoMappingCocone p).hom.f n x) =
      ((biprod.inl : _ ⟶ X.deligneArrowSource p).f n
          ⟨x.val.1, ((X.deligneConePiece_eq_prod p n).le x.property).1⟩ +
        (biprod.inr : _ ⟶ X.deligneArrowSource p).f n
          ⟨x.val.2.1, ((X.deligneConePiece_eq_prod p n).le x.property).2.1⟩,
        ⟨x.val.2.2,
          hq ▸ sub_eq_add_neg n 1 ▸ ((X.deligneConePiece_eq_prod p n).le x.property).2.2⟩) :=
  relativeCoordinates_hom_f X p n q hq x

/-- The inverse of the isomorphism with the mapping cocone sends a vector with relative
coordinates `((r, f), ω)` to `(r, f, ω)`. -/
@[simp]
theorem deligneConeIsoMappingCocone_inv_f_apply (p n q : ℤ) (hq : n + -1 = q)
    (y : (mappingCocone (X.deligneArrow p)).X n) :
    Subtype.val (p := (· ∈ X.deligneConePiece p n))
        ((X.deligneConeIsoMappingCocone p).inv.f n y) =
      (Subtype.val (p := (· ∈ X.twistPiece p n)) ((biprod.fst : X.deligneArrowSource p ⟶ _).f n
          (relativeCoordinates (X.deligneArrow p) n q hq y).1),
        Subtype.val (p := (· ∈ hodgeFiltrationPiece 𝒜 p n))
          ((biprod.snd : X.deligneArrowSource p ⟶ _).f n
            (relativeCoordinates (X.deligneArrow p) n q hq y).1),
        Subtype.val (p := (· ∈ totalPiece 𝒜 q))
          (relativeCoordinates (X.deligneArrow p) n q hq y).2) := by
  have h : (X.deligneConeIsoMappingCocone p).inv.f n y = (coneXEquiv X p n q hq).symm y := by
    rw [coneXEquiv_congr p n q (n + -1) hq rfl]
    rfl
  -- The terms of the Deligne cone are only definitionally the subtypes `deligneConePiece`, so
  -- the value of the inverse is read off up to that unfolding.
  exact (congrArg Subtype.val h).trans (coe_ofPair p n q (by omega) _)

/-! ### Naturality -/

section Hom

variable {B : Type u} [AddCommGroup B] [Module ℂ B] {ℬ : ℤ × ℤ → Submodule ℂ B}
  {Y : DolbeaultComplex ℬ}

variable {X}

private theorem twistMap_coneTwist (f : Hom X Y) (p n : ℤ) (x : X.deligneConePiece p n) :
    (f.twistMap p).f n (coneTwist p n x) = coneTwist p n ((deligneConeMap f p).f n x) :=
  -- The terms of the complexes are only definitionally the subtypes, so the values are
  -- compared through the value lemmas rather than by rewriting.
  Subtype.ext (((f.twistMap_f_apply p n _).trans (congrArg f (coe_coneTwist p n x))).trans
    ((coe_coneTwist p n _).trans (congrArg Prod.fst (deligneConeMap_f_apply f p n x))).symm)

private theorem hodgeFiltrationMap_coneHodge (f : Hom X Y) (p n : ℤ)
    (x : X.deligneConePiece p n) :
    (f.hodgeFiltrationMap p).f n (coneHodge p n x) = coneHodge p n ((deligneConeMap f p).f n x) :=
  -- As in `twistMap_coneTwist`, the values are compared through the value lemmas.
  Subtype.ext (((f.hodgeFiltrationMap_f_apply p n _).trans (congrArg f (coe_coneHodge p n x))).trans
    ((coe_coneHodge p n _).trans
      (congrArg (fun y : B × B × B ↦ y.2.1) (deligneConeMap_f_apply f p n x))).symm)

private theorem totalMap_coneTotal (f : Hom X Y) (p n q : ℤ) (hq : n - 1 = q)
    (x : X.deligneConePiece p n) :
    f.totalMap.f q (coneTotal p n q hq x) = coneTotal p n q hq ((deligneConeMap f p).f n x) :=
  -- As in `twistMap_coneTwist`, the values are compared through the value lemmas.
  Subtype.ext (((f.totalMap_f_apply q _).trans (congrArg f (coe_coneTotal p n q hq x))).trans
    ((coe_coneTotal p n q hq _).trans
      (congrArg (fun y : B × B × B ↦ y.2.2) (deligneConeMap_f_apply f p n x))).symm)

/-- In pair coordinates the map of Deligne cones induced by a morphism is the map induced on the
source and target of the Deligne arrows. -/
private theorem toPair_deligneConeMap (f : Hom X Y) (p n q : ℤ) (hq : n - 1 = q)
    (x : X.deligneConePiece p n) :
    toPair p n q hq ((deligneConeMap f p).f n x) =
      ((biprod.map (f.twistMap p) (f.hodgeFiltrationMap p)).f n (toPair p n q hq x).1,
        f.totalMap.f q (toPair p n q hq x).2) := by
  have hl : (biprod.inl : _ ⟶ X.deligneArrowSource p).f n ≫
      (biprod.map (f.twistMap p) (f.hodgeFiltrationMap p)).f n =
        (f.twistMap p).f n ≫ (biprod.inl : _ ⟶ Y.deligneArrowSource p).f n := by
    rw [← comp_f, biprod.inl_map, comp_f]
  have hr : (biprod.inr : _ ⟶ X.deligneArrowSource p).f n ≫
      (biprod.map (f.twistMap p) (f.hodgeFiltrationMap p)).f n =
        (f.hodgeFiltrationMap p).f n ≫ (biprod.inr : _ ⟶ Y.deligneArrowSource p).f n := by
    rw [← comp_f, biprod.inr_map, comp_f]
  refine (toPair_apply p n q hq _).trans ?_
  rw [toPair_apply]
  refine Prod.ext ?_ (totalMap_coneTotal f p n q hq x).symm
  simp only [map_add, elementwise_of% hl, elementwise_of% hr, twistMap_coneTwist,
    hodgeFiltrationMap_coneHodge]

/-- The Deligne arrows commute with the maps induced by a morphism of real Dolbeault complexes. -/
@[reassoc]
theorem Hom.deligneArrow_comp_totalMap (f : Hom X Y) (p : ℤ) :
    X.deligneArrow p ≫ f.totalMap =
      biprod.map (f.twistMap p) (f.hodgeFiltrationMap p) ≫ Y.deligneArrow p := by
  apply biprod.hom_ext' <;> simp

/-- The isomorphism of the Deligne cone with the mapping cocone of the Deligne arrow is natural:
it carries the map of Deligne cones induced by a morphism of real Dolbeault complexes to the
shifted mapping cone map of the commutative square of Deligne arrows. -/
theorem deligneConeMap_comp_deligneConeIsoMappingCocone_hom (f : Hom X Y) (p : ℤ) :
    deligneConeMap f p ≫ (Y.deligneConeIsoMappingCocone p).hom =
      (X.deligneConeIsoMappingCocone p).hom ≫
        (mappingCone.map _ _ (biprod.map (f.twistMap p) (f.hodgeFiltrationMap p)) f.totalMap
          (f.deligneArrow_comp_totalMap p))⟦(-1 : ℤ)⟧' := by
  ext n x
  apply (relativeCoordinates (Y.deligneArrow p) n (n + -1) rfl).injective
  -- Both composites are evaluated componentwise, up to the definitional unfolding of the
  -- composition of morphisms of complexes of modules.
  refine ((relativeCoordinates_hom_f Y p n (n + -1) rfl _).trans ?_).trans
    (CochainComplex.mappingCocone.relativeCoordinates_map (X.deligneArrow p) (Y.deligneArrow p)
      _ _ (f.deligneArrow_comp_totalMap p) n (n + -1) rfl
      ((X.deligneConeIsoMappingCocone p).hom.f n x)).symm
  exact (toPair_deligneConeMap f p n _ _ x).trans
    (congrArg (fun z ↦ ((biprod.map (f.twistMap p) (f.hodgeFiltrationMap p)).f n z.1,
      f.totalMap.f (n + -1) z.2)) (relativeCoordinates_hom_f X p n (n + -1) rfl x).symm)

end Hom

end DolbeaultComplex

end TauCeti.Hodge
