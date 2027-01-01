/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import TauCeti.AlgebraicGeometry.AbelianScheme.AbelianVariety
public import TauCeti.AlgebraicGeometry.AbelianScheme.RelativeDimension
public import TauCeti.AlgebraicGeometry.AbelianVariety.End.Basic
import TauCeti.AlgebraicGeometry.AbelianVariety.End.Degree
import TauCeti.AlgebraicGeometry.AbelianVariety.FaithfullyFlat
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Ample
import TauCeti.AlgebraicGeometry.Fibers.Basic
import TauCeti.AlgebraicGeometry.Fibers.MorphismProperties

/-!
# Multiplication by an integer on an abelian scheme

For an abelian scheme `A` over an arbitrary base scheme `S` and an integer `n`, multiplication by
`n` is the morphism `[n] : A ⟶ A` over `S` given by the `n`-th power `𝟙 ^ n` of the identity for
the group law on points, so that it sends a point `x` to `x ^ n`. It is defined for every
abelian scheme, without assuming commutativity of the group law; commutativity is what makes `[n]`
a homomorphism.

This file records the basic identities of `[n]` (`[0]` is the constant morphism through the zero
section, `[1]` the identity, `[-1]` the inversion, `[m + n]` the pointwise product and `[m * n]`
the composite), that homomorphisms commute with `[n]`, and its two comparisons: base change along
any `T ⟶ S` carries `[n]` to `[n]`, and over a field `[n]` is the multiplication map of the
corresponding abelian variety. On an abelian scheme of relative dimension zero, `[n]` is the
identity for every `n`, including `0`.

The main results say that `[n]` is finite, flat and surjective when `n ≠ 0`, or when every fibre
of `A` has dimension zero, and that its rank over a point of the base where the fibre has dimension
`g` is then `|n| ^ (2g)`. The proof reduces to the fibres: finiteness and surjectivity are
detected on them, flatness by the fibrewise criterion of flatness, and on a fibre over a field
`κ(s)` multiplication by a nonzero integer is an isogeny of abelian varieties
(`TauCeti.AlgebraicGeometry.AbelianVariety.isIsogeny_mulBy`) of degree `|n| ^ (2g)`
(`TauCeti.AlgebraicGeometry.AbelianVariety.deg_mulBy_of_dim_eq`), in every residue characteristic.
No Noetherian, reducedness or connectedness hypothesis on `S` is needed.

## Main declarations

* `TauCeti.AlgebraicGeometry.AbelianScheme.mulBy`: multiplication by `n`.
* `TauCeti.AlgebraicGeometry.AbelianScheme.isMonHom_mulBy`: `[n]` is a homomorphism when the group
  law is commutative.
* `TauCeti.AlgebraicGeometry.AbelianScheme.pullback_map_mulBy`: base change of `[n]`.
* `TauCeti.AlgebraicGeometry.AbelianScheme.toOverHom_mulBy_toAbelianVariety`: the comparison with
  `TauCeti.AlgebraicGeometry.AbelianVariety.mulBy` over a field, and
  `TauCeti.AlgebraicGeometry.AbelianScheme.toAbelianVarietyHom_mulBy`: the same for the homomorphism
  of abelian varieties of `[n]`.
* `TauCeti.AlgebraicGeometry.AbelianScheme.mulBy_eq_id_of_relativeDimension_eq_zero`: `[n]` is the
  identity in relative dimension zero.
* `TauCeti.AlgebraicGeometry.AbelianScheme.isFinite_mulBy_left`,
  `TauCeti.AlgebraicGeometry.AbelianScheme.flat_mulBy_left` and
  `TauCeti.AlgebraicGeometry.AbelianScheme.surjective_mulBy_left`: `[n]` is finite, flat and
  surjective for `n ≠ 0`, and for every `n` in relative dimension zero.
* `TauCeti.AlgebraicGeometry.AbelianScheme.finrank_mulBy_left`: the rank of `[n]` is `|n| ^ (2g)`,
  for `g` the relative dimension, if `n ≠ 0` or `g = 0` everywhere.
* `TauCeti.AlgebraicGeometry.AbelianScheme.epi_mulBy`: a flat surjective `[n]` is an epimorphism.

## References

* J. S. Milne, *Abelian Varieties* (2008), §7 and Theorem 7.2.
* G. Faltings and C.-L. Chai, *Degeneration of Abelian Varieties*, Chapter I, §1.
* The Stacks Project, Tag 039E (the fibrewise criterion of flatness).
-/

public section

open AlgebraicGeometry CategoryTheory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.MonObj

namespace TauCeti.AlgebraicGeometry.AbelianScheme

universe u

variable {S T : Scheme.{u}}

noncomputable section

/-- **Multiplication by `n`** on an abelian scheme `A` over `S`: the `n`-th power of the identity
of `A` for the group law on morphisms into `A`. It sends a point `x` of `A` to `x ^ n`
(`comp_mulBy`). -/
def mulBy (A : AbelianScheme S) (n : ℤ) : A.toOver ⟶ A.toOver :=
  𝟙 A.toOver ^ n

variable (A : AbelianScheme S)

/-- `[n]` is the `n`-th power of the identity for the group law on morphisms into `A`. -/
lemma mulBy_eq_zpow (n : ℤ) : A.mulBy n = 𝟙 A.toOver ^ n :=
  (rfl)

/-- Multiplication by `n` sends a point `x` of `A`, with values in any `X` over `S`, to `x ^ n`. -/
@[reassoc (attr := simp)]
lemma comp_mulBy {X : Over S} (x : X ⟶ A.toOver) (n : ℤ) : x ≫ A.mulBy n = x ^ n := by
  rw [mulBy_eq_zpow, GrpObj.comp_zpow, Category.comp_id]

/-- `[0]` is the constant morphism through the zero section, the unit of the group law on
morphisms into `A`. -/
@[simp]
lemma mulBy_zero : A.mulBy 0 = 1 := by
  rw [mulBy_eq_zpow, zpow_zero]

/-- `[1]` is the identity. -/
@[simp]
lemma mulBy_one : A.mulBy 1 = 𝟙 A.toOver := by
  rw [mulBy_eq_zpow, zpow_one]

/-- `[-1]` is the inversion of the group law of `A`. -/
-- Higher priority than `mulBy_neg`, which would otherwise rewrite `[-1]` to `[1]⁻¹`.
@[simp high]
lemma mulBy_neg_one : A.mulBy (-1) = ι[A.toOver] := by
  rw [mulBy_eq_zpow, zpow_neg_one, Hom.inv_def, Category.id_comp]

/-- `[m + n]` is the pointwise product of `[m]` and `[n]` for the group law on morphisms. -/
@[simp]
lemma mulBy_add (m n : ℤ) : A.mulBy (m + n) = A.mulBy m * A.mulBy n := by
  simp only [mulBy_eq_zpow, zpow_add]

/-- `[-n]` is the pointwise inverse of `[n]` for the group law on morphisms. -/
@[simp]
lemma mulBy_neg (n : ℤ) : A.mulBy (-n) = (A.mulBy n)⁻¹ := by
  simp only [mulBy_eq_zpow, zpow_neg]

/-- `[m - n]` is the pointwise quotient of `[m]` by `[n]` for the group law on morphisms. -/
@[simp]
lemma mulBy_sub (m n : ℤ) : A.mulBy (m - n) = A.mulBy m / A.mulBy n := by
  simp only [mulBy_eq_zpow, zpow_sub, div_eq_mul_inv]

/-- `[m * n]` is `[n]` followed by `[m]`. -/
@[simp]
lemma mulBy_mul (m n : ℤ) : A.mulBy (m * n) = A.mulBy n ≫ A.mulBy m := by
  rw [comp_mulBy, mulBy_eq_zpow, mulBy_eq_zpow, zpow_mul']

variable {A} in
/-- **Homomorphisms commute with multiplication by `n`.** This applies to `toOverHom f` for a
homomorphism `f : A ⟶ B` of abelian schemes. -/
@[reassoc]
lemma mulBy_comp {B : AbelianScheme S} (f : A.toOver ⟶ B.toOver) [IsMonHom f] (n : ℤ) :
    A.mulBy n ≫ f = f ≫ B.mulBy n := by
  rw [comp_mulBy, mulBy_eq_zpow, GrpObj.zpow_comp, Category.id_comp]

/-- **Multiplication by `n` is a homomorphism** when the group law of `A` is commutative. -/
instance isMonHom_mulBy [IsCommMonObj A.toOver] (n : ℤ) : IsMonHom (A.mulBy n) := by
  -- `[n]` is the underlying morphism of the integer `n` of the endomorphism ring of `A` as a
  -- commutative group object
  rw [mulBy_eq_zpow, ← CommGrp.intCast_hom_hom_hom (CommGrp.mk A.toOver)]
  infer_instance

open scoped CategoryTheory.Obj in
/-- **Base change of multiplication by `n`.** Pulling back `[n]` on `A` along `p : T ⟶ S` gives
`[n]` on `A.baseChange p`. -/
@[simp]
lemma pullback_map_mulBy (p : T ⟶ S) (n : ℤ) :
    (Over.pullback p).map (A.mulBy n) = (A.baseChange p).mulBy n :=
  -- The pullback functor is monoidal, and the group law transported to
  -- `(Over.pullback p).obj A.toOver` is the group law of the base change
  -- (`AbelianScheme.baseChange`).
  (Over.pullback p).map_id_zpow A.toOver n

/-- **Multiplication by `n` over a field.** Over `Spec K`, the multiplication map of the abelian
variety `A.toAbelianVariety` is `[n]` on `A`. -/
@[simp]
lemma toOverHom_mulBy_toAbelianVariety {K : Type u} [Field K] (A : AbelianScheme (Spec (.of K)))
    (n : ℤ) :
    AbelianVariety.Hom.toOverHom (AbelianVariety.mulBy A.toAbelianVariety n) = A.mulBy n :=
  (Category.id_comp _).symm.trans
    (AbelianVariety.comp_toOverHom_mulBy (A := A.toAbelianVariety) (𝟙 A.toOver) n)

/-- Over `Spec K`, the homomorphism of abelian varieties of the endomorphism `[n]` of `A` is
multiplication by `n` on `A.toAbelianVariety`. -/
@[simp]
lemma toAbelianVarietyHom_mulBy {K : Type u} [Field K] (A : AbelianScheme (Spec (.of K))) (n : ℤ) :
    haveI : IsCommMonObj A.toOver := A.toAbelianVariety.isCommMonObj
    toAbelianVarietyHom ((homEquivIsMonHom A A).symm ⟨A.mulBy n, inferInstance⟩) =
      AbelianVariety.mulBy A.toAbelianVariety n :=
  AbelianVariety.Hom.toOverHom_injective <| (toOverHom_toAbelianVarietyHom _).trans <|
    (toOverHom_homEquivIsMonHom_symm_apply _).trans (A.toOverHom_mulBy_toAbelianVariety n).symm

/-- **Multiplication by `n` in relative dimension zero.** On an abelian scheme of relative dimension
zero at every point of the base, `[n]` is the identity for every integer `n`, including `0`. -/
lemma mulBy_eq_id_of_relativeDimension_eq_zero (h : ∀ s, A.relativeDimension s = 0) (n : ℤ) :
    A.mulBy n = 𝟙 A.toOver :=
  -- `A` is isomorphic to the terminal object `𝟙_ (Over S)`, the underlying object of the identity
  -- abelian scheme, and morphisms into a terminal object are unique.
  (cancel_mono (toOverFunctor.mapIso (A.isoIdentity h)).hom).mp (toUnit_unique _ _)

/-- On the fibre over a point `s` where `n ≠ 0` or the fibre has dimension zero, multiplication by
`n` is finite, flat and surjective. The fibre is the base change of `A` to the residue field
`κ(s)`. -/
private lemma isFinite_and_flat_and_surjective_baseChange_mulBy_left {n : ℤ} (s : S)
    (hn : n ≠ 0 ∨ A.relativeDimension s = 0) :
    let f := ((A.baseChange (S.fromSpecResidueField s)).mulBy n).left
    IsFinite f ∧ Flat f ∧ Surjective f := by
  rcases hn with h | h
  · -- Over the field `κ(s)` this is multiplication by `n` on an abelian variety, an isogeny.
    let B := (A.baseChange (S.fromSpecResidueField s)).toAbelianVariety (K := S.residueField s)
    have hf := AbelianVariety.isIsogeny_mulBy B h
    have hfl := hf.flat
    rw [AbelianVariety.isIsogeny_iff] at hf
    rw [AbelianVariety.toSchemeHom_eq_hom_hom_hom_hom_left] at hf hfl
    -- `f.hom.hom.hom.hom` is `AbelianVariety.Hom.toOverHom f`, which is `[n]` on the base change.
    rw [← toOverHom_mulBy_toAbelianVariety]
    exact ⟨hf.1, hfl, hf.2⟩
  · -- The fibre over `s` has relative dimension zero, where `[n]` is the identity.
    rw [mulBy_eq_id_of_relativeDimension_eq_zero _ fun t ↦
      (A.relativeDimension_baseChange_fromSpecResidueField s t).trans h, Over.id_left]
    exact ⟨inferInstance, inferInstance, inferInstance⟩

variable {A} {n : ℤ}

/-- **Multiplication by a nonzero integer is surjective**, in every residue characteristic. More
generally, if `n ≠ 0` or every fibre of `A` has dimension zero, then `[n]` is surjective. -/
theorem surjective_mulBy_left
    (hn : n ≠ 0 ∨ ∀ s, A.relativeDimension s = 0) :
    Surjective (A.mulBy n).left :=
  (A.mulBy n).surjective_left_iff_forall_pullback_fromSpecResidueField.mpr fun s ↦ by
    rw [pullback_map_mulBy]
    exact (A.isFinite_and_flat_and_surjective_baseChange_mulBy_left s (hn.imp_right (· s))).2.2

/-- **Multiplication by a nonzero integer is finite**, in every residue characteristic. More
generally, if `n ≠ 0` or every fibre of `A` has dimension zero, then `[n]` is finite. -/
theorem isFinite_mulBy_left
    (hn : n ≠ 0 ∨ ∀ s, A.relativeDimension s = 0) :
    IsFinite (A.mulBy n).left :=
  (A.mulBy n).isFinite_left_iff_forall_pullback_fromSpecResidueField.mpr fun s ↦ by
    rw [pullback_map_mulBy]
    exact (A.isFinite_and_flat_and_surjective_baseChange_mulBy_left s (hn.imp_right (· s))).1

/-- **Multiplication by a nonzero integer is flat**, in every residue characteristic. More
generally, if `n ≠ 0` or every fibre of `A` has dimension zero, then `[n]` is flat. -/
theorem flat_mulBy_left (hn : n ≠ 0 ∨ ∀ s, A.relativeDimension s = 0) :
    Flat (A.mulBy n).left :=
  have := isFinite_mulBy_left hn
  (A.mulBy n).flat_left_iff_forall_pullback_fromSpecResidueField.mpr fun s ↦ by
    rw [pullback_map_mulBy]
    exact (A.isFinite_and_flat_and_surjective_baseChange_mulBy_left s (hn.imp_right (· s))).2.1

/-- **The rank of multiplication by `n`.** For `n ≠ 0`, the finite flat morphism `[n]` has rank
`|n| ^ (2g)` at every point of `A` over a point `s` of the base where the fibre of `A` has dimension
`g`, in every residue characteristic. More generally this holds, with `0⁰ = 1`, if `n ≠ 0` or every
fibre of `A` has dimension zero. -/
@[simp]
theorem finrank_mulBy_left (hn : n ≠ 0 ∨ ∀ s, A.relativeDimension s = 0) (x : A.toScheme) :
    (A.mulBy n).left.finrank x = n.natAbs ^ (2 * A.relativeDimension (A.toOver.hom x)) := by
  have := isFinite_mulBy_left hn
  have := flat_mulBy_left hn
  rcases eq_or_ne n 0 with h | h
  · have h₀ := hn.resolve_left (not_not.mpr h)
    rw [mulBy_eq_id_of_relativeDimension_eq_zero A h₀]
    simp [h₀, Scheme.Hom.finrank_eq_one_of_isIso]
  -- On the fibre over `s` this is the degree of `[n]` on an abelian variety over `κ(s)`.
  refine ((A.mulBy n).finrank_left_eq_iff_forall_pullback_fromSpecResidueField
    fun x ↦ n.natAbs ^ (2 * A.relativeDimension (A.toOver.hom x))).mpr (fun s y ↦ ?_) x
  let B := (A.baseChange (S.fromSpecResidueField s)).toAbelianVariety (K := S.residueField s)
  -- The underlying scheme of `B` is by definition the fibre of `A` over `s`: both are the pullback
  -- of `A` along `S.fromSpecResidueField s`.
  have hB : B.dim = A.relativeDimension s := A.topologicalKrullDim_fiber s
  rw [pullback_map_mulBy, ← toOverHom_mulBy_toAbelianVariety, A.toOver.hom.apply_fiberι,
    ← B.deg_mulBy_of_dim_eq hB n]
  exact (AbelianVariety.deg_eq_finrank (AbelianVariety.isIsogeny_mulBy B h) y).symm

/-- **Flat surjective multiplication by `n` is an epimorphism**, being faithfully flat. -/
instance epi_mulBy [Flat (A.mulBy n).left] [Surjective (A.mulBy n).left] : Epi (A.mulBy n) :=
  have : Epi (A.mulBy n).left := Flat.epi_of_flat_of_surjective _
  Over.epi_of_epi_left _

end

end TauCeti.AlgebraicGeometry.AbelianScheme
