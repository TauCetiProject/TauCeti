/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Ring.Colimits
public import Mathlib.Topology.LocallyConstant.Algebra
public import Mathlib.Topology.Sheaves.Stalks
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree

/-!
# The rank of a finite locally free sheaf of modules on a topological space

Let `R` be a sheaf of commutative rings with nonzero stalks on a topological space `X`. A finite
locally free sheaf of `R`-modules has a finite basis over an open neighbourhood of every point, and
two bases near a common point have the same number of elements. This number is the rank, a locally
constant function `X → ℕ`. It is intended for schemes and adic spaces, whose stalks are local rings.

## Main declarations

* `TauCeti.SheafOfModules.natCard_generatingSections_eq_of_mem`: two bases over open neighbourhoods
  of a point with nonzero stalk have the same `Nat.card`, with infinite bases counted as `0`;
* `SheafOfModules.isFiniteLocallyFree.exists_generatingSections`: a finite locally free sheaf has a
  finite basis near every point, and two of them have finite bases over a common neighbourhood
  (`SheafOfModules.isFiniteLocallyFree.exists_generatingSections_pair`);
* `SheafOfModules.isFiniteLocallyFree.rank`: the rank, for nonzero stalks, computed on any local
  basis by `SheafOfModules.isFiniteLocallyFree.rank_apply_eq_natCard`;
* `SheafOfModules.isFiniteLocallyFree.rank_eq_of_iso` and
  `SheafOfModules.isFiniteLocallyFree.rank_tensor`: for nonzero stalks, the rank is invariant under
  isomorphism and multiplicative under tensor products.

## References

* [The Stacks Project, Tag 01C6](https://stacks.math.columbia.edu/tag/01C6)
-/

public section

open CategoryTheory MonoidalCategory TopologicalSpace

universe u

noncomputable section

variable {X : TopCat.{u}} {R : TopCat.Sheaf CommRingCat.{u} X}

namespace TauCeti.SheafOfModules

open _root_.SheafOfModules

/-- Two bases of a sheaf of modules over open neighbourhoods of a common point `x` have the same
number of elements if the stalk of the sheaf of rings at `x` is nonzero. Infinite bases are counted
as `0`. -/
theorem natCard_generatingSections_eq_of_mem {M : _root_.SheafOfModules.{u} (ringCatSheaf R)}
    {U V : Opens X} {x : X} [Nontrivial (R.presheaf.stalk x)] (hU : x ∈ U) (hV : x ∈ V)
    (σ : (M.over U).GeneratingSections) (τ : (M.over V).GeneratingSections)
    [IsIso σ.π] [IsIso τ.π] : Nat.card σ.I = Nat.card τ.I := by
  let W : Opens X := U ⊓ V
  let f : W ⟶ U := homOfLE inf_le_left
  let g : W ⟶ V := homOfLE inf_le_right
  have := GeneratingSections.isIso_restrict_π σ f
  have := GeneratingSections.isIso_restrict_π τ g
  have hW : Nontrivial (R.presheaf.obj (Opposite.op W)) :=
    (R.presheaf.germ W x ⟨hU, hV⟩).hom.domain_nontrivial
  -- The ring of sections of the restricted sheaf of rings over the terminal object of the slice
  -- is by definition `R(W)`.
  have : Nontrivial ((ringCatSheaf (R.over W)).obj.obj (Opposite.op (Over.mk (𝟙 W)))) := hW
  rw [← congrArg Nat.card (GeneratingSections.restrict_I σ f),
    ← congrArg Nat.card (GeneratingSections.restrict_I τ g)]
  -- The isomorphism is elaborated on its own, so that instance search finds the `IsIso` instances.
  exact natCard_eq_of_iso_free (R := R.over W)
    (asIso (σ.restrict f).π ≪≫ (asIso (τ.restrict g).π).symm :) (Opposite.op (Over.mk (𝟙 W)))

end TauCeti.SheafOfModules

namespace SheafOfModules.isFiniteLocallyFree

open TauCeti.SheafOfModules

variable {M N : SheafOfModules.{u} (ringCatSheaf R)}

/-- A finite locally free sheaf of modules has a finite basis over some open neighbourhood of each
point. -/
theorem exists_generatingSections (hM : isFiniteLocallyFree (ringCatSheaf R) M) (x : X) :
    ∃ (U : Opens X) (_ : x ∈ U) (σ : (M.over U).GeneratingSections), IsIso σ.π ∧ Finite σ.I := by
  obtain ⟨q, hq, hq'⟩ := (isFiniteLocallyFree_iff_exists_isLocallyFreeData_isFiniteType M).1 hM
  obtain ⟨i, hi⟩ := ((Opens.coversTop_iff _ _).1 q.coversTop).exists_mem x
  exact ⟨q.X i, hi, q.generators i, hq.isIso i, (hq'.isFiniteType i).finite⟩

/-- Two finite locally free sheaves of modules have finite bases over a common open neighbourhood of
each point. -/
theorem exists_generatingSections_pair (hM : isFiniteLocallyFree (ringCatSheaf R) M)
    (hN : isFiniteLocallyFree (ringCatSheaf R) N) (x : X) :
    ∃ (W : Opens X) (_ : x ∈ W) (σ : (M.over W).GeneratingSections)
      (τ : (N.over W).GeneratingSections), IsIso σ.π ∧ Finite σ.I ∧ IsIso τ.π ∧ Finite τ.I := by
  obtain ⟨U, hxU, σ, hσ, hI⟩ := hM.exists_generatingSections x
  obtain ⟨V, hxV, τ, hτ, hJ⟩ := hN.exists_generatingSections x
  have : σ.IsFiniteType := ⟨hI⟩
  have : τ.IsFiniteType := ⟨hJ⟩
  exact ⟨U ⊓ V, ⟨hxU, hxV⟩, σ.restrict (homOfLE inf_le_left), τ.restrict (homOfLE inf_le_right),
    GeneratingSections.isIso_restrict_π σ _, (GeneratingSections.isFiniteType_restrict σ _).finite,
    GeneratingSections.isIso_restrict_π τ _, (GeneratingSections.isFiniteType_restrict τ _).finite⟩

/-- The number of elements of the basis near `x` chosen by `exists_generatingSections`. -/
private def rankAt (hM : isFiniteLocallyFree (ringCatSheaf R) M) (x : X) : ℕ :=
  Nat.card (hM.exists_generatingSections x).choose_spec.choose_spec.choose.I

/-- Any basis near `x` has `rankAt hM x` elements if the stalk at `x` is nonzero. -/
private theorem rankAt_eq (hM : isFiniteLocallyFree (ringCatSheaf R) M) {U : Opens X} {x : X}
    [Nontrivial (R.presheaf.stalk x)] (hx : x ∈ U) (σ : (M.over U).GeneratingSections)
    [IsIso σ.π] : rankAt hM x = Nat.card σ.I := by
  have := (hM.exists_generatingSections x).choose_spec.choose_spec.choose_spec.1
  exact natCard_generatingSections_eq_of_mem
    (hM.exists_generatingSections x).choose_spec.choose hx _ σ

variable [∀ x, Nontrivial (R.presheaf.stalk x)]

/-- The rank of a finite locally free sheaf of modules over a sheaf of commutative rings with
nonzero stalks, as a locally constant function. Its value at `x` is the number of elements of any
basis over an open neighbourhood of `x` (`rank_apply_eq_natCard`). -/
def rank (hM : isFiniteLocallyFree (ringCatSheaf R) M) : LocallyConstant X ℕ where
  toFun := rankAt hM
  isLocallyConstant := by
    refine (IsLocallyConstant.iff_exists_open _).2 fun x ↦ ?_
    obtain ⟨U, hx, σ, _, _⟩ := hM.exists_generatingSections x
    exact ⟨U, U.isOpen, hx, fun y hy ↦ by rw [rankAt_eq hM hy σ, rankAt_eq hM hx σ]⟩

/-- The rank at `x` is the number of elements of any basis over an open neighbourhood of `x`. -/
theorem rank_apply_eq_natCard (hM : isFiniteLocallyFree (ringCatSheaf R) M) {U : Opens X} {x : X}
    (hx : x ∈ U) (σ : (M.over U).GeneratingSections) [IsIso σ.π] :
    hM.rank x = Nat.card σ.I :=
  rankAt_eq hM hx σ

/-- Isomorphic finite locally free sheaves of modules have the same rank. -/
theorem rank_eq_of_iso (hM : isFiniteLocallyFree (ringCatSheaf R) M) (e : M ≅ N) :
    hM.rank = ((isFiniteLocallyFree (ringCatSheaf R)).prop_of_iso e hM).rank := by
  have hN := (isFiniteLocallyFree (ringCatSheaf R)).prop_of_iso e hM
  ext x
  obtain ⟨U, hx, σ, hσ, -⟩ := hM.exists_generatingSections x
  let p := ((overFunctor (ringCatSheaf R) U).mapIso e).hom
  have := GeneratingSections.isIso_ofEpi_π σ p hσ
  rw [hM.rank_apply_eq_natCard hx σ, hN.rank_apply_eq_natCard hx (σ.ofEpi p),
    GeneratingSections.ofEpi_I]

/-- The rank of a tensor product is the product of the ranks of its factors. -/
theorem rank_tensor (hM : isFiniteLocallyFree (ringCatSheaf R) M)
    (hN : isFiniteLocallyFree (ringCatSheaf R) N) :
    rank (ObjectProperty.prop_tensor hM hN : isFiniteLocallyFree (ringCatSheaf R) (M ⊗ N)) =
      hM.rank * hN.rank := by
  have hMN : isFiniteLocallyFree (ringCatSheaf R) (M ⊗ N) := ObjectProperty.prop_tensor hM hN
  ext x
  obtain ⟨W, hx, σ, τ, hσ, -, hτ, -⟩ := hM.exists_generatingSections_pair hN x
  -- Instance search does not recognize `(ringCatSheaf R).over W` as `ringCatSheaf (R.over W)`.
  let _ : MonoidalCategory (SheafOfModules.{u} ((ringCatSheaf R).over W)) :=
    monoidalCategory (R.over W)
  -- The tensor product of the two bases, transported to the restricted tensor product.
  -- The restricted sheaf of rings and the instances are given explicitly, as in
  -- `LocalGeneratorsData.tensor`: elaborating them by unification is very slow.
  let t := GeneratingSections.tensor (R := R.over W) σ τ
  have ht : IsIso t.π := @GeneratingSections.isIso_tensor_π _ _ _ (R.over W) _ _ σ τ hσ hτ
  have : IsIso (overTensorIso M N W).inv := Iso.isIso_inv _
  let ρ : ((M ⊗ N).over W).GeneratingSections :=
    @GeneratingSections.ofEpi _ _ _ ((ringCatSheaf R).over W) _ _ _ _ t (overTensorIso M N W).inv
      (@IsIso.epi_of_iso _ _ _ _ (overTensorIso M N W).inv (Iso.isIso_inv _))
  have : IsIso ρ.π := GeneratingSections.isIso_ofEpi_π t (overTensorIso M N W).inv ht
  -- `ρ.I` is `σ.I × τ.I` by definition: `ofEpi` keeps the index type and `tensor` takes the
  -- product. `rw` and `simp` cannot use `ofEpi_I` here: the instances of `ρ` are those of
  -- `(ringCatSheaf R).over W`, which differ syntactically from those the lemma expects, and
  -- passing the lemmas as terms exceeds the heartbeat limit.
  have hρ : Nat.card ρ.I = Nat.card σ.I * Nat.card τ.I := Nat.card_prod σ.I τ.I
  rw [mul_apply, hMN.rank_apply_eq_natCard hx ρ, hM.rank_apply_eq_natCard hx σ,
    hN.rank_apply_eq_natCard hx τ, hρ]

end SheafOfModules.isFiniteLocallyFree
