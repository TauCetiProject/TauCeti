/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import Mathlib.Order.Hom.Lattice
public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.MayerVietoris
import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexEvaluation
import TauCeti.Algebra.Homology.ShortComplex.Colimit
import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Coproduct
import TauCeti.CategoryTheory.Subfunctor.Image

/-!
# Excisive families of subcomplexes of a simplicial set

Let `L` be a distributive lattice and let `S a ⊆ X`, for `a ∈ L`, be subcomplexes of a simplicial
set `X` with `S (a ⊓ b) = S a ⊓ S b`. The typical example is the lattice of subcomplexes of a CW
complex `B`, or that of open subsets of a space `B`, with `S a` the singular simplices lying in `a`,
or lying over `a` for a map `E ⟶ B`. The subcomplex `S a ⊔ S b` of the simplices lying in `a` or in
`b` is in general smaller than `S (a ⊔ b)`, and `a`, `b` form an *excisive couple* when the
inclusion of chain complexes `C(S a) + C(S b) = C(S a ⊔ S b) ⟶ C(S (a ⊔ b))` is a
quasi-isomorphism.

This file shows that finite families are then excisive too: if every couple of elements of `L` is
excisive, then `C(S a₁) + ⋯ + C(S aₘ) ⟶ C(S (a₁ ⊔ ⋯ ⊔ aₘ))` is a quasi-isomorphism for all
`a₁, …, aₘ ∈ L`, `m ≥ 1` (`SSet.quasiIso_chainComplexMap_homOfLE_finsetSup'`). The induction on `m`
uses the comparison of the Mayer–Vietoris sequences of two couples of subcomplexes
(`SSet.quasiIso_chainComplexMap_homOfLE_sup`): the intersection of `S a₁` with
`S a₂ ⊔ ⋯ ⊔ S aₘ` is `S (a₁ ⊓ a₂) ⊔ ⋯ ⊔ S (a₁ ⊓ aₘ)`, which is again of the form considered, with
one element less.

Quasi-isomorphisms on chains also pass to directed unions of subcomplexes when directed colimits are
exact (`SSet.quasiIso_chainComplexMap_homOfLE_iSup`), which reduces statements on infinite families
to finite ones.

For a subcomplex `K` of `X` contained in the image of a monomorphism `f : Y ⟶ X`, the inclusion of
`K` into that image is the inclusion of the preimage of `K` into `Y`, up to isomorphism; on chains
one is a quasi-isomorphism exactly when the other is
(`SSet.quasiIso_chainComplexMap_preimage_ι_iff`). This passes between the singular simplices of a
subspace and those of the ambient space lying in it.

## Main results

* `SSet.quasiIso_chainComplexMap_homOfLE_sup`: inclusions `A₁ ⊆ B₁` and `A₂ ⊆ B₂` of subcomplexes
  which are quasi-isomorphisms on chains, as well as `A₁ ⊓ A₂ ⊆ B₁ ⊓ B₂`, give a quasi-isomorphism
  on the chains of `A₁ ⊔ A₂ ⊆ B₁ ⊔ B₂`.
* `SSet.quasiIso_chainComplexMap_homOfLE_finsetSup'`: finite families are excisive when couples are.
* `SSet.quasiIso_chainComplexMap_homOfLE_iSup`: a directed union of inclusions which are
  quasi-isomorphisms on chains is one.
* `SSet.quasiIso_chainComplexMap_preimage_ι_iff`: comparison with the preimage under a monomorphism.

## References

* E. H. Spanier, *Algebraic Topology*, McGraw-Hill, 1966, Chapter 4, Section 6, excisive couples.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 2.2, the
  Mayer–Vietoris sequence.
-/

public section

open CategoryTheory Limits

universe w v u

namespace SSet

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C)

/-- Whether an inclusion of subcomplexes is a quasi-isomorphism on chains only depends on the two
subcomplexes, which may be replaced by equal ones. -/
lemma quasiIso_chainComplexMap_homOfLE_congr {X : SSet.{w}} {A A' B B' : X.Subcomplex}
    (hA : A = A') (hB : B = B') {h : A ≤ B} {h' : A' ≤ B'} :
    QuasiIso (chainComplexMap (Subcomplex.homOfLE h) R) ↔
      QuasiIso (chainComplexMap (Subcomplex.homOfLE h') R) := by
  subst hA hB
  rfl

section Sup

variable {X : SSet.{w}} {A₁ A₂ B₁ B₂ : X.Subcomplex}

/-- **Comparison of the unions of two couples of subcomplexes.** Let `A₁ ⊆ B₁` and `A₂ ⊆ B₂` be
subcomplexes of a simplicial set. If the inclusions `A₁ ⊆ B₁`, `A₂ ⊆ B₂` and `A₁ ⊓ A₂ ⊆ B₁ ⊓ B₂`
induce quasi-isomorphisms on chains with coefficients in `R`, then so does `A₁ ⊔ A₂ ⊆ B₁ ⊔ B₂`. -/
lemma quasiIso_chainComplexMap_homOfLE_sup (h₁ : A₁ ≤ B₁) (h₂ : A₂ ≤ B₂)
    (hq₁ : QuasiIso (chainComplexMap (Subcomplex.homOfLE h₁) R))
    (hq₂ : QuasiIso (chainComplexMap (Subcomplex.homOfLE h₂) R))
    (hq : QuasiIso (chainComplexMap (Subcomplex.homOfLE (inf_le_inf h₁ h₂)) R)) :
    QuasiIso (chainComplexMap (Subcomplex.homOfLE (sup_le_sup h₁ h₂)) R) :=
  -- The inclusions form a map between the pushout squares of the two couples, which commutes
  -- because all composites are inclusions of subcomplexes.
  quasiIso_chainComplexMap_of_isPushout R
    (Subcomplex.BicartSq.isPushout (A₁ := A₁ ⊓ A₂) ⟨rfl, rfl⟩)
    (Subcomplex.BicartSq.isPushout (A₁ := B₁ ⊓ B₂) ⟨rfl, rfl⟩)
    (by simp only [Subcomplex.homOfLE_comp]) (by simp only [Subcomplex.homOfLE_comp])
    (by simp only [Subcomplex.homOfLE_comp]) (by simp only [Subcomplex.homOfLE_comp]) hq hq₁ hq₂

end Sup

section FinsetSup

variable {X : SSet.{w}} {L ι : Type*} [DistribLattice L]

/-- The induction behind `SSet.quasiIso_chainComplexMap_homOfLE_finsetSup'`, with the inclusion of
subcomplexes as part of the conclusion, so that the subcomplexes can be rewritten. -/
private lemma exists_quasiIso_chainComplexMap_homOfLE_finsetSup' (S : InfHom L X.Subcomplex)
    (hS : ∀ a b, ∃ h : S a ⊔ S b ≤ S (a ⊔ b),
      QuasiIso (chainComplexMap (Subcomplex.homOfLE h) R))
    {s : Finset ι} (hs : s.Nonempty) (a : ι → L) :
    ∃ h : s.sup' hs (fun i ↦ S (a i)) ≤ S (s.sup' hs a),
      QuasiIso (chainComplexMap (Subcomplex.homOfLE h) R) := by
  have hrefl (K : X.Subcomplex) :
      ∃ h : K ≤ K, QuasiIso (chainComplexMap (Subcomplex.homOfLE h) R) :=
    ⟨le_rfl, by
      have : IsIso (chainComplexMap (Subcomplex.homOfLE (le_refl K)) R) := Functor.map_isIso _ (𝟙 _)
      exact quasiIso_of_isIso _⟩
  induction hs using Finset.Nonempty.cons_induction generalizing a with
  | singleton i => simpa only [Finset.sup'_singleton] using hrefl _
  | cons i s hi hs ih =>
    rw [Finset.sup'_cons hs, Finset.sup'_cons hs]
    obtain ⟨h₁, hq₁⟩ := hrefl (S (a i))
    obtain ⟨h₂, hq₂⟩ := ih a
    -- The intersections with `S (a i)` are the subcomplexes of the family `a i ⊓ a j`.
    obtain ⟨_, hq₃⟩ : ∃ h : S (a i) ⊓ s.sup' hs (fun j ↦ S (a j)) ≤ S (a i) ⊓ S (s.sup' hs a),
        QuasiIso (chainComplexMap (Subcomplex.homOfLE h) R) := by
      rw [Finset.sup'_inf_distrib_left, ← map_inf, Finset.sup'_inf_distrib_left,
        funext fun j ↦ (map_inf S (a i) (a j)).symm]
      exact ih fun j ↦ a i ⊓ a j
    obtain ⟨h₄, hq₄⟩ := hS (a i) (s.sup' hs a)
    have hq := quasiIso_chainComplexMap_homOfLE_sup R h₁ h₂ hq₁ hq₂ hq₃
    refine ⟨(sup_le_sup h₁ h₂).trans h₄, ?_⟩
    rw [← Subcomplex.homOfLE_comp (sup_le_sup h₁ h₂) h₄,
      show chainComplexMap (Subcomplex.homOfLE (sup_le_sup h₁ h₂) ≫ Subcomplex.homOfLE h₄) R =
        chainComplexMap _ R ≫ chainComplexMap _ R from Functor.map_comp _ _ _]
    infer_instance

/-- **Finite families are excisive when couples are.** Let `S a`, for `a` in a distributive lattice
`L`, be subcomplexes of a simplicial set with `S (a ⊓ b) = S a ⊓ S b`, such that the inclusions
`S a ⊔ S b ⊆ S (a ⊔ b)` induce quasi-isomorphisms on chains with coefficients in `R`. Then for every
nonempty finite family `a` of elements of `L`, the inclusion `⨆ᵢ S (aᵢ) ⊆ S (⨆ᵢ aᵢ)` induces a
quasi-isomorphism on chains. -/
theorem quasiIso_chainComplexMap_homOfLE_finsetSup' (S : InfHom L X.Subcomplex)
    (hS : ∀ a b, QuasiIso (chainComplexMap (Subcomplex.homOfLE
      (sup_le (OrderHomClass.mono S le_sup_left) (OrderHomClass.mono S le_sup_right) :
        S a ⊔ S b ≤ S (a ⊔ b))) R))
    {s : Finset ι} (hs : s.Nonempty) (a : ι → L) :
    QuasiIso (chainComplexMap (Subcomplex.homOfLE
      (Finset.sup'_le hs _ fun _ hi ↦ OrderHomClass.mono S (Finset.le_sup' a hi) :
        s.sup' hs (fun i ↦ S (a i)) ≤ S (s.sup' hs a))) R) :=
  (exists_quasiIso_chainComplexMap_homOfLE_finsetSup' R S (fun a b ↦ ⟨_, hS a b⟩) hs a).choose_spec

end FinsetSup

section Directed

variable {X : SSet.{w}} {J : Type*} [Preorder J] [IsDirectedOrder J]
  [HasColimitsOfShape J (Type w)] [HasColimitsOfShape J C] [HasExactColimitsOfShape J C]
  {K K' : J → X.Subcomplex}

/-- **Directed unions of quasi-isomorphic inclusions.** Let `K j ⊆ K' j` be two monotone families of
subcomplexes of a simplicial set, indexed by a directed preorder `J`. If each inclusion
`K j ⊆ K' j` induces a quasi-isomorphism on chains with coefficients in `R`, and colimits of shape
`J` are exact, then so does the inclusion `⨆ⱼ K j ⊆ ⨆ⱼ K' j` of the unions. -/
lemma quasiIso_chainComplexMap_homOfLE_iSup (hK : Monotone K) (hK' : Monotone K')
    (h : ∀ j, K j ≤ K' j)
    (hq : ∀ j, QuasiIso (chainComplexMap (Subcomplex.homOfLE (h j)) R)) :
    QuasiIso (chainComplexMap (Subcomplex.homOfLE (iSup_mono h)) R) := by
  let F := Subcomplex.toSSetFunctor (X := X) ⋙ (chainComplexFunctor C).obj R
  let α : hK.functor ⟶ hK'.functor := { app j := CategoryTheory.homOfLE (h j) }
  have (j : J) : QuasiIso ((Functor.whiskerRight α F).app j) := hq j
  -- `Subcomplex.toSSetFunctor` preserves filtered colimits.
  exact TauCeti.quasiIso_of_isColimit
    (isColimitOfPreserves F (Preorder.colimitCoconeOfIsLUB hK.functor isLUB_iSup).isColimit)
    (isColimitOfPreserves F (Preorder.colimitCoconeOfIsLUB hK'.functor isLUB_iSup).isColimit)
    (Functor.whiskerRight α F) (F.map (CategoryTheory.homOfLE (iSup_mono h))) fun j ↦ by
      simp only [Functor.mapCocone_ι_app, Functor.whiskerRight_app, ← F.map_comp]
      rfl

end Directed

/-- For a subcomplex `K` of `X` contained in the image of a monomorphism `f : Y ⟶ X`, the inclusion
of the preimage of `K` into `Y` is a quasi-isomorphism on chains exactly when the inclusion of `K`
into the image of `f` is one. -/
lemma quasiIso_chainComplexMap_preimage_ι_iff {X Y : SSet.{w}} (f : Y ⟶ X) [Mono f]
    {K : X.Subcomplex} (hK : K ≤ Subcomplex.range f) :
    QuasiIso (chainComplexMap (K.preimage f).ι R) ↔
      QuasiIso (chainComplexMap (Subcomplex.homOfLE hK) R) := by
  -- The preimage of `K` is isomorphic to `K`, and `Y` to the image of `f`.
  let e := Subfunctor.isoOfRangeEq (G := K) ((K.preimage f).ι ≫ f) (by
    rw [Subfunctor.range_comp, Subfunctor.range_ι]
    exact (Subfunctor.image_preimage_eq_range_inf K f).trans (inf_eq_right.2 hK))
  have he : e.hom ≫ Subcomplex.homOfLE hK = (K.preimage f).ι ≫ Subcomplex.toRange f := by
    rw [← cancel_mono (Subcomplex.range f).ι, Category.assoc, Category.assoc,
      Subcomplex.homOfLE_ι, Subcomplex.toRange_ι]
    exact Subfunctor.isoOfRangeEq_hom_ι _ _
  have he' := congrArg (chainComplexMap · R) he
  simp only [chainComplexMap, Functor.map_comp] at he' ⊢
  rw [← quasiIso_iff_comp_left (((chainComplexFunctor C).obj R).map e.hom), he',
    quasiIso_iff_comp_right]

end SSet
