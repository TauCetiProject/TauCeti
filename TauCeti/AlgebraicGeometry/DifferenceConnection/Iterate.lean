/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Iterate
public import TauCeti.AlgebraicGeometry.DifferenceConnection.Composition
import TauCeti.AlgebraicGeometry.DifferenceConnection.Functoriality
import TauCeti.CategoryTheory.Functor.Basic

/-!
# Iteration of relative difference connections

The functors `iterate` and `iterateOfInvariant` give the `n`-fold iterated connection for the
shift `((End.of σ) ^ n).asHom` on the complement of `iterIdeal I σ n` and by restriction on
an invariant pole complement. The iterated ideal is the finite product
`∏ k ∈ Finset.range n, I.comap ((End.of σ) ^ k).asHom`. When each factor defines an effective
Cartier divisor, this product defines the sum `∑ k < n, (σ^k)^* D`, with the empty sum
giving the zero divisor.

The shift comparisons are `((End.of σ) ^ 0).asHom = 𝟙 X` at zero and
`((End.of σ) ^ (n + 1)).asHom = σ ≫ ((End.of σ) ^ n).asHom` at a successor.
The corresponding ideal identities change the open on which the connection lives.
We transport along both equalities before comparing the morphisms.

## References

* A. Knizel, *Moduli spaces of q-connections and gap probabilities*, IMRN **2016**, 6921–6954,
  Definition 1.5 (arXiv:1506.06718v2).
-/

public section

open CategoryTheory
open CategoryTheory.Limits hiding pullback

namespace TauCeti.AlgebraicGeometry.RelativeDifferenceConnection

open _root_.AlgebraicGeometry
open FiniteLocallyFreeSheaf
open Scheme.IdealSheafData
open CategoryTheory.End (pow_zero_asHom pow_succ_asHom)

universe u

noncomputable section

/-! ### Iterated shifts -/

section Iteration

variable {X : Scheme.{u}}

private def transportIso {σ₁ σ₂ : X ⟶ X} {I₁ I₂ : X.IdealSheafData}
    (hσ : σ₁ = σ₂) (hI : I₁ = I₂) {E : FiniteLocallyFreeSheaf X}
    (e : (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₁.support.compl)).obj E ≅
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₁.support.compl)).obj
        ((FiniteLocallyFreeSheaf.pullback σ₁).obj E)) :
    (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₂.support.compl)).obj E ≅
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₂.support.compl)).obj
        ((FiniteLocallyFreeSheaf.pullback σ₂).obj E) :=
  hσ ▸ hI ▸ e

private lemma transportIso_hom {σ₁ σ₂ : X ⟶ X} {I₁ I₂ : X.IdealSheafData}
    (hσ : σ₁ = σ₂) (hI : I₁ = I₂) {E : FiniteLocallyFreeSheaf X}
    (e : (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₁.support.compl)).obj E ≅
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₁.support.compl)).obj
        ((FiniteLocallyFreeSheaf.pullback σ₁).obj E)) :
    (transportIso hσ hI e).hom =
      (eqToHom (congrArg (fun K : X.IdealSheafData ↦
        (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι K.support.compl)).obj E ⟶
        (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι K.support.compl)).obj
          ((FiniteLocallyFreeSheaf.pullback σ₁).obj E)) hI)) e.hom ≫
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι (I₂).support.compl)).map
        (eqToHom (congrArg (fun k ↦ (FiniteLocallyFreeSheaf.pullback k).obj E)
          hσ)) := by
  subst hσ hI
  simp [transportIso]

private lemma transportIso_comm {σ₁ σ₂ : X ⟶ X} {I₁ I₂ : X.IdealSheafData}
    (hσ : σ₁ = σ₂) (hI : I₁ = I₂) {E F : FiniteLocallyFreeSheaf X}
    {eE : (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₁.support.compl)).obj E ≅
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₁.support.compl)).obj
        ((FiniteLocallyFreeSheaf.pullback σ₁).obj E)}
    {eF : (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₁.support.compl)).obj F ≅
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₁.support.compl)).obj
        ((FiniteLocallyFreeSheaf.pullback σ₁).obj F)}
    (f : E ⟶ F)
    (hf : eE.hom ≫ (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₁.support.compl)).map
        ((FiniteLocallyFreeSheaf.pullback σ₁).map f) =
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₁.support.compl)).map f ≫ eF.hom) :
    (transportIso hσ hI eE).hom ≫
        (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₂.support.compl)).map
          ((FiniteLocallyFreeSheaf.pullback σ₂).map f) =
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₂.support.compl)).map f ≫
        (transportIso hσ hI eF).hom := by
  subst hσ hI
  exact hf

/-- The `n`-fold iterated connection isomorphism `E|_U ≅ ((σⁿ)^* E)|_U` on the complement of
`V(iterIdeal I σ n)`. -/
def iterateIso (σ : X ⟶ X) (I : X.IdealSheafData) :
    (n : ℕ) → (E : RelativeDifferenceConnection σ I) →
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι (iterIdeal I σ n).support.compl)).obj
          E.sheaf ≅
        (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι (iterIdeal I σ n).support.compl)).obj
          ((FiniteLocallyFreeSheaf.pullback ((End.of σ) ^ n).asHom).obj E.sheaf)
  | 0, E =>
    transportIso (pow_zero_asHom (End.of σ)).symm (iterIdeal_zero I σ).symm (idIso ⊤ E.sheaf)
  | n + 1, E =>
    transportIso (pow_succ_asHom (End.of σ) n).symm (iterIdeal_succ' I σ n).symm
      (compIso E.iso (iterateIso σ I n E))

/-- The zeroth connection map is the identity comparison transported to the empty product. -/
lemma iterateIso_zero_hom (σ : X ⟶ X) (I : X.IdealSheafData)
    (E : RelativeDifferenceConnection σ I) :
    (iterateIso σ I 0 E).hom =
      (eqToHom (congrArg (fun K : X.IdealSheafData ↦
        (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι K.support.compl)).obj E.sheaf ⟶
        (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι K.support.compl)).obj
          ((FiniteLocallyFreeSheaf.pullback (𝟙 X)).obj E.sheaf))
          (iterIdeal_zero I σ).symm)) (idIso ⊤ E.sheaf).hom ≫
      (FiniteLocallyFreeSheaf.pullback
            (Scheme.Opens.ι (I.iterIdeal σ 0).support.compl)).map
        (eqToHom (congrArg (fun k ↦ (FiniteLocallyFreeSheaf.pullback k).obj E.sheaf)
          (pow_zero_asHom (End.of σ)).symm)) :=
  by
    rw [iterateIso]
    exact transportIso_hom (pow_zero_asHom (End.of σ)).symm (iterIdeal_zero I σ).symm _

/-- The successor connection map is the composite on the product pole complement,
transported to the successor shift and ideal. -/
lemma iterateIso_succ_hom (σ : X ⟶ X) (I : X.IdealSheafData) (n : ℕ)
    (E : RelativeDifferenceConnection σ I) :
    (iterateIso σ I (n + 1) E).hom =
      (eqToHom (congrArg (fun K : X.IdealSheafData ↦
        (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι K.support.compl)).obj E.sheaf ⟶
        (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι K.support.compl)).obj
          ((FiniteLocallyFreeSheaf.pullback (σ ≫ ((End.of σ) ^ n).asHom)).obj E.sheaf))
          (iterIdeal_succ' I σ n).symm))
        (compIso E.iso (iterateIso σ I n E)).hom ≫
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι (I.iterIdeal σ (n + 1)).support.compl)).map
        (eqToHom (congrArg (fun k ↦ (FiniteLocallyFreeSheaf.pullback k).obj E.sheaf)
          (pow_succ_asHom (End.of σ) n).symm)) :=
  by
    rw [iterateIso]
    exact transportIso_hom (pow_succ_asHom (End.of σ) n).symm (iterIdeal_succ' I σ n).symm _

private lemma compIso_idIso_transport {σ τ ρ : X ⟶ X} {I J J' I' : X.IdealSheafData}
    (E : RelativeDifferenceConnection σ I) (hτ : 𝟙 X = τ) (hJ : J = J')
    (hρ : σ ≫ τ = ρ) (hI : I * J'.comap σ = I') (he : ρ = σ)
    (hle : I'.support.compl ≤ I.support.compl) :
    (transportIso hρ hI (compIso E.iso (transportIso hτ hJ (idIso J E.sheaf)))).hom ≫
      eqToHom (congrArg (fun k ↦ (FiniteLocallyFreeSheaf.pullback
        (Scheme.Opens.ι I'.support.compl)).obj
          ((FiniteLocallyFreeSheaf.pullback k).obj E.sheaf)) he) =
      (enlargeIso σ hle E).hom := by
  subst τ J' ρ I'
  exact compIso_idIso_right_hom J E

/-- After identifying the first power with the original shift, the first iterate is the
original connection on the same pole complement. -/
lemma iterateIso_one_hom_comp_eqToHom (σ : X ⟶ X) (I : X.IdealSheafData)
    (E : RelativeDifferenceConnection σ I) :
    (iterateIso σ I 1 E).hom ≫
      eqToHom (congrArg (fun k ↦ (FiniteLocallyFreeSheaf.pullback
        (Scheme.Opens.ι (I.iterIdeal σ 1).support.compl)).obj
          ((FiniteLocallyFreeSheaf.pullback k).obj E.sheaf))
        (show ((End.of σ) ^ 1).asHom = σ by simp)) =
      (eqToHom (congrArg (fun K : X.IdealSheafData ↦
        (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι K.support.compl)).obj E.sheaf ⟶
        (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι K.support.compl)).obj
          ((FiniteLocallyFreeSheaf.pullback σ).obj E.sheaf))
          (iterIdeal_one I σ).symm)) E.iso.hom := by
  have h := compIso_idIso_transport (J := ⊤) (I' := iterIdeal I σ 1) E
    (pow_zero_asHom (End.of σ)).symm (iterIdeal_zero I σ).symm
    (pow_succ_asHom (End.of σ) 0).symm (iterIdeal_succ' I σ 0).symm
    (by simp) (by rw [iterIdeal_one])
  rw [iterateIso, iterateIso]
  exact h.trans (enlargeIso_hom_eq_of_eq σ (I := iterIdeal I σ 1)
    (congrArg (fun K : X.IdealSheafData ↦ K.support.compl) (iterIdeal_one I σ)) E)

/-- Every horizontal morphism intertwines the `n`-fold iterated connection isomorphisms. -/
@[reassoc (attr := simp)]
lemma iterateIso_comm (σ : X ⟶ X) (I : X.IdealSheafData) (n : ℕ)
    {E F : RelativeDifferenceConnection σ I} (f : E ⟶ F) :
    (iterateIso σ I n E).hom ≫
        (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι (iterIdeal I σ n).support.compl)).map
          ((FiniteLocallyFreeSheaf.pullback ((End.of σ) ^ n).asHom).map f.hom.hom) =
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι (iterIdeal I σ n).support.compl)).map
          f.hom.hom ≫
        (iterateIso σ I n F).hom := by
  induction n with
  | zero =>
    rw [iterateIso, iterateIso]
    refine transportIso_comm (pow_zero_asHom (End.of σ)).symm (iterIdeal_zero I σ).symm f.hom.hom ?_
    exact idIso_comm ⊤ f.hom.hom
  | succ n ih =>
    rw [iterateIso, iterateIso]
    exact transportIso_comm (pow_succ_asHom (End.of σ) n).symm (iterIdeal_succ' I σ n).symm
      f.hom.hom
      (compIso_comm f.hom.hom (comm f) ih)

/-- The `n`-fold iteration functor sending a connection for `(σ, I)` to its `n`-th iterate for
`(σⁿ, iterIdeal I σ n)`. -/
def iterate (σ : X ⟶ X) (I : X.IdealSheafData) (n : ℕ) :
    RelativeDifferenceConnection σ I ⥤
      RelativeDifferenceConnection ((End.of σ) ^ n).asHom (iterIdeal I σ n) where
  obj E := mk E.sheaf (iterateIso σ I n E)
  map f := homMk f.hom.hom (by
    rw [mk_iso, mk_iso]
    exact iterateIso_comm σ I n f)
  map_id _ := hom_ext rfl
  map_comp _ _ := hom_ext rfl

lemma iterate_obj_sheaf (σ : X ⟶ X) (I : X.IdealSheafData) (n : ℕ)
    (E : RelativeDifferenceConnection σ I) : ((iterate σ I n).obj E).sheaf = E.sheaf :=
  (rfl)

@[simp]
lemma iterate_obj (σ : X ⟶ X) (I : X.IdealSheafData) (n : ℕ)
    (E : RelativeDifferenceConnection σ I) :
    (iterate σ I n).obj E = mk E.sheaf (iterateIso σ I n E) := (rfl)

@[simp]
lemma iterate_map_hom (σ : X ⟶ X) (I : X.IdealSheafData) (n : ℕ)
    {E F : RelativeDifferenceConnection σ I} (f : E ⟶ F) :
    ((iterate σ I n).map f).hom.hom =
      eqToHom (iterate_obj_sheaf σ I n E) ≫ f.hom.hom ≫
        eqToHom (iterate_obj_sheaf σ I n F).symm := by
  unfold iterate
  exact (Category.id_comp _).symm.trans
    (congrArg (fun g ↦ 𝟙 E.sheaf ≫ g) (Category.comp_id f.hom.hom).symm)

@[simp] lemma iterate_comp_forget (σ : X ⟶ X) (I : X.IdealSheafData) (n : ℕ) :
    iterate σ I n ⋙ forget ((End.of σ) ^ n).asHom (iterIdeal I σ n) = forget σ I := by
  refine CategoryTheory.Functor.ext (fun E ↦ iterate_obj_sheaf σ I n E) ?_
  intro E F f
  exact iterate_map_hom σ I n f

instance iterate_faithful (σ : X ⟶ X) (I : X.IdealSheafData) (n : ℕ) :
    (iterate σ I n).Faithful :=
  Functor.Faithful.of_comp_eq (iterate_comp_forget σ I n)

instance iterate_additive (σ : X ⟶ X) (I : X.IdealSheafData) (n : ℕ) :
    (iterate σ I n).Additive where
  map_add := hom_ext rfl

/-- When the complement of `V(I)` is forward-invariant under `σ`, the `n`-fold iterate of a
connection stays defined over the same pole ideal `I`. -/
def iterateOfInvariant (σ : X ⟶ X) (I : X.IdealSheafData)
    (hinv : I.support.compl ≤ σ ⁻¹ᵁ I.support.compl) (n : ℕ) :
    RelativeDifferenceConnection σ I ⥤ RelativeDifferenceConnection ((End.of σ) ^ n).asHom I :=
  iterate σ I n ⋙ enlarge ((End.of σ) ^ n).asHom
    (compl_support_le_compl_support_iterIdeal_of_invariant hinv n)

lemma iterateOfInvariant_obj_sheaf (σ : X ⟶ X) (I : X.IdealSheafData)
    (hinv : I.support.compl ≤ σ ⁻¹ᵁ I.support.compl) (n : ℕ)
    (E : RelativeDifferenceConnection σ I) :
    ((iterateOfInvariant σ I hinv n).obj E).sheaf = E.sheaf :=
  (rfl)

@[simp]
lemma iterateOfInvariant_obj (σ : X ⟶ X) (I : X.IdealSheafData)
    (hinv : I.support.compl ≤ σ ⁻¹ᵁ I.support.compl) (n : ℕ)
    (E : RelativeDifferenceConnection σ I) :
    (iterateOfInvariant σ I hinv n).obj E =
      (enlarge ((End.of σ) ^ n).asHom
        (compl_support_le_compl_support_iterIdeal_of_invariant hinv n)).obj
          ((iterate σ I n).obj E) := (rfl)

@[simp]
lemma iterateOfInvariant_map_hom (σ : X ⟶ X) (I : X.IdealSheafData)
    (hinv : I.support.compl ≤ σ ⁻¹ᵁ I.support.compl) (n : ℕ)
    {E F : RelativeDifferenceConnection σ I} (f : E ⟶ F) :
    ((iterateOfInvariant σ I hinv n).map f).hom.hom =
      eqToHom (iterateOfInvariant_obj_sheaf σ I hinv n E) ≫ f.hom.hom ≫
        eqToHom (iterateOfInvariant_obj_sheaf σ I hinv n F).symm := by
  unfold iterateOfInvariant
  exact (Category.id_comp _).symm.trans
    (congrArg (fun g ↦ 𝟙 E.sheaf ≫ g) (Category.comp_id f.hom.hom).symm)

@[simp] lemma iterateOfInvariant_comp_forget (σ : X ⟶ X) (I : X.IdealSheafData)
    (hinv : I.support.compl ≤ σ ⁻¹ᵁ I.support.compl) (n : ℕ) :
    iterateOfInvariant σ I hinv n ⋙ forget ((End.of σ) ^ n).asHom I = forget σ I := by
  refine CategoryTheory.Functor.ext (fun E ↦ iterateOfInvariant_obj_sheaf σ I hinv n E) ?_
  intro E F f
  exact iterateOfInvariant_map_hom σ I hinv n f

instance iterateOfInvariant_faithful (σ : X ⟶ X) (I : X.IdealSheafData)
    (hinv : I.support.compl ≤ σ ⁻¹ᵁ I.support.compl) (n : ℕ) :
    (iterateOfInvariant σ I hinv n).Faithful := by
  unfold iterateOfInvariant
  infer_instance

instance iterateOfInvariant_additive (σ : X ⟶ X) (I : X.IdealSheafData)
    (hinv : I.support.compl ≤ σ ⁻¹ᵁ I.support.compl) (n : ℕ) :
    (iterateOfInvariant σ I hinv n).Additive := by
  unfold iterateOfInvariant
  infer_instance

end Iteration

end

end TauCeti.AlgebraicGeometry.RelativeDifferenceConnection
