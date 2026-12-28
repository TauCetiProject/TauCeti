/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Monoidal.Cap.Basic
public import TauCeti.Algebra.Homology.Monoidal.Homology.Cross
public import TauCeti.Algebra.Homology.Monoidal.Summand

/-!
# Cap products and cross products of chain complexes

Let `A`, `B`, `E` and `L` be chain complexes indexed by `ℕ` in a monoidal category and let
`D : E ⟶ A ⊗ B` be a diagonal. Then `E ⊗ L` has the diagonal

`E ⊗ L ⟶ (A ⊗ B) ⊗ L ≅ A ⊗ (B ⊗ L)`,

which only splits the first factor, and a cochain `φ` of `A` with values in the unit object caps
chains of `E` along `D` and chains of `E ⊗ L` along this diagonal. This file proves that the two
cap products are compatible with tensor products of chains,

`(x ⊗ y) ⌢ φ = (x ⌢ φ) ⊗ y`,

on chains, on cycles and on homology, where it reads `(x × y) ⌢ α = (x ⌢ α) × y` for the homology
cross product `HomologicalComplex.homologyCross`. There is no sign, because the cap product
evaluates the cochain on the first tensor factor.

This is the algebraic half of the formula for the cap product of a homology cross product with a
class pulled back from the first factor,
`TauCeti.AlgebraicTopology.Cohomology.Cap.Cross`; the other half is the coassociativity of the
Alexander–Whitney map.

## Main definitions and results

* `TauCeti.ChainComplex.unitAction`: the action of the unit object on a chain complex, by the left
  unitors.
* `TauCeti.ChainComplex.ιTensorObj_capChain_associator`: `(x ⊗ y) ⌢ φ = (x ⌢ φ) ⊗ y` on chains.
* `TauCeti.ChainComplex.homologyCross_comp_cap_associator`: `(x × y) ⌢ α = (x ⌢ α) × y` on
  homology.

## References

* E. H. Spanier, *Algebraic Topology*, McGraw–Hill, 1966, Chapter 5, Section 6.
* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.3 (the cap product) and Section 3.B (the cross product).
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory HomologicalComplex

namespace TauCeti.ChainComplex

universe v u

attribute [local instance] HasFiniteBiproducts.of_hasFiniteCoproducts

variable {C : Type u} [Category.{v} C]

section Chain

variable [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]

/-- **The action of the unit object on a chain complex**: the chain map `𝟙 ⊗ K ⟶ K` given by the
left unitors. It is the action along which a cochain with values in the unit object is capped. -/
def unitAction (K : ChainComplex C ℕ) :
    ((tensorLeft (𝟙_ C)).mapHomologicalComplex _).obj K ⟶ K where
  f i := (λ_ (K.X i)).hom

/-- The components of the action of the unit object are the left unitors. -/
@[simp]
lemma unitAction_f (K : ChainComplex C ℕ) (i : ℕ) : (unitAction K).f i = (λ_ (K.X i)).hom :=
  (rfl)

/-- The action of the unit object is natural in the chain complex. -/
@[reassoc]
lemma unitAction_naturality {K K' : ChainComplex C ℕ} (g : K ⟶ K') :
    unitAction K ≫ g = ((tensorLeft (𝟙_ C)).mapHomologicalComplex _).map g ≫ unitAction K' := by
  ext i : 1
  simp

variable [HasFiniteCoproducts C] {k : Type*} [Semiring k] [Linear k C] [MonoidalLinear k C]
  {A B E : ChainComplex C ℕ}
  (L : ChainComplex C ℕ) (D : E ⟶ A ⊗ B)

/-- **Capping a tensor product of chains with a cochain of the first factor**,
`(x ⊗ y) ⌢ φ = (x ⌢ φ) ⊗ y`: on the summand `E_n ⊗ L_s` of `E ⊗ L`, capping with a cochain `φ` of
`A` along the diagonal `E ⊗ L ⟶ (A ⊗ B) ⊗ L ≅ A ⊗ (B ⊗ L)` is capping with `φ` along `D` in the
first factor. -/
lemma ιTensorObj_capChain_associator (p q n s m N : ℕ) (h : p + q = n) (hN : n + s = N)
    (hm : q + s = m) (h' : p + m = N) (φ : A.X p ⟶ 𝟙_ C) :
    ιTensorObj E L n s N hN ≫
        capChain k ((D ▷ L) ≫ (α_ A B L).hom) (unitAction (B ⊗ L)) p m N h' φ =
      (capChain k D (unitAction B) p q n h φ ▷ L.X s) ≫ ιTensorObj B L q s m hm := by
  -- The formula on `(A ⊗ B) ⊗ L`, checked on the summands `(A_i ⊗ B_j) ⊗ L_s`.
  have key : ιTensorObj (A ⊗ B) L n s N hN ≫ (α_ A B L).hom.f N ≫
        tensorCochain ((unitAction (B ⊗ L)).f m) φ (𝟙 ((B ⊗ L).X m)) N =
      (tensorCochain ((unitAction B).f q) φ (𝟙 (B.X q)) n ▷ L.X s) ≫ ιTensorObj B L q s m hm := by
    have : Finite { pq : ℕ × ℕ // pq.1 + pq.2 = n } :=
      Set.Finite.to_subtype (s := {pq : ℕ × ℕ | pq.1 + pq.2 = n})
        ((Finset.antidiagonal n).finite_toSet.subset fun _ ↦ Finset.mem_antidiagonal.2)
    refine Functor.map_tensorObj_hom_ext (tensorRight (L.X s)) fun i j hij ↦ ?_
    change (ιTensorObj A B i j n hij ▷ L.X s) ≫ _ = (ιTensorObj A B i j n hij ▷ L.X s) ≫ _
    rw [ι_ι_associator_hom_assoc A B L i j s n (j + s) N hij rfl hN (by omega),
      ← comp_whiskerRight_assoc]
    by_cases hi : i = p
    · subst hi
      obtain rfl : j = q := by omega
      subst hm
      rw [ιTensorObj_tensorCochain, ιTensorObj_tensorCochain, unitAction_f, unitAction_f]
      -- `(B ⊗ L).X` and `(tensorObj B L).X`, the target of `ιTensorObj`, agree by definition.
      have hex : (A.X i ◁ ιTensorObj B L j s (j + s) rfl) ≫ (φ ▷ (B ⊗ L).X (j + s)) =
          (φ ▷ (B.X j ⊗ L.X s)) ≫ (𝟙_ C ◁ ιTensorObj B L j s (j + s) rfl) :=
        whisker_exchange φ (ιTensorObj B L j s (j + s) rfl)
      have hl : (𝟙_ C ◁ ιTensorObj B L j s (j + s) rfl) ≫ (λ_ ((B ⊗ L).X (j + s))).hom =
          (λ_ (B.X j ⊗ L.X s)).hom ≫ ιTensorObj B L j s (j + s) rfl :=
        leftUnitor_naturality (ιTensorObj B L j s (j + s) rfl)
      simp only [tensorHom_def, whiskerLeft_id, Category.comp_id, Category.assoc,
        comp_whiskerRight]
      rw [reassoc_of% hex, hl, ← associator_naturality_left_assoc, leftUnitor_tensor_hom_assoc]
      simp
    · rw [ιTensorObj_tensorCochain_of_ne_left _ _ _ _ hi,
        ιTensorObj_tensorCochain_of_ne_left _ _ _ _ hi]
      simp
  rw [capChain_apply, capChain_apply, HomologicalComplex.comp_f, Category.assoc,
    ι_whiskerRight_assoc, key, comp_whiskerRight, Category.assoc]

end Chain

section Homology

variable [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C] {k : Type*} [CommRing k]
  [Linear k C] [MonoidalLinear k C] {A B E : ChainComplex C ℕ} (L : ChainComplex C ℕ)
  (D : E ⟶ A ⊗ B)

/-- **Capping a tensor product of cycles with a cocycle of the first factor**,
`(x ⊗ y) ⌢ φ = (x ⌢ φ) ⊗ y`. -/
@[reassoc]
lemma cyclesCross_comp_capCycles_associator (p q n s m N : ℕ) (h : p + q = n) (hN : n + s = N)
    (hm : q + s = m) (h' : p + m = N) (φ : (A.linearYonedaObj k (𝟙_ C)).cycles p) :
    cyclesCross E L n s N hN ≫
        capCycles k ((D ▷ L) ≫ (α_ A B L).hom) (unitAction (B ⊗ L)) p m N h' φ =
      (capCycles k D (unitAction B) p q n h φ ▷ L.cycles s) ≫ cyclesCross B L q s m hm := by
  -- The monoidal product `⊗` of complexes is `HomologicalComplex.tensorObj` by definition.
  have hE : cyclesCross E L n s N hN ≫ (E ⊗ L).iCycles N =
      (E.iCycles n ⊗ₘ L.iCycles s) ≫ ιTensorObj E L n s N hN := cyclesCross_iCycles ..
  have hB : cyclesCross B L q s m hm ≫ (B ⊗ L).iCycles m =
      (B.iCycles q ⊗ₘ L.iCycles s) ≫ ιTensorObj B L q s m hm := cyclesCross_iCycles ..
  rw [← cancel_mono ((B ⊗ L).iCycles m), Category.assoc, capCycles_i, Category.assoc,
    hB, reassoc_of% hE, ιTensorObj_capChain_associator L D p q n s m N h hN hm h',
    whiskerRight_comp_tensorHom_assoc, capCycles_i, tensorHom_def_assoc, tensorHom_def_assoc,
    comp_whiskerRight, Category.assoc, whisker_exchange_assoc]

/-- **Capping a cross product with a class of the first factor**, `(x × y) ⌢ α = (x ⌢ α) × y`: for
a diagonal `D : E ⟶ A ⊗ B`, capping the cross product of `x ∈ Hₙ(E)` and `y ∈ H_s(L)` with a class
`α ∈ Hᵖ(Hom(A, 𝟙))` along the diagonal `E ⊗ L ⟶ (A ⊗ B) ⊗ L ≅ A ⊗ (B ⊗ L)` is the cross product of
`x ⌢ α`, taken along `D`, with `y`. -/
@[reassoc]
lemma homologyCross_comp_cap_associator (p q n s m N : ℕ) (h : p + q = n) (hN : n + s = N)
    (hm : q + s = m) (h' : p + m = N)
    [PreservesColimitsOfShape WalkingParallelPair (tensorLeft (E.homology n))]
    [PreservesColimitsOfShape WalkingParallelPair (tensorLeft (B.homology q))]
    [PreservesColimitsOfShape WalkingParallelPair (tensorRight (L.cycles s))]
    [PreservesColimitsOfShape WalkingParallelPair
      (tensorRight (L.X ((ComplexShape.down ℕ).prev s)))]
    (α : (A.linearYonedaObj k (𝟙_ C)).homology p) :
    homologyCross E L n s N hN ≫
        cap k ((D ▷ L) ≫ (α_ A B L).hom) (unitAction (B ⊗ L)) p m N h' α =
      (cap k D (unitAction B) p q n h α ▷ L.homology s) ≫ homologyCross B L q s m hm := by
  obtain ⟨φ, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ p α
  refine homology_tensor_homology_hom_ext E L n s ?_
  -- The monoidal product `⊗` of complexes is `HomologicalComplex.tensorObj` by definition.
  have hB : cyclesCross B L q s m hm ≫ (B ⊗ L).homologyπ m =
      (B.homologyπ q ⊗ₘ L.homologyπ s) ≫ homologyCross B L q s m hm :=
    (homologyπ_tensorHom_homologyCross B L q s m hm).symm
  rw [homologyπ_tensorHom_homologyCross_assoc, cap_homologyπ,
    cyclesCross_comp_capCycles_associator_assoc L D p q n s m N h hN hm h',
    tensorHom_comp_whiskerRight_assoc, cap_homologyπ, hB, whiskerRight_comp_tensorHom_assoc]

end Homology

end TauCeti.ChainComplex
