/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.Cap
public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.Relative
import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# Relative cap products of cochains with values in a local system

Let `(X, A)` be a topological pair and `L`, `K` local systems of modules over a commutative ring
`R` on `X`. The cap product of an `L`-valued cochain with a `K`-twisted chain
(`TauCeti.LocalCoefficientSystem.capProduct`) sends a singular simplex `σ` to its back face, with
the value of the cochain on the front face of `σ` as coefficient. Both faces of a simplex of `A`
lie in `A`, and this gives the two cap products of a pair, in which the chains are relative:

* `Hᵖ(X; L) ⟶ (Hₙ(X, A; K) ⟶ H_q(X, A; L ⊗ K))` (`TopPair.absoluteCap`): the back face of a
  simplex of `A` lies in `A`, so capping with any cochain preserves the chains of `A`, and
  descends to the relative chains;
* `Hᵖ(X, A; L) ⟶ (Hₙ(X, A; K) ⟶ H_q(X; L ⊗ K))` (`TopPair.directCap`): a relative cochain
  vanishes on the front face of a simplex of `A`, so capping with it kills the chains of `A`, and
  the cap product of a relative cochain with a relative chain is an absolute chain.

Here `p + q = n`, the relative cochains are those vanishing on the simplices of `A`
(`TopPair.directCochainComplex`), and the relative chains are the quotient of the chains of `X` by
those of `A` (`TopPair.twistedChainComplex`). Both cap products satisfy the boundary formula of
the absolute one, as descents of it (`TauCeti.CapProduct.descend`).

They are compatible with the maps of the long exact sequences of the pair that relate them to the
absolute cap product. For `x ∈ Hₙ(X; K)`, `y ∈ Hₙ(X, A; K)`, `α ∈ Hᵖ(X; L)` and
`β ∈ Hᵖ(X, A; L)`, with `j` the maps from absolute to relative (co)homology:

* `j_* x ⌢ α = j_* (x ⌢ α)` (`TopPair.twistedHomologyπ_comp_absoluteCap`);
* `j_* x ⌢ β = x ⌢ j^* β` (`TopPair.twistedHomologyπ_comp_directCap`);
* `y ⌢ j^* β = j_* (y ⌢ β)` (`TopPair.absoluteCap_directCohomologyπ`).

They are also compatible with the connecting maps `∂` of homology and `δ` of cohomology of the
pair. For `y ∈ Hₙ₊₁(X, A; K)`, `α ∈ Hᵖ(X; L)` and `γ ∈ Hᵖ(A; L|A)`, with `i : A ⟶ X` the
inclusion and after the identification `L|A ⊗ K|A ≅ (L ⊗ K)|A`:

* `∂(y ⌢ α) = (-1)^p (∂y ⌢ α|A)` (`TopPair.absoluteCap_comp_twistedHomologyδ`);
* `y ⌢ δγ = i_* (∂y ⌢ γ)` (`TopPair.directCap_directCohomologyδ`).

These are the squares, commuting up to sign, of the ladders of long exact sequences of the pair
along which Poincaré–Lefschetz duality is deduced from Poincaré duality. The chain-level input is
the projection formula for the inclusion of `A`
(`TauCeti.LocalCoefficientSystem.twistedChainComplexMap_f_capChain`).

Capping relative cohomology with the relative fundamental class of a compact manifold with
boundary, with coefficients in its orientation system, gives the twisted Poincaré–Lefschetz
duality maps `Hᵖ(M, ∂M; L) ⟶ H_q(M; L ⊗ o)` and `Hᵖ(M; L) ⟶ H_q(M, ∂M; L ⊗ o)`, which no
hypothesis on the fibres of `L` restricts. The relative cap product `TopPair.twistedCap` instead
caps with cochains that are homomorphisms out of twisted chains into a fixed module, which carry
coefficients in the dual system.

## Main definitions and results

* `TopPair.absoluteCapProduct`, `TopPair.absoluteCap`: the cap product of absolute cochains with
  relative chains, with values in relative chains, and its value on (co)homology.
* `TopPair.directCapProduct`, `TopPair.directCap`: the cap product of relative cochains with
  relative chains, with values in absolute chains, and its value on (co)homology.
* `TopPair.twistedHomologyπ_comp_absoluteCap`, `TopPair.twistedHomologyπ_comp_directCap`,
  `TopPair.absoluteCap_directCohomologyπ`: compatibility with the maps from absolute to relative
  (co)homology.
* `TopPair.absoluteCap_comp_twistedHomologyδ`, `TopPair.directCap_directCohomologyδ`:
  compatibility with the connecting maps.

## References

* A. Hatcher, *Algebraic Topology*, Section 3.3, the relative cap products and their use in
  Poincaré–Lefschetz duality (Theorem 3.43), and Section 3.H, local coefficients.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory TauCeti TauCeti.LocalCoefficientSystem
open scoped Simplicial

universe v w

namespace TopPair

variable {R : Type (max v w)} [CommRing R] (P : TopPair.{v})
  (L K : LocalCoefficientSystem.{max v w, v, max v w} R P.fst)

section Subspace

/-- A class `y ∈ Hₙ₊₁(X, A; K)` is the class of a relative cycle `z` lifting to a chain `y'` of
`X` whose boundary is the image of a cycle `w` of `A` representing `∂y`. -/
private lemma exists_twistedHomologyδ_eq_homologyπ (n : ℕ) (y : P.twistedHomology K (n + 1)) :
    ∃ (w : (P.subspaceSystem K).twistedChainComplex.cycles n)
      (y' : K.twistedChainComplex.X (n + 1)) (z : (P.twistedChainComplex K).cycles (n + 1)),
      (K.twistedChainComplex.d (n + 1) n).hom y' =
          ((twistedChainComplexMap P.map K).f n).hom
            (((P.subspaceSystem K).twistedChainComplex.iCycles n).hom w) ∧
        ((P.twistedChainComplexπ K).f (n + 1)).hom y' =
          ((P.twistedChainComplex K).iCycles (n + 1)).hom z ∧
        ((P.twistedChainComplex K).homologyπ (n + 1)).hom z = y ∧
        ((P.subspaceSystem K).twistedChainComplex.homologyπ n).hom w =
          (P.twistedHomologyδ K (n + 1) n).hom y := by
  obtain ⟨w, hw⟩ := (P.subspaceSystem K).twistedChainComplex.moduleCat_homologyπ_surjective n
    ((P.twistedHomologyδ K (n + 1) n).hom y)
  obtain ⟨y', z, hdy', hπy', hz⟩ :=
    (P.shortExact_twistedChainComplexShortComplex K).moduleCat_exists_d_eq_of_δ_eq (n + 1) n
      (by simp) y w hw.symm
  exact ⟨w, y', z, hdy', hπy', hz, hw⟩

/-- For a cochain `γ'` of `X` restricting to a cocycle `g` of `A` and a cycle `w` of `A`, the image
in `X` of the cycle `w ⌢ g` is `i_* w ⌢ γ'`, after the identification `L|A ⊗ K|A ≅ (L ⊗ K)|A`: the
projection formula for the inclusion `i` of `A`. -/
private lemma twistedChainComplexMap_f_iCycles_cyclesMap_capCycles (p q n : ℕ) (h : p + q = n)
    (γ' : L.cochainComplex.X p) (g : (P.subspaceSystem L).cochainComplex.cycles p)
    (hγ' : ((cochainComplexPullback P.map L).f p).hom γ' =
      ((P.subspaceSystem L).cochainComplex.iCycles p).hom g)
    (w : (P.subspaceSystem K).twistedChainComplex.cycles n) :
    ((twistedChainComplexMap P.map (L ⊗ K)).f q).hom
        (((P.subspaceSystem (L ⊗ K)).twistedChainComplex.iCycles q).hom
          (HomologicalComplex.cyclesMap (LocalCoefficientSystem.twistedChainComplexCoefficientMap
            (pullbackTensorIso P.map.hom L K).inv) q
            ((LocalCoefficientSystem.capProduct (P.subspaceSystem L)
              (P.subspaceSystem K)).capCycles p q n h g w))) =
      ((LocalCoefficientSystem.capProduct L K).capChain p q n h γ').hom
        (((twistedChainComplexMap P.map K).f n).hom
          (((P.subspaceSystem K).twistedChainComplex.iCycles n).hom w)) := by
  have e₁ := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i
    (LocalCoefficientSystem.twistedChainComplexCoefficientMap
      (pullbackTensorIso P.map.hom L K).inv) q)
    ((LocalCoefficientSystem.capProduct (P.subspaceSystem L) (P.subspaceSystem K)).capCycles
      p q n h g w)
  have e₂ := ConcreteCategory.congr_hom
    ((LocalCoefficientSystem.capProduct (P.subspaceSystem L) (P.subspaceSystem K)).capCycles_i
      p q n h g) w
  have e₃ := ConcreteCategory.congr_hom (twistedChainComplexMap_f_capChain P.map L K p q n h γ')
    (((P.subspaceSystem K).twistedChainComplex.iCycles n) w)
  simp only [ModuleCat.comp_apply] at e₁ e₂ e₃
  rw [e₁, e₂, ← hγ', ← e₃]

/-- The class of a cycle `w` of `A` capped with the class of a cocycle `g` of `A`, after the
identification `L|A ⊗ K|A ≅ (L ⊗ K)|A`, is the class of the cycle `w ⌢ g`. -/
private lemma twistedHomologyCoefficientMap_cap_homologyπ (p q n : ℕ) (h : p + q = n)
    (g : (P.subspaceSystem L).cochainComplex.cycles p)
    (w : (P.subspaceSystem K).twistedChainComplex.cycles n) :
    (LocalCoefficientSystem.twistedHomologyCoefficientMap (pullbackTensorIso P.map.hom L K).inv
        q).hom
      ((LocalCoefficientSystem.cap (P.subspaceSystem L) (P.subspaceSystem K) p q n h
        ((P.subspaceSystem L).cochainComplex.homologyπ p g)).hom
        (((P.subspaceSystem K).twistedChainComplex.homologyπ n).hom w)) =
      ((P.subspaceSystem (L ⊗ K)).twistedChainComplex.homologyπ q).hom
        (HomologicalComplex.cyclesMap (LocalCoefficientSystem.twistedChainComplexCoefficientMap
          (pullbackTensorIso P.map.hom L K).inv) q
          ((LocalCoefficientSystem.capProduct (P.subspaceSystem L)
            (P.subspaceSystem K)).capCycles p q n h g w)) := by
  have e₁ := ConcreteCategory.congr_hom
    (LocalCoefficientSystem.cap_homologyπ (P.subspaceSystem L) (P.subspaceSystem K) p q n h g) w
  have e₂ := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality
    (LocalCoefficientSystem.twistedChainComplexCoefficientMap
      (pullbackTensorIso P.map.hom L K).inv) q)
    ((LocalCoefficientSystem.capProduct (P.subspaceSystem L) (P.subspaceSystem K)).capCycles
      p q n h g w)
  simp only [ModuleCat.comp_apply] at e₁ e₂
  rw [e₁, e₂]

end Subspace

section Cap

/-- The cap product of a simplex of `X` lying in `A` with a cochain of `X` vanishes in the
relative chains of `(X, A)`: its back face lies in `A`. -/
private lemma ιTwistedChainComplex_capChain_twistedChainComplexπ_f (p q n : ℕ) (h : p + q = n)
    (c : L.cochainComplex.X p) (σ : (TopCat.toSSet.obj P.fst) _⦋n⦌)
    (hσ : Set.range (TopCat.simplexMap σ) ⊆ Set.range P.map) :
    ιTwistedChainComplex K n σ ≫ (LocalCoefficientSystem.capProduct L K).capChain p q n h c ≫
      (P.twistedChainComplexπ (L ⊗ K)).f q = 0 := by
  ext b
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply,
    capChain_ιTwistedChainComplex_apply, ← LinearMap.comp_apply, ← ModuleCat.hom_comp,
    P.ιTwistedChainComplex_twistedChainComplexπ_f_of_range_subset _ _
      ((TopCat.range_simplexMap_map_subset _ _).trans hσ)]
  simp

/-- **Capping preserves the chains of the subspace**: the cap product of a chain of `A` with a
cochain of `X` vanishes in the relative chains of `(X, A)`, since the back face of a simplex of
`A` lies in `A`. -/
@[reassoc (attr := simp)]
lemma twistedChainComplexMap_f_capChain_twistedChainComplexπ_f (p q n : ℕ) (h : p + q = n)
    (c : L.cochainComplex.X p) :
    (twistedChainComplexMap P.map K).f n ≫
        (LocalCoefficientSystem.capProduct L K).capChain p q n h c ≫
          (P.twistedChainComplexπ (L ⊗ K)).f q = 0 := by
  refine LocalCoefficientSystem.twistedChainComplex_hom_ext _ fun σ ↦ ?_
  rw [ιTwistedChainComplex_twistedChainComplexMap_f_assoc, comp_zero]
  refine ιTwistedChainComplex_capChain_twistedChainComplexπ_f P L K p q n h c _ ?_
  rw [TopCat.simplexMap_app, ContinuousMap.coe_comp]
  exact Set.range_comp_subset_range _ _

/-- The cap product with `c` of a relative chain: the map of relative chains through which the
cap product with `c`, followed by the quotient to relative chains, factors. -/
private def absoluteCapChainAux (p q n : ℕ) (h : p + q = n) (c : L.cochainComplex.X p) :
    (P.twistedChainComplex K).X n ⟶ (P.twistedChainComplex (L ⊗ K)).X q :=
  (P.isColimitCokernelCoforkTwistedChainComplexX K n).desc
    (CokernelCofork.ofπ _
      (P.twistedChainComplexMap_f_capChain_twistedChainComplexπ_f L K p q n h c))

private lemma twistedChainComplexπ_f_absoluteCapChainAux (p q n : ℕ) (h : p + q = n)
    (c : L.cochainComplex.X p) :
    (P.twistedChainComplexπ K).f n ≫ absoluteCapChainAux P L K p q n h c =
      (LocalCoefficientSystem.capProduct L K).capChain p q n h c ≫
        (P.twistedChainComplexπ (L ⊗ K)).f q :=
  (P.isColimitCokernelCoforkTwistedChainComplexX K n).fac _ WalkingParallelPair.one

/-- **The cap product of `L`-valued cochains of `X` with relative `K`-twisted chains of `(X, A)`**,
with values in relative chains twisted by `L ⊗ K`: the descent of the absolute cap product
`TauCeti.LocalCoefficientSystem.capProduct` to relative chains. It satisfies the boundary formula
`∂(x ⌢ c) = (-1)^p (∂x ⌢ c - x ⌢ δc)`. -/
def absoluteCapProduct :
    CapProduct R L.cochainComplex (P.twistedChainComplex K) (P.twistedChainComplex (L ⊗ K)) :=
  (LocalCoefficientSystem.capProduct L K).descend (P.twistedChainComplexπ K)
    (P.twistedChainComplexπ (L ⊗ K)) (absoluteCapChainAux P L K)
    (twistedChainComplexπ_f_absoluteCapChainAux P L K)

/-- **The relative cap product on chains**: the class of a chain `x` of `X`, capped with `c`, is
the class of `x ⌢ c`. -/
@[reassoc (attr := simp)]
lemma twistedChainComplexπ_f_absoluteCapChain (p q n : ℕ) (h : p + q = n)
    (c : L.cochainComplex.X p) :
    (P.twistedChainComplexπ K).f n ≫ (P.absoluteCapProduct L K).capChain p q n h c =
      (LocalCoefficientSystem.capProduct L K).capChain p q n h c ≫
        (P.twistedChainComplexπ (L ⊗ K)).f q := by
  rw [absoluteCapProduct, CapProduct.descend_capChain]
  exact twistedChainComplexπ_f_absoluteCapChainAux P L K p q n h c

/-- **The cap product of the cohomology of `X` with values in `L` and the relative homology of
`(X, A)` twisted by `K`**, `Hᵖ(X; L) ⟶ (Hₙ(X, A; K) ⟶ H_q(X, A; L ⊗ K))` for `p + q = n`,
`R`-linear in the cohomology class. -/
def absoluteCap (p q n : ℕ) (h : p + q = n) :
    L.cohomology p →ₗ[R] (P.twistedHomology K n ⟶ P.twistedHomology (L ⊗ K) q) :=
  (P.absoluteCapProduct L K).cap p q n h

/-- The relative cap product on (co)homology is that of `TopPair.absoluteCapProduct`, so the laws of
`TauCeti.CapProduct` apply to it. -/
lemma absoluteCap_eq_absoluteCapProduct_cap (p q n : ℕ) (h : p + q = n) :
    P.absoluteCap L K p q n h = (P.absoluteCapProduct L K).cap p q n h :=
  (rfl)

/-- The relative cap product of the classes of a relative cycle and of an `L`-valued cocycle is
the class of their cap product. -/
@[reassoc (attr := simp)]
lemma absoluteCap_homologyπ (p q n : ℕ) (h : p + q = n) (c : L.cochainComplex.cycles p) :
    (P.twistedChainComplex K).homologyπ n ≫
        P.absoluteCap L K p q n h (L.cochainComplex.homologyπ p c) =
      (P.absoluteCapProduct L K).capCycles p q n h c ≫
        (P.twistedChainComplex (L ⊗ K)).homologyπ q :=
  (P.absoluteCapProduct L K).cap_homologyπ p q n h c

/-- **The relative cap product extends the absolute one**: for `x ∈ Hₙ(X; K)` and
`α ∈ Hᵖ(X; L)`, the image of `x` in relative homology, capped with `α`, is the image of
`x ⌢ α`. -/
@[reassoc (attr := simp)]
lemma twistedHomologyπ_comp_absoluteCap (p q n : ℕ) (h : p + q = n) (α : L.cohomology p) :
    P.twistedHomologyπ K n ≫ P.absoluteCap L K p q n h α =
      LocalCoefficientSystem.cap L K p q n h α ≫ P.twistedHomologyπ (L ⊗ K) q := by
  rw [absoluteCap_eq_absoluteCapProduct_cap, LocalCoefficientSystem.cap_eq_capProduct_cap,
    absoluteCapProduct]
  exact (LocalCoefficientSystem.capProduct L K).homologyMap_comp_descend_cap _ _ _ _ p q n h α

/-- The boundary of `y' ⌢ a`, for a cocycle `a` of `X` and a chain `y'` of `X` whose boundary is
the image of a cycle `w` of `A`, is `(-1)^p` times the image of `w ⌢ a|A`. -/
private lemma twistedChainComplexMap_f_iCycles_capCycles (p q n : ℕ) (h : p + q = n)
    (a : L.cochainComplex.cycles p) (y' : K.twistedChainComplex.X (n + 1))
    (w : (P.subspaceSystem K).twistedChainComplex.cycles n)
    (hdy' : (K.twistedChainComplex.d (n + 1) n).hom y' =
      ((twistedChainComplexMap P.map K).f n).hom
        (((P.subspaceSystem K).twistedChainComplex.iCycles n).hom w)) :
    ((twistedChainComplexMap P.map (L ⊗ K)).f q).hom
      (((P.subspaceSystem (L ⊗ K)).twistedChainComplex.iCycles q).hom
        (((-1 : ℤ) ^ p) • HomologicalComplex.cyclesMap
          (LocalCoefficientSystem.twistedChainComplexCoefficientMap
            (pullbackTensorIso P.map.hom L K).inv) q
          ((LocalCoefficientSystem.capProduct (P.subspaceSystem L) (P.subspaceSystem K)).capCycles
            p q n h (HomologicalComplex.cyclesMap (cochainComplexPullback P.map L) p a) w))) =
      ((L ⊗ K).twistedChainComplex.d (q + 1) q).hom
        ((LocalCoefficientSystem.capProduct L K).capChain p (q + 1) (n + 1) (by omega)
          (L.cochainComplex.iCycles p a) y') := by
  have e₁ := ConcreteCategory.congr_hom
    (HomologicalComplex.cyclesMap_i (cochainComplexPullback P.map L) p) a
  have e₂ := ConcreteCategory.congr_hom
    ((LocalCoefficientSystem.capProduct L K).capChain_comp_d_of_cycles p q n h a) y'
  simp only [ModuleCat.comp_apply] at e₁ e₂
  rw [map_zsmul, map_zsmul, twistedChainComplexMap_f_iCycles_cyclesMap_capCycles P L K p q n h _ _
    e₁.symm, e₂, ← hdy']
  simp

/-- **The relative cap product and the connecting map**: for `y ∈ Hₙ₊₁(X, A; K)` and
`α ∈ Hᵖ(X; L)` with `p + q = n`, `∂(y ⌢ α) = (-1)^p (∂y ⌢ α|A)` in `H_q(A; (L ⊗ K)|A)`, after the
identification `L|A ⊗ K|A ≅ (L ⊗ K)|A`. -/
theorem absoluteCap_comp_twistedHomologyδ (p q n : ℕ) (h : p + q = n) (α : L.cohomology p) :
    P.absoluteCap L K p (q + 1) (n + 1) (by omega) α ≫ P.twistedHomologyδ (L ⊗ K) (q + 1) q =
      ((-1 : ℤ) ^ p) • (P.twistedHomologyδ K (n + 1) n ≫
        LocalCoefficientSystem.cap (P.subspaceSystem L) (P.subspaceSystem K) p q n h
          (cohomologyPullback P.map L p α) ≫
        LocalCoefficientSystem.twistedHomologyCoefficientMap
          (pullbackTensorIso P.map.hom L K).inv q) := by
  obtain ⟨a, rfl⟩ := L.cochainComplex.moduleCat_homologyπ_surjective p α
  ext y
  -- Represent `∂y` by a cycle `w` of `A`, and `y` by a relative cycle `z` lifting to a chain `y'`
  -- of `X` whose boundary is `w`.
  obtain ⟨w, y', z, hdy', hπy', rfl, hw⟩ := exists_twistedHomologyδ_eq_homologyπ P K n y
  -- The chain `y' ⌢ a` of `X` lifts the relative cycle `z ⌢ a`, and its boundary is the image of
  -- `(-1)^p (w ⌢ a|A)`, so the connecting map sends the class of `z ⌢ a` to the class of that
  -- cycle.
  have hx₂ : ((P.twistedChainComplexπ (L ⊗ K)).f (q + 1)).hom
      ((LocalCoefficientSystem.capProduct L K).capChain p (q + 1) (n + 1) (by omega)
        (L.cochainComplex.iCycles p a) y') =
      (P.twistedChainComplex (L ⊗ K)).iCycles (q + 1)
        ((P.absoluteCapProduct L K).capCycles p (q + 1) (n + 1) (by omega) a z) := by
    rw [← ModuleCat.comp_apply, ← twistedChainComplexπ_f_absoluteCapChain, ModuleCat.comp_apply,
      hπy']
    exact (ConcreteCategory.congr_hom
      ((P.absoluteCapProduct L K).capCycles_i p (q + 1) (n + 1) _ a) z).symm
  have key := (P.shortExact_twistedChainComplexShortComplex (L ⊗ K)).moduleCat_δ_homologyπ
    (q + 1) q (by simp) _ _ hx₂ _ (twistedChainComplexMap_f_iCycles_capCycles P L K p q n h a y' w
      hdy')
  -- Both sides are now classes of cycles, computed by the cap products of cycles.
  have hl := ConcreteCategory.congr_hom
    (P.absoluteCap_homologyπ L K p (q + 1) (n + 1) (by omega) a) z
  have hr := ConcreteCategory.congr_hom
    (HomologicalComplex.homologyπ_naturality (cochainComplexPullback P.map L) p) a
  simp only [ModuleCat.comp_apply] at hl hr
  rw [ModuleCat.comp_apply, hl, key, ModuleCat.hom_zsmul, LinearMap.smul_apply,
    ModuleCat.comp_apply, ModuleCat.comp_apply, ← hw, cohomologyPullback_eq, hr,
    twistedHomologyCoefficientMap_cap_homologyπ, map_zsmul]

end Cap

section DirectCap

/-- The cap product of the image of a simplex of `A` with a cochain vanishing on `A` is zero: the
cochain vanishes on its front face, the image of the front face of the simplex of `A`. -/
private lemma ιTwistedChainComplex_capChain_directCochainComplexι_f (p q n : ℕ) (h : p + q = n)
    (c : (P.directCochainComplex L).X p) (σ : (TopCat.toSSet.obj P.snd) _⦋n⦌) :
    ιTwistedChainComplex K n ((TopCat.toSSet.map P.map).app _ σ) ≫
      (LocalCoefficientSystem.capProduct L K).capChain p q n h
        ((P.directCochainComplexι L).f p c) = 0 := by
  ext b
  have hc : ∀ τ, τ = (TopCat.toSSet.map P.map).app _
      ((TopCat.toSSet.obj P.snd).map (SimplexCategory.subinterval 0 p (by omega)).op σ) →
      cochainComplexEval L p τ ((P.directCochainComplexι L).f p c) = 0 := by
    rintro _ rfl
    exact (P.exists_directCochainComplexι_f_apply_eq_iff L p _).1 ⟨c, rfl⟩ _
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, capChain_ιTwistedChainComplex_apply,
    hc _ (NatTrans.naturality_apply (TopCat.toSSet.map P.map) _ σ).symm, map_zero,
    TensorProduct.zero_tmul, map_zero, map_zero]
  simp

/-- **A relative cochain caps the chains of the subspace to zero**: the cap product of a chain of
`A` with a cochain vanishing on `A` is zero, since the front face of a simplex of `A` lies in
`A`. -/
@[reassoc (attr := simp)]
lemma twistedChainComplexMap_f_capChain_directCochainComplexι_f (p q n : ℕ) (h : p + q = n)
    (c : (P.directCochainComplex L).X p) :
    (twistedChainComplexMap P.map K).f n ≫
        (LocalCoefficientSystem.capProduct L K).capChain p q n h
          ((P.directCochainComplexι L).f p c) = 0 := by
  refine LocalCoefficientSystem.twistedChainComplex_hom_ext _ fun σ ↦ ?_
  rw [ιTwistedChainComplex_twistedChainComplexMap_f_assoc, comp_zero]
  exact ιTwistedChainComplex_capChain_directCochainComplexι_f P L K p q n h c σ

/-- The cap product with a relative cochain `c` of a relative chain: the map of relative chains
through which the cap product with `c` factors. -/
private def directCapChainAux (p q n : ℕ) (h : p + q = n) (c : (P.directCochainComplex L).X p) :
    (P.twistedChainComplex K).X n ⟶ (L ⊗ K).twistedChainComplex.X q :=
  (P.isColimitCokernelCoforkTwistedChainComplexX K n).desc
    (CokernelCofork.ofπ _
      (P.twistedChainComplexMap_f_capChain_directCochainComplexι_f L K p q n h c))

private lemma twistedChainComplexπ_f_directCapChainAux (p q n : ℕ) (h : p + q = n)
    (c : (P.directCochainComplex L).X p) :
    (P.twistedChainComplexπ K).f n ≫ directCapChainAux P L K p q n h c =
      (LocalCoefficientSystem.capProduct L K).capChain p q n h
        ((P.directCochainComplexι L).f p c) :=
  (P.isColimitCokernelCoforkTwistedChainComplexX K n).fac _ WalkingParallelPair.one

/-- **The cap product of relative `L`-valued cochains of `(X, A)` with relative `K`-twisted chains
of `(X, A)`**, with values in absolute chains of `X` twisted by `L ⊗ K`: the descent to relative
chains of the absolute cap product with cochains vanishing on `A`. It satisfies the boundary
formula `∂(x ⌢ c) = (-1)^p (∂x ⌢ c - x ⌢ δc)`. -/
def directCapProduct :
    CapProduct R (P.directCochainComplex L) (P.twistedChainComplex K) (L ⊗ K).twistedChainComplex :=
  ((LocalCoefficientSystem.capProduct L K).comp (P.directCochainComplexι L) (𝟙 _) (𝟙 _)).descend
    (P.twistedChainComplexπ K) (𝟙 _) (directCapChainAux P L K) fun p q n h c ↦ by
      simpa using twistedChainComplexπ_f_directCapChainAux P L K p q n h c

/-- **The cap product of a relative cochain on chains**: the class of a chain `x` of `X`, capped
with a relative cochain `c`, is `x ⌢ c`, the cap product of `x` with `c` read as a cochain of
`X`. -/
@[reassoc (attr := simp)]
lemma twistedChainComplexπ_f_directCapChain (p q n : ℕ) (h : p + q = n)
    (c : (P.directCochainComplex L).X p) :
    (P.twistedChainComplexπ K).f n ≫ (P.directCapProduct L K).capChain p q n h c =
      (LocalCoefficientSystem.capProduct L K).capChain p q n h
        ((P.directCochainComplexι L).f p c) := by
  rw [directCapProduct, CapProduct.descend_capChain]
  exact twistedChainComplexπ_f_directCapChainAux P L K p q n h c

/-- **The cap product of the relative cohomology of `(X, A)` with values in `L` and the relative
homology of `(X, A)` twisted by `K`**, `Hᵖ(X, A; L) ⟶ (Hₙ(X, A; K) ⟶ H_q(X; L ⊗ K))` for
`p + q = n`, `R`-linear in the cohomology class. -/
def directCap (p q n : ℕ) (h : p + q = n) :
    P.directCohomology L p →ₗ[R] (P.twistedHomology K n ⟶ (L ⊗ K).twistedHomology q) :=
  (P.directCapProduct L K).cap p q n h

/-- The cap product of relative classes is that of `TopPair.directCapProduct`, so the laws of
`TauCeti.CapProduct` apply to it. -/
lemma directCap_eq_directCapProduct_cap (p q n : ℕ) (h : p + q = n) :
    P.directCap L K p q n h = (P.directCapProduct L K).cap p q n h :=
  (rfl)

/-- The cap product of the classes of a relative cycle and of a relative `L`-valued cocycle is the
class of their cap product. -/
@[reassoc (attr := simp)]
lemma directCap_homologyπ (p q n : ℕ) (h : p + q = n) (c : (P.directCochainComplex L).cycles p) :
    (P.twistedChainComplex K).homologyπ n ≫
        P.directCap L K p q n h ((P.directCochainComplex L).homologyπ p c) =
      (P.directCapProduct L K).capCycles p q n h c ≫ (L ⊗ K).twistedChainComplex.homologyπ q :=
  (P.directCapProduct L K).cap_homologyπ p q n h c

/-- **Capping with a relative class**: for `x ∈ Hₙ(X; K)` and `β ∈ Hᵖ(X, A; L)`, the image of `x`
in relative homology, capped with `β`, is `x` capped with the image of `β` in the cohomology of
`X`. -/
@[reassoc (attr := simp)]
lemma twistedHomologyπ_comp_directCap (p q n : ℕ) (h : p + q = n)
    (β : P.directCohomology L p) :
    P.twistedHomologyπ K n ≫ P.directCap L K p q n h β =
      LocalCoefficientSystem.cap L K p q n h (P.directCohomologyπ L p β) := by
  rw [directCap_eq_directCapProduct_cap, LocalCoefficientSystem.cap_eq_capProduct_cap]
  simpa using ((P.directCapProduct L K).cap_homologyMap_comp_homologyMap
    (LocalCoefficientSystem.capProduct L K) (P.directCochainComplexι L)
    (P.twistedChainComplexπ K) (𝟙 _) (fun p q n h c ↦ by simp) p q n h β).symm

/-- **The two relative cap products agree**: for `y ∈ Hₙ(X, A; K)` and `β ∈ Hᵖ(X, A; L)`, `y`
capped with the image of `β` in the cohomology of `X` is the image in relative homology of
`y ⌢ β`. -/
@[simp]
lemma absoluteCap_directCohomologyπ (p q n : ℕ) (h : p + q = n) (β : P.directCohomology L p) :
    P.absoluteCap L K p q n h (P.directCohomologyπ L p β) =
      P.directCap L K p q n h β ≫ P.twistedHomologyπ (L ⊗ K) q := by
  have := (P.directCapProduct L K).cap_naturality (P.absoluteCapProduct L K)
    (P.directCochainComplexι L) (𝟙 _) (P.twistedChainComplexπ (L ⊗ K)) (fun p q n h c ↦ by
      rw [HomologicalComplex.id_f, Category.id_comp, ← cancel_epi ((P.twistedChainComplexπ K).f n),
        twistedChainComplexπ_f_absoluteCapChain, twistedChainComplexπ_f_directCapChain_assoc])
    p q n h β
  simpa [absoluteCap_eq_absoluteCapProduct_cap, directCap_eq_directCapProduct_cap] using this

/-- For a cochain `γ'` of `X` whose restriction to `A` is a cocycle `g` and whose coboundary is a
relative cocycle `r`, and a chain `y'` of `X` lifting a relative cycle `z` and whose boundary is
the image of a cycle `w` of `A`, the cycles `z ⌢ r` and `i_* (w ⌢ g)` of `X` differ by the
boundary of `-(-1)^p (y' ⌢ γ')`: by the boundary formula, `y' ⌢ δγ' - ∂y' ⌢ γ'` is that
boundary. -/
private lemma iCycles_capCycles_sub_iCycles_cyclesMap (p q n : ℕ) (h : p + q = n)
    (r : (P.directCochainComplex L).cycles (p + 1)) (γ' : L.cochainComplex.X p)
    (g : (P.subspaceSystem L).cochainComplex.cycles p)
    (hdγ' : (L.cochainComplex.d p (p + 1)).hom γ' =
      ((P.directCochainComplexι L).f (p + 1)).hom ((P.directCochainComplex L).iCycles (p + 1) r))
    (hγ' : ((cochainComplexPullback P.map L).f p).hom γ' =
      ((P.subspaceSystem L).cochainComplex.iCycles p).hom g)
    (z : (P.twistedChainComplex K).cycles (n + 1)) (y' : K.twistedChainComplex.X (n + 1))
    (hπy' : ((P.twistedChainComplexπ K).f (n + 1)).hom y' =
      ((P.twistedChainComplex K).iCycles (n + 1)).hom z)
    (w : (P.subspaceSystem K).twistedChainComplex.cycles n)
    (hdy' : (K.twistedChainComplex.d (n + 1) n).hom y' =
      ((twistedChainComplexMap P.map K).f n).hom
        (((P.subspaceSystem K).twistedChainComplex.iCycles n).hom w)) :
    ((L ⊗ K).twistedChainComplex.iCycles q).hom
        ((P.directCapProduct L K).capCycles (p + 1) q (n + 1) (by omega) r z) -
      ((L ⊗ K).twistedChainComplex.iCycles q).hom
        (HomologicalComplex.cyclesMap (twistedChainComplexMap P.map (L ⊗ K)) q
          (HomologicalComplex.cyclesMap (LocalCoefficientSystem.twistedChainComplexCoefficientMap
            (pullbackTensorIso P.map.hom L K).inv) q
            ((LocalCoefficientSystem.capProduct (P.subspaceSystem L)
              (P.subspaceSystem K)).capCycles p q n h g w))) =
      ((L ⊗ K).twistedChainComplex.d (q + 1) q).hom
        (-(((-1 : ℤ) ^ p) • (LocalCoefficientSystem.capProduct L K).capChain p (q + 1) (n + 1)
          (by omega) γ' y')) := by
  have e₁ := ConcreteCategory.congr_hom
    ((P.directCapProduct L K).capCycles_i (p + 1) q (n + 1) (by omega) r) z
  have e₂ := ConcreteCategory.congr_hom (P.twistedChainComplexπ_f_directCapChain L K (p + 1) q
    (n + 1) (by omega) ((P.directCochainComplex L).iCycles (p + 1) r)) y'
  have e₃ := ConcreteCategory.congr_hom
    (HomologicalComplex.cyclesMap_i (twistedChainComplexMap P.map (L ⊗ K)) q)
    (HomologicalComplex.cyclesMap (LocalCoefficientSystem.twistedChainComplexCoefficientMap
      (pullbackTensorIso P.map.hom L K).inv) q
      ((LocalCoefficientSystem.capProduct (P.subspaceSystem L) (P.subspaceSystem K)).capCycles
        p q n h g w))
  have e₄ := ConcreteCategory.congr_hom
    ((LocalCoefficientSystem.capProduct L K).capChain_comp_d p q n h γ') y'
  simp only [ModuleCat.comp_apply, ModuleCat.hom_zsmul, ModuleCat.hom_sub, LinearMap.smul_apply,
    LinearMap.sub_apply] at e₁ e₂ e₃ e₄
  rw [e₁, ← hπy', e₂, ← hdγ', e₃,
    twistedChainComplexMap_f_iCycles_cyclesMap_capCycles P L K p q n h γ' g hγ' w, ← hdy', map_neg,
    map_zsmul, e₄]
  simp [smul_smul, ← mul_pow]

/-- **The relative cap product and the connecting maps**: for `y ∈ Hₙ₊₁(X, A; K)` and
`γ ∈ Hᵖ(A; L|A)` with `p + q = n`, `y ⌢ δγ = i_* (∂y ⌢ γ)` in `H_q(X; L ⊗ K)`, where
`δγ ∈ Hᵖ⁺¹(X, A; L)` is the connecting map of cohomology, `i : A ⟶ X` the inclusion, and
`L|A ⊗ K|A ≅ (L ⊗ K)|A`. -/
theorem directCap_directCohomologyδ (p q n : ℕ) (h : p + q = n)
    (γ : (P.subspaceSystem L).cohomology p) :
    P.directCap L K (p + 1) q (n + 1) (by omega) ((P.directCohomologyδ L p (p + 1)) γ) =
      P.twistedHomologyδ K (n + 1) n ≫
        LocalCoefficientSystem.cap (P.subspaceSystem L) (P.subspaceSystem K) p q n h γ ≫
          LocalCoefficientSystem.twistedHomologyCoefficientMap
            (pullbackTensorIso P.map.hom L K).inv q ≫
            LocalCoefficientSystem.twistedHomologyMap P.map (L ⊗ K) q := by
  -- Represent `δγ` by a relative cocycle `r`, and `γ` by a cocycle `g` of `A` extending to a
  -- cochain `γ'` of `X` whose coboundary is `r`.
  obtain ⟨r, hr⟩ := (P.directCochainComplex L).moduleCat_homologyπ_surjective (p + 1)
    ((P.directCohomologyδ L p (p + 1)).hom γ)
  obtain ⟨γ', g, hdγ', hγ', rfl⟩ :=
    (P.shortExact_directCochainComplexShortComplex L).moduleCat_exists_d_eq_of_δ_eq p (p + 1)
      (by simp) γ r hr.symm
  ext y
  -- Represent `∂y` by a cycle `w` of `A`, and `y` by a relative cycle `z` lifting to a chain `y'`
  -- of `X` whose boundary is `w`.
  obtain ⟨w, y', z, hdy', hπy', rfl, hw⟩ := exists_twistedHomologyδ_eq_homologyπ P K n y
  -- Both sides are classes of cycles, computed by the cap products of cycles; these cycles differ
  -- by a boundary.
  have hl := ConcreteCategory.congr_hom
    (P.directCap_homologyπ L K (p + 1) q (n + 1) (by omega) r) z
  have hr' := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality
    (twistedChainComplexMap P.map (L ⊗ K)) q)
    (HomologicalComplex.cyclesMap (LocalCoefficientSystem.twistedChainComplexCoefficientMap
      (pullbackTensorIso P.map.hom L K).inv) q
      ((LocalCoefficientSystem.capProduct (P.subspaceSystem L) (P.subspaceSystem K)).capCycles
        p q n h g w))
  simp only [ModuleCat.comp_apply] at hl hr'
  rw [ModuleCat.comp_apply, ← hr, hl]
  simp only [ModuleCat.comp_apply]
  rw [← hw, twistedHomologyCoefficientMap_cap_homologyπ, hr']
  exact HomologicalComplex.moduleCat_homologyπ_eq_of_iCycles_sub_eq_d _ _
    (iCycles_capCycles_sub_iCycles_cyclesMap P L K p q n h r γ' g hdγ' hγ' z y' hπy' w hdy')

end DirectCap

end TopPair
