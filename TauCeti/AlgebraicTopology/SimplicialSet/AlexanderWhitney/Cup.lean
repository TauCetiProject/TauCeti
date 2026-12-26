/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Monoidal.Cup
public import TauCeti.AlgebraicTopology.Cohomology.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.AlexanderWhitney.Diagonal

/-!
# The cup product of simplicial cochains

Let `C` be a `k`-linear preadditive monoidal category with coproducts and let `K` be a simplicial
set. The cup product of cochains of `K` is the cup product `TauCeti.ChainComplex.cupCochain` along
the Alexander–Whitney diagonal `K.alexanderWhitneyDiagonal u` of a coefficient morphism
`u : T ⟶ R ⊗ S`, for a pairing `μ : M ⊗ N ⟶ P`. This file evaluates it on a simplex and proves that
it is associative when the coefficient maps are coassociative and the pairings are associative
(up to the associators), and unital when the coefficient maps and pairings satisfy the unit
equations. The singular case is
`K = Sing X` (`TauCeti.AlgebraicTopology.Cohomology.Cup.Basic`).

## Main results

* `SSet.ιChainComplex_cupCochain_alexanderWhitneyDiagonal`: the cup product on a simplex.
* `SSet.cupCochain_alexanderWhitneyDiagonal_assoc`: associativity.
* `SSet.cupCochain_constCochain_left`, `SSet.cupCochain_constCochain_right`: the constant
  `0`-cochain is a unit when the coefficient morphism and pairing satisfy the unit equations.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.2, including the associativity and unit of the cup product.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Simplicial

universe w v u

namespace SSet

attribute [local instance] hasFiniteCoproducts_of_hasCoproducts
attribute [local instance] HasFiniteBiproducts.of_hasFiniteCoproducts

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C] [MonoidalCategory C]
  [MonoidalPreadditive C] {k : Type*} [CommSemiring k] [Linear k C] [MonoidalLinear k C]
  {R S T M N P : C}

/-- **The cup product of simplicial cochains on a simplex**: for cochains `φ` of degree `p` and `ψ`
of degree `q`, the value of `φ ⌣ ψ` on a `(p + q)`-simplex `σ` is `φ` of the front
`p`-face of `σ` tensored with `ψ` of its back `q`-face, followed by `μ`, after the coefficient
morphism `u`. -/
@[simp↓]
lemma ιChainComplex_cupCochain_alexanderWhitneyDiagonal (K : SSet.{w}) (u : T ⟶ R ⊗ S)
    (μ : M ⊗ N ⟶ P) (p q n : ℕ) (h : p + q = n) (φ : (K.chainComplex R).X p ⟶ M)
    (ψ : (K.chainComplex S).X q ⟶ N) (σ : K _⦋n⦌) :
    K.ιChainComplex σ ≫
        TauCeti.ChainComplex.cupCochain k (K.alexanderWhitneyDiagonal u) μ p q n h φ ψ =
      u ≫ ((K.ιChainComplex (K.map (SimplexCategory.subinterval 0 p (by omega)).op σ) ≫ φ) ⊗ₘ
          (K.ιChainComplex (K.map (SimplexCategory.subinterval p q (by omega)).op σ) ≫ ψ)) ≫
        μ := by
  rw [TauCeti.ChainComplex.cupCochain_apply,
    ιChainComplex_alexanderWhitneyDiagonal_f_tensorCochain K u μ p q n h]

section Laws

variable {R₁ R₂ R₃ T₁₂ T₂₃ M₁ M₂ M₃ M₁₂ M₂₃ : C}

/-- **Associativity of the cup product of simplicial cochains**: `(φ₁ ⌣ φ₂) ⌣ φ₃ = φ₁ ⌣ (φ₂ ⌣ φ₃)`,
for coefficient morphisms that are coassociative up to the associator (`hu`) and pairings that
are associative up to the associator (`hμ`).  Both sides evaluate a simplex on its front
`p`-face, its middle `q`-face and its back `r`-face.  In the usual case, where every coefficient
object is `𝟙_ C` and every coefficient morphism is `(λ_ _).inv`, `hu` holds by monoidal coherence
and `hμ` is the associativity of a ring object of coefficients. -/
lemma cupCochain_alexanderWhitneyDiagonal_assoc (K : SSet.{w})
    {u₁₂ : T₁₂ ⟶ R₁ ⊗ R₂} {u : T ⟶ T₁₂ ⊗ R₃} {u₂₃ : T₂₃ ⟶ R₂ ⊗ R₃} {u' : T ⟶ R₁ ⊗ T₂₃}
    (hu : u ≫ u₁₂ ▷ R₃ ≫ (α_ R₁ R₂ R₃).hom = u' ≫ R₁ ◁ u₂₃)
    {μ₁₂ : M₁ ⊗ M₂ ⟶ M₁₂} {μ : M₁₂ ⊗ M₃ ⟶ P} {μ₂₃ : M₂ ⊗ M₃ ⟶ M₂₃} {μ' : M₁ ⊗ M₂₃ ⟶ P}
    (hμ : μ₁₂ ▷ M₃ ≫ μ = (α_ M₁ M₂ M₃).hom ≫ M₁ ◁ μ₂₃ ≫ μ')
    {p q r m m' n : ℕ} (h₁₂ : p + q = m) (h : m + r = n) (h₂₃ : q + r = m') (h' : p + m' = n)
    (φ₁ : (K.chainComplex R₁).X p ⟶ M₁) (φ₂ : (K.chainComplex R₂).X q ⟶ M₂)
    (φ₃ : (K.chainComplex R₃).X r ⟶ M₃) :
    TauCeti.ChainComplex.cupCochain k (K.alexanderWhitneyDiagonal u) μ m r n h
        (TauCeti.ChainComplex.cupCochain k (K.alexanderWhitneyDiagonal u₁₂) μ₁₂ p q m h₁₂ φ₁ φ₂)
        φ₃ =
      TauCeti.ChainComplex.cupCochain k (K.alexanderWhitneyDiagonal u') μ' p m' n h' φ₁
        (TauCeti.ChainComplex.cupCochain k (K.alexanderWhitneyDiagonal u₂₃) μ₂₃ q r m' h₂₃ φ₂
          φ₃) := by
  subst h₁₂ h h₂₃
  ext σ
  -- both sides evaluate `σ` on its faces `[0, …, p]`, `[p, …, p + q]` and `[p + q, …, n]`
  simp only [ιChainComplex_cupCochain_alexanderWhitneyDiagonal, ← Functor.map_comp_apply,
    ← op_comp, TauCeti.SimplexCategory.subinterval_comp_subinterval _ _ _ _ _ _ rfl, Nat.zero_add,
    Nat.add_zero]
  let f₁ : R₁ ⟶ M₁ :=
    K.ιChainComplex (K.map (SimplexCategory.subinterval 0 p (by omega)).op σ) ≫ φ₁
  let f₂ : R₂ ⟶ M₂ :=
    K.ιChainComplex (K.map (SimplexCategory.subinterval p q (by omega)).op σ) ≫ φ₂
  let f₃ : R₃ ⟶ M₃ :=
    K.ιChainComplex (K.map (SimplexCategory.subinterval (p + q) r (by omega)).op σ) ≫ φ₃
  -- Fold the three local face evaluations into `f₁`, `f₂`, and `f₃` to display the coefficient
  -- equation. This `change` unfolds only these `let` bindings; subinterval bounds agree by
  -- proof irrelevance.
  change u ≫ ((u₁₂ ≫ (f₁ ⊗ₘ f₂) ≫ μ₁₂) ⊗ₘ f₃) ≫ μ =
    u' ≫ (f₁ ⊗ₘ (u₂₃ ≫ (f₂ ⊗ₘ f₃) ≫ μ₂₃)) ≫ μ'
  calc _ = u ≫ u₁₂ ▷ R₃ ≫ ((f₁ ⊗ₘ f₂) ⊗ₘ f₃) ≫ μ₁₂ ▷ M₃ ≫ μ := by
        simp only [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id,
          Category.id_comp]
    _ = u' ≫ R₁ ◁ u₂₃ ≫ (f₁ ⊗ₘ (f₂ ⊗ₘ f₃)) ≫ M₁ ◁ μ₂₃ ≫ μ' := by
        rw [hμ, associator_naturality_assoc, reassoc_of% hu]
    _ = _ := by
        simp only [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id,
          Category.id_comp]

/-- **The left unit law for the cup product of simplicial cochains**: the constant `0`-cochain with
value `e` is a left unit, provided that `u` followed by `e` is the left unitor followed by some
`η : 𝟙_ C ⟶ M` which is a left unit for the pairing `μ`.  For coefficients in a ring object `M`
with unit `η`, take `R = S = 𝟙_ C`, `u = (λ_ _).inv` and `e = η`. -/
lemma cupCochain_constCochain_left (K : SSet.{w}) {u : S ⟶ R ⊗ S} {μ : M ⊗ N ⟶ N}
    {e : R ⟶ M} {η : 𝟙_ C ⟶ M} (hu : u ≫ e ▷ S = (λ_ S).inv ≫ η ▷ S)
    (hμ : η ▷ N ≫ μ = (λ_ N).hom) {q : ℕ} (h : 0 + q = q)
    (ψ : (K.chainComplex S).X q ⟶ N) :
    TauCeti.ChainComplex.cupCochain k (K.alexanderWhitneyDiagonal u) μ 0 q q h
      (K.constCochain e) ψ = ψ := by
  ext σ
  simp only [ιChainComplex_cupCochain_alexanderWhitneyDiagonal, ιChainComplex_constCochain,
    TauCeti.SimplexCategory.subinterval_zero_eq_id, op_id, Functor.map_id_apply]
  calc u ≫ (e ⊗ₘ (K.ιChainComplex σ ≫ ψ)) ≫ μ =
        (λ_ S).inv ≫ η ▷ S ≫ M ◁ (K.ιChainComplex σ ≫ ψ) ≫ μ := by
          rw [tensorHom_def_assoc, reassoc_of% hu]
    _ = (λ_ S).inv ≫ 𝟙_ C ◁ (K.ιChainComplex σ ≫ ψ) ≫ (λ_ N).hom := by
          rw [← whisker_exchange_assoc, hμ]
    _ = K.ιChainComplex σ ≫ ψ := by
          rw [leftUnitor_naturality, Iso.inv_hom_id_assoc]

/-- **The right unit law for the cup product of simplicial cochains**: the constant `0`-cochain with
value `e` is a right unit, provided that `u` followed by `e` is the right unitor followed by some
`η : 𝟙_ C ⟶ N` which is a right unit for the pairing `μ`.  For coefficients in a ring object `N`
with unit `η`, take `R = S = 𝟙_ C`, `u = (ρ_ _).inv` (which is `(λ_ _).inv`) and `e = η`. -/
lemma cupCochain_constCochain_right (K : SSet.{w}) {u : R ⟶ R ⊗ S} {μ : M ⊗ N ⟶ M}
    {e : S ⟶ N} {η : 𝟙_ C ⟶ N} (hu : u ≫ R ◁ e = (ρ_ R).inv ≫ R ◁ η)
    (hμ : M ◁ η ≫ μ = (ρ_ M).hom) {p : ℕ} (h : p + 0 = p)
    (φ : (K.chainComplex R).X p ⟶ M) :
    TauCeti.ChainComplex.cupCochain k (K.alexanderWhitneyDiagonal u) μ p 0 p h
      φ (K.constCochain e) = φ := by
  ext σ
  simp only [ιChainComplex_cupCochain_alexanderWhitneyDiagonal, ιChainComplex_constCochain,
    TauCeti.SimplexCategory.subinterval_zero_eq_id, op_id, Functor.map_id_apply]
  calc u ≫ ((K.ιChainComplex σ ≫ φ) ⊗ₘ e) ≫ μ =
        (ρ_ R).inv ≫ R ◁ η ≫ (K.ιChainComplex σ ≫ φ) ▷ N ≫ μ := by
          rw [tensorHom_def'_assoc, reassoc_of% hu]
    _ = (ρ_ R).inv ≫ (K.ιChainComplex σ ≫ φ) ▷ 𝟙_ C ≫ (ρ_ M).hom := by
          rw [whisker_exchange_assoc, hμ]
    _ = K.ιChainComplex σ ≫ φ := by
          rw [rightUnitor_naturality, Iso.inv_hom_id_assoc]

end Laws

end SSet
