/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Monoidal.Cap.ChainMap
public import TauCeti.Algebra.Homology.Monoidal.Summand
public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Relative
public import TauCeti.AlgebraicTopology.Singular.Twisted.Action
public import TauCeti.AlgebraicTopology.Singular.Twisted.AlexanderWhitney.Relative

/-!
# Cap products with local coefficients

Let `L` and `K` be local systems of modules over a commutative ring `R` on a space `X`, and let
`M` be an `R`-module. A twisted cochain of degree `p` with values in `M` is a morphism
`φ : C_p(X; L) ⟶ M`, so it reads a coefficient of `L` at the initial vertex of a simplex. Its cap
product with a chain twisted by `L ⊗ K` is a chain twisted by `M ⊗ K`, the tensor product of the
constant system `M` with `K`: a singular `(p + q)`-simplex `σ` with coefficient `a ⊗ b` goes to its
back `q`-face, with coefficient `φ(a') ⊗ b'`, where `a'` is `a` placed on the front `p`-face of
`σ` and `b'` is `b` transported along the edge of `σ` from vertex `0` to vertex `p`, the initial
vertex of the back face (`TauCeti.LocalCoefficientSystem.ιTwistedChainComplex_capChain`).
This is Hatcher's front-face/back-face formula `σ ⌢ φ = φ(σ|[v₀, …, v_p]) σ|[v_p, …, v_n]` with
the coefficients paired at `v₀` and the result transported to the first vertex of the surviving
back face.

The construction applies the cap product of chains and cochains along a diagonal,
`TauCeti.ChainComplex.capChain`, to the twisted Alexander–Whitney diagonal
`TauCeti.LocalCoefficientSystem.twistedAlexanderWhitneyDiagonal`, with the action
`TauCeti.LocalCoefficientSystem.twistedChainComplexAction` of `M` on the chains twisted by `K`,
which sends `m ⊗ (σ, b)` to `(σ, m ⊗ b)`. So it satisfies the boundary formula
`∂(x ⌢ φ) = (-1)^p (∂x ⌢ φ - x ⌢ δφ)` (`TauCeti.ChainComplex.capChain_comp_d`) and descends to the
cap product of twisted cohomology and twisted homology,

`Hᵖ(X; L, M) ⟶ (Hₙ(X; L ⊗ K) ⟶ H_q(X; M ⊗ K))`,  `p + q = n`,

(`TauCeti.LocalCoefficientSystem.twistedCap`), which is `R`-linear in the cohomology class,
natural in both coefficient systems
(`TauCeti.LocalCoefficientSystem.twistedCap_coefficient_naturality`) and satisfies the projection
formula `f_*(x ⌢ f^*α) = f_*x ⌢ α` for continuous maps
(`TauCeti.LocalCoefficientSystem.twistedCap_space_naturality`). Any pairing of local systems
`M ⊗ K ⟶ K'` or `T ⟶ L ⊗ K` is then applied by a change of coefficients on homology. For instance,
if `o` is a local system with `o ⊗ o` isomorphic to the constant system `R`, such as the
orientation system of a real vector bundle, capping with a class with coefficients in `o` sends
untwisted homology to homology twisted by `o`.

For a pair `(X, A)`, a relative cochain vanishes on the front faces of the simplices of `A`, so the
cap product descends to relative chains: the twisted diagonal read in relative chains in its first
factor gives the relative diagonal `C(X, A; L ⊗ K) ⟶ C(X, A; L) ⊗ C(X; K)`
(`TopPair.twistedAlexanderWhitneyDiagonal`), and with it the relative cap product

`Hᵖ(X, A; L, M) ⟶ (Hₙ(X, A; L ⊗ K) ⟶ H_q(X; M ⊗ K))`

(`TopPair.twistedCap`), which agrees with the absolute one on the image of relative cohomology
(`TopPair.twistedCap_twistedCohomologyπ`) and satisfies the projection formula for maps of pairs
(`TopPair.twistedCap_space_naturality`), since the relative diagonal is natural in maps of pairs
(`TopPair.twistedAlexanderWhitneyDiagonal_space_naturality`).

Followed by a push-forward, it gives `TopPair.twistedPushforwardCap`: for a map `p₀ : X ⟶ Y`,
local systems `L`, `K` and `N` on `Y` with a morphism `ε : K ⟶ L ⊗ N`, and a class
`u ∈ Hⁿ(X, A; p₀^*L, R)`, the morphism `Hₘ(X, A; p₀^*K) ⟶ Hₚ(Y; N)`, `x ↦ p₀_*(ε_* x ⌢ u)`,
`R`-linear in `u`. The morphism `ε` reads a chain twisted by `p₀^*K` as a chain twisted by
`p₀^*L ⊗ p₀^*N`, and the cap product with `u` consumes the first factor, the constant system `R`
being the unit of the tensor product (`TauCeti.LocalCoefficientSystem.constantTensorIso`). For a
copairing `R ⟶ L ⊗ L` tensored with a local system `J` on `Y`, this is a morphism
`Hₘ(X, A; p₀^*J) ⟶ Hₚ(Y; L ⊗ J)`. It is natural in maps of pairs over `Y`
(`TopPair.twistedPushforwardCap_naturality`) and in morphisms of the coefficient systems compatible
with `ε` (`TopPair.twistedPushforwardCap_coefficient_naturality`). Along a composite `g ∘ p₁` it is
the push-forward cap product along `p₁`, with the coefficient systems pulled back along `g`,
followed by the push-forward along `g` (`TopPair.twistedPushforwardCap_comp`). Together, for a map
of pairs `φ` and a map of bases `g` with `p₀ ∘ φ = g ∘ p₁'`, these compute `p₀_*(φ_* x ⌢ u)` as
`g_*(p₁'_*(x ⌢ φ^*u))` (`TopPair.twistedPushforwardCap_naturality_of_comp_eq`).

The twisted push-forward cap product is the form of the homology Thom map `x ↦ π_*(x ⌢ u)` of a
possibly non-orientable vector bundle `E` with Thom pair `(E, E₀)`, when the Thom class `u` is a
relative class with coefficients in the orientation system of `E`
(`TauCeti.twistedHomologyThomMap`). For the Thom pairs of a pull-back bundle `f^*E ⟶ E` over `f`,
such as the pull-back of a bundle to its orientation double cover,
`TopPair.twistedPushforwardCap_naturality_of_comp_eq` reads this Thom map of `E` on chains pushed
forward from `f^*E` over the base of `f^*E`.

At the chain level, a relative cocycle `φ` of degree `n` twisted by `p₀^*L` gives a chain map
`x ↦ (-1)^(n p) p₀_*(ε_* x ⌢ φ)` from the relative chains of `(X, A)` twisted by `p₀^*K` to the
chains of `Y` twisted by `N`, placed `n` degrees higher (`TopPair.twistedPushforwardCapChainMap`,
an instance of `TauCeti.ChainComplex.capChainMap`). On homology it is
`TopPair.twistedPushforwardCap` of the class of `φ`, up to sign
(`TopPair.homologyMap_twistedPushforwardCapChainMap_comp_extendHomologyIso_hom`), so it is a
quasi-isomorphism when that map is an isomorphism in every degree and the relative homology
vanishes below `n` (`TopPair.quasiIso_twistedPushforwardCapChainMap`). It is natural in maps of
pairs over `Y`, the chain-level projection formula `p₀_*(ε_* f_*x ⌢ φ) = (p₀ ∘ f)_*(ε_* x ⌢ f^*φ)`
(`TopPair.twistedPushforwardCapChainMap_naturality`), and in the coefficient systems
(`TopPair.twistedPushforwardCapChainMap_coefficient_naturality`). This is the form in which a
twisted cap product is compared with other chain maps before passing to homology. The construction
follows the untwisted `TopPair.pushforwardCapChainMap` and `TopPair.pushforwardCap_eq_cap` in
`TauCeti/AlgebraicTopology/Cohomology/Cap/Pushforward.lean`.

## Main definitions and results

* `TauCeti.LocalCoefficientSystem.ιTwistedChainComplex_capChain`: the cap product of a simplex and
  a twisted cochain.
* `TauCeti.LocalCoefficientSystem.twistedCap`: the cap product on twisted (co)homology, with
  `TauCeti.LocalCoefficientSystem.twistedCap_homologyπ` computing it on classes of cycles and
  cocycles, `TauCeti.LocalCoefficientSystem.twistedCap_coefficient_naturality` its naturality in the
  coefficient systems and `TauCeti.LocalCoefficientSystem.twistedCap_space_naturality` the
  projection formula.
* `TopPair.twistedCap`: the relative cap product, with `TopPair.twistedCap_homologyπ`,
  `TopPair.twistedCap_twistedCohomologyπ`, `TopPair.twistedCap_coefficient_naturality` and the
  projection formula `TopPair.twistedCap_space_naturality`.
* `TopPair.twistedPushforwardCap`: a change of coefficients `K ⟶ L ⊗ N`, the relative cap
  product with a class twisted by the pull-back of `L` and a push-forward, with its naturality in
  maps of pairs `TopPair.twistedPushforwardCap_naturality` and in the coefficient systems
  `TopPair.twistedPushforwardCap_coefficient_naturality`, its comparison along equal maps
  `TopPair.twistedPushforwardCap_congr`, its form along a composite map
  `TopPair.twistedPushforwardCap_comp`, and its naturality along a map of pairs over a map of bases
  `TopPair.twistedPushforwardCap_naturality_of_comp_eq`.
* `TopPair.twistedPushforwardCapChainMap`: `x ↦ p₀_*(ε_* x ⌢ φ)` for a relative twisted cocycle
  `φ`, as a chain map to the shifted twisted chains of `Y`, with
  `TopPair.homologyMap_twistedPushforwardCapChainMap_comp_extendHomologyIso_hom` identifying it on
  homology, `TopPair.quasiIso_twistedPushforwardCapChainMap`, and its naturality in maps of pairs
  `TopPair.twistedPushforwardCapChainMap_naturality` and in the coefficient systems
  `TopPair.twistedPushforwardCapChainMap_coefficient_naturality`.

## References

* A. Hatcher, *Algebraic Topology*, Sections 3.3 and 3.H.
* A. Dold, *Lectures on Algebraic Topology*, Chapters VII–VIII.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicTopology HomologicalComplex
open scoped Simplicial

universe v w

namespace TauCeti.LocalCoefficientSystem

variable {R : Type (max v w)} [CommRing R] {X : TopCat.{v}}

section Cap

variable (L K : LocalCoefficientSystem.{max v w, v, max v w} R X) (M : ModuleCat.{max v w} R)

/-- **The cap product of a simplex and a twisted cochain**: a cochain `φ` of degree `p` caps the
singular `(p + q)`-simplex `σ`, with a coefficient of `L ⊗ K` at its initial vertex, to the back
`q`-face of `σ`. The coefficient of `L` is evaluated by `φ` on the front `p`-face, which has the
same initial vertex, and the coefficient of `K` is transported along the edge from vertex `0` to
vertex `p`, the initial vertex of the back face. -/
lemma ιTwistedChainComplex_capChain (p q n : ℕ) (h : p + q = n)
    (φ : L.twistedChainComplex.X p ⟶ M) (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    ιTwistedChainComplex (L ⊗ K) n σ ≫
        TauCeti.ChainComplex.capChain R (twistedAlexanderWhitneyDiagonal L K)
          (twistedChainComplexAction M K) p q n h φ =
      ((L.map (vertexTransport (SimplexCategory.subinterval 0 p (by omega)).op σ) ≫
          ιTwistedChainComplex L p
            ((TopCat.toSSet.obj X).map (SimplexCategory.subinterval 0 p (by omega)).op σ) ≫ φ) ⊗ₘ
        K.map (vertexTransport (SimplexCategory.subinterval p q (by omega)).op σ)) ≫
        ιTwistedChainComplex ((constantFunctor X).obj M ⊗ K) q
          ((TopCat.toSSet.obj X).map (SimplexCategory.subinterval p q (by omega)).op σ) := by
  -- The cochain kills every bidegree except `(p, q)`.
  rw [TauCeti.ChainComplex.capChain_apply,
    ιTwistedChainComplex_twistedAlexanderWhitneyDiagonal_f_comp_of_ne_left L K p q n h σ _
      (fun _ _ hij hi ↦ TauCeti.ChainComplex.ιTensorObj_tensorCochain_of_ne_left _ _ _ hij hi),
    TauCeti.ChainComplex.ιTensorObj_tensorCochain, tensorHom_comp_tensorHom_assoc, Category.assoc,
    Category.comp_id, ← tensorHom_comp_whiskerLeft_assoc,
    -- `M` acts on the summand of the back face.
    whiskerLeft_ιTwistedChainComplex_twistedChainComplexAction_f]

/-- **The cap product of twisted cohomology and twisted homology**,
`Hᵖ(X; L, M) ⟶ (Hₙ(X; L ⊗ K) ⟶ H_q(X; M ⊗ K))` for `p + q = n`: the cap product along the twisted
Alexander–Whitney diagonal and the action of `M` on the chains twisted by `K`. It is `R`-linear in
the cohomology class. -/
def twistedCap (p q n : ℕ) (h : p + q = n) :
    L.twistedCohomology R M p →ₗ[R]
      ((L ⊗ K).twistedHomology n ⟶ ((constantFunctor X).obj M ⊗ K).twistedHomology q) :=
  TauCeti.ChainComplex.cap R (twistedAlexanderWhitneyDiagonal L K) (twistedChainComplexAction M K)
    p q n h

/-- The cap product of the classes of a twisted cycle and a twisted cocycle is the class of their
cap product. -/
@[reassoc (attr := simp)]
lemma twistedCap_homologyπ (p q n : ℕ) (h : p + q = n)
    (φ : (L.twistedCochainComplex R M).cycles p) :
    (L ⊗ K).twistedChainComplex.homologyπ n ≫
        twistedCap L K M p q n h ((L.twistedCochainComplex R M).homologyπ p φ) =
      TauCeti.ChainComplex.capCycles R (twistedAlexanderWhitneyDiagonal L K)
          (twistedChainComplexAction M K) p q n h φ ≫
        ((constantFunctor X).obj M ⊗ K).twistedChainComplex.homologyπ q :=
  TauCeti.ChainComplex.cap_homologyπ _ _ _ _ _ _ _

variable {L K M} {L' K' : LocalCoefficientSystem.{max v w, v, max v w} R X}

/-- **Naturality of the cap product in the coefficient systems**: for morphisms `η : L ⟶ L'` and
`θ : K ⟶ K'`, capping with the pulled-back class `η^* α` and changing coefficients along `θ` is
changing coefficients along `η ⊗ θ` and capping with `α`. -/
lemma twistedCap_coefficient_naturality (η : L ⟶ L') (θ : K ⟶ K') (p q n : ℕ) (h : p + q = n)
    (α : L'.twistedCohomology R M p) :
    twistedCap L K M p q n h (twistedCohomologyCoefficientMap R M η p α) ≫
        twistedHomologyCoefficientMap ((constantFunctor X).obj M ◁ θ) q =
      twistedHomologyCoefficientMap (η ⊗ₘ θ) n ≫ twistedCap L' K' M p q n h α :=
  TauCeti.ChainComplex.cap_naturality _ _ _ _ _ _ _ _
    (twistedAlexanderWhitneyDiagonal_naturality η θ) (twistedChainComplexAction_naturality θ)
    p q n h α

section Space

variable {Y : TopCat.{v}} (f : X ⟶ Y) (L K : LocalCoefficientSystem.{max v w, v, max v w} R Y)
  (M : ModuleCat.{max v w} R)

/-- **The projection formula for the twisted cap product**: for `f : X ⟶ Y`, a class `α` of
`Hᵖ(Y; L, M)` and a class `x` of `Hₙ(X; f^*L ⊗ f^*K)`, `f_*(x ⌢ f^*α) = f_*x ⌢ α`, where the
pushforwards are taken after the canonical identifications `f^*L ⊗ f^*K ≅ f^*(L ⊗ K)` and
`M ⊗ f^*K ≅ f^*(M ⊗ K)`. -/
lemma twistedCap_space_naturality (p q n : ℕ) (h : p + q = n) (α : L.twistedCohomology R M p) :
    twistedCap ((pullback f.hom).obj L) ((pullback f.hom).obj K) M p q n h
        (twistedCohomologyMap R M f L p α) ≫
        twistedHomologyCoefficientMap (pullbackConstantTensorIso f.hom M K).hom q ≫
          twistedHomologyMap f ((constantFunctor Y).obj M ⊗ K) q =
      twistedHomologyCoefficientMap (pullbackTensorIso f.hom L K).inv n ≫
        twistedHomologyMap f (L ⊗ K) n ≫ twistedCap L K M p q n h α := by
  have hD : (twistedChainComplexCoefficientMap (pullbackTensorIso f.hom L K).inv ≫
      twistedChainComplexMap f (L ⊗ K)) ≫ twistedAlexanderWhitneyDiagonal L K =
        twistedAlexanderWhitneyDiagonal ((pullback f.hom).obj L) ((pullback f.hom).obj K) ≫
          (twistedChainComplexMap f L ⊗ₘ twistedChainComplexMap f K) := by
    rw [Category.assoc, twistedAlexanderWhitneyDiagonal_space_naturality,
      ← twistedChainComplexCoefficientMap_comp_assoc, Iso.inv_hom_id,
      twistedChainComplexCoefficientMap_id, Category.id_comp]
  have hcap := TauCeti.ChainComplex.cap_naturality (k := R) (twistedAlexanderWhitneyDiagonal L K)
    (twistedChainComplexAction M K)
    (twistedAlexanderWhitneyDiagonal ((pullback f.hom).obj L) ((pullback f.hom).obj K))
    (twistedChainComplexAction M ((pullback f.hom).obj K))
    (twistedChainComplexCoefficientMap (pullbackTensorIso f.hom L K).inv ≫
      twistedChainComplexMap f (L ⊗ K))
    (twistedChainComplexMap f L) (twistedChainComplexMap f K)
    (twistedChainComplexCoefficientMap (pullbackConstantTensorIso f.hom M K).hom ≫
      twistedChainComplexMap f ((constantFunctor Y).obj M ⊗ K)) hD
    (twistedChainComplexAction_space_naturality f M K) p q n h α
  rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp,
    Category.assoc] at hcap
  exact hcap

end Space

end Cap

end TauCeti.LocalCoefficientSystem

namespace TopPair

open TauCeti TauCeti.LocalCoefficientSystem

variable {R : Type (max v w)} [CommRing R] (P : TopPair.{v})
  (L K : LocalCoefficientSystem.{max v w, v, max v w} R P.fst) (M : ModuleCat.{max v w} R)

/-- **The relative cap product with local coefficients**,
`Hᵖ(X, A; L, M) ⟶ (Hₙ(X, A; L ⊗ K) ⟶ H_q(X; M ⊗ K))` for `p + q = n`: a relative cochain vanishes
on the front faces of the simplices of `A`, so capping with it descends to relative chains. It is
`R`-linear in the cohomology class. -/
def twistedCap (p q n : ℕ) (h : p + q = n) :
    P.twistedCohomology L R M p →ₗ[R]
      (P.twistedHomology (L ⊗ K) n ⟶ ((constantFunctor P.fst).obj M ⊗ K).twistedHomology q) :=
  TauCeti.ChainComplex.cap R (P.twistedAlexanderWhitneyDiagonal L K)
    (twistedChainComplexAction M K) p q n h

/-- The relative cap product of the classes of a relative twisted cycle and a relative twisted
cocycle is the class of their cap product. -/
@[reassoc (attr := simp)]
lemma twistedCap_homologyπ (p q n : ℕ) (h : p + q = n)
    (φ : (P.twistedCochainComplex L R M).cycles p) :
    (P.twistedChainComplex (L ⊗ K)).homologyπ n ≫
        P.twistedCap L K M p q n h ((P.twistedCochainComplex L R M).homologyπ p φ) =
      TauCeti.ChainComplex.capCycles R (P.twistedAlexanderWhitneyDiagonal L K)
          (twistedChainComplexAction M K) p q n h φ ≫
        ((constantFunctor P.fst).obj M ⊗ K).twistedChainComplex.homologyπ q :=
  TauCeti.ChainComplex.cap_homologyπ _ _ _ _ _ _ _

/-- **The relative and absolute cap products agree**: capping with the image in `Hᵖ(X; L, M)` of a
relative class `α` is passing to relative homology and capping with `α`. -/
lemma twistedCap_twistedCohomologyπ (p q n : ℕ) (h : p + q = n)
    (α : P.twistedCohomology L R M p) :
    LocalCoefficientSystem.twistedCap L K M p q n h (P.twistedCohomologyπ L R M p α) =
      P.twistedHomologyπ (L ⊗ K) n ≫ P.twistedCap L K M p q n h α := by
  have hcap := TauCeti.ChainComplex.cap_naturality (k := R) (P.twistedAlexanderWhitneyDiagonal L K)
    (twistedChainComplexAction M K) (L.twistedAlexanderWhitneyDiagonal K)
    (twistedChainComplexAction M K) (P.twistedChainComplexπ (L ⊗ K)) (P.twistedChainComplexπ L)
    (𝟙 _) (𝟙 _) (P.twistedChainComplexπ_twistedAlexanderWhitneyDiagonal L K) (by simp) p q n h α
  rwa [HomologicalComplex.homologyMap_id, Category.comp_id] at hcap

variable {P L K M} {L' K' : LocalCoefficientSystem.{max v w, v, max v w} R P.fst}

/-- **Naturality of the relative cap product in the coefficient systems**: for morphisms
`η : L ⟶ L'` and `θ : K ⟶ K'`, capping with the pulled-back relative class `η^* α` and changing
coefficients along `θ` is changing relative coefficients along `η ⊗ θ` and capping with `α`. -/
lemma twistedCap_coefficient_naturality (η : L ⟶ L') (θ : K ⟶ K') (p q n : ℕ) (h : p + q = n)
    (α : P.twistedCohomology L' R M p) :
    P.twistedCap L K M p q n h (P.twistedCohomologyCoefficientMap R M η p α) ≫
        LocalCoefficientSystem.twistedHomologyCoefficientMap ((constantFunctor P.fst).obj M ◁ θ) q =
      P.twistedHomologyCoefficientMap (η ⊗ₘ θ) n ≫ P.twistedCap L' K' M p q n h α :=
  TauCeti.ChainComplex.cap_naturality _ _ _ _ _ _ _ _
    (TopPair.twistedAlexanderWhitneyDiagonal_naturality η θ)
    (twistedChainComplexAction_naturality θ) p q n h α

/-- Capping with a relative class read through an isomorphism `eL : L ≅ L'`, on chains with
coefficients in `L ⊗ K`, is changing coefficients along `eL` and `eK : K ≅ K'`, capping with the
class and changing coefficients back along `eK`. -/
private lemma twistedCap_coefficientIso (eL : L ≅ L') (eK : K ≅ K') (p q n : ℕ) (h : p + q = n)
    (α : P.twistedCohomology L' R M p) :
    P.twistedCap L K M p q n h (P.twistedCohomologyCoefficientMap R M eL.hom p α) =
      P.twistedHomologyCoefficientMap (eL.hom ⊗ₘ eK.hom) n ≫ P.twistedCap L' K' M p q n h α ≫
        LocalCoefficientSystem.twistedHomologyCoefficientMap
          ((constantFunctor P.fst).obj M ◁ eK.inv) q := by
  rw [← reassoc_of% P.twistedCap_coefficient_naturality,
    ← LocalCoefficientSystem.twistedHomologyCoefficientMap_comp,
    ← MonoidalCategory.whiskerLeft_comp, eK.hom_inv_id, MonoidalCategory.whiskerLeft_id,
    LocalCoefficientSystem.twistedHomologyCoefficientMap_id, Category.comp_id]

section Space

variable {Q : TopPair.{v}} (f : P ⟶ Q)
  (L K : LocalCoefficientSystem.{max v w, v, max v w} R Q.fst) (M : ModuleCat.{max v w} R)

/-- **The projection formula for the relative twisted cap product**: for a map of pairs
`f : (X, A) ⟶ (Y, B)`, a class `α` of `Hᵖ(Y, B; L, M)` and a class `x` of
`Hₙ(X, A; f^*L ⊗ f^*K)`, `f_*(x ⌢ f^*α) = f_*x ⌢ α`, where the pushforwards are taken after the
canonical identifications `f^*L ⊗ f^*K ≅ f^*(L ⊗ K)` and `M ⊗ f^*K ≅ f^*(M ⊗ K)`. -/
lemma twistedCap_space_naturality (p q n : ℕ) (h : p + q = n)
    (α : Q.twistedCohomology L R M p) :
    P.twistedCap ((LocalCoefficientSystem.pullback (Hom.fst f).hom).obj L)
        ((LocalCoefficientSystem.pullback (Hom.fst f).hom).obj K) M p q n h
        (twistedCohomologyMap R M f L p α) ≫
        LocalCoefficientSystem.twistedHomologyCoefficientMap
          (pullbackConstantTensorIso (Hom.fst f).hom M K).hom q ≫
          LocalCoefficientSystem.twistedHomologyMap (Hom.fst f)
            ((constantFunctor Q.fst).obj M ⊗ K) q =
      P.twistedHomologyCoefficientMap (pullbackTensorIso (Hom.fst f).hom L K).inv n ≫
        twistedHomologyMap f (L ⊗ K) n ≫ Q.twistedCap L K M p q n h α := by
  have hD : (P.twistedChainComplexCoefficientMap (pullbackTensorIso (Hom.fst f).hom L K).inv ≫
      twistedChainComplexMap f (L ⊗ K)) ≫ Q.twistedAlexanderWhitneyDiagonal L K =
        P.twistedAlexanderWhitneyDiagonal
            ((LocalCoefficientSystem.pullback (Hom.fst f).hom).obj L)
            ((LocalCoefficientSystem.pullback (Hom.fst f).hom).obj K) ≫
          (twistedChainComplexMap f L ⊗ₘ
            LocalCoefficientSystem.twistedChainComplexMap (Hom.fst f) K) := by
    rw [Category.assoc, twistedAlexanderWhitneyDiagonal_space_naturality,
      ← P.twistedChainComplexCoefficientMap_comp_assoc, Iso.inv_hom_id,
      P.twistedChainComplexCoefficientMap_id, Category.id_comp]
  have hcap := TauCeti.ChainComplex.cap_naturality (k := R) (Q.twistedAlexanderWhitneyDiagonal L K)
    (twistedChainComplexAction M K)
    (P.twistedAlexanderWhitneyDiagonal ((LocalCoefficientSystem.pullback (Hom.fst f).hom).obj L)
      ((LocalCoefficientSystem.pullback (Hom.fst f).hom).obj K))
    (twistedChainComplexAction M ((LocalCoefficientSystem.pullback (Hom.fst f).hom).obj K))
    (P.twistedChainComplexCoefficientMap (pullbackTensorIso (Hom.fst f).hom L K).inv ≫
      twistedChainComplexMap f (L ⊗ K))
    (twistedChainComplexMap f L) (LocalCoefficientSystem.twistedChainComplexMap (Hom.fst f) K)
    (LocalCoefficientSystem.twistedChainComplexCoefficientMap
        (pullbackConstantTensorIso (Hom.fst f).hom M K).hom ≫
      LocalCoefficientSystem.twistedChainComplexMap (Hom.fst f)
        ((constantFunctor Q.fst).obj M ⊗ K)) hD
    (twistedChainComplexAction_space_naturality (Hom.fst f) M K) p q n h α
  rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp,
    Category.assoc] at hcap
  exact hcap

end Space

section PushforwardCap

variable {Y : TopCat.{v}} (p₀ : P.fst ⟶ Y) (L : LocalCoefficientSystem.{max v w, v, max v w} R Y)
  {K N : LocalCoefficientSystem.{max v w, v, max v w} R Y} (ε : K ⟶ L ⊗ N)

/-- **The relative cap product followed by push-forward, with local coefficients**: for a pair
`P = (X, A)`, a map `p₀ : X ⟶ Y`, local systems `L`, `K` and `N` on `Y` with a morphism
`ε : K ⟶ L ⊗ N`, and a relative class `u ∈ Hⁿ(X, A; p₀^*L, R)`, the morphism
`Hₘ(X, A; p₀^*K) ⟶ Hₚ(Y; N)`, `x ↦ p₀_*(ε_* x ⌢ u)` (`n + p = m`), `R`-linear in `u`. The morphism
`ε` reads a chain twisted by `p₀^*K` as a chain twisted by `p₀^*L ⊗ p₀^*N`; capping with `u`
consumes the first factor. For a copairing `R ⟶ L ⊗ L` tensored with a local system `J` on `Y`,
this is a morphism `Hₘ(X, A; p₀^*J) ⟶ Hₚ(Y; L ⊗ J)`. For the Thom pair `(E, E₀)` of a vector
bundle, its projection and the orientation local system `o(E)`, whose tensor square is constant,
this is the homology Thom map with coefficients twisted by `o(E)`
(`TauCeti.twistedHomologyThomMap`). -/
def twistedPushforwardCap (n p m : ℕ) (h : n + p = m) :
    P.twistedCohomology ((LocalCoefficientSystem.pullback p₀.hom).obj L) R (ModuleCat.of R R) n
      →ₗ[R] (P.twistedHomology ((LocalCoefficientSystem.pullback p₀.hom).obj K) m ⟶
        N.twistedHomology p) :=
  Linear.rightComp R _
      (LocalCoefficientSystem.twistedHomologyCoefficientMap
          (constantTensorIso ((LocalCoefficientSystem.pullback p₀.hom).obj N)).hom p ≫
        LocalCoefficientSystem.twistedHomologyMap p₀ N p) ∘ₗ
    Linear.leftComp R _ (P.twistedHomologyCoefficientMap
      ((LocalCoefficientSystem.pullback p₀.hom).map ε ≫ (pullbackTensorIso p₀.hom L N).hom) m) ∘ₗ
    P.twistedCap ((LocalCoefficientSystem.pullback p₀.hom).obj L)
      ((LocalCoefficientSystem.pullback p₀.hom).obj N) (ModuleCat.of R R) n p m h

/-- `TopPair.twistedPushforwardCap` is the change of coefficients along `ε`, the relative cap
product with `u`, the identification `R ⊗ p₀^*N ≅ p₀^*N` and the push-forward along `p₀`. -/
lemma twistedPushforwardCap_apply {n p m : ℕ} (h : n + p = m)
    (u : P.twistedCohomology ((LocalCoefficientSystem.pullback p₀.hom).obj L) R
      (ModuleCat.of R R) n) :
    P.twistedPushforwardCap p₀ L ε n p m h u =
      P.twistedHomologyCoefficientMap
          ((LocalCoefficientSystem.pullback p₀.hom).map ε ≫ (pullbackTensorIso p₀.hom L N).hom) m ≫
        P.twistedCap ((LocalCoefficientSystem.pullback p₀.hom).obj L)
          ((LocalCoefficientSystem.pullback p₀.hom).obj N) (ModuleCat.of R R) n p m h u ≫
          LocalCoefficientSystem.twistedHomologyCoefficientMap
            (constantTensorIso ((LocalCoefficientSystem.pullback p₀.hom).obj N)).hom p ≫
            LocalCoefficientSystem.twistedHomologyMap p₀ N p :=
  (rfl)

variable {p₀ L ε} in
/-- **The twisted push-forward cap product along equal maps**: if `p₀ = p₀'`, capping with `u`
and pushing forward along `p₀` is capping with `u`, read with coefficients pulled back along `p₀'`,
and pushing forward along `p₀'`, after identifying `p₀^*K` with `p₀'^*K`. -/
lemma twistedPushforwardCap_congr {p₀' : P.fst ⟶ Y} (hp : p₀ = p₀') {n p m : ℕ} (h : n + p = m)
    (u : P.twistedCohomology ((LocalCoefficientSystem.pullback p₀.hom).obj L) R
      (ModuleCat.of R R) n) :
    P.twistedPushforwardCap p₀ L ε n p m h u =
      P.twistedHomologyCoefficientMap (eqToHom (congrArg (fun q : P.fst ⟶ Y ↦
          (LocalCoefficientSystem.pullback q.hom).obj K) hp)) m ≫
        P.twistedPushforwardCap p₀' L ε n p m h
          (P.twistedCohomologyCoefficientMap R (ModuleCat.of R R) (eqToHom (congrArg
            (fun q : P.fst ⟶ Y ↦ (LocalCoefficientSystem.pullback q.hom).obj L) hp.symm)) n u) := by
  subst hp
  simp

variable {P' : TopPair.{v}} (φ : P' ⟶ P)

/-- Pulling `ε` back along `φ` and then along `p₀`, or along their composite, gives the same change
of coefficients on `X'`. -/
private lemma twistedHomologyCoefficientMap_pullback_comp (m : ℕ) :
    P'.twistedHomologyCoefficientMap ((pullbackCompIso (Hom.fst φ).hom p₀.hom).inv.app K) m ≫
      P'.twistedHomologyCoefficientMap
        ((LocalCoefficientSystem.pullback (Hom.fst φ ≫ p₀).hom).map ε ≫
          (pullbackTensorIso (Hom.fst φ ≫ p₀).hom L N).hom) m ≫
      P'.twistedHomologyCoefficientMap
        ((pullbackCompIso (Hom.fst φ).hom p₀.hom).hom.app L ⊗ₘ
          (pullbackCompIso (Hom.fst φ).hom p₀.hom).hom.app N) m =
      P'.twistedHomologyCoefficientMap
        ((LocalCoefficientSystem.pullback (Hom.fst φ).hom).map
          ((LocalCoefficientSystem.pullback p₀.hom).map ε ≫
            (pullbackTensorIso p₀.hom L N).hom)) m ≫
        P'.twistedHomologyCoefficientMap
          (pullbackTensorIso (Hom.fst φ).hom ((LocalCoefficientSystem.pullback p₀.hom).obj L)
            ((LocalCoefficientSystem.pullback p₀.hom).obj N)).hom m := by
  simp only [← P'.twistedHomologyCoefficientMap_comp, Category.assoc, TopCat.hom_comp]
  rw [← pullbackCompIso_hom_app_pullback_map_comp_pullbackTensorIso_hom, Iso.inv_hom_id_app_assoc]

/-- The identification `R ⊗ p₀^*N ≅ p₀^*N` is compatible with pulling back along `φ`. -/
private lemma twistedHomologyCoefficientMap_constantTensorIso_pullback (p : ℕ) :
    LocalCoefficientSystem.twistedHomologyCoefficientMap
        ((constantFunctor P'.fst).obj (ModuleCat.of R R) ◁
          (pullbackCompIso (Hom.fst φ).hom p₀.hom).inv.app N) p ≫
      LocalCoefficientSystem.twistedHomologyCoefficientMap
        (constantTensorIso ((LocalCoefficientSystem.pullback (Hom.fst φ ≫ p₀).hom).obj N)).hom p ≫
      LocalCoefficientSystem.twistedHomologyCoefficientMap
        ((pullbackCompIso (Hom.fst φ).hom p₀.hom).hom.app N) p =
      LocalCoefficientSystem.twistedHomologyCoefficientMap
        (pullbackConstantTensorIso (Hom.fst φ).hom (ModuleCat.of R R)
          ((LocalCoefficientSystem.pullback p₀.hom).obj N)).hom p ≫
      LocalCoefficientSystem.twistedHomologyCoefficientMap
        ((LocalCoefficientSystem.pullback (Hom.fst φ).hom).map
          (constantTensorIso ((LocalCoefficientSystem.pullback p₀.hom).obj N)).hom) p := by
  simp only [← LocalCoefficientSystem.twistedHomologyCoefficientMap_comp, TopCat.hom_comp]
  congr 1
  -- Move the identification `R ⊗ K ≅ K` past `(p₀ ∘ φ)^*N ≅ φ^* p₀^*N`, then pull it back.
  rw [constantTensorIso_hom_naturality_assoc, Iso.inv_hom_id_app, Category.comp_id,
    pullbackConstantTensorIso_hom_map_constantTensorIso_hom]
  -- Both sides are the identification for `(pullback p₀ ⋙ pullback φ).obj N`, which is
  -- `(pullback φ).obj ((pullback p₀).obj N)` by `Functor.comp_obj`.
  rfl

/-- **Naturality of the twisted push-forward cap product in maps of pairs**: for a map of pairs
`φ : (X', A') ⟶ (X, A)` and `u ∈ Hⁿ(X, A; p₀^*L, R)`, pushing a class forward along `φ` and then
capping with `u` and pushing forward along `p₀` is capping with `φ^*u` and pushing forward along
`p₀ ∘ φ`, after identifying `φ^*p₀^*K` with `(p₀ ∘ φ)^*K` and `φ^*p₀^*L` with `(p₀ ∘ φ)^*L`. -/
lemma twistedPushforwardCap_naturality {n p m : ℕ} (h : n + p = m)
    (u : P.twistedCohomology ((LocalCoefficientSystem.pullback p₀.hom).obj L) R
      (ModuleCat.of R R) n) :
    P'.twistedHomologyCoefficientMap ((pullbackCompIso (Hom.fst φ).hom p₀.hom).inv.app K) m ≫
      P'.twistedPushforwardCap (Hom.fst φ ≫ p₀) L ε n p m h
        (P'.twistedCohomologyCoefficientMap R (ModuleCat.of R R)
          ((pullbackCompIso (Hom.fst φ).hom p₀.hom).hom.app L) n
          (twistedCohomologyMap R (ModuleCat.of R R) φ _ n u)) =
      twistedHomologyMap φ ((LocalCoefficientSystem.pullback p₀.hom).obj K) m ≫
        P.twistedPushforwardCap p₀ L ε n p m h u := by
  rw [twistedPushforwardCap_apply, twistedPushforwardCap_apply]
  -- The cap product with `φ^*u`, read through `φ^*p₀^*L ≅ (p₀ ∘ φ)^*L` and its analogue for `N`.
  have h₁ := P'.twistedCap_coefficientIso
    (L := (LocalCoefficientSystem.pullback (Hom.fst φ ≫ p₀).hom).obj L)
    (K := (LocalCoefficientSystem.pullback (Hom.fst φ ≫ p₀).hom).obj N)
    ((pullbackCompIso (Hom.fst φ).hom p₀.hom).app L)
    ((pullbackCompIso (Hom.fst φ).hom p₀.hom).app N) n p m h
    (twistedCohomologyMap R (ModuleCat.of R R) φ _ n u)
  simp only [Iso.app_hom, Iso.app_inv] at h₁
  -- The projection formula for `φ`, with the pull-back of `p₀^*L ⊗ p₀^*N` unfolded.
  have h₂ := congrArg (P'.twistedHomologyCoefficientMap (pullbackTensorIso (Hom.fst φ).hom
    ((LocalCoefficientSystem.pullback p₀.hom).obj L)
    ((LocalCoefficientSystem.pullback p₀.hom).obj N)).hom m ≫ ·)
    (twistedCap_space_naturality φ ((LocalCoefficientSystem.pullback p₀.hom).obj L)
      ((LocalCoefficientSystem.pullback p₀.hom).obj N) (ModuleCat.of R R) n p m h u)
  simp only [twistedHomologyCoefficientMap_hom_inv_id_assoc] at h₂
  rw [reassoc_of% TopPair.twistedHomologyMap_naturality φ
      (L := (LocalCoefficientSystem.pullback p₀.hom).obj K), ← reassoc_of% h₂,
    reassoc_of% LocalCoefficientSystem.twistedHomologyMap_naturality (Hom.fst φ)
      (constantTensorIso ((LocalCoefficientSystem.pullback p₀.hom).obj N)).hom p,
    LocalCoefficientSystem.twistedHomologyMap_comp (Hom.fst φ) p₀ N p, h₁]
  simp only [Category.assoc]
  rw [reassoc_of% twistedHomologyCoefficientMap_pullback_comp,
    reassoc_of% twistedHomologyCoefficientMap_constantTensorIso_pullback]
  -- The two sides differ only by `(pullback p₀ ⋙ pullback φ).obj L` and its analogue for `N`, which
  -- are `(pullback φ).obj ((pullback p₀).obj L)` and its analogue by `Functor.comp_obj`.
  rfl

variable {Y' : TopCat.{v}} (p₁ : P.fst ⟶ Y') (g : Y' ⟶ Y)

/-- **The twisted push-forward cap product along a composite map**: for maps `p₁ : X ⟶ Y'` and
`g : Y' ⟶ Y`, capping with `u` and pushing forward along `g ∘ p₁` is capping with `u`, read with
coefficients pulled back to `Y'` first, pushing forward along `p₁` with the coefficient systems
`g^*L`, `g^*K` and `g^*N` and the pulled-back morphism `g^*ε`, and then pushing forward along `g`.
The coefficient systems on `X` are identified through `(g ∘ p₁)^* ≅ p₁^* g^*`. -/
lemma twistedPushforwardCap_comp {n p m : ℕ} (h : n + p = m)
    (u : P.twistedCohomology ((LocalCoefficientSystem.pullback (p₁ ≫ g).hom).obj L) R
      (ModuleCat.of R R) n) :
    P.twistedPushforwardCap (p₁ ≫ g) L ε n p m h u =
      P.twistedHomologyCoefficientMap ((pullbackCompIso p₁.hom g.hom).hom.app K) m ≫
        P.twistedPushforwardCap p₁ ((LocalCoefficientSystem.pullback g.hom).obj L)
          ((LocalCoefficientSystem.pullback g.hom).map ε ≫ (pullbackTensorIso g.hom L N).hom)
          n p m h
          (P.twistedCohomologyCoefficientMap R (ModuleCat.of R R)
            ((pullbackCompIso p₁.hom g.hom).inv.app L) n u) ≫
        LocalCoefficientSystem.twistedHomologyMap g N p := by
  rw [twistedPushforwardCap_apply, twistedPushforwardCap_apply,
    LocalCoefficientSystem.twistedHomologyMap_comp]
  -- The cap product with `u` read through `p₁^* g^*L ≅ (g ∘ p₁)^*L` and its analogue for `N`.
  have h₁ := P.twistedCap_coefficientIso
    (L := (LocalCoefficientSystem.pullback p₁.hom).obj
      ((LocalCoefficientSystem.pullback g.hom).obj L))
    (K := (LocalCoefficientSystem.pullback p₁.hom).obj
      ((LocalCoefficientSystem.pullback g.hom).obj N))
    ((pullbackCompIso p₁.hom g.hom).app L).symm
    ((pullbackCompIso p₁.hom g.hom).app N).symm n p m h u
  simp only [Iso.symm_hom, Iso.symm_inv, Iso.app_hom, Iso.app_inv] at h₁
  rw [h₁]
  simp only [Category.assoc]
  -- Move `(g ∘ p₁)^*N ≅ p₁^* g^*N` past the identification `R ⊗ N ≅ N`, and collect the
  -- coefficient changes on `X`.
  rw [← LocalCoefficientSystem.twistedHomologyCoefficientMap_comp_assoc
      ((constantFunctor P.fst).obj (ModuleCat.of R R) ◁
        (pullbackCompIso p₁.hom g.hom).hom.app N),
    constantTensorIso_hom_naturality,
    LocalCoefficientSystem.twistedHomologyCoefficientMap_comp_assoc,
    ← P.twistedHomologyCoefficientMap_comp_assoc, ← P.twistedHomologyCoefficientMap_comp_assoc]
  congr 2
  -- Both coefficient changes are `(g ∘ p₁)^*ε` followed by the tensor comparison along `g ∘ p₁`:
  -- the comparisons along `g` and `p₁` compose to it (`pullbackTensorIso_pullbackCompIso`).
  simp only [Functor.map_comp, Category.assoc]
  rw [← pullbackTensorIso_pullbackCompIso_assoc, MonoidalCategory.tensorHom_comp_tensorHom,
    Iso.hom_inv_id_app, Iso.hom_inv_id_app, MonoidalCategory.id_tensorHom_id, Category.comp_id,
    ← Functor.comp_map, ← NatTrans.naturality_assoc, Iso.hom_inv_id_app_assoc]
  -- The two sides differ only by `(p₁ ≫ g).hom` and `g.hom.comp p₁.hom`, which are equal by
  -- `TopCat.hom_comp`.
  rfl

variable {p₀ L ε} in
/-- **Naturality of the twisted push-forward cap product along a map of bases**: for a map of pairs
`φ : (X', A') ⟶ (X, A)` and maps `p₁' : X' ⟶ Y'` and `g : Y' ⟶ Y` with `p₀ ∘ φ = g ∘ p₁'`,
pushing a class forward along `φ`, capping with `u` and pushing forward along `p₀` is capping with
`φ^*u` over `Y'`, with the coefficient systems `g^*L`, `g^*K` and `g^*N` and the morphism `g^*ε`,
pushing forward along `p₁'` and then along `g`. The coefficient systems on `X'` are identified
through `φ^* p₀^* ≅ (p₀ ∘ φ)^* = (g ∘ p₁')^* ≅ p₁'^* g^*`. For `g` the identity this is
`twistedPushforwardCap_naturality`; for the map of Thom pairs of a pull-back bundle `f^*E ⟶ E` over
`f`, it computes the push-forward cap product of `E` on chains pushed forward from `f^*E`. -/
@[reassoc]
lemma twistedPushforwardCap_naturality_of_comp_eq {p₁' : P'.fst ⟶ Y'} {g : Y' ⟶ Y}
    (hφ : Hom.fst φ ≫ p₀ = p₁' ≫ g) {n p m : ℕ} (h : n + p = m)
    (u : P.twistedCohomology ((LocalCoefficientSystem.pullback p₀.hom).obj L) R
      (ModuleCat.of R R) n) :
    twistedHomologyMap φ ((LocalCoefficientSystem.pullback p₀.hom).obj K) m ≫
        P.twistedPushforwardCap p₀ L ε n p m h u =
      P'.twistedHomologyCoefficientMap ((pullbackCompIso (Hom.fst φ).hom p₀.hom).inv.app K ≫
          eqToHom (congrArg (fun r : P'.fst ⟶ Y ↦ (LocalCoefficientSystem.pullback r.hom).obj K)
            hφ) ≫ (pullbackCompIso p₁'.hom g.hom).hom.app K) m ≫
        P'.twistedPushforwardCap p₁' ((LocalCoefficientSystem.pullback g.hom).obj L)
          ((LocalCoefficientSystem.pullback g.hom).map ε ≫ (pullbackTensorIso g.hom L N).hom)
          n p m h
          (P'.twistedCohomologyCoefficientMap R (ModuleCat.of R R)
            ((pullbackCompIso p₁'.hom g.hom).inv.app L ≫
              eqToHom (congrArg (fun r : P'.fst ⟶ Y ↦ (LocalCoefficientSystem.pullback r.hom).obj L)
                hφ.symm) ≫ (pullbackCompIso (Hom.fst φ).hom p₀.hom).hom.app L) n
            (twistedCohomologyMap R (ModuleCat.of R R) φ _ n u)) ≫
        LocalCoefficientSystem.twistedHomologyMap g N p := by
  rw [← twistedPushforwardCap_naturality, twistedPushforwardCap_congr hφ,
    twistedPushforwardCap_comp]
  simp only [P'.twistedHomologyCoefficientMap_comp, P'.twistedCohomologyCoefficientMap_comp,
    Category.assoc, ModuleCat.comp_apply]

variable {L} {L' K' N' : LocalCoefficientSystem.{max v w, v, max v w} R Y} {ε} {ε' : K' ⟶ L' ⊗ N'}
  {η : L ⟶ L'} {θK : K ⟶ K'} {θN : N ⟶ N'}

/-- The change of coefficients along `ε` followed by `η ⊗ θN` is the change of coefficients along
`θK` followed by `ε'`, after pulling back along `p₀`: both are `p₀^*(ε ≫ (η ⊗ θN)) = p₀^*(θK ≫ ε')`
read through the natural `p₀^*(L ⊗ N) ≅ p₀^*L ⊗ p₀^*N` (`pullbackTensorIso_hom_naturality`). -/
private lemma pullback_map_comp_pullbackTensorIso_hom_comp_tensorHom
    (hε : ε ≫ (η ⊗ₘ θN) = θK ≫ ε') :
    ((LocalCoefficientSystem.pullback p₀.hom).map ε ≫ (pullbackTensorIso p₀.hom L N).hom) ≫
        ((LocalCoefficientSystem.pullback p₀.hom).map η ⊗ₘ
          (LocalCoefficientSystem.pullback p₀.hom).map θN) =
      (LocalCoefficientSystem.pullback p₀.hom).map θK ≫
        (LocalCoefficientSystem.pullback p₀.hom).map ε' ≫ (pullbackTensorIso p₀.hom L' N').hom := by
  rw [Category.assoc, ← pullbackTensorIso_hom_naturality, ← Functor.map_comp_assoc, hε,
    Functor.map_comp_assoc]

/-- **Naturality of the twisted push-forward cap product in the coefficient systems**: for
morphisms `η : L ⟶ L'`, `θK : K ⟶ K'` and `θN : N ⟶ N'` compatible with `ε : K ⟶ L ⊗ N` and
`ε' : K' ⟶ L' ⊗ N'`, that is `ε ≫ (η ⊗ θN) = θK ≫ ε'`, and a class `u ∈ Hⁿ(X, A; p₀^*L', R)`,
capping with the pulled-back class `η^*u` along `ε` and changing coefficients along `θN` is changing
coefficients along `θK` and capping with `u` along `ε'`. -/
lemma twistedPushforwardCap_coefficient_naturality (hε : ε ≫ (η ⊗ₘ θN) = θK ≫ ε') {n p m : ℕ}
    (h : n + p = m)
    (u : P.twistedCohomology ((LocalCoefficientSystem.pullback p₀.hom).obj L') R
      (ModuleCat.of R R) n) :
    P.twistedPushforwardCap p₀ L ε n p m h
        (P.twistedCohomologyCoefficientMap R (ModuleCat.of R R)
          ((LocalCoefficientSystem.pullback p₀.hom).map η) n u) ≫
      LocalCoefficientSystem.twistedHomologyCoefficientMap θN p =
      P.twistedHomologyCoefficientMap ((LocalCoefficientSystem.pullback p₀.hom).map θK) m ≫
        P.twistedPushforwardCap p₀ L' ε' n p m h u := by
  rw [twistedPushforwardCap_apply, twistedPushforwardCap_apply]
  simp only [Category.assoc]
  -- Move `θN` past the push-forward along `p₀` and the identification `R ⊗ p₀^*N ≅ p₀^*N`.
  rw [LocalCoefficientSystem.twistedHomologyMap_naturality,
    ← LocalCoefficientSystem.twistedHomologyCoefficientMap_comp_assoc,
    ← constantTensorIso_hom_naturality,
    LocalCoefficientSystem.twistedHomologyCoefficientMap_comp_assoc,
    reassoc_of% P.twistedCap_coefficient_naturality, ← P.twistedHomologyCoefficientMap_comp_assoc,
    ← P.twistedHomologyCoefficientMap_comp_assoc]
  congr 2
  exact pullback_map_comp_pullbackTensorIso_hom_comp_tensorHom p₀ hε

end PushforwardCap

section PushforwardCapChainMap

open ComplexShape

variable {Y : TopCat.{v}} (p₀ : P.fst ⟶ Y) (L : LocalCoefficientSystem.{max v w, v, max v w} R Y)
  {K N : LocalCoefficientSystem.{max v w, v, max v w} R Y} (ε : K ⟶ L ⊗ N)

/-- **`TopPair.twistedPushforwardCap` as a single cap product**: it is
`TauCeti.ChainComplex.cap` along the change of coefficients `ε` followed by the relative twisted
Alexander–Whitney diagonal, with the action of `R`, the identification `R ⊗ p₀^*N ≅ p₀^*N` and the
push-forward along `p₀` as the action. This is the twisted form of
`TopPair.pushforwardCap_eq_cap`. -/
lemma twistedPushforwardCap_eq_cap {n p m : ℕ} (h : n + p = m)
    (u : P.twistedCohomology ((LocalCoefficientSystem.pullback p₀.hom).obj L) R
      (ModuleCat.of R R) n) :
    P.twistedPushforwardCap p₀ L ε n p m h u =
      TauCeti.ChainComplex.cap R
        (P.twistedChainComplexCoefficientMap
            ((LocalCoefficientSystem.pullback p₀.hom).map ε ≫ (pullbackTensorIso p₀.hom L N).hom) ≫
          P.twistedAlexanderWhitneyDiagonal ((LocalCoefficientSystem.pullback p₀.hom).obj L)
            ((LocalCoefficientSystem.pullback p₀.hom).obj N))
        (twistedChainComplexAction (ModuleCat.of R R)
            ((LocalCoefficientSystem.pullback p₀.hom).obj N) ≫
          LocalCoefficientSystem.twistedChainComplexCoefficientMap
            (constantTensorIso ((LocalCoefficientSystem.pullback p₀.hom).obj N)).hom ≫
          LocalCoefficientSystem.twistedChainComplexMap p₀ N) n p m h u := by
  -- First move the change of coefficients along `ε` into the diagonal.
  have h₁ := TauCeti.ChainComplex.cap_naturality (k := R)
    (P.twistedAlexanderWhitneyDiagonal ((LocalCoefficientSystem.pullback p₀.hom).obj L)
      ((LocalCoefficientSystem.pullback p₀.hom).obj N))
    (twistedChainComplexAction (ModuleCat.of R R) ((LocalCoefficientSystem.pullback p₀.hom).obj N) ≫
      LocalCoefficientSystem.twistedChainComplexCoefficientMap
        (constantTensorIso ((LocalCoefficientSystem.pullback p₀.hom).obj N)).hom ≫
      LocalCoefficientSystem.twistedChainComplexMap p₀ N)
    (P.twistedChainComplexCoefficientMap
        ((LocalCoefficientSystem.pullback p₀.hom).map ε ≫ (pullbackTensorIso p₀.hom L N).hom) ≫
      P.twistedAlexanderWhitneyDiagonal ((LocalCoefficientSystem.pullback p₀.hom).obj L)
        ((LocalCoefficientSystem.pullback p₀.hom).obj N))
    (twistedChainComplexAction (ModuleCat.of R R) ((LocalCoefficientSystem.pullback p₀.hom).obj N) ≫
      LocalCoefficientSystem.twistedChainComplexCoefficientMap
        (constantTensorIso ((LocalCoefficientSystem.pullback p₀.hom).obj N)).hom ≫
      LocalCoefficientSystem.twistedChainComplexMap p₀ N)
    (P.twistedChainComplexCoefficientMap
      ((LocalCoefficientSystem.pullback p₀.hom).map ε ≫ (pullbackTensorIso p₀.hom L N).hom))
    (𝟙 _) (𝟙 _) (𝟙 _) (by simp) (by simp) n p m h u
  -- Then move the identification `R ⊗ p₀^*N ≅ p₀^*N` and the push-forward out of the action.
  have h₂ := TauCeti.ChainComplex.cap_naturality (k := R)
    (P.twistedAlexanderWhitneyDiagonal ((LocalCoefficientSystem.pullback p₀.hom).obj L)
      ((LocalCoefficientSystem.pullback p₀.hom).obj N))
    (twistedChainComplexAction (ModuleCat.of R R) ((LocalCoefficientSystem.pullback p₀.hom).obj N) ≫
      LocalCoefficientSystem.twistedChainComplexCoefficientMap
        (constantTensorIso ((LocalCoefficientSystem.pullback p₀.hom).obj N)).hom ≫
      LocalCoefficientSystem.twistedChainComplexMap p₀ N)
    (P.twistedAlexanderWhitneyDiagonal ((LocalCoefficientSystem.pullback p₀.hom).obj L)
      ((LocalCoefficientSystem.pullback p₀.hom).obj N))
    (twistedChainComplexAction (ModuleCat.of R R) ((LocalCoefficientSystem.pullback p₀.hom).obj N))
    (𝟙 _) (𝟙 _) (𝟙 _)
    (LocalCoefficientSystem.twistedChainComplexCoefficientMap
        (constantTensorIso ((LocalCoefficientSystem.pullback p₀.hom).obj N)).hom ≫
      LocalCoefficientSystem.twistedChainComplexMap p₀ N)
    (by simp) (by simp) n p m h u
  simp only [CategoryTheory.op_id, CategoryTheory.Functor.map_id,
    TauCeti.ChainComplex.linearYonedaFunctor_obj, HomologicalComplex.homologyMap_id,
    ModuleCat.hom_id, LinearMap.id_coe, id_eq, Category.id_comp, Category.comp_id] at h₁ h₂
  rw [twistedPushforwardCap_apply, twistedCap, h₁, ← h₂, homologyMap_comp]

/-- **`x ↦ p₀_*(ε_* x ⌢ φ)` as a chain map, with local coefficients.** For a pair `P = (X, A)`, a
map `p₀ : X ⟶ Y`, local systems `L`, `K` and `N` on `Y` with a morphism `ε : K ⟶ L ⊗ N`, and a
relative cocycle `φ` of degree `n` of `P` twisted by `p₀^*L` with values in `R`, the chain map from
the relative chains of `P` twisted by `p₀^*K` to the chains of `Y` twisted by `N`, placed `n`
degrees higher, which sends a relative chain `x` of degree `n + p` to `(-1)^(n p) p₀_*(ε_* x ⌢ φ)`
(`TopPair.twistedPushforwardCapChainMap_f_comp_extendXIso_hom`). It is an instance of
`TauCeti.ChainComplex.capChainMap`, and the twisted form of `TopPair.pushforwardCapChainMap`. On
homology it is `TopPair.twistedPushforwardCap` of the class of `φ`, up to sign
(`TopPair.homologyMap_twistedPushforwardCapChainMap_comp_extendHomologyIso_hom`). -/
def twistedPushforwardCapChainMap (n : ℕ)
    (φ : (P.twistedChainComplex ((LocalCoefficientSystem.pullback p₀.hom).obj L)).X n ⟶
      ModuleCat.of R R)
    (hφ : (P.twistedChainComplex ((LocalCoefficientSystem.pullback p₀.hom).obj L)).d (n + 1) n ≫
      φ = 0) :
    P.twistedChainComplex ((LocalCoefficientSystem.pullback p₀.hom).obj K) ⟶
      N.twistedChainComplex.extend (embeddingDownNatAdd n) :=
  TauCeti.ChainComplex.capChainMap R
    (P.twistedChainComplexCoefficientMap
        ((LocalCoefficientSystem.pullback p₀.hom).map ε ≫ (pullbackTensorIso p₀.hom L N).hom) ≫
      P.twistedAlexanderWhitneyDiagonal ((LocalCoefficientSystem.pullback p₀.hom).obj L)
        ((LocalCoefficientSystem.pullback p₀.hom).obj N))
    (twistedChainComplexAction (ModuleCat.of R R) ((LocalCoefficientSystem.pullback p₀.hom).obj N) ≫
      LocalCoefficientSystem.twistedChainComplexCoefficientMap
        (constantTensorIso ((LocalCoefficientSystem.pullback p₀.hom).obj N)).hom ≫
      LocalCoefficientSystem.twistedChainComplexMap p₀ N) n φ hφ

/-- `TopPair.twistedPushforwardCapChainMap` is capping with the cocycle along the change of
coefficients `ε` followed by the relative twisted Alexander–Whitney diagonal, with the action of
`R`, the identification `R ⊗ p₀^*N ≅ p₀^*N` and the push-forward along `p₀` as the action. -/
lemma twistedPushforwardCapChainMap_def (n : ℕ)
    (φ : (P.twistedChainComplex ((LocalCoefficientSystem.pullback p₀.hom).obj L)).X n ⟶
      ModuleCat.of R R)
    (hφ : (P.twistedChainComplex ((LocalCoefficientSystem.pullback p₀.hom).obj L)).d (n + 1) n ≫
      φ = 0) :
    P.twistedPushforwardCapChainMap p₀ L ε n φ hφ =
      TauCeti.ChainComplex.capChainMap R
        (P.twistedChainComplexCoefficientMap
            ((LocalCoefficientSystem.pullback p₀.hom).map ε ≫ (pullbackTensorIso p₀.hom L N).hom) ≫
          P.twistedAlexanderWhitneyDiagonal ((LocalCoefficientSystem.pullback p₀.hom).obj L)
            ((LocalCoefficientSystem.pullback p₀.hom).obj N))
        (twistedChainComplexAction (ModuleCat.of R R)
            ((LocalCoefficientSystem.pullback p₀.hom).obj N) ≫
          LocalCoefficientSystem.twistedChainComplexCoefficientMap
            (constantTensorIso ((LocalCoefficientSystem.pullback p₀.hom).obj N)).hom ≫
          LocalCoefficientSystem.twistedChainComplexMap p₀ N) n φ hφ :=
  (rfl)

/-- In degree `m = n + p`, the chain map `TopPair.twistedPushforwardCapChainMap`, read in the chains
of `Y` of degree `p`, is `(-1)^(n p)` times `x ↦ p₀_*(ε_* x ⌢ φ)`. -/
@[reassoc (attr := simp)]
lemma twistedPushforwardCapChainMap_f_comp_extendXIso_hom {n : ℕ}
    (φ : (P.twistedChainComplex ((LocalCoefficientSystem.pullback p₀.hom).obj L)).X n ⟶
      ModuleCat.of R R)
    (hφ : (P.twistedChainComplex ((LocalCoefficientSystem.pullback p₀.hom).obj L)).d (n + 1) n ≫
      φ = 0) (p m : ℕ) (h : n + p = m) :
    (P.twistedPushforwardCapChainMap p₀ L ε n φ hφ).f m ≫
        (N.twistedChainComplex.extendXIso (embeddingDownNatAdd n)
          (by rw [embeddingDownNatAdd_f]; omega)).hom =
      ((-1 : ℤ) ^ (n * p)) • TauCeti.ChainComplex.capChain R
        (P.twistedChainComplexCoefficientMap
            ((LocalCoefficientSystem.pullback p₀.hom).map ε ≫ (pullbackTensorIso p₀.hom L N).hom) ≫
          P.twistedAlexanderWhitneyDiagonal ((LocalCoefficientSystem.pullback p₀.hom).obj L)
            ((LocalCoefficientSystem.pullback p₀.hom).obj N))
        (twistedChainComplexAction (ModuleCat.of R R)
            ((LocalCoefficientSystem.pullback p₀.hom).obj N) ≫
          LocalCoefficientSystem.twistedChainComplexCoefficientMap
            (constantTensorIso ((LocalCoefficientSystem.pullback p₀.hom).obj N)).hom ≫
          LocalCoefficientSystem.twistedChainComplexMap p₀ N) n p m h φ :=
  TauCeti.ChainComplex.capChainMap_f_comp_extendXIso_hom _ _ hφ p m h

/-- **`x ↦ p₀_*(ε_* x ⌢ φ)` as a chain map computes `TopPair.twistedPushforwardCap`**: for a
relative twisted cocycle `φ` of degree `n`, the map it induces on homology in degree `m = n + p`,
read in `Hₚ(Y; N)`, is `(-1)^(n p)` times `x ↦ p₀_*(ε_* x ⌢ u)` for the class `u` of `φ`. -/
theorem homologyMap_twistedPushforwardCapChainMap_comp_extendHomologyIso_hom {n p m : ℕ}
    (h : n + p = m)
    (φ : (P.twistedCochainComplex ((LocalCoefficientSystem.pullback p₀.hom).obj L) R
      (ModuleCat.of R R)).cycles n) :
    homologyMap (P.twistedPushforwardCapChainMap p₀ L ε n
          ((P.twistedCochainComplex ((LocalCoefficientSystem.pullback p₀.hom).obj L) R
            (ModuleCat.of R R)).iCycles n φ)
          (TauCeti.ChainComplex.d_comp_linearYonedaObj_iCycles n (n + 1) φ)) m ≫
        (N.twistedChainComplex.extendHomologyIso (embeddingDownNatAdd n)
          ((embeddingDownNatAdd_f n p).trans (by omega))).hom =
      ((-1 : ℤ) ^ (n * p)) • P.twistedPushforwardCap p₀ L ε n p m h
        ((P.twistedCochainComplex ((LocalCoefficientSystem.pullback p₀.hom).obj L) R
          (ModuleCat.of R R)).homologyπ n φ) := by
  refine (TauCeti.ChainComplex.homologyMap_capChainMap_comp_extendHomologyIso_hom (k := R) _ _ p m
    h φ).trans ?_
  rw [twistedPushforwardCap_eq_cap]

/-- **`x ↦ p₀_*(ε_* x ⌢ φ)` is a quasi-isomorphism** onto the chains of `Y` twisted by `N`, placed
`n` degrees higher, when the relative homology of `P` twisted by `p₀^*K` vanishes below `n` and
`x ↦ p₀_*(ε_* x ⌢ u)` is an isomorphism `Hₙ₊ₚ(X, A; p₀^*K) ≅ Hₚ(Y; N)` in every degree, for the
class `u` of the relative twisted cocycle `φ`. -/
theorem quasiIso_twistedPushforwardCapChainMap {n : ℕ}
    (φ : (P.twistedCochainComplex ((LocalCoefficientSystem.pullback p₀.hom).obj L) R
      (ModuleCat.of R R)).cycles n)
    (hP : ∀ m < n, IsZero (P.twistedHomology ((LocalCoefficientSystem.pullback p₀.hom).obj K) m))
    (hu : ∀ p m (h : n + p = m), IsIso (P.twistedPushforwardCap p₀ L ε n p m h
      ((P.twistedCochainComplex ((LocalCoefficientSystem.pullback p₀.hom).obj L) R
        (ModuleCat.of R R)).homologyπ n φ))) :
    QuasiIso (P.twistedPushforwardCapChainMap p₀ L ε n
      ((P.twistedCochainComplex ((LocalCoefficientSystem.pullback p₀.hom).obj L) R
        (ModuleCat.of R R)).iCycles n φ)
      (TauCeti.ChainComplex.d_comp_linearYonedaObj_iCycles n (n + 1) φ)) := by
  refine TauCeti.ChainComplex.quasiIso_capChainMap (k := R) _ _ φ
    (fun m hm ↦ (exactAt_iff_isZero_homology _ m).2 (hP m hm)) fun p m h ↦ ?_
  rw [← twistedPushforwardCap_eq_cap]
  exact hu p m h

variable {P' : TopPair.{v}} (f : P' ⟶ P)

/-- The action of `R` followed by `R ⊗ p₀^*N ≅ p₀^*N` and the push-forward along `p₀`, through
which `TopPair.twistedPushforwardCapChainMap` caps, is natural in maps of pairs: on the chains of
`X'` it is the push-forward along `f` followed by the same action on the chains of `X`. -/
private lemma pushforwardCapAction_naturality :
    (twistedChainComplexAction (ModuleCat.of R R)
        ((LocalCoefficientSystem.pullback (Hom.fst f ≫ p₀).hom).obj N) ≫
      LocalCoefficientSystem.twistedChainComplexCoefficientMap
        (constantTensorIso ((LocalCoefficientSystem.pullback (Hom.fst f ≫ p₀).hom).obj N)).hom ≫
      LocalCoefficientSystem.twistedChainComplexMap (Hom.fst f ≫ p₀) N) =
      ((tensorLeft (ModuleCat.of R R)).mapHomologicalComplex _).map
          (LocalCoefficientSystem.twistedChainComplexCoefficientMap
              ((pullbackCompIso (Hom.fst f).hom p₀.hom).hom.app N) ≫
            LocalCoefficientSystem.twistedChainComplexMap (Hom.fst f)
              ((LocalCoefficientSystem.pullback p₀.hom).obj N)) ≫
        twistedChainComplexAction (ModuleCat.of R R)
            ((LocalCoefficientSystem.pullback p₀.hom).obj N) ≫
          LocalCoefficientSystem.twistedChainComplexCoefficientMap
            (constantTensorIso ((LocalCoefficientSystem.pullback p₀.hom).obj N)).hom ≫
          LocalCoefficientSystem.twistedChainComplexMap p₀ N := by
  rw [LocalCoefficientSystem.twistedChainComplexMap_comp, Functor.map_comp,
    Category.assoc, ← twistedChainComplexAction_space_naturality_assoc,
    LocalCoefficientSystem.twistedChainComplexMap_naturality_assoc]
  -- The target of `(pullbackCompIso f p₀).hom.app N` is `(pullback p₀ ⋙ pullback f).obj N`,
  -- which is the system `(pullback f).obj ((pullback p₀).obj N)` acted on only up to
  -- `Functor.comp_obj`, so the action naturality is rewritten with `erw`.
  erw [← twistedChainComplexAction_naturality_assoc]
  simp only [← LocalCoefficientSystem.twistedChainComplexCoefficientMap_comp_assoc]
  rw [pullbackConstantTensorIso_hom_map_constantTensorIso_hom, constantTensorIso_hom_naturality]
  -- The two sides differ only by writing the pulled-back system along `(f ≫ p₀).hom` or along
  -- `p₀.hom.comp f.hom`, which agree by `TopCat.hom_comp`.
  rfl

/-- **Naturality of `x ↦ p₀_*(ε_* x ⌢ φ)` as a chain map in maps of pairs**, the chain-level
projection formula: for a map of pairs `f : (X', A') ⟶ (X, A)`, identifying `(p₀ ∘ f)^*K` with
`f^*p₀^*K`, pushing a relative chain forward along `f` and then capping with `φ` and pushing
forward along `p₀` is capping with the pull-back `f^*φ` and pushing forward along `p₀ ∘ f`. -/
theorem twistedPushforwardCapChainMap_naturality (n : ℕ)
    (φ : (P.twistedChainComplex ((LocalCoefficientSystem.pullback p₀.hom).obj L)).X n ⟶
      ModuleCat.of R R)
    (hφ : (P.twistedChainComplex ((LocalCoefficientSystem.pullback p₀.hom).obj L)).d (n + 1) n ≫
      φ = 0) :
    P'.twistedChainComplexCoefficientMap ((pullbackCompIso (Hom.fst f).hom p₀.hom).hom.app K) ≫
        twistedChainComplexMap f ((LocalCoefficientSystem.pullback p₀.hom).obj K) ≫
          P.twistedPushforwardCapChainMap p₀ L ε n φ hφ =
      P'.twistedPushforwardCapChainMap (Hom.fst f ≫ p₀) L ε n
        ((P'.twistedChainComplexCoefficientMap
            ((pullbackCompIso (Hom.fst f).hom p₀.hom).hom.app L) ≫
          twistedChainComplexMap f ((LocalCoefficientSystem.pullback p₀.hom).obj L)).f n ≫ φ)
        (HomologicalComplex.d_comp_f_comp_eq_zero _ hφ) := by
  have hD : (P'.twistedChainComplexCoefficientMap
        ((pullbackCompIso (Hom.fst f).hom p₀.hom).hom.app K) ≫
      twistedChainComplexMap f ((LocalCoefficientSystem.pullback p₀.hom).obj K)) ≫
      P.twistedChainComplexCoefficientMap
          ((LocalCoefficientSystem.pullback p₀.hom).map ε ≫ (pullbackTensorIso p₀.hom L N).hom) ≫
        P.twistedAlexanderWhitneyDiagonal ((LocalCoefficientSystem.pullback p₀.hom).obj L)
          ((LocalCoefficientSystem.pullback p₀.hom).obj N) =
      (P'.twistedChainComplexCoefficientMap
          ((LocalCoefficientSystem.pullback (Hom.fst f ≫ p₀).hom).map ε ≫
            (pullbackTensorIso (Hom.fst f ≫ p₀).hom L N).hom) ≫
        P'.twistedAlexanderWhitneyDiagonal
          ((LocalCoefficientSystem.pullback (Hom.fst f ≫ p₀).hom).obj L)
          ((LocalCoefficientSystem.pullback (Hom.fst f ≫ p₀).hom).obj N)) ≫
        ((P'.twistedChainComplexCoefficientMap
              ((pullbackCompIso (Hom.fst f).hom p₀.hom).hom.app L) ≫
            twistedChainComplexMap f ((LocalCoefficientSystem.pullback p₀.hom).obj L)) ⊗ₘ
          (LocalCoefficientSystem.twistedChainComplexCoefficientMap
              ((pullbackCompIso (Hom.fst f).hom p₀.hom).hom.app N) ≫
            LocalCoefficientSystem.twistedChainComplexMap (Hom.fst f)
              ((LocalCoefficientSystem.pullback p₀.hom).obj N))) := by
    rw [Category.assoc, reassoc_of% TopPair.twistedChainComplexMap_naturality,
      twistedAlexanderWhitneyDiagonal_space_naturality, ← tensorHom_comp_tensorHom,
      Category.assoc, ← reassoc_of% twistedAlexanderWhitneyDiagonal_naturality]
    simp only [← P'.twistedChainComplexCoefficientMap_comp_assoc, Category.assoc, TopCat.hom_comp]
    rw [pullbackCompIso_hom_app_pullback_map_comp_pullbackTensorIso_hom]
    -- The two diagonals differ only by `(pullback p₀ ⋙ pullback f).obj L` and its analogue for
    -- `N`, which are `(pullback f).obj ((pullback p₀).obj L)` and its analogue by
    -- `Functor.comp_obj`.
    rfl
  have := TauCeti.ChainComplex.capChainMap_naturality (k := R) _ _ _ _ _ _ _ (𝟙 _) hD
    ((Category.comp_id _).trans (pushforwardCapAction_naturality p₀ f)) hφ
  rw [extendMap_id, Category.comp_id, Category.assoc] at this
  rw [twistedPushforwardCapChainMap_def, twistedPushforwardCapChainMap_def]
  exact this

variable {L} {L' K' N' : LocalCoefficientSystem.{max v w, v, max v w} R Y} {ε} {ε' : K' ⟶ L' ⊗ N'}
  {η : L ⟶ L'} {θK : K ⟶ K'} {θN : N ⟶ N'}

/-- **Naturality of `x ↦ p₀_*(ε_* x ⌢ φ)` as a chain map in the coefficient systems**: for
morphisms `η : L ⟶ L'`, `θK : K ⟶ K'` and `θN : N ⟶ N'` compatible with `ε : K ⟶ L ⊗ N` and
`ε' : K' ⟶ L' ⊗ N'`, that is `ε ≫ (η ⊗ θN) = θK ≫ ε'`, and a relative cocycle `φ` twisted by
`p₀^*L'`, changing coefficients along `θK` and then capping with `φ` along `ε'` is capping with the
pulled-back cocycle `η^*φ` along `ε` and then changing coefficients along `θN`. -/
theorem twistedPushforwardCapChainMap_coefficient_naturality (hε : ε ≫ (η ⊗ₘ θN) = θK ≫ ε')
    (n : ℕ)
    (φ : (P.twistedChainComplex ((LocalCoefficientSystem.pullback p₀.hom).obj L')).X n ⟶
      ModuleCat.of R R)
    (hφ : (P.twistedChainComplex ((LocalCoefficientSystem.pullback p₀.hom).obj L')).d (n + 1) n ≫
      φ = 0) :
    P.twistedChainComplexCoefficientMap ((LocalCoefficientSystem.pullback p₀.hom).map θK) ≫
        P.twistedPushforwardCapChainMap p₀ L' ε' n φ hφ =
      P.twistedPushforwardCapChainMap p₀ L ε n
          ((P.twistedChainComplexCoefficientMap
            ((LocalCoefficientSystem.pullback p₀.hom).map η)).f n ≫ φ)
          (HomologicalComplex.d_comp_f_comp_eq_zero _ hφ) ≫
        extendMap (LocalCoefficientSystem.twistedChainComplexCoefficientMap θN)
          (embeddingDownNatAdd n) := by
  have hD : P.twistedChainComplexCoefficientMap ((LocalCoefficientSystem.pullback p₀.hom).map θK) ≫
      P.twistedChainComplexCoefficientMap
          ((LocalCoefficientSystem.pullback p₀.hom).map ε' ≫
            (pullbackTensorIso p₀.hom L' N').hom) ≫
        P.twistedAlexanderWhitneyDiagonal ((LocalCoefficientSystem.pullback p₀.hom).obj L')
          ((LocalCoefficientSystem.pullback p₀.hom).obj N') =
      (P.twistedChainComplexCoefficientMap
          ((LocalCoefficientSystem.pullback p₀.hom).map ε ≫ (pullbackTensorIso p₀.hom L N).hom) ≫
        P.twistedAlexanderWhitneyDiagonal ((LocalCoefficientSystem.pullback p₀.hom).obj L)
          ((LocalCoefficientSystem.pullback p₀.hom).obj N)) ≫
        (P.twistedChainComplexCoefficientMap ((LocalCoefficientSystem.pullback p₀.hom).map η) ⊗ₘ
          LocalCoefficientSystem.twistedChainComplexCoefficientMap
            ((LocalCoefficientSystem.pullback p₀.hom).map θN)) := by
    rw [Category.assoc, ← twistedAlexanderWhitneyDiagonal_naturality,
      ← P.twistedChainComplexCoefficientMap_comp_assoc,
      ← P.twistedChainComplexCoefficientMap_comp_assoc,
      pullback_map_comp_pullbackTensorIso_hom_comp_tensorHom p₀ hε]
  have ha : (twistedChainComplexAction (ModuleCat.of R R)
        ((LocalCoefficientSystem.pullback p₀.hom).obj N) ≫
      LocalCoefficientSystem.twistedChainComplexCoefficientMap
        (constantTensorIso ((LocalCoefficientSystem.pullback p₀.hom).obj N)).hom ≫
      LocalCoefficientSystem.twistedChainComplexMap p₀ N) ≫
        LocalCoefficientSystem.twistedChainComplexCoefficientMap θN =
      ((tensorLeft (ModuleCat.of R R)).mapHomologicalComplex _).map
          (LocalCoefficientSystem.twistedChainComplexCoefficientMap
            ((LocalCoefficientSystem.pullback p₀.hom).map θN)) ≫
        twistedChainComplexAction (ModuleCat.of R R)
            ((LocalCoefficientSystem.pullback p₀.hom).obj N') ≫
          LocalCoefficientSystem.twistedChainComplexCoefficientMap
            (constantTensorIso ((LocalCoefficientSystem.pullback p₀.hom).obj N')).hom ≫
          LocalCoefficientSystem.twistedChainComplexMap p₀ N' := by
    rw [Category.assoc, Category.assoc, LocalCoefficientSystem.twistedChainComplexMap_naturality,
      ← twistedChainComplexAction_naturality_assoc,
      ← LocalCoefficientSystem.twistedChainComplexCoefficientMap_comp_assoc,
      ← LocalCoefficientSystem.twistedChainComplexCoefficientMap_comp_assoc,
      constantTensorIso_hom_naturality]
  rw [twistedPushforwardCapChainMap_def, twistedPushforwardCapChainMap_def]
  exact TauCeti.ChainComplex.capChainMap_naturality (k := R) _ _ _ _ _ _ _ _ hD ha hφ

end PushforwardCapChainMap

end TopPair
