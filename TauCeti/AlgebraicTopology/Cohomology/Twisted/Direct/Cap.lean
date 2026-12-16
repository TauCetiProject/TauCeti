/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.CategoryTheory.Monoidal.FunctorCategory
public import TauCeti.Algebra.Homology.CapProduct
public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.Pullback
public import TauCeti.AlgebraicTopology.CosimplicialObject.Cap
public import TauCeti.AlgebraicTopology.Singular.Twisted.Basic

/-!
# Cap products of cochains with values in a local system

Let `L` and `K` be local systems of modules over a commutative ring `R` on a space `X`. A singular
cochain with values in `L` assigns to every singular simplex an element of the fibre of `L` at its
initial vertex (`TauCeti.LocalCoefficientSystem.cochainComplex`). Its cap product with a chain
twisted by `K` is a chain twisted by `L ⊗ K`: a singular `(p + q)`-simplex `σ` with coefficient
`b` goes to its back `q`-face, with coefficient `c(σ|[v₀, …, v_p]) ⊗ b`, formed at the initial
vertex `v₀` and transported along the edge of `σ` from `v₀` to `v_p`, the initial vertex of the
back face (`TauCeti.LocalCoefficientSystem.capChain_ιTwistedChainComplex_apply`). This is
Hatcher's front-face/back-face formula `σ ⌢ φ = φ(σ|[v₀, …, v_p]) σ|[v_p, …, v_n]`, with the
coefficients paired at `v₀`.

The pairing `c ⊗ (σ, b) ↦ (σ, c(σ) ⊗ b)` of cochains with twisted chains of one simplicial degree
is dinatural (`TauCeti.LocalCoefficientSystem.cochainsCapPairing`): reindexing a cochain transports
its values back to the initial vertex, reindexing a chain transports its coefficient forward, and
the two transports cancel. So the cap product satisfies the boundary formula
`∂(x ⌢ c) = (-1)^p (∂x ⌢ c - x ⌢ δc)`
(`CategoryTheory.CosimplicialObject.CapPairing.cap_comp_objD`), and it descends to the cap product

`Hᵖ(X; L) ⟶ (Hₙ(X; K) ⟶ H_q(X; L ⊗ K))`,  `p + q = n`,

(`TauCeti.LocalCoefficientSystem.cap`), `R`-linear in the cohomology class and natural in both
local systems (`TauCeti.LocalCoefficientSystem.cap_coefficient_naturality`).

It is natural in the space through the projection formula: for a map `f : X ⟶ Y`,
`f_* x ⌢ α = f_* (x ⌢ f^* α)` for `x ∈ Hₙ(X; f^* K)` and `α ∈ Hᵖ(Y; L)`, after the identification
`f^* L ⊗ f^* K ≅ f^* (L ⊗ K)` (`TauCeti.LocalCoefficientSystem.twistedHomologyMap_comp_cap`), and
already on chains (`TauCeti.LocalCoefficientSystem.twistedChainComplexMap_f_capChain`).

Unlike `TauCeti.LocalCoefficientSystem.twistedCap`, whose cochains are homomorphisms out of twisted
chains into one fixed module and therefore carry coefficients in the dual system, these cochains
take values in `L` itself, with no dualizability hypothesis on its fibres. Capping the cohomology
with values in an arbitrary local system `L` with a class with coefficients in the orientation
system `o` of a manifold gives `Hᵖ(X; L) ⟶ H_q(X; L ⊗ o)`, the form of twisted Poincaré duality.

## Main definitions and results

* `TauCeti.LocalCoefficientSystem.cochainsCapPairing`: the dinatural pairing of `L`-valued
  cochains with `K`-twisted chains.
* `TauCeti.LocalCoefficientSystem.capProduct`: the cap product of `L`-valued cochains on chains
  twisted by `K`, with its boundary formula, and
  `TauCeti.LocalCoefficientSystem.capChain_ιTwistedChainComplex_apply` its value on a simplex.
* `TauCeti.LocalCoefficientSystem.cap`: the cap product on (co)homology, with
  `TauCeti.LocalCoefficientSystem.cap_homologyπ` computing it on classes and
  `TauCeti.LocalCoefficientSystem.cap_coefficient_naturality` its naturality in the coefficients.
* `TauCeti.LocalCoefficientSystem.twistedChainComplexMap_f_capChain`,
  `TauCeti.LocalCoefficientSystem.twistedHomologyMap_comp_cap`: the projection formula for a map
  of spaces, on chains and on (co)homology.

## References

* A. Hatcher, *Algebraic Topology*, Section 3.3, the cap product, and Section 3.H, local
  coefficients.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite HomologicalComplex
open scoped Simplicial TensorProduct

universe v w

namespace TauCeti.LocalCoefficientSystem

variable {R : Type (max v w)} [CommRing R] {X : TopCat.{v}}
  (L K : LocalCoefficientSystem.{max v w, v, max v w} R X)

section Pairing

/-- Transport in `L ⊗ K` of the inverse transport of `a` in `L`, tensored with `b`, is `a`
tensored with the transport of `b` in `K`. -/
private lemma tensor_map_inv_tmul {x y : FundamentalGroupoid X} (f : x ⟶ y) (a : L.obj y)
    (b : K.obj x) :
    ((L ⊗ K).map f).hom ((L.map (inv f)).hom a ⊗ₜ[R] b) = a ⊗ₜ[R] (K.map f).hom b := by
  refine (ModuleCat.MonoidalCategory.tensorHom_tmul (L.map f) (K.map f) _ b).trans ?_
  rw [← ModuleCat.comp_apply, ← Functor.map_comp, IsIso.inv_hom_id, CategoryTheory.Functor.map_id,
    ModuleCat.id_apply]

/-- The pairing of an `L`-valued cochain `c` with `K`-twisted chains of the same simplicial degree:
the summand of a simplex `σ` with coefficient `b` goes to the same summand with coefficient
`c(σ) ⊗ b`. -/
private def pairingOf {n : SimplexCategory} (c : (cochains L).obj n) :
    (twistedChains K).obj (op n) ⟶ (twistedChains (L ⊗ K)).obj (op n) :=
  twistedChainsDesc K fun σ ↦
    ModuleCat.ofHom (TensorProduct.mk R (L.obj (initialVertex σ)) (K.obj (initialVertex σ))
      (cochainsEval L σ c)) ≫ ιTwistedChains (L ⊗ K) σ

@[reassoc]
private lemma ιTwistedChains_pairingOf {n : SimplexCategory} (c : (cochains L).obj n)
    (σ : (TopCat.toSSet.obj X).obj (op n)) :
    ιTwistedChains K σ ≫ pairingOf L K c =
      ModuleCat.ofHom (TensorProduct.mk R (L.obj (initialVertex σ)) (K.obj (initialVertex σ))
        (cochainsEval L σ c)) ≫ ιTwistedChains (L ⊗ K) σ :=
  ιTwistedChains_twistedChainsDesc K _ σ

/-- The pairing of cochains with twisted chains of one simplicial degree, as a bilinear map. -/
private def pairingBilin (n : SimplexCategory) :
    (cochains L).obj n →ₗ[R] (twistedChains K).obj (op n) →ₗ[R]
      (twistedChains (L ⊗ K)).obj (op n) where
  toFun c := (pairingOf L K c).hom
  map_add' c c' := by
    rw [← ModuleCat.hom_add]
    congr 1
    refine twistedChains_hom_ext K fun σ ↦ ?_
    rw [Preadditive.comp_add, ιTwistedChains_pairingOf, ιTwistedChains_pairingOf,
      ιTwistedChains_pairingOf, ← Preadditive.add_comp, map_add, LinearMap.map_add,
      ModuleCat.ofHom_add]
  map_smul' r c := by
    rw [RingHom.id_apply, ← ModuleCat.hom_smul]
    congr 1
    refine twistedChains_hom_ext K fun σ ↦ ?_
    rw [Linear.comp_smul, ιTwistedChains_pairingOf, ιTwistedChains_pairingOf, ← Linear.smul_comp,
      map_smul, LinearMap.map_smul]
    ext
    simp

/-- The pairing of cochains with twisted chains in one simplicial degree, as a morphism. -/
private def pairing (n : SimplexCategory) :
    (cochains L).obj n ⊗ (twistedChains K).obj (op n) ⟶ (twistedChains (L ⊗ K)).obj (op n) :=
  ModuleCat.ofHom (TensorProduct.lift (pairingBilin L K n))

/-- The pairing is dinatural: the inverse transport by which a cochain is reindexed cancels the
transport by which a chain is reindexed. -/
private lemma pairing_naturality {m n : SimplexCategory} (α : m ⟶ n) :
    ((cochains L).obj m ◁ (twistedChains K).map α.op) ≫ pairing L K m =
      ((cochains L).map α ▷ (twistedChains K).obj (op n)) ≫ pairing L K n ≫
        (twistedChains (L ⊗ K)).map α.op := by
  refine ModuleCat.MonoidalCategory.tensor_ext fun c b ↦ ?_
  -- Both sides are, for fixed `c`, maps out of twisted chains, compared on each summand.
  suffices h : (twistedChains K).map α.op ≫ pairingOf L K c =
      pairingOf L K ((cochains L).map α c) ≫ (twistedChains (L ⊗ K)).map α.op from
    congrArg (fun f ↦ f.hom b) h
  refine twistedChains_hom_ext K fun σ ↦ ?_
  rw [ιTwistedChains_map_assoc, ιTwistedChains_pairingOf, ιTwistedChains_pairingOf_assoc,
    ιTwistedChains_map]
  -- The transports of the cochain value and of the coefficient cancel.
  rw [← Category.assoc, ← Category.assoc]
  congr 1
  ext b'
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
    TensorProduct.mk_apply, cochains_map_eval]
  exact (tensor_map_inv_tmul L K _ _ _).symm

/-- **The pairing of `L`-valued cochains with `K`-twisted chains**: in each simplicial degree,
`c ⊗ (σ, b) ↦ (σ, c(σ) ⊗ b)`, a chain twisted by `L ⊗ K`. It is dinatural: the inverse transport
by which a cochain is reindexed cancels the transport by which a chain is reindexed. -/
def cochainsCapPairing :
    CategoryTheory.CosimplicialObject.CapPairing (cochains L) (twistedChains K)
      (twistedChains (L ⊗ K)) :=
  .mk' (pairing L K) fun _ _ α ↦ pairing_naturality L K α

/-- The pairing sends the tensor of a cochain and a chain supported on a simplex `σ` to the chain
supported on `σ` with coefficient the value of the cochain at `σ` tensored with that of the
chain. -/
@[simp]
lemma cochainsCapPairing_μ_tmul {n : SimplexCategory} (c : (cochains L).obj n)
    (σ : (TopCat.toSSet.obj X).obj (op n)) (b : K.obj (initialVertex σ)) :
    ((cochainsCapPairing L K).μ n).hom (c ⊗ₜ[R] (ιTwistedChains K σ).hom b) =
      (ιTwistedChains (L ⊗ K) σ).hom (cochainsEval L σ c ⊗ₜ[R] b) := by
  rw [cochainsCapPairing, CategoryTheory.CosimplicialObject.CapPairing.mk'_μ]
  exact ConcreteCategory.congr_hom (ιTwistedChains_pairingOf L K c σ) b

end Pairing

section Cap

/-- **The cap product of `L`-valued cochains and `K`-twisted chains**, with values in chains twisted
by `L ⊗ K`, satisfying the boundary formula `∂(x ⌢ c) = (-1)^p (∂x ⌢ c - x ⌢ δc)`: the cap product
of the pairing `TauCeti.LocalCoefficientSystem.cochainsCapPairing`. -/
def capProduct :
    TauCeti.CapProduct R (cochainComplex L) (twistedChainComplex K)
      (twistedChainComplex (L ⊗ K)) :=
  (cochainsCapPairing L K).capProduct.comp (eqToHom (cochainComplex_eq L))
    (twistedChainComplexIsoAlternatingFaceMapComplex K).hom
    (twistedChainComplexIsoAlternatingFaceMapComplex (L ⊗ K)).inv

/-- **The cap product on a simplex**: the chain supported on a singular `n`-simplex `σ` with
coefficient `b`, capped with an `L`-valued cochain `c` of degree `p`, is supported on the back
`q`-face of `σ`. Its coefficient is `c(σ|[v₀, …, v_p]) ⊗ b`, formed at the initial vertex of `σ`,
which is that of the front face, and transported along `σ` from vertex `0` to vertex `p`. -/
lemma capChain_ιTwistedChainComplex_apply (p q n : ℕ) (h : p + q = n) (c : (cochainComplex L).X p)
    (σ : (TopCat.toSSet.obj X) _⦋n⦌) (b : K.obj (initialVertex σ)) :
    (capProduct L K).capChain p q n h c (ιTwistedChainComplex K n σ b) =
      ιTwistedChainComplex (L ⊗ K) q
        ((TopCat.toSSet.obj X).map (SimplexCategory.subinterval p q (by omega)).op σ)
        ((L ⊗ K).map (vertexTransport (SimplexCategory.subinterval p q (by omega)).op σ)
          (L.map (inv (vertexTransport (SimplexCategory.subinterval 0 p (by omega)).op σ))
            (cochainComplexEval L p
              ((TopCat.toSSet.obj X).map (SimplexCategory.subinterval 0 p (by omega)).op σ) c)
            ⊗ₜ[R] b)) := by
  have e₁ := congrArg (fun f ↦ f.hom b)
    (ιTwistedChainComplex_isoAlternatingFaceMapComplex_hom_f K n σ)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at e₁
  simp only [capProduct, TauCeti.CapProduct.comp_capChain, ModuleCat.hom_comp,
    LinearMap.comp_apply, e₁,
    CategoryTheory.CosimplicialObject.CapPairing.capProduct_capChain_apply]
  -- The extension of the cochain along the front face, evaluated at `σ`, is its value on the
  -- front face transported back to the initial vertex of `σ`.
  have e₂ : cochainsEval L σ (((cochains L).map (SimplexCategory.subinterval 0 p (by omega))).hom
      ((eqToHom (cochainComplex_eq L)).f p c)) =
        (L.map (inv (vertexTransport (SimplexCategory.subinterval 0 p (by omega)).op σ))).hom
          (cochainComplexEval L p
            ((TopCat.toSSet.obj X).map (SimplexCategory.subinterval 0 p (by omega)).op σ) c) :=
    (cochains_map_eval L _ _ σ).trans (congrArg _ (cochainsEval_eqToHom_f L p c _))
  rw [cochainsCapPairing_μ_tmul, e₂]
  -- The restriction to the back face transports the coefficient to its initial vertex.
  have key : ιTwistedChains (L ⊗ K) σ ≫
      (twistedChains (L ⊗ K)).map (SimplexCategory.subinterval p q (by omega)).op ≫
        (twistedChainComplexIsoAlternatingFaceMapComplex (L ⊗ K)).inv.f q =
      (L ⊗ K).map (vertexTransport (SimplexCategory.subinterval p q (by omega)).op σ) ≫
        ιTwistedChainComplex (L ⊗ K) q
          ((TopCat.toSSet.obj X).map (SimplexCategory.subinterval p q (by omega)).op σ) := by
    rw [ιTwistedChains_map_assoc, ιTwistedChains_isoAlternatingFaceMapComplex_inv_f]
  exact ConcreteCategory.congr_hom key _

/-- **The cap product of cohomology with values in `L` and homology twisted by `K`**,
`Hᵖ(X; L) ⟶ (Hₙ(X; K) ⟶ H_q(X; L ⊗ K))` for `p + q = n`, `R`-linear in the cohomology class. -/
def cap (p q n : ℕ) (h : p + q = n) :
    L.cohomology p →ₗ[R] (K.twistedHomology n ⟶ (L ⊗ K).twistedHomology q) :=
  (capProduct L K).cap p q n h

/-- The cap product on (co)homology is that of `TauCeti.LocalCoefficientSystem.capProduct`, so the
laws of `TauCeti.CapProduct` apply to it. -/
lemma cap_eq_capProduct_cap (p q n : ℕ) (h : p + q = n) :
    cap L K p q n h = (capProduct L K).cap p q n h :=
  (rfl)

/-- The cap product of the classes of a twisted cycle and of an `L`-valued cocycle is the class of
their cap product. -/
@[reassoc (attr := simp)]
lemma cap_homologyπ (p q n : ℕ) (h : p + q = n) (c : (cochainComplex L).cycles p) :
    (twistedChainComplex K).homologyπ n ≫ cap L K p q n h ((cochainComplex L).homologyπ p c) =
      (capProduct L K).capCycles p q n h c ≫ (twistedChainComplex (L ⊗ K)).homologyπ q :=
  (capProduct L K).cap_homologyπ p q n h c

end Cap

section Naturality

variable {L K} {L' K' : LocalCoefficientSystem.{max v w, v, max v w} R X}

/-- Transporting `η u ⊗ θ b` by `g` in the first factor and then by `f` is applying `η ⊗ θ` to the
transport of `u ⊗ b`. -/
private lemma coefficient_tmul (η : L ⟶ L') (θ : K ⟶ K') {x₀ x y : FundamentalGroupoid X}
    (g : x₀ ⟶ x) (f : x ⟶ y) (u : L.obj x₀) (b : K.obj x) :
    ((L' ⊗ K').map f).hom ((L'.map g).hom ((η.app x₀).hom u) ⊗ₜ[R] (θ.app x).hom b) =
      ((η ⊗ₘ θ).app y).hom (((L ⊗ K).map f).hom ((L.map g).hom u ⊗ₜ[R] b)) :=
  (congrArg (fun v ↦ ((L' ⊗ K').map f).hom (v ⊗ₜ[R] (θ.app x).hom b))
    (NatTrans.naturality_apply η g u).symm).trans
    ((congrArg ((L' ⊗ K').map f).hom
      (ModuleCat.MonoidalCategory.tensorHom_tmul (η.app x) (θ.app x) _ b).symm).trans
      (NatTrans.naturality_apply (η ⊗ₘ θ) f _).symm)

/-- **Naturality of the cap product of chains in the coefficients**: for morphisms `η : L ⟶ L'` and
`θ : K ⟶ K'`, capping `θ_* x` with `η_* c` is applying `η ⊗ θ` to `x ⌢ c`. -/
lemma twistedChainComplexCoefficientMap_f_capChain (η : L ⟶ L') (θ : K ⟶ K') (p q n : ℕ)
    (h : p + q = n) (c : (cochainComplex L).X p) :
    (twistedChainComplexCoefficientMap θ).f n ≫
        (capProduct L' K').capChain p q n h ((cochainComplexCoefficientMap η).f p c) =
      (capProduct L K).capChain p q n h c ≫ (twistedChainComplexCoefficientMap (η ⊗ₘ θ)).f q := by
  refine twistedChainComplex_hom_ext K fun σ ↦ ?_
  ext b
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [twistedChainComplexCoefficientMap_f_ι_apply, capChain_ιTwistedChainComplex_apply,
    capChain_ιTwistedChainComplex_apply, twistedChainComplexCoefficientMap_f_ι_apply,
    cochainComplexCoefficientMap_eval]
  congr 1
  exact coefficient_tmul η θ _ _ _ _

/-- **Naturality of the cap product in the coefficients**: for morphisms `η : L ⟶ L'` and
`θ : K ⟶ K'`, `θ_* x ⌢ η_* α = (η ⊗ θ)_* (x ⌢ α)` for `α ∈ Hᵖ(X; L)` and `x ∈ Hₙ(X; K)`. -/
lemma cap_coefficient_naturality (η : L ⟶ L') (θ : K ⟶ K') (p q n : ℕ) (h : p + q = n)
    (α : L.cohomology p) :
    twistedHomologyCoefficientMap θ n ≫ cap L' K' p q n h (cohomologyCoefficientMap η p α) =
      cap L K p q n h α ≫ twistedHomologyCoefficientMap (η ⊗ₘ θ) q := by
  rw [cohomologyCoefficientMap_eq, cap_eq_capProduct_cap, cap_eq_capProduct_cap]
  exact (capProduct L K).cap_naturality (capProduct L' K') (cochainComplexCoefficientMap η)
    (twistedChainComplexCoefficientMap θ) (twistedChainComplexCoefficientMap (η ⊗ₘ θ))
    (twistedChainComplexCoefficientMap_f_capChain η θ) p q n h α

end Naturality

section Space

variable {Y : TopCat.{v}} (f : X ⟶ Y) (L K : LocalCoefficientSystem.{max v w, v, max v w} R Y)

/-- **Naturality of the cap product of chains in the space**: for a map `f : X ⟶ Y`, pushing a
chain `x` of `X` forward and capping it with a cochain `c` of `Y` is pushing forward
`x ⌢ f^* c`, after the identification `f^* L ⊗ f^* K ≅ f^* (L ⊗ K)`. -/
lemma twistedChainComplexMap_f_capChain (p q n : ℕ) (h : p + q = n) (c : (cochainComplex L).X p) :
    (twistedChainComplexMap f K).f n ≫ (capProduct L K).capChain p q n h c =
      (capProduct ((pullback f.hom).obj L) ((pullback f.hom).obj K)).capChain p q n h
          ((cochainComplexPullback f L).f p c) ≫
        (twistedChainComplexCoefficientMap (pullbackTensorIso f.hom L K).inv).f q ≫
          (twistedChainComplexMap f (L ⊗ K)).f q := by
  refine twistedChainComplex_hom_ext _ fun σ ↦ ?_
  ext b
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [twistedChainComplexMap_f_ι_apply,
    capChain_ιTwistedChainComplex_apply L K p q n h c ((TopCat.toSSet.map f).app _ σ) b,
    capChain_ιTwistedChainComplex_apply, twistedChainComplexCoefficientMap_f_ι_apply,
    twistedChainComplexMap_f_ι_apply, NatTrans.naturality_apply (pullbackTensorIso f.hom L K).inv,
    pullbackTensorIso_inv_app, cochainComplexPullback_eval, pullback_obj_map, pullback_obj_map,
    Functor.map_inv (FundamentalGroupoid.map f.hom)]
  simp only [map_vertexTransport]
  -- The faces of the image of `σ` are the images of its faces
  -- (`NatTrans.naturality_apply (TopCat.toSSet.map f)`), and the tensor comparison is the identity
  -- on fibres. Neither can be rewritten: the fibres holding the coefficients depend on these faces,
  -- and agree only up to unfolding, so both are closed definitionally.
  rfl

/-- **The projection formula**: for a map `f : X ⟶ Y`, `x ∈ Hₙ(X; f^* K)` and
`α ∈ Hᵖ(Y; L)`, `f_* x ⌢ α = f_* (x ⌢ f^* α)`, after the identification
`f^* L ⊗ f^* K ≅ f^* (L ⊗ K)`. -/
@[reassoc]
lemma twistedHomologyMap_comp_cap (p q n : ℕ) (h : p + q = n) (α : L.cohomology p) :
    twistedHomologyMap f K n ≫ cap L K p q n h α =
      cap ((pullback f.hom).obj L) ((pullback f.hom).obj K) p q n h (cohomologyPullback f L p α) ≫
        twistedHomologyCoefficientMap (pullbackTensorIso f.hom L K).inv q ≫
          twistedHomologyMap f (L ⊗ K) q := by
  have := (capProduct L K).cap_homologyMap_comp_homologyMap
    (capProduct ((pullback f.hom).obj L) ((pullback f.hom).obj K)) (cochainComplexPullback f L)
    (twistedChainComplexMap f K)
    (twistedChainComplexCoefficientMap (pullbackTensorIso f.hom L K).inv ≫
      twistedChainComplexMap f (L ⊗ K))
    (fun p q n h c ↦ by
      rw [HomologicalComplex.comp_f, twistedChainComplexMap_f_capChain]) p q n h α
  rw [HomologicalComplex.homologyMap_comp] at this
  rw [cap_eq_capProduct_cap, cap_eq_capProduct_cap, cohomologyPullback_eq, ← this]

end Space

end TauCeti.LocalCoefficientSystem
