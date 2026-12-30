/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.CategoryTheory.Monoidal.FunctorCategory
public import TauCeti.Algebra.Homology.ModuleCat.Bilinear
public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.Pullback
public import TauCeti.AlgebraicTopology.CosimplicialObject.Cup

/-!
# Cup products of cochains with values in local systems

Let `L`, `K` and `P` be local systems of modules over a commutative ring `R` on a space `X`, and
`μ : L ⊗ K ⟶ P` a pairing of local systems. A singular cochain with values in `L` assigns to every
singular simplex an element of the fibre of `L` at its initial vertex
(`TauCeti.LocalCoefficientSystem.cochainComplex`). The cup product of `a` of degree `p` with values
in `L` and `b` of degree `q` with values in `K` is the cochain of degree `n = p + q` with values in
`P` whose value on a singular `n`-simplex `σ` is

`(a ⌣ b)(σ) = μ(a(σ|[v₀, …, v_p]) ⊗ τ b(σ|[v_p, …, v_n]))`,

where `τ` transports the value of `b`, which lies in the fibre over `v_p`, back to `v₀` along the
edge of `σ` (`TauCeti.LocalCoefficientSystem.cochainComplexEval_cupCochain`). This is Hatcher's
first-vertex cup product with local coefficients (Section 3.H).

The degreewise pairing `a ⊗ b ↦ (σ ↦ μ(a(σ) ⊗ b(σ)))` of cochains is natural in the simplicial
degree, because reindexing transports both values back to the initial vertex and `μ` commutes with
transport (`TauCeti.LocalCoefficientSystem.cochainsCupPairing`). So the cup product satisfies the
Leibniz rule `δ(a ⌣ b) = δa ⌣ b + (-1)^p a ⌣ δb`
(`TauCeti.LocalCoefficientSystem.d_cupCochain`), and it descends to an `R`-bilinear cup product

`Hᵖ(X; L) × H^q(X; K) ⟶ Hⁿ(X; P)`

(`TauCeti.LocalCoefficientSystem.cup`). It is natural in the coefficients, for morphisms of local
systems compatible with the pairings (`TauCeti.LocalCoefficientSystem.cup_coefficient_naturality`),
and in the space, for the pulled-back pairing
(`TauCeti.LocalCoefficientSystem.cup_space_naturality`). It is associative whenever the pairings
are (`TauCeti.LocalCoefficientSystem.cup_assoc`), and the class of
the constant cochain `1` with values in the unit system is a two-sided unit for the unitor pairings
(`TauCeti.LocalCoefficientSystem.cohomologyOne_cup`,
`TauCeti.LocalCoefficientSystem.cup_cohomologyOne`). It is graded commutative: if the pairing
`μ' : K ⊗ L ⟶ P` is `μ` up to the braiding, then `β ⌣ α = (-1)^(pq) α ⌣ β` for `α` of degree `p`
and `β` of degree `q`, the first cup product being taken through `μ'`
(`TauCeti.LocalCoefficientSystem.cup_gradedComm`). On cochains the two products differ by the
coboundary of Steenrod's cup-one product
(`CategoryTheory.CosimplicialObject.CupPairing.cupOne_comp_objD`), which only involves cofaces and
codegeneracies, and so needs no comparison with constant coefficients.

These are the products on cohomology with values in local systems, without a dualizability
hypothesis on their fibres. Unlike `TauCeti.LocalCoefficientSystem.twistedCup`, whose cochains are
homomorphisms out of twisted chains into a fixed module and hence carry coefficients in the dual
system, the cochains here take values in the local systems themselves. This is the cohomology of
the second page `H^p(B; H^q(F; M))` of the cohomological Serre spectral sequence of a fibration,
whose coefficients `H^q(F; M)` form a local system on the base, and these are the products that
its multiplicative structure pairs.

## Main definitions and results

* `TauCeti.LocalCoefficientSystem.cochainsCupPairing`: the degreewise pairing of cochains.
* `TauCeti.LocalCoefficientSystem.cupCochain`: the cup product of cochains, with its value
  `TauCeti.LocalCoefficientSystem.cochainComplexEval_cupCochain` on a simplex and its Leibniz rule
  `TauCeti.LocalCoefficientSystem.d_cupCochain`. It is the cup product of the pairing of
  cosimplicial cochains (`TauCeti.LocalCoefficientSystem.eqToHom_cochainComplex_eq_f_cupCochain`).
* `TauCeti.LocalCoefficientSystem.cup`: the cup product on cohomology, computed on classes of
  cocycles by `TauCeti.LocalCoefficientSystem.cup_homologyπ`.
* `TauCeti.LocalCoefficientSystem.cup_coefficient_naturality`,
  `TauCeti.LocalCoefficientSystem.cup_space_naturality`: naturality in the coefficients and in the
  space.
* `TauCeti.LocalCoefficientSystem.cup_assoc`: associativity.
* `TauCeti.LocalCoefficientSystem.cohomologyOne`: the unit class, with
  `TauCeti.LocalCoefficientSystem.cohomologyOne_cup` and
  `TauCeti.LocalCoefficientSystem.cup_cohomologyOne`.
* `TauCeti.LocalCoefficientSystem.cup_gradedComm`: graded commutativity, from its cochain form
  `TauCeti.LocalCoefficientSystem.cupCochain_sub_zsmul_cupCochain_mem_range`.

## References

* A. Hatcher, *Algebraic Topology*, Section 3.2, the cup product and Theorem 3.11, and Section 3.H,
  local coefficients.
* N. E. Steenrod, *Products of cocycles and extensions of mappings*, Ann. of Math. (2) 48 (1947),
  290–320, for the cup-one product.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Opposite HomologicalComplex CategoryTheory.CosimplicialObject
open scoped Simplicial TensorProduct

universe v w

namespace TauCeti.LocalCoefficientSystem

variable {R : Type (max v w)} [CommRing R] {X : TopCat.{v}}
  {L K P : LocalCoefficientSystem.{max v w, v, max v w} R X}

section Pairing

variable (μ : L ⊗ K ⟶ P)

/-- The pairing of cochains of one simplicial degree, `a ⊗ b ↦ (σ ↦ μ(a(σ) ⊗ b(σ)))`. -/
private def pairingFun {n : SimplexCategory} (a : (cochains L).obj n) (b : (cochains K).obj n) :
    (cochains P).obj n :=
  eqToHom (cochains_obj P n).symm fun σ ↦
    (μ.app (initialVertex σ)).hom (cochainsEval L σ a ⊗ₜ[R] cochainsEval K σ b)

private lemma cochainsEval_pairingFun {n : SimplexCategory} (a : (cochains L).obj n)
    (b : (cochains K).obj n) (σ : (TopCat.toSSet.obj X).obj (op n)) :
    cochainsEval P σ (pairingFun μ a b) =
      (μ.app (initialVertex σ)).hom (cochainsEval L σ a ⊗ₜ[R] cochainsEval K σ b) :=
  cochainsEval_eqToHom_cochains_obj_symm P _ σ

/-- The pairing of cochains of one simplicial degree, as a bilinear map. -/
private def pairingBilin (n : SimplexCategory) :
    (cochains L).obj n →ₗ[R] (cochains K).obj n →ₗ[R] (cochains P).obj n :=
  LinearMap.mk₂ R (pairingFun μ)
    (fun a a' b ↦ by
      refine cochains_ext P fun σ ↦ ?_
      simp only [cochainsEval_pairingFun, map_add, TensorProduct.add_tmul])
    (fun r a b ↦ by
      refine cochains_ext P fun σ ↦ ?_
      simp only [cochainsEval_pairingFun, map_smul, ← TensorProduct.smul_tmul'])
    (fun a b b' ↦ by
      refine cochains_ext P fun σ ↦ ?_
      simp only [cochainsEval_pairingFun, map_add, TensorProduct.tmul_add])
    (fun r a b ↦ by
      refine cochains_ext P fun σ ↦ ?_
      simp only [cochainsEval_pairingFun, map_smul, TensorProduct.tmul_smul])

/-- The pairing of cochains of one simplicial degree, as a morphism out of the tensor product. -/
private def pairingHom (n : SimplexCategory) :
    (cochains L).obj n ⊗ (cochains K).obj n ⟶ (cochains P).obj n :=
  ModuleCat.ofHom (TensorProduct.lift (pairingBilin μ n))

private lemma cochainsEval_pairingHom_tmul {n : SimplexCategory} (a : (cochains L).obj n)
    (b : (cochains K).obj n) (σ : (TopCat.toSSet.obj X).obj (op n)) :
    cochainsEval P σ ((pairingHom μ n).hom (a ⊗ₜ[R] b)) =
      (μ.app (initialVertex σ)).hom (cochainsEval L σ a ⊗ₜ[R] cochainsEval K σ b) :=
  cochainsEval_pairingFun μ a b σ

/-- **The pairing of cochains with values in `L` and in `K`** through `μ : L ⊗ K ⟶ P`: in each
simplicial degree, `a ⊗ b ↦ (σ ↦ μ(a(σ) ⊗ b(σ)))`. It is natural in the simplicial degree:
reindexing transports both values back to the initial vertex, and `μ` commutes with transport. -/
def cochainsCupPairing : CupPairing (cochains L) (cochains K) (cochains P) :=
  CupPairing.mk' (pairingHom μ) fun m n α ↦ by
    refine ModuleCat.MonoidalCategory.tensor_ext fun a b ↦ cochains_ext _ fun σ ↦ ?_
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
      cochainsEval_pairingHom_tmul, cochains_map_eval]
    rw [← NatTrans.naturality_apply μ, Monoidal.tensorObj_map,
      ModuleCat.MonoidalCategory.tensorHom_tmul]

/-- The pairing of cochains evaluates on a simplex by pairing the two values there. -/
@[simp]
lemma cochainsEval_cochainsCupPairing_μ_tmul {n : SimplexCategory} (a : (cochains L).obj n)
    (b : (cochains K).obj n) (σ : (TopCat.toSSet.obj X).obj (op n)) :
    cochainsEval P σ (((cochainsCupPairing μ).μ n).hom (a ⊗ₜ[R] b)) =
      (μ.app (initialVertex σ)).hom (cochainsEval L σ a ⊗ₜ[R] cochainsEval K σ b) := by
  rw [cochainsCupPairing, CupPairing.mk'_μ, cochainsEval_pairingHom_tmul]

end Pairing

section Cup

/-- The identification `TauCeti.LocalCoefficientSystem.cochainComplex_eq` of the cochains with the
alternating coface map complex of the cosimplicial cochains, followed by its inverse, is the
identity. -/
private lemma eqToHom_cochainComplex_eq_f_symm_apply
    (M : LocalCoefficientSystem.{max v w, v, max v w} R X) (n : ℕ)
    (x : ((AlgebraicTopology.alternatingCofaceMapComplex _).obj (cochains M)).X n) :
    ((eqToHom (cochainComplex_eq M)).f n).hom (((eqToHom (cochainComplex_eq M).symm).f n).hom x) =
      x := by
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← HomologicalComplex.comp_f, eqToHom_trans,
    eqToHom_refl, HomologicalComplex.id_f, ModuleCat.hom_id, LinearMap.id_apply]

/-- The inverse of the identification `TauCeti.LocalCoefficientSystem.cochainComplex_eq`, followed
by the identification, is the identity. -/
private lemma eqToHom_cochainComplex_eq_symm_f_apply
    (M : LocalCoefficientSystem.{max v w, v, max v w} R X) (n : ℕ) (x : (cochainComplex M).X n) :
    ((eqToHom (cochainComplex_eq M).symm).f n).hom (((eqToHom (cochainComplex_eq M)).f n).hom x) =
      x := by
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← HomologicalComplex.comp_f, eqToHom_trans,
    eqToHom_refl, HomologicalComplex.id_f, ModuleCat.hom_id, LinearMap.id_apply]

/-- A cochain of the alternating coface map complex of the cosimplicial cochains, read as a cochain
of `TauCeti.LocalCoefficientSystem.cochainComplex`, keeps its values. -/
private lemma cochainComplexEval_eqToHom_symm_f (n : ℕ)
    (x : ((AlgebraicTopology.alternatingCofaceMapComplex _).obj (cochains L)).X n)
    (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    cochainComplexEval L n σ (((eqToHom (cochainComplex_eq L).symm).f n).hom x) =
      cochainsEval L σ x := by
  rw [← cochainsEval_eqToHom_f]
  exact congrArg (cochainsEval L σ) (eqToHom_cochainComplex_eq_f_symm_apply L n x)

variable (μ : L ⊗ K ⟶ P)

/-- **The cup product of cochains with values in local systems** through `μ : L ⊗ K ⟶ P`, as a
bilinear map: the cup product of the pairing
`TauCeti.LocalCoefficientSystem.cochainsCupPairing`, read on
`TauCeti.LocalCoefficientSystem.cochainComplex` through
`TauCeti.LocalCoefficientSystem.cochainComplex_eq`. -/
def cupCochain (p q n : ℕ) (h : p + q = n) :
    (cochainComplex L).X p →ₗ[R] (cochainComplex K).X q →ₗ[R] (cochainComplex P).X n :=
  (((cochainsCupPairing μ).cupBilin p q n h).compl₁₂ ((eqToHom (cochainComplex_eq L)).f p).hom
    ((eqToHom (cochainComplex_eq K)).f q).hom).compr₂
      ((eqToHom (cochainComplex_eq P).symm).f n).hom

/-- The identification `TauCeti.LocalCoefficientSystem.cochainComplex_eq` of the cochains with the
alternating coface map complex of the cosimplicial cochains carries the cup product of cochains to
the cup product of the pairing `TauCeti.LocalCoefficientSystem.cochainsCupPairing`. -/
lemma eqToHom_cochainComplex_eq_f_cupCochain (p q n : ℕ) (h : p + q = n)
    (a : (cochainComplex L).X p) (b : (cochainComplex K).X q) :
    ((eqToHom (cochainComplex_eq P)).f n).hom (cupCochain μ p q n h a b) =
      (cochainsCupPairing μ).cupBilin p q n h (((eqToHom (cochainComplex_eq L)).f p).hom a)
        (((eqToHom (cochainComplex_eq K)).f q).hom b) := by
  simp only [cupCochain, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply]
  exact eqToHom_cochainComplex_eq_f_symm_apply P n _

/-- **The cup product on a simplex**: the value of `a ⌣ b` on a singular `n`-simplex `σ` pairs the
value of `a` on the front `p`-face of `σ` with the value of `b` on its back `q`-face, both
transported to the initial vertex of `σ`. For the front face this transport is along the constant
path, and for the back face it is along the edge of `σ` from its vertex `p` to its vertex `0`. -/
lemma cochainComplexEval_cupCochain (p q n : ℕ) (h : p + q = n) (a : (cochainComplex L).X p)
    (b : (cochainComplex K).X q) (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    cochainComplexEval P n σ (cupCochain μ p q n h a b) =
      (μ.app (initialVertex σ)).hom
        ((L.map (inv (vertexTransport (SimplexCategory.subinterval 0 p (by omega)).op σ))).hom
            (cochainComplexEval L p
              ((TopCat.toSSet.obj X).map (SimplexCategory.subinterval 0 p (by omega)).op σ) a) ⊗ₜ[R]
          (K.map (inv (vertexTransport (SimplexCategory.subinterval p q (by omega)).op σ))).hom
            (cochainComplexEval K q
              ((TopCat.toSSet.obj X).map (SimplexCategory.subinterval p q (by omega)).op σ)
              b)) := by
  rw [cupCochain, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply,
    cochainComplexEval_eqToHom_symm_f, CupPairing.cupBilin_apply,
    cochainsEval_cochainsCupPairing_μ_tmul]
  exact congrArg (μ.app _).hom (congrArg₂ (· ⊗ₜ[R] ·)
    ((cochains_map_eval L _ _ σ).trans (congrArg _ (cochainsEval_eqToHom_f L p a _)))
    ((cochains_map_eval K _ _ σ).trans (congrArg _ (cochainsEval_eqToHom_f K q b _))))

/-- **The Leibniz rule for the cup product of cochains**: `δ(a ⌣ b) = δa ⌣ b + (-1)^p a ⌣ δb` for
`a` of degree `p`. -/
theorem d_cupCochain (p q n : ℕ) (h : p + q = n) (a : (cochainComplex L).X p)
    (b : (cochainComplex K).X q) :
    ((cochainComplex P).d n (n + 1)).hom (cupCochain μ p q n h a b) =
      cupCochain μ (p + 1) q (n + 1) ((Nat.succ_add p q).trans (congrArg Nat.succ h))
          (((cochainComplex L).d p (p + 1)).hom a) b +
        (-1 : ℤ) ^ p • cupCochain μ p (q + 1) (n + 1)
          ((Nat.add_succ p q).trans (congrArg Nat.succ h)) a
          (((cochainComplex K).d q (q + 1)).hom b) := by
  -- The identifications of `TauCeti.LocalCoefficientSystem.cochainComplex_eq` commute with the
  -- differentials.
  have hd : ∀ {K₁ K₂ : _root_.CochainComplex (ModuleCat.{max v w} R) ℕ} (e : K₁ = K₂) (m : ℕ)
      (x : K₁.X m), ((eqToHom e).f (m + 1)).hom ((K₁.d m (m + 1)).hom x) =
        (K₂.d m (m + 1)).hom (((eqToHom e).f m).hom x) := by
    intro K₁ K₂ e m x
    subst e
    rfl
  simp only [cupCochain, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply]
  rw [← hd (cochainComplex_eq P).symm, (cochainsCupPairing μ).d_cupBilin, hd (cochainComplex_eq L),
    hd (cochainComplex_eq K), map_add, map_zsmul]

/-- **The cup product of cohomology with values in local systems**,
`Hᵖ(X; L) × H^q(X; K) ⟶ Hⁿ(X; P)` for `p + q = n`, through a pairing `μ : L ⊗ K ⟶ P`: the class
of the cup product of representing cocycles (`TauCeti.LocalCoefficientSystem.cup_homologyπ`). -/
def cup (p q n : ℕ) (h : p + q = n) :
    L.cohomology p →ₗ[R] K.cohomology q →ₗ[R] P.cohomology n :=
  TauCeti.CochainComplex.moduleCatHomologyMap₂ (cupCochain μ) (d_cupCochain μ) p q n h

/-- The cup product on cohomology is the product of `TauCeti.CochainComplex.moduleCatHomologyMap₂`
for the cup product of cochains, so the laws proved there apply to it. -/
lemma cup_eq_moduleCatHomologyMap₂ (p q n : ℕ) (h : p + q = n) :
    cup μ p q n h =
      TauCeti.CochainComplex.moduleCatHomologyMap₂ (cupCochain μ) (d_cupCochain μ) p q n h :=
  (rfl)

/-- **The cup product of classes**: the cup product of the classes of two cocycles is the class of
the cup product of the cocycles. -/
@[simp]
lemma cup_homologyπ (p q n : ℕ) (h : p + q = n) (a : (cochainComplex L).cycles p)
    (b : (cochainComplex K).cycles q) :
    cup μ p q n h (((cochainComplex L).homologyπ p).hom a)
        (((cochainComplex K).homologyπ q).hom b) =
      ((cochainComplex P).homologyπ n).hom
        (TauCeti.CochainComplex.moduleCatCyclesMap₂ (cupCochain μ) (d_cupCochain μ) p q n h a b) :=
  TauCeti.CochainComplex.moduleCatHomologyMap₂_homologyπ _ _ p q n h a b

end Cup

section Naturality

variable {L' K' P' : LocalCoefficientSystem.{max v w, v, max v w} R X}
  {μ : L ⊗ K ⟶ P} {μ' : L' ⊗ K' ⟶ P'} {η : L ⟶ L'} {θ : K ⟶ K'} {ζ : P ⟶ P'}

/-- **Naturality of the cup product of cochains in the coefficients**: for morphisms `η`, `θ` and
`ζ` of local systems compatible with the pairings, `μ ≫ ζ = (η ⊗ θ) ≫ μ'`, the image under `ζ` of
`a ⌣ b` is `η a ⌣ θ b`. -/
lemma cochainComplexCoefficientMap_f_cupCochain (hμ : μ ≫ ζ = (η ⊗ₘ θ) ≫ μ') (p q n : ℕ)
    (h : p + q = n) (a : (cochainComplex L).X p) (b : (cochainComplex K).X q) :
    ((cochainComplexCoefficientMap ζ).f n).hom (cupCochain μ p q n h a b) =
      cupCochain μ' p q n h (((cochainComplexCoefficientMap η).f p).hom a)
        (((cochainComplexCoefficientMap θ).f q).hom b) := by
  refine cochainComplex_ext _ fun σ ↦ ?_
  have key : ∀ x y, (ζ.app (initialVertex σ)).hom ((μ.app (initialVertex σ)).hom (x ⊗ₜ[R] y)) =
      (μ'.app (initialVertex σ)).hom
        ((η.app (initialVertex σ)).hom x ⊗ₜ[R] (θ.app (initialVertex σ)).hom y) :=
    fun x y ↦ congrArg (fun g ↦ (g.app (initialVertex σ)).hom (x ⊗ₜ[R] y)) hμ
  rw [cochainComplexCoefficientMap_eval, cochainComplexEval_cupCochain,
    cochainComplexEval_cupCochain, cochainComplexCoefficientMap_eval,
    cochainComplexCoefficientMap_eval, ← NatTrans.naturality_apply η, ← NatTrans.naturality_apply θ]
  exact key _ _

/-- **Naturality of the cup product in the coefficients**: for morphisms `η`, `θ` and `ζ` of local
systems compatible with the pairings, `μ ≫ ζ = (η ⊗ θ) ≫ μ'`, the image under `ζ` of `α ⌣ β` is
`η α ⌣ θ β`. -/
theorem cup_coefficient_naturality (hμ : μ ≫ ζ = (η ⊗ₘ θ) ≫ μ') (p q n : ℕ) (h : p + q = n)
    (α : L.cohomology p) (β : K.cohomology q) :
    (cohomologyCoefficientMap ζ n).hom (cup μ p q n h α β) =
      cup μ' p q n h ((cohomologyCoefficientMap η p).hom α)
        ((cohomologyCoefficientMap θ q).hom β) := by
  rw [cohomologyCoefficientMap_eq, cohomologyCoefficientMap_eq, cohomologyCoefficientMap_eq]
  exact TauCeti.CochainComplex.homologyMap_moduleCatHomologyMap₂ _ _ _ _ _ _ _
    (cochainComplexCoefficientMap_f_cupCochain hμ) p q n h α β

end Naturality

section Pullback

variable {Y : TopCat.{v}} (f : Y ⟶ X) (μ : L ⊗ K ⟶ P)

/-- **Naturality of the cup product of cochains in the space**: pulling back `a ⌣ b` along
`f : Y ⟶ X` is the cup product of the pullbacks for the pulled-back pairing. -/
lemma cochainComplexPullback_f_cupCochain (p q n : ℕ) (h : p + q = n) (a : (cochainComplex L).X p)
    (b : (cochainComplex K).X q) :
    ((cochainComplexPullback f P).f n).hom (cupCochain μ p q n h a b) =
      cupCochain (pullbackPairing f.hom μ) p q n h (((cochainComplexPullback f L).f p).hom a)
        (((cochainComplexPullback f K).f q).hom b) := by
  refine cochainComplex_ext _ fun σ ↦ ?_
  rw [cochainComplexPullback_eval, cochainComplexEval_cupCochain, cochainComplexEval_cupCochain,
    pullbackPairing_app, cochainComplexPullback_eval, cochainComplexPullback_eval, pullback_obj_map,
    pullback_obj_map, Functor.map_inv (FundamentalGroupoid.map f.hom),
    Functor.map_inv (FundamentalGroupoid.map f.hom)]
  simp only [map_vertexTransport]
  -- The faces of the image of `σ` are the images of its faces, so the values agree. The fibres
  -- holding them, and the vertices at which `μ` is taken, are the fibres at the image simplex and
  -- its faces, which agree with the fibres at the faces of `σ` only by unfolding
  -- `TopCat.toSSet.map f`, as in `cochainComplexPullback_eval`.
  rfl

/-- **Naturality of the cup product in the space**: for a map `f : Y ⟶ X`,
`f^* (α ⌣ β) = f^* α ⌣ f^* β`, the cup product on `Y` being taken for the pulled-back pairing. -/
theorem cup_space_naturality (p q n : ℕ) (h : p + q = n) (α : L.cohomology p)
    (β : K.cohomology q) :
    (cohomologyPullback f P n).hom (cup μ p q n h α β) =
      cup (pullbackPairing f.hom μ) p q n h ((cohomologyPullback f L p).hom α)
        ((cohomologyPullback f K q).hom β) := by
  rw [cohomologyPullback_eq, cohomologyPullback_eq, cohomologyPullback_eq]
  exact TauCeti.CochainComplex.homologyMap_moduleCatHomologyMap₂ _ _ _ _ _ _ _
    (cochainComplexPullback_f_cupCochain f μ) p q n h α β

end Pullback

section Assoc

variable {N Q S : LocalCoefficientSystem.{max v w, v, max v w} R X}
  {μ₁ : L ⊗ K ⟶ P} {μ₂ : P ⊗ N ⟶ Q} {μ₃ : K ⊗ N ⟶ S} {μ₄ : L ⊗ S ⟶ Q}

/-- The pairings of cochains inherit associativity from the pairings of local systems. -/
private lemma cochainsCupPairing_assoc (hμ : (μ₁ ▷ N) ≫ μ₂ = (α_ L K N).hom ≫ (L ◁ μ₃) ≫ μ₄)
    (n : SimplexCategory) :
    ((cochainsCupPairing μ₁).μ n ▷ (cochains N).obj n) ≫ (cochainsCupPairing μ₂).μ n =
      (α_ _ _ _).hom ≫ ((cochains L).obj n ◁ (cochainsCupPairing μ₃).μ n) ≫
        (cochainsCupPairing μ₄).μ n := by
  refine ModuleCat.MonoidalCategory.tensor_ext₃' fun a b c ↦ cochains_ext _ fun σ ↦ ?_
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.MonoidalCategory.whiskerRight_apply, ModuleCat.MonoidalCategory.associator_hom_apply,
    cochainsEval_cochainsCupPairing_μ_tmul]
  rw [ModuleCat.MonoidalCategory.whiskerLeft_apply]
  simp only [cochainsEval_cochainsCupPairing_μ_tmul]
  exact congrArg (fun g ↦ (g.app (initialVertex σ)).hom
    ((cochainsEval L σ a ⊗ₜ[R] cochainsEval K σ b) ⊗ₜ[R] cochainsEval N σ c)) hμ

/-- **Associativity of the cup product of cochains**: for pairings of local systems with
`(μ₁ ⊗ N) ≫ μ₂ = α ≫ (L ⊗ μ₃) ≫ μ₄`, `(a ⌣₁ b) ⌣₂ c = a ⌣₄ (b ⌣₃ c)`. -/
lemma cupCochain_assoc (hμ : (μ₁ ▷ N) ≫ μ₂ = (α_ L K N).hom ≫ (L ◁ μ₃) ≫ μ₄)
    {p q r m l n : ℕ} (h₁ : p + q = m) (h₂ : m + r = n) (h₃ : q + r = l) (h₄ : p + l = n)
    (a : (cochainComplex L).X p) (b : (cochainComplex K).X q) (c : (cochainComplex N).X r) :
    cupCochain μ₂ m r n h₂ (cupCochain μ₁ p q m h₁ a b) c =
      cupCochain μ₄ p l n h₄ a (cupCochain μ₃ q r l h₃ b c) := by
  simp only [cupCochain, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply]
  rw [eqToHom_cochainComplex_eq_f_symm_apply, eqToHom_cochainComplex_eq_f_symm_apply,
    (cochainsCupPairing μ₁).cupBilin_assoc (cochainsCupPairing μ₂) (cochainsCupPairing μ₃)
    (cochainsCupPairing μ₄) (cochainsCupPairing_assoc hμ) h₁ h₂ h₃ h₄]

/-- **Associativity of the cup product**: for pairings of local systems with
`(μ₁ ⊗ N) ≫ μ₂ = α ≫ (L ⊗ μ₃) ≫ μ₄`, `(α ⌣₁ β) ⌣₂ γ = α ⌣₄ (β ⌣₃ γ)`. -/
theorem cup_assoc (hμ : (μ₁ ▷ N) ≫ μ₂ = (α_ L K N).hom ≫ (L ◁ μ₃) ≫ μ₄)
    {p q r m l n : ℕ} (h₁ : p + q = m) (h₂ : m + r = n) (h₃ : q + r = l) (h₄ : p + l = n)
    (α : L.cohomology p) (β : K.cohomology q) (γ : N.cohomology r) :
    cup μ₂ m r n h₂ (cup μ₁ p q m h₁ α β) γ = cup μ₄ p l n h₄ α (cup μ₃ q r l h₃ β γ) :=
  TauCeti.CochainComplex.moduleCatHomologyMap₂_assoc _ _ _ _ _ _ _ _ h₁ h₂ h₃ h₄
    (cupCochain_assoc hμ h₁ h₂ h₃ h₄) α β γ

end Assoc

section Unit

variable (R X)

/-- **The unit cochain**: the `0`-cochain with values in the unit local system, constant at `1`. -/
def oneCochain : (cochainComplex (𝟙_ (LocalCoefficientSystem.{max v w, v, max v w} R X))).X 0 :=
  (cochainComplexXIso _ 0).inv fun _ ↦ (1 : R)

/-- The unit cochain takes the value `1` on every point. -/
-- Not `@[simp]`: simp first rewrites the fibre in the type of its left-hand side by
-- `CategoryTheory.Monoidal.tensorUnit_obj`, so it fails the `simpNF` linter.
lemma cochainComplexEval_oneCochain (σ : (TopCat.toSSet.obj X) _⦋0⦌) :
    cochainComplexEval _ 0 σ (oneCochain R X) = (1 : R) :=
  cochainComplexXIso_inv_eval _ 0 _ σ

/-- The unit cochain is a cocycle: transport in the unit local system is the identity. -/
lemma d_oneCochain :
    ((cochainComplex (𝟙_ (LocalCoefficientSystem.{max v w, v, max v w} R X))).d 0 1).hom
      (oneCochain R X) = 0 := by
  refine cochainComplex_ext _ fun σ ↦ ?_
  rw [cochainComplex_d_eval, Fin.sum_univ_two, map_zero, cochainComplexEval_oneCochain,
    cochainComplexEval_oneCochain]
  simp [Monoidal.tensorUnit_map]

/-- **The unit class**: the class in `H⁰(X; 𝟙)` of the unit cochain, constant at `1`. -/
def cohomologyOne : (𝟙_ (LocalCoefficientSystem.{max v w, v, max v w} R X)).cohomology 0 :=
  ((cochainComplex _).homologyπ 0).hom
    ((cochainComplex _).moduleCatCyclesMk (oneCochain R X) 1 (by simp) (d_oneCochain R X))

/-- The unit class is the class of the unit cochain. -/
lemma cohomologyOne_def :
    cohomologyOne R X = ((cochainComplex _).homologyπ 0).hom
      ((cochainComplex _).moduleCatCyclesMk (oneCochain R X) 1 (by simp) (d_oneCochain R X)) :=
  (rfl)

variable {R X}

/-- The unit cochain, extended along any vertex of a simplex, is still constant at `1`. -/
private lemma cochainsEval_map_oneCochain {n : ℕ} (α : ⦋0⦌ ⟶ ⦋n⦌)
    (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    cochainsEval _ σ (((cochains (𝟙_ (LocalCoefficientSystem.{max v w, v, max v w} R X))).map α).hom
      (((eqToHom (cochainComplex_eq _)).f 0).hom (oneCochain R X))) = (1 : R) :=
  (cochains_map_eval _ α _ σ).trans (by
    rw [cochainsEval_eqToHom_f, cochainComplexEval_oneCochain, Monoidal.tensorUnit_map]
    exact ModuleCat.id_apply _ _)

/-- **The unit cochain is a left unit**: `1 ⌣ b = b` for the left unitor pairing `𝟙 ⊗ K ⟶ K`. -/
lemma oneCochain_cupCochain {q : ℕ} (b : (cochainComplex K).X q) :
    cupCochain (λ_ K).hom 0 q q (zero_add q) (oneCochain R X) b = b := by
  simp only [cupCochain, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply]
  rw [CupPairing.cupBilin_unit_left _ _ (fun n b' ↦ cochains_ext _ fun σ ↦ by
    rw [cochainsEval_cochainsCupPairing_μ_tmul, cochainsEval_map_oneCochain]
    exact (ModuleCat.MonoidalCategory.leftUnitor_hom_apply (1 : R) _).trans (one_smul R _))]
  exact eqToHom_cochainComplex_eq_symm_f_apply K q b

/-- **The unit cochain is a right unit**: `a ⌣ 1 = a` for the right unitor pairing `L ⊗ 𝟙 ⟶ L`. -/
lemma cupCochain_oneCochain {p : ℕ} (a : (cochainComplex L).X p) :
    cupCochain (ρ_ L).hom p 0 p (add_zero p) a (oneCochain R X) = a := by
  simp only [cupCochain, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply]
  rw [CupPairing.cupBilin_unit_right _ _ (fun n a' ↦ cochains_ext _ fun σ ↦ by
    rw [cochainsEval_cochainsCupPairing_μ_tmul, cochainsEval_map_oneCochain]
    exact (ModuleCat.MonoidalCategory.rightUnitor_hom_apply _ (1 : R)).trans (one_smul R _))]
  exact eqToHom_cochainComplex_eq_symm_f_apply L p a

/-- **The unit class is a left unit**: `1 ⌣ β = β` for the left unitor pairing `𝟙 ⊗ K ⟶ K`. -/
theorem cohomologyOne_cup {q : ℕ} (β : K.cohomology q) :
    cup (λ_ K).hom 0 q q (zero_add q) (cohomologyOne R X) β = β :=
  TauCeti.CochainComplex.moduleCatHomologyMap₂_unit_left _ _ _ _ oneCochain_cupCochain β

/-- **The unit class is a right unit**: `α ⌣ 1 = α` for the right unitor pairing `L ⊗ 𝟙 ⟶ L`. -/
theorem cup_cohomologyOne {p : ℕ} (α : L.cohomology p) :
    cup (ρ_ L).hom p 0 p (add_zero p) α (cohomologyOne R X) = α :=
  TauCeti.CochainComplex.moduleCatHomologyMap₂_unit_right _ _ _ _ cupCochain_oneCochain α

end Unit

section GradedComm

variable {μ : L ⊗ K ⟶ P} {μ' : K ⊗ L ⟶ P}

/-- The pairings of cochains inherit the symmetry of the pairings of local systems: if `μ'` is `μ`
up to the braiding, so is the pairing of cochains through `μ'`. -/
private lemma braiding_hom_comp_cochainsCupPairing_μ (hμ : (β_ L K).hom ≫ μ' = μ)
    (n : SimplexCategory) :
    (β_ ((cochains L).obj n) ((cochains K).obj n)).hom ≫ (cochainsCupPairing μ').μ n =
      (cochainsCupPairing μ).μ n := by
  refine ModuleCat.MonoidalCategory.tensor_ext fun a b ↦ cochains_ext _ fun σ ↦ ?_
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.MonoidalCategory.braiding_hom_apply,
    cochainsEval_cochainsCupPairing_μ_tmul, cochainsEval_cochainsCupPairing_μ_tmul, ← hμ,
    NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply]
  -- The braiding of local systems is the braiding of their fibres.
  exact congrArg (μ'.app (initialVertex σ)).hom
    (ModuleCat.MonoidalCategory.braiding_hom_apply (M := L.obj (initialVertex σ))
      (N := K.obj (initialVertex σ)) _ _).symm

/-- **Graded commutativity of the cup product of cochains up to a coboundary**: if `μ'` is `μ` up
to the braiding, then for cocycles `a` of degree `p` and `b` of degree `q`,
`b ⌣ a - (-1)^(pq) a ⌣ b` is a coboundary, the first cup product being taken through `μ'`. -/
lemma cupCochain_sub_zsmul_cupCochain_mem_range (hμ : (β_ L K).hom ≫ μ' = μ) {p q n : ℕ}
    (h : p + q = n) (a : (cochainComplex L).X p) (b : (cochainComplex K).X q)
    (ha : ((cochainComplex L).d p (p + 1)).hom a = 0)
    (hb : ((cochainComplex K).d q (q + 1)).hom b = 0) :
    cupCochain μ' q p n ((add_comm q p).trans h) b a -
        ((-1 : ℤ) ^ (p * q)) • cupCochain μ p q n h a b ∈
      LinearMap.range ((cochainComplex P).d (n - 1) n).hom := by
  -- The identifications of `TauCeti.LocalCoefficientSystem.cochainComplex_eq` are cochain maps.
  have eqToHom_f_d_apply : ∀ {K₁ K₂ : _root_.CochainComplex (ModuleCat.{max v w} R) ℕ}
      (e : K₁ = K₂) (k m : ℕ) (x : K₁.X k),
        ((eqToHom e).f m).hom ((K₁.d k m).hom x) = (K₂.d k m).hom (((eqToHom e).f k).hom x) :=
    fun e k m x ↦ congrArg (fun f ↦ f.hom x) ((eqToHom e).comm k m).symm
  obtain ⟨x, hx⟩ := (cochainsCupPairing μ).cupBilin_sub_zsmul_cupBilin_mem_range
    (cochainsCupPairing μ') (braiding_hom_comp_cochainsCupPairing_μ hμ) h
    (((eqToHom (cochainComplex_eq L)).f p).hom a) (((eqToHom (cochainComplex_eq K)).f q).hom b)
    (by rw [← eqToHom_f_d_apply, ha, map_zero]) (by rw [← eqToHom_f_d_apply, hb, map_zero])
  refine ⟨((eqToHom (cochainComplex_eq P).symm).f (n - 1)).hom x, ?_⟩
  simp only [cupCochain, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply]
  rw [← eqToHom_f_d_apply, hx, map_sub, map_zsmul]

/-- **Graded commutativity of the cup product with values in local systems**: if the pairing
`μ' : K ⊗ L ⟶ P` is `μ : L ⊗ K ⟶ P` up to the braiding, then `β ⌣ α = (-1)^(pq) α ⌣ β` for `α`
of degree `p` and `β` of degree `q`, the first cup product being taken through `μ'`. A
commutative pairing `μ : L ⊗ L ⟶ L`, such as the multiplication of a local system of commutative
algebras, is the case `μ' = μ`. The cochains are related by Steenrod's cup-one product
(`CategoryTheory.CosimplicialObject.CupPairing.cupOne_comp_objD`). -/
theorem cup_gradedComm (hμ : (β_ L K).hom ≫ μ' = μ) {p q n : ℕ} (h : p + q = n)
    (α : L.cohomology p) (β : K.cohomology q) :
    cup μ' q p n ((add_comm q p).trans h) β α = ((-1 : ℤ) ^ (p * q)) • cup μ p q n h α β := by
  rw [cup, cup, ← Int.cast_smul_eq_zsmul R]
  exact TauCeti.CochainComplex.moduleCatHomologyMap₂_comm_of_sub_mem_range (cupCochain μ)
    (d_cupCochain μ) (cupCochain μ') (d_cupCochain μ') (n - 1) h _ (fun a b ha hb ↦ by
      rw [Int.cast_smul_eq_zsmul]
      exact cupCochain_sub_zsmul_cupCochain_mem_range hμ h a b ha hb) α β

end GradedComm

end TauCeti.LocalCoefficientSystem
