/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.CategoryTheory
public import TauCeti.Algebra.Homology.Monoidal.Homology.Kunneth.Projective
public import TauCeti.Algebra.Homology.Monoidal.Homology.Connecting
public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Excision
public import TauCeti.AlgebraicTopology.Singular.Cubical.Kunneth
public import TauCeti.Topology.Category.TopPair
import TauCeti.Algebra.Homology.DerivedCategory.KProjective
import TauCeti.AlgebraicTopology.Singular.HomologyPretheory

/-!
# The relative cubical Eilenberg–Zilber and Künneth theorems

For a space `X` and a topological pair `P = (Y, B)`, the cubical cross product
`N(X) ⊗ N(Y) ⟶ N(X × Y)` carries `N(X) ⊗ N(B)` into `N(X × B)`, so it descends to the **relative
cubical cross product** (`TauCeti.cubicalCrossProductRel`)

`N(X) ⊗ N(Y, B) ⟶ N(X × Y, X × B)`,

on the relative normalized cubical chains of the pair `X × (Y, B) = (X × Y, X × B)`
(`TopPair.prodLeft`). It sends `a ⊗ [b]` to `[a × b]`
(`TauCeti.cubicalCrossProductRel_f_ιTensorObj_tmul`) and is natural in `X` and in maps of pairs
(`TauCeti.cubicalCrossProductRel_naturality`).

The normalized cubical chains are projective, hence flat, so tensoring with `N(X)` preserves the
short exact sequence `N(B) ⟶ N(Y) ⟶ N(Y, B)`. The three cross products form a morphism from this
tensored sequence to the sequence `N(X × B) ⟶ N(X × Y) ⟶ N(X × Y, X × B)` of the product pair
(`TauCeti.cubicalCrossProductShortComplexMap`). The absolute cross products are
quasi-isomorphisms by the cubical Eilenberg–Zilber theorem, so by the five lemma, applied to the
long exact homology sequences, so is the relative one
(`TauCeti.quasiIso_cubicalCrossProductRel`). This is the **relative Eilenberg–Zilber theorem**, with
the pair in the second factor.

Consequently the relative Künneth map
`⨁_{p + q = n} Hₚ(X; k) ⊗ H_q(Y, B; k) ⟶ Hₙ(X × Y, X × B; k)`
(`TauCeti.cubicalHomologyKunnethRel`) is an isomorphism whenever the algebraic Künneth map of the
chain complexes is, for instance over a field (`TauCeti.isIso_cubicalHomologyKunnethRel`), or over
any commutative ring when the relative homology of the pair is projective
(`TauCeti.isIso_cubicalHomologyKunnethRel_of_projective`), as it is for a cube modulo its
boundary. The
connecting morphism of the pair `X × (Y, B)` sends `x × y` to `(-1)ᵖ x × δ y` for `x ∈ Hₚ(X)`
(`TauCeti.homologyCross_comp_homologyMap_cubicalCrossProductRel_comp_cubicalHomologyδ`): the
boundary of a product with a relative class is the product with its boundary.

By naturality, a map of spaces `g` and a map of pairs `f` which induce isomorphisms on homology have
a product `g × f` which does too, over every commutative ring
(`TopPair.isIso_singularHomologyMap_prodLeftMap`). Over a principal ideal domain only finitely many
degrees matter for the homology of the product in degree `m + 1`
(`TopPair.isIso_singularHomologyMap_prodLeftMap_succ`). In particular, for a path-connected space
`X` and a map `g : A → B` inducing isomorphisms on homology in degrees at most `n`, the map
`g × id_X` induces an isomorphism from the kernel of `Hₙ₊₁(A × X) ⟶ Hₙ₊₁(A)` to that of
`Hₙ₊₁(B × X) ⟶ Hₙ₊₁(B)`
(`ContinuousMap.bijOn_ker_singularHomologyMap_prodMap_id`), one degree above those where `g` does.

## Main definitions

* `TauCeti.cubicalCrossProductRel k X P`: the relative cross product
  `N(X) ⊗ N(Y, B) ⟶ N(X × Y, X × B)`.
* `TauCeti.cubicalCrossProductShortComplexMap k X P`: the morphism of short exact sequences given
  by the absolute and relative cross products.
* `TauCeti.cubicalHomologyKunnethRel k X P n`: the relative Künneth map of cubical homology.

## Main results

* `TauCeti.quasiIso_cubicalCrossProductRel`: the relative cross product is a quasi-isomorphism.
* `TauCeti.isIso_cubicalHomologyKunnethRel`: the relative Künneth theorem.
* `TauCeti.isIso_cubicalHomologyKunnethRel_of_projective`: the relative Künneth theorem for a pair
  with projective relative homology, over every commutative ring.
* `TauCeti.homologyCross_comp_homologyMap_cubicalCrossProductRel_comp_cubicalHomologyδ`: the
  connecting morphism of `X × (Y, B)` on a relative cross product.
* `TopPair.isIso_singularHomologyMap_prodLeftMap`,
  `TopPair.isIso_singularHomologyMap_prodLeftMap_succ`: products of homology isomorphisms.
* `ContinuousMap.bijOn_ker_singularHomologyMap_prodMap_id`: the product of a map with the identity
  of a path-connected space, one degree above the range where the map is a homology isomorphism.

## References

* W. S. Massey, *Singular Homology Theory*, GTM 70, Springer, 1980, Chapter VII.
* A. Hatcher, *Algebraic Topology*, Section 3.B, the relative cross product and the relative
  Künneth formula.
* E. H. Spanier, *Algebraic Topology*, Chapter 5, Section 3.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory HomologicalComplex Limits

universe u

namespace TauCeti

variable (k : Type u) [CommRing k] (X : TopCat.{u}) (P : TopPair.{u})

/-- Tensoring on the left with `N(X)` preserves the short exact sequence
`N(B) ⟶ N(Y) ⟶ N(Y, B)` of normalized cubical chains of a pair `(Y, B)`. -/
theorem shortExact_tensorLeftShortComplex_cubicalChainComplexShortComplex :
    (tensorLeftShortComplex ((normalizedCubicalChainComplex k).obj X)
      (P.cubicalChainComplexShortComplex k)).ShortExact :=
  shortExact_tensorLeftShortComplex_of_preservesFiniteLimits _
    (P.shortExact_cubicalChainComplexShortComplex k)

/-- The cross product carries `N(X) ⊗ N(B)` into the chains of `X × B`, which vanish in the
relative chains of `X × (Y, B)`. -/
private theorem cubicalCrossProduct_cokernel_condition :
    (normalizedCubicalChainComplex k).obj X ◁ (normalizedCubicalChainComplex k).map P.map ≫
        cubicalCrossProduct k X P.fst ≫ cokernel.π ((normalizedCubicalChainComplex k).map
          (P.prodLeft X).map) = 0 := by
  have h := cubicalCrossProduct_naturality (R := k) (𝟙 X) P.map
  rw [CategoryTheory.Functor.map_id, id_tensorHom, id_tensorHom] at h
  have hc := cokernel.condition ((normalizedCubicalChainComplex k).map (P.prodLeft X).map)
  exact ((reassoc_of% h) _).trans
    ((congrArg (cubicalCrossProduct k X P.snd ≫ ·) hc).trans Limits.comp_zero)

/-- **The relative cubical cross product** `N(X) ⊗ N(Y, B) ⟶ N(X × Y, X × B)` of a space `X` and
a pair `P = (Y, B)`, induced by the cross product `N(X) ⊗ N(Y) ⟶ N(X × Y)` on the cokernels; it
is characterized by `TauCeti.whiskerLeft_π_cubicalCrossProductRel`. -/
def cubicalCrossProductRel :
    (normalizedCubicalChainComplex k).obj X ⊗ P.cubicalChainComplex k ⟶
      (P.prodLeft X).cubicalChainComplex k :=
  have hS := shortExact_tensorLeftShortComplex_cubicalChainComplexShortComplex k X P
  have := hS.epi_g
  hS.exact.gIsCokernel.desc (CokernelCofork.ofπ _ (cubicalCrossProduct_cokernel_condition k X P))

/-- The relative cross product is induced by the cross product: on `N(X) ⊗ N(Y)` it is the cross
product followed by the projection to the relative chains of `X × (Y, B)`. -/
@[reassoc (attr := simp)]
theorem whiskerLeft_π_cubicalCrossProductRel :
    (normalizedCubicalChainComplex k).obj X ◁ cokernel.π ((normalizedCubicalChainComplex k).map
        P.map) ≫ cubicalCrossProductRel k X P =
      cubicalCrossProduct k X P.fst ≫
        cokernel.π ((normalizedCubicalChainComplex k).map (P.prodLeft X).map) :=
  have hS := shortExact_tensorLeftShortComplex_cubicalChainComplexShortComplex k X P
  have := hS.epi_g
  hS.exact.gIsCokernel.fac _ WalkingParallelPair.one

/-- On the summand of bidegree `(p, q)`, the relative cross product of a chain of `X` and the class
of a chain of `Y` is the class of their cross product. -/
@[reassoc]
theorem whiskerLeft_π_f_ι_cubicalCrossProductRel_f {p q n : ℕ} (h : p + q = n) :
    (((normalizedCubicalChainComplex k).obj X).X p ◁
        (cokernel.π ((normalizedCubicalChainComplex k).map P.map)).f q) ≫
      ιTensorObj ((normalizedCubicalChainComplex k).obj X) (P.cubicalChainComplex k) p q n h ≫
        (cubicalCrossProductRel k X P).f n =
      cubicalCrossProductSummand k X P.fst p q n h ≫
        (cokernel.π ((normalizedCubicalChainComplex k).map (P.prodLeft X).map)).f n := by
  rw [← ι_whiskerLeft_assoc, ← comp_f]
  exact (congrArg (ιTensorObj _ _ p q n h ≫ ·)
    ((congrArg (fun φ ↦ φ.f n) (whiskerLeft_π_cubicalCrossProductRel k X P)).trans
      (comp_f _ _ n))).trans (ι_cubicalCrossProduct_f_assoc (R := k) (X := X) (Y := P.fst) h _)

/-- The relative cross product sends `a ⊗ [b]` to `[a × b]`, reindexed along `p + q = n`, for
normalized chains `a` of `X` and `b` of `Y`. -/
theorem cubicalCrossProductRel_f_ιTensorObj_tmul {p q n : ℕ} (h : p + q = n)
    (a : NormalizedCubicalChain X k p) (b : NormalizedCubicalChain P.fst k q) :
    (cubicalCrossProductRel k X P).f n
        (ιTensorObj ((normalizedCubicalChainComplex k).obj X) (P.cubicalChainComplex k) p q n h
          (a ⊗ₜ (cokernel.π ((normalizedCubicalChainComplex k).map P.map)).f q b)) =
      (cokernel.π ((normalizedCubicalChainComplex k).map (P.prodLeft X).map)).f n
        (NormalizedCubicalChain.cast k h
          (NormalizedCubicalChain.crossProduct X P.fst k p q a b)) := by
  have := ConcreteCategory.congr_hom (whiskerLeft_π_f_ι_cubicalCrossProductRel_f k X P h)
    (a ⊗ₜ b)
  exact this.trans (congrArg _ (cubicalCrossProductSummand_apply k X P.fst p q n h a b))

/-- The relative cross product of a cycle `z` of `X` and a relative cycle `w` of `(Y, B)`, the
class `[b]` of a chain `b` of `Y`, is the relative cycle `[z × b]`, reindexed along `p + q = n`. -/
theorem iCycles_cyclesMap_cubicalCrossProductRel_cyclesCross {p q n : ℕ} (h : p + q = n)
    (z : ((normalizedCubicalChainComplex k).obj X).cycles p)
    (w : (P.cubicalChainComplex k).cycles q) (b : NormalizedCubicalChain P.fst k q)
    (hb : (P.cubicalChainComplex k).iCycles q w =
      (cokernel.π ((normalizedCubicalChainComplex k).map P.map)).f q b) :
    ((P.prodLeft X).cubicalChainComplex k).iCycles n
        ((cyclesMap (cubicalCrossProductRel k X P) n).hom
          ((cyclesCross ((normalizedCubicalChainComplex k).obj X) (P.cubicalChainComplex k)
            p q n h).hom (z ⊗ₜ w))) =
      (cokernel.π ((normalizedCubicalChainComplex k).map (P.prodLeft X).map)).f n
        (NormalizedCubicalChain.cast k h
          (NormalizedCubicalChain.crossProduct X P.fst k p q
            (normalizedCubicalChainComplexXEquiv X p
              (((normalizedCubicalChainComplex k).obj X).iCycles p z)) b)) := by
  rw [moduleCat_iCycles_cyclesMap_apply]
  -- the underlying chain of the tensor product of the cycles `z` and `w`
  have hzw := ConcreteCategory.congr_hom (cyclesCross_iCycles
    ((normalizedCubicalChainComplex k).obj X) (P.cubicalChainComplex k) p q n h) (z ⊗ₜ w)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.MonoidalCategory.tensorHom_tmul, hb] at hzw
  -- `hzw` names the cycles of the tensor product through `HomologicalComplex.tensorObj` and the
  -- goal through the monoidal `tensorObj`, which agree only after unfolding, so it is applied by
  -- transitivity rather than rewriting
  exact (congrArg ((cubicalCrossProductRel k X P).f n).hom hzw).trans
    (cubicalCrossProductRel_f_ιTensorObj_tmul k X P h _ b)

/-- The morphism of short exact sequences from `N(X) ⊗ (N(B) ⟶ N(Y) ⟶ N(Y, B))` to
`N(X × B) ⟶ N(X × Y) ⟶ N(X × Y, X × B)` given by the absolute and relative cross products. -/
def cubicalCrossProductShortComplexMap :
    tensorLeftShortComplex ((normalizedCubicalChainComplex k).obj X)
        (P.cubicalChainComplexShortComplex k) ⟶
      (P.prodLeft X).cubicalChainComplexShortComplex k where
  τ₁ := cubicalCrossProduct k X P.snd
  τ₂ := cubicalCrossProduct k X P.fst
  τ₃ := cubicalCrossProductRel k X P
  comm₁₂ := by
    have h := cubicalCrossProduct_naturality (R := k) (𝟙 X) P.map
    rw [CategoryTheory.Functor.map_id, id_tensorHom, id_tensorHom] at h
    exact h.symm
  comm₂₃ := (whiskerLeft_π_cubicalCrossProductRel k X P).symm

@[simp]
theorem cubicalCrossProductShortComplexMap_τ₁ :
    (cubicalCrossProductShortComplexMap k X P).τ₁ = cubicalCrossProduct k X P.snd :=
  (rfl)

@[simp]
theorem cubicalCrossProductShortComplexMap_τ₂ :
    (cubicalCrossProductShortComplexMap k X P).τ₂ = cubicalCrossProduct k X P.fst :=
  (rfl)

@[simp]
theorem cubicalCrossProductShortComplexMap_τ₃ :
    (cubicalCrossProductShortComplexMap k X P).τ₃ = cubicalCrossProductRel k X P :=
  (rfl)

/-- **Naturality of the relative cross product** in the space and in maps of pairs. -/
@[reassoc]
theorem cubicalCrossProductRel_naturality {X' : TopCat.{u}} {P' : TopPair.{u}} (g : X ⟶ X')
    (f : P ⟶ P') :
    ((normalizedCubicalChainComplex k).map g ⊗ₘ TopPair.cubicalChainComplexMap k f) ≫
        cubicalCrossProductRel k X' P' =
      cubicalCrossProductRel k X P ≫
        TopPair.cubicalChainComplexMap k (TopPair.prodLeftMap f g) := by
  have hS := shortExact_tensorLeftShortComplex_cubicalChainComplexShortComplex k X P
  have : Epi ((normalizedCubicalChainComplex k).obj X ◁
      cokernel.π ((normalizedCubicalChainComplex k).map P.map)) := hS.epi_g
  refine (cancel_epi ((normalizedCubicalChainComplex k).obj X ◁
      cokernel.π ((normalizedCubicalChainComplex k).map P.map))).1 ?_
  have h₁ : (normalizedCubicalChainComplex k).obj X ◁
        cokernel.π ((normalizedCubicalChainComplex k).map P.map) ≫
          ((normalizedCubicalChainComplex k).map g ⊗ₘ TopPair.cubicalChainComplexMap k f) =
      ((normalizedCubicalChainComplex k).map g ⊗ₘ
        (normalizedCubicalChainComplex k).map (TopPair.Hom.fst f)) ≫
          (normalizedCubicalChainComplex k).obj X' ◁
            cokernel.π ((normalizedCubicalChainComplex k).map P'.map) := by
    simp [whiskerLeft_comp_tensorHom, tensorHom_comp_whiskerLeft]
  calc _ = ((normalizedCubicalChainComplex k).map g ⊗ₘ
        (normalizedCubicalChainComplex k).map (TopPair.Hom.fst f)) ≫
          cubicalCrossProduct k X' P'.fst ≫
            cokernel.π ((normalizedCubicalChainComplex k).map (P'.prodLeft X').map) := by
        rw [reassoc_of% h₁, whiskerLeft_π_cubicalCrossProductRel]
    _ = cubicalCrossProduct k X P.fst ≫
          (normalizedCubicalChainComplex k).map (g ⊗ₘ TopPair.Hom.fst f) ≫
            cokernel.π ((normalizedCubicalChainComplex k).map (P'.prodLeft X').map) :=
        cubicalCrossProduct_naturality_assoc _ _ _
    _ = cubicalCrossProduct k X P.fst ≫
          cokernel.π ((normalizedCubicalChainComplex k).map (P.prodLeft X).map) ≫
            TopPair.cubicalChainComplexMap k (TopPair.prodLeftMap f g) :=
        congrArg (cubicalCrossProduct k X P.fst ≫ ·)
          (TopPair.π_cubicalChainComplexMap k (TopPair.prodLeftMap f g)).symm
    _ = _ := (whiskerLeft_π_cubicalCrossProductRel_assoc k X P _).symm

/-- **The relative cubical Eilenberg–Zilber theorem**: the relative cross product
`N(X) ⊗ N(Y, B) ⟶ N(X × Y, X × B)` is a quasi-isomorphism. By the five lemma, this follows from
the absolute Eilenberg–Zilber theorem for `X × B` and `X × Y`. -/
instance quasiIso_cubicalCrossProductRel : QuasiIso (cubicalCrossProductRel k X P) :=
  HomologySequence.quasiIso_τ₃ (cubicalCrossProductShortComplexMap k X P)
    (shortExact_tensorLeftShortComplex_cubicalChainComplexShortComplex k X P)
    ((P.prodLeft X).shortExact_cubicalChainComplexShortComplex k)
    (inferInstanceAs (QuasiIso (cubicalCrossProduct k X P.snd)))
    (inferInstanceAs (QuasiIso (cubicalCrossProduct k X P.fst)))

/-- **The relative Künneth map of cubical homology**,
`⨁_{p + q = n} Hₚ(X; k) ⊗ H_q(Y, B; k) ⟶ Hₙ(X × Y, X × B; k)`: the algebraic Künneth map of the
chain complexes `N(X)` and `N(Y, B)` followed by the map induced by the relative cross product. -/
def cubicalHomologyKunnethRel (n : ℕ) :
    GradedObject.Monoidal.tensorObj
        (fun p ↦ ((normalizedCubicalChainComplex k).obj X).homology p)
        (fun q ↦ (P.cubicalChainComplex k).homology q) n ⟶
      ((P.prodLeft X).cubicalChainComplex k).homology n :=
  homologyKunneth ((normalizedCubicalChainComplex k).obj X) (P.cubicalChainComplex k) n ≫
    homologyMap (cubicalCrossProductRel k X P) n

/-- The relative Künneth map is the algebraic Künneth map followed by the map induced by the
relative cross product. -/
theorem cubicalHomologyKunnethRel_def (n : ℕ) :
    cubicalHomologyKunnethRel k X P n =
      homologyKunneth ((normalizedCubicalChainComplex k).obj X) (P.cubicalChainComplex k) n ≫
        homologyMap (cubicalCrossProductRel k X P) n :=
  (rfl)

/-- The relative Künneth map restricts to the homology cross product followed by the map induced
by the relative cross product on each summand. -/
@[reassoc (attr := simp)]
theorem ι_cubicalHomologyKunnethRel (p q n : ℕ) (h : p + q = n) :
    GradedObject.Monoidal.ιTensorObj
        (fun p ↦ ((normalizedCubicalChainComplex k).obj X).homology p)
        (fun q ↦ (P.cubicalChainComplex k).homology q) p q n h ≫
      cubicalHomologyKunnethRel k X P n =
      homologyCross ((normalizedCubicalChainComplex k).obj X) (P.cubicalChainComplex k) p q n h ≫
        homologyMap (cubicalCrossProductRel k X P) n := by
  rw [cubicalHomologyKunnethRel_def, ← Category.assoc, ι_homologyKunneth]

/-- **Naturality of the relative Künneth map** in the space and in maps of pairs. -/
@[reassoc]
theorem cubicalHomologyKunnethRel_naturality {X' : TopCat.{u}} {P' : TopPair.{u}} (g : X ⟶ X')
    (f : P ⟶ P') (n : ℕ) :
    GradedObject.Monoidal.tensorHom
        (fun p ↦ homologyMap ((normalizedCubicalChainComplex k).map g) p)
        (fun q ↦ homologyMap (TopPair.cubicalChainComplexMap k f) q) n ≫
      cubicalHomologyKunnethRel k X' P' n =
      cubicalHomologyKunnethRel k X P n ≫
        homologyMap (TopPair.cubicalChainComplexMap k (TopPair.prodLeftMap f g)) n := by
  have h := congrArg (homologyMap · n) (cubicalCrossProductRel_naturality k X P g f)
  simp only [homologyMap_comp] at h
  simp only [cubicalHomologyKunnethRel_def, homologyKunneth_naturality_assoc, Category.assoc]
  exact congrArg (homologyKunneth _ _ n ≫ ·) h

/-- **The relative Künneth theorem for cubical homology**: if the cycles of `N(X)` and `N(Y, B)`
split off their terms and their homology splits off the cycles, the relative Künneth map
`⨁_{p + q = n} Hₚ(X; k) ⊗ H_q(Y, B; k) ⟶ Hₙ(X × Y, X × B; k)` is an isomorphism. -/
theorem isIso_cubicalHomologyKunnethRel
    [∀ p, IsSplitMono (((normalizedCubicalChainComplex k).obj X).iCycles p)]
    [∀ p, IsSplitEpi (((normalizedCubicalChainComplex k).obj X).homologyπ p)]
    [∀ q, IsSplitMono ((P.cubicalChainComplex k).iCycles q)]
    [∀ q, IsSplitEpi ((P.cubicalChainComplex k).homologyπ q)] (n : ℕ) :
    IsIso (cubicalHomologyKunnethRel k X P n) := by
  rw [cubicalHomologyKunnethRel_def]
  infer_instance

/-- **The relative Künneth theorem over a semisimple ring**, for instance a field:
`⨁_{p + q = n} Hₚ(X; k) ⊗ H_q(Y, B; k) ≅ Hₙ(X × Y, X × B; k)`. -/
instance isIso_cubicalHomologyKunnethRel_of_isSemisimpleRing [IsSemisimpleRing k] (n : ℕ) :
    IsIso (cubicalHomologyKunnethRel k X P n) :=
  isIso_cubicalHomologyKunnethRel k X P n

/-- **The relative Künneth theorem for a pair with projective relative homology**: if the relative
cubical homology modules of `P = (Y, B)` are projective, for instance free, then for every space
`X` the relative Künneth map `⨁_{p + q = n} Hₚ(X; k) ⊗ H_q(Y, B; k) ⟶ Hₙ(X × Y, X × B; k)` is an
isomorphism, over every commutative ring `k` and with no condition on `X`. -/
theorem isIso_cubicalHomologyKunnethRel_of_projective
    [∀ q, Module.Projective k ((P.cubicalChainComplex k).homology q)] (n : ℕ) :
    IsIso (cubicalHomologyKunnethRel k X P n) := by
  have := isIso_homologyKunneth_of_projective_right (P.cubicalChainComplex k)
    ((normalizedCubicalChainComplex k).obj X) n
  rw [cubicalHomologyKunnethRel_def]
  infer_instance

/-- **The connecting morphism on a relative cross product**: the connecting morphism
`Hₙ(X × Y, X × B) ⟶ Hₙ₋₁(X × B)` of the pair `X × (Y, B)` sends the relative cross product
`x × y` of `x ∈ Hₚ(X)` and `y ∈ H_q(Y, B)` to `(-1)ᵖ x × δ y`, where `δ y ∈ H_{q-1}(B)` is the
connecting morphism of `(Y, B)`. -/
theorem homologyCross_comp_homologyMap_cubicalCrossProductRel_comp_cubicalHomologyδ
    {p q q' n n' : ℕ} (hq : q' + 1 = q) (h : p + q = n) (h' : p + q' = n') :
    homologyCross ((normalizedCubicalChainComplex k).obj X) (P.cubicalChainComplex k) p q n h ≫
        homologyMap (cubicalCrossProductRel k X P) n ≫
          (P.prodLeft X).cubicalHomologyδ k n n' (by omega) =
      ((-1 : ℤ) ^ p) • ((((normalizedCubicalChainComplex k).obj X).homology p ◁
          P.cubicalHomologyδ k q q' hq) ≫
        homologyCross ((normalizedCubicalChainComplex k).obj X)
          ((normalizedCubicalChainComplex k).obj P.snd) p q' n' h') ≫
          homologyMap (cubicalCrossProduct k X P.snd) n' := by
  have hS := shortExact_tensorLeftShortComplex_cubicalChainComplexShortComplex k X P
  have hδ := HomologySequence.δ_naturality (cubicalCrossProductShortComplexMap k X P) hS
    ((P.prodLeft X).shortExact_cubicalChainComplexShortComplex k) n n' (by simp; omega)
  rw [TopPair.cubicalHomologyδ_def k (P.prodLeft X) n n' (by omega),
    TopPair.cubicalHomologyδ_def k P q q' hq]
  refine (congrArg (_ ≫ ·) hδ.symm).trans ?_
  have : (tensorLeft (((normalizedCubicalChainComplex k).obj X).cycles p)).PreservesEpimorphisms :=
    Functor.preservesEpimorphisms_of_isLeftAdjoint _
  rw [← Category.assoc, homologyCross_comp_δ _ (P.shortExact_cubicalChainComplexShortComplex k) hS
    (q' := q') hq h h']
  rw [cubicalCrossProductShortComplexMap_τ₁, ComplexShape.ε_down_ℕ, Preadditive.zsmul_comp]
  push_cast
  simp only [Category.assoc]

end TauCeti

namespace TopPair

open TauCeti

variable (k : Type u) [CommRing k] {X X' : TopCat.{u}} {P P' : TopPair.{u}} (g : X ⟶ X')
  (f : P ⟶ P')

/-- By the relative Eilenberg–Zilber theorem, a product of a map of spaces and a map of pairs
induces an isomorphism on singular homology when the tensor product of the maps on normalized
cubical chains does. -/
private theorem isIso_singularHomologyMap_prodLeftMap_of_tensorHom {n : ℕ}
    (h : IsIso (homologyMap ((normalizedCubicalChainComplex k).map g ⊗ₘ
      TopPair.cubicalChainComplexMap k f) n)) :
    IsIso (TopPair.singularHomologyMap (prodLeftMap f g) (ModuleCat.of k k) n) := by
  have hn := congrArg (homologyMap · n) (cubicalCrossProductRel_naturality k X P g f)
  simp only [homologyMap_comp] at hn
  have : IsIso (homologyMap (cubicalChainComplexMap k (prodLeftMap f g)) n) :=
    IsIso.of_isIso_fac_left hn.symm
  rw [homologyMap_cubicalChainComplexMap_eq] at this
  exact (isIso_comp_right_iff _ _).1 ((isIso_comp_left_iff _ _).1 this)

/-- A map inducing an isomorphism on singular homology induces one on normalized cubical
homology. -/
private theorem isIso_homologyMap_normalizedCubicalChainComplex_map {n : ℕ}
    (hg : IsIso (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) n).obj
      (ModuleCat.of k k)).map g)) :
    IsIso (homologyMap ((normalizedCubicalChainComplex k).map g) n) := by
  -- `hg` is about the same map: `singularChains k` is the singular chain complex functor
  have : IsIso (homologyMap ((singularChains k).map g) n) := hg
  exact IsIso.of_isIso_fac_left
    (TauCeti.singularCubicalHomologyIso_hom_naturality (k := k) g n).symm

/-- A map of pairs inducing an isomorphism on relative singular homology induces one on relative
cubical homology. -/
private theorem isIso_homologyMap_cubicalChainComplexMap {n : ℕ}
    (hf : IsIso (TopPair.singularHomologyMap f (ModuleCat.of k k) n)) :
    IsIso (homologyMap (cubicalChainComplexMap k f) n) := by
  rw [homologyMap_cubicalChainComplexMap_eq]
  infer_instance

/-- **Products of homology isomorphisms**: if a map of spaces `g : X ⟶ X'` and a map of pairs
`f : (Y, B) ⟶ (Y', B')` induce isomorphisms on singular homology with coefficients in a commutative
ring in every degree, then so does `g × f : X × (Y, B) ⟶ X' × (Y', B')`. -/
theorem isIso_singularHomologyMap_prodLeftMap
    (hg : ∀ n, IsIso (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) n).obj
      (ModuleCat.of k k)).map g))
    (hf : ∀ n, IsIso (TopPair.singularHomologyMap f (ModuleCat.of k k) n)) (n : ℕ) :
    IsIso (TopPair.singularHomologyMap (prodLeftMap f g) (ModuleCat.of k k) n) := by
  refine isIso_singularHomologyMap_prodLeftMap_of_tensorHom k g f ?_
  -- Quasi-isomorphisms of the complexes of cubical chains, which are projective, are homotopy
  -- equivalences, so their tensor product is one.
  have : QuasiIso ((normalizedCubicalChainComplex k).map g) :=
    (quasiIso_iff _).2 fun n ↦ (quasiIsoAt_iff_isIso_homologyMap _ _).2
      (isIso_homologyMap_normalizedCubicalChainComplex_map k g (hg n))
  have : QuasiIso (cubicalChainComplexMap k f) :=
    (quasiIso_iff _).2 fun n ↦ (quasiIsoAt_iff_isIso_homologyMap _ _).2
      (isIso_homologyMap_cubicalChainComplexMap k f (hf n))
  have h := (HomotopyEquiv.mapBifunctor (curriedTensor (ModuleCat.{u} k)) (ComplexShape.down ℕ)
    (.ofQuasiIsoOfProjective ((normalizedCubicalChainComplex k).map g))
    (.ofQuasiIsoOfProjective (cubicalChainComplexMap k f))).quasiIso_hom
  rw [HomotopyEquiv.mapBifunctor_hom, HomotopyEquiv.ofQuasiIsoOfProjective_hom,
    HomotopyEquiv.ofQuasiIsoOfProjective_hom, ← tensorHom_eq_mapBifunctorMap] at h
  exact (quasiIsoAt_iff_isIso_homologyMap _ _).1 (h.quasiIsoAt n)

/-- **Products of homology isomorphisms in a range**, over a principal ideal domain: a product
`g × f : X × (Y, B) ⟶ X' × (Y', B')` induces an isomorphism on `Hₘ₊₁` when, for all `p` and `q` with
`p + q = m` or `p + q = m + 1`, either `Hₚ(g)` and `H_q(f)` are isomorphisms or `H_q(Y, B)` and
`H_q(Y', B')` vanish. -/
theorem isIso_singularHomologyMap_prodLeftMap_succ [IsDomain k] [IsPrincipalIdealRing k] {m : ℕ}
    (h : ∀ p q, p + q = m ∨ p + q = m + 1 →
      IsIso (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) p).obj
        (ModuleCat.of k k)).map g) ∧
      IsIso (TopPair.singularHomologyMap f (ModuleCat.of k k) q) ∨
      IsZero (P.singularHomology (ModuleCat.of k k) q) ∧
        IsZero (P'.singularHomology (ModuleCat.of k k) q)) :
    IsIso (TopPair.singularHomologyMap (prodLeftMap f g) (ModuleCat.of k k) (m + 1)) := by
  refine isIso_singularHomologyMap_prodLeftMap_of_tensorHom k g f ?_
  have key := isIso_homologyMap_tensorHom_succ ((normalizedCubicalChainComplex k).map g)
    (cubicalChainComplexMap k f) m fun p q hpq ↦ ?_
  · exact key
  exact (h p q hpq).imp
    (fun h ↦ ⟨isIso_homologyMap_normalizedCubicalChainComplex_map k g h.1,
      isIso_homologyMap_cubicalChainComplexMap k f h.2⟩)
    fun h ↦ ⟨h.1.of_iso (singularCubicalHomologyIso k P q).symm,
      h.2.of_iso (singularCubicalHomologyIso k P' q).symm⟩

end TopPair

namespace ContinuousMap

open TauCeti

variable (k : Type u) [CommRing k] {A B X : Type u} [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace X]

/-- The homology of `A × X` splits off that of `A`: for a point `x₀` of `X`, every class of
`Hₙ(A × (X, x₀))` comes from a unique class of `Hₙ(A × X)` which vanishes in `Hₙ(A)`. -/
private theorem existsUnique_singularHomologyπ_eq (x₀ : X) (n : ℕ)
    (e : (((TopPair.ofSubset (X := .of X) {x₀}).prodLeft (.of A)).singularHomology
      (ModuleCat.of k k) n : ModuleCat.{u} k)) :
    ∃! c, singularHomologyMap k n (.fst : C(A × X, A)) c = 0 ∧
      ((TopPair.ofSubset (X := .of X) {x₀}).prodLeft (.of A)).singularHomologyπ
        (ModuleCat.of k k) n c = e := by
  let Q := (TopPair.ofSubset (X := .of X) {x₀}).prodLeft (.of A)
  -- the retraction of `A × X` onto `A × {x₀}` is the projection to `A` followed by the inverse of
  -- the projection `A × {x₀} → A`
  let s : C(A, A × ({x₀} : Set X)) := .prodMk (.id A) (.const A ⟨x₀, rfl⟩)
  let r : Q.fst ⟶ Q.snd := TopCat.ofHom (s.comp .fst)
  have hr : Q.map ≫ r = 𝟙 _ :=
    TopCat.ext fun p ↦ Prod.ext rfl (Subsingleton.elim (α := ({x₀} : Set X)) _ _)
  let σ := TopPair.singularHomologySplittingOfRetraction (ModuleCat.of k k) r hr n
  have hσr (c) : σ.r c = singularHomologyMap k n (s.comp .fst) c :=
    ConcreteCategory.congr_hom
      (TopPair.singularHomologySplittingOfRetraction_r (ModuleCat.of k k) r hr n) c
  have hσ (c) : σ.r c = singularHomologyMap k n s (singularHomologyMap k n .fst c) :=
    (hσr c).trans (singularHomologyMap_comp s .fst c)
  have hσ' (c) : singularHomologyMap k n .fst c = singularHomologyMap k n .fst (σ.r c) :=
    (singularHomologyMap_comp (.fst : C(A × ({x₀} : Set X), A)) (s.comp .fst) c).trans
      (congrArg _ (hσr c).symm)
  refine ⟨σ.s e, ⟨?_, ConcreteCategory.congr_hom σ.s_g e⟩, fun c ⟨h₁, h₂⟩ ↦ ?_⟩
  · exact (hσ' _).trans ((congrArg _ (ConcreteCategory.congr_hom σ.s_r e)).trans (map_zero _))
  · -- `c` is the sum of its components `σ.r c = 0` and `σ.s e`
    have h₀ : σ.r c = 0 := (hσ c).trans ((congrArg _ h₁).trans (map_zero _))
    have h : ((AlgebraicTopology.singularHomologyFunctor _ n).obj (ModuleCat.of k k)).map Q.map
        (σ.r c) +
        σ.s (Q.singularHomologyπ (ModuleCat.of k k) n c) = c := ConcreteCategory.congr_hom σ.id c
    rw [h₀, map_zero, zero_add] at h
    exact h.symm.trans (congrArg σ.s h₂)

/-- Let `X` be a path-connected space and let `g : A → B` be a continuous map inducing isomorphisms
on `Hₚ` for `p ≤ n`, with coefficients in a principal ideal domain. Then `g × id_X` restricts to a
bijection from the kernel of `Hₙ₊₁(A × X) ⟶ Hₙ₊₁(A)` to the kernel of `Hₙ₊₁(B × X) ⟶ Hₙ₊₁(B)`. -/
theorem bijOn_ker_singularHomologyMap_prodMap_id [IsDomain k] [IsPrincipalIdealRing k]
    [PathConnectedSpace X] (g : C(A, B)) {n : ℕ}
    (hg : ∀ p ≤ n, Function.Bijective (singularHomologyMap k p g)) :
    Set.BijOn (singularHomologyMap k (n + 1) (g.prodMap (.id X)))
      (singularHomologyMap k (n + 1) (.fst : C(A × X, A))).ker
      (singularHomologyMap k (n + 1) (.fst : C(B × X, B))).ker := by
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  let P : TopPair.{u} := .ofSubset (X := .of X) {x₀}
  let G := TopPair.singularHomologyMap (TopPair.prodLeftMap (𝟙 P) (TopCat.ofHom g))
    (ModuleCat.of k k) (n + 1)
  have hG : Function.Bijective G := by
    have : PathConnectedSpace P.fst := ‹PathConnectedSpace X›
    have : Nonempty P.snd := ⟨(⟨x₀, rfl⟩ : ({x₀} : Set X))⟩
    have h₀ := P.isZero_singularHomology_zero (ModuleCat.of k k)
    refine (ConcreteCategory.isIso_iff_bijective _).1
      (TopPair.isIso_singularHomologyMap_prodLeftMap_succ k (TopCat.ofHom g) (𝟙 P) fun p i hpi ↦ ?_)
    obtain rfl | hi := eq_or_ne i 0
    · exact .inr ⟨h₀, h₀⟩
    · refine .inl ⟨(ConcreteCategory.isIso_iff_bijective _).2 (hg p (by omega)), ?_⟩
      rw [TopPair.singularHomologyMap_id]
      infer_instance
  have hπ (c) : G ((P.prodLeft (.of A)).singularHomologyπ (ModuleCat.of k k) (n + 1) c) =
      (P.prodLeft (.of B)).singularHomologyπ (ModuleCat.of k k) (n + 1)
        (singularHomologyMap k (n + 1) (g.prodMap (.id X)) c) :=
    (ConcreteCategory.congr_hom (TopPair.singularHomologyπ_naturality
      (TopPair.prodLeftMap (𝟙 P) (TopCat.ofHom g)) (ModuleCat.of k k) (n + 1)) c).symm
  have hfst (c) (hc : singularHomologyMap k (n + 1) (.fst : C(A × X, A)) c = 0) :
      singularHomologyMap k (n + 1) .fst
        (singularHomologyMap k (n + 1) (g.prodMap (.id X)) c) = 0 := by
    rw [← singularHomologyMap_comp, show ContinuousMap.fst.comp (g.prodMap (.id X)) = g.comp .fst
      from rfl, singularHomologyMap_comp, hc, map_zero]
  refine ⟨hfst, fun c hc c' hc' h ↦ ?_, fun d hd ↦ ?_⟩
  · refine (existsUnique_singularHomologyπ_eq k x₀ (n + 1) _).unique ⟨hc, rfl⟩ ⟨hc', hG.1 ?_⟩
    exact (hπ c').trans ((congrArg _ h.symm).trans (hπ c).symm)
  · obtain ⟨e, he⟩ := hG.2 ((P.prodLeft (.of B)).singularHomologyπ (ModuleCat.of k k) (n + 1) d)
    obtain ⟨c, ⟨hc, rfl⟩, -⟩ := existsUnique_singularHomologyπ_eq k x₀ (n + 1) e
    exact ⟨c, hc, (existsUnique_singularHomologyπ_eq k x₀ (n + 1) _).unique
      ⟨hfst c hc, (hπ c).symm.trans he⟩ ⟨hd, rfl⟩⟩

end ContinuousMap
