/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Relative.FiberHomotopy.Basic
public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Relative.Kunneth

/-!
# The relative homology of a space fibre homotopy trivial over a pair of rank one

Let `(B, S)` be a pair whose relative homology over a commutative ring `k` vanishes outside one
degree `m`, where it is free of rank one on a class `μ`. A cube modulo its boundary is an example,
and so is a space modulo a closed subspace whose complement is an open disc. Let `π : Y → B` be a
space over `B`, and `e` a fibre homotopy equivalence over `B` from the product `B × F` to `Y`. Then
`e` identifies the homology of the fibre `F` with the relative homology of `Y` over `S`, up to the
shift by `m`:

`H_q(F; k) ≃ₗ[k] H_{q+m}(Y, π⁻¹ S; k)`,  `[z] ↦ [e_*(z × c)]`,

for every chain `c` of `B` representing `μ` (`TauCeti.FiberHomotopyEquiv.cubicalHomologyEquiv`,
`TauCeti.FiberHomotopyEquiv.isCubicalRepresentative_cubicalHomologyEquiv`), where the cross product
`z × c` is read in `B × F` after interchanging the factors. Below degree `m` the relative homology
of `Y` over `S` vanishes (`TauCeti.FiberHomotopyEquiv.isZero_cubicalHomology_preimage_of_lt`).

The map of pairs `F × (B, S) ⟶ (Y, π⁻¹ S)` of `e` induces isomorphisms of relative homology
(`TauCeti.FiberHomotopyEquiv.relativeCubicalChainHomotopyEquiv`), and the relative Künneth theorem
(`TauCeti.cubicalHomologyProdLeftEquiv`) identifies the classes `z × μ` with the homology of `F`.

## Main definitions

* `TauCeti.FiberHomotopyEquiv.cubicalHomologyEquiv`: the isomorphism
  `H_q(F; k) ≃ₗ[k] H_{q+m}(Y, π⁻¹ S; k)`.

## Main results

* `TauCeti.FiberHomotopyEquiv.isCubicalRepresentative_cubicalHomologyEquiv`: for a cycle `z` of `F`
  and a chain `c` representing `μ`, the chain `e_*(z × c)` represents the image of `[z]`.
* `TauCeti.FiberHomotopyEquiv.isZero_cubicalHomology_preimage_of_lt`: the relative homology vanishes
  below degree `m`.

## References

* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54 (1951),
  425–505, Chapter II.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §7.1 and §7.2.
-/

public noncomputable section

open CategoryTheory HomologicalComplex Limits

universe u

namespace TauCeti.FiberHomotopyEquiv

variable {B F Y : Type u} [TopologicalSpace B] [TopologicalSpace F] [TopologicalSpace Y]
  {π : C(Y, B)} (e : FiberHomotopyEquiv (ContinuousMap.fst : C(B × F, B)) π) (S : Set B)
  {k : Type u} [CommRing k] {m : ℕ}
  {μ : ((TopPair.ofSubset (X := TopCat.of B) S).cubicalChainComplex k).homology m}
  (hS : ∀ i ≠ m,
    IsZero (((TopPair.ofSubset (X := TopCat.of B) S).cubicalChainComplex k).homology i))
  (hμ : Function.Bijective (LinearMap.toSpanSingleton k _ μ))

/-- `e`, with the fibre factor first. -/
private def fiberFirst : FiberHomotopyEquiv (ContinuousMap.snd : C(F × B, B)) π :=
  (FiberHomotopyEquiv.ofHomeomorph (Homeomorph.prodComm _ _) rfl).trans e

/-- The product `F × (B, S)` is the pair of `F × B` and the preimage of `S`. -/
private def prodLeftIso (F : Type u) [TopologicalSpace F] (S : Set B) :
    (TopPair.ofSubset (X := TopCat.of B) S).prodLeft (TopCat.of F) ≅
      TopPair.ofSubset (X := TopCat.of (F × B)) (ContinuousMap.snd ⁻¹' S) where
  hom := TopPair.ofHom (𝟙 _) (TopCat.ofHom ⟨fun x ↦ ⟨(x.1, x.2.val), x.2.property⟩, by fun_prop⟩)
  inv := TopPair.ofHom (𝟙 _) (TopCat.ofHom ⟨fun x ↦ (x.val.1, ⟨x.val.2, x.property⟩), by fun_prop⟩)
  hom_inv_id := by ext : 2 <;> rfl
  inv_hom_id := by ext : 2 <;> rfl

/-- The map of pairs `F × (B, S) ⟶ (Y, π⁻¹ S)` of `e`. -/
private def pairMap :
    (TopPair.ofSubset (X := TopCat.of B) S).prodLeft (TopCat.of F) ⟶
      TopPair.ofSubset (X := TopCat.of Y) (π ⁻¹' S) :=
  (prodLeftIso F S).hom ≫ (fiberFirst e).preimagePairMap S

/-- On the ambient spaces, the map of pairs is `e` after interchanging the factors. -/
private theorem pairMap_fst :
    (TopPair.Hom.fst (pairMap e S)).hom = e.toFun.comp ContinuousMap.prodSwap := by
  ext1 z
  simp only [pairMap, TopPair.Hom.fst_comp, preimagePairMap_fst]
  -- the isomorphism of pairs is the identity of `F × B`, then `e` acts with the factors swapped
  exact congrArg (fun φ : C(F × B, Y) ↦ φ z) (show (fiberFirst e).toFun = _ by
    rw [fiberFirst, trans_toFun, ofHomeomorph_toFun]; rfl)

/-- The map of pairs induces isomorphisms of relative homology: it is an isomorphism of pairs
followed by the map of pairs of a fibre homotopy equivalence. -/
private theorem isIso_homologyMap_pairMap (k : Type u) [CommRing k] (n : ℕ) :
    IsIso (homologyMap (TopPair.cubicalChainComplexMap k (pairMap e S)) n) := by
  rw [pairMap, TopPair.cubicalChainComplexMap_comp, homologyMap_comp]
  have : IsIso (homologyMap (TopPair.cubicalChainComplexMap k
      ((fiberFirst e).preimagePairMap S)) n) := by
    rw [← relativeCubicalChainHomotopyEquiv_hom]
    infer_instance
  infer_instance

/-- **The relative homology of a space fibre homotopy trivial over a pair of rank one**: if the
relative homology of `(B, S)` is free of rank one on a class `μ` in degree `m` and zero in the other
degrees, a fibre homotopy equivalence `e` over `B` from `B × F` to `Y` gives an isomorphism
`H_q(F; k) ≃ₗ[k] H_{q+m}(Y, π⁻¹ S; k)`, `[z] ↦ [e_*(z × c)]` for a chain `c` representing `μ`
(`TauCeti.FiberHomotopyEquiv.isCubicalRepresentative_cubicalHomologyEquiv`). -/
def cubicalHomologyEquiv (q : ℕ) :
    ((normalizedCubicalChainComplex k).obj (TopCat.of F)).homology q ≃ₗ[k]
      ((TopPair.ofSubset (X := TopCat.of Y) (π ⁻¹' S)).cubicalChainComplex k).homology (q + m) :=
  have := isIso_homologyMap_pairMap e S k (q + m)
  cubicalHomologyProdLeftEquiv (TopCat.of F) hS hμ q ≪≫ₗ
    (asIso (homologyMap (TopPair.cubicalChainComplexMap k (pairMap e S))
      (q + m))).toLinearEquiv

include e S hS hμ in
/-- **The relative homology of a space fibre homotopy trivial over a pair of rank one vanishes below
the degree of the generator**: if `Y` is fibre homotopy equivalent over `B` to a product `B × F`,
and the relative homology of `(B, S)` is free of rank one in degree `m` and zero in the other
degrees, then `Hⱼ(Y, π⁻¹ S; k) = 0` for `j < m`. -/
theorem isZero_cubicalHomology_preimage_of_lt {j : ℕ} (hj : j < m) :
    IsZero (((TopPair.ofSubset (X := TopCat.of Y) (π ⁻¹' S)).cubicalChainComplex k).homology j) :=
  have := isIso_homologyMap_pairMap e S k j
  (isZero_cubicalHomology_prodLeft_of_lt (TopCat.of F) hS hμ hj).of_iso
    (asIso (homologyMap (TopPair.cubicalChainComplexMap k (pairMap e S)) j)).symm

/-- **The isomorphism `H_q(F) ≃ H_{q+m}(Y, π⁻¹ S)` is `e_*(· × c)`**: for a `q`-cycle `z` of `F` and
a chain `c` representing the generator `μ` of the relative homology of `(B, S)`, the chain
`e_*(z × c)`, the push-forward along `e` (with the factors interchanged) of the cross product, is a
relative cycle representing the image of the class of `z`. -/
theorem isCubicalRepresentative_cubicalHomologyEquiv {c : NormalizedCubicalChain B k m}
    (hc : (TopPair.ofSubset (X := TopCat.of B) S).IsCubicalRepresentative k c μ) (q : ℕ)
    (z : ((normalizedCubicalChainComplex k).obj (TopCat.of F)).cycles q) :
    (TopPair.ofSubset (X := TopCat.of Y) (π ⁻¹' S)).IsCubicalRepresentative k
      (NormalizedCubicalChain.map k (e.toFun.comp ContinuousMap.prodSwap) (q + m)
        (NormalizedCubicalChain.crossProduct F B k q m
          (normalizedCubicalChainComplexXEquiv _ q
            (((normalizedCubicalChainComplex k).obj (TopCat.of F)).iCycles q z))
          c))
      (cubicalHomologyEquiv e S hS hμ q
        (((normalizedCubicalChainComplex k).obj (TopCat.of F)).homologyπ q z)) := by
  obtain ⟨w, hcw, hw⟩ := (TopPair.isCubicalRepresentative_iff _ _).1 hc
  -- The class of `z` corresponds to that of `z × c` on `F × (B, S)`.
  have hrep : ((TopPair.ofSubset (X := TopCat.of B) S).prodLeft
      (TopCat.of F)).IsCubicalRepresentative k (NormalizedCubicalChain.crossProduct F B k q m
        (normalizedCubicalChainComplexXEquiv _ q
          (((normalizedCubicalChainComplex k).obj (TopCat.of F)).iCycles q z)) c)
      (cubicalHomologyProdLeftEquiv (TopCat.of F) hS hμ q
        (((normalizedCubicalChainComplex k).obj (TopCat.of F)).homologyπ q z)) := by
    refine (TopPair.isCubicalRepresentative_iff _ _).2 ⟨_, ?_,
      (cubicalHomologyProdLeftEquiv_homologyπ hS hμ hw q z).symm⟩
    exact ((iCycles_cyclesMap_cubicalCrossProductRel_cyclesCross k _ _ rfl z w c hcw.symm).trans
      (congrArg _ (NormalizedCubicalChain.cast_rfl k _))).symm
  -- Push it forward along the map of pairs.
  have h := hrep.map (pairMap e S)
  rw [pairMap_fst] at h
  exact h

end TauCeti.FiberHomotopyEquiv
