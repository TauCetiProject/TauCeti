/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.FaceGluing
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Cubical
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Prod
import TauCeti.Algebra.Category.ModuleCat.SpanSingleton
import TauCeti.Algebra.Module.Equiv.SpanSingleton

/-!
# Twisting chain systems with representing cells are determined up to units

Let `S` be a twisting chain system on spaces `M x y` with composition maps
`M x y × M y z → M x z`, and `C` a cell chain system over `S` on cells `U x` with composition maps
`κ x y : M x y × U y → U x`. In Morse theory `M x y` is a compactified trajectory space and `U x` a
compactified unstable manifold (a Latour cell). Suppose that `S` represents classes
`μ x y ∈ H(M x y, ∂ M x y; k)` and `C` represents fundamental classes `ν x ∈ H(U x, ∂ U x; k)`, with
coefficients in a commutative ring `k`. This file shows that `μ` is determined up to units of `k`
attached to the generators: if `S'`, `C'`, `μ'`, `ν'` are other such data, there are units `u x`
with `ν' x = (u x)⁻¹ • ν x` and `μ' x y = ((u x)⁻¹ * u y) • μ x y`
(`TauCeti.CellChainSystem.IsRepresenting.exists_units_smul_eq`). So `S'` represents the same classes
as the gauge transformation of `S` by `u` (`TauCeti.TwistingChainSystem.gauge`).

The proof compares the two systems at the interior points of the faces `M x y × U y` of `∂ U x`. The
boundary of the chain of `U x` is the sum of the face chains, and near an interior point `a` of the
face of `y` only the face chain of `y` contributes. So in the local homology
`H(∂ U x, ∂ U x ∖ {a}; k)` the cross product `μ x y × ν y`, pushed forward along `κ x y`, is the
image of `∂ ν x`
(`TauCeti.CellChainSystem.IsRepresenting.homologyMap_cubicalHomologyKunnethPair_eq`).
This is the hypothesis under which `TauCeti.CellChainSystem.exists_isRepresenting_of_faces`
constructs representing cell chain systems, and it is therefore also necessary. Since `∂ ν x`
generates the local homology, a copy of `k`, the relation determines the local classes of `μ x y`
from `ν x` and `ν y`; and the fundamental classes `ν x` of cells with connected interior are
determined up to units (`TauCeti.IsFundamentalClassRel.exists_units_smul_eq`).

## Main results

* `TauCeti.IsRepresentingChain.isCubicalRepresentative_of_cubicalChainDifferential_eq_sum`: if the
  boundary of a chain representing `ν` is a sum of face chains, each face chain represents the local
  image of `∂ ν` at the points off the other faces.
* `TauCeti.CellChainSystem.IsRepresenting.homologyMap_cubicalHomologyKunnethPair_eq`: the face
  condition holds for every representing cell chain system.
* `TauCeti.CellChainSystem.IsRepresenting.exists_units_smul_eq`: the classes of a twisting chain
  system carrying a cell chain system of fundamental classes are determined up to units.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §5.2 (the orientations of the
  trajectory spaces, relation (5.11) and Proposition 5.2.8) and Chapter 7 (the Latour cells).
-/

public section

noncomputable section

open CategoryTheory Limits Module Set Topology MonoidalCategory TopPair HomologicalComplex
open scoped TensorProduct

universe u

namespace TauCeti

variable {k : Type u} [CommRing k]

/-- **The face chains of a relative cycle represent its boundary class.** Let `a` represent a class
`ν` of `Hₙ(X, A; k)`, and let its boundary be the sum of chains `cᵢ` of `A`, each supported in a set
`Fᵢ` (a face of `A`). At a point `p` of `A` lying in no face `Fⱼ`, `j ≠ i`, the chain `cᵢ`
represents the image of `∂ ν` in the local homology `Hₘ(A, A ∖ {p}; k)`.

Conversely, a sum of face chains representing the local images of `∂ ν` on dense face interiors
represents `∂ ν` (`TauCeti.isRepresentingCycle_map_sum`). -/
theorem IsRepresentingChain.isCubicalRepresentative_of_cubicalChainDifferential_eq_sum
    {X : TopCat.{u}} {A : Set X} {n m : ℕ} (hmn : m + 1 = n)
    {ν : ((TopPair.ofSubset A).cubicalChainComplex k).homology n}
    {a : normalizedCubicalChainAlgebra X k} (ha : IsRepresentingChain a ν)
    {ι : Type*} [Fintype ι] (c : ι → NormalizedCubicalChain (TopPair.ofSubset A).snd k m)
    (hac : cubicalChainDifferential X k a = cubicalChainLof X k m
      (NormalizedCubicalChain.map k (ContinuousMap.subtypeVal A) m (∑ i, c i)))
    {F : ι → Set (TopPair.ofSubset A).snd}
    (hcF : ∀ i, c i ∈ NormalizedCubicalChain.supportedIn k (F i) m)
    {i : ι} {p : (TopPair.ofSubset A).snd} (hp : ∀ j ≠ i, p ∉ F j) :
    (TopPair.ofSubset ({p}ᶜ : Set (TopPair.ofSubset A).snd)).IsCubicalRepresentative k (c i)
      ((homologyMap (cokernel.π ((normalizedCubicalChainComplex k).map
        (TopPair.ofSubset ({p}ᶜ : Set (TopPair.ofSubset A).snd)).map)) m).hom
          (((TopPair.ofSubset A).cubicalHomologyδ k n m hmn).hom ν)) := by
  classical
  subst hmn
  obtain ⟨s, rfl, hs⟩ := (isRepresentingChain_iff _ _).1 ha
  -- The sum of the faces is a cycle `w` of `A`, since its image in `X` is a boundary.
  have hcyc : cubicalChainDifferential A k (cubicalChainLof _ k _ (∑ i, c i)) = 0 := by
    refine cubicalChainSumMap_injective (f := ContinuousMap.subtypeVal A) Subtype.val_injective ?_
    rw [map_zero, ← cubicalChainDifferential_cubicalChainSumMap, cubicalChainSumMap_lof, ← hac,
      cubicalChainDifferential_cubicalChainDifferential]
  obtain ⟨w, hw⟩ := exists_iCycles_eq_of_cubicalChainDifferential_lof_eq_zero _ hcyc
  -- So the boundary class of `ν` is the class of `w`.
  have hδ := hs.cubicalHomologyδ_eq w (by
    rw [cubicalChainDifferential_lof_succ] at hac
    exact (congrArg _ hw).trans (DirectSum.of_injective m hac).symm)
  rw [hδ]
  -- Off `p`, the cycle `w` differs from `cᵢ` by the chains of the other faces.
  refine IsCubicalRepresentative.of_sub_mem_range (c' := ∑ j, c j)
    ((TopPair.isCubicalRepresentative_iff _ _).2
      ⟨(cyclesMap (cokernel.π ((normalizedCubicalChainComplex k).map
        (TopPair.ofSubset ({p}ᶜ : Set (TopPair.ofSubset A).snd)).map)) m).hom w,
        (congrArg _ hw.symm).trans (moduleCat_iCycles_cyclesMap_apply _ _ _ w).symm,
        (moduleCat_homologyMap_homologyπ _ _ w).symm⟩) ?_
  refine (NormalizedCubicalChain.supportedIn_def k _ m).le ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), sub_add_cancel_left]
  refine Submodule.neg_mem _ (Submodule.sum_mem _ fun j hj ↦ ?_)
  exact NormalizedCubicalChain.supportedIn_mono k
    (Set.subset_compl_singleton_iff.2 (hp j (Finset.ne_of_mem_erase hj))) m (hcF j)

/-- **A relative class is detected by its cross products near a face point.** Let `μ₁` and `μ₁'` be
classes of `Hₚ(X₁, X₁ ∖ j₁(N₁); k)`, where `N₁` is a `p`-manifold, let `μ₂` be a class of
`H_q(X₂, X₂ ∖ j₂(N₂); k)`, and let `g : X₁ × X₂ → Y` be a face map into a manifold of dimension
`n = p + q`, injective on `N₁ × N₂` and carrying the boundary of the product off
`a = g (j₁ r.1, j₂ r.2)`. If the cross product `μ₁ × μ₂`, carried by `g`, generates the local
homology of `Y` at `a`, and the cross product `μ₁' × μ₂` is carried to `c` times that generator,
then the image of `μ₁'` in the local homology of `X₁` at `j₁ r.1` is `c` times that of `μ₁`. -/
private theorem localHomologyRestriction_eq_smul_of_cross_eq_smul
    {X₁ X₂ : TopCat.{u}} [T1Space X₁] {N₁ N₂ : Type u} [TopologicalSpace N₁] {j₁ : N₁ → X₁}
    {j₂ : N₂ → X₂} (hj₁ : IsOpenEmbedding j₁)
    {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [ChartedSpace F N₁] {Y : Type u} [TopologicalSpace Y] {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [T1Space Y] [ChartedSpace E Y] {p q n : ℕ}
    (hp : finrank ℝ F = p) (hpq : p + q = n) (hE : finrank ℝ E = n)
    {μ₁ μ₁' : ((TopPair.ofSubset (range j₁)ᶜ).cubicalChainComplex k).homology p}
    {μ₂ : ((TopPair.ofSubset (range j₂)ᶜ).cubicalChainComplex k).homology q}
    (g : C(X₁ × X₂, Y)) (hg : Function.Injective fun r : N₁ × N₂ ↦ g (j₁ r.1, j₂ r.2))
    (r : N₁ × N₂)
    (h : MapsTo (TopCat.ofHom (X := ↑((TopPair.ofSubset (range j₁)ᶜ).fst ⊗
        (TopPair.ofSubset (range j₂)ᶜ).fst)) g)
      ((TopPair.ofSubset (range j₁)ᶜ).prodSubspace (TopPair.ofSubset (range j₂)ᶜ))
      {g (j₁ r.1, j₂ r.2)}ᶜ)
    (hμ : (k ∙ (homologyMap (cubicalChainComplexMap k (ofSubsetMap _ h)) n).hom
        ((homologyMap ((TopPair.ofSubset (range j₁)ᶜ).cubicalChainComplexProdComparison k
          (TopPair.ofSubset (range j₂)ᶜ)) n).hom
          ((GradedObject.Monoidal.ιTensorObj _ _ p q n hpq ≫
            cubicalHomologyKunnethPair k _ _ n).hom (μ₁ ⊗ₜ μ₂)))) = ⊤)
    {c : k} (hc : (homologyMap (cubicalChainComplexMap k (ofSubsetMap _ h)) n).hom
        ((homologyMap ((TopPair.ofSubset (range j₁)ᶜ).cubicalChainComplexProdComparison k
          (TopPair.ofSubset (range j₂)ᶜ)) n).hom
          ((GradedObject.Monoidal.ιTensorObj _ _ p q n hpq ≫
            cubicalHomologyKunnethPair k _ _ n).hom (μ₁' ⊗ₜ μ₂))) =
      c • (homologyMap (cubicalChainComplexMap k (ofSubsetMap _ h)) n).hom
        ((homologyMap ((TopPair.ofSubset (range j₁)ᶜ).cubicalChainComplexProdComparison k
          (TopPair.ofSubset (range j₂)ᶜ)) n).hom
          ((GradedObject.Monoidal.ιTensorObj _ _ p q n hpq ≫
            cubicalHomologyKunnethPair k _ _ n).hom (μ₁ ⊗ₜ μ₂)))) :
    localHomologyRestriction (ModuleCat.of k k) (singleton_subset_iff.2 (mem_range_self r.1)) p
        ((TopPair.singularCubicalHomologyIso k (TopPair.ofSubset (range j₁)ᶜ) p).inv.hom μ₁') =
      c • localHomologyRestriction (ModuleCat.of k k)
        (singleton_subset_iff.2 (mem_range_self r.1)) p
        ((TopPair.singularCubicalHomologyIso k (TopPair.ofSubset (range j₁)ᶜ) p).inv.hom μ₁) := by
  have : T1Space N₁ := hj₁.isEmbedding.t1Space
  -- Both local homology groups are copies of `k`.
  let e₁ := (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k) hj₁ r.1
    p).symm.toLinearEquiv.trans
    (localHomologySingletonLinearEquiv (ModuleCat.of k k) hp (LinearEquiv.refl k k) r.1)
  let e := localHomologySingletonLinearEquiv (ModuleCat.of k k) hE (LinearEquiv.refl k k)
    (g (j₁ r.1, j₂ r.2))
  -- Read in singular homology, the carried cross product with `μ₂` is a linear function `L` of the
  -- local class of the first factor.
  let loc := (localHomologyRestriction (ModuleCat.of k k)
    (singleton_subset_iff.2 (mem_range_self r.1)) p).hom ∘ₗ
      (TopPair.singularCubicalHomologyIso k (TopPair.ofSubset (range j₁)ᶜ) p).inv.hom
  let L := ((TopPair.singularHomologyMap (ofSubsetMap (X := X₁ ⊗ X₂) (TopCat.ofHom g)
      (mapsTo_compl_singleton_of_mapsTo_prodSubspace (TopCat.ofHom g) hg r h))
      (ModuleCat.of k k) n).hom ∘ₗ
    (GradedObject.Monoidal.ιTensorObj
      (fun p ↦ (ofSubset ({j₁ r.1}ᶜ : Set X₁)).singularHomology (ModuleCat.of k k) p)
      (fun q ↦ (ofSubset ({j₂ r.2}ᶜ : Set X₂)).singularHomology (ModuleCat.of k k) q)
      p q n hpq ≫ singularHomologyKunnethPair k ({j₁ r.1}ᶜ : Set X₁) ({j₂ r.2}ᶜ : Set X₂)
        n).hom) ∘ₗ
    (TensorProduct.mk k _ _).flip (localHomologyRestriction (ModuleCat.of k k)
      (singleton_subset_iff.2 (mem_range_self r.2)) q
        ((TopPair.singularCubicalHomologyIso k (TopPair.ofSubset (range j₂)ᶜ) q).inv.hom μ₂))
  have key (μ : ((TopPair.ofSubset (range j₁)ᶜ).cubicalChainComplex k).homology p) :
      (TopPair.singularCubicalHomologyIso k
        (TopPair.ofSubset (X := TopCat.of Y) {g (j₁ r.1, j₂ r.2)}ᶜ) n).inv.hom
          ((homologyMap (cubicalChainComplexMap k (ofSubsetMap _ h)) n).hom
            ((homologyMap ((TopPair.ofSubset (range j₁)ᶜ).cubicalChainComplexProdComparison k
              (TopPair.ofSubset (range j₂)ᶜ)) n).hom
              ((GradedObject.Monoidal.ιTensorObj _ _ p q n hpq ≫
                cubicalHomologyKunnethPair k _ _ n).hom (μ ⊗ₜ μ₂)))) = L (loc μ) :=
    singularCubicalHomologyIso_inv_homologyMap_cubicalChainComplexMap_cubicalHomologyKunnethPair
      hpq μ μ₂ g hg r h
  -- `L` sends the local class of `μ₁` to a generator, so it is injective.
  have hL : Function.Injective L := L.injective_of_span_singleton_apply_eq_top e₁ e
    (x := loc μ₁) (by rw [← key]; exact (ModuleCat.span_singleton_apply_eq_top_iff _).2 hμ)
  exact hL ((key μ₁').symm.trans ((congrArg _ hc).trans ((map_smul _ _ _).trans
    ((congrArg (c • ·) (key μ₁)).trans (map_smul L _ _).symm))))

/-! ### The faces of a representing cell chain system -/

section Cell

variable {P : Type*} [Fintype P] {ind : P → ℤ} {M : P → P → TopCat.{u}}
  {ι : ∀ x y z, C(M x y × M y z, M x z)} {S : TwistingChainSystem ind ι k} {U : P → TopCat.{u}}
  {κ : ∀ x y, C(M x y × U y, U x)}

/-- **The face condition holds for every representing cell chain system.** Let `S` be a twisting
chain system representing classes `μ x y ∈ H(M x y, A x y; k)`, and let `C` be a cell chain system
over `S` representing classes `ν x ∈ H(U x, B x; k)`. At a point `a` of the boundary `B x` lying on
no other face than that of `y`, the cross product `μ x y × ν y`, pushed forward along the
composition map `κ x y` to the local homology `H(B x, B x ∖ {a}; k)`, is the image of the boundary
`∂ ν x`.

This is the converse of `TauCeti.CellChainSystem.exists_isRepresenting_of_faces`: the condition
under which that theorem constructs a representing system is also necessary. -/
theorem CellChainSystem.IsRepresenting.homologyMap_cubicalHomologyKunnethPair_eq
    {A : ∀ x y, Set (M x y)} {B : ∀ x, Set (U x)}
    {μ : ∀ x y, ((TopPair.ofSubset (A x y)).cubicalChainComplex k).homology
      (ind x - ind y - 1).toNat}
    {ν : ∀ x, ((TopPair.ofSubset (B x)).cubicalChainComplex k).homology (ind x).toNat}
    {C : CellChainSystem κ S} (hC : C.IsRepresenting B ν) (hS : S.IsRepresenting A μ) {x y : P}
    (h₀ : 0 ≤ ind y) (hyx : ind y < ind x)
    (hκB : ∀ y, 0 ≤ ind y → ind y < ind x → ∀ p, κ x y p ∈ B x) {a : B x}
    (ha : ∀ y', 0 ≤ ind y' → ind y' < ind x → y' ≠ y → (a : U x) ∉ range (κ x y'))
    (h : MapsTo (TopCat.ofHom
          (X := ↑((TopPair.ofSubset (A x y)).fst ⊗ (TopPair.ofSubset (B y)).fst))
          ((κ x y).codRestrict (B x) (hκB y h₀ hyx)))
        ((TopPair.ofSubset (A x y)).prodSubspace (TopPair.ofSubset (B y))) ({a}ᶜ : Set (B x))) :
    (homologyMap (TopPair.cubicalChainComplexMap k (TopPair.ofSubsetMap _ h))
        (ind x - 1).toNat).hom
      ((homologyMap ((TopPair.ofSubset (A x y)).cubicalChainComplexProdComparison k
          (TopPair.ofSubset (B y))) (ind x - 1).toNat).hom
        ((GradedObject.Monoidal.ιTensorObj _ _ _ _ _ (by omega) ≫
          cubicalHomologyKunnethPair k _ _ _).hom (μ x y ⊗ₜ ν y))) =
      (homologyMap (cokernel.π ((normalizedCubicalChainComplex k).map
        (TopPair.ofSubset ({a}ᶜ : Set (B x))).map)) (ind x - 1).toNat).hom
        (((TopPair.ofSubset (B x)).cubicalHomologyδ k _ _ (by omega)).hom (ν x)) := by
  -- The faces of `B x` are indexed by the cells `y` with `0 ≤ ind y < ind x`.
  let T := {y : P // 0 ≤ ind y ∧ ind y < ind x}
  have hpq (y : T) : (ind x - ind y.val - 1).toNat + (ind y.val).toNat = (ind x - 1).toNat := by
    omega
  choose s hs hrs using fun y : T ↦
    (isRepresentingChain_iff _ _).1 ((S.isRepresenting_iff μ).1 hS x y.val y.prop.2)
  choose b hb hrb using fun y : T ↦
    (isRepresentingChain_iff _ _).1 ((C.isRepresenting_iff ν).1 hC y.val y.prop.1)
  let g (y : T) : C(M x y.val × U y.val, B x) :=
    (κ x y.val).codRestrict (B x) (hκB y.val y.prop.1 y.prop.2)
  have hsum := (C.differential_chain x).trans (cellChainSum_eq_sum_face C.mem_graded
    (fun y ↦ hκB y.val y.prop.1 y.prop.2) s hs b hb hpq)
  -- The face chain of `y` represents both sides.
  have h₁ := ((C.isRepresenting_iff ν).1 hC x
    (by omega)).isCubicalRepresentative_of_cubicalChainDifferential_eq_sum
      (m := (ind x - 1).toNat) (by omega) _ hsum
      (F := fun y ↦ (Set.range (g y) : Set (B x)))
      (fun y ↦ NormalizedCubicalChain.map_mem_supportedIn_range k (g y) _)
      (i := ⟨y, h₀, hyx⟩) (p := a) (by
        rintro ⟨y', h₀', hyx'⟩ hy' ⟨q, hq⟩
        exact ha y' h₀' hyx' (fun e ↦ hy' (Subtype.ext e))
          ⟨q, (ContinuousMap.coe_codRestrict_apply _ _ _ _).symm.trans (congrArg Subtype.val hq)⟩)
  exact (isCubicalRepresentative_map_crossProduct (hpq ⟨y, h₀, hyx⟩) (hrs ⟨y, h₀, hyx⟩)
    (hrb ⟨y, h₀, hyx⟩) (g ⟨y, h₀, hyx⟩) h).unique h₁

/-- **Representing cell chain systems of fundamental classes determine the classes of the twisting
system up to units.** Let `k` be a commutative ring and let `S` and `S'` be twisting chain systems
representing classes `μ x y` and `μ' x y` of `H(M x y, ∂ M x y; k)`, where `∂ M x y` is the
complement of an open subset `o x y (O x y)`. Let `C` and `C'` be cell chain systems over `S` and
`S'` representing fundamental classes `ν x` and `ν' x` of `H(U x, ∂ U x; k)`, where `∂ U x` is the
complement of an open subset `j x (W x)`. Suppose that:

* for `0 ≤ ind y < ind x`, `M x y` is compact Hausdorff with collared boundary `∂ M x y`, and
  `O x y` is a manifold of dimension `ind x - ind y - 1`;
* each `U x` is compact Hausdorff; for `0 ≤ ind x`, `W x` is a connected manifold of dimension
  `ind x` and `∂ U x` is collared; for `0 < ind x`, `∂ U x` is a manifold of dimension `ind x - 1`;
* for `0 ≤ ind y < ind x` the composition map `κ x y : M x y × U y → U x` lands in `∂ U x`, is
  injective on the interior `O x y × W y`, whose image misses the faces of every other `y'`, and
  carries the boundary of the product off the image of the interior.

Then there are units `u x` of `k` with `ν' x = (u x)⁻¹ • ν x` and
`μ' x y = ((u x)⁻¹ * u y) • μ x y`. Over `ℤ` the units are signs, comparing the orientations of the
cells. No orientation or fundamental class of the spaces `M x y` is assumed.

The units exist since `W x` is connected. At an interior point of the face of `y`, the face relation
of `C'` reads `(u y)⁻¹ • μ' x y × ν y = (u x)⁻¹ • ∂ ν x`, that of `C` reads `μ x y × ν y = ∂ ν x`,
and `∂ ν x` generates a free module of rank one. So `μ' x y` and `((u x)⁻¹ * u y) • μ x y` have the
same local classes at every interior point of `M x y`, and are equal. -/
theorem CellChainSystem.IsRepresenting.exists_units_smul_eq
    [∀ x y, T2Space (M x y)] [∀ x y, CompactSpace (M x y)] [∀ x, T2Space (U x)]
    [∀ x, CompactSpace (U x)]
    {O : P → P → Type u} [∀ x y, TopologicalSpace (O x y)] {o : ∀ x y, O x y → M x y}
    (ho : ∀ x y, IsOpenEmbedding (o x y))
    {F : P → P → Type u} [∀ x y, NormedAddCommGroup (F x y)] [∀ x y, NormedSpace ℝ (F x y)]
    [∀ x y, FiniteDimensional ℝ (F x y)] [∀ x y, ChartedSpace (F x y) (O x y)]
    (hF : ∀ x y, 0 ≤ ind y → ind y < ind x → finrank ℝ (F x y) = (ind x - ind y - 1).toNat)
    (hcolM : ∀ x y, 0 ≤ ind y → ind y < ind x →
      IsCollared (Subtype.val : ↥(range (o x y))ᶜ → M x y))
    {W : P → Type u} [∀ x, TopologicalSpace (W x)] [∀ x, ConnectedSpace (W x)]
    {j : ∀ x, W x → U x} (hj : ∀ x, IsOpenEmbedding (j x))
    {G : P → Type u} [∀ x, NormedAddCommGroup (G x)] [∀ x, NormedSpace ℝ (G x)]
    [∀ x, FiniteDimensional ℝ (G x)] [∀ x, ChartedSpace (G x) (W x)]
    (hG : ∀ x, 0 ≤ ind x → finrank ℝ (G x) = (ind x).toNat)
    {E : P → Type u} [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
    [∀ x, FiniteDimensional ℝ (E x)] [∀ x, ChartedSpace (E x) ↥(range (j x))ᶜ]
    (hE : ∀ x, 0 < ind x → finrank ℝ (E x) = (ind x - 1).toNat)
    (hcolU : ∀ x, 0 ≤ ind x → IsCollared (Subtype.val : ↥(range (j x))ᶜ → U x))
    (hκB : ∀ x y, 0 ≤ ind y → ind y < ind x → ∀ p, κ x y p ∈ (range (j x))ᶜ)
    (hκj : ∀ x y, 0 ≤ ind y → ind y < ind x →
      Function.Injective fun r : O x y × W y ↦ κ x y (o x y r.1, j y r.2))
    (hUκ : ∀ x y y', 0 ≤ ind y' → ind y' < ind x → y' ≠ y →
      Disjoint (range (κ x y')) (range fun r : O x y × W y ↦ κ x y (o x y r.1, j y r.2)))
    (hUB : ∀ x y (h₀ : 0 ≤ ind y) (hyx : ind y < ind x),
      MapsTo (TopCat.ofHom (X := ↑((TopPair.ofSubset (range (o x y))ᶜ).fst ⊗
          (TopPair.ofSubset (range (j y))ᶜ).fst))
          ((κ x y).codRestrict (range (j x))ᶜ (hκB x y h₀ hyx)))
        ((TopPair.ofSubset (range (o x y))ᶜ).prodSubspace (TopPair.ofSubset (range (j y))ᶜ))
        (Subtype.val ⁻¹' range fun r : O x y × W y ↦ κ x y (o x y r.1, j y r.2))ᶜ)
    {S' : TwistingChainSystem ind ι k}
    {μ μ' : ∀ x y, ((TopPair.ofSubset (range (o x y))ᶜ).cubicalChainComplex k).homology
      (ind x - ind y - 1).toNat}
    (hS : S.IsRepresenting (fun x y ↦ (range (o x y))ᶜ) μ)
    (hS' : S'.IsRepresenting (fun x y ↦ (range (o x y))ᶜ) μ')
    {ν ν' : ∀ x, ((TopPair.ofSubset (range (j x))ᶜ).cubicalChainComplex k).homology (ind x).toNat}
    (hν : ∀ x, 0 ≤ ind x → IsFundamentalClassRel (ν x))
    (hν' : ∀ x, 0 ≤ ind x → IsFundamentalClassRel (ν' x))
    {C : CellChainSystem κ S} (hC : C.IsRepresenting (fun x ↦ (range (j x))ᶜ) ν)
    {C' : CellChainSystem κ S'} (hC' : C'.IsRepresenting (fun x ↦ (range (j x))ᶜ) ν') :
    ∃ u : P → kˣ, (∀ x, 0 ≤ ind x → ν' x = (((u x)⁻¹ : kˣ) : k) • ν x) ∧
      ∀ x y, 0 ≤ ind y → ind y < ind x →
        μ' x y = (((u x)⁻¹ : kˣ) * u y : k) • μ x y := by
  have hv (x : P) : ∃ v : kˣ, 0 ≤ ind x → ν' x = (v : k) • ν x := by
    by_cases hx : 0 ≤ ind x
    · obtain ⟨v, hv⟩ := (hν x hx).exists_units_smul_eq (hG x hx) (hj x) (compl_compl _).symm
        (hcolU x hx) (hν' x hx)
      exact ⟨v, fun _ ↦ hv⟩
    · exact ⟨1, fun h ↦ (hx h).elim⟩
  choose v hv using hv
  refine ⟨fun x ↦ (v x)⁻¹, fun x hx ↦ by rw [inv_inv, hv x hx], fun x y h₀ hyx ↦ ?_⟩
  have : T2Space (O x y) := (ho x y).isEmbedding.t2Space
  refine cubicalHomology_compl_range_ext_of_isCollared (hF x y h₀ hyx) (ho x y)
    (hcolM x y h₀ hyx) fun q ↦ ?_
  -- Compare the two classes at `q` through a point of the interior of the face of `y` in `∂ U x`.
  obtain ⟨w⟩ : Nonempty (W y) := inferInstance
  let g := (κ x y).codRestrict (range (j x))ᶜ (hκB x y h₀ hyx)
  have hgκ (p) : ((g p : ↥(range (j x))ᶜ) : U x) = κ x y p := ContinuousMap.coe_codRestrict_apply ..
  have hmem : (g (o x y q, j y w) : U x) ∈
      range fun r : O x y × W y ↦ κ x y (o x y r.1, j y r.2) := ⟨(q, w), (hgκ _).symm⟩
  have hB := (hUB x y h₀ hyx).mono_right
    (compl_subset_compl.2 (singleton_subset_iff.2 hmem))
  have ha (y' : P) (h₀' : 0 ≤ ind y') (hyx' : ind y' < ind x) (hy' : y' ≠ y) :
      (g (o x y q, j y w) : U x) ∉ range (κ x y') :=
    fun h ↦ disjoint_left.1 (hUκ x y y' h₀' hyx' hy') h hmem
  have h₁ := hC.homologyMap_cubicalHomologyKunnethPair_eq hS h₀ hyx (hκB x) ha hB
  have h₂ := hC'.homologyMap_cubicalHomologyKunnethPair_eq hS' h₀ hyx (hκB x) ha hB
  refine (localHomologyRestriction_eq_smul_of_cross_eq_smul (ho x y) (hF x y h₀ hyx) (by omega)
    (hE x (by omega)) g (fun r r' h ↦ hκj x y h₀ hyx ((hgκ _).symm.trans
      ((congrArg Subtype.val h).trans (hgκ _)))) (q, w) hB (μ₁ := μ x y) (μ₂ := ν y)
      (c := (((v x)⁻¹)⁻¹ : kˣ) * ((v y)⁻¹ : kˣ)) ?_ ?_).trans ?_
  · -- The boundary of a relative fundamental class generates the local homology of `∂ U x`.
    refine (congrArg (k ∙ ·) h₁).trans ?_
    exact span_homologyMap_cubicalHomologyδ_eq_top (hcolU x (by omega)) _ (ν x)
      ((isFundamentalClassRel_compl_range_iff _).1 (hν x (by omega))) _
  · rw [hv x (by omega), hv y h₀, TensorProduct.tmul_smul] at h₂
    simp only [map_smul] at h₂
    rw [← h₁] at h₂
    refine (v y).isUnit.smul_left_cancel.1 (h₂.trans ?_)
    rw [smul_smul, inv_inv, _root_.mul_left_comm, Units.mul_inv, _root_.mul_one]
  · rw [map_smul, map_smul]

end Cell

end TauCeti
