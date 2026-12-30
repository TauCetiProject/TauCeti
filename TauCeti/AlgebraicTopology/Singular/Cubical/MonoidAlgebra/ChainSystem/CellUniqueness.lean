/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.FaceGluing
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Cubical
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Prod

/-!
# The classes of twisting chain systems with representing cells are determined up to units

Let `S` be a twisting chain system on spaces `M x y` with composition maps
`M x y × M y z → M x z`, and `C` a cell chain system over `S` on cells `U x` with composition maps
`κ x y : M x y × U y → U x`. In Morse theory `M x y` is a compactified trajectory space and `U x` a
compactified unstable manifold (a Latour cell). Suppose that `S` represents classes
`μ x y ∈ H(M x y, ∂ M x y; k)` and `C` represents fundamental classes `ν x ∈ H(U x, ∂ U x; k)`, with
coefficients in a commutative ring `k`. This file shows that `μ` is determined up to units of `k`
attached to the generators, under the following hypotheses: the spaces and the cells are compact
Hausdorff with collared boundaries; the interiors of `M x y` and `U x` are manifolds of dimensions
`ind x - ind y - 1` and `ind x`, the latter connected, and `∂ U x` is a manifold of dimension
`ind x - 1`; and each face map `κ x y` lands in `∂ U x`, is injective on the interior of
`M x y × U y`, whose image misses the faces of every other `y'`, and carries the boundary of the
product off that image. Then if `S'`, `C'`, `μ'`, `ν'` are other such data, there are
units `u x` with `ν' x = (u x)⁻¹ • ν x` for `0 ≤ ind x` and `μ' x y = ((u x)⁻¹ * u y) • μ x y` for
`0 ≤ ind y < ind x` (`TauCeti.CellChainSystem.IsRepresenting.exists_units_smul_eq`). So, when all
indices are nonnegative, as Morse indices are, `S'` represents the same classes as the gauge
transformation of `S` by `u` (`TauCeti.TwistingChainSystem.gauge`).

The proof compares the two systems at the interior points of the faces `M x y × U y` of `∂ U x`. The
boundary of the chain of `U x` is the sum of the face chains, and near an interior point `a` of the
face of `y` only the face chain of `y` contributes
(`TauCeti.IsRepresentingChain.isCubicalRepresentative_of_cubicalChainDifferential_eq_sum`). So in
the local homology
`H(∂ U x, ∂ U x ∖ {a}; k)` the cross product `μ x y × ν y`, pushed forward along `κ x y`, is the
image of `∂ ν x`
(`TauCeti.CellChainSystem.IsRepresenting.homologyMap_cubicalHomologyKunnethPair_eq`).
This is the hypothesis under which `TauCeti.CellChainSystem.exists_isRepresenting_of_faces`
constructs representing cell chain systems, and it is therefore also necessary. Since `∂ ν x`
generates the local homology, a copy of `k`, the relation determines the local classes of `μ x y`
from `ν x` and `ν y`; and the fundamental classes `ν x` of cells with connected interior are
determined up to units (`TauCeti.IsFundamentalClassRel.exists_units_smul_eq`).

## Main results

* `TauCeti.CellChainSystem.IsRepresenting.homologyMap_cubicalHomologyKunnethPair_eq`: the face
  condition holds for every representing cell chain system.
* `TauCeti.CellChainSystem.IsRepresenting.exists_units_smul_eq`: the classes of a twisting chain
  system carrying a cell chain system of fundamental classes are determined up to units, on the
  pairs with `0 ≤ ind y < ind x`.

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

/-! ### The faces of a representing cell chain system -/

section Cell

variable {P : Type*} [Fintype P] {ind : P → ℤ} {M : P → P → TopCat.{u}}
  {ι : ∀ x y z, C(M x y × M y z, M x z)} {S : TwistingChainSystem ind ι k} {U : P → TopCat.{u}}
  {κ : ∀ x y, C(M x y × U y, U x)}

/-- **The face condition holds for every representing cell chain system.** Let `S` be a twisting
chain system representing classes `μ x y ∈ H(M x y, A x y; k)`, and let `C` be a cell chain system
over `S` representing classes `ν x ∈ H(U x, B x; k)`. Let `0 ≤ ind y < ind x`, and suppose that the
composition maps `κ x y'` with `0 ≤ ind y' < ind x` land in `B x`. Let `a` be a point of `B x` that
lies on no face `κ x y' (M x y' × U y')` with `y' ≠ y`, and suppose that `κ x y` maps the boundary
`A x y × U y ∪ M x y × B y` of the product into `B x ∖ {a}`. Then the cross product `μ x y × ν y`,
pushed forward along `κ x y` to the local homology `H(B x, B x ∖ {a}; k)`, is the image of the
boundary `∂ ν x`.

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

* all `M x y` are compact Hausdorff and all `O x y` are manifolds; for `0 ≤ ind y < ind x`, the
  boundary `∂ M x y` is collared and `O x y` has dimension `ind x - ind y - 1`;
* all `U x` are compact Hausdorff, all `W x` are connected manifolds and all `∂ U x` are manifolds;
  for `0 ≤ ind x`, `W x` has dimension `ind x` and `∂ U x` is collared; for `0 < ind x`, `∂ U x` has
  dimension `ind x - 1`;
* for `0 ≤ ind y < ind x` the composition map `κ x y : M x y × U y → U x` lands in `∂ U x`, is
  injective on the interior `O x y × W y`, whose image misses the faces of every other `y'`, and
  carries the boundary of the product off the image of the interior.

Then there are units `u x` of `k` with `ν' x = (u x)⁻¹ • ν x` for `0 ≤ ind x` and
`μ' x y = ((u x)⁻¹ * u y) • μ x y` for `0 ≤ ind y < ind x`. Over `ℤ` the units are signs, comparing
the fundamental classes of the cells. The classes `μ x y` and `μ' x y` are not assumed to be
fundamental classes. -/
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
  choose! v hv using fun x hx ↦
    (hν x hx).exists_units_smul_eq (hG x hx) (hj x) (compl_compl _).symm (hcolU x hx) (hν' x hx)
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
  refine (localHomologyRestriction_eq_smul_of_cubicalHomologyKunnethPair_eq_smul (ho x y)
    (hF x y h₀ hyx) (by omega) (hE x (by omega)) g (fun r r' h ↦ hκj x y h₀ hyx ((hgκ _).symm.trans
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
