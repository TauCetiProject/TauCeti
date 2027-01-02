/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.Homology
public import TauCeti.AlgebraicTopology.Singular.Fibration.Cells
public import TauCeti.AlgebraicTopology.Singular.Kunneth.Relative

/-!
# Cross products on skeletal pairs

For flat coefficients on the base, the relative cross product identifies the homology of
consecutive skeleta tensored with the homology of the fibre with the relative homology of
their products with that fibre.
-/

public section

noncomputable section

universe u

open CategoryTheory Limits Set Topology Topology.RelCWComplex MonoidalCategory
  CartesianMonoidalCategory AlgebraicTopology

open TauCeti TauCeti.TopCat

namespace TopCat

variable {B : _root_.TopCat.{u}} [T2Space B] (F : _root_.TopCat.{u})
  {C D : Set B} [RelCWComplex C D]

section CommRing

variable {k : Type u} [CommRing k] (S : ModuleCat.{u} k)

variable (C) in
/-- The cross product of a consecutive skeletal pair with a space is an isomorphism in
total degree `m + q` for flat coefficients on the base. -/
theorem isIso_singularHomologyCrossRelOfInclusion_skeletonPair
    (M : ModuleCat.{u} k) [Module.Flat k M] (m q n : ℕ) (hn : m + q = n) :
    IsIso (singularHomologyCrossRelOfInclusion M S
      (preimage_mono (f := 𝟙 B) (skeletonLT_subset_skeletonLT_succ C m))
      (preimage_mono (f := fst B F) (skeletonLT_subset_skeletonLT_succ C m))
      (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl) m q n hn) := by
  classical
  have hf : Module.Flat k (cellularChainGroup C M m : ModuleCat.{u} k) :=
    Module.Flat.of_linearEquiv (cellularChainGroupIso C M m ≪≫
      ModuleCat.coprodIsoDirectSum _).toLinearEquiv
  exact isIso_singularHomologyCrossRelOfInclusion_of_isZero F M S _ _ _ _ m q n hn
    (ha := hf) fun p hp ↦ isZero_singularHomology_skeletonPair_of_ne C M hp

/-- For a flat base coefficient module `M`, the cross product is an isomorphism for
consecutive integer stages ending at `m ≥ 0`. -/
theorem isIso_singularHomologyCrossRelOfInclusion_preimageSkeleton
    (M : ModuleCat.{u} k) [Module.Flat k M] (a b : ℤ) (hb : b = a + 1)
    (m q n : ℕ) (hm : b = m) (hn : m + q = n) :
    IsIso (singularHomologyCrossRelOfInclusion M S
      (monotone_preimageSkeleton (C := C) (𝟙 B) (by lia : a ≤ b))
      (monotone_preimageSkeleton (C := C) (fst B F) (by lia : a ≤ b))
      (mem_preimageSkeleton_iff_mem_preimageSkeleton_id (fst B F) a)
      (mem_preimageSkeleton_iff_mem_preimageSkeleton_id (fst B F) b) m q n hn) := by
  subst hb
  have ha : a = m - 1 := by lia
  have transport {s t : Set B} {s' t' : Set ↑(B ⊗ F)}
      (es : s = (𝟙 B) ⁻¹' (skeletonLT C m : Set B))
      (et : t = (𝟙 B) ⁻¹' (skeletonLT C ((m + 1 : ℕ) : ℕ∞) : Set B))
      (es' : s' = fst B F ⁻¹' (skeletonLT C m : Set B))
      (et' : t' = fst B F ⁻¹' (skeletonLT C ((m + 1 : ℕ) : ℕ∞) : Set B))
      (h : s ⊆ t) (h' : s' ⊆ t') (hs : ∀ x, x ∈ s' ↔ fst B F x ∈ s)
      (ht : ∀ x, x ∈ t' ↔ fst B F x ∈ t) :
      IsIso (singularHomologyCrossRelOfInclusion M S h h' hs ht m q n hn) := by
    subst s t s' t'
    exact isIso_singularHomologyCrossRelOfInclusion_skeletonPair F C S M m q n hn
  exact transport (preimageSkeleton_eq_preimage_skeletonLT (𝟙 B) m a ha)
    (preimageSkeleton_add_one_eq_preimage_skeletonLT (𝟙 B) m a ha)
    (preimageSkeleton_eq_preimage_skeletonLT (fst B F) m a ha)
    (preimageSkeleton_add_one_eq_preimage_skeletonLT (fst B F) m a ha) _ _ _ _

end CommRing

variable (R : Type u) [CommRing R]

variable (C) in
/-- **The cross product on the first page of the Serre spectral sequence of a product.** For the
first projection `p : B × F ⟶ B` and a relative CW complex `C ⊆ B` with skeleta `Xᵏ`, the relative
cross product `H_k(Xᵏ, Xᵏ⁻¹; R) ⊗ H_q(F; R) ⟶ Hₙ(p⁻¹(Xᵏ), p⁻¹(Xᵏ⁻¹); R)`, for `k + q = n`: the
relative cross product `TopCat.singularHomologyCrossRel` of the pair `(Xᵏ, Xᵏ⁻¹)` with `F`, read on
`p⁻¹(Xᵏ) = Xᵏ × F`, followed by the unitor `R ⊗ R ≅ R` of the coefficients. Its source is the
first page of the Serre spectral sequence of the identity of `B` at the classical position `(k, 0)`,
tensored with `H_q(F; R)`, and its target that of `p` at `(k, q)`. -/
def singularHomologyCrossPreimageSkeletonPair (k q n : ℕ) (h : k + q = n) :
    (preimageSkeletonPair (𝟙 B) C k).singularHomology (ModuleCat.of R R) k ⊗
        ((singularHomologyFunctor _ q).obj (ModuleCat.of R R)).obj F ⟶
      (preimageSkeletonPair (fst B F) C k).singularHomology (ModuleCat.of R R) n :=
  _root_.TopCat.singularHomologyCrossRelOfInclusion (ModuleCat.of R R) (ModuleCat.of R R)
      (preimage_mono (f := 𝟙 B) (skeletonLT_subset_skeletonLT_succ C k))
      (preimage_mono (f := fst B F) (skeletonLT_subset_skeletonLT_succ C k)) (fun _ ↦ Iff.rfl)
      (fun _ ↦ Iff.rfl) k q n h ≫
    (preimageSkeletonPair (fst B F) C k).singularHomologyCoefficientMap
      (λ_ (ModuleCat.of R R)).hom n

variable (C) in
/-- The skeletal cross product is the relative cross product followed by the coefficient unitor. -/
lemma singularHomologyCrossPreimageSkeletonPair_def (k q n : ℕ) (h : k + q = n) :
    singularHomologyCrossPreimageSkeletonPair F C R k q n h =
      _root_.TopCat.singularHomologyCrossRelOfInclusion (ModuleCat.of R R) (ModuleCat.of R R)
          (preimage_mono (f := 𝟙 B) (skeletonLT_subset_skeletonLT_succ C k))
          (preimage_mono (f := fst B F) (skeletonLT_subset_skeletonLT_succ C k)) (fun _ ↦ Iff.rfl)
          (fun _ ↦ Iff.rfl) k q n h ≫
        (preimageSkeletonPair (fst B F) C k).singularHomologyCoefficientMap
          (λ_ (ModuleCat.of R R)).hom n :=
  (rfl)

/-- **The cross product on the first page is an isomorphism.** The relative cross product
`H_k(Xᵏ, Xᵏ⁻¹; R) ⊗ H_q(F; R) ⟶ H_{k+q}(p⁻¹(Xᵏ), p⁻¹(Xᵏ⁻¹); R)` is an isomorphism, for every
commutative ring `R` and every space `F`: it is a summand of the relative Künneth isomorphism, whose
other summands vanish since `H_a(Xᵏ, Xᵏ⁻¹; R) = 0` for `a ≠ k`. -/
instance isIso_singularHomologyCrossPreimageSkeletonPair (k q n : ℕ) (h : k + q = n) :
    IsIso (singularHomologyCrossPreimageSkeletonPair F C R k q n h) := by
  have := isIso_singularHomologyCrossRelOfInclusion_skeletonPair F C (ModuleCat.of R R)
    (ModuleCat.of R R) k q n h
  rw [singularHomologyCrossPreimageSkeletonPair, TopPair.singularHomologyCoefficientMap_def]
  infer_instance

/-- **The cross product on the first page of an absolute class.** The relative cross product
`H_k(Xᵏ, Xᵏ⁻¹; R) ⊗ H_q(F; R) ⟶ Hₙ(p⁻¹(Xᵏ), p⁻¹(Xᵏ⁻¹); R)` of the image of a class of `H_k(Xᵏ; R)`
is the absolute cross product, carried to `p⁻¹(Xᵏ)` by `Xᵏ × F ≅ p⁻¹(Xᵏ)`, mapped to relative
homology, and followed by the unitor `R ⊗ R ≅ R` of the coefficients. -/
@[reassoc]
lemma whiskerRight_singularHomologyπ_comp_singularHomologyCrossPreimageSkeletonPair (k q n : ℕ)
    (h : k + q = n) :
    ((preimageSkeletonPair (𝟙 B) C k).singularHomologyπ (ModuleCat.of R R) k ▷
        ((singularHomologyFunctor _ q).obj (ModuleCat.of R R)).obj F) ≫
      singularHomologyCrossPreimageSkeletonPair F C R k q n h =
    _root_.TopCat.singularHomologyCross (preimageSkeletonPair (𝟙 B) C k).fst F (ModuleCat.of R R)
        (ModuleCat.of R R) k q n h ≫
      ((singularHomologyFunctor _ n).obj _).map
        (_root_.TopCat.prodPreimageFstIso B F (skeletonLT C ((k + 1 : ℕ) : ℕ∞))).hom ≫
        (preimageSkeletonPair (fst B F) C k).singularHomologyπ _ n ≫
          (preimageSkeletonPair (fst B F) C k).singularHomologyCoefficientMap
            (λ_ (ModuleCat.of R R)).hom n := by
  -- `TopCat.singularHomologyCrossRelOfInclusion` carries `Xᵏ × F` to `p⁻¹(Xᵏ)` by
  -- `(x, y) ↦ (x, y)`, which is `prodPreimageFstIso` as both have the same coordinates.
  have he : _root_.TopCat.prodSubspaceMap F (t := skeletonLT C ((k + 1 : ℕ) : ℕ∞))
      (t' := fst B F ⁻¹' skeletonLT C ((k + 1 : ℕ) : ℕ∞)) (fun _ ↦ Iff.rfl) =
        (_root_.TopCat.prodPreimageFstIso B F (skeletonLT C ((k + 1 : ℕ) : ℕ∞))).hom := by
    ext x
    rw [_root_.TopCat.prodSubspaceMap_apply]
    exact (ConcreteCategory.congr_hom
      (_root_.TopCat.prodPreimageFstIso_hom_comp_map B F (skeletonLT C ((k + 1 : ℕ) : ℕ∞))) x).symm
  rw [← he]
  -- The proofs of membership carried by the subspaces have types that differ up to unfolding of
  -- `𝟙 B`, so the lemma for the cross product is applied with `exact` rather than `rw`.
  exact (_root_.TopCat.whiskerRight_singularHomologyπ_comp_singularHomologyCrossRelOfInclusion_assoc
    (ModuleCat.of R R) (ModuleCat.of R R)
    (preimage_mono (f := 𝟙 B) (skeletonLT_subset_skeletonLT_succ C k))
    (preimage_mono (f := fst B F) (skeletonLT_subset_skeletonLT_succ C k)) (fun _ ↦ Iff.rfl)
    (fun _ ↦ Iff.rfl) k q n h _)

end TopCat
