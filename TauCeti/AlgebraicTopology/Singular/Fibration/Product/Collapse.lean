/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Fibration.Convergence
public import TauCeti.AlgebraicTopology.Singular.Kunneth.Relative
import TauCeti.Algebra.Homology.ShortComplex.Flat
import TauCeti.AlgebraicTopology.Cellular.Projective
import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Relative.MapCoefficients
import TauCeti.AlgebraicTopology.Singular.Fibration.BaseRow
import TauCeti.AlgebraicTopology.Singular.FilteredSpace.PermanentCycle
import TauCeti.LinearAlgebra.FreeModule.PID

/-!
# The Serre spectral sequence of a product collapses

Let `B` and `F` be topological spaces, `C ⊆ B` a relative CW complex with skeleta `Xᵏ`, and `R` a
ring. The Serre spectral sequence of the first projection `p : B × F ⟶ B`
(`CartesianMonoidalCategory.fst B F`) with coefficients in `R` degenerates at the second page
(`TauCeti.TopCat.serreSpectralSequence_fst_degeneratesAt`). Nothing is assumed about the homology of
`F`: it need not be flat over `R`, and then the second page `H_k(B; H_q(F; R))` need not be a tensor
product.

* **The cross product.** Let `k` be a commutative ring and `S` a `k`-module. The homology
  `H_*(Xᵐ, Xᵐ⁻¹; k)` is free and concentrated in degree `m`, so by the relative Künneth theorem the
  relative cross product `H_m(Xᵐ, Xᵐ⁻¹; k) ⊗ H_q(F; S) ⟶ H_{m+q}(p⁻¹(Xᵐ), p⁻¹(Xᵐ⁻¹); k ⊗ S)` is an
  isomorphism
  (`TauCeti.TopCat.isIso_singularHomologyCrossRelOfInclusion_preimageSkeleton`).
* **The collapse over a principal ideal domain.** So a cycle of the first differential is a sum of
  cross products of classes of `F` with cellular chains of `C`. Let `k` be a principal ideal domain.
  The cellular cycles are a direct summand of the cellular chains, so they stay the kernel of the
  cellular boundary map after tensoring with any module, and the cycle is a sum of cross products
  of classes of `F` with cellular cycles. A cellular cycle comes from `H_m(Xᵐ, X⁻¹; k)`, so the
  cycle comes from the homology of `(p⁻¹(Xᵐ), p⁻¹(X⁻¹))`, and such classes have vanishing higher
  differentials (`TauCeti.filteredSpaceSpectralSequence_page_d_eq_zero_of_forall_comp_eq_zero`).
* **An arbitrary ring.** Over a general ring `R` the cellular cycles need not be a summand. But the
  last step only asks for the image of a map on homology with coefficients in `R` to be contained in
  that of another one, and this does not depend on the ring of scalars: relative homology commutes
  with restriction of scalars along `ℤ →+* R` (`SSetPair.homologyFunctorObjCompIso`). So the case
  `k = ℤ`, with `S` the abelian group `R`, suffices.

The second page is computed in `TauCeti.AlgebraicTopology.Singular.Fibration.Product`. The spectral
sequences are indexed as in `TauCeti.filteredSpaceSpectralSequence`: the second page is the page
numbered `3`, and the classical position `(k, q)` is `(a, b) = (1 - q - 2k, k - 1)`.

## Main results

* `TauCeti.TopCat.isIso_singularHomologyCrossRelOfInclusion_preimageSkeleton`: the cross product
  with `H_q(F; S)` on consecutive stages of the skeletal filtrations is an isomorphism.
* `TauCeti.TopCat.serreSpectralSequence_fst_page_d_eq_zero`,
  `TauCeti.TopCat.serreSpectralSequence_fst_degeneratesAt`: the Serre spectral sequence of a
  product collapses from the second page on.

## References

* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54 (1951),
  425–505, Chapter II.
* A. Hatcher,
  [*Spectral Sequences in Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/SSAT/SSch1.pdf),
  Chapter 1, Section 1.1 (the homology spectral sequence, and the product of a CW complex with a
  space).
-/

public section

noncomputable section

universe u

open CategoryTheory Limits Set Topology Topology.RelCWComplex MonoidalCategory
  CartesianMonoidalCategory AlgebraicTopology

namespace TauCeti

namespace TopCat

variable {B : _root_.TopCat.{u}} [T2Space B] {C D : Set B} [RelCWComplex C D]
  (F : _root_.TopCat.{u})

/-- A point of `B × F` lies over the `b`-skeleton exactly when its first coordinate does. -/
lemma mem_preimageSkeleton_fst_iff (b : ℤ) (x : ↑(B ⊗ F)) :
    x ∈ preimageSkeleton C (fst B F) b ↔ fst B F x ∈ preimageSkeleton C (𝟙 B) b :=
  (mem_preimageSkeleton_iff _ _ _).trans (mem_preimageSkeleton_iff (C := C) (𝟙 B) b _).symm

section CommRing

variable {k : Type u} [CommRing k] (S : ModuleCat.{u} k)

/-- **The cross product on consecutive stages of the skeletal filtrations.** For `b = a + 1 = m`,
the relative cross product `H_m(Xᵇ, Xᵃ; k) ⊗ H_q(F; S) ⟶ Hₙ(p⁻¹(Xᵇ), p⁻¹(Xᵃ); k ⊗ S)` is an
isomorphism, for every commutative ring `k`, space `F` and `k`-module `S`: the homology
`H_*(Xᵇ, Xᵃ; k)` is free and concentrated in degree `m`. -/
theorem isIso_singularHomologyCrossRelOfInclusion_preimageSkeleton (a b : ℤ) (hb : b = a + 1)
    (m q n : ℕ) (hm : b = m) (hn : m + q = n) :
    IsIso (_root_.TopCat.singularHomologyCrossRelOfInclusion (ModuleCat.of k k) S
      (monotone_preimageSkeleton (C := C) (𝟙 B) (by lia : a ≤ b))
      (monotone_preimageSkeleton (C := C) (fst B F) (by lia : a ≤ b))
      (mem_preimageSkeleton_fst_iff F a) (mem_preimageSkeleton_fst_iff F b) m q n hn) := by
  subst hb
  -- `(Xᵇ, Xᵃ)` is the pair of consecutive skeleta `skeletonPair C m`.
  have hP : TopPair.ofInclusion (monotone_preimageSkeleton (C := C) (𝟙 B)
      (by lia : a ≤ a + 1)) = skeletonPair C m :=
    ofInclusion_preimageSkeleton_eq_preimageSkeletonPair (p := 𝟙 B) m a (by lia)
  have : Module.Flat k ((TopPair.ofInclusion (monotone_preimageSkeleton (C := C) (𝟙 B)
      (by lia : a ≤ a + 1))).singularHomology (ModuleCat.of k k) m : ModuleCat.{u} k) := by
    rw [hP]
    exact Module.Flat.of_free (M := (cellularChainGroup C (ModuleCat.of k k) m : ModuleCat.{u} k))
  refine _root_.TopCat.isIso_singularHomologyCrossRelOfInclusion_of_isZero _ S _ _ _ _ m q n hn
    fun p hp ↦ ?_
  rw [hP]
  exact isZero_singularHomology_skeletonPair_of_ne C (ModuleCat.of k k) hp

/-- On the base, for `q = c + 1`, the map `H_q(X^q, X⁻¹) ⟶ H_q(X^q, X^{q-1})` induced by the
identity of the `q`-skeleton `X^q` is a monomorphism, since `H_q(X^{q-1}, X⁻¹) = 0`. -/
private lemma mono_singularHomologyMap_totalToOuter_preimageSkeleton_id (q : ℤ) (c : ℕ)
    (hc : q = c + 1) :
    Mono (TopPair.singularHomologyMap (TopTriple.totalToOuter.app (TopTriple.ofInclusions
      (monotone_preimageSkeleton (C := C) (𝟙 B) (show (-1 : ℤ) ≤ q - 1 by lia))
      (monotone_preimageSkeleton (C := C) (𝟙 B) (show q - 1 ≤ q by lia)))) (ModuleCat.of k k)
        (c + 1)) := by
  refine ((TopTriple.ofInclusions _ _).singularHomology_exact_total _ (c + 1)).mono_g
    (IsZero.eq_of_src ?_ _ _)
  -- The inner pair `(Xᶜ, X⁻¹)` is the base pair of the `c`-skeleton.
  refine (TopPair.isZero_singularHomology_ofInclusion_congr _ _
    (skeletonLT_zero_subset_skeletonLT C (c + 1)) ?_ ?_ (c + 1)).2
    (isZero_singularHomology_skeletonBasePair_of_lt C (ModuleCat.of k k) (Nat.lt_succ_self c))
  · rw [preimageSkeleton_def, show (q - 1 + 1).toNat = c + 1 by lia, _root_.TopCat.coe_id,
      preimage_id]
  · rw [preimageSkeleton_def, show ((-1 : ℤ) + 1).toNat = 0 by lia, _root_.TopCat.coe_id,
      preimage_id]

section PrincipalIdealRing

variable [IsDomain k] [IsPrincipalIdealRing k]

/-- Over a principal ideal domain, `Hₙ(Xⁿ, X⁻¹)` is free, as a submodule of the free module
`Hₙ(Xⁿ, Xⁿ⁻¹)` of cellular chains. -/
private lemma free_singularHomology_skeletonBasePair (n : ℕ) :
    Module.Free k ((skeletonBasePair C n).singularHomology (ModuleCat.of k k) n :
      ModuleCat.{u} k) := by
  have : Module.Projective k ((skeletonPair C n).singularHomology (ModuleCat.of k k) n :
      ModuleCat.{u} k) := moduleProjective_cellularChainGroup C (ModuleCat.of k k) n
  exact .of_injective_of_projective_of_isPrincipalIdealRing _ ((ModuleCat.mono_iff_injective _).1
    (mono_singularHomologyMap_skeletonBasePairToSkeletonPair C (ModuleCat.of k k) n))

/-- Over a principal ideal domain, tensoring an exact sequence `0 ⟶ X₁ ⟶ X₂ ⟶ X₃` with free `X₃`
keeps the first map a monomorphism, since the image of `X₂ ⟶ X₃` is free. -/
private lemma mono_whiskerRight_f {X : ShortComplex (ModuleCat.{u} k)} (hX : X.Exact) [Mono X.f]
    (hX₃ : Module.Free k X.X₃) (M : ModuleCat.{u} k) : Mono (X.f ▷ M) := by
  let Y : ShortComplex (ModuleCat.{u} k) := ShortComplex.mk X.f
    (ModuleCat.ofHom X.g.hom.rangeRestrict)
    (ModuleCat.hom_ext (LinearMap.ext fun x ↦ Subtype.ext (ConcreteCategory.congr_hom X.zero x)))
  have hY : Y.ShortExact :=
    { exact := (ShortComplex.moduleCat_exact_iff _).2 fun x hx ↦
        (ShortComplex.moduleCat_exact_iff _).1 hX x (congrArg Subtype.val hx)
      epi_g := (ModuleCat.epi_iff_surjective _).2 X.g.hom.surjective_rangeRestrict }
  have : Module.Free k Y.X₃ := .of_injective_of_projective_of_isPrincipalIdealRing
    (LinearMap.range X.g.hom).subtype (LinearMap.range X.g.hom).subtype_injective
  exact (hY.map_tensorRight_of_flat M).mono_f

/-- The key step of `singularHomologyMap_comp_singularHomologyδ_eq_zero`, for `q = c + 1`: through
the inverse of the cross product `H_{q+1}(X^{q+1}, X^q) ⊗ H_b(F) ≅ Hₙ(E_{q+1}, E_q)`, the classes
coming from `Hₙ(E_{q+1}, E_{q-1})` are killed by the connecting map of the triple
`(X^{q+1}, X^q, X⁻¹)` of the base tensored with `H_b(F)`. After the monomorphism
`H_q(X^q, X⁻¹) ⟶ H_q(X^q, X^{q-1})` tensored with `H_b(F)`, this connecting map becomes that of the
triple `(X^{q+1}, X^q, X^{q-1})`, which the cross product carries to the connecting map of
`(E_{q+1}, E_q, E_{q-1})`, and that one vanishes on the classes coming from `(E_{q+1}, E_{q-1})`. -/
private lemma singularHomologyMap_comp_inv_comp_whiskerRight_singularHomologyδ_eq_zero (q : ℤ)
    (c b : ℕ) (hc : q = c + 1) :
    TopPair.singularHomologyMap (TopTriple.totalToOuter.app (TopTriple.ofInclusions
        (monotone_preimageSkeleton (C := C) (fst B F) (show q - 1 ≤ q by lia))
        (monotone_preimageSkeleton (C := C) (fst B F) (show q ≤ q + 1 by lia))))
        (ModuleCat.of k k ⊗ S) (c + 1 + b + 1) ≫
      (@asIso _ _ _ _ _ (isIso_singularHomologyCrossRelOfInclusion_preimageSkeleton (C := C) F S
        q (q + 1) rfl (c + 1 + 1) b (c + 1 + b + 1) (by lia) (by lia))).inv ≫
      ((TopTriple.ofInclusions
        (monotone_preimageSkeleton (C := C) (𝟙 B) (show (-1 : ℤ) ≤ q by lia))
        (monotone_preimageSkeleton (C := C) (𝟙 B) (show q ≤ q + 1 by lia))).singularHomologyδ
        (ModuleCat.of k k) (c + 1 + 1) (c + 1) ▷
          ((singularHomologyFunctor _ b).obj S).obj F) = 0 := by
  have h₀ : (-1 : ℤ) ≤ q - 1 := by lia
  have h₁ : q - 1 ≤ q := by lia
  have h₂ : q ≤ q + 1 := by lia
  have hχ₃ := isIso_singularHomologyCrossRelOfInclusion_preimageSkeleton (C := C) F S (q - 1) q
    (by lia) (c + 1) b (c + 1 + b) (by lia) (by lia)
  have key₃ := _root_.TopCat.whiskerRight_singularHomologyδ_comp_singularHomologyCrossRelOfInclusion
    (ModuleCat.of k k) S
    (monotone_preimageSkeleton (C := C) (𝟙 B) h₁) (monotone_preimageSkeleton (C := C) (𝟙 B) h₂)
    (monotone_preimageSkeleton (C := C) (fst B F) h₁)
    (monotone_preimageSkeleton (C := C) (fst B F) h₂) (mem_preimageSkeleton_fst_iff F (q - 1))
    (mem_preimageSkeleton_fst_iff F q) (mem_preimageSkeleton_fst_iff F (q + 1)) (c + 1) b
    (c + 1 + b) rfl
  have hδ := TopTriple.singularHomologyδ_comp_singularHomologyMap_totalToOuter (ModuleCat.of k k)
    (monotone_preimageSkeleton (C := C) (𝟙 B) h₀) (monotone_preimageSkeleton (C := C) (𝟙 B) h₁)
    (monotone_preimageSkeleton (C := C) (𝟙 B) h₂) (c + 1 + 1) (c + 1)
  have := mono_singularHomologyMap_totalToOuter_preimageSkeleton_id (C := C) (k := k) q c hc
  -- The connecting map out of `H_q(X^q, X^{q-1})` lands in the free module `H_{q-1}(X^{q-1}, X⁻¹)`.
  have : Module.Free k ((TopPair.ofInclusion (monotone_preimageSkeleton (C := C) (𝟙 B)
      h₀)).singularHomology (ModuleCat.of k k) c : ModuleCat.{u} k) := by
    rw [TopPair.ofInclusion_congr _ (skeletonLT_zero_subset_skeletonLT C (c + 1))
      (preimageSkeleton_eq_preimage_skeletonLT (𝟙 B) 0 (-1) (by lia))
      (preimageSkeleton_eq_preimage_skeletonLT (𝟙 B) (c + 1) (q - 1) (by lia))]
    exact free_singularHomology_skeletonBasePair c
  have := mono_whiskerRight_f ((TopTriple.ofInclusions (monotone_preimageSkeleton (C := C) (𝟙 B) h₀)
    (monotone_preimageSkeleton (C := C) (𝟙 B) h₁)).singularHomology_exact_outer
      (ModuleCat.of k k) (c + 1) c) this (((singularHomologyFunctor _ b).obj S).obj F)
  refine (cancel_mono (TopPair.singularHomologyMap (TopTriple.totalToOuter.app
    (TopTriple.ofInclusions (monotone_preimageSkeleton (C := C) (𝟙 B) h₀)
      (monotone_preimageSkeleton (C := C) (𝟙 B) h₁))) (ModuleCat.of k k) (c + 1) ▷
        ((singularHomologyFunctor _ b).obj S).obj F)).1 ?_
  -- The pairs are indexed through proofs of the inequalities, so the composites agree only up to
  -- unfolding and `rw` cannot rewrite inside them; the steps are composed as terms.
  refine Eq.trans ?_ zero_comp.symm
  refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) ((comp_whiskerRight _ _ _).symm.trans ((congrArg (· ▷ _) hδ).trans
      ((Iso.eq_comp_inv (@asIso _ _ _ _ _ hχ₃)).2 key₃))))))).trans ?_
  refine (congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans
    (Iso.inv_hom_id_assoc _ _))).trans ?_
  exact (TopTriple.comp_singularHomologyδ_assoc _ _ _ _ _ _).trans zero_comp

/-- **First-page cycles of a product come from the bottom of the filtration.** For the first
projection `B × F ⟶ B` with skeletal stages `Eᵢ = p⁻¹(Xⁱ)`, `q = c + 1`, the classes of
`Hₙ(E_{q+1}, E_q)` coming from `Hₙ(E_{q+1}, E_{q-1})` lie in the kernel of the connecting map
`Hₙ(E_{q+1}, E_q) ⟶ Hₙ₋₁(E_q, E_{-1})` of the triple `(E_{q+1}, E_q, E_{-1})`, with coefficients
in `k ⊗ S`. Through the relative cross product, a class coming from `Hₙ(E_{q+1}, E_{q-1})` is a
cycle `Σ aᵢ × bᵢ` of the first differential, so the `aᵢ` may be taken to be cellular cycles of the
base, whose boundaries already vanish in `H(X^q, X⁻¹)`. -/
private lemma singularHomologyMap_comp_singularHomologyδ_eq_zero (q : ℤ) (c b : ℕ)
    (hc : q = c + 1) :
    TopPair.singularHomologyMap (TopTriple.totalToOuter.app (TopTriple.ofInclusions
        (monotone_preimageSkeleton (C := C) (fst B F) (show q - 1 ≤ q by lia))
        (monotone_preimageSkeleton (C := C) (fst B F) (show q ≤ q + 1 by lia))))
        (ModuleCat.of k k ⊗ S) (c + 1 + b + 1) ≫
      (TopTriple.ofInclusions
        (monotone_preimageSkeleton (C := C) (fst B F) (show (-1 : ℤ) ≤ q by lia))
        (monotone_preimageSkeleton (C := C) (fst B F) (show q ≤ q + 1 by lia))).singularHomologyδ
        (ModuleCat.of k k ⊗ S) (c + 1 + b + 1) (c + 1 + b) = 0 := by
  have h₂ : q ≤ q + 1 := by lia
  have h₃ : (-1 : ℤ) ≤ q := by lia
  -- The connecting map of `(E_{q+1}, E_q, E_{-1})` is that of `(X^{q+1}, X^q, X⁻¹)` tensored with
  -- `H_b(F)`, through the cross products on `(X^{q+1}, X^q)` and `(X^q, X⁻¹)`.
  have hχ₁ := isIso_singularHomologyCrossRelOfInclusion_preimageSkeleton (C := C) F S q (q + 1)
    rfl (c + 1 + 1) b (c + 1 + b + 1) (by lia) (by lia)
  have key₁ := _root_.TopCat.whiskerRight_singularHomologyδ_comp_singularHomologyCrossRelOfInclusion
    (ModuleCat.of k k) S
    (monotone_preimageSkeleton (C := C) (𝟙 B) h₃) (monotone_preimageSkeleton (C := C) (𝟙 B) h₂)
    (monotone_preimageSkeleton (C := C) (fst B F) h₃)
    (monotone_preimageSkeleton (C := C) (fst B F) h₂) (mem_preimageSkeleton_fst_iff F (-1))
    (mem_preimageSkeleton_fst_iff F q) (mem_preimageSkeleton_fst_iff F (q + 1)) (c + 1) b
    (c + 1 + b) rfl
  rw [← Iso.inv_hom_id_assoc (@asIso _ _ _ _ _ hχ₁)
    ((TopTriple.ofInclusions (monotone_preimageSkeleton (C := C) (fst B F) h₃)
      (monotone_preimageSkeleton (C := C) (fst B F) h₂)).singularHomologyδ
      (ModuleCat.of k k ⊗ S) (c + 1 + b + 1) (c + 1 + b)), asIso_hom, ← key₁]
  exact (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _)
      (singularHomologyMap_comp_inv_comp_whiskerRight_singularHomologyδ_eq_zero F S q c b hc)).trans
      zero_comp))

/-- **First-page cycles of a product come from the bottom of the filtration**, as an inclusion of
images: for `q = c + 1`, the classes of `Hₙ(E_{q+1}, E_q; k ⊗ S)` coming from
`Hₙ(E_{q+1}, E_{q-1}; k ⊗ S)` come from `Hₙ(E_{q+1}, E_{-1}; k ⊗ S)`. -/
private lemma range_singularHomologyMap_totalToOuter_le (q : ℤ) (c b : ℕ) (hc : q = c + 1) :
    LinearMap.range (TopPair.singularHomologyMap (TopTriple.totalToOuter.app (TopTriple.ofInclusions
        (monotone_preimageSkeleton (C := C) (fst B F) (show q - 1 ≤ q by lia))
        (monotone_preimageSkeleton (C := C) (fst B F) (show q ≤ q + 1 by lia))))
        (ModuleCat.of k k ⊗ S) (c + 1 + b + 1)).hom ≤
      LinearMap.range (TopPair.singularHomologyMap (TopTriple.totalToOuter.app
        (TopTriple.ofInclusions
          (monotone_preimageSkeleton (C := C) (fst B F) (show (-1 : ℤ) ≤ q by lia))
          (monotone_preimageSkeleton (C := C) (fst B F) (show q ≤ q + 1 by lia))))
        (ModuleCat.of k k ⊗ S) (c + 1 + b + 1)).hom := by
  have hex := (TopTriple.ofInclusions
    (monotone_preimageSkeleton (C := C) (fst B F) (show (-1 : ℤ) ≤ q by lia))
    (monotone_preimageSkeleton (C := C) (fst B F) (show q ≤ q + 1 by lia))
    ).singularHomology_exact_outer (ModuleCat.of k k ⊗ S) (c + 1 + b + 1) (c + 1 + b)
  rintro _ ⟨x, rfl⟩
  exact (ShortComplex.moduleCat_exact_iff_ker_sub_range _).1 hex (ConcreteCategory.congr_hom
    (singularHomologyMap_comp_singularHomologyδ_eq_zero (C := C) F S q c b hc) x)

end PrincipalIdealRing

end CommRing

variable {R : Type u} [Ring R]

/-- An isomorphism of coefficients induces an isomorphism of relative homology functors. -/
private def homologyFunctorCoefficientIso {k : Type u} [Ring k] {M N : ModuleCat.{u} k}
    (e : M ≅ N) (n : ℕ) :
    SSetPair.homologyFunctor.{u} M n ≅ SSetPair.homologyFunctor.{u} N n :=
  -- `homologyFunctor` is by definition relative chains followed by homology.
  Functor.isoWhiskerRight ((SSetPair.chainComplexFunctor (ModuleCat.{u} k)).mapIso e)
    (HomologicalComplex.homologyFunctor _ (.down ℕ) n)

/-- For a ring homomorphism `f : k →+* R` and an `R`-module `M`, relative homology with
coefficients in the `k`-module `k ⊗ M` is relative homology with coefficients in `M`, regarded as a
`k`-module. -/
private def homologyFunctorRestrictScalarsIso {k : Type u} [CommRing k] (f : k →+* R)
    (M : ModuleCat.{u} R) (n : ℕ) :
    SSetPair.homologyFunctor.{u}
        (ModuleCat.of k k ⊗ (ModuleCat.restrictScalars.{u} f).obj M) n ≅
      SSetPair.homologyFunctor.{u} M n ⋙ ModuleCat.restrictScalars.{u} f :=
  homologyFunctorCoefficientIso (λ_ ((ModuleCat.restrictScalars.{u} f).obj M)) n ≪≫
    (SSetPair.homologyFunctorObjCompIso (ModuleCat.restrictScalars.{u} f) M n).symm

/-- For morphisms of pairs `α : P ⟶ Q` and `β : P' ⟶ Q` and a ring homomorphism `f : k →+* R`, if
the image of `α` on relative homology is contained in that of `β` with coefficients in the
`k`-module `k ⊗ M`, then so it is with coefficients in the `R`-module `M`. -/
private lemma range_homologyMap_le_of_restrictScalars {k : Type u} [CommRing k] (f : k →+* R)
    (M : ModuleCat.{u} R) (n : ℕ) {P P' Q : SSetPair.{u}} (α : P ⟶ Q) (β : P' ⟶ Q)
    (h : LinearMap.range (SSetPair.homologyMap α (ModuleCat.of k k ⊗
        (ModuleCat.restrictScalars.{u} f).obj M) n).hom ≤
      LinearMap.range (SSetPair.homologyMap β (ModuleCat.of k k ⊗
        (ModuleCat.restrictScalars.{u} f).obj M) n).hom) :
    LinearMap.range (SSetPair.homologyMap α M n).hom ≤
      LinearMap.range (SSetPair.homologyMap β M n).hom := by
  let e := homologyFunctorRestrictScalarsIso f M n
  rintro _ ⟨x, rfl⟩
  obtain ⟨z, hz⟩ := h ⟨(e.inv.app P).hom x, rfl⟩
  refine ⟨(e.hom.app P').hom z, ?_⟩
  refine (ConcreteCategory.congr_hom (e.hom.naturality β) z).symm.trans ?_
  refine (congrArg (e.hom.app Q).hom hz).trans ?_
  refine (ConcreteCategory.congr_hom (e.hom.naturality α) ((e.inv.app P).hom x)).trans ?_
  exact congrArg (SSetPair.homologyMap α M n)
    (ConcreteCategory.congr_hom (e.inv_hom_id_app P) x)

variable (C) (R)

/-- **The Serre spectral sequence of a product collapses from the second page on.** For the first
projection `p : B × F ⟶ B`, a relative CW complex `C ⊆ B`, a space `F` and a ring `R`, every
differential of every page `r ≥ 3` (the second page and beyond, in the numbering of
`TauCeti.filteredSpaceSpectralSequence`) of the Serre spectral sequence of `p` vanishes. In the
classical indexing, `d_r = 0` for all `r ≥ 2`. Nothing is assumed about the homology of `F`. -/
theorem serreSpectralSequence_fst_page_d_eq_zero (r : ℤ) (hr : 3 ≤ r) (pq pq' : ℤ × ℤ) :
    ((serreSpectralSequence C (fst B F) R).page r).d pq pq' = 0 := by
  by_cases hrel : (ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)).Rel pq pq'
  swap
  · exact ((serreSpectralSequence C (fst B F) R).page r).shape pq pq' hrel
  obtain ⟨p, q⟩ := pq
  obtain rfl : pq' = (p + r, q - r + 1) := by
    rw [← hrel]
    exact Prod.ext rfl (by simp only [Prod.snd_add]; lia)
  -- The source vanishes below the fibre degree `0`, the target below the column `0`.
  rcases le_or_gt 0 (p + 2 * q) with h | h
  · exact SpectralSequence.page_d_eq_zero_of_le _ le_rfl (Or.inl
      (isZero_serreSpectralSequence_page_two_X mem_serreFibrations_fst R C (p, q) h)) r (by lia)
  rcases le_or_gt (q - r + 1) (-2) with h' | h'
  · exact SpectralSequence.page_d_eq_zero_of_le _ le_rfl (Or.inr
      (isZero_serreSpectralSequence_page_two_X_of_snd_le_neg_two R C (p + r, q - r + 1) h')) r
      (by lia)
  obtain ⟨c, hc⟩ : ∃ c : ℕ, q = c + 1 := ⟨(q - 1).toNat, by lia⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ, p + q = -((c + 1 + b + 1 : ℕ) : ℤ) :=
    ⟨(-(p + q) - q - 1).toNat, by lia⟩
  refine filteredSpaceSpectralSequence_page_d_eq_zero_of_forall_comp_eq_zero _ _ r hr p q (-1)
    (by lia) (c + 1 + b + 1) hb fun Z φ hφ ↦ ?_
  -- Over `ℤ`, with the abelian group `R` as coefficients, the first-page cycles at `(p, q)` lift
  -- to `(E_{q+1}, E_{-1})`; images on homology do not depend on the ring of scalars.
  have : IsPrincipalIdealRing (ULift.{u} ℤ) :=
    .of_surjective ULift.ringEquiv.symm.toRingHom ULift.ringEquiv.symm.surjective
  have hle := range_homologyMap_le_of_restrictScalars
    ((Int.castRingHom R).comp ULift.ringEquiv.toRingHom) (ModuleCat.of R R) (c + 1 + b + 1) _ _
    (range_singularHomologyMap_totalToOuter_le (C := C) F _ q c b hc)
  ext x
  obtain ⟨z, hz⟩ := hle ⟨x, rfl⟩
  exact (congrArg φ.hom hz).symm.trans (ConcreteCategory.congr_hom hφ z)

/-- **The Serre spectral sequence of a product degenerates at the second page.** For the first
projection `p : B × F ⟶ B`, a relative CW complex `C ⊆ B`, a space `F` and a ring `R`, the Serre
spectral sequence of `p` degenerates at the page numbered `3`, the classical `E²` page. -/
theorem serreSpectralSequence_fst_degeneratesAt :
    (serreSpectralSequence C (fst B F) R).DegeneratesAt 3 :=
  ((serreSpectralSequence C (fst B F) R).degeneratesAt_iff 3).2
    fun r hr _ _ ↦ serreSpectralSequence_fst_page_d_eq_zero C F R r hr _ _

end TopCat

end TauCeti
