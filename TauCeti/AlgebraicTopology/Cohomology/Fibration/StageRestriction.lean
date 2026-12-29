/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Relative
public import TauCeti.AlgebraicTopology.Singular.Fibration.Cells
public import TauCeti.Topology.CWComplex.Classical.Zero

/-!
# Restriction of cohomology to the stages of the skeletal filtration

Let `p : E ⟶ B` be a map and `C ⊆ B` a relative CW complex with skeleta `Xⁿ = skeletonLT C (n + 1)`.
The preimages `p⁻¹(skeletonLT C n)` filter `E`. If, in a degree `m`, restriction
`Hᵐ(p⁻¹(Xⁿ); M) ⟶ Hᵐ(p⁻¹(Xⁿ⁻¹); M)` between consecutive stages is surjective for all `n` with
`a ≤ n < b`, then so is restriction from the stage `p⁻¹(skeletonLT C b)` to the stage
`p⁻¹(skeletonLT C a)`
(`TauCeti.TopCat.epi_singularCohomologyMap_inclusion_preimage_skeletonLT`).

Over a finite-dimensional CW complex `B` with one zero-cell the last stage is `E` and the first one
is the fibre over the zero-cell. So if restriction between consecutive stages is surjective in
degree `m`, every class of degree `m` of this fibre is the restriction of a class of `E`
(`TauCeti.TopCat.epi_singularCohomologyMap_fiberι_of_forall_epi`). For a Serre fibration, the
hypothesis says that the differentials of the spectral sequence vanish on the total degree `m`. It
holds for even `m` when the base has even cells and the fibre has even cohomology, and it holds when
the cohomology of `E` in degree `m` has the largest dimension that the fibres allow.

## Main results

* `TauCeti.TopCat.epi_singularCohomologyMap_inclusion_preimage_skeletonLT`: restriction between two
  stages is surjective if restriction between consecutive ones is.
* `TauCeti.TopCat.epi_singularCohomologyMap_fiberι_of_forall_epi`: restriction to the fibre over the
  only zero-cell is surjective if restriction between consecutive stages is.

## References

* A. Hatcher,
  [*Spectral Sequences in Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/SSAT/SSch1.pdf),
  Chapter 1, Section 1.2.
-/

public section

noncomputable section

universe u

open CategoryTheory Set Topology Topology.RelCWComplex

namespace TauCeti.TopCat

variable {E B : _root_.TopCat.{u}} {p : E ⟶ B} [T2Space B]
  {R : Type u} [Ring R] {k : Type*} [Ring k] [Linear k (ModuleCat.{u} R)] {M : ModuleCat.{u} R}
  {m : ℕ}

/-- **Restriction between stages is surjective if it is between consecutive ones.** If the
restriction `Hᵐ(p⁻¹(Xⁿ); M) ⟶ Hᵐ(p⁻¹(Xⁿ⁻¹); M)` is surjective for every `n` with `a ≤ n < b`, then
so is the restriction `Hᵐ(p⁻¹(skeletonLT C b); M) ⟶ Hᵐ(p⁻¹(skeletonLT C a); M)`. -/
theorem epi_singularCohomologyMap_inclusion_preimage_skeletonLT {C D : Set B} [RelCWComplex C D]
    {a b : ℕ} (hab : a ≤ b)
    (h : ∀ n, a ≤ n → n < b → Epi (_root_.TopCat.singularCohomologyMap (R := ModuleCat.of R R)
      (k := k) (M := M) (preimageSkeletonPair p C n).map m)) :
    Epi (_root_.TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := k) (M := M)
      (_root_.TopCat.ofHom (ContinuousMap.inclusion (preimage_mono (f := p)
        (skeletonLT_mono (C := C) (Nat.cast_le.2 hab : (a : ℕ∞) ≤ b))))) m) := by
  induction b, hab using Nat.le_induction with
  | base =>
    have h : _root_.TopCat.ofHom (ContinuousMap.inclusion (preimage_mono (f := p)
        (skeletonLT_mono (C := C) (le_refl (a : ℕ∞))))) = 𝟙 _ := by
      ext
      rfl
    rw [h, _root_.TopCat.singularCohomologyMap_id]
    infer_instance
  | succ b hab ih =>
    have := ih fun n han hnb ↦ h n han (hnb.trans b.lt_succ_self)
    -- Restricting from stage `b + 1` to stage `a` passes through stage `b`.
    have hfac : _root_.TopCat.ofHom (ContinuousMap.inclusion (preimage_mono (f := p)
        (skeletonLT_mono (C := C)
          (Nat.cast_le.2 (hab.trans b.le_succ) : (a : ℕ∞) ≤ (b + 1 : ℕ))))) =
        _root_.TopCat.ofHom (ContinuousMap.inclusion (preimage_mono (f := p)
          (skeletonLT_mono (C := C) (Nat.cast_le.2 hab : (a : ℕ∞) ≤ b)))) ≫
        _root_.TopCat.ofHom (ContinuousMap.inclusion (preimage_mono (f := p)
          (skeletonLT_subset_skeletonLT_succ C b))) := by
      ext
      rfl
    -- The second inclusion is the embedding of the pair of consecutive stages.
    have : Epi (_root_.TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := k) (M := M)
        (_root_.TopCat.ofHom (ContinuousMap.inclusion (preimage_mono (f := p)
          (skeletonLT_subset_skeletonLT_succ C b)))) m) := h b hab b.lt_succ_self
    rw [hfac, _root_.TopCat.singularCohomologyMap_comp]
    infer_instance

/-- **Fibre classes over the zero-cell extend if restriction between consecutive stages is
surjective.** Let `B` be a finite-dimensional CW complex with one zero-cell `j`. If the restriction
`Hᵐ(p⁻¹(Xⁿ); M) ⟶ Hᵐ(p⁻¹(Xⁿ⁻¹); M)` is surjective for every `n ≥ 1`, then so is the restriction
`Hᵐ(E; M) ⟶ Hᵐ(p⁻¹(b); M)` to the fibre over the point `b = χⱼ(0)`. -/
theorem epi_singularCohomologyMap_fiberι_of_forall_epi [CWComplex (univ : Set B)]
    [RelCWComplex.FiniteDimensional (univ : Set B)] [Subsingleton (cell (univ : Set B) 0)]
    (h : ∀ n, 1 ≤ n → Epi (_root_.TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := k)
      (M := M) (preimageSkeletonPair p (univ : Set B) n).map m))
    (j : cell (univ : Set B) 0) :
    Epi (_root_.TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := k) (M := M)
      (p.fiberι (map 0 j 0)) m) := by
  obtain ⟨N, hN⟩ := exists_skeletonLT_eq_complex (univ : Set B)
  have hE : p ⁻¹' (skeletonLT (univ : Set B) ((N + 1 : ℕ) : ℕ∞) : Set B) = univ := by
    rw [hN (N + 1) (by lia), preimage_univ]
  -- The zero-skeleton is the point `χⱼ(0)`, since `j` is the only zero-cell.
  have h₁ : p ⁻¹' {map 0 j 0} = p ⁻¹' (skeletonLT (univ : Set B) ((1 : ℕ) : ℕ∞) : Set B) := by
    have hsub : (skeletonLT (univ : Set B) ((1 : ℕ) : ℕ∞) : Set B).Subsingleton :=
      Set.subsingleton_coe _ |>.1 (zeroCellEquiv (univ : Set B)).symm.injective.subsingleton
    rw [hsub.eq_singleton_of_mem (map_mem_skeletonLT_succ j (norm_zero.trans_le zero_le_one))]
  -- Restriction to the fibre is restriction from `E` to the stage `p⁻¹(skeletonLT univ (N + 1))`,
  -- which is all of `E`, then to the stage `p⁻¹(skeletonLT univ 1)`, which is the fibre.
  have hfac : p.fiberι (map 0 j 0) = (_root_.TopCat.isoOfHomeo (Homeomorph.setCongr h₁)).hom ≫
      _root_.TopCat.ofHom (ContinuousMap.inclusion (preimage_mono (f := p)
        (skeletonLT_mono (C := (univ : Set B))
          (Nat.cast_le.2 (by lia) : ((1 : ℕ) : ℕ∞) ≤ (N + 1 : ℕ))))) ≫
      (p.preimageIsoOfEqUniv hE).hom := by
    ext x
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
      TopCat.Hom.preimageIsoOfEqUniv_hom_apply, TopCat.Hom.fiberι_apply]
    simp [Homeomorph.setCongr]
  have := epi_singularCohomologyMap_inclusion_preimage_skeletonLT (p := p) (C := (univ : Set B))
    (by lia : 1 ≤ N + 1) fun n hn _ ↦ h n hn
  rw [hfac, _root_.TopCat.singularCohomologyMap_comp, _root_.TopCat.singularCohomologyMap_comp]
  infer_instance

end TauCeti.TopCat
