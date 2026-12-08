/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Fibration.CellFiber
public import TauCeti.AlgebraicTopology.Cohomology.Point
public import TauCeti.Topology.CWComplex.Classical.Zero

/-!
# Fibrations over even cells with fibres of even cohomology

Let `p : E ⟶ B` be a Serre fibration and `C ⊆ B` a relative CW complex with skeleta
`Xⁿ = skeletonLT C (n + 1)`, and let `M` be a module over a ring `R`. Suppose that `C` has no
cells of odd dimension, and that the fibre `Fⱼ = p⁻¹(χⱼ(0))` over the centre of every cell has no
cohomology in odd degrees. Then the cohomology of `p⁻¹(Xⁿ)` relative to `p⁻¹(Xⁿ⁻¹)`, which is
`∏ⱼ Hq(Fⱼ; M)` in degree `q + n` (`TauCeti.TopCat.preimageSkeletonPairSingularCohomologyIsoPi`),
vanishes in every odd degree
(`TauCeti.TopCat.isZero_singularCohomology_preimageSkeletonPair_of_odd`): either `n` is odd and
there are no `n`-cells, or `n` is even and `q` is odd.

By the exact sequence of the pair `(p⁻¹(Xⁿ), p⁻¹(Xⁿ⁻¹))`, the restriction
`Hᵐ(p⁻¹(Xⁿ); M) ⟶ Hᵐ(p⁻¹(Xⁿ⁻¹); M)` is therefore surjective in every even degree `m`
(`TauCeti.TopCat.epi_singularCohomologyMap_preimageSkeletonPair_map_of_even`), and so is the
restriction between any two stages of the filtration
(`TauCeti.TopCat.epi_singularCohomologyMap_inclusion_preimage_skeletonLT_of_even`). If moreover
the preimage of the base `D` has no odd cohomology, as when `D` is empty, then neither has any
stage `p⁻¹(skeletonLT C n)` (`TauCeti.TopCat.isZero_singularCohomology_preimage_skeletonLT_of_odd`).

Over a finite-dimensional CW complex `B`, the stage `p⁻¹(skeletonLT univ n)` is all of `E` for
every large `n` (`TauCeti.TopCat.exists_preimage_skeletonLT_eq_univ`), and is then isomorphic to `E`
through the inclusion (`TauCeti.TopCat.preimageIsoOfEqUniv`). So if `B` has no cells of odd
dimension and the fibre over the centre of every cell has no odd cohomology, then `E` has no
cohomology in odd degrees (`TauCeti.TopCat.isZero_singularCohomology_of_evenCells_of_odd`). If
moreover `B` has exactly one zero-cell, the zero-skeleton is a point `b` and restriction
`Hᵐ(E; M) ⟶ Hᵐ(p⁻¹(b); M)` to the fibre over it is surjective in every degree `m`
(`TauCeti.TopCat.epi_singularCohomologyMap_fiberι_of_evenCells`).

In the language of the cohomological Serre spectral sequence, the first page is concentrated in
even total degrees, so the spectral sequence degenerates and every class of a fibre is the
restriction of a class of the total space. The argument here uses only the exact sequences of the
pairs of consecutive stages. It applies to the finite Borel constructions of a torus, whose bases
`(CPⁿ)^ι` have cells in even dimensions only, and it is the input of equivariant formality for
torus spaces without odd cohomology.

## Main results

* `TauCeti.TopCat.isZero_singularCohomology_preimageSkeletonPair_of_odd`: the relative cohomology
  of consecutive stages vanishes in odd degrees.
* `TauCeti.TopCat.epi_singularCohomologyMap_inclusion_preimage_skeletonLT_of_even`: restriction
  between stages is surjective in even degrees.
* `TauCeti.TopCat.isZero_singularCohomology_preimage_skeletonLT_of_odd`: the stages have no odd
  cohomology.
* `TauCeti.TopCat.isZero_singularCohomology_of_evenCells_of_odd`: over a finite-dimensional CW
  complex with no odd cells, the total space has no odd cohomology.
* `TauCeti.TopCat.epi_singularCohomologyMap_fiberι_of_evenCells`: if moreover the base has one
  zero-cell, restriction to the fibre over it is surjective in every degree.

## References

* A. Hatcher,
  [*Spectral Sequences in Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/SSAT/SSch1.pdf),
  Chapter 1, Section 1.2 (fibrations with cohomology in even degrees only).
* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge University Press, 2001,
  Section 5.1.
-/

public section

noncomputable section

universe u

open CategoryTheory Limits Set Topology Topology.RelCWComplex

namespace TauCeti

namespace TopCat

variable {E B : _root_.TopCat.{u}} {p : E ⟶ B} [T2Space B] {C D : Set B} [RelCWComplex C D]
  (hp : serreFibrations p) (R : Type u) [Ring R] (k : Type*) [Ring k]
  [Linear k (ModuleCat.{u} R)] (M : ModuleCat.{u} R)

include hp in
/-- **Consecutive stages over even cells have no odd relative cohomology.** If the relative CW
complex `C` has no cells of odd dimension and the fibre over the centre of every cell has no odd
cohomology, then `Hᵐ(p⁻¹(Xⁿ), p⁻¹(Xⁿ⁻¹); M) = 0` for every odd `m`. -/
theorem isZero_singularCohomology_preimageSkeletonPair_of_odd
    (hcell : ∀ n, Odd n → IsEmpty (cell C n))
    (hfib : ∀ n (j : cell C n) q, Odd q →
      IsZero ((p.fiber (map n j 0)).singularCohomology (ModuleCat.of R R) k M q))
    (n : ℕ) {m : ℕ} (hm : Odd m) :
    IsZero ((preimageSkeletonPair p C n).singularCohomology (ModuleCat.of R R) k M m) := by
  rcases lt_or_ge m n with hmn | hnm
  · -- Below the cell dimension the relative cohomology vanishes for any Serre fibration.
    have h := isZero_singularCohomology_preimageSkeleton hp R k M C (n : ℤ) m (by lia)
    rwa [TopPair.ofInclusion_congr _
      (preimage_mono (f := p) (skeletonLT_subset_skeletonLT_succ C n))
      (preimageSkeleton_eq_preimage_skeletonLT p n _ rfl)
      (preimageSkeleton_eq_preimage_skeletonLT p (n + 1) _ (by lia))] at h
  · obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hnm
    refine IsZero.of_iso ((IsZero.iff_id_eq_zero _).2 (Pi.hom_ext _ _ fun j ↦ ?_))
      (preimageSkeletonPairSingularCohomologyIsoPi C hp R k M n q)
    rcases Nat.even_or_odd n with hn | hn
    · exact (hfib n j q ((Nat.odd_add.1 hm).2 hn)).eq_of_tgt _ _
    · exact (hcell n hn).elim j

include hp in
/-- **Restriction between consecutive stages over even cells is surjective in even degrees.**
Under the hypotheses of
`TauCeti.TopCat.isZero_singularCohomology_preimageSkeletonPair_of_odd`, the restriction
`Hᵐ(p⁻¹(Xⁿ); M) ⟶ Hᵐ(p⁻¹(Xⁿ⁻¹); M)` is surjective for every even `m`. -/
theorem epi_singularCohomologyMap_preimageSkeletonPair_map_of_even
    (hcell : ∀ n, Odd n → IsEmpty (cell C n))
    (hfib : ∀ n (j : cell C n) q, Odd q →
      IsZero ((p.fiber (map n j 0)).singularCohomology (ModuleCat.of R R) k M q))
    (n : ℕ) {m : ℕ} (hm : Even m) :
    Epi (_root_.TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := k) (M := M)
      (preimageSkeletonPair p C n).map m) :=
  ((preimageSkeletonPair p C n).singularCohomology_exact_subspace (ModuleCat.of R R) k M m
    (m + 1)).epi_f ((isZero_singularCohomology_preimageSkeletonPair_of_odd hp R k M hcell hfib n
      hm.add_one).eq_of_tgt _ _)

include hp in
/-- **Restriction between stages over even cells is surjective in even degrees.** Under the
hypotheses of `TauCeti.TopCat.isZero_singularCohomology_preimageSkeletonPair_of_odd`, for `a ≤ b`
the restriction `Hᵐ(p⁻¹(skeletonLT C b); M) ⟶ Hᵐ(p⁻¹(skeletonLT C a); M)` is surjective for
every even `m`. -/
theorem epi_singularCohomologyMap_inclusion_preimage_skeletonLT_of_even
    (hcell : ∀ n, Odd n → IsEmpty (cell C n))
    (hfib : ∀ n (j : cell C n) q, Odd q →
      IsZero ((p.fiber (map n j 0)).singularCohomology (ModuleCat.of R R) k M q))
    {a b : ℕ} (hab : a ≤ b) {m : ℕ} (hm : Even m) :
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
    -- Restricting from stage `b + 1` to stage `a` passes through stage `b`.
    have h : _root_.TopCat.ofHom (ContinuousMap.inclusion (preimage_mono (f := p)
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
          (skeletonLT_subset_skeletonLT_succ C b)))) m) :=
      epi_singularCohomologyMap_preimageSkeletonPair_map_of_even hp R k M hcell hfib b hm
    rw [h, _root_.TopCat.singularCohomologyMap_comp]
    infer_instance

include hp in
/-- **Stages over even cells have no odd cohomology.** Under the hypotheses of
`TauCeti.TopCat.isZero_singularCohomology_preimageSkeletonPair_of_odd`, if the preimage of the
base `D` has no odd cohomology, as when `D` is empty, then `Hᵐ(p⁻¹(skeletonLT C n); M) = 0` for
every `n` and every odd `m`. -/
theorem isZero_singularCohomology_preimage_skeletonLT_of_odd
    (hcell : ∀ n, Odd n → IsEmpty (cell C n))
    (hfib : ∀ n (j : cell C n) q, Odd q →
      IsZero ((p.fiber (map n j 0)).singularCohomology (ModuleCat.of R R) k M q))
    (hD : ∀ m, Odd m → IsZero
      ((_root_.TopCat.of (p ⁻¹' D : Set E)).singularCohomology (ModuleCat.of R R) k M m))
    (n : ℕ) {m : ℕ} (hm : Odd m) :
    IsZero ((_root_.TopCat.of (p ⁻¹' (skeletonLT C (n : ℕ∞) : Set B) : Set E)).singularCohomology
      (ModuleCat.of R R) k M m) := by
  induction n with
  | zero => rw [Nat.cast_zero, skeletonLT_zero_eq_base]; exact hD m hm
  | succ n ih =>
    -- In the exact sequence `Hᵐ(p⁻¹(Xⁿ), p⁻¹(Xⁿ⁻¹)) ⟶ Hᵐ(p⁻¹(Xⁿ)) ⟶ Hᵐ(p⁻¹(Xⁿ⁻¹))` both outer
    -- terms vanish.
    exact ((preimageSkeletonPair p C n).singularCohomology_exact_space (ModuleCat.of R R) k M
      m).isZero_X₂
        ((isZero_singularCohomology_preimageSkeletonPair_of_odd hp R k M hcell hfib n hm).eq_of_src
          _ _) (ih.eq_of_tgt _ _)

omit [T2Space B] in
/-- If the preimage `p⁻¹(S)` is all of `E`, it is isomorphic to `E` through the inclusion. -/
def preimageIsoOfEqUniv {S : Set B} (h : p ⁻¹' S = univ) : _root_.TopCat.of (p ⁻¹' S) ≅ E :=
  _root_.TopCat.isoOfHomeo ((Homeomorph.setCongr h).trans (Homeomorph.Set.univ E))

omit [T2Space B] in
/-- The isomorphism `TauCeti.TopCat.preimageIsoOfEqUniv` sends a point of `p⁻¹(S)` to itself. -/
@[simp]
theorem preimageIsoOfEqUniv_hom_apply {S : Set B} (h : p ⁻¹' S = univ)
    (x : _root_.TopCat.of (p ⁻¹' S)) : (preimageIsoOfEqUniv h).hom x = x.val :=
  (rfl)

/-! ### A finite-dimensional base with one zero-cell -/

section Univ

variable [CWComplex (univ : Set B)] [RelCWComplex.FiniteDimensional (univ : Set B)]

variable (p) in
/-- Over a finite-dimensional CW complex `B`, the stage `p⁻¹(skeletonLT univ n)` of the filtration
is all of `E` for every large `n`. -/
theorem exists_preimage_skeletonLT_eq_univ :
    ∃ N : ℕ, ∀ n ≥ N, p ⁻¹' (skeletonLT (univ : Set B) (n : ℕ∞) : Set B) = univ :=
  (exists_skeletonLT_eq_complex (univ : Set B)).imp fun _ hN n hn ↦ by
    rw [hN n hn, preimage_univ]

include hp in
/-- **The total space over even cells has no odd cohomology.** Let `p : E ⟶ B` be a Serre
fibration over a finite-dimensional CW complex `B` without cells of odd dimension, and suppose that
the fibre over the centre of every cell has no odd cohomology. Then `Hᵐ(E; M) = 0` for every odd
`m`. -/
theorem isZero_singularCohomology_of_evenCells_of_odd
    (hcell : ∀ n, Odd n → IsEmpty (cell (univ : Set B) n))
    (hfib : ∀ n (j : cell (univ : Set B) n) q, Odd q →
      IsZero ((p.fiber (map n j 0)).singularCohomology (ModuleCat.of R R) k M q))
    {m : ℕ} (hm : Odd m) : IsZero (E.singularCohomology (ModuleCat.of R R) k M m) := by
  obtain ⟨N, hN⟩ := exists_preimage_skeletonLT_eq_univ p
  have hD (q : ℕ) (_ : Odd q) : IsZero ((_root_.TopCat.of (p ⁻¹' (∅ : Set B) : Set E)
      ).singularCohomology (ModuleCat.of R R) k M q) := by
    have : IsEmpty (_root_.TopCat.of (p ⁻¹' (∅ : Set B) : Set E)) := by
      simp only [preimage_empty]
      infer_instance
    exact isZero_singularCohomology_of_isEmpty _ _ _ _ q
  exact (isZero_singularCohomology_preimage_skeletonLT_of_odd hp R k M hcell hfib hD N hm).of_iso
    (asIso (_root_.TopCat.singularCohomologyMap (preimageIsoOfEqUniv (hN N le_rfl)).hom m))

include hp in
/-- **Every fibre class over a zero-cell extends to the total space.** Let `p : E ⟶ B` be a Serre
fibration over a finite-dimensional CW complex `B` with one zero-cell `j` and no cells of odd
dimension, and suppose that the fibre over the centre of every cell has no odd cohomology. Then
restriction `Hᵐ(E; M) ⟶ Hᵐ(p⁻¹(b); M)` to the fibre over the point `b = χⱼ(0)` of the zero-cell is
surjective in every degree `m`. -/
theorem epi_singularCohomologyMap_fiberι_of_evenCells [Subsingleton (cell (univ : Set B) 0)]
    (hcell : ∀ n, Odd n → IsEmpty (cell (univ : Set B) n))
    (hfib : ∀ n (j : cell (univ : Set B) n) q, Odd q →
      IsZero ((p.fiber (map n j 0)).singularCohomology (ModuleCat.of R R) k M q))
    (j : cell (univ : Set B) 0) (m : ℕ) :
    Epi (_root_.TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := k) (M := M)
      (p.fiberι (map 0 j 0)) m) := by
  rcases Nat.even_or_odd m with hm | hm
  swap
  · exact (hfib 0 j m hm).epi _
  obtain ⟨N, hN⟩ := exists_preimage_skeletonLT_eq_univ p
  have hE := hN (N + 1) (by lia)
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
      (preimageIsoOfEqUniv hE).hom := by
    ext x
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, preimageIsoOfEqUniv_hom_apply,
      TopCat.Hom.fiberι_apply]
    simp [Homeomorph.setCongr]
  have := epi_singularCohomologyMap_inclusion_preimage_skeletonLT_of_even hp R k M hcell hfib
    (by lia : 1 ≤ N + 1) hm
  rw [hfac, _root_.TopCat.singularCohomologyMap_comp, _root_.TopCat.singularCohomologyMap_comp]
  infer_instance

end Univ

end TopCat

end TauCeti
