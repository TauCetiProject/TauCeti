/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothSingular.DeRham.Equiv
import TauCeti.AlgebraicTopology.Cohomology.Slant
import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient
import TauCeti.Geometry.Manifold.Topology

/-!
# De Rham cohomology of a product with an acyclic factor

Let `N` be a connected manifold whose de Rham cohomology vanishes in the degrees `1, …, n`. Then
pullback along the projection `N × M → M` is bijective on de Rham cohomology in every degree up to
`n` (`TauCeti.deRhamCohomology.map_snd_bijective`). It is injective for every nonempty `N`, since
the projection has a section, so the content is surjectivity.

By de Rham's theorem and the universal coefficient theorem, the real singular homology of `N`
vanishes in the degrees `1, …, n`. A singular class on `N × M` comes from `M` as soon as its slant
products with the classes of `N` of positive degree vanish
(`TopCat.mem_range_singularCohomologyMap_snd_iff`), and here there are no such classes. De Rham's
theorem and its naturality carry this back to forms.

This is the case of the Künneth theorem that a finite-dimensional approximation of the Borel
construction uses: there `N` is a highly connected manifold with a free action, for instance a
sphere of large dimension.

## Main results

* `TauCeti.subsingleton_singularHomology_of_subsingleton_deRhamCohomology`: if `Hᵏ(N) = 0` in
  de Rham cohomology, then `H_k(N; ℝ) = 0`.
* `TauCeti.deRhamCohomology.map_snd_bijective`: pullback along `N × M → M` is bijective up to
  degree `n` when `N` is connected and acyclic in the degrees `1, …, n`.
* `TauCeti.exists_sub_mpullback_snd_mem_exactForms`: for such `N`, every closed form of degree `n`
  on `N × M` differs by an exact form from the pullback of a closed form on `M`.

## References

* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, Graduate Texts in Mathematics
  82, Springer, 1982, §5 (the Künneth formula).
-/

public section

noncomputable section

open CategoryTheory AlgebraicTopology MonoidalCategory Function
open scoped Manifold ContDiff

namespace TauCeti

variable {F K : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace K] {J : ModelWithCorners ℝ F K} {N : Type} [TopologicalSpace N]
  [ChartedSpace K N] [T2Space N] [SigmaCompactSpace N] [IsManifold J ∞ N]

variable (J N) in
/-- If the de Rham cohomology of `N` vanishes in degree `k`, so does its real singular homology. -/
theorem subsingleton_singularHomology_of_subsingleton_deRhamCohomology (k : ℕ)
    [Subsingleton (deRhamCohomology J N k)] :
    Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℝ) k).obj (ModuleCat.of ℝ ℝ)).obj
      (TopCat.of N)) := by
  let e := (deRhamEquiv J N k).trans
    ((TopCat.of N).singularKroneckerLinearEquivOfProjectiveHomology
      (ModuleCat.of ℝ ℝ) (ModuleCat.of ℝ ℝ) k)
  have : Subsingleton (Module.Dual ℝ (((singularHomologyFunctor (ModuleCat.{0} ℝ) k).obj
      (ModuleCat.of ℝ ℝ)).obj (TopCat.of N))) := e.symm.injective.subsingleton
  exact (Module.subsingleton_dual_iff ℝ).1 this

variable {E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M : Type} [TopologicalSpace M]
  [ChartedSpace H' M] [T2Space M] [SigmaCompactSpace M] [IsManifold I' ∞ M]

omit [FiniteDimensional ℝ F] [T2Space N] [SigmaCompactSpace N] [FiniteDimensional ℝ E'] [T2Space M]
  [SigmaCompactSpace M] in
variable (J N I' M) in
/-- Pullback along the projection `N × M → M` is injective on de Rham cohomology when `N` is
nonempty: a slice `x ↦ (y, x)` is a section of the projection. -/
theorem deRhamCohomology.map_snd_injective [Nonempty N] (n : ℕ) :
    Injective (deRhamCohomology.map (Prod.snd : N × M → M)
      (contMDiff_snd (I := J) (J := I')) n) := by
  obtain ⟨y⟩ := ‹Nonempty N›
  refine LeftInverse.injective (g := deRhamCohomology.map (Prod.mk y)
    (contMDiff_const.prodMk contMDiff_id) n) fun c ↦ ?_
  have h := LinearMap.congr_fun (deRhamCohomology.map_comp (I := I') (I' := J.prod I') (I'' := I')
    (Prod.mk y) (Prod.snd : N × M → M) (contMDiff_const.prodMk contMDiff_id) contMDiff_snd n) c
  exact h.symm.trans (LinearMap.congr_fun (deRhamCohomology.map_id (I := I') (M := M) n) c)

/-- **Classes on a product with an acyclic factor come from the other factor.** If `N` is connected
and its de Rham cohomology vanishes in the degrees `1, …, n`, then every de Rham class of degree
`n` on `N × M` is pulled back from `M`. -/
theorem deRhamCohomology.map_snd_surjective [PreconnectedSpace N] [Nonempty N] {n : ℕ}
    (h : ∀ i, 0 < i → i ≤ n → Subsingleton (deRhamCohomology J N i)) :
    Surjective (deRhamCohomology.map (Prod.snd : N × M → M)
      (contMDiff_snd (I := J) (J := I')) n) := by
  have : PathConnectedSpace N := J.pathConnectedSpace N
  intro c
  have key : deRhamHom (J.prod I') (N × M) n c ∈ LinearMap.range
      (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} ℝ)) (k := ℝ) (M := ModuleCat.of ℝ ℝ)
        (CartesianMonoidalCategory.snd (TopCat.of N) (TopCat.of M)) n).hom := by
    refine (TopCat.mem_range_singularCohomologyMap_snd_iff (TopCat.of N) (TopCat.of M) _).2 ?_
    intro p q hpq x hp
    have := h p (Nat.pos_of_ne_zero hp) (by omega)
    have := subsingleton_singularHomology_of_subsingleton_deRhamCohomology J N p
    obtain rfl : x = 0 := Subsingleton.elim (α := ((singularHomologyFunctor (ModuleCat.{0} ℝ) p).obj
      (ModuleCat.of ℝ ℝ)).obj (TopCat.of N)) x 0
    rw [map_zero]
    exact LinearMap.zero_apply _
  obtain ⟨b, hb⟩ := key
  obtain ⟨a, rfl⟩ := (bijective_deRhamHom I' M n).surjective b
  refine ⟨a, (bijective_deRhamHom (J.prod I') (N × M) n).injective ?_⟩
  rw [deRhamHom_map]
  exact hb

/-- **Closed forms on a product with an acyclic factor.** If `N` is connected and its de Rham
cohomology vanishes in the degrees `1, …, n`, then every closed form of degree `n` on `N × M` is the
sum of the pullback of a closed form on `M` and an exact form. -/
theorem exists_sub_mpullback_snd_mem_exactForms [PreconnectedSpace N] [Nonempty N] {n : ℕ}
    (h : ∀ i, 0 < i → i ≤ n → Subsingleton (deRhamCohomology J N i))
    {β : SmoothForm (J.prod I') (N × M) ℝ n} (hβ : β ∈ closedForms (J.prod I') (N × M) n) :
    ∃ α : closedForms I' M n,
      β - SmoothForm.mpullback Prod.snd contMDiff_snd α.val ∈
        exactForms (J.prod I') (N × M) n := by
  obtain ⟨c, hc⟩ := deRhamCohomology.map_snd_surjective (I' := I') (M := M) h
    (deRhamCohomology.mk (J.prod I') n ⟨β, hβ⟩)
  obtain ⟨α, rfl⟩ := deRhamCohomology.mk_surjective I' n c
  rw [deRhamCohomology.map_mk, eq_comm, deRhamCohomology.mk_eq_mk_iff,
    closedForms.coe_mpullback] at hc
  exact ⟨α, hc⟩

/-- **De Rham cohomology of a product with an acyclic factor.** If `N` is connected and its de Rham
cohomology vanishes in the degrees `1, …, n`, then pullback along the projection `N × M → M` is
bijective on de Rham cohomology of degree `n`. -/
theorem deRhamCohomology.map_snd_bijective [PreconnectedSpace N] [Nonempty N] {n : ℕ}
    (h : ∀ i, 0 < i → i ≤ n → Subsingleton (deRhamCohomology J N i)) :
    Bijective (deRhamCohomology.map (Prod.snd : N × M → M)
      (contMDiff_snd (I := J) (J := I')) n) :=
  ⟨deRhamCohomology.map_snd_injective J N I' M n, deRhamCohomology.map_snd_surjective h⟩

end TauCeti
