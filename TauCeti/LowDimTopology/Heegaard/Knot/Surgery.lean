/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.Knot.AlexanderFiltration
public import TauCeti.LowDimTopology.Heegaard.Knot.BasepointSwap

/-!
# The complexes `A_s` and the maps `v_s` and `h_s` of the knot surgery mapping cone

Let `(Σ, α, β, w, z)` be a doubly pointed Heegaard diagram of a knot `K` in a closed
three-manifold `Y`, with an Alexander grading `A` of its generators:
`A(x) - A(y) = n_z(D) - n_w(D)` for every domain `D` from `x` to `y`. The integer surgery formula
of Ozsváth and Szabó computes the Heegaard Floer homology of the surgeries on `K` as the homology
of a mapping cone built from the subcomplexes of the knot complex `CFK^∞`, with basis the cells
`[x, i, j]` with `j - i = A(x)`. In the minus convention these are, for every integer `s`,

`A_s = C{max(i, j - s) ≤ 0}` and `B = C{i ≤ 0}`,

(`TauCeti.HeegaardRegionSystem.knotInfinitySurgerySubmodule`, and
`TauCeti.HeegaardRegionSystem.knotInfinityMinusSubmodule`), both subcomplexes because the
differential increases neither index, and two maps out of `A_s`:

* the **vertical map** `v_s : A_s → B`, the inclusion. Forgetting the second index identifies `B`
  with `CF⁻(Y)` of the diagram pointed at `w`, the cell `[x, i, j]` going to `U ^ (-i) x`, so `v_s`
  is read as a map to the chains of `CF⁻(Σ, α, β, w)`
  (`TauCeti.HeegaardRegionSystem.knotSurgeryVerticalMap`);
* the **horizontal map**, the inclusion of `A_s` into `C{j ≤ s}`, followed by the shift by
  `(s, s)` onto `C{j ≤ 0}` and by the identification of `C{j ≤ 0}` with `CF⁻(Y)` of the diagram
  pointed at `z`, the cell `[x, i, j]` going to `U ^ (-j) x`. Altogether `[x, i, j]` goes to
  `U ^ (s - j) x` in the chains of `CF⁻(Σ, α, β, z)`
  (`TauCeti.HeegaardRegionSystem.knotSurgeryHorizontalMap`). The identification of `C{j ≤ 0}` is
  that of `C{i ≤ 0}` for the diagram with the basepoints exchanged
  (`TauCeti.LowDimTopology.Heegaard.Knot.BasepointSwap`).

The map `h_s : A_s → B` of the mapping cone is the horizontal map followed by a chain homotopy
equivalence `CF⁻(Σ, α, β, z) → CF⁻(Σ, α, β, w)` between the two diagrams of `Y`, coming from
Heegaard moves; this equivalence is not constructed here. The mapping cone of `n`-surgery is that of
`⊕_s A_s → ⊕_s B_s`, the map `v_s` going to `B_s` and `h_s` to `B_{s + n}`.

The results of this file are the following.

* `A_s` is a subcomplex of `CFK^∞` contained in `B` and increasing with `s`
  (`knotInfinitySurgerySubmodule_le_comap_knotInfinityDifferential`,
  `knotInfinitySurgerySubmodule_le_knotInfinityMinusSubmodule`,
  `knotInfinitySurgerySubmodule_mono`).
* Both maps are injective chain maps: the vertical map intertwines the differential of `A_s` with
  the minus differential of the diagram pointed at `w`
  (`knotSurgeryVerticalMap_restrict_knotInfinityDifferential`), and the horizontal map with that
  of the diagram pointed at `z`
  (`knotSurgeryHorizontalMap_restrict_knotInfinityDifferential`).
* The image of the vertical map is the level `F_s` of the Alexander filtration of `CF⁻(Y)`
  (`range_knotSurgeryVerticalMap`), spanned by the chains `U ^ k x` with `A(x) - k ≤ s`.
* **Large and small `s`.** The vertical map is onto exactly when `A(x) ≤ s` for every generator
  `x` (`knotSurgeryVerticalMap_surjective_iff`), and the horizontal map exactly when `s ≤ A(x)` for
  every generator `x` (`knotSurgeryHorizontalMap_surjective_iff`). Equivalently `A_s = B` exactly
  when `s` is at least every Alexander grading, and `A_s = C{j ≤ s}` exactly when `s` is at most
  every Alexander grading (`knotInfinitySurgerySubmodule_eq_knotInfinityMinusSubmodule_iff`,
  `knotInfinitySurgerySubmodule_eq_comap_knotInfinityFiltration_iff`). For a diagram with finitely
  many generators, `v_s` is thus an isomorphism for all large `s` and the horizontal map for all
  small `s`, which is what truncates the mapping cone to finitely many `s`.

As for the other differentials of `TauCeti.HeegaardRegionSystem`, these are counts of domains rather
than of holomorphic disks, and `∂ ∘ ∂ = 0` is not proved here.

## Main definitions

* `TauCeti.HeegaardRegionSystem.knotInfinitySurgerySubmodule`: the subcomplex
  `A_s = C{max(i, j - s) ≤ 0}` of `CFK^∞`.
* `TauCeti.HeegaardRegionSystem.knotSurgeryVerticalMap`: the vertical map from `A_s` to the chains
  of `CF⁻` of the diagram pointed at `w`, `[x, i, j] ↦ U ^ (-i) x`.
* `TauCeti.HeegaardRegionSystem.knotSurgeryHorizontalMap`: the horizontal map from `A_s` to the
  chains of `CF⁻` of the diagram pointed at `z`, `[x, i, j] ↦ U ^ (s - j) x`.

## References

* P. Ozsváth and Z. Szabó, *Knot Floer homology and integer surgeries*, Algebr. Geom. Topol. **8**
  (2008), [arXiv:math/0410300](https://arxiv.org/abs/math/0410300) (the complexes `A_s` and `B`,
  the maps `v_s` and `h_s`, and the mapping cone, in the plus convention).
* C. Manolescu and P. Ozsváth, *Heegaard Floer homology and integer surgeries on links*,
  [arXiv:1011.1317](https://arxiv.org/abs/1011.1317) (the knot case in the minus convention,
  `A⁻_s = C{max(i, j - s) ≤ 0}`).
-/

public section

open Polynomial

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  {H : HeegaardRegionSystem n Point Region Basepoint} {A : H.Generator → ℤ} {s : ℤ}

section Submodule

variable (H) in
/-- The subcomplex `A_s = C{max(i, j - s) ≤ 0}` of `CFK^∞` for an Alexander grading `A`: the chains
of `CFK^∞` supported on the cells `[x, i, j]` with `i ≤ 0` and `j ≤ s`. -/
noncomputable def knotInfinitySurgerySubmodule (A : H.Generator → ℤ) (s : ℤ) :
    Submodule (ZMod 2) (H.knotInfinityAlexanderSubmodule A) :=
  (H.knotInfinityFiltration {p | p.1 ≤ 0 ∧ p.2 ≤ s}).comap
    (H.knotInfinityAlexanderSubmodule A).subtype

/-- A chain of `CFK^∞` lies in `A_s` exactly when every cell `[x, i, j]` of its support has `i ≤ 0`
and `j ≤ s`. -/
theorem mem_knotInfinitySurgerySubmodule_iff {c : H.knotInfinityAlexanderSubmodule A} :
    c ∈ H.knotInfinitySurgerySubmodule A s ↔
      ∀ g ∈ (c : H.Generator × ℤ × ℤ →₀ ZMod 2).support, g.2.1 ≤ 0 ∧ g.2.2 ≤ s :=
  mem_knotInfinityFiltration_iff

/-- The cell `[x, i, A(x) + i]` is a chain of `CFK^∞`. -/
private theorem single_mem_knotInfinityAlexanderSubmodule (x : H.Generator) (i : ℤ) :
    Finsupp.single (x, i, A x + i) (1 : ZMod 2) ∈ H.knotInfinityAlexanderSubmodule A := by
  rw [mem_knotInfinityAlexanderSubmodule_iff]
  intro g hg
  rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hg)]
  dsimp only
  omega

/-- `A_s` is contained in `B = C{i ≤ 0}`. -/
theorem knotInfinitySurgerySubmodule_le_knotInfinityMinusSubmodule :
    H.knotInfinitySurgerySubmodule A s ≤ H.knotInfinityMinusSubmodule A := fun _ hc =>
  (mem_knotInfinityMinusSubmodule_iff.trans mem_knotInfinityFiltration_iff).mpr fun g hg =>
    (mem_knotInfinitySurgerySubmodule_iff.mp hc g hg).1

/-- `A_s` is contained in `C{j ≤ s}`. -/
theorem knotInfinitySurgerySubmodule_le_comap_knotInfinityFiltration :
    H.knotInfinitySurgerySubmodule A s ≤ (H.knotInfinityFiltration {p | p.2 ≤ s}).comap
      (H.knotInfinityAlexanderSubmodule A).subtype := fun _ hc =>
  mem_knotInfinityFiltration_iff.mpr fun g hg =>
    (mem_knotInfinitySurgerySubmodule_iff.mp hc g hg).2

/-- `A_s` increases with `s`. -/
theorem knotInfinitySurgerySubmodule_mono : Monotone (H.knotInfinitySurgerySubmodule A) :=
  fun _ _ hst _ hc => mem_knotInfinitySurgerySubmodule_iff.mpr fun g hg =>
    ⟨(mem_knotInfinitySurgerySubmodule_iff.mp hc g hg).1,
      (mem_knotInfinitySurgerySubmodule_iff.mp hc g hg).2.trans hst⟩

/-- **Large `s`.** `A_s` is all of `B = C{i ≤ 0}` exactly when `s` is at least the Alexander grading
of every generator. -/
theorem knotInfinitySurgerySubmodule_eq_knotInfinityMinusSubmodule_iff :
    H.knotInfinitySurgerySubmodule A s = H.knotInfinityMinusSubmodule A ↔ ∀ x, A x ≤ s := by
  refine ⟨fun h x => ?_, fun h => le_antisymm
    knotInfinitySurgerySubmodule_le_knotInfinityMinusSubmodule fun c hc =>
      mem_knotInfinitySurgerySubmodule_iff.mpr fun g hg =>
        ⟨mem_knotInfinityFiltration_iff.mp (mem_knotInfinityMinusSubmodule_iff.mp hc) g hg, ?_⟩⟩
  · -- The cell `[x, 0, A(x)]` lies in `B`, hence in `A_s`.
    have hB : (⟨_, single_mem_knotInfinityAlexanderSubmodule x 0⟩ :
        H.knotInfinityAlexanderSubmodule A) ∈ H.knotInfinityMinusSubmodule A :=
      (mem_knotInfinityMinusSubmodule_iff.trans mem_knotInfinityFiltration_iff).mpr fun g hg => by
        rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hg)]
        simp
    rw [← h, mem_knotInfinitySurgerySubmodule_iff] at hB
    simpa using (hB (x, 0, A x + 0) (by simp)).2
  · have hj := eq_of_mem_knotInfinityAlexanderSubmodule c.property hg
    have hi : g.2.1 ≤ 0 :=
      mem_knotInfinityFiltration_iff.mp (mem_knotInfinityMinusSubmodule_iff.mp hc) g hg
    rw [hj]
    have := h g.1
    dsimp only
    omega

/-- **Small `s`.** `A_s` is all of `C{j ≤ s}` exactly when `s` is at most the Alexander grading of
every generator. -/
theorem knotInfinitySurgerySubmodule_eq_comap_knotInfinityFiltration_iff :
    H.knotInfinitySurgerySubmodule A s = (H.knotInfinityFiltration {p | p.2 ≤ s}).comap
        (H.knotInfinityAlexanderSubmodule A).subtype ↔ ∀ x, s ≤ A x := by
  refine ⟨fun h x => ?_, fun h => le_antisymm
    knotInfinitySurgerySubmodule_le_comap_knotInfinityFiltration fun c hc =>
      mem_knotInfinitySurgerySubmodule_iff.mpr fun g hg =>
        ⟨?_, mem_knotInfinityFiltration_iff.mp hc g hg⟩⟩
  · -- The cell `[x, s - A(x), s]` lies in `C{j ≤ s}`, hence in `A_s`.
    have hC : (⟨_, single_mem_knotInfinityAlexanderSubmodule x (s - A x)⟩ :
        H.knotInfinityAlexanderSubmodule A) ∈ (H.knotInfinityFiltration {p | p.2 ≤ s}).comap
          (H.knotInfinityAlexanderSubmodule A).subtype :=
      mem_knotInfinityFiltration_iff.mpr fun g hg => by
        rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hg)]
        simp only [Set.mem_ofPred_eq]
        omega
    rw [← h, mem_knotInfinitySurgerySubmodule_iff] at hC
    have := (hC (x, s - A x, A x + (s - A x)) (by simp)).1
    dsimp only at this
    omega
  · have hj := eq_of_mem_knotInfinityAlexanderSubmodule c.property hg
    have hs : g.2.2 ≤ s := mem_knotInfinityFiltration_iff.mp hc g hg
    rw [hj] at hs
    have := h g.1
    dsimp only at hs
    omega

variable [Fintype Point] [DecidableEq Region] [Fintype Region]

variable {χ : Region → ℤ} {w z : Basepoint}

/-- **`A_s` is a subcomplex of `CFK^∞`.** -/
theorem knotInfinitySurgerySubmodule_le_comap_knotInfinityDifferential
    (hA : ∀ {x y : H.Generator} {D : Region → ℤ}, H.IsDomainBetween x y D →
      A x - A y = D (H.basepoint z) - D (H.basepoint w)) :
    H.knotInfinitySurgerySubmodule A s ≤ (H.knotInfinitySurgerySubmodule A s).comap
      ((H.knotInfinityDifferential χ w z).restrict
        (knotInfinityAlexanderSubmodule_le_comap_knotInfinityDifferential hA)) :=
  fun _ hc => by
    have hS : IsLowerSet {p : ℤ × ℤ | p.1 ≤ 0 ∧ p.2 ≤ s} :=
      fun _ _ hpq hq => ⟨hpq.1.trans hq.1, hpq.2.trans hq.2⟩
    exact knotInfinityFiltration_le_comap_knotInfinityDifferential hS hc

end Submodule

section Vertical

variable (H) in
/-- The **vertical map** `v_s` of the knot surgery mapping cone, from `A_s` to the chains of `CF⁻`
of the diagram pointed at `w`: the inclusion of `A_s` into `B = C{i ≤ 0}`, followed by the
identification of `B` with `CF⁻` forgetting the second index
(`TauCeti.HeegaardRegionSystem.knotInfinityMinusEquiv`). It sends the cell `[x, i, j]` to
`U ^ (-i) x`. -/
noncomputable def knotSurgeryVerticalMap (A : H.Generator → ℤ) (s : ℤ) :
    H.knotInfinitySurgerySubmodule A s →ₗ[ZMod 2] H.Generator →₀ (ZMod 2)[X] :=
  (H.knotInfinityMinusEquiv A).toLinearMap ∘ₗ
    Submodule.inclusion knotInfinitySurgerySubmodule_le_knotInfinityMinusSubmodule

/-- The coefficient of `U ^ k` in the coefficient of `x` of the vertical map of `c` is the
coefficient of `c` at the cell `[x, -k, A(x) - k]`. -/
@[simp]
theorem coeff_knotSurgeryVerticalMap_apply (c : H.knotInfinitySurgerySubmodule A s)
    (x : H.Generator) (k : ℕ) :
    (H.knotSurgeryVerticalMap A s c x).coeff k =
      (c : H.Generator × ℤ × ℤ →₀ ZMod 2) (x, -k, A x - k) :=
  coeff_knotInfinityMinusEquiv_apply _ x k

/-- The vertical map is injective. -/
theorem knotSurgeryVerticalMap_injective :
    Function.Injective (H.knotSurgeryVerticalMap A s) :=
  (H.knotInfinityMinusEquiv A).injective.comp (Submodule.inclusion_injective _)

/-- **The image of the vertical map is the Alexander filtration level `F_s` of `CF⁻`**, spanned by
the chains `U ^ k x` with `A(x) - k ≤ s`. -/
theorem range_knotSurgeryVerticalMap :
    LinearMap.range (H.knotSurgeryVerticalMap A s) =
      (H.knotMinusAlexanderFiltration A s).restrictScalars (ZMod 2) := by
  ext d
  rw [Submodule.restrictScalars_mem, LinearMap.mem_range]
  constructor
  · rintro ⟨c, rfl⟩
    exact knotInfinityMinusEquiv_mem_knotMinusAlexanderFiltration_iff.mpr <|
      mem_knotInfinityFiltration_iff.mpr fun g hg =>
        (mem_knotInfinitySurgerySubmodule_iff.mp c.property g hg).2
  · intro hd
    set c := (H.knotInfinityMinusEquiv A).symm d
    have hc : (c : H.Generator × ℤ × ℤ →₀ ZMod 2) ∈ H.knotInfinityFiltration {p | p.2 ≤ s} :=
      knotInfinityMinusEquiv_mem_knotMinusAlexanderFiltration_iff.mp (by simpa [c] using hd)
    have hcs : (c : H.knotInfinityAlexanderSubmodule A) ∈ H.knotInfinitySurgerySubmodule A s :=
      mem_knotInfinitySurgerySubmodule_iff.mpr fun g hg =>
        ⟨mem_knotInfinityFiltration_iff.mp (mem_knotInfinityMinusSubmodule_iff.mp c.property) g hg,
          mem_knotInfinityFiltration_iff.mp hc g hg⟩
    refine ⟨⟨_, hcs⟩, ?_⟩
    rw [knotSurgeryVerticalMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      ← LinearEquiv.eq_symm_apply]
    rfl

/-- **The vertical map is onto exactly for large `s`**: exactly when `s` is at least the Alexander
grading of every generator. -/
theorem knotSurgeryVerticalMap_surjective_iff :
    Function.Surjective (H.knotSurgeryVerticalMap A s) ↔ ∀ x, A x ≤ s := by
  rw [← knotInfinitySurgerySubmodule_eq_knotInfinityMinusSubmodule_iff]
  refine ⟨fun h => le_antisymm knotInfinitySurgerySubmodule_le_knotInfinityMinusSubmodule
    fun c hc => ?_, fun h d => ?_⟩
  · obtain ⟨c', hc'⟩ := h (H.knotInfinityMinusEquiv A ⟨c, hc⟩)
    have : (⟨c', knotInfinitySurgerySubmodule_le_knotInfinityMinusSubmodule c'.property⟩ :
        H.knotInfinityMinusSubmodule A) = ⟨c, hc⟩ := (H.knotInfinityMinusEquiv A).injective hc'
    have hc'c : (c' : H.knotInfinityAlexanderSubmodule A) = c := congrArg Subtype.val this
    rw [← hc'c]
    exact c'.property
  · set c := (H.knotInfinityMinusEquiv A).symm d
    have hcs : (c : H.knotInfinityAlexanderSubmodule A) ∈ H.knotInfinitySurgerySubmodule A s := by
      rw [h]
      exact c.property
    refine ⟨⟨_, hcs⟩, ?_⟩
    rw [knotSurgeryVerticalMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      ← LinearEquiv.eq_symm_apply]
    rfl

variable [Fintype Point] [DecidableEq Region] [Fintype Region]

variable {χ : Region → ℤ} {w z : Basepoint}

/-- **The vertical map is a chain map.** For an Alexander grading `A` with
`A(x) - A(y) = n_z(D) - n_w(D)` for every domain `D` from `x` to `y`, the vertical map intertwines
the differential of `CFK^∞` restricted to `A_s` with the minus differential of the diagram pointed
at `w` alone. -/
theorem knotSurgeryVerticalMap_restrict_knotInfinityDifferential
    (hA : ∀ {x y : H.Generator} {D : Region → ℤ}, H.IsDomainBetween x y D →
      A x - A y = D (H.basepoint z) - D (H.basepoint w))
    (c : H.knotInfinitySurgerySubmodule A s) :
    H.knotSurgeryVerticalMap A s
        (((H.knotInfinityDifferential χ w z).restrict
          (knotInfinityAlexanderSubmodule_le_comap_knotInfinityDifferential hA)).restrict
          (knotInfinitySurgerySubmodule_le_comap_knotInfinityDifferential hA) c) =
      (H.withBasepoints fun _ : Unit => H.basepoint w).minusDifferential χ
        (H.knotSurgeryVerticalMap A s c) := by
  rw [knotSurgeryVerticalMap, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, ← knotInfinityMinusEquiv_restrict_knotInfinityDifferential hA]
  rfl

end Vertical

section Horizontal

/-- The chain of `CFK^∞` for `-A` obtained from a chain of `A_s` by exchanging the indices and
shifting by `(s, s)`, which lies in `C{i ≤ 0}`. -/
private theorem knotInfinityShift_knotInfinityIndexSwap_mem_knotInfinityAlexanderSubmodule
    (c : H.knotInfinitySurgerySubmodule A s) :
    H.knotInfinityShift s s (H.knotInfinityIndexSwap (c : H.Generator × ℤ × ℤ →₀ ZMod 2)) ∈
      H.knotInfinityAlexanderSubmodule (-A) :=
  knotInfinityShift_mem_knotInfinityAlexanderSubmodule_iff.mpr
    (knotInfinityIndexSwap_mem_knotInfinityAlexanderSubmodule_iff.mpr
      (c : H.knotInfinityAlexanderSubmodule A).property)

private theorem knotInfinityShift_knotInfinityIndexSwap_mem_knotInfinityMinusSubmodule
    (c : H.knotInfinitySurgerySubmodule A s) :
    (⟨_, knotInfinityShift_knotInfinityIndexSwap_mem_knotInfinityAlexanderSubmodule c⟩ :
      H.knotInfinityAlexanderSubmodule (-A)) ∈ H.knotInfinityMinusSubmodule (-A) := by
  have h : H.knotInfinityIndexSwap (c : H.Generator × ℤ × ℤ →₀ ZMod 2) ∈
      H.knotInfinityFiltration {p | p.1 ≤ s} :=
    knotInfinityIndexSwap_mem_knotInfinityFiltration_iff.mpr <| mem_knotInfinityFiltration_iff.mpr
      fun g hg => by simpa using (mem_knotInfinitySurgerySubmodule_iff.mp c.property g hg).2
  have hS : (· + (s, s)) ⁻¹' {p : ℤ × ℤ | p.1 ≤ s} = {p | p.1 ≤ 0} := by
    ext p
    simp
  rw [mem_knotInfinityMinusSubmodule_iff, ← hS]
  exact knotInfinityShift_mem_knotInfinityFiltration_iff.mpr h

variable (H) in
/-- The map from `A_s` to the subcomplex `C{i ≤ 0}` of `CFK^∞` for the Alexander grading `-A` of the
diagram with the basepoints exchanged, `[x, i, j] ↦ [x, j - s, i - s]`: the inclusion into
`C{j ≤ s}`, the shift by `(s, s)` onto `C{j ≤ 0}`, and the exchange of the indices. -/
private noncomputable def knotSurgeryHorizontalAux (A : H.Generator → ℤ) (s : ℤ) :
    H.knotInfinitySurgerySubmodule A s →ₗ[ZMod 2] H.knotInfinityMinusSubmodule (-A) where
  toFun c := ⟨⟨_, knotInfinityShift_knotInfinityIndexSwap_mem_knotInfinityAlexanderSubmodule c⟩,
    knotInfinityShift_knotInfinityIndexSwap_mem_knotInfinityMinusSubmodule c⟩
  map_add' _ _ := Subtype.ext <| Subtype.ext <| by simp
  map_smul' _ _ := Subtype.ext <| Subtype.ext <| by simp

@[simp]
private theorem coe_coe_knotSurgeryHorizontalAux_apply (c : H.knotInfinitySurgerySubmodule A s) :
    ((H.knotSurgeryHorizontalAux A s c : H.knotInfinityAlexanderSubmodule (-A)) :
      H.Generator × ℤ × ℤ →₀ ZMod 2) =
      H.knotInfinityShift s s (H.knotInfinityIndexSwap (c : H.Generator × ℤ × ℤ →₀ ZMod 2)) :=
  (rfl)

variable (H) in
/-- The **horizontal map** of the knot surgery mapping cone, from `A_s` to the chains of `CF⁻` of
the diagram pointed at `z`: the inclusion of `A_s` into `C{j ≤ s}`, followed by the shift by
`(s, s)` onto `C{j ≤ 0}` and by the identification of `C{j ≤ 0}` with `CF⁻` of the diagram pointed
at `z`, forgetting the first index. It sends the cell `[x, i, j]` to `U ^ (s - j) x`. The map `h_s`
of the mapping cone is this map followed by a homotopy equivalence from `CF⁻` of the diagram pointed
at `z` to that of the diagram pointed at `w`. -/
noncomputable def knotSurgeryHorizontalMap (A : H.Generator → ℤ) (s : ℤ) :
    H.knotInfinitySurgerySubmodule A s →ₗ[ZMod 2] H.Generator →₀ (ZMod 2)[X] :=
  (H.knotInfinityMinusEquiv (-A)).toLinearMap ∘ₗ H.knotSurgeryHorizontalAux A s

/-- The coefficient of `U ^ k` in the coefficient of `x` of the horizontal map of `c` is the
coefficient of `c` at the cell `[x, s - k - A(x), s - k]`. -/
@[simp]
theorem coeff_knotSurgeryHorizontalMap_apply (c : H.knotInfinitySurgerySubmodule A s)
    (x : H.Generator) (k : ℕ) :
    (H.knotSurgeryHorizontalMap A s c x).coeff k =
      (c : H.Generator × ℤ × ℤ →₀ ZMod 2) (x, s - k - A x, s - k) := by
  simp only [knotSurgeryHorizontalMap, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap,
    Function.comp_apply, coeff_knotInfinityMinusEquiv_apply, coe_coe_knotSurgeryHorizontalAux_apply,
    knotInfinityShift_apply, knotInfinityIndexSwap_apply, Pi.neg_apply]
  rw [show -A x - (k : ℤ) + s = s - k - A x by ring, show -(k : ℤ) + s = s - k by ring]

/-- The horizontal map is injective. -/
theorem knotSurgeryHorizontalMap_injective :
    Function.Injective (H.knotSurgeryHorizontalMap A s) := by
  refine (H.knotInfinityMinusEquiv (-A)).injective.comp fun c d h => Subtype.ext ?_
  have h' := congrArg (fun e : H.knotInfinityMinusSubmodule (-A) =>
    H.knotInfinityIndexSwap (H.knotInfinityShift (-s) (-s)
      ((e : H.knotInfinityAlexanderSubmodule (-A)) : H.Generator × ℤ × ℤ →₀ ZMod 2))) h
  simpa [← LinearEquiv.trans_apply, ← knotInfinityShift_add] using h'

/-- **The horizontal map is onto exactly for small `s`**: exactly when `s` is at most the Alexander
grading of every generator. -/
theorem knotSurgeryHorizontalMap_surjective_iff :
    Function.Surjective (H.knotSurgeryHorizontalMap A s) ↔ ∀ x, s ≤ A x := by
  constructor
  · intro h x
    -- The chain `x` of `CF⁻` is the image of the cell `[x, s - A(x), s]`.
    obtain ⟨c, hc⟩ := h (Finsupp.single x 1)
    have h0 := coeff_knotSurgeryHorizontalMap_apply c x 0
    rw [hc, Finsupp.single_eq_same, AddMonoidAlgebra.coeff_one_zero, Nat.cast_zero, sub_zero]
      at h0
    have hg : (x, s - A x, s) ∈ (c : H.Generator × ℤ × ℤ →₀ ZMod 2).support := by
      rw [Finsupp.mem_support_iff, ← h0]
      exact one_ne_zero
    have := (mem_knotInfinitySurgerySubmodule_iff.mp c.property _ hg).1
    dsimp only at this
    omega
  · intro h d
    -- Undo the identification, the exchange and the shift.
    set e := (H.knotInfinityMinusEquiv (-A)).symm d
    set c := H.knotInfinityIndexSwap (H.knotInfinityShift (-s) (-s)
      ((e : H.knotInfinityAlexanderSubmodule (-A)) : H.Generator × ℤ × ℤ →₀ ZMod 2))
    have hc : c ∈ H.knotInfinityAlexanderSubmodule A := by
      rw [← knotInfinityIndexSwap_mem_knotInfinityAlexanderSubmodule_iff,
        knotInfinityIndexSwap_knotInfinityIndexSwap,
        knotInfinityShift_mem_knotInfinityAlexanderSubmodule_iff]
      exact (e : H.knotInfinityAlexanderSubmodule (-A)).property
    have hcs : (⟨c, hc⟩ : H.knotInfinityAlexanderSubmodule A) ∈
        H.knotInfinitySurgerySubmodule A s := by
      rw [mem_knotInfinitySurgerySubmodule_iff]
      intro g hg
      obtain ⟨x, i, j⟩ := g
      have hg' : (x, j - s, i - s) ∈ (e : H.Generator × ℤ × ℤ →₀ ZMod 2).support := by
        simpa [c, Finsupp.mem_support_iff, sub_eq_add_neg] using hg
      have hj : j - s ≤ 0 :=
        mem_knotInfinityFiltration_iff.mp (mem_knotInfinityMinusSubmodule_iff.mp e.property) _ hg'
      have hi := eq_of_mem_knotInfinityAlexanderSubmodule hc hg
      simp only [Prod.mk.injEq, true_and] at hi
      have := h x
      dsimp only at hi ⊢
      exact ⟨by omega, by omega⟩
    refine ⟨⟨⟨c, hc⟩, hcs⟩, ?_⟩
    rw [knotSurgeryHorizontalMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      ← LinearEquiv.eq_symm_apply]
    refine Subtype.ext <| Subtype.ext ?_
    simp only [coe_coe_knotSurgeryHorizontalAux_apply, c,
      knotInfinityIndexSwap_knotInfinityIndexSwap]
    rw [← LinearEquiv.trans_apply, ← knotInfinityShift_add, neg_add_cancel, knotInfinityShift_zero]
    rfl

variable [Fintype Point] [DecidableEq Region] [Fintype Region]

variable {χ : Region → ℤ} {w z : Basepoint}

/-- **The horizontal map is a chain map.** For an Alexander grading `A` with
`A(x) - A(y) = n_z(D) - n_w(D)` for every domain `D` from `x` to `y`, the horizontal map
intertwines the differential of `CFK^∞` restricted to `A_s` with the minus differential of the
diagram pointed at `z` alone. -/
theorem knotSurgeryHorizontalMap_restrict_knotInfinityDifferential
    (hA : ∀ {x y : H.Generator} {D : Region → ℤ}, H.IsDomainBetween x y D →
      A x - A y = D (H.basepoint z) - D (H.basepoint w))
    (c : H.knotInfinitySurgerySubmodule A s) :
    H.knotSurgeryHorizontalMap A s
        (((H.knotInfinityDifferential χ w z).restrict
          (knotInfinityAlexanderSubmodule_le_comap_knotInfinityDifferential hA)).restrict
          (knotInfinitySurgerySubmodule_le_comap_knotInfinityDifferential hA) c) =
      (H.withBasepoints fun _ : Unit => H.basepoint z).minusDifferential χ
        (H.knotSurgeryHorizontalMap A s c) := by
  -- The Alexander grading `-A` of the diagram with the basepoints exchanged.
  have hA' : ∀ {x y : H.Generator} {D : Region → ℤ}, H.IsDomainBetween x y D →
      (-A) x - (-A) y = D (H.basepoint w) - D (H.basepoint z) := fun hD => by
    have := hA hD
    simp only [Pi.neg_apply]
    omega
  rw [knotSurgeryHorizontalMap, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap,
    ← knotInfinityMinusEquiv_restrict_knotInfinityDifferential (z := w) hA']
  congr 1
  refine Subtype.ext <| Subtype.ext ?_
  simp [LinearMap.restrict_apply, knotInfinityDifferential_knotInfinityShift,
    knotInfinityDifferential_knotInfinityIndexSwap]

end Horizontal

end HeegaardRegionSystem

end TauCeti
