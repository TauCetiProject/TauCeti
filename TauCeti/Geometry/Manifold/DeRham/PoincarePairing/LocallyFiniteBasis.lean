/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.PoincarePairing.Duality
import TauCeti.Geometry.Manifold.DeRham.PoincarePairing.FiniteDimensional
import TauCeti.Geometry.Manifold.DeRham.Relative.Primitive
import TauCeti.LinearAlgebra.Basis.Filtration
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Locally finite Poincaré dual bases

Let `M` be an oriented boundaryless Hausdorff σ-compact manifold of finite dimension `k + l`,
compact or not. The compactly supported cohomology `H^l_c(M)` may be infinite-dimensional, of
countable dimension. This file shows that it has a basis `b` whose coordinates are the integrals
against closed `k`-forms `β i` forming a **locally finite** family: only finitely many `β i` are
nonzero somewhere on a given compact set
(`TauCeti.compactlySupportedDeRhamCohomology.exists_basis_poincarePairing_locallyFinite`). So the
coordinate functionals `[ψ] ↦ ∫_M β i ∧ ψ` extend to all compactly supported `l`-forms `ψ`, closed
or not, in such a way that only finitely many of them are nonzero on the forms supported in a given
compact set.

Let `K 0 ⊆ K 1 ⊆ ⋯` be a compact exhaustion of `M`. The classes of the forms supported in `K n` span
a finite-dimensional subspace `V n`
(`TauCeti.compactlySupportedDeRhamCohomology.exists_finiteDimensional_mk_mem`), and the `V n`
exhaust `H^l_c(M)`. Take a basis `b` adapted to this filtration
(`TauCeti.exists_basis_level_of_iSup_eq_top`). By Poincaré duality the coordinate of `b i` is the
pairing with a class of `H^k_dR(M)`. If `b i` has level greater than `n + 1`, its coordinate
vanishes on `V (n + 1)`, so this class restricts to zero on the interior of `K (n + 1)`, by Poincaré
duality there, and it has a representative `β i` which vanishes on `K n`
(`TauCeti.deRhamCohomology.exists_mk_eq_and_eventually_eq_zero`).

## Main results

* `TauCeti.compactlySupportedDeRhamCohomology.exists_basis_poincarePairing_locallyFinite`: a basis
  of `H^l_c(M)` with a locally finite family of Poincaré dual closed forms.

## References

* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, Graduate Texts in Mathematics
  82, Springer, 1982, §5 (Poincaré duality for noncompact manifolds).
-/

public section

noncomputable section

open Set Filter TopologicalSpace Module
open scoped Manifold ContDiff Topology

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M] {k l : ℕ}

namespace compactlySupportedDeRhamCohomology

variable (I) in
/-- The classes in `H^l_c(M)` of the compactly supported closed forms supported in `K`. -/
private def spanSupportedIn (l : ℕ) (K : Set M) :
    Submodule ℝ (compactlySupportedDeRhamCohomology I M l) :=
  Submodule.span ℝ (mk I l '' {φ | _root_.tsupport (α := E [⋀^Fin l]→L[ℝ] ℝ) φ.val.val ⊆ K})

omit [I.Boundaryless] [SigmaCompactSpace M] [FiniteDimensional ℝ E] [T2Space M] in
private theorem mk_mem_spanSupportedIn {K : Set M} {φ : compactlySupportedClosedForms I M l}
    (hφ : _root_.tsupport (α := E [⋀^Fin l]→L[ℝ] ℝ) φ.val.val ⊆ K) :
    mk I l φ ∈ spanSupportedIn I l K :=
  Submodule.subset_span ⟨φ, hφ, rfl⟩

omit [I.Boundaryless] [SigmaCompactSpace M] [FiniteDimensional ℝ E] [T2Space M] in
/-- Every class is supported in some member of a compact exhaustion. -/
private theorem iSup_spanSupportedIn (K : CompactExhaustion M) :
    ⨆ n, spanSupportedIn I l (K n) = ⊤ := top_unique fun c _ ↦ by
  obtain ⟨φ, rfl⟩ := mk_surjective I l c
  obtain ⟨n, hn⟩ := K.exists_superset_of_isCompact
    ((mem_compactlySupportedForms I).1 ((mem_compactlySupportedClosedForms I).1 φ.property).1)
  exact Submodule.mem_iSup_of_mem n (mk_mem_spanSupportedIn hn)

/-- **A locally finite Poincaré dual basis.** On an oriented boundaryless Hausdorff σ-compact
manifold of dimension `k + l`, compact or not, `H^l_c(M)` has a basis `b` whose coordinates are the
Poincaré pairings with closed `k`-forms `β i`, of which only finitely many are nonzero somewhere on
a given compact set. -/
theorem exists_basis_poincarePairing_locallyFinite
    (o : Manifold.Orientation I M (Fin (k + l))) :
    ∃ (s : Set (compactlySupportedDeRhamCohomology I M l))
      (b : Basis s ℝ (compactlySupportedDeRhamCohomology I M l)) (β : s → closedForms I M k),
      (∀ i x, poincarePairing I M o (deRhamCohomology.mk I k (β i)) x = b.repr x i) ∧
      ∀ K : Set M, IsCompact K → {i | ∃ x ∈ K, (β i).val.val x ≠ 0}.Finite := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  -- A basis adapted to the filtration by the classes supported in a compact exhaustion.
  let K := CompactExhaustion.choice M
  let V (n : ℕ) := spanSupportedIn I l (K n)
  have hV : Monotone V := fun m n hmn ↦
    Submodule.span_mono (image_mono fun φ hφ ↦ hφ.trans (K.subset hmn))
  obtain ⟨s, b, p, hbV⟩ := exists_basis_level_of_iSup_eq_top V hV (iSup_spanSupportedIn K)
  -- The coordinate of a basis vector of level greater than `n + 1` is the pairing with a closed
  -- form vanishing on `K n`.
  have hβ (i : s) : ∃ β : closedForms I M k,
      poincarePairing I M o (deRhamCohomology.mk I k β) = b.coord i ∧
        ∀ n, n + 1 < p i → ∀ x ∈ K n, β.val.val x = 0 := by
    obtain ⟨c, hc⟩ := (bijective_poincarePairing (k := k) (l := l) o).2 (b.coord i)
    obtain hp | ⟨m, hm⟩ : p i ≤ 1 ∨ ∃ m, p i = m + 2 :=
      (le_or_gt (p i) 1).imp_right fun h ↦ ⟨p i - 2, by omega⟩
    · obtain ⟨β, rfl⟩ := deRhamCohomology.mk_surjective I k c
      exact ⟨β, hc, fun n hn ↦ by omega⟩
    · let U : Opens M := ⟨interior (K (m + 1)), isOpen_interior⟩
      have hres : deRhamCohomology.map ((↑) : U → M) contMDiff_subtypeVal k c = 0 :=
        deRhamCohomology.map_subtypeVal_eq_zero_of_forall_poincarePairing_mk_eq_zero o
          fun φ hφ ↦ by
            have hφV : mk I l φ ∈ V (m + 1) :=
              mk_mem_spanSupportedIn (hφ.trans interior_subset)
            rw [hbV, Basis.mem_span_image] at hφV
            rw [hc, b.coord_apply]
            by_contra h
            have : p i ≤ m + 1 := hφV (Finsupp.mem_support_iff.2 h)
            omega
      obtain ⟨β, rfl, hβ⟩ := deRhamCohomology.exists_mk_eq_and_eventually_eq_zero hres
        (K.isCompact m).isClosed (K.subset_interior_succ m)
      exact ⟨β, hc, fun n hn x hx ↦ hβ.self_of_nhdsSet x (K.subset (by omega) hx)⟩
  choose β hβ hβK using hβ
  refine ⟨s, b, β, fun i x ↦ by rw [hβ, b.coord_apply], fun L hL ↦ ?_⟩
  -- A compact set lies in some `K n`, and the basis vectors of level at most `n + 1` are linearly
  -- independent vectors of the finite-dimensional space `V (n + 1)`.
  obtain ⟨n, hn⟩ := K.exists_superset_of_isCompact hL
  obtain ⟨W, hW, hWK⟩ := exists_finiteDimensional_mk_mem (I := I) (K.isCompact (n + 1)) l
  have hVW : V (n + 1) ≤ W := Submodule.span_le.2 (by rintro _ ⟨φ, hφ, rfl⟩; exact hWK φ hφ)
  have hfin : {i | p i ≤ n + 1}.Finite := by
    have hmem (i : {i | p i ≤ n + 1}) : b i ∈ W :=
      hVW (hbV (n + 1) ▸ Submodule.subset_span ⟨i, i.property, rfl⟩)
    exact (LinearIndependent.of_comp (v := fun i : {i | p i ≤ n + 1} ↦ (⟨b i, hmem i⟩ : W))
      W.subtype (b.linearIndependent.comp _ Subtype.val_injective)).finite
  refine hfin.subset fun i ⟨x, hx, hi⟩ ↦ ?_
  by_contra h
  exact hi (hβK i n (not_le.1 h) x (hn hx))

end compactlySupportedDeRhamCohomology

end TauCeti
