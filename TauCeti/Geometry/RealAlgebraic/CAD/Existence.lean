/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.RealAlgebraic.CAD.Projection
public import TauCeti.Geometry.RealAlgebraic.Projection.Delineability
public import TauCeti.Geometry.RealAlgebraic.Stack.Semialgebraic

/-!
# Existence of adapted cylindrical algebraic decompositions

For every finite set `F` of real polynomials in `n` variables there is a cylindrical algebraic
decomposition of `ℝ ^ n` adapted to `F`: every member of `F` is sign-invariant on every cell
(`TauCeti.exists_isCAD_signInvariant`).

The proof is by induction on `n`. Single out the first variable with `MvPolynomial.finSuccEquiv`
and take an adapted CAD of `ℝ ^ n` for the Collins projection of the resulting family.
By Collins delineability, the family has a delineation over each cell. Its stacks give the CAD
of `ℝ ^ (n + 1)`.

These stacks are semialgebraic by `TauCeti.Delineation.isSemialgebraicStack`: their sections
and sectors are described by membership in the shared distinct root set and the number of
shared roots below the height. No derivatives need to be added to the input family.
Nullified members, repeated roots, the empty family and stacks without sections are included.

## Main results

* `TauCeti.exists_isCAD_signInvariant`: every finite set of polynomials has an adapted CAD.
* `TauCeti.IsSemialgebraic.exists_isCAD_subset_or_disjoint`: every semialgebraic set is a union of
  cells of some CAD.
* `TauCeti.HasSemialgebraicProjections ℝ`: **projection closure**, the Tarski–Seidenberg theorem.
  Forgetting the coordinate `0` maps semialgebraic subsets of `ℝ ^ (n + 1)` to semialgebraic
  subsets of `ℝ ^ n` (`TauCeti.HasSemialgebraicProjections.isSemialgebraic_image_tail`). A
  semialgebraic set is a sign condition on finitely many polynomials, so it is a union of cells
  of an adapted CAD, and its projection is a union of cells of the projected CAD. With this
  instance the results of `TauCeti.Geometry.RealAlgebraic.Semialgebraic.QuantifierElimination` and
  `TauCeti.Geometry.RealAlgebraic.Semialgebraic.Image` apply to `ℝ`.
* `TauCeti.exists_finite_image_sign_eval_eq`: finitely many sample points realize every sign
  vector of a finite family of polynomials.
* `TauCeti.IsSemialgebraic.exists_finite_partition_isPreconnected_pullback`: a semialgebraic
  subset of `ℝ ^ (Fin N ⊕ ι)` is the disjoint union of finitely many semialgebraic cells, each of
  which stays preconnected when its coordinates `Fin N` are pulled back along a map continuous on
  a preconnected set with values in the projection of the cell. The cells come from a CAD that
  eliminates the coordinates `ι` first (`TauCeti.IsCAD.isPreconnected_setOf_mem_comp_addNat_eq`).

## References

S. Basu, R. Pollack, and M.-F. Roy,
[Algorithms in Real Algebraic Geometry](https://doi.org/10.1007/3-540-33099-2),
second edition, Section 5.1 and Chapter 11 (cylindrical decomposition).
-/

public section

open Function Set MvPolynomial
open scoped Polynomial

namespace TauCeti

variable {n : ℕ}

/-- **Existence of adapted cylindrical algebraic decompositions.** For every finite set `F` of
real polynomials in `n` variables there is a cylindrical algebraic decomposition of `ℝ ^ n` on
each cell of which every member of `F` is sign-invariant. -/
theorem exists_isCAD_signInvariant (F : Finset (MvPolynomial (Fin n) ℝ)) :
    ∃ 𝒞, IsCAD n 𝒞 ∧ ∀ f ∈ F, ∀ E ∈ 𝒞, SignInvariant (fun x ↦ eval x f) E := by
  induction n with
  | zero =>
    exact ⟨{univ}, .zero, fun f _ E hE ↦ by
      rw [mem_singleton_iff.1 hE]
      exact subsingleton_of_subsingleton.signInvariant⟩
  | succ n ih =>
    classical
    let G := F.image (finSuccEquiv ℝ n)
    have hFG {f} (hf : f ∈ F) : finSuccEquiv ℝ n f ∈ G :=
      Finset.mem_image_of_mem _ hf
    obtain ⟨𝒟, h𝒟, hproj⟩ := ih G.collinsProjection
    -- over each base cell, the stack of a delineation of the fibers of `G`
    obtain ⟨𝒞, h𝒞, -, hsign⟩ := h𝒟.exists_succ_of_forall_exists_stack
      (fun E ↦ ∀ f ∈ F, SignInvariant (fun y ↦ eval y f) E) fun C hC ↦ by
        obtain ⟨D⟩ := nonempty_delineation_of_signInvariant_collinsProjection
          (φ := RingHom.id ℝ) (h𝒟.isConnected hC).isPreconnected fun q hq ↦ by
            simpa only [eval₂_id] using hproj q hq C hC
        refine ⟨D.count, D.root, D.isSemialgebraicStack (h𝒟.isSemialgebraic hC),
          fun E hE f hf ↦ ?_⟩
        simpa only [eval₂_id] using D.signInvariant_eval₂_of_mem_stackCells (hFG hf) hE
    exact ⟨𝒞, h𝒞, fun f hf E hE ↦ hsign E hE f hf⟩

/-- **Decompositions adapted to a semialgebraic set.** For a semialgebraic subset `s` of `ℝ ^ n`
there is a cylindrical algebraic decomposition of `ℝ ^ n` each cell of which lies in `s` or misses
it, so that `s` is the union of the cells it contains (`TauCeti.IsCAD.sUnion_sep_subset`). -/
theorem IsSemialgebraic.exists_isCAD_subset_or_disjoint {s : Set (Fin n → ℝ)}
    (hs : IsSemialgebraic s) : ∃ 𝒞, IsCAD n 𝒞 ∧ ∀ E ∈ 𝒞, E ⊆ s ∨ Disjoint E s := by
  classical
  obtain ⟨m, p, Φ, rfl⟩ := hs.exists_eq_setOf_sign_eval
  obtain ⟨𝒞, h𝒞, hp⟩ := exists_isCAD_signInvariant (Finset.univ.image p)
  exact ⟨𝒞, h𝒞, fun E hE ↦ subset_or_disjoint_setOf_sign (f := fun i x ↦ eval x (p i))
    (fun i ↦ hp _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)) E hE) Φ⟩

/-- **The Tarski–Seidenberg theorem.** The projection of a semialgebraic subset of `ℝ ^ (n + 1)`
forgetting the coordinate `0` is semialgebraic. So quantifier elimination, the identification of
semialgebraic sets with definable sets, and the image and composition laws of semialgebraic
functions, which assume `HasSemialgebraicProjections`, hold over `ℝ` unconditionally. -/
instance : HasSemialgebraicProjections ℝ where
  isSemialgebraic_image_tail {_ _} hs := by
    obtain ⟨𝒞, h𝒞, h⟩ := hs.exists_isCAD_subset_or_disjoint
    exact h𝒞.isSemialgebraic_image_tail h

/-- **Sample points.** For finitely many real polynomials `p i` in `n` variables there is a
finite set of points of `ℝ ^ n` at which the `p i` take every sign vector that they take on
`ℝ ^ n`. -/
theorem exists_finite_image_sign_eval_eq {ι : Type*} [Finite ι]
    (p : ι → MvPolynomial (Fin n) ℝ) :
    ∃ T : Set (Fin n → ℝ), T.Finite ∧
      (fun x i ↦ SignType.sign (eval x (p i))) '' T =
        range fun x i ↦ SignType.sign (eval x (p i)) := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨𝒞, h𝒞, hp⟩ := exists_isCAD_signInvariant (Finset.univ.image p)
  obtain ⟨T, hT, -, hTp⟩ := h𝒞.exists_finite_image_sign_eval_eq
    fun i ↦ hp _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  exact ⟨T, hT, hTp⟩

section Reindex

variable {ι : Type*}

variable {N k : ℕ} {e : Fin N ⊕ ι ≃ Fin (N + k)} (he : ∀ j, e (Sum.inl j) = j.addNat k)
include he

/-- If the reindexing `e` places the coordinates `Fin N` last, then for `z : Fin N ⊕ ι → ℝ`
the last `N` coordinates of `z ∘ e.symm` are `z ∘ Sum.inl`. -/
private theorem comp_symm_comp_addNat (z : Fin N ⊕ ι → ℝ) :
    (z ∘ e.symm) ∘ (fun j : Fin N ↦ j.addNat k) = z ∘ Sum.inl :=
  funext fun j ↦ by simp [← he]

/-- Reindexing a subset `E` of `Fin (N + k) → ℝ` by `e` does not change its projection to the
last `N` coordinates. -/
private theorem image_comp_inl_preimage_comp_symm (E : Set (Fin (N + k) → ℝ)) :
    (fun z ↦ z ∘ Sum.inl) '' ((fun z ↦ z ∘ e.symm) ⁻¹' E) =
      (fun y ↦ y ∘ fun j : Fin N ↦ j.addNat k) '' E := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z ∘ e.symm, hz, comp_symm_comp_addNat he z⟩
  · rintro ⟨y, hy, rfl⟩
    refine ⟨y ∘ e, by simpa [Function.comp_assoc] using hy, ?_⟩
    simpa [Function.comp_assoc] using (comp_symm_comp_addNat he (y ∘ e)).symm

/-- A cell of a cylindrical algebraic decomposition of `Fin (N + k) → ℝ`, reindexed by `e`, stays
preconnected when its coordinates `Fin N` are pulled back along a map continuous on a preconnected
set, with values in its projection. -/
private theorem IsCAD.isPreconnected_inter_setOf_sumElim_mem {𝒞 : Set (Set (Fin (N + k) → ℝ))}
    (h𝒞 : IsCAD (N + k) 𝒞) {E : Set (Fin (N + k) → ℝ)} (hE : E ∈ 𝒞) {X : Type*}
    [TopologicalSpace X] {B : Set X} {a : X → Fin N → ℝ} (hB : IsPreconnected B)
    (ha : ContinuousOn a B) (haB : MapsTo a B ((fun y ↦ y ∘ fun j : Fin N ↦ j.addNat k) '' E)) :
    IsPreconnected (Prod.fst ⁻¹' B ∩
      {p : X × (ι → ℝ) | Sum.elim (a p.1) p.2 ∈ (fun z ↦ z ∘ e.symm) ⁻¹' E}) := by
  -- The set is the image of the pullback of `E` given by `IsCAD`, with the coordinates `ι` kept.
  convert (h𝒞.isPreconnected_setOf_mem_comp_addNat_eq hE hB ha haB).image
    (fun q ↦ (q.1, q.2 ∘ e ∘ Sum.inr)) (by fun_prop) using 1
  ext ⟨x, w⟩
  constructor
  · rintro ⟨hx, hw⟩
    refine ⟨(x, Sum.elim (a x) w ∘ e.symm), ⟨hx, hw, ?_⟩, ?_⟩
    · rw [comp_symm_comp_addNat he, Sum.elim_comp_inl]
    · exact Prod.ext rfl (funext fun i ↦ by simp)
  · rintro ⟨⟨x', y⟩, ⟨hx', hy, hya⟩, h⟩
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hinl : (y ∘ e) ∘ Sum.inl = a x' := by
      simpa [Function.comp_assoc, hya] using (comp_symm_comp_addNat he (y ∘ e)).symm
    -- Pointwise, `Sum.elim (a x') (y ∘ e ∘ Sum.inr)` is `y ∘ e`, whose reindexing is `y`.
    have hye : Sum.elim (a x') (y ∘ e ∘ Sum.inr) = y ∘ e := by
      ext (j | i) <;> simp [← hinl]
    exact ⟨hx', by simpa [hye, Function.comp_assoc] using hy⟩

end Reindex

section Pullback

variable {ι : Type*} [Finite ι]

/-- **Cells with preconnected pullbacks.** A semialgebraic set `S ⊆ Fin N ⊕ ι → ℝ` is the
disjoint union of finitely many semialgebraic cells `A`, with semialgebraic projections to the
coordinates `Fin N`, such that pulling a cell back along a map continuous on a preconnected set
`B`, with values in its projection, gives a preconnected set. The cells are those of a cylindrical
algebraic decomposition that eliminates the coordinates `ι` first. -/
theorem IsSemialgebraic.exists_finite_partition_isPreconnected_pullback {N : ℕ}
    {S : Set (Fin N ⊕ ι → ℝ)} (hS : IsSemialgebraic S) :
    ∃ 𝒜 : Set (Set (Fin N ⊕ ι → ℝ)), 𝒜.Finite ∧ 𝒜.PairwiseDisjoint id ∧ ⋃₀ 𝒜 = S ∧
      ∀ A ∈ 𝒜, IsSemialgebraic A ∧ IsSemialgebraic ((fun z ↦ z ∘ Sum.inl) '' A) ∧
        ∀ {X : Type*} [TopologicalSpace X] {B : Set X} {a : X → Fin N → ℝ}, IsPreconnected B →
          ContinuousOn a B → MapsTo a B ((fun z ↦ z ∘ Sum.inl) '' A) →
            IsPreconnected (Prod.fst ⁻¹' B ∩ {p : X × (ι → ℝ) | Sum.elim (a p.1) p.2 ∈ A}) := by
  classical
  have := Fintype.ofFinite ι
  -- Place the coordinates `ι` first and `Fin N` last: `e (Sum.inl j) = j.addNat k`.
  set k := Fintype.card ι
  let e : Fin N ⊕ ι ≃ Fin (N + k) := (Equiv.sumComm _ _).trans <|
    (Equiv.sumCongr (Fintype.equivFin ι) (Equiv.refl _)).trans <|
      finSumFinEquiv.trans (finCongr (Nat.add_comm k N))
  have he (j : Fin N) : e (Sum.inl j) = j.addNat k := by
    ext
    simp [e, k]
  obtain ⟨𝒞, h𝒞, h𝒞S⟩ := (hS.preimage_comp e).exists_isCAD_subset_or_disjoint
  refine ⟨((fun z ↦ z ∘ e.symm) ⁻¹' ·) '' {E ∈ 𝒞 | E ⊆ (fun y ↦ y ∘ e) ⁻¹' S},
    (h𝒞.finite.subset (sep_subset _ _)).image _, ?_, ?_, ?_⟩
  · rintro _ ⟨E, hE, rfl⟩ _ ⟨E', hE', rfl⟩ hne
    exact (h𝒞.isPartition.pairwiseDisjoint hE.1 hE'.1 fun h ↦ hne (h ▸ rfl)).preimage _
  · rw [sUnion_image, ← preimage_iUnion₂, ← sUnion_eq_biUnion, h𝒞.sUnion_sep_subset h𝒞S]
    ext z
    simp [Function.comp_assoc]
  rintro _ ⟨E, ⟨hE, -⟩, rfl⟩
  refine ⟨(h𝒞.isSemialgebraic hE).preimage_comp e.symm, ?_, fun hB ha haB ↦ ?_⟩
  · rw [image_comp_inl_preimage_comp_symm he]
    exact h𝒞.image_comp_addNat.isSemialgebraic (mem_image_of_mem _ hE)
  · rw [image_comp_inl_preimage_comp_symm he] at haB
    exact h𝒞.isPreconnected_inter_setOf_sumElim_mem he hE hB ha haB

end Pullback

end TauCeti
