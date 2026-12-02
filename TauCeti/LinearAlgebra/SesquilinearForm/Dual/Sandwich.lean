/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SesquilinearForm.Dual.Submodule
import Mathlib.Algebra.Module.Submodule.Pointwise

/-!
# Bounds for projections of integral submodules

In an orthogonal decomposition the projection of an integral lattice pairs integrally with
its intersection with the summand. A lower bound on that intersection therefore gives a
conjugately scaled upper bound on the projection. No reflexivity or finiteness of the moved
lattice is needed. At a component where the rescalings are integral units and the reference
projection enlarges the reference intersection by at most one residue-field line, a failure of
the upper bound on the intersection forces the moved lattice to split there.

This component argument is the duality step of
`New.Grading.SpansLattice.hasLatticeBounds_or_latticeSplitsAt` in
[lsernau/grh-lean, `New/UpperBound/Seesaw/Sandwich.lean`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Seesaw/Sandwich.lean).
-/

public section

open scoped Pointwise

namespace LinearMap

variable {R K V : Type*} [CommSemiring R] [CommRing K] [Algebra R K]
  [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower R K V] {σ : K →+* K}
  (B : V →ₛₗ[σ] V →ₗ[K] K) (hσ : ∀ r : R, σ (algebraMap R K r) ∈ (1 : Submodule R K))

/-- Conjugate scales reverse direction under duality: a lower bound `σ(c) • L ≤ M`
induces the upper bound `c • Mᵛ ≤ Lᵛ`. The scalar need not be invertible. -/
theorem smul_dualSubmodule_le_of_smul_le (c : K) {L M : Submodule R V} (h : σ c • L ≤ M) :
    c • B.dualSubmodule hσ M ≤ B.dualSubmodule hσ L := by
  intro z hz
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_smul_pointwise_iff_exists _ _ _ |>.mp hz
  refine mem_dualSubmodule.mpr fun y hy ↦ ?_
  have hxy := mem_dualSubmodule.mp hx _ (h (Submodule.smul_mem_pointwise_smul y (σ c) L hy))
  simpa only [map_smulₛₗ, LinearMap.smul_apply, map_smul, RingHom.id_apply] using hxy

/-- For an integral submodule `M`, the projection to `Z` is contained in the dual of the
intersection with `Z`, provided the complementary summand pairs to zero with `Z` in the
first variable. This is the direction that does not require lattice biduality. -/
theorem map_projectionOnto_le_dualSubmodule_comap_subtype {Z Q : Submodule K V}
    (h : IsCompl Z Q) (hQ : ∀ q ∈ Q, ∀ z ∈ Z, B q z = 0)
    {M : Submodule R V} (hM : M ≤ B.dualSubmodule hσ M) :
    M.map ((Z.projectionOnto Q h).restrictScalars R) ≤
      (B.domRestrict₁₂ Z Z).dualSubmodule hσ (M.comap (Z.subtype.restrictScalars R)) := by
  rintro _ ⟨v, hv, rfl⟩
  refine mem_dualSubmodule.mpr fun y hy ↦ ?_
  have horth := hQ _ (Submodule.sub_projection_mem h v) y y.property
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at horth
  rw [domRestrict₁₂_apply, LinearMap.restrictScalars_apply,
    Submodule.coe_projectionOnto_apply, ← horth]
  exact mem_dualSubmodule.mp (hM hv) y hy

/-- A lower bound on the intersection with `Z` of an integral submodule gives a conjugately
scaled upper bound on its projection to `Z`, in terms of the dual of the reference lower bound. -/
theorem smul_map_projectionOnto_le_dualSubmodule_of_smul_le {Z Q : Submodule K V}
    (h : IsCompl Z Q) (hQ : ∀ q ∈ Q, ∀ z ∈ Z, B q z = 0)
    {M : Submodule R V} (hM : M ≤ B.dualSubmodule hσ M) (c : K) {L : Submodule R Z}
    (hL : σ c • L ≤ M.comap (Z.subtype.restrictScalars R)) :
    c • M.map ((Z.projectionOnto Q h).restrictScalars R) ≤
      (B.domRestrict₁₂ Z Z).dualSubmodule hσ L := by
  exact (smul_mono_right c (B.map_projectionOnto_le_dualSubmodule_comap_subtype hσ h hQ hM)).trans
    ((B.domRestrict₁₂ Z Z).smul_dualSubmodule_le_of_smul_le hσ c hL)

/-- The local alternative for an integral lattice in an orthogonal decomposition. Write `P`
for its projection and `I` for its intersection with a summand. From `σ(c) • L ≤ I`, either
`c • I ≤ L`, or at a component where this bound fails the image of `I` equals that of `P`.

The component maps must detect containment in `L`. Where the reference dual exceeds `L`,
the rescalings must preserve the indicated images (as happens for integral units), and the
dual may enlarge `L` by at most a cover. No unit condition is needed at a component where
the reference dual already lies in `L`. -/
theorem smul_comap_le_or_exists_map_comap_eq_map_projectionOnto {Z Q : Submodule K V}
    (h : IsCompl Z Q) (hQ : ∀ q ∈ Q, ∀ z ∈ Z, B q z = 0)
    {M : Submodule R V} (hM : M ≤ B.dualSubmodule hσ M) (c : K) {L : Submodule R Z}
    {ι : Type*} {S W : ι → Type*} [∀ i, CommSemiring (S i)] [∀ i, AddCommMonoid (W i)]
    [∀ i, Module (S i) (W i)] {ρ : ∀ i, R →+* S i} [∀ i, RingHomSurjective (ρ i)]
    (f : ∀ i, Z →ₛₗ[ρ i] W i)
    (hdetect : ∀ z : Z, (∀ i, f i z ∈ L.map (f i)) → z ∈ L) :
    let I := M.comap (Z.subtype.restrictScalars R)
    let P := M.map ((Z.projectionOnto Q h).restrictScalars R)
    σ c • L ≤ I →
    (∀ i, ((B.domRestrict₁₂ Z Z).dualSubmodule hσ L).map (f i) ≤ L.map (f i) ∨
      (σ c • L).map (f i) = L.map (f i) ∧ (c • I).map (f i) = I.map (f i) ∧
        (c • P).map (f i) = P.map (f i) ∧
          L.map (f i) ⩿ ((B.domRestrict₁₂ Z Z).dualSubmodule hσ L).map (f i)) →
    c • I ≤ L ∨ ∃ i, ¬ (c • I).map (f i) ≤ L.map (f i) ∧ I.map (f i) = P.map (f i) := by
  intro I P hlo hlocal
  have hIP : I ≤ P := fun z hz ↦
    ⟨z, hz, by rw [LinearMap.restrictScalars_apply, Submodule.projectionOnto_apply_left]⟩
  have hup : c • P ≤ (B.domRestrict₁₂ Z Z).dualSubmodule hσ L :=
    B.smul_map_projectionOnto_le_dualSubmodule_of_smul_le hσ h hQ hM c hlo
  by_cases hle : c • I ≤ L
  · exact Or.inl hle
  right
  obtain ⟨z, hz, hzL⟩ := IsConcreteLE.not_le_iff_exists.mp hle
  obtain ⟨i, hi⟩ := not_forall.mp (mt (hdetect z) hzL)
  have hzi : f i z ∈ (c • I).map (f i) := Submodule.mem_map_of_mem hz
  have hproj := Submodule.map_mono (f := f i) hup
  rcases hlocal i with hs | ⟨hc₁, hc₂, hc₃, hcover⟩
  · exact (hi (hs (hproj (Submodule.map_mono (smul_mono_right c hIP) hzi)))).elim
  have hbetween := Submodule.map_mono (f := f i) hlo
  rw [hc₁] at hbetween
  rw [hc₃] at hproj
  have hIP' := Submodule.map_mono (f := f i) hIP
  rcases hcover.eq_or_eq hbetween (hIP'.trans hproj) with he | he
  · exact (hi ((hc₂.trans he) ▸ hzi)).elim
  · exact ⟨i, fun hs ↦ hi (hs hzi), hIP'.antisymm (he ▸ hproj)⟩

end LinearMap
