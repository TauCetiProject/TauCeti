/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SesquilinearForm.Dual.Submodule
import TauCeti.LinearAlgebra.Projection

/-!
# Bounds for projections of integral submodules

If `B q z = 0` for `q ∈ Q` and `z ∈ Z`, with the complement `Q` in the first argument, the
projection of an integral lattice onto `Z` pairs integrally with its intersection with `Z`. A
lower bound on that intersection gives a conjugately scaled upper bound on the projection, with
no reflexivity or finiteness assumption. At a component where the reference dual image is not
contained in the reference image, the local alternative requires one-sided scaling inclusions and
a weak cover. A failure of the upper bound on the intersection then forces the intersection and
projection to have equal images there. The motivating case uses integral units and a one-line
residue enlargement.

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

/-- A lower bound on the intersection with `Z` of an integral submodule gives a conjugately
scaled upper bound on its projection to `Z`, in terms of the dual of the reference lower bound.
The orthogonality required is `B q z = 0` for `q ∈ Q` and `z ∈ Z`. -/
theorem smul_map_projectionOnto_le_dualSubmodule_of_smul_le {Z Q : Submodule K V}
    (h : IsCompl Z Q) (hQ : Z ≤ Q.orthogonalBilin B)
    {M : Submodule R V} (hM : M ≤ B.dualSubmodule hσ M) (c : K) {L : Submodule R Z}
    (hL : σ c • L ≤ M.comap (Z.subtype.restrictScalars R)) :
    c • M.map ((Z.projectionOnto Q h).restrictScalars R) ≤
      (B.domRestrict₁₂ Z Z).dualSubmodule hσ L := by
  exact (smul_mono_right c (B.map_projectionOnto_le_dualSubmodule_comap_subtype hσ h hQ hM)).trans
    ((B.domRestrict₁₂ Z Z).smul_dualSubmodule_le_of_smul_le hσ c hL)

/-- The local alternative for an integral lattice when `B q z = 0` for `q ∈ Q` and `z ∈ Z`.
Write `P` for its projection onto `Z` and `I` for its intersection with `Z`. From `σ(c) • L ≤ I`,
either `c • I ≤ L`, or at a component where this bound fails the image of `I` equals that of `P`.

The component maps must detect containment in `L`. At each component where the image of the
reference dual is not contained in the image of `L`, the three one-sided scaling inclusions and
the weak cover are required. Integral units are a motivating case for the scaling inclusions. -/
theorem smul_comap_le_or_exists_map_comap_eq_map_projectionOnto {Z Q : Submodule K V}
    (h : IsCompl Z Q) (hQ : Z ≤ Q.orthogonalBilin B)
    {M : Submodule R V} (hM : M ≤ B.dualSubmodule hσ M) (c : K) {L : Submodule R Z}
    {ι : Type*} {S W : ι → Type*} [∀ i, Semiring (S i)] [∀ i, AddCommMonoid (W i)]
    [∀ i, Module (S i) (W i)] {ρ : ∀ i, R →+* S i} [∀ i, RingHomSurjective (ρ i)]
    (f : ∀ i, Z →ₛₗ[ρ i] W i)
    (hdetect : ∀ z : Z, (∀ i, f i z ∈ L.map (f i)) → z ∈ L) :
    let I := M.comap (Z.subtype.restrictScalars R)
    let P := M.map ((Z.projectionOnto Q h).restrictScalars R)
    σ c • L ≤ I →
    (∀ i, ((B.domRestrict₁₂ Z Z).dualSubmodule hσ L).map (f i) ≤ L.map (f i) ∨
      L.map (f i) ≤ (σ c • L).map (f i) ∧ (c • I).map (f i) ≤ I.map (f i) ∧
        P.map (f i) ≤ (c • P).map (f i) ∧
          L.map (f i) ⩿ ((B.domRestrict₁₂ Z Z).dualSubmodule hσ L).map (f i)) →
    c • I ≤ L ∨ ∃ i, ¬ (c • I).map (f i) ≤ L.map (f i) ∧ I.map (f i) = P.map (f i) := by
  intro I P hlo hlocal
  have hIP : I ≤ P := Submodule.comap_subtype_le_map_projectionOnto h M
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
  have hbetween := hc₁.trans (Submodule.map_mono (f := f i) hlo)
  have hupper := hc₃.trans hproj
  have hIP' := Submodule.map_mono (f := f i) hIP
  rcases hcover.eq_or_eq hbetween (hIP'.trans hupper) with he | he
  · exact (hi (he ▸ hc₂ hzi)).elim
  · exact ⟨i, fun hs ↦ hi (hs hzi), hIP'.antisymm (he ▸ hupper)⟩

end LinearMap
