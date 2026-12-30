/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Euclidean.Cube
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic
import TauCeti.Analysis.Calculus.GraphFlattening.Basic
import TauCeti.Analysis.InnerProductSpace.Euclidean.LastCoordinate

/-!
# Covering a Lipschitz domain by bi-Lipschitz images of the cube

The closure of a bounded Lipschitz domain admits a finite cover by bounded open sets
`U` such that each `U ∩ Ω` is the image of the open unit cube under an ambient bi-Lipschitz
homeomorphism. This lets a smooth partition of unity on the closure reduce compactness
questions for differential forms to a single model domain.

At a boundary point, `TauCeti.graphFlattening` subtracts the Lipschitz graph height.
We take a box across the resulting flat boundary and retain its positive half. Thus the
upper face of the patch follows the graph too. The two Lipschitz constants, after scaling
the cube to side length `r`, are bounded by `(1 + L) * r` and `(1 + L) / r`.
-/

public section

namespace Set

open TauCeti Filter Topology
open scoped NNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Set F} {L : ℝ≥0} {n : ℕ}

/-- Coordinates for the cube with the normal direction last. -/
private theorem exists_normal_coordinates (b : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    ∃ A : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × E),
      ∀ z, (A z).fst = z (Fin.last n) := by
  refine ⟨(EuclideanSpace.snocLinearIsometryEquiv n).symm.trans
    (LinearIsometryEquiv.withLpProdCongr 2 (.refl ℝ ℝ) b.symm), fun z ↦ ?_⟩
  simp [LinearIsometryEquiv.withLpProdCongr_apply]

/-- At a Lipschitz boundary point, arbitrarily small bounded open neighbourhoods cut out
bi-Lipschitz images of the open unit cube. The bounds use the graph constant `L` and the
side length `r` in flattened coordinates. -/
theorem IsLipschitzDomainAtWith.exists_image_openUnitCube {x : F}
    (h : Ω.IsLipschitzDomainAtWith (E := E) L x)
    (b : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) {W : Set F} (hW : W ∈ 𝓝 x) :
    ∃ (U : Set F) (Φ : EuclideanSpace ℝ (Fin (n + 1)) ≃ₜ F) (r : ℝ≥0),
      IsOpen U ∧ Bornology.IsBounded U ∧ x ∈ U ∧ U ⊆ W ∧ 0 < r ∧
      LipschitzWith ((1 + L) * r) Φ ∧ LipschitzWith ((1 + L) / r) Φ.symm ∧
      Φ '' (openUnitCube (Fin (n + 1)) : Set _) = U ∩ Ω := by
  obtain ⟨A, hA⟩ := exists_normal_coordinates b
  obtain ⟨g, φ, a, d, hg, hc⟩ := (isLipschitzDomainAtWith_iff ..).mp h
  let S := graphFlattening φ hc.lipschitzWith.continuous
  let e := (A.toHomeomorph.trans S.symm).trans g.symm.toHomeomorph
  have he (z) : e z = g.symm (S.symm (A z)) := by simp [e]
  have he₀ : e 0 = x := by
    apply g.injective
    simp [he, S, hc.apply_zero, hg]
  have h₁ : LipschitzWith (1 + L) e := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro z w
    simpa [he, S] using
      (lipschitzWith_graphFlattening_symm hc.lipschitzWith).dist_le_mul (A z) (A w)
  have h₂ : LipschitzWith (1 + L) e.symm := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro y z
    simpa [e, S] using (lipschitzWith_graphFlattening hc.lipschitzWith).dist_le_mul (g y) (g z)
  have hΩ : ∀ᶠ z in 𝓝 0, e z ∈ Ω ↔ ∀ i ∈ ({Fin.last n} : Set _), 0 < z i := by
    have hU := hc.toIsLipschitzChart.preimage_normalCylinder_mem_nhds hg
    rw [← he₀] at hU
    filter_upwards [e.continuous.continuousAt hU] with z hz
    rw [hc.mem_iff hz]
    simp [he, S, hA]
  rw [← he₀] at hW ⊢
  exact e.exists_image_openUnitCube_of_orthant h₁ h₂ hΩ hW

/-- **Finite cubical cover of a bounded Lipschitz domain.** The bounded open sets cover
the whole closure, and their intersections with the domain are bi-Lipschitz images of
the unit cube. The isometry `g` allows the domain to be given in any rigid coordinates,
including Euclidean space itself. -/
theorem IsLipschitzDomainWith.exists_finset_image_openUnitCube_cover
    {D : Set (WithLp 2 (ℝ × E))} (h : D.IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded D) (g : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] F)
    (b : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    ∃ (t : Finset F) (U : F → Set F),
      (∀ x ∈ t, x ∈ closure (g '' D) ∧ IsOpen (U x) ∧ Bornology.IsBounded (U x) ∧ x ∈ U x ∧
        ∃ (Φ : EuclideanSpace ℝ (Fin (n + 1)) ≃ₜ F) (r : ℝ≥0), 0 < r ∧
          LipschitzWith ((1 + L) * r) Φ ∧ LipschitzWith ((1 + L) / r) Φ.symm ∧
          Φ '' (openUnitCube (Fin (n + 1)) : Set _) = U x ∩ g '' D) ∧
      closure (g '' D) ⊆ ⋃ x ∈ t, U x := by
  set Ω := g '' D
  have himage : g.symm '' Ω = D := g.toContinuousAffineEquiv.symm_image_image D
  obtain ⟨ho, hfr⟩ := (isLipschitzDomainWith_image_iff (Omega := Ω) g.symm).mp
    (himage.symm ▸ h : (g.symm '' Ω).IsLipschitzDomainWith L)
  obtain ⟨A, -⟩ := exists_normal_coordinates b
  let T := A.trans g.linearIsometryEquiv
  have : FiniteDimensional ℝ F := .of_surjective T.toLinearEquiv.toLinearMap T.surjective
  have hlocal (x) (hx : x ∈ closure Ω) :
      ∃ U : Set F, IsOpen U ∧ Bornology.IsBounded U ∧ x ∈ U ∧
        ∃ (Φ : EuclideanSpace ℝ (Fin (n + 1)) ≃ₜ F) (r : ℝ≥0), 0 < r ∧
          LipschitzWith ((1 + L) * r) Φ ∧ LipschitzWith ((1 + L) / r) Φ.symm ∧
          Φ '' (openUnitCube (Fin (n + 1)) : Set _) = U ∩ Ω := by
    by_cases hxΩ : x ∈ Ω
    · let e := T.toAffineIsometryEquiv.trans (AffineIsometryEquiv.vaddConst ℝ x)
      have he : e 0 = x := by simp [e]
      have hU : Ω ∈ 𝓝 (e 0) := ho.mem_nhds (he.symm ▸ hxΩ)
      have hm : ∀ᶠ z in 𝓝 0, e z ∈ Ω ↔ ∀ i ∈ (∅ : Set (Fin (n + 1))), 0 < z i := by
        filter_upwards [e.continuous.continuousAt hU] with z hz using iff_of_true hz (by simp)
      have hL : (1 : ℝ≥0) ≤ 1 + L := le_self_add
      obtain ⟨U, Φ, r, hUo, hUb, hUx, -, hrest⟩ :=
        e.toHomeomorph.exists_image_openUnitCube_of_orthant
          (e.lipschitzWith.weaken hL) (e.symm.lipschitzWith.weaken hL) hm hU
      exact ⟨U, hUo, hUb, by simpa only [AffineIsometryEquiv.coe_toHomeomorph, he] using hUx,
        Φ, r, hrest⟩
    · have hxfr : x ∈ frontier Ω := ⟨hx, by rwa [ho.interior_eq]⟩
      obtain ⟨U, Φ, r, hUo, hUb, hUx, -, hrest⟩ :=
        (hfr x hxfr).exists_image_openUnitCube b univ_mem
      exact ⟨U, hUo, hUb, hUx, Φ, r, hrest⟩
  choose! U hU using hlocal
  have hK := (g.lipschitzWith.isBounded_image hb).isCompact_closure
  obtain ⟨t, ht, hcover⟩ := hK.elim_nhds_subcover U fun x hx ↦
    (hU x hx).1.mem_nhds (hU x hx).2.2.1
  exact ⟨t, U, fun x hx ↦ ⟨ht x hx, hU x (ht x hx)⟩, hcover⟩

end Set
