/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.InvariantForm.RootPlane.Chamber
public import TauCeti.Geometry.Symplectic.Coadjoint.Unitary.RootPlane

/-!
# The centre of `U(n)` and its closed Weyl chambers

Let `𝔲(n) = TauCeti.unitaryLieAlgebra ι` be the Lie algebra of skew-Hermitian matrices, with
centre `𝔷 = iℝ · 1` (`TauCeti.mem_center_unitaryLieAlgebra_iff`) and derived algebra
`[𝔲(n), 𝔲(n)] = 𝔰𝔲(n)`, the traceless matrices
(`TauCeti.mem_derivedSeries_one_unitaryLieAlgebra_iff`). The trace pairing
`⟨H, X⟩ = -i tr(H X)` identifies the Hermitian matrices with `𝔲(n)*`
(`TauCeti.unitaryTracePairingEquiv`). Under this pairing the centre is orthogonal to `𝔰𝔲(n)`: the
dual of the centre is the line `ℝ · 1` of real scalars
(`TauCeti.unitaryTracePairing_mem_dualAnnihilator_derivedSeries_iff`) and the dual of `𝔰𝔲(n)` is
the space of traceless Hermitian matrices
(`TauCeti.unitaryTracePairing_mem_dualAnnihilator_center_iff`). This file computes how the roots of
the diagonal torus see the centre, and what that means for the closed Weyl chambers.

* **The roots vanish on the centre.** The roots `α_(j k)(i diag(θ)) = θ_j - θ_k` of the diagonal
  torus `𝔱` vanish at every central element of `𝔱` (`TauCeti.unitaryRoot_eq_zero_of_mem_center`).
* **The chamber of `𝔱` is not pointed.** For a strictly decreasing `θ₀`, the closed chamber of
  `X₀ = i diag(θ₀)`, the set of points of `𝔱` at which no root has the sign opposite to its sign at
  `X₀`, consists of the `i diag(θ)` with `θ` decreasing
  (`TauCeti.mem_closedChamber_unitaryRoot_iff`). It contains the whole central line `iℝ · 1`.
  More generally, for every `X₀ ∈ 𝔱` at which no root vanishes, the lines through `0` in its
  closed chamber are exactly the central directions
  (`TauCeti.IsRootPlaneDecomposition.lineal_closedChamber` applied to
  `TauCeti.isRootPlaneDecomposition_unitaryLieAlgebra`). In particular, for `n ≥ 1` the closed
  chamber of any element of `𝔱` is not pointed (`TauCeti.not_salient_closedChamber_unitaryRoot`).
  Restricted to the semisimple part `𝔱 ∩ 𝔰𝔲(n)`, the traceless diagonal matrices, the closed
  chamber is pointed (`TauCeti.salient_closedChamber_domRestrict_unitaryRoot`). This is why the
  centre is carried as an unrestricted factor beside the chamber of the semisimple part, as in
  `TauCeti.IsRootPlaneDecomposition.centerProdChamberCoadjointOrbitHomeomorph`.

## References

* T. Bröcker and T. tom Dieck, *Representations of Compact Lie Groups*, Graduate Texts in
  Mathematics 98, Springer, 1985, Chapter IV (the unitary groups) and Chapter V, § 2.
-/

public section

open Matrix Module Complex LieAlgebra

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The roots on the centre -/

/-- The constant element `i diag(s, …, s) = i s · 1` of the diagonal torus is central in `𝔲(n)`. -/
theorem unitaryTorusLieMap_const_mem_center (s : ℝ) :
    unitaryTorusLieMap ι (fun _ ↦ s) ∈ center ℝ (unitaryLieAlgebra ι) :=
  mem_center_unitaryLieAlgebra_iff.mpr ⟨s, coe_unitaryTorusLieMap_const s⟩

/-- **The roots vanish on the centre.** Every root `α_(j k)(i diag(θ)) = θ_j - θ_k` of the
diagonal torus of `𝔲(n)` vanishes at the central elements `i s · 1` of the torus. -/
theorem unitaryRoot_eq_zero_of_mem_center (j k : ι) {X : unitaryTorusLieSubspace ι}
    (hX : (X : unitaryLieAlgebra ι) ∈ center ℝ (unitaryLieAlgebra ι)) :
    unitaryRoot j k X = 0 := by
  obtain ⟨θ, hθ⟩ := X.property
  obtain ⟨s, hs⟩ := mem_center_unitaryLieAlgebra_iff.mp hX
  have hX' : X = ⟨unitaryTorusLieMap ι θ, LinearMap.mem_range_self _ θ⟩ := Subtype.ext hθ.symm
  -- `X = i diag(θ)` equals `i diag(s, …, s)`, so `θ` is constantly `s`.
  have hθs : θ = fun _ ↦ s :=
    unitaryTorusLieMap_injective (Subtype.ext (by rw [hθ, hs, coe_unitaryTorusLieMap_const]))
  rw [hX', unitaryRoot_mk, hθs, sub_self]

/-! ### The closed Weyl chamber of the diagonal torus -/

section LinearOrder

variable [LinearOrder ι]

/-- **The closed Weyl chamber of `U(n)` consists of the decreasing diagonals.** For a strictly
decreasing `θ₀`, the closed chamber of `i diag(θ₀)` for the positive roots of the diagonal torus
contains `i diag(θ)` exactly when `θ` is decreasing. In particular it contains every central
element `i s · 1`, the case of a constant `θ`. -/
theorem mem_closedChamber_unitaryRoot_iff {θ₀ : ι → ℝ} (hθ₀ : StrictAnti θ₀) (θ : ι → ℝ) :
    (⟨unitaryTorusLieMap ι θ, LinearMap.mem_range_self _ θ⟩ : unitaryTorusLieSubspace ι) ∈
        closedChamber (fun p : {p : ι × ι // p.1 < p.2} ↦ unitaryRoot p.val.1 p.val.2)
          ⟨unitaryTorusLieMap ι θ₀, LinearMap.mem_range_self _ θ₀⟩ ↔
      Antitone θ := by
  simp only [mem_closedChamber, unitaryRoot_mk, Subtype.forall, Prod.forall]
  refine ⟨fun h j k hjk ↦ hjk.eq_or_lt.elim (fun e ↦ e ▸ le_rfl) fun hlt ↦ ?_,
    fun h j k hjk ↦ mul_nonneg (sub_nonneg.mpr (h hjk.le)) (sub_nonneg.mpr (hθ₀ hjk).le)⟩
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left (h j k hlt) (sub_pos.mpr (hθ₀ hlt)))

/-- **A closed Weyl chamber of `U(n)` in the whole torus is not pointed.** For `n ≥ 1`, the closed
chamber of any element `X₀` of the diagonal torus contains a line through `0`: every root vanishes
on the central line `iℝ · 1`, so the chamber contains it. -/
theorem not_salient_closedChamber_unitaryRoot [Nonempty ι] (X₀ : unitaryTorusLieSubspace ι) :
    ¬(closedChamber (fun p : {p : ι × ι // p.1 < p.2} ↦ unitaryRoot p.val.1 p.val.2) X₀ :
      ConvexCone ℝ (unitaryTorusLieSubspace ι)).Salient := by
  -- The central element `z = i · 1` of the torus is nonzero, and `z` and `-z` lie in the chamber.
  let z : unitaryTorusLieSubspace ι :=
    ⟨unitaryTorusLieMap ι (fun _ ↦ 1), LinearMap.mem_range_self _ _⟩
  have hz : (z : unitaryLieAlgebra ι) ∈ center ℝ (unitaryLieAlgebra ι) :=
    unitaryTorusLieMap_const_mem_center 1
  have hz0 : z ≠ 0 := fun h ↦ by
    obtain ⟨i⟩ := ‹Nonempty ι›
    have h1 : (fun _ ↦ (1 : ℝ)) = 0 := unitaryTorusLieMap_injective (by
      rw [map_zero (unitaryTorusLieMap ι)]; exact Submodule.coe_eq_zero.mpr h)
    exact one_ne_zero (congrFun h1 i)
  exact fun hs ↦ hs z
    (mem_closedChamber_of_forall_eq_zero fun _ ↦ unitaryRoot_eq_zero_of_mem_center _ _ hz) hz0
    (mem_closedChamber_of_forall_eq_zero fun _ ↦ by
      rw [map_neg, unitaryRoot_eq_zero_of_mem_center _ _ hz, neg_zero])

/-- **The closed Weyl chamber of `SU(n)` is pointed.** On the semisimple part of the diagonal
torus, the traceless diagonal matrices `𝔱 ∩ 𝔰𝔲(n)`, the closed chamber of the restricted roots at
an element where no root vanishes contains no line through `0`. -/
theorem salient_closedChamber_domRestrict_unitaryRoot
    {X₀ : (derivedSeries ℝ (unitaryLieAlgebra ι) 1).toSubmodule.comap
      (unitaryTorusLieSubspace ι).subtype}
    (hX₀ : ∀ p : {p : ι × ι // p.1 < p.2}, unitaryRoot p.val.1 p.val.2 X₀ ≠ 0) :
    (closedChamber (fun p : {p : ι × ι // p.1 < p.2} ↦ (unitaryRoot p.val.1 p.val.2).domRestrict
        ((derivedSeries ℝ (unitaryLieAlgebra ι) 1).toSubmodule.comap
          (unitaryTorusLieSubspace ι).subtype)) X₀ :
      ConvexCone ℝ ((derivedSeries ℝ (unitaryLieAlgebra ι) 1).toSubmodule.comap
        (unitaryTorusLieSubspace ι).subtype)).Salient :=
  isRootPlaneDecomposition_unitaryLieAlgebra.salient_closedChamber_domRestrict
    (unitaryLieAlgebra ι).isSymm_reTraceForm.isRefl
    (unitaryLieAlgebra ι).posDef_reTraceForm.anisotropic
    lieInvariant_reTraceForm_unitaryLieAlgebra hX₀

end LinearOrder

end TauCeti
