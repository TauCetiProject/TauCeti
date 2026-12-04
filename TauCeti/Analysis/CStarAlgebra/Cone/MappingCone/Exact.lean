/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Cone.MappingCylinder.Basic
public import TauCeti.Analysis.CStarAlgebra.Homotopy.KTheory
public import TauCeti.Analysis.CStarAlgebra.Projection.KZero.Exact
public import TauCeti.Analysis.Matrix.GeneralLinearGroup.Unitization.Exact

/-!
# Exactness of the mapping-cone sequences in `K`-theory

For a `⋆`-homomorphism `φ : A →⋆ₙₐ[ℂ] B` of C⋆-algebras with mapping cone
`C_φ = TauCeti.CStarMappingCone φ`, this file proves that the sequences

`K_i(SB) → K_i(C_φ) → K_i(A) → K_i(B)`, for `i = 0, 1`,

are exact at `K_i(C_φ)` and at `K_i(A)`. Exactness at `K_i(C_φ)` is half-exactness of `K_i` for
the extension `0 → SB → C_φ → A → 0`. Exactness at `K_i(A)` is half-exactness for the mapping
cylinder extension `0 → C_φ → Z_φ → B → 0`, transported along the homotopy equivalence `Z_φ ≃ A`
under which evaluation at `0` becomes `φ` (`TauCeti.CStarMappingCylinder.fstHomotopyEquiv`,
`TauCeti.CStarMappingCylinder.evalHomotopy`).

## Main statements

* `TauCeti.CStarMappingCone.range_unitizationKZero_map_inr_eq_ker`,
  `range_unitizationKOne_map_inr_eq_ker`: exactness at `K_i(C_φ)`.
* `TauCeti.CStarMappingCone.range_unitizationKZero_map_fstHom_eq_ker`,
  `range_unitizationKOne_map_fstHom_eq_ker`: exactness at `K_i(A)`.

## References

* Bruce Blackadar, *K-Theory for Operator Algebras*, Theorem 8.2.2 and Corollary 8.2.3.
-/

public section

/-- If `f = e ∘ g` and `h' = h ∘ e` with `e` surjective, then exactness of `g, h'` (`range g =
ker h'`) gives exactness of `f, h`. -/
@[to_additive /-- If `f = e ∘ g` and `h' = h ∘ e` with `e` surjective, then exactness of `g, h'`
(`range g = ker h'`) gives exactness of `f, h`. -/]
private theorem MonoidHom.range_eq_ker_of_comp_eq {G H K L : Type*} [Group G] [Group H] [Group K]
    [Group L] {f : G →* K} {g : G →* H} {e : H →* K} {h : K →* L} {h' : H →* L}
    (hf : f = e.comp g) (hh : h' = h.comp e) (hg : g.range = h'.ker)
    (he : Function.Surjective e) : f.range = h.ker := by
  rw [hf, MonoidHom.range_comp, hg, hh, ← MonoidHom.comap_ker,
    Subgroup.map_comap_eq_self_of_surjective he]

namespace TauCeti

namespace CStarMappingCone

variable {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] (φ : A →⋆ₙₐ[ℂ] B)

/-- **Exactness at `K₀(C_φ)`.** `K₀(SB) → K₀(C_φ) → K₀(A)` is exact. -/
theorem range_unitizationKZero_map_inr_eq_ker :
    (UnitizationKZero.map (inr φ)).range =
      (UnitizationKZero.map (CStarPullback.fstHom φ CStarCone.evalOne)).ker :=
  UnitizationKZero.range_map_eq_ker_map (inr_injective φ)
    (CStarPullback.fstHom_surjective φ CStarCone.evalOne_surjective) (exact_inr_fstHom φ)

/-- **Exactness at `K₁(C_φ)`.** `K₁(SB) → K₁(C_φ) → K₁(A)` is exact. -/
theorem range_unitizationKOne_map_inr_eq_ker :
    (UnitizationKOne.map (inr φ)).range =
      (UnitizationKOne.map (CStarPullback.fstHom φ CStarCone.evalOne)).ker :=
  UnitizationKOne.range_map_eq_ker_map (inr_injective φ)
    (CStarPullback.fstHom_surjective φ CStarCone.evalOne_surjective) (exact_inr_fstHom φ)

/-- **Exactness at `K₀(A)`.** `K₀(C_φ) → K₀(A) → K₀(B)` is exact: a class of `K₀(A)` killed by
`φ` comes from the mapping cone. -/
theorem range_unitizationKZero_map_fstHom_eq_ker :
    (UnitizationKZero.map (CStarPullback.fstHom φ CStarCone.evalOne)).range =
      (UnitizationKZero.map φ).ker := by
  let e := CStarMappingCylinder.fstHomotopyEquiv φ
  have hcomp : UnitizationKZero.map (CStarPullback.fstHom φ CStarCone.evalOne) =
      (UnitizationKZero.map e.toFun).comp
        (UnitizationKZero.map (CStarMappingCylinder.ofCone φ)) := by
    rw [← UnitizationKZero.map_comp, CStarMappingCylinder.fstHomotopyEquiv_toFun,
      CStarMappingCylinder.fstHom_comp_ofCone]
  have heval : UnitizationKZero.map (CStarMappingCylinder.evalZero φ) =
      (UnitizationKZero.map φ).comp (UnitizationKZero.map e.toFun) := by
    rw [← UnitizationKZero.map_comp, CStarMappingCylinder.fstHomotopyEquiv_toFun]
    exact (CStarMappingCylinder.evalHomotopy φ).homotopic.unitizationKZero_map_eq
  exact AddMonoidHom.range_eq_ker_of_comp_eq hcomp heval (UnitizationKZero.range_map_eq_ker_map
    (CStarMappingCylinder.ofCone_injective φ) (CStarMappingCylinder.evalZero_surjective φ)
    (CStarMappingCylinder.exact_ofCone_evalZero φ)) e.unitizationKZero_map_toFun_bijective.2

/-- **Exactness at `K₁(A)`.** `K₁(C_φ) → K₁(A) → K₁(B)` is exact: a class of `K₁(A)` killed by
`φ` comes from the mapping cone. -/
theorem range_unitizationKOne_map_fstHom_eq_ker :
    (UnitizationKOne.map (CStarPullback.fstHom φ CStarCone.evalOne)).range =
      (UnitizationKOne.map φ).ker := by
  let e := CStarMappingCylinder.fstHomotopyEquiv φ
  have hcomp : UnitizationKOne.map (CStarPullback.fstHom φ CStarCone.evalOne) =
      (UnitizationKOne.map e.toFun).comp
        (UnitizationKOne.map (CStarMappingCylinder.ofCone φ)) := by
    rw [← UnitizationKOne.map_comp, CStarMappingCylinder.fstHomotopyEquiv_toFun,
      CStarMappingCylinder.fstHom_comp_ofCone]
  have heval : UnitizationKOne.map (CStarMappingCylinder.evalZero φ) =
      (UnitizationKOne.map φ).comp (UnitizationKOne.map e.toFun) := by
    rw [← UnitizationKOne.map_comp, CStarMappingCylinder.fstHomotopyEquiv_toFun]
    exact (CStarMappingCylinder.evalHomotopy φ).homotopic.unitizationKOne_map_eq
  exact MonoidHom.range_eq_ker_of_comp_eq hcomp heval (UnitizationKOne.range_map_eq_ker_map
    (CStarMappingCylinder.ofCone_injective φ) (CStarMappingCylinder.evalZero_surjective φ)
    (CStarMappingCylinder.exact_ofCone_evalZero φ)) e.unitizationKOne_map_toFun_bijective.2

end CStarMappingCone

end TauCeti
