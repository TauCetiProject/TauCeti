/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RingTheory.Noetherian.Defs

import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Finite free quotients of group rings from matrix representations

For a finite family of matrix representations `τ s : G →* Matrix (m s) (m s) K` over a commutative
`O`-algebra `K`, `groupRingPiHom O τ : MonoidAlgebra O G →ₐ[O] ∀ s, Matrix (m s) (m s) K` has image
`T` presenting the quotient of `MonoidAlgebra O G` by the common kernel of the linear extensions.
When each `τ s` lands in a finitely generated `O`-submodule (e.g. when conjugate to matrices over a
finitely generated `O`-submodule of `K`), `T` is finite over any Noetherian ring `O`, and finite
free when `O` is a PID and `K` is `O`-torsion-free. Along `w : Δ →* MonoidAlgebra O G`, the column
maps `groupRingQuotientColMap` form a jointly injective `Δ`-equivariant family from
`groupRingQuotientLeftMul O w τ` into `viaGroupRing O w (τ s)`.

## References

* Adapted and generalized from `New.Period.groupRingHom`, `New.Period.viaGroupRing`,
  `New.Period.finite_range_pi_groupRingHom`, and `New.Period.exists_finite_groupRing_quotient` in
  `src/Lib/PadicHodge/Limit/CrystallineLimit.lean` of `grh-lean`
  (https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
  Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open scoped Matrix

namespace TauCeti.RepresentationTheory

section GroupRingPiHom
variable (O : Type*) [CommRing O] {K G κ : Type*} [CommRing K] [Algebra O K] [Monoid G]
  {m : κ → Type*} [∀ s, Fintype (m s)] [∀ s, DecidableEq (m s)]

/-- The `O`-algebra homomorphism from `MonoidAlgebra O G` into `∀ s, Matrix (m s) (m s) K`
induced by a family `τ` of matrix representations of `G`. -/
noncomputable def groupRingPiHom (τ : ∀ s : κ, G →* Matrix (m s) (m s) K) :
    MonoidAlgebra O G →ₐ[O] ∀ s : κ, Matrix (m s) (m s) K :=
  AlgHom.pi fun s ↦ MonoidAlgebra.lift O (Matrix (m s) (m s) K) G (τ s)

@[simp] theorem groupRingPiHom_apply (τ : ∀ s : κ, G →* Matrix (m s) (m s) K)
    (y : MonoidAlgebra O G) (s : κ) :
    groupRingPiHom O τ y s = MonoidAlgebra.lift O (Matrix (m s) (m s) K) G (τ s) y := by rfl

/-- The kernel of `MonoidAlgebra O G → (groupRingPiHom O τ).range` is the common kernel of the
linear extensions `MonoidAlgebra.lift O _ G (τ s)`. -/
theorem rangeRestrict_groupRingPiHom_eq_zero_iff (τ : ∀ s : κ, G →* Matrix (m s) (m s) K)
    (y : MonoidAlgebra O G) :
    (groupRingPiHom O τ).rangeRestrict y = 0 ↔
      ∀ s : κ, MonoidAlgebra.lift O (Matrix (m s) (m s) K) G (τ s) y = 0 :=
  Subtype.ext_iff.trans funext_iff

/-- If `O` is Noetherian, `κ` is finite, and each `τ s` takes values in a finitely generated
`O`-submodule of `Matrix (m s) (m s) K`, then `(groupRingPiHom O τ).range` is finite over `O`. -/
theorem finite_range_groupRingPiHom [IsNoetherianRing O] [Finite κ]
    {τ : ∀ s : κ, G →* Matrix (m s) (m s) K}
    (hτ : ∀ s : κ, ∃ M : Submodule O (Matrix (m s) (m s) K), M.FG ∧ ∀ g : G, τ s g ∈ M) :
    Module.Finite O (groupRingPiHom O τ).range := by
  classical
  choose M hM_fg hM_mem using hτ
  refine Module.Finite.of_fg
    ((Submodule.fg_pi hM_fg).of_le (S := (groupRingPiHom O τ).range.toSubmodule) ?_)
  rintro _ ⟨y, rfl⟩ s -
  refine MonoidAlgebra.induction_on (motive := fun y ↦ groupRingPiHom O τ y s ∈ M s) y
    (fun g ↦ ?_) (fun y₁ y₂ h₁ h₂ ↦ ?_) (fun r y hy ↦ ?_)
  · simpa [groupRingPiHom_apply] using hM_mem s g
  · simpa only [map_add, Pi.add_apply] using Submodule.add_mem (M s) h₁ h₂
  · simpa only [map_smul, Pi.smul_apply] using Submodule.smul_mem (M s) r hy

/-- If `O` is Noetherian, `κ` is finite, and each `τ s` is conjugate by `P s` to matrices over a
finitely generated `O`-submodule `A s` of `K`, then `(groupRingPiHom O τ).range` is finite. -/
theorem finite_range_groupRingPiHom_of_conj [IsNoetherianRing O] [Finite κ]
    {τ : ∀ s : κ, G →* Matrix (m s) (m s) K}
    (hτ : ∀ s : κ, ∃ (A : Submodule O K) (P : (Matrix (m s) (m s) K)ˣ),
      A.FG ∧ ∀ (g : G) (i j : m s), (P.inv * τ s g * P.val) i j ∈ A) :
    Module.Finite O (groupRingPiHom O τ).range := by
  refine finite_range_groupRingPiHom O fun s ↦ ?_
  obtain ⟨A, P, hA_fg, hA_mem⟩ := hτ s
  have : Module.Finite O A := Module.Finite.iff_fg.mpr hA_fg
  let L : (m s → m s → A) →ₗ[O] Matrix (m s) (m s) K :=
    { toFun := fun M ↦ P.val * Matrix.of (fun i j ↦ (M i j : K)) * P.inv
      map_add' := fun M₁ M₂ ↦ by
        have h : (Matrix.of fun i j ↦ ((M₁ + M₂) i j : K)) =
            (Matrix.of fun i j ↦ (M₁ i j : K)) + (Matrix.of fun i j ↦ (M₂ i j : K)) := by
          ext i j; simp
        rw [h, mul_add, add_mul]
      map_smul' := fun r M ↦ by
        have h : (Matrix.of fun i j ↦ ((r • M) i j : K)) =
            r • (Matrix.of fun i j ↦ (M i j : K)) := by ext i j; simp
        rw [h, mul_smul_comm, smul_mul_assoc]; rfl }
  refine ⟨LinearMap.range L, by rw [← Submodule.map_top]; exact Module.Finite.fg_top.map L,
    fun g ↦ ⟨fun i j ↦ ⟨(P.inv * τ s g * P.val) i j, hA_mem g i j⟩, ?_⟩⟩
  have h : (Matrix.of fun i j ↦ (P.inv * τ s g * P.val) i j) = P.inv * τ s g * P.val := rfl
  dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk]; rw [h]; simp [mul_assoc]

/-- Over a PID `O`, if `K` is `O`-torsion-free and `(groupRingPiHom O τ).range` is finite over
`O`, then it is finite free over `O`. -/
theorem free_range_groupRingPiHom [IsDomain O] [IsPrincipalIdealRing O] [Module.IsTorsionFree O K]
    (τ : ∀ s : κ, G →* Matrix (m s) (m s) K) [Module.Finite O (groupRingPiHom O τ).range] :
    Module.Free O (groupRingPiHom O τ).range := by
  have : Module.IsTorsionFree O (groupRingPiHom O τ).range :=
    Module.IsTorsionFree.of_smul_eq_zero fun r t hrt ↦ by
      by_cases hr : r = 0
      · exact Or.inl hr
      · refine Or.inr <| Subtype.ext <| funext fun s ↦ Matrix.ext fun i j ↦ ?_
        have hij : r • t.val s i j = 0 :=
          congrFun (congrFun (congrFun (congrArg Subtype.val hrt) s) i) j
        exact (smul_eq_zero.mp hij).resolve_left hr
  exact Module.free_of_finite_type_torsion_free'

end GroupRingPiHom

section PullbackAndColumns
variable (O : Type*) [CommRing O] {K G Δ κ : Type*} [CommRing K] [Algebra O K]
  [Monoid G] [Monoid Δ] {m : κ → Type*} [∀ s, Fintype (m s)] [∀ s, DecidableEq (m s)]

/-- Pullback of `σ : G →* Matrix n n K` along `w : Δ →* MonoidAlgebra O G`, acting on `n → K`
by left multiplication with `MonoidAlgebra.lift O _ G σ (w g)`. -/
noncomputable def viaGroupRing {n : Type*} [Fintype n] [DecidableEq n]
    (w : Δ →* MonoidAlgebra O G) (σ : G →* Matrix n n K) : Representation K Δ (n → K) :=
  (Matrix.toLinAlgEquiv' (R := K) (n := n)).toAlgHom.toMonoidHom.comp
    ((MonoidAlgebra.lift O (Matrix n n K) G σ).toMonoidHom.comp w)

@[simp] theorem viaGroupRing_apply {n : Type*} [Fintype n] [DecidableEq n]
    (w : Δ →* MonoidAlgebra O G) (σ : G →* Matrix n n K) (g : Δ) (v : n → K) :
    viaGroupRing O w σ g v = MonoidAlgebra.lift O (Matrix n n K) G σ (w g) *ᵥ v := by rfl

/-- Left-multiplication representation of `Δ` on `(groupRingPiHom O τ).range` through `w`. -/
noncomputable def groupRingQuotientLeftMul (w : Δ →* MonoidAlgebra O G)
    (τ : ∀ s : κ, G →* Matrix (m s) (m s) K) :
    Representation O Δ (groupRingPiHom O τ).range :=
  (Algebra.lmul O (groupRingPiHom O τ).range).toMonoidHom.comp
    ((groupRingPiHom O τ).rangeRestrict.toMonoidHom.comp w)

@[simp] theorem groupRingQuotientLeftMul_apply (w : Δ →* MonoidAlgebra O G)
    (τ : ∀ s : κ, G →* Matrix (m s) (m s) K) (g : Δ) (t : (groupRingPiHom O τ).range) :
    groupRingQuotientLeftMul O w τ g t = (groupRingPiHom O τ).rangeRestrict (w g) * t := by rfl

/-- The `(s, j)`-column map sending `t ∈ (groupRingPiHom O τ).range` to column `j` of `t.val s`. -/
noncomputable def groupRingQuotientColMap (τ : ∀ s : κ, G →* Matrix (m s) (m s) K)
    (s : κ) (j : m s) : (groupRingPiHom O τ).range →ₗ[O] (m s → K) where
  toFun t := t.val s *ᵥ Pi.single j 1
  map_add' _ _ := by simp
  map_smul' _ _ := by ext i; simp [Matrix.mulVec_single]

@[simp] theorem groupRingQuotientColMap_apply (τ : ∀ s : κ, G →* Matrix (m s) (m s) K)
    (s : κ) (j : m s) (t : (groupRingPiHom O τ).range) :
    groupRingQuotientColMap O τ s j t = t.val s *ᵥ Pi.single j 1 := by rfl

/-- The column evaluations `groupRingQuotientColMap O τ s j` are jointly injective. -/
theorem groupRingQuotientColMap_jointly_injective (τ : ∀ s : κ, G →* Matrix (m s) (m s) K)
    (t : (groupRingPiHom O τ).range)
    (ht : ∀ (s : κ) (j : m s), groupRingQuotientColMap O τ s j t = 0) : t = 0 := by
  ext s i j; simpa [groupRingQuotientColMap_apply] using congrFun (ht s j) i

/-- Each column evaluation intertwines `groupRingQuotientLeftMul` with `viaGroupRing`. -/
theorem groupRingQuotientColMap_equivariant (w : Δ →* MonoidAlgebra O G)
    (τ : ∀ s : κ, G →* Matrix (m s) (m s) K) (s : κ) (j : m s)
    (g : Δ) (t : (groupRingPiHom O τ).range) :
    groupRingQuotientColMap O τ s j (groupRingQuotientLeftMul O w τ g t) =
      viaGroupRing O w (τ s) g (groupRingQuotientColMap O τ s j t) := by
  rw [groupRingQuotientColMap_apply, groupRingQuotientLeftMul_apply, viaGroupRing_apply,
    Subalgebra.coe_mul, Pi.mul_apply, ← Matrix.mulVec_mulVec]; rfl

end PullbackAndColumns

end TauCeti.RepresentationTheory
