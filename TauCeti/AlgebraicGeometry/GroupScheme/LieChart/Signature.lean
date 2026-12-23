/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.LieChart
public import TauCeti.LinearAlgebra.Matrix.SignatureCondition
public import TauCeti.AlgebraicGeometry.GroupScheme.Tangent.Line
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import TauCeti.AlgebraicGeometry.Morphisms.Thickening

/-!
# The tangent line of a Lie chart with the signature condition

Let `G` be a commutative group scheme over `S` with an action `ρ` of a semiring `O`, and `z` a
Lie chart of `G` over `s : Spec B ⟶ S` with matrices `m a`. Suppose the matrices satisfy the
signature condition `TauCeti.HasSignature χ m b b'` with `χ b' = 0`: some vector `X` with a unit
entry has `m a *ᵥ X = χ a • X` for all `a`, and `m b = X ξᵀ` for some `ξ`. Then `G` has a tangent
line (`TauCeti.GroupScheme.IsTangentLine`) on which `O` acts through `χ` and into which `ρ b` maps
every tangent vector at the unit. The proof takes for the value of the line at `c : B` the
tangent vector with coordinates `c X ε`: the chart makes coordinates additive and the action
linear on tangent vectors, and `m b = X ξᵀ` sends coordinates `w ε` to `⟨ξ, w⟩ X ε`.

## Main results

* `TauCeti.GroupScheme.IsLieChart.exists_isTangentLine_of_hasSignature`: under the signature
  condition with `χ b' = 0`, a Lie chart has a tangent line.

## Implementation notes

Adapted from `New.Variety.exists_isLieLine` in
`src/Lib/Shimura/CongruenceRelation/KernelReduction.lean` of
leanprover-community/riemann-hypothesis, https://github.com/leanprover-community/riemann-hypothesis
at commit `bc0e48a9c6` (Apache 2.0). The source states this for the group scheme of an object of
a theta family over a field `k` over a local ring, with `b = star β - b₀` and `b' = β - b₀`; here
`G`, `O`, the base ring `B` and the elements `b`, `b'` are arbitrary.
-/

public section

open CategoryTheory AlgebraicGeometry TrivSqZeroExt
open TauCeti.AlgebraicGeometry (dualNumberScale dualNumberScale_left)
open scoped Matrix CategoryTheory.MonObj

universe u

namespace TauCeti.GroupScheme

variable {S : Scheme.{u}} {G : Over S} [GrpObj G] [IsCommMonObj G] {O : Type*} [Semiring O]
  {ρ : O →+* End (CommGrp.mk G)} {n : Type u} [Fintype n] [DecidableEq n] {B : CommRingCat.{u}}

omit [DecidableEq n] in
/-- If `m b = X ξᵀ`, then `ρ b` sends a tangent vector with coordinates `w ε` to one with
coordinates `⟨ξ, w⟩ X ε`. -/
private lemma IsLieChart.exists_unitCoordinates_comp_asHom_eq {s : Spec B ⟶ S}
    {U : G.left.Opens} {z : n → Γ(G.left, U)} {m : O → Matrix n n B} (h : IsLieChart G ρ s U z m)
    {X ξ : n → B} {b : O} (hm : ∀ i j, m b i j = X i * ξ j)
    {v : Over.mk (Spec.map (CommRingCat.ofHom (inlHom B B)) ≫ s) ⟶ G}
    (hv : v ∈ infinitesimalPoints G
        (Spec.map (CommRingCat.ofHom (fstHom B B B : TrivSqZeroExt B B →+* B)))
        (Spec.map (CommRingCat.ofHom (inlHom B B)) ≫ s)) :
    ∃ w : B, unitCoordinates z (v ≫ (ρ b).asHom.hom.hom.hom) = fun i ↦ inr (X i * w) := by
  let ε := CommRingCat.ofHom (inlHom B B)
  have hU := h.preimage_one_eq_top ε
  refine ⟨∑ j, ξ j * (unitCoordinates z v j).snd, ?_⟩
  have hvU := preimage_left_eq_top_of_mem_infinitesimalPoints hU hv
  have h_fst (i : n) : (unitCoordinates z v i).fst = 0 := by
    simpa [RingHom.mem_ker] using unitCoordinates_mem_ker z hU hvU hv i
  rw [h.unitCoordinates_comp_asHom ε _ fst_surjective (kerIdeal_sq B B) _ hv b]
  funext i
  ext
  · simp [Matrix.mulVec, dotProduct, ε, fst_sum, h_fst]
  · simp [Matrix.mulVec, dotProduct, ε, snd_sum, h_fst, hm, Finset.mul_sum, mul_assoc]

/-- **The tangent line of a Lie chart.** Let `z` be a Lie chart over `s : Spec B ⟶ S` with
matrices `m a` satisfying the signature condition `HasSignature χ m b b'` with `χ b' = 0`. Then
there is a tangent line `L` on which `O` acts through `χ` and into which `ρ b` maps all tangent
vectors at the unit. -/
theorem IsLieChart.exists_isTangentLine_of_hasSignature {s : Spec B ⟶ S} {U : G.left.Opens}
    {z : n → Γ(G.left, U)} {m : O → Matrix n n B} (h : IsLieChart G ρ s U z m) {χ : O → B}
    {b b' : O} (hχ : HasSignature χ m b b') (hb' : χ b' = 0) :
    ∃ L, IsTangentLine ρ s χ b L := by
  obtain ⟨X, ξ, ⟨l, hl⟩, hX, hm⟩ := hasSignature_iff.mp hχ
  set ε := CommRingCat.ofHom (inlHom B B)
  set π := CommRingCat.ofHom (fstHom B B B : TrivSqZeroExt B B →+* B)
  have hπ : Function.Surjective π := fst_surjective
  have hπker : RingHom.ker π.hom ^ 2 = ⊥ := kerIdeal_sq B B
  have hU := h.preimage_one_eq_top ε
  -- `L c` is the tangent vector with coordinates `c X ε`.
  have h_exu (c : B) := existsUnique_mem_infinitesimalPoints_unitCoordinates_eq
    h.isEtaleCoordinates hπ hπker hU (fun i ↦ inr (X i * c)) fun i ↦ by simp [π, RingHom.mem_ker]
  choose L hL using fun c ↦ (h_exu c).exists
  have hL_add (c d : B) : L (c + d) = L c * L d := by
    refine (h_exu (c + d)).unique (hL (c + d)) ⟨mul_mem (hL c).1 (hL d).1, ?_⟩
    rw [h.unitCoordinates_mul ε π hπ hπker _ (hL c).1 _ (hL d).1, (hL c).2, (hL d).2]
    funext i
    simp [mul_add]
  refine ⟨MonoidHom.mk' (fun c ↦ ⟨L c.toAdd, (hL _).1⟩) fun c d ↦ Subtype.ext (hL_add _ _),
    fun c d hcd ↦ ?_, fun a c ↦ ?_, fun c d ↦ ?_, fun v hv ↦ ?_⟩ <;>
    simp only [MonoidHom.mk'_apply, toAdd_ofAdd] at *
  · -- the `l`-th coordinate is `X l c ε`, and `X l` is a unit
    have h_l := congrFun (congrArg (unitCoordinates z ∘ Subtype.val) hcd) l
    simp only [Function.comp_apply, (hL _).2] at h_l
    simpa [hl.mul_right_inj] using congrArg snd h_l
  · refine (h_exu (χ a * c)).unique ⟨infinitesimalPoints_le_comap _ (hL c).1, ?_⟩ (hL (χ a * c))
    rw [h.unitCoordinates_comp_asHom ε π hπ hπker _ (hL c).1 a, (hL c).2]
    funext i
    have hXi := congrFun (hX a) i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hXi
    ext
    · simp [Matrix.mulVec, dotProduct, ε, fst_sum]
    · simp only [Matrix.mulVec, dotProduct, ε, snd_sum]
      rw [snd_inr, ← mul_assoc, mul_comm (X i), ← hXi, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_assoc]
  · -- the substitution `ε ↦ c ε` multiplies the coordinates by `c`
    refine (h_exu (c * d)).unique ⟨comp_mem_infinitesimalPoints (k := 𝟙 _) (hL d).1
      (dualNumberScale s c) (by simp [π]), ?_⟩ (hL (c * d))
    rw [unitCoordinates_comp z hU (preimage_left_eq_top_of_mem_infinitesimalPoints hU (hL d).1)
      _ (dualNumberScale_left s c), (hL d).2]
    funext i
    simp [mul_left_comm c]
  · -- `ρ b` sends `v` to the tangent vector with coordinates `⟨ξ, w⟩ X ε`
    obtain ⟨w, hw⟩ := h.exists_unitCoordinates_comp_asHom_eq (fun i j ↦ by
      simpa [hb', Matrix.vecMulVec_apply] using congrFun (congrFun hm i) j) hv
    exact ⟨w, (h_exu w).unique ⟨infinitesimalPoints_le_comap _ hv, hw⟩ (hL w)⟩


end TauCeti.GroupScheme
