/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.ValuationRing
public import TauCeti.Algebra.Module.Submodule.Saturation
public import TauCeti.NumberTheory.ThetaLift.FrobeniusCycle.Forms
public import TauCeti.NumberTheory.ThetaLift.FrobeniusCycle.HalfwayLattice
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import TauCeti.LinearAlgebra.Matrix.Divisibility
import TauCeti.LinearAlgebra.Matrix.HermiteNormalForm.Valuation
import TauCeti.LinearAlgebra.Matrix.SmithNormalForm.ResidueBounds
import TauCeti.LinearAlgebra.Matrix.Submatrix.Basic

/-!
# Splitting the restriction from origins to Frobenius-cycle edges

Restrict a family of forms at the origins to the edges by translating at each edge and scaling
its coefficients by powers of the cycle's square root of `p`. For finite origin and edge sets
over a local prevaluation ring with regular `w`, if every parahoric coset occurs at each origin,
the saturation of this image splits off. The determinant of the square factor is bounded by the
summed dimensions of deep forms over the residue field, without requiring the valuation to be
discrete.

This is the factorization of `New.FrobeniusCycle.exists_originFunctions_factorization_det_dvd`
in [grh-lean, `New/UpperBound/ElementaryDivisors/Edges.lean`][source].

[source]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/ElementaryDivisors/Edges.lean
-/

public section

open IsLocalRing Matrix Module TauCeti.GeneralLinear
open scoped Pointwise

namespace TauCeti.FrobeniusCycle

variable {W R X E : Type*} [CommRing W] [IsLocalRing W] [CommRing R] {N k : ℕ}
  (T : FrobeniusCycle W R N) (n r : ℕ)
  (src : E → X) (g : E → GL (Fin k) W)

/-- The restriction matrix from an origin to each of its edges: apply the edge's change of
basis and weight the coefficient at `β` by `w ^ depth(β)`. -/
noncomputable def edgeRestriction [DecidableEq X] :
    Matrix (E × Exponent N k n) (X × Exponent N k n) R :=
  of fun (e, β) (x, α) ↦
    if x = src e then (T.depthScaling k n r * T.letterRep n (g e)) β α else 0

/-- The entry at an edge and origin is zero unless that origin is the edge's source. -/
@[simp] theorem edgeRestriction_apply [DecidableEq X] (e : E) (x : X) (α β : Exponent N k n) :
    T.edgeRestriction n r src g (e, β) (x, α) =
      if x = src e then T.w ^ T.depth r β.val * T.letterRep n (g e) β α else 0 := by
  simp only [edgeRestriction, of_apply, T.depthScaling_eq_diagonal, diagonal_mul]

/-- At each edge the restricted vector is obtained by translating the source vector and then
multiplying each coordinate by its depth weight. -/
@[simp] theorem edgeRestriction_mulVec_apply [Fintype X] [DecidableEq X]
    (v : X × Exponent N k n → R) (e : E) (β : Exponent N k n) :
    (T.edgeRestriction n r src g *ᵥ v) (e, β) =
      T.w ^ T.depth r β.val * (T.letterRep n (g e) *ᵥ fun α ↦ v (src e, α)) β := by
  calc
    _ = ((T.depthScaling k n r * T.letterRep n (g e)) *ᵥ fun α ↦ v (src e, α)) β := by
      simp [mulVec, dotProduct, Fintype.sum_prod_type, edgeRestriction, ite_mul]
    _ = _ := by rw [← mulVec_mulVec, T.depthScaling_mulVec]

variable [Fintype X] [DecidableEq X]

/-- Origin functions on the edges are the saturation of the image of the restriction by powers
of `w`. -/
noncomputable def originFunctions : Submodule R (E × Exponent N k n → R) :=
  (T.edgeRestriction n r src g).mulVecLin.range.saturation (Submonoid.powers T.w)

/-- Origin functions are obtained by saturating the restriction image by powers of `w`. -/
theorem originFunctions_def :
    T.originFunctions n r src g =
      (T.edgeRestriction n r src g).mulVecLin.range.saturation (Submonoid.powers T.w) := (rfl)

/-- An edge vector is an origin function exactly when some power of `w` times it is an integral
edge restriction. -/
@[simp] theorem mem_originFunctions_iff {v : E × Exponent N k n → R} :
    v ∈ T.originFunctions n r src g ↔
      ∃ (j : ℕ) (u : X × Exponent N k n → R),
        T.edgeRestriction n r src g *ᵥ u = T.w ^ j • v := by
  simp [originFunctions_def, Submonoid.mem_powers_iff]

/-- If every right parahoric coset occurs at the origin of an edge `e`, then the slice at `e` of
an origin function lies in `allEdgesForms`.

Adapted from [lsernau/grh-lean](https://github.com/lsernau/grh-lean) at commit
`72fead102f663d5c7a407964a13dc0cf9d977207` (Apache 2.0, Copyright 2026 Anthropic, PBC),
`grh/src/New/UpperBound/ElementaryDivisors/Edges.lean`
(`New.FrobeniusCycle.apply_mem_allEdgesForms`). -/
theorem apply_mem_allEdgesForms_of_mem_originFunctions (e : E)
    (hcover : ∀ a : GL (Fin k) W, ∃ e', src e' = src e ∧
      a * (g e')⁻¹ ∈ parahoricSubgroup (twoBlockLabel r) (maximalIdeal W))
    {v : E × Exponent N k n → R} (hv : v ∈ T.originFunctions n r src g) :
    (fun β ↦ v (e, β)) ∈ T.allEdgesForms k n r := by
  obtain ⟨j, u, hu⟩ := (T.mem_originFunctions_iff n r src g).mp hv
  refine T.mem_allEdgesForms_iff.mpr
    ⟨j, T.letterRep n (g e) *ᵥ fun α ↦ u (src e, α), ?_, fun a β ↦ ?_⟩
  · funext β
    have h := congrFun hu (e, β)
    simpa only [edgeRestriction_mulVec_apply, Pi.smul_apply, smul_eq_mul, depthScaling_mulVec]
      using h.symm
  · obtain ⟨e', he', hpar⟩ := hcover (a * g e)
    obtain ⟨A, hA⟩ := T.exists_depthScaling_mul_letterRep_eq (n := n) hpar
    have htr : T.depthScaling k n r * T.letterRep n (a * g e) =
        A * (T.depthScaling k n r * T.letterRep n (g e')) := by
      rw [← Matrix.mul_assoc, ← hA, Matrix.mul_assoc, ← map_mul, inv_mul_cancel_right]
    rw [mulVec_mulVec _ (T.letterRep n a), ← map_mul, mulVec_mulVec, htr,
      ← mulVec_mulVec, ← mulVec_mulVec]
    refine Matrix.dvd_mulVec_apply (fun α ↦ ?_) A β
    have h := congrFun hu (e', α)
    rw [edgeRestriction_mulVec_apply, he', Pi.smul_apply, smul_eq_mul] at h
    rw [depthScaling_mulVec, h]
    exact dvd_mul_right _ _

omit [Fintype X] in
/-- Selecting one edge at each origin gives a left inverse up to a power of `w`: multiply by
complementary depth powers and undo the change of basis at the selected edge. -/
private theorem exists_mul_edgeRestriction_eq [Finite X] [Fintype E]
    (s : X → E) (hs : ∀ x, src (s x) = x) {B : ℕ} (hB : ∀ β : Exponent N k n, T.depth r β.val ≤ B) :
    ∃ C : Matrix (X × Exponent N k n) (E × Exponent N k n) R,
      C * T.edgeRestriction n r src g = T.w ^ B • 1 := by
  let : DecidableEq E := Classical.decEq E
  let : Fintype X := Fintype.ofFinite X
  let C : (E × Exponent N k n → R) →ₗ[R] (X × Exponent N k n → R) :=
    LinearMap.pi fun (x, β) ↦ LinearMap.proj β ∘ₗ (T.letterRep n (g (s x))⁻¹).mulVecLin ∘ₗ
      LinearMap.pi fun γ ↦ T.w ^ (B - T.depth r γ.val) • LinearMap.proj (s x, γ)
  refine ⟨C.toMatrix', Matrix.ext_iff_mulVec.mpr fun v ↦ ?_⟩
  rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, smul_mulVec, one_mulVec]
  funext ⟨x, β⟩
  have hscale : (LinearMap.pi fun γ ↦ T.w ^ (B - T.depth r γ.val) •
      (LinearMap.proj (R := R) (φ := fun _ ↦ R) (s x, γ)))
      (T.edgeRestriction n r src g *ᵥ v) =
      T.w ^ B • (T.letterRep n (g (s x)) *ᵥ fun α ↦ v (x, α)) := by
    funext γ
    simp only [LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.proj_apply,
      edgeRestriction_mulVec_apply, hs, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← pow_add,
      Nat.sub_add_cancel (hB γ)]
  simp only [C, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply, mulVecLin_apply,
    hscale, mulVec_smul, mulVec_mulVec, ← map_mul, inv_mul_cancel]
  rw [(T.letterRep (k := k) n).map_one, one_mulVec]
  -- Both sides evaluate the same pointwise scalar multiple at `(x, β)`.
  rfl

/-- If all restricted coordinates at edges from an origin lie in `w ^ j • 𝔪`, its reduction
is deep through level `j + 1`, provided those edges cover the right parahoric cosets
(i.e. the inverses of left coset representatives). -/
theorem residue_mem_deepForms_of_edgeRestriction [IsLocalRing R] {j : ℕ}
    (hw : IsLeftRegular T.w) (x : X)
    (hcover : ∀ a : GL (Fin k) W, ∃ e, src e = x ∧
      a * (g e)⁻¹ ∈ parahoricSubgroup (twoBlockLabel r) (maximalIdeal W))
    {v : X × Exponent N k n → R}
    (hv : ∀ e, src e = x → ∀ β,
      (T.edgeRestriction n r src g *ᵥ v) (e, β) ∈ T.w ^ j • maximalIdeal R) :
    (fun β ↦ residue R (v (x, β))) ∈ (T.map (residue R)).deepForms k n r (j + 1) := by
  have hzero (e : E) (he : src e = x) (β : Exponent N k n)
      (hd : T.depth r β.val ≤ j ∨ IsUnit T.w) :
      ((T.map (residue R)).letterRep n (g e) *ᵥ fun α ↦ residue R (v (x, α))) β = 0 := by
    have h := hv e he β
    rw [edgeRestriction_mulVec_apply, Submodule.mem_smul_pointwise_iff_exists] at h
    obtain ⟨z, hz, hz_eq⟩ := h
    set a := (T.letterRep n (g e) *ᵥ fun α ↦ v (src e, α)) β
    have ha : a ∈ maximalIdeal R := by
      rcases hd with hd | hu
      · have hpow : T.w ^ j = T.w ^ T.depth r β.val * T.w ^ (j - T.depth r β.val) := by
          rw [← pow_add, Nat.add_sub_of_le hd]
        have heq : T.w ^ (j - T.depth r β.val) * z = a := by
          refine (hw.pow (T.depth r β.val)) ?_
          simpa only [smul_eq_mul, hpow, mul_assoc] using hz_eq
        exact heq ▸ Ideal.mul_mem_left _ _ hz
      · have hm : T.w ^ T.depth r β.val * a ∈ maximalIdeal R :=
          hz_eq ▸ Ideal.mul_mem_left _ (T.w ^ j) hz
        exact ((maximalIdeal R).smul_mem_iff_of_isUnit (hu.pow _)).mp hm
    rw [T.map_letterRep, ← he]
    simpa only [a, RingHom.map_mulVec, Function.comp_def] using (residue_eq_zero_iff _).mpr ha
  -- If `w` is a unit, one translated residue vector already determines the original.
  by_cases hu : IsUnit T.w
  · obtain ⟨e, he, _⟩ := hcover 1
    have hz : (T.map (residue R)).letterRep n (g e) *ᵥ (fun β ↦ residue R (v (x, β))) = 0 :=
      funext fun β ↦ hzero e he β (.inr hu)
    rw [← mulVec_zero ((T.map (residue R)).letterRep n (g e))] at hz
    have hz' := Matrix.mulVec_injective_of_isUnit
      ((Group.isUnit (g e)).map ((T.map (residue R)).letterRep n)) hz
    exact hz' ▸ Submodule.zero_mem _
  · have hp : (T.p : R) ∈ maximalIdeal R := by
      rw [← T.w_sq, pow_two]
      exact Ideal.mul_mem_left _ _ ((mem_maximalIdeal _).mpr hu)
    have hz : ((T.map (residue R)).p : ResidueField R) = 0 := by
      simpa only [map_p, map_natCast] using ((residue_eq_zero_iff _).mpr hp)
    refine ((T.map (residue R)).mem_deepForms_iff_forall_coset_representatives
      (fun e : {e // src e = x} ↦ g e) (fun a ↦ ?_) hz).mpr ?_
    · obtain ⟨e, he, ha⟩ := hcover a
      exact ⟨⟨e, he⟩, ha⟩
    intro ⟨e, he⟩ β hβ
    rw [T.map_depth] at hβ
    exact hzero e he β (.inl (Nat.lt_succ_iff.mp hβ))

/-- The residue-space estimate applied to the square factor of an edge restriction. -/
private theorem det_dvd_pow_of_edgeRestriction_eq_mul [IsLocalRing R] [PreValuationRing R]
    [Fintype E] (Q : Matrix (E × Exponent N k n) (X × Exponent N k n) R)
    (D : Matrix (X × Exponent N k n) (X × Exponent N k n) R)
    (C : Matrix (X × Exponent N k n) (E × Exponent N k n) R)
    {B : ℕ} (hC : C * (Q * D) = T.w ^ B • 1) (hD : T.edgeRestriction n r src g = Q * D)
    (hw : IsLeftRegular T.w)
    (hcover : ∀ (x : X) (a : GL (Fin k) W), ∃ e, src e = x ∧
      a * (g e)⁻¹ ∈ parahoricSubgroup (twoBlockLabel r) (maximalIdeal W)) :
    D.det ∣ T.w ^ (Fintype.card X * ∑ j ∈ Finset.range B,
      finrank (ResidueField R) ((T.map (residue R)).deepForms k n r (j + 1))) := by
  let F (j : ℕ) := (T.map (residue R)).deepForms k n r (j + 1)
  let f (j : ℕ) : (X → F j) →ₗ[ResidueField R] (X × Exponent N k n → ResidueField R) :=
    LinearMap.pi fun (x, β) ↦ LinearMap.proj β ∘ₗ (F j).subtype ∘ₗ LinearMap.proj x
  have hinj (j : ℕ) : Function.Injective (f j) := by
    intro a b hab
    funext x
    exact Subtype.ext (funext fun β ↦ congrFun hab (x, β))
  have hdim (j : ℕ) : finrank (ResidueField R) (f j).range =
      Fintype.card X * finrank (ResidueField R) (F j) := by
    rw [← (LinearEquiv.ofInjective _ (hinj j)).finrank_eq, Module.finrank_pi_fintype]
    simp
  have h := D.det_dvd_pow_sum_finrank_of_residue_bounds Q C hC (fun j ↦ (f j).range)
    (fun j _ v hv ↦ by
      refine ⟨fun x ↦ ⟨_, T.residue_mem_deepForms_of_edgeRestriction n r src g hw x (hcover x)
        (fun e _ β ↦ hD.symm ▸ hv (e, β))⟩, ?_⟩
      -- The projection of a family of submodule elements is their underlying family of vectors.
      rfl)
  simpa only [hdim, Finset.mul_sum] using h

/-- A split inclusion through which the restriction factors fixes every origin function after
projection, provided `w` is regular. -/
theorem mulVec_mulVec_eq_self_of_mem_originFunctions [Fintype E]
    {Q : Matrix (E × Exponent N k n) (X × Exponent N k n) R}
    {L : Matrix (X × Exponent N k n) (E × Exponent N k n) R}
    {D : Matrix (X × Exponent N k n) (X × Exponent N k n) R}
    (hL : L * Q = 1) (hD : T.edgeRestriction n r src g = Q * D) (hw : IsLeftRegular T.w)
    {v : E × Exponent N k n → R} (hv : v ∈ T.originFunctions n r src g) :
    Q *ᵥ (L *ᵥ v) = v := by
  obtain ⟨j, u, hu⟩ := (T.mem_originFunctions_iff n r src g).mp hv
  have hproj : Q *ᵥ (L *ᵥ (T.edgeRestriction n r src g *ᵥ u)) =
      T.edgeRestriction n r src g *ᵥ u := by
    rw [hD, ← mulVec_mulVec, mulVec_mulVec (D *ᵥ u) L Q, hL, one_mulVec]
  rw [hu, mulVec_smul, mulVec_smul] at hproj
  funext b
  exact (hw.pow j) (congrFun hproj b)

/-- For finite origin and edge sets over a local prevaluation ring with regular `w`, if every
right parahoric coset is represented by a change of basis at each origin, the restriction factors
through a split inclusion `Q` whose image is exactly the origin functions. The square factor `D`
has determinant dividing `w` to the sum of the residue-space dimensions, counted once per origin.
Any common upper bound `B` for the depths suffices to truncate that sum. -/
theorem exists_originFunctions_factorization_det_dvd [IsLocalRing R] [PreValuationRing R]
    [Fintype E] (hw : IsLeftRegular T.w)
    (hcover : ∀ (x : X) (a : GL (Fin k) W), ∃ e, src e = x ∧
      a * (g e)⁻¹ ∈ parahoricSubgroup (twoBlockLabel r) (maximalIdeal W))
    {B : ℕ} (hB : ∀ β : Exponent N k n, T.depth r β.val ≤ B) :
    ∃ (Q : Matrix (E × Exponent N k n) (X × Exponent N k n) R)
      (L : Matrix (X × Exponent N k n) (E × Exponent N k n) R)
      (D : Matrix (X × Exponent N k n) (X × Exponent N k n) R),
      L * Q = 1 ∧ T.edgeRestriction n r src g = Q * D ∧
      Q.mulVecLin.range = T.originFunctions n r src g ∧
      D.det ∣ T.w ^ (Fintype.card X * ∑ j ∈ Finset.range B,
        finrank (ResidueField R) ((T.map (residue R)).deepForms k n r (j + 1))) := by
  let : DecidableEq E := Classical.decEq E
  choose s hs _ using fun x ↦ hcover x 1
  let i : X × Exponent N k n ↪ E × Exponent N k n :=
    ⟨Prod.map s id, (Function.LeftInverse.injective hs).prodMap Function.injective_id⟩
  obtain ⟨U, D, _, hDU, _⟩ :=
    (T.edgeRestriction n r src g).exists_eq_submatrix_mul_blockTriangular_of_preValuationRing i
      (fun _ ↦ ())
  let Q := U.val.submatrix id i
  let L := U⁻¹.val.submatrix i id
  have hD : T.edgeRestriction n r src g = Q * D := hDU
  have hL : L * Q = 1 := submatrix_mul_submatrix_eq_one i.injective (Units.inv_mul U)
  obtain ⟨C, hC⟩ := T.exists_mul_edgeRestriction_eq n r src g s hs hB
  rw [hD] at hC
  have hdet := T.det_dvd_pow_of_edgeRestriction_eq_mul n r src g Q D C hC hD hw hcover
  refine ⟨Q, L, D, hL, hD, ?_, hdet⟩
  apply le_antisymm
  · rintro _ ⟨u, rfl⟩
    obtain ⟨c, hc⟩ := hdet
    refine (T.mem_originFunctions_iff n r src g).mpr ⟨Fintype.card X * ∑ j ∈ Finset.range B,
      finrank (ResidueField R) ((T.map (residue R)).deepForms k n r (j + 1)),
      D.cramer (c • u), ?_⟩
    have hsolve : D *ᵥ D.cramer (c • u) = (D.det * c) • u := by
      rw [mulVec_cramer, smul_smul]
    rw [hD, ← mulVec_mulVec, hsolve, mulVec_smul, ← hc, mulVecLin_apply]
  · intro v hv
    exact ⟨L *ᵥ v, T.mulVec_mulVec_eq_self_of_mem_originFunctions n r src g hL hD hw hv⟩

end TauCeti.FrobeniusCycle
