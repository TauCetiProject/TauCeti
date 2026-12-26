/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralSpin.Scalar
public import TauCeti.LinearAlgebra.CliffordAlgebra.GSpin.LowRank

/-!
# Examples: `GSpin(q)` and `Spin(q)` in rank one

Checks on the group schemes `GSpin(q)` and `Spin(q)` of a form of low rank, and on the hypotheses
of the description of the kernel of the vector action.

* In rank `1` every point of `GSpin(q)` is a scalar, so `GSpin(q) = 𝔾_m`; the form may be zero.
* In rank `1` the points of `Spin(q)` are the scalars `c` with `c² = 1`, so `Spin(q) = μ₂`
  and not the trivial group.
* For `q = z²` over `𝔽₂`, a nondegenerate form of rank one, the odd element `ι(1)` lies in `GPin(q)`
  and acts trivially on the vectors, but is not a scalar. So the statement that the kernel of
  `ρ : GSpin(q) ⟶ O(q)` is `𝔾_m` does not extend to `GPin(q)` in odd rank when `2` is not
  invertible.
-/

public section

open CategoryTheory CliffordAlgebra WithConv
open QuadraticForm (baseChangeForm IsDiscrNondegenerate)
open scoped LaurentPolynomial

namespace TauCeti.GeneralSpin

universe u w

variable {R : Type u} [CommRing R] {n N : ℕ} {q : QuadraticForm R (Fin n → R)}
  (b : Module.Basis (Fin N) R (CliffordAlgebra q)) {A : Type w} [CommRing A] [Algebra R A]

/-- **`GSpin(q) = 𝔾_m` in rank one**, also for the zero form. -/
example (b : Module.Basis (Fin N) R (CliffordAlgebra (0 : QuadraticForm R (Fin 1 → R)))) :
    IsIso (scalar b) :=
  isIso_scalar_of_le_one b le_rfl

/-- **`Spin(q) = μ₂` in rank one**: the points of `Spin(q)` are the scalars `c` with `c² = 1`. -/
example {q : QuadraticForm R (Fin 1 → R)} (hq : IsDiscrNondegenerate q)
    (b : Module.Basis (Fin N) R (CliffordAlgebra q)) :
    Set.range (fun p : HopfAlgebra.points (R := R) (H := spinCoordinateHopfAlgebra hq b)
        (CommAlgCat.of R A) ↦
      (spinPointsMulEquiv hq b A p : (CliffordAlgebra (baseChangeForm q A))ˣ)) =
      Units.map (algebraMap A (CliffordAlgebra (baseChangeForm q A)) : A →* _) ''
        {c | c ^ 2 = 1} := by
  have : Module.IsPrincipal A (Fin 1 → A) :=
    ⟨fun _ ↦ 1, eq_comm.mp <| eq_top_iff.mpr fun v _ ↦ Submodule.mem_span_singleton.mpr
      ⟨v 0, funext fun i ↦ by rw [Pi.smul_apply, smul_eq_mul, mul_one, Subsingleton.elim i 0]⟩⟩
  rw [← Function.comp_def Subtype.val, Set.range_comp,
    (spinPointsMulEquiv hq b A).surjective.range_eq,
    Set.image_univ, Subtype.range_coe, normOneSpinGroup_eq_map_rootsOfUnity_of_isPrincipal]
  ext x
  simp [mem_rootsOfUnity]

/-- **An odd element of `GPin(z²)` over `𝔽₂` which acts trivially on the vectors and is not a
scalar.** The form `z²` is nondegenerate. -/
example {Q : QuadraticForm (ZMod 2) (ZMod 2)} (hQ : Q = QuadraticMap.sq) :
    IsDiscrNondegenerate Q ∧
      ∃ x : cliffordGroup Q,
        cliffordGroupToOrthogonal Q (ι_injective_of_projective Q)
            (algebraMap_injective_of_projective Q) x = 1 ∧
          ∀ c : ZMod 2, ((x : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) ≠ algebraMap _ _ c := by
  refine ⟨hQ ▸ QuadraticForm.isDiscrNondegenerate_sq, ?_⟩
  have hsq : ι Q 1 * ι Q 1 = 1 := by rw [ι_sq_scalar]; simp [hQ]
  let u : (CliffordAlgebra Q)ˣ := ⟨ι Q 1, ι Q 1, hsq, hsq⟩
  have hchar (v : ZMod 2) : -ι Q v = ι Q v := by rw [← map_neg, ZModModule.neg_eq_self]
  have hcomm (v : ZMod 2) : involute (u : CliffordAlgebra Q) * ι Q v = ι Q v * u := by
    have hv : ι Q v = v • ι Q 1 := by rw [← map_smul, smul_eq_mul, mul_one]
    rw [show (u : CliffordAlgebra Q) = ι Q 1 from rfl, involute_ι, hchar, hv,
      smul_mul_assoc, mul_smul_comm]
  have hodd : (u : CliffordAlgebra Q) ∈ evenOdd Q 1 := ι_mem_evenOdd_one Q 1
  have hrange (v : ZMod 2) : ι Q v = involute (u : CliffordAlgebra Q) * ι Q v * ↑u⁻¹ := by
    rw [hcomm, mul_assoc, Units.mul_inv, mul_one]
  -- `u` is its own inverse, so one computation gives both conditions on the vectors
  have hu : u ∈ cliffordGroup Q := mem_cliffordGroup_iff.mpr
    ⟨(mem_vectorNormalizer_iff Q u).mpr
      ⟨fun v ↦ ⟨v, hrange v⟩, fun v ↦ ⟨v, hrange v⟩⟩, isLocallyHomogeneous_of_mem_evenOdd_one hodd⟩
  refine ⟨⟨u, hu⟩, (cliffordGroupToOrthogonal_eq_one_iff_forall _ _).mpr hcomm, fun c hc ↦ ?_⟩
  -- an odd scalar is zero, and `ι(1)` is a unit
  have h0 : (u : CliffordAlgebra Q) = 0 := by
    refine Submodule.disjoint_def.mp (evenOdd_isCompl (Q := Q)).disjoint _ ?_ hodd
    rw [show (u : CliffordAlgebra Q) = algebraMap _ _ c from hc]
    exact SetLike.algebraMap_mem_graded _ _
  have : Nontrivial (CliffordAlgebra Q) := (algebraMap_injective_of_projective Q).nontrivial
  exact u.ne_zero h0

end TauCeti.GeneralSpin
