/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.Homotopy
import TauCeti.Algebra.Module.LinearMap.Semilinear.Tower
import TauCeti.Algebra.Ring.NegOnePow

/-!
# Continuation cocycles and homotopies of scalar matrices

Let `(𝒜, d)` be a graded algebra over a commutative ring `R`, with a differential that kills `1`.
A twisting cocycle over `𝒜` may have scalar entries `algebraMap R A (c x y)`, for a matrix `c` over
`R`: a square-zero matrix that raises the degrees by one defines such a cocycle
(`TauCeti.TwistingCocycle.ofMatrix`). This file constructs the maps between twisting cocycles with
scalar entries, and the homotopies between these maps, from matrices over `R`. Let `cP` and `cQ` be
the matrices of entries of the two cocycles, on `P` and on `Q`. All matrices are read by rows, and
the degree of a generator is minus its index.

* **Chain maps.** A matrix `F` over `R` that preserves the degrees and satisfies `cP * F = F * cQ`
  is a continuation cocycle (`TauCeti.ContinuationCocycle.ofMatrix`). The identity matrix gives the
  Kronecker cocycle (`TauCeti.ContinuationCocycle.ofMatrix_eq_refl`) and the product of matrices
  gives the composite (`TauCeti.ContinuationCocycle.ofMatrix_comp_ofMatrix`).
* **Homotopies.** A matrix `T` over `R` that lowers the degrees by one and satisfies
  `G - F = cP * T + T * cQ` is a parametrized cocycle between continuation cocycles with the scalar
  entries of `F` and of `G` (`TauCeti.ParametrizedCocycle.ofMatrix`).

So a chain map or a chain homotopy between complexes of free `R`-modules with finite bases, given
by a matrix of counts, induces one between the twisted complexes with coefficients in every
differential graded module over `𝒜`. This is how the mod-two counts of continuation cylinders in
Floer theory act on Floer complexes with differential graded coefficients.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §1.4, Definitions 1.10 and 1.11.
-/

public section

namespace TauCeti

universe uR uA uP uQ uS

variable {R : Type uR} {A : Type uA} [CommRing R] [Ring A] [Algebra R A]
  {P : Type uP} {Q : Type uQ} {S : Type uS} {ind : P → ℤ} {indQ : Q → ℤ} {indS : S → ℤ}
  [Fintype P] [Fintype Q] [Fintype S]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A}
  {mP : TwistingCocycle 𝒜 d P ind} {mQ : TwistingCocycle 𝒜 d Q indQ}
  {mS : TwistingCocycle 𝒜 d S indS} {cP : Matrix P P R} {cQ : Matrix Q Q R} {cS : Matrix S S R}
  (hmP : ∀ x y, mP.m x y = algebraMap R A (cP x y))
  (hmQ : ∀ x y, mQ.m x y = algebraMap R A (cQ x y))
  (hmS : ∀ x y, mS.m x y = algebraMap R A (cS x y))

/-! ### Continuation cocycles of scalar matrices -/

namespace ContinuationCocycle

section Defs

variable (hd : d 1 = 0) (F : Matrix P Q R) (hF : ∀ x y, F x y ≠ 0 → -indQ y = -ind x)
  (hcF : cP * F = F * cQ)

/-- **The continuation cocycle of a scalar matrix.** Let `mP` and `mQ` be twisting cocycles with the
scalar entries of matrices `cP` and `cQ` over the ground ring, such as those of
`TauCeti.TwistingCocycle.ofMatrix`. A matrix `F` over the ground ring which preserves the degrees
and satisfies `cP * F = F * cQ`, that is, a chain map read by rows, is a continuation cocycle from
`mP` to `mQ`, with the entries `algebraMap R A (F x y)`, scalars of degree zero. Of the differential
only `d 1 = 0` is needed. -/
def ofMatrix : ContinuationCocycle mP mQ where
  ν x y := algebraMap R A (F x y)
  mem_graded x y := algebraMap_mem_of_mem_trivialGrading 𝒜 <| (mem_trivialGrading_iff R R).2 <|
    or_iff_not_imp_right.2 fun hxy ↦ by linarith [hF x y hxy]
  continuation x y := by
    -- The nonzero terms of the second sum all have the sign `-1`.
    have hterm (z : Q) := negOnePow_smul_algebraMap_mul_algebraMap (A := A) (r := F x z)
      (k := ind x - indQ z - 1)
      (fun hxz ↦ ⟨-1, by linarith [hF x z fun h0 ↦ hxz (by rw [h0, map_zero])]⟩) (cQ z y)
    simp_rw [hmP, hmQ, d.map_algebraMap_of_map_one_eq_zero hd, hterm, Finset.sum_neg_distrib,
      ← map_mul, ← map_sum, ← Matrix.mul_apply, hcF, add_neg_cancel]

/-- The entries of the continuation cocycle of a scalar matrix are its entries, as scalars. -/
@[simp]
theorem ofMatrix_ν (x : P) (y : Q) :
    (ofMatrix hmP hmQ hd F hF hcF).ν x y = algebraMap R A (F x y) :=
  (rfl)

end Defs

/-- The continuation cocycle of the identity matrix is the Kronecker cocycle. -/
theorem ofMatrix_eq_refl [DecidableEq P] (hd : d 1 = 0) {F : Matrix P P R} (h1 : F = 1)
    (hF : ∀ x y, F x y ≠ 0 → -ind y = -ind x) (hcF : cP * F = F * cP) :
    ofMatrix hmP hmP hd F hF hcF = refl hd mP := by
  ext x y
  rw [ofMatrix_ν, refl_ν, h1, Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp

/-- **The continuation cocycles of scalar matrices compose as the matrices**: the composite of the
cocycles of `F` and `G` is the cocycle of `F * G`. -/
theorem ofMatrix_comp_ofMatrix (h : IsDGAlgebra 𝒜 d) {F : Matrix P Q R} {G : Matrix Q S R}
    {K : Matrix P S R} (hFG : F * G = K) (hF : ∀ x y, F x y ≠ 0 → -indQ y = -ind x)
    (hcF : cP * F = F * cQ) (hG : ∀ x y, G x y ≠ 0 → -indS y = -indQ x) (hcG : cQ * G = G * cS)
    (hK : ∀ x y, K x y ≠ 0 → -indS y = -ind x) (hcK : cP * K = K * cS) :
    (ofMatrix hmP hmQ h.map_one_eq_zero F hF hcF).comp h
        (ofMatrix hmQ hmS h.map_one_eq_zero G hG hcG) =
      ofMatrix hmP hmS h.map_one_eq_zero K hK hcK := by
  ext x y
  simp_rw [comp_ν_apply, ofMatrix_ν, ← hFG, Matrix.mul_apply, map_sum, map_mul]

end ContinuationCocycle

/-! ### Parametrized cocycles of scalar matrices -/

namespace ParametrizedCocycle

variable (hd : d 1 = 0) {ν₀ ν₁ : ContinuationCocycle mP mQ} {F G : Matrix P Q R}
  (hν₀ : ∀ x y, ν₀.ν x y = algebraMap R A (F x y))
  (hν₁ : ∀ x y, ν₁.ν x y = algebraMap R A (G x y))
  (T : Matrix P Q R) (hT : ∀ x y, T x y ≠ 0 → -indQ y + 1 = -ind x)
  (hFG : G - F = cP * T + T * cQ)

/-- **The parametrized cocycle of a scalar matrix.** Let `mP` and `mQ` be twisting cocycles with the
scalar entries of matrices `cP` and `cQ` over the ground ring, and let `ν₀` and `ν₁` be
continuation cocycles with the scalar entries of `F` and `G`, such as those of
`TauCeti.ContinuationCocycle.ofMatrix`. A matrix `T` over the ground ring which lowers the degrees
by one and satisfies `G - F = cP * T + T * cQ`, that is, a chain homotopy read by rows, is a
parametrized cocycle between `ν₀` and `ν₁`, with the entries `algebraMap R A (T x y)`. -/
def ofMatrix : ParametrizedCocycle ν₀ ν₁ where
  h x y := algebraMap R A (T x y)
  mem_graded x y := algebraMap_mem_of_mem_trivialGrading 𝒜 <| (mem_trivialGrading_iff R R).2 <|
    or_iff_not_imp_right.2 fun hxy ↦ by linarith [hT x y hxy]
  parametrized x y := by
    -- The nonzero terms of both sums all have the sign `-1`: a nonzero entry of `mP` has degree
    -- both `ind z - ind x + 1` and zero, as a scalar.
    have hP (z : P) := negOnePow_smul_algebraMap_mul_algebraMap (A := A) (r := cP x z)
      (k := ind x - ind z) (fun hxz ↦ ⟨0, by
        have := DirectSum.degree_eq_of_mem_mem 𝒜 (hmP x z ▸ mP.mem_graded x z)
          (SetLike.algebraMap_mem_graded 𝒜 _) hxz
        linarith⟩) (T z y)
    have hQ (z : Q) := negOnePow_smul_algebraMap_mul_algebraMap (A := A) (r := T x z)
      (k := ind x - indQ z)
      (fun hxz ↦ ⟨-1, by linarith [hT x z fun h0 ↦ hxz (by rw [h0, map_zero])]⟩) (cQ z y)
    have hxy : G x y - F x y = (cP * T) x y + (T * cQ) x y := congrFun₂ hFG x y
    simp_rw [hmP, hmQ, hν₀, hν₁, d.map_algebraMap_of_map_one_eq_zero hd, hP, hQ,
      Finset.sum_neg_distrib, ← map_sum, ← Matrix.mul_apply]
    rw [← map_sub, hxy, map_add]
    abel

/-- The entries of the parametrized cocycle of a scalar matrix are its entries, as scalars. -/
@[simp]
theorem ofMatrix_h (x : P) (y : Q) :
    (ofMatrix hmP hmQ hd hν₀ hν₁ T hT hFG).h x y = algebraMap R A (T x y) :=
  (rfl)

end ParametrizedCocycle

end TauCeti
