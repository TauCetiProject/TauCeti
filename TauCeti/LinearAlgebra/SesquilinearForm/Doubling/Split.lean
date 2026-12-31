/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SesquilinearForm.Doubling.Basic
public import TauCeti.LinearAlgebra.SesquilinearForm.IsometryGroup.Split

/-!
# The split multiplier in the doubling embedding

Over the exchange algebra the two factors in the doubling embedding have a common
scalar section of the multiplier. Thus the equal-multiplier fibre product is the product
of the two isometry groups with a single copy of `Fˣ`. In these coordinates the embedding
acts by the isometry embedding on the first two factors and the identity on the last.

## References

* E. Eischen, M. Harris, J.-S. Li and C. Skinner, *p-adic L-functions for unitary groups*,
  §4.1.1.
-/

public section

namespace LinearMap

variable {F V N : Type*} [CommRing F] [AddCommGroup V] [Module (F × F) V]
  [AddCommGroup N] [Module (F × F) N] [DistribMulAction F N] [IsScalarTower F (F × F) N]
  (B : V →ₛₗ[((RingEquiv.prodComm : F × F ≃+* F × F) : F × F →+* F × F)] V →ₗ[F × F] N)

/-- The split equal-multiplier fibre product in isometry coordinates. -/
def splitDoubledSimilitudeDomainEquiv :
    B.doubledSimilitudeDomain F ≃* (B.isometryGroup × (-B).isometryGroup) × Fˣ where
  toFun p := (((B.splitSimilitudeEquiv p.val.1).1, ((-B).splitSimilitudeEquiv p.val.2).1),
    p.val.1.val.2)
  invFun q := ⟨(B.splitSimilitudeEquiv.symm (q.1.1, q.2),
    (-B).splitSimilitudeEquiv.symm (q.1.2, q.2)), by simp⟩
  left_inv p := by
    have h := B.similitudeMultiplier_eq_of_doubledSimilitudeDomain F p
    simp only [similitudeMultiplier_apply] at h
    refine Subtype.ext (Prod.ext ?_ ?_)
    · apply B.splitSimilitudeEquiv.injective
      simp [Prod.ext_iff]
    · apply (-B).splitSimilitudeEquiv.injective
      simp [Prod.ext_iff, h]
  right_inv q := by simp
  map_mul' p q := by simp only [Subgroup.coe_mul, Prod.fst_mul, Prod.snd_mul, map_mul,
    Prod.mk_mul_mk]

/-- The two isometries come from normalizing the blocks by their common multiplier. -/
@[simp]
theorem splitDoubledSimilitudeDomainEquiv_apply (p : B.doubledSimilitudeDomain F) :
    B.splitDoubledSimilitudeDomainEquiv p =
      (((B.splitSimilitudeEquiv p.val.1).1, ((-B).splitSimilitudeEquiv p.val.2).1),
        p.val.1.val.2) := (rfl)

/-- The inverse restores the same multiplier to both blocks. -/
@[simp]
theorem coe_splitDoubledSimilitudeDomainEquiv_symm_apply
    (q : (B.isometryGroup × (-B).isometryGroup) × Fˣ) :
    (B.splitDoubledSimilitudeDomainEquiv.symm q).val =
      (B.splitSimilitudeEquiv.symm (q.1.1, q.2),
        (-B).splitSimilitudeEquiv.symm (q.1.2, q.2)) := (rfl)

/-- Splitting the multiplier commutes with the block embedding. In split coordinates
the embedding is the product of the isometry embedding and the identity on the units. -/
theorem splitSimilitudeEquiv_doubledSimilitudeHom (p : B.doubledSimilitudeDomain F) :
    B.doubled.splitSimilitudeEquiv (B.doubledSimilitudeHom F p) =
      (B.doubledIsometryHom (B.splitDoubledSimilitudeDomainEquiv p).1,
        (B.splitDoubledSimilitudeDomainEquiv p).2) := by
  have h := B.similitudeMultiplier_eq_of_doubledSimilitudeDomain F p
  simp only [similitudeMultiplier_apply] at h
  refine Prod.ext (Subtype.ext (LinearEquiv.ext fun v ↦ ?_)) ?_
  · simp [doubledIsometryHom_apply, LinearEquiv.prodCongr_apply, h]
  · simp

end LinearMap
