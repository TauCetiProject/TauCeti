/-
Copyright (c) 2026 Bora Basa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bora Basa
-/
module

public import TauCeti.Analysis.VonNeumannAlgebra.Modular.StandardOrbit
import TauCeti.Analysis.VonNeumannAlgebra.Modular.Separation
public import TauCeti.Analysis.InnerProductSpace.Projection.Complex.Basic
import TauCeti.Analysis.VonNeumannAlgebra.Basic
import TauCeti.Algebra.Group.Semiconj

/-!
# The bounded projection relation for a separating vector

Let `K` be the closed real orbit of `Ω` under the self-adjoint elements of `M`, and
`p` and `q` the projections onto `K` and `iK`. Write `R = p + q` and `D = p - q`.
For any complex star subalgebra `M`, the orbit identities are
`D (a Ω) = (2 - R) (a* Ω)` for `a ∈ M` and `D (b Ω) = R (b* Ω)` for `b` in its centralizer.

For a von Neumann algebra `M` and each `b` in its commutant, one `a ∈ M` lifts both
`D (b Ω)` and `D (b* Ω)` to `a Ω` and `a* Ω`, respectively.

If `Ω` separates `M` and `z` has nonzero real part, there is a unique `x ∈ M` satisfying
`D b D = z (2 - R) x R + conj(z) R x (2 - R)`. This is the relation used to recover
`x` by integrating modular orbits. In the polar decomposition `D = JT = TJ`, the left
side becomes `T J b J T`. Cyclicity of `Ω` for `M` is unnecessary here.

The inner product is linear in its second variable, so for `0 < z.re` the real
moment theorem `VonNeumannAlgebra.exists_isSelfAdjoint_eq_re_inner` is applied with
`2 * conj z`.

## References

* M. A. Rieffel and A. van Daele, *A bounded operator approach to Tomita–Takesaki theory*,
  Pacific J. Math. 69 (1977), 187–221, Corollary 4.4 and Lemma 4.5.
-/

open ComplexConjugate ClosedSubmodule StarMemClass

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local notation "Op" => H →L[ℂ] H

public section

namespace StarSubalgebra

variable {M : StarSubalgebra ℂ (H →L[ℂ] H)} {Ω : H}

local notation "KΩ" => M.selfAdjointOrbitClosure Ω

private theorem mem_symplComp_of_mem_centralizer {b : Op}
    (hb : b ∈ centralizer ℂ (M : Set Op)) (sb : IsSelfAdjoint b) :
    b Ω ∈ (M.selfAdjointOrbitClosure Ω).symplComp :=
  M.selfAdjointOrbitClosure_centralizer_le_symplComp Ω
    (mem_selfAdjointOrbitClosure hb sb)

private theorem starProjection_mulI_apply_centralizer {b : Op}
    (hb : b ∈ centralizer ℂ (M : Set Op)) (sb : IsSelfAdjoint b) :
    (KΩ).mulI.toSubmodule.starProjection (b Ω) = 0 :=
  (Submodule.starProjection_apply_eq_zero_iff _).mpr
    (((KΩ).mulI.mem_orthogonal_toSubmodule_iff _).mpr (mem_symplComp_of_mem_centralizer hb sb))

/-- On the orbit of any vector under `M`, the projection difference sends `a Ω`
to the image of `a* Ω` under twice the identity minus the projection sum. -/
theorem projectionSub_apply_of_mem {a : Op} (ha : a ∈ M) :
    (KΩ).projectionSub (a Ω) = (2 - (KΩ).projectionSum) (star a Ω) := by
  refine apply_eq_apply_star_of_eq_on_selfAdjoint_orbit ?_ ha
  intro c hc sc
  have h : (KΩ).toSubmodule.starProjection (c Ω) = c Ω :=
    Submodule.starProjection_eq_self_iff.mpr (mem_selfAdjointOrbitClosure hc sc)
  rw [projectionSub_apply, sub_apply, projectionSum_apply, h, ContinuousLinearMap.ofNat_apply,
    two_smul, add_sub_add_left_eq_sub]

/-- On the centralizer orbit of any vector, the projection difference sends `b Ω`
to the image of `b* Ω` under the projection sum. -/
theorem projectionSub_apply_of_mem_centralizer {b : Op}
    (hb : b ∈ centralizer ℂ (M : Set Op)) :
    (KΩ).projectionSub (b Ω) = (KΩ).projectionSum (star b Ω) := by
  refine apply_eq_apply_star_of_eq_on_selfAdjoint_orbit ?_ hb
  intro c hc sc
  rw [projectionSub_apply, projectionSum_apply, starProjection_mulI_apply_centralizer hc sc,
    add_zero, sub_zero]

end StarSubalgebra

end

namespace VonNeumannAlgebra

open StarSubalgebra

-- By definition M.commutant.toStarSubalgebra is the centralizer of M.toStarSubalgebra.
-- The lemma mem_carrier transports membership for both M and its commutant.
variable {M : VonNeumannAlgebra H} {Ω : H}

local notation "KΩ" => M.selfAdjointOrbitClosure Ω

private theorem starProjection_eq_of_moments
    {b a : Op} (ha : a ∈ M) (sa : IsSelfAdjoint a)
    (eval : ∀ y : Op, y ∈ M → IsSelfAdjoint y →
      (inner ℂ (y Ω) (b Ω)).re = (inner ℂ (y Ω) (a Ω)).re) :
    (M.selfAdjointOrbitClosure Ω).toSubmodule.starProjection (b Ω) = a Ω := by
  refine Submodule.eq_starProjection_of_mem_orthogonal
    (mem_selfAdjointOrbitClosure (M := M.toStarSubalgebra) (mem_carrier.mpr ha) sa) ?_
  rw [ClosedSubmodule.mem_orthogonal_toSubmodule_iff,
    mem_orthogonal_selfAdjointOrbitClosure_iff]
  intro y hy sy
  rw [inner_sub_right, inner_real_eq_re_inner, inner_real_eq_re_inner]
  exact sub_eq_zero.mpr (eval y (mem_carrier.mp hy) sy)

/-- For any vector, a commutant element and its adjoint lift through the projection
difference to a single algebra element and its adjoint (Rieffel–van Daele, Corollary 4.4). -/
public theorem exists_projectionSub_apply_eq_of_mem_commutant (M : VonNeumannAlgebra H) (Ω : H)
    (b : Op) (hb : b ∈ M.commutant) :
    ∃ a : Op, a ∈ M ∧ (M.selfAdjointOrbitClosure Ω).projectionSub (b Ω) = a Ω ∧
      (M.selfAdjointOrbitClosure Ω).projectionSub (star b Ω) = star a Ω := by
  have one (y : Op) (hy : y ∈ M.commutant) (sy : IsSelfAdjoint y) :
      ∃ x : Op, x ∈ M ∧ IsSelfAdjoint x ∧
        (M.selfAdjointOrbitClosure Ω).projectionSub (y Ω) = x Ω := by
    obtain ⟨x, hx, sx, _, eval⟩ := exists_isSelfAdjoint_eq_re_inner M Ω y hy 1 (by simp)
    simp only [one_mul] at eval
    refine ⟨x, hx, sx, ?_⟩
    rw [projectionSub_apply, starProjection_mulI_apply_centralizer
      (M := M.toStarSubalgebra) (mem_carrier.mpr hy) sy, sub_zero]
    exact starProjection_eq_of_moments hx sx eval
  obtain ⟨a, ha, sa, ea⟩ := one _ (realPart_mem hb) (realPart b).property
  obtain ⟨c, hc, sc, ec⟩ := one _ (imaginaryPart_mem hb) (imaginaryPart b).property
  rw [← realPart_add_I_smul_imaginaryPart b]
  refine ⟨a + star Complex.I • c, add_mem ha (M.smul_mem hc _), ?_, ?_⟩ <;>
    simp only [star_add, star_smul, star_star, (realPart b).property.star_eq,
      (imaginaryPart b).property.star_eq, sa.star_eq, sc.star_eq, add_apply, smul_apply,
      map_add, map_smulₛₗ, starRingEnd_apply, ea, ec]

/-- For self-adjoint `b ∈ M′` and `0 < z.re`, there exists a self-adjoint `x ∈ M` with
`⟪y Ω, b (t Ω)⟫ = conj z * ⟪y Ω, t (x Ω)⟫ + z * ⟪y (x Ω), t Ω⟫` for all `y, t ∈ M`.
The vector `Ω` need not be separating. -/
private theorem separating_form
    {b : Op} (hb : b ∈ M.commutant) (sb : IsSelfAdjoint b)
    (z : ℂ) (hz : 0 < z.re) :
    ∃ x : Op, x ∈ M ∧ IsSelfAdjoint x ∧
      ∀ y : Op, y ∈ M → ∀ t : Op, t ∈ M →
      inner ℂ (y Ω) (b (t Ω)) = star z * inner ℂ (y Ω) (t (x Ω)) +
        z * inner ℂ (y (x Ω)) (t Ω) := by
  have hμ : 0 < (2 * star z).re := by
    rw [two_mul, Complex.add_re, Complex.star_def, Complex.conj_re]
    exact add_pos hz hz
  obtain ⟨x, hx, sx, _, eval⟩ := exists_isSelfAdjoint_eq_re_inner M Ω b hb _ hμ
  have basic (a : Op) (ha : a ∈ M) (sa : IsSelfAdjoint a) :
      inner ℂ (a Ω) (b Ω) =
        star z * inner ℂ (a Ω) (x Ω) + z * inner ℂ (x Ω) (a Ω) := by
    rw [← inner_conj_symm (𝕜 := ℂ) (x Ω) (a Ω)]
    have him := mem_symplComp_selfAdjointOrbitClosure_iff.mp
      (mem_symplComp_of_mem_centralizer (M := M.toStarSubalgebra) (Ω := Ω)
        (mem_carrier.mpr hb) sb) a (mem_carrier.mpr ha) sa
    calc
      _ = ((inner ℂ (a Ω) (b Ω)).re : ℂ) :=
        (Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr him)).symm
      _ = ((2 * (star z * inner ℂ (a Ω) (x Ω)).re : ℝ) : ℂ) := by
        rw [eval a ha sa, mul_assoc, two_mul, Complex.add_re, two_mul]
      _ = _ := by rw [← Complex.add_conj, map_mul, starRingEnd_apply (star z), star_star]
  have extended (a : Op) (ha : a ∈ M) :
      inner ℂ (a Ω) (b Ω) =
        star z * inner ℂ (a Ω) (x Ω) + z * inner ℂ (x Ω) (star a Ω) := by
    have extend := apply_eq_apply_star_of_eq_on_selfAdjoint_orbit (M := M) (Ω := Ω)
      (D := innerSLFlip ℂ (b Ω - star z • x Ω)) (A := z • innerSL ℂ (x Ω)) (a := a)
    simp only [innerSLFlip_apply_apply, inner_sub_right, inner_smul_right, smul_apply,
      innerSL_apply_apply, smul_eq_mul, sub_eq_iff_eq_add'] at extend
    exact extend basic ha
  refine ⟨x, hx, sx, fun y hy t ht => ?_⟩
  have comm : Commute t b := mem_commutant_iff.mp hb t ht
  have e := extended (star t * y) (mul_mem (star_mem ht) hy)
  simpa only [star_mul, star_star, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right,
    comm.apply_apply] using e

/-- On a lifted commutant vector the two projection sums appear on either side of `x`. -/
private theorem lifted_product {x a b : Op} (hx : x ∈ M) (sx : IsSelfAdjoint x)
    (ha : a ∈ M) (hb : b ∈ M.commutant) (ea : (KΩ).projectionSub (star b Ω) = star a Ω) :
    (KΩ).projectionSub (a (x Ω)) = (2 - (KΩ).projectionSum) (x ((KΩ).projectionSum (b Ω))) := by
  rw [← mul_apply_eq_comp, projectionSub_apply_of_mem (M := M.toStarSubalgebra)
    (mem_carrier.mpr (mul_mem ha hx)), star_mul, sx.star_eq, mul_apply_eq_comp, ← ea]
  rw [projectionSub_apply_of_mem_centralizer (M := M.toStarSubalgebra)
    (mem_carrier.mpr (star_mem hb)), star_star]

private theorem IsSeparating.projection_relation_of_isSelfAdjoint (hs : M.IsSeparating Ω)
    {b : Op} (hb : b ∈ M.commutant) (sb : IsSelfAdjoint b) (z : ℂ) (hz : 0 < z.re) :
    ∃ x : Op, x ∈ M ∧ ∀ v : H, (KΩ).projectionSub (b ((KΩ).projectionSub v)) =
      z • (2 - (KΩ).projectionSum) (x ((KΩ).projectionSum v)) +
        star z • (KΩ).projectionSum (x ((2 - (KΩ).projectionSum) v)) := by
  obtain ⟨x, hx, sx, form⟩ := separating_form hb sb z hz
  let R := (KΩ).projectionSum
  let D := (KΩ).projectionSub
  have hD (v w : H) : inner ℂ (D v) w = inner ℂ (D w) v := by
    rw [← inner_conj_symm (𝕜 := ℂ) (D v) w, (KΩ).inner_projectionSub_comm w v, inner_conj_symm]
  have hR := (KΩ).projectionSum_nonneg.isSelfAdjoint
  have hS : IsSelfAdjoint (2 - R) := (IsSelfAdjoint.ofNat 2).sub hR
  have dense : DenseRange (fun y : M.commutant => y.val Ω) :=
    ((M.isSeparating_iff_isCyclic_commutant Ω).mp hs).dense
  refine ⟨x, hx, fun v => dense.induction_on v (isClosed_eq (by fun_prop) (by fun_prop)) ?_⟩
  intro i
  refine dense.eq_of_inner_right ℂ fun j => ?_
  obtain ⟨y, hy, ey, ey'⟩ := M.exists_projectionSub_apply_eq_of_mem_commutant Ω i.val i.property
  obtain ⟨t, ht, et, et'⟩ := M.exists_projectionSub_apply_eq_of_mem_commutant Ω j.val j.property
  -- Transfer the two lifted vectors across the pairing before applying the product identity.
  have e := form y hy t ht
  rw [← ey, ← et, hD _ (t (x Ω)), (KΩ).inner_projectionSub_comm (y (x Ω))] at e
  rw [lifted_product hx sx ht j.property et', lifted_product hx sx hy i.property ey'] at e
  rw [hS.isSymmetric.apply_clm, sx.isSymmetric.apply_clm, hR.isSymmetric.apply_clm] at e
  rw [(KΩ).inner_projectionSub_comm, sb.isSymmetric.apply_clm, e]
  rw [inner_add_right, inner_smul_right, inner_smul_right, add_comm]

private theorem IsSeparating.projection_relation_of_re_pos (hs : M.IsSeparating Ω)
    {b : Op} (hb : b ∈ M.commutant) (z : ℂ) (hz : 0 < z.re) :
    ∃ x : Op, x ∈ M ∧ ∀ v : H, (KΩ).projectionSub (b ((KΩ).projectionSub v)) =
      z • (2 - (KΩ).projectionSum) (x ((KΩ).projectionSum v)) +
        star z • (KΩ).projectionSum (x ((2 - (KΩ).projectionSum) v)) := by
  obtain ⟨x, hx, ex⟩ := hs.projection_relation_of_isSelfAdjoint
    (realPart_mem hb) (realPart b).property z hz
  obtain ⟨y, hy, ey⟩ := hs.projection_relation_of_isSelfAdjoint
    (imaginaryPart_mem hb) (imaginaryPart b).property z hz
  rw [← realPart_add_I_smul_imaginaryPart b]
  refine ⟨x + star Complex.I • y, add_mem hx (M.smul_mem hy _), fun v => ?_⟩
  rw [add_apply, smul_apply, map_add, map_smulₛₗ, starRingEnd_apply, ex, ey]
  simp only [add_apply, smul_apply, map_add, map_smul, smul_add]
  rw [smul_comm (star Complex.I) z, smul_comm (star Complex.I) (star z), add_add_add_comm]

/-- For a separating vector and a parameter off the imaginary axis, every commutant
element determines a unique solution in the algebra to the bounded projection relation.
For `0 < z.re` this gives Rieffel–van Daele, Lemma 4.5. -/
public theorem IsSeparating.existsUnique_projection_relation (hs : M.IsSeparating Ω) :
    let K := M.selfAdjointOrbitClosure Ω
    let R := K.projectionSum
    let D := K.projectionSub
    ∀ b : Op, b ∈ M.commutant → ∀ z : ℂ, z.re ≠ 0 →
      ∃! x : Op, x ∈ M ∧ ∀ v : H,
        D (b (D v)) = z • (2 - R) (x (R v)) + star z • R (x ((2 - R) v)) := by
  intro L R D b hb z hz
  have ex : ∃ x : Op, x ∈ M ∧ ∀ v : H,
      D (b (D v)) = z • (2 - R) (x (R v)) + star z • R (x ((2 - R) v)) := by
    rcases hz.lt_or_gt with hn | hp
    · obtain ⟨x, hx, e⟩ := hs.projection_relation_of_re_pos hb (-z) (by simpa using hn)
      refine ⟨-x, neg_mem hx, fun v => ?_⟩
      simpa only [star_neg, neg_smul, neg_apply, map_neg, smul_neg] using e v
    · exact hs.projection_relation_of_re_pos hb z hp
  obtain ⟨x, hx, e⟩ := ex
  refine ⟨x, ⟨hx, e⟩, ?_⟩
  rintro y ⟨hy, f⟩
  apply hs.eq_of_apply_eq hy hx
  have hr : R Ω = Ω := L.projectionSum_eq_self_of_mem_symplComp (by simp [L]) (by simp [L])
  have hS : (2 - R) Ω = Ω := by
    rw [sub_apply, ContinuousLinearMap.ofNat_apply, two_smul, hr, add_sub_cancel_right]
  have eq := (f Ω).symm.trans (e Ω)
  rw [hr, hS] at eq
  apply L.injective_smul_two_sub_projectionSum_add_star_smul hz
  simpa only [add_apply, smul_apply] using eq

end VonNeumannAlgebra
