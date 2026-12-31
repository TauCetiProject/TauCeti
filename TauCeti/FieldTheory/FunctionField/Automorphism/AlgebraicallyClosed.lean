/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Genus
import Mathlib.Algebra.Algebra.Shrink
import Mathlib.Algebra.Field.Shrink
import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.Curve
import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.ProjectiveEmbedding.Stabilizer
import TauCeti.AlgebraicGeometry.GroupAction.HigherGenusCurve
import TauCeti.FieldTheory.FunctionField.Consequences.NormalGeneration
import TauCeti.FieldTheory.FunctionField.Differential.Dimension
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Equiv
import TauCeti.RingTheory.IntegralClosure.IntegrallyClosed

/-!
# Finiteness of automorphism groups over algebraically closed fields

Over an algebraically closed field `k`, a function field `F / k` of genus at least two has finitely
many `k`-automorphisms, in every characteristic
(`TauCeti.finite_algEquiv_of_two_le_genus_of_isAlgClosed`).
Unlike `TauCeti.finite_algEquiv_of_two_le_genus`, no hypothesis on the Weierstrass gaps is needed,
so this covers the non-classical curves of small positive characteristic, such as the Hermitian
curve `y³ + y = x⁴` over the algebraic closure of `𝔽₃`.

The proof is Rosenlicht's. Choose a function `z` whose pole divisor `D` lies in the tricanonical
class and whose section ring is generated in degree one, so that the sections of `D` embed the
two-chart model `X` of `F` into the projective space of `L(D)`. The reduced stabilizer `G` in `GLₙ`
of the equations of this model is a group scheme of finite type acting on `X`, whose rational points
induce exactly the automorphisms of `F` fixing the class of `D`
(`TauCeti.AlgebraicGeometry.twoChartModel.exists_grp_modObj_range_translation_inv_left_eq`); since
automorphisms preserve the canonical class, these are all of them. By Rosenlicht's theorem on group
actions, the identity component of `G` acts trivially on the curve `X` of genus at least two, so
the rational points of `G` act through finitely many automorphisms
(`TauCeti.AlgebraicGeometry.finite_range_translation`). Since distinct automorphisms of `F` act
differently on `X`, `F` has finitely many automorphisms.

## References

* M. Rosenlicht, *Automorphisms of function fields*, Trans. Amer. Math. Soc. 79 (1955), 1–11,
  §2, Theorem, p. 4.
-/

public section

open _root_.AlgebraicGeometry

namespace TauCeti

open AlgebraicGeometry twoChartModel Divisor

universe u v

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

/-- Over an algebraically closed field, in genus at least two, if every automorphism of `F` fixes
the linear equivalence class of a pole divisor `D = (z)_∞` of degree at least `2g + 1` whose section
ring is generated in degree one, then `F` has finitely many automorphisms: they act on the model
embedded by `D` through the rational points of a group scheme of finite type. -/
private theorem finite_algEquiv_of_forall_exists_poles_eq [IsAlgClosed k]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) (hg : 2 ≤ genus k F) {z : Fˣ}
    (hzt : Transcendental k (z : F))
    (hgen : ∀ n ≠ 0, riemannRochSpace (n • poles hF z) ≤ riemannRochSpace (poles hF z) ^ n)
    (hdeg : 2 * (genus k F : ℤ) + 1 ≤ Divisor.degree (poles hF z))
    (hσ : ∀ σ : F ≃ₐ[k] F, ∃ u : Fˣ, poles hF z = σ • poles hF z - principal hF u) :
    Finite (F ≃ₐ[k] F) := by
  obtain ⟨G, _, _, _, hrange⟩ :=
    exists_grp_modObj_range_translation_inv_left_eq hF hgen hex hzt hdeg
  have := smoothOfRelativeDimension_one_of_perfectField (hF := hF) (hx := z.ne_zero) hzt
  have hgX : 2 ≤ genus k (twoChartModel hF z.ne_zero).functionField := by
    rwa [← genus_eq_of_ringEquiv (RingEquiv.refl k) (functionFieldEquiv hzt).toRingEquiv
      (functionFieldEquiv hzt).commutes]
  -- By Rosenlicht's theorem the group acts through finitely many automorphisms, and these include
  -- the automorphisms induced by `Aut(F / k)`.
  have hfin : (Set.range fun σ : F ≃ₐ[k] F ↦
      homOfAlgHom hF hF z.ne_zero z.ne_zero hzt hzt σ.toAlgHom).Finite := by
    refine ((finite_range_translation (G := G) hgX).image fun e ↦ e.inv.left).subset ?_
    rintro _ ⟨σ, rfl⟩
    obtain ⟨u, hu⟩ := hσ σ
    obtain ⟨g, hg⟩ := hrange.symm.subset ⟨σ, u, hu, rfl⟩
    exact ⟨_, ⟨g, rfl⟩, hg⟩
  rw [← Set.image_univ] at hfin
  exact Set.finite_univ_iff.mp <| hfin.of_finite_image
    ((homOfAlgHom_injective hF hF z.ne_zero z.ne_zero).comp
      AlgEquiv.coe_toAlgHom_injective).injOn

/-- The finiteness theorem when `k` and `F` share a universe, so that the two-chart model of `F` is
a scheme over `k`. -/
private theorem finite_algEquiv_of_two_le_genus_of_isAlgClosed_of_univ [IsAlgClosed k]
    (hF : IsFunctionField k F) (hg : 2 ≤ genus k F) : Finite (F ≃ₐ[k] F) := by
  have hex : IsIntegrallyClosedIn k F := isIntegrallyClosedIn_of_isAlgClosed
  -- Embed the curve by a normally generated divisor `D = (z)_∞` of the tricanonical class, which
  -- every automorphism fixes.
  obtain ⟨ω, hmem, hω⟩ := (Submodule.ne_bot_iff _).mp (weilDifferentialSpace_ne_bot hF)
  have : Infinite (Place k F) := Place.infinite hF
  have hrat : (genus k F : ℕ∞) ≤ {P : Place k F | P.degree = 1}.encard := by
    have huniv : {P : Place k F | P.degree = 1} = Set.univ :=
      Set.eq_univ_of_forall fun P ↦ P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF
    rw [huniv, Set.encard_univ, ENat.card_eq_top_of_infinite]
    exact le_top
  obtain ⟨z, s, hzs, hgen⟩ := (isRiemannRochDivisor_weilDifferentialDivisor hF hex hmem
    hω).exists_poles_eq_three_nsmul_add_principal_and_le_pow hF hrat hg
  have hdeg : 2 * (genus k F : ℤ) + 1 ≤ Divisor.degree (poles hF z) := by
    rw [hzs, map_add, degree_principal, map_nsmul, degree_weilDifferentialDivisor, nsmul_eq_mul]
    omega
  -- `z` has poles, so it is not a constant.
  have hzt : Transcendental k (z : F) := by
    intro hz
    have h0 : poles hF z = 0 := by
      ext P
      rw [coeff_poles, P.ord_eq_zero_of_isAlgebraic hz]
      simp
    rw [h0, map_zero] at hdeg
    omega
  exact finite_algEquiv_of_forall_exists_poles_eq hF hex hg hzt (fun n _ ↦ hgen n) hdeg
    fun σ ↦ ⟨_, eq_smul_sub_principal_pluricanonicalTwistUnit hF hex hmem hω hzs σ⟩

/-- **Rosenlicht's finiteness theorem over an algebraically closed field.** A function field of
genus at least two over an algebraically closed field `k` has finitely many `k`-automorphisms, in
every characteristic. The genus hypothesis cannot be dropped: `Aut(k(x) / k) ≅ PGL₂(k)` is
infinite, and so is the group of translations of an elliptic function field. -/
theorem finite_algEquiv_of_two_le_genus_of_isAlgClosed {k : Type u} {F : Type v} [Field k]
    [Field F] [Algebra k F] [IsAlgClosed k] (hF : IsFunctionField k F) (hg : 2 ≤ genus k F) :
    Finite (F ≃ₐ[k] F) := by
  -- replace `F` by its copy `Shrink F` in the universe of `k`, through `e : Shrink F ≃ₐ[k] F`
  have : Small.{u} F := hF.small
  let e := Shrink.algEquiv k F
  have := finite_algEquiv_of_two_le_genus_of_isAlgClosed_of_univ (hF.of_algEquiv e.symm)
    (by rwa [← genus_eq_of_ringEquiv (RingEquiv.refl k) e.toRingEquiv e.commutes])
  exact Finite.of_equiv _ e.autCongr.toEquiv

end TauCeti
