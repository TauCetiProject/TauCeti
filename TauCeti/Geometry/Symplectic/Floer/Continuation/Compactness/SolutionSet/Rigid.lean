/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Action
public import TauCeti.Geometry.Symplectic.Floer.Continuation
public import TauCeti.Geometry.Symplectic.Floer.Continuation.AlmostComplex
public import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Realization
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Basic
import TauCeti.Algebra.Order.Floor.Ring
import TauCeti.Data.Set.Infinite
import TauCeti.Geometry.Symplectic.Floer.Continuation.SemiFredholm
import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.Chain
import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.Ends
import TauCeti.Geometry.Symplectic.Floer.LocalUniqueness
import TauCeti.Geometry.Symplectic.Floer.Sobolev.InjectivityEstimate

/-!
# Finiteness of rigid continuation cylinders

Let `(V, ω)` be a finite-dimensional symplectic vector space. The continuation map between the Floer
complexes of two Hamiltonians `H₋` and `H₊` counts the solutions `u` of the Floer equation, for data
that interpolate between those of `H₋` and `H₊`, that run from an orbit `x₋` of `H₋` to an orbit
`x₊` of `H₊` and are rigid. This file proves that the count is finite
(`TauCeti.SymplecticForm.finite_setOf_mem_floerCylinderSet_and_tendsto`), for the solutions with
values in a compact set `B` and energy at most `E`. The standing assumptions are that `J` is
compatible with `ω` on `B`, that the suspended Hamiltonian vector fields of `H₋` and `H₊`
(`TauCeti.SymplecticForm.timeDependentHamiltonianSuspension`) are globally Lipschitz, which
restricts the growth of `H₋` and `H₊`, and that the one-periodic orbits of `H₋` and `H₊` in `B` are
nondegenerate. Finiteness then holds under two further hypotheses.

* **Regularity.** The linearized operator `D_u : W^{1,2}(ℝ × S¹, V) → L²(ℝ × S¹, V)` of every such
  solution is injective. An operator of index zero that is onto is injective.
* **No breaking.** No Floer cylinder breaks off at an end. This holds when no orbit has its action
  in the gap that the energy allows
  (`TauCeti.SymplecticForm.finite_setOf_mem_floerCylinderSet_and_tendsto_of_forall_notMem`), and,
  for regular data, when the two orbits have the same Conley–Zehnder index
  (`TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.Rigid.Index`).

The case of the continuation homotopies of Hamiltonians and of almost complex structures is
`TauCeti.SymplecticForm.finite_setOf_mem_floerCylinderSet_continuationHomotopy_and_tendsto`.

In an infinite set of solutions a sequence of distinct ones converges in `C¹` on compact sets, by
`TauCeti.SymplecticForm.exists_subseq_tendstoLocallyUniformly_floerCylinderSet`. Without breaking
the limit `v` is a solution with the same ends, the convergence is uniform on the whole cylinder,
and the differences are square integrable
(`TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.Ends`). For compatible
almost complex structures `D_v` has closed range, so injectivity is an estimate
`‖ξ‖²_{W^{1,2}} ≤ C ‖D_v ξ‖²_{L²}`
(`TauCeti.SymplecticForm.`
`exists_forall_setIntegral_le_mul_setIntegral_floerLinearization_of_mem_floerCylinderSet`), and a
solution with this estimate is the only one in a uniform neighbourhood with square integrable
difference (`TauCeti.SymplecticForm.exists_pos_forall_eq_of_mem_floerCylinderSet`). So the sequence
is eventually constant, a contradiction.

The ingredients about one cylinder `v` are stated separately, since they also serve for families of
data: the difference `ξ = u - v` to a nearby solution satisfies `‖D_v ξ‖ ≤ A ‖ξ‖ (‖∂t ξ‖ + ‖ξ‖)`
(`TauCeti.SymplecticForm.`
`exists_pos_forall_norm_floerLinearization_sub_le_of_mem_floerCylinderSet`), and the coefficients of
`D_v` are bounded and satisfy the semi-Fredholm estimate (`TauCeti.SymplecticForm.`
`memLp_and_exists_hasSemiFredholmEstimate_floerJetCoeff_of_mem_floerCylinderSet`).

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on the finiteness of the moduli spaces of index zero and on the
  continuation maps.
* M. Audin, M. Damian, *Morse theory and Floer homology*, Universitext, Springer (2014), Chapter 11,
  on the invariance of Floer homology.
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology ENNReal NNReal Manifold

namespace TauCeti.SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {J : ℝ × ℝ → V → AlmostComplexStructure V}
  {Ks Kt : ℝ × ℝ → V → ℝ} {Jm Jp : ℝ → V → AlmostComplexStructure V} {Hm Hp : ℝ → V → ℝ} {R : ℝ}
  {B : Set V} {E : ℝ} {u v : ℝ × ℝ → V}

/-- **Cylindrical data factor through a compact set.** Floer data of period one in `t` that are
cylindrical near the ends take at every point of the plane the values they take at some point of a
fixed compact rectangle `[-|R|, |R|] × [0, 1]`. This makes estimates with constants for a compact
set of parameters uniform over the cylinder. -/
private theorem exists_isCompact_forall_mem_and_comp_eq_of_isCylindricalNearEnds {u₀ : ℝ × ℝ → V}
    (hcyl : IsCylindricalNearEnds J Ks Kt Jm Jp Hm Hp R u₀)
    (hKsper : ∀ s t, Ks (s, t + 1) = Ks (s, t)) (hKtper : ∀ s t, Kt (s, t + 1) = Kt (s, t))
    (hJper : ∀ s t, J (s, t + 1) = J (s, t)) :
    ∃ (Q : Set (ℝ × ℝ)) (φ : ℝ × ℝ → ℝ × ℝ), IsCompact Q ∧ (∀ z, φ z ∈ Q) ∧
      (fun z ↦ J (φ z)) = J ∧ (fun z ↦ Ks (φ z)) = Ks ∧ (fun z ↦ Kt (φ z)) = Kt := by
  refine ⟨Icc (-|R|) |R| ×ˢ Icc 0 1,
    fun z ↦ (projIcc (-|R|) |R| (neg_le_self (abs_nonneg R)) z.1, Int.fract z.2),
    isCompact_Icc.prod isCompact_Icc,
    fun _ ↦ ⟨Subtype.coe_prop _, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
    funext fun z ↦ .trans ?_ (hcyl.eq_projIcc z.1 z.2).1.symm,
    funext fun z ↦ .trans ?_ (hcyl.eq_projIcc z.1 z.2).2.1.symm,
    funext fun z ↦ .trans ?_ (hcyl.eq_projIcc z.1 z.2).2.2.symm⟩
  · exact Function.Periodic.apply_fract (f := fun t ↦ J (_, t)) (hJper _) z.2
  · exact Function.Periodic.apply_fract (f := fun t ↦ Ks (_, t)) (hKsper _) z.2
  · exact Function.Periodic.apply_fract (f := fun t ↦ Kt (_, t)) (hKtper _) z.2

/-- **The `t`-part of the perturbed derivative is bounded.** Let the Floer data be smooth, of period
one in `t` and cylindrical near the ends, with `J` tamed by `ω` on the compact set `B`. There is one
bound for `∂t u - X_{Kt}(u)` on the whole cylinder, for all Floer cylinders `u` with values in `B`
and energy at most `E`. -/
private theorem exists_forall_norm_fderiv_sub_hamiltonianVectorField_le_of_mem_floerCylinderSet
    {u₀ : ℝ × ℝ → V}
    (hcyl : IsCylindricalNearEnds J Ks Kt Jm Jp Hm Hp R u₀)
    (hKs : ContDiff ℝ (⊤ : ℕ∞) (uncurry Ks)) (hKt : ContDiff ℝ (⊤ : ℕ∞) (uncurry Kt))
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hKsper : ∀ s t, Ks (s, t + 1) = Ks (s, t)) (hKtper : ∀ s t, Kt (s, t + 1) = Kt (s, t))
    (hJper : ∀ s t, J (s, t + 1) = J (s, t))
    (hB : IsCompact B) (hJt : ∀ z, ∀ x ∈ B, ω.Tames (J z x)) (E : ℝ) :
    ∃ M, ∀ u ∈ ω.floerCylinderSet J Ks Kt B E, ∀ z,
      ‖fderiv ℝ u z stdComplexLineImag - ω.hamiltonianVectorField (Kt z) (u z)‖ ≤ M := by
  obtain ⟨M, hM⟩ := exists_forall_norm_fderiv_le_of_mem_floerCylinderSet hcyl (hKs.of_le (by simp))
    (hKt.of_le (by simp)) (hJ.of_le (by simp)) hKsper hKtper hB hJt E
  obtain ⟨Q, φ, hQ, hφ, -, -, hKtφ⟩ :=
    exists_isCompact_forall_mem_and_comp_eq_of_isCylindricalNearEnds hcyl hKsper hKtper hJper
  obtain ⟨M', hM'⟩ := (hQ.prod hB).exists_bound_of_continuousOn (f := fun q : (ℝ × ℝ) × V ↦
    ω.hamiltonianVectorField (Kt q.1) q.2)
    (ω.contDiff_hamiltonianVectorField_uncurry (n := 0)
      (hKt.of_le (by simp))).continuous.continuousOn
  refine ⟨M * ‖stdComplexLineImag‖ + M', fun u hu z ↦ (norm_sub_le _ _).trans (add_le_add
    ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hM u hu z) (norm_nonneg _))) ?_)⟩
  rw [← congrFun hKtφ z]
  exact hM' (φ z, u z) ⟨hφ z, mem_of_mem_floerCylinderSet hu z⟩

/-- **The difference to a cylinder solves its linearized equation up to a quadratic error.** Let the
Floer data be smooth, of period one in `t` and cylindrical near the ends, with `J` tamed by `ω` on
the compact set `B`, and let `v` be a Floer cylinder with values in `B` and finite energy. There are
`δ > 0` and `A > 0` such that, if a map `u` with `‖u(z) - v(z)‖ ≤ δ` solves the Floer equation at
the point `z`, then `‖D_v ξ‖ ≤ A ‖ξ‖ (‖∂t ξ‖ + ‖ξ‖)` at `z`, for `ξ = u - v`. -/
theorem exists_pos_forall_norm_floerLinearization_sub_le_of_mem_floerCylinderSet {u₀ : ℝ × ℝ → V}
    (hcyl : IsCylindricalNearEnds J Ks Kt Jm Jp Hm Hp R u₀)
    (hKs : ContDiff ℝ (⊤ : ℕ∞) (uncurry Ks)) (hKt : ContDiff ℝ (⊤ : ℕ∞) (uncurry Kt))
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hKsper : ∀ s t, Ks (s, t + 1) = Ks (s, t)) (hKtper : ∀ s t, Kt (s, t + 1) = Kt (s, t))
    (hJper : ∀ s t, J (s, t + 1) = J (s, t))
    (hB : IsCompact B) (hJt : ∀ z, ∀ x ∈ B, ω.Tames (J z x))
    (hv : v ∈ ω.floerCylinderSet J Ks Kt B E) :
    ∃ δ > 0, ∃ A > 0, ∀ u z, DifferentiableAt ℝ u z → ‖(u - v) z‖ ≤ δ →
      ω.floerOperator (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u z = 0 →
      ‖ω.floerLinearization (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt v
          (u - v) z‖ ≤
        A * ‖(u - v) z‖ * (‖fderiv ℝ (u - v) z stdComplexLineImag‖ + ‖(u - v) z‖) := by
  obtain ⟨M, hM⟩ := exists_forall_norm_fderiv_sub_hamiltonianVectorField_le_of_mem_floerCylinderSet
    hcyl hKs hKt hJ hKsper hKtper hJper hB hJt E
  obtain ⟨Q, φ, hQ, hφ, hJφ, hKsφ, hKtφ⟩ :=
    exists_isCompact_forall_mem_and_comp_eq_of_isCylindricalNearEnds hcyl hKsper hKtper hJper
  obtain ⟨δ, hδ, A, hA, h⟩ :=
    ω.exists_pos_forall_norm_floerLinearization_le_of_floerOperator_eq_zero (hQ.prod hB)
      (J := fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) (Ks := Ks) (Kt := Kt)
      (fun q _ ↦ (hJ.of_le (by simp)).contDiffAt) (fun q _ ↦ (hKs.of_le (by simp)).contDiffAt)
      (fun q _ ↦ (hKt.of_le (by simp)).contDiffAt) M
  refine ⟨δ, hδ, A, hA, fun u z hu hξ huF ↦ ?_⟩
  have hvd := (contDiff_of_mem_floerCylinderSet (n := 1) hv).differentiable one_ne_zero z
  have hJφ' : (fun z y ↦ (J (φ z) y).toLinearMap.toContinuousLinearMap) =
      fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap :=
    congrArg (fun J' : ℝ × ℝ → V → AlmostComplexStructure V ↦
      fun z y ↦ (J' z y).toLinearMap.toContinuousLinearMap) hJφ
  have key := h φ v (u - v) z hvd (hu.sub hvd) ⟨hφ z, mem_of_mem_floerCylinderSet hv z⟩
  rw [hJφ', hKsφ, hKtφ, congrFun hKtφ z, add_sub_cancel] at key
  exact key (hM v hv z) hξ ((ω.floerOperator_eq_zero_iff J Ks Kt v z).2
    (isComplexLinearMap_of_mem_floerCylinderSet hv z)) huF

/-- **Regular cylinders are uniformly isolated.** Let the Floer data be smooth, of period one in `t`
and cylindrical near the ends, with `J` tamed by `ω` on the compact set `B`, and let `v` be a Floer
cylinder with values in `B` and finite energy whose linearized operator `D_v` satisfies the
injectivity estimate. There is `ε > 0` such that every Floer cylinder `u` in the same set with
`‖u - v‖ ≤ ε` everywhere and `u - v` square integrable on `ℝ × [0, 1]` equals `v`. -/
theorem exists_pos_forall_eq_of_mem_floerCylinderSet
    {u₀ : ℝ × ℝ → V} (hcyl : IsCylindricalNearEnds J Ks Kt Jm Jp Hm Hp R u₀)
    (hKs : ContDiff ℝ (⊤ : ℕ∞) (uncurry Ks)) (hKt : ContDiff ℝ (⊤ : ℕ∞) (uncurry Kt))
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hKsper : ∀ s t, Ks (s, t + 1) = Ks (s, t)) (hKtper : ∀ s t, Kt (s, t + 1) = Kt (s, t))
    (hJper : ∀ s t, J (s, t + 1) = J (s, t))
    (hB : IsCompact B) (hJt : ∀ z, ∀ x ∈ B, ω.Tames (J z x))
    (hv : v ∈ ω.floerCylinderSet J Ks Kt B E)
    (hreg : ∃ C, ∀ ⦃η : ℝ × ℝ → V⦄, ContDiff ℝ 2 η → (∀ s t, η (s, t + 1) = η (s, t)) →
      ∀ ⦃a b : ℝ⦄, a ≤ b → (∀ s t, s ∉ Ioo a b → η (s, t) = 0) →
        ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, (‖fderiv ℝ η z stdComplexLineReal‖ ^ 2 +
            ‖fderiv ℝ η z stdComplexLineImag‖ ^ 2 + ‖η z‖ ^ 2) ≤
          C * ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, ‖ω.floerLinearization
            (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt v η z‖ ^ 2) :
    ∃ ε > 0, ∀ u ∈ ω.floerCylinderSet J Ks Kt B E, (∀ z, ‖u z - v z‖ ≤ ε) →
      IntegrableOn (fun z ↦ ‖u z - v z‖ ^ 2) (univ ×ˢ Icc 0 1) → u = v := by
  obtain ⟨C, hC⟩ := hreg
  obtain ⟨M, hM⟩ := exists_forall_norm_fderiv_sub_hamiltonianVectorField_le_of_mem_floerCylinderSet
    hcyl hKs hKt hJ hKsper hKtper hJper hB hJt E
  obtain ⟨Q, φ, hQ, hφQ, hJQ, hKsφ, hKtφ⟩ :=
    exists_isCompact_forall_mem_and_comp_eq_of_isCylindricalNearEnds hcyl hKsper hKtper hJper
  obtain ⟨ε, hε, h⟩ := ω.exists_pos_forall_eq_zero_of_floerOperator_add_eq_zero
    (hQ.prod hB)
    (J := fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) (Ks := Ks) (Kt := Kt)
    (fun q _ ↦ (hJ.of_le (by simp)).contDiffAt) (fun q _ ↦ (hKs.of_le (by simp)).contDiffAt)
    (fun q _ ↦ (hKt.of_le (by simp)).contDiffAt) C M
  refine ⟨ε, hε, fun u hu huv hL2 ↦ ?_⟩
  have hJφ : (fun z y ↦ (J (φ z) y).toLinearMap.toContinuousLinearMap) =
      fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap :=
    congrArg (fun J' : ℝ × ℝ → V → AlmostComplexStructure V ↦
      fun z y ↦ (J' z y).toLinearMap.toContinuousLinearMap) hJQ
  have key := h φ v ((contDiff_of_mem_floerCylinderSet (n := 1) hv).differentiable one_ne_zero)
    (fun z ↦ ⟨hφQ z, mem_of_mem_floerCylinderSet hv z⟩)
    (fun z ↦ by rw [congrFun hKtφ z]; exact hM v hv z)
    (by rw [hJφ, hKsφ, hKtφ]
        exact fun z ↦ (ω.floerOperator_eq_zero_iff J Ks Kt v z).2
          (isComplexLinearMap_of_mem_floerCylinderSet hv z))
    (by rw [hJφ, hKsφ, hKtφ]; exact hC) (u - v)
    ((contDiff_of_mem_floerCylinderSet hu).sub (contDiff_of_mem_floerCylinderSet hv))
    (fun s t ↦ by
      simp only [Pi.sub_apply, periodic_of_mem_floerCylinderSet hu,
        periodic_of_mem_floerCylinderSet hv])
    hL2 huv
    (by rw [hJφ, hKsφ, hKtφ, add_sub_cancel]
        exact fun z ↦ (ω.floerOperator_eq_zero_iff J Ks Kt u z).2
          (isComplexLinearMap_of_mem_floerCylinderSet hu z))
  exact sub_eq_zero.1 key

section Finite

variable {u₀ : ℝ × ℝ → V} (hcyl : IsCylindricalNearEnds J Ks Kt Jm Jp Hm Hp R u₀)
  (hKs : ContDiff ℝ (⊤ : ℕ∞) (uncurry Ks)) (hKt : ContDiff ℝ (⊤ : ℕ∞) (uncurry Kt))
  (hJ : ContDiff ℝ (⊤ : ℕ∞)
    fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
  (hKsper : ∀ s t, Ks (s, t + 1) = Ks (s, t)) (hKtper : ∀ s t, Kt (s, t + 1) = Kt (s, t))
  (hJper : ∀ s t, J (s, t + 1) = J (s, t))
  (hB : IsCompact B) (hJc : ∀ z, ∀ x ∈ B, ω.Compatible (J z x)) {Lm Lp : ℝ≥0}
  (hLm : LipschitzWith Lm (ω.timeDependentHamiltonianSuspension Hm))
  (hLp : LipschitzWith Lp (ω.timeDependentHamiltonianSuspension Hp))
  (hndm : ∀ y : ℝ → V, Periodic y 1 →
    (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hm t) (y t)) t) → (∀ t, y t ∈ B) →
    IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hm hLm 0 1) (y 0))
  (hndp : ∀ y : ℝ → V, Periodic y 1 →
    (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hp t) (y t)) t) → (∀ t, y t ∈ B) →
    IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hp hLp 0 1) (y 0))
  {xm xp : ℝ → V}
  (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (Hm t) (xm t)) t)
  (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (Hp t) (xp t)) t)
include hcyl hKs hKt hJ hKsper hKtper hJper hB hJc hLm hLp hndm hndp hxm hxp

omit hJper hndm hndp in
/-- **The coefficients of the linearized operator of a cylinder.** Let the Floer data be smooth, of
period one in `t` and cylindrical near the ends, with `J` compatible with `ω` on the compact set
`B`. Let the suspended vector fields of `H₋` and `H₊` be globally Lipschitz, and let `x₋` and `x₊`
be nondegenerate one-periodic orbits of `H₋` and `H₊`. Let `v` be a Floer cylinder with values in
`B` and finite energy whose loops converge to `x₋` at `-∞` and to `x₊` at `+∞`. Then the coefficient
field of `D_v` on jets is essentially bounded, and it satisfies the semi-Fredholm estimate. -/
theorem memLp_and_exists_hasSemiFredholmEstimate_floerJetCoeff_of_mem_floerCylinderSet
    (hndxm : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hm hLm 0 1) (xm 0))
    (hndxp : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hp hLp 0 1) (xp 0))
    (hv : v ∈ ω.floerCylinderSet J Ks Kt B E)
    (hvm : TendstoUniformly (fun s t ↦ v (s, t)) xm atBot)
    (hvp : TendstoUniformly (fun s t ↦ v (s, t)) xp atTop) :
    MemLp (ω.floerJetCoeff (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt v) ∞
        StripSobolev.stripMeasure ∧
      ∃ C T : ℝ, CylinderSobolev.HasSemiFredholmEstimate
        (ω.floerJetCoeff (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt v) C T := by
  have hJt (z : ℝ × ℝ) (x : V) (hx : x ∈ B) : ω.Tames (J z x) := (hJc z x hx).tames
  have hcv := isCylindricalNearEnds_of_contDiff hcyl (hJ.of_le (by simp)) (hKs.of_le (by simp))
    (hKt.of_le (by simp)) v
  have hv₁ := contDiff_of_mem_floerCylinderSet (n := 1) hv
  have hxmB := mem_of_tendsto_of_mem_floerCylinderSet hB.isClosed hv hvm.tendsto_at
  have hxpB := mem_of_tendsto_of_mem_floerCylinderSet hB.isClosed hv hvp.tendsto_at
  obtain ⟨hJm, hHm⟩ := hcyl.contDiff_endData_neg (hJ.of_le (by simp) : ContDiff ℝ 1 _)
    (hKt.of_le (by simp) : ContDiff ℝ 2 _)
  obtain ⟨hJp, hHp⟩ := hcyl.contDiff_endData_pos (hJ.of_le (by simp) : ContDiff ℝ 1 _)
    (hKt.of_le (by simp) : ContDiff ℝ 2 _)
  have hδm := tendstoUniformlyOn_sliceDefect_atBot_of_mem_floerCylinderSet hcyl hKs hKt hJ hKsper
    hKtper hB hJt hv hxm hvm
  have hδp := tendstoUniformlyOn_sliceDefect_atTop_of_mem_floerCylinderSet hcyl hKs hKt hJ hKsper
    hKtper hB hJt hv hxp hvp
  exact ⟨ω.memLp_floerJetCoeff_of_cylindrical hcv hv₁ hHm hJm hvm.tendstoUniformlyOn hδm hHp hJp
      hvp.tendstoUniformlyOn hδp,
    ω.exists_hasSemiFredholmEstimate_floerJetCoeff_of_cylindrical hcv hv₁
      (fun z ↦ hJc z _ (mem_of_mem_floerCylinderSet hv z)) hLm hHm hxm hndxm hJm
      (fun t ↦ hcyl.compatible_almostComplex_neg hJc t _ (hxmB t))
      hvm.tendstoUniformlyOn hδm hLp hHp hxp hndxp hJp
      (fun t ↦ hcyl.compatible_almostComplex_pos hJc t _ (hxpB t))
      hvp.tendstoUniformlyOn hδp⟩

omit hJper hndm hndp in
/-- **An injective linearized operator satisfies the injectivity estimate.** Let the Floer data be
smooth, of period one in `t` and cylindrical near the ends, with `J` compatible with `ω` on the
compact set `B`. Let the suspended vector fields of `H₋` and `H₊` be globally Lipschitz, and let
`x₋` and `x₊` be nondegenerate one-periodic orbits of `H₋` and `H₊`. Let `v` be a Floer cylinder
with values in `B` and finite energy whose loops converge to `x₋` at `-∞` and to `x₊` at `+∞`. If
`D_v : W^{1,2}(ℝ × S¹, V) → L²(ℝ × S¹, V)` is injective, then `‖ξ‖²_{W^{1,2}} ≤ C ‖D_v ξ‖²_{L²}` for
the `C²` maps `ξ` of period one in `t` that vanish outside a strip. -/
theorem exists_forall_setIntegral_le_mul_setIntegral_floerLinearization_of_mem_floerCylinderSet
    (hndxm : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hm hLm 0 1) (xm 0))
    (hndxp : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hp hLp 0 1) (xp 0))
    (hv : v ∈ ω.floerCylinderSet J Ks Kt B E)
    (hvm : TendstoUniformly (fun s t ↦ v (s, t)) xm atBot)
    (hvp : TendstoUniformly (fun s t ↦ v (s, t)) xp atTop)
    (hinj : Injective (ω.floerSobolevOperator 2
      (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt v)) :
    ∃ C, ∀ ⦃ξ : ℝ × ℝ → V⦄, ContDiff ℝ 2 ξ → (∀ s t, ξ (s, t + 1) = ξ (s, t)) →
      ∀ ⦃a b : ℝ⦄, a ≤ b → (∀ s t, s ∉ Ioo a b → ξ (s, t) = 0) →
        ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, (‖fderiv ℝ ξ z stdComplexLineReal‖ ^ 2 +
            ‖fderiv ℝ ξ z stdComplexLineImag‖ ^ 2 + ‖ξ z‖ ^ 2) ≤
          C * ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, ‖ω.floerLinearization
            (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt v ξ z‖ ^ 2 := by
  obtain ⟨hM, C, T, hest⟩ :=
    memLp_and_exists_hasSemiFredholmEstimate_floerJetCoeff_of_mem_floerCylinderSet hcyl hKs hKt hJ
      hKsper hKtper hB hJc hLm hLp hxm hxp hndxm hndxp hv hvm hvp
  exact ω.exists_forall_setIntegral_le_mul_setIntegral_floerLinearization_of_injective hM hinj
    (by rw [floerSobolevOperator_def]
        exact CylinderSobolev.isClosed_range_jetOperator_comp_subtypeL hM hest)

/-- **Finiteness of rigid continuation cylinders.** Let the Floer data be smooth, of period one in
`t` and cylindrical near the ends, with `J` compatible with `ω` on the compact set `B`. Let the
suspended vector fields of `H₋` and `H₊` be globally Lipschitz, and let the one-periodic orbits of
`H₋` and `H₊` in `B` be nondegenerate. Let `x₋` and `x₊` be one-periodic orbits of `H₋` and `H₊`.
Consider the Floer cylinders from `x₋` to `x₊` with values in `B` and energy at most `E`, and
suppose

* that the linearized operator `D_u : W^{1,2}(ℝ × S¹, V) → L²(ℝ × S¹, V)` of each of them is
  injective, as for regular solutions of index zero;
* that no Floer cylinder breaks off: a cylinder in `B` of energy at most `E` from `y₋` to `y₊` has
  `A(y₋) = A(x₋)` and `A(y₊) = A(x₊)`, if `A(x₋) ≤ A(y₋) ≤ A(x₋) + E` and
  `A(x₊) - E ≤ A(y₊) ≤ A(x₊)`, where `E` stands for `max E 0`, and if finite chains of connecting
  trajectories in `B` along which the action increases run from `x₋` to `y₋` for `(H₋, J₋)` and from
  `y₊` to `x₊` for `(H₊, J₊)`.

Then there are only finitely many of them. -/
theorem finite_setOf_mem_floerCylinderSet_and_tendsto
    (hinj : ∀ u ∈ ω.floerCylinderSet J Ks Kt B E, Tendsto (fun s ↦ u (s, 0)) atBot (𝓝 (xm 0)) →
      Tendsto (fun s ↦ u (s, 0)) atTop (𝓝 (xp 0)) → Injective (ω.floerSobolevOperator 2
        (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u))
    (hbreak : ∀ v ∈ ω.floerCylinderSet J Ks Kt B E, ∀ ym yp : ℝ → V, Periodic ym 1 →
      (∀ t, HasDerivAt ym (ω.hamiltonianVectorField (Hm t) (ym t)) t) → Periodic yp 1 →
      (∀ t, HasDerivAt yp (ω.hamiltonianVectorField (Hp t) (yp t)) t) →
      TendstoUniformly (fun s t ↦ v (s, t)) ym atBot →
      TendstoUniformly (fun s t ↦ v (s, t)) yp atTop →
      ω.hamiltonianAction Hm ym ∈
        Icc (ω.hamiltonianAction Hm xm) (ω.hamiltonianAction Hm xm + max E 0) →
      ω.hamiltonianAction Hp yp ∈
        Icc (ω.hamiltonianAction Hp xp - max E 0) (ω.hamiltonianAction Hp xp) →
      Relation.ReflTransGen (ω.IsActionIncreasingConnection Hm Jm B) xm ym →
      Relation.ReflTransGen (ω.IsActionIncreasingConnection Hp Jp B) yp xp →
      ω.hamiltonianAction Hm xm = ω.hamiltonianAction Hm ym ∧
        ω.hamiltonianAction Hp xp = ω.hamiltonianAction Hp yp) :
    {u ∈ ω.floerCylinderSet J Ks Kt B E | Tendsto (fun s ↦ u (s, 0)) atBot (𝓝 (xm 0)) ∧
      Tendsto (fun s ↦ u (s, 0)) atTop (𝓝 (xp 0))}.Finite := by
  have hJt (z : ℝ × ℝ) (x : V) (hx : x ∈ B) : ω.Tames (J z x) := (hJc z x hx).tames
  rw [← image_id {u ∈ ω.floerCylinderSet J Ks Kt B E | _}]
  refine finite_image_of_forall_exists_strictMono_eventually_eq fun f hf ↦ ?_
  -- A subsequence of any sequence of such cylinders converges.
  obtain ⟨φ, hφ, v, hv, hlim, hdlim⟩ := exists_subseq_tendstoLocallyUniformly_floerCylinderSet hKs
    hKt hJ hKsper hKtper hB hJt fun n ↦ (hf n).1
  have hw (n : ℕ) := (hf (φ n)).1
  have hwm (n : ℕ) := tendstoUniformly_atBot_of_mem_floerCylinderSet hcyl hKs hKt hJ hKsper hKtper
    hJper hB hJt hLm (hw n) hxm (hf (φ n)).2.1
  have hwp (n : ℕ) := tendstoUniformly_atTop_of_mem_floerCylinderSet hcyl hKs hKt hJ hKsper hKtper
    hJper hB hJt hLp (hw n) hxp (hf (φ n)).2.2
  -- The limit runs between orbits of the same actions, so it has the same ends as the sequence.
  obtain ⟨ym, hymper, hym, hymB, hvm⟩ :=
    exists_periodic_tendstoUniformly_atBot_of_mem_floerCylinderSet hcyl hKs hKt hJ hKsper hKtper
      hJper hB hJt hLm hndm hv
  obtain ⟨yp, hypper, hyp, hypB, hvp⟩ :=
    exists_periodic_tendstoUniformly_atTop_of_mem_floerCylinderSet hcyl hKs hKt hJ hKsper hKtper
      hJper hB hJt hLp hndp hv
  -- The lemmas on limits are for families of data; here the family is constant.
  have hcyl' := fun _ : Unit ↦ hcyl
  have hKs' := fun _ : Unit ↦ hKs
  have hKt' := fun _ : Unit ↦ hKt
  have hJ' := fun _ : Unit ↦ hJ
  have hKsper' := fun _ : Unit ↦ hKsper
  have hKtper' := fun _ : Unit ↦ hKtper
  have hJper' := fun _ : Unit ↦ hJper
  have hJt' := fun _ : Unit ↦ hJt
  obtain ⟨hAm, hAp⟩ := hbreak v hv ym yp hymper hym hypper hyp hvm hvp
    (hamiltonianAction_mem_Icc_of_tendstoLocallyUniformly_atBot (c := fun _ ↦ ()) (c₀ := ()) hcyl'
      hKs' hKt' hJ' hKsper' hKtper' hB hJt' hw hv hlim hdlim hxm hym hwm hvm)
    (hamiltonianAction_mem_Icc_of_tendstoLocallyUniformly_atTop (c := fun _ ↦ ()) (c₀ := ()) hcyl'
      hKs' hKt' hJ' hKsper' hKtper' hB hJt' hw hv hlim hdlim hxp hyp hwp hvp)
    (reflTransGen_isActionIncreasingConnection_of_tendstoLocallyUniformly_atBot (c := fun _ ↦ ())
      (c₀ := ()) hcyl' hKt' hJ' hKsper' hKtper' hJper' hB hJt' hLm hndm hw hv hlim hdlim hwm hvm)
    (reflTransGen_isActionIncreasingConnection_of_tendstoLocallyUniformly_atTop (c := fun _ ↦ ())
      (c₀ := ()) hcyl' hKt' hJ' hKtper' hJper' hB hJt' hLp hndp hw hv hlim hdlim hwp hvp)
  obtain ⟨rfl, rfl, hunif⟩ := eq_and_eq_and_tendstoUniformly_of_hamiltonianAction_eq
    (c := fun _ ↦ ()) (c₀ := ()) hcyl' hKs' hKt' hJ' hKsper' hKtper' hJper' hB hJt' hw hv hlim hdlim
    hLm hLp hndm hndp hxm hxp hym hyp hwm hwp hvm hvp hAm hAp
  -- So the limit is isolated, and the sequence is eventually constant.
  obtain ⟨ε, hε, hiso⟩ := exists_pos_forall_eq_of_mem_floerCylinderSet hcyl hKs hKt hJ hKsper hKtper
    hJper hB hJt hv
    (exists_forall_setIntegral_le_mul_setIntegral_floerLinearization_of_mem_floerCylinderSet hcyl
      hKs hKt hJ hKsper hKtper hB hJc hLm hLp hxm hxp (hndm ym hymper hxm hymB)
      (hndp yp hypper hxp hypB) hv hvm hvp (hinj v hv (hvm.tendsto_at 0) (hvp.tendsto_at 0)))
  refine ⟨φ, hφ, v, (Metric.tendstoUniformly_iff.1 hunif ε hε).mono fun n hn ↦ hiso _ (hw n)
    (fun z ↦ by rw [← dist_eq_norm, dist_comm]; exact (hn z).le)
    (integrableOn_norm_sub_sq_of_mem_floerCylinderSet (i := ()) (j := ()) hcyl' hKt' hJ' hJper' hB
      hJt' hLm hLp hxm (hndm ym hymper hxm hymB) hxp (hndp yp hypper hxp hypB) (hw n) hv (hwm n)
      (hwp n) hvm hvp)⟩

/-- **Finiteness of rigid continuation cylinders below the action gap.** In the situation of
`TauCeti.SymplecticForm.finite_setOf_mem_floerCylinderSet_and_tendsto`, breaking is excluded when
`H₋` has no one-periodic orbit in `B` with action in `(A(x₋), A(x₋) + E]` and `H₊` has none with
action in `[A(x₊) - E, A(x₊))`: a Floer cylinder that breaks off at an end uses up a part of the
energy equal to the difference of the actions of its ends. -/
theorem finite_setOf_mem_floerCylinderSet_and_tendsto_of_forall_notMem
    (hinj : ∀ u ∈ ω.floerCylinderSet J Ks Kt B E, Tendsto (fun s ↦ u (s, 0)) atBot (𝓝 (xm 0)) →
      Tendsto (fun s ↦ u (s, 0)) atTop (𝓝 (xp 0)) → Injective (ω.floerSobolevOperator 2
        (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u))
    (hgapm : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hm t) (y t)) t) → (∀ t, y t ∈ B) →
      ω.hamiltonianAction Hm y ∉
        Ioc (ω.hamiltonianAction Hm xm) (ω.hamiltonianAction Hm xm + E))
    (hgapp : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hp t) (y t)) t) → (∀ t, y t ∈ B) →
      ω.hamiltonianAction Hp y ∉
        Ico (ω.hamiltonianAction Hp xp - E) (ω.hamiltonianAction Hp xp)) :
    {u ∈ ω.floerCylinderSet J Ks Kt B E | Tendsto (fun s ↦ u (s, 0)) atBot (𝓝 (xm 0)) ∧
      Tendsto (fun s ↦ u (s, 0)) atTop (𝓝 (xp 0))}.Finite := by
  refine finite_setOf_mem_floerCylinderSet_and_tendsto hcyl hKs hKt hJ hKsper hKtper hJper hB hJc
    hLm hLp hndm hndp hxm hxp hinj fun v hv ym yp hymper hym hypper hyp hvm hvp hAm hAp _ _ ↦ ?_
  have hm := hgapm ym hymper hym
    (mem_of_tendsto_of_mem_floerCylinderSet hB.isClosed hv hvm.tendsto_at)
  have hp := hgapp yp hypper hyp
    (mem_of_tendsto_of_mem_floerCylinderSet hB.isClosed hv hvp.tendsto_at)
  rw [mem_Ioc, not_and_or, not_lt, not_le] at hm
  rw [mem_Ico, not_and_or, not_le, not_lt] at hp
  rcases max_cases E 0 with ⟨hE, -⟩ | ⟨hE, -⟩ <;> rw [hE] at hAm hAp <;>
    constructor <;> rcases hm with hm | hm <;> rcases hp with hp | hp <;>
    linarith [hAm.1, hAm.2, hAp.1, hAp.2]

end Finite

/-- **Finiteness of the rigid cylinders of the continuation homotopy.** Let `H₋`, `H₊` be smooth
Hamiltonians with globally Lipschitz suspended vector fields and `J₋_t(y)`, `J₊_t(y)` smooth
families of almost complex structures compatible with `ω`, all of period one in `t`, and let the
one-periodic orbits of `H₋` and `H₊` in the compact set `B` be nondegenerate. Consider the solutions
of the Floer equation of the continuation homotopies from `(J₋, H₋)` to `(J₊, H₊)`, the homotopy of
almost complex structures being taken relative to an `ω`-compatible base structure `J₀`, with values
in `B` and energy at most `E` that run from the orbit `x₋` of `H₋` to the orbit `x₊` of `H₊`. If
their linearized operators are injective on `W^{1,2}`, and no orbit in `B` has action in
`(A(x₋), A(x₋) + E]` for `H₋` or in `[A(x₊) - E, A(x₊))` for `H₊`, then there are only finitely many
of them. The continuation map counts such cylinders, once an a priori bound places all of them in
`B` with energy at most `E`. -/
theorem finite_setOf_mem_floerCylinderSet_continuationHomotopy_and_tendsto
    {J₀ : AlmostComplexStructure V} (h₀ : ω.Compatible J₀)
    (hJmc : ∀ t x, ω.Compatible (Jm t x)) (hJpc : ∀ t x, ω.Compatible (Jp t x))
    (hJm : ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × V ↦ (Jm p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJp : ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × V ↦ (Jp p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJmper : Periodic Jm 1) (hJpper : Periodic Jp 1) (hHm : ContDiff ℝ (⊤ : ℕ∞) (uncurry Hm))
    (hHp : ContDiff ℝ (⊤ : ℕ∞) (uncurry Hp)) (hHmper : Periodic Hm 1) (hHpper : Periodic Hp 1)
    (hB : IsCompact B) {Lm Lp : ℝ≥0}
    (hLm : LipschitzWith Lm (ω.timeDependentHamiltonianSuspension Hm))
    (hLp : LipschitzWith Lp (ω.timeDependentHamiltonianSuspension Hp))
    (hndm : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hm t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hm hLm 0 1) (y 0))
    (hndp : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hp t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hp hLp 0 1) (y 0))
    {xm xp : ℝ → V}
    (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (Hm t) (xm t)) t)
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (Hp t) (xp t)) t)
    (hinj : ∀ u ∈ ω.floerCylinderSet (continuationAlmostComplex h₀ Jm Jp
        (fun t x ↦ (hJmc t x).tames) fun t x ↦ (hJpc t x).tames)
        (fun _ _ ↦ 0) (continuationHomotopy Hm Hp) B E,
      Tendsto (fun s ↦ u (s, 0)) atBot (𝓝 (xm 0)) → Tendsto (fun s ↦ u (s, 0)) atTop (𝓝 (xp 0)) →
        Injective (ω.floerSobolevOperator 2
          (fun w y ↦ (continuationAlmostComplex h₀ Jm Jp (fun t x ↦ (hJmc t x).tames)
            (fun t x ↦ (hJpc t x).tames) w y).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) (continuationHomotopy Hm Hp) u))
    (hgapm : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hm t) (y t)) t) → (∀ t, y t ∈ B) →
      ω.hamiltonianAction Hm y ∉
        Ioc (ω.hamiltonianAction Hm xm) (ω.hamiltonianAction Hm xm + E))
    (hgapp : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hp t) (y t)) t) → (∀ t, y t ∈ B) →
      ω.hamiltonianAction Hp y ∉
        Ico (ω.hamiltonianAction Hp xp - E) (ω.hamiltonianAction Hp xp)) :
    {u ∈ ω.floerCylinderSet (continuationAlmostComplex h₀ Jm Jp
        (fun t x ↦ (hJmc t x).tames) fun t x ↦ (hJpc t x).tames)
        (fun _ _ ↦ 0) (continuationHomotopy Hm Hp) B E |
      Tendsto (fun s ↦ u (s, 0)) atBot (𝓝 (xm 0)) ∧
        Tendsto (fun s ↦ u (s, 0)) atTop (𝓝 (xp 0))}.Finite :=
  finite_setOf_mem_floerCylinderSet_and_tendsto_of_forall_notMem
    (isCylindricalNearEnds_continuationHomotopy h₀ (hJm.of_le (by simp)) (hJp.of_le (by simp))
      (hHm.of_le (by simp)) (hHp.of_le (by simp)) 0)
    contDiff_const (contDiff_uncurry_continuationHomotopy hHm hHp)
    (contDiff_continuationAlmostComplex h₀ hJm hJp) (fun _ _ ↦ rfl)
    (continuationHomotopy_add_one hHmper hHpper)
    (fun s t ↦ funext fun x ↦ periodic_continuationAlmostComplex h₀ hJmper hJpper s x t) hB
    (fun _ _ _ ↦ compatible_continuationAlmostComplex h₀ (hJmc _ _) (hJpc _ _)) hLm hLp hndm hndp
    hxm hxp hinj hgapm hgapp

end TauCeti.SymplecticForm
