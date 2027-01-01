/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Defs
public import TauCeti.Geometry.Symplectic.Floer.NovikovRing
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Capping.ModuliSpace.Count.Basic
public import TauCeti.RingTheory.NovikovModule.Grading
public import TauCeti.RingTheory.NovikovModule.KernelMap
public import TauCeti.RingTheory.NovikovModule.Topology
import TauCeti.Geometry.Symplectic.Floer.Cap.NovikovModule
import TauCeti.Topology.Instances.Real.Periodic

/-!
# The mod-two capping operator in a closed symplectic manifold

Let `(M, σ)` be a closed connected symplectic manifold of dimension `2n`, let `H_r` be Hamiltonians
at the three ends of the pair of pants with nondegenerate one-periodic orbits, and let `J_L` be
almost complex structures for the capping family (`TauCeti.Floer.IsCappingStructure`), which plumbs
the negative plane with Hamiltonian `H_1` into the input end `1` along necks of length `L > 4`. For
a set `P` of neck lengths `L > 4` this file defines the operator

`(S f)(p') = ∑ f(p) #{(L, u)}`

from the completed Floer chains of `H_0` modulo two to those of `H_∞`, where `(L, u)` runs over the
rigid pairs of a neck length `L ∈ P` and a solution `u` of the member at `L` with input orbit `p`
and output orbit `p'` for which the cap of `p'` is glued from that of `p` and a constant cap at the
capped puncture along `u`. The numbers are the counts of `TauCeti.SmoothTwoForm.cappingCount` in the
class `0`, read modulo two.

For `P = [L₀, ∞)` and regular data, this is the candidate for the homotopy between the operation
counted at the neck length `L₀` and the product with the unit chain, which counts negative planes.
Neither the chain homotopy equation nor the limit `L → ∞` is proved here.

* **The operator is defined.** If the coefficient is nonzero, the action estimate of the capping
  family gives `𝒜(p') ≤ 𝒜(p) + C` with a constant `C` which does not depend on the neck length, and
  for fixed `p` only finitely many `p'` of action at least a given level have a nonzero coefficient.
  So the sums are finite, `S` maps completed chains to completed chains, and it commutes with the
  Novikov ring. The set `P` need not be compact.
* **Degree.** The operator has cochain degree `-1`.
* **Action.** The operator raises the action by at most `B 1 + ∑ r, B r` if `|H_r| ≤ B r`.

As in `TauCeti.SmoothTwoForm.cappingCount`, a coefficient is read as `0` if there are infinitely
many rigid pairs; that there are finitely many for regular data is not proved here.

## Main definitions

In the namespace `TauCeti.SmoothTwoForm`:

* `cappingKernel`: the coefficients of the operator.
* `cappingOperator`: the operator, linear over the Floer Novikov ring.

## Main results

In the namespace `TauCeti.SmoothTwoForm`:

* `hamiltonianAction_le_of_cappingKernel_ne_zero`, `cappingKernel_mem_novikovModule`: the action
  bound and the finiteness of the coefficients.
* `cappingOperator_apply_val`, `cappingOperator_ofFinsupp_single_val`: the coefficients of the
  image of a chain.
* `coeff_coordinates_cappingOperator_basis`: the matrix of the operator for reference caps.
* `cappingOperator_mem_potentialFiltration`, `cappingOperator_mem_gradeBy`,
  `continuous_cappingOperator`: the action, the degree and the continuity of the operator.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  unit of the pair-of-pants product.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on capping inputs of the pair of pants.
* H. Hofer and D. A. Salamon, *Floer homology and Novikov rings*, in *The Floer memorial
  volume*, Progr. Math. 133 (1995), 483–524, on the completed Floer complex.
-/

public section

noncomputable section

open Filter Function Set Topology TauCeti.ThricePuncturedSphere AlgebraicTopology HomotopyGroup
open scoped Manifold

namespace TauCeti.SmoothTwoForm

open Floer NovikovModule TauCeti.ThricePuncturedSphere.Puncture

section Kernel

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [CompactSpace M] [T2Space M] {σ : SmoothTwoForm I M}
  {hσ₁ : IsSmoothForm I 1 σ.val} {hdσ : mextDeriv σ.val = 0}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {ch : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {H : Puncture → ℝ → M → ℝ}
  (hσ : σ.IsSymplectic)
  (hc : ∀ p b, ch (hurewiczIntHom M p 1 b) = hσ.isNondegenerate.firstChernHom p b)
  (hHs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry (H r)))
  (P : Set ℝ) (J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x))

/-- **The coefficients of the capping operator.** The coefficient of the capped orbit `p'` of `H_∞`
in the image of the capped orbit `p` of `H_0` is the number modulo two of the rigid pairs `(L, u)`
of a neck length `L ∈ P` and a solution `u` of the member at `L` of the capping family, with orbits
`p` and `p'`, whose class relative to the two caps is zero. The number is read as `0` if there are
infinitely many, as in `TauCeti.SmoothTwoForm.cappingCount`. -/
def cappingKernel (p : CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (H zero t))
    (p' : CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (H inf t)) : ZMod 2 :=
  cappingCount hσ hc (hHs zero) (hHs inf) P (plumbedPerturbation (Pi.single inf (H one)) H one) J
    p.2 p'.2 0

/-- The defining equation of `TauCeti.SmoothTwoForm.cappingKernel`. -/
theorem cappingKernel_def (p : CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (H zero t))
    (p' : CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (H inf t)) :
    cappingKernel hσ hc hHs P J p p' =
      cappingCount hσ hc (hHs zero) (hHs inf) P
        (plumbedPerturbation (Pi.single inf (H one)) H one) J p.2 p'.2 0 :=
  (rfl)

variable {hσ hc hHs P J}

/-- If a coefficient of the capping operator is nonzero, there is a rigid pair of class `0` relative
to the two caps. -/
theorem nonempty_rigidCappingSpace_of_cappingKernel_ne_zero
    {p : CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (H zero t)}
    {p' : CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (H inf t)}
    (h : cappingKernel hσ hc hHs P J p p' ≠ 0) :
    (rigidCappingSpace hσ hc (hHs zero) (hHs inf) P
      (plumbedPerturbation (Pi.single inf (H one)) H one) J p.2 p'.2 0).Nonempty :=
  nonempty_rigidCappingSpace_of_cappingCount_ne_zero fun h₀ ↦
    h (by rw [cappingKernel_def, h₀, Nat.cast_zero])

/-- **The degree of the coefficients.** If the coefficient of `p'` in the image of `p` is nonzero,
then `μ(p') = μ(p) + 1`. -/
theorem hamiltonianGrading_eq_of_cappingKernel_ne_zero
    {p : CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (H zero t)}
    {p' : CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (H inf t)}
    (h : cappingKernel hσ hc hHs P J p p' ≠ 0) :
    CappedOrbit.hamiltonianGrading hσ hc (hHs inf) p' =
      CappedOrbit.hamiltonianGrading hσ hc (hHs zero) p + 1 := by
  simpa using hamiltonianGrading_eq_of_nonempty_rigidCappingSpace
    (nonempty_rigidCappingSpace_of_cappingKernel_ne_zero h)

section Action

variable {Ja Jb : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {Jr : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {T₀ : ℝ}
  (ha : ∀ p b, a (hurewiczIntHom M p 1 b) = sphereIntegralHom p hσ₁ hdσ b)
  (hP : P ⊆ Ioi 4) (hH : ∀ r, Periodic (H r) 1)
  (hJ : IsCappingStructure hσ.isNondegenerate J Ja Jb Jr T₀)

include hP hH hJ

/-- **The action bound of the coefficients.** Suppose that `|H_r| ≤ B r` for the Hamiltonians of the
three ends. If the coefficient of `p'` in the image of `p` is nonzero, then
`𝒜(p') ≤ 𝒜(p) + (B 1 + ∑ r, B r)`, whatever the set `P` of neck lengths `L > 4`. -/
theorem hamiltonianAction_le_of_cappingKernel_ne_zero {B : Puncture → ℝ}
    (hB : ∀ r t x, |H r t x| ≤ B r)
    (p : CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (H zero t))
    (p' : CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (H inf t))
    (h : cappingKernel hσ hc hHs P J p p' ≠ 0) :
    CappedOrbit.hamiltonianAction hσ ha (hHs inf) p' ≤
      CappedOrbit.hamiltonianAction hσ ha (hHs zero) p + (B one + ∑ r, B r) := by
  obtain ⟨f, hf⟩ := nonempty_rigidCappingSpace_of_cappingKernel_ne_zero h
  obtain ⟨hf, u, hu, -, huA, -⟩ := mem_rigidCappingSpace.1 hf
  have hL : 4 < f.1 := hP hf
  -- The energy is nonnegative and, by the uniform energy cutoff, at most the action difference
  -- plus the constant, as the class vanishes.
  have h := hu.setIntegral_floerEnergyDensity_plumbedPerturbation_le (T₁ := max T₀ 1) hL hσ ha hH
    hHs (hJ.contDiffOn hL) (hJ.tames hL)
    (fun s t x hs ↦ congrFun (hJ.apply_endChart_zero hL hs t) x) (Jinf := fun t ↦ Jr inf (-t))
    (fun s t x hs ↦ congrFun (hJ.apply_endChart_inf hL hs t) x) hB p.2 p'.2
  rw [huA, map_zero, add_zero] at h
  linarith [hu.setIntegral_floerEnergyDensity_nonneg hσ.isNondegenerate (hJ.tames hL)]

include ha in
/-- The coefficients of the capping operator satisfy the action bound of
`TauCeti.SmoothTwoForm.hamiltonianAction_le_of_cappingKernel_ne_zero` for some constant. -/
theorem exists_hamiltonianAction_le_of_cappingKernel_ne_zero :
    ∃ C : ℝ, ∀ (p : CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (H zero t))
      (p' : CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (H inf t)),
      cappingKernel hσ hc hHs P J p p' ≠ 0 →
        CappedOrbit.hamiltonianAction hσ ha (hHs inf) p' ≤
          CappedOrbit.hamiltonianAction hσ ha (hHs zero) p + C := by
  choose B hB using fun r ↦ (hH r).exists_bound_of_continuous_uncurry one_ne_zero (hHs r).continuous
  exact ⟨_, hamiltonianAction_le_of_cappingKernel_ne_zero ha hP hH hJ hB⟩

end Action

section Recapping

variable [PathConnectedSpace M]

variable (hσ hc hHs P J)
  (x : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H zero t)) 1)
  (κ : OrbitCapClass a ch x)
  (y : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H inf t)) 1)
  (κ' : OrbitCapClass a ch y)

/-- **The recapping law of the coefficients.** Recapping both orbits by the same class `B` does not
change the coefficients of the capping operator. -/
@[simp]
theorem cappingKernel_vadd_vadd (B : SphericalPeriodGroup a ch) :
    cappingKernel hσ hc hHs P J ⟨x, B +ᵥ κ⟩ ⟨y, B +ᵥ κ'⟩ =
      cappingKernel hσ hc hHs P J ⟨x, κ⟩ ⟨y, κ'⟩ := by
  simp [cappingKernel_def]

/-- **The coefficients at a recapped output.** Relative to reference caps `κ` and `κ'`, the
coefficient of the output recapped by `B` is the count of rigid pairs in the class `-B`. -/
theorem cappingKernel_vadd_right (B : SphericalPeriodGroup a ch) :
    cappingKernel hσ hc hHs P J ⟨x, κ⟩ ⟨y, B +ᵥ κ'⟩ =
      cappingCount hσ hc (hHs zero) (hHs inf) P
        (plumbedPerturbation (Pi.single inf (H one)) H one) J κ κ' (-B) := by
  simpa [cappingKernel_def] using congrArg (Nat.cast (R := ZMod 2))
    (cappingCount_vadd_vadd hσ hc (hHs zero) (hHs inf) P
      (plumbedPerturbation (Pi.single inf (H one)) H one) J κ κ' 0 0 B)

end Recapping

end Kernel

section Operator

-- De Rham's theorem is available for model spaces in `Type`.
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [CompactSpace M] [T2Space M] [PathConnectedSpace M] {σ : SmoothTwoForm I M}
  {hσ₁ : IsSmoothForm I 1 σ.val} {hdσ : mextDeriv σ.val = 0}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {ch : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {P : Set ℝ} {H : Puncture → ℝ → M → ℝ} {T₀ : ℝ}
  {J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {Ja Jb : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {Jr : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  (hσ : σ.IsSymplectic)
  (ha : ∀ p b, a (hurewiczIntHom M p 1 b) = sphereIntegralHom p hσ₁ hdσ b)
  (hc : ∀ p b, ch (hurewiczIntHom M p 1 b) = hσ.isNondegenerate.firstChernHom p b)
  (hP : P ⊆ Ioi 4) (hH : ∀ r, Periodic (H r) 1)
  (hHs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry (H r)))
  (hJ : IsCappingStructure hσ.isNondegenerate J Ja Jb Jr T₀)
  (hnd : ∀ r, ∀ p ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H r t)) 1,
    IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H r t)) 0 1) (p 0))

include ha hP hH hJ hnd

/-- **The image of a capped orbit is a completed combination.** For a capped orbit `p` of `H_0` and
every `T`, only finitely many capped orbits of `H_∞` of action at least `T` have a nonzero
coefficient in the image of `p` under the capping operator. -/
theorem cappingKernel_mem_novikovModule
    (p : CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (H zero t)) :
    cappingKernel hσ hc hHs P J p ∈
      NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := ch) hσ ha (hHs inf)) :=
  -- The output with its cap changed by `-A` has the count in the class `A` as its coefficient.
  (CappedOrbit.mem_novikovModule_hamiltonianAction_iff hσ ha (hHs inf)
    (fun γ hγ ↦ hnd inf γ (contractiblePeriodicSolutions_subset hγ)) (fun _ ↦ Classical.arbitrary _)
      _).2 fun _ Λ ↦ (finite_setOf_cappingCount_ne_zero_and_area_lt hσ ha hc hP hH hHs hJ hnd p.2 _
        Λ).subset fun A ⟨hne, hΛ⟩ ↦ ⟨fun h₀ ↦ hne (by
          rw [← Sigma.eta p, cappingKernel_vadd_right, neg_neg, h₀, Nat.cast_zero]), hΛ⟩

variable [Finite (contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H zero t)) 1)]
  [Finite (contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H inf t)) 1)]

/-- **The mod-two capping operator** on completed Floer chains in a closed connected symplectic
manifold, from the chains of `H_0` to those of `H_∞`, as a linear map over the Floer Novikov ring.
The coefficient of the capped orbit `p'` in `S f` is the finite sum of `f(p)` times the number of
rigid pairs `(L, u)` with `L ∈ P` along which the cap of `p'` is glued from that of `p` and a
constant cap (`TauCeti.SmoothTwoForm.cappingOperator_apply_val`), read as `0` if there are
infinitely many (`TauCeti.SmoothTwoForm.cappingKernel`). There are finitely many contractible orbits
since they are nondegenerate; this is an instance argument, since the module structures over the
Novikov ring depend on it. -/
def cappingOperator :
    letI := module (R := ZMod 2)
      (CappedOrbit.hamiltonianAction_vadd_eq_sub (c := ch) hσ ha (hHs zero))
    letI := module (R := ZMod 2)
      (CappedOrbit.hamiltonianAction_vadd_eq_sub (c := ch) hσ ha (hHs inf))
    NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := ch) hσ ha (hHs zero)) →ₗ[
        NovikovRing (ZMod 2) (a.comp (sphericalClasses M 1).subtype)
          (ch.comp (sphericalClasses M 1).subtype)]
      NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := ch) hσ ha (hHs inf)) :=
  novikovKernelMap (CappedOrbit.hamiltonianAction_vadd_eq_sub hσ ha (hHs zero))
    (CappedOrbit.hamiltonianAction_vadd_eq_sub hσ ha (hHs inf))
    (exists_hamiltonianAction_le_of_cappingKernel_ne_zero ha hP hH hJ).choose_spec
    (cappingKernel_mem_novikovModule hσ ha hc hP hH hHs hJ hnd)
    fun B x κ y κ' ↦ cappingKernel_vadd_vadd hσ hc hHs P J x κ y κ' B

/-- The capping operator is the kernel map (`TauCeti.NovikovModule.kernelMap`) of its coefficients,
for any constant `C` in the action bound. -/
theorem cappingOperator_eq_kernelMap {C : ℝ}
    (hm : ∀ p p', cappingKernel hσ hc hHs P J p p' ≠ 0 →
      CappedOrbit.hamiltonianAction hσ ha (hHs inf) p' ≤
        CappedOrbit.hamiltonianAction hσ ha (hHs zero) p + C)
    (f : NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := ch) hσ ha (hHs zero))) :
    cappingOperator hσ ha hc hP hH hHs hJ hnd f =
      kernelMap hm (cappingKernel_mem_novikovModule hσ ha hc hP hH hHs hJ hnd) f := by
  ext p
  rw [cappingOperator, novikovKernelMap_apply, kernelMap_apply_val, kernelMap_apply_val]

/-- The coefficient of the capped orbit `p'` in the image of a chain under the capping operator. The
sum has finitely many nonzero terms. -/
@[simp]
theorem cappingOperator_apply_val
    (f : NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := ch) hσ ha (hHs zero)))
    (p' : CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (H inf t)) :
    (cappingOperator hσ ha hc hP hH hHs hJ hnd f).val p' =
      ∑ᶠ p, f.val p * cappingKernel hσ hc hHs P J p p' := by
  rw [cappingOperator, novikovKernelMap_apply, kernelMap_apply_val]

/-- **The image of a capped orbit.** The image of the capped orbit `p` under the capping operator,
as a chain, has the coefficients `TauCeti.SmoothTwoForm.cappingKernel` of `p`. -/
@[simp]
theorem cappingOperator_ofFinsupp_single_val
    (p : CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (H zero t)) :
    (cappingOperator hσ ha hc hP hH hHs hJ hnd (ofFinsupp
      (CappedOrbit.hamiltonianAction (c := ch) hσ ha (hHs zero)) (Finsupp.single p 1))).val =
      cappingKernel hσ hc hHs P J p := by
  rw [cappingOperator, novikovKernelMap_apply, kernelMap_ofFinsupp_single_val]

/-- **The matrix of the capping operator.** Let `κ x` and `κ' y` be reference caps of the orbits `x`
of `H_0` and `y` of `H_∞`. In the image of the reference capped orbit `(x, κ x)`, the coordinate at
the orbit `y` is a Novikov series whose coefficient at `B` is the count
`TauCeti.SmoothTwoForm.cappingCount` in the class `-B` relative to the reference caps, modulo
two. -/
theorem coeff_coordinates_cappingOperator_basis
    (κ : ∀ x : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H zero t)) 1,
      OrbitCapClass a ch x)
    (κ' : ∀ y : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H inf t)) 1,
      OrbitCapClass a ch y)
    (x : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H zero t)) 1)
    (y : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H inf t)) 1)
    (B : SphericalPeriodGroup a ch) :
    letI := module (R := ZMod 2)
      (CappedOrbit.hamiltonianAction_vadd_eq_sub (c := ch) hσ ha (hHs zero))
    (coordinates (CappedOrbit.hamiltonianAction_vadd_eq_sub hσ ha (hHs inf)) κ'
      (cappingOperator hσ ha hc hP hH hHs hJ hnd
        (basis (CappedOrbit.hamiltonianAction_vadd_eq_sub hσ ha (hHs zero)) κ x)) y).coeff B =
      cappingCount hσ hc (hHs zero) (hHs inf) P
        (plumbedPerturbation (Pi.single inf (H one)) H one) J (κ x) (κ' y) (-B) := by
  rw [cappingOperator, novikovKernelMap_apply, coordinates_kernelMap_basis _ _ _ _
    fun B x κ y κ' ↦ cappingKernel_vadd_vadd hσ hc hHs P J x κ y κ' B, coordinates_coeff]
  exact cappingKernel_vadd_right hσ hc hHs P J x (κ x) y (κ' y) B

/-- **The shift of the action filtration.** Suppose that `|H_r| ≤ B r` for the Hamiltonians of the
three ends. The capping operator sends chains supported on capped orbits of `H_0` of action at most
`T` to chains supported on capped orbits of `H_∞` of action at most `T + (B 1 + ∑ r, B r)`. The
shift does not depend on the set `P` of neck lengths. -/
theorem cappingOperator_mem_potentialFiltration {B : Puncture → ℝ} {T : ℝ}
    (hB : ∀ r t x, |H r t x| ≤ B r)
    {f : NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := ch) hσ ha (hHs zero))}
    (hf : f ∈ potentialFiltration (ZMod 2)
      (CappedOrbit.hamiltonianAction (c := ch) hσ ha (hHs zero)) T) :
    cappingOperator hσ ha hc hP hH hHs hJ hnd f ∈ potentialFiltration (ZMod 2)
      (CappedOrbit.hamiltonianAction (c := ch) hσ ha (hHs inf)) (T + (B one + ∑ r, B r)) := by
  rw [cappingOperator_eq_kernelMap hσ ha hc hP hH hHs hJ hnd
    (hamiltonianAction_le_of_cappingKernel_ne_zero ha hP hH hJ hB)]
  exact kernelMap_mem_potentialFiltration _ _ hf

/-- **The capping operator has cochain degree `-1`.** Let the capped orbits of `H_0` and of `H_∞` be
graded by the cochain degree `n - μ`, where `2n` is the dimension of the manifold. The image of a
chain of degree `i` has degree `i - 1`. -/
theorem cappingOperator_mem_gradeBy {i : ℤ}
    {f : NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := ch) hσ ha (hHs zero))}
    (hf : f ∈ gradeBy (ZMod 2) (CappedOrbit.hamiltonianAction (c := ch) hσ ha (hHs zero))
      (fun p ↦ (Module.finrank ℝ E / 2 : ℕ) -
        CappedOrbit.hamiltonianGrading hσ hc (hHs zero) p) i) :
    cappingOperator hσ ha hc hP hH hHs hJ hnd f ∈
      gradeBy (ZMod 2) (CappedOrbit.hamiltonianAction (c := ch) hσ ha (hHs inf))
        (fun p ↦ (Module.finrank ℝ E / 2 : ℕ) -
          CappedOrbit.hamiltonianGrading hσ hc (hHs inf) p) (i - 1) := by
  rw [cappingOperator, novikovKernelMap_apply, sub_eq_add_neg]
  refine kernelMap_mem_gradeBy _ _ (fun p p' h ↦ ?_) hf
  rw [hamiltonianGrading_eq_of_cappingKernel_ne_zero h]
  ring

/-- The capping operator is continuous for the topologies given by the action filtrations. -/
theorem continuous_cappingOperator :
    Continuous (cappingOperator hσ ha hc hP hH hHs hJ hnd) := by
  rw [cappingOperator]
  refine Continuous.congr ?_ fun f ↦ (novikovKernelMap_apply _ _ _ _ _ f).symm
  exact continuous_kernelMap _ _

end Operator

end TauCeti.SmoothTwoForm
