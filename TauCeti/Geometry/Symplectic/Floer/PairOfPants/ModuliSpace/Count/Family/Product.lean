/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace.Count.Family.Basic
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace.Count.Product
import TauCeti.Geometry.Manifold.ContMDiff.Prod
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Curvature.Family
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace.Energy
import TauCeti.Geometry.Symplectic.Hamiltonian.PeriodicOrbit

/-!
# The mod-two product of a family of data on the pair of pants

Let `(M, σ)` be a closed connected symplectic manifold of dimension `2n`, and let `K_p`, `J_p` be a
family of Floer data on the pair of pants `S = ℂ ∖ {0, 1}`, smooth in a parameter `p` of an open
subset `O` of a space `P`, with `J_p` tamed by `σ`. Over a compact set `C ⊆ O` the data are equal to
`H_q(t) dt` and `J_q(t)` far out on every end `q`, with nondegenerate one-periodic orbits of the
`H_q`. This file defines the operation of the family on completed Floer chains modulo two,

`h(a, b)(p_∞) = ∑ a(p_0) b(p_1) #{(p, u)}`,

where `(p, u)` runs over the rigid solutions of the family: `p ∈ C`, and `u` is a Floer pair of
pants of index `-dim P` for the data at `p`, with input orbits `p_0`, `p_1` and output orbit `p_∞`,
such that the cap of `p_∞` is glued from those of `p_0` and `p_1` along `u`.

This is the operation of `TauCeti.Floer.classCountKernel` for the counts of
`TauCeti.SmoothTwoForm.pairOfPantsFamilyCount`. For chains in a symplectic vector space, without
caps, the operation of a family is `TauCeti.SymplecticForm.pairOfPantsFamilyProduct`.

For `P = ℝ` and `C = [0, 1]` the family is a path between two choices of data for the pair-of-pants
product `TauCeti.SmoothTwoForm.pairOfPantsProduct`, and `h` is the map that serves as the chain
homotopy between the two products. This file constructs `h` and proves the properties that a chain
homotopy of completed complexes must have.

* **It is defined.** The action bound `A(p_∞) ≤ A(p_0) + A(p_1) + D` holds for nonzero coefficients
  with one constant `D` for all parameters in `C`, since the integrated curvatures of a compact
  family are uniformly bounded. The finiteness condition on the output holds since the solutions
  over `C` with given orbits represent only finitely many classes below every area level.
* **It is bilinear over the Novikov ring** of `M` over `ZMod 2`, and jointly continuous.
* **It has degree `-dim P`** for the cochain degrees `n - μ`, so degree `-1` for a path of data. It
  sends chains of actions at most `D₀` and `D₁` to a chain of action at most `D₀ + D₁ + D`.

A coefficient for which there are infinitely many solutions is `0` by convention. For monotone
manifolds see `TauCeti.SmoothTwoForm.finite_rigidFloerPairOfPantsFamilySpace`. The equation
`∂h + h(∂ ⊗ 1) + h(1 ⊗ ∂) = ⋆₁ - ⋆₀` for a path of data is not proved here.

## Main definitions

In the namespace `TauCeti.SmoothTwoForm`:

* `pairOfPantsFamilyKernel`: the coefficient of a capped output orbit in the operation of a family
  on two capped input orbits.
* `pairOfPantsFamilyProduct`: the operation of a family on completed chains.

## Main results

In the namespace `TauCeti.SmoothTwoForm`:

* `exists_hamiltonianAction_le_of_pairOfPantsFamilyKernel_ne_zero`: the action bound, uniform over
  the family.
* `pairOfPantsFamilyKernel_mem_novikovModule`: the operation on two capped orbits is a completed
  combination.
* `pairOfPantsFamilyKernel_singleton`: over a point the coefficients are those of the pair-of-pants
  product.
* `pairOfPantsFamilyProduct_apply_val`: the coefficients of the operation.
* `coeff_coordinates_pairOfPantsFamilyProduct_basis`: the matrix of the operation.
* `pairOfPantsFamilyProduct_mem_potentialFiltration`: the shift of the action filtration.
* `pairOfPantsFamilyProduct_mem_gradeBy`: the operation has degree `-dim P`.
* `continuous_pairOfPantsFamilyProduct`: joint continuity.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the invariance of the operations under homotopies of the data.
* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200.
* H. Hofer and D. A. Salamon, *Floer homology and Novikov rings*, in *The Floer memorial
  volume*, Progr. Math. 133 (1995), 483–524, on the completed Floer complex.
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory Set Topology TauCeti.ThricePuncturedSphere
  AlgebraicTopology HomotopyGroup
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
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {H : Puncture → ℝ → M → ℝ} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  (hσ : σ.IsSymplectic)
  (hc : ∀ y b, c (hurewiczIntHom M y 1 b) = hσ.isNondegenerate.firstChernHom y b)
  (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry (H q)))
  (K : P → ℂ → M → ℂ →L[ℝ] ℝ)
  (J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)) (C : Set P)

/-- **The coefficients of the operation of a family of data.** The coefficient of the capped orbit
`p_∞` of `H_∞` in the operation on the capped orbits `p_0` of `H_0` and `p_1` of `H_1` is the number
modulo two of the rigid solutions `(p, u)` of the family over `C` with these orbits whose class
relative to the three caps is zero, that is, for which the cap of `p_∞` is glued from those of `p_0`
and `p_1` along `u`. The number is read as `0` if there are infinitely many such solutions, as in
`TauCeti.SmoothTwoForm.pairOfPantsFamilyCount`. -/
def pairOfPantsFamilyKernel (p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .zero t))
    (p₁ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .one t))
    (p₂ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .inf t)) : ZMod 2 :=
  classCountKernel (fun _ κ A ↦ (pairOfPantsFamilyCount hσ hc hHs K J C κ A : ZMod 2)) p₀ p₁ p₂

/-- The coefficients of the operation of a family at orbits `x_q` with cap classes `κ_q` are the
counts of `TauCeti.SmoothTwoForm.pairOfPantsFamilyCount` in the class `0`, modulo two. -/
theorem pairOfPantsFamilyKernel_mk
    {x : ∀ q, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1}
    (κ : ∀ q, OrbitCapClass a c (x q)) :
    pairOfPantsFamilyKernel hσ hc hHs K J C ⟨x .zero, κ .zero⟩ ⟨x .one, κ .one⟩ ⟨x .inf, κ .inf⟩ =
      pairOfPantsFamilyCount hσ hc hHs K J C κ 0 :=
  classCountKernel_mk _ κ

/-- **The coefficients over a point.** Over a point of a zero-dimensional space of parameters, the
coefficients of the operation of a family are those of the pair-of-pants product for the data at
this point. -/
theorem pairOfPantsFamilyKernel_singleton (hP : Module.finrank ℝ P = 0) (p : P) :
    pairOfPantsFamilyKernel (a := a) hσ hc hHs K J {p} =
      pairOfPantsKernel hσ hc hHs (K p) (J p) := by
  funext p₀ p₁ p₂
  let p' : ∀ q, CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H q t) := Puncture.rec p₀ p₁ p₂
  exact (pairOfPantsFamilyKernel_mk hσ hc hHs K J {p} fun q ↦ (p' q).2).trans <|
    (congrArg _ (pairOfPantsFamilyCount_singleton hσ hc hHs K J _ 0 hP p)).trans
      (pairOfPantsKernel_mk hσ hc hHs (K p) (J p) fun q ↦ (p' q).2).symm

/-- The operation of a family over the empty set of parameters has zero coefficients. -/
@[simp]
theorem pairOfPantsFamilyKernel_empty :
    pairOfPantsFamilyKernel (a := a) hσ hc hHs K J ∅ = 0 := by
  funext p₀ p₁ p₂
  let p : ∀ q, CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H q t) := Puncture.rec p₀ p₁ p₂
  exact (pairOfPantsFamilyKernel_mk hσ hc hHs K J ∅ fun q ↦ (p q).2).trans (by simp)

variable {hσ hc hHs K J C}

/-- If a coefficient of the operation of a family is nonzero, there is a rigid solution of the
family with the three orbits, of class `0` relative to the three caps. -/
theorem nonempty_rigidFloerPairOfPantsFamilySpace_of_pairOfPantsFamilyKernel_ne_zero
    {x : ∀ q, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1}
    {κ : ∀ q, OrbitCapClass a c (x q)}
    (h : pairOfPantsFamilyKernel hσ hc hHs K J C ⟨x .zero, κ .zero⟩ ⟨x .one, κ .one⟩
      ⟨x .inf, κ .inf⟩ ≠ 0) :
    (rigidFloerPairOfPantsFamilySpace hσ hc hHs K J C κ 0).Nonempty := by
  rw [pairOfPantsFamilyKernel_mk] at h
  exact nonempty_rigidFloerPairOfPantsFamilySpace_of_pairOfPantsFamilyCount_ne_zero
    fun h₀ ↦ h (by simp [h₀])

/-- **The degree of the coefficients.** If the coefficient of `p_∞` in the operation of a family on
`p_0` and `p_1` is nonzero, then `μ(p_∞) = μ(p_0) + μ(p_1) - n + dim P`, where `2n` is the dimension
of the manifold. -/
theorem hamiltonianGrading_eq_of_pairOfPantsFamilyKernel_ne_zero
    {p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .zero t)}
    {p₁ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .one t)}
    {p₂ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .inf t)}
    (h : pairOfPantsFamilyKernel hσ hc hHs K J C p₀ p₁ p₂ ≠ 0) :
    CappedOrbit.hamiltonianGrading hσ hc (hHs .inf) p₂ =
      CappedOrbit.hamiltonianGrading hσ hc (hHs .zero) p₀ +
        CappedOrbit.hamiltonianGrading hσ hc (hHs .one) p₁ - (Module.finrank ℝ E / 2 : ℕ) +
          Module.finrank ℝ P := by
  let p : ∀ q, CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H q t) := Puncture.rec p₀ p₁ p₂
  have := hamiltonianGrading_eq_of_nonempty_rigidFloerPairOfPantsFamilySpace
    (nonempty_rigidFloerPairOfPantsFamilySpace_of_pairOfPantsFamilyKernel_ne_zero
      (κ := fun q ↦ (p q).2) h)
  simpa using this

section Recapping

variable [PathConnectedSpace M]

variable (hσ hc hHs K J C)

/-- The counts modulo two satisfy the recapping law of
`TauCeti.SmoothTwoForm.pairOfPantsFamilyCount_vadd`, in the form in which
`TauCeti.Floer.classCountKernel` uses it. -/
private theorem natCast_pairOfPantsFamilyCount_vadd
    (x : ∀ q, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1)
    (κ : ∀ q, OrbitCapClass a c (x q)) (A : SphericalPeriodGroup a c)
    (B : Puncture → SphericalPeriodGroup a c) :
    (pairOfPantsFamilyCount hσ hc hHs K J C (fun q ↦ B q +ᵥ κ q) A : ZMod 2) =
      pairOfPantsFamilyCount hσ hc hHs K J C κ (A + B .zero + B .one - B .inf) := by
  rw [pairOfPantsFamilyCount_vadd]

/-- Recapping the first input and the output by `B` does not change the coefficients of the
operation of a family. -/
@[simp]
theorem pairOfPantsFamilyKernel_vadd_left (B : SphericalPeriodGroup a c)
    (y : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H .zero t)) 1)
    (κ : OrbitCapClass a c y) (p₁ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .one t))
    (z : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H .inf t)) 1)
    (κ' : OrbitCapClass a c z) :
    pairOfPantsFamilyKernel hσ hc hHs K J C ⟨y, B +ᵥ κ⟩ p₁ ⟨z, B +ᵥ κ'⟩ =
      pairOfPantsFamilyKernel hσ hc hHs K J C ⟨y, κ⟩ p₁ ⟨z, κ'⟩ :=
  classCountKernel_vadd_left (X := fun q t ↦ σ.hamiltonianVectorField (H q t))
    (natCast_pairOfPantsFamilyCount_vadd hσ hc hHs K J C) B y κ p₁ z κ'

/-- Recapping the second input and the output by `B` does not change the coefficients of the
operation of a family. -/
@[simp]
theorem pairOfPantsFamilyKernel_vadd_right (B : SphericalPeriodGroup a c)
    (p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .zero t))
    (y : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H .one t)) 1)
    (κ : OrbitCapClass a c y)
    (z : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H .inf t)) 1)
    (κ' : OrbitCapClass a c z) :
    pairOfPantsFamilyKernel hσ hc hHs K J C p₀ ⟨y, B +ᵥ κ⟩ ⟨z, B +ᵥ κ'⟩ =
      pairOfPantsFamilyKernel hσ hc hHs K J C p₀ ⟨y, κ⟩ ⟨z, κ'⟩ :=
  classCountKernel_vadd_right (X := fun q t ↦ σ.hamiltonianVectorField (H q t))
    (natCast_pairOfPantsFamilyCount_vadd hσ hc hHs K J C) B p₀ y κ z κ'

/-- **The coefficients at a recapped output.** Relative to reference caps `κ_q`, the coefficient of
the output recapped by `B` is the count of rigid solutions of the family in the class `-B`. -/
theorem pairOfPantsFamilyKernel_vadd_inf
    {x : ∀ q, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1}
    (κ : ∀ q, OrbitCapClass a c (x q)) (B : SphericalPeriodGroup a c) :
    pairOfPantsFamilyKernel hσ hc hHs K J C ⟨x .zero, κ .zero⟩ ⟨x .one, κ .one⟩
      ⟨x .inf, B +ᵥ κ .inf⟩ = pairOfPantsFamilyCount hσ hc hHs K J C κ (-B) :=
  classCountKernel_vadd_inf (natCast_pairOfPantsFamilyCount_vadd hσ hc hHs K J C) κ B

end Recapping

section Action

variable (hσ hc hHs) {O : Set P} {T₀ : ℝ}
  {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  (ha : ∀ y b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ₁ hdσ b)
  (hCO : C ⊆ O)
  (hK : ∀ p ∈ O, ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
    ContMDiffAt ((𝓘(ℝ, P).prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
      (fun r : (P × (ℝ × ℝ)) × M ↦ K r.1.1 (equivRealProdCLM.symm r.1.2) r.2 v) ((p, z), x))
  (hKH : ∀ p ∈ C, ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
    K p w x = H q (q.endCoord w).im x • q.endAngularForm w)
  (hH : ∀ q, Periodic (H q) 1)
  (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α (uncurry J))
    ((O ×ˢ thricePuncturedSphereReal) ×ˢ (extChartAt I α).target))
  (hJt : ∀ p ∈ O, ∀ z ∈ thricePuncturedSphereReal, ∀ x,
    (hσ.isNondegenerate.symplecticFormAt x).Tames (J p z x))
  (hJe : ∀ p ∈ C, ∀ q s t x, T₀ ≤ s → J p (positiveEndChart q (s, t)) x = Jq q t x)

include ha hCO hK hKH hH hJ hJt hJe

/-- **The action bound of the coefficients of a family.** Suppose that for all `p ∈ C` the
integrated curvature of `K_p` along every map `S → M` is at least `-D`. If the coefficient of `p_∞`
in the operation of the family on `p_0` and `p_1` is nonzero, then `A(p_∞) ≤ A(p_0) + A(p_1) + D`.
-/
theorem hamiltonianAction_le_of_pairOfPantsFamilyKernel_ne_zero {D : ℝ}
    (hD : ∀ p ∈ C, ∀ u : ℝ × ℝ → M, ContinuousOn u thricePuncturedSphereReal →
      -D ≤ ∫ z in thricePuncturedSphereReal, σ.hamiltonianCurvature
        (fun z x ↦ K p (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K p (equivRealProdCLM.symm z) x Complex.I) z (u z))
    (p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .zero t))
    (p₁ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .one t))
    (p₂ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .inf t))
    (h : pairOfPantsFamilyKernel hσ hc hHs K J C p₀ p₁ p₂ ≠ 0) :
    CappedOrbit.hamiltonianAction hσ ha (hHs .inf) p₂ ≤
      CappedOrbit.hamiltonianAction hσ ha (hHs .zero) p₀ +
        CappedOrbit.hamiltonianAction hσ ha (hHs .one) p₁ + D := by
  let p : ∀ q, CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H q t) := Puncture.rec p₀ p₁ p₂
  obtain ⟨⟨t, f⟩, hr⟩ :=
    nonempty_rigidFloerPairOfPantsFamilySpace_of_pairOfPantsFamilyKernel_ne_zero
      (κ := fun q ↦ (p q).2) h
  obtain ⟨ht, u, hu, -, huA, -⟩ := mem_rigidFloerPairOfPantsFamilySpace.1 hr
  have := hu.hamiltonianAction_le_add_add_area_productClass_add hσ ha (K := K t)
    (fun z hz x v ↦ (hK t (hCO ht) z hz x v).contMDiffAt_prod_prod_slice_right) (hKH t ht) hH hHs
    (fun α ↦ contDiffOn_almostComplexInChartAt_of_uncurry (hJ α)
      (S := thricePuncturedSphereReal ×ˢ (extChartAt I α).target) fun _ h ↦ ⟨⟨hCO ht, h.1⟩, h.2⟩)
    (hJt t (hCO ht)) (hJe t ht) (hD t ht u hu.contMDiffOn_one.continuousOn) fun q ↦ (p q).2
  rwa [huA, map_zero, add_zero] at this

/-- **The action bound is uniform over a compact family.** The coefficients of the operation of a
family satisfy the action bound of
`TauCeti.SmoothTwoForm.hamiltonianAction_le_of_pairOfPantsFamilyKernel_ne_zero` for some constant.
-/
theorem exists_hamiltonianAction_le_of_pairOfPantsFamilyKernel_ne_zero (hO : IsOpen O)
    (hC : IsCompact C) :
    ∃ D : ℝ, ∀ (p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .zero t))
      (p₁ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .one t))
      (p₂ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .inf t)),
      pairOfPantsFamilyKernel hσ hc hHs K J C p₀ p₁ p₂ ≠ 0 →
        CappedOrbit.hamiltonianAction hσ ha (hHs .inf) p₂ ≤
          CappedOrbit.hamiltonianAction hσ ha (hHs .zero) p₀ +
            CappedOrbit.hamiltonianAction hσ ha (hHs .one) p₁ + D := by
  obtain ⟨D, -, hD⟩ := hσ.isNondegenerate
    |>.exists_abs_setIntegral_hamiltonianCurvature_le_of_eq_smul_endAngularForm_family
      (H := fun _ ↦ H) hO hC hCO (fun p hp z hz x v ↦ (hK p hp z hz x v).of_le (by simp)) hKH
      (fun _ _ ↦ hH) (fun _ _ q ↦ (hHs q).of_le (by simp)) isCompact_univ
  exact ⟨D, hamiltonianAction_le_of_pairOfPantsFamilyKernel_ne_zero hσ hc hHs ha hCO hK hKH hH hJ
    hJt hJe fun p hp u _ ↦ (abs_le.1 (hD p hp u (mapsTo_univ _ _))).1⟩

end Action

end Kernel

section Product

-- De Rham's theorem is available for model spaces in `Type`.
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [CompactSpace M] [T2Space M] [PathConnectedSpace M] {σ : SmoothTwoForm I M}
  {hσ₁ : IsSmoothForm I 1 σ.val} {hdσ : mextDeriv σ.val = 0}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {O C : Set P}
  {K : P → ℂ → M → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → M → ℝ} {T₀ : ℝ}
  {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  (hσ : σ.IsSymplectic)
  (ha : ∀ y b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ₁ hdσ b)
  (hc : ∀ y b, c (hurewiczIntHom M y 1 b) = hσ.isNondegenerate.firstChernHom y b)
  (hO : IsOpen O) (hC : IsCompact C) (hCO : C ⊆ O)
  (hK : ∀ p ∈ O, ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
    ContMDiffAt ((𝓘(ℝ, P).prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
      (fun r : (P × (ℝ × ℝ)) × M ↦ K r.1.1 (equivRealProdCLM.symm r.1.2) r.2 v) ((p, z), x))
  (hKH : ∀ p ∈ C, ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
    K p w x = H q (q.endCoord w).im x • q.endAngularForm w)
  (hH : ∀ q, Periodic (H q) 1)
  (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry (H q)))
  (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α (uncurry J))
    ((O ×ˢ thricePuncturedSphereReal) ×ˢ (extChartAt I α).target))
  (hJt : ∀ p ∈ O, ∀ z ∈ thricePuncturedSphereReal, ∀ x,
    (hσ.isNondegenerate.symplecticFormAt x).Tames (J p z x))
  (hJe : ∀ p ∈ C, ∀ q s t x, T₀ ≤ s → J p (positiveEndChart q (s, t)) x = Jq q t x)

variable
  (hnd : ∀ q, ∀ y ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1,
    IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H q t)) 0 1) (y 0))

include ha hO hC hCO hK hKH hH hJ hJt hJe hnd

/-- **The operation of a family on two capped orbits is a completed combination.** For capped input
orbits `p_0` and `p_1` and every `T`, only finitely many capped output orbits of action at least `T`
have a nonzero coefficient. -/
theorem pairOfPantsFamilyKernel_mem_novikovModule
    (p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .zero t))
    (p₁ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .one t)) :
    pairOfPantsFamilyKernel hσ hc hHs K J C p₀ p₁ ∈
      NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha (hHs .inf)) := by
  have : Finite (contractiblePeriodicSolutions
      (fun t ↦ σ.hamiltonianVectorField (H .inf t)) 1) :=
    (hσ.isNondegenerate.finite_contractiblePeriodicSolutions_hamiltonianVectorField
      ((hHs .inf).of_le (by simp)) fun γ hγ ↦
        hnd .inf γ (contractiblePeriodicSolutions_subset hγ)).to_subtype
  exact classCountKernel_mem_novikovModule (natCast_pairOfPantsFamilyCount_vadd hσ hc hHs K J C)
    (CappedOrbit.hamiltonianAction_vadd_eq_sub hσ ha (hHs .inf))
    (fun _ κ L ↦ (finite_setOf_pairOfPantsFamilyCount_ne_zero_and_area_lt hσ ha hc hO hC hCO hK hKH
      hH hHs hJ hJt hJe hnd κ L).subset fun _ h ↦ ⟨fun h₀ ↦ h.1 (by simp [h₀]), h.2⟩) p₀ p₁

variable [∀ q, Finite (contractiblePeriodicSolutions
  (fun t ↦ σ.hamiltonianVectorField (H q t)) 1)]

/-- **The mod-two operation of a compact family of data on the pair of pants** on completed Floer
chains in a closed connected symplectic manifold, as a bilinear map over the Floer Novikov ring. The
coefficient of the capped orbit `p_∞` in the operation on `a` and `b` is the finite sum of
`a(p_0) b(p_1)` times the number of rigid solutions `(p, u)` of the family along which the cap of
`p_∞` is glued from those of `p_0` and `p_1`
(`TauCeti.SmoothTwoForm.pairOfPantsFamilyProduct_apply_val`), read as `0` if there are infinitely
many (`TauCeti.SmoothTwoForm.pairOfPantsFamilyKernel`). For a path of data, with `P = ℝ` and
`C = [0, 1]`, this is the map that serves as the chain homotopy between the pair-of-pants products
for the data at the two ends. As for `TauCeti.SmoothTwoForm.pairOfPantsProduct`, the finiteness of
the sets of contractible orbits is an instance argument. -/
def pairOfPantsFamilyProduct :
    letI := module (R := ZMod 2)
      (CappedOrbit.hamiltonianAction_vadd_eq_sub (c := c) hσ ha (hHs .zero))
    letI := module (R := ZMod 2)
      (CappedOrbit.hamiltonianAction_vadd_eq_sub (c := c) hσ ha (hHs .one))
    letI := module (R := ZMod 2)
      (CappedOrbit.hamiltonianAction_vadd_eq_sub (c := c) hσ ha (hHs .inf))
    -- As for `pairOfPantsProduct`, instance search does not find this instance.
    haveI := smulCommClass_self
      (NovikovRing (ZMod 2) (a.comp (sphericalClasses M 1).subtype)
        (c.comp (sphericalClasses M 1).subtype))
      (NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha (hHs .inf)))
    NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha (hHs .zero)) →ₗ[
        NovikovRing (ZMod 2) (a.comp (sphericalClasses M 1).subtype)
          (c.comp (sphericalClasses M 1).subtype)]
      NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha (hHs .one)) →ₗ[
        NovikovRing (ZMod 2) (a.comp (sphericalClasses M 1).subtype)
          (c.comp (sphericalClasses M 1).subtype)]
      NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha (hHs .inf)) :=
  novikovKernelProduct (CappedOrbit.hamiltonianAction_vadd_eq_sub hσ ha (hHs .zero))
    (CappedOrbit.hamiltonianAction_vadd_eq_sub hσ ha (hHs .one))
    (CappedOrbit.hamiltonianAction_vadd_eq_sub hσ ha (hHs .inf))
    (exists_hamiltonianAction_le_of_pairOfPantsFamilyKernel_ne_zero hσ hc hHs ha hCO hK hKH hH hJ
      hJt hJe hO hC).choose_spec
    (pairOfPantsFamilyKernel_mem_novikovModule hσ ha hc hO hC hCO hK hKH hH hHs hJ hJt hJe hnd)
    (pairOfPantsFamilyKernel_vadd_left hσ hc hHs K J C)
    (pairOfPantsFamilyKernel_vadd_right hσ hc hHs K J C)

/-- The operation of a family is the kernel product (`TauCeti.NovikovModule.kernelProduct`) of its
coefficients, for any constant `D` in the action bound. -/
theorem pairOfPantsFamilyProduct_eq_kernelProduct {D : ℝ}
    (hn : ∀ p₀ p₁ p₂, pairOfPantsFamilyKernel hσ hc hHs K J C p₀ p₁ p₂ ≠ 0 →
      CappedOrbit.hamiltonianAction hσ ha (hHs .inf) p₂ ≤
        CappedOrbit.hamiltonianAction hσ ha (hHs .zero) p₀ +
          CappedOrbit.hamiltonianAction hσ ha (hHs .one) p₁ + D)
    (f : NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha (hHs .zero)))
    (g : NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha (hHs .one))) :
    pairOfPantsFamilyProduct hσ ha hc hO hC hCO hK hKH hH hHs hJ hJt hJe hnd f g =
      kernelProduct hn (pairOfPantsFamilyKernel_mem_novikovModule hσ ha hc hO hC hCO hK hKH hH hHs
        hJ hJt hJe hnd) f g := by
  ext p
  rw [pairOfPantsFamilyProduct, novikovKernelProduct_apply, kernelProduct_apply_val,
    kernelProduct_apply_val]

/-- The coefficient of the capped orbit `p_∞` in the operation of a family. The sum has finitely
many nonzero terms. -/
@[simp]
theorem pairOfPantsFamilyProduct_apply_val
    (f : NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha (hHs .zero)))
    (g : NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha (hHs .one)))
    (p₂ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .inf t)) :
    (pairOfPantsFamilyProduct hσ ha hc hO hC hCO hK hKH hH hHs hJ hJt hJe hnd f g).val p₂ =
      ∑ᶠ p : CappedOrbit a c (fun t ↦ σ.hamiltonianVectorField (H .zero t)) ×
          CappedOrbit a c (fun t ↦ σ.hamiltonianVectorField (H .one t)),
        f.val p.1 * g.val p.2 * pairOfPantsFamilyKernel hσ hc hHs K J C p.1 p.2 p₂ := by
  rw [pairOfPantsFamilyProduct, novikovKernelProduct_apply, kernelProduct_apply_val]

/-- **The operation of a family on two capped orbits.** The operation on the capped orbits `p_0` and
`p_1`, as chains, has the coefficients `TauCeti.SmoothTwoForm.pairOfPantsFamilyKernel` of `p_0` and
`p_1`. -/
@[simp]
theorem pairOfPantsFamilyProduct_ofFinsupp_single_val
    (p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .zero t))
    (p₁ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .one t)) :
    (pairOfPantsFamilyProduct hσ ha hc hO hC hCO hK hKH hH hHs hJ hJt hJe hnd
      (ofFinsupp (CappedOrbit.hamiltonianAction (c := c) hσ ha (hHs .zero)) (Finsupp.single p₀ 1))
      (ofFinsupp (CappedOrbit.hamiltonianAction (c := c) hσ ha (hHs .one))
        (Finsupp.single p₁ 1))).val =
      pairOfPantsFamilyKernel hσ hc hHs K J C p₀ p₁ := by
  rw [pairOfPantsFamilyProduct, novikovKernelProduct_apply, kernelProduct_ofFinsupp_single_val]

/-- **The matrix of the operation of a family.** Let `κ q y` be reference caps of the orbits `y` of
the `H_q`. In the operation on the reference capped orbits `(y_0, κ_0)` and `(y_1, κ_1)`, the
coordinate at the output orbit `y_∞` is a Novikov series whose coefficient at `B` is the count
`TauCeti.SmoothTwoForm.pairOfPantsFamilyCount` in the class `-B` relative to the reference caps,
modulo two. -/
theorem coeff_coordinates_pairOfPantsFamilyProduct_basis
    (κ : ∀ q, ∀ y : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1,
      OrbitCapClass a c y)
    (y : ∀ q, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1)
    (B : SphericalPeriodGroup a c) :
    letI := module (R := ZMod 2)
      (CappedOrbit.hamiltonianAction_vadd_eq_sub (c := c) hσ ha (hHs .zero))
    letI := module (R := ZMod 2)
      (CappedOrbit.hamiltonianAction_vadd_eq_sub (c := c) hσ ha (hHs .one))
    letI := module (R := ZMod 2)
      (CappedOrbit.hamiltonianAction_vadd_eq_sub (c := c) hσ ha (hHs .inf))
    (coordinates (CappedOrbit.hamiltonianAction_vadd_eq_sub hσ ha (hHs .inf)) (κ .inf)
      (pairOfPantsFamilyProduct hσ ha hc hO hC hCO hK hKH hH hHs hJ hJt hJe hnd
        (basis (CappedOrbit.hamiltonianAction_vadd_eq_sub hσ ha (hHs .zero)) (κ .zero) (y .zero))
        (basis (CappedOrbit.hamiltonianAction_vadd_eq_sub hσ ha (hHs .one)) (κ .one) (y .one)))
      (y .inf)).coeff B =
      pairOfPantsFamilyCount hσ hc hHs K J C (fun q ↦ κ q (y q)) (-B) :=
  coeff_coordinates_novikovKernelProduct_classCountKernel_basis
    (natCast_pairOfPantsFamilyCount_vadd hσ hc hHs K J C) _ _ _ _ _ κ y B

/-- **The operation of a family shifts the action filtration.** Suppose that for all `p ∈ C` the
integrated curvature of `K_p` along every map `S → M` is at least `-D`. The operation on chains
supported on capped orbits of action at most `D₀` and `D₁` is supported on capped orbits of action
at most `D₀ + D₁ + D`. -/
theorem pairOfPantsFamilyProduct_mem_potentialFiltration {D : ℝ}
    (hD : ∀ p ∈ C, ∀ u : ℝ × ℝ → M, ContinuousOn u thricePuncturedSphereReal →
      -D ≤ ∫ z in thricePuncturedSphereReal, σ.hamiltonianCurvature
        (fun z x ↦ K p (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K p (equivRealProdCLM.symm z) x Complex.I) z (u z)) {D₀ D₁ : ℝ}
    {f : NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha (hHs .zero))}
    {g : NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha (hHs .one))}
    (hf : f ∈ potentialFiltration (ZMod 2)
      (CappedOrbit.hamiltonianAction (c := c) hσ ha (hHs .zero)) D₀)
    (hg : g ∈ potentialFiltration (ZMod 2)
      (CappedOrbit.hamiltonianAction (c := c) hσ ha (hHs .one)) D₁) :
    pairOfPantsFamilyProduct hσ ha hc hO hC hCO hK hKH hH hHs hJ hJt hJe hnd f g ∈
      potentialFiltration (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha (hHs .inf))
        (D₀ + D₁ + D) := by
  rw [pairOfPantsFamilyProduct_eq_kernelProduct hσ ha hc hO hC hCO hK hKH hH hHs hJ hJt hJe hnd
    (hamiltonianAction_le_of_pairOfPantsFamilyKernel_ne_zero hσ hc hHs ha hCO hK hKH hH hJ hJt hJe
      hD)]
  exact kernelProduct_mem_potentialFiltration _ _ hf hg

/-- **The operation of a family has degree `-dim P`.** Let the capped orbits be graded by the
cochain degree `n - μ`, where `2n` is the dimension of the manifold. The operation on chains of
degrees `i` and `j` has degree `i + j - dim P`. For a path of data the degree is `i + j - 1`, as for
a chain homotopy between products. -/
theorem pairOfPantsFamilyProduct_mem_gradeBy {i j : ℤ}
    {f : NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha (hHs .zero))}
    {g : NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha (hHs .one))}
    (hf : f ∈ gradeBy (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha (hHs .zero))
      (fun p ↦ (Module.finrank ℝ E / 2 : ℕ) - CappedOrbit.hamiltonianGrading hσ hc (hHs .zero) p) i)
    (hg : g ∈ gradeBy (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha (hHs .one))
      (fun p ↦ (Module.finrank ℝ E / 2 : ℕ) - CappedOrbit.hamiltonianGrading hσ hc (hHs .one) p)
      j) :
    pairOfPantsFamilyProduct hσ ha hc hO hC hCO hK hKH hH hHs hJ hJt hJe hnd f g ∈
      gradeBy (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha (hHs .inf))
        (fun p ↦ (Module.finrank ℝ E / 2 : ℕ) - CappedOrbit.hamiltonianGrading hσ hc (hHs .inf) p)
        (i + j - Module.finrank ℝ P) := by
  obtain ⟨D, hn⟩ := exists_hamiltonianAction_le_of_pairOfPantsFamilyKernel_ne_zero hσ hc hHs ha hCO
    hK hKH hH hJ hJt hJe hO hC
  rw [pairOfPantsFamilyProduct_eq_kernelProduct hσ ha hc hO hC hCO hK hKH hH hHs hJ hJt hJe hnd hn,
    sub_eq_add_neg]
  refine kernelProduct_mem_gradeBy hn _ (fun p₀ p₁ p₂ h ↦ ?_) hf hg
  rw [hamiltonianGrading_eq_of_pairOfPantsFamilyKernel_ne_zero h]
  ring

/-- The operation of a family is jointly continuous for the topologies given by the action
filtrations. -/
theorem continuous_pairOfPantsFamilyProduct : Continuous fun p :
    NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha (hHs .zero)) ×
      NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha (hHs .one)) ↦
        pairOfPantsFamilyProduct hσ ha hc hO hC hCO hK hKH hH hHs hJ hJt hJe hnd p.1 p.2 := by
  obtain ⟨D, hn⟩ := exists_hamiltonianAction_le_of_pairOfPantsFamilyKernel_ne_zero hσ hc hHs ha hCO
    hK hKH hH hJ hJt hJe hO hC
  simpa only [pairOfPantsFamilyProduct_eq_kernelProduct hσ ha hc hO hC hCO hK hKH hH hHs hJ hJt hJe
    hnd hn] using continuous_kernelProduct hn _

end Product

end TauCeti.SmoothTwoForm
