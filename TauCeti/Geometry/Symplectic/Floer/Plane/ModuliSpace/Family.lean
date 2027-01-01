/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Plane.ModuliSpace.Output
public import TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev.ExtendedOperator
import TauCeti.Algebra.Ring.Periodic
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Geometry.Symplectic.Floer.Plane.Curvature.Family
import TauCeti.Geometry.Symplectic.Floer.Plane.Rigid.Family

/-!
# Floer planes with an output end in families of data

On the plane `ℂ`, let the perturbations `K_p` and the almost complex structures `J_p(z, x)`, with
values in a symplectic vector space `(V, ω)`, depend on a parameter `p` in a finite-dimensional
space `P`, with data `H(t) dt` and `J_e(t, x)` on the end of the negative PSS plane which do not
depend on `p`. Let `B ⊆ V` and a set `C` of parameters be compact. This file studies the pairs
`(p, u)` of a parameter `p ∈ C` and a Floer plane `u` in `B` for `(K_p, J_p)` with a given output
`x`. For `P = ℝ` and `C = [0, 1]` the family is a homotopy between two choices of data for the
planes counted by the unit of Hamiltonian Floer homology.

* **The space.** `TauCeti.SymplecticForm.floerPlaneFamilySpace` is the set of the pairs `(p, u)`, in
  the product of `P` and the space of continuous maps with the compact-open topology. As for a
  single datum (`TauCeti.SymplecticForm.floerPlaneSpace`), the loops along the end are read in the
  end lift of the positive plane, so the planes with output `x` are those asymptotic to
  `t ↦ x(-t)`.
* **Energy.** The energies of the planes with output `x` are bounded, uniformly in `p ∈ C`
  (`TauCeti.SymplecticForm.exists_forall_mem_floerPlanes_family_comp_neg`).
* **Index.** Let `V` be a complex inner product space of dimension `n` with `ω = Im ⟪·, ·⟫`. The
  linearization at `(p, u)` is the extended operator `(ξ, μ) ↦ D_{p,u} ξ + S μ` on `W^{1,2}(ℂ) × P`
  (`TauCeti.SymplecticForm.floerPlaneExtendedOperator`). It is Fredholm of index
  `n - deg x + dim P`
  (`TauCeti.SymplecticForm.`
  `isFredholm_floerPlaneExtendedOperator_and_index_eq_of_isFloerPlane_comp_neg`),
  so `deg x ≤ n + dim P` if it is onto
  (`TauCeti.SymplecticForm.floerDegree_le_finrank_add_finrank_of_isFloerPlane_comp_neg`).
* **Finiteness.** Suppose that the family is smooth over a neighbourhood of `C` and regular: the
  extended operators at all pairs over `C`, and the operators of all nonstationary connecting
  trajectories in `B` of `(H, J_e)`, are onto. If `deg x = n + dim P`, there are finitely many pairs
  over `C` with output `x`
  (`TauCeti.SymplecticForm.finite_floerPlaneFamilySpace_of_floerDegree_eq`).

The finiteness theorem `finite_floerPlanes_family_negative_of_orbitConleyZehnderIndex_eq` in the
namespace `TauCeti.SymplecticForm` is stated for planes of bounded energy, and the bound here
removes that restriction.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  moduli spaces of PSS planes, their energy identity and their index.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS Colloquium
  Publications 52 (2012), Section 3.1, on regular homotopies and the parametrized moduli spaces.
-/

public section

open Filter Function MeasureTheory Set Topology
open TauCeti.Complex (realChart)
open TauCeti.ConformalSobolev TauCeti.Floer TauCeti.Floer.PSSPlane
open scoped NNReal Manifold

namespace TauCeti.SymplecticForm

section Defs

variable {P V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The moduli space of a family of Floer planes.** For data `(K_p, J_p)` on the plane depending
on a parameter `p`, this is the set of the pairs `(p, u)` of a parameter `p ∈ C` and a Floer plane
`u` in `B` for `(K_p, J_p)` which is asymptotic to the loop `x`
(`TauCeti.SymplecticForm.floerPlaneSpace`). -/
def floerPlaneFamilySpace (ω : SymplecticForm V) (K : P → ℂ → V → ℂ →L[ℝ] ℝ)
    (J : P → ℝ × ℝ → V → AlmostComplexStructure V) (B : Set V) (C : Set P) (x : ℝ → V) :
    Set (P × C(ℝ × ℝ, V)) :=
  {q | q.1 ∈ C ∧ q.2 ∈ ω.floerPlaneSpace (K q.1) (J q.1) B x}

variable {ω : SymplecticForm V} {K : P → ℂ → V → ℂ →L[ℝ] ℝ}
  {J : P → ℝ × ℝ → V → AlmostComplexStructure V} {B : Set V} {C : Set P} {x : ℝ → V}

/-- Membership in the moduli space of a family of Floer planes. -/
@[simp]
theorem mem_floerPlaneFamilySpace {q : P × C(ℝ × ℝ, V)} :
    q ∈ ω.floerPlaneFamilySpace K J B C x ↔
      q.1 ∈ C ∧ q.2 ∈ ω.floerPlaneSpace (K q.1) (J q.1) B x :=
  Iff.rfl

/-- A family over no parameters has no solutions. -/
@[simp]
theorem floerPlaneFamilySpace_empty : ω.floerPlaneFamilySpace K J B ∅ x = ∅ :=
  eq_empty_of_forall_notMem fun _ h ↦ (mem_floerPlaneFamilySpace.1 h).1

/-- The moduli space of a family over one parameter `p` is that of the datum `(K_p, J_p)`. -/
@[simp]
theorem floerPlaneFamilySpace_singleton {p : P} :
    ω.floerPlaneFamilySpace K J B {p} x = {p} ×ˢ ω.floerPlaneSpace (K p) (J p) B x := by
  ext ⟨p', u⟩
  simp only [mem_floerPlaneFamilySpace, mem_prod, mem_singleton_iff]
  exact and_congr_right (by rintro rfl; rfl)

end Defs

/-! ### The energy of a family -/

section Energy

variable {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {K : P → ℂ → V → ℂ →L[ℝ] ℝ} {H : ℝ → V → ℝ} {T₀ : ℝ}
  {J : P → ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V}
  {B : Set V} {O C : Set P}

/-- **Uniform energy bound for the planes of a family with output `x`.** Let the perturbations `K_p`
be `C³` and the structures `J_p(z, x)` be `C²`, jointly with the parameter `p` in an open set `O`,
with `J_p(z, x)` tamed by `ω` for `x` in the compact set `B`. On the part `s ≤ -T₀` of the end of
the negative plane let `K_p` be `H(t) dt`, for a one-periodic Hamiltonian `H`, and `J_p` be
`J_e(t, x)`. If `C ⊆ O` is compact, there is a constant `E` such that every Floer plane in `B` with
output `x`, for the data at any `p ∈ C`, has energy at most `E`. The action at the end is read for
the reversed Hamiltonian `-H(-t)`, as in
`TauCeti.SymplecticForm.endData_comp_neg_and_exists_forall_mem_floerPlanes`. -/
theorem exists_forall_mem_floerPlanes_family_comp_neg (hO : IsOpen O)
    (hKH : ∀ p ∈ O, ∀ w x, w ≠ 0 → (negative.endCoord w).re ≤ -T₀ →
      K p w x = H (negative.endCoord w).im x • negative.endAngularForm w)
    (hH : Periodic H 1) (hB : IsCompact B)
    (hJt : ∀ p ∈ O, ∀ z, ∀ x ∈ B, ω.Tames (J p z x))
    (hJeq : ∀ p ∈ O, ∀ ζ : ℝ × ℝ, ζ.1 ≤ -T₀ →
      J p (realChart negative.cylindricalEndLift ζ) = Je ζ.2)
    (hKs : ContDiffOn ℝ 3
      (uncurry (uncurry fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1))
      ((O ×ˢ univ) ×ˢ univ))
    (hKt : ContDiffOn ℝ 3
      (uncurry (uncurry fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I))
      ((O ×ˢ univ) ×ˢ univ))
    (hJ : ContDiffOn ℝ 2 (fun q : (P × (ℝ × ℝ)) × V ↦
      (J q.1.1 q.1.2 q.2).toLinearMap.toContinuousLinearMap) ((O ×ˢ univ) ×ˢ univ))
    (hC : IsCompact C) (hCO : C ⊆ O) (x : ℝ → V) :
    ∃ E : ℝ, ∀ p ∈ C, ∀ u, ω.IsFloerPlane (K p) (J p) B (fun t ↦ x (-t)) u →
      u ∈ ω.floerPlanes (K p) (J p) (fun t x ↦ -H (-t) x) B E (-ω.hamiltonianAction H x) := by
  obtain ⟨A, hA⟩ :=
    ω.exists_abs_integral_hamiltonianCurvature_le_of_eq_smul_pssPlaneEndAngularForm_family
      (e := negative) (T₀ := T₀) (H := fun _ ↦ H) hO (hKs.of_le (by norm_num))
      (hKt.of_le (by norm_num))
      (fun p hp w x hw hT ↦ hKH p (hCO hp) w x hw (by rw [endSign_negative] at hT; linarith))
      (fun _ _ ↦ hH) hC hCO hB
  refine ⟨-ω.hamiltonianAction H x + A, fun p hp u hu ↦ ?_⟩
  have hO₀ := hCO hp
  have hKs₀ := hKs.contDiff_slice hO₀
  have hKt₀ := hKt.contDiff_slice hO₀
  have hJ₀ := hJ.contDiff_slice hO₀
  -- The energy is minus the action of the output, minus the integrated curvature.
  obtain ⟨hint, hen⟩ := integrable_and_integral_floerEnergyDensity_eq_of_isFloerPlane_comp_neg
    (hKH p hO₀) hH hB (hJt p hO₀) (hJeq p hO₀) hKs₀ hKt₀ hJ₀ hu
  obtain ⟨-, -, -, -, E', hE'⟩ := endData_comp_neg_and_exists_forall_mem_floerPlanes (hKH p hO₀) hH
    hB (hJt p hO₀) (hJeq p hO₀) hKs₀ hKt₀ hJ₀
  obtain ⟨h₁, h₂, h₃, -, h₅⟩ := mem_floerPlanes.1 (hE' _ _ hu)
  rw [ω.hamiltonianAction_comp_neg hH (by simpa using Periodic.comp_neg hu.periodic)] at h₅
  refine mem_floerPlanes.2 ⟨h₁, h₂, h₃, ?_, h₅⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun z ↦
    ω.floerEnergyDensity_nonneg (hJt p hO₀ z _ (hu.mem z)) (hu.isComplexLinearMap z)), hen]
  exact ENNReal.ofReal_le_ofReal (by linarith [neg_le_of_abs_le (hA p hp u hu.mem)])

end Energy

/-! ### Index and finiteness -/

section Complex

variable {P F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {ω : SymplecticForm F} {K : P → ℂ → F → ℂ →L[ℝ] ℝ} {H : ℝ → F → ℝ} {T₀ : ℝ}
  {J : P → ℝ × ℝ → F → AlmostComplexStructure F} {Je : ℝ → F → AlmostComplexStructure F}
  {B : Set F} {L : ℝ≥0}

attribute [local instance] InnerProductSpace.complexToReal

variable [FiniteDimensional ℝ P]
  (hω : ∀ v w, ω v w = (inner ℂ v w).im)
  (hH : Periodic H 1) (hB : IsCompact B)
  (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
  (hnd : ∀ y : ℝ → F, Periodic y 1 →
    (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ B) →
    IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
  {hHs : ContDiff ℝ 2 (uncurry H)} {x : ω.periodicOrbitsIn H B}

include hω hH hB hnd

section Index

variable {p₀ : P} {u : ℝ × ℝ → F}
  (hKH : ∀ w x, w ≠ 0 → (negative.endCoord w).re ≤ -T₀ →
    K p₀ w x = H (negative.endCoord w).im x • negative.endAngularForm w)
  (hJeq : ∀ ζ : ℝ × ℝ, ζ.1 ≤ -T₀ → J p₀ (realChart negative.cylindricalEndLift ζ) = Je ζ.2)
  (hJc : ∀ z x, ω.Compatible (J p₀ z x))
  (hKs : ContDiff ℝ 4 (uncurry fun z x ↦ K p₀ (Complex.equivRealProdCLM.symm z) x 1))
  (hKt : ContDiff ℝ 4 (uncurry fun z x ↦ K p₀ (Complex.equivRealProdCLM.symm z) x Complex.I))
  (hJ : ContDiff ℝ 3
    (fun q : (ℝ × ℝ) × F ↦ (J p₀ q.1 q.2).toLinearMap.toContinuousLinearMap))
  (hu : ω.IsFloerPlane (K p₀) (J p₀) B (fun t ↦ x.val (-t)) u)

include hKH hJeq hJc hKs hKt hJ hu

/-- **The index of a Floer plane with output `x` in a family is `n - deg x + dim P`.** Let
`(K_p, J_p)` be data depending on a parameter `p` in a finite-dimensional space `P`, and let the
datum at `p₀` satisfy the assumptions of
`TauCeti.SymplecticForm.isFredholm_and_index_eq_of_isFloerPlane_comp_neg`. Then the extended
operator at a pair `(p₀, u)`, for a Floer plane `u` in `B` with output `x`, is Fredholm of index
`dim_ℂ F - deg x + dim P`. -/
theorem isFredholm_floerPlaneExtendedOperator_and_index_eq_of_isFloerPlane_comp_neg :
    (ω.floerPlaneExtendedOperator K J p₀ u).IsFredholm ∧
      (ω.floerPlaneExtendedOperator K J p₀ u).index =
        Module.finrank ℂ F - floerDegree hHs x + Module.finrank ℝ P := by
  obtain ⟨hf, hi⟩ := isFredholm_and_index_eq_of_isFloerPlane_comp_neg (hHs := hHs) hω hKH hH hB
    hJeq hL hnd hJc hKs hKt hJ hu
  rw [floerPlaneExtendedOperator_def, ← hi]
  exact isFredholm_floerConformalSobolevExtendedOperator_and_index_eq _ _ ω hf

/-- **The degree of the output of a regular solution in a family.** Under the assumptions of
`TauCeti.SymplecticForm.`
`isFredholm_floerPlaneExtendedOperator_and_index_eq_of_isFloerPlane_comp_neg`, if the
extended operator at a pair `(p₀, u)` with output `x` is surjective, then its index is nonnegative:
`deg x ≤ dim_ℂ F + dim P`. -/
theorem floerDegree_le_finrank_add_finrank_of_isFloerPlane_comp_neg
    (hsurj : Surjective (ω.floerPlaneExtendedOperator K J p₀ u)) :
    floerDegree hHs x ≤ Module.finrank ℂ F + Module.finrank ℝ P := by
  have h := (isFredholm_floerPlaneExtendedOperator_and_index_eq_of_isFloerPlane_comp_neg
    (hHs := hHs) hω hH hB hL hnd hKH hJeq hJc hKs hKt hJ hu).2
  rw [ContinuousLinearMap.index_of_surjective _ hsurj] at h
  omega

end Index

/-- **Rigid Floer planes of a family with a given output are finite in number**, without a bound on
the energy. Let the family `(K_p, J_p)` be smooth in all variables over an open set `O` of
parameters in a finite-dimensional space `P`, with `J_p(z, x)` compatible with `ω = Im ⟪·, ·⟫`. On
the part `s ≤ -T₀` of the end of the negative plane let `K_p` be `H(t) dt` and `J_p` be `J_e(t, x)`,
independent of `p`. Suppose that `B` is compact, that the suspended Hamiltonian vector field of `H`
is globally Lipschitz (`hL`), and that the one-periodic orbits of `H` in `B` are nondegenerate.
Suppose that the family is regular over a compact set `C ⊆ O`: the extended operator at every Floer
plane in `B` for the data at a parameter in `C` is surjective (`hreg`), and so is the linearized
operator of every nonstationary connecting trajectory in `B` for `(H, J_e)` (`hregEnd`).

If `deg x = dim_ℂ F + dim P`, there are only finitely many pairs `(p, u)` of a parameter `p ∈ C` and
a Floer plane `u` in `B` for `(K_p, J_p)` with output `x`. -/
theorem finite_floerPlaneFamilySpace_of_floerDegree_eq {O C : Set P} (hO : IsOpen O)
    (hKH : ∀ p ∈ O, ∀ w x, w ≠ 0 → (negative.endCoord w).re ≤ -T₀ →
      K p w x = H (negative.endCoord w).im x • negative.endAngularForm w)
    (hJeq : ∀ p ∈ O, ∀ ζ : ℝ × ℝ, ζ.1 ≤ -T₀ →
      J p (realChart negative.cylindricalEndLift ζ) = Je ζ.2)
    (hJc : ∀ p ∈ O, ∀ z x, ω.Compatible (J p z x))
    (hKs : ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry (uncurry fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1))
      ((O ×ˢ univ) ×ˢ univ))
    (hKt : ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry (uncurry fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I))
      ((O ×ˢ univ) ×ˢ univ))
    (hJ : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : (P × (ℝ × ℝ)) × F ↦
      (J q.1.1 q.1.2 q.2).toLinearMap.toContinuousLinearMap) ((O ×ˢ univ) ×ˢ univ))
    (hC : IsCompact C) (hCO : C ⊆ O)
    (hreg : ∀ p ∈ C, ∀ y u, ω.IsFloerPlane (K p) (J p) B y u →
      Surjective (ω.floerPlaneExtendedOperator K J p u))
    (hregEnd : ∀ y₀ y₁ v, ω.IsConnectingTrajectory H Je B y₀ y₁ v →
      (∃ s t, v (s, t) ≠ v (0, t)) → Surjective (ω.floerSobolevOperator 2
        (fun w y ↦ (Je w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ H w.2) v))
    (hx : floerDegree hHs x = Module.finrank ℂ F + Module.finrank ℝ P) :
    Finite (ω.floerPlaneFamilySpace K J B C fun t ↦ x.val (-t)) := by
  have hle {n : ℕ} : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  obtain ⟨E, hE⟩ := exists_forall_mem_floerPlanes_family_comp_neg hO hKH hH hB
    (fun p hp z x _ ↦ (hJc p hp z x).tames) hJeq (hKs.of_le (hle (n := 3)))
    (hKt.of_le (hle (n := 3))) (hJ.of_le (hle (n := 2))) hC hCO x.val
  have hfin := finite_floerPlanes_family_negative_of_orbitConleyZehnderIndex_eq hω hO hKH hH hHs hB
    hJeq hL hnd hKs hKt hJ hJc hC hCO (E := E) (fun p hp b u hu ↦ by
      have hp' := hCO hp
      obtain ⟨y, hy⟩ := exists_isFloerPlane_of_mem_floerPlanes_comp_neg (hKH p hp') hH hB
        (hJeq p hp') hL hnd (hJc p hp') (hKs.contDiff_slice hp') (hKt.contDiff_slice hp')
        (hJ.contDiff_slice hp') hu
      exact hreg p hp y u hy) hregEnd (x := x.val) (periodicOrbitsIn.hasDerivAt x) (by
      rw [← intCast_floerDegree hHs hL x (hnd _ (periodicOrbitsIn.periodic x)
        (periodicOrbitsIn.hasDerivAt x) (periodicOrbitsIn.apply_mem x)), hx]
      push_cast
      rfl)
  exact (hfin.preimage (f := Prod.map id fun u : C(ℝ × ℝ, F) ↦ (u : ℝ × ℝ → F))
    (injective_id.prodMap DFunLike.coe_injective).injOn).subset fun q hq ↦ by
      obtain ⟨hp, hq⟩ := mem_floerPlaneFamilySpace.1 hq
      have hu := mem_floerPlaneSpace.1 hq
      exact ⟨hp, hE _ hp _ hu, tendstoUniformly_comp_realChart_negative_iff.2 hu.tendstoUniformly⟩

end Complex

end TauCeti.SymplecticForm
