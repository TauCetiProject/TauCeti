/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.ContDiffMapSupportedIn
public import TauCeti.Geometry.Symplectic.Floer.Plane.Compactness.PrescribedAction
public import TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev.ExtendedOperator
import Mathlib.Analysis.InnerProductSpace.Convex
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Complex.EquivRealProd
import TauCeti.Data.ENNReal.Inv
import TauCeti.Geometry.Symplectic.Floer.Plane.Compactness.SobolevConvergence
import TauCeti.Geometry.Symplectic.Floer.Plane.Compactness.SobolevConvergence.SameEnds
import TauCeti.Geometry.Symplectic.Floer.Plane.ConleyZehnder.ExtendedOperator
import TauCeti.Geometry.Symplectic.Floer.Plane.ConleyZehnder.FiniteEnergy
import TauCeti.Geometry.Symplectic.Floer.Plane.End.CompactSupport
import TauCeti.Geometry.Symplectic.Floer.Plane.End.Data
import TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev.Exhaustion
import TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev.FloerPlanes
import TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev.W1p
import TauCeti.Geometry.Symplectic.Floer.Plane.Truncation
import TauCeti.Geometry.Symplectic.Floer.Transversality.Conformal.Ends

/-!
# Regular families of data on the plane

Let `F` be a finite-dimensional complex inner product space with the symplectic form
`ω = Im ⟪·, ·⟫`, and let `(K_p, J_p)` be a smooth family of data on the plane `ℂ`, for `p` in an
open subset `O` of a finite-dimensional space `P`: perturbations `K_p` and almost complex structures
`J_p(z, x)` compatible with `ω`, with the same end for all `p`. On the end `K_p` is `H(t) dt` for a
one-periodic Hamiltonian `H`, whose suspended Hamiltonian vector field is assumed to be globally
Lipschitz. Let `B ⊆ F` be a compact set in which all one-periodic orbits of `H` are nondegenerate.

The data at a parameter `p` are regular for `B` if the linearized operator
`D_{p,u} : W^{1,2}(ℂ) → L²(ℂ)` is onto for every Floer plane `u` in `B` for these data. The family
is regular for `B` if at every pair of a parameter `p ∈ O` and a Floer plane `u` in `B` for the data
at `p` the extended operator `(ξ, μ) ↦ D_{p,u} ξ + S μ : W^{1,2}(ℂ) × P → L²(ℂ)` is onto. This file
proves that a family becomes regular after an arbitrarily small perturbation, which may be required
to vanish at parameters where the data are already regular. So two regular choices of data that are
joined by a path of data are joined by a regular path. Such paths are used to compare the cycles
representing the unit of Floer homology.

## Main results

* `TauCeti.SymplecticForm.frequently_nhds_zero_forall_surjective_floerPlaneExtendedOperator`: let
  `C ⊆ ℂ × F` be a compact set whose interior contains `{z₀} × B` for some `z₀`, and let `χ` be a
  smooth function on `O` such that the data at every zero of `χ` are regular. Arbitrarily close to
  `0` in the `C^∞` topology there are functions `h` supported in `C` for which the family
  `(K_p + χ(p) h ds, J_p)` is regular. One `h` serves for all parameters, all end orbits, all
  energies and all indices.

The perturbed families have the same end beyond a height that does not depend on `h` or on the
parameter, by `exists_forall_add_perturbationOfComponents_eq_smul_endAngularForm_and_contDiffOn`, in
the namespace `TauCeti.Floer.PSSPlane`.

**The proof.** The Sard–Smale theorem for conformal Floer solutions on a domain with ends
(`TauCeti.Geometry.Symplectic.Floer.Transversality.Conformal.Ends`) treats finitely or countably
many classes of solutions, such that two solutions in one class are at finite `W^{1,q}` distance,
`q > 2`, and the index is bounded on each class. Here a class consists of the Floer planes that
converge to a given orbit in `B`: two of them are exponentially close along the end, and the index
of the linearized operator depends only on the orbit. The extended operator is onto on `W^{1,q}` if
and only if it is onto on `W^{1,2}`.

The corresponding result for the pair of pants is in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Transversality.Family`.

## References

* A. Floer, H. Hofer and D. Salamon, *Transversality in elliptic Morse theory for the symplectic
  action*, Duke Math. J. 80 (1995), 251–292, on generic regularity by Hamiltonian perturbations.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 3.1, Section 3.2 and Section 8.3.
* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  moduli spaces of PSS planes.
-/

public section

noncomputable section

open Filter Set Function Topology MeasureTheory TopologicalSpace
open TauCeti.Complex (realChart)
open TauCeti.ConformalSobolev TauCeti.Floer TauCeti.Floer.PSSPlane
open scoped ENNReal NNReal Manifold Distributions

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

namespace TauCeti.SymplecticForm

attribute [local instance] InnerProductSpace.complexToReal

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {ω : SymplecticForm F} {H : ℝ → F → ℝ} {T₀ T₁ : ℝ} {Je : ℝ → F → AlmostComplexStructure F}
  {B : Set F} {L : ℝ≥0}

/-! ### Floer planes for one datum -/

section Solutions

variable {K₁ K₂ : ℂ → F → ℂ →L[ℝ] ℝ} {J J₂ : ℝ × ℝ → F → AlmostComplexStructure F}

variable
  (hH : Periodic H 1) (hB : IsCompact B)
  (hJeq : ∀ ζ : ℝ × ℝ, T₁ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
  (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
  (hnd : ∀ y : ℝ → F, Periodic y 1 →
    (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ B) →
    IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
  (hJ : ContDiff ℝ (⊤ : ℕ∞)
    (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
  (hJc : ∀ z x, ω.Compatible (J z x))
  (hKH₁ : ∀ w x, w ≠ 0 → T₁ ≤ (positive.endCoord w).re →
    K₁ w x = H (positive.endCoord w).im x • positive.endAngularForm w)
  (hKs₁ : ContDiff ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K₁ (Complex.equivRealProdCLM.symm z) x 1))
  (hKt₁ : ContDiff ℝ (⊤ : ℕ∞)
    (uncurry fun z x ↦ K₁ (Complex.equivRealProdCLM.symm z) x Complex.I))

include hH hB hJeq hL hnd hJ hJc hKH₁ hKs₁ hKt₁

/-- A Floer plane `u` in `B` for the data `(J, K₁)` is a conformal Floer solution of these data at
finite `W^{1,p}` distance from a Floer plane `w` for a second datum `(J₂, K₂)` with the same end and
the same end orbit. -/
private theorem isConformalFloerSolution_of_mem_floerPlanes
    (hJeq₂ : ∀ ζ : ℝ × ℝ, T₁ ≤ ζ.1 → J₂ (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    (hJ₂ : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × F ↦ (J₂ p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hKH₂ : ∀ w x, w ≠ 0 → T₁ ≤ (positive.endCoord w).re →
      K₂ w x = H (positive.endCoord w).im x • positive.endAngularForm w)
    (hKs₂ : ContDiff ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K₂ (Complex.equivRealProdCLM.symm z) x 1))
    (hKt₂ : ContDiff ℝ (⊤ : ℕ∞)
      (uncurry fun z x ↦ K₂ (Complex.equivRealProdCLM.symm z) x Complex.I))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ∞) {E E' a a' : ℝ} {u w : ℝ × ℝ → F}
    (hu : u ∈ ω.floerPlanes K₁ J H B E a) (hw : w ∈ ω.floerPlanes K₂ J₂ H B E' a') {y : ℝ → F}
    (huy : ∀ t, Tendsto (fun s ↦ (u ∘ realChart positive.cylindricalEndLift) (s, t)) atTop
      (𝓝 (y t)))
    (hwy : ∀ t, Tendsto (fun s ↦ (w ∘ realChart positive.cylindricalEndLift) (s, t)) atTop
      (𝓝 (y t))) :
    ω.IsConformalFloerSolution univ cylindricalWeight p
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ K₁ (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K₁ (Complex.equivRealProdCLM.symm z) x Complex.I) w u := by
  have hle : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.2 le_top
  have hu₂ := (contDiff_of_mem_floerPlanes (hKs₁.of_le (by simp)) (hKt₁.of_le (by simp)) hJ
    hu).of_le hle
  have hw₂ := (contDiff_of_mem_floerPlanes (hKs₂.of_le (by simp)) (hKt₂.of_le (by simp)) hJ₂
    hw).of_le hle
  have hJet (t) (x) (_ : x ∈ B) : ω.Tames (Je t x) :=
    ω.tames_endStructure_of_eq (fun z ↦ (hJc z x).tames) hJeq t
  have hj := memLp_orthonormalJet_sub_of_mem_floerPlanes hKH₁ hKH₂ hH hB hJet hJeq hJeq₂ hL hnd
    hKs₁ hKt₁ hKs₂ hKt₂ hJ hJ₂ hpt hu hw huy hwy
  obtain ⟨C, hC⟩ := exists_forall_norm_inv_sqrt_cylindricalWeight_smul_fderiv_le_of_mem_floerPlanes
    hKH₁ hH hB hJet hJeq hL hnd hKs₁ hKt₁ hJ hu
  exact
    { contDiffAt := fun _ _ ↦ hu₂.contDiffAt
      exists_ae_eq_orthonormalJet :=
        ⟨⟨_, toLp_orthonormalJet_mem_W1p hpt (hu₂.sub hw₂) hj⟩, hj.coeFn_toLp⟩
      exists_bound := ⟨C, fun z _ ↦ (ContinuousLinearMap.le_opNorm
        ((√(cylindricalWeight z))⁻¹ • fderiv ℝ u z) (0, 1)).trans (by simpa using hC z)⟩
      floerOperator_eq_zero := fun z _ ↦ (ω.floerOperator_eq_zero_iff J _ _ u z).2
        (isComplexLinearMap_of_mem_floerPlanes hu z) }

/-- Along the end, a Floer plane converges to a one-periodic orbit in `B`. -/
private theorem exists_periodicOrbitsIn_forall_tendsto_of_mem_floerPlanes {E a : ℝ}
    {u : ℝ × ℝ → F} (hu : u ∈ ω.floerPlanes K₁ J H B E a) :
    ∃ y : ω.periodicOrbitsIn H B, ∀ t,
      Tendsto (fun s ↦ (u ∘ realChart positive.cylindricalEndLift) (s, t)) atTop
        (𝓝 (y.val t)) := by
  obtain ⟨y, hyp, hyd, hyB, -, κ, hκ, C, hC⟩ :=
    exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp_of_mem_floerPlanes hKH₁ hH hB
      (fun t x _ ↦ ω.tames_endStructure_of_eq (fun z ↦ (hJc z x).tames) hJeq t) hJeq hL hnd hKs₁
      hKt₁ hJ hu
  refine ⟨⟨y, mem_periodicOrbitsIn.2 ⟨hyp, hyd, hyB⟩⟩, fun t ↦ tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _)
      (hC.mono fun s hs ↦ (le_add_of_nonneg_right (norm_nonneg _)).trans (hs t)) ?_)⟩
  simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.const_mul_atTop hκ)).const_mul C

end Solutions

/-! ### Families of data -/

section Families

variable {O : Set P} {K : P → ℂ → F → ℂ →L[ℝ] ℝ}
  {J : P → ℝ × ℝ → F → AlmostComplexStructure F}
  (hω : ∀ v w, ω v w = (inner ℂ v w).im) (hO : IsOpen O)
  (hKH : ∀ p ∈ O, ∀ w x, w ≠ 0 → T₀ ≤ (positive.endCoord w).re →
    K p w x = H (positive.endCoord w).im x • positive.endAngularForm w)
  (hH : Periodic H 1) (hB : IsCompact B)
  (hJeq : ∀ p ∈ O, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 →
    J p (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
  (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
  (hnd : ∀ y : ℝ → F, Periodic y 1 →
    (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ B) →
    IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
  (hKs : ContDiffOn ℝ (⊤ : ℕ∞)
    (uncurry (uncurry fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1))
    ((O ×ˢ univ) ×ˢ univ))
  (hKt : ContDiffOn ℝ (⊤ : ℕ∞)
    (uncurry (uncurry fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I))
    ((O ×ˢ univ) ×ˢ univ))
  (hJ : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : (P × (ℝ × ℝ)) × F ↦
    (J q.1.1 q.1.2 q.2).toLinearMap.toContinuousLinearMap) ((O ×ˢ univ) ×ˢ univ))
  (hJc : ∀ p ∈ O, ∀ z x, ω.Compatible (J p z x))
include hω hO hKH hH hB hJeq hL hnd hKs hKt hJ hJc

/-- The linearized operator on `W^{1,q}` of a Floer plane in `B` is Fredholm, with an index that is
bounded by a number depending on the end orbit only, and the extended operator is onto on `W^{1,q}`
if and only if it is onto on `W^{1,2}`. -/
private theorem isFredholm_and_index_add_le_and_surjective_iff_of_mem_floerPlanes
    (hHs : ContDiff ℝ 2 (uncurry H)) {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 2 ≤ q) (hqt : q ≠ ∞) {p : P}
    (hp : p ∈ O) {E a : ℝ} {u : ℝ × ℝ → F} (hu : u ∈ ω.floerPlanes (K p) (J p) H B E a)
    (y : ω.periodicOrbitsIn H B)
    (huy : ∀ t, Tendsto (fun s ↦ (u ∘ realChart positive.cylindricalEndLift) (s, t)) atTop
      (𝓝 (y.val t))) :
    (ω.floerConformalW1pOperator univ cylindricalWeight q
        (fun z y ↦ (J p z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I) u).IsFredholm ∧
      (ω.floerConformalW1pOperator univ cylindricalWeight q
        (fun z y ↦ (J p z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I) u).index +
          Module.finrank ℝ P ≤
        (⌈(Module.finrank ℂ F : ℝ) +
          ω.orbitConleyZehnderIndex hHs (periodicOrbitsIn.continuous y) +
            Module.finrank ℝ P⌉₊ : ℤ) ∧
      (Surjective (ω.floerConformalExtendedOperator univ cylindricalWeight q
          (fun p z y ↦ (J p z y).toLinearMap.toContinuousLinearMap)
          (fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1)
          (fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I) u p) ↔
        Surjective (ω.floerPlaneExtendedOperator K J p u)) := by
  have hKs' := hKs.contDiff_slice hp
  have hKt' := hKt.contDiff_slice hp
  have hJ' := hJ.contDiff_slice hp
  have hJet (t) (x) (_ : x ∈ B) : ω.Tames (Je t x) :=
    ω.tames_endStructure_of_eq (fun z ↦ (hJc p hp z x).tames) (hJeq p hp) t
  obtain ⟨hf₂, hi₂⟩ :=
    isFredholm_and_index_eq_finrank_add_orbitConleyZehnderIndex_of_mem_floerPlanes hω (hKH p hp) hH
      hHs hB (hJeq p hp) hL hnd (hKs'.of_le (by simp)) (hKt'.of_le (by simp)) (hJ'.of_le (by simp))
      (hJc p hp) hu (periodicOrbitsIn.continuous y) huy
  obtain ⟨hf, hi⟩ := isFredholm_floerConformalW1pOperator_and_index_eq_of_mem_floerPlanes (hKH p hp)
    hH hB hJet (hJeq p hp) hL hnd hKs' hKt' hJ' hu hq hqt hf₂
  refine ⟨hf, (Int.cast_le (R := ℝ)).1 ?_,
    surjective_floerConformalExtendedOperator_iff_of_mem_floerPlanes hO hp hKH hH hB hJet hJeq hL
      hnd hKs hKt hJ hu hq hqt hf₂⟩
  rw [hi]
  push_cast
  rw [hi₂]
  exact Nat.le_ceil _

variable [FiniteDimensional ℝ P] {χ : P → ℝ} (hχ : ContDiffOn ℝ (⊤ : ℕ∞) χ O)
  {C : Compacts ((ℝ × ℝ) × F)} {z₀ : ℝ × ℝ}
  (hC : ∀ y ∈ B, (z₀, y) ∈ interior (C : Set ((ℝ × ℝ) × F)))
include hχ hC

/-- The density of regular families at the parameters where the cutoff `χ` does not vanish, for the
extended operators on `W^{1,4}`. The perturbed families `K_h = K + χ h ds` have the same end as `K`
beyond the height `T₀`. -/
private theorem frequently_nhds_zero_forall_surjective_four_of_ne_zero
    (hOne : O.Nonempty) (hHs : ContDiff ℝ (⊤ : ℕ∞) (uncurry H))
    {Kh : 𝓓_{C}((ℝ × ℝ) × F, ℝ) → P → ℂ → F → ℂ →L[ℝ] ℝ}
    (hKh₁ : ∀ h, (fun p z x ↦ Kh h p (Complex.equivRealProdCLM.symm z) x 1) =
      fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1 + χ p * h (z, x))
    (hKhI : ∀ h, (fun p z x ↦ Kh h p (Complex.equivRealProdCLM.symm z) x Complex.I) =
      fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I)
    (hKHh : ∀ h, ∀ p ∈ O, ∀ w x, w ≠ 0 → T₀ ≤ (positive.endCoord w).re →
      Kh h p w x = H (positive.endCoord w).im x • positive.endAngularForm w)
    (hKsh : ∀ h, ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry (uncurry fun p z x ↦ Kh h p (Complex.equivRealProdCLM.symm z) x 1))
      ((O ×ˢ univ) ×ˢ univ))
    (hKth : ∀ h, ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry (uncurry fun p z x ↦ Kh h p (Complex.equivRealProdCLM.symm z) x Complex.I))
      ((O ×ˢ univ) ×ˢ univ)) :
    ∃ᶠ h in 𝓝 (0 : 𝓓_{C}((ℝ × ℝ) × F, ℝ)), ∀ p ∈ O, χ p ≠ 0 → ∀ E a,
      ∀ u ∈ ω.floerPlanes (Kh h p) (J p) H B E a, ∀ y : ω.periodicOrbitsIn H B,
        (∀ t, Tendsto (fun s ↦ (u ∘ realChart positive.cylindricalEndLift) (s, t)) atTop
          (𝓝 (y.val t))) →
        Surjective (ω.floerConformalExtendedOperator univ cylindricalWeight 4
          (fun p z y ↦ (J p z y).toLinearMap.toContinuousLinearMap)
          (fun p z x ↦ Kh h p (Complex.equivRealProdCLM.symm z) x 1)
          (fun p z x ↦ Kh h p (Complex.equivRealProdCLM.symm z) x Complex.I) u p) := by
  obtain ⟨p₀, hp₀⟩ := hOne
  -- The classes of solutions are given by the end orbits.
  have := (ω.finite_periodicOrbitsIn hL hB hnd).to_subtype
  have h4 : (4 : ℝ≥0∞) ≠ ∞ := ENNReal.ofNat_ne_top
  have hHs₂ := hHs.of_le (show (2 : WithTop ℕ∞) ≤ _ from WithTop.coe_le_coe.2 le_top)
  refine (frequently_nhds_zero_forall_surjective_floerConformalExtendedOperator_of_classes
    (ω := ω) (ι := Unit) (S := fun h p (y : ω.periodicOrbitsIn H B) ↦
      {u | (∃ E a, u ∈ ω.floerPlanes (Kh h p) (J p) H B E a) ∧
        ∀ t, Tendsto (fun s ↦ (u ∘ realChart positive.cylindricalEndLift) (s, t)) atTop
          (𝓝 (y.val t))})
    (J := fun p z y ↦ (J p z y).toLinearMap.toContinuousLinearMap) (H := fun _ ↦ H)
    (Je := fun _ t y ↦ (Je t y).toLinearMap.toContinuousLinearMap)
    (n := fun y ↦ ⌈(Module.finrank ℂ F : ℝ) +
      ω.orbitConleyZehnderIndex hHs₂ (periodicOrbitsIn.continuous y) + Module.finrank ℝ P⌉₊)
    (p := 4) hO hχ (fun q _ ↦ ⟨mem_univ _, mem_univ _⟩) hasBoundedGeometry_cylindricalWeight
    contDiff_cylindricalWeight.contDiffOn isPreconnected_univ (by simp) (by norm_num) h4 hJ hKs hKt
    (fun p _ z _ y ↦ (J p z y).toContinuousLinearMap_mul_self)
    (isCompact_setOf_norm_equivRealProdCLM_symm_le (Real.exp (2 * Real.pi * max T₀ 2)))
    (subset_univ _) (fun _ ↦ hHs) (fun _ ↦ (contDiff_and_periodic_endData (hKH p₀ hp₀) hH
      (hJeq p₀ hp₀) (hKs.contDiff_slice hp₀) (hKt.contDiff_slice hp₀) (hJ.contDiff_slice hp₀)).2.1)
    (fun z _ hz ↦ ⟨(), ?_⟩) hB (mem_univ z₀) hC
    (fun h p _ y u hu z _ ↦ apply_mem_of_mem_floerPlanes hu.1.choose_spec.choose_spec z)
    (fun h h' p hp p' hp' y u ⟨⟨E, a, hu⟩, huy⟩ w ⟨⟨E', a', hw⟩, hwy⟩ ↦ ?_)
    fun h p hp y u ⟨⟨E, a, hu⟩, huy⟩ ↦ ?_).mono fun h hh p hp hχp E a u hu y huy ↦ ?_
  · obtain ⟨t, ht, a, b, ha, hb, h⟩ := exists_forall_planeFamily_eq_mul_of_exp_lt_norm hKH hH
      (J := fun p z y ↦ (J p z y).toLinearMap.toContinuousLinearMap)
      (Je := fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap) (fun p hp ζ hζ ↦
        congrArg (fun A y ↦ (A y).toLinearMap.toContinuousLinearMap) (hJeq p hp ζ hζ))
      (not_le.1 hz)
    exact ⟨t, ht, t, ht, a, b, ha, hb, h⟩
  · rw [← congrFun (hKh₁ h) p, ← congrFun (hKhI h) p]
    exact isConformalFloerSolution_of_mem_floerPlanes hH hB (hJeq p hp) hL hnd
      (hJ.contDiff_slice hp) (hJc p hp) (hKHh h p hp) ((hKsh h).contDiff_slice hp)
      ((hKth h).contDiff_slice hp) (hJeq p' hp') (hJ.contDiff_slice hp') (hKHh h' p' hp')
      ((hKsh h').contDiff_slice hp') ((hKth h').contDiff_slice hp') h4 hu hw huy hwy
  · rw [← congrFun (hKh₁ h) p, ← congrFun (hKhI h) p]
    have h := isFredholm_and_index_add_le_and_surjective_iff_of_mem_floerPlanes hω hO (hKHh h) hH hB
      hJeq hL hnd (hKsh h) (hKth h) hJ hJc hHs₂ (q := 4) (by norm_num) h4 hp hu y huy
    exact ⟨h.1, h.2.1⟩
  · rw [hKh₁ h, hKhI h]
    exact hh p hp hχp y u ⟨⟨E, a, hu⟩, huy⟩

/-- The density of regular families at the parameters where the cutoff `χ` does not vanish. -/
private theorem frequently_nhds_zero_forall_surjective_floerPlaneExtendedOperator_of_ne_zero :
    ∃ᶠ h in 𝓝 (0 : 𝓓_{C}((ℝ × ℝ) × F, ℝ)), ∀ p ∈ O, χ p ≠ 0 → ∀ E a, ∀ u ∈ ω.floerPlanes
      (fun w x ↦ K p w x + perturbationOfComponents (fun z x ↦ χ p * h (z, x)) 0 w x) (J p) H B E a,
        Surjective (ω.floerPlaneExtendedOperator
          (fun p w x ↦ K p w x + perturbationOfComponents (fun z x ↦ χ p * h (z, x)) 0 w x)
          J p u) := by
  obtain rfl | ⟨p₀, hp₀⟩ := O.eq_empty_or_nonempty
  · simp
  obtain ⟨T₁, hT, hT₁⟩ :=
    positive.exists_forall_add_perturbationOfComponents_eq_smul_endAngularForm_and_contDiffOn
      (by simpa using hKH) hKs hKt hχ C
  let Kh (h : 𝓓_{C}((ℝ × ℝ) × F, ℝ)) : P → ℂ → F → ℂ →L[ℝ] ℝ := fun p w x ↦
    K p w x + perturbationOfComponents (fun z x ↦ χ p * h (z, x)) 0 w x
  choose hKHh hKsh hKth using fun h ↦ hT₁ h (Kh h) fun _ _ _ ↦ rfl
  simp only [endSign_positive, one_mul] at hKHh
  have hJeq₁ (p) (hp : p ∈ O) (ζ : ℝ × ℝ) (hζ : T₁ ≤ ζ.1) := hJeq p hp ζ (hT.trans hζ)
  have hHs := contDiff_uncurry_of_forall_eq_smul_endAngularForm (p := positive) (T₀ := T₁)
    (by simpa using hKHh 0 p₀ hp₀) hH ((hKsh 0).contDiff_slice hp₀) ((hKth 0).contDiff_slice hp₀)
  refine (frequently_nhds_zero_forall_surjective_four_of_ne_zero hω hO
    (fun p hp w x hw hs ↦ hKH p hp w x hw (hT.trans hs)) hH hB hJeq₁ hL hnd hKs hKt hJ hJc hχ hC
    ⟨p₀, hp₀⟩ hHs (Kh := Kh) (fun h ↦ by funext p z x; simp [Kh])
    (fun h ↦ by funext p z x; simp [Kh]) hKHh hKsh hKth).mono fun h hh p hp hχp E a u hu ↦ ?_
  obtain ⟨y, huy⟩ := exists_periodicOrbitsIn_forall_tendsto_of_mem_floerPlanes hH hB
    (hJeq₁ p hp) hL hnd (hJ.contDiff_slice hp) (hJc p hp) (hKHh h p hp)
    ((hKsh h).contDiff_slice hp) ((hKth h).contDiff_slice hp) hu
  exact (isFredholm_and_index_add_le_and_surjective_iff_of_mem_floerPlanes hω hO (hKHh h) hH hB
    hJeq₁ hL hnd (hKsh h) (hKth h) hJ hJc (hHs.of_le (WithTop.coe_le_coe.2 le_top)) (q := 4)
    (by norm_num) ENNReal.ofNat_ne_top hp hu y huy).2.2.1 (hh p hp hχp E a u hu y huy)

/-- **Regular families of data on the plane exist arbitrarily close to given families.** Let
`(K_p, J_p)` be a smooth family of data on the plane, for `p` in an open subset `O` of a
finite-dimensional space `P`, with the same end for all `p`: beyond the height `T₀` the perturbation
`K_p` is `H(t) dt`, for a one-periodic Hamiltonian `H` on a complex inner product space `F` with
`ω = Im ⟪·, ·⟫`, and the almost complex structures `J_p(z, x)`, which are compatible with `ω`, are
`J_e(t, x)` in the end lift of the positive plane. Suppose that the suspended Hamiltonian vector
field of `H` is globally Lipschitz, and that the one-periodic orbits of `H` in the compact set `B`
are nondegenerate.

Let `C ⊆ ℂ × F` be a compact set whose interior contains `{z₀} × B` for a point `z₀`, and let `χ` be
a smooth function on `O`. Suppose that the data are regular at the parameters where `χ` vanishes:
there the linearized operator `D_u` on `W^{1,2}` of every Floer plane `u` in `B` is onto. Then every
neighbourhood of `0` in the space of smooth functions supported in `C`, for the `C^∞` topology,
contains an `h` such that the family `(K_p + χ(p) h ds, J_p)` is regular: for every `p ∈ O` and
every Floer plane `u` in `B` for the data at `p`, of any energy, with any action at the end and of
any index, the extended operator `(ξ, μ) ↦ D_{p,u} ξ + S μ` is onto. The data at the zeros of `χ`
are not changed. -/
theorem frequently_nhds_zero_forall_surjective_floerPlaneExtendedOperator
    (hreg : ∀ p ∈ O, χ p = 0 → ∀ E a, ∀ u ∈ ω.floerPlanes (K p) (J p) H B E a,
      Surjective (ω.floerConformalSobolevOperator univ cylindricalWeight
        (fun z y ↦ (J p z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I) u)) :
    ∃ᶠ h in 𝓝 (0 : 𝓓_{C}((ℝ × ℝ) × F, ℝ)), ∀ p ∈ O, ∀ E a, ∀ u ∈ ω.floerPlanes
      (fun w x ↦ K p w x + perturbationOfComponents (fun z x ↦ χ p * h (z, x)) 0 w x) (J p) H B E a,
        Surjective (ω.floerPlaneExtendedOperator
          (fun p w x ↦ K p w x + perturbationOfComponents (fun z x ↦ χ p * h (z, x)) 0 w x)
          J p u) := by
  refine (frequently_nhds_zero_forall_surjective_floerPlaneExtendedOperator_of_ne_zero hω hO hKH hH
    hB hJeq hL hnd hKs hKt hJ hJc hχ hC).mono fun h hh p hp E a u hu ↦ ?_
  by_cases hχp : χ p = 0
  · have h0 : (fun w x ↦ K p w x + perturbationOfComponents (fun z x ↦ χ p * h (z, x)) 0 w x) =
        K p := by
      ext w x : 2
      rw [perturbationOfComponents_eq (L := 0) (by simp [hχp]) (by simp), add_zero]
    rw [floerPlaneExtendedOperator_def]
    refine ω.surjective_floerConformalSobolevExtendedOperator_of_surjective ?_
    simp only [congrFun₂ h0]
    exact hreg p hp hχp E a u (by rwa [h0] at hu)
  · exact hh p hp hχp E a u hu

end Families

end TauCeti.SymplecticForm
