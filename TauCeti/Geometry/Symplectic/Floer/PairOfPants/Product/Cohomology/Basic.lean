/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Product.Homotopy
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Cohomology
import TauCeti.Algebra.CharP.NegOnePow

/-!
# The pair-of-pants product on mod-two Floer cohomology

Let `(V, ω)` be a symplectic vector space of dimension `2n`, with Hamiltonians `H_0`, `H_1` and
`H_∞` at the three ends of the pair of pants `S = ℂ ∖ {0, 1}`. The mod-two pair-of-pants product
`m = TauCeti.SymplecticForm.pairOfPantsProduct` is a bilinear map on chains on the one-periodic
orbits in a set `B`. This file passes to Floer cohomology
(`TauCeti.SymplecticForm.floerCohomology`), where chains on the orbits of degree `n - i` have
cochain degree `i`.

* **Degree.** The product has cochain degree zero
  (`TauCeti.SymplecticForm.pairOfPantsProduct_mem_floerCochainGrading`).
* **The product.** If `m` satisfies the Leibniz rule `∂ m(a, b) = m(∂a, b) + m(a, ∂b)`, it induces
  bilinear maps `HF^i(H_0) × HF^j(H_1) → HF^{i + j}(H_∞)`, the product
  `TauCeti.SymplecticForm.pairOfPantsCohomologyProduct`, computed on representing cocycles. The
  Leibniz rule is a hypothesis of the definition. For regular data that satisfy an a priori bound it
  is the theorem `TauCeti.SymplecticForm.floerMatrix_mulVec_pairOfPantsProduct`. If the Floer
  differentials vanish, it holds for trivial reasons
  (`TauCeti.SymplecticForm.floerMatrix_mulVec_pairOfPantsProduct_of_floerMatrix_eq_zero`).
* **Dependence on the data.** Let two data on `S` with the same ends be joined by a regular path of
  such data. If the numbers of boundary points of the path
  (`TauCeti.SymplecticForm.pairOfPantsHomotopyBoundaryCount`) are even, the two products on
  cohomology are equal
  (`TauCeti.SymplecticForm.pairOfPantsCohomologyProduct_eq_of_even`). The evenness is a hypothesis;
  it is not proved here.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the operations on Floer cohomology and their independence of the data.
* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  pair-of-pants product on Floer cohomology.
-/

public section

noncomputable section

open Function Matrix Set TauCeti.ThricePuncturedSphere
open TauCeti.ThricePuncturedSphere.Puncture TauCeti.Floer
open scoped NNReal Manifold

namespace TauCeti.SymplecticForm

section Product

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {H : Puncture → ℝ → V → ℝ} {B : Set V}
  {hH : ∀ r, ContDiff ℝ 2 (uncurry (H r))}
  [Fintype (ω.periodicOrbitsIn (H zero) B)] [Fintype (ω.periodicOrbitsIn (H one) B)]
  {i j k : ℤ} {a : ω.periodicOrbitsIn (H zero) B → ZMod 2}
  {b : ω.periodicOrbitsIn (H one) B → ZMod 2}

/-- **The degree of an operation given by a matrix of counts.** The bilinear map with the matrix
`TauCeti.SymplecticForm.productCountMatrix` of counts in the degrees `deg x + deg y = deg z + d` has
cochain degree `d - n`, where `n` is half the dimension of `V`. -/
theorem mulVecLin₂_productCountMatrix_mem_floerCochainGrading {d : ℤ}
    {N : ω.periodicOrbitsIn (H zero) B → ω.periodicOrbitsIn (H one) B →
      ω.periodicOrbitsIn (H inf) B → ℕ}
    (ha : a ∈ floerCochainGrading B (hH zero) i) (hb : b ∈ floerCochainGrading B (hH one) j) :
    (productCountMatrix hH d N).mulVecLin₂ a b ∈
      floerCochainGrading B (hH inf) (i + j + d - (Module.finrank ℝ V / 2 : ℕ)) := by
  rw [mem_floerCochainGrading] at ha hb ⊢
  intro z hz
  rw [mulVecLin₂_apply, mulVec_apply_eq_sum] at hz
  obtain ⟨⟨x, y⟩, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
  have h₁ := floerDegree_add_floerDegree_eq_of_productCountMatrix_ne_zero (left_ne_zero_of_mul h)
  have hx := ha x (left_ne_zero_of_mul (right_ne_zero_of_mul h))
  have hy := hb y (right_ne_zero_of_mul (right_ne_zero_of_mul h))
  omega

/-- **The pair-of-pants product has cochain degree zero.** -/
theorem pairOfPantsProduct_mem_floerCochainGrading {K : ℂ → V → ℂ →L[ℝ] ℝ}
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {φ : Puncture → ℝ × ℝ → ℝ × ℝ}
    (ha : a ∈ floerCochainGrading B (hH zero) i) (hb : b ∈ floerCochainGrading B (hH one) j) :
    ω.pairOfPantsProduct K J φ B hH a b ∈ floerCochainGrading B (hH inf) (i + j) := by
  rw [pairOfPantsProduct_def, pairOfPantsMatrix_def]
  simpa only [add_sub_cancel_right] using
    mulVecLin₂_productCountMatrix_mem_floerCochainGrading (d := (Module.finrank ℝ V / 2 : ℕ))
      (N := ω.pairOfPantsCount K J φ) ha hb

/-- **The operation of a family of data has cochain degree `-dim P`**, for `P` the space of
parameters. -/
theorem pairOfPantsFamilyProduct_mem_floerCochainGrading {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] {K : P → ℂ → V → ℂ →L[ℝ] ℝ} {J : P → ℝ × ℝ → V → AlmostComplexStructure V}
    {C : Set P} (ha : a ∈ floerCochainGrading B (hH zero) i)
    (hb : b ∈ floerCochainGrading B (hH one) j) :
    ω.pairOfPantsFamilyProduct K J B C hH a b ∈
      floerCochainGrading B (hH inf) (i + j - Module.finrank ℝ P) := by
  rw [pairOfPantsFamilyProduct_def, pairOfPantsFamilyMatrix_def]
  convert mulVecLin₂_productCountMatrix_mem_floerCochainGrading ha hb using 2
  ring

variable {K : ℂ → V → ℂ →L[ℝ] ℝ} {J : ℝ × ℝ → V → AlmostComplexStructure V}
  {φ : Puncture → ℝ × ℝ → ℝ × ℝ}

/-- The degree of the product, in the form which `LinearMap.cohomologyProduct` expects. -/
private theorem pairOfPantsProduct_mem_add_zero {i j : ℤ}
    {a : ω.periodicOrbitsIn (H zero) B → ZMod 2} {b : ω.periodicOrbitsIn (H one) B → ZMod 2}
    (ha : a ∈ floerCochainGrading B (hH zero) i) (hb : b ∈ floerCochainGrading B (hH one) j) :
    ω.pairOfPantsProduct K J φ B hH a b ∈ floerCochainGrading B (hH inf) (i + j + 0) :=
  (add_zero (i + j)).symm ▸ pairOfPantsProduct_mem_floerCochainGrading ha hb

variable [Fintype (ω.periodicOrbitsIn (H inf) B)]
  {Je : Puncture → ℝ → V → AlmostComplexStructure V}

/-- **The Leibniz rule for vanishing differentials.** If the Floer matrices of the three ends
vanish, the pair-of-pants product satisfies the Leibniz rule, as both sides are zero. -/
theorem floerMatrix_mulVec_pairOfPantsProduct_of_floerMatrix_eq_zero
    (h : ∀ r, ω.floerMatrix (Je r) B (hH r) = 0)
    (a : ω.periodicOrbitsIn (H zero) B → ZMod 2) (b : ω.periodicOrbitsIn (H one) B → ZMod 2) :
    ω.floerMatrix (Je inf) B (hH inf) *ᵥ ω.pairOfPantsProduct K J φ B hH a b =
      ω.pairOfPantsProduct K J φ B hH (ω.floerMatrix (Je zero) B (hH zero) *ᵥ a) b +
        ω.pairOfPantsProduct K J φ B hH a (ω.floerMatrix (Je one) B (hH one) *ᵥ b) := by
  simp only [h, zero_mulVec, map_zero, LinearMap.zero_apply, add_zero]

variable
  (hL : ∀ a b, ω.floerMatrix (Je inf) B (hH inf) *ᵥ ω.pairOfPantsProduct K J φ B hH a b =
    ω.pairOfPantsProduct K J φ B hH (ω.floerMatrix (Je zero) B (hH zero) *ᵥ a) b +
      ω.pairOfPantsProduct K J φ B hH a (ω.floerMatrix (Je one) B (hH one) *ᵥ b))

include hL in
/-- The Leibniz rule, in the form which `LinearMap.cohomologyProduct` expects: the sign is `1`
modulo two. -/
private theorem mulVecLin_pairOfPantsProduct {i : ℤ} {a : ω.periodicOrbitsIn (H zero) B → ZMod 2}
    (_ : a ∈ floerCochainGrading B (hH zero) i) (b : ω.periodicOrbitsIn (H one) B → ZMod 2) :
    (ω.floerMatrix (Je inf) B (hH inf)).mulVecLin (ω.pairOfPantsProduct K J φ B hH a b) =
      ω.pairOfPantsProduct K J φ B hH ((ω.floerMatrix (Je zero) B (hH zero)).mulVecLin a) b +
        negOnePowCast (ZMod 2) i •
          ω.pairOfPantsProduct K J φ B hH a ((ω.floerMatrix (Je one) B (hH one)).mulVecLin b) := by
  simpa only [mulVecLin_apply, negOnePowCast_smul_eq_self_of_charTwo] using hL a b

/-- **The pair-of-pants product on mod-two Floer cohomology**, for data whose product on chains
satisfies the Leibniz rule `hL`: the bilinear map `HF^i(H_0) × HF^j(H_1) → HF^k(H_∞)`, for
`k = i + j`, which sends the classes of two cocycles to the class of their product
(`TauCeti.SymplecticForm.pairOfPantsCohomologyProduct_mk`). -/
def pairOfPantsCohomologyProduct (hk : i + j = k) :
    ω.floerCohomology (Je zero) B (hH zero) i →ₗ[ZMod 2]
      ω.floerCohomology (Je one) B (hH one) j →ₗ[ZMod 2]
        ω.floerCohomology (Je inf) B (hH inf) k :=
  LinearMap.cohomologyProduct (ω.pairOfPantsProduct K J φ B hH) pairOfPantsProduct_mem_add_zero
    (mulVecLin_pairOfPantsProduct hL) ((add_zero _).trans hk)

/-- The pair-of-pants product on Floer cohomology is the product `LinearMap.cohomologyProduct`
induced by the product on chains, for any proofs of the hypotheses of the latter. So the general
results on `LinearMap.cohomologyProduct`, such as associativity and graded commutativity up to
coboundaries, apply to it. -/
theorem pairOfPantsCohomologyProduct_eq_cohomologyProduct (hk : i + j = k)
    (hdeg : ∀ {i j : ℤ} {a : ω.periodicOrbitsIn (H zero) B → ZMod 2}
      {b : ω.periodicOrbitsIn (H one) B → ZMod 2}, a ∈ floerCochainGrading B (hH zero) i →
      b ∈ floerCochainGrading B (hH one) j →
      ω.pairOfPantsProduct K J φ B hH a b ∈ floerCochainGrading B (hH inf) (i + j + 0))
    (hL' : ∀ {i : ℤ} {a : ω.periodicOrbitsIn (H zero) B → ZMod 2},
      a ∈ floerCochainGrading B (hH zero) i → ∀ b,
      (ω.floerMatrix (Je inf) B (hH inf)).mulVecLin (ω.pairOfPantsProduct K J φ B hH a b) =
        ω.pairOfPantsProduct K J φ B hH ((ω.floerMatrix (Je zero) B (hH zero)).mulVecLin a) b +
          negOnePowCast (ZMod 2) i • ω.pairOfPantsProduct K J φ B hH a
            ((ω.floerMatrix (Je one) B (hH one)).mulVecLin b))
    (hk' : i + j + 0 = k) :
    pairOfPantsCohomologyProduct hL hk =
      LinearMap.cohomologyProduct (ω.pairOfPantsProduct K J φ B hH) hdeg hL' hk' :=
  (rfl)

include hL in
/-- For a product satisfying the Leibniz rule, the product of two cocycles is a cocycle. -/
theorem pairOfPantsProduct_mem_cocycles (hk : i + j = k)
    (ha : a ∈ (ω.floerMatrix (Je zero) B (hH zero)).mulVecLin.cocycles
      (floerCochainGrading B (hH zero)) i)
    (hb : b ∈ (ω.floerMatrix (Je one) B (hH one)).mulVecLin.cocycles
      (floerCochainGrading B (hH one)) j) :
    ω.pairOfPantsProduct K J φ B hH a b ∈
      (ω.floerMatrix (Je inf) B (hH inf)).mulVecLin.cocycles (floerCochainGrading B (hH inf)) k :=
  LinearMap.apply_mem_cocycles _ pairOfPantsProduct_mem_add_zero (mulVecLin_pairOfPantsProduct hL)
    ((add_zero _).trans hk) ha hb

/-- The product of the classes of two cocycles is the class of their product. -/
@[simp]
theorem pairOfPantsCohomologyProduct_mk (hk : i + j = k)
    (a : (ω.floerMatrix (Je zero) B (hH zero)).mulVecLin.cocycles
      (floerCochainGrading B (hH zero)) i)
    (b : (ω.floerMatrix (Je one) B (hH one)).mulVecLin.cocycles
      (floerCochainGrading B (hH one)) j) :
    pairOfPantsCohomologyProduct hL hk (Submodule.Quotient.mk a) (Submodule.Quotient.mk b) =
      Submodule.Quotient.mk ⟨ω.pairOfPantsProduct K J φ B hH a b,
        pairOfPantsProduct_mem_cocycles hL hk a.property b.property⟩ :=
  LinearMap.cohomologyProduct_mk _ pairOfPantsProduct_mem_add_zero
    (mulVecLin_pairOfPantsProduct hL) ((add_zero _).trans hk) a b

end Product

section Homotopy

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {ω : SymplecticForm F} {K : ℝ → ℂ → F → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → F → ℝ} {T₀ : ℝ}
  {J : ℝ → ℝ × ℝ → F → AlmostComplexStructure F}
  {Je : Puncture → ℝ → F → AlmostComplexStructure F} {B : Set F} {L : Puncture → ℝ≥0}

attribute [local instance] InnerProductSpace.complexToReal

/-- **The product on Floer cohomology does not change along a path of data with even boundary
counts.** Let `(K_p, J_p)`, `0 ≤ p ≤ 1`, be a regular path of data on the pair of pants with fixed
ends, as in `TauCeti.SymplecticForm.forall_pairOfPantsProduct_add_eq_iff`. Suppose that for all
orbits with `deg x + deg y = deg z + dim_ℂ F` the number of boundary points of the path is even,
where infinite sets of solutions count as zero. If the products for the data at `p = 0` and `p = 1`
satisfy the Leibniz rule, then they induce the same product on Floer cohomology. -/
theorem pairOfPantsCohomologyProduct_eq_of_even
    (hω : ∀ v w, ω v w = (inner ℂ v w).im)
    (hKH : ∀ p ∈ Icc (0 : ℝ) 1, ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K p w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1) (hB : IsCompact B)
    (hJeq : ∀ p ∈ Icc (0 : ℝ) 1, ∀ r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 →
      J p (positiveEndChart r ζ) = Je r (r.endSign * ζ.2))
    (hL : ∀ q, LipschitzWith (L q) (ω.timeDependentHamiltonianSuspension (H q)))
    (hnd : ∀ q, ∀ y : ℝ → F, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H q t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow (H q) (hL q) 0 1) (y 0))
    (hKs : ∀ p ∈ Icc (0 : ℝ) 1, ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry fun z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1)
      (thricePuncturedSphereReal ×ˢ univ))
    (hKt : ∀ p ∈ Icc (0 : ℝ) 1, ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry fun z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJ : ∀ p ∈ Icc (0 : ℝ) 1, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : (ℝ × ℝ) × F ↦ (J p q.1 q.2).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJc : ∀ p ∈ Icc (0 : ℝ) 1, ∀ z ∈ thricePuncturedSphereReal, ∀ x, ω.Compatible (J p z x))
    {hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))}
    (hreg : ∀ p ∈ Icc (0 : ℝ) 1, ∀ E b, ∀ u ∈ ω.floerPairsOfPants (K p) (J p) H B E b,
      Surjective (ω.floerPairOfPantsExtendedOperator K J p u))
    (hregC : ∀ r y₀ y₁ v, ω.IsConnectingTrajectory (H r) (Je r) B y₀ y₁ v →
      (∃ s t, v (s, t) ≠ v (0, t)) → Surjective (ω.floerSobolevOperator 2
        (fun w y ↦ (Je r w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun w ↦ H r w.2) v))
    [∀ r, Fintype (ω.periodicOrbitsIn (H r) B)] [∀ r, DecidableEq (ω.periodicOrbitsIn (H r) B)]
    (heven : ∀ (x : ω.periodicOrbitsIn (H zero) B) (y : ω.periodicOrbitsIn (H one) B)
      (z : ω.periodicOrbitsIn (H inf) B), floerDegree (hHs zero) x + floerDegree (hHs one) y =
        floerDegree (hHs inf) z + Module.finrank ℂ F →
        Even (ω.pairOfPantsHomotopyBoundaryCount K J Je x y z))
    (hL₀ : ∀ a b, ω.floerMatrix (Je inf) B (hHs inf) *ᵥ
        ω.pairOfPantsProduct (K 0) (J 0) positiveEndChart B hHs a b =
      ω.pairOfPantsProduct (K 0) (J 0) positiveEndChart B hHs
          (ω.floerMatrix (Je zero) B (hHs zero) *ᵥ a) b +
        ω.pairOfPantsProduct (K 0) (J 0) positiveEndChart B hHs a
          (ω.floerMatrix (Je one) B (hHs one) *ᵥ b))
    (hL₁ : ∀ a b, ω.floerMatrix (Je inf) B (hHs inf) *ᵥ
        ω.pairOfPantsProduct (K 1) (J 1) positiveEndChart B hHs a b =
      ω.pairOfPantsProduct (K 1) (J 1) positiveEndChart B hHs
          (ω.floerMatrix (Je zero) B (hHs zero) *ᵥ a) b +
        ω.pairOfPantsProduct (K 1) (J 1) positiveEndChart B hHs a
          (ω.floerMatrix (Je one) B (hHs one) *ᵥ b))
    {i j k : ℤ} (hk : i + j = k) :
    pairOfPantsCohomologyProduct hL₀ hk = pairOfPantsCohomologyProduct hL₁ hk := by
  refine LinearMap.cohomologyProduct_eq_of_sub_mem_coboundaries ((add_zero _).trans hk)
    ((add_zero _).trans hk) fun {a b} ha hb ↦ ?_
  rw [LinearMap.mem_cocycles_iff, mulVecLin_apply] at ha hb
  refine LinearMap.mem_coboundaries_iff.2
    ⟨ω.pairOfPantsFamilyProduct K J B (Icc 0 1) hHs a b, ?_, ?_⟩
  · simpa only [Module.finrank_self, Nat.cast_one, hk] using
      pairOfPantsFamilyProduct_mem_floerCochainGrading (K := K) (J := J) (C := Icc 0 1) ha.2 hb.2
  · rw [mulVecLin_apply, ZModModule.sub_eq_add]
    exact (pairOfPantsProduct_add_eq_floerMatrix_mulVec_of_even hω hKH hH hB hJeq hL hnd hKs hKt hJ
      hJc hreg hregC heven ha.1 hb.1).symm

end Homotopy

end TauCeti.SymplecticForm
