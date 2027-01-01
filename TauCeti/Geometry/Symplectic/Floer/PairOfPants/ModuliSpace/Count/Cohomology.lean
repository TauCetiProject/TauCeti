/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace.Count.Leibniz
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Count.Cohomology
import TauCeti.Algebra.CharP.NegOnePow
import TauCeti.Geometry.Symplectic.Hamiltonian.PeriodicOrbit

/-!
# The pair-of-pants product on mod-two Floer cohomology of a closed symplectic manifold

Let `(M, σ)` be a closed connected symplectic manifold, and let `K` and `J` be smooth Floer data on
the pair of pants `S = ℂ ∖ {0, 1}`, cylindrical on the ends with nondegenerate Hamiltonians `H_0`,
`H_1` and `H_∞`. The pair-of-pants product `TauCeti.SmoothTwoForm.pairOfPantsProduct` is a bilinear
map on completed chains on the capped orbits of the `H_q`. This file passes to Floer cohomology
(`TauCeti.SmoothTwoForm.floerCohomology`), where chains on the capped orbits of degree `μ = n - i`
have cochain degree `i`.

* **The product.** If the product `⋆` on chains satisfies the Leibniz rule
  `d_∞ (f ⋆ g) = d_0 f ⋆ g + f ⋆ d_1 g`, it induces bilinear maps
  `HF^i(H_0) × HF^j(H_1) → HF^{i + j}(H_∞)`, the product
  `TauCeti.SmoothTwoForm.pairOfPantsCohomologyProduct`, computed on representing cocycles.
* **The Leibniz rule** is a hypothesis of the definition. If the rigid spaces are finite, it is
  equivalent to the evenness of the numbers of once-broken pairs of pants
  (`TauCeti.SmoothTwoForm.forall_floerCochainDifferential_pairOfPantsCochainProduct_iff`). This
  evenness is not proved here. If at each end the degrees of all capped orbits have the same parity,
  the differentials vanish and the Leibniz rule holds for trivial reasons
  (`TauCeti.SmoothTwoForm.floerCochainDifferential_pairOfPantsCochainProduct_of_even`). In this case
  the product on cohomology exists without regularity of the data, and it is the product on chains
  (`TauCeti.SmoothTwoForm.coe_floerCohomologyEquivOfEven_pairOfPantsCohomologyProduct`).
* **Dependence on the data.** Let two data on `S` with the same ends be joined by a path of such
  data. If the operation of this path (`TauCeti.SmoothTwoForm.pairOfPantsFamilyProduct`) is a chain
  homotopy between the two products, they are equal on cohomology
  (`TauCeti.SmoothTwoForm.pairOfPantsCohomologyProduct_eq_of_homotopy`). The homotopy equation is a
  hypothesis; it is not proved here.

## Main definitions

In the namespace `TauCeti.SmoothTwoForm`:

* `pairOfPantsCochainProduct`: the product on chains as a bilinear map over `ZMod 2`.
* `pairOfPantsCohomologyProduct`: the product on cohomology.

## Main results

In the namespace `TauCeti.SmoothTwoForm`:

* `pairOfPantsCochainProduct_eq_kernelProduct`: the product is the kernel product of the
  pair-of-pants kernel.
* `pairOfPantsCochainProduct_mem_floerCochainGrading`: the product has cochain degree zero.
* `forall_floerCochainDifferential_pairOfPantsCochainProduct_iff`: the Leibniz rule as a parity
  statement.
* `pairOfPantsCohomologyProduct_mk`: the product of two classes is the class of the product.
* `pairOfPantsCohomologyProduct_eq_of_homotopy`: homotopic data induce the same product.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the operations on Floer cohomology and their independence of the data.
* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  pair-of-pants product on Floer cohomology.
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
  {H : Puncture → ℝ → M → ℝ} {T₀ : ℝ}
  {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

section Product

variable {K : ℂ → M → ℂ →L[ℝ] ℝ} {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

section Chains

variable (hσ : σ.IsSymplectic)
  (ha : ∀ y b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ₁ hdσ b)
  (hc : ∀ y b, c (hurewiczIntHom M y 1 b) = hσ.isNondegenerate.firstChernHom y b)
  (hK : ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
    ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
      (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x v) (z, x))
  (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
    K w x = H q (q.endCoord w).im x • q.endAngularForm w)
  (hH : ∀ q, Periodic (H q) 1)
  (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry (H q)))
  (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
    (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
  (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x,
    (hσ.isNondegenerate.symplecticFormAt x).Tames (J z x))
  (hJe : ∀ q s t x, T₀ ≤ s → J (positiveEndChart q (s, t)) x = Jq q (q.endSign * t) x)
  (hnd : ∀ q, ∀ y ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1,
    IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H q t)) 0 1) (y 0))

/-- **The mod-two pair-of-pants product over the ground field**: the product
`TauCeti.SmoothTwoForm.pairOfPantsProduct` of completed chains as a bilinear map over `ZMod 2`
instead of the Novikov ring, for nondegenerate Hamiltonians at the ends. It restricts to
the chains of given cochain degrees, on which the Novikov ring does not act in general. -/
def pairOfPantsCochainProduct :
    NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha (hHs .zero)) →ₗ[ZMod 2]
      NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha (hHs .one)) →ₗ[ZMod 2]
        NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha (hHs .inf)) :=
  kernelProduct
    (exists_hamiltonianAction_le_of_pairOfPantsKernel_ne_zero hσ hc hHs ha hK hKH hH hJ hJt
      hJe).choose_spec
    (pairOfPantsKernel_mem_novikovModule hσ ha hc hK hKH hH hHs hJ hJt hJe fun q y hy ↦
      hσ.isNondegenerate.eventually_forall_mem_periodicSolutions_hamiltonianVectorField_eq
        ((hHs q).of_le (by simp)) hy (hnd q y hy))

/-- The product over the ground field has the values of the Novikov-bilinear one. -/
theorem pairOfPantsCochainProduct_apply
    [∀ q, Finite (contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1)]
    (f : NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha (hHs .zero)))
    (g : NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha (hHs .one))) :
    pairOfPantsCochainProduct hσ ha hc hK hKH hH hHs hJ hJt hJe hnd f g =
      pairOfPantsProduct hσ ha hc hK hKH hH hHs hJ hJt hJe (fun q y hy ↦
        hσ.isNondegenerate.eventually_forall_mem_periodicSolutions_hamiltonianVectorField_eq
          ((hHs q).of_le (by simp)) hy (hnd q y hy)) f g :=
  (pairOfPantsProduct_eq_kernelProduct ..).symm

/-- The coefficient of the capped orbit `p_∞` in the product of two chains. The sum has finitely
many nonzero terms. -/
@[simp]
theorem pairOfPantsCochainProduct_apply_val
    (f : NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha (hHs .zero)))
    (g : NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha (hHs .one)))
    (p₂ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .inf t)) :
    (pairOfPantsCochainProduct hσ ha hc hK hKH hH hHs hJ hJt hJe hnd f g).val p₂ =
      ∑ᶠ p : CappedOrbit a c (fun t ↦ σ.hamiltonianVectorField (H .zero t)) ×
          CappedOrbit a c (fun t ↦ σ.hamiltonianVectorField (H .one t)),
        f.val p.1 * g.val p.2 * pairOfPantsKernel hσ hc hHs K J p.1 p.2 p₂ :=
  kernelProduct_apply_val ..

/-- The product over the ground field is the kernel product of the pair-of-pants kernel, for any
action bound. So the results on `TauCeti.NovikovModule.kernelProduct` apply to it. -/
theorem pairOfPantsCochainProduct_eq_kernelProduct {C : ℝ}
    (hn : ∀ p₀ p₁ p₂, pairOfPantsKernel hσ hc hHs K J p₀ p₁ p₂ ≠ 0 →
      CappedOrbit.hamiltonianAction hσ ha (hHs .inf) p₂ ≤
        CappedOrbit.hamiltonianAction hσ ha (hHs .zero) p₀ +
          CappedOrbit.hamiltonianAction hσ ha (hHs .one) p₁ + C) :
    pairOfPantsCochainProduct hσ ha hc hK hKH hH hHs hJ hJt hJe hnd =
      kernelProduct hn (pairOfPantsKernel_mem_novikovModule hσ ha hc hK hKH hH hHs hJ hJt hJe
        fun q y hy ↦
          hσ.isNondegenerate.eventually_forall_mem_periodicSolutions_hamiltonianVectorField_eq
            ((hHs q).of_le (by simp)) hy (hnd q y hy)) := by
  ext f g p₂
  rw [pairOfPantsCochainProduct_apply_val, kernelProduct_apply_val]

/-- The product of two capped orbits is the corresponding entry of the pair-of-pants kernel. -/
@[simp]
theorem pairOfPantsCochainProduct_ofFinsupp_single_val
    (p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .zero t))
    (p₁ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .one t)) :
    (pairOfPantsCochainProduct hσ ha hc hK hKH hH hHs hJ hJt hJe hnd
      (ofFinsupp _ (Finsupp.single p₀ 1)) (ofFinsupp _ (Finsupp.single p₁ 1))).val =
      pairOfPantsKernel hσ hc hHs K J p₀ p₁ :=
  kernelProduct_ofFinsupp_single_val ..

end Chains

variable {hσ : σ.IsSymplectic}
  {ha : ∀ y b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ₁ hdσ b}
  {hc : ∀ y b, c (hurewiczIntHom M y 1 b) = hσ.isNondegenerate.firstChernHom y b}
  {hK : ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
    ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
      (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x v) (z, x)}
  {hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
    K w x = H q (q.endCoord w).im x • q.endAngularForm w}
  {hH : ∀ q, Periodic (H q) 1}
  {hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry (H q))}
  {hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
    (thricePuncturedSphereReal ×ˢ (extChartAt I α).target)}
  {hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x,
    (hσ.isNondegenerate.symplecticFormAt x).Tames (J z x)}
  {hJe : ∀ q s t x, T₀ ≤ s → J (positiveEndChart q (s, t)) x = Jq q (q.endSign * t) x}
  {hJq : ∀ q α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α (Jq q))
    (univ ×ˢ (extChartAt I α).target)}
  {hJqper : ∀ q, Periodic (Jq q) 1}
  {hJqt : ∀ q t x, (hσ.isNondegenerate.symplecticFormAt x).Tames (Jq q t x)}
  {hnd : ∀ q, ∀ y ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1,
    IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H q t)) 0 1) (y 0)}
  {i j k : ℤ}

/-- **The pair-of-pants product has cochain degree zero.** -/
theorem pairOfPantsCochainProduct_mem_floerCochainGrading
    {f : NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha (hHs .zero))}
    {g : NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha (hHs .one))}
    (hf : f ∈ floerCochainGrading hσ ha hc (hHs .zero) i)
    (hg : g ∈ floerCochainGrading hσ ha hc (hHs .one) j) :
    pairOfPantsCochainProduct hσ ha hc hK hKH hH hHs hJ hJt hJe hnd f g ∈
      floerCochainGrading hσ ha hc (hHs .inf) (i + j) := by
  rw [← add_zero (i + j)]
  refine kernelProduct_mem_gradeBy _ _ (fun p₀ p₁ p₂ h ↦ ?_) hf hg
  rw [hamiltonianGrading_eq_of_pairOfPantsKernel_ne_zero h]
  ring

/-- The degree of the product, in the form which `LinearMap.cohomologyProduct` expects. -/
theorem pairOfPantsCochainProduct_mem_floerCochainGrading_add_zero {i j : ℤ}
    {f : NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha (hHs .zero))}
    {g : NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha (hHs .one))}
    (hf : f ∈ floerCochainGrading hσ ha hc (hHs .zero) i)
    (hg : g ∈ floerCochainGrading hσ ha hc (hHs .one) j) :
    pairOfPantsCochainProduct hσ ha hc hK hKH hH hHs hJ hJt hJe hnd f g ∈
      floerCochainGrading hσ ha hc (hHs .inf) (i + j + 0) :=
  (add_zero (i + j)).symm ▸ pairOfPantsCochainProduct_mem_floerCochainGrading hf hg

/-- **The Leibniz rule is a parity statement**, for the differentials and the product over the
ground field. Suppose that there are finitely many rigid Floer pairs of pants for any three capped
orbits, and finitely many Floer trajectories of index one, up to translation, for any two. Then the
Leibniz rule holds for all completed chains if and only if the number of once-broken pairs of pants
is even for any capped orbits `p_0`, `p_1`, `p_∞` with `μ(p_∞) = μ(p_0) + μ(p_1) - n - 1`. The
condition on the right gives the hypothesis of
`TauCeti.SmoothTwoForm.pairOfPantsCohomologyProduct`. -/
theorem forall_floerCochainDifferential_pairOfPantsCochainProduct_iff
    (hpants : ∀ p₀ p₁ p₂, (rigidCappedPairOfPantsSpace (a := a) hσ hc hHs K J p₀ p₁ p₂).Finite)
    (htraj : ∀ q (p p' : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H q t)),
      (rigidFloerTrajectorySpace hσ hc (hHs q) (Jq q) p.2 p'.2 0).Finite) :
    (∀ f g, floerCochainDifferential hσ ha hc (hHs .inf) (hH .inf) (hJq .inf) (hJqper .inf)
          (hJqt .inf) (hnd .inf)
          (pairOfPantsCochainProduct hσ ha hc hK hKH hH hHs hJ hJt hJe hnd f g) =
        pairOfPantsCochainProduct hσ ha hc hK hKH hH hHs hJ hJt hJe hnd
            (floerCochainDifferential hσ ha hc (hHs .zero) (hH .zero) (hJq .zero) (hJqper .zero)
              (hJqt .zero) (hnd .zero) f) g +
          pairOfPantsCochainProduct hσ ha hc hK hKH hH hHs hJ hJt hJe hnd f
            (floerCochainDifferential hσ ha hc (hHs .one) (hH .one) (hJq .one) (hJqper .one)
              (hJqt .one) (hnd .one) g)) ↔
      ∀ (p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .zero t))
        (p₁ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .one t))
        (p₂ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .inf t)),
        CappedOrbit.hamiltonianGrading hσ hc (hHs .inf) p₂ =
          CappedOrbit.hamiltonianGrading hσ hc (hHs .zero) p₀ +
            CappedOrbit.hamiltonianGrading hσ hc (hHs .one) p₁ -
              (Module.finrank ℝ E / 2 : ℕ) - 1 →
        Even (Nat.card (OnceBrokenPairOfPants hσ hc hHs K J Jq p₀ p₁ p₂)) := by
  have (q : Puncture) : Finite (contractiblePeriodicSolutions
      (fun t ↦ σ.hamiltonianVectorField (H q t)) 1) :=
    (hσ.isNondegenerate.finite_contractiblePeriodicSolutions_hamiltonianVectorField
      ((hHs q).of_le (by simp)) fun γ hγ ↦
        hnd q γ (contractiblePeriodicSolutions_subset hγ)).to_subtype
  simp only [floerCochainDifferential_apply, pairOfPantsCochainProduct_apply]
  exact forall_floerDifferential_pairOfPantsProduct_eq_add_iff hσ ha hc hK hKH hH hHs hJ hJt hJe hJq
    hJqper hJqt hnd hpants htraj

/-- **The Leibniz rule for degrees of constant parity.** If at each end the degrees of all capped
orbits have the same parity, then the pair-of-pants product satisfies the Leibniz rule, since the
three differentials vanish. -/
theorem floerCochainDifferential_pairOfPantsCochainProduct_of_even
    (h : ∀ q, ∀ p p' : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H q t),
      Even (CappedOrbit.hamiltonianGrading hσ hc (hHs q) p -
        CappedOrbit.hamiltonianGrading hσ hc (hHs q) p'))
    (f : NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha (hHs .zero)))
    (g : NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha (hHs .one))) :
    floerCochainDifferential hσ ha hc (hHs .inf) (hH .inf) (hJq .inf) (hJqper .inf) (hJqt .inf)
        (hnd .inf) (pairOfPantsCochainProduct hσ ha hc hK hKH hH hHs hJ hJt hJe hnd f g) =
      pairOfPantsCochainProduct hσ ha hc hK hKH hH hHs hJ hJt hJe hnd
          (floerCochainDifferential hσ ha hc (hHs .zero) (hH .zero) (hJq .zero) (hJqper .zero)
            (hJqt .zero) (hnd .zero) f) g +
        pairOfPantsCochainProduct hσ ha hc hK hKH hH hHs hJ hJt hJe hnd f
          (floerCochainDifferential hσ ha hc (hHs .one) (hH .one) (hJq .one) (hJqper .one)
            (hJqt .one) (hnd .one) g) := by
  simp only [floerCochainDifferential_eq_zero_of_even (h _), LinearMap.zero_apply, map_zero,
    add_zero]

variable
  (hL : ∀ f g, floerCochainDifferential hσ ha hc (hHs .inf) (hH .inf) (hJq .inf) (hJqper .inf)
        (hJqt .inf) (hnd .inf)
        (pairOfPantsCochainProduct hσ ha hc hK hKH hH hHs hJ hJt hJe hnd f g) =
      pairOfPantsCochainProduct hσ ha hc hK hKH hH hHs hJ hJt hJe hnd
          (floerCochainDifferential hσ ha hc (hHs .zero) (hH .zero) (hJq .zero) (hJqper .zero)
            (hJqt .zero) (hnd .zero) f) g +
        pairOfPantsCochainProduct hσ ha hc hK hKH hH hHs hJ hJt hJe hnd f
          (floerCochainDifferential hσ ha hc (hHs .one) (hH .one) (hJq .one) (hJqper .one)
            (hJqt .one) (hnd .one) g))

include hL in
/-- The Leibniz rule, in the form which `LinearMap.cohomologyProduct` expects: the sign is `1`
modulo two. -/
theorem floerCochainDifferential_pairOfPantsCochainProduct_eq_add_negOnePowCast_smul {i : ℤ}
    {f : NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha (hHs .zero))}
    (_ : f ∈ floerCochainGrading hσ ha hc (hHs .zero) i)
    (g : NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha (hHs .one))) :
    floerCochainDifferential hσ ha hc (hHs .inf) (hH .inf) (hJq .inf) (hJqper .inf) (hJqt .inf)
        (hnd .inf) (pairOfPantsCochainProduct hσ ha hc hK hKH hH hHs hJ hJt hJe hnd f g) =
      pairOfPantsCochainProduct hσ ha hc hK hKH hH hHs hJ hJt hJe hnd
          (floerCochainDifferential hσ ha hc (hHs .zero) (hH .zero) (hJq .zero) (hJqper .zero)
            (hJqt .zero) (hnd .zero) f) g +
        negOnePowCast (ZMod 2) i •
          pairOfPantsCochainProduct hσ ha hc hK hKH hH hHs hJ hJt hJe hnd f
            (floerCochainDifferential hσ ha hc (hHs .one) (hH .one) (hJq .one) (hJqper .one)
              (hJqt .one) (hnd .one) g) := by
  rw [negOnePowCast_smul_eq_self_of_charTwo
    (A := NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha (hHs .inf))), hL]

/-- **The pair-of-pants product on mod-two Floer cohomology** of a closed connected symplectic
manifold, for data whose product on chains satisfies the Leibniz rule `hL`: the bilinear map
`HF^i(H_0) × HF^j(H_1) → HF^k(H_∞)`, for `k = i + j`, which sends the classes of two cocycles to the
class of their product (`TauCeti.SmoothTwoForm.pairOfPantsCohomologyProduct_mk`). -/
def pairOfPantsCohomologyProduct (hk : i + j = k) :
    floerCohomology hσ ha hc (hHs .zero) (hH .zero) (hJq .zero) (hJqper .zero) (hJqt .zero)
        (hnd .zero) i →ₗ[ZMod 2]
      floerCohomology hσ ha hc (hHs .one) (hH .one) (hJq .one) (hJqper .one) (hJqt .one)
          (hnd .one) j →ₗ[ZMod 2]
        floerCohomology hσ ha hc (hHs .inf) (hH .inf) (hJq .inf) (hJqper .inf) (hJqt .inf)
          (hnd .inf) k :=
  LinearMap.cohomologyProduct (pairOfPantsCochainProduct hσ ha hc hK hKH hH hHs hJ hJt hJe hnd)
    pairOfPantsCochainProduct_mem_floerCochainGrading_add_zero
    (floerCochainDifferential_pairOfPantsCochainProduct_eq_add_negOnePowCast_smul hL)
    ((add_zero _).trans hk)

/-- The pair-of-pants product on Floer cohomology is the product `LinearMap.cohomologyProduct`
induced by the product on chains. So the general results on `LinearMap.cohomologyProduct`, such as
associativity and graded commutativity up to coboundaries, apply to it. -/
theorem pairOfPantsCohomologyProduct_def (hk : i + j = k) :
    pairOfPantsCohomologyProduct hL hk =
      LinearMap.cohomologyProduct
        (pairOfPantsCochainProduct hσ ha hc hK hKH hH hHs hJ hJt hJe hnd)
        pairOfPantsCochainProduct_mem_floerCochainGrading_add_zero
        (floerCochainDifferential_pairOfPantsCochainProduct_eq_add_negOnePowCast_smul hL)
        ((add_zero _).trans hk) :=
  (rfl)

include hL in
/-- For a product satisfying the Leibniz rule, the product of two cocycles is a cocycle. -/
theorem pairOfPantsCochainProduct_mem_cocycles (hk : i + j = k)
    {f : NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha (hHs .zero))}
    {g : NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha (hHs .one))}
    (hf : f ∈ (floerCochainDifferential hσ ha hc (hHs .zero) (hH .zero) (hJq .zero) (hJqper .zero)
      (hJqt .zero) (hnd .zero)).cocycles (floerCochainGrading hσ ha hc (hHs .zero)) i)
    (hg : g ∈ (floerCochainDifferential hσ ha hc (hHs .one) (hH .one) (hJq .one) (hJqper .one)
      (hJqt .one) (hnd .one)).cocycles (floerCochainGrading hσ ha hc (hHs .one)) j) :
    pairOfPantsCochainProduct hσ ha hc hK hKH hH hHs hJ hJt hJe hnd f g ∈
      (floerCochainDifferential hσ ha hc (hHs .inf) (hH .inf) (hJq .inf) (hJqper .inf)
        (hJqt .inf) (hnd .inf)).cocycles (floerCochainGrading hσ ha hc (hHs .inf)) k :=
  LinearMap.apply_mem_cocycles _ pairOfPantsCochainProduct_mem_floerCochainGrading_add_zero
    (floerCochainDifferential_pairOfPantsCochainProduct_eq_add_negOnePowCast_smul hL)
    ((add_zero _).trans hk) hf hg

/-- The product of the classes of two cocycles is the class of their product. -/
@[simp]
theorem pairOfPantsCohomologyProduct_mk (hk : i + j = k)
    (f : (floerCochainDifferential hσ ha hc (hHs .zero) (hH .zero) (hJq .zero) (hJqper .zero)
      (hJqt .zero) (hnd .zero)).cocycles (floerCochainGrading hσ ha hc (hHs .zero)) i)
    (g : (floerCochainDifferential hσ ha hc (hHs .one) (hH .one) (hJq .one) (hJqper .one)
      (hJqt .one) (hnd .one)).cocycles (floerCochainGrading hσ ha hc (hHs .one)) j) :
    pairOfPantsCohomologyProduct hL hk (Submodule.Quotient.mk f) (Submodule.Quotient.mk g) =
      Submodule.Quotient.mk ⟨pairOfPantsCochainProduct hσ ha hc hK hKH hH hHs hJ hJt hJe hnd f g,
        pairOfPantsCochainProduct_mem_cocycles hL hk f.property g.property⟩ :=
  LinearMap.cohomologyProduct_mk _ pairOfPantsCochainProduct_mem_floerCochainGrading_add_zero
    (floerCochainDifferential_pairOfPantsCochainProduct_eq_add_negOnePowCast_smul hL)
    ((add_zero _).trans hk) f g

/-- **The product on cohomology for degrees of constant parity is the product on chains.** Suppose
that at each end the degrees of all capped orbits have the same parity, so that Floer cohomology in
a given degree is the space of chains of this degree
(`TauCeti.SmoothTwoForm.floerCohomologyEquivOfEven`). Under this identification the pair-of-pants
product on cohomology is the one on chains. -/
theorem coe_floerCohomologyEquivOfEven_pairOfPantsCohomologyProduct
    (h : ∀ q, ∀ p p' : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H q t),
      Even (CappedOrbit.hamiltonianGrading hσ hc (hHs q) p -
        CappedOrbit.hamiltonianGrading hσ hc (hHs q) p')) (hk : i + j = k)
    (x : floerCohomology hσ ha hc (hHs .zero) (hH .zero) (hJq .zero) (hJqper .zero) (hJqt .zero)
      (hnd .zero) i)
    (y : floerCohomology hσ ha hc (hHs .one) (hH .one) (hJq .one) (hJqper .one) (hJqt .one)
      (hnd .one) j) :
    (floerCohomologyEquivOfEven (hH .inf) (hJq .inf) (hJqper .inf) (hJqt .inf) (hnd .inf) (h .inf) k
        (pairOfPantsCohomologyProduct hL hk x y) :
      NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha (hHs .inf))) =
      pairOfPantsCochainProduct hσ ha hc hK hKH hH hHs hJ hJt hJe hnd
        (floerCohomologyEquivOfEven (hH .zero) (hJq .zero) (hJqper .zero) (hJqt .zero) (hnd .zero)
          (h .zero) i x)
        (floerCohomologyEquivOfEven (hH .one) (hJq .one) (hJqper .one) (hJqt .one) (hnd .one)
          (h .one) j y) := by
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  simp only [pairOfPantsCohomologyProduct_mk, coe_floerCohomologyEquivOfEven_mk]

end Product

section Homotopy

variable {O : Set ℝ} {K : ℝ → ℂ → M → ℂ →L[ℝ] ℝ}
  {J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

/-- **Homotopic data induce the same product on Floer cohomology.** Let `(K_p, J_p)`, `0 ≤ p ≤ 1`,
be a smooth path of Floer data on the pair of pants with fixed ends. Suppose that its operation `h`
(`TauCeti.SmoothTwoForm.pairOfPantsFamilyProduct`) satisfies the homotopy equation
`f ⋆_0 g + f ⋆_1 g = d_∞ h(f, g)` for all cocycles `f` and `g`, where `⋆_p` is the pair-of-pants
product for `(K_p, J_p)`. If the products for the data at `p = 0` and `p = 1` satisfy the Leibniz
rule, then they induce the same product on Floer cohomology. The homotopy equation is expected for
regular paths, from the boundary of the one-dimensional moduli spaces of the path; on arbitrary
chains it has the further terms `h(d_0 f, g)` and `h(f, d_1 g)`, which vanish on cocycles. -/
theorem pairOfPantsCohomologyProduct_eq_of_homotopy (hσ : σ.IsSymplectic)
    (ha : ∀ y b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ₁ hdσ b)
    (hc : ∀ y b, c (hurewiczIntHom M y 1 b) = hσ.isNondegenerate.firstChernHom y b)
    (hO : IsOpen O) (hCO : Icc 0 1 ⊆ O)
    (hK : ∀ p ∈ O, ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
      ContMDiffAt ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
        (fun r : (ℝ × (ℝ × ℝ)) × M ↦ K r.1.1 (equivRealProdCLM.symm r.1.2) r.2 v) ((p, z), x))
    (hKH : ∀ p ∈ Icc (0 : ℝ) 1, ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K p w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry (H q)))
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α (uncurry J))
      ((Icc 0 1 ×ˢ thricePuncturedSphereReal) ×ˢ (extChartAt I α).target))
    (hJt : ∀ p ∈ Icc (0 : ℝ) 1, ∀ z ∈ thricePuncturedSphereReal, ∀ x,
      (hσ.isNondegenerate.symplecticFormAt x).Tames (J p z x))
    (hJe : ∀ p ∈ Icc (0 : ℝ) 1, ∀ q s t x, T₀ ≤ s →
      J p (positiveEndChart q (s, t)) x = Jq q (q.endSign * t) x)
    {hJq : ∀ q α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α (Jq q))
      (univ ×ˢ (extChartAt I α).target)}
    {hJqper : ∀ q, Periodic (Jq q) 1}
    {hJqt : ∀ q t x, (hσ.isNondegenerate.symplecticFormAt x).Tames (Jq q t x)}
    (hnd : ∀ q, ∀ y ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H q t)) 0 1) (y 0))
    [∀ q, Finite (contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1)]
    {hK₀ : ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
      ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
        (uncurry fun z x ↦ K 0 (equivRealProdCLM.symm z) x v) (z, x)}
    {hK₁ : ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
      ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
        (uncurry fun z x ↦ K 1 (equivRealProdCLM.symm z) x v) (z, x)}
    {hJ₀ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α (J 0))
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target)}
    {hJ₁ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α (J 1))
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target)}
    (hL₀ : ∀ f g, floerCochainDifferential hσ ha hc (hHs .inf) (hH .inf) (hJq .inf) (hJqper .inf)
          (hJqt .inf) (hnd .inf)
          (pairOfPantsCochainProduct hσ ha hc hK₀ (hKH 0 (by simp)) hH hHs hJ₀ (hJt 0 (by simp))
            (hJe 0 (by simp)) hnd f g) =
        pairOfPantsCochainProduct hσ ha hc hK₀ (hKH 0 (by simp)) hH hHs hJ₀ (hJt 0 (by simp))
            (hJe 0 (by simp)) hnd
            (floerCochainDifferential hσ ha hc (hHs .zero) (hH .zero) (hJq .zero) (hJqper .zero)
              (hJqt .zero) (hnd .zero) f) g +
          pairOfPantsCochainProduct hσ ha hc hK₀ (hKH 0 (by simp)) hH hHs hJ₀ (hJt 0 (by simp))
            (hJe 0 (by simp)) hnd f
            (floerCochainDifferential hσ ha hc (hHs .one) (hH .one) (hJq .one) (hJqper .one)
              (hJqt .one) (hnd .one) g))
    (hL₁ : ∀ f g, floerCochainDifferential hσ ha hc (hHs .inf) (hH .inf) (hJq .inf) (hJqper .inf)
          (hJqt .inf) (hnd .inf)
          (pairOfPantsCochainProduct hσ ha hc hK₁ (hKH 1 (by simp)) hH hHs hJ₁ (hJt 1 (by simp))
            (hJe 1 (by simp)) hnd f g) =
        pairOfPantsCochainProduct hσ ha hc hK₁ (hKH 1 (by simp)) hH hHs hJ₁ (hJt 1 (by simp))
            (hJe 1 (by simp)) hnd
            (floerCochainDifferential hσ ha hc (hHs .zero) (hH .zero) (hJq .zero) (hJqper .zero)
              (hJqt .zero) (hnd .zero) f) g +
          pairOfPantsCochainProduct hσ ha hc hK₁ (hKH 1 (by simp)) hH hHs hJ₁ (hJt 1 (by simp))
            (hJe 1 (by simp)) hnd f
            (floerCochainDifferential hσ ha hc (hHs .one) (hH .one) (hJq .one) (hJqper .one)
              (hJqt .one) (hnd .one) g))
    (hhom : ∀ f g,
      floerCochainDifferential hσ ha hc (hHs .zero) (hH .zero) (hJq .zero) (hJqper .zero)
        (hJqt .zero) (hnd .zero) f = 0 →
      floerCochainDifferential hσ ha hc (hHs .one) (hH .one) (hJq .one) (hJqper .one)
        (hJqt .one) (hnd .one) g = 0 →
      pairOfPantsCochainProduct hσ ha hc hK₀ (hKH 0 (by simp)) hH hHs hJ₀ (hJt 0 (by simp))
            (hJe 0 (by simp)) hnd f g +
          pairOfPantsCochainProduct hσ ha hc hK₁ (hKH 1 (by simp)) hH hHs hJ₁ (hJt 1 (by simp))
            (hJe 1 (by simp)) hnd f g =
        floerCochainDifferential hσ ha hc (hHs .inf) (hH .inf) (hJq .inf) (hJqper .inf)
          (hJqt .inf) (hnd .inf)
          (pairOfPantsFamilyProduct hσ ha hc hO isCompact_Icc hCO hK hKH hH hHs hJ hJt hJe
            (fun q y hy ↦ hσ.isNondegenerate
              |>.eventually_forall_mem_periodicSolutions_hamiltonianVectorField_eq
                ((hHs q).of_le (by simp)) hy (hnd q y hy)) f g))
    {i j k : ℤ} (hk : i + j = k) :
    pairOfPantsCohomologyProduct hL₀ hk = pairOfPantsCohomologyProduct hL₁ hk := by
  refine LinearMap.cohomologyProduct_eq_of_sub_mem_coboundaries ((add_zero _).trans hk)
    ((add_zero _).trans hk) fun {f g} hf hg ↦ ?_
  rw [LinearMap.mem_cocycles_iff] at hf hg
  rw [ZModModule.sub_eq_add, hhom f g hf.1 hg.1]
  refine LinearMap.mem_coboundaries_iff.2 ⟨_, ?_, rfl⟩
  simpa only [Module.finrank_self, Nat.cast_one, hk] using
    pairOfPantsFamilyProduct_mem_gradeBy hσ ha hc hO isCompact_Icc hCO hK hKH hH hHs hJ hJt hJe
      (fun q y hy ↦ hσ.isNondegenerate
        |>.eventually_forall_mem_periodicSolutions_hamiltonianVectorField_eq
          ((hHs q).of_le (by simp)) hy (hnd q y hy)) hf.2 hg.2

end Homotopy

end TauCeti.SmoothTwoForm
