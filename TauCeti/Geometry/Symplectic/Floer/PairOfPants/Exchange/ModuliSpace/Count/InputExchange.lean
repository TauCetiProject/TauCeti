/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.Exchange.Orbit
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Exchange
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Exchange.ModuliSpace.Count.Basic
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Exchange.ModuliSpace.InputExchange
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace.Count.Product
public import TauCeti.RingTheory.NovikovModule.Pushforward

/-!
# The mod-two pair-of-pants product with exchanged inputs

Let `K`, `J` be Floer data on the pair of pants `S = ℂ ∖ {0, 1}` in a closed symplectic manifold,
with Hamiltonians `H_q` of period one at the ends. The exchange `z ↦ 1 - z` of the two inputs
carries them to the data `K'(w) = -K(1 - w)` and `J'(z) = J(1 - z)`, with the Hamiltonians `H_1`,
`H_0` and `H_∞(t + 1/2)` at the ends (`TauCeti.Floer.exchangeEndData`), and it moves the centre of
the output end from `c` to `1 - c`. This file proves that for `0 ≤ c ≤ 1` it preserves the index of
a solution, and hence the counts of rigid solutions, class by class: the count for `K`, `J`
recentred at `c` with capped orbits `p_0`, `p_1`, `p_∞` is the count for `K'`, `J'` recentred at
`1 - c` with the capped orbits `p_1`, `p_0` and `p_∞` rotated by half a period.

For `c = 1` the second count is a coefficient of the pair-of-pants product for the exchanged data.
So the product `g ⋆ f` of completed Floer chains for the exchanged data, up to the rotation of the
output, is the product of `f` and `g` with the coefficients which count rigid solutions for `K` and
`J` recentred at `1`. This is the end `c = 1` of the family of Floer problems which starts at
`c = 0` with the product `f ⋆ g`, and which is used to prove the graded commutativity of the product
on Floer homology. The coefficients are in `ZMod 2`, so that no signs appear. The comparison of the
two ends of the family is not treated here.

The condition `0 ≤ c ≤ 1` is stated as `|c| ≤ 1` and `|1 - c| ≤ 1`, the conditions under which the
two classes are defined.

## Main results

In the namespace `TauCeti.SmoothTwoForm`:

* `IsRecenteredFloerPairOfPants.index_exchange`: the exchange preserves the index.
* `comp_exchangeHomeomorph_mem_rigidRecenteredFloerPairOfPantsSpace_iff`: it is a bijection of the
  rigid spaces, class by class.
* `recenteredPairOfPantsCount_exchange`: the equality of the counts.
* `recenteredPairOfPantsKernel_exchange` and `pairOfPantsKernel_exchange`: the equality of the
  coefficients, for all `c` and for `c = 1`.
* `pushforward_kernelProduct_recenteredPairOfPantsKernel_one`: the product with exchanged inputs is
  the product at the end `c = 1` of the family.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the graded commutativity of the pair-of-pants product.
* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200.
-/

public section

noncomputable section

open Complex Function MeasureTheory Set Topology TauCeti.ThricePuncturedSphere
  AlgebraicTopology HomotopyGroup
open scoped Manifold

namespace TauCeti.SmoothTwoForm

open Floer NovikovModule TauCeti.ThricePuncturedSphere.Puncture

section Kernel

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [CompactSpace M] [T2Space M] {σ : SmoothTwoForm I M}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {ch : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {H : Puncture → ℝ → M → ℝ} {c : ℝ} {K K' : ℂ → M → ℂ →L[ℝ] ℝ}
  {J J' : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  (hσ : σ.IsSymplectic)
  (hch : ∀ y b, ch (hurewiczIntHom M y 1 b) = hσ.isNondegenerate.firstChernHom y b)
  (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry (H q)))

/-! ### The index and the counts -/

section Count

variable {x : ∀ q, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1}
  {x' : ∀ q, contractiblePeriodicSolutions
    (fun t ↦ σ.hamiltonianVectorField (exchangeEndData H q t)) 1}

/-- **The exchange of the inputs preserves the index of a recentred Floer pair of pants.** Let
`0 ≤ c ≤ 1`, and let `u` be a Floer pair of pants recentred at `c` with contractible orbits `x_q` of
Hamiltonians `H_q` of period one in time. The exchanged pair of pants `z ↦ u (1 - z)`, recentred at
`1 - c`, has the same index as `u`. -/
theorem IsRecenteredFloerPairOfPants.index_exchange (hH : ∀ q, Periodic (H q) 1)
    {u : ℝ × ℝ → M} (hu : IsRecenteredFloerPairOfPants σ c K J (fun q ↦ (x q).val) u)
    (hc : |c| ≤ 1) (hc' : |1 - c| ≤ 1)
    (hu' : IsRecenteredFloerPairOfPants σ (1 - c) K' J' (fun q ↦ (x' q).val)
      fun z ↦ u ((1, 0) - z))
    (hx : ∀ q t, (x' q).val t = exchangeEndData (fun q ↦ (x q).val) q t)
    (κ : ∀ q, OrbitCapClass a ch (x q)) :
    hu'.index hσ hch (contMDiff_uncurry_exchangeEndData hHs) hc' (OrbitCapClass.exchange hx κ) =
      hu.index hσ hch hHs hc κ := by
  rw [index_def, index_def,
    hu.productClass_exchange ⟨by linarith [(abs_le.1 hc').2], (abs_le.1 hc).2⟩ hu' hx,
    ← CappedOrbit.exchangeZero_mk, ← CappedOrbit.exchangeOne_mk, ← CappedOrbit.exchangeInf_mk,
    CappedOrbit.hamiltonianGrading_exchangeZero hσ hch hHs (hH .one),
    CappedOrbit.hamiltonianGrading_exchangeOne hσ hch hHs (hH .zero),
    CappedOrbit.hamiltonianGrading_exchangeInf hσ hch hHs (hH .inf)]
  ring

variable (hK : ∀ z ∈ thricePuncturedSphereReal, ∀ y,
    K' (equivRealProdCLM.symm z) y = -K (1 - equivRealProdCLM.symm z) y)
  (hJ : ∀ z ∈ thricePuncturedSphereReal, J' z = J ((1, 0) - z))
  (hH : ∀ q, Periodic (H q) 1)

include hK hJ hH

/-- **The exchange of the inputs is a bijection of the rigid spaces, class by class.** Let
`0 ≤ c ≤ 1`, and let `K'(w) = -K(1 - w)` and `J'(z) = J(1 - z)` on the pair of pants. A map `f` is a
rigid Floer pair of pants recentred at `c` of class `A` for `K` and `J` exactly when `z ↦ f(1 - z)`
is one recentred at `1 - c` for `K'` and `J'`, relative to the exchanged cap classes. -/
theorem comp_exchangeHomeomorph_mem_rigidRecenteredFloerPairOfPantsSpace_iff
    (hc : |c| ≤ 1) (hc' : |1 - c| ≤ 1)
    (hx : ∀ q t, (x' q).val t = exchangeEndData (fun q ↦ (x q).val) q t)
    (κ : ∀ q, OrbitCapClass a ch (x q)) (A : SphericalPeriodGroup a ch)
    (f : C(thricePuncturedSphereReal, M)) :
    f.comp exchangeHomeomorph.toContinuousMap ∈
      rigidRecenteredFloerPairOfPantsSpace hσ hch (contMDiff_uncurry_exchangeEndData hHs) K' J'
        hc' (OrbitCapClass.exchange hx κ) A ↔
      f ∈ rigidRecenteredFloerPairOfPantsSpace hσ hch hHs K J hc κ A := by
  have hxp : Periodic (x .inf).val 1 :=
    periodic_of_mem_periodicSolutions (contractiblePeriodicSolutions_subset (x .inf).property)
  have hx' : (fun q ↦ (x' q).val) = exchangeEndData fun q ↦ (x q).val :=
    funext fun q ↦ funext (hx q)
  -- A solution for either data is a solution `u` recentred at `c`, or its exchange.
  have hiff (u : ℝ × ℝ → M) :
      IsRecenteredFloerPairOfPants σ (1 - c) K' J' (fun q ↦ (x' q).val) (fun z ↦ u ((1, 0) - z)) ↔
        IsRecenteredFloerPairOfPants σ c K J (fun q ↦ (x q).val) u :=
    hx' ▸ isRecenteredFloerPairOfPants_comp_const_sub_iff hK hJ hxp
  have key {u : ℝ × ℝ → M} (hu : IsRecenteredFloerPairOfPants σ c K J (fun q ↦ (x q).val) u)
      (hfu : ∀ z, f z = u z) : f.comp exchangeHomeomorph.toContinuousMap ∈
        rigidRecenteredFloerPairOfPantsSpace hσ hch (contMDiff_uncurry_exchangeEndData hHs) K' J'
          hc' (OrbitCapClass.exchange hx κ) A ↔
      f ∈ rigidRecenteredFloerPairOfPantsSpace hσ hch hHs K J hc κ A := by
    rw [mem_rigidRecenteredFloerPairOfPantsSpace_iff_of_forall_apply_eq hfu hu,
      mem_rigidRecenteredFloerPairOfPantsSpace_iff_of_forall_apply_eq
        (u := fun z ↦ u ((1, 0) - z)) (fun z ↦ (hfu (exchangeHomeomorph z)).trans
          (congrArg u (coe_exchangeHomeomorph z))) ((hiff u).2 hu),
      hu.index_exchange hσ hch hHs hH hc hc' _ hx,
      hu.productClass_exchange ⟨by linarith [(abs_le.1 hc').2], (abs_le.1 hc).2⟩ _ hx]
  refine ⟨fun hf ↦ ?_, fun hf ↦ ?_⟩
  · obtain ⟨v, hv, -, -, hfv⟩ := mem_rigidRecenteredFloerPairOfPantsSpace.1 hf
    refine (key ((hiff fun z ↦ v ((1, 0) - z)).1 (by simpa only [sub_sub_cancel] using hv))
      fun z ↦ ?_).1 hf
    rw [← coe_exchangeHomeomorph, ← hfv]
    exact congrArg f (exchangeHomeomorph_exchangeHomeomorph z).symm
  · obtain ⟨u, hu, -, -, hfu⟩ := mem_rigidRecenteredFloerPairOfPantsSpace.1 hf
    exact (key hu hfu).2 hf

/-- **The exchange of the inputs preserves the counts, class by class.** For `0 ≤ c ≤ 1`, the number
of rigid Floer pairs of pants of class `A` recentred at `1 - c`, for the exchanged data
`K'(w) = -K(1 - w)` and `J'(z) = J(1 - z)` and the exchanged orbits with the exchanged caps, is the
number of those recentred at `c` for `K` and `J`. -/
theorem recenteredPairOfPantsCount_exchange (hc : |c| ≤ 1) (hc' : |1 - c| ≤ 1)
    (hx : ∀ q t, (x' q).val t = exchangeEndData (fun q ↦ (x q).val) q t)
    (κ : ∀ q, OrbitCapClass a ch (x q)) (A : SphericalPeriodGroup a ch) :
    recenteredPairOfPantsCount hσ hch (contMDiff_uncurry_exchangeEndData hHs) K' J'
        hc' (OrbitCapClass.exchange hx κ) A =
      recenteredPairOfPantsCount hσ hch hHs K J hc κ A := by
  let e := exchangeHomeomorph.toContinuousMap
  have hinv (f : C(thricePuncturedSphereReal, M)) : (f.comp e).comp e = f :=
    ContinuousMap.ext fun z ↦ congrArg f (exchangeHomeomorph_exchangeHomeomorph z)
  rw [recenteredPairOfPantsCount_def, recenteredPairOfPantsCount_def,
    ← ncard_preimage_of_injective_subset_range (f := fun f : C(_, M) ↦ f.comp e)
      (LeftInverse.injective (g := fun f : C(_, M) ↦ f.comp e) hinv) fun f _ ↦ ⟨_, hinv f⟩]
  exact congrArg ncard <| Set.ext
    (comp_exchangeHomeomorph_mem_rigidRecenteredFloerPairOfPantsSpace_iff hσ hch hHs hK hJ hH hc
      hc' hx κ A)

end Count

/-! ### The coefficients -/

/-- **The exchange of the inputs exchanges the arguments of the coefficients.** Let `c + c' = 1`
with `0 ≤ c` and `0 ≤ c'`, and let `K'(w) = -K(1 - w)` and `J'(z) = J(1 - z)` on the pair of pants.
The coefficient of `K'` and `J'` recentred at `c'`, at the inputs `p_1`, `p_0` and the output `p_∞`
rotated by half a period, is the coefficient of `K` and `J` recentred at `c`, at the inputs `p_0`,
`p_1` and the output `p_∞`. -/
theorem recenteredPairOfPantsKernel_exchange
    (hK : ∀ z ∈ thricePuncturedSphereReal, ∀ y,
      K' (equivRealProdCLM.symm z) y = -K (1 - equivRealProdCLM.symm z) y)
    (hJ : ∀ z ∈ thricePuncturedSphereReal, J' z = J ((1, 0) - z))
    (hH : ∀ q, Periodic (H q) 1) {c' : ℝ} (hcc : c + c' = 1) (hc : |c| ≤ 1) (hc' : |c'| ≤ 1)
    (p₀ : CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (H .zero t))
    (p₁ : CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (H .one t))
    (p₂ : CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (H .inf t)) :
    recenteredPairOfPantsKernel hσ hch (contMDiff_uncurry_exchangeEndData hHs) K' J' hc'
        (CappedOrbit.exchangeZero σ a ch H p₁) (CappedOrbit.exchangeOne σ a ch H p₀)
        (CappedOrbit.exchangeInf σ a ch H p₂) =
      recenteredPairOfPantsKernel hσ hch hHs K J hc p₀ p₁ p₂ := by
  obtain rfl : c' = 1 - c := by linarith
  let p : ∀ q, CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (H q t) := Puncture.rec p₀ p₁ p₂
  let p' : ∀ q, CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (exchangeEndData H q t) :=
    Puncture.rec (CappedOrbit.exchangeZero σ a ch H p₁) (CappedOrbit.exchangeOne σ a ch H p₀)
      (CappedOrbit.exchangeInf σ a ch H p₂)
  have hx (q : Puncture) (t : ℝ) :
      (p' q).1.val t = exchangeEndData (fun q ↦ (p q).1.val) q t := by
    cases q
    · exact (CappedOrbit.exchangeZero_fst_apply p₁ t).trans
        (congrFun (exchangeEndData_zero fun q ↦ (p q).1.val) t).symm
    · exact (CappedOrbit.exchangeOne_fst_apply p₀ t).trans
        (congrFun (exchangeEndData_one fun q ↦ (p q).1.val) t).symm
    · exact (CappedOrbit.exchangeInf_fst_apply p₂ t).trans
        (congrFun (exchangeEndData_inf fun q ↦ (p q).1.val) t).symm
  have h₀ := CappedOrbit.exchangeZero_mk (σ := σ) (x' := fun q ↦ (p' q).1) hx fun q ↦ (p q).2
  have h₁ := CappedOrbit.exchangeOne_mk (σ := σ) (x' := fun q ↦ (p' q).1) hx fun q ↦ (p q).2
  have h₂ := CappedOrbit.exchangeInf_mk (σ := σ) (x' := fun q ↦ (p' q).1) hx fun q ↦ (p q).2
  refine (congr (congrArg₂ _ h₀ h₁) h₂).trans ?_
  exact (recenteredPairOfPantsKernel_mk ..).trans ((congrArg Nat.cast
    (recenteredPairOfPantsCount_exchange hσ hch hHs hK hJ hH hc hc' hx _ 0)).trans
      (recenteredPairOfPantsKernel_mk hσ hch hHs K J hc fun q ↦ (p q).2).symm)

/-- **The coefficients of the product with exchanged inputs.** The coefficients of the pair-of-pants
product for the exchanged data are those of the member of the input-exchange family whose output end
is centred at `1`. -/
theorem pairOfPantsKernel_exchange
    (hK : ∀ z ∈ thricePuncturedSphereReal, ∀ y,
      K' (equivRealProdCLM.symm z) y = -K (1 - equivRealProdCLM.symm z) y)
    (hJ : ∀ z ∈ thricePuncturedSphereReal, J' z = J ((1, 0) - z))
    (hH : ∀ q, Periodic (H q) 1) (hc : |(1 : ℝ)| ≤ 1)
    (p₀ : CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (H .zero t))
    (p₁ : CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (H .one t))
    (p₂ : CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (H .inf t)) :
    pairOfPantsKernel hσ hch (contMDiff_uncurry_exchangeEndData hHs) K' J'
        (CappedOrbit.exchangeZero σ a ch H p₁) (CappedOrbit.exchangeOne σ a ch H p₀)
        (CappedOrbit.exchangeInf σ a ch H p₂) =
      recenteredPairOfPantsKernel hσ hch hHs K J hc p₀ p₁ p₂ := by
  rw [← recenteredPairOfPantsKernel_zero (a := a) hσ hch _ K' J' (by simp),
    recenteredPairOfPantsKernel_exchange hσ hch hHs hK hJ hH (add_zero 1) hc]

end Kernel

/-! ### The product -/

section Product

-- De Rham's theorem is available for model spaces in `Type`.
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [CompactSpace M] [T2Space M] {σ : SmoothTwoForm I M}
  {hσ₁ : IsSmoothForm I 1 σ.val} {hdσ : mextDeriv σ.val = 0}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {ch : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {K K' : ℂ → M → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → M → ℝ} {T₀ : ℝ}
  {J J' : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  (hσ : σ.IsSymplectic)
  (ha : ∀ y b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ₁ hdσ b)
  (hch : ∀ y b, ch (hurewiczIntHom M y 1 b) = hσ.isNondegenerate.firstChernHom y b)
  (hKK' : ∀ z ∈ thricePuncturedSphereReal, ∀ y,
    K' (equivRealProdCLM.symm z) y = -K (1 - equivRealProdCLM.symm z) y)
  (hJJ' : ∀ z ∈ thricePuncturedSphereReal, J' z = J ((1, 0) - z))
  (hK : ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
    ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
      (uncurry fun z x ↦ K' (equivRealProdCLM.symm z) x v) (z, x))
  (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
    K' w x = exchangeEndData H q (q.endCoord w).im x • q.endAngularForm w)
  (hH : ∀ q, Periodic (H q) 1)
  (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry (H q)))
  (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J')
    (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
  (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x,
    (hσ.isNondegenerate.symplecticFormAt x).Tames (J' z x))
  (hJe : ∀ q s t x, T₀ ≤ s → J' (positiveEndChart q (s, t)) x = Jq q t x)

include hKK' hJJ' hK hKH hH hJ hJt hJe

/-- **The action bound at the end of the input-exchange family.** Let `K'(w) = -K(1 - w)` and
`J'(z) = J(1 - z)` be Floer data for the product with exchanged inputs. The coefficients of the
solutions for `K` and `J` recentred at `1` satisfy an action bound: if the coefficient of `p_∞` at
`p_0` and `p_1` is nonzero, then `A(p_∞) ≤ A(p_0) + A(p_1) + C`, for a constant `C`. -/
theorem exists_hamiltonianAction_le_of_recenteredPairOfPantsKernel_one_ne_zero
    (hc : |(1 : ℝ)| ≤ 1) :
    ∃ C : ℝ, ∀ (p₀ : CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (H .zero t))
      (p₁ : CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (H .one t))
      (p₂ : CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (H .inf t)),
      recenteredPairOfPantsKernel hσ hch hHs K J hc p₀ p₁ p₂ ≠ 0 →
        CappedOrbit.hamiltonianAction hσ ha (hHs .inf) p₂ ≤
          CappedOrbit.hamiltonianAction hσ ha (hHs .zero) p₀ +
            CappedOrbit.hamiltonianAction hσ ha (hHs .one) p₁ + C := by
  obtain ⟨C, hC⟩ := exists_hamiltonianAction_le_of_pairOfPantsKernel_ne_zero hσ hch
    (contMDiff_uncurry_exchangeEndData hHs) ha hK hKH (periodic_exchangeEndData hH) hJ hJt hJe
  refine ⟨C, fun p₀ p₁ p₂ h ↦ ?_⟩
  have := hC _ _ _ ((pairOfPantsKernel_exchange hσ hch hHs hKK' hJJ' hH hc p₀ p₁ p₂).trans_ne h)
  rw [CappedOrbit.hamiltonianAction_exchangeZero hσ hHs ha (hH .one),
    CappedOrbit.hamiltonianAction_exchangeOne hσ hHs ha (hH .zero),
    CappedOrbit.hamiltonianAction_exchangeInf hσ hHs ha (hH .inf)] at this
  linarith

variable [PathConnectedSpace M]
  (hiso : ∀ q, ∀ y ∈ periodicSolutions
      (fun t ↦ σ.hamiltonianVectorField (exchangeEndData H q t)) 1,
    ∀ᶠ z in 𝓝 (y 0), ∀ y' ∈ periodicSolutions
      (fun t ↦ σ.hamiltonianVectorField (exchangeEndData H q t)) 1, y' 0 = z → y' = y)

include ha hiso

/-- **The coefficients at the end of the input-exchange family are completed combinations**, as
functions of the output. -/
theorem recenteredPairOfPantsKernel_one_mem_novikovModule (hc : |(1 : ℝ)| ≤ 1)
    (p₀ : CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (H .zero t))
    (p₁ : CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (H .one t)) :
    recenteredPairOfPantsKernel hσ hch hHs K J hc p₀ p₁ ∈
      NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := ch) hσ ha (hHs .inf)) := by
  refine mem_iff.2 fun C ↦ ((mem_iff.1 (pairOfPantsKernel_mem_novikovModule hσ ha hch hK hKH
    (periodic_exchangeEndData hH) (contMDiff_uncurry_exchangeEndData hHs) hJ hJt hJe hiso
    (CappedOrbit.exchangeZero σ a ch H p₁) (CappedOrbit.exchangeOne σ a ch H p₀)) C).preimage
      (CappedOrbit.exchangeInf σ a ch H).injective.injOn).subset fun p₂ ⟨h, hC⟩ ↦ ⟨?_, ?_⟩
  · rwa [pairOfPantsKernel_exchange hσ hch hHs hKK' hJJ' hH hc]
  · rwa [CappedOrbit.hamiltonianAction_exchangeInf hσ hHs ha (hH .inf)]

/-- **The product with exchanged inputs is the product at the end of the input-exchange family.**
Let `K'(w) = -K(1 - w)` and `J'(z) = J(1 - z)` be Floer data for the Hamiltonians `H_1`, `H_0` at
the inputs and `H_∞(t + 1/2)` at the output. For completed chains `f` of `H_0` and `g` of `H_1`, the
pair-of-pants product `g ⋆ f` for `K'` and `J'` is the product of `f` and `g` whose coefficients
count the rigid solutions for `K` and `J` recentred at `1`, with the output orbits rotated by half a
period. -/
theorem pushforward_kernelProduct_recenteredPairOfPantsKernel_one
    [∀ q, Finite (contractiblePeriodicSolutions
      (fun t ↦ σ.hamiltonianVectorField (exchangeEndData H q t)) 1)] (hc : |(1 : ℝ)| ≤ 1) {C : ℝ}
    (hn : ∀ p₀ p₁ p₂, recenteredPairOfPantsKernel hσ hch hHs K J hc p₀ p₁ p₂ ≠ 0 →
      CappedOrbit.hamiltonianAction hσ ha (hHs .inf) p₂ ≤
        CappedOrbit.hamiltonianAction hσ ha (hHs .zero) p₀ +
          CappedOrbit.hamiltonianAction hσ ha (hHs .one) p₁ + C)
    (f : NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := ch) hσ ha (hHs .zero)))
    (g : NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := ch) hσ ha (hHs .one))) :
    pushforward (RingHom.id (ZMod 2)) (CappedOrbit.exchangeInf σ a ch H)
        (CappedOrbit.hamiltonianAction_exchangeInf hσ hHs ha (hH .inf))
        (kernelProduct hn (recenteredPairOfPantsKernel_one_mem_novikovModule hσ ha hch hKK' hJJ' hK
          hKH hH hHs hJ hJt hJe hiso hc) f g) =
      pairOfPantsProduct hσ ha hch hK hKH (periodic_exchangeEndData hH)
        (contMDiff_uncurry_exchangeEndData hHs) hJ hJt hJe hiso
        (pushforward (RingHom.id (ZMod 2)) (CappedOrbit.exchangeZero σ a ch H)
          (CappedOrbit.hamiltonianAction_exchangeZero hσ hHs ha (hH .one)) g)
        (pushforward (RingHom.id (ZMod 2)) (CappedOrbit.exchangeOne σ a ch H)
          (CappedOrbit.hamiltonianAction_exchangeOne hσ hHs ha (hH .zero)) f) := by
  ext p
  obtain ⟨p₂, rfl⟩ := (CappedOrbit.exchangeInf σ a ch H).surjective p
  rw [pushforward_apply_val_of_injective _ _ (CappedOrbit.exchangeInf σ a ch H).injective,
    kernelProduct_apply_val, pairOfPantsProduct_apply_val,
    ← finsum_comp_equiv ((Equiv.prodComm _ _).trans ((CappedOrbit.exchangeZero σ a ch H).prodCongr
      (CappedOrbit.exchangeOne σ a ch H)))]
  refine finsum_congr fun q ↦ ?_
  simp only [Equiv.trans_apply, Equiv.prodComm_apply, Equiv.prodCongr_apply, Prod.map_fst,
    Prod.map_snd, Prod.fst_swap, Prod.snd_swap, RingHom.id_apply,
    pushforward_apply_val_of_injective _ _ (Equiv.injective _),
    pairOfPantsKernel_exchange hσ hch hHs hKK' hJJ' hH hc]
  rw [mul_comm (f.val q.1)]

end Product

end TauCeti.SmoothTwoForm
