/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.Orbit.Exchange
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.AlmostComplex.Manifold.Exchange
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Exchange
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Exchange.ModuliSpace.Count
public import TauCeti.RingTheory.NovikovModule.Pushforward
import TauCeti.Analysis.Complex.RealChart
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Exchange.ModuliSpace.InputExchange

/-!
# The exchange of the inputs preserves the counts of Floer pairs of pants

Graded commutativity of the pair-of-pants product on a closed symplectic manifold `(M, σ)` compares
the products of `a` and `b` in the two orders. The exchange `w ↦ 1 - w` of the two inputs of
`S = ℂ ∖ {0, 1}` moves the output end, so the comparison runs through operations `m_c`, `0 ≤ c ≤ 1`,
of data whose output end is recentred at `c`
(`TauCeti.SmoothTwoForm.recenteredPairOfPantsKernel`). At `c = 0` this is the pair-of-pants product.
This file identifies the other end `c = 1`: it is the pair-of-pants product with exchanged inputs.

Let `K'(w) = -K(1 - w)` and `J'(z) = J(1 - z)` be the exchanged data. Then `u ↦ u(1 - ·)` is a
bijection from the Floer pairs of pants for `K`, `J` recentred at `c` to those for `K'`, `J'`
recentred at `1 - c`, and it preserves the class relative to caps of the orbits
(`TauCeti.SmoothTwoForm.IsRecenteredFloerPairOfPants.productClass_exchange`). The input orbits are
exchanged and the output orbit is rotated by half a period, which preserves the gradings if `H_∞`
has period one in time (`TauCeti.Floer.CappedOrbit.hamiltonianGrading_exchangeInf`). So the
bijection preserves the index, and hence it matches the rigid solutions of every class.

* The counts agree class by class, and the coefficient of `p_∞` in `m_c(p_0, p_1)` for `K`, `J` is
  the coefficient of the rotated `p_∞` in `m_{1 - c}(p_1, p_0)` for `K'`, `J'`.
* At `c = 1` the second operation is the pair-of-pants product. So the pair-of-pants product
  `b ⋆' a` of completed chains for the exchanged data has, at the rotated output orbits, the
  coefficients of `m_1(a, b)`. In other words, the rotation of the output carries the product
  `m_1(a, b)` of completed chains to `b ⋆' a`. The chains are carried along the bijections of capped
  orbits `TauCeti.Floer.CappedOrbit.exchangeZero` and `TauCeti.Floer.CappedOrbit.exchangeOne`, which
  preserve the action.
* The input-exchange family `TauCeti.Floer.exchangePerturbation H c`, with the almost complex
  structures `TauCeti.SmoothTwoForm.Compatible.exchangeAlmostComplex`, is of this form at `c = 1`,
  where the exchanged data are the pair-of-pants data of the exchanged Hamiltonians and almost
  complex structures.

The solutions are matched one by one, so no transversality, finiteness or compactness is assumed.
The chain homotopy between `m_0` and `m_1` is not constructed here, so commutativity of the product
on homology is not proved.

## Main results

In the namespace `TauCeti.SmoothTwoForm`:

* `IsRecenteredFloerPairOfPants.index_exchange`: the exchange preserves the index.
* `comp_exchangeHomeomorph_mem_rigidRecenteredFloerPairOfPantsSpace_iff`: the exchange is a
  bijection of the rigid spaces, class by class.
* `recenteredPairOfPantsCount_exchange`: the exchange preserves the counts in every class.
* `recenteredPairOfPantsKernel_exchange`: the exchange preserves the coefficients.
* `pairOfPantsCount_exchange` and `pairOfPantsKernel_exchange`: at `c = 1` the counts and the
  coefficients are those of the pair-of-pants product with exchanged inputs.
* `pairOfPantsKernel_exchange_exchangePerturbation`: the case of the input-exchange family.
* `pairOfPantsProduct_exchange_val`: the pair-of-pants product with exchanged inputs in terms of
  `m_1`.
* `exists_hamiltonianAction_le_of_recenteredPairOfPantsKernel_one_ne_zero` and
  `recenteredPairOfPantsKernel_one_mem_novikovModule`: the action bound for the coefficients of
  `m_1`, and their completeness as functions of the output, so that `m_1` is defined on completed
  chains.
* `pushforward_kernelProduct_recenteredPairOfPantsKernel_one`: the pair-of-pants product with
  exchanged inputs is the operation `m_1` on completed chains, with the output rotated.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the graded commutativity of the pair-of-pants product.
* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on
  capped orbits and the coefficients of the product.
-/

public section

noncomputable section

open Complex Function Set TauCeti.ThricePuncturedSphere AlgebraicTopology HomotopyGroup
open scoped Manifold Topology

namespace TauCeti.SmoothTwoForm

open Floer NovikovModule TauCeti.ThricePuncturedSphere.Puncture

section Exchange

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [CompactSpace M] [T2Space M] {σ : SmoothTwoForm I M}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {ch : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {c : ℝ} {K K' : ℂ → M → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → M → ℝ}
  {J J' : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  (hσ : σ.IsSymplectic)
  (hch : ∀ y b, ch (hurewiczIntHom M y 1 b) = hσ.isNondegenerate.firstChernHom y b)
  (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry (H q)))
  (hH : Periodic (H .inf) 1)

section Count

variable {x : ∀ q, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1}
  {x' : ∀ q, contractiblePeriodicSolutions
    (fun t ↦ σ.hamiltonianVectorField (exchangeEndData H q t)) 1}
  (hx : ∀ q t, (x' q).val t = exchangeEndData (fun q ↦ (x q).val) q t)

include hH in
/-- **The exchange of the inputs preserves the index of a recentred Floer pair of pants.** Let `u`
be a Floer pair of pants recentred at `c`, for Hamiltonians `H_q` on the ends, where `H_∞` has
period one in time. The exchanged pair of pants `z ↦ u (1 - z)`, recentred at `1 - c`, has the
exchanged orbits as asymptotic loops (`TauCeti.Floer.exchangeEndData`). Its index is that of `u`. -/
theorem IsRecenteredFloerPairOfPants.index_exchange {u : ℝ × ℝ → M}
    (hu : IsRecenteredFloerPairOfPants σ c K J (fun q ↦ (x q).val) u)
    (hu' : IsRecenteredFloerPairOfPants σ (1 - c) K' J' (fun q ↦ (x' q).val)
      fun z ↦ u ((1, 0) - z))
    (hc : |c| ≤ 1) (hc' : |1 - c| ≤ 1) (κ : ∀ q, OrbitCapClass a ch (x q)) :
    hu'.index hσ hch (contMDiff_uncurry_exchangeEndData hHs) hc' (OrbitCapClass.exchange hx κ) =
      hu.index hσ hch hHs hc κ := by
  rw [index_def, index_def, ← CappedOrbit.exchangeZero_mk hx, ← CappedOrbit.exchangeOne_mk hx,
    ← CappedOrbit.exchangeInf_mk hx, CappedOrbit.hamiltonianGrading_exchangeZero hσ hHs hch,
    CappedOrbit.hamiltonianGrading_exchangeOne hσ hHs hch,
    CappedOrbit.hamiltonianGrading_exchangeInf hσ hHs hch hH,
    hu.productClass_exchange ⟨by linarith [abs_le.1 hc'], (abs_le.1 hc).2⟩ hu' hx κ]
  ring

variable (hK : ∀ z ∈ thricePuncturedSphereReal, ∀ y,
    K' (equivRealProdCLM.symm z) y = -K (1 - equivRealProdCLM.symm z) y)
  (hJ : ∀ z ∈ thricePuncturedSphereReal, J' z = J ((1, 0) - z))

include hH hK hJ

/-- **The exchange of the inputs is a bijection of the rigid spaces, class by class.** Let
`K'(w) = -K(1 - w)` and `J'(z) = J(1 - z)` on the pair of pants. A map `f` is a rigid Floer pair of
pants of class `A` for `K`, `J`, recentred at `c`, exactly when `z ↦ f(1 - z)` is one for `K'`,
`J'`, recentred at `1 - c`, relative to the exchanged cap classes. -/
theorem comp_exchangeHomeomorph_mem_rigidRecenteredFloerPairOfPantsSpace_iff
    (hc : |c| ≤ 1) (hc' : |1 - c| ≤ 1) (κ : ∀ q, OrbitCapClass a ch (x q))
    (A : SphericalPeriodGroup a ch) (f : C(thricePuncturedSphereReal, M)) :
    f.comp exchangeHomeomorph.toContinuousMap ∈
      rigidRecenteredFloerPairOfPantsSpace hσ hch (contMDiff_uncurry_exchangeEndData hHs) hc' K' J'
        (OrbitCapClass.exchange hx κ) A ↔
      f ∈ rigidRecenteredFloerPairOfPantsSpace hσ hch hHs hc K J κ A := by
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
        rigidRecenteredFloerPairOfPantsSpace hσ hch (contMDiff_uncurry_exchangeEndData hHs) hc'
          K' J' (OrbitCapClass.exchange hx κ) A ↔
      f ∈ rigidRecenteredFloerPairOfPantsSpace hσ hch hHs hc K J κ A := by
    rw [mem_rigidRecenteredFloerPairOfPantsSpace_iff_of_forall_apply_eq hfu hu,
      mem_rigidRecenteredFloerPairOfPantsSpace_iff_of_forall_apply_eq
        (u := fun z ↦ u ((1, 0) - z)) (fun z ↦ (hfu (exchangeHomeomorph z)).trans
          (congrArg u (coe_exchangeHomeomorph z))) ((hiff u).2 hu),
      hu.index_exchange hσ hch hHs hH hx _ hc hc',
      hu.productClass_exchange ⟨by linarith [(abs_le.1 hc').2], (abs_le.1 hc).2⟩ _ hx]
  refine ⟨fun hf ↦ ?_, fun hf ↦ ?_⟩
  · obtain ⟨v, hv, -, -, hfv⟩ := mem_rigidRecenteredFloerPairOfPantsSpace.1 hf
    refine (key ((hiff fun z ↦ v ((1, 0) - z)).1 (by simpa only [sub_sub_cancel] using hv))
      fun z ↦ ?_).1 hf
    rw [← coe_exchangeHomeomorph, ← hfv]
    exact congrArg f (exchangeHomeomorph_exchangeHomeomorph z).symm
  · obtain ⟨u, hu, -, -, hfu⟩ := mem_rigidRecenteredFloerPairOfPantsSpace.1 hf
    exact (key hu hfu).2 hf

/-- **The exchange of the inputs preserves the counts of rigid Floer pairs of pants.** Let
`K'(w) = -K(1 - w)` and `J'(z) = J(1 - z)` on the pair of pants. The number of rigid Floer pairs of
pants of class `A` for `K'`, `J'`, recentred at `1 - c`, with the exchanged orbits and cap classes
(`TauCeti.Floer.OrbitCapClass.exchange`), is the number of those for `K`, `J`, recentred at `c`,
with the original orbits and cap classes. The bijection is `u ↦ u(1 - ·)`. -/
theorem recenteredPairOfPantsCount_exchange (hc : |c| ≤ 1) (hc' : |1 - c| ≤ 1)
    (κ : ∀ q, OrbitCapClass a ch (x q)) (A : SphericalPeriodGroup a ch) :
    recenteredPairOfPantsCount hσ hch (contMDiff_uncurry_exchangeEndData hHs) hc' K' J'
        (OrbitCapClass.exchange hx κ) A =
      recenteredPairOfPantsCount hσ hch hHs hc K J κ A := by
  let e := exchangeHomeomorph.toContinuousMap
  have hinv (f : C(thricePuncturedSphereReal, M)) : (f.comp e).comp e = f :=
    ContinuousMap.ext fun z ↦ congrArg f (exchangeHomeomorph_exchangeHomeomorph z)
  rw [recenteredPairOfPantsCount_def, recenteredPairOfPantsCount_def,
    ← ncard_preimage_of_injective_subset_range (f := fun f : C(_, M) ↦ f.comp e)
      (LeftInverse.injective (g := fun f : C(_, M) ↦ f.comp e) hinv) fun f _ ↦ ⟨_, hinv f⟩]
  exact congrArg ncard <| Set.ext
    (comp_exchangeHomeomorph_mem_rigidRecenteredFloerPairOfPantsSpace_iff hσ hch hHs hH hx hK hJ hc
      hc' κ A)

/-- **The end `c = 1` counts the pairs of pants with exchanged inputs.** Let `K'(w) = -K(1 - w)` and
`J'(z) = J(1 - z)` on the pair of pants. The number of rigid Floer pairs of pants of class `A` for
`K'`, `J'`, with the exchanged orbits and cap classes, is the number of those for `K`, `J` with the
output end recentred at `1`, with the original orbits and cap classes. -/
theorem pairOfPantsCount_exchange (κ : ∀ q, OrbitCapClass a ch (x q))
    (A : SphericalPeriodGroup a ch) :
    pairOfPantsCount hσ hch (contMDiff_uncurry_exchangeEndData hHs) K' J'
        (OrbitCapClass.exchange hx κ) A =
      recenteredPairOfPantsCount hσ hch hHs abs_one.le K J κ A := by
  rw [← recenteredPairOfPantsCount_exchange hσ hch hHs hH hx hK hJ abs_one.le (by simp) κ A]
  simp only [sub_self, recenteredPairOfPantsCount_zero]

end Count

section Kernel

variable (hK : ∀ z ∈ thricePuncturedSphereReal, ∀ y,
    K' (equivRealProdCLM.symm z) y = -K (1 - equivRealProdCLM.symm z) y)
  (hJ : ∀ z ∈ thricePuncturedSphereReal, J' z = J ((1, 0) - z))
  (p₀ : CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (H .zero t))
  (p₁ : CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (H .one t))
  (p₂ : CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (H .inf t))

include hH hK hJ

/-- **The exchange of the inputs preserves the coefficients.** Let `K'(w) = -K(1 - w)` and
`J'(z) = J(1 - z)` on the pair of pants. The coefficient of the rotated capped orbit `p_∞` in the
operation `m_{1 - c}(p_1, p_0)` for `K'`, `J'` is the coefficient of `p_∞` in `m_c(p_0, p_1)` for
`K`, `J`. -/
theorem recenteredPairOfPantsKernel_exchange (hc : |c| ≤ 1) (hc' : |1 - c| ≤ 1) :
    recenteredPairOfPantsKernel hσ hch (contMDiff_uncurry_exchangeEndData hHs) hc' K' J'
        (CappedOrbit.exchangeZero H p₁) (CappedOrbit.exchangeOne H p₀)
        (CappedOrbit.exchangeInf H p₂) =
      recenteredPairOfPantsKernel hσ hch hHs hc K J p₀ p₁ p₂ := by
  let p : ∀ q, CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (H q t) := Puncture.rec p₀ p₁ p₂
  let p' : ∀ q, CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (exchangeEndData H q t) :=
    Puncture.rec (CappedOrbit.exchangeZero H p₁) (CappedOrbit.exchangeOne H p₀)
      (CappedOrbit.exchangeInf H p₂)
  have hx (q : Puncture) (t : ℝ) :
      (p' q).1.val t = exchangeEndData (fun q ↦ (p q).1.val) q t := by
    cases q <;> simp [p, p']
  have h₀ := CappedOrbit.exchangeZero_mk hx fun q ↦ (p q).2
  have h₁ := CappedOrbit.exchangeOne_mk hx fun q ↦ (p q).2
  have h₂ := CappedOrbit.exchangeInf_mk hx fun q ↦ (p q).2
  refine (congr (congr (congrArg _ h₀) h₁) h₂).trans <| (recenteredPairOfPantsKernel_mk hσ hch _ hc'
    K' J' (OrbitCapClass.exchange hx fun q ↦ (p q).2)).trans ?_
  rw [recenteredPairOfPantsCount_exchange hσ hch hHs hH hx hK hJ hc hc']
  exact (recenteredPairOfPantsKernel_mk hσ hch hHs hc K J fun q ↦ (p q).2).symm

/-- **The end `c = 1` is the pair-of-pants product with exchanged inputs.** Let `K'(w) = -K(1 - w)`
and `J'(z) = J(1 - z)` on the pair of pants. The coefficient of the rotated capped orbit `p_∞` in
the pair-of-pants product of `p_1` and `p_0` for `K'`, `J'` is the coefficient of `p_∞` in the
operation `m_1(p_0, p_1)` for `K`, `J`. -/
theorem pairOfPantsKernel_exchange :
    pairOfPantsKernel hσ hch (contMDiff_uncurry_exchangeEndData hHs) K' J'
        (CappedOrbit.exchangeZero H p₁) (CappedOrbit.exchangeOne H p₀)
        (CappedOrbit.exchangeInf H p₂) =
      recenteredPairOfPantsKernel hσ hch hHs abs_one.le K J p₀ p₁ p₂ := by
  rw [← recenteredPairOfPantsKernel_exchange hσ hch hHs hH hK hJ p₀ p₁ p₂ abs_one.le (by simp)]
  simp only [sub_self, recenteredPairOfPantsKernel_zero]

omit hK hJ in
/-- **The end of the input-exchange family.** Let `K` and `J` be the member `c = 1` of the
input-exchange family of the end Hamiltonians `H_q` and the end structures `J_q`, and let `K'` and
`J'` be the pair-of-pants data of the exchanged Hamiltonians and structures. The coefficients of the
pair-of-pants product for `K'`, `J'` are those of `m_1` for `K`, `J`, with exchanged inputs and the
output rotated by half a period. The almost complex structures are only prescribed on the pair of
pants. -/
theorem pairOfPantsKernel_exchange_exchangePerturbation
    {J₀ : SmoothAlmostComplexStructure I M} (h₀ : σ.Compatible J₀)
    {Je : Puncture → ℝ → SmoothAlmostComplexStructure I M} (hJe : ∀ q t, σ.Tames (Je q t))
    (hJe' : ∀ q t, σ.Tames (exchangeEndData Je q t)) (hJp : Periodic (Je .inf) 1)
    (hJ : ∀ z ∈ thricePuncturedSphereReal, J z =
      (h₀.exchangeAlmostComplex Je hJe 1 (equivRealProdCLM.symm z)).almostComplexStructureAt)
    (hJ' : ∀ (z : ℝ × ℝ) (hz : z ∈ thricePuncturedSphereReal), J' z =
      (h₀.pairOfPantsAlmostComplex (exchangeEndData Je) hJe'
        ⟨equivRealProdCLM.symm z, hz⟩).almostComplexStructureAt) :
    pairOfPantsKernel hσ hch (contMDiff_uncurry_exchangeEndData hHs)
        (pairOfPantsPerturbation (exchangeEndData H)) J'
        (CappedOrbit.exchangeZero H p₁) (CappedOrbit.exchangeOne H p₀)
        (CappedOrbit.exchangeInf H p₂) =
      recenteredPairOfPantsKernel hσ hch hHs abs_one.le (exchangePerturbation H 1) J p₀ p₁ p₂ := by
  refine pairOfPantsKernel_exchange hσ hch hHs hH (fun z _ y ↦ ?_) (fun z hz ↦ ?_) p₀ p₁ p₂
  · rw [exchangePerturbation_one hH, sub_sub_cancel, neg_neg]
  · rw [hJ' z hz, hJ _ ((const_sub_mem_thricePuncturedSphereReal_iff z).2 hz),
      ← h₀.exchangeAlmostComplex_one Je hJe hJp hJe', Complex.equivRealProdCLM_symm_prodMk_zero_sub,
      ofReal_one]

end Kernel

end Exchange

section Product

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
  {K K' : ℂ → M → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → M → ℝ} {T₀ : ℝ}
  {J J' : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

/-- **The pair-of-pants product with exchanged inputs.** Let `f` and `g` be completed Floer chains
of `H_0` and `H_1`. Let `K'` and `J'` be data which define a pair-of-pants product `⋆'` for the
exchanged end data, and let `K(w) = -K'(1 - w)` and `J(z) = J'(1 - z)` on the pair of pants, so that
`K` and `J` have their output end recentred at `1`. Then the coefficient of `g ⋆' f` at the capped
orbit `p_∞` rotated by half a period is `∑ f(p_0) g(p_1) m_1(p_0, p_1; p_∞)`, with the coefficients
`TauCeti.SmoothTwoForm.recenteredPairOfPantsKernel` of `K` and `J`. The chains `g` and `f` are
carried to the exchanged end data by the bijections of capped orbits
`TauCeti.Floer.CappedOrbit.exchangeZero` and `TauCeti.Floer.CappedOrbit.exchangeOne`. -/
theorem pairOfPantsProduct_exchange_val (hσ : σ.IsSymplectic)
    (ha : ∀ y b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ₁ hdσ b)
    (hch : ∀ y b, ch (hurewiczIntHom M y 1 b) = hσ.isNondegenerate.firstChernHom y b)
    (hKs : ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
      ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
        (uncurry fun z x ↦ K' (equivRealProdCLM.symm z) x v) (z, x))
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K' w x = exchangeEndData H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry (H q)))
    (hJs : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J')
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x,
      (hσ.isNondegenerate.symplecticFormAt x).Tames (J' z x))
    (hJe : ∀ q s t x, T₀ ≤ s → J' (positiveEndChart q (s, t)) x = Jq q t x)
    (hiso : ∀ q, ∀ y ∈ periodicSolutions
        (fun t ↦ σ.hamiltonianVectorField (exchangeEndData H q t)) 1,
      ∀ᶠ z in 𝓝 (y 0), ∀ y' ∈ periodicSolutions
        (fun t ↦ σ.hamiltonianVectorField (exchangeEndData H q t)) 1, y' 0 = z → y' = y)
    [∀ q, Finite (contractiblePeriodicSolutions
      (fun t ↦ σ.hamiltonianVectorField (exchangeEndData H q t)) 1)]
    (hK : ∀ z ∈ thricePuncturedSphereReal, ∀ y,
      K' (equivRealProdCLM.symm z) y = -K (1 - equivRealProdCLM.symm z) y)
    (hJ : ∀ z ∈ thricePuncturedSphereReal, J' z = J ((1, 0) - z))
    (f : NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := ch) hσ ha (hHs .zero)))
    (g : NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := ch) hσ ha (hHs .one)))
    (p₂ : CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (H .inf t)) :
    (pairOfPantsProduct hσ ha hch hKs hKH (periodic_exchangeEndData hH)
        (contMDiff_uncurry_exchangeEndData hHs) hJs hJt hJe hiso
        (pushforward (RingHom.id (ZMod 2)) (CappedOrbit.exchangeZero H)
          (CappedOrbit.hamiltonianAction_exchangeZero hσ hHs ha) g)
        (pushforward (RingHom.id (ZMod 2)) (CappedOrbit.exchangeOne H)
          (CappedOrbit.hamiltonianAction_exchangeOne hσ hHs ha) f)).val
        (CappedOrbit.exchangeInf H p₂) =
      ∑ᶠ p : CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H .zero t)) ×
          CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H .one t)),
        f.val p.1 * g.val p.2 *
          recenteredPairOfPantsKernel hσ hch hHs abs_one.le K J p.1 p.2 p₂ := by
  rw [pairOfPantsProduct_apply_val, ← finsum_comp_equiv ((Equiv.prodComm _ _).trans
    ((CappedOrbit.exchangeZero H).prodCongr (CappedOrbit.exchangeOne H)))]
  refine finsum_congr fun p ↦ ?_
  simp only [Equiv.trans_apply, Equiv.prodComm_apply, Equiv.prodCongr_apply, Prod.map_fst,
    Prod.map_snd, Prod.fst_swap, Prod.snd_swap]
  rw [pushforward_apply_val_of_injective _ _ (CappedOrbit.exchangeZero H).injective,
    pushforward_apply_val_of_injective _ _ (CappedOrbit.exchangeOne H).injective,
    pairOfPantsKernel_exchange hσ hch hHs (hH .inf) hK hJ p.1 p.2 p₂, RingHom.id_apply,
    RingHom.id_apply, mul_comm (g.val p.2)]

end Product

/-! ### The operation `m_1` on completed chains -/

section Completed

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
  (hKs : ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
    ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
      (uncurry fun z x ↦ K' (equivRealProdCLM.symm z) x v) (z, x))
  (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
    K' w x = exchangeEndData H q (q.endCoord w).im x • q.endAngularForm w)
  (hH : ∀ q, Periodic (H q) 1)
  (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry (H q)))
  (hJs : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J')
    (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
  (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x,
    (hσ.isNondegenerate.symplecticFormAt x).Tames (J' z x))
  (hJe : ∀ q s t x, T₀ ≤ s → J' (positiveEndChart q (s, t)) x = Jq q t x)
  (hK : ∀ z ∈ thricePuncturedSphereReal, ∀ y,
    K' (equivRealProdCLM.symm z) y = -K (1 - equivRealProdCLM.symm z) y)
  (hJ : ∀ z ∈ thricePuncturedSphereReal, J' z = J ((1, 0) - z))

include hKs hKH hH hJs hJt hJe hK hJ

/-- **The action bound for `m_1`.** Let `K'(w) = -K(1 - w)` and `J'(z) = J(1 - z)` be Floer data for
the product with exchanged inputs. The coefficients of the operation `m_1` of `K` and `J` satisfy an
action bound: if the coefficient of `p_∞` at `p_0` and `p_1` is nonzero, then
`A(p_∞) ≤ A(p_0) + A(p_1) + C`, for a constant `C`. -/
theorem exists_hamiltonianAction_le_of_recenteredPairOfPantsKernel_one_ne_zero :
    ∃ C : ℝ, ∀ (p₀ : CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (H .zero t))
      (p₁ : CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (H .one t))
      (p₂ : CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (H .inf t)),
      recenteredPairOfPantsKernel hσ hch hHs abs_one.le K J p₀ p₁ p₂ ≠ 0 →
        CappedOrbit.hamiltonianAction hσ ha (hHs .inf) p₂ ≤
          CappedOrbit.hamiltonianAction hσ ha (hHs .zero) p₀ +
            CappedOrbit.hamiltonianAction hσ ha (hHs .one) p₁ + C := by
  obtain ⟨C, hC⟩ := exists_hamiltonianAction_le_of_pairOfPantsKernel_ne_zero hσ hch
    (contMDiff_uncurry_exchangeEndData hHs) ha hKs hKH (periodic_exchangeEndData hH) hJs hJt hJe
  refine ⟨C, fun p₀ p₁ p₂ h ↦ ?_⟩
  have := hC _ _ _
    ((pairOfPantsKernel_exchange hσ hch hHs (hH .inf) hK hJ p₀ p₁ p₂).trans_ne h)
  rw [CappedOrbit.hamiltonianAction_exchangeZero hσ hHs ha,
    CappedOrbit.hamiltonianAction_exchangeOne hσ hHs ha,
    CappedOrbit.hamiltonianAction_exchangeInf hσ hHs ha (hH .inf)] at this
  linarith

variable [PathConnectedSpace M]
  (hiso : ∀ q, ∀ y ∈ periodicSolutions
      (fun t ↦ σ.hamiltonianVectorField (exchangeEndData H q t)) 1,
    ∀ᶠ z in 𝓝 (y 0), ∀ y' ∈ periodicSolutions
      (fun t ↦ σ.hamiltonianVectorField (exchangeEndData H q t)) 1, y' 0 = z → y' = y)

include ha hiso

/-- **The coefficients of `m_1` are completed combinations**, as functions of the output. -/
theorem recenteredPairOfPantsKernel_one_mem_novikovModule
    (p₀ : CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (H .zero t))
    (p₁ : CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (H .one t)) :
    recenteredPairOfPantsKernel hσ hch hHs abs_one.le K J p₀ p₁ ∈
      NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := ch) hσ ha (hHs .inf)) := by
  refine mem_iff.2 fun C ↦ ((mem_iff.1 (pairOfPantsKernel_mem_novikovModule hσ ha hch hKs hKH
    (periodic_exchangeEndData hH) (contMDiff_uncurry_exchangeEndData hHs) hJs hJt hJe hiso
    (CappedOrbit.exchangeZero H p₁) (CappedOrbit.exchangeOne H p₀)) C).preimage
      (CappedOrbit.exchangeInf H).injective.injOn).subset fun p₂ ⟨h, hC⟩ ↦ ⟨?_, ?_⟩
  · rwa [pairOfPantsKernel_exchange hσ hch hHs (hH .inf) hK hJ]
  · rwa [CappedOrbit.hamiltonianAction_exchangeInf hσ hHs ha (hH .inf)]

/-- **The product with exchanged inputs is the operation `m_1`.** Let `K'(w) = -K(1 - w)` and
`J'(z) = J(1 - z)` be data which define a pair-of-pants product `⋆'` for the exchanged end data. For
completed chains `f` of `H_0` and `g` of `H_1`, the product `g ⋆' f` is the product of `f` and `g`
with the coefficients `TauCeti.SmoothTwoForm.recenteredPairOfPantsKernel` of `K` and `J` recentred
at `1`, with the output orbits rotated by half a period. This is
`TauCeti.SmoothTwoForm.pairOfPantsProduct_exchange_val` as an equality of completed chains. -/
theorem pushforward_kernelProduct_recenteredPairOfPantsKernel_one
    [∀ q, Finite (contractiblePeriodicSolutions
      (fun t ↦ σ.hamiltonianVectorField (exchangeEndData H q t)) 1)] {C : ℝ}
    (hn : ∀ p₀ p₁ p₂, recenteredPairOfPantsKernel hσ hch hHs abs_one.le K J p₀ p₁ p₂ ≠ 0 →
      CappedOrbit.hamiltonianAction hσ ha (hHs .inf) p₂ ≤
        CappedOrbit.hamiltonianAction hσ ha (hHs .zero) p₀ +
          CappedOrbit.hamiltonianAction hσ ha (hHs .one) p₁ + C)
    (f : NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := ch) hσ ha (hHs .zero)))
    (g : NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := ch) hσ ha (hHs .one))) :
    pushforward (RingHom.id (ZMod 2)) (CappedOrbit.exchangeInf H)
        (CappedOrbit.hamiltonianAction_exchangeInf hσ hHs ha (hH .inf))
        (kernelProduct hn (recenteredPairOfPantsKernel_one_mem_novikovModule hσ ha hch hKs hKH hH
          hHs hJs hJt hJe hK hJ hiso) f g) =
      pairOfPantsProduct hσ ha hch hKs hKH (periodic_exchangeEndData hH)
        (contMDiff_uncurry_exchangeEndData hHs) hJs hJt hJe hiso
        (pushforward (RingHom.id (ZMod 2)) (CappedOrbit.exchangeZero H)
          (CappedOrbit.hamiltonianAction_exchangeZero hσ hHs ha) g)
        (pushforward (RingHom.id (ZMod 2)) (CappedOrbit.exchangeOne H)
          (CappedOrbit.hamiltonianAction_exchangeOne hσ hHs ha) f) := by
  ext p
  obtain ⟨p₂, rfl⟩ := (CappedOrbit.exchangeInf H).surjective p
  rw [pushforward_apply_val_of_injective _ _ (CappedOrbit.exchangeInf H).injective,
    kernelProduct_apply_val, RingHom.id_apply]
  exact (pairOfPantsProduct_exchange_val hσ ha hch hKs hKH hH hHs hJs hJt hJe hiso hK hJ f g
    p₂).symm

end Completed

end TauCeti.SmoothTwoForm
