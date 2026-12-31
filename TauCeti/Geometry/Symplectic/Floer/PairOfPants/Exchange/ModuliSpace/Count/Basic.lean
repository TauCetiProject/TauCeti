/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Exchange.ModuliSpace.Index
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace.Count.Product

/-!
# Counting rigid recentred Floer pairs of pants

The graded commutativity of the pair-of-pants product is proved with a family of Floer problems on
the pair of pants `S = ℂ ∖ {0, 1}`, for `0 ≤ c ≤ 1`, whose output end is centred at `c` instead of
`0`. This file counts the rigid solutions of one member of such a family in a closed symplectic
manifold. For `|c| ≤ 1` and Floer data `K`, `J`, let `u` run over the Floer pairs of pants
recentred at `c` (`TauCeti.SmoothTwoForm.IsRecenteredFloerPairOfPants`) with contractible orbits
`x_q` at the ends, and let `κ_q` be cap classes of the orbits. The solutions of index zero are
sorted by their class relative to the `κ_q`, and counted in every class.

For `c = 0` these are the counts which define the pair-of-pants product
(`TauCeti.SmoothTwoForm.pairOfPantsCount`, `TauCeti.SmoothTwoForm.pairOfPantsKernel`). As there, the
count is `Set.ncard`, which is `0` for an infinite set.

## Main definitions

In the namespace `TauCeti.SmoothTwoForm`:

* `rigidRecenteredFloerPairOfPantsSpace`: the rigid solutions recentred at `c` of class `A`.
* `recenteredPairOfPantsCount`: their number.
* `recenteredPairOfPantsKernel`: the count modulo two in the class `0`, as a function of three
  capped orbits.

## Main results

In the namespace `TauCeti.SmoothTwoForm`:

* `rigidRecenteredFloerPairOfPantsSpace_zero`, `recenteredPairOfPantsCount_zero` and
  `recenteredPairOfPantsKernel_zero`: at `c = 0` these are the space, the count and the kernel of
  the pair-of-pants product.
* `rigidRecenteredFloerPairOfPantsSpace_vadd` and `recenteredPairOfPantsCount_vadd`: the recapping
  laws.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the graded commutativity of the pair-of-pants product.
-/

public section

noncomputable section

open Function Set TauCeti.ThricePuncturedSphere AlgebraicTopology HomotopyGroup
open scoped Manifold

namespace TauCeti.SmoothTwoForm

open Floer TauCeti.ThricePuncturedSphere.Puncture

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [CompactSpace M] [T2Space M] {σ : SmoothTwoForm I M}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {ch : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {H : Puncture → ℝ → M → ℝ} {c : ℝ}
  (hσ : σ.IsSymplectic)
  (hch : ∀ y b, ch (hurewiczIntHom M y 1 b) = hσ.isNondegenerate.firstChernHom y b)
  (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry (H q)))
  (K : ℂ → M → ℂ →L[ℝ] ℝ) (J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x))
  (hc : |c| ≤ 1)

section Count

variable {x : ∀ q, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1}
  (κ : ∀ q, OrbitCapClass a ch (x q)) (A : SphericalPeriodGroup a ch)

/-- The **space of rigid recentred Floer pairs of pants of class `A`**: the maps `S → M` which are
Floer pairs of pants recentred at `c`, `|c| ≤ 1`, of index `0`, with contractible orbits `x_q`, and
of class `A` relative to the cap classes `κ_q` of the orbits. -/
def rigidRecenteredFloerPairOfPantsSpace : Set C(thricePuncturedSphereReal, M) :=
  {f | ∃ (u : ℝ × ℝ → M) (hu : IsRecenteredFloerPairOfPants σ c K J (fun q ↦ (x q).val) u),
    hu.index hσ hch hHs hc κ = 0 ∧ hu.productClass hc κ = A ∧ ∀ z, f z = u z}

/-- The **number of rigid Floer pairs of pants of class `A` recentred at `c`** with contractible
orbits `x_q`, relative to the cap classes `κ_q` of the orbits. It is `0` if there are infinitely
many. -/
def recenteredPairOfPantsCount : ℕ :=
  (rigidRecenteredFloerPairOfPantsSpace hσ hch hHs K J hc κ A).ncard

/-- The defining equation of `TauCeti.SmoothTwoForm.recenteredPairOfPantsCount`. -/
theorem recenteredPairOfPantsCount_def : recenteredPairOfPantsCount hσ hch hHs K J hc κ A =
    (rigidRecenteredFloerPairOfPantsSpace hσ hch hHs K J hc κ A).ncard :=
  (rfl)

variable {hσ hch hHs K J hc κ A} in
@[simp]
theorem mem_rigidRecenteredFloerPairOfPantsSpace {f : C(thricePuncturedSphereReal, M)} :
    f ∈ rigidRecenteredFloerPairOfPantsSpace hσ hch hHs K J hc κ A ↔ ∃ (u : ℝ × ℝ → M)
      (hu : IsRecenteredFloerPairOfPants σ c K J (fun q ↦ (x q).val) u),
      hu.index hσ hch hHs hc κ = 0 ∧ hu.productClass hc κ = A ∧ ∀ z, f z = u z :=
  Iff.rfl

variable {hσ hch hHs K J hc κ A} in
/-- The restriction to `S` of a recentred Floer pair of pants `u` lies in the rigid space of class
`A` exactly when `u` has index `0` and class `A`. -/
theorem mem_rigidRecenteredFloerPairOfPantsSpace_iff_of_forall_apply_eq
    {f : C(thricePuncturedSphereReal, M)} {u : ℝ × ℝ → M} (h : ∀ z, f z = u z)
    (hu : IsRecenteredFloerPairOfPants σ c K J (fun q ↦ (x q).val) u) :
    f ∈ rigidRecenteredFloerPairOfPantsSpace hσ hch hHs K J hc κ A ↔
      hu.index hσ hch hHs hc κ = 0 ∧ hu.productClass hc κ = A := by
  refine ⟨fun ⟨v, hv, hv₀, hvA, hfv⟩ ↦ ?_, fun ⟨h₀, hA⟩ ↦ ⟨u, hu, h₀, hA, h⟩⟩
  have huv : EqOn u v thricePuncturedSphereReal := fun z hz ↦ (h ⟨z, hz⟩).symm.trans (hfv ⟨z, hz⟩)
  exact ⟨(hu.index_congr hσ hch hHs hv hc huv κ).trans hv₀,
    (hu.productClass_congr hv hc huv κ).trans hvA⟩

/-- **Without recentring the rigid solutions are the rigid Floer pairs of pants.** -/
@[simp]
theorem rigidRecenteredFloerPairOfPantsSpace_zero (h₀ : |(0 : ℝ)| ≤ 1) :
    rigidRecenteredFloerPairOfPantsSpace hσ hch hHs K J h₀ κ A =
      rigidFloerPairOfPantsSpace hσ hch hHs K J κ A := by
  ext f
  simp only [mem_rigidRecenteredFloerPairOfPantsSpace, mem_rigidFloerPairOfPantsSpace]
  refine exists_congr fun u ↦ ⟨fun ⟨hu, h⟩ ↦ ⟨isRecenteredFloerPairOfPants_zero_iff.1 hu, ?_⟩,
    fun ⟨hu, h⟩ ↦ ⟨isRecenteredFloerPairOfPants_zero_iff.2 hu, ?_⟩⟩
  · rwa [← hu.index_zero hσ hch hHs, ← hu.productClass_zero]
  · rwa [IsRecenteredFloerPairOfPants.index_zero, IsRecenteredFloerPairOfPants.productClass_zero]

/-- **Without recentring the count is that of the pair-of-pants product.** -/
@[simp]
theorem recenteredPairOfPantsCount_zero (h₀ : |(0 : ℝ)| ≤ 1) :
    recenteredPairOfPantsCount hσ hch hHs K J h₀ κ A = pairOfPantsCount hσ hch hHs K J κ A := by
  rw [recenteredPairOfPantsCount_def, rigidRecenteredFloerPairOfPantsSpace_zero,
    pairOfPantsCount_def]

section Recapping

variable [PathConnectedSpace M]

/-- **The recapping law of the rigid spaces.** The rigid recentred Floer pairs of pants of class `A`
relative to the cap classes `B_q + κ_q` are those of class `A + B_0 + B_1 - B_∞` relative to the
`κ_q`. -/
@[simp]
theorem rigidRecenteredFloerPairOfPantsSpace_vadd (B : Puncture → SphericalPeriodGroup a ch) :
    rigidRecenteredFloerPairOfPantsSpace hσ hch hHs K J hc (fun q ↦ B q +ᵥ κ q) A =
      rigidRecenteredFloerPairOfPantsSpace hσ hch hHs K J hc κ
        (A + B .zero + B .one - B .inf) := by
  ext f
  simp only [mem_rigidRecenteredFloerPairOfPantsSpace]
  refine exists₂_congr fun u hu ↦ ?_
  rw [hu.index_eq_index hσ hch hHs _ _ κ, hu.productClass_vadd]
  exact and_congr_right' <| and_congr_left' ⟨fun h ↦ by rw [← h]; abel, fun h ↦ by rw [h]; abel⟩

/-- **The recapping law of the counts.** The count in the class `A` relative to the cap classes
`B_q + κ_q` is the count in the class `A + B_0 + B_1 - B_∞` relative to the `κ_q`. -/
@[simp]
theorem recenteredPairOfPantsCount_vadd (B : Puncture → SphericalPeriodGroup a ch) :
    recenteredPairOfPantsCount hσ hch hHs K J hc (fun q ↦ B q +ᵥ κ q) A =
      recenteredPairOfPantsCount hσ hch hHs K J hc κ (A + B .zero + B .one - B .inf) := by
  rw [recenteredPairOfPantsCount_def, recenteredPairOfPantsCount_def,
    rigidRecenteredFloerPairOfPantsSpace_vadd]

end Recapping

end Count

section Kernel

/-- **The coefficients of a member of the input-exchange family.** The number modulo two of the
rigid Floer pairs of pants recentred at `c` with input orbits `p_0`, `p_1` and output orbit `p_∞`,
whose class relative to the three caps is zero. It is read as `0` if there are infinitely many. For
`c = 0` these are the coefficients of the pair-of-pants product
(`TauCeti.SmoothTwoForm.recenteredPairOfPantsKernel_zero`). -/
def recenteredPairOfPantsKernel
    (p₀ : CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (H .zero t))
    (p₁ : CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (H .one t))
    (p₂ : CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (H .inf t)) : ZMod 2 :=
  let p : ∀ q, CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (H q t) := Puncture.rec p₀ p₁ p₂
  recenteredPairOfPantsCount hσ hch hHs K J hc (x := fun q ↦ (p q).1) (fun q ↦ (p q).2) 0

/-- The coefficients at orbits `x_q` with cap classes `κ_q` are the counts of
`TauCeti.SmoothTwoForm.recenteredPairOfPantsCount` in the class `0`, modulo two. -/
theorem recenteredPairOfPantsKernel_mk
    {x : ∀ q, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1}
    (κ : ∀ q, OrbitCapClass a ch (x q)) :
    recenteredPairOfPantsKernel hσ hch hHs K J hc ⟨x .zero, κ .zero⟩ ⟨x .one, κ .one⟩
        ⟨x .inf, κ .inf⟩ =
      recenteredPairOfPantsCount hσ hch hHs K J hc κ 0 := by
  have h : (Puncture.rec ⟨x .zero, κ .zero⟩ ⟨x .one, κ .one⟩ ⟨x .inf, κ .inf⟩ :
      ∀ q, CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (H q t)) = fun q ↦ ⟨x q, κ q⟩ := by
    funext q
    cases q <;> rfl
  exact congrArg (fun p : ∀ q, CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (H q t) ↦
    (recenteredPairOfPantsCount hσ hch hHs K J hc (x := fun q ↦ (p q).1)
      (fun q ↦ (p q).2) 0 : ZMod 2)) h

/-- **Without recentring the coefficients are those of the pair-of-pants product.** -/
@[simp]
theorem recenteredPairOfPantsKernel_zero (h₀ : |(0 : ℝ)| ≤ 1) :
    recenteredPairOfPantsKernel (a := a) hσ hch hHs K J h₀ = pairOfPantsKernel hσ hch hHs K J := by
  funext p₀ p₁ p₂
  let p : ∀ q, CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (H q t) := Puncture.rec p₀ p₁ p₂
  exact (recenteredPairOfPantsKernel_mk hσ hch hHs K J h₀ fun q ↦ (p q).2).trans
    ((congrArg Nat.cast (recenteredPairOfPantsCount_zero ..)).trans
      (pairOfPantsKernel_mk hσ hch hHs K J fun q ↦ (p q).2).symm)

end Kernel

end TauCeti.SmoothTwoForm
