/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.LerayHirsch.TorusBorel
public import TauCeti.AlgebraicTopology.Singular.BettiNumber
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType
import TauCeti.AlgebraicTopology.Cellular.Lacunary
import TauCeti.AlgebraicTopology.Cohomology.Fibration.FiberBundle
import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Field

/-!
# The Betti numbers of the finite Borel constructions of a torus space

Let the torus `T = (S¹)^ι` act continuously on a space `M` with finite-dimensional homology over a
field `k` in degrees up to `m`, and let `ETₙ ×_T M → (CPⁿ)^ι` be its `n`-th finite Borel
construction. The base has a finite CW structure with cells in even dimensions only, so its Betti
numbers count the cells, and the bound on the cohomology of a fibre bundle over a finite CW complex
(`TauCeti.TopCat.finrank_singularCohomology_totalSpace_le_sum`) reads

`bₘ(ETₙ ×_T M) ≤ ∑_{i + q = m} bᵢ((CPⁿ)^ι) b_q(M)`

(`TauCeti.ComplexProjectiveSpace.bettiNumber_torusBorel_le`). If equality holds in degree `m`, then
every class of degree `m` of `M` extends to the Borel construction
(`surjective_singularCohomologyMap_torusBorelFiberInclusion_of_sum_le`, in the namespace
`TauCeti.ComplexProjectiveSpace`). For a trivial action equality holds in every degree
(`TauCeti.ComplexProjectiveSpace.bettiNumber_torusBorel_of_trivial`).

The inequality can be strict: for the circle acting on itself by translation the Borel construction
is `S²ⁿ⁺¹`.

## References

* A. Borel, *Seminar on Transformation Groups*, Annals of Mathematics Studies 46, Princeton
  University Press, 1960, Chapter IV.
* A. Hatcher,
  [*Spectral Sequences in Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/SSAT/SSch1.pdf),
  Chapter 1, Section 1.2.
-/

public section

noncomputable section

open AlgebraicTopology Bundle CategoryTheory Metric Module MonoidalCategory Set
  TauCeti.AssociatedBundle Topology Topology.RelCWComplex

universe u

namespace TauCeti.ComplexProjectiveSpace

/-- The total space `(S²ⁿ⁺¹)^ι` of the finite torus model. -/
local notation "ET" ι:max n:max => ι → sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1

variable {ι : Type u} [Finite ι] {M : Type u} [TopologicalSpace M]
  [MulAction (ι → sphere (0 : ℂ) 1) M] [ContinuousSMul (ι → sphere (0 : ℂ) 1) M]
  (k : Type u) [Field k] (n : ℕ)

local notation "Hk[" q ", " X "]" => TopCat.singularCohomology (ModuleCat.of k k) k
  (ModuleCat.of k k) (TopCat.of X) q

omit [Finite ι] [MulAction (ι → sphere (0 : ℂ) 1) M] [ContinuousSMul (ι → sphere (0 : ℂ) 1) M] in
/-- The cell counts of the base in the bound on the cohomology of a fibre bundle over `(CPⁿ)^ι` are
the Betti numbers of `(CPⁿ)^ι`. -/
private theorem sum_natCard_cell_mul_finrank_eq
    [CWComplex (univ : Set (ι → ComplexProjectiveSpace n))]
    (hodd : ∀ i, Odd i → IsEmpty (cell (univ : Set (ι → ComplexProjectiveSpace n)) i)) (m : ℕ) :
    ∑ x ∈ Finset.antidiagonal m,
        Nat.card (cell (univ : Set (ι → ComplexProjectiveSpace n)) x.1) * finrank k Hk[x.2, M] =
      ∑ x ∈ Finset.antidiagonal m,
        bettiNumber k (ι → ComplexProjectiveSpace n) x.1 * bettiNumber k M x.2 := by
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [bettiNumber_univ_eq_natCard_cell k (ι → ComplexProjectiveSpace n)
    ((Nat.even_or_odd x.1).symm.imp (hodd _) fun h ↦ hodd _ h.add_one)
    fun i hi ↦ (Nat.even_or_odd i).symm.imp (hodd _) fun h ↦ hodd _ (hi ▸ h.add_one),
    finrank_singularCohomology_eq_bettiNumber]

variable {m : ℕ} (hM : ∀ q ≤ m, Module.Finite k (((singularHomologyFunctor (ModuleCat.{u} k) q).obj
  (ModuleCat.of k k)).obj (TopCat.of M)))

include hM

omit [Finite ι] [ContinuousSMul (ι → sphere (0 : ℂ) 1) M] in
/-- The cohomology of `M` is finite-dimensional in degrees up to `m`. -/
private theorem finite_singularCohomology (q : ℕ) (hq : q ≤ m) : Module.Finite k Hk[q, M] :=
  (TopCat.finite_singularCohomology_iff (k := k) (TopCat.of M) q).2 (hM q hq)

/-- **The homology of a finite Borel construction is finite-dimensional** in degree `m` when that of
the space is in degrees up to `m`. -/
theorem finite_singularHomology_torusBorel :
    Module.Finite k (((singularHomologyFunctor (ModuleCat.{u} k) m).obj (ModuleCat.of k k)).obj
      (TopCat.of (TotalSpace M (TorusBorel ι n M)))) := by
  obtain ⟨_, _, -, -⟩ :=
    hasConnectedEvenFiniteCWStructure_iff.1 ((hasConnectedEvenFiniteCWStructure (n := n)).pi ι)
  exact (TopCat.finite_singularCohomology_iff _ m).1
    (TauCeti.TopCat.finite_singularCohomology_totalSpace (E := TorusBorel ι n M) k k _
      (finite_singularCohomology k hM))

/-- **The Betti numbers of a finite Borel construction** are at most those of the product of `M`
with the base: `bₘ(ETₙ ×_T M) ≤ ∑_{i + q = m} bᵢ((CPⁿ)^ι) b_q(M)`. -/
theorem bettiNumber_torusBorel_le :
    bettiNumber k (TotalSpace M (TorusBorel ι n M)) m ≤ ∑ x ∈ Finset.antidiagonal m,
      bettiNumber k (ι → ComplexProjectiveSpace n) x.1 * bettiNumber k M x.2 := by
  obtain ⟨_, _, -, hodd⟩ :=
    hasConnectedEvenFiniteCWStructure_iff.1 ((hasConnectedEvenFiniteCWStructure (n := n)).pi ι)
  rw [← finrank_singularCohomology_eq_bettiNumber, ← sum_natCard_cell_mul_finrank_eq k n hodd]
  exact TauCeti.TopCat.finrank_singularCohomology_totalSpace_le_sum (E := TorusBorel ι n M) k k _
    (finite_singularCohomology k hM)

/-- **Every class extends to a Borel construction with maximal Betti number.** If the bound of
`TauCeti.ComplexProjectiveSpace.bettiNumber_torusBorel_le` is attained in degree `m`, then
restriction `Hᵐ(ETₙ ×_T M; k) ⟶ Hᵐ(M; k)` along every fibre inclusion `v ↦ [x₀, v]` is
surjective. -/
theorem surjective_singularCohomologyMap_torusBorelFiberInclusion_of_sum_le
    (h : ∑ x ∈ Finset.antidiagonal m,
        bettiNumber k (ι → ComplexProjectiveSpace n) x.1 * bettiNumber k M x.2 ≤
      bettiNumber k (TotalSpace M (TorusBorel ι n M)) m) (x₀ : ET ι n) :
    Function.Surjective (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
      (M := ModuleCat.of k k) (TopCat.ofHom (torusBorelFiberInclusion M x₀)) m) := by
  obtain ⟨_, _, h₀, hodd⟩ :=
    hasConnectedEvenFiniteCWStructure_iff.1 ((hasConnectedEvenFiniteCWStructure (n := n)).pi ι)
  obtain ⟨_, ⟨j⟩⟩ := Nat.card_eq_one_iff_unique.1 h₀
  rw [← finrank_singularCohomology_eq_bettiNumber, ← sum_natCard_cell_mul_finrank_eq k n hodd] at h
  have := TauCeti.TopCat.epi_singularCohomologyMap_fiberι_totalSpace_of_sum_le_finrank
    (E := TorusBorel ι n M) k k _ (finite_singularCohomology k hM) h j
  exact surjective_singularCohomologyMap_torusBorelFiberInclusion_of_epi_fiberι (map 0 j 0) m x₀

/-- **The Betti numbers of the Borel construction of a trivial torus space** are those of the
product of `M` with the base: `bₘ(ETₙ ×_T M) = ∑_{i + q = m} bᵢ((CPⁿ)^ι) b_q(M)`. -/
theorem bettiNumber_torusBorel_of_trivial
    (hT : ∀ (t : ι → sphere (0 : ℂ) 1) (v : M), t • v = v) :
    bettiNumber k (TotalSpace M (TorusBorel ι n M)) m = ∑ x ∈ Finset.antidiagonal m,
      bettiNumber k (ι → ComplexProjectiveSpace n) x.1 * bettiNumber k M x.2 := by
  classical
  have (q : ℕ) : Module.Finite k Hk[q, ι → ComplexProjectiveSpace n] :=
    (TopCat.finite_singularCohomology_iff (k := k) _ q).2
      (finite_singularHomology_of_finiteCWType _ (ModuleCat.of k k) q)
  -- A basis of `H^q(M; k)` in the degrees `q ≤ m`, where it is finite-dimensional.
  let b (q : ℕ) : Fin (finrank k Hk[q, M]) → Hk[q, M] :=
    if h : Module.Finite k Hk[q, M] then ⇑(finBasis k Hk[q, M]) else 0
  -- The Leray–Hirsch map is an isomorphism from a sum of copies of the cohomology of the base. Its
  -- coefficients `𝟙_ (ModuleCat k)` are `ModuleCat.of k k` by definition.
  have hbij := lerayHirsch_torusBorel_bijective_of_trivial (n := n) hT m (fun _ _ ↦ inferInstance) b
    (fun d hd ↦ by
      have := finite_singularCohomology k hM d hd
      simp only [b, this, ↓reduceDIte]
      exact ⟨(finBasis k Hk[d, M]).linearIndependent, (finBasis k Hk[d, M]).span_eq.ge⟩)
  have hdim := (LinearEquiv.ofBijective _ hbij).finrank_eq
  let _ : Fintype {x : ℕ × ℕ // x.1 + x.2 = m} :=
    Fintype.subtype (Finset.antidiagonal m) fun _ ↦ Finset.mem_antidiagonal
  rw [finrank_directSum, Fintype.sum_sigma] at hdim
  rw [← finrank_singularCohomology_eq_bettiNumber, ← Finset.Nat.sum_antidiagonal_swap,
    Finset.sum_subtype (p := fun x : ℕ × ℕ ↦ x.1 + x.2 = m) _ fun _ ↦ Finset.mem_antidiagonal]
  refine hdim.symm.trans (Finset.sum_congr rfl fun x _ ↦ ?_)
  refine (Fin.sum_const _ (finrank k Hk[x.val.2, ι → ComplexProjectiveSpace n])).trans ?_
  rw [smul_eq_mul, mul_comm, finrank_singularCohomology_eq_bettiNumber,
    finrank_singularCohomology_eq_bettiNumber, Prod.fst_swap, Prod.snd_swap]

end TauCeti.ComplexProjectiveSpace
