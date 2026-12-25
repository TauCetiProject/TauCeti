/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Multiplier.Strict.Topology
public import TauCeti.Analysis.CStarAlgebra.Module.Complemented.Basic
public import TauCeti.Analysis.CStarAlgebra.Module.Full
public import TauCeti.Analysis.CStarAlgebra.Module.HilbertSum.Standard
import TauCeti.Analysis.CStarAlgebra.InfiniteSum
import TauCeti.Analysis.CStarAlgebra.Module.Complemented.Range
import TauCeti.Analysis.CStarAlgebra.Module.Full.StrictSum
import TauCeti.Analysis.CStarAlgebra.Module.HilbertSum.Map
import TauCeti.Analysis.CStarAlgebra.Module.Stabilization
import TauCeti.Analysis.CStarAlgebra.Multiplier.Strict.Sum

/-!
# The countable Hilbert sum of a full Hilbert C⋆-module

Let `A` be a σ-unital C⋆-algebra, that is, one with a strictly positive element, and let `E` be a
full right Hilbert `A`-module. Write `ℓ²(E)` for the Hilbert direct sum of countably many copies of
`E`, and `H_A = ℓ²(A)` for the standard module `TauCeti.standardModule A`.

* `ℓ²(E)` contains the right self-module `A` as an orthogonally complemented summand
  (`CStarModule.IsFull.exists_isOrthogonallyComplemented_unitary_self`).
* If `E` is complete and countably generated, then `ℓ²(E) ≅ H_A`
  (`CStarModule.IsFull.nonempty_unitary_hilbertSum_standardModule`).

These are the module-theoretic steps of the Brown–Green–Rieffel theorem.

## The proof

Let `x n` be vectors of `E` with `∑ n, ⟨x n, x n⟩_A = 1` strictly in the multiplier algebra of `A`
(`CStarModule.IsFull.exists_seq_hasSum_unop_inner_eq_one`). Then `a ↦ (x n a)_n` is an isometry
`V : A → ℓ²(E)` with adjoint `z ↦ ∑ n, ⟨x n, z n⟩_A`
(`CStarModule.exists_adjointableMap_hilbertSum_of_hasSum_unop_inner_eq_one`), so its range is
complemented.

Applying `V` in each coordinate embeds `H_A` in `ℓ²(ℓ²(E)) ≅ ℓ²(E)` as a complemented submodule. Its
complement `G` is countably generated when `E` is, and Kasparov's stabilization theorem gives
`ℓ²(E) ≅ G ⊕ H_A ≅ H_A`.

## References

* E. Christopher Lance, *Hilbert C⋆-Modules: A Toolkit for Operator Algebraists*, Chapter 7.
* Iain Raeburn and Dana P. Williams, *Morita Equivalence and Continuous-Trace C⋆-Algebras*,
  Chapter 5.
-/

public section

open Filter MulOpposite TauCeti Topology
open scoped MultiplierAlgebra WithCStarModule

namespace CStarModule

variable {A E : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Aᵐᵒᵖ E] [CStarModule Aᵐᵒᵖ E]

section StrictSum

variable {ι : Type*} {x : ι → E}

/-- If `∑ i, ⟨x i, x i⟩_A * a = a`, then the inner squares of the family `(x i a)_i` sum to
`star a * a`. -/
private theorem hasSum_inner_smul_smul {a : A} (b : A)
    (hx : HasSum (fun i ↦ unop (inner Aᵐᵒᵖ (x i) (x i)) * a) a) :
    HasSum (fun i ↦ inner Aᵐᵒᵖ (op b • x i) (op a • x i)) (inner Aᵐᵒᵖ b a) := by
  rw [inner_mulOpposite]
  refine ((hx.mul_left (star b)).map opAddEquiv continuous_op).congr_fun fun i ↦ ?_
  rw [inner_smul_left, inner_smul_right]
  exact unop_injective (by simp [mul_assoc])

/-- If the finite partial sums of `∑ i, ⟨x i, x i⟩_A` have norm at most `1` and the inner squares
of `z` are summable, then `∑ i, ⟨x i, z i⟩_A` converges in norm. -/
private theorem summable_inner_of_forall_norm_sum_le
    (hx : ∀ s : Finset ι, ‖∑ i ∈ s, inner Aᵐᵒᵖ (x i) (x i)‖ ≤ 1)
    (z : hilbertSum Aᵐᵒᵖ fun _ : ι ↦ E) : Summable fun i ↦ inner Aᵐᵒᵖ (x i) (z i) := by
  have hz := hilbertSum.summable_inner_self z
  rw [summable_iff_vanishing_norm] at hz ⊢
  intro ε hε
  obtain ⟨s, hs⟩ := hz (ε ^ 2) (by positivity)
  refine ⟨s, fun t ht ↦ lt_of_pow_lt_pow_left₀ 2 hε.le ?_⟩
  exact (norm_sum_inner_sq_le t x ⇑z).trans_lt
    ((mul_le_of_le_one_left (norm_nonneg _) (hx t)).trans_lt (hs t ht))

/-- **The isometry defined by vectors whose inner products sum strictly to one.** Let `x` be a
family in a right Hilbert `A`-module `E` with `∑ i, ⟨x i, x i⟩_A = 1` strictly in the multiplier
algebra of `A`. Then `a ↦ (x i a)_i` is an adjointable isometry from the right self-module `A` to
the Hilbert direct sum of copies of `E`, with adjoint `z ↦ ∑ i, ⟨x i, z i⟩_A`. -/
theorem exists_adjointableMap_hilbertSum_of_hasSum_unop_inner_eq_one
    (hx : HasSum (fun i ↦ ((unop (inner Aᵐᵒᵖ (x i) (x i)) : A) : 𝓜ₛ(ℂ, A))) 1) :
    ∃ V : AdjointableMap Aᵐᵒᵖ A (hilbertSum Aᵐᵒᵖ fun _ : ι ↦ E),
      V.adjoint.comp V = .id Aᵐᵒᵖ A ∧ (∀ a i, V a i = op a • x i) ∧
        ∀ z, HasSum (fun i ↦ unop (inner Aᵐᵒᵖ (x i) (z i))) (V.adjoint z) := by
  have hnonneg (i : ι) : 0 ≤ unop (inner Aᵐᵒᵖ (x i) (x i)) := unop_nonneg.mpr inner_self_nonneg
  rw [DoubleCentralizerStrict.hasSum_coe_one_iff fun i ↦ .of_nonneg (hnonneg i)] at hx
  have hx₁ (s : Finset ι) : ‖∑ i ∈ s, inner Aᵐᵒᵖ (x i) (x i)‖ ≤ 1 := by
    rw [← norm_unop, Finset.unop_sum]
    exact CStarAlgebra.norm_sum_le_one_of_forall_hasSum_mul hnonneg hx s
  have hmem (a : A) : ((fun i ↦ op a • x i : ι → E) : HilbertSumCarrier fun _ : ι ↦ E) ∈
      hilbertSum Aᵐᵒᵖ fun _ : ι ↦ E :=
    mem_hilbertSum_iff.mpr (hasSum_inner_smul_smul a (hx a)).summable
  have hsum (z : hilbertSum Aᵐᵒᵖ fun _ : ι ↦ E) :
      Summable fun i ↦ inner Aᵐᵒᵖ (x i) (z i) := summable_inner_of_forall_norm_sum_le hx₁ z
  let T (a : A) : hilbertSum Aᵐᵒᵖ fun _ : ι ↦ E := ⟨_, hmem a⟩
  let S (z : hilbertSum Aᵐᵒᵖ fun _ : ι ↦ E) : A := unop (∑' i, inner Aᵐᵒᵖ (x i) (z i))
  have hTS (a : A) (z : hilbertSum Aᵐᵒᵖ fun _ : ι ↦ E) :
      inner Aᵐᵒᵖ (T a) z = inner Aᵐᵒᵖ a (S z) := by
    rw [hilbertSum.inner_def, inner_mulOpposite]
    refine Eq.trans (tsum_congr fun i ↦ ?_) ((hsum z).tsum_mul_right (op (star a)))
    exact inner_smul_left
  have hT (a b : A) : inner Aᵐᵒᵖ (T a) (T b) = inner Aᵐᵒᵖ a b := by
    rw [hilbertSum.inner_def]
    exact (hasSum_inner_smul_smul a (hx b)).tsum_eq
  -- `T` is isometric, so it is bounded, and then its adjoint `S` is
  let L : A →L[ℂ] hilbertSum Aᵐᵒᵖ fun _ : ι ↦ E :=
    (isAdjointPair_inner_iff.mpr hTS).toLinearMapCStarModule.mkContinuous 1 fun a ↦ by
      rw [one_mul, LinearMap.IsAdjointPair.toLinearMapCStarModule_apply]
      exact (norm_eq_of_inner_self_eq (A := Aᵐᵒᵖ) (hT a a)).le
  have hL (a : A) : L a = T a := LinearMap.IsAdjointPair.toLinearMapCStarModule_apply _ a
  obtain ⟨V, hV⟩ : L ∈ Set.range (AdjointableMap.toContinuousLinearMap (A := Aᵐᵒᵖ)) :=
    AdjointableMap.mem_range_toContinuousLinearMap_iff.mpr
      ⟨S, fun a z ↦ by rw [hL, hTS]⟩
  have hVT (a : A) : V a = T a := (DFunLike.congr_fun hV a).trans (hL a)
  refine ⟨V, V.adjoint_comp_self_eq_id_iff_inner_map_map.mpr fun a b ↦ ?_, fun a i ↦ ?_,
    fun z ↦ ?_⟩
  · rw [hVT, hVT, hT]
  · rw [hVT, hilbertSum.mk_apply]
  · have h : V.adjoint z = S z := ext_inner_left (A := Aᵐᵒᵖ) fun a ↦ by
      rw [V.adjoint_inner_right, hVT, hTS]
    rw [h]
    exact (hsum z).hasSum.map opAddEquiv.symm continuous_unop

end StrictSum

/-- For a full right Hilbert module `E` over a σ-unital C⋆-algebra `A`, the right self-module `A`
embeds in the Hilbert direct sum of countably many copies of `E` by an adjointable isometry. -/
theorem IsFull.exists_adjoint_comp_self_eq_id_hilbertSum (hE : IsFull Aᵐᵒᵖ E)
    (hA : ∃ h : A, CStarAlgebra.IsStrictlyPositive h) :
    ∃ V : AdjointableMap Aᵐᵒᵖ A (hilbertSum Aᵐᵒᵖ fun _ : ℕ ↦ E),
      V.adjoint.comp V = .id Aᵐᵒᵖ A := by
  obtain ⟨x, hx⟩ := hE.exists_seq_hasSum_unop_inner_eq_one hA
  obtain ⟨V, hV, -⟩ := exists_adjointableMap_hilbertSum_of_hasSum_unop_inner_eq_one hx
  exact ⟨V, hV⟩

/-- **The countable Hilbert sum of a full module contains the algebra.** For a σ-unital C⋆-algebra
`A` and a full right Hilbert `A`-module `E`, some orthogonally complemented submodule of the Hilbert
direct sum of countably many copies of `E` is unitarily isomorphic to the right self-module `A`. -/
theorem IsFull.exists_isOrthogonallyComplemented_unitary_self (hE : IsFull Aᵐᵒᵖ E)
    (hA : ∃ h : A, CStarAlgebra.IsStrictlyPositive h) :
    ∃ F : CStarSubmodule Aᵐᵒᵖ (hilbertSum Aᵐᵒᵖ fun _ : ℕ ↦ E),
      F.IsOrthogonallyComplemented ∧ Nonempty (CStarModuleUnitary Aᵐᵒᵖ A F) := by
  obtain ⟨V, hV⟩ := hE.exists_adjoint_comp_self_eq_id_hilbertSum hA
  exact ⟨V.rangeSubmodule,
    AdjointableMap.isOrthogonallyComplemented_rangeSubmodule_of_adjoint_comp_self_eq_id hV,
    ⟨AdjointableMap.rangeUnitary hV⟩⟩

/-- For a full right Hilbert module `E` over a σ-unital C⋆-algebra `A`, the standard module `H_A`
embeds in the Hilbert direct sum of countably many copies of `E` by an adjointable isometry. -/
theorem IsFull.exists_adjoint_comp_self_eq_id_standardModule_hilbertSum (hE : IsFull Aᵐᵒᵖ E)
    (hA : ∃ h : A, CStarAlgebra.IsStrictlyPositive h) :
    ∃ W : AdjointableMap Aᵐᵒᵖ (standardModule A) (hilbertSum Aᵐᵒᵖ fun _ : ℕ ↦ E),
      W.adjoint.comp W = .id Aᵐᵒᵖ (standardModule A) := by
  obtain ⟨V, hV⟩ := hE.exists_adjoint_comp_self_eq_id_hilbertSum hA
  -- `ℓ²(ℓ²(E)) ≅ ℓ²(E)`, through the pairing function
  let U : CStarModuleUnitary Aᵐᵒᵖ (hilbertSum Aᵐᵒᵖ fun _ : ℕ ↦ hilbertSum Aᵐᵒᵖ fun _ : ℕ ↦ E)
      (hilbertSum Aᵐᵒᵖ fun _ : ℕ ↦ E) :=
    (hilbertSum.sigmaUnitary Aᵐᵒᵖ fun _ _ : ℕ ↦ E).symm.trans
      (hilbertSum.reindex Aᵐᵒᵖ (fun _ : Σ _ : ℕ, ℕ ↦ E)
        ((Equiv.sigmaEquivProd ℕ ℕ).trans Nat.pairEquiv))
  have hW := hilbertSum.adjoint_comp_map_eq_id (T := fun _ : ℕ ↦ V) (fun _ ↦ le_rfl) fun _ ↦ hV
  refine ⟨U.toAdjointableMap.comp (hilbertSum.map (fun _ : ℕ ↦ V) fun _ ↦ le_rfl), ?_⟩
  rw [AdjointableMap.adjoint_comp, AdjointableMap.comp_assoc, ← AdjointableMap.comp_assoc _ _
    (hilbertSum.map _ _), U.adjoint_toAdjointableMap_comp_self, AdjointableMap.id_comp, hW]

/-- **The countable Hilbert sum of a full countably generated module is the standard module.** Let
`A` be a σ-unital C⋆-algebra and `E` a complete, full, countably generated right Hilbert `A`-module.
The Hilbert direct sum of countably many copies of `E` is unitarily isomorphic to the standard
module `H_A = ℓ²(ℕ, A)`. -/
theorem IsFull.nonempty_unitary_hilbertSum_standardModule [CompleteSpace E] (hE : IsFull Aᵐᵒᵖ E)
    (hE' : IsCountablyGenerated Aᵐᵒᵖ E) (hA : ∃ h : A, CStarAlgebra.IsStrictlyPositive h) :
    Nonempty (CStarModuleUnitary Aᵐᵒᵖ (hilbertSum Aᵐᵒᵖ fun _ : ℕ ↦ E) (standardModule A)) := by
  obtain ⟨W, hW⟩ := hE.exists_adjoint_comp_self_eq_id_standardModule_hilbertSum hA
  have hF := AdjointableMap.isOrthogonallyComplemented_rangeSubmodule_of_adjoint_comp_self_eq_id hW
  obtain ⟨U⟩ := ((IsCountablyGenerated.hilbertSum fun _ : ℕ ↦ hE').of_isOrthogonallyComplemented
    hF.orthogonal).nonempty_unitary_prod_standardModule
  exact ⟨(AdjointableMap.orthogonalRangeProdUnitary hW).symm.trans U⟩

end CStarModule
