/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.Commutator
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Composition
import TauCeti.Geometry.Manifold.BumpFunction

/-!
# Commutators of pseudodifferential operators between bundles

Let `P : Γ(E) → Γ(F)` be a classical pseudodifferential operator of order `m` between smooth
complex vector bundles over a manifold modelled on `ℝⁿ`
(`TauCeti.sectionClassicalPseudodifferentialOperators`), and `g` a complex-valued smooth function
on the base. Multiplication by `g` acts on the sections of both bundles, and the commutator

`[P, g] s = P (g s) - g P s`

(`TauCeti.smulCommutator`) has order `m - 1`
(`TauCeti.smulCommutator_mem_sectionClassicalPseudodifferentialOperators`). A matrix entry of an
operator between bundles (`TauCeti.sectionEntry`) is its frame coefficient applied to a cut-off
frame section multiplied by a scalar function, so the entries of `[P, g]` are the commutators of
the entries of `P` with multiplication by `g` (`TauCeti.sectionEntry_smulCommutator`). The scalar
theorem `TauCeti.smulCommutator_mem_classicalPseudodifferentialOperators` applies to each entry.
Multiplication by `g` acts by the scalar `g(x)` on each fibre, which is what lowers the order;
a commutator with a bundle endomorphism need not lose an order.

Since the full symbol of multiplication by a real function `f` is `f(x)` times the identity, the
principal symbol of `[P, f]` is the Poisson bracket formula of scalar operators, even though
`σ_m(P)` takes values in `Hom(E_x, F_x)`: at every nonzero covector `ξ ∈ T*ₓM`,

`σ_{m-1}([P, f])(x, ξ) = -i d/dt σ_m(P)(x, ξ + t df_x)|_{t = 0}`

(`TauCeti.sectionClassicalPrincipalSymbol_smulCommutator_ofReal`), and the `k`-fold commutator
`[⋯[P, f], …, f]`, of order `m - k`
(`TauCeti.smulCommutator_pow_mem_sectionClassicalPseudodifferentialOperators`), has the principal
symbol `(-i) ^ k d^k/dt^k σ_m(P)(x, ξ + t df_x)|_{t = 0}`
(`TauCeti.sectionClassicalPrincipalSymbol_smulCommutator_pow_ofReal`). The fibres carry no norm,
so these derivatives are taken after applying a linear functional on `F_x`. The entries of the
`k`-fold commutator are the `k`-fold commutators of the entries of `P`
(`TauCeti.sectionEntry_smulCommutator_pow`), and the scalar formula
`TauCeti.classicalPrincipalSymbol_smulCommutator_pow_ofReal` applies to them.

For smooth functions `gᵢ` with `∑ᵢ gᵢ² = 1`, the operator `s ↦ ∑ᵢ gᵢ P (gᵢ s)` is `P` up to order
`m - 2` (`TauCeti.sum_smul_comp_smul_sub_mem_sectionClassicalPseudodifferentialOperators`), since
it differs from `P` by `-½ ∑ᵢ [[P, gᵢ], gᵢ]` (`TauCeti.sub_sum_smul_comp_lsmul_eq`).
This is the bundle form of
`TauCeti.sum_mulLeft_comp_comp_mulLeft_sub_mem_classicalPseudodifferentialOperators`: localizing an
operator between bundles symmetrically over a square partition of unity changes it only at order
`m - 2`, and the commutators `[P, ψ]` with the cutoffs of a patching construction have order
`m - 1`.

For two classical pseudodifferential operators `P` and `Q` of orders `m'` and `m` on the sections
of one bundle `E`, the commutator `⁅P, Q⁆ = P ∘ Q - Q ∘ P` has order `m' + m`
(`TauCeti.lie_mem_sectionClassicalPseudodifferentialOperators`), and its principal symbol is the
commutator of the principal symbols (`TauCeti.sectionClassicalPrincipalSymbol_lie`),

`σ_{m'+m}(⁅P, Q⁆)(x, ξ) = ⁅σ_{m'}(P)(x, ξ), σ_m(Q)(x, ξ)⁆`,

since the principal symbol of a composition is the composition of the principal symbols
(`TauCeti.sectionClassicalPrincipalSymbol_comp`). The principal symbols are endomorphisms of the
fibre `E_x`, so unlike for scalar operators they need not commute: `⁅P, Q⁆` has order
`m' + m - 1` exactly when `σ_{m'}(P)(x, ξ)` and `σ_m(Q)(x, ξ)` commute at every covector
(`TauCeti.lie_mem_sectionClassicalPseudodifferentialOperators_sub_one_iff`). This holds in
particular when the principal symbol of `Q` is a scalar multiple of the identity of each fibre, as
for an operator of Laplace type
(`TauCeti.lie_mem_sectionClassicalPseudodifferentialOperators_sub_one_of_forall_exists_smul_id`).

The condition cannot be dropped. Over a manifold of positive dimension, a smooth bundle map
`Γ(E) → Γ(F)`, an operator linear over the smooth functions, has order `-1` only when it is zero
(`TauCeti.mem_sectionClassicalPseudodifferentialOperators_neg_one_iff_of_map_smul`), because its
principal symbol of order `0` at a nonzero covector is its fibre map. So the commutator of two
bundle maps `A`, `B : Γ(E) → Γ(E)` has order `-1` exactly when `A` and `B` commute
(`TauCeti.lie_mem_sectionClassicalPseudodifferentialOperators_neg_one_iff_of_map_smul`). For
instance the matrix units `e₁₂` and `e₂₁`, acting on the sections of a trivial bundle of rank `2`,
do not commute, so their commutator `diag(1, -1)` has order `0` and not less.

## Main results

* `TauCeti.sectionEntry_smulCommutator`: the entries of `[P, g]` are the commutators of the
  entries of `P` with multiplication by `g`.
* `TauCeti.smulCommutator_mem_sectionClassicalPseudodifferentialOperators`: `[P, g]` has order
  `m - 1`.
* `TauCeti.smulCommutator_pow_mem_sectionClassicalPseudodifferentialOperators`: the `k`-fold
  commutator `[⋯[P, g], …, g]` has order `m - k`.
* `TauCeti.sectionClassicalPrincipalSymbol_smulCommutator_ofReal`,
  `TauCeti.sectionClassicalPrincipalSymbol_smulCommutator_pow_ofReal`: the principal symbols of
  `[P, f]` and of `[⋯[P, f], …, f]` for a real function `f`, derivatives of `σ_m(P)(x, ·)` in the
  direction `df_x`.
* `TauCeti.sum_smul_comp_smul_sub_mem_sectionClassicalPseudodifferentialOperators`: square
  partitions of unity reproduce `P` up to order `m - 2`.
* `TauCeti.lie_mem_sectionClassicalPseudodifferentialOperators`,
  `TauCeti.sectionClassicalPrincipalSymbol_lie`: the commutator of two operators on the sections of
  a bundle and its principal symbol.
* `TauCeti.lie_mem_sectionClassicalPseudodifferentialOperators_sub_one_iff`: the commutator loses
  an order exactly when the principal symbols commute.
* `TauCeti.lie_mem_sectionClassicalPseudodifferentialOperators_sub_one_of_forall_exists_smul_id`:
  commutators with an operator of scalar principal symbol lose an order.
* `TauCeti.lie_mem_sectionClassicalPseudodifferentialOperators_neg_one_iff_of_map_smul`: in
  positive dimension, the commutator of two bundle maps has order `-1` exactly when they commute.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1, Theorem 18.1.8
  (the principal symbol of a commutator).
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I, §8.
-/

public section

noncomputable section

open Bundle
open scoped ContDiff Manifold

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]

/-- **Entries of a commutator.** The matrix entry of the commutator `s ↦ P (g s) - g P s` of an
operator `P` between bundles with multiplication by a complex-valued smooth function `g` is the
commutator of the matrix entry of `P` with multiplication by `g`. -/
theorem sectionEntry_smulCommutator (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
    (ψ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hψ : tsupport ψ ⊆ t.baseSet) (v : V)
    (t' : Trivialization W (π W F)) [MemTrivializationAtlas t']
    (χ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hχ : tsupport χ ⊆ t'.baseSet) (ℓ : W →L[ℂ] ℂ)
    (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯)
    (P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) :
    sectionEntry t ψ hψ v t' χ hχ ℓ (smulCommutator ℂ g P) =
      smulCommutator ℂ g (sectionEntry t ψ hψ v t' χ hχ ℓ P) := by
  ext f x
  simp [mul_smul]
  ring

variable [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] {m : ℝ}
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}

/-- **Commutators with multiplication operators lose one order.** If `P` is a classical
pseudodifferential operator of order `m` between bundles and `g` a complex-valued smooth function
on the base, the commutator `s ↦ P (g s) - g P s` is a classical pseudodifferential operator of
order `m - 1`. -/
theorem smulCommutator_mem_sectionClassicalPseudodifferentialOperators
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    smulCommutator ℂ g P ∈ sectionClassicalPseudodifferentialOperators (m - 1) := by
  have hsub : smulCommutator ℂ g P = P ∘ₗ (g • LinearMap.id) - g • P := by
    ext s x
    simp
  refine mem_sectionClassicalPseudodifferentialOperators_iff.2
    ⟨?_, fun t _ ψ hψ v t' _ χ hχ ℓ ↦ ?_⟩
  · -- Proper support: `[P, g]` is the difference of two operators of order `m`.
    rw [hsub]
    exact (mem_sectionClassicalPseudodifferentialOperators_iff.1
      (sub_mem (comp_smul_mem_sectionClassicalPseudodifferentialOperators hP g)
        (smul_mem_sectionClassicalPseudodifferentialOperators hP g))).1
  · rw [sectionEntry_smulCommutator]
    exact smulCommutator_mem_classicalPseudodifferentialOperators
      ((mem_sectionClassicalPseudodifferentialOperators_iff.1 hP).2 t ψ hψ v t' χ hχ ℓ) g

/-- **Square partitions reproduce an operator modulo order `m - 2`.** If `P` is a classical
pseudodifferential operator of order `m` between bundles and the complex-valued smooth functions
`gᵢ` satisfy `∑ᵢ gᵢ² = 1`, then `s ↦ ∑ᵢ gᵢ P (gᵢ s)` differs from `P` by an operator of order
`m - 2`, not only `m - 1`. -/
theorem sum_smul_comp_smul_sub_mem_sectionClassicalPseudodifferentialOperators
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) {ι : Type*} {s : Finset ι}
    {g : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} (hg : ∑ i ∈ s, g i ^ 2 = 1) :
    ∑ i ∈ s, g i • (P ∘ₗ (g i • LinearMap.id)) - P ∈
      sectionClassicalPseudodifferentialOperators (m - 2) := by
  -- The difference is `-½ ∑ᵢ [[P, gᵢ], gᵢ]`, and each double commutator has order `m - 2`.
  have hmem : ∑ i ∈ s, smulCommutator ℂ (g i) (smulCommutator ℂ (g i) P) ∈
      sectionClassicalPseudodifferentialOperators (m - 2) :=
    Submodule.sum_mem _ fun i _ ↦ by
      simpa [sub_sub, one_add_one_eq_two] using
        smulCommutator_mem_sectionClassicalPseudodifferentialOperators
          (smulCommutator_mem_sectionClassicalPseudodifferentialOperators hP (g i)) (g i)
  -- Multiplication by `gᵢ` on sections is `Algebra.lsmul ℂ ℂ _ gᵢ`.
  have hcomp : ∑ i ∈ s, g i • (P ∘ₗ (g i • LinearMap.id)) =
      ∑ i ∈ s, g i • P ∘ₗ Algebra.lsmul ℂ ℂ _ (g i) := by
    simp only [Algebra.lsmul_eq_smul_one, Module.End.one_eq_id]
  rw [hcomp, ← neg_mem_iff, neg_sub, sub_sum_smul_comp_lsmul_eq hg]
  exact Submodule.smul_mem _ _ hmem

/-! ### Iterated commutators with a function -/

/-- **Iterated commutators with a function lose one order each.** If `P` is a classical
pseudodifferential operator of order `m` between bundles and `g` a complex-valued smooth function
on the base, the `k`-fold commutator `[⋯[P, g], …, g]` has order `m - k`. -/
theorem smulCommutator_pow_mem_sectionClassicalPseudodifferentialOperators
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) (k : ℕ) :
    (smulCommutator ℂ g ^ k) P ∈ sectionClassicalPseudodifferentialOperators (m - k) := by
  induction k with
  | zero => simpa using hP
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, Nat.cast_succ, ← sub_sub]
    exact smulCommutator_mem_sectionClassicalPseudodifferentialOperators ih g

section PrincipalSymbol

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

/-- A linear functional `ℓ` on `F_x`, applied to the principal symbols at `x` of the operators of
every order on a vector `w ∈ E_x`, is read off from the principal symbols of one matrix entry: the
entry in the preferred trivializations at `x`, with cutoffs equal to `1` at `x`, the input vector
the coordinates of `w` and the output functional `ℓ` read through the trivialization of `F`. -/
private theorem exists_sectionEntry_classicalPrincipalSymbol_eq (x : M) (ℓ : F x →ₗ[ℂ] ℂ)
    (w : E x) :
    ∃ (ψ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hψ : tsupport ψ ⊆ (trivializationAt V E x).baseSet)
      (χ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hχ : tsupport χ ⊆ (trivializationAt W F x).baseSet)
      (v : V) (ℓ' : W →L[ℂ] ℂ),
      ∀ {r : ℝ} {R : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯},
        R ∈ sectionClassicalPseudodifferentialOperators r →
        ∀ ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ,
          ℓ (sectionClassicalPrincipalSymbol r R x ξ w) = classicalPrincipalSymbol r
            (sectionEntry (trivializationAt V E x) ψ hψ v (trivializationAt W F x) χ hχ ℓ' R)
            x ξ := by
  have hxE := FiberBundle.mem_baseSet_trivializationAt V E x
  have hxF := FiberBundle.mem_baseSet_trivializationAt W F x
  obtain ⟨ψ, hψ, hψx⟩ := ContMDiffMap.exists_tsupport_subset_eventually_eq_one
    (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) ((trivializationAt V E x).open_baseSet.mem_nhds hxE)
  obtain ⟨χ, hχ, hχx⟩ := ContMDiffMap.exists_tsupport_subset_eventually_eq_one
    (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) ((trivializationAt W F x).open_baseSet.mem_nhds hxF)
  refine ⟨ψ, hψ, χ, hχ, (trivializationAt V E x).continuousLinearMapAt ℂ x w,
    (ℓ ∘ₗ ((trivializationAt W F x).symmL ℂ x : W →ₗ[ℂ] F x)).toContinuousLinearMap,
    fun hR ξ ↦ ?_⟩
  rw [classicalPrincipalSymbol_sectionEntry hR, hψx.self_of_nhds, hχx.self_of_nhds,
    ← (trivializationAt V E x).symmL_apply (R := ℂ) hxE,
    (trivializationAt V E x).symmL_continuousLinearMapAt (R := ℂ) hxE]
  simp only [mul_one, Complex.ofReal_one, one_mul, LinearMap.coe_toContinuousLinearMap',
    LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
    (trivializationAt W F x).symmL_continuousLinearMapAt (R := ℂ) hxF]

/-- **The principal symbol of an iterated commutator with a real function.** For a classical
pseudodifferential operator `P : Γ(E) → Γ(F)` of order `m` and a real smooth function `f` on the
base, the `k`-fold commutator `[⋯[P, f], …, f]` of order `m - k` has the principal symbol

`σ_{m-k}([⋯[P, f], …, f])(x, ξ) = (-i) ^ k d^k/dt^k σ_m(P)(x, ξ + t df_x)|_{t = 0}`

at every nonzero covector `ξ ∈ T*ₓM`. The fibres carry no norm, so the derivatives are taken after
applying a linear functional `ℓ` on `F_x` to the values on a vector `w ∈ E_x`; since `F_x` has
finite dimension, these functionals determine the principal symbol. The matrix entries of the
commutator are the commutators of the entries of `P` (`TauCeti.sectionEntry_smulCommutator_pow`),
so this is the scalar formula `TauCeti.classicalPrincipalSymbol_smulCommutator_pow_ofReal` for
the entries. -/
theorem sectionClassicalPrincipalSymbol_smulCommutator_pow_ofReal
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (k : ℕ) (x : M)
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0) (ℓ : F x →ₗ[ℂ] ℂ)
    (w : E x) :
    ℓ (sectionClassicalPrincipalSymbol (m - k)
        ((smulCommutator ℂ (ContMDiffMap.ofReal f) ^ k) P) x ξ w) =
      (-Complex.I) ^ k * iteratedDeriv k (fun t : ℝ ↦ ℓ (sectionClassicalPrincipalSymbol m P x
        (ξ + t • mvfderiv 𝓘(ℝ, CoordinateSpace n) f x) w)) 0 := by
  obtain ⟨ψ, hψ, χ, hχ, v, ℓ', h⟩ :=
    exists_sectionEntry_classicalPrincipalSymbol_eq (n := n) (V := V) (W := W) x ℓ w
  rw [h (smulCommutator_pow_mem_sectionClassicalPseudodifferentialOperators hP _ k),
    sectionEntry_smulCommutator_pow, classicalPrincipalSymbol_smulCommutator_pow_ofReal
      ((mem_sectionClassicalPseudodifferentialOperators_iff.1 hP).2 _ ψ hψ v _ χ hχ ℓ') f k x hξ]
  simp only [h hP]

/-- **The principal symbol of a commutator with a real function.** For a classical
pseudodifferential operator `P : Γ(E) → Γ(F)` of order `m` and a real smooth function `f` on the
base, the commutator `[P, f] = s ↦ P (f s) - f P s` of order `m - 1` has the principal symbol

`σ_{m-1}([P, f])(x, ξ) = -i d/dt σ_m(P)(x, ξ + t df_x)|_{t = 0}`

at every nonzero covector `ξ ∈ T*ₓM`, read through a linear functional `ℓ` on `F_x` and a vector
`w ∈ E_x`. In coordinates this is `-i ∑ₖ ∂ₖf ∂_{ξₖ} σ_m(P) = i {f, σ_m(P)}`: multiplication by
`f` has the full symbol `f(x)` times the identity, and the commutator with it is the Poisson
bracket even though the principal symbols take values in `Hom(E_x, F_x)`. -/
theorem sectionClassicalPrincipalSymbol_smulCommutator_ofReal
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (x : M)
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0) (ℓ : F x →ₗ[ℂ] ℂ)
    (w : E x) :
    ℓ (sectionClassicalPrincipalSymbol (m - 1) (smulCommutator ℂ (ContMDiffMap.ofReal f) P) x ξ w) =
      -Complex.I * deriv (fun t : ℝ ↦ ℓ (sectionClassicalPrincipalSymbol m P x
        (ξ + t • mvfderiv 𝓘(ℝ, CoordinateSpace n) f x) w)) 0 := by
  simpa using sectionClassicalPrincipalSymbol_smulCommutator_pow_ofReal hP f 1 x hξ ℓ w

end PrincipalSymbol

/-! ### Commutators of two operators -/

section Lie

variable [FiniteDimensional ℂ V] {m' : ℝ}
  {P Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}

/-- **Commutators.** The commutator `⁅P, Q⁆ = P ∘ Q - Q ∘ P` of classical pseudodifferential
operators of orders `m'` and `m` on the sections of a bundle has order `m' + m`. Unlike the
commutator of scalar operators (`TauCeti.lie_mem_classicalPseudodifferentialOperators`), it need
not have order `m' + m - 1`
(`TauCeti.lie_mem_sectionClassicalPseudodifferentialOperators_sub_one_iff`). -/
theorem lie_mem_sectionClassicalPseudodifferentialOperators
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m')
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m) :
    ⁅P, Q⁆ ∈ sectionClassicalPseudodifferentialOperators (m' + m) := by
  rw [Ring.lie_def, Module.End.mul_eq_comp, Module.End.mul_eq_comp]
  refine sub_mem (comp_mem_sectionClassicalPseudodifferentialOperators hP hQ) ?_
  rw [add_comm]
  exact comp_mem_sectionClassicalPseudodifferentialOperators hQ hP

/-- **The principal symbol of a commutator** is the commutator of the principal symbols:
`σ_{m'+m}(⁅P, Q⁆)(x, ξ) = ⁅σ_{m'}(P)(x, ξ), σ_m(Q)(x, ξ)⁆` for classical pseudodifferential
operators `P` and `Q` of orders `m'` and `m` on the sections of a bundle `E`. The principal
symbols are endomorphisms of the fibre `E_x`, which need not commute, so in contrast with scalar
operators the commutator need not lose an order. -/
theorem sectionClassicalPrincipalSymbol_lie
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m')
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m) (x : M)
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
    sectionClassicalPrincipalSymbol (m' + m) ⁅P, Q⁆ x ξ =
      ⁅sectionClassicalPrincipalSymbol m' P x ξ, sectionClassicalPrincipalSymbol m Q x ξ⁆ := by
  have hQP := comp_mem_sectionClassicalPseudodifferentialOperators hQ hP
  rw [add_comm] at hQP
  have hσQP : sectionClassicalPrincipalSymbol (m' + m) (Q ∘ₗ P) x ξ =
      sectionClassicalPrincipalSymbol m Q x ξ ∘ₗ sectionClassicalPrincipalSymbol m' P x ξ := by
    rw [add_comm]
    exact sectionClassicalPrincipalSymbol_comp hQ hP x ξ
  rw [Ring.lie_def, Ring.lie_def, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
    Module.End.mul_eq_comp, Module.End.mul_eq_comp,
    sectionClassicalPrincipalSymbol_sub (comp_mem_sectionClassicalPseudodifferentialOperators hP hQ)
      hQP, sectionClassicalPrincipalSymbol_comp hP hQ, hσQP]

/-- **A commutator loses an order exactly when the principal symbols commute.** For classical
pseudodifferential operators `P` and `Q` of orders `m'` and `m` on the sections of a bundle, the
commutator `⁅P, Q⁆` has order `m' + m - 1` if and only if `σ_{m'}(P)(x, ξ)` and `σ_m(Q)(x, ξ)`
commute at every covector `ξ ∈ T*ₓM`. -/
theorem lie_mem_sectionClassicalPseudodifferentialOperators_sub_one_iff
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m')
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m) :
    ⁅P, Q⁆ ∈ sectionClassicalPseudodifferentialOperators (m' + m - 1) ↔
      ∀ x ξ, Commute (sectionClassicalPrincipalSymbol m' P x ξ)
        (sectionClassicalPrincipalSymbol m Q x ξ) := by
  rw [← sectionClassicalPrincipalSymbol_eq_zero_iff
    (lie_mem_sectionClassicalPseudodifferentialOperators hP hQ)]
  simp only [sectionClassicalPrincipalSymbol_lie hP hQ, commute_iff_lie_eq]

/-- **Commutators with operators of scalar principal symbol lose an order.** If the principal
symbol of `Q` is a scalar multiple of the identity of each fibre, as for an operator of Laplace
type, then `⁅P, Q⁆` has order `m' + m - 1` for every classical pseudodifferential operator `P` of
order `m'` on the sections of the same bundle. -/
theorem lie_mem_sectionClassicalPseudodifferentialOperators_sub_one_of_forall_exists_smul_id
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m')
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hσ : ∀ x ξ, ∃ c : ℂ, sectionClassicalPrincipalSymbol m Q x ξ = c • LinearMap.id) :
    ⁅P, Q⁆ ∈ sectionClassicalPseudodifferentialOperators (m' + m - 1) :=
  (lie_mem_sectionClassicalPseudodifferentialOperators_sub_one_iff hP hQ).2 fun x ξ ↦ by
    obtain ⟨c, hc⟩ := hσ x ξ
    rw [hc, ← Module.End.one_eq_id]
    exact (Commute.one_right _).smul_right c

end Lie

/-! ### Bundle maps -/

section BundleMap

variable [Nontrivial (CoordinateSpace n)]

/-- **Commutators of bundle maps.** Over a manifold of positive dimension, the commutator of two
smooth bundle maps `A`, `B : Γ(E) → Γ(E)`, operators linear over the smooth functions, has order
`-1` only when it vanishes, that is when `A` and `B` commute. So noncommuting fibre maps, such as
the matrix units `e₁₂` and `e₂₁` on a trivial bundle of rank `2`, have a commutator of order `0`
and not less: the one-order drop of commutators of scalar operators needs commuting principal
symbols. -/
theorem lie_mem_sectionClassicalPseudodifferentialOperators_neg_one_iff_of_map_smul
    [FiniteDimensional ℂ V]
    {A B : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hA : ∀ (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) s, A (f • s) = f • A s)
    (hB : ∀ (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) s, B (f • s) = f • B s) :
    ⁅A, B⁆ ∈ sectionClassicalPseudodifferentialOperators (-1) ↔ Commute A B := by
  rw [commute_iff_lie_eq]
  refine mem_sectionClassicalPseudodifferentialOperators_neg_one_iff_of_map_smul fun f s ↦ ?_
  simp [Ring.lie_def, hA, hB, smul_sub]

end BundleMap

end TauCeti
