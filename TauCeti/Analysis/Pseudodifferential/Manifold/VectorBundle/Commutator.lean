/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.Commutator
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Composition
import TauCeti.Analysis.Pseudodifferential.Composition.Compression
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.Basic
import TauCeti.Analysis.Pseudodifferential.OutputSupport.Classical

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

When the principal symbols commute, the principal symbol of order `m' + m - 1` of `⁅P, Q⁆` is
computed in a chart `e` and a frame `t` of `E` over its source
(`TauCeti.sectionClassicalPrincipalSymbol_lie_of_commute`). Let `a` and `b` be the symbols of the
chart compressions `u ↦ χ · t (P (t⁻¹ ((χ₂ u) ∘ e))) ∘ e⁻¹` of `P` and `Q`, with homogeneous
terms `a_{m'}, a_{m'-1}, …` and `b_m, b_{m-1}, …`. Read in the frame, at the covector
`⟪η, ·⟫ ∘ de_x`, the principal symbol is

`-i ∑ⱼ (∂_{ηⱼ} a_{m'} ∂_{yⱼ} b_m - ∂_{ηⱼ} b_m ∂_{yⱼ} a_{m'}) + [a_{m'}, b_{m-1}] + [a_{m'-1}, b_m]`

at `(e x, η)`: the matrix Poisson bracket of the principal symbols plus the commutators of a
principal with a subprincipal term, which commuting principal symbols do not remove. The proof
reads `⁅P, Q⁆` in the chart as `φ Op(a # b - b # a) φ` up to an operator of order `-∞`, for a
cutoff `φ` equal to `1` near `e x`
(`TauCeti.quantizeSchwartzValue_sharp_eq_apply_chartCutoffSection_comp_smul_comp` and
pseudolocality), and applies the Euclidean commutator formula
`TauCeti.ClassicalSymbol.exists_inclusion_eq_sharpCommutator` to `a` and `b`. The sum is the
intrinsic symbol `σ_{m'+m-1}(⁅P, Q⁆)` at the covector `⟪η, ·⟫ ∘ de_x`, read in the frame `t`, so a
change of frame conjugates it; the theorem says nothing about the individual terms separately.
For scalar operators the sum is the Poisson bracket alone
(`TauCeti.chartClassicalPrincipalSymbol_lie`).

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
* `TauCeti.sectionClassicalPrincipalSymbol_lie_of_commute`: the principal symbol of order
  `m' + m - 1` of the commutator of two operators with commuting principal symbols, in a chart and
  a frame.
* `TauCeti.lie_mem_sectionClassicalPseudodifferentialOperators_neg_one_iff_of_map_smul`: in
  positive dimension, the commutator of two bundle maps has order `-1` exactly when they commute.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1, Theorem 18.1.8
  (the principal symbol of a commutator).
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I,
  (2.5)–(2.7) and §8.
-/

public section

noncomputable section

open Bundle
open scoped ContDiff Manifold

namespace Bundle.Trivialization

variable {R B F : Type*} {E : B → Type*} [NontriviallyNormedField R] [∀ x, AddCommMonoid (E x)]
  [∀ x, Module R (E x)] [NormedAddCommGroup F] [NormedSpace R F] [TopologicalSpace B]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]

/-- **Commuting fibre endomorphisms, read in a frame.** If two endomorphisms `f` and `g` of the
fibre `E x` commute, then so do their readings `t ∘ f ∘ t⁻¹` and `t ∘ g ∘ t⁻¹` in a trivialization
`t` of `E` over `x`. -/
theorem continuousLinearMapAt_symm_comm_of_commute (t : Trivialization F (π F E)) [t.IsLinear R]
    {x : B} {f g : E x →ₗ[R] E x} (hfg : Commute f g) (hx : x ∈ t.baseSet) (v : F) :
    t.continuousLinearMapAt R x (f (t.symm x (t.continuousLinearMapAt R x (g (t.symm x v))))) =
      t.continuousLinearMapAt R x
        (g (t.symm x (t.continuousLinearMapAt R x (f (t.symm x v))))) := by
  have hst (w : E x) : t.symm x (t.continuousLinearMapAt R x w) = w := by
    rw [← t.symmL_apply (R := R) hx, t.symmL_continuousLinearMapAt hx]
  rw [hst, hst, ← mul_apply_eq_comp, hfg.eq, mul_apply_eq_comp]

end Bundle.Trivialization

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

/-! ### The commutator in a chart and a frame -/

section ChartLie

open scoped Distributions SchwartzMap Topology

variable [FiniteDimensional ℂ V] {m' : ℝ}
  {P Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
  {e : OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (t : Trivialization V (π V E)) [MemTrivializationAtlas t] (hE : e.source ⊆ t.baseSet)

/-- The principal symbols of the chart symbols of two operators with commuting principal symbols
commute. -/
private theorem principal_comp_eq_of_quantizeSchwartzValue_eq {m : ℝ}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m')
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hPQ : ∀ x ξ, Commute (sectionClassicalPrincipalSymbol m' P x ξ)
      (sectionClassicalPrincipalSymbol m Q x ξ))
    {χ χ₂ : 𝓓(⟨e.target, e.open_target⟩, ℝ)}
    {a : ClassicalSymbol n V V m'} {b : ClassicalSymbol n V V m}
    (ha : ∀ (u : 𝓢(CoordinateSpace n, V)) (y : CoordinateSpace n),
      quantizeSchwartzValue a.toSymbol.coefficient u y =
        χ y • t.continuousLinearMapAt ℂ (e.symm y) (P (t.chartCutoffSection he hE χ₂ u) (e.symm y)))
    (hb : ∀ (u : 𝓢(CoordinateSpace n, V)) (y : CoordinateSpace n),
      quantizeSchwartzValue b.toSymbol.coefficient u y =
        χ y • t.continuousLinearMapAt ℂ (e.symm y) (Q (t.chartCutoffSection he hE χ₂ u) (e.symm y)))
    (z : CoordinateSpace n × CoordinateSpace n) :
    (a.principal.coefficient z).comp (b.principal.coefficient z) =
      (b.principal.coefficient z).comp (a.principal.coefficient z) := by
  obtain ⟨y, η⟩ := z
  by_cases hy : y ∈ e.target
  · -- In the chart, `σ(a)` and `σ(b)` are `σ(P)` and `σ(Q)` read in the frame, times cutoffs.
    have hx : e.symm y ∈ e.source := e.map_target hy
    have hxE : e.symm y ∈ t.baseSet := hE hx
    rw [← e.right_inv hy]
    ext1 w
    simp only [ContinuousLinearMap.comp_apply,
      coefficient_principal_apply_eq_sectionClassicalPrincipalSymbol hQ hE hb hx,
      coefficient_principal_apply_eq_sectionClassicalPrincipalSymbol hP hE ha hx,
      t.symm_apply_smul hxE, map_smul]
    rw [t.continuousLinearMapAt_symm_comm_of_commute (hPQ _ _) hxE,
      smul_comm]
  · -- Off the chart, both chart symbols vanish.
    have hzero {k : ℝ} (c : ClassicalSymbol n V V k) {R : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ]
        Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
        (hc : ∀ (u : 𝓢(CoordinateSpace n, V)) (y : CoordinateSpace n),
          quantizeSchwartzValue c.toSymbol.coefficient u y =
            χ y • t.continuousLinearMapAt ℂ (e.symm y)
              (R (t.chartCutoffSection he hE χ₂ u) (e.symm y))) :
        c.principal.coefficient (y, η) = 0 := by
      refine c.coefficient_principal_eq_zero_of_forall_quantizeSchwartzValue_eq_zero
        (fun u _ ↦ ?_) η
      rw [hc, image_eq_zero_of_notMem_tsupport (fun h ↦ hy (χ.tsupport_subset h)), zero_smul]
    rw [hzero a ha, hzero b hb]

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- **The commutator in a chart.** Let `a` and `b` be the symbols of the chart compressions of `P`
and `Q` by `χ` and `χ₂`, where `χ = 1` on the support of `φ`, `θ = 1` on the support of `φ`, and
`χ₂ = 1` on the support of `χ`. Then the chart compression of `⁅P, Q⁆` by `φ` and `φ` is
`u ↦ φ Op(a # b - b # a) (φ u)` plus the chart compression of the part
`Θ P (1 - X) Q - Θ Q (1 - X) P` of `⁅P, Q⁆` away from the diagonal, where `Θ` and `X` are `θ` and
`χ` read on `M`. -/
private theorem smul_apply_chartCutoffSection_lie {m : ℝ}
    {φ θ χ χ₂ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hθφ : ∀ z ∈ tsupport φ, θ z = 1)
    (hχφ : ∀ z ∈ tsupport φ, χ z = 1) (hχ₂χ : ∀ z ∈ tsupport χ, χ₂ z = 1)
    {a : ClassicalSymbol n V V m'} {b : ClassicalSymbol n V V m}
    (ha : ∀ (u : 𝓢(CoordinateSpace n, V)) (y : CoordinateSpace n),
      quantizeSchwartzValue a.toSymbol.coefficient u y =
        χ y • t.continuousLinearMapAt ℂ (e.symm y) (P (t.chartCutoffSection he hE χ₂ u) (e.symm y)))
    (hb : ∀ (u : 𝓢(CoordinateSpace n, V)) (y : CoordinateSpace n),
      quantizeSchwartzValue b.toSymbol.coefficient u y =
        χ y • t.continuousLinearMapAt ℂ (e.symm y) (Q (t.chartCutoffSection he hE χ₂ u) (e.symm y)))
    (u : 𝓢(CoordinateSpace n, V)) (z : CoordinateSpace n) :
    φ z • t.continuousLinearMapAt ℂ (e.symm z)
        (⁅P, Q⁆ (t.chartCutoffSection he hE φ u) (e.symm z)) =
      φ z • (quantizeSchwartzValue (a.sharp b
            (hasCompactSpatialSupport_of_quantizeSchwartzValue_eq_apply_chartCutoffSection he t hE t
              hb)).toSymbol.coefficient (SchwartzMap.smulLeftCLM V ⇑φ u) z -
          quantizeSchwartzValue (b.sharp a
            (hasCompactSpatialSupport_of_quantizeSchwartzValue_eq_apply_chartCutoffSection he t hE t
              ha)).toSymbol.coefficient (SchwartzMap.smulLeftCLM V ⇑φ u) z) +
        φ z • t.continuousLinearMapAt ℂ (e.symm z)
          (((e.complexCutoffPullback he θ 1 •
                (P ∘ₗ ((1 - e.complexCutoffPullback he χ 1) • LinearMap.id))) ∘ₗ Q -
              (e.complexCutoffPullback he θ 1 •
                (Q ∘ₗ ((1 - e.complexCutoffPullback he χ 1) • LinearMap.id))) ∘ₗ P)
            (t.chartCutoffSection he hE φ u) (e.symm z)) := by
  rw [quantizeSchwartzValue_sharp_eq_apply_chartCutoffSection_comp_smul_comp he t hE t hE t hχ₂χ
      ha hb,
    quantizeSchwartzValue_sharp_eq_apply_chartCutoffSection_comp_smul_comp he t hE t hE t hχ₂χ
      hb ha]
  by_cases hφz : φ z = 0
  · simp [hφz]
  have hz : z ∈ tsupport φ := subset_tsupport _ hφz
  have hzt : z ∈ e.target := φ.tsupport_subset hz
  have hχ₂φ : ∀ y ∈ tsupport φ, χ₂ y = 1 := fun y hy ↦
    hχ₂χ y (subset_tsupport _ (by simp [hχφ y hy]))
  have hΘ : e.complexCutoffPullback he θ 1 (e.symm z) = 1 := by
    rw [e.complexCutoffPullback_apply_of_mem he _ _ (e.map_target hzt), e.right_inv hzt,
      hθφ z hz]
    simp
  -- Split `⁅P, Q⁆ = (P X Q - Q X P) + (P (1 - X) Q - Q (1 - X) P)`; `Θ = 1` at `e⁻¹ z`.
  rw [hχφ z hz, one_smul, one_smul, t.chartCutoffSection_smulLeftCLM he hE hχ₂φ, ← smul_add,
    ← map_sub, ← map_add]
  congr 2
  simp [Ring.lie_def, hΘ, sub_smul, map_sub]
  abel

/-- **The commutator formula in a chart and a frame.** Let `P` and `Q` be classical
pseudodifferential operators of orders `m'` and `m` on the sections of a bundle `E` whose principal
symbols commute at every covector, so that `⁅P, Q⁆` has order `m' + m - 1`
(`TauCeti.lie_mem_sectionClassicalPseudodifferentialOperators_sub_one_iff`). In a chart `e` over
whose source `E` is trivialized by `t`, let `a` and `b` be the symbols of the chart compressions
`u ↦ χ · t (P (t⁻¹ ((χ₂ u) ∘ e))) ∘ e⁻¹` of `P` and `Q`, for cutoffs with `χ₂ = 1` on the support
of `χ`, and let `x` be a point of the chart source with `χ = 1` near `e x`. Then the principal
symbol of `⁅P, Q⁆` at the covector `⟪η, ·⟫ ∘ de_x`, read in the frame `t`, is

`-i ∑ⱼ (∂_{ηⱼ} a_{m'} ∂_{yⱼ} b_m - ∂_{ηⱼ} b_m ∂_{yⱼ} a_{m'}) + [a_{m'}, b_{m-1}] + [a_{m'-1}, b_m]`

at `(e x, η)`, where `a_{m'-1}` and `b_{m-1}` are the second homogeneous terms of `a` and `b`. The
first sum is the matrix Poisson bracket of the principal symbols; unlike for scalar operators
(`TauCeti.chartClassicalPrincipalSymbol_lie`), the commutators of a principal with a subprincipal
term remain, although the principal symbols commute.

The same formula for full symbols of `P` and `Q` in the chart and the frame, whose chart
quantizations represent `P` and `Q` for every pair of cutoffs, is
`TauCeti.HasSectionChartFullSymbol.sectionClassicalPrincipalSymbol_lie_apply`. Neither theorem is
a case of the other: `a` and `b` here have compact spatial support and represent `P` and `Q` only
through the cutoffs `χ` and `χ₂`, so they are not full symbols, and a full symbol is not the exact
symbol of a compression, whose second homogeneous term near `e x` would first have to be matched
with that of the full symbol. -/
theorem sectionClassicalPrincipalSymbol_lie_of_commute {m : ℝ}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m')
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hPQ : ∀ x ξ, Commute (sectionClassicalPrincipalSymbol m' P x ξ)
      (sectionClassicalPrincipalSymbol m Q x ξ))
    {χ χ₂ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hχ₂χ : ∀ y ∈ tsupport χ, χ₂ y = 1)
    {a : ClassicalSymbol n V V m'} {b : ClassicalSymbol n V V m}
    (ha : ∀ (u : 𝓢(CoordinateSpace n, V)) (y : CoordinateSpace n),
      quantizeSchwartzValue a.toSymbol.coefficient u y =
        χ y • t.continuousLinearMapAt ℂ (e.symm y) (P (t.chartCutoffSection he hE χ₂ u) (e.symm y)))
    (hb : ∀ (u : 𝓢(CoordinateSpace n, V)) (y : CoordinateSpace n),
      quantizeSchwartzValue b.toSymbol.coefficient u y =
        χ y • t.continuousLinearMapAt ℂ (e.symm y) (Q (t.chartCutoffSection he hE χ₂ u) (e.symm y)))
    {x : M} (hx : x ∈ e.source) (hχ : ∀ᶠ y in 𝓝 (e x), χ y = 1) (η : CoordinateSpace n)
    (v : V) :
    t.continuousLinearMapAt ℂ x (sectionClassicalPrincipalSymbol (m' + m - 1) ⁅P, Q⁆ x
        ((innerSL ℝ η).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) e x)) (t.symm x v)) =
      (-Complex.I • ∑ j,
          ((((a.principal.frequencyDeriv (EuclideanSpace.single j 1)).coefficient (e x, η)).comp
            ((b.principal.spatialDeriv (EuclideanSpace.single j 1)).coefficient (e x, η))) -
          (((b.principal.frequencyDeriv (EuclideanSpace.single j 1)).coefficient (e x, η)).comp
            ((a.principal.spatialDeriv (EuclideanSpace.single j 1)).coefficient (e x, η)))) +
        ((a.principal.coefficient (e x, η)).comp ((b.term 1).coefficient (e x, η)) -
          ((b.term 1).coefficient (e x, η)).comp (a.principal.coefficient (e x, η))) +
        (((a.term 1).coefficient (e x, η)).comp (b.principal.coefficient (e x, η)) -
          (b.principal.coefficient (e x, η)).comp ((a.term 1).coefficient (e x, η)))) v := by
  have hPQ' := (lie_mem_sectionClassicalPseudodifferentialOperators_sub_one_iff hP hQ).2 hPQ
  -- Cutoffs in the chart: `φ = 1` near `e x`, `θ = 1` near the support of `φ`, and `χ = 1` on an
  -- open set containing the support of `θ`.
  have hxt : e x ∈ e.target := e.map_source hx
  obtain ⟨N, hN1, hNo, hxN⟩ := eventually_nhds_iff.1 hχ
  obtain ⟨θ, O, hO, hxO, hθO, hθN⟩ := TestFunction.exists_eqOn_one_tsupport_subset (𝕜 := ℝ)
    (n := ⊤) (Ω := ⟨e.target, e.open_target⟩) (hNo.mem_nhds hxN) hxt
  obtain ⟨φ, O', hO', hxO', hφO', hφO⟩ := TestFunction.exists_eqOn_one_tsupport_subset (𝕜 := ℝ)
    (n := ⊤) (Ω := ⟨e.target, e.open_target⟩) (hO.mem_nhds hxO) hxt
  have hθφ : ∀ z ∈ tsupport φ, θ z = 1 := fun z hz ↦ hθO (hφO hz)
  have hχθ : ∀ᶠ z in 𝓝ˢ (tsupport θ), χ z = 1 :=
    Filter.eventually_of_mem (hNo.mem_nhdsSet.2 hθN) hN1
  have hχφ : ∀ z ∈ tsupport φ, χ z = 1 := fun z hz ↦
    hN1 z (hθN (subset_tsupport _ (by simp [hθφ z hz])))
  have hφy : (⇑φ) =ᶠ[𝓝 (e x)] fun _ ↦ 1 := Filter.eventually_of_mem (hO'.mem_nhds hxO') hφO'
  -- The symbol `c₀` of order `m' + m - 1` of the commutator `a # b - b # a`.
  obtain ⟨c₀, hc₀, hσ₀⟩ := ClassicalSymbol.exists_inclusion_eq_sharpCommutator a b
    (hasCompactSpatialSupport_of_quantizeSchwartzValue_eq_apply_chartCutoffSection he t hE t ha)
    (hasCompactSpatialSupport_of_quantizeSchwartzValue_eq_apply_chartCutoffSection he t hE t hb)
    (principal_comp_eq_of_quantizeSchwartzValue_eq he t hE hP hQ hPQ ha hb)
  -- The chart symbols `s` of `⁅P, Q⁆` and `d` of its part away from the diagonal, by `φ` and `φ`.
  obtain ⟨s, hs⟩ := exists_quantizeSchwartzValue_eq_apply_chartCutoffSection he t hE hPQ' t hE φ φ
  have hD : (e.complexCutoffPullback he θ 1 •
        (P ∘ₗ ((1 - e.complexCutoffPullback he χ 1) • LinearMap.id))) ∘ₗ Q -
      (e.complexCutoffPullback he θ 1 •
        (Q ∘ₗ ((1 - e.complexCutoffPullback he χ 1) • LinearMap.id))) ∘ₗ P ∈
      sectionClassicalPseudodifferentialOperators (m' + m - 1 - 1) := by
    have hdisj := e.disjoint_tsupport_complexCutoffPullback_one_sub he hχθ
    exact sectionSmoothingPseudodifferentialOperators_le_sectionClassicalPseudodifferentialOperators
      _ (sub_mem (comp_mem_sectionSmoothingPseudodifferentialOperators_of_left
        (smul_comp_smul_mem_sectionSmoothingPseudodifferentialOperators hP hdisj) hQ)
        (comp_mem_sectionSmoothingPseudodifferentialOperators_of_left
          (smul_comp_smul_mem_sectionSmoothingPseudodifferentialOperators hQ hdisj) hP))
  obtain ⟨d, hd⟩ := exists_quantizeSchwartzValue_eq_apply_chartCutoffSection he t hE hD t hE φ φ
  -- In the chart `s = φ (c₀ # φ) + d`, so `s` and `c₀` have the same principal symbol at `e x`.
  have hσ := c₀.coefficient_principal_eq_of_coefficient_eq_compress_add s d.toSymbol φ.contDiff
    φ.hasCompactSupport (ClassicalSymbol.coefficient_eq_compress_add_of_sharpCommutator hc₀
      φ.contDiff φ.hasCompactSupport fun u z ↦ by
        rw [hs, hd, smul_apply_chartCutoffSection_lie he t hE hθφ hχφ hχ₂χ ha hb]) hφy η
  have hL := coefficient_principal_apply_eq_sectionClassicalPrincipalSymbol hPQ' hE hs hx η v
  rw [hφy.self_of_nhds, mul_one, Complex.ofReal_one, one_smul] at hL
  rw [← hL, hσ, hσ₀]

end ChartLie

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
