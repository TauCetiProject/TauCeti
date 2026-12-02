/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.WaveFrontSet.DifferentialOperator
public import TauCeti.Geometry.Manifold.DifferentialOperator.PrincipalSymbol.Adjugate

/-!
# Elliptic regularity for square systems of differential operators from the scalar case

Let `E` be a finite-dimensional real inner product space and `D i j`, for `i j` in a finite type
`ι`, differential operators of order at most `m` on `C^∞(E)`, in Grothendieck's sense
(`TauCeti.differentialOperators`). For distributions `S i` on an open set `Ω ⊆ E`, let
`R j : φ ↦ ∑ i, S i (D i j φ)` be their transposes. This file deduces elliptic regularity for such
a square system from elliptic regularity for single operators, on any scale of regularity
(`Distribution.of_forall_mem_differentialOperators_of_scalar`).

The scale is a family of predicates `A t` on the distributions on `Ω`, indexed by the order
`t ∈ ℝ`, for instance being microlocally `H^t` at a point and direction, or being `B^t_{p,q}` near
a point. It must decrease in `t`, contain `0`, and be closed under sums and negation; a
differential operator of order at most `M` must map `A t` to `A (t - M)` by transposition; and a
differential operator of order at most `M` whose principal symbol does not vanish at a point `x`
and at every covector of a set `N` must improve `A t` to `A (t + M)` by transposition. Then, if the
matrix of principal symbols `σ(D i j)(x, ⟪ξ, ·⟫)` is invertible at every `ξ ∈ N`, every `R j`
lies in `A s` and every `S i` lies in some `A t`, every `S i` lies in `A (s + m)`.

Ellipticity of a system is the invertibility of its matrix of principal symbols, not the
nonvanishing of its entries, so the scalar statement does not apply entry by entry. The cofactors
`C j k` of the system, of order at most `c = (card ι - 1) m`, have the adjugate of the principal
symbol matrix as their principal symbols (`TauCeti.exists_smoothPrincipalSymbol_eq_adjugate`). So
`G i k = ∑ j, D i j ∘ C j k` has order at most `m + c`, with principal symbol `det σ(D)` for
`i = k` and `0` otherwise (`TauCeti.smoothPrincipalSymbol_sum_comp_of_eq_adjugate`). The
transposes `P i k : φ ↦ S i (G i k φ)` and `Q j k : φ ↦ R j (C j k φ)` satisfy
`∑ i, P i k = ∑ j, Q j k`. If every `S i` lies in `A t`, the off-diagonal `P i k` gain one order,
as `G i k` has order at most `m + c - 1`, so `P k k` lies in `A (min (s - c) (t + 1 - m - c))`, and
the scalar statement for the elliptic `G k k` puts `S k` in `A (min (s + m) (t + 1))`. Starting from
a common order of the `S i`, finitely many such steps reach `s + m`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, Theorem 8.3.1 (microlocal elliptic regularity).
-/

public section

noncomputable section

open Set TopologicalSpace
open scoped ContDiff Manifold Distributions

namespace Distribution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Ω : Opens E} {A : ℝ → 𝓓'(Ω, ℂ) → Prop}

omit [FiniteDimensional ℝ E] in
/-- **Bootstrapping regularity.** If finitely many distributions `S i` each lie in some `A t`, and
whenever they all lie in `A t` they all lie in `A (min a (t + 1))`, then they all lie in `A a`. -/
private theorem of_forall_min_add_one (hmono : ∀ {t t' : ℝ} {T : 𝓓'(Ω, ℂ)}, A t T → t' ≤ t → A t' T)
    {ι : Type*} [Finite ι] {S : ι → 𝓓'(Ω, ℂ)} (hS : ∀ i, ∃ t, A t (S i)) {a : ℝ}
    (hstep : ∀ t : ℝ, (∀ i, A t (S i)) → ∀ i, A (min a (t + 1)) (S i)) (i : ι) : A a (S i) := by
  -- A common order `b` of the `S i`.
  choose t₀ ht₀ using hS
  obtain ⟨b, hb⟩ := (Set.finite_range t₀).bddBelow
  have hind (d : ℕ) (i : ι) : A (min a (b + d)) (S i) := by
    induction d generalizing i with
    | zero => exact hmono (ht₀ i) ((min_le_right _ _).trans (by simpa using hb ⟨i, rfl⟩))
    | succ d ih =>
      refine hmono (hstep _ ih i) (le_min (min_le_left _ _) ?_)
      rw [← min_add_add_right]
      exact min_le_min (by linarith) (by push_cast; linarith)
  exact hmono (hind ⌈a - b⌉₊ i) (le_min le_rfl (by linarith [Nat.le_ceil (a - b)]))

/-- **Operators of vanishing principal symbol gain one order.** If a differential operator `G` of
order at most `M` has vanishing principal symbol at every covector, then the transpose
`P : φ ↦ T (G φ)` lies in `A (t + 1 - M)` whenever `T` lies in `A t`: for `M ≥ 1` the operator has
order at most `M - 1`, and for `M = 0` it is zero. -/
private theorem add_one_sub_of_forall_smoothPrincipalSymbol_eq_zero (hzero : ∀ t, A t 0)
    (hmap : ∀ {G : C^∞⟮𝓘(ℝ, E), E; ℝ⟯ →ₗ[ℝ] C^∞⟮𝓘(ℝ, E), E; ℝ⟯} {M : ℕ},
      G ∈ TauCeti.differentialOperators ℝ C^∞⟮𝓘(ℝ, E), E; ℝ⟯ C^∞⟮𝓘(ℝ, E), E; ℝ⟯
        C^∞⟮𝓘(ℝ, E), E; ℝ⟯ M → ∀ {T P : 𝓓'(Ω, ℂ)},
      (∀ (φ ψ : 𝓓(Ω, ℝ)) (f : C^∞⟮𝓘(ℝ, E), E; ℝ⟯), ⇑f = φ → ⇑ψ = G f → P φ = T ψ) →
      ∀ {t : ℝ}, A t T → A (t - M) P)
    {G : C^∞⟮𝓘(ℝ, E), E; ℝ⟯ →ₗ[ℝ] C^∞⟮𝓘(ℝ, E), E; ℝ⟯} {M : ℕ}
    (hG : G ∈ TauCeti.differentialOperators ℝ C^∞⟮𝓘(ℝ, E), E; ℝ⟯ C^∞⟮𝓘(ℝ, E), E; ℝ⟯
      C^∞⟮𝓘(ℝ, E), E; ℝ⟯ M)
    (h0 : ∀ (y : E) (η : TangentSpace 𝓘(ℝ, E) y →L[ℝ] ℝ), TauCeti.smoothPrincipalSymbol 𝓘(ℝ, E)
      (x := y) BoundarylessManifold.isInteriorPoint ⟨G, hG⟩ η = 0)
    {T P : 𝓓'(Ω, ℂ)}
    (hP : ∀ (φ ψ : 𝓓(Ω, ℝ)) (f : C^∞⟮𝓘(ℝ, E), E; ℝ⟯), ⇑f = φ → ⇑ψ = G f → P φ = T ψ)
    {t : ℝ} (hT : A t T) : A (t + 1 - M) P := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · -- An operator of order `0` is multiplication by `G 1`, which vanishes with the symbol.
    have hG1 : G 1 = 0 := ContMDiffMap.ext fun y ↦ by
      simpa [TauCeti.smoothPrincipalSymbol_eq_apply_one] using h0 y 0
    have hGf (f : C^∞⟮𝓘(ℝ, E), E; ℝ⟯) : G f = 0 := by
      simpa [hG1] using (TauCeti.mem_differentialOperators_zero_iff.1 hG) f 1
    have hP0 : P = 0 := by
      ext φ
      obtain ⟨ψ, hψ⟩ := TestFunction.exists_coe_eq_apply_of_mem_differentialOperators hG
        (f := ⟨φ, contMDiff_iff_contDiff.2 φ.contDiff⟩) rfl
      rw [hP φ ψ _ rfl hψ, show ψ = 0 from TestFunction.ext fun y ↦
        (congrFun hψ y).trans ((DFunLike.congr_fun (hGf _) y).trans (by simp))]
      simp
    exact hP0 ▸ hzero _
  · -- Otherwise `G` has order at most `M - 1`.
    obtain ⟨M', rfl⟩ := Nat.exists_eq_add_of_lt hM
    convert hmap ((TauCeti.forall_smoothPrincipalSymbol_eq_zero_iff ⟨G, hG⟩).1 h0) hP hT using 1
    push_cast
    ring

/-- Transposition by a matrix product of differential operators: if `R j` is the transpose
`φ ↦ ∑ i, S i (D i j φ)`, `Q j` the transpose `φ ↦ R j (C j φ)` and `P i` the transpose
`φ ↦ S i (∑ j, D i j (C j φ))`, then `∑ j, Q j = ∑ i, P i`. -/
private theorem sum_eq_sum_of_forall_apply_eq_sum {ι : Type*} [Fintype ι]
    {D C : ι → ι → C^∞⟮𝓘(ℝ, E), E; ℝ⟯ →ₗ[ℝ] C^∞⟮𝓘(ℝ, E), E; ℝ⟯} {r r' : ℕ}
    (hD : ∀ i j, D i j ∈ TauCeti.differentialOperators ℝ C^∞⟮𝓘(ℝ, E), E; ℝ⟯ C^∞⟮𝓘(ℝ, E), E; ℝ⟯
      C^∞⟮𝓘(ℝ, E), E; ℝ⟯ r)
    (hC : ∀ j k, C j k ∈ TauCeti.differentialOperators ℝ C^∞⟮𝓘(ℝ, E), E; ℝ⟯ C^∞⟮𝓘(ℝ, E), E; ℝ⟯
      C^∞⟮𝓘(ℝ, E), E; ℝ⟯ r')
    {S R Q P : ι → 𝓓'(Ω, ℂ)}
    (hR : ∀ j (φ : 𝓓(Ω, ℝ)) (ψ : ι → 𝓓(Ω, ℝ)) (f : C^∞⟮𝓘(ℝ, E), E; ℝ⟯), ⇑f = φ →
      (∀ i, ⇑(ψ i) = D i j f) → R j φ = ∑ i, S i (ψ i)) (k : ι)
    (hQ : ∀ j (φ ψ : 𝓓(Ω, ℝ)) (f : C^∞⟮𝓘(ℝ, E), E; ℝ⟯), ⇑f = φ → ⇑ψ = C j k f →
      Q j φ = R j ψ)
    (hP : ∀ i (φ ψ : 𝓓(Ω, ℝ)) (f : C^∞⟮𝓘(ℝ, E), E; ℝ⟯), ⇑f = φ →
      ⇑ψ = (∑ j, D i j ∘ₗ C j k) f → P i φ = S i ψ) :
    ∑ j, Q j = ∑ i, P i := by
  ext φ
  set f : C^∞⟮𝓘(ℝ, E), E; ℝ⟯ := ⟨φ, contMDiff_iff_contDiff.2 φ.contDiff⟩
  -- The test functions `C j k φ`, `D i j (C j k φ)` and `∑ j, D i j (C j k φ)`.
  choose χ hχ using fun j ↦ TestFunction.exists_coe_eq_apply_of_mem_differentialOperators (hC j k)
    (φ := φ) (f := f) rfl
  choose w hw using fun i j ↦ TestFunction.exists_coe_eq_apply_of_mem_differentialOperators
    (hD i j) (φ := χ j) (f := C j k f) (hχ j).symm
  choose u hu using fun i ↦ TestFunction.exists_coe_eq_apply_of_mem_differentialOperators
    (D := ∑ j, D i j ∘ₗ C j k)
    (Submodule.sum_mem _ fun j _ ↦ TauCeti.comp_mem_differentialOperators (hD i j) (hC j k))
    (φ := φ) (f := f) rfl
  have hwu (i : ι) : ∑ j, w i j = u i := TestFunction.ext fun y ↦ by
    simp [hw, hu, LinearMap.sum_apply]
  simp only [_root_.sum_apply]
  rw [Finset.sum_congr rfl fun j _ ↦ (hQ j φ (χ j) f rfl (hχ j)).trans
      (hR j (χ j) (fun i ↦ w i j) (C j k f) (hχ j).symm fun i ↦ hw i j),
    Finset.sum_comm, Finset.sum_congr rfl fun i _ ↦ hP i φ (u i) f rfl (hu i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← map_sum, hwu]

/-- **Elliptic regularity for square systems of differential operators, from the scalar case.**
Let `A t`, for `t ∈ ℝ`, be predicates on the distributions on `Ω`, decreasing in `t`, containing
`0` and closed under sums and negation. Suppose that a differential operator `G` of order at most
`M` on `C^∞(E)`, in Grothendieck's sense, maps `A t` to `A (t - M)` by transposition, and improves
`A t` to `A (t + M)` by transposition if its principal symbol `σ(G)(x, ⟪ξ, ·⟫)` vanishes at no
`ξ ∈ N`. Let `D i j`, for `i j` in a finite type `ι`, be differential operators of order at most
`m` on `C^∞(E)` whose matrix of principal symbols `σ(D i j)(x, ⟪ξ, ·⟫)` is invertible at every
`ξ ∈ N`. If `R j` is the transpose `φ ↦ ∑ i, S i (D i j φ)` of distributions `S i` on `Ω`, every
`R j` lies in `A s` and every `S i` lies in some `A t`, then every `S i` lies in `A (s + m)`. -/
theorem of_forall_mem_differentialOperators_of_scalar {x : E} {N : Set E}
    (hmono : ∀ {t t' : ℝ} {T : 𝓓'(Ω, ℂ)}, A t T → t' ≤ t → A t' T) (hzero : ∀ t, A t 0)
    (hadd : ∀ {t : ℝ} {T T' : 𝓓'(Ω, ℂ)}, A t T → A t T' → A t (T + T'))
    (hneg : ∀ {t : ℝ} {T : 𝓓'(Ω, ℂ)}, A t T → A t (-T))
    (hmap : ∀ {G : C^∞⟮𝓘(ℝ, E), E; ℝ⟯ →ₗ[ℝ] C^∞⟮𝓘(ℝ, E), E; ℝ⟯} {M : ℕ},
      G ∈ TauCeti.differentialOperators ℝ C^∞⟮𝓘(ℝ, E), E; ℝ⟯ C^∞⟮𝓘(ℝ, E), E; ℝ⟯
        C^∞⟮𝓘(ℝ, E), E; ℝ⟯ M → ∀ {T P : 𝓓'(Ω, ℂ)},
      (∀ (φ ψ : 𝓓(Ω, ℝ)) (f : C^∞⟮𝓘(ℝ, E), E; ℝ⟯), ⇑f = φ → ⇑ψ = G f → P φ = T ψ) →
      ∀ {t : ℝ}, A t T → A (t - M) P)
    (hell : ∀ {G : C^∞⟮𝓘(ℝ, E), E; ℝ⟯ →ₗ[ℝ] C^∞⟮𝓘(ℝ, E), E; ℝ⟯} {M : ℕ}
      (hG : G ∈ TauCeti.differentialOperators ℝ C^∞⟮𝓘(ℝ, E), E; ℝ⟯ C^∞⟮𝓘(ℝ, E), E; ℝ⟯
        C^∞⟮𝓘(ℝ, E), E; ℝ⟯ M),
      (∀ ξ ∈ N, TauCeti.smoothPrincipalSymbol 𝓘(ℝ, E) (x := x)
        BoundarylessManifold.isInteriorPoint ⟨G, hG⟩ (innerSL ℝ ξ : E →L[ℝ] ℝ) ≠ 0) →
      ∀ {T P : 𝓓'(Ω, ℂ)},
      (∀ (φ ψ : 𝓓(Ω, ℝ)) (f : C^∞⟮𝓘(ℝ, E), E; ℝ⟯), ⇑f = φ → ⇑ψ = G f → P φ = T ψ) →
      ∀ {t : ℝ}, A t P → A (t + M) T)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D : ι → ι → C^∞⟮𝓘(ℝ, E), E; ℝ⟯ →ₗ[ℝ] C^∞⟮𝓘(ℝ, E), E; ℝ⟯} {m : ℕ}
    (hD : ∀ i j, D i j ∈ TauCeti.differentialOperators ℝ C^∞⟮𝓘(ℝ, E), E; ℝ⟯ C^∞⟮𝓘(ℝ, E), E; ℝ⟯
      C^∞⟮𝓘(ℝ, E), E; ℝ⟯ m)
    {S R : ι → 𝓓'(Ω, ℂ)}
    (hR : ∀ j (φ : 𝓓(Ω, ℝ)) (ψ : ι → 𝓓(Ω, ℝ)) (f : C^∞⟮𝓘(ℝ, E), E; ℝ⟯), ⇑f = φ →
      (∀ i, ⇑(ψ i) = D i j f) → R j φ = ∑ i, S i (ψ i))
    (hσ : ∀ ξ ∈ N, (Matrix.of fun i j ↦ TauCeti.smoothPrincipalSymbol 𝓘(ℝ, E) (x := x)
      BoundarylessManifold.isInteriorPoint ⟨D i j, hD i j⟩ (innerSL ℝ ξ : E →L[ℝ] ℝ)).det ≠ 0)
    (hS : ∀ i, ∃ t, A t (S i)) {s : ℝ} (h : ∀ j, A s (R j)) (i : ι) : A (s + m) (S i) := by
  -- The cofactors `C j k`, of order at most `c = (card ι - 1) m`, and the composites
  -- `G i k = ∑ j, D i j ∘ C j k` of order at most `m + c`, with principal symbols `det σ(D)` on
  -- the diagonal and `0` off it.
  set c := (Fintype.card ι - 1) * m
  obtain ⟨C, hC, hσC⟩ := TauCeti.exists_smoothPrincipalSymbol_eq_adjugate (I := 𝓘(ℝ, E)) (M := E) hD
  set G : ι → ι → C^∞⟮𝓘(ℝ, E), E; ℝ⟯ →ₗ[ℝ] C^∞⟮𝓘(ℝ, E), E; ℝ⟯ := fun i k ↦ ∑ j, D i j ∘ₗ C j k
  have hG (i k : ι) : G i k ∈ TauCeti.differentialOperators ℝ C^∞⟮𝓘(ℝ, E), E; ℝ⟯
      C^∞⟮𝓘(ℝ, E), E; ℝ⟯ C^∞⟮𝓘(ℝ, E), E; ℝ⟯ (m + c) :=
    Submodule.sum_mem _ fun j _ ↦ TauCeti.comp_mem_differentialOperators (hD i j) (hC j k)
  have hσG (y : E) (η : TangentSpace 𝓘(ℝ, E) y →L[ℝ] ℝ) (i k : ι) :
      TauCeti.smoothPrincipalSymbol 𝓘(ℝ, E) (x := y) BoundarylessManifold.isInteriorPoint
        ⟨G i k, hG i k⟩ η =
      if i = k then (Matrix.of fun i j ↦ TauCeti.smoothPrincipalSymbol 𝓘(ℝ, E) (x := y)
        BoundarylessManifold.isInteriorPoint ⟨D i j, hD i j⟩ η).det else 0 :=
    TauCeti.smoothPrincipalSymbol_sum_comp_of_eq_adjugate hD hC _ (hσC y _ η) i k
  -- The transposes `Q j k : φ ↦ R j (C j k φ)` and `P i k : φ ↦ S i (G i k φ)`, related by
  -- `∑ j, Q j k = ∑ i, P i k`.
  choose Q hQ _ using fun j k ↦
    exists_forall_apply_eq_and_isMicrolocallySmoothAt_of_mem_differentialOperators (hC j k) (R j)
  choose P hP _ using fun i k ↦
    exists_forall_apply_eq_and_isMicrolocallySmoothAt_of_mem_differentialOperators (hG i k) (S i)
  have hQP (k : ι) : ∑ j, Q j k = ∑ i, P i k :=
    sum_eq_sum_of_forall_apply_eq_sum hD hC hR k (fun j ↦ hQ j k) fun i ↦ hP i k
  have hsum {r : ℝ} (t : Finset ι) {T : ι → 𝓓'(Ω, ℂ)} (hT : ∀ l ∈ t, A r (T l)) :
      A r (∑ l ∈ t, T l) :=
    Finset.sum_induction _ (A r) (fun _ _ ↦ hadd) (hzero r) hT
  -- One step: if every `S i` lies in `A t`, every `S k` lies in `A (min (s + m) (t + 1))`, by the
  -- scalar statement for `G k k`, whose principal symbol `det σ(D)` vanishes at no `ξ ∈ N`.
  refine of_forall_min_add_one (A := A) hmono hS (fun t hSt k ↦ ?_) i
  set r := min (s - c) (t + 1 - (m + c : ℕ))
  have hPkk : A r (P k k) := by
    rw [show P k k = ∑ j, Q j k - ∑ i ∈ Finset.univ.erase k, P i k by
      rw [hQP k, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), add_sub_cancel_right],
      sub_eq_add_neg]
    refine hadd (hsum _ fun j _ ↦ hmono (hmap (hC j k) (hQ j k) (h j)) (min_le_left _ _))
      (hneg (hsum _ fun i hi ↦ hmono ?_ (min_le_right _ _)))
    exact add_one_sub_of_forall_smoothPrincipalSymbol_eq_zero hzero hmap (hG i k)
      (fun y η ↦ by simp [hσG, Finset.ne_of_mem_erase hi]) (hP i k) (hSt i)
  convert hell (hG k k) (fun ξ hξ ↦ by
    have hσk := hσG x (innerSL ℝ ξ : E →L[ℝ] ℝ) k k
    simp only [↓reduceIte] at hσk
    exact hσk ▸ hσ ξ hξ) (hP k k) hPkk using 1
  simp only [r]
  push_cast
  rw [← min_add_add_right]
  congr 1 <;> ring

end Distribution
