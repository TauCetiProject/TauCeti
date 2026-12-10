/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Elliptic
public import TauCeti.Analysis.Pseudodifferential.Symbol.Classical.Comp
public import TauCeti.Analysis.Pseudodifferential.Symbol.Classical.Map
public import TauCeti.Analysis.Pseudodifferential.Symbol.Elliptic
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Bounds

/-!
# Ellipticity of classical symbols at large frequencies

A classical symbol is elliptic when its principal symbol is invertible at every nonzero
frequency. Its inverse principal symbol is homogeneous of degree `-m` and is determined uniquely
by the two inverse identities.

The principal symbol `a_m` of a classical symbol `a` of order `m` governs the full symbol at large
frequencies: `a(x, ξ) - a_m(x, ξ)` has order `m - 1`. This file reads invertibility of `a_m` off
invertibility of the full symbol with the inverse bound `‖a(x, ξ)⁻¹‖ ≤ C ⟨ξ⟩^(-m)`
(`TauCeti.Symbol.IsEllipticOn`), and conversely, both globally and microlocally.

* `TauCeti.ClassicalSymbol.isElliptic_iff_forall_isCompact`: `a` is elliptic, that is `a_m(x, ξ)`
  is invertible at every nonzero frequency, exactly when on every compact set of positions the full
  symbol is invertible with the inverse bound at all large frequencies.
* `TauCeti.ClassicalSymbol.exists_isEllipticOn_of_isInvertible_coefficient_principal`: **microlocal
  ellipticity.** If `a_m(x₀, ξ₀)` is invertible at one point with `ξ₀ ≠ 0`, then the full symbol is
  invertible with the inverse bound at the points `(x, ξ)` with `x` near `x₀`, `ξ` in an open cone
  around `ξ₀` and `‖ξ‖` large. Since `a_m` is continuous away from `ξ = 0` and homogeneous, it is
  invertible with `‖a_m(x, ξ)⁻¹‖ ≤ B ‖ξ‖^(-m)` on such a conic neighbourhood
  (`TauCeti.HomogeneousSymbol.exists_isInvertible_and_norm_inverse_le_rpow`), and the full symbol
  is a small perturbation of it there.
* `TauCeti.ClassicalSymbol.isInvertible_coefficient_principal_of_isEllipticOn`: the converse,
  along the ray through `ξ₀`
  (`TauCeti.ClassicalSymbol.isInvertible_coefficient_principal_of_eventually`).

Together these say that the characteristic set of a classical symbol is the set of nonzero
covectors at which its principal symbol is not invertible
(`TauCeti.ClassicalSymbol.mem_characteristicSet_toSymbol_iff`).

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1 (classical
  symbols, their principal symbols and the characteristic set).
* M. E. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI*, September 2008,
  Lecture I, (4.1)–(4.6).
-/

public section

noncomputable section

open Filter Topology

namespace TauCeti

namespace ClassicalSymbol

open HomogeneousSymbol

section

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] {m : ℝ}

/-! ### Elliptic classical symbols -/

section Elliptic

/-- A classical symbol is *elliptic* if its principal symbol is: its value at every position and
every nonzero frequency is an invertible continuous linear map. -/
def IsElliptic (a : ClassicalSymbol n V W m) : Prop :=
  a.principal.IsElliptic

/-- Ellipticity of a classical symbol is ellipticity of its principal symbol, whose pointwise
inverse is then `HomogeneousSymbol.inverse`. -/
theorem isElliptic_def {a : ClassicalSymbol n V W m} : a.IsElliptic ↔ a.principal.IsElliptic :=
  Iff.rfl

/-- A classical symbol is elliptic when its principal symbol is invertible at every position and
every nonzero frequency. -/
theorem isElliptic_iff {a : ClassicalSymbol n V W m} :
    a.IsElliptic ↔ ∀ x ξ, ξ ≠ 0 → (a.principal.coefficient (x, ξ)).IsInvertible :=
  HomogeneousSymbol.isElliptic_iff

/-- The classical symbol `χ(ξ) a(x, ξ)` of a single homogeneous term is elliptic exactly when the
term is. -/
@[simp]
theorem isElliptic_ofHomogeneous_iff (χ : FrequencyCutoff (CoordinateSpace n))
    {a : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V W m} :
    (ofHomogeneous χ a).IsElliptic ↔ a.IsElliptic := by
  rw [isElliptic_def, principal_ofHomogeneous]

/-- Multiplying by a nonzero complex number does not change ellipticity. -/
@[simp]
theorem isElliptic_smul_iff {c : ℂ} (hc : c ≠ 0) {a : ClassicalSymbol n V W m} :
    (c • a).IsElliptic ↔ a.IsElliptic := by
  rw [isElliptic_def, principal_smul, HomogeneousSymbol.isElliptic_smul_iff hc, isElliptic_def]

/-- The pointwise composition of elliptic classical symbols is elliptic. -/
theorem IsElliptic.comp {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U] {m' : ℝ}
    {b : ClassicalSymbol n W U m'} {a : ClassicalSymbol n V W m} (hb : b.IsElliptic)
    (ha : a.IsElliptic) : (b.comp a).IsElliptic := by
  rw [isElliptic_def, principal_comp]
  exact (isElliptic_def.1 hb).comp (isElliptic_def.1 ha)

/-- Between Banach spaces, a classical symbol is elliptic exactly when its principal symbol is
bijective at every position and every nonzero frequency. -/
theorem isElliptic_iff_bijective [CompleteSpace V] [CompleteSpace W]
    {a : ClassicalSymbol n V W m} :
    a.IsElliptic ↔ ∀ x ξ, ξ ≠ 0 → Function.Bijective (a.principal.coefficient (x, ξ)) :=
  HomogeneousSymbol.isElliptic_iff_bijective

/-- Adding a classical symbol with vanishing principal symbol, that is, of order `m - 1`
(`TauCeti.ClassicalSymbol.principal_eq_zero_iff`), does not change ellipticity. -/
theorem isElliptic_add_iff {a b : ClassicalSymbol n V W m} (hb : b.principal = 0) :
    (a + b).IsElliptic ↔ a.IsElliptic := by
  rw [isElliptic_def, principal_add, hb, add_zero, isElliptic_def]

/-- **The inverse principal symbol.** The principal symbol `a_m` of an elliptic classical symbol of
order `m` has a unique two-sided inverse at every nonzero frequency that is a homogeneous symbol of
degree `-m`, namely `TauCeti.HomogeneousSymbol.inverse`. -/
theorem existsUnique_inversePrincipalSymbol [CompleteSpace V] {a : ClassicalSymbol n V W m}
    (ha : a.IsElliptic) :
    ∃! b : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) W V (-m),
      ∀ x ξ, ξ ≠ 0 →
        b.coefficient (x, ξ) ∘L a.principal.coefficient (x, ξ) = ContinuousLinearMap.id ℂ V ∧
          a.principal.coefficient (x, ξ) ∘L b.coefficient (x, ξ) = ContinuousLinearMap.id ℂ W :=
  have hp := isElliptic_def.1 ha
  ⟨a.principal.inverse hp, fun _ _ hξ => ⟨coefficient_inverse_comp_coefficient _ hp hξ,
    coefficient_comp_coefficient_inverse _ hp hξ⟩, fun b hb =>
      eq_inverse_of_comp_eq_id_left _ hp <| ext_of_ne_zero fun x ξ hξ => by
        simpa [hξ] using (hb x ξ hξ).1⟩

variable [CompleteSpace V]

/-- **Invertibility at large frequencies from the principal symbol.** Let `K` be a compact set of
positions and `Γ` a set of frequencies such that the principal symbol `a_m(x, ξ)` of a classical
symbol of order `m` is invertible for `x ∈ K`, `ξ ∈ Γ` and `‖ξ‖ ≥ 2`, with
`‖a_m(x, ξ)⁻¹‖ ≤ C₀ ⟨ξ⟩^(-m)`. Then the full symbol `a(x, ξ)` is invertible for `x ∈ K` and `ξ ∈ Γ`
of norm at least some radius `R`, with `‖a(x, ξ)⁻¹‖ ≤ C ⟨ξ⟩^(-m)`. Nothing is assumed at positions
outside `K` or at frequencies outside `Γ`. -/
theorem exists_isInvertible_and_norm_inverse_le_of_principal {a : ClassicalSymbol n V W m}
    {K : Set (CoordinateSpace n)} (hK : IsCompact K) {Γ : Set (CoordinateSpace n)} {C₀ : ℝ}
    (h : ∀ x ∈ K, ∀ ξ ∈ Γ, 2 ≤ ‖ξ‖ → (a.principal.coefficient (x, ξ)).IsInvertible ∧
      ‖(a.principal.coefficient (x, ξ)).inverse‖ ≤ C₀ * (1 + ‖ξ‖ ^ 2) ^ (-m / 2)) :
    ∃ R C : ℝ, ∀ x ∈ K, ∀ ξ ∈ Γ, R ≤ ‖ξ‖ → (a.toSymbol.coefficient (x, ξ)).IsInvertible ∧
      ‖(a.toSymbol.coefficient (x, ξ)).inverse‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ (-m / 2) := by
  obtain ⟨C₁, hC₁⟩ := a.exists_norm_toSymbol_sub_principal_le hK
  refine ⟨max 2 (2 * C₀ * C₁), 2 * C₀, fun x hx ξ hξΓ hξ ↦ ?_⟩
  have h2 : 2 ≤ ‖ξ‖ := (le_max_left _ _).trans hξ
  exact (h x hx ξ hξΓ h2).1.isInvertible_and_norm_inverse_le_of_norm_sub_le_rpow_weight
    (by positivity) (le_max_right _ _) hξ (h x hx ξ hξΓ h2).2 (hC₁ x hx ξ h2)

/-- **Invertibility of an elliptic symbol at large frequencies.** On every compact set `K` of
positions, the full symbol `a(x, ξ)` of an elliptic classical symbol of order `m` is invertible at
all frequencies of norm at least some radius `R`, with `‖a(x, ξ)⁻¹‖ ≤ C ⟨ξ⟩^(-m)`. -/
theorem IsElliptic.exists_isInvertible_and_norm_inverse_le {a : ClassicalSymbol n V W m}
    (ha : a.IsElliptic) {K : Set (CoordinateSpace n)} (hK : IsCompact K) :
    ∃ R C : ℝ, ∀ x ∈ K, ∀ ξ, R ≤ ‖ξ‖ → (a.toSymbol.coefficient (x, ξ)).IsInvertible ∧
      ‖(a.toSymbol.coefficient (x, ξ)).inverse‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ (-m / 2) := by
  -- The inverse of the principal symbol is bounded by `C₀ ⟨ξ⟩^(-m)` at frequencies of norm at
  -- least `2`, where it agrees with its cut-off symbol of order `-m`.
  have ha' := isElliptic_def.1 ha
  obtain ⟨C₀, hC₀⟩ :=
    (cutoffSymbol default (a.principal.inverse ha')).exists_norm_coefficient_le K hK
  obtain ⟨R, C, hRC⟩ := exists_isInvertible_and_norm_inverse_le_of_principal hK (Γ := Set.univ)
    (C₀ := C₀) fun x hx ξ _ h2 ↦ ⟨isElliptic_iff.1 ha x ξ (norm_pos_iff.1 (by linarith)), by
      have hM := hC₀ x hx ξ
      rwa [coefficient_cutoffSymbol_of_two_le_norm _ _ h2,
        HomogeneousSymbol.coefficient_inverse] at hM⟩
  exact ⟨R, C, fun x hx ξ ↦ hRC x hx ξ (Set.mem_univ ξ)⟩

/-- **Ellipticity on compact sets of positions.** On every compact set `K` of positions, an
elliptic classical symbol is elliptic at the frequencies of norm at least some radius `R`, in the
sense of `TauCeti.Symbol.IsEllipticOn`. -/
theorem IsElliptic.exists_isEllipticOn {a : ClassicalSymbol n V W m} (ha : a.IsElliptic)
    {K : Set (CoordinateSpace n)} (hK : IsCompact K) :
    ∃ R, a.toSymbol.IsEllipticOn {p | p.1 ∈ K ∧ R ≤ ‖p.2‖} := by
  obtain ⟨R, C, hC⟩ := ha.exists_isInvertible_and_norm_inverse_le hK
  exact ⟨R, Symbol.isEllipticOn_iff.2 fun _ _ ↦ ⟨C, fun p hp _ ↦ hC p.1 hp.1 p.2 hp.2⟩⟩

/-- **Elliptic symbols with coefficients constant off a compact set.** An elliptic classical
symbol whose full symbol at every position outside a compact set `K` is its full symbol at some
position of `K` is elliptic above a radius independent of the position. -/
theorem IsElliptic.exists_isEllipticAbove {a : ClassicalSymbol n V W m} (ha : a.IsElliptic)
    {K : Set (CoordinateSpace n)} (hK : IsCompact K)
    (hKa : ∀ x ∉ K, ∃ y ∈ K, ∀ ξ, a.toSymbol.coefficient (x, ξ) = a.toSymbol.coefficient (y, ξ)) :
    ∃ R, a.toSymbol.IsEllipticAbove R := by
  obtain ⟨R, C, hRC⟩ := ha.exists_isInvertible_and_norm_inverse_le hK
  refine ⟨R, Symbol.isEllipticAbove_iff.2 fun _ _ ↦ ⟨C, fun x _ ξ hξ ↦ ?_⟩⟩
  by_cases hx : x ∈ K
  · exact hRC x hx ξ hξ
  · obtain ⟨y, hy, hxy⟩ := hKa x hx
    rw [hxy ξ]
    exact hRC y hy ξ hξ

/-- **The principal symbol along an elliptic ray.** If `ξ ≠ 0` and, for all large `t`, `a(x, t ξ)`
is invertible with `‖a(x, t ξ)⁻¹‖ ≤ C ⟨t ξ⟩^(-m)`, then `a_m(x, ξ)` is invertible. -/
theorem isInvertible_coefficient_principal_of_eventually {a : ClassicalSymbol n V W m}
    {x ξ : CoordinateSpace n} (hξ : ξ ≠ 0) {C : ℝ}
    (h : ∀ᶠ t : ℝ in atTop, (a.toSymbol.coefficient (x, t • ξ)).IsInvertible ∧
      ‖(a.toSymbol.coefficient (x, t • ξ)).inverse‖ ≤ C * (1 + ‖t • ξ‖ ^ 2) ^ (-m / 2)) :
    (a.principal.coefficient (x, ξ)).IsInvertible := by
  obtain ⟨C₁, hC₁⟩ := a.exists_norm_toSymbol_sub_principal_le (isCompact_singleton (x := x))
  obtain ⟨t, ⟨hB, hM⟩, ht, hT⟩ := (h.and ((eventually_gt_atTop 0).and
    (eventually_ge_atTop (max 2 (2 * C * C₁) / ‖ξ‖)))).exists
  rw [div_le_iff₀ (norm_pos_iff.2 hξ), ← Real.norm_of_nonneg ht.le, ← norm_smul] at hT
  have hd := hC₁ x rfl (t • ξ) ((le_max_left _ _).trans hT)
  rw [← norm_neg, neg_sub, a.principal.homogeneous x ξ _ ht] at hd
  exact (ContinuousLinearMap.isInvertible_smul_iff_of_isScalarTower (by positivity)).1
    (hB.isInvertible_and_norm_inverse_le_of_norm_sub_le_rpow_weight (by positivity)
      (le_max_right _ _) hT hM hd).1

end Elliptic

section PointwiseAdjoint

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

variable (a : ClassicalSymbol n V W m)

/-- The pointwise adjoint `a†` is elliptic exactly when `a` is. -/
@[simp]
theorem isElliptic_pointwiseAdjoint_iff : a.pointwiseAdjoint.IsElliptic ↔ a.IsElliptic := by
  rw [isElliptic_def, principal_pointwiseAdjoint, HomogeneousSymbol.isElliptic_adjoint_iff,
    isElliptic_def]

end PointwiseAdjoint

end

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] {m : ℝ}

/-! ### Global ellipticity -/

/-- **Ellipticity from invertibility at large frequencies.** If at every position `x` the full
symbol `a(x, ξ)` is invertible at all frequencies of norm at least some `R`, with
`‖a(x, ξ)⁻¹‖ ≤ C ⟨ξ⟩^(-m)`, then the classical symbol is elliptic. -/
theorem isElliptic_of_forall_exists_norm_inverse_le {a : ClassicalSymbol n V W m}
    (h : ∀ x, ∃ R C : ℝ, ∀ ξ, R ≤ ‖ξ‖ → (a.toSymbol.coefficient (x, ξ)).IsInvertible ∧
      ‖(a.toSymbol.coefficient (x, ξ)).inverse‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ (-m / 2)) :
    a.IsElliptic := by
  refine isElliptic_iff.2 fun x ξ hξ ↦ (h x).elim fun R ⟨C, hRC⟩ ↦
    isInvertible_coefficient_principal_of_eventually hξ (C := C) ?_
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (R / ‖ξ‖)] with t ht htR
  exact hRC _ (by rwa [norm_smul, Real.norm_of_nonneg ht.le, ← div_le_iff₀ (norm_pos_iff.2 hξ)])

/-- **Ellipticity as invertibility at large frequencies.** A classical symbol of order `m` is
elliptic exactly when, on every compact set of positions, its full symbol `a(x, ξ)` is invertible
at all frequencies of norm at least some radius `R`, with `‖a(x, ξ)⁻¹‖ ≤ C ⟨ξ⟩^(-m)`. -/
theorem isElliptic_iff_forall_isCompact {a : ClassicalSymbol n V W m} :
    a.IsElliptic ↔ ∀ K : Set (CoordinateSpace n), IsCompact K → ∃ R C : ℝ, ∀ x ∈ K, ∀ ξ,
      R ≤ ‖ξ‖ → (a.toSymbol.coefficient (x, ξ)).IsInvertible ∧
        ‖(a.toSymbol.coefficient (x, ξ)).inverse‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ (-m / 2) :=
  ⟨fun ha _ hK ↦ ha.exists_isInvertible_and_norm_inverse_le hK, fun h ↦
    isElliptic_of_forall_exists_norm_inverse_le fun x ↦
      (h {x} isCompact_singleton).imp fun _ ↦ .imp fun _ hC ξ ↦ hC x rfl ξ⟩

/-! ### Microlocal ellipticity -/

/-- **Microlocal ellipticity from the principal symbol.** If the principal symbol of a classical
symbol of order `m` is invertible at `(x₀, ξ₀)` with `ξ₀ ≠ 0`, then the symbol is elliptic
(`TauCeti.Symbol.IsEllipticOn`) at the points `(x, ξ)` with `x` in a neighbourhood `U` of `x₀`,
`ξ` in an open cone `Γ` containing `ξ₀` and `‖ξ‖` at least some radius. -/
theorem exists_isEllipticOn_of_isInvertible_coefficient_principal {a : ClassicalSymbol n V W m}
    {x₀ ξ₀ : CoordinateSpace n} (hξ₀ : ξ₀ ≠ 0)
    (ha : (a.principal.coefficient (x₀, ξ₀)).IsInvertible) :
    ∃ U ∈ 𝓝 x₀, ∃ Γ : Set (CoordinateSpace n), IsOpen Γ ∧ ξ₀ ∈ Γ ∧
      (∀ t : ℝ, 0 < t → ∀ η ∈ Γ, t • η ∈ Γ) ∧
        ∃ R : ℝ, a.toSymbol.IsEllipticOn {q | q.1 ∈ U ∧ q.2 ∈ Γ ∧ R ≤ ‖q.2‖} := by
  obtain ⟨U, hU, Γ, hΓ, hξ₀Γ, hcone, B, hB⟩ :=
    a.principal.exists_isInvertible_and_norm_inverse_le_rpow hξ₀ ha
  obtain ⟨δ, hδ, hδU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hU
  -- For `‖ξ‖ ≥ 2`, `‖ξ‖^(-m) ≤ 2^(|m| / 2) ⟨ξ⟩^(-m)`, so the principal symbol satisfies the inverse
  -- bound of order `-m` over `closedBall x₀ δ × Γ`, and the full symbol is a small perturbation.
  obtain ⟨R, C, hRC⟩ := exists_isInvertible_and_norm_inverse_le_of_principal
    (isCompact_closedBall x₀ δ) (Γ := Γ) (C₀ := B * 2 ^ (|m| / 2)) fun x hx ξ hξ h2 ↦ by
      obtain ⟨hinv, hbound⟩ := hB x (hδU hx) ξ hξ (norm_pos_iff.1 (by linarith))
      have hw := Real.abs_rpow_le_two_rpow_mul_one_add_sq_rpow (t := ‖ξ‖)
        (by rw [abs_norm]; linarith) (-m)
      rw [abs_norm, abs_neg] at hw
      have hB0 : 0 ≤ B :=
        nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hbound) (by positivity)
      refine ⟨hinv, hbound.trans ?_⟩
      calc B * ‖ξ‖ ^ (-m) ≤ B * (2 ^ (|m| / 2) * (1 + ‖ξ‖ ^ 2) ^ (-m / 2)) := by gcongr
        _ = _ := by ring
  exact ⟨Metric.closedBall x₀ δ, Metric.closedBall_mem_nhds x₀ hδ, Γ, hΓ, hξ₀Γ, hcone, R,
    Symbol.isEllipticOn_iff.2 fun _ _ ↦ ⟨C, fun p hp _ ↦ hRC p.1 hp.1 p.2 hp.2.1 hp.2.2⟩⟩

/-- **The principal symbol where the symbol is microlocally elliptic.** If a classical symbol of
order `m` is elliptic (`TauCeti.Symbol.IsEllipticOn`) at the points `(x, ξ)` with `x ∈ U`, `ξ ∈ Γ`
and `‖ξ‖ ≥ R`, then its principal symbol is invertible at every `(x₀, ξ₀)` with `x₀ ∈ U` and
`ξ₀ ≠ 0` whose ray `{t ξ₀ | t > 0}` lies in `Γ`. -/
theorem isInvertible_coefficient_principal_of_isEllipticOn {a : ClassicalSymbol n V W m}
    {x₀ ξ₀ : CoordinateSpace n} (hξ₀ : ξ₀ ≠ 0) {U Γ : Set (CoordinateSpace n)} (hx₀ : x₀ ∈ U)
    (hray : ∀ t : ℝ, 0 < t → t • ξ₀ ∈ Γ) {R : ℝ}
    (ha : a.toSymbol.IsEllipticOn {q | q.1 ∈ U ∧ q.2 ∈ Γ ∧ R ≤ ‖q.2‖}) :
    (a.principal.coefficient (x₀, ξ₀)).IsInvertible := by
  obtain ⟨C, hC⟩ := Symbol.isEllipticOn_iff.1 ha {x₀} isCompact_singleton
  refine isInvertible_coefficient_principal_of_eventually hξ₀ (C := C) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (R / ‖ξ₀‖)] with t ht htR
  refine hC (x₀, t • ξ₀) ⟨hx₀, hray t ht, ?_⟩ rfl
  rw [norm_smul, Real.norm_of_nonneg ht.le]
  exact (div_le_iff₀ (norm_pos_iff.2 hξ₀)).1 htR

end ClassicalSymbol

end TauCeti
