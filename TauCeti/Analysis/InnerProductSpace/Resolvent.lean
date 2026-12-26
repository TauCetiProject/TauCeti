/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.FirmlyNonexpansive
public import TauCeti.Analysis.InnerProductSpace.Minty

/-!
# Resolvents of monotone sets

For `Γ ⊆ E × E` in a real inner product space and `γ : ℝ`, the resolvent `J_{γΓ} z` is the
point `x` with `(x, γ⁻¹ • (z - x)) ∈ Γ` when there is exactly one such `x`; for `γ ≠ 0` this
relation says `z ∈ x + γ Γ x`. Elsewhere it is `z`. Resolvents are the building blocks of the
proximal-point, forward–backward and Douglas–Rachford iterations, and for subdifferentials they
are proximal maps.

For monotone `Γ` and `γ > 0` the defining point is unique whenever it exists
(`TauCeti.IsMonotoneSet.resolvent_eq`), and the resolvent is firmly nonexpansive on the set of
`z` where it exists (`TauCeti.IsMonotoneSet.firmlyNonexpansiveOn_resolvent`). By Minty's theorem
it exists everywhere when `Γ` is maximal monotone and `E` is complete (`TauCeti.resolvent_spec`);
then `J_{γΓ} z = x` exactly when `(x, γ⁻¹ • (z - x)) ∈ Γ` (`Maximal.resolvent_eq_iff`),
`J_{γΓ} (z - γ • u) = z` exactly when `(z, -u) ∈ Γ` (`Maximal.resolvent_sub_smul_eq_self_iff`),
which identifies the fixed points of forward–backward maps, and the reflected resolvent
`2 • J_{γΓ} - id` is nonexpansive (`Maximal.lipschitzWith_reflection_resolvent`).
Monotonicity also bounds the norm of the scaled step `γ⁻¹ • (z - J_{γΓ} z)`
(`TauCeti.IsMonotoneSet.norm_le_of_sub_eq_smul`).
Conversely every firmly nonexpansive map `T` of `E` is the resolvent of the maximal monotone set
`{(T z, z - T z)}` (`TauCeti.maximal_graph_resolvent_eq`).

## References

* H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., CMS Books in Mathematics, Springer, 2017: Proposition 23.2, p. 393,
  Proposition 23.8 and Corollary 23.9, pp. 395–396, Corollary 23.11, p. 396, and
  Proposition 26.1(iv).
-/

public section

open Set
open scoped InnerProductSpace RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Γ : Set (E × E)}
  {γ : ℝ} {x y z : E}

open scoped Classical in
/-- The resolvent `J_{γΓ} z` of `Γ ⊆ E × E`: the unique `x` with `(x, γ⁻¹ • (z - x)) ∈ Γ` when
there is exactly one, and `z` otherwise (Bauschke–Combettes, Proposition 23.2(ii)). -/
noncomputable def resolvent (Γ : Set (E × E)) (γ : ℝ) (z : E) : E :=
  if h : ∃! x, (x, γ⁻¹ • (z - x)) ∈ Γ then h.choose else z

/-- Where the defining point is unique, the resolvent is that point. -/
theorem resolvent_mem (h : ∃! x, (x, γ⁻¹ • (z - x)) ∈ Γ) :
    (resolvent Γ γ z, γ⁻¹ • (z - resolvent Γ γ z)) ∈ Γ := by
  simp only [resolvent, h, ↓reduceDIte]
  exact h.choose_spec.1

/-- Where the defining point is unique, the resolvent equals any point satisfying the defining
relation. -/
theorem resolvent_eq_of_existsUnique (h : ∃! x, (x, γ⁻¹ • (z - x)) ∈ Γ)
    (hx : (x, γ⁻¹ • (z - x)) ∈ Γ) : resolvent Γ γ z = x :=
  h.unique (resolvent_mem h) hx

/-- Where there is no unique defining point, the resolvent returns its argument. -/
@[simp]
theorem resolvent_eq_self (h : ¬∃! x, (x, γ⁻¹ • (z - x)) ∈ Γ) : resolvent Γ γ z = z := by
  simp [resolvent, h]

/-- For monotone `Γ` and `γ > 0`, at most one `x` satisfies `(x, γ⁻¹ • (z - x)) ∈ Γ`. -/
theorem IsMonotoneSet.resolvent_unique (hΓ : IsMonotoneSet (innerₗ E) Γ) (hγ : 0 < γ)
    (hx : (x, γ⁻¹ • (z - x)) ∈ Γ) (hy : (y, γ⁻¹ • (z - y)) ∈ Γ) : x = y := by
  -- The monotonicity gap of the two points is `-γ⁻¹ ‖x - y‖²`, so it is nonnegative only if
  -- `x = y`.
  have hgap : γ⁻¹ • (z - x) - γ⁻¹ • (z - y) = γ⁻¹ • -(x - y) := by module
  have h := hΓ.nonneg hx hy
  rw [innerₗ_apply_apply, hgap, inner_smul_right, inner_neg_right,
    real_inner_self_eq_norm_sq] at h
  have h' : 0 ≤ -‖x - y‖ ^ 2 := (mul_nonneg_iff_of_pos_left (inv_pos.2 hγ)).1 h
  exact sub_eq_zero.1 (norm_le_zero_iff.1 (by nlinarith [norm_nonneg (x - y)]))

/-- For monotone `Γ` and `γ > 0`, the resolvent at `z` is any `x` with
`(x, γ⁻¹ • (z - x)) ∈ Γ`. -/
theorem IsMonotoneSet.resolvent_eq (hΓ : IsMonotoneSet (innerₗ E) Γ) (hγ : 0 < γ)
    (hx : (x, γ⁻¹ • (z - x)) ∈ Γ) : resolvent Γ γ z = x :=
  resolvent_eq_of_existsUnique ⟨x, hx, fun _ hy ↦ hΓ.resolvent_unique hγ hy hx⟩ hx

/-- For monotone `Γ` and `γ > 0`, the resolvent is firmly nonexpansive on the set of `z` for
which some `x` has `(x, γ⁻¹ • (z - x)) ∈ Γ` (Bauschke–Combettes, Proposition 23.8). -/
theorem IsMonotoneSet.firmlyNonexpansiveOn_resolvent (hΓ : IsMonotoneSet (innerₗ E) Γ)
    (hγ : 0 < γ) :
    FirmlyNonexpansiveOn (resolvent Γ γ) {z | ∃ x, (x, γ⁻¹ • (z - x)) ∈ Γ} := by
  refine (FirmlyNonexpansiveOn.iff_re_inner_sub_sub_nonneg (𝕜 := ℝ) _ _).2 ?_
  rintro z ⟨x, hx⟩ w ⟨y, hy⟩
  rw [hΓ.resolvent_eq hγ hx, hΓ.resolvent_eq hγ hy, RCLike.re_to_real]
  have h := hΓ.nonneg hx hy
  rw [innerₗ_apply_apply, ← smul_sub, inner_smul_right] at h
  exact nonneg_of_mul_nonneg_right (by linarith) (inv_pos.2 hγ)

/-- If `(y, v)` and `(y', v')` lie in a monotone set and `y - y' = γ • v'` with `γ > 0`, then
`‖v'‖ ≤ ‖v‖`. For `y' = J_{γΓ} y` and `v' = γ⁻¹ • (y - y')` this bounds the Yosida approximation
at `y` by any `v` with `(y, v) ∈ Γ`, so the scaled steps of the proximal-point iteration do not
grow in norm. -/
theorem IsMonotoneSet.norm_le_of_sub_eq_smul {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Γ : Set (E × E)} (hΓ : IsMonotoneSet (innerₗ E) Γ) {y y' v v' : E}
    {γ : ℝ} (hγ : 0 < γ) (h : (y, v) ∈ Γ) (h' : (y', v') ∈ Γ) (hy : y - y' = γ • v') :
    ‖v'‖ ≤ ‖v‖ := by
  have hmono := hΓ.nonneg h h'
  simp only [innerₗ_apply_apply, hy, real_inner_smul_left, inner_sub_right,
    real_inner_self_eq_norm_sq] at hmono
  -- Monotonicity gives `‖v'‖ ^ 2 ≤ ⟪v', v⟫ ≤ ‖v'‖ * ‖v‖`.
  have hle : ‖v'‖ ^ 2 ≤ ‖v'‖ * ‖v‖ :=
    (sub_nonneg.1 (nonneg_of_mul_nonneg_right (by rwa [mul_sub]) hγ)).trans
      (real_inner_le_norm v' v)
  nlinarith [norm_nonneg v', norm_nonneg v]

/-- **Resolvents of maximal monotone sets** (Bauschke–Combettes, Corollary 23.11(i)): for
maximal monotone `Γ` in a real Hilbert space and `γ > 0`, every `z` has exactly one `x` with
`(x, γ⁻¹ • (z - x)) ∈ Γ`, and the resolvent `J_{γΓ}` is firmly nonexpansive on `E`. -/
theorem resolvent_spec [CompleteSpace E] (hΓ : Maximal (IsMonotoneSet (innerₗ E)) Γ)
    (hγ : 0 < γ) :
    (∀ z, ∃! x, (x, γ⁻¹ • (z - x)) ∈ Γ) ∧ FirmlyNonexpansiveOn (resolvent Γ γ) univ := by
  -- `γ Γ = {(x, γ u) | (x, u) ∈ Γ}` is maximal monotone; apply Minty's theorem to it.
  have hγΓ := (maximal_isMonotoneSet_preimage_iff 0 0 (inv_pos.2 hγ)).2 hΓ
  have hex (z : E) : ∃ x, (x, γ⁻¹ • (z - x)) ∈ Γ := by
    obtain ⟨x, hx⟩ := (maximal_isMonotoneSet_iff hγΓ.prop).1 hγΓ z
    exact ⟨x, by simpa using hx⟩
  refine ⟨fun z ↦ ?_, (hΓ.prop.firmlyNonexpansiveOn_resolvent hγ).mono fun z _ ↦ hex z⟩
  obtain ⟨x, hx⟩ := hex z
  exact ⟨x, hx, fun _ hy ↦ hΓ.prop.resolvent_unique hγ hy hx⟩

/-- **Graph of the resolvent**: for a maximal monotone `Γ` in a real Hilbert space and `γ > 0`,
`J_{γΓ} z = x` exactly when `(x, γ⁻¹ • (z - x)) ∈ Γ`. -/
theorem _root_.Maximal.resolvent_eq_iff [CompleteSpace E]
    (hΓ : Maximal (IsMonotoneSet (innerₗ E)) Γ) (hγ : 0 < γ) :
    resolvent Γ γ z = x ↔ (x, γ⁻¹ • (z - x)) ∈ Γ := by
  refine ⟨fun h ↦ ?_, hΓ.prop.resolvent_eq hγ⟩
  subst x
  exact resolvent_mem ((resolvent_spec hΓ hγ).1 z)

/-- **Fixed points of forward–backward maps** (Bauschke–Combettes, Proposition 26.1(iv)): for a
maximal monotone `Γ` in a real Hilbert space and `γ > 0`, `J_{γΓ} (z - γ • u) = z` exactly when
`(z, -u) ∈ Γ`. With `u = C z` the fixed points of `x ↦ J_{γΓ} (x - γ • C x)` are the zeros of
`Γ + C`. -/
theorem _root_.Maximal.resolvent_sub_smul_eq_self_iff [CompleteSpace E]
    (hΓ : Maximal (IsMonotoneSet (innerₗ E)) Γ) (hγ : 0 < γ) {u : E} :
    resolvent Γ γ (z - γ • u) = z ↔ (z, -u) ∈ Γ := by
  rw [hΓ.resolvent_eq_iff hγ, sub_sub_cancel_left, smul_neg, smul_smul, inv_mul_cancel₀ hγ.ne',
    one_smul]

/-- For maximal monotone `Γ` in a real Hilbert space and `γ > 0`, the reflected resolvent
`2 • J_{γΓ} - id` is nonexpansive (Bauschke–Combettes, Corollary 23.11(ii)). -/
theorem _root_.Maximal.lipschitzWith_reflection_resolvent [CompleteSpace E]
    (hΓ : Maximal (IsMonotoneSet (innerₗ E)) Γ) (hγ : 0 < γ) :
    LipschitzWith 1 fun z ↦ (2 : ℝ) • resolvent Γ γ z - z :=
  lipschitzOnWith_univ.1
    ((FirmlyNonexpansiveOn.iff_lipschitzOnWith_reflection (𝕜 := ℝ) _ _).1
      (resolvent_spec hΓ hγ).2)

/-- **Every firmly nonexpansive map is a resolvent** (Bauschke–Combettes, Proposition 23.8 and
Corollary 23.9): for `T` firmly nonexpansive on `E`, the set `{(T z, z - T z)}` is maximal
monotone and its resolvent at `γ = 1` is `T`. -/
theorem maximal_graph_resolvent_eq {T : E → E} (hT : FirmlyNonexpansiveOn T univ) :
    Maximal (IsMonotoneSet (innerₗ E)) (range fun z ↦ (T z, z - T z)) ∧
      resolvent (range fun z ↦ (T z, z - T z)) 1 = T := by
  have hmono : IsMonotoneSet (innerₗ E) (range fun z ↦ (T z, z - T z)) := by
    refine isMonotoneSet_iff.2 ?_
    rintro _ ⟨z, rfl⟩ _ ⟨w, rfl⟩
    simpa only [innerₗ_apply_apply, RCLike.re_to_real] using
      hT.re_inner_sub_sub_nonneg (𝕜 := ℝ) (mem_univ z) (mem_univ w)
  have hmem (z : E) : (T z, (1 : ℝ)⁻¹ • (z - T z)) ∈ range fun z ↦ (T z, z - T z) :=
    ⟨z, by simp⟩
  exact ⟨maximal_isMonotoneSet_of_forall_exists hmono fun z ↦ ⟨T z, by simpa using hmem z⟩,
    funext fun z ↦ hmono.resolvent_eq one_pos (hmem z)⟩

end TauCeti
