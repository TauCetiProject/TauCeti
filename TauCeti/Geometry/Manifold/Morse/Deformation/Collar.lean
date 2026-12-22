/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Collar.Global
public import TauCeti.Geometry.Manifold.Morse.CriticalPoints.Band
public import TauCeti.Geometry.Manifold.Morse.Deformation

/-!
# The collar of a regular level in its sublevel

Let `f` be a smooth real function on a boundaryless finite-dimensional manifold `M` and `c` a
regular value of `f` below which some band `f⁻¹[a, c]`, `a < c`, is compact. Then the level
`f⁻¹(c)` is collared in the sublevel `{f ≤ c}` (`TauCeti.isCollared_levelInclusion`): there is an
open embedding of `f⁻¹(c) × [0, 1)` into `{f ≤ c}` restricting to the inclusion
`TauCeti.levelInclusion` on `f⁻¹(c) × {0}`. Together with the open sublevel `{f < c}`, which is
the complement of the level in `{f ≤ c}` (`TauCeti.range_inclusion_eq_compl_range_levelInclusion`),
this exhibits `{f ≤ c}` as a space whose interior `{f < c}` is open in `M` and whose boundary
`f⁻¹(c)` is collared. A compact such sublevel, such as the closure of a domain `{F < c}` in a
cotangent bundle bounded by a regular level `F⁻¹(c)`, is then in the form in which Lefschetz
duality and the shriek maps built from it apply (`TauCeti.HomologicalOrientation.shriekIntoRel`).

The collar is the flow of a vector field `X` with `df(X) = -1` near the band below `c`
(`TauCeti.exists_flow_apply_eq_sub`). The topological statement, for any flow lowering `f` at unit
speed through the band `a ≤ f ≤ b`, is `Flow.isCollared_levelInclusion_of_apply_eq_sub`. A compact
band ending at a regular value ends with a compact band `f⁻¹[a', c]` free of critical points
(`TauCeti.exists_mem_Ico_isCompact_forall_mfderiv_ne_zero`), which gives the smooth statement: the
point `(y, s)` goes to the image of `y` after time `s (c - a')`.

## Main results

* `Flow.isCollared_levelInclusion_of_apply_eq_sub`: for a flow lowering `f` at unit speed through
  the band `a ≤ f ≤ b`, the level `f⁻¹(b)` is collared in `{f ≤ b}`.
* `TauCeti.isCollared_levelInclusion`: a regular level with a compact band below it is collared in
  its sublevel; `TauCeti.isCollared_levelInclusion_of_compactSpace` is the case of a compact
  sublevel.

## References

* J. Milnor, *Lectures on the h-cobordism theorem*, Princeton University Press, 1965,
  Theorem 3.4, for the product structure of a band without critical points.
* J. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Theorem 9.25, for collars.
-/

public section

open Set Topology
open scoped ContDiff Manifold

namespace Flow

variable {X : Type*} [TopologicalSpace X] {f : X → ℝ} {a b : ℝ} (φ : Flow ℝ X)

/-- **The upper level of a band traversed at unit speed is collared in its sublevel.** Let `φ` be
a flow along whose lines `f` never increases in positive time, which lowers `f` at unit speed
through the band `a ≤ f ≤ b`, `a < b`, and drops it strictly below `a` along the flow line of every
point of the level `f⁻¹(a)`, as in `Flow.bandHomeomorph`. Then the level `f⁻¹(b)` is collared
in the sublevel `{f ≤ b}`. -/
theorem isCollared_levelInclusion_of_apply_eq_sub (hf : Continuous f) (hab : a < b)
    (hanti : ∀ x, AntitoneOn (fun t ↦ f (φ t x)) (Ici 0))
    (hφf : ∀ x t, 0 ≤ t → a ≤ f x - t → f x ≤ b → f (φ t x) = f x - t)
    (hφa : ∀ x t, f x = a → 0 < t → f (φ t x) < a) :
    TauCeti.IsCollared (TauCeti.levelInclusion f b) := by
  -- The collar is `(y, s) ↦ φ (s (b - a)) y`, a homeomorphism of `f⁻¹(b) × [0, 1)` onto the open
  -- part `{a < f}` of `{f ≤ b}` with inverse `x ↦ (φ (f x - b) x, (b - f x) / (b - a))`.
  have hba : 0 < b - a := sub_pos.2 hab
  -- Pushed down from the level `b` for time `s (b - a)`, a point reaches the level
  -- `b - s (b - a) ∈ (a, b]`.
  have hdown (y : {x // f x = b}) (s : Ico (0 : ℝ) 1) :
      f (φ (s * (b - a)) y) = b - s * (b - a) := by
    have hs : (s : ℝ) * (b - a) ≤ b - a := mul_le_of_le_one_left hba.le s.property.2.le
    rw [hφf y _ (mul_nonneg s.property.1 hba.le) (by rw [y.property]; linarith) y.property.le,
      y.property]
  have hs (s : Ico (0 : ℝ) 1) : 0 ≤ (s : ℝ) * (b - a) ∧ (s : ℝ) * (b - a) < b - a :=
    ⟨mul_nonneg s.property.1 hba.le, mul_lt_of_lt_one_left hba s.property.2⟩
  let V : Set {x | f x ≤ b} := {x | a < f x}
  have hV : IsOpen V := isOpen_lt continuous_const (hf.comp continuous_subtypeVal)
  have hval : Continuous fun x : V ↦ (x : X) := continuous_subtypeVal.comp continuous_subtypeVal
  let e : {x // f x = b} × Ico (0 : ℝ) 1 ≃ₜ V :=
    { toFun p := ⟨⟨φ (p.2 * (b - a)) p.1, by rw [mem_ofPred_eq, hdown]; linarith [hs p.2]⟩, by
        rw [mem_ofPred_eq, hdown]; linarith [hs p.2]⟩
      -- Run backwards for time `b - f x`, the flow carries `x` up to the level `b`.
      invFun x := (⟨φ (f x - b) x, by
          rw [φ.apply_eq_sub_of_mem_Icc hf hanti hφf hφa ⟨x.property.le, x.val.property⟩
            ⟨by rw [sub_sub_cancel]; exact hab.le, by rw [sub_sub_cancel]⟩, sub_sub_cancel]⟩,
        ⟨(b - f x) / (b - a), div_nonneg (sub_nonneg.2 x.val.property) hba.le,
          (div_lt_one hba).2 (by linarith [show a < f x from x.property])⟩)
      left_inv p := by
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · dsimp only
          rw [hdown, ← Flow.map_add, show b - p.2 * (b - a) - b + p.2 * (b - a) = 0 by ring,
            Flow.map_zero_apply]
        · dsimp only
          rw [hdown]
          field_simp
          ring
      right_inv x := by
        refine Subtype.ext (Subtype.ext ?_)
        dsimp only
        rw [div_mul_cancel₀ _ hba.ne', ← Flow.map_add, sub_add_sub_cancel, sub_self,
          Flow.map_zero_apply]
      continuous_toFun := by
        refine ((φ.continuous ((continuous_subtypeVal.comp continuous_snd).mul continuous_const)
          (continuous_subtypeVal.comp continuous_fst)).subtype_mk _).subtype_mk _
      continuous_invFun := by
        refine ((φ.continuous ((hf.comp hval).sub continuous_const) hval).subtype_mk _).prodMk
          (((continuous_const.sub (hf.comp hval)).div_const _).subtype_mk _) }
  refine TauCeti.IsCollar.isCollared (c := Subtype.val ∘ e)
    ⟨hV.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding, fun y ↦ Subtype.ext ?_⟩
  simp [e]

end Flow

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [I.Boundaryless]
  [IsManifold I ∞ M] {f : M → ℝ} {a c : ℝ}

/-- **A regular level is collared in its sublevel.** If `f` is smooth, `c` is a regular value of
`f` and the band `f⁻¹[a, c]` below it, `a < c`, is compact, then the level `f⁻¹(c)` is collared
in the sublevel `{f ≤ c}`. -/
theorem isCollared_levelInclusion (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hac : a < c)
    (hcompact : IsCompact (f ⁻¹' Icc a c)) (hc : IsRegularValue I 𝓘(ℝ) f c) :
    IsCollared (levelInclusion f c) := by
  obtain ⟨a', ⟨-, ha'c⟩, hcompact', hreg⟩ :=
    exists_mem_Ico_isCompact_forall_mfderiv_ne_zero (hf.of_le (by simp)) hac hcompact hc
  obtain ⟨φ, -, hanti, hlt, hφf⟩ := exists_flow_apply_eq_sub hf hcompact' hreg
  exact φ.isCollared_levelInclusion_of_apply_eq_sub hf.continuous ha'c
    (fun x ↦ (hanti x).antitoneOn _) hφf fun x t hx ht ↦
      (hlt x t hx.ge (hx.trans_le ha'c.le) ht).trans_eq hx

/-- **A regular level is collared in its compact sublevel.** If `f` is smooth, `c` is a regular
value of `f` and the sublevel `{f ≤ c}` is compact, then the level `f⁻¹(c)` is collared in
`{f ≤ c}`. -/
theorem isCollared_levelInclusion_of_compactSpace [CompactSpace {x | f x ≤ c}]
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hc : IsRegularValue I 𝓘(ℝ) f c) :
    IsCollared (levelInclusion f c) :=
  isCollared_levelInclusion hf (sub_one_lt c)
    ((isCompact_iff_compactSpace.2 ‹CompactSpace {x | f x ≤ c}›).of_isClosed_subset
      (isClosed_Icc.preimage hf.continuous) fun _ hx ↦ hx.2) hc

end TauCeti
