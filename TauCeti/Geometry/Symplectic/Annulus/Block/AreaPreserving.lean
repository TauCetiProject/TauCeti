/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Annulus.Block.FixedPoint
public import TauCeti.Geometry.Symplectic.Annulus.TwistBand.ClosedStrip
import Mathlib.Analysis.Calculus.Deriv.Slope
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Geometry.Symplectic.Annulus.TwistBand.Face

/-!
# Two fixed points of a chain of area-preserving twist maps

Let `F_0, …, F_(n-1)` be lifts to the strip `ℝ × [0, 1]` of area-preserving twist
diffeomorphisms of the closed annulus `(ℝ / ℤ) × [0, 1]`, extended across the boundary circles to
an open collar `ℝ × J`, `J ⊇ [0, 1]`. Precisely, each `F_k = (X_k, Y_k)`

* is `C³` on `ℝ × J` and commutes there with the deck translation `(x, y) ↦ (x + 1, y)`;
* preserves the area form `dx ∧ dy` on the closed strip, `det DF_k = 1`, but need not preserve it
  on the collar;
* twists on `ℝ × J`, positively (`∂_y X_k > 0`) for the factors `k ∈ P` and negatively
  (`∂_y X_k < 0`) for the others, no two cyclically consecutive factors being positive;
* has first component strictly increasing in `x` along each line `y = t`, `t ∈ [0, 1]`;
* maps the strip injectively into itself and each of its boundary lines into itself.

Suppose the chain displaces the lower boundary line strictly to the left and the upper one
strictly to the right: the broken orbit with all momenta `0` ends to the left of its starting
position, and the one with all momenta `1` to the right. Then the chain has two periodic chains
`z_(k+1) = F_k(z_k)` whose initial points `z_0` are distinct points of the open annulus
(`TauCeti.exists_periodic_prodMap_coe_ne_and_snd_mem_Ioo_of_det_eq_one`): two fixed points of the
composite `F_(n-1) ∘ ⋯ ∘ F_0` in the interior of the annulus which are not deck translates of each
other.

This is the theorem `TauCeti.exists_periodic_prodMap_coe_ne_and_snd_mem_Ioo` for chains of twist
maps, with the generating functions supplied. For each factor, the generating function is the band
generating function `S'_k` of `TauCeti.stripBandGeneratingFunction` over the collar, in the
convention `y = -∂₁ S'_k(x, X)`, `Y = ∂₂ S'_k(x, X)`, normalized to vanish on the lower boundary
graph. The hypotheses of the count on these functions all follow from the geometric hypotheses on
the factors:

* `S'_k` generates `F_k` on the closed strip over its closed band
  (`TauCeti.isStripGenerating_stripBandGeneratingFunction`), and it is invariant under the
  simultaneous translation `(x, X) ↦ (x + 1, X + 1)`
  (`TauCeti.periodic_stripBandGeneratingFunction`);
* the closed band has an open neighbourhood on which `S'_k` is `C²` and on which the source
  momentum `-∂₁ S'_k` lies in `[0, 1]` only over the closed band
  (`TauCeti.exists_isOpen_superset_mem_of_stripGeneratingSource_snd_mem_Icc`);
* on the faces of the band, the boundary graphs `X = X_k(x, c)` for `c ∈ {0, 1}`, the second
  derivatives satisfy `B' d²S'_k(v, (0, 1)) = -d²S'_k(v, (1, 0))` with `B' = ∂ₓ X_k(x, c) > 0`
  (`TauCeti.deriv_mul_fderiv_fderiv_stripBandGeneratingFunction_apply_zero_one_of_mem_Icc`), and
  the mixed derivative `∂₁ ∂₂ S'_k = -1 / ∂_y X_k` has the sign opposite to the twist
  (`TauCeti.fderiv_fderiv_stripBandGeneratingFunction_apply_of_mem_closure`).

The example at the end of the file checks the hypotheses on the chain of the negative
twist `(x, y) ↦ (x - (6y + 1) / 8, y)` followed by the shear `(x, y) ↦ (x + y, y)`, whose composite
is the twist `(x, y) ↦ (x + (2y - 1) / 8, y)`, with the circle `y = 1 / 2` of fixed points.

## Main results

* `TauCeti.exists_periodic_prodMap_coe_ne_and_snd_mem_Ioo_of_det_eq_one`: a chain of
  area-preserving twist maps of the strip that displaces the two boundary lines strictly in
  opposite directions has two periodic chains with distinct interior annulus points.

## References

* C. Conley and E. Zehnder, *The Birkhoff–Lewis fixed point theorem and a conjecture of
  V. I. Arnold*, Invent. Math. 73 (1983), 33–49.
-/

public section

open Function Set
open scoped ContDiff

namespace TauCeti

variable {J : Set ℝ}

/-! ### The generating function of one factor -/

section Factor

variable {f : ℝ × ℝ → ℝ × ℝ} (hJ : IsOpen J) (hJc : J.OrdConnected) (h01 : Icc (0 : ℝ) 1 ⊆ J)
  (hf : ∀ q ∈ Prod.snd ⁻¹' J, ContDiffAt ℝ 3 f q) (hY₀ : ∀ x, (f (x, 0)).2 = 0)
  (hdet : ∀ q ∈ Prod.snd ⁻¹' Icc (0 : ℝ) 1, (fderiv ℝ f q).det = 1)
  (htwist : ∀ q ∈ Prod.snd ⁻¹' J, (fderiv ℝ f q (0, 1)).1 ≠ 0)

include hJ hJc h01 hf hY₀ hdet htwist

/-- The band generating function of a factor is `C²` on an open neighbourhood `U` of its closed
band `W` in which the source momentum lies in `[0, 1]` exactly over `W`. -/
private theorem exists_isOpen_contDiffOn_stripBandGeneratingFunction :
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ stripTwistCoord f '' (Prod.snd ⁻¹' Icc 0 1) ⊆ U ∧
      ContDiffOn ℝ 2 (stripBandGeneratingFunction f J (stripGeneratingFunction f)) U ∧
      ∀ z ∈ U, z ∈ stripTwistCoord f '' (Prod.snd ⁻¹' Icc 0 1) ↔
        (stripGeneratingSource (stripBandGeneratingFunction f J
          (stripGeneratingFunction f)) z).2 ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨U, hU, hWU, hUJ, hband⟩ :=
    exists_isOpen_superset_mem_of_stripGeneratingSource_snd_mem_Icc hJ hJc h01 hf hY₀ hdet htwist
  refine ⟨U, hU, hWU, fun z hz ↦ ?_, fun z hz ↦ ⟨?_, hband z hz⟩⟩
  · obtain ⟨q, hq, rfl⟩ := hUJ hz
    exact (contDiffAt_stripBandGeneratingFunction (n := 2) hJ hJc
      (h01 (left_mem_Icc.2 zero_le_one)) (fun r hr ↦ (hf r hr).of_le (by norm_num)) htwist
      hq).contDiffWithinAt
  · rintro ⟨q, hq, rfl⟩
    rw [stripGeneratingSource_snd_stripTwistCoord_of_mem_Icc hJ hJc h01 hf hY₀ hdet htwist hq]
    exact hq

/-- On the closed band, the mixed second derivative of the band generating function of a factor is
`∂₁ ∂₂ S' = -1 / ∂_y X`. -/
private theorem fderiv_fderiv_stripBandGeneratingFunction_apply_zero_one_one_zero {q : ℝ × ℝ}
    (hq : q ∈ Prod.snd ⁻¹' Icc (0 : ℝ) 1) :
    fderiv ℝ (fderiv ℝ (stripBandGeneratingFunction f J (stripGeneratingFunction f)))
      (stripTwistCoord f q) (0, 1) (1, 0) = -(fderiv ℝ f q (0, 1)).1⁻¹ := by
  have hcl : q.2 ∈ closure (interior (Icc (0 : ℝ) 1)) := by
    rwa [interior_Icc, closure_Ioo zero_ne_one]
  rw [fderiv_fderiv_stripBandGeneratingFunction_apply_of_mem_closure hJ hJc h01 ordConnected_Icc
    (left_mem_Icc.2 zero_le_one) hf hY₀ hdet htwist (h01 hq) hcl]
  simp [neg_div]

/-- On the faces of the closed band, the boundary graphs of the lines `y = 0` and `y = 1`, the
second derivatives of the band generating function of a factor preserving both lines satisfy the
face identity `B d²S'(v, (0, 1)) = -d²S'(v, (1, 0))` with a positive factor `B`, the derivative of
the boundary graph, when the first component of the factor is increasing along both lines. -/
private theorem exists_pos_mul_fderiv_fderiv_stripBandGeneratingFunction_eq
    (hY₁ : ∀ x, (f (x, 1)).2 = 1)
    (hx : ∀ t ∈ Icc (0 : ℝ) 1, StrictMono fun x ↦ (f (x, t)).1) :
    ∀ z ∈ stripTwistCoord f '' (Prod.snd ⁻¹' Icc 0 1),
      (stripGeneratingSource (stripBandGeneratingFunction f J
        (stripGeneratingFunction f)) z).2 ∈ ({0, 1} : Set ℝ) →
      ∃ B, 0 < B ∧ ∀ v, B * fderiv ℝ (fderiv ℝ (stripBandGeneratingFunction f J
          (stripGeneratingFunction f))) z v (0, 1) =
        -fderiv ℝ (fderiv ℝ (stripBandGeneratingFunction f J (stripGeneratingFunction f))) z v
          (1, 0) := by
  rintro _ ⟨⟨x, c⟩, hc, rfl⟩ hσ
  rw [stripGeneratingSource_snd_stripTwistCoord_of_mem_Icc hJ hJc h01 hf hY₀ hdet htwist hc] at hσ
  have hface : ∀ s, (f (s, c)).2 = c := by
    rcases hσ with rfl | rfl
    exacts [hY₀, hY₁]
  have hd := (hf _ (h01 hc)).differentiableAt three_ne_zero
  have hB := hasDerivAt_fst_slice_left hd
  -- `B = X_x ≥ 0` since `X` increases along the line, and `B ≠ 0` since `X_x Y_y = 1` there.
  have hXY := fderiv_apply_one_zero_fst_mul_fderiv_apply_zero_one_snd_eq_one hd hface (hdet _ hc)
  have hB0 : 0 ≤ deriv (fun s ↦ (f (s, c)).1) x := by
    rw [hB.deriv]
    exact hB.nonneg_of_monotone (hx c hc).monotone
  refine ⟨_, lt_of_le_of_ne hB0 fun h ↦ ?_,
    deriv_mul_fderiv_fderiv_stripBandGeneratingFunction_apply_zero_one_of_mem_Icc hJ hJc h01 hf
      hY₀ hdet htwist hc hface x⟩
  rw [hB.deriv] at h
  rw [← h, zero_mul] at hXY
  exact zero_ne_one hXY

end Factor

/-! ### The chain -/

variable {n : ℕ} [NeZero n] {F : ℕ → ℝ × ℝ → ℝ × ℝ} {P : Set ℕ}

/-- **Two fixed points of a chain of area-preserving twist maps.** On a strip `ℝ × J` over an open
interval `J ⊇ [0, 1]`, let `F_0, …, F_(n-1)` be `C³` maps commuting with the deck translation
`(x, y) ↦ (x + 1, y)` and preserving the area form `dx ∧ dy` on the closed strip `ℝ × [0, 1]`.
Suppose they twist on `ℝ × J`, positively (`∂_y X_k > 0`) for `k ∈ P` and negatively for
`k ∉ P`, no two cyclically consecutive factors being positive; that their first components are
strictly increasing in the position along the lines of the closed strip; and that they map the
closed strip injectively into itself and each of its boundary lines into itself. If the chain
displaces the lower boundary line strictly to the left and the upper one strictly to the right,
then it has two periodic chains `z_(k+1) = F_k(z_k)`, with momenta in `[0, 1]` and with the
momentum of `z_0` in `(0, 1)`, whose initial points `z_0` are distinct points of the annulus
`(ℝ / ℤ) × [0, 1]`.

This is `TauCeti.exists_periodic_prodMap_coe_ne_and_snd_mem_Ioo` for the band generating functions
of the factors (`TauCeti.stripBandGeneratingFunction`), whose hypotheses on the generating
functions follow from the hypotheses on the factors. -/
theorem exists_periodic_prodMap_coe_ne_and_snd_mem_Ioo_of_det_eq_one (hJ : IsOpen J)
    (hJc : J.OrdConnected) (h01 : Icc (0 : ℝ) 1 ⊆ J)
    (hF : ∀ k < n, ∀ q ∈ Prod.snd ⁻¹' J, ContDiffAt ℝ 3 (F k) q)
    (hdeck : ∀ k < n, ∀ q ∈ Prod.snd ⁻¹' J, F k (q + (1, 0)) = F k q + (1, 0))
    (hdet : ∀ k < n, ∀ q ∈ Prod.snd ⁻¹' Icc (0 : ℝ) 1, (fderiv ℝ (F k) q).det = 1)
    (hpos : ∀ k < n, k ∈ P → ∀ q ∈ Prod.snd ⁻¹' J, 0 < (fderiv ℝ (F k) q (0, 1)).1)
    (hneg : ∀ k < n, k ∉ P → ∀ q ∈ Prod.snd ⁻¹' J, (fderiv ℝ (F k) q (0, 1)).1 < 0)
    (hPP : ∀ k : ZMod n, k.val ∈ P → (k + 1).val ∉ P)
    (hx : ∀ k < n, ∀ t ∈ Icc (0 : ℝ) 1, StrictMono fun x ↦ (F k (x, t)).1)
    (hmaps : ∀ k < n, ∀ p : ℝ × ℝ, p.2 ∈ Icc (0 : ℝ) 1 → (F k p).2 ∈ Icc (0 : ℝ) 1)
    (hinjF : ∀ k < n, InjOn (F k) (Prod.snd ⁻¹' Icc 0 1))
    (hline₀ : ∀ k < n, ∀ x, (F k (x, 0)).2 = 0) (hline₁ : ∀ k < n, ∀ x, (F k (x, 1)).2 = 1)
    (h₀ : ∀ x, stripClosingDefect F n x 0 < 0) (h₁ : ∀ x, 0 < stripClosingDefect F n x 1) :
    ∃ z z' : ZMod n → ℝ × ℝ,
      (∀ k, (z k).2 ∈ Icc (0 : ℝ) 1 ∧ F k.val (z k) = z (k + 1)) ∧
      (∀ k, (z' k).2 ∈ Icc (0 : ℝ) 1 ∧ F k.val (z' k) = z' (k + 1)) ∧
      (z 0).2 ∈ Ioo (0 : ℝ) 1 ∧ (z' 0).2 ∈ Ioo (0 : ℝ) 1 ∧
      Prod.map ((↑) : ℝ → AddCircle (1 : ℝ)) id (z 0) ≠ Prod.map (↑) id (z' 0) := by
  have h0J : (0 : ℝ) ∈ J := h01 (left_mem_Icc.2 zero_le_one)
  have htwist (k : ℕ) (hk : k < n) (q : ℝ × ℝ) (hq : q ∈ Prod.snd ⁻¹' J) :
      (fderiv ℝ (F k) q (0, 1)).1 ≠ 0 := by
    by_cases hkP : k ∈ P
    exacts [(hpos k hk hkP q hq).ne', (hneg k hk hkP q hq).ne]
  -- the open neighbourhoods of the closed bands
  choose U hU hWU hSU hband using fun k : ZMod n ↦
    exists_isOpen_contDiffOn_stripBandGeneratingFunction hJ hJc h01 (hF k.val k.val_lt)
      (hline₀ k.val k.val_lt) (hdet k.val k.val_lt) (htwist k.val k.val_lt)
  refine exists_periodic_prodMap_coe_ne_and_snd_mem_Ioo (P := P)
    (S := fun k ↦ stripBandGeneratingFunction (F k.val) J (stripGeneratingFunction (F k.val)))
    (fun k hk q hq ↦ (hF k hk q (h01 hq.2)).continuousAt.fst.continuousWithinAt)
    (fun k hk x t ht ↦ by simpa using congrArg Prod.fst (hdeck k hk (x, t) (h01 ht))) hx
    (fun k hk hkP ↦ strictMonoOn_fst_slice_of_pos ordConnected_Icc
      fun q hq ↦ hpos k hk hkP q (h01 hq))
    (fun k hk hkP ↦ strictAntiOn_fst_slice_of_neg ordConnected_Icc
      fun q hq ↦ hneg k hk hkP q (h01 hq))
    h₀ h₁ hmaps hinjF hline₀ hline₁ (fun k ↦ ?_) (fun k ↦ ?_) hU hWU hSU hband
    (fun k ↦ exists_pos_mul_fderiv_fderiv_stripBandGeneratingFunction_eq hJ hJc h01
      (hF k.val k.val_lt) (hline₀ k.val k.val_lt) (hdet k.val k.val_lt) (htwist k.val k.val_lt)
      (hline₁ k.val k.val_lt) (hx k.val k.val_lt)) (fun k hkP ↦ ?_) (fun k hkP ↦ ?_) hPP
  · -- periodicity of the band generating functions
    have hdk := hdeck k.val k.val_lt
    exact periodic_stripBandGeneratingFunction (injOn_stripTwistCoord hJc (htwist k.val k.val_lt))
      (fun q hq ↦ by rw [hdk q hq]; rfl)
      fun q hq ↦ stripGeneratingFunction_add_fst_of_mem hJ hJc h0J hdk hq
  · exact isStripGenerating_stripBandGeneratingFunction hJ hJc h01 ordConnected_Icc
      (left_mem_Icc.2 zero_le_one) (fun q hq ↦ (hF k.val k.val_lt q (h01 hq)).of_le (by norm_num))
      (hline₀ k.val k.val_lt) (hdet k.val k.val_lt) (htwist k.val k.val_lt)
  · rintro _ ⟨q, hq, rfl⟩ -
    rw [fderiv_fderiv_stripBandGeneratingFunction_apply_zero_one_one_zero hJ hJc h01
      (hF k.val k.val_lt) (hline₀ k.val k.val_lt) (hdet k.val k.val_lt) (htwist k.val k.val_lt) hq]
    exact neg_neg_of_pos (inv_pos.2 (hpos k.val k.val_lt hkP q (h01 hq)))
  · rintro _ ⟨q, hq, rfl⟩ -
    rw [fderiv_fderiv_stripBandGeneratingFunction_apply_zero_one_one_zero hJ hJc h01
      (hF k.val k.val_lt) (hline₀ k.val k.val_lt) (hdet k.val k.val_lt) (htwist k.val k.val_lt) hq]
    exact neg_pos.2 (inv_lt_zero.2 (hneg k.val k.val_lt hkP q (h01 hq)))

/-! ### An example

The negative twist `N(x, y) = (x - (6y + 1) / 8, y)` followed by the shear `R(x, y) = (x + y, y)`
is a chain of two area-preserving twist maps, the first negative and the second positive, whose
composite is the twist `(x, y) ↦ (x + (2y - 1) / 8, y)`. The chain moves the lower boundary line by
`-1 / 8` and the upper one by `1 / 8`, so it has two periodic chains with distinct interior annulus
points. Every point of the circle `y = 1 / 2` is in fact a fixed point of the composite. -/

section Example

/-- The chain `N(x, y) = (x - (6y + 1) / 8, y)`, `R(x, y) = (x + y, y)`, written as the affine
shears `(x, y) ↦ (x + a_k + c_k y, y)`, has two periodic chains with distinct interior annulus
points. -/
example : ∃ z z' : ZMod 2 → ℝ × ℝ,
    (∀ k, (z k).2 ∈ Icc (0 : ℝ) 1 ∧ (z k).1 + (if k.val = 0 then -(1 / 8) else 0) +
      (if k.val = 0 then -(3 / 4) else 1) * (z k).2 = (z (k + 1)).1 ∧ (z k).2 = (z (k + 1)).2) ∧
    (∀ k, (z' k).2 ∈ Icc (0 : ℝ) 1 ∧ (z' k).1 + (if k.val = 0 then -(1 / 8) else 0) +
      (if k.val = 0 then -(3 / 4) else 1) * (z' k).2 = (z' (k + 1)).1 ∧
        (z' k).2 = (z' (k + 1)).2) ∧
    (z 0).2 ∈ Ioo (0 : ℝ) 1 ∧ (z' 0).2 ∈ Ioo (0 : ℝ) 1 ∧
    Prod.map ((↑) : ℝ → AddCircle (1 : ℝ)) id (z 0) ≠ Prod.map (↑) id (z' 0) := by
  set a : ℕ → ℝ := fun k ↦ if k = 0 then -(1 / 8) else 0
  set c : ℕ → ℝ := fun k ↦ if k = 0 then -(3 / 4) else 1
  obtain ⟨z, z', hz, hz', h⟩ := exists_periodic_prodMap_coe_ne_and_snd_mem_Ioo_of_det_eq_one
    (F := fun k q ↦ (q.1 + a k + c k * q.2, q.2)) (J := univ) (P := {1}) (n := 2) isOpen_univ
    ordConnected_univ (subset_univ _) (fun k _ q _ ↦ by fun_prop)
    (fun k _ q _ ↦ by ext <;> simp; ring) (fun k _ q _ ↦ det_fderiv_affineShear _ _ q)
    (fun k _ hkP q _ ↦ by
      rw [(hasFDerivAt_affineShear _ _ q).fderiv]
      simp_all [c])
    (fun k hk hkP q _ ↦ by
      rw [(hasFDerivAt_affineShear _ _ q).fderiv]
      interval_cases k <;> simp_all [c])
    (fun k ↦ by fin_cases k <;> decide)
    (fun k _ t _ x y hxy ↦ by simpa using hxy) (fun k _ p hp ↦ hp)
    (fun k _ p _ p' _ h ↦ by
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
      rw [h₂] at h₁
      exact Prod.ext (by linarith) h₂)
    (fun k _ x ↦ rfl) (fun k _ x ↦ rfl)
    (fun x ↦ by norm_num [stripClosingDefect_def, stripBrokenOrbitEnd_succ, Fin.init_def, a, c])
    (fun x ↦ by
      norm_num [stripClosingDefect_def, stripBrokenOrbitEnd_succ, Fin.init_def, a, c]
      linarith)
  exact ⟨z, z', fun k ↦ ⟨(hz k).1, by simpa [a, c, Prod.ext_iff] using (hz k).2⟩,
    fun k ↦ ⟨(hz' k).1, by simpa [a, c, Prod.ext_iff] using (hz' k).2⟩, h⟩

end Example

end TauCeti
