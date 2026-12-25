Claude's ready fix text for #69568 (uncompiled; verify against the files, then compile on GitHub):

1. LpSeminorm/Const.lean, namespace MeasureTheory (variables there: X, μ, p; so p for q, and add 𝕜 with RCLike). Plain imports to add: TauCeti.Analysis.RCLike.Basic, TauCeti.Analysis.SpecialFunctions.Pow.NNReal. One sentence for it in the module docstring.

/-- The constant function `(μ univ)⁻¹` (`0` if `μ univ` is `0` or `∞`) has `Lᵖ(μ)` seminorm at most `(μ univ) ^ (1 / p.toReal - 1)`, for every measure `μ` and every exponent `p`. -/
theorem eLpNorm_const_inv_measure_univ_le {𝕜 : Type*} [RCLike 𝕜] :
    eLpNorm (fun _ : X ↦ (RCLike.ofReal (μ Set.univ).toReal⁻¹ : 𝕜)) p μ ≤
      μ Set.univ ^ (1 / p.toReal - 1) := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp [aestronglyMeasurable_const]
  rcases eq_or_ne μ 0 with rfl | hμ
  · simp
  rw [eLpNorm_const _ hp hμ, RCLike.eNorm_ofReal_inv_toReal (Measure.measure_univ_ne_zero.2 hμ),
    ← ENNReal.rpow_neg_one]
  exact (ENNReal.le_rpow_add _ _ _).trans_eq (by rw [neg_add_eq_sub])

2. HardySpace/Atom.lean: delete the theorem, its `omit` and its bullet; `import TauCeti.MeasureTheory.Function.LpSeminorm.Const`; the file opens MeasureTheory, so the use in eLpNorm_one_le_one stays. Pow.NNReal import stays (mono_exponent uses le_rpow_add).

3. CalderonZygmund/HardySpace.lean: `import TauCeti.Data.ENNReal.Inv`, `import …LpSeminorm.Const`; replace hp' (both lines) by
    have hp' : p.toReal⁻¹ - 1 < 0 := sub_neg.2 (ENNReal.toReal_inv_lt_one hp)

4. CalderonZygmund/WeakType.lean:62 bullet: "…bounds `∫_t ‖h‖` by `B ‖b‖₁` if `b` is integrable with integral zero and vanishes off a set `s`, `h` is given by the kernel on `t`, and `2 dist y y₀ < dist x y₀` for `y ∈ s` and `x ∈ t`."

5. PR text: the lemma's new file and full name.

Do not commit this note.
