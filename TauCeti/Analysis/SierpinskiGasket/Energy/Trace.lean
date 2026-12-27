/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SierpinskiGasket.Energy.Limit
public import TauCeti.Analysis.SierpinskiGasket.Renormalisation

/-!
# Self-similarity and traces of the Sierpiński gasket energy

The increasing level energies converge to the energy in `[0, ∞]`. The decomposition into
cells survives this limit, even when the energy is infinite (`energyLimit_eq_sum`).

Conversely, one can recover each level energy from the limit by prescribing values on
that level and minimising over all extensions (`isLeast_energyLimit`). The minimum is
attained exactly by following the `(2/5, 2/5, 1/5)` rule at every subsequent step.
This determines the extension on the union of the vertex sets. In particular a minimiser
for a finite network can be used in the variational definition of resistance on the gasket.

## References

* J. Kigami, *Harmonic calculus on p.c.f. self-similar sets*, Trans. Amer. Math. Soc. 335
  (1993), 721–755, Corollary 6.14 and Proposition 7.2.
* R. S. Strichartz, *Analysis on fractals*, Notices Amer. Math. Soc. 46 (1999), 1199–1208,
  equations (5) and (6).
-/

public section

noncomputable section

open Filter Set
open scoped ENNReal Topology

namespace TauCeti.SierpinskiGasket

/-- The level energies converge to the energy, including when they are unbounded. -/
theorem tendsto_energy (f : Plane → ℝ) :
    Tendsto (fun m ↦ ENNReal.ofReal (energy m f)) atTop (𝓝 (energyLimit f)) := by
  rw [energyLimit_def]
  exact tendsto_atTop_iSup (ENNReal.ofReal_mono.comp (monotone_energy f))

/-- The energy is the sum of the energies on the cells of level `m`, scaled by `(5/3)^m`. -/
theorem energyLimit_eq_sum_comp_wordMap (m : ℕ) (f : Plane → ℝ) :
    energyLimit f = (5 / 3 : ℝ≥0∞) ^ m *
      ∑ w : Fin m → Fin 3, energyLimit (f ∘ sierpinskiIFS.wordMap (List.ofFn w)) := by
  have hmono (g : Plane → ℝ) : Monotone fun n ↦ ENNReal.ofReal (energy n g) :=
    ENNReal.ofReal_mono.comp (monotone_energy g)
  simp only [energyLimit_def]
  rw [← (hmono f).iSup_nat_add m, ENNReal.finsetSum_iSup_of_monotone (fun _ ↦ hmono _),
    ENNReal.mul_iSup]
  refine iSup_congr fun n ↦ ?_
  rw [add_comm n m, energy_add_eq_sum_comp_wordMap, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ energy_nonneg _ _),
    ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_div_of_pos (by norm_num)]
  simp

/-- **Self-similarity of the energy.** The three cell restrictions contribute with the
same renormalisation factor `5/3`. -/
theorem energyLimit_eq_sum (f : Plane → ℝ) :
    energyLimit f = 5 / 3 * ∑ i, energyLimit (f ∘ cellMap i) := by
  rw [energyLimit_eq_sum_comp_wordMap 1, pow_one]
  congr 1
  exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 3)) _ _ fun w ↦ by
    simp [List.ofFn_succ, Equiv.funUnique]

/-- The energy equals the level-`m` energy exactly when `f` follows the `(2/5, 2/5, 1/5)` rule
at every subsequent step, meaning that for every `n ≥ m`, `f` agrees with `ruleExtension n f` on
`V_(n+1)`. In particular every such function has finite energy. -/
theorem energyLimit_eq_ofReal_energy_iff {m : ℕ} {f : Plane → ℝ} :
    energyLimit f = ENNReal.ofReal (energy m f) ↔
      ∀ n ≥ m, EqOn f (ruleExtension n f) (vertices (n + 1)) := by
  simp_rw [← energy_succ_eq_iff_eqOn_ruleExtension]
  constructor
  · intro h n hn
    have hle := ofReal_energy_le_energyLimit (n + 1) f
    rw [h, ENNReal.ofReal_le_ofReal_iff (energy_nonneg _ _)] at hle
    exact (hle.trans (monotone_energy f hn)).antisymm (energy_le_energy_succ n f)
  · intro h
    refine le_antisymm (energyLimit_le_iff.mpr fun n ↦ ENNReal.ofReal_le_ofReal ?_)
      (ofReal_energy_le_energyLimit m f)
    rcases le_total n m with hn | hn
    · exact monotone_energy f hn
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih => exact (h n hn).le.trans ih

/-- Two extensions of the same data on `V_m` attaining the level-`m` energy agree on
all vertices. -/
theorem eqOn_vertexSet_of_energyLimit_eq {m : ℕ} {f g : Plane → ℝ}
    (h : EqOn f g (vertices m)) (hf : energyLimit f = ENNReal.ofReal (energy m f))
    (hg : energyLimit g = ENNReal.ofReal (energy m g)) : EqOn f g vertexSet := by
  have heq (n : ℕ) (hn : m ≤ n) : EqOn f g (vertices n) := by
    induction n, hn using Nat.le_induction with
    | base => exact h
    | succ n hn ih =>
      exact ((energyLimit_eq_ofReal_energy_iff.mp hf n hn).trans
        (ruleExtension_congr ih)).trans (energyLimit_eq_ofReal_energy_iff.mp hg n hn).symm
  intro x hx
  obtain ⟨n, hn⟩ := mem_vertexSet.mp hx
  exact heq (max m n) (le_max_left _ _) (monotone_vertices (le_max_right _ _) hn)

/-- **Trace of the energy on a finite level.** The least energy of any extension of
the data of `f` on `V_m` is precisely the level-`m` energy of `f`. -/
theorem isLeast_energyLimit (m : ℕ) (f : Plane → ℝ) :
    IsLeast (energyLimit '' {g | EqOn g f (vertices m)}) (ENNReal.ofReal (energy m f)) := by
  refine ⟨?_, ?_⟩
  · -- At each vertex the successive extensions are eventually constant.
    let u : ℕ → Plane → ℝ := Nat.rec f fun k g ↦ ruleExtension (m + k) g
    let g (x : Plane) := limUnder atTop fun k ↦ u k x
    have hstable (k : ℕ) : EqOn g (u k) (vertices (m + k)) := by
      intro x hx
      refine (tendsto_nhds_of_eventually_eq ?_).limUnder_eq
      filter_upwards [eventually_ge_atTop k] with l hl
      induction l, hl using Nat.le_induction with
      | base => rfl
      | succ l hl ih =>
        exact (eqOn_ruleExtension (m + l) (u l)
          (monotone_vertices (Nat.add_le_add_left hl m) hx)).trans ih
    have hgf : EqOn g f (vertices m) := hstable 0
    refine ⟨g, hgf, ?_⟩
    rw [← energy_congr hgf, energyLimit_eq_ofReal_energy_iff]
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    exact (hstable (k + 1)).trans (ruleExtension_congr (hstable k)).symm
  · rintro _ ⟨g, hg, rfl⟩
    rw [← energy_congr hg]
    exact ofReal_energy_le_energyLimit m g

end TauCeti.SierpinskiGasket
