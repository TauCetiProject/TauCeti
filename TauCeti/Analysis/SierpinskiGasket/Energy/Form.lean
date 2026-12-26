/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SierpinskiGasket.Energy.Limit
public import TauCeti.Analysis.SierpinskiGasket.LevelForm
public import TauCeti.Analysis.SierpinskiGasket.OscillationDecay
import TauCeti.Analysis.SierpinskiGasket.Renormalisation

/-!
# The energy form of the Sierpiński gasket

The functions of finite energy form a vector space, the domain of the energy
(`energyDomain`), because the energy satisfies the parallelogram law
(`energyLimit_add_add_energyLimit_sub`). On this domain the level forms `E_m(u, v)` converge, by
polarisation from the convergence of the level energies, and their limit is a symmetric positive
semidefinite bilinear form `E(u, v)` (`energyFormLimit`) with `E(f, f) = E(f)`. It is the form
that appears in the Gauss–Green formula: for a function `v` with a Laplacian and `u` of finite
energy, the limit of the level forms computed there is `E(u, v)`.

The form is self-similar, `E(u, v) = (5/3) ∑ᵢ E(u ∘ Fᵢ, v ∘ Fᵢ)` (`energyFormLimit_eq_sum`), and
its restriction to a level is exact on the functions `v` whose energy is already attained at that
level: if `E(v) = E_m(v)`, then `E(u, v) = E_m(u, v)` for every `u` of finite energy
(`energyFormLimit_eq_energyForm`). Hence such a `v` is orthogonal to the functions vanishing on
`V_m`, and the energy of a function `u` equal to `v` on `V_m` splits as `E(u) = E(v) + E(u - v)`
(`energyLimit_eq_add_energyLimit_sub`). For a function following the `(2/5, 2/5, 1/5)` rule at
every level this holds with `m = 0`, and `E(u, v)` is a combination of the corner values of `u`,
whose coefficients `2 v(pᵢ) - v(pᵢ₊₁) - v(pᵢ₊₂)` depend only on the corner values of `v`
(`FollowsRule.energyFormLimit_eq`). This is the Gauss–Green formula for the functions built by
harmonic extension of their corner values; their Laplacian vanishes, so it has no integral term.

## Main definitions

* `TauCeti.SierpinskiGasket.energyDomain`: the space of functions of finite energy.
* `TauCeti.SierpinskiGasket.energyFormLimit`: the energy form `E(u, v) = lim E_m(u, v)` on it.

## Main results

* `TauCeti.SierpinskiGasket.tendsto_energyForm`: the level forms of two functions of finite energy
  converge to their energy form.
* `TauCeti.SierpinskiGasket.isPosSemidef_energyFormLimit`: the energy form is symmetric and
  positive semidefinite.
* `TauCeti.SierpinskiGasket.energyFormLimit_eq_sum`: the self-similarity of the energy form.
* `TauCeti.SierpinskiGasket.energyFormLimit_eq_energyForm`: `E(u, v) = E_m(u, v)` when
  `E(v) = E_m(v)`.

## References

* J. Kigami, *Harmonic calculus on p.c.f. self-similar sets*, Trans. Amer. Math. Soc. 335
  (1993), 721–755, Definition 6.6 and §7, in particular Propositions 7.2 and 7.3.
* R. S. Strichartz, *Analysis on fractals*, Notices Amer. Math. Soc. 46 (1999), 1199–1208,
  eqs. (5)–(6) and Theorem 1.
-/

public section

noncomputable section

open Filter Finset
open scoped ENNReal Topology

namespace TauCeti.SierpinskiGasket

/-! ### The functions of finite energy -/

/-- The level energies converge to the energy in `[0, ∞]`. -/
private theorem tendsto_ofReal_energy (f : Plane → ℝ) :
    Tendsto (fun m ↦ ENNReal.ofReal (energy m f)) atTop (𝓝 (energyLimit f)) := by
  rw [energyLimit_def]
  exact tendsto_atTop_iSup fun _ _ h ↦ ENNReal.ofReal_le_ofReal (monotone_energy f h)

/-- The level energies of a function of finite energy converge to its energy in `ℝ`. -/
private theorem tendsto_energy_toReal {f : Plane → ℝ} (hf : energyLimit f ≠ ⊤) :
    Tendsto (fun m ↦ energy m f) atTop (𝓝 (energyLimit f).toReal) :=
  ((ENNReal.tendsto_toReal hf).comp (tendsto_ofReal_energy f)).congr fun m ↦
    ENNReal.toReal_ofReal (energy_nonneg m f)

/-- **The parallelogram law for the energy.** It holds in `[0, ∞]`, so it needs no finiteness
assumption. -/
theorem energyLimit_add_add_energyLimit_sub (f g : Plane → ℝ) :
    energyLimit (f + g) + energyLimit (f - g) = 2 * (energyLimit f + energyLimit g) := by
  refine tendsto_nhds_unique ((tendsto_ofReal_energy _).add (tendsto_ofReal_energy _)) ?_
  refine (ENNReal.Tendsto.const_mul ((tendsto_ofReal_energy f).add (tendsto_ofReal_energy g))
    (Or.inr ENNReal.ofNat_ne_top)).congr fun m ↦ ?_
  rw [← ENNReal.ofReal_add (energy_nonneg _ _) (energy_nonneg _ _),
    ← ENNReal.ofReal_add (energy_nonneg _ _) (energy_nonneg _ _), ← ENNReal.ofReal_ofNat,
    ← ENNReal.ofReal_mul zero_le_two]
  congr 1
  simp only [← energyForm_self, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
  ring

/-- The domain of the energy of the Sierpiński gasket: the vector space of the functions on the
plane whose energy is finite. -/
def energyDomain : Submodule ℝ (Plane → ℝ) where
  carrier := {f | energyLimit f ≠ ⊤}
  zero_mem' := by simp
  add_mem' {f g} hf hg := by
    refine ne_top_of_le_ne_top ?_ (le_self_add (b := energyLimit (f - g)))
    rw [energyLimit_add_add_energyLimit_sub]
    exact ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.add_ne_top.2 ⟨hf, hg⟩)
  smul_mem' c f hf := by
    rw [Set.mem_ofPred_eq, energyLimit_smul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf

/-- A function belongs to the domain of the energy exactly when its energy is finite. -/
@[simp]
theorem mem_energyDomain {f : Plane → ℝ} : f ∈ energyDomain ↔ energyLimit f ≠ ⊤ := Iff.rfl

/-- The restriction `f ∘ Fᵢ` of a function of finite energy to a cell of level `1` has finite
energy. -/
theorem comp_cellMap_mem_energyDomain {f : Plane → ℝ} (hf : f ∈ energyDomain) (i : Fin 3) :
    f ∘ cellMap i ∈ energyDomain := by
  refine ne_top_of_le_ne_top hf (energyLimit_le_iff.2 fun m ↦ ?_)
  refine (ENNReal.ofReal_le_ofReal ?_).trans (ofReal_energy_le_energyLimit (m + 1) f)
  have h := single_le_sum (f := fun j ↦ energy m (f ∘ cellMap j))
    (fun j _ ↦ energy_nonneg m _) (mem_univ i)
  rw [energy_succ]
  linarith [energy_nonneg m (f ∘ cellMap i)]

/-! ### The energy form -/

/-- The level forms of two functions of finite energy converge, by polarisation. -/
private theorem exists_tendsto_energyForm (u v : energyDomain) :
    ∃ l, Tendsto (fun m ↦ energyForm m u v) atTop (𝓝 l) :=
  ⟨_, (((tendsto_energy_toReal (u + v).property).sub
    (tendsto_energy_toReal (u - v).property)).div_const 4).congr fun m ↦ by
      simp only [← energyForm_self, Submodule.coe_add, Submodule.coe_sub, map_add, map_sub,
        LinearMap.add_apply, LinearMap.sub_apply, energyForm_comm m v u]
      ring⟩

/-- The energy form `E(u, v) = lim E_m(u, v)` of the Sierpiński gasket, a bilinear form on the
functions of finite energy. -/
def energyFormLimit : LinearMap.BilinForm ℝ energyDomain :=
  have h (u v : energyDomain) := tendsto_nhds_limUnder (exists_tendsto_energyForm u v)
  LinearMap.mk₂ ℝ (fun u v ↦ limUnder atTop fun m ↦ energyForm m u v)
    (fun u u' v ↦ (((h u v).add (h u' v)).congr fun m ↦ by simp).limUnder_eq)
    (fun c u v ↦ (((h u v).const_smul c).congr fun m ↦ by simp).limUnder_eq)
    (fun u v v' ↦ (((h u v).add (h u v')).congr fun m ↦ by simp).limUnder_eq)
    (fun c u v ↦ (((h u v).const_smul c).congr fun m ↦ by simp).limUnder_eq)

/-- **The level forms converge to the energy form** on the functions of finite energy. -/
theorem tendsto_energyForm (u v : energyDomain) :
    Tendsto (fun m ↦ energyForm m u v) atTop (𝓝 (energyFormLimit u v)) :=
  tendsto_nhds_limUnder (exists_tendsto_energyForm u v)

/-- The energy form on the diagonal is the energy. -/
@[simp]
theorem energyFormLimit_self (f : energyDomain) :
    energyFormLimit f f = (energyLimit f).toReal :=
  tendsto_nhds_unique (tendsto_energyForm f f) <| by
    simpa only [energyForm_self] using tendsto_energy_toReal f.property

/-- The energy form is symmetric. -/
theorem energyFormLimit_comm (u v : energyDomain) : energyFormLimit u v = energyFormLimit v u :=
  tendsto_nhds_unique (tendsto_energyForm u v) <|
    (tendsto_energyForm v u).congr fun m ↦ energyForm_comm m v u

/-- **The energy form is symmetric and positive semidefinite.** -/
theorem isPosSemidef_energyFormLimit : energyFormLimit.IsPosSemidef where
  eq := energyFormLimit_comm
  nonneg f := by
    rw [energyFormLimit_self]
    exact ENNReal.toReal_nonneg

/-- The energy form depends only on the values on the vertex set `V_*`. -/
theorem energyFormLimit_congr {u u' v v' : energyDomain}
    (hu : Set.EqOn (u : Plane → ℝ) u' vertexSet) (hv : Set.EqOn (v : Plane → ℝ) v' vertexSet) :
    energyFormLimit u v = energyFormLimit u' v' :=
  tendsto_nhds_unique (tendsto_energyForm u v) <| (tendsto_energyForm u' v').congr fun m ↦
    (energyForm_congr (hu.mono (vertices_subset_vertexSet m))
      (hv.mono (vertices_subset_vertexSet m))).symm

/-- The energy form vanishes when its second argument is constant. -/
@[simp]
theorem energyFormLimit_const_right (u : energyDomain) (c : ℝ)
    (hc : (fun _ ↦ c) ∈ energyDomain) : energyFormLimit u ⟨fun _ ↦ c, hc⟩ = 0 :=
  tendsto_nhds_unique (tendsto_energyForm u _) <| by
    simp only [energyForm_const_right, tendsto_const_nhds]

/-- The energy form vanishes when its first argument is constant. -/
@[simp]
theorem energyFormLimit_const_left (c : ℝ) (hc : (fun _ ↦ c) ∈ energyDomain)
    (v : energyDomain) : energyFormLimit ⟨fun _ ↦ c, hc⟩ v = 0 := by
  rw [energyFormLimit_comm, energyFormLimit_const_right]

/-- **Self-similarity of the energy form.** The energy form of `u` and `v` is `5/3` times the sum
of the energy forms of their restrictions to the three cells of level `1`. -/
theorem energyFormLimit_eq_sum (u v : energyDomain) :
    energyFormLimit u v = 5 / 3 * ∑ i,
      energyFormLimit ⟨u ∘ cellMap i, comp_cellMap_mem_energyDomain u.property i⟩
        ⟨v ∘ cellMap i, comp_cellMap_mem_energyDomain v.property i⟩ :=
  tendsto_nhds_unique ((tendsto_energyForm u v).comp (tendsto_add_atTop_nat 1)) <|
    ((tendsto_finsetSum univ fun i _ ↦ tendsto_energyForm
      ⟨u ∘ cellMap i, comp_cellMap_mem_energyDomain u.property i⟩
      ⟨v ∘ cellMap i, comp_cellMap_mem_energyDomain v.property i⟩).const_mul (5 / 3)).congr fun m ↦
        (energyForm_succ m u v).symm

/-! ### Functions whose energy is attained at a finite level -/

/-- If the energy of `v` is attained at level `m`, then the level forms against `v` are constant
from level `m` on. -/
private theorem energyForm_eq_of_le {m n : ℕ} (hmn : m ≤ n) {v : Plane → ℝ}
    (hv : energyLimit v = ENNReal.ofReal (energy m v)) (u : Plane → ℝ) :
    energyForm n u v = energyForm m u v := by
  have he (k : ℕ) (hk : m ≤ k) : energy k v = energy m v :=
    ((ENNReal.ofReal_le_ofReal_iff (energy_nonneg m v)).1
      (hv ▸ ofReal_energy_le_energyLimit k v)).antisymm (monotone_energy v hk)
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [← ih]
    exact energyForm_succ_of_rule ((energy_succ_eq_iff n v).1
      ((he _ (hn.trans n.le_succ)).trans (he n hn).symm)) u

/-- **The energy form at a finite level.** If the energy of `v` is attained at level `m`, that is
`E(v) = E_m(v)`, then `E(u, v) = E_m(u, v)` for every `u` of finite energy. In particular `v` is
orthogonal to the functions of finite energy that vanish on `V_m`. -/
theorem energyFormLimit_eq_energyForm {m : ℕ} {v : energyDomain}
    (hv : energyLimit v = ENNReal.ofReal (energy m v)) (u : energyDomain) :
    energyFormLimit u v = energyForm m u v :=
  tendsto_nhds_unique (tendsto_energyForm u v) <| tendsto_const_nhds.congr' <|
    (eventually_ge_atTop m).mono fun _ hn ↦ (energyForm_eq_of_le hn hv u).symm

/-- **The energy splits at a finite level.** If the energy of `v` is attained at level `m` and `u`
agrees with `v` on `V_m`, then `E(u) = E(v) + E(u - v)`. In particular `v` has the least energy
among the functions with its values on `V_m`. The energy of `u` may be infinite. -/
theorem energyLimit_eq_add_energyLimit_sub {m : ℕ} {u v : Plane → ℝ}
    (hv : energyLimit v = ENNReal.ofReal (energy m v)) (huv : Set.EqOn u v (vertices m)) :
    energyLimit u = energyLimit v + energyLimit (u - v) := by
  refine tendsto_nhds_unique (tendsto_ofReal_energy u) <|
    ((tendsto_ofReal_energy v).add (tendsto_ofReal_energy (u - v))).congr' <|
      (eventually_ge_atTop m).mono fun n hn ↦ ?_
  have h : energyForm n (u - v) v = 0 := by
    rw [energyForm_eq_of_le hn hv, energyForm_congr (u' := 0) (v' := v)
      (fun x hx ↦ by simp [huv hx]) (Set.eqOn_refl _ _), map_zero, LinearMap.zero_apply]
  have hu := energy_add n v (u - v)
  rw [← energyForm_eq_sum_edges, add_sub_cancel, energyForm_comm, h, mul_zero, add_zero] at hu
  simp only [hu, ENNReal.ofReal_add (energy_nonneg _ _) (energy_nonneg _ _)]

namespace FollowsRule

variable {v : Plane → ℝ}

/-- The energy of a function following the `(2/5, 2/5, 1/5)` rule at every level is its level-`0`
energy. -/
theorem energyLimit_eq (hv : FollowsRule v) :
    energyLimit v = ENNReal.ofReal (energy 0 v) := by
  have h (m : ℕ) : energy m v = energy 0 v := by
    induction m with
    | zero => rfl
    | succ m ih => rw [(energy_succ_eq_iff m v).2 fun w ↦ followsRule_iff.1 hv (List.ofFn w), ih]
  simp only [energyLimit_def, h, iSup_const]

/-- A function following the `(2/5, 2/5, 1/5)` rule at every level has finite energy. -/
theorem mem_energyDomain (hv : FollowsRule v) : v ∈ energyDomain := by
  rw [SierpinskiGasket.mem_energyDomain, hv.energyLimit_eq]
  exact ENNReal.ofReal_ne_top

/-- **The energy form against a function following the rule.** If `v` follows the
`(2/5, 2/5, 1/5)` rule at every level, then `E(u, v)` depends only on the corner values of `u` and
`v`: it is the sum over the corners `pᵢ` of `u(pᵢ) (2 v(pᵢ) - v(pᵢ₊₁) - v(pᵢ₊₂))`. -/
theorem energyFormLimit_eq (hv : FollowsRule v) (u : energyDomain) :
    energyFormLimit u ⟨v, hv.mem_energyDomain⟩ = ∑ i,
      (u : Plane → ℝ) (corner i) *
        (2 * v (corner i) - v (corner (i + 1)) - v (corner (i + 2))) := by
  rw [energyFormLimit_eq_energyForm hv.energyLimit_eq, energyForm_zero]
  simp only [Fin.sum_univ_three, Fin.isValue, zero_add, Fin.reduceAdd]
  ring

end FollowsRule

end TauCeti.SierpinskiGasket
