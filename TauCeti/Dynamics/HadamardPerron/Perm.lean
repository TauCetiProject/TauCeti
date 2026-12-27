/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HadamardPerron.OrthogonalSum

/-!
# The Hadamard–Perron theorem over a permutation

Let `e` be a permutation of a set `ι` and let `F i`, for `i : ι`, be maps of a finite-dimensional
inner product space `V`. Along the orbit of each `i` the maps `F (e ^ n i)` form a sequence, to
which the Hadamard–Perron theorem applies if they are perturbations of split linear maps with
uniform constants. Since the graphs it gives are unique, the graph at the point `e i` for the orbit
of `i` is the graph at `e i` for its own orbit. So one graph is attached to each point of `ι`, and
`F i` maps the graph of `i` over the graph of `e i`
(`TauCeti.HadamardPerron.RateConditions.exists_isHadamardPerronFamilyOver`).

This is the form used for the invariant manifolds of a hyperbolic set, where `ι` is the set and
`F i` is the diffeomorphism in the charts at `i` and at its image. The splitting `V = U i ⊕ (U i)ᗮ`
may depend on `i`, but not on the position along an orbit.

## Main definitions

* `TauCeti.HadamardPerron.IsHadamardPerronFamilyOver`: the properties of the family of graphs.

## Main results

* `TauCeti.HadamardPerron.exists_isHadamardPerronFamilyOver_of_forall`: families over the orbits,
  if they are unique, give a family over the permutation.
* `TauCeti.HadamardPerron.RateConditions.exists_isHadamardPerronFamilyOver`: the Hadamard–Perron
  theorem over a permutation.

## References

* V. Climenhaga and Ya. Pesin, *Hadamard–Perron theorems and effective hyperbolicity*,
  Theorem 11.1, *Ergodic Theory and Dynamical Systems*, 2016.
  [arXiv:1303.2375](https://arxiv.org/abs/1303.2375).
-/

public section

open Function Metric Set
open scoped ContDiff NNReal

namespace TauCeti.HadamardPerron

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ι : Type*}

/-- `IsHadamardPerronFamilyOver e U r γ lam' μ' F φ` collects the conclusions of the Hadamard–Perron
theorem for maps `F i` of `V` indexed by a set with a permutation `e`, and maps
`φ i : U i → (U i)ᗮ`. Each `φ i` vanishes at zero and, on the ball of radius `r`, is `C¹` with
values in the ball of radius `r` and with derivative of norm less than `γ`; the image under `F i` of
the graph of `φ i` meets the box in the graph of `φ (e i)`; `F i` expands distances on the graph of
`φ i` by more than `μ'`; and a point `z` lies on the graph of `φ i` if it has a backward orbit
`z = zs 0, zs 1, …` in the box, over the backward orbit of `i`, with `‖zs L‖ < C ν⁻¹ ^ L ‖z‖` for
some `C` and some `ν` between `lam'` and `μ'`. -/
structure IsHadamardPerronFamilyOver (e : Equiv.Perm ι) (U : ι → Submodule ℝ V)
    (r γ lam' μ' : ℝ) (F : ι → V → V) (φ : ∀ i, U i → (U i)ᗮ) : Prop where
  map_zero : ∀ i, φ i 0 = 0
  contDiffOn : ∀ i, ContDiffOn ℝ 1 (φ i) (ball 0 r)
  mapsTo : ∀ i, MapsTo (φ i) (ball 0 r) (ball 0 r)
  norm_fderiv_lt : ∀ i, ∀ x ∈ ball (0 : U i) r, ‖fderiv ℝ (φ i) x‖ < γ
  image_inter : ∀ i, F i '' hadamardPerronGraph r (φ i) ∩ hadamardPerronBox (U i) (U i)ᗮ r =
    hadamardPerronGraph r (φ (e i))
  mul_norm_sub_lt : ∀ i, ∀ y ∈ hadamardPerronGraph r (φ i), ∀ z ∈ hadamardPerronGraph r (φ i),
    y ≠ z → μ' * ‖y - z‖ < ‖F i y - F i z‖
  mem_graph_of_backward : ∀ (i : ι) (z : V) (zs : ℕ → V) (C ν : ℝ), lam' < ν → ν < μ' →
    zs 0 = z → (∀ L, zs L ∈ hadamardPerronBox (U i) (U i)ᗮ r) →
    (∀ L : ℕ, F ((e.symm)^[L + 1] i) (zs (L + 1)) = zs L) → (∀ L, ‖zs L‖ < C * ν⁻¹ ^ L * ‖z‖) →
    z ∈ hadamardPerronGraph r (φ i)

/-- **Unique families over the orbits give a family over the permutation.** Suppose that the
subspaces `U i` are constant along the orbits of `e`, and that for every `j` the sequence of maps
`F (e ^ n j)` has a family of graphs as in the Hadamard–Perron theorem, unique on the ball. Then the
graphs at time zero of these families form a family over `e`. -/
theorem exists_isHadamardPerronFamilyOver_of_forall {e : Equiv.Perm ι} {U : ι → Submodule ℝ V}
    (hU : ∀ i, U (e i) = U i) {r γ lam' μ' : ℝ} {F : ι → V → V}
    (H : ∀ j, ∃ ψ : ℤ → U j → (U j)ᗮ,
      IsHadamardPerronFamily (U j) (U j)ᗮ r γ lam' μ' (fun n ↦ F ((e ^ n) j)) ψ ∧
        ∀ χ, IsHadamardPerronFamily (U j) (U j)ᗮ r γ lam' μ' (fun n ↦ F ((e ^ n) j)) χ →
          ∀ n, EqOn (χ n) (ψ n) (ball 0 r)) :
    ∃ φ : ∀ i, U i → (U i)ᗮ, IsHadamardPerronFamilyOver e U r γ lam' μ' F φ ∧
      ∀ j, ∃ ψ : ℤ → U j → (U j)ᗮ, ψ 0 = φ j ∧
        IsHadamardPerronFamily (U j) (U j)ᗮ r γ lam' μ' (fun n ↦ F ((e ^ n) j)) ψ := by
  choose ψ hψ huniq using H
  -- the graph at `e j` for the orbit of `j` is that for the orbit of `e j`
  have key (j : ι) : hadamardPerronGraph r (ψ j 1) = hadamardPerronGraph r (ψ (e j) 0) := by
    have aux (P : Submodule ℝ V) (hP : P = U (e j)) (χ : ℤ → P → Pᗮ)
        (hχ : IsHadamardPerronFamily P Pᗮ r γ lam' μ' (fun n ↦ F ((e ^ n) (e j))) χ) :
        hadamardPerronGraph r (χ 0) = hadamardPerronGraph r (ψ (e j) 0) := by
      subst hP
      exact hadamardPerronGraph_congr (huniq (e j) χ hχ 0)
    have hshift (n : ℤ) : (e ^ n) (e j) = (e ^ (n + 1)) j := by
      rw [zpow_add_one, Equiv.Perm.mul_apply]
    refine aux (U j) (hU j).symm (fun n ↦ ψ j (n + 1)) ?_
    simp only [hshift]
    have h := hψ j
    refine ⟨fun n ↦ h.map_zero _, fun n ↦ h.contDiffOn _, fun n ↦ h.mapsTo _,
      fun n ↦ h.norm_fderiv_lt _, fun n ↦ h.image_inter _, fun n ↦ h.mul_norm_sub_lt _,
      fun n z zs C ν hν hν' h₀ hbox horbit ↦
        h.mem_graph_of_backward (n + 1) z zs C ν hν hν' h₀ hbox fun L ↦ ?_⟩
    rw [← horbit L]
    ring_nf
  refine ⟨fun i ↦ ψ i 0, ⟨fun i ↦ (hψ i).map_zero 0, fun i ↦ (hψ i).contDiffOn 0,
    fun i ↦ (hψ i).mapsTo 0, fun i ↦ (hψ i).norm_fderiv_lt 0, fun i ↦ ?_, fun i ↦ ?_,
    fun i z zs C ν hν hν' h₀ hbox horbit ↦
      (hψ i).mem_graph_of_backward 0 z zs C ν hν hν' h₀ hbox fun L ↦ ?_⟩,
    fun j ↦ ⟨ψ j, rfl, hψ j⟩⟩
  · simpa [key] using (hψ i).image_inter 0
  · simpa using (hψ i).mul_norm_sub_lt 0
  · have hinv : (e ^ (0 - ((L + 1 : ℕ) : ℤ))) i = (e.symm)^[L + 1] i := by
      rw [zero_sub, zpow_neg, zpow_natCast, ← inv_pow, Equiv.Perm.coe_pow, Equiv.Perm.inv_def]
    rw [hinv]
    exact horbit L

/-- **The Hadamard–Perron theorem over a permutation.** Let `e` be a permutation of `ι`, let the
subspaces `U i` of the finite-dimensional space `V` be constant along its orbits, and let the maps
`F i` be `C¹` perturbations of split linear maps for `V = U i ⊕ (U i)ᗮ`, with uniform constants
which satisfy `RateConditions μ λ γ δ` and the strict smallness condition
`δ (1 + γ) ^ 2 < γ (μ - λ)`, whose derivatives at zero are the split linear maps. Then there is a
family of graphs of maps `φ i : U i → (U i)ᗮ` with the properties of `IsHadamardPerronFamilyOver`,
tangent to `U i` at zero. -/
theorem RateConditions.exists_isHadamardPerronFamilyOver {e : Equiv.Perm ι}
    {U : ι → Submodule ℝ V} (hU : ∀ i, U (e i) = U i) {μ lam : ℝ} {γ δ : ℝ≥0}
    (h : RateConditions μ lam γ δ) (hsmall : δ * (1 + γ) ^ 2 < γ * (μ - lam)) {r : ℝ} (hr : 0 < r)
    {F : ι → V → V}
    (hF : ∀ i, ∃ (A : U i →L[ℝ] U i) (B : (U i)ᗮ →L[ℝ] (U i)ᗮ),
      IsC1PerturbedSplit (U i) (U i)ᗮ A B μ lam δ r (F i) ∧
        ∀ (x : U i) (y : (U i)ᗮ), fderiv ℝ (F i) 0 (x + y : V) = A x + B y) :
    ∃ φ : ∀ i, U i → (U i)ᗮ,
      IsHadamardPerronFamilyOver e U r γ (stableRate lam γ δ) (unstableRate μ γ δ) F φ ∧
        ∀ i, fderiv ℝ (φ i) 0 = 0 := by
  have hμ : 0 < μ := by
    have h₁ := h.one_lt_expansion
    have h₂ : 0 ≤ (1 + (γ : ℝ)) * δ := by positivity
    linarith
  have hUn (j : ι) (n : ℤ) : U ((e ^ n) j) = U j := by
    induction n using Int.induction_on with
    | zero => rfl
    | succ n ih => rw [add_comm, zpow_one_add, Equiv.Perm.mul_apply, hU, ih]
    | pred n ih =>
      rw [← ih, ← hU ((e ^ (-(n : ℤ) - 1)) j), ← Equiv.Perm.mul_apply, ← zpow_one_add,
        add_sub_cancel]
  -- the split linear parts along the orbit of `j`, all for the same splitting `U j ⊕ (U j)ᗮ`
  have hF' (j : ι) : ∃ (A : ℤ → U j →L[ℝ] U j) (B : ℤ → (U j)ᗮ →L[ℝ] (U j)ᗮ), ∀ n : ℤ,
      IsC1PerturbedSplit (U j) (U j)ᗮ (A n) (B n) μ lam δ r (F ((e ^ n) j)) ∧
        ∀ (x : U j) (y : (U j)ᗮ), fderiv ℝ (F ((e ^ n) j)) 0 (x + y : V) = A n x + B n y := by
    have (n : ℤ) := hUn j n ▸ hF ((e ^ n) j)
    choose A B hAB using this
    exact ⟨A, B, hAB⟩
  choose A B hAB using hF'
  obtain ⟨φ, hφ, hφψ⟩ := exists_isHadamardPerronFamilyOver_of_forall hU fun j ↦
    h.exists_isHadamardPerronFamily rfl hsmall (fun n ↦ (hAB j n).1)
      fun n ↦ (hAB j n).1.surjective hμ
  refine ⟨φ, hφ, fun j ↦ ?_⟩
  obtain ⟨ψ, hψφ, hψ⟩ := hφψ j
  rw [← hψφ]
  exact hψ.fderiv_zero_eq_zero rfl (fun n ↦ (hAB j n).1) h.slope_le_one hsmall.le h.weighted_gap hr
    (fun n ↦ (hAB j n).2) 0

namespace IsHadamardPerronFamilyOver

variable {e : Equiv.Perm ι} {U : ι → Submodule ℝ V} {r lam' μ' : ℝ} {γ : ℝ≥0} {F : ι → V → V}
  {φ : ∀ i, U i → (U i)ᗮ}

/-- The maps of the family are `γ`-Lipschitz on the ball and vanish at zero. -/
theorem isGraphMap (hφ : IsHadamardPerronFamilyOver e U r γ lam' μ' F φ) (i : ι) :
    IsGraphMap γ r (φ i) :=
  isGraphMap_of_norm_fderiv_le ((hφ.contDiffOn i).differentiableOn one_ne_zero)
    (fun x hx ↦ (hφ.norm_fderiv_lt i x hx).le) (hφ.map_zero i)

/-- Zero lies on every graph of the family. -/
theorem zero_mem_graph (hφ : IsHadamardPerronFamilyOver e U r γ lam' μ' F φ) (hr : 0 < r) (i : ι) :
    (0 : V) ∈ hadamardPerronGraph r (φ i) :=
  mem_hadamardPerronGraph.2 ⟨0, by simpa using hr, by simp [hφ.map_zero i]⟩

/-- Every point of the graph over `e i` is the image under `F i` of a point of the graph over
`i`. -/
theorem exists_apply_eq (hφ : IsHadamardPerronFamilyOver e U r γ lam' μ' F φ) (i : ι) {w : V}
    (hw : w ∈ hadamardPerronGraph r (φ (e i))) : ∃ z ∈ hadamardPerronGraph r (φ i), F i z = w :=
  ((hφ.image_inter i).ge hw).1

end IsHadamardPerronFamilyOver

end TauCeti.HadamardPerron
