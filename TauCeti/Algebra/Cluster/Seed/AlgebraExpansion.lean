/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.Seed.ClusterAlgebra
public import TauCeti.Algebra.Cluster.Seed.Regular
public import TauCeti.Algebra.MvPolynomial.Laurent.Partial

import TauCeti.Algebra.Algebra.Subalgebra.Basic

/-!
# Laurent expansion maps on classical cluster algebras

At unit parameter `u = 1`, the Laurent chart `s.laurentChart : LaurentRing R I →ₐ[R] B` of a
seed has the same range as `s.chart.eval`, and pulls back each chart subalgebra
`s.chartAlgebra S` to the partially Laurent subalgebra `LaurentRing.partiallyLaurent R
(Set.range row ∪ Subtype.val '' S)`.

Whenever a cluster algebra `s.clusterAlgebra S` is contained in a chart algebra
`t.chartAlgebra S`, lifting the inclusion along the injective map `t.laurentChart` defines the
canonical `R`-algebra embedding
`s.clusterExpansion S hle : s.clusterAlgebra S →ₐ[R] LaurentRing R I`
landing in `LaurentRing.partiallyLaurent R (Set.range row ∪ Subtype.val '' S)`. This expansion
commutes with re-rooting, simultaneous relabelling, and injective ambient algebra maps.

## References

* S. Fomin and A. Zelevinsky, *Cluster algebras I: Foundations*, J. Amer. Math. Soc. 15 (2002),
  §§2–3.
* S. Fomin and A. Zelevinsky, *Cluster algebras IV: Coefficients*, Compos. Math. 143 (2007),
  §§2–3.
-/

public section

noncomputable section

namespace TauCeti.Seed

section LaurentChart

variable {𝕂 R I K B C : Type*} [CommMonoidWithZero 𝕂] [CommSemiring R] [Fintype I]
  [DecidableEq I] {c : CoefficientSystem 𝕂 R} {row : K ↪ I} [Semiring B] [Algebra R B]
  [Semiring C] [Algebra R C]

/-- At unit parameter one, the range of the Laurent chart equals the range of the based chart's
evaluation map. -/
theorem laurentChart_range_eq_eval_range (s : Seed c row 1 B) :
    s.laurentChart.range = s.chart.eval.range := by
  let e := QuantumTorus.untwistedEquiv (1 : Rˣ) s.form (fun _ _ ↦ one_zpow _)
  have hcomp : s.laurentChart = s.chart.eval.comp e.symm.toAlgHom := by
    rw [laurentChart_eq_untwistedEquiv, BasedChart.untwistedEquiv_apply]
  ext x
  simp only [hcomp, AlgHom.mem_range, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply]
  exact ⟨fun ⟨p, hp⟩ ↦ ⟨e.symm p, hp⟩, fun ⟨q, hq⟩ ↦ ⟨e q, by simpa using hq⟩⟩

/-- At unit parameter one, the range of the Laurent chart equals the chart algebra with all
frozen coordinates inverted. -/
theorem laurentChart_range_eq_chartAlgebra_univ (s : Seed c row 1 B) :
    s.laurentChart.range = s.chartAlgebra Set.univ := by
  rw [laurentChart_range_eq_eval_range, chartAlgebra_univ_eq_range]

/-- Every chart algebra with selected frozen inverses lies in the range of the Laurent chart. -/
theorem chartAlgebra_le_laurentChart_range (s : Seed c row 1 B)
    (S : Set {i : I // i ∉ Set.range row}) :
    s.chartAlgebra S ≤ s.laurentChart.range :=
  (s.chartAlgebra_le_range S).trans (le_of_eq (s.laurentChart_range_eq_eval_range).symm)

/-- An element of `LaurentRing R I` maps into `s.chartAlgebra S` under `s.laurentChart` if and
only if its exponents are nonnegative at all frozen coordinates outside `S`. -/
theorem laurentChart_mem_chartAlgebra_iff (s : Seed c row 1 B)
    (S : Set {i : I // i ∉ Set.range row}) (p : LaurentRing R I) :
    s.laurentChart p ∈ s.chartAlgebra S ↔
      p ∈ LaurentRing.partiallyLaurent R (Set.range row ∪ Subtype.val '' S) := by
  classical
  have hsum : p.coeff.sum (fun a r ↦ r • (s.chart.monomial a : B)) = s.laurentChart p := by
    induction p using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add p q hp hq =>
      simp only [AddMonoidAlgebra.coeff_add, map_add]
      rw [Finsupp.sum_add_index' (by simp) (fun _ _ _ ↦ add_smul _ _ _), hp, hq]
    | single a r => simp
  rw [s.mem_chartAlgebra_iff_existsUnique_expansion S, LaurentRing.mem_partiallyLaurent_iff]
  constructor
  · rintro ⟨q, ⟨hq_supp, hq_sum⟩, -⟩ m hm i hi
    have hqp : q = p.coeff :=
      (linearIndependent_iff_injective_finsuppLinearCombination.mp s.chart.linearIndependent)
        (by simpa only [Finsupp.linearCombination_apply] using hq_sum.trans hsum.symm)
    rw [← hqp] at hm
    exact (mem_chartExponents S).mp (hq_supp hm) i (fun hrow ↦ hi (Or.inl hrow))
      (fun hS ↦ hi (Or.inr ⟨⟨i, fun hrow ↦ hi (Or.inl hrow)⟩, hS, rfl⟩))
  · intro hp
    refine ⟨p.coeff, ⟨?_, hsum⟩, fun q ⟨_, hq_sum⟩ ↦ ?_⟩
    · intro m hm
      rw [SetLike.mem_coe, mem_chartExponents]
      intro i hi hS
      refine hp m hm i ?_
      rintro (hrow | ⟨j, hj, rfl⟩)
      · exact hi hrow
      · exact hS hj
    · exact (linearIndependent_iff_injective_finsuppLinearCombination.mp s.chart.linearIndependent)
        (by simpa only [Finsupp.linearCombination_apply] using hq_sum.trans hsum.symm)

/-- Simultaneous relabelling pulls back the Laurent chart along `LaurentRing.renameEquiv`. -/
@[simp]
theorem laurentChart_reindex {I' K' : Type*} [Fintype I'] [DecidableEq I']
    {row' : K' ↪ I'} (eI : I ≃ I') (eK : K ≃ K') (hr : ∀ k, eI (row k) = row' (eK k))
    (s : Seed c row 1 B) :
    (reindex eI eK hr s).laurentChart.comp (LaurentRing.renameEquiv R eI).toAlgHom =
      s.laurentChart := by
  apply LaurentRing.algHom_ext
  intro i
  simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, LaurentRing.renameEquiv_apply,
    LaurentRing.rename_X, laurentChart_X, reindex_monomial, Finsupp.domLCongr_single,
    Equiv.symm_apply_apply]

/-- An injective ambient algebra map commutes with the Laurent chart. -/
@[simp]
theorem laurentChart_map (s : Seed c row 1 B) (f : B →ₐ[R] C) (hf : Function.Injective f) :
    (s.map f hf).laurentChart = f.comp s.laurentChart := by
  apply LaurentRing.algHom_ext
  intro i
  simp only [laurentChart_X, AlgHom.comp_apply, map_monomial, Units.coe_map,
    AlgHom.coe_toMonoidHom]

end LaurentChart

section ClusterExpansion

variable {𝕂 R I K B C : Type*} [CommMonoidWithZero 𝕂] [CommSemiring R] [Fintype I]
  [DecidableEq I] [DecidableEq K] {c : CoefficientSystem 𝕂 R} {row : K ↪ I}
  [Semiring B] [Algebra R B] [Semiring C] [Algebra R C]

/-- The canonical `R`-algebra expansion embedding `s.clusterAlgebra S →ₐ[R] LaurentRing R I` into
the chart of `t`, given `s.clusterAlgebra S ≤ t.chartAlgebra S`. -/
def clusterExpansion (s : Seed c row 1 B) (S : Set {i : I // i ∉ Set.range row})
    {t : Seed c row 1 B} (hle : s.clusterAlgebra S ≤ t.chartAlgebra S) :
    s.clusterAlgebra S →ₐ[R] LaurentRing R I :=
  (s.clusterAlgebra S).codRestrictOfInjective t.laurentChart t.laurentChart_injective
    (hle.trans (t.chartAlgebra_le_laurentChart_range S))

/-- Evaluating the Laurent expansion of an element of the cluster algebra recovers the element. -/
@[simp]
theorem laurentChart_clusterExpansion (s : Seed c row 1 B)
    (S : Set {i : I // i ∉ Set.range row}) {t : Seed c row 1 B}
    (hle : s.clusterAlgebra S ≤ t.chartAlgebra S) (x : s.clusterAlgebra S) :
    t.laurentChart (s.clusterExpansion S hle x) = (x : B) :=
  Subalgebra.codRestrictOfInjective_comp_apply (s.clusterAlgebra S) t.laurentChart
    t.laurentChart_injective _ x

/-- The cluster-algebra Laurent expansion map is injective. -/
theorem clusterExpansion_injective (s : Seed c row 1 B)
    (S : Set {i : I // i ∉ Set.range row}) {t : Seed c row 1 B}
    (hle : s.clusterAlgebra S ≤ t.chartAlgebra S) :
    Function.Injective (s.clusterExpansion S hle) :=
  Subalgebra.codRestrictOfInjective_injective (s.clusterAlgebra S) t.laurentChart
    t.laurentChart_injective _

/-- A Laurent polynomial is the cluster expansion of `x` in `t`'s chart if and only if
evaluating it along `t.laurentChart` gives `x`. -/
theorem clusterExpansion_eq_iff (s : Seed c row 1 B)
    (S : Set {i : I // i ∉ Set.range row}) {t : Seed c row 1 B}
    (hle : s.clusterAlgebra S ≤ t.chartAlgebra S) {x : s.clusterAlgebra S}
    {p : LaurentRing R I} :
    s.clusterExpansion S hle x = p ↔ t.laurentChart p = (x : B) :=
  ⟨fun h ↦ h ▸ s.laurentChart_clusterExpansion S hle x,
    fun h ↦ t.laurentChart_injective ((s.laurentChart_clusterExpansion S hle x).trans h.symm)⟩

/-- Every element of `s.clusterAlgebra S` expands to a partially Laurent polynomial with
nonnegative exponents at all frozen coordinates outside `S`. -/
theorem clusterExpansion_mem_partiallyLaurent (s : Seed c row 1 B)
    (S : Set {i : I // i ∉ Set.range row}) {t : Seed c row 1 B}
    (hle : s.clusterAlgebra S ≤ t.chartAlgebra S) (x : s.clusterAlgebra S) :
    s.clusterExpansion S hle x ∈
      LaurentRing.partiallyLaurent R (Set.range row ∪ Subtype.val '' S) := by
  rw [← t.laurentChart_mem_chartAlgebra_iff S, s.laurentChart_clusterExpansion S hle x]
  exact hle x.property

/-- A mutable coordinate of the target chart expands to its own Laurent variable. -/
@[simp]
theorem clusterExpansion_coordinate (s : Seed c row 1 B)
    (S : Set {i : I // i ∉ Set.range row}) {t : Seed c row 1 B}
    (hle : s.clusterAlgebra S ≤ t.chartAlgebra S) (ht : s.Reachable t) (k : K) :
    s.clusterExpansion S hle
        ⟨(t.chart.monomial (Finsupp.single (row k) 1) : B),
          mutable_coordinate_mem_clusterAlgebra ht S k⟩ =
      LaurentRing.X (row k) :=
  (s.clusterExpansion_eq_iff S hle).mpr (t.laurentChart_X (row k))

/-- Every initial frozen coordinate expands to its own Laurent variable in any reachable chart. -/
@[simp]
theorem clusterExpansion_frozen (s : Seed c row 1 B)
    (S : Set {i : I // i ∉ Set.range row}) {t : Seed c row 1 B}
    (hle : s.clusterAlgebra S ≤ t.chartAlgebra S) (ht : s.Reachable t)
    (j : {i : I // i ∉ Set.range row}) :
    s.clusterExpansion S hle
        ⟨(s.chart.monomial (Finsupp.single j.val 1) : B),
          s.frozen_coordinate_mem_clusterAlgebra S j⟩ =
      LaurentRing.X j.val := by
  rw [s.clusterExpansion_eq_iff, t.laurentChart_X, ht.frozen_coordinate_eq j.property]

/-- Re-rooting at a reachable seed preserves the Laurent expansion in a fixed chart. -/
theorem clusterExpansion_reroot {s u t : Seed c row 1 B} (hr : s.Reachable u)
    (S : Set {i : I // i ∉ Set.range row})
    (hle : s.clusterAlgebra S ≤ t.chartAlgebra S)
    (hle' : u.clusterAlgebra S ≤ t.chartAlgebra S) (x : s.clusterAlgebra S) :
    u.clusterExpansion S hle' ⟨x.val, by rw [hr.clusterAlgebra_eq]; exact x.property⟩ =
      s.clusterExpansion S hle x := by
  rw [clusterExpansion_eq_iff, laurentChart_clusterExpansion]

/-- Simultaneous relabelling commutes with the cluster-algebra Laurent expansion via
`LaurentRing.renameEquiv`. -/
theorem clusterExpansion_reindex {I' K' : Type*} [Fintype I'] [DecidableEq I'] [DecidableEq K']
    {row' : K' ↪ I'} (eI : I ≃ I') (eK : K ≃ K') (hr : ∀ k, eI (row k) = row' (eK k))
    (s : Seed c row 1 B) (S' : Set {i : I' // i ∉ Set.range row'}) {t : Seed c row 1 B}
    (hle : s.clusterAlgebra (frozenEquiv eI eK hr ⁻¹' S') ≤
      t.chartAlgebra (frozenEquiv eI eK hr ⁻¹' S'))
    (hle' : (reindex eI eK hr s).clusterAlgebra S' ≤ (reindex eI eK hr t).chartAlgebra S')
    (x : s.clusterAlgebra (frozenEquiv eI eK hr ⁻¹' S')) :
    (reindex eI eK hr s).clusterExpansion S' hle'
        ⟨x.val, by rw [clusterAlgebra_reindex]; exact x.property⟩ =
      LaurentRing.renameEquiv R eI (s.clusterExpansion (frozenEquiv eI eK hr ⁻¹' S') hle x) := by
  rw [clusterExpansion_eq_iff]
  have hcomp := AlgHom.congr_fun (laurentChart_reindex eI eK hr t)
    (s.clusterExpansion (frozenEquiv eI eK hr ⁻¹' S') hle x)
  simpa only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, laurentChart_clusterExpansion] using
    hcomp

/-- Injective ambient algebra transport preserves cluster-algebra Laurent expansions. -/
theorem clusterExpansion_map (s : Seed c row 1 B) (S : Set {i : I // i ∉ Set.range row})
    {t : Seed c row 1 B} (hle : s.clusterAlgebra S ≤ t.chartAlgebra S)
    (f : B →ₐ[R] C) (hf : Function.Injective f)
    (hle' : (s.map f hf).clusterAlgebra S ≤ (t.map f hf).chartAlgebra S)
    (x : s.clusterAlgebra S) :
    (s.map f hf).clusterExpansion S hle'
        ⟨f x.val, map_clusterAlgebra_le f hf s S
          (Subalgebra.mem_map.mpr ⟨x.val, x.property, rfl⟩)⟩ =
      s.clusterExpansion S hle x := by
  rw [clusterExpansion_eq_iff, laurentChart_map, AlgHom.comp_apply, laurentChart_clusterExpansion]

end ClusterExpansion

end TauCeti.Seed
