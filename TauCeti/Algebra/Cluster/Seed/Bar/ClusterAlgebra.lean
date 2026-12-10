/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.Seed.Bar.Basic
public import TauCeti.Algebra.Cluster.Seed.OreLocalization
public import TauCeti.Algebra.Cluster.Seed.Quantum

/-!
# Bar involutions on quantum cluster algebras in division rings

In a division ring containing a seed, the canonical skew-field bar restricts to
`s.clusterAlgebra S` when the scalar automorphism fixes the realized exchange coefficients
along every mutation path. The restricted bar fixes every normalized cluster monomial and is
involutive when the scalar automorphism is involutive.
The realization homomorphism intertwines a supplied bar fixing the cluster algebra generators
with a compatible anti-homomorphism fixing the initial coordinate preimages, under reachable
coefficient fixedness. The upper and lower cluster algebra bars specialize to ordinary quantum
seeds over `ℤ[v; v⁻¹]` with `σ(v) = v⁻¹`.

## References

* A. Berenstein and A. Zelevinsky, *Quantum cluster algebras*, Advances in Mathematics
  195 (2005), §6, especially (6.2) and Proposition 6.2.
-/

public section

open nonZeroDivisors OreLocalization

namespace TauCeti.Seed

section RealizeIntertwine

variable {𝕂 R I K A B : Type*} [CommMonoidWithZero 𝕂] [CommSemiring R] [Fintype I]
  [DecidableEq I] [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]
  {c : CoefficientSystem 𝕂 R} {row : K ↪ I} {u : Rˣ}

private noncomputable def adjoinBarEqualizer (s : Seed c row u B) (ι : A →ₐ[R] B)
    {σ : R →+* R} (hσu : QuantumTorus.BarCondition σ u s.form)
    (j : A →+* Aᵐᵒᵖ) (hj_alg : ∀ r, j (algebraMap R A r) = algebraMap R Aᵐᵒᵖ (σ r)) :
    Subalgebra R A :=
  let U := s.chart.eval.range.comap ι
  let e := (ι.comp U.val).codRestrict s.chart.eval.range (fun x ↦ x.property)
  let f := ι.toRingHom.op.comp (j.comp U.val.toRingHom)
  let g := s.chart.eval.range.val.toRingHom.op.comp ((s.chart.barHom σ hσu).comp e.toRingHom)
  (Subalgebra.ringHomEqLocus f g (fun r ↦ by
    apply MulOpposite.unop_injective
    change ι (MulOpposite.unop (j (U.val (algebraMap R U r)))) =
      ((MulOpposite.unop (s.chart.barHom σ hσu (e (algebraMap R U r))) :
        s.chart.eval.range) : B)
    rw [U.val.commutes, hj_alg, MulOpposite.algebraMap_apply, MulOpposite.unop_op,
      ι.commutes, e.commutes, BasedChart.unop_barHom, BasedChart.bar_algebraMap,
      Subalgebra.coe_algebraMap])).map U.val

private theorem unop_apply_eq_bar_on_adjoin (s : Seed c row u B) (ι : A →ₐ[R] B)
    {σ : R →+* R} (hσu : QuantumTorus.BarCondition σ u s.form)
    (j : A →+* Aᵐᵒᵖ) (hj_alg : ∀ r, j (algebraMap R A r) = algebraMap R Aᵐᵒᵖ (σ r))
    {coords : I → A} (hcoords : ∀ i, ι (coords i) = s.chart.monomial (Finsupp.single i 1))
    (hfix_coords : ∀ i, MulOpposite.unop (j (coords i)) = coords i)
    {x : A} (hx : x ∈ Algebra.adjoin R (Set.range coords)) :
    ∃ hxr : ι x ∈ s.chart.eval.range,
      ι (MulOpposite.unop (j x)) = (s.chart.bar σ hσu ⟨ι x, hxr⟩ : B) := by
  have hle : Algebra.adjoin R (Set.range coords) ≤ adjoinBarEqualizer s ι hσu j hj_alg := by
    apply Algebra.adjoin_le
    rintro _ ⟨i, rfl⟩
    refine Subalgebra.mem_map.mpr
      ⟨⟨coords i, (Subalgebra.mem_comap ..).mpr ((hcoords i).symm ▸ s.chart.monomial_mem_range _)⟩,
        ?_, rfl⟩
    apply (Subalgebra.mem_ringHomEqLocus ..).mpr
    apply MulOpposite.unop_injective
    have hi : (⟨ι (coords i), by rw [hcoords i]; exact s.chart.monomial_mem_range _⟩ :
        s.chart.eval.range) =
        ⟨(s.chart.monomial (Finsupp.single i 1) : B), s.chart.monomial_mem_range _⟩ :=
      Subtype.ext (hcoords i)
    change ι (MulOpposite.unop (j (coords i))) =
      ((MulOpposite.unop (s.chart.barHom σ hσu ⟨_, _⟩) : s.chart.eval.range) : B)
    rw [BasedChart.unop_barHom, hfix_coords i]
    have hb := congrArg (fun y : s.chart.eval.range ↦ (s.chart.bar σ hσu y : B)) hi
    exact (hcoords i).trans (hb.trans (s.chart.val_bar_monomial hσu _)).symm
  obtain ⟨⟨_, hmem⟩, heq, rfl⟩ := Subalgebra.mem_map.mp (hle hx)
  refine ⟨(Subalgebra.mem_comap ..).mp hmem, ?_⟩
  rw [← BasedChart.unop_barHom]
  exact congrArg MulOpposite.unop ((Subalgebra.mem_ringHomEqLocus ..).mp heq)

private theorem range_monomial_eq_image (t : Seed c row u B) (ι : A →ₐ[R] B)
    {coords : I → A} (hcoords : ∀ i, ι (coords i) = t.chart.monomial (Finsupp.single i 1)) :
    (Set.range fun i : I ↦ (t.chart.monomial (Finsupp.single i 1) : B)) =
      ι '' Set.range coords := by
  rw [← Set.range_comp]
  congr 1
  exact funext fun i ↦ (hcoords i).symm

/-- If `j` fixes preimages of every initial coordinate of `t`, then `j` fixes the preimage of
every nonnegative-exponent normalized monomial of `t`. -/
theorem unop_apply_eq_self_of_apply_eq_monomial_of_nonneg (t : Seed c row u B)
    (ι : A →ₐ[R] B) (hι : Function.Injective ι)
    {σ : R →+* R} (hσu : QuantumTorus.BarCondition σ u t.form)
    (j : A →+* Aᵐᵒᵖ) (hj_alg : ∀ r, j (algebraMap R A r) = algebraMap R Aᵐᵒᵖ (σ r))
    (hcoords : ∀ i : I, ∃ a : A,
      ι a = t.chart.monomial (Finsupp.single i 1) ∧ MulOpposite.unop (j a) = a)
    {m : I →₀ ℤ} (hm : ∀ i, 0 ≤ m i) {y : A} (hy : ι y = t.chart.monomial m) :
    MulOpposite.unop (j y) = y := by
  choose coords hcoords_eq hcoords_fix using hcoords
  have hmem : (t.chart.monomial m : B) ∈
      Algebra.adjoin R (Set.range fun i : I ↦ (t.chart.monomial (Finsupp.single i 1) : B)) :=
    t.chart.monomial_mem_of_coordinate_mem t.isAlt _ (fun i _ ↦ Algebra.subset_adjoin ⟨i, rfl⟩)
      fun i hlt ↦ (not_lt.mpr (hm i) hlt).elim
  rw [range_monomial_eq_image t ι hcoords_eq, ← AlgHom.map_adjoin] at hmem
  obtain ⟨y', hy', hy'_eq⟩ := hmem
  have hyy' : y = y' := hι (hy.trans hy'_eq.symm)
  subst hyy'
  obtain ⟨hxr, heq⟩ := unop_apply_eq_bar_on_adjoin t ι hσu j hj_alg hcoords_eq hcoords_fix hy'
  have hm' : (⟨ι y, hxr⟩ : t.chart.eval.range) =
      ⟨(t.chart.monomial m : B), t.chart.monomial_mem_range m⟩ := Subtype.ext hy
  rw [hm', t.chart.val_bar_monomial, ← hy] at heq
  exact hι heq

private theorem IsMutation.unop_apply_eq_self_at_row [DecidableEq K]
    {t t' : Seed c row u B} {k : K} (h : t.IsMutation k t') (ι : A →ₐ[R] B)
    (hι : Function.Injective ι) {σ : R →+* R}
    (hσu : QuantumTorus.BarCondition σ u t.form)
    (hfix : ∀ l, σ (c.toScalar ((t.state.polynomial k).coeff l)) =
      c.toScalar ((t.state.polynomial k).coeff l))
    (j : A →+* Aᵐᵒᵖ) (hj_alg : ∀ r, j (algebraMap R A r) = algebraMap R Aᵐᵒᵖ (σ r))
    (hcoords : ∀ i : I, ∃ a : A,
      ι a = t.chart.monomial (Finsupp.single i 1) ∧ MulOpposite.unop (j a) = a)
    (hmem_k' : (t'.chart.monomial (Finsupp.single (row k) 1) : B) ∈ ι.range) :
    ∃ b : A, ι b = t'.chart.monomial (Finsupp.single (row k) 1) ∧ MulOpposite.unop (j b) = b := by
  choose coords hcoords_eq hcoords_fix using hcoords
  obtain ⟨b, hb⟩ := hmem_k'
  have hb' : ι b = t'.chart.monomial (Finsupp.single (row k) 1) := hb
  have hprod_mem : ι (b * coords (row k)) ∈
      Algebra.adjoin R (Set.range fun r : I ↦ (t.chart.monomial (Finsupp.single r 1) : B)) := by
    rw [map_mul, hb', hcoords_eq (row k), h.coordinate_eq, t.exchangeElement_def k, Finset.sum_mul]
    refine Subalgebra.sum_mem _ fun l _ ↦ ?_
    rw [Algebra.smul_mul_assoc, t.chart.val_monomial_mul]
    refine Subalgebra.smul_mem _ (Subalgebra.smul_mem _ ?_ _) _
    exact t.chart.monomial_mem_of_coordinate_mem t.isAlt _
      (fun r _ ↦ Algebra.subset_adjoin ⟨r, rfl⟩)
      fun r hlt ↦ (not_lt.mpr (t.state.exchangeExponent_add_single_nonneg k l r) hlt).elim
  rw [range_monomial_eq_image t ι hcoords_eq, ← AlgHom.map_adjoin] at hprod_mem
  obtain ⟨y, hy, hy_eq⟩ := hprod_mem
  obtain ⟨hxr, heq⟩ := unop_apply_eq_bar_on_adjoin t ι hσu j hj_alg hcoords_eq hcoords_fix
    (hι hy_eq.symm ▸ hy)
  have hm : (⟨ι (b * coords (row k)), hxr⟩ : t.chart.eval.range) =
      ⟨t.exchangeElement k, t.exchangeElement_mem_range k⟩ *
        ⟨(t.chart.monomial (Finsupp.single (row k) 1) : B), t.chart.monomial_mem_range _⟩ :=
    Subtype.ext (by dsimp only; rw [Subalgebra.coe_mul, map_mul, hb', hcoords_eq, h.coordinate_eq])
  rw [map_mul j, MulOpposite.unop_mul, hcoords_fix, map_mul ι, hm, t.chart.bar_mul,
    Subalgebra.coe_mul, t.chart.val_bar_monomial, t.val_bar_exchangeElement hσu hfix,
    ← h.coordinate_eq, ← hb', ← hcoords_eq] at heq
  exact ⟨b, hb', hι ((t.chart.monomial (Finsupp.single (row k) 1)).isUnit.mul_left_cancel
    (hcoords_eq (row k) ▸ heq))⟩

/-- If `j` fixes preimages of every coordinate of `t`, then after a mutation `t.IsMutation k t'`
with `σ`-fixed coefficients at `k`, `j` fixes preimages of every coordinate of `t'`. -/
theorem IsMutation.unop_apply_eq_self_of_apply_eq_coordinate [DecidableEq K]
    {t t' : Seed c row u B} {k : K} (h : t.IsMutation k t') (ι : A →ₐ[R] B)
    (hι : Function.Injective ι) {σ : R →+* R}
    (hσu : QuantumTorus.BarCondition σ u t.form)
    (hfix : ∀ l, σ (c.toScalar ((t.state.polynomial k).coeff l)) =
      c.toScalar ((t.state.polynomial k).coeff l))
    (j : A →+* Aᵐᵒᵖ) (hj_alg : ∀ r, j (algebraMap R A r) = algebraMap R Aᵐᵒᵖ (σ r))
    (hcoords : ∀ i : I, ∃ a : A,
      ι a = t.chart.monomial (Finsupp.single i 1) ∧ MulOpposite.unop (j a) = a)
    (hmem_k' : (t'.chart.monomial (Finsupp.single (row k) 1) : B) ∈ ι.range) :
    ∀ i : I, ∃ b : A,
      ι b = t'.chart.monomial (Finsupp.single i 1) ∧ MulOpposite.unop (j b) = b := by
  intro i
  by_cases hi : i = row k
  · exact hi ▸ h.unop_apply_eq_self_at_row ι hι hσu hfix j hj_alg hcoords hmem_k'
  · obtain ⟨a, ha, ha_fix⟩ := hcoords i
    exact ⟨a, by rw [h.coordinate_eq_of_ne i hi, ha], ha_fix⟩

/-- Along any mutation path with `σ`-fixed coefficients, `j` fixes preimages of every reachable
coordinate whenever it fixes preimages of the initial coordinates. -/
theorem Reachable.unop_apply_eq_self_of_apply_eq_coordinate [DecidableEq K]
    {s t : Seed c row u B} (h : s.Reachable t) (ι : A →ₐ[R] B) (hι : Function.Injective ι)
    {σ : R →+* R} (hσu : QuantumTorus.BarCondition σ u s.form)
    (hfix : ∀ t', s.Reachable t' → t'.IsBarFixed σ)
    (j : A →+* Aᵐᵒᵖ) (hj_alg : ∀ r, j (algebraMap R A r) = algebraMap R Aᵐᵒᵖ (σ r))
    (hvar : s.clusterVariables ⊆ ι.range)
    (hcoords : ∀ i : I, ∃ a : A,
      ι a = s.chart.monomial (Finsupp.single i 1) ∧ MulOpposite.unop (j a) = a) :
    ∀ i : I, ∃ b : A,
      ι b = t.chart.monomial (Finsupp.single i 1) ∧ MulOpposite.unop (j b) = b := by
  refine h.induction_on (motive := fun t' ↦ ∀ _ht' : s.Reachable t', ∀ i : I, ∃ b : A,
      ι b = t'.chart.monomial (Finsupp.single i 1) ∧ MulOpposite.unop (j b) = b)
    (fun _ ↦ hcoords) (fun a b k hsa hab ih hsb ↦ ?_) h
  exact hab.unop_apply_eq_self_of_apply_eq_coordinate ι hι (hsa.barCondition hσu)
    ((isBarFixed_iff a σ).mp (hfix a hsa) k) j hj_alg (ih hsa)
    (hvar (mutable_coordinate_mem_clusterVariables hsb k))

private noncomputable def realizeIntertwineSubalgebra [DecidableEq K] (s : Seed c row u B)
    (S : Set {i : I // i ∉ Set.range row}) (ι : A →ₐ[R] B) (hι : Function.Injective ι)
    (hvar : s.clusterVariables ⊆ ι.range)
    (hfr : ∀ f : {i : I // i ∉ Set.range row},
      (s.chart.monomial (Finsupp.single f.val 1) : B) ∈ ι.range)
    (hinv : ∀ f ∈ S, (((s.chart.monomial (Finsupp.single f.val 1))⁻¹ : Bˣ) : B) ∈ ι.range)
    {σ : R →+* R} (j : A →+* Aᵐᵒᵖ)
    (hj_alg : ∀ r, j (algebraMap R A r) = algebraMap R Aᵐᵒᵖ (σ r))
    (barCA : s.clusterAlgebra S →+* (s.clusterAlgebra S)ᵐᵒᵖ)
    (hbar_alg : ∀ r, barCA (algebraMap R (s.clusterAlgebra S) r) =
      algebraMap R (s.clusterAlgebra S)ᵐᵒᵖ (σ r)) : Subalgebra R B :=
  let U := s.clusterAlgebra S
  let ρ := s.realizeClusterAlgebra S ι hι hvar hfr hinv
  let f := j.comp ρ.toRingHom
  let g := ρ.toRingHom.op.comp barCA
  (Subalgebra.ringHomEqLocus f g (fun r ↦ by
    change j (ρ (algebraMap R U r)) =
      MulOpposite.op (ρ (MulOpposite.unop (barCA (algebraMap R U r))))
    rw [ρ.commutes, hj_alg, hbar_alg]
    simp only [MulOpposite.algebraMap_apply, MulOpposite.unop_op, ρ.commutes])).map U.val

/-- Any realization homomorphism `s.realizeClusterAlgebra` intertwines any `σ`-semilinear
anti-homomorphism `barCA` on `s.clusterAlgebra S` fixing all reachable coordinates and selected
frozen inverses with any `σ`-semilinear anti-homomorphism `j : A →+* Aᵐᵒᵖ` fixing the initial
coordinate preimages, provided `σ` is bar-compatible and fixes the realized exchange
coefficients of every reachable seed. -/
theorem realizeClusterAlgebra_intertwine_bar [DecidableEq K] (s : Seed c row u B)
    (S : Set {i : I // i ∉ Set.range row}) (ι : A →ₐ[R] B) (hι : Function.Injective ι)
    (hvar : s.clusterVariables ⊆ ι.range)
    (hfr : ∀ f : {i : I // i ∉ Set.range row},
      (s.chart.monomial (Finsupp.single f.val 1) : B) ∈ ι.range)
    (hinv : ∀ f ∈ S, (((s.chart.monomial (Finsupp.single f.val 1))⁻¹ : Bˣ) : B) ∈ ι.range)
    {σ : R →+* R} (hσu : QuantumTorus.BarCondition σ u s.form)
    (hfix : ∀ t, s.Reachable t → t.IsBarFixed σ)
    (j : A →+* Aᵐᵒᵖ) (hj_alg : ∀ r, j (algebraMap R A r) = algebraMap R Aᵐᵒᵖ (σ r))
    (hcoords : ∀ i : I, ∃ a : A,
      ι a = s.chart.monomial (Finsupp.single i 1) ∧ MulOpposite.unop (j a) = a)
    (barCA : s.clusterAlgebra S →+* (s.clusterAlgebra S)ᵐᵒᵖ)
    (hbar_alg : ∀ r, barCA (algebraMap R (s.clusterAlgebra S) r) =
      algebraMap R (s.clusterAlgebra S)ᵐᵒᵖ (σ r))
    (hbar_mut : ∀ t (ht : s.Reachable t) k,
      MulOpposite.unop (barCA ⟨(t.chart.monomial (Finsupp.single (row k) 1) : B),
        s.mutable_coordinate_mem_clusterAlgebra ht S k⟩) =
        ⟨(t.chart.monomial (Finsupp.single (row k) 1) : B),
          s.mutable_coordinate_mem_clusterAlgebra ht S k⟩)
    (hbar_fr : ∀ f : {i : I // i ∉ Set.range row},
      MulOpposite.unop (barCA ⟨(s.chart.monomial (Finsupp.single f.val 1) : B),
        s.frozen_coordinate_mem_clusterAlgebra S f⟩) =
        ⟨(s.chart.monomial (Finsupp.single f.val 1) : B),
          s.frozen_coordinate_mem_clusterAlgebra S f⟩)
    (hbar_inv : ∀ f (hf : f ∈ S),
      MulOpposite.unop (barCA ⟨(((s.chart.monomial (Finsupp.single f.val 1))⁻¹ : Bˣ) : B),
        s.inv_frozen_mem_clusterAlgebra S hf⟩) =
        ⟨(((s.chart.monomial (Finsupp.single f.val 1))⁻¹ : Bˣ) : B),
          s.inv_frozen_mem_clusterAlgebra S hf⟩)
    (x : s.clusterAlgebra S) :
    j (s.realizeClusterAlgebra S ι hι hvar hfr hinv x) =
      MulOpposite.op
        (s.realizeClusterAlgebra S ι hι hvar hfr hinv (MulOpposite.unop (barCA x))) := by
  have hle : s.clusterAlgebra S ≤
      realizeIntertwineSubalgebra s S ι hι hvar hfr hinv j hj_alg barCA hbar_alg := by
    refine (s.clusterAlgebra_le_iff S _).mpr ⟨fun t ht k ↦ ?_, fun f ↦ ?_, fun f hf ↦ ?_⟩
    · refine Subalgebra.mem_map.mpr ⟨⟨_, s.mutable_coordinate_mem_clusterAlgebra ht S k⟩, ?_, rfl⟩
      apply (Subalgebra.mem_ringHomEqLocus ..).mpr
      change j (s.realizeClusterAlgebra S ι hι hvar hfr hinv _) =
        MulOpposite.op (s.realizeClusterAlgebra S ι hι hvar hfr hinv (MulOpposite.unop (barCA _)))
      obtain ⟨b, hb, hb_fix⟩ :=
        ht.unop_apply_eq_self_of_apply_eq_coordinate ι hι hσu hfix j hj_alg hvar hcoords (row k)
      rw [hbar_mut t ht k, s.realizeClusterAlgebra_eq_of_apply_eq S ι hι hvar hfr hinv hb,
        ← MulOpposite.op_unop (j b), hb_fix]
    · refine Subalgebra.mem_map.mpr ⟨⟨_, s.frozen_coordinate_mem_clusterAlgebra S f⟩, ?_, rfl⟩
      apply (Subalgebra.mem_ringHomEqLocus ..).mpr
      change j (s.realizeClusterAlgebra S ι hι hvar hfr hinv _) =
        MulOpposite.op (s.realizeClusterAlgebra S ι hι hvar hfr hinv (MulOpposite.unop (barCA _)))
      obtain ⟨a, ha, ha_fix⟩ := hcoords f.val
      rw [hbar_fr f, s.realizeClusterAlgebra_eq_of_apply_eq S ι hι hvar hfr hinv ha,
        ← MulOpposite.op_unop (j a), ha_fix]
    · refine Subalgebra.mem_map.mpr ⟨⟨_, s.inv_frozen_mem_clusterAlgebra S hf⟩, ?_, rfl⟩
      apply (Subalgebra.mem_ringHomEqLocus ..).mpr
      change j (s.realizeClusterAlgebra S ι hι hvar hfr hinv _) =
        MulOpposite.op (s.realizeClusterAlgebra S ι hι hvar hfr hinv (MulOpposite.unop (barCA _)))
      obtain ⟨a, ha, ha_fix⟩ := hcoords f.val
      obtain ⟨b, hb⟩ := hinv f hf
      rw [hbar_inv f hf, s.realizeClusterAlgebra_eq_of_apply_eq S ι hι hvar hfr hinv hb,
        ← MulOpposite.op_unop (j b),
        j.unop_apply_eq_self_of_apply_eq_unit_inv ι.toRingHom hι ha ha_fix hb]
  obtain ⟨⟨_, _⟩, heq, rfl⟩ := Subalgebra.mem_map.mp (hle x.property)
  exact (Subalgebra.mem_ringHomEqLocus ..).mp heq

end RealizeIntertwine

section DivisionRingBar

variable {𝕂 R I K D : Type*} [CommMonoidWithZero 𝕂] [CommRing R] [IsDomain R] [Fintype I]
  [DecidableEq I] [DivisionRing D] [Algebra R D]
  {c : CoefficientSystem 𝕂 R} {row : K ↪ I} {u : Rˣ}

/-- The canonical bar anti-automorphism on the generated skew field
`s.chart.liftOreLocalization.range` of a seed in a division ring `D`.
It is involutive when `σ` is. -/
noncomputable def skewFieldBarRingEquiv (s : Seed c row u D) (σ : R ≃+* R)
    (hσu : QuantumTorus.BarCondition σ u s.form) :
    s.chart.liftOreLocalization.range ≃+* (s.chart.liftOreLocalization.range)ᵐᵒᵖ :=
  let e := AlgEquiv.ofInjective s.chart.liftOreLocalization (RingHom.injective _)
  e.symm.toRingEquiv.trans
    ((QuantumTorus.oreBarRingEquiv u s.form σ hσu).trans (RingEquiv.op e.toRingEquiv))

/-- The unopped canonical bar map on `s.chart.liftOreLocalization.range`. -/
noncomputable def skewFieldBar (s : Seed c row u D) (σ : R ≃+* R)
    (hσu : QuantumTorus.BarCondition σ u s.form)
    (x : s.chart.liftOreLocalization.range) : s.chart.liftOreLocalization.range :=
  MulOpposite.unop (s.skewFieldBarRingEquiv σ hσu x)

theorem skewFieldBar_def (s : Seed c row u D) (σ : R ≃+* R)
    (hσu : QuantumTorus.BarCondition σ u s.form)
    (x : s.chart.liftOreLocalization.range) :
    s.skewFieldBar σ hσu x = MulOpposite.unop (s.skewFieldBarRingEquiv σ hσu x) :=
  (rfl)

@[simp]
theorem skewFieldBar_one (s : Seed c row u D) (σ : R ≃+* R)
    (hσu : QuantumTorus.BarCondition σ u s.form) :
    s.skewFieldBar σ hσu 1 = 1 :=
  congrArg MulOpposite.unop (s.skewFieldBarRingEquiv σ hσu).map_one

@[simp]
theorem skewFieldBar_zero (s : Seed c row u D) (σ : R ≃+* R)
    (hσu : QuantumTorus.BarCondition σ u s.form) :
    s.skewFieldBar σ hσu 0 = 0 :=
  congrArg MulOpposite.unop (s.skewFieldBarRingEquiv σ hσu).map_zero

@[simp]
theorem skewFieldBar_add (s : Seed c row u D) (σ : R ≃+* R)
    (hσu : QuantumTorus.BarCondition σ u s.form) (x y : s.chart.liftOreLocalization.range) :
    s.skewFieldBar σ hσu (x + y) = s.skewFieldBar σ hσu x + s.skewFieldBar σ hσu y :=
  congrArg MulOpposite.unop ((s.skewFieldBarRingEquiv σ hσu).map_add x y)

@[simp]
theorem skewFieldBar_mul (s : Seed c row u D) (σ : R ≃+* R)
    (hσu : QuantumTorus.BarCondition σ u s.form) (x y : s.chart.liftOreLocalization.range) :
    s.skewFieldBar σ hσu (x * y) = s.skewFieldBar σ hσu y * s.skewFieldBar σ hσu x := by
  simp only [skewFieldBar_def, map_mul, MulOpposite.unop_mul]

@[simp]
theorem skewFieldBarRingEquiv_apply (s : Seed c row u D) (σ : R ≃+* R)
    (hσu : QuantumTorus.BarCondition σ u s.form)
    (x : s.chart.liftOreLocalization.range) :
    s.skewFieldBarRingEquiv σ hσu x = MulOpposite.op (s.skewFieldBar σ hσu x) :=
  (MulOpposite.op_unop _).symm

@[simp]
theorem val_skewFieldBar_liftOreLocalization (s : Seed c row u D) (σ : R ≃+* R)
    (hσu : QuantumTorus.BarCondition σ u s.form)
    (x : OreLocalization (QuantumTorus R (I →₀ ℤ) u s.form)⁰
      (QuantumTorus R (I →₀ ℤ) u s.form)) :
    ((s.skewFieldBar σ hσu ⟨s.chart.liftOreLocalization x,
        s.chart.liftOreLocalization.mem_range_self x⟩ :
        s.chart.liftOreLocalization.range) : D) =
      s.chart.liftOreLocalization (QuantumTorus.oreBar u s.form σ hσu x) := by
  have he : (AlgEquiv.ofInjective s.chart.liftOreLocalization (RingHom.injective _)).symm
      ⟨s.chart.liftOreLocalization x, s.chart.liftOreLocalization.mem_range_self x⟩ = x := by
    apply (AlgEquiv.ofInjective s.chart.liftOreLocalization (RingHom.injective _)).injective
    apply Subtype.ext
    simp [AlgEquiv.apply_symm_apply]
  simp [skewFieldBar, skewFieldBarRingEquiv, he, QuantumTorus.oreBar_def]

private theorem val_skewFieldBar_of_liftOreLocalization_eq (s : Seed c row u D) (σ : R ≃+* R)
    (hσu : QuantumTorus.BarCondition σ u s.form) {x : s.chart.liftOreLocalization.range}
    {y : OreLocalization (QuantumTorus R (I →₀ ℤ) u s.form)⁰
      (QuantumTorus R (I →₀ ℤ) u s.form)} (hy : s.chart.liftOreLocalization y = (x : D)) :
    (s.skewFieldBar σ hσu x : D) =
      s.chart.liftOreLocalization (QuantumTorus.oreBar u s.form σ hσu y) := by
  have hx : x = ⟨s.chart.liftOreLocalization y, s.chart.liftOreLocalization.mem_range_self y⟩ :=
    Subtype.ext hy.symm
  rw [hx, val_skewFieldBar_liftOreLocalization]

private theorem skewFieldBar_skewFieldBar_of_comp (s : Seed c row u D) (σ : R ≃+* R)
    (hσu : QuantumTorus.BarCondition σ u s.form)
    {τ : R ≃+* R} (hτu : QuantumTorus.BarCondition τ u s.form) (hcomp : ∀ r, τ (σ r) = r)
    (x : s.chart.liftOreLocalization.range) :
    s.skewFieldBar τ hτu (s.skewFieldBar σ hσu x) = x := by
  obtain ⟨y, hy⟩ := x.property
  have hy' : s.chart.liftOreLocalization y = (x : D) := hy
  apply Subtype.ext
  rw [s.val_skewFieldBar_of_liftOreLocalization_eq τ hτu
    (s.val_skewFieldBar_of_liftOreLocalization_eq σ hσu hy').symm,
    QuantumTorus.oreBar_oreBar_of_comp hσu hτu hcomp, hy']

/-- The generated skew-field bar squares to the identity when the scalar automorphism does. -/
@[simp]
theorem skewFieldBar_skewFieldBar (s : Seed c row u D) (σ : R ≃+* R)
    (hσu : QuantumTorus.BarCondition σ u s.form)
    (hσ : Function.Involutive σ) (x : s.chart.liftOreLocalization.range) :
    s.skewFieldBar σ hσu (s.skewFieldBar σ hσu x) = x :=
  skewFieldBar_skewFieldBar_of_comp s σ hσu hσu hσ x

theorem skewFieldBarRingEquiv_algebraMap (s : Seed c row u D) (σ : R ≃+* R)
    (hσu : QuantumTorus.BarCondition σ u s.form) (r : R) :
    s.skewFieldBarRingEquiv σ hσu (algebraMap R s.chart.liftOreLocalization.range r) =
      algebraMap R (s.chart.liftOreLocalization.range)ᵐᵒᵖ (σ r) := by
  have hr : algebraMap R s.chart.liftOreLocalization.range r =
      ⟨s.chart.liftOreLocalization (algebraMap R _ r),
        s.chart.liftOreLocalization.mem_range_self _⟩ := Subtype.ext (AlgHom.commutes _ r).symm
  rw [skewFieldBarRingEquiv_apply, hr, MulOpposite.algebraMap_apply]
  apply congrArg MulOpposite.op
  apply Subtype.ext
  rw [val_skewFieldBar_liftOreLocalization, QuantumTorus.oreBar_algebraMap hσu r, AlgHom.commutes]
  simp only [Subalgebra.coe_algebraMap]

@[simp]
theorem skewFieldBar_algebraMap (s : Seed c row u D) (σ : R ≃+* R)
    (hσu : QuantumTorus.BarCondition σ u s.form) (r : R) :
    s.skewFieldBar σ hσu (algebraMap R s.chart.liftOreLocalization.range r) =
      algebraMap R s.chart.liftOreLocalization.range (σ r) := by
  simp only [skewFieldBar_def, skewFieldBarRingEquiv_algebraMap, MulOpposite.algebraMap_apply,
    MulOpposite.unop_op]

/-- The skew-field bar fixes every reachable normalized monomial when the realized exchange
coefficients of all reachable seeds are fixed. -/
theorem Reachable.val_skewFieldBar_monomial [DecidableEq K] {s t : Seed c row u D}
    (h : s.Reachable t) (σ : R ≃+* R)
    (hσu : QuantumTorus.BarCondition σ u s.form)
    (hfix : ∀ w, s.Reachable w → w.IsBarFixed σ.toRingHom) (a : I →₀ ℤ) :
    ((s.skewFieldBar σ hσu ⟨t.chart.monomial a,
        h.monomial_mem_liftOreLocalization_range a⟩ :
        s.chart.liftOreLocalization.range) : D) = t.chart.monomial a := by
  obtain ⟨v, ⟨_, hv, hreach⟩, _⟩ := h.existsUnique_toOreLocalization
  let e := QuantumTorus.oreBarRingEquiv u s.form σ hσu
  let ι := AlgHom.id R (OreLocalization (QuantumTorus R (I →₀ ℤ) u s.form)⁰
    (QuantumTorus R (I →₀ ℤ) u s.form))
  have hfixed w (hw : s.toOreLocalization.Reachable w) : w.IsBarFixed σ.toRingHom := by
    have hp := hw.map s.chart.liftOreLocalization (RingHom.injective _)
    rw [map_toOreLocalization] at hp
    simpa only [isBarFixed_iff, map_state] using hfix _ hp
  have hσu' : QuantumTorus.BarCondition σ.toRingHom u s.toOreLocalization.form := by
    rwa [toOreLocalization_form]
  have hj x : MulOpposite.unop (e.toRingHom x) = QuantumTorus.oreBar u s.form σ hσu x :=
    (QuantumTorus.oreBar_def hσu x).symm
  have hcoords := hreach.unop_apply_eq_self_of_apply_eq_coordinate ι Function.injective_id
    hσu' hfixed e.toRingHom (QuantumTorus.oreBarRingEquiv_algebraMap hσu)
    (fun a _ ↦ ι.mem_range_self a)
    (fun i ↦ ⟨_, rfl, by
      rw [hj]
      change QuantumTorus.oreBar u s.form σ hσu ↑(s.toOreLocalization.chart.monomial _) = _
      rw [s.val_toOreLocalization_monomial, numeratorHom_apply, QuantumTorus.oreBar_oreDiv_one,
        QuantumTorus.bar_monomial (σ := σ.toRingHom) hσu]
      exact (s.val_toOreLocalization_monomial _).symm⟩)
  have hc := hreach.barCondition hσu'
  have hchart : v.chart.mapBar σ hc e.toRingHom e.injective
      (QuantumTorus.oreBarRingEquiv_algebraMap hσu) = v.chart := by
    apply BasedChart.ext_coordinate (Finsupp.basisSingleOne (R := ℤ) (ι := I))
    intro i
    obtain ⟨b, hb, hj⟩ := hcoords i
    change b = _ at hb
    apply Units.ext
    simp only [BasedChart.coordinate_def, Finsupp.coe_basisSingleOne]
    exact (v.chart.val_mapBar_monomial σ hc e.toRingHom _ _ _).trans (hb ▸ hj)
  have hmono := v.chart.val_mapBar_monomial σ hc e.toRingHom e.injective
    (QuantumTorus.oreBarRingEquiv_algebraMap hσu) a
  rw [hchart, hj] at hmono
  have hmv := liftOreLocalization_monomial_of_map_eq hv a
  rw [s.val_skewFieldBar_of_liftOreLocalization_eq σ hσu hmv, ← hmono, hmv]

/-- In a division ring, `skewFieldBar` preserves `s.clusterAlgebra S` when `σ` fixes all
reachable realized exchange coefficients. -/
theorem skewFieldBar_mem_clusterAlgebra [DecidableEq K] (s : Seed c row u D)
    (S : Set {i : I // i ∉ Set.range row}) (σ : R ≃+* R)
    (hσu : QuantumTorus.BarCondition σ u s.form)
    (hfix : ∀ t, s.Reachable t → t.IsBarFixed σ.toRingHom) {x : D} (hx : x ∈ s.clusterAlgebra S) :
    (s.skewFieldBar σ hσu ⟨x, s.clusterAlgebra_le_liftOreLocalization_range S hx⟩ : D) ∈
      s.clusterAlgebra S := by
  let U := s.chart.liftOreLocalization.range
  let f := U.val.toRingHom.op.comp (s.skewFieldBarRingEquiv σ hσu).toRingHom
  let V := (s.clusterAlgebra S).comapOp f (fun r ↦ by
    change (s.skewFieldBar σ hσu (algebraMap R U r) : D) ∈ s.clusterAlgebra S
    rw [skewFieldBar_algebraMap, Subalgebra.coe_algebraMap]
    exact algebraMap_mem _ _)
  have hle : s.clusterAlgebra S ≤ V.map U.val := by
    refine (s.clusterAlgebra_le_iff S _).mpr ⟨fun t ht k ↦ ?_, fun j ↦ ?_, fun j hj ↦ ?_⟩
    · refine ⟨⟨_, ht.monomial_mem_liftOreLocalization_range _⟩, ?_, rfl⟩
      change _ ∈ V
      dsimp only [V]
      rw [Subalgebra.mem_comapOp]
      change (s.skewFieldBar σ hσu ⟨_, _⟩ : D) ∈ s.clusterAlgebra S
      rw [ht.val_skewFieldBar_monomial σ hσu hfix]
      exact s.mutable_coordinate_mem_clusterAlgebra ht S k
    · refine ⟨⟨_, (Reachable.refl s).monomial_mem_liftOreLocalization_range _⟩, ?_, rfl⟩
      change _ ∈ V
      dsimp only [V]
      rw [Subalgebra.mem_comapOp]
      change (s.skewFieldBar σ hσu ⟨_, _⟩ : D) ∈ s.clusterAlgebra S
      rw [(Reachable.refl s).val_skewFieldBar_monomial σ hσu hfix]
      exact s.frozen_coordinate_mem_clusterAlgebra S j
    · have hinv : (((s.chart.monomial (Finsupp.single j.val 1))⁻¹ : Dˣ) : D) =
          (s.chart.monomial (-Finsupp.single j.val 1) : D) :=
        congrArg Units.val (s.chart.monomial_inv s.isAlt _)
      have hm := (Reachable.refl s).monomial_mem_liftOreLocalization_range
        (-Finsupp.single j.val 1)
      have heq : (⟨(((s.chart.monomial (Finsupp.single j.val 1))⁻¹ : Dˣ) : D),
            hinv.symm ▸ hm⟩ : s.chart.liftOreLocalization.range) =
          ⟨(s.chart.monomial (-Finsupp.single j.val 1) : D), hm⟩ := Subtype.ext hinv
      have hi : (((s.chart.monomial (Finsupp.single j.val 1))⁻¹ : Dˣ) : D) ∈ U := hinv.symm ▸ hm
      refine ⟨⟨_, hi⟩, ?_, rfl⟩
      change _ ∈ V
      dsimp only [V]
      rw [Subalgebra.mem_comapOp]
      change (s.skewFieldBar σ hσu ⟨_, _⟩ : D) ∈ s.clusterAlgebra S
      rw [heq, (Reachable.refl s).val_skewFieldBar_monomial σ hσu hfix,
        ← hinv]
      exact s.inv_frozen_mem_clusterAlgebra S hj
  obtain ⟨⟨_, _⟩, hm, rfl⟩ := Subalgebra.mem_map.mp (hle hx)
  exact (Subalgebra.mem_comapOp ..).mp hm

/-- The canonical `σ`-semilinear bar anti-homomorphism on `s.clusterAlgebra S` in a division
ring `D`. -/
noncomputable def clusterAlgebraBarHom [DecidableEq K] (s : Seed c row u D)
    (S : Set {i : I // i ∉ Set.range row}) (σ : R ≃+* R)
    (hσu : QuantumTorus.BarCondition σ u s.form)
    (hfix : ∀ t, s.Reachable t → t.IsBarFixed σ.toRingHom) :
    s.clusterAlgebra S →+* (s.clusterAlgebra S)ᵐᵒᵖ :=
  Subalgebra.restrictOpHom (s.clusterAlgebra S) (s.clusterAlgebra_le_liftOreLocalization_range S)
    (s.skewFieldBarRingEquiv σ hσu).toRingHom
    (fun x ↦ s.skewFieldBar_mem_clusterAlgebra S σ hσu hfix x.property)

/-- The unopped canonical bar map on `s.clusterAlgebra S` in a division ring `D`. -/
noncomputable def clusterAlgebraBar [DecidableEq K] (s : Seed c row u D)
    (S : Set {i : I // i ∉ Set.range row}) (σ : R ≃+* R)
    (hσu : QuantumTorus.BarCondition σ u s.form)
    (hfix : ∀ t, s.Reachable t → t.IsBarFixed σ.toRingHom)
    (x : s.clusterAlgebra S) : s.clusterAlgebra S :=
  MulOpposite.unop (s.clusterAlgebraBarHom S σ hσu hfix x)

@[simp]
theorem val_clusterAlgebraBar [DecidableEq K] (s : Seed c row u D)
    (S : Set {i : I // i ∉ Set.range row}) (σ : R ≃+* R)
    (hσu : QuantumTorus.BarCondition σ u s.form)
    (hfix : ∀ t, s.Reachable t → t.IsBarFixed σ.toRingHom) (x : s.clusterAlgebra S) :
    ((s.clusterAlgebraBar S σ hσu hfix x : s.clusterAlgebra S) : D) =
      (s.skewFieldBar σ hσu
        ⟨x.val, s.clusterAlgebra_le_liftOreLocalization_range S x.property⟩ : D) :=
  Subalgebra.val_unop_restrictOpHom _ _ _ _ x

@[simp]
theorem clusterAlgebraBar_one [DecidableEq K] (s : Seed c row u D)
    (S : Set {i : I // i ∉ Set.range row}) (σ : R ≃+* R)
    (hσu : QuantumTorus.BarCondition σ u s.form)
    (hfix : ∀ t, s.Reachable t → t.IsBarFixed σ.toRingHom) :
    s.clusterAlgebraBar S σ hσu hfix 1 = 1 :=
  congrArg MulOpposite.unop (s.clusterAlgebraBarHom S σ hσu hfix).map_one

@[simp]
theorem clusterAlgebraBar_zero [DecidableEq K] (s : Seed c row u D)
    (S : Set {i : I // i ∉ Set.range row}) (σ : R ≃+* R)
    (hσu : QuantumTorus.BarCondition σ u s.form)
    (hfix : ∀ t, s.Reachable t → t.IsBarFixed σ.toRingHom) :
    s.clusterAlgebraBar S σ hσu hfix 0 = 0 :=
  congrArg MulOpposite.unop (s.clusterAlgebraBarHom S σ hσu hfix).map_zero

@[simp]
theorem clusterAlgebraBar_add [DecidableEq K] (s : Seed c row u D)
    (S : Set {i : I // i ∉ Set.range row}) (σ : R ≃+* R)
    (hσu : QuantumTorus.BarCondition σ u s.form)
    (hfix : ∀ t, s.Reachable t → t.IsBarFixed σ.toRingHom)
    (x y : s.clusterAlgebra S) :
    s.clusterAlgebraBar S σ hσu hfix (x + y) =
      s.clusterAlgebraBar S σ hσu hfix x +
        s.clusterAlgebraBar S σ hσu hfix y :=
  congrArg MulOpposite.unop
    ((s.clusterAlgebraBarHom S σ hσu hfix).map_add x y)

@[simp]
theorem clusterAlgebraBar_mul [DecidableEq K] (s : Seed c row u D)
    (S : Set {i : I // i ∉ Set.range row}) (σ : R ≃+* R)
    (hσu : QuantumTorus.BarCondition σ u s.form)
    (hfix : ∀ t, s.Reachable t → t.IsBarFixed σ.toRingHom)
    (x y : s.clusterAlgebra S) :
    s.clusterAlgebraBar S σ hσu hfix (x * y) =
      s.clusterAlgebraBar S σ hσu hfix y *
        s.clusterAlgebraBar S σ hσu hfix x := by
  simp only [clusterAlgebraBar, map_mul, MulOpposite.unop_mul]

@[simp]
theorem clusterAlgebraBar_algebraMap [DecidableEq K] (s : Seed c row u D)
    (S : Set {i : I // i ∉ Set.range row}) (σ : R ≃+* R)
    (hσu : QuantumTorus.BarCondition σ u s.form)
    (hfix : ∀ t, s.Reachable t → t.IsBarFixed σ.toRingHom)
    (r : R) :
    s.clusterAlgebraBar S σ hσu hfix
        (algebraMap R (s.clusterAlgebra S) r) =
      algebraMap R (s.clusterAlgebra S) (σ r) := by
  apply Subtype.ext
  rw [val_clusterAlgebraBar]
  exact congrArg Subtype.val (s.skewFieldBar_algebraMap σ hσu r)

@[simp]
theorem clusterAlgebraBarHom_algebraMap [DecidableEq K] (s : Seed c row u D)
    (S : Set {i : I // i ∉ Set.range row}) (σ : R ≃+* R)
    (hσu : QuantumTorus.BarCondition σ u s.form)
    (hfix : ∀ t, s.Reachable t → t.IsBarFixed σ.toRingHom)
    (r : R) :
    s.clusterAlgebraBarHom S σ hσu hfix
        (algebraMap R (s.clusterAlgebra S) r) =
      algebraMap R (s.clusterAlgebra S)ᵐᵒᵖ (σ r) := by
  apply MulOpposite.unop_injective
  rw [MulOpposite.algebraMap_apply, MulOpposite.unop_op]
  exact s.clusterAlgebraBar_algebraMap S σ hσu hfix r

/-- The cluster algebra bar fixes every reachable normalized monomial in its domain. -/
theorem Reachable.val_clusterAlgebraBar_monomial [DecidableEq K] {s t : Seed c row u D}
    (ht : s.Reachable t) (S : Set {i : I // i ∉ Set.range row}) (σ : R ≃+* R)
    (hσu : QuantumTorus.BarCondition σ u s.form)
    (hfix : ∀ t, s.Reachable t → t.IsBarFixed σ.toRingHom) {a : I →₀ ℤ}
    (ha : (t.chart.monomial a : D) ∈ s.clusterAlgebra S) :
    ((s.clusterAlgebraBar S σ hσu hfix
        ⟨t.chart.monomial a, ha⟩ : s.clusterAlgebra S) : D) = t.chart.monomial a := by
  rw [val_clusterAlgebraBar]
  exact ht.val_skewFieldBar_monomial σ hσu hfix a

/-- Whenever `σ` is involutive, `s.clusterAlgebraBar` is an involution on `s.clusterAlgebra S`. -/
@[simp]
theorem clusterAlgebraBar_clusterAlgebraBar [DecidableEq K] (s : Seed c row u D)
    (S : Set {i : I // i ∉ Set.range row}) (σ : R ≃+* R)
    (hσu : QuantumTorus.BarCondition σ u s.form)
    (hfix : ∀ t, s.Reachable t → t.IsBarFixed σ.toRingHom) (hσ : Function.Involutive σ)
    (x : s.clusterAlgebra S) :
    s.clusterAlgebraBar S σ hσu hfix
      (s.clusterAlgebraBar S σ hσu hfix x) = x :=
  let f := (s.skewFieldBarRingEquiv σ hσu).toRingHom
  let hf (y : s.clusterAlgebra S) :=
    s.skewFieldBar_mem_clusterAlgebra S σ hσu hfix y.property
  Subalgebra.restrictOpHom_leftInverse (s.clusterAlgebra S)
    (s.clusterAlgebra_le_liftOreLocalization_range S) f f hf hf
    (s.skewFieldBar_skewFieldBar σ hσu hσ) x

/-- The bar for a compatible scalar automorphism is an anti-automorphism of the cluster
algebra in a division ring when the reachable exchange coefficients are fixed. -/
noncomputable def clusterAlgebraBarRingEquiv [DecidableEq K] (s : Seed c row u D)
    (S : Set {i : I // i ∉ Set.range row}) (σ : R ≃+* R)
    (hσu : QuantumTorus.BarCondition σ u s.form)
    (hfix : ∀ t, s.Reachable t → t.IsBarFixed σ.toRingHom) :
    s.clusterAlgebra S ≃+* (s.clusterAlgebra S)ᵐᵒᵖ :=
  let hτu := QuantumTorus.barCondition_symm hσu
  let hfix' : ∀ t, s.Reachable t → t.IsBarFixed σ.symm.toRingHom :=
    fun t ht ↦ (isBarFixed_iff t _).mpr fun k l ↦
      σ.symm_apply_eq.mpr (((isBarFixed_iff t _).mp (hfix t ht) k l).symm)
  Subalgebra.restrictOpEquiv (s.clusterAlgebra S) (s.clusterAlgebra_le_liftOreLocalization_range S)
    (s.skewFieldBarRingEquiv σ hσu).toRingHom (s.skewFieldBarRingEquiv σ.symm hτu).toRingHom
    (fun x ↦ s.skewFieldBar_mem_clusterAlgebra S σ hσu hfix x.property)
    (fun x ↦ s.skewFieldBar_mem_clusterAlgebra S σ.symm hτu hfix' x.property)
    (skewFieldBar_skewFieldBar_of_comp s σ hσu hτu σ.symm_apply_apply)
    (skewFieldBar_skewFieldBar_of_comp s σ.symm hτu hσu σ.apply_symm_apply)

@[simp]
theorem clusterAlgebraBarRingEquiv_apply [DecidableEq K] (s : Seed c row u D)
    (S : Set {i : I // i ∉ Set.range row}) (σ : R ≃+* R)
    (hσu : QuantumTorus.BarCondition σ u s.form)
    (hfix : ∀ t, s.Reachable t → t.IsBarFixed σ.toRingHom) (x : s.clusterAlgebra S) :
    s.clusterAlgebraBarRingEquiv S σ hσu hfix x =
      MulOpposite.op (s.clusterAlgebraBar S σ hσu hfix x) :=
  (Subalgebra.restrictOpEquiv_apply ..).trans (MulOpposite.op_unop _).symm

/-- Every normalized cluster monomial is fixed by `s.clusterAlgebraBar`. -/
theorem val_clusterAlgebraBar_of_mem_clusterMonomials [DecidableEq K] (s : Seed c row u D)
    (S : Set {i : I // i ∉ Set.range row}) (σ : R ≃+* R)
    (hσu : QuantumTorus.BarCondition σ u s.form)
    (hfix : ∀ t, s.Reachable t → t.IsBarFixed σ.toRingHom) {v : D} (hv : v ∈ s.clusterMonomials) :
    ((s.clusterAlgebraBar S σ hσu hfix
        ⟨v, s.clusterMonomials_subset_clusterAlgebra S hv⟩ : s.clusterAlgebra S) : D) = v := by
  obtain ⟨t, ht, a, _, _, rfl⟩ := (s.mem_clusterMonomials_iff).mp hv
  exact ht.val_clusterAlgebraBar_monomial S σ hσu hfix _

/-- On `s.chart.eval.range`, `skewFieldBar` agrees with `s.chart.bar`. -/
theorem val_skewFieldBar_eq_chart_bar (s : Seed c row u D) (σ : R ≃+* R)
    (hσu : QuantumTorus.BarCondition σ u s.form)
    {x : D} (hx : x ∈ s.chart.eval.range) :
    ((s.skewFieldBar σ hσu ⟨x, s.chart.eval_range_le_liftOreLocalization_range hx⟩ :
        s.chart.liftOreLocalization.range) : D) =
      (s.chart.bar σ.toRingHom hσu ⟨x, hx⟩ : D) := by
  obtain ⟨f, hf⟩ := hx
  have hf' : s.chart.eval f = x := hf
  have hlift := (s.chart.liftOreLocalization_numeratorHom f).trans hf'
  rw [s.val_skewFieldBar_of_liftOreLocalization_eq σ hσu hlift,
    numeratorHom_apply, QuantumTorus.oreBar_oreDiv_one, ← numeratorHom_apply,
    s.chart.liftOreLocalization_numeratorHom,
    s.chart.val_bar_of_eval_eq (σ := σ.toRingHom) hσu hf']

/-- On `s.chartAlgebra S`, `skewFieldBar` agrees with `s.chartBar`. -/
theorem val_skewFieldBar_eq_chartBar (s : Seed c row u D)
    (S : Set {i : I // i ∉ Set.range row}) (σ : R ≃+* R)
    (hσu : QuantumTorus.BarCondition σ u s.form)
    {x : D} (hx : x ∈ s.chartAlgebra S) :
    ((s.skewFieldBar σ hσu ⟨x, s.chart.eval_range_le_liftOreLocalization_range
        (s.chartAlgebra_le_range S hx)⟩ : s.chart.liftOreLocalization.range) : D) =
      (s.chartBar S σ.toRingHom hσu ⟨x, hx⟩ : D) :=
  (s.val_skewFieldBar_eq_chart_bar σ hσu (s.chartAlgebra_le_range S hx)).trans
    (s.val_chartBar S hσu ⟨x, hx⟩).symm

end DivisionRingBar

section OrdinaryQuantum

variable {I K D : Type*} [Fintype I] [DecidableEq I] [Semiring D]
  [Algebra (LaurentPolynomial ℤ) D] {row : K ↪ I}

/-- Every ordinary quantum seed has `invert`-fixed binary exchange coefficients. -/
theorem IsOrdinaryQuantum.isBarFixed {s : Seed (CoefficientSystem.trivial (LaurentPolynomial ℤ))
      row (LaurentPolynomial.genericUnit ℤ) D} (hs : s.IsOrdinaryQuantum) :
    s.IsBarFixed (LaurentPolynomial.invert (R := ℤ)).toRingHom :=
  IsBarFixed.of_isBinary (isOrdinaryQuantum_iff.mp hs).1 _

/-- Every reachable seed from an ordinary quantum seed has `invert`-fixed exchange coefficients. -/
theorem IsOrdinaryQuantum.reachable_isBarFixed [DecidableEq K]
    {s t : Seed (CoefficientSystem.trivial (LaurentPolynomial ℤ)) row
      (LaurentPolynomial.genericUnit ℤ) D} (hs : s.IsOrdinaryQuantum) (ht : s.Reachable t) :
    t.IsBarFixed (LaurentPolynomial.invert (R := ℤ)).toRingHom :=
  (ht.induction_on (motive := fun t' ↦ t'.IsOrdinaryQuantum) hs
    fun _ _ _ _ hm ih ↦ ih.mutation hm).isBarFixed

/-- The canonical involutive `ℤ[v; v⁻¹]`-semilinear bar anti-automorphism on the upper cluster
algebra of an ordinary quantum seed. -/
noncomputable def IsOrdinaryQuantum.upperClusterAlgebraBarRingEquiv [DecidableEq K]
    {s : Seed (CoefficientSystem.trivial (LaurentPolynomial ℤ)) row
      (LaurentPolynomial.genericUnit ℤ) D} (hs : s.IsOrdinaryQuantum)
    (S : Set {i : I // i ∉ Set.range row}) :
    s.upperClusterAlgebra S ≃+* (s.upperClusterAlgebra S)ᵐᵒᵖ :=
  s.upperClusterAlgebraBarRingEquiv S (LaurentPolynomial.invert (R := ℤ)).toRingEquiv
    (QuantumTorus.barCondition_invert_genericUnit s.isAlt)
    (fun _ ht ↦ hs.reachable_isBarFixed ht)

/-- In a division ring `B`, an ordinary quantum seed carries a canonical involutive bar
anti-automorphism on `s.clusterAlgebra S` fixing every normalized cluster monomial. -/
noncomputable def IsOrdinaryQuantum.clusterAlgebraBarRingEquiv [DecidableEq K] {B : Type*}
    [DivisionRing B] [Algebra (LaurentPolynomial ℤ) B]
    {s : Seed (CoefficientSystem.trivial (LaurentPolynomial ℤ)) row
      (LaurentPolynomial.genericUnit ℤ) B} (hs : s.IsOrdinaryQuantum)
    (S : Set {i : I // i ∉ Set.range row}) :
    s.clusterAlgebra S ≃+* (s.clusterAlgebra S)ᵐᵒᵖ :=
  s.clusterAlgebraBarRingEquiv S (LaurentPolynomial.invert (R := ℤ)).toRingEquiv
    (QuantumTorus.barCondition_invert_genericUnit s.isAlt)
    (fun _ ht ↦ hs.reachable_isBarFixed ht)

@[simp]
theorem IsOrdinaryQuantum.upperClusterAlgebraBarRingEquiv_apply [DecidableEq K]
    {s : Seed (CoefficientSystem.trivial (LaurentPolynomial ℤ)) row
      (LaurentPolynomial.genericUnit ℤ) D} (hs : s.IsOrdinaryQuantum)
    (S : Set {i : I // i ∉ Set.range row}) (x : s.upperClusterAlgebra S) :
    hs.upperClusterAlgebraBarRingEquiv S x =
      MulOpposite.op (s.upperClusterAlgebraBar S (LaurentPolynomial.invert (R := ℤ)).toRingHom
        (QuantumTorus.barCondition_invert_genericUnit s.isAlt)
        (fun _ ht ↦ hs.reachable_isBarFixed ht) x) :=
  Seed.upperClusterAlgebraBarRingEquiv_apply ..

@[simp]
theorem IsOrdinaryQuantum.clusterAlgebraBarRingEquiv_apply [DecidableEq K] {B : Type*}
    [DivisionRing B] [Algebra (LaurentPolynomial ℤ) B]
    {s : Seed (CoefficientSystem.trivial (LaurentPolynomial ℤ)) row
      (LaurentPolynomial.genericUnit ℤ) B} (hs : s.IsOrdinaryQuantum)
    (S : Set {i : I // i ∉ Set.range row}) (x : s.clusterAlgebra S) :
    hs.clusterAlgebraBarRingEquiv S x =
      MulOpposite.op (s.clusterAlgebraBar S (LaurentPolynomial.invert (R := ℤ)).toRingEquiv
        (QuantumTorus.barCondition_invert_genericUnit s.isAlt)
        (fun _ ht ↦ hs.reachable_isBarFixed ht) x) :=
  Seed.clusterAlgebraBarRingEquiv_apply ..

end OrdinaryQuantum

end TauCeti.Seed
