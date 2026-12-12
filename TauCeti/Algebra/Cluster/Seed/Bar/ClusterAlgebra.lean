/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.BasedChart.Bar.OreLocalization
public import TauCeti.Algebra.Cluster.Seed.Bar.Basic
public import TauCeti.Algebra.Cluster.Seed.OreLocalization
public import TauCeti.Algebra.Cluster.Seed.Quantum

/-!
# Bar involutions on quantum cluster algebras in division rings

In a division ring containing a seed, the canonical skew-field bar restricts to
`s.clusterAlgebra S` when the scalar automorphism is bar-compatible and fixes the realized
exchange coefficients along every mutation path. The restricted bar fixes every cluster
monomial relative to `S` and is involutive when the scalar automorphism is involutive.
The realization homomorphism intertwines a supplied bar fixing the cluster algebra generators
with a compatible anti-homomorphism fixing the initial coordinate preimages, under reachable
coefficient fixedness. The upper cluster algebra and cluster algebra bars specialize to
ordinary quantum seeds over `ℤ[v; v⁻¹]` with `σ(v) = v⁻¹`.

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
    rw [map_mul, hb', hcoords_eq (row k), h.coordinate_eq]
    exact t.chart.subalgebra_nonneg_le_adjoin_coordinates t.isAlt
      (t.exchangeElement_mul_monomial_mem_subalgebra k
        (fun l _ ↦ t.state.exchangeExponent_add_single_nonneg k l))
  have he : (Algebra.adjoin R (Set.range coords)).map ι =
      Algebra.adjoin R (Set.range fun i : I ↦ (t.chart.monomial (Finsupp.single i 1) : B)) := by
    rw [AlgHom.map_adjoin, ← Set.range_comp]
    exact congrArg (fun g : I → B ↦ Algebra.adjoin R (Set.range g)) (funext hcoords_eq)
  rw [← he] at hprod_mem
  obtain ⟨y, hy, hy_eq⟩ := hprod_mem
  obtain ⟨hxr, heq⟩ := t.chart.unop_apply_eq_bar_on_adjoin ι hσu j hj_alg hcoords_eq hcoords_fix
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
with `σ`-fixed coefficients at `k`, `j` fixes preimages of every coordinate of `t'`, provided
the exchanged coordinate lies in `ι.range`. -/
theorem IsMutation.exists_apply_eq_coordinate_and_unop_apply_eq_self [DecidableEq K]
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
coordinate provided all cluster variables lie in `ι.range` and `j` fixes preimages of
the initial coordinates. -/
theorem Reachable.exists_apply_eq_coordinate_and_unop_apply_eq_self [DecidableEq K]
    {s t : Seed c row u B} (h : s.Reachable t) (ι : A →ₐ[R] B) (hι : Function.Injective ι)
    {σ : R →+* R} (hσu : QuantumTorus.BarCondition σ u s.form)
    (hfix : ∀ t', s.Reachable t' → t'.HasBarFixedScalarCoefficients σ)
    (j : A →+* Aᵐᵒᵖ) (hj_alg : ∀ r, j (algebraMap R A r) = algebraMap R Aᵐᵒᵖ (σ r))
    (hvar : s.clusterVariables ⊆ ι.range)
    (hcoords : ∀ i : I, ∃ a : A,
      ι a = s.chart.monomial (Finsupp.single i 1) ∧ MulOpposite.unop (j a) = a) :
    ∀ i : I, ∃ b : A,
      ι b = t.chart.monomial (Finsupp.single i 1) ∧ MulOpposite.unop (j b) = b := by
  refine h.induction_on (motive := fun t' ↦ ∀ _ht' : s.Reachable t', ∀ i : I, ∃ b : A,
      ι b = t'.chart.monomial (Finsupp.single i 1) ∧ MulOpposite.unop (j b) = b)
    (fun _ ↦ hcoords) (fun a b k hsa hab ih hsb ↦ ?_) h
  exact hab.exists_apply_eq_coordinate_and_unop_apply_eq_self ι hι (hsa.barCondition hσu)
    ((hasBarFixedScalarCoefficients_iff a σ).mp (hfix a hsa) k) j hj_alg (ih hsa)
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
  (f.eqLocusSubalgebra g (fun r ↦ by
    simp only [f, g, RingHom.comp_apply, RingHom.op_apply_apply, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, ρ.commutes, hj_alg, hbar_alg, MulOpposite.algebraMap_apply,
      MulOpposite.unop_op])).map U.val

/-- Any realization homomorphism `s.realizeClusterAlgebra` intertwines any `σ`-semilinear
anti-homomorphism `barCA` on `s.clusterAlgebra S` fixing reachable mutable and initial frozen
coordinates with any `σ`-semilinear anti-homomorphism `j : A →+* Aᵐᵒᵖ` fixing the initial
coordinate preimages, provided `σ` is bar-compatible and fixes the realized exchange
coefficients of every reachable seed. -/
theorem realizeClusterAlgebra_intertwine_bar [DecidableEq K] (s : Seed c row u B)
    (S : Set {i : I // i ∉ Set.range row}) (ι : A →ₐ[R] B) (hι : Function.Injective ι)
    (hvar : s.clusterVariables ⊆ ι.range)
    (hinv : ∀ f ∈ S, (((s.chart.monomial (Finsupp.single f.val 1))⁻¹ : Bˣ) : B) ∈ ι.range)
    {σ : R →+* R} (hσu : QuantumTorus.BarCondition σ u s.form)
    (hfix : ∀ t, s.Reachable t → t.HasBarFixedScalarCoefficients σ)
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
    (x : s.clusterAlgebra S) :
    let hfr := fun f : {i : I // i ∉ Set.range row} ↦
      (hcoords f.val).imp fun _ h ↦ h.1
    j (s.realizeClusterAlgebra S ι hι hvar hfr hinv x) =
      MulOpposite.op
        (s.realizeClusterAlgebra S ι hι hvar hfr hinv (MulOpposite.unop (barCA x))) := by
  dsimp only
  have hfr (f : {i : I // i ∉ Set.range row}) :
      (s.chart.monomial (Finsupp.single f.val 1) : B) ∈ ι.range :=
    (hcoords f.val).imp fun _ h ↦ h.1
  have mem_equalizer (y : s.clusterAlgebra S) {b : A} (hb : ι b = (y : B))
      (hb_fix : MulOpposite.unop (j b) = b) (hy_fix : MulOpposite.unop (barCA y) = y) :
      (y : B) ∈ realizeIntertwineSubalgebra s S ι hι hvar hfr hinv j hj_alg barCA hbar_alg := by
    rw [realizeIntertwineSubalgebra]
    refine Subalgebra.mem_map.mpr ⟨y, (RingHom.mem_eqLocusSubalgebra ..).mpr ?_, rfl⟩
    have hρ := s.realizeClusterAlgebra_eq_of_apply_eq S ι hι hvar hfr hinv hb
    simpa only [RingHom.comp_apply, RingHom.op_apply_apply, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, hy_fix, hρ, MulOpposite.op_unop] using congrArg MulOpposite.op hb_fix
  have hle : s.clusterAlgebra S ≤
      realizeIntertwineSubalgebra s S ι hι hvar hfr hinv j hj_alg barCA hbar_alg := by
    refine (s.clusterAlgebra_le_iff S _).mpr ⟨fun t ht k ↦ ?_, fun f ↦ ?_, fun f hf ↦ ?_⟩
    · obtain ⟨b, hb, hb_fix⟩ :=
        ht.exists_apply_eq_coordinate_and_unop_apply_eq_self ι hι hσu hfix j hj_alg hvar hcoords
          (row k)
      exact mem_equalizer ⟨_, s.mutable_coordinate_mem_clusterAlgebra ht S k⟩
        hb hb_fix (hbar_mut t ht k)
    · obtain ⟨a, ha, ha_fix⟩ := hcoords f.val
      exact mem_equalizer ⟨_, s.frozen_coordinate_mem_clusterAlgebra S f⟩ ha ha_fix (hbar_fr f)
    · obtain ⟨a, ha, ha_fix⟩ := hcoords f.val
      obtain ⟨b, hb⟩ := hinv f hf
      have hbar_inv :
          MulOpposite.unop (barCA ⟨_, s.inv_frozen_mem_clusterAlgebra S hf⟩) =
            ⟨_, s.inv_frozen_mem_clusterAlgebra S hf⟩ :=
        barCA.unop_apply_eq_self_of_apply_eq_unit_inv (s.clusterAlgebra S).val.toRingHom
          Subtype.val_injective rfl (hbar_fr f) rfl
      exact mem_equalizer ⟨_, s.inv_frozen_mem_clusterAlgebra S hf⟩ hb
        (j.unop_apply_eq_self_of_apply_eq_unit_inv ι.toRingHom hι ha ha_fix hb) hbar_inv
  obtain ⟨⟨_, _⟩, heq, rfl⟩ := Subalgebra.mem_map.mp (hle x.property)
  exact (RingHom.mem_eqLocusSubalgebra ..).mp heq

end RealizeIntertwine

section DivisionRingBar

variable {𝕂 R I K D : Type*} [CommMonoidWithZero 𝕂] [CommRing R] [IsDomain R] [Fintype I]
  [DecidableEq I] [DivisionRing D] [Algebra R D]
  {c : CoefficientSystem 𝕂 R} {row : K ↪ I} {u : Rˣ}

/-- The skew-field bar fixes every reachable normalized monomial when the realized exchange
coefficients of all reachable seeds are fixed. -/
theorem Reachable.val_skewFieldBar_monomial [DecidableEq K] {s t : Seed c row u D}
    (h : s.Reachable t) (σ : R ≃+* R)
    (hσu : QuantumTorus.BarCondition σ u s.form)
    (hfix : ∀ w, s.Reachable w → w.HasBarFixedScalarCoefficients σ.toRingHom) (a : I →₀ ℤ) :
    ((s.chart.skewFieldBar σ hσu ⟨t.chart.monomial a,
        h.monomial_mem_liftOreLocalization_range a⟩ :
        s.chart.liftOreLocalization.range) : D) = t.chart.monomial a := by
  obtain ⟨v, ⟨_, hv, hreach⟩, _⟩ := h.existsUnique_toOreLocalization
  let e := QuantumTorus.oreBarRingEquiv u s.form σ hσu
  let ι := AlgHom.id R (OreLocalization (QuantumTorus R (I →₀ ℤ) u s.form)⁰
    (QuantumTorus R (I →₀ ℤ) u s.form))
  have hfixed w (hw : s.toOreLocalization.Reachable w) :
      w.HasBarFixedScalarCoefficients σ.toRingHom := by
    have hp := hw.map s.chart.liftOreLocalization (RingHom.injective _)
    rw [map_toOreLocalization] at hp
    simpa only [hasBarFixedScalarCoefficients_iff, map_state] using hfix _ hp
  have hσu' : QuantumTorus.BarCondition σ.toRingHom u s.toOreLocalization.form := by
    rwa [toOreLocalization_form]
  have hj x : MulOpposite.unop (e.toRingHom x) = QuantumTorus.oreBar u s.form σ hσu x :=
    (QuantumTorus.oreBar_def hσu x).symm
  have hcoords := hreach.exists_apply_eq_coordinate_and_unop_apply_eq_self ι Function.injective_id
    hσu' hfixed e.toRingHom (QuantumTorus.oreBarRingEquiv_algebraMap hσu)
    (fun a _ ↦ ι.mem_range_self a)
    (fun i ↦ ⟨_, rfl, by
      simp only [hj, s.val_toOreLocalization_monomial, numeratorHom_apply,
        QuantumTorus.oreBar_oreDiv_one]
      rw [QuantumTorus.bar_monomial (σ := σ.toRingHom) hσu]⟩)
  have hc := hreach.barCondition hσu'
  have hchart : v.chart.mapBar σ hc e.toRingHom e.injective
      (QuantumTorus.oreBarRingEquiv_algebraMap hσu) = v.chart := by
    apply BasedChart.ext_coordinate (Finsupp.basisSingleOne (R := ℤ) (ι := I))
    intro i
    obtain ⟨b, hb, hj⟩ := hcoords i
    simp only [ι, AlgHom.id_apply] at hb
    apply Units.ext
    simp only [BasedChart.coordinate_def, Finsupp.coe_basisSingleOne]
    exact (v.chart.val_mapBar_monomial σ hc e.toRingHom _ _ _).trans (hb ▸ hj)
  have hmono := v.chart.val_mapBar_monomial σ hc e.toRingHom e.injective
    (QuantumTorus.oreBarRingEquiv_algebraMap hσu) a
  rw [hchart, hj] at hmono
  have hmv := liftOreLocalization_monomial_of_map_eq hv a
  rw [s.chart.val_skewFieldBar_of_liftOreLocalization_eq σ hσu hmv, ← hmono, hmv]

section ClusterAlgebraBar

variable [DecidableEq K] (s : Seed c row u D)
  (S : Set {i : I // i ∉ Set.range row}) (σ : R ≃+* R)
  (hσu : QuantumTorus.BarCondition σ u s.form)
  (hfix : ∀ t, s.Reachable t → t.HasBarFixedScalarCoefficients σ.toRingHom)

include hfix in
/-- In a division ring, `skewFieldBar` preserves `s.clusterAlgebra S` when `σ` fixes all
reachable realized exchange coefficients. -/
theorem skewFieldBar_mem_clusterAlgebra {x : D} (hx : x ∈ s.clusterAlgebra S) :
    (s.chart.skewFieldBar σ hσu ⟨x, s.clusterAlgebra_le_liftOreLocalization_range S hx⟩ : D) ∈
      s.clusterAlgebra S := by
  rw [BasedChart.skewFieldBar_def, ← RingEquiv.coe_toRingHom]
  refine s.unop_apply_mem_clusterAlgebra_of_fixes_monomials S
    (s.clusterAlgebra_le_liftOreLocalization_range S)
    (s.chart.skewFieldBarRingEquiv σ hσu).toRingHom (fun r ↦ ?_) (fun t ht a _ ↦ ?_) hx
  · rw [RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, ← BasedChart.skewFieldBar_def,
      BasedChart.skewFieldBar_algebraMap, Subalgebra.coe_algebraMap]
    exact algebraMap_mem _ _
  · simpa only [RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, ← BasedChart.skewFieldBar_def]
      using ht.val_skewFieldBar_monomial σ hσu hfix a

include hfix in
private theorem skewFieldBar_preserves_clusterAlgebra (x : s.clusterAlgebra S) :
    (MulOpposite.unop ((s.chart.skewFieldBarRingEquiv σ hσu).toRingHom
      (Subalgebra.inclusion (s.clusterAlgebra_le_liftOreLocalization_range S) x))).val ∈
        s.clusterAlgebra S := by
  obtain ⟨x, hx⟩ := x
  simpa only [Subalgebra.inclusion_mk, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    ← BasedChart.skewFieldBar_def] using s.skewFieldBar_mem_clusterAlgebra S σ hσu hfix hx

/-- The canonical `σ`-semilinear bar anti-homomorphism on `s.clusterAlgebra S` in a division
ring `D`. -/
noncomputable def clusterAlgebraBarHom :
    s.clusterAlgebra S →+* (s.clusterAlgebra S)ᵐᵒᵖ :=
  Subalgebra.restrictOpHom (s.clusterAlgebra S) (s.clusterAlgebra_le_liftOreLocalization_range S)
    (s.chart.skewFieldBarRingEquiv σ hσu).toRingHom
    (skewFieldBar_preserves_clusterAlgebra s S σ hσu hfix)

/-- The unopped canonical bar map on `s.clusterAlgebra S` in a division ring `D`. -/
noncomputable def clusterAlgebraBar (x : s.clusterAlgebra S) : s.clusterAlgebra S :=
  MulOpposite.unop (s.clusterAlgebraBarHom S σ hσu hfix x)

/-- The cluster algebra bar is the restriction of the generated skew-field bar. -/
@[simp]
theorem val_clusterAlgebraBar (x : s.clusterAlgebra S) :
    ((s.clusterAlgebraBar S σ hσu hfix x : s.clusterAlgebra S) : D) =
      (s.chart.skewFieldBar σ hσu
        ⟨x.val, s.clusterAlgebra_le_liftOreLocalization_range S x.property⟩ : D) := by
  obtain ⟨x, hx⟩ := x
  simpa only [clusterAlgebraBar, clusterAlgebraBarHom, Subalgebra.inclusion_mk,
    RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, ← BasedChart.skewFieldBar_def] using
    Subalgebra.val_unop_restrictOpHom (s.clusterAlgebra S)
      (s.clusterAlgebra_le_liftOreLocalization_range S)
      (s.chart.skewFieldBarRingEquiv σ hσu).toRingHom
      (skewFieldBar_preserves_clusterAlgebra s S σ hσu hfix) ⟨x, hx⟩

@[simp]
theorem clusterAlgebraBar_one :
    s.clusterAlgebraBar S σ hσu hfix 1 = 1 :=
  congrArg MulOpposite.unop (s.clusterAlgebraBarHom S σ hσu hfix).map_one

@[simp]
theorem clusterAlgebraBar_zero :
    s.clusterAlgebraBar S σ hσu hfix 0 = 0 :=
  congrArg MulOpposite.unop (s.clusterAlgebraBarHom S σ hσu hfix).map_zero

@[simp]
theorem clusterAlgebraBar_add (x y : s.clusterAlgebra S) :
    s.clusterAlgebraBar S σ hσu hfix (x + y) =
      s.clusterAlgebraBar S σ hσu hfix x +
        s.clusterAlgebraBar S σ hσu hfix y :=
  congrArg MulOpposite.unop
    ((s.clusterAlgebraBarHom S σ hσu hfix).map_add x y)

@[simp]
theorem clusterAlgebraBar_mul (x y : s.clusterAlgebra S) :
    s.clusterAlgebraBar S σ hσu hfix (x * y) =
      s.clusterAlgebraBar S σ hσu hfix y *
        s.clusterAlgebraBar S σ hσu hfix x := by
  simp only [clusterAlgebraBar, map_mul, MulOpposite.unop_mul]

@[simp]
theorem clusterAlgebraBar_algebraMap (r : R) :
    s.clusterAlgebraBar S σ hσu hfix
        (algebraMap R (s.clusterAlgebra S) r) =
      algebraMap R (s.clusterAlgebra S) (σ r) := by
  apply Subtype.ext
  rw [val_clusterAlgebraBar]
  exact congrArg Subtype.val (s.chart.skewFieldBar_algebraMap σ hσu r)

@[simp]
theorem clusterAlgebraBar_smul (r : R) (x : s.clusterAlgebra S) :
    s.clusterAlgebraBar S σ hσu hfix (r • x) = σ r • s.clusterAlgebraBar S σ hσu hfix x := by
  rw [Algebra.smul_def, clusterAlgebraBar_mul, clusterAlgebraBar_algebraMap,
    ← Algebra.commutes, ← Algebra.smul_def]

@[simp]
theorem clusterAlgebraBarHom_algebraMap (r : R) :
    s.clusterAlgebraBarHom S σ hσu hfix
        (algebraMap R (s.clusterAlgebra S) r) =
      algebraMap R (s.clusterAlgebra S)ᵐᵒᵖ (σ r) := by
  apply MulOpposite.unop_injective
  rw [MulOpposite.algebraMap_apply, MulOpposite.unop_op]
  exact s.clusterAlgebraBar_algebraMap S σ hσu hfix r

end ClusterAlgebraBar

/-- The cluster algebra bar fixes every reachable normalized monomial in its domain. -/
theorem Reachable.val_clusterAlgebraBar_monomial [DecidableEq K] {s t : Seed c row u D}
    (ht : s.Reachable t) (S : Set {i : I // i ∉ Set.range row}) (σ : R ≃+* R)
    (hσu : QuantumTorus.BarCondition σ u s.form)
    (hfix : ∀ t, s.Reachable t → t.HasBarFixedScalarCoefficients σ.toRingHom) {a : I →₀ ℤ}
    (ha : (t.chart.monomial a : D) ∈ s.clusterAlgebra S) :
    ((s.clusterAlgebraBar S σ hσu hfix
        ⟨t.chart.monomial a, ha⟩ : s.clusterAlgebra S) : D) = t.chart.monomial a := by
  rw [val_clusterAlgebraBar]
  exact ht.val_skewFieldBar_monomial σ hσu hfix a

section ClusterAlgebraBarEquiv

variable [DecidableEq K] (s : Seed c row u D)
  (S : Set {i : I // i ∉ Set.range row}) (σ : R ≃+* R)
  (hσu : QuantumTorus.BarCondition σ u s.form)
  (hfix : ∀ t, s.Reachable t → t.HasBarFixedScalarCoefficients σ.toRingHom)

/-- Whenever `σ` is involutive, `s.clusterAlgebraBar` is an involution on `s.clusterAlgebra S`. -/
@[simp]
theorem clusterAlgebraBar_clusterAlgebraBar (hσ : Function.Involutive σ)
    (x : s.clusterAlgebra S) :
    s.clusterAlgebraBar S σ hσu hfix
      (s.clusterAlgebraBar S σ hσu hfix x) = x :=
  let f := (s.chart.skewFieldBarRingEquiv σ hσu).toRingHom
  let hf := skewFieldBar_preserves_clusterAlgebra s S σ hσu hfix
  Subalgebra.restrictOpHom_leftInverse (s.clusterAlgebra S)
    (s.clusterAlgebra_le_liftOreLocalization_range S) f f hf hf
    (fun y ↦ by
      simpa only [f, Function.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
        ← BasedChart.skewFieldBar_def] using s.chart.skewFieldBar_skewFieldBar σ hσu hσ y) x

/-- The bar for a compatible scalar automorphism is an anti-automorphism of the cluster
algebra in a division ring when the reachable exchange coefficients are fixed. -/
noncomputable def clusterAlgebraBarRingEquiv :
    s.clusterAlgebra S ≃+* (s.clusterAlgebra S)ᵐᵒᵖ :=
  let hτu : QuantumTorus.BarCondition σ.symm u s.form := QuantumTorus.barCondition_symm hσu
  let hfix' : ∀ t, s.Reachable t → t.HasBarFixedScalarCoefficients σ.symm.toRingHom :=
    fun t ht ↦ (hfix t ht).symm
  Subalgebra.restrictOpEquiv (s.clusterAlgebra S) (s.clusterAlgebra_le_liftOreLocalization_range S)
    (s.chart.skewFieldBarRingEquiv σ hσu).toRingHom
    (s.chart.skewFieldBarRingEquiv σ.symm hτu).toRingHom
    (skewFieldBar_preserves_clusterAlgebra s S σ hσu hfix)
    (skewFieldBar_preserves_clusterAlgebra s S σ.symm hτu hfix')
    (fun x ↦ by
      simpa only [Function.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
        ← BasedChart.skewFieldBar_def] using
        s.chart.skewFieldBar_skewFieldBar_of_comp σ hσu hτu σ.symm_apply_apply x)
    (fun x ↦ by
      simpa only [Function.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
        ← BasedChart.skewFieldBar_def] using
        s.chart.skewFieldBar_skewFieldBar_of_comp σ.symm hτu hσu σ.apply_symm_apply x)

@[simp]
theorem clusterAlgebraBarRingEquiv_apply (x : s.clusterAlgebra S) :
    s.clusterAlgebraBarRingEquiv S σ hσu hfix x =
      MulOpposite.op (s.clusterAlgebraBar S σ hσu hfix x) :=
  (Subalgebra.restrictOpEquiv_apply ..).trans (MulOpposite.op_unop _).symm

/-- The inverse cluster algebra bar uses the inverse scalar automorphism. -/
@[simp]
theorem clusterAlgebraBarRingEquiv_symm_apply (x : (s.clusterAlgebra S)ᵐᵒᵖ) :
    (s.clusterAlgebraBarRingEquiv S σ hσu hfix).symm x =
      s.clusterAlgebraBar S σ.symm (QuantumTorus.barCondition_symm hσu)
        (fun t ht ↦ (hfix t ht).symm) (MulOpposite.unop x) :=
  Subalgebra.restrictOpEquiv_symm_apply ..

end ClusterAlgebraBarEquiv

/-- Every cluster monomial relative to `S` is fixed by the bar on `s.clusterAlgebra S`. -/
theorem val_clusterAlgebraBar_of_mem_clusterMonomials [DecidableEq K] (s : Seed c row u D)
    (S : Set {i : I // i ∉ Set.range row}) (σ : R ≃+* R)
    (hσu : QuantumTorus.BarCondition σ u s.form)
    (hfix : ∀ t, s.Reachable t → t.HasBarFixedScalarCoefficients σ.toRingHom)
    {v : D} (hv : v ∈ s.clusterMonomials S) :
    ((s.clusterAlgebraBar S σ hσu hfix
        ⟨v, s.clusterMonomials_subset_clusterAlgebra S hv⟩ : s.clusterAlgebra S) : D) = v := by
  obtain ⟨t, ht, a, _, _, rfl⟩ := (s.mem_clusterMonomials_iff).mp hv
  exact ht.val_clusterAlgebraBar_monomial S σ hσu hfix _

/-- On `s.chartAlgebra S`, `skewFieldBar` agrees with `s.chartBar`. -/
theorem val_skewFieldBar_eq_chartBar (s : Seed c row u D)
    (S : Set {i : I // i ∉ Set.range row}) (σ : R ≃+* R)
    (hσu : QuantumTorus.BarCondition σ u s.form)
    {x : D} (hx : x ∈ s.chartAlgebra S) :
    ((s.chart.skewFieldBar σ hσu ⟨x, s.chart.eval_range_le_liftOreLocalization_range
        (s.chartAlgebra_le_range S hx)⟩ : s.chart.liftOreLocalization.range) : D) =
      (s.chartBar S σ.toRingHom hσu ⟨x, hx⟩ : D) :=
  (s.chart.val_skewFieldBar_eq_chart_bar σ hσu (s.chartAlgebra_le_range S hx)).trans
    (s.val_chartBar S hσu ⟨x, hx⟩).symm

/-- Under Laurentness, the restriction from the upper cluster algebra agrees with the
restriction from the generated skew field. -/
theorem clusterAlgebraBarRingEquivOfLaurent_eq [DecidableEq K] (s : Seed c row u D)
    (S : Set {i : I // i ∉ Set.range row}) (σ : R ≃+* R)
    (hσu : QuantumTorus.BarCondition σ.toRingHom u s.form)
    (hfix : ∀ t, s.Reachable t → t.HasBarFixedScalarCoefficients σ.toRingHom)
    (hcluster : s.clusterAlgebra S ≤ s.upperClusterAlgebra S) :
    s.clusterAlgebraBarRingEquivOfLaurent S σ hσu hfix hcluster =
      s.clusterAlgebraBarRingEquiv S σ hσu hfix := by
  ext x
  apply MulOpposite.unop_injective
  apply Subtype.ext
  have he := congrArg Subtype.val
    (s.inclusion_unop_clusterAlgebraBarRingEquivOfLaurent S σ hσu hfix hcluster x)
  rw [Subalgebra.coe_inclusion] at he
  have hU := s.val_upperClusterAlgebraBar S hσu hfix (Subalgebra.inclusion hcluster x)
  have hD := s.val_skewFieldBar_eq_chartBar S σ hσu
    (s.upperClusterAlgebra_le_chartAlgebra_self S (hcluster x.property))
  have hC := s.val_clusterAlgebraBar S σ hσu hfix x
  have hEq := congrArg (fun y : (s.clusterAlgebra S)ᵐᵒᵖ ↦ (MulOpposite.unop y).val)
    (s.clusterAlgebraBarRingEquiv_apply S σ hσu hfix x)
  exact he.trans (hU.trans (hD.symm.trans (hC.symm.trans hEq.symm)))

/-- A realization of a cluster algebra in a division ring intertwines the canonical bar with
a compatible anti-homomorphism fixing the initial coordinate preimages. -/
theorem realizeClusterAlgebra_intertwine_clusterAlgebraBar [DecidableEq K]
    {A : Type*} [Semiring A] [Algebra R A] (s : Seed c row u D)
    (S : Set {i : I // i ∉ Set.range row}) (ι : A →ₐ[R] D) (hι : Function.Injective ι)
    (hvar : s.clusterVariables ⊆ ι.range)
    (hinv : ∀ f ∈ S, (((s.chart.monomial (Finsupp.single f.val 1))⁻¹ : Dˣ) : D) ∈ ι.range)
    (σ : R ≃+* R) (hσu : QuantumTorus.BarCondition σ u s.form)
    (hfix : ∀ t, s.Reachable t → t.HasBarFixedScalarCoefficients σ.toRingHom)
    (j : A →+* Aᵐᵒᵖ) (hj_alg : ∀ r, j (algebraMap R A r) = algebraMap R Aᵐᵒᵖ (σ r))
    (hcoords : ∀ i : I, ∃ a : A,
      ι a = s.chart.monomial (Finsupp.single i 1) ∧ MulOpposite.unop (j a) = a)
    (x : s.clusterAlgebra S) :
    let ρ := s.realizeClusterAlgebra S ι hι hvar
      (fun f ↦ (hcoords f.val).imp fun _ h ↦ h.1) hinv
    j (ρ x) = MulOpposite.op (ρ (s.clusterAlgebraBar S σ hσu hfix x)) :=
  s.realizeClusterAlgebra_intertwine_bar S ι hι hvar hinv hσu hfix j hj_alg hcoords
    (s.clusterAlgebraBarHom S σ hσu hfix) (s.clusterAlgebraBarHom_algebraMap S σ hσu hfix)
    (fun _ ht k ↦ Subtype.ext (ht.val_clusterAlgebraBar_monomial S σ hσu hfix
      (s.mutable_coordinate_mem_clusterAlgebra ht S k)))
    (fun f ↦ Subtype.ext ((Reachable.refl s).val_clusterAlgebraBar_monomial S σ hσu hfix
      (s.frozen_coordinate_mem_clusterAlgebra S f))) x

end DivisionRingBar

section OrdinaryQuantum

variable {I K D : Type*} [Fintype I] [DecidableEq I] [Semiring D]
  [Algebra (LaurentPolynomial ℤ) D] {row : K ↪ I}

/-- Every ordinary quantum seed has `invert`-fixed binary exchange coefficients. -/
theorem IsOrdinaryQuantum.hasBarFixedScalarCoefficients
    {s : Seed (CoefficientSystem.trivial (LaurentPolynomial ℤ))
      row (LaurentPolynomial.genericUnit ℤ) D} (hs : s.IsOrdinaryQuantum) :
    s.HasBarFixedScalarCoefficients (LaurentPolynomial.invert (R := ℤ)).toRingHom :=
  HasBarFixedScalarCoefficients.of_isBinary (isOrdinaryQuantum_iff.mp hs).1 _

/-- Every seed reachable from an ordinary quantum seed has `invert`-fixed exchange coefficients. -/
theorem IsOrdinaryQuantum.reachable_hasBarFixedScalarCoefficients [DecidableEq K]
    {s t : Seed (CoefficientSystem.trivial (LaurentPolynomial ℤ)) row
      (LaurentPolynomial.genericUnit ℤ) D} (hs : s.IsOrdinaryQuantum) (ht : s.Reachable t) :
    t.HasBarFixedScalarCoefficients (LaurentPolynomial.invert (R := ℤ)).toRingHom :=
  ht.hasBarFixedScalarCoefficients_trivial hs.hasBarFixedScalarCoefficients

/-- The canonical involutive `ℤ[v; v⁻¹]`-semilinear bar anti-automorphism on the upper cluster
algebra of an ordinary quantum seed. -/
noncomputable def IsOrdinaryQuantum.upperClusterAlgebraBarRingEquiv [DecidableEq K]
    {s : Seed (CoefficientSystem.trivial (LaurentPolynomial ℤ)) row
      (LaurentPolynomial.genericUnit ℤ) D} (hs : s.IsOrdinaryQuantum)
    (S : Set {i : I // i ∉ Set.range row}) :
    s.upperClusterAlgebra S ≃+* (s.upperClusterAlgebra S)ᵐᵒᵖ :=
  s.upperClusterAlgebraBarRingEquiv S (LaurentPolynomial.invert (R := ℤ)).toRingEquiv
    (QuantumTorus.barCondition_invert_genericUnit s.isAlt)
    (fun _ ht ↦ hs.reachable_hasBarFixedScalarCoefficients ht)

/-- In a division ring `B`, an ordinary quantum seed carries a canonical involutive bar
anti-automorphism on `s.clusterAlgebra S` fixing every cluster monomial relative to `S`. -/
noncomputable def IsOrdinaryQuantum.clusterAlgebraBarRingEquiv [DecidableEq K] {B : Type*}
    [DivisionRing B] [Algebra (LaurentPolynomial ℤ) B]
    {s : Seed (CoefficientSystem.trivial (LaurentPolynomial ℤ)) row
      (LaurentPolynomial.genericUnit ℤ) B} (hs : s.IsOrdinaryQuantum)
    (S : Set {i : I // i ∉ Set.range row}) :
    s.clusterAlgebra S ≃+* (s.clusterAlgebra S)ᵐᵒᵖ :=
  s.clusterAlgebraBarRingEquiv S (LaurentPolynomial.invert (R := ℤ)).toRingEquiv
    (QuantumTorus.barCondition_invert_genericUnit s.isAlt)
    (fun _ ht ↦ hs.reachable_hasBarFixedScalarCoefficients ht)

@[simp]
theorem IsOrdinaryQuantum.upperClusterAlgebraBarRingEquiv_apply [DecidableEq K]
    {s : Seed (CoefficientSystem.trivial (LaurentPolynomial ℤ)) row
      (LaurentPolynomial.genericUnit ℤ) D} (hs : s.IsOrdinaryQuantum)
    (S : Set {i : I // i ∉ Set.range row}) (x : s.upperClusterAlgebra S) :
    hs.upperClusterAlgebraBarRingEquiv S x =
      MulOpposite.op (s.upperClusterAlgebraBar S (LaurentPolynomial.invert (R := ℤ)).toRingHom
        (QuantumTorus.barCondition_invert_genericUnit s.isAlt)
        (fun _ ht ↦ hs.reachable_hasBarFixedScalarCoefficients ht) x) :=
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
        (fun _ ht ↦ hs.reachable_hasBarFixedScalarCoefficients ht) x) :=
  Seed.clusterAlgebraBarRingEquiv_apply ..

end OrdinaryQuantum

end TauCeti.Seed
