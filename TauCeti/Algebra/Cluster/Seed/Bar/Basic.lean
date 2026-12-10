/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.BasedChart.Bar
public import TauCeti.Algebra.Cluster.Seed.ClusterAlgebra
public import TauCeti.Algebra.Cluster.Seed.OneExchange

/-!
# Bar involutions on quantum cluster seeds and upper cluster algebras

For an automorphism `σ : R ≃+* R` (or endomorphism `σ : R →+* R`) satisfying the bar
compatibility condition `σ ↑(u ^ s.form a b) = ↑(u ^ s.form b a)` on a quantum cluster seed `s`,
seed mutation preserves this compatibility condition. When the realized exchange polynomial
coefficients of every reachable seed are fixed by `σ` (in particular for binary seeds), the chart
bar involutions agree on adjacent chart overlaps and descend to a canonical bar involution on
`s.upperClusterAlgebra S`, preserving `s.clusterAlgebra S` whenever Laurentness holds.

Without assuming fixed coefficients, an injective `σ`-semilinear anti-homomorphism transports a
seed `s` to `s.barSeed` with `ψ`-mapped exchange polynomials.

## References

* A. Berenstein and A. Zelevinsky, *Quantum cluster algebras*, Advances in Mathematics
  195 (2005), §6, especially (6.2) and Proposition 6.2.
-/

public section

namespace TauCeti.Seed

section BarCondition

variable {𝕂 R I K B : Type*} [CommMonoidWithZero 𝕂] [CommSemiring R] [Fintype I]
  [DecidableEq I] [DecidableEq K] [Semiring B] [Algebra R B]
  {c : CoefficientSystem 𝕂 R} {row : K ↪ I} {u : Rˣ}

private theorem IsMutation.form_eq_comp_latticeMutation {s t : Seed c row u B} {k : K}
    (h : s.IsMutation k t) :
    t.form = s.form.comp (latticeMutation row s.state.exchange.matrix k 1)
      (latticeMutation row s.state.exchange.matrix k 1) := by
  apply (LinearMap.BilinForm.toMatrix Finsupp.basisSingleOne).injective
  rw [LinearMap.BilinForm.toMatrix_comp Finsupp.basisSingleOne Finsupp.basisSingleOne]
  simp only [← formMatrix_def, toMatrix_latticeMutation, formMutation_def, h.formMatrix_eq]

/-- One-step seed mutation preserves the bar compatibility condition on the alternating form. -/
theorem IsMutation.barCondition {s t : Seed c row u B} {k : K} (h : s.IsMutation k t)
    {σ : R → R} (hσu : ∀ a b, σ ((u ^ s.form a b : Rˣ) : R) = ((u ^ s.form b a : Rˣ) : R))
    (a b : I →₀ ℤ) :
    σ ((u ^ t.form a b : Rˣ) : R) = ((u ^ t.form b a : Rˣ) : R) := by
  rw [h.form_eq_comp_latticeMutation]
  exact hσu _ _

/-- Reachability along admitted mutations preserves the bar compatibility condition. -/
theorem Reachable.barCondition {s t : Seed c row u B} (h : s.Reachable t) {σ : R → R}
    (hσu : ∀ a b, σ ((u ^ s.form a b : Rˣ) : R) = ((u ^ s.form b a : Rˣ) : R)) :
    ∀ a b, σ ((u ^ t.form a b : Rˣ) : R) = ((u ^ t.form b a : Rˣ) : R) :=
  h.induction_on hσu fun _ _ _ _ hab ih ↦ hab.barCondition ih

end BarCondition

section IsBarFixed

variable {𝕂 R I K B : Type*} [CommMonoidWithZero 𝕂] [CommSemiring R] [Fintype I]
  [DecidableEq I] [Semiring B] [Algebra R B]
  {c : CoefficientSystem 𝕂 R} {row : K ↪ I} {u : Rˣ}

/-- A seed has `σ`-fixed exchange coefficients if `σ` fixes the scalar image of every
coefficient of every exchange polynomial of `s`. -/
def IsBarFixed (s : Seed c row u B) (σ : R →+* R) : Prop :=
  ∀ k l, σ (c.toScalar ((s.state.polynomial k).coeff l)) =
    c.toScalar ((s.state.polynomial k).coeff l)

theorem isBarFixed_iff (s : Seed c row u B) (σ : R →+* R) :
    s.IsBarFixed σ ↔ ∀ k l, σ (c.toScalar ((s.state.polynomial k).coeff l)) =
      c.toScalar ((s.state.polynomial k).coeff l) :=
  (Iff.rfl)

/-- Every binary seed has `σ`-fixed exchange coefficients for every ring endomorphism `σ`. -/
theorem IsBarFixed.of_isBinary {s : Seed c row u B} (hb : s.state.IsBinary) (σ : R →+* R) :
    s.IsBarFixed σ := by
  intro k l
  rw [hb.apply k]
  rcases l with _ | _ | l <;> simp

private theorem barFixed_coeff_reverse {σ : R →+* R} (H : ExchangePolynomial 𝕂)
    (hH : ∀ l, σ (c.toScalar (H.coeff l)) = c.toScalar (H.coeff l)) (l : ℕ) :
    σ (c.toScalar (H.reverse.coeff l)) = c.toScalar (H.reverse.coeff l) := by
  rw [ExchangePolynomial.coeff_reverse]
  split_ifs
  · exact hH _
  · simp

/-- In the trivial coefficient system, `IsBarFixed s σ` means `s.state.map σ = s.state`. -/
theorem isBarFixed_trivial_iff {s : Seed (CoefficientSystem.trivial R) row u B} (σ : R →+* R) :
    s.IsBarFixed σ ↔ s.state.map σ.toMonoidWithZeroHom = s.state := by
  constructor
  · intro h
    refine ExchangeData.ext (by simp) (funext fun k ↦ ?_)
    exact ExchangePolynomial.ext (by simp) fun l _ ↦ by simpa using h k l
  · intro h k l
    have hcoeff := congrArg (fun d : ExchangeData R row ↦ (d.polynomial k).coeff l) h
    simpa using hcoeff

/-- In the trivial coefficient system, mutation preserves `σ`-fixed exchange coefficients. -/
theorem IsMutation.isBarFixed_trivial [DecidableEq K]
    {s t : Seed (CoefficientSystem.trivial R) row u B} {k : K} (h : s.IsMutation k t)
    {σ : R →+* R} (hs : s.IsBarFixed σ) : t.IsBarFixed σ := by
  rw [isBarFixed_trivial_iff] at hs ⊢
  rw [h.state_eq, ExchangeData.map_mutation_trivial s.state σ.toMonoidWithZeroHom k, hs]

/-- In the trivial coefficient system, reachability preserves `σ`-fixed exchange coefficients. -/
theorem Reachable.isBarFixed_trivial [DecidableEq K]
    {s t : Seed (CoefficientSystem.trivial R) row u B} (h : s.Reachable t) {σ : R →+* R}
    (hs : s.IsBarFixed σ) : t.IsBarFixed σ :=
  h.induction_on hs fun _ _ _ _ hab ih ↦ hab.isBarFixed_trivial ih

/-- Every exchange element of a seed lies in the evaluation range of its chart. -/
theorem exchangeElement_mem_range (s : Seed c row u B) (k : K) :
    s.exchangeElement k ∈ s.chart.eval.range := by
  rw [exchangeElement_def]
  refine Subalgebra.sum_mem _ fun l _ ↦ Subalgebra.smul_mem _ ?_ _
  exact s.chart.monomial_mem_range _

/-- When `σ` fixes the scalar coefficients of the `k`-th exchange polynomial, the chart bar
fixes the `k`-th exchange element. -/
theorem val_bar_exchangeElement (s : Seed c row u B) {k : K} {σ : R →+* R}
    (hσu : ∀ a b, σ ((u ^ s.form a b : Rˣ) : R) = ((u ^ s.form b a : Rˣ) : R))
    (hfix : ∀ l, σ (c.toScalar ((s.state.polynomial k).coeff l)) =
      c.toScalar ((s.state.polynomial k).coeff l)) :
    ((s.chart.bar σ hσu ⟨s.exchangeElement k, s.exchangeElement_mem_range k⟩ :
        s.chart.eval.range) : B) = s.exchangeElement k := by
  have hsum : ∀ (t : Finset ℕ) (f : ℕ → s.chart.eval.range),
      ((∑ i ∈ t, f i : s.chart.eval.range) : B) = ∑ i ∈ t, (f i : B) := fun t f ↦
    map_sum s.chart.eval.range.val f t
  have heq : (⟨s.exchangeElement k, s.exchangeElement_mem_range k⟩ : s.chart.eval.range) =
      ∑ l ∈ Finset.range ((s.state.polynomial k).degree + 1),
        c.toScalar ((s.state.polynomial k).coeff l) •
          ⟨(s.chart.monomial (s.state.exchangeExponent k l) : B),
            s.chart.monomial_mem_range _⟩ := by
    apply Subtype.ext
    dsimp only
    rw [hsum, s.exchangeElement_def k]
    exact Finset.sum_congr rfl fun _ _ ↦ rfl
  rw [heq, BasedChart.bar_def, map_sum (s.chart.barHom σ hσu), Finset.unop_sum,
    hsum, s.exchangeElement_def k]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← s.chart.bar_def, s.chart.val_bar_smul, hfix l, s.chart.val_bar_monomial]

end IsBarFixed

section ChartAndUpperBar

variable {𝕂 R I K B : Type*} [CommMonoidWithZero 𝕂] [CommSemiring R] [Fintype I]
  [DecidableEq I] [Semiring B] [Algebra R B]
  {c : CoefficientSystem 𝕂 R} {row : K ↪ I} {u : Rˣ}

private noncomputable def subalgebraRestrictBarHom {S₁ S₂ : Subalgebra R B}
    (hle : S₂ ≤ S₁) (f : S₁ →+* S₁ᵐᵒᵖ)
    (hf : ∀ x (hx : x ∈ S₂), ((MulOpposite.unop (f ⟨x, hle hx⟩) : S₁) : B) ∈ S₂) :
    S₂ →+* S₂ᵐᵒᵖ where
  toFun x := MulOpposite.op
    ⟨((MulOpposite.unop (f ⟨x.val, hle x.property⟩) : S₁) : B), hf x.val x.property⟩
  map_one' := MulOpposite.unop_injective <| Subtype.ext <| by
    have h1 : (⟨1, hle (one_mem S₂)⟩ : S₁) = 1 := rfl
    change ((MulOpposite.unop (f ⟨1, hle (one_mem S₂)⟩) : S₁) : B) = 1
    rw [h1, f.map_one, MulOpposite.unop_one, OneMemClass.coe_one]
  map_mul' x y := MulOpposite.unop_injective <| Subtype.ext <| by
    have hm : (⟨x.val * y.val, hle (mul_mem x.property y.property)⟩ : S₁) =
        ⟨x.val, hle x.property⟩ * ⟨y.val, hle y.property⟩ := rfl
    change ((MulOpposite.unop (f ⟨x.val * y.val, _⟩) : S₁) : B) =
      ((MulOpposite.unop (f ⟨y.val, hle y.property⟩) : S₁) : B) *
        ((MulOpposite.unop (f ⟨x.val, hle x.property⟩) : S₁) : B)
    rw [hm, f.map_mul, MulOpposite.unop_mul, Subalgebra.coe_mul]
  map_zero' := MulOpposite.unop_injective <| Subtype.ext <| by
    have h0 : (⟨0, hle (zero_mem S₂)⟩ : S₁) = 0 := rfl
    change ((MulOpposite.unop (f ⟨0, hle (zero_mem S₂)⟩) : S₁) : B) = 0
    rw [h0, f.map_zero, MulOpposite.unop_zero, ZeroMemClass.coe_zero]
  map_add' x y := MulOpposite.unop_injective <| Subtype.ext <| by
    have ha : (⟨x.val + y.val, hle (add_mem x.property y.property)⟩ : S₁) =
        ⟨x.val, hle x.property⟩ + ⟨y.val, hle y.property⟩ := rfl
    change ((MulOpposite.unop (f ⟨x.val + y.val, _⟩) : S₁) : B) =
      ((MulOpposite.unop (f ⟨x.val, hle x.property⟩) : S₁) : B) +
        ((MulOpposite.unop (f ⟨y.val, hle y.property⟩) : S₁) : B)
    rw [ha, f.map_add, MulOpposite.unop_add, Subalgebra.coe_add]

/-- The chart bar preserves every selected chart algebra `s.chartAlgebra S`. -/
theorem bar_mem_chartAlgebra (s : Seed c row u B)
    (S : Set {i : I // i ∉ Set.range row}) {σ : R →+* R}
    (hσu : ∀ a b, σ ((u ^ s.form a b : Rˣ) : R) = ((u ^ s.form b a : Rˣ) : R))
    {x : B} (hx : x ∈ s.chartAlgebra S) :
    (s.chart.bar σ hσu ⟨x, s.chartAlgebra_le_range S hx⟩ : B) ∈ s.chartAlgebra S := by
  rw [s.chartAlgebra_eq_subalgebra S] at hx ⊢
  exact s.chart.bar_mem_subalgebra (chartExponents row S) hσu hx

/-- The `σ`-semilinear bar anti-homomorphism on `s.chartAlgebra S`. -/
noncomputable def chartBarHom (s : Seed c row u B)
    (S : Set {i : I // i ∉ Set.range row}) (σ : R →+* R)
    (hσu : ∀ a b, σ ((u ^ s.form a b : Rˣ) : R) = ((u ^ s.form b a : Rˣ) : R)) :
    s.chartAlgebra S →+* (s.chartAlgebra S)ᵐᵒᵖ :=
  subalgebraRestrictBarHom (s.chartAlgebra_le_range S) (s.chart.barHom σ hσu) fun _ hx ↦ by
    rw [← BasedChart.bar_def]; exact s.bar_mem_chartAlgebra S hσu hx

/-- The unopped `σ`-semilinear bar map on `s.chartAlgebra S`. -/
noncomputable def chartBar (s : Seed c row u B)
    (S : Set {i : I // i ∉ Set.range row}) (σ : R →+* R)
    (hσu : ∀ a b, σ ((u ^ s.form a b : Rˣ) : R) = ((u ^ s.form b a : Rˣ) : R))
    (x : s.chartAlgebra S) : s.chartAlgebra S :=
  MulOpposite.unop (s.chartBarHom S σ hσu x)

theorem chartBar_def (s : Seed c row u B) (S : Set {i : I // i ∉ Set.range row})
    {σ : R →+* R} (hσu : ∀ a b, σ ((u ^ s.form a b : Rˣ) : R) = ((u ^ s.form b a : Rˣ) : R))
    (x : s.chartAlgebra S) :
    s.chartBar S σ hσu x = MulOpposite.unop (s.chartBarHom S σ hσu x) :=
  (rfl)

@[simp]
theorem val_chartBar (s : Seed c row u B) (S : Set {i : I // i ∉ Set.range row})
    {σ : R →+* R} (hσu : ∀ a b, σ ((u ^ s.form a b : Rˣ) : R) = ((u ^ s.form b a : Rˣ) : R))
    (x : s.chartAlgebra S) :
    ((s.chartBar S σ hσu x : s.chartAlgebra S) : B) =
      (s.chart.bar σ hσu ⟨x.val, s.chartAlgebra_le_range S x.property⟩ : B) := by
  simp only [chartBar, chartBarHom, subalgebraRestrictBarHom, RingHom.coe_mk, MonoidHom.coe_mk,
    OneHom.coe_mk, MulOpposite.unop_op, BasedChart.bar_def]

private theorem chartBar_comp (s : Seed c row u B) (S : Set {i : I // i ∉ Set.range row})
    {σ₁ σ₂ : R →+* R}
    (h₁ : ∀ a b, σ₁ ((u ^ s.form a b : Rˣ) : R) = ((u ^ s.form b a : Rˣ) : R))
    (h₂ : ∀ a b, σ₂ ((u ^ s.form a b : Rˣ) : R) = ((u ^ s.form b a : Rˣ) : R))
    (hcomp : ∀ r, σ₂ (σ₁ r) = r) (x : s.chartAlgebra S) :
    s.chartBar S σ₂ h₂ (s.chartBar S σ₁ h₁ x) = x := by
  apply Subtype.ext
  obtain ⟨f, hf⟩ := s.chartAlgebra_le_range S x.property
  have hf' : s.chart.eval f = x.val := hf
  have hx : (⟨x.val, s.chartAlgebra_le_range S x.property⟩ : s.chart.eval.range) =
      ⟨s.chart.eval f, s.chart.eval.mem_range_self f⟩ := Subtype.ext hf'.symm
  have h1 : (⟨(s.chartBar S σ₁ h₁ x : B),
        s.chartAlgebra_le_range S (s.chartBar S σ₁ h₁ x).property⟩ : s.chart.eval.range) =
      ⟨s.chart.eval (QuantumTorus.bar σ₁ h₁ f), s.chart.eval.mem_range_self _⟩ := by
    apply Subtype.ext
    rw [val_chartBar, hx, s.chart.val_bar_eval]
  rw [val_chartBar, h1, s.chart.val_bar_eval, QuantumTorus.bar_bar_of_comp h₁ h₂ hcomp f, hf']

/-- When `σ` is a ring automorphism, `chartBarHom` upgrades to an anti-automorphism
`s.chartAlgebra S ≃+* (s.chartAlgebra S)ᵐᵒᵖ`. -/
noncomputable def chartBarRingEquiv (s : Seed c row u B)
    (S : Set {i : I // i ∉ Set.range row}) (σ : R ≃+* R)
    (hσu : ∀ a b, σ ((u ^ s.form a b : Rˣ) : R) = ((u ^ s.form b a : Rˣ) : R)) :
    s.chartAlgebra S ≃+* (s.chartAlgebra S)ᵐᵒᵖ where
  toFun := s.chartBarHom S σ.toRingHom hσu
  invFun x := s.chartBar S σ.symm.toRingHom (QuantumTorus.barCondition_symm hσu)
    (MulOpposite.unop x)
  left_inv x :=
    s.chartBar_comp S hσu (QuantumTorus.barCondition_symm hσu) (fun r ↦ σ.left_inv r) x
  right_inv x := by
    obtain ⟨y, rfl⟩ := MulOpposite.op_surjective x
    exact congrArg MulOpposite.op <|
      s.chartBar_comp S (QuantumTorus.barCondition_symm hσu) hσu (fun r ↦ σ.right_inv r) y
  map_mul' x y := (s.chartBarHom S σ.toRingHom hσu).map_mul x y
  map_add' x y := (s.chartBarHom S σ.toRingHom hσu).map_add x y

section ChartBarLemmas

theorem val_chartBar_monomial (s : Seed c row u B) (S : Set {i : I // i ∉ Set.range row})
    {σ : R →+* R} (hσu : ∀ a b, σ ((u ^ s.form a b : Rˣ) : R) = ((u ^ s.form b a : Rˣ) : R))
    {a : I →₀ ℤ} (ha : (s.chart.monomial a : B) ∈ s.chartAlgebra S) :
    ((s.chartBar S σ hσu ⟨s.chart.monomial a, ha⟩ : s.chartAlgebra S) : B) =
      s.chart.monomial a := by
  rw [val_chartBar]
  exact s.chart.val_bar_monomial hσu a

@[simp]
theorem chartBar_one (s : Seed c row u B) (S : Set {i : I // i ∉ Set.range row})
    {σ : R →+* R} (hσu : ∀ a b, σ ((u ^ s.form a b : Rˣ) : R) = ((u ^ s.form b a : Rˣ) : R)) :
    s.chartBar S σ hσu 1 = 1 :=
  congrArg MulOpposite.unop (s.chartBarHom S σ hσu).map_one

@[simp]
theorem chartBar_zero (s : Seed c row u B) (S : Set {i : I // i ∉ Set.range row})
    {σ : R →+* R} (hσu : ∀ a b, σ ((u ^ s.form a b : Rˣ) : R) = ((u ^ s.form b a : Rˣ) : R)) :
    s.chartBar S σ hσu 0 = 0 :=
  congrArg MulOpposite.unop (s.chartBarHom S σ hσu).map_zero

@[simp]
theorem chartBar_add (s : Seed c row u B) (S : Set {i : I // i ∉ Set.range row})
    {σ : R →+* R} (hσu : ∀ a b, σ ((u ^ s.form a b : Rˣ) : R) = ((u ^ s.form b a : Rˣ) : R))
    (x y : s.chartAlgebra S) :
    s.chartBar S σ hσu (x + y) = s.chartBar S σ hσu x + s.chartBar S σ hσu y :=
  congrArg MulOpposite.unop ((s.chartBarHom S σ hσu).map_add x y)

@[simp]
theorem chartBar_mul (s : Seed c row u B) (S : Set {i : I // i ∉ Set.range row})
    {σ : R →+* R} (hσu : ∀ a b, σ ((u ^ s.form a b : Rˣ) : R) = ((u ^ s.form b a : Rˣ) : R))
    (x y : s.chartAlgebra S) :
    s.chartBar S σ hσu (x * y) = s.chartBar S σ hσu y * s.chartBar S σ hσu x := by
  rw [chartBar_def, map_mul, MulOpposite.unop_mul]
  rfl

theorem val_chartBar_smul (s : Seed c row u B) (S : Set {i : I // i ∉ Set.range row})
    {σ : R →+* R} (hσu : ∀ a b, σ ((u ^ s.form a b : Rˣ) : R) = ((u ^ s.form b a : Rˣ) : R))
    (r : R) (x : s.chartAlgebra S) :
    ((s.chartBar S σ hσu (r • x) : s.chartAlgebra S) : B) =
      σ r • ((s.chartBar S σ hσu x : s.chartAlgebra S) : B) := by
  rw [val_chartBar, val_chartBar]
  exact s.chart.val_bar_smul hσu r ⟨x.val, s.chartAlgebra_le_range S x.property⟩

@[simp]
theorem chartBar_algebraMap (s : Seed c row u B) (S : Set {i : I // i ∉ Set.range row})
    {σ : R →+* R} (hσu : ∀ a b, σ ((u ^ s.form a b : Rˣ) : R) = ((u ^ s.form b a : Rˣ) : R))
    (r : R) :
    s.chartBar S σ hσu (algebraMap R (s.chartAlgebra S) r) =
      algebraMap R (s.chartAlgebra S) (σ r) := by
  apply Subtype.ext
  rw [Algebra.algebraMap_eq_smul_one, val_chartBar_smul, chartBar_one, Subalgebra.coe_one,
    ← Algebra.algebraMap_eq_smul_one, Subalgebra.coe_algebraMap]

@[simp]
theorem chartBar_chartBar (s : Seed c row u B) (S : Set {i : I // i ∉ Set.range row})
    {σ : R →+* R} (hσu : ∀ a b, σ ((u ^ s.form a b : Rˣ) : R) = ((u ^ s.form b a : Rˣ) : R))
    (hσ : Function.Involutive σ) (x : s.chartAlgebra S) :
    s.chartBar S σ hσu (s.chartBar S σ hσu x) = x :=
  s.chartBar_comp S hσu hσu hσ x

@[simp]
theorem chartBarRingEquiv_apply (s : Seed c row u B) (S : Set {i : I // i ∉ Set.range row})
    (σ : R ≃+* R)
    (hσu : ∀ a b, σ ((u ^ s.form a b : Rˣ) : R) = ((u ^ s.form b a : Rˣ) : R))
    (x : s.chartAlgebra S) :
    s.chartBarRingEquiv S σ hσu x = MulOpposite.op (s.chartBar S σ.toRingHom hσu x) :=
  (rfl)

end ChartBarLemmas

private def infBarEqualizer (s t : Seed c row u B) (S : Set {i : I // i ∉ Set.range row})
    {σ : R →+* R} (hs : ∀ a b, σ ((u ^ s.form a b : Rˣ) : R) = ((u ^ s.form b a : Rˣ) : R))
    (ht : ∀ a b, σ ((u ^ t.form a b : Rˣ) : R) = ((u ^ t.form b a : Rˣ) : R)) :
    Subalgebra R B where
  carrier := {x : B | ∃ hx : x ∈ s.chartAlgebra S ⊓ t.chartAlgebra S,
    (s.chartBar S σ hs ⟨x, hx.1⟩ : B) = (t.chartBar S σ ht ⟨x, hx.2⟩ : B)}
  one_mem' := ⟨one_mem _, by
    change (s.chartBar S σ hs 1 : B) = (t.chartBar S σ ht 1 : B)
    rw [chartBar_one, chartBar_one]; rfl⟩
  mul_mem' := fun ⟨hx, hxy⟩ ⟨hy, hyz⟩ ↦ ⟨mul_mem hx hy, by
    change (s.chartBar S σ hs (⟨_, hx.1⟩ * ⟨_, hy.1⟩) : B) =
      (t.chartBar S σ ht (⟨_, hx.2⟩ * ⟨_, hy.2⟩) : B)
    rw [chartBar_mul, chartBar_mul, Subalgebra.coe_mul, Subalgebra.coe_mul, hxy, hyz]⟩
  zero_mem' := ⟨zero_mem _, by
    change (s.chartBar S σ hs 0 : B) = (t.chartBar S σ ht 0 : B)
    rw [chartBar_zero, chartBar_zero]; rfl⟩
  add_mem' := fun ⟨hx, hxy⟩ ⟨hy, hyz⟩ ↦ ⟨add_mem hx hy, by
    change (s.chartBar S σ hs (⟨_, hx.1⟩ + ⟨_, hy.1⟩) : B) =
      (t.chartBar S σ ht (⟨_, hx.2⟩ + ⟨_, hy.2⟩) : B)
    rw [chartBar_add, chartBar_add, Subalgebra.coe_add, Subalgebra.coe_add, hxy, hyz]⟩
  algebraMap_mem' r := ⟨algebraMap_mem _ r, by
    change (s.chartBar S σ hs (algebraMap R _ r) : B) = (t.chartBar S σ ht (algebraMap R _ r) : B)
    rw [chartBar_algebraMap, chartBar_algebraMap]; rfl⟩

private theorem mem_infBarEqualizer_exchangeCoeff [DecidableEq K] {s t : Seed c row u B} {k : K}
    (h : s.IsMutation k t) (S : Set {i : I // i ∉ Set.range row}) {σ : R →+* R}
    (hσu : ∀ a b, σ ((u ^ s.form a b : Rˣ) : R) = ((u ^ s.form b a : Rˣ) : R)) :
    s.exchangeCoefficientAlgebra S k ≤ infBarEqualizer s t S hσu (h.barCondition hσu) := by
  rw [s.exchangeCoefficientAlgebra_def, BasedChart.subalgebra_eq_adjoin]
  refine Algebra.adjoin_le ?_
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨haS, ha0⟩ := (mem_exchangeCoefficientExponents S k).mp ha
  rw [mem_chartExponents] at haS
  have hms : (s.chart.monomial a : B) ∈ s.chartAlgebra S :=
    s.monomial_mem_chartAlgebra S fun i hi hlt ↦ by_contra fun hS ↦ not_lt.mpr (haS i hi hS) hlt
  have hmt : (s.chart.monomial a : B) ∈ t.chartAlgebra S := by
    rw [← h.monomial_eq_of_apply_eq_zero ha0]
    exact t.monomial_mem_chartAlgebra S fun i hi hlt ↦
      by_contra fun hS ↦ not_lt.mpr (haS i hi hS) hlt
  refine ⟨⟨hms, hmt⟩, ?_⟩
  have hmeq : (⟨(s.chart.monomial a : B), hmt⟩ : t.chartAlgebra S) =
      ⟨(t.chart.monomial a : B), h.monomial_eq_of_apply_eq_zero ha0 ▸ hmt⟩ :=
    Subtype.ext (congrArg Units.val (h.monomial_eq_of_apply_eq_zero ha0).symm)
  rw [val_chartBar_monomial, hmeq, val_chartBar_monomial, h.monomial_eq_of_apply_eq_zero ha0]

private theorem mem_infBarEqualizer_coordinate [DecidableEq K] {s t : Seed c row u B} {k : K}
    (h : s.IsMutation k t) (S : Set {i : I // i ∉ Set.range row}) {σ : R →+* R}
    (hs : ∀ a b, σ ((u ^ s.form a b : Rˣ) : R) = ((u ^ s.form b a : Rˣ) : R))
    (ht : ∀ a b, σ ((u ^ t.form a b : Rˣ) : R) = ((u ^ t.form b a : Rˣ) : R))
    (hfix : ∀ l, σ (c.toScalar ((s.state.polynomial k).coeff l)) =
      c.toScalar ((s.state.polynomial k).coeff l)) :
    (t.chart.monomial (Finsupp.single (row k) 1) : B) ∈ infBarEqualizer s t S hs ht := by
  have hmem : (t.chart.monomial (Finsupp.single (row k) 1) : B) ∈
      s.chartAlgebra S ⊓ t.chartAlgebra S :=
    ⟨by rw [h.coordinate_eq]; exact s.exchangeElement_mem_chartAlgebra S k,
      t.coordinate_mem_chartAlgebra S (row k)⟩
  have hcoord : (⟨(t.chart.monomial (Finsupp.single (row k) 1) : B),
        s.chartAlgebra_le_range S hmem.1⟩ : s.chart.eval.range) =
      ⟨s.exchangeElement k, s.exchangeElement_mem_range k⟩ := Subtype.ext h.coordinate_eq
  exact ⟨hmem, by rw [val_chartBar_monomial, val_chartBar, hcoord,
    s.val_bar_exchangeElement hs hfix, h.coordinate_eq]⟩

/-- Adjacent chart bars agree on the overlap `s.chartAlgebra S ⊓ t.chartAlgebra S` whenever `σ`
fixes the scalar coefficients of the exchanged polynomial. -/
theorem IsMutation.chartBar_eq_of_mem_inf [DecidableEq K] {s t : Seed c row u B} {k : K}
    (h : s.IsMutation k t) (S : Set {i : I // i ∉ Set.range row}) {σ : R →+* R}
    (hσu : ∀ a b, σ ((u ^ s.form a b : Rˣ) : R) = ((u ^ s.form b a : Rˣ) : R))
    (hfix : ∀ l, σ (c.toScalar ((s.state.polynomial k).coeff l)) =
      c.toScalar ((s.state.polynomial k).coeff l))
    {x : B} (hx : x ∈ s.chartAlgebra S ⊓ t.chartAlgebra S) :
    (s.chartBar S σ hσu ⟨x, hx.1⟩ : B) =
      (t.chartBar S σ (h.barCondition hσu) ⟨x, hx.2⟩ : B) := by
  have hle : s.chartAlgebra S ⊓ t.chartAlgebra S ≤
      infBarEqualizer s t S hσu (h.barCondition hσu) := by
    rw [h.chartAlgebra_inf_chartAlgebra S]
    refine sup_le (mem_infBarEqualizer_exchangeCoeff h S hσu) (Algebra.adjoin_le ?_)
    rintro y (rfl | rfl)
    · have htfix : ∀ l, σ (c.toScalar ((t.state.polynomial k).coeff l)) =
          c.toScalar ((t.state.polynomial k).coeff l) := fun l ↦ by
        rw [h.state_eq, ExchangeData.mutation_polynomial, ExchangeData.mutatedPolynomial_self]
        exact barFixed_coeff_reverse (s.state.polynomial k) hfix l
      obtain ⟨hmem, heq⟩ := mem_infBarEqualizer_coordinate h.symm S (h.barCondition hσu) hσu htfix
      exact ⟨⟨hmem.2, hmem.1⟩, heq.symm⟩
    · exact mem_infBarEqualizer_coordinate h S hσu (h.barCondition hσu) hfix
  exact (hle hx).2

/-- Along any mutation path from `s` with `σ`-fixed exchange coefficients, the transported chart
bar at a reachable seed `t` agrees with the initial chart bar on `s.upperClusterAlgebra S`. -/
theorem Reachable.chartBar_eq_of_mem_upperClusterAlgebra [DecidableEq K] {s t : Seed c row u B}
    (h : s.Reachable t) (S : Set {i : I // i ∉ Set.range row}) {σ : R →+* R}
    (hσu : ∀ a b, σ ((u ^ s.form a b : Rˣ) : R) = ((u ^ s.form b a : Rˣ) : R))
    (hfix : ∀ t', s.Reachable t' → t'.IsBarFixed σ)
    {x : B} (hx : x ∈ s.upperClusterAlgebra S) :
    (t.chartBar S σ (h.barCondition hσu) ⟨x, s.upperClusterAlgebra_le_chartAlgebra h S hx⟩ : B) =
      (s.chartBar S σ hσu ⟨x, s.upperClusterAlgebra_le_chartAlgebra_self S hx⟩ : B) := by
  refine h.induction_on (motive := fun t' ↦ ∀ ht' : s.Reachable t',
      (t'.chartBar S σ (ht'.barCondition hσu)
          ⟨x, s.upperClusterAlgebra_le_chartAlgebra ht' S hx⟩ : B) =
        (s.chartBar S σ hσu ⟨x, s.upperClusterAlgebra_le_chartAlgebra_self S hx⟩ : B))
    (fun _ ↦ rfl) (fun a b k hsa hab ih hsb ↦ ?_) h
  have hxa : x ∈ a.chartAlgebra S := s.upperClusterAlgebra_le_chartAlgebra hsa S hx
  have hxb : x ∈ b.chartAlgebra S := s.upperClusterAlgebra_le_chartAlgebra hsb S hx
  have hinf := hab.chartBar_eq_of_mem_inf S (hsa.barCondition hσu) ((hfix a hsa) k) ⟨hxa, hxb⟩
  exact hinf.symm.trans (ih hsa)

/-- When every reachable seed has `σ`-fixed exchange coefficients, the chart bar preserves
`s.upperClusterAlgebra S`. -/
theorem bar_mem_upperClusterAlgebra [DecidableEq K] (s : Seed c row u B)
    (S : Set {i : I // i ∉ Set.range row}) {σ : R →+* R}
    (hσu : ∀ a b, σ ((u ^ s.form a b : Rˣ) : R) = ((u ^ s.form b a : Rˣ) : R))
    (hfix : ∀ t, s.Reachable t → t.IsBarFixed σ)
    {x : B} (hx : x ∈ s.upperClusterAlgebra S) :
    (s.chartBar S σ hσu ⟨x, s.upperClusterAlgebra_le_chartAlgebra_self S hx⟩ : B) ∈
      s.upperClusterAlgebra S := by
  rw [mem_upperClusterAlgebra]
  intro t ht
  rw [← ht.chartBar_eq_of_mem_upperClusterAlgebra S hσu hfix hx]
  exact (t.chartBar S σ (ht.barCondition hσu)
    ⟨x, s.upperClusterAlgebra_le_chartAlgebra ht S hx⟩).property

/-- The canonical `σ`-semilinear bar anti-homomorphism on `s.upperClusterAlgebra S`. -/
noncomputable def upperClusterAlgebraBarHom [DecidableEq K] (s : Seed c row u B)
    (S : Set {i : I // i ∉ Set.range row}) (σ : R →+* R)
    (hσu : ∀ a b, σ ((u ^ s.form a b : Rˣ) : R) = ((u ^ s.form b a : Rˣ) : R))
    (hfix : ∀ t, s.Reachable t → t.IsBarFixed σ) :
    s.upperClusterAlgebra S →+* (s.upperClusterAlgebra S)ᵐᵒᵖ :=
  subalgebraRestrictBarHom (s.upperClusterAlgebra_le_chartAlgebra_self S) (s.chartBarHom S σ hσu)
    (fun _ hx ↦ s.bar_mem_upperClusterAlgebra S hσu hfix hx)

/-- The unopped canonical bar map on `s.upperClusterAlgebra S`. -/
noncomputable def upperClusterAlgebraBar [DecidableEq K] (s : Seed c row u B)
    (S : Set {i : I // i ∉ Set.range row}) (σ : R →+* R)
    (hσu : ∀ a b, σ ((u ^ s.form a b : Rˣ) : R) = ((u ^ s.form b a : Rˣ) : R))
    (hfix : ∀ t, s.Reachable t → t.IsBarFixed σ)
    (x : s.upperClusterAlgebra S) : s.upperClusterAlgebra S :=
  MulOpposite.unop (s.upperClusterAlgebraBarHom S σ hσu hfix x)

theorem upperClusterAlgebraBar_def [DecidableEq K] (s : Seed c row u B)
    (S : Set {i : I // i ∉ Set.range row}) {σ : R →+* R}
    (hσu : ∀ a b, σ ((u ^ s.form a b : Rˣ) : R) = ((u ^ s.form b a : Rˣ) : R))
    (hfix : ∀ t, s.Reachable t → t.IsBarFixed σ) (x : s.upperClusterAlgebra S) :
    s.upperClusterAlgebraBar S σ hσu hfix x =
      MulOpposite.unop (s.upperClusterAlgebraBarHom S σ hσu hfix x) :=
  (rfl)

@[simp]
theorem val_upperClusterAlgebraBar [DecidableEq K] (s : Seed c row u B)
    (S : Set {i : I // i ∉ Set.range row}) {σ : R →+* R}
    (hσu : ∀ a b, σ ((u ^ s.form a b : Rˣ) : R) = ((u ^ s.form b a : Rˣ) : R))
    (hfix : ∀ t, s.Reachable t → t.IsBarFixed σ) (x : s.upperClusterAlgebra S) :
    ((s.upperClusterAlgebraBar S σ hσu hfix x : s.upperClusterAlgebra S) : B) =
      (s.chartBar S σ hσu
        ⟨x.val, s.upperClusterAlgebra_le_chartAlgebra_self S x.property⟩ : B) := by
  simp only [upperClusterAlgebraBar, upperClusterAlgebraBarHom, subalgebraRestrictBarHom,
    RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, MulOpposite.unop_op, chartBar_def]

theorem val_upperClusterAlgebraBar_eq_chartBar [DecidableEq K] {s t : Seed c row u B}
    (ht : s.Reachable t) (S : Set {i : I // i ∉ Set.range row}) {σ : R →+* R}
    (hσu : ∀ a b, σ ((u ^ s.form a b : Rˣ) : R) = ((u ^ s.form b a : Rˣ) : R))
    (hfix : ∀ t', s.Reachable t' → t'.IsBarFixed σ) (x : s.upperClusterAlgebra S) :
    ((s.upperClusterAlgebraBar S σ hσu hfix x : s.upperClusterAlgebra S) : B) =
      (t.chartBar S σ (ht.barCondition hσu)
        ⟨x.val, s.upperClusterAlgebra_le_chartAlgebra ht S x.property⟩ : B) :=
  (ht.chartBar_eq_of_mem_upperClusterAlgebra S hσu hfix x.property).symm

theorem val_upperClusterAlgebraBar_monomial [DecidableEq K] {s t : Seed c row u B}
    (ht : s.Reachable t) (S : Set {i : I // i ∉ Set.range row}) {σ : R →+* R}
    (hσu : ∀ a b, σ ((u ^ s.form a b : Rˣ) : R) = ((u ^ s.form b a : Rˣ) : R))
    (hfix : ∀ t', s.Reachable t' → t'.IsBarFixed σ) {a : I →₀ ℤ}
    (ha : (t.chart.monomial a : B) ∈ s.upperClusterAlgebra S) :
    ((s.upperClusterAlgebraBar S σ hσu hfix ⟨t.chart.monomial a, ha⟩ :
        s.upperClusterAlgebra S) : B) = t.chart.monomial a := by
  rw [val_upperClusterAlgebraBar_eq_chartBar ht S hσu hfix]
  exact t.val_chartBar_monomial S (ht.barCondition hσu) _

@[simp]
theorem upperClusterAlgebraBar_mul [DecidableEq K] (s : Seed c row u B)
    (S : Set {i : I // i ∉ Set.range row}) {σ : R →+* R}
    (hσu : ∀ a b, σ ((u ^ s.form a b : Rˣ) : R) = ((u ^ s.form b a : Rˣ) : R))
    (hfix : ∀ t, s.Reachable t → t.IsBarFixed σ) (x y : s.upperClusterAlgebra S) :
    s.upperClusterAlgebraBar S σ hσu hfix (x * y) =
      s.upperClusterAlgebraBar S σ hσu hfix y * s.upperClusterAlgebraBar S σ hσu hfix x := by
  rw [upperClusterAlgebraBar_def, map_mul, MulOpposite.unop_mul]
  rfl

@[simp]
theorem upperClusterAlgebraBar_add [DecidableEq K] (s : Seed c row u B)
    (S : Set {i : I // i ∉ Set.range row}) {σ : R →+* R}
    (hσu : ∀ a b, σ ((u ^ s.form a b : Rˣ) : R) = ((u ^ s.form b a : Rˣ) : R))
    (hfix : ∀ t, s.Reachable t → t.IsBarFixed σ) (x y : s.upperClusterAlgebra S) :
    s.upperClusterAlgebraBar S σ hσu hfix (x + y) =
      s.upperClusterAlgebraBar S σ hσu hfix x + s.upperClusterAlgebraBar S σ hσu hfix y :=
  congrArg MulOpposite.unop ((s.upperClusterAlgebraBarHom S σ hσu hfix).map_add x y)

@[simp]
theorem upperClusterAlgebraBar_algebraMap [DecidableEq K] (s : Seed c row u B)
    (S : Set {i : I // i ∉ Set.range row}) {σ : R →+* R}
    (hσu : ∀ a b, σ ((u ^ s.form a b : Rˣ) : R) = ((u ^ s.form b a : Rˣ) : R))
    (hfix : ∀ t, s.Reachable t → t.IsBarFixed σ) (r : R) :
    s.upperClusterAlgebraBar S σ hσu hfix (algebraMap R (s.upperClusterAlgebra S) r) =
      algebraMap R (s.upperClusterAlgebra S) (σ r) := by
  apply Subtype.ext
  have hr : (⟨(algebraMap R (s.upperClusterAlgebra S) r : B),
      s.upperClusterAlgebra_le_chartAlgebra_self S
        (algebraMap R (s.upperClusterAlgebra S) r).property⟩ : s.chartAlgebra S) =
      algebraMap R (s.chartAlgebra S) r := rfl
  rw [val_upperClusterAlgebraBar, hr, s.chartBar_algebraMap]
  rfl

@[simp]
theorem upperClusterAlgebraBar_upperClusterAlgebraBar [DecidableEq K] (s : Seed c row u B)
    (S : Set {i : I // i ∉ Set.range row}) {σ : R →+* R}
    (hσu : ∀ a b, σ ((u ^ s.form a b : Rˣ) : R) = ((u ^ s.form b a : Rˣ) : R))
    (hfix : ∀ t, s.Reachable t → t.IsBarFixed σ) (hσ : Function.Involutive σ)
    (x : s.upperClusterAlgebra S) :
    s.upperClusterAlgebraBar S σ hσu hfix (s.upperClusterAlgebraBar S σ hσu hfix x) = x := by
  apply Subtype.ext
  have h1 : (⟨(s.upperClusterAlgebraBar S σ hσu hfix x : B),
      s.upperClusterAlgebra_le_chartAlgebra_self S
        (s.upperClusterAlgebraBar S σ hσu hfix x).property⟩ : s.chartAlgebra S) =
      s.chartBar S σ hσu ⟨x.val, s.upperClusterAlgebra_le_chartAlgebra_self S x.property⟩ :=
    Subtype.ext (val_upperClusterAlgebraBar s S hσu hfix x)
  rw [val_upperClusterAlgebraBar, h1]
  exact congrArg Subtype.val (s.chartBar_chartBar S hσu hσ
    ⟨x.val, s.upperClusterAlgebra_le_chartAlgebra_self S x.property⟩)

/-- Whenever `σ` is involutive, `upperClusterAlgebraBarHom` upgrades to an involutive
anti-automorphism `s.upperClusterAlgebra S ≃+* (s.upperClusterAlgebra S)ᵐᵒᵖ`. -/
noncomputable def upperClusterAlgebraBarRingEquiv [DecidableEq K] (s : Seed c row u B)
    (S : Set {i : I // i ∉ Set.range row}) (σ : R →+* R)
    (hσu : ∀ a b, σ ((u ^ s.form a b : Rˣ) : R) = ((u ^ s.form b a : Rˣ) : R))
    (hfix : ∀ t, s.Reachable t → t.IsBarFixed σ) (hσ : Function.Involutive σ) :
    s.upperClusterAlgebra S ≃+* (s.upperClusterAlgebra S)ᵐᵒᵖ where
  toFun := s.upperClusterAlgebraBarHom S σ hσu hfix
  invFun x := s.upperClusterAlgebraBar S σ hσu hfix (MulOpposite.unop x)
  left_inv x := s.upperClusterAlgebraBar_upperClusterAlgebraBar S hσu hfix hσ x
  right_inv x := by
    obtain ⟨y, rfl⟩ := MulOpposite.op_surjective x
    exact congrArg MulOpposite.op
      (s.upperClusterAlgebraBar_upperClusterAlgebraBar S hσu hfix hσ y)
  map_mul' x y := (s.upperClusterAlgebraBarHom S σ hσu hfix).map_mul x y
  map_add' x y := (s.upperClusterAlgebraBarHom S σ hσu hfix).map_add x y

private def upperClusterInvariantSubalgebra [DecidableEq K] (s : Seed c row u B)
    (S : Set {i : I // i ∉ Set.range row}) {σ : R →+* R}
    (hσu : ∀ a b, σ ((u ^ s.form a b : Rˣ) : R) = ((u ^ s.form b a : Rˣ) : R))
    (hfix : ∀ t, s.Reachable t → t.IsBarFixed σ) : Subalgebra R B where
  carrier := {y : B | ∃ hy : y ∈ s.upperClusterAlgebra S,
    (s.upperClusterAlgebraBar S σ hσu hfix ⟨y, hy⟩ : B) ∈ s.clusterAlgebra S}
  one_mem' := ⟨one_mem _, by
    have hop := congrArg
      (fun z : (s.upperClusterAlgebra S)ᵐᵒᵖ ↦ ((MulOpposite.unop z : s.upperClusterAlgebra S) : B))
      (s.upperClusterAlgebraBarHom S σ hσu hfix).map_one
    simpa [upperClusterAlgebraBar] using hop ▸ (one_mem _ : (1 : B) ∈ s.clusterAlgebra S)⟩
  mul_mem' := fun ⟨ha, haC⟩ ⟨hb, hbC⟩ ↦ ⟨mul_mem ha hb, by
    have hm : (⟨_ * _, mul_mem ha hb⟩ : s.upperClusterAlgebra S) = ⟨_, ha⟩ * ⟨_, hb⟩ := rfl
    rw [hm, upperClusterAlgebraBar_mul]; exact mul_mem hbC haC⟩
  zero_mem' := ⟨zero_mem _, by
    have hop := congrArg
      (fun z : (s.upperClusterAlgebra S)ᵐᵒᵖ ↦ ((MulOpposite.unop z : s.upperClusterAlgebra S) : B))
      (s.upperClusterAlgebraBarHom S σ hσu hfix).map_zero
    simpa [upperClusterAlgebraBar] using hop ▸ (zero_mem _ : (0 : B) ∈ s.clusterAlgebra S)⟩
  add_mem' := fun ⟨ha, haC⟩ ⟨hb, hbC⟩ ↦ ⟨add_mem ha hb, by
    have ha' : (⟨_ + _, add_mem ha hb⟩ : s.upperClusterAlgebra S) = ⟨_, ha⟩ + ⟨_, hb⟩ := rfl
    rw [ha', upperClusterAlgebraBar_add]; exact add_mem haC hbC⟩
  algebraMap_mem' r := ⟨algebraMap_mem _ r, by
    simp [upperClusterAlgebraBar_algebraMap]⟩

/-- Whenever Laurentness holds (`s.clusterAlgebra S ≤ s.upperClusterAlgebra S`), the canonical
upper cluster bar preserves `s.clusterAlgebra S` and fixes every cluster variable and cluster
monomial. -/
theorem bar_mem_clusterAlgebra_of_le_upperClusterAlgebra [DecidableEq K] (s : Seed c row u B)
    (S : Set {i : I // i ∉ Set.range row}) {σ : R →+* R}
    (hσu : ∀ a b, σ ((u ^ s.form a b : Rˣ) : R) = ((u ^ s.form b a : Rˣ) : R))
    (hfix : ∀ t, s.Reachable t → t.IsBarFixed σ)
    (hcluster : s.clusterAlgebra S ≤ s.upperClusterAlgebra S)
    {x : B} (hx : x ∈ s.clusterAlgebra S) :
    (s.upperClusterAlgebraBar S σ hσu hfix ⟨x, hcluster hx⟩ : B) ∈ s.clusterAlgebra S := by
  have hle : s.clusterAlgebra S ≤ s.upperClusterInvariantSubalgebra S hσu hfix := by
    refine (s.clusterAlgebra_le_iff S _).mpr ⟨fun t ht k ↦ ?_, fun j ↦ ?_, fun j hj ↦ ?_⟩
    · have hc := s.mutable_coordinate_mem_clusterAlgebra ht S k
      exact ⟨hcluster hc, by rw [val_upperClusterAlgebraBar_monomial ht S hσu hfix]; exact hc⟩
    · have hf := s.frozen_coordinate_mem_clusterAlgebra S j
      exact ⟨hcluster hf, by
        rw [val_upperClusterAlgebraBar_monomial (Reachable.refl s) S hσu hfix]; exact hf⟩
    · have hi := s.inv_frozen_mem_clusterAlgebra S hj
      have hinv : (((s.chart.monomial (Finsupp.single j.val 1))⁻¹ : Bˣ) : B) =
          (s.chart.monomial (-Finsupp.single j.val 1) : B) :=
        congrArg Units.val (s.chart.monomial_inv s.isAlt _)
      have heq : (⟨(((s.chart.monomial (Finsupp.single j.val 1))⁻¹ : Bˣ) : B),
            hcluster hi⟩ : s.upperClusterAlgebra S) =
          ⟨(s.chart.monomial (-Finsupp.single j.val 1) : B), hinv ▸ hcluster hi⟩ :=
        Subtype.ext hinv
      refine ⟨hcluster hi, ?_⟩
      rw [heq, val_upperClusterAlgebraBar_monomial (Reachable.refl s) S hσu hfix, ← hinv]
      exact hi
  exact (hle hx).2

end ChartAndUpperBar

section BarSeed

variable {𝕂 R I K B : Type*} [CommMonoidWithZero 𝕂] [CommSemiring R] [Fintype I]
  [DecidableEq I] [Semiring B] [Algebra R B]
  {c : CoefficientSystem 𝕂 R} {row : K ↪ I} {u : Rˣ}

/-- Without assuming fixed exchange coefficients, transport a seed `s` along an injective
`σ`-semilinear anti-homomorphism `j : B →+* Bᵐᵒᵖ` and a compatible coefficient map `ψ`,
yielding a seed with `ψ`-mapped exchange polynomials on the same `(c, row, u)`. -/
noncomputable def barSeed (s : Seed c row u B) (σ : R ≃+* R)
    (hσu : ∀ a b, σ ((u ^ s.form a b : Rˣ) : R) = ((u ^ s.form b a : Rˣ) : R)) (ψ : 𝕂 →*₀ 𝕂)
    (hψ_norm : ∀ H, (c.normalize H).map ψ = c.normalize (H.map ψ)) (j : B →+* Bᵐᵒᵖ)
    (hj_inj : Function.Injective j) (hj_alg : ∀ r, j (algebraMap R B r) = algebraMap R Bᵐᵒᵖ (σ r)) :
    Seed c row u B where
  state := s.state.map ψ
  isNormalized := ExchangeData.isNormalized_iff.mpr fun k ↦ by
    have hnorm : c.normalize ((s.state.polynomial k).map ψ) = (s.state.polynomial k).map ψ := by
      rw [← hψ_norm, (s.isNormalized.apply k).normalize_eq]
    rw [ExchangeData.map_polynomial]
    exact c.normalize_eq_self_iff.mp hnorm
  form := s.form
  isAlt := s.isAlt
  weights := s.weights
  compatibility := by simpa only [ExchangeData.map_exchange] using s.compatibility
  chart := s.chart.mapBar σ hσu j hj_inj hj_alg

@[simp]
theorem barSeed_state (s : Seed c row u B) (σ : R ≃+* R)
    (hσu : ∀ a b, σ ((u ^ s.form a b : Rˣ) : R) = ((u ^ s.form b a : Rˣ) : R)) (ψ : 𝕂 →*₀ 𝕂)
    (hψ_norm : ∀ H, (c.normalize H).map ψ = c.normalize (H.map ψ)) (j : B →+* Bᵐᵒᵖ)
    (hj_inj : Function.Injective j) (hj_alg : ∀ r, j (algebraMap R B r) = algebraMap R Bᵐᵒᵖ (σ r)) :
    (s.barSeed σ hσu ψ hψ_norm j hj_inj hj_alg).state = s.state.map ψ := (rfl)

@[simp]
theorem barSeed_form (s : Seed c row u B) (σ : R ≃+* R)
    (hσu : ∀ a b, σ ((u ^ s.form a b : Rˣ) : R) = ((u ^ s.form b a : Rˣ) : R)) (ψ : 𝕂 →*₀ 𝕂)
    (hψ_norm : ∀ H, (c.normalize H).map ψ = c.normalize (H.map ψ)) (j : B →+* Bᵐᵒᵖ)
    (hj_inj : Function.Injective j) (hj_alg : ∀ r, j (algebraMap R B r) = algebraMap R Bᵐᵒᵖ (σ r)) :
    (s.barSeed σ hσu ψ hψ_norm j hj_inj hj_alg).form = s.form := (rfl)

@[simp]
theorem barSeed_formMatrix (s : Seed c row u B) (σ : R ≃+* R)
    (hσu : ∀ a b, σ ((u ^ s.form a b : Rˣ) : R) = ((u ^ s.form b a : Rˣ) : R)) (ψ : 𝕂 →*₀ 𝕂)
    (hψ_norm : ∀ H, (c.normalize H).map ψ = c.normalize (H.map ψ)) (j : B →+* Bᵐᵒᵖ)
    (hj_inj : Function.Injective j) (hj_alg : ∀ r, j (algebraMap R B r) = algebraMap R Bᵐᵒᵖ (σ r)) :
    (s.barSeed σ hσu ψ hψ_norm j hj_inj hj_alg).formMatrix = s.formMatrix := by
  simp [formMatrix_def]

@[simp]
theorem val_barSeed_monomial (s : Seed c row u B) (σ : R ≃+* R)
    (hσu : ∀ a b, σ ((u ^ s.form a b : Rˣ) : R) = ((u ^ s.form b a : Rˣ) : R)) (ψ : 𝕂 →*₀ 𝕂)
    (hψ_norm : ∀ H, (c.normalize H).map ψ = c.normalize (H.map ψ)) (j : B →+* Bᵐᵒᵖ)
    (hj_inj : Function.Injective j) (hj_alg : ∀ r, j (algebraMap R B r) = algebraMap R Bᵐᵒᵖ (σ r))
    (a : I →₀ ℤ) :
    ((s.barSeed σ hσu ψ hψ_norm j hj_inj hj_alg).chart.monomial a : B) =
      MulOpposite.unop (j (s.chart.monomial a)) :=
  s.chart.val_mapBar_monomial σ hσu j hj_inj hj_alg a

/-- Every exchange element of `s.barSeed` is the image under `MulOpposite.unop ∘ j` of the
corresponding exchange element of `s`, provided `ψ` intertwines `c.toScalar` with `σ`. -/
@[simp]
theorem exchangeElement_barSeed (s : Seed c row u B) (σ : R ≃+* R)
    (hσu : ∀ a b, σ ((u ^ s.form a b : Rˣ) : R) = ((u ^ s.form b a : Rˣ) : R))
    (ψ : 𝕂 →*₀ 𝕂) (hψ_norm : ∀ H, (c.normalize H).map ψ = c.normalize (H.map ψ))
    (hψ_scalar : ∀ a, c.toScalar (ψ a) = σ (c.toScalar a))
    (j : B →+* Bᵐᵒᵖ) (hj_inj : Function.Injective j)
    (hj_alg : ∀ r, j (algebraMap R B r) = algebraMap R Bᵐᵒᵖ (σ r)) (k : K) :
    (s.barSeed σ hσu ψ hψ_norm j hj_inj hj_alg).exchangeElement k =
      MulOpposite.unop (j (s.exchangeElement k)) := by
  rw [exchangeElement_def, exchangeElement_def, map_sum j, Finset.unop_sum]
  simp only [barSeed_state, ExchangeData.map_polynomial, ExchangeData.exchangeExponent_map,
    ExchangePolynomial.degree_map, ExchangePolynomial.coeff_map, hψ_scalar]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, hj_alg, MulOpposite.algebraMap_apply,
    MulOpposite.unop_mul, MulOpposite.unop_op, val_barSeed_monomial, Algebra.commutes]

/-- Transport to the `σ(H)` pattern preserves one-step mutations. -/
theorem IsMutation.barSeed [DecidableEq K] {s t : Seed c row u B} {k : K}
    (h : s.IsMutation k t) (σ : R ≃+* R)
    (hσu : ∀ a b, σ ((u ^ s.form a b : Rˣ) : R) = ((u ^ s.form b a : Rˣ) : R))
    (ψ : 𝕂 →*₀ 𝕂) (hψ_norm : ∀ H, (c.normalize H).map ψ = c.normalize (H.map ψ))
    (hψ_scalar : ∀ a, c.toScalar (ψ a) = σ (c.toScalar a))
    (j : B →+* Bᵐᵒᵖ) (hj_inj : Function.Injective j)
    (hj_alg : ∀ r, j (algebraMap R B r) = algebraMap R Bᵐᵒᵖ (σ r)) :
    (s.barSeed σ hσu ψ hψ_norm j hj_inj hj_alg).IsMutation k
      (t.barSeed σ (h.barCondition hσu) ψ hψ_norm j hj_inj hj_alg) where
  state_eq := by
    rw [barSeed_state, barSeed_state, h.state_eq]
    exact ExchangeData.map_mutation_of_normalize ψ hψ_norm s.state k
  formMatrix_eq := by
    rw [barSeed_formMatrix, barSeed_formMatrix, barSeed_state, ExchangeData.map_exchange]
    exact h.formMatrix_eq
  coordinate_eq := by
    rw [val_barSeed_monomial t σ (h.barCondition hσu),
      exchangeElement_barSeed s σ hσu ψ hψ_norm hψ_scalar j hj_inj hj_alg k, h.coordinate_eq]
  coordinate_eq_of_ne i hi := by
    apply Units.ext
    rw [val_barSeed_monomial t σ (h.barCondition hσu),
      val_barSeed_monomial s σ hσu, h.coordinate_eq_of_ne i hi]

/-- Transport to the `σ(H)` pattern preserves reachability along admitted mutations. -/
theorem Reachable.barSeed [DecidableEq K] {s t : Seed c row u B} (h : s.Reachable t)
    (σ : R ≃+* R)
    (hσu : ∀ a b, σ ((u ^ s.form a b : Rˣ) : R) = ((u ^ s.form b a : Rˣ) : R))
    (ψ : 𝕂 →*₀ 𝕂) (hψ_norm : ∀ H, (c.normalize H).map ψ = c.normalize (H.map ψ))
    (hψ_scalar : ∀ a, c.toScalar (ψ a) = σ (c.toScalar a))
    (j : B →+* Bᵐᵒᵖ) (hj_inj : Function.Injective j)
    (hj_alg : ∀ r, j (algebraMap R B r) = algebraMap R Bᵐᵒᵖ (σ r)) :
    (s.barSeed σ hσu ψ hψ_norm j hj_inj hj_alg).Reachable
      (t.barSeed σ (h.barCondition hσu) ψ hψ_norm j hj_inj hj_alg) := by
  refine h.induction_on (motive := fun t' ↦ ∀ ht' : s.Reachable t',
      (s.barSeed σ hσu ψ hψ_norm j hj_inj hj_alg).Reachable
        (t'.barSeed σ (ht'.barCondition hσu) ψ hψ_norm j hj_inj hj_alg))
    (fun _ ↦ Reachable.refl _) (fun a b k hsa hab ih _hsb ↦ ?_) h
  exact (ih hsa).trans (hab.barSeed σ (hsa.barCondition hσu) ψ hψ_norm
    hψ_scalar j hj_inj hj_alg).step.reachable

/-- If `s.barSeed = s`, then `t.barSeed = t` for every reachable seed `t`. -/
theorem Reachable.barSeed_eq_self [DecidableEq K] {s t : Seed c row u B} (h : s.Reachable t)
    (σ : R ≃+* R)
    (hσu : ∀ a b, σ ((u ^ s.form a b : Rˣ) : R) = ((u ^ s.form b a : Rˣ) : R))
    (ψ : 𝕂 →*₀ 𝕂) (hψ_norm : ∀ H, (c.normalize H).map ψ = c.normalize (H.map ψ))
    (hψ_scalar : ∀ a, c.toScalar (ψ a) = σ (c.toScalar a))
    (j : B →+* Bᵐᵒᵖ) (hj_inj : Function.Injective j)
    (hj_alg : ∀ r, j (algebraMap R B r) = algebraMap R Bᵐᵒᵖ (σ r))
    (hs : s.barSeed σ hσu ψ hψ_norm j hj_inj hj_alg = s) :
    t.barSeed σ (h.barCondition hσu) ψ hψ_norm j hj_inj hj_alg = t := by
  refine h.induction_on (motive := fun t' ↦ ∀ ht' : s.Reachable t',
      t'.barSeed σ (ht'.barCondition hσu) ψ hψ_norm j hj_inj hj_alg = t')
    (fun _ ↦ hs) (fun a b k hsa hab ih _hsb ↦ ?_) h
  have hm := hab.barSeed σ (hsa.barCondition hσu) ψ hψ_norm hψ_scalar j hj_inj hj_alg
  rw [ih hsa] at hm
  exact hm.eq hab

/-- If `s.barSeed = s`, then `j` fixes every normalized monomial of every reachable seed `t`. -/
theorem Reachable.unop_apply_monomial_eq_self [DecidableEq K] {s t : Seed c row u B}
    (h : s.Reachable t) (σ : R ≃+* R)
    (hσu : ∀ a b, σ ((u ^ s.form a b : Rˣ) : R) = ((u ^ s.form b a : Rˣ) : R))
    (ψ : 𝕂 →*₀ 𝕂) (hψ_norm : ∀ H, (c.normalize H).map ψ = c.normalize (H.map ψ))
    (hψ_scalar : ∀ a, c.toScalar (ψ a) = σ (c.toScalar a))
    (j : B →+* Bᵐᵒᵖ) (hj_inj : Function.Injective j)
    (hj_alg : ∀ r, j (algebraMap R B r) = algebraMap R Bᵐᵒᵖ (σ r))
    (hs_state : s.state.map ψ = s.state)
    (hs_mono : ∀ a : I →₀ ℤ, MulOpposite.unop (j (s.chart.monomial a)) = s.chart.monomial a)
    (a : I →₀ ℤ) :
    MulOpposite.unop (j (t.chart.monomial a)) = t.chart.monomial a := by
  have hs : s.barSeed σ hσu ψ hψ_norm j hj_inj hj_alg = s := Seed.ext hs_state rfl fun b ↦
    Units.ext ((s.val_barSeed_monomial σ hσu ψ hψ_norm j hj_inj hj_alg b).trans (hs_mono b))
  have ht := congrArg (fun x : Seed c row u B ↦ (x.chart.monomial a : B))
    (h.barSeed_eq_self σ hσu ψ hψ_norm hψ_scalar j hj_inj hj_alg hs)
  rw [val_barSeed_monomial] at ht
  exact ht

end BarSeed

end TauCeti.Seed
