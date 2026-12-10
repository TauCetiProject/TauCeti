/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.QuantumTorus.Bar
public import TauCeti.Algebra.Algebra.Subalgebra.MulOpposite
public import TauCeti.Algebra.Cluster.BasedChart.OreLocalization
public import TauCeti.Algebra.Cluster.BasedChart.Subalgebra

/-!
# Bar involutions on faithful based charts

Every faithful based chart `M` for `(R, u, Λ)` in an ambient `R`-algebra `B` inherits a
`σ`-semilinear bar anti-endomorphism on its Laurent range `M.eval.range` and on every
exponent-submonoid subalgebra `M.subalgebra N`, fixing every normalized monomial `M.monomial a`.

Along any injective `σ`-semilinear anti-homomorphism `j : B →+* Bᵐᵒᵖ` of the ambient
algebra, `M` transports to a new based chart `M.mapBar` for `(R, u, Λ)`. When `R` is a
domain and `L` is torsion-free, the canonical chart in the skew field of fractions carries
a bar anti-automorphism `BasedChart.oreBarRingEquiv` fixing all normalized monomials.
It is involutive when the scalar automorphism is involutive.

## References

* A. Berenstein and A. Zelevinsky, *Quantum cluster algebras*, Advances in Mathematics
  195 (2005), §6, especially (6.2) and Proposition 6.2.
-/

public section

open nonZeroDivisors OreLocalization

namespace TauCeti.BasedChart

section Semiring

variable {R L B : Type*} [CommSemiring R] [AddCommGroup L] [Semiring B] [Algebra R B]
  {u : Rˣ} {Λ : LinearMap.BilinForm ℤ L}

section RangeBar

/-- The `σ`-semilinear bar anti-homomorphism on the range `M.eval.range` of a based chart. -/
noncomputable def barHom (M : BasedChart u Λ B) (σ : R →+* R)
    (hσu : QuantumTorus.BarCondition σ u Λ) :
    M.eval.range →+* (M.eval.range)ᵐᵒᵖ :=
  let e := AlgEquiv.ofInjective M.eval M.eval_injective
  e.toRingEquiv.toRingHom.op.comp ((QuantumTorus.barHom σ hσu).comp e.symm.toRingEquiv.toRingHom)

/-- The unopped `σ`-semilinear bar map on `M.eval.range`. -/
noncomputable def bar (M : BasedChart u Λ B) (σ : R →+* R)
    (hσu : QuantumTorus.BarCondition σ u Λ)
    (x : M.eval.range) : M.eval.range :=
  MulOpposite.unop (M.barHom σ hσu x)

/-- When `σ` is a ring automorphism, `barHom` upgrades to an anti-automorphism
`M.eval.range ≃+* (M.eval.range)ᵐᵒᵖ`. -/
noncomputable def barRingEquiv (M : BasedChart u Λ B) (σ : R ≃+* R)
    (hσu : QuantumTorus.BarCondition σ u Λ) :
    M.eval.range ≃+* (M.eval.range)ᵐᵒᵖ :=
  let e := AlgEquiv.ofInjective M.eval M.eval_injective
  e.symm.toRingEquiv.trans ((QuantumTorus.barRingEquiv σ hσu).trans (RingEquiv.op e.toRingEquiv))

variable {σ : R →+* R} (hσu : QuantumTorus.BarCondition σ u Λ)

theorem bar_def (M : BasedChart u Λ B) (x : M.eval.range) :
    M.bar σ hσu x = MulOpposite.unop (M.barHom σ hσu x) :=
  (rfl)

@[simp]
theorem unop_barHom (M : BasedChart u Λ B) (x : M.eval.range) :
    MulOpposite.unop (M.barHom σ hσu x) = M.bar σ hσu x :=
  (rfl)

@[simp]
theorem op_bar (M : BasedChart u Λ B) (x : M.eval.range) :
    MulOpposite.op (M.bar σ hσu x) = M.barHom σ hσu x :=
  MulOpposite.op_unop _

@[simp]
theorem val_bar_eval (M : BasedChart u Λ B) (f : QuantumTorus R L u Λ) :
    ((M.bar σ hσu ⟨M.eval f, M.eval.mem_range_self f⟩ : M.eval.range) : B) =
      M.eval (QuantumTorus.bar σ hσu f) := by
  have he :
      (AlgEquiv.ofInjective M.eval M.eval_injective).symm ⟨M.eval f, M.eval.mem_range_self f⟩ =
        f := by
    apply (AlgEquiv.ofInjective M.eval M.eval_injective).injective
    apply Subtype.ext
    simp [AlgEquiv.apply_symm_apply]
  simp [bar_def, barHom, he]

/-- Compute the chart bar using any torus representative of its argument. -/
theorem val_bar_of_eval_eq (M : BasedChart u Λ B) {x : M.eval.range}
    {f : QuantumTorus R L u Λ} (hf : M.eval f = (x : B)) :
    (M.bar σ hσu x : B) = M.eval (QuantumTorus.bar σ hσu f) := by
  have hx : x = ⟨M.eval f, M.eval.mem_range_self f⟩ := Subtype.ext hf.symm
  rw [hx, val_bar_eval]

@[simp]
theorem val_bar_monomial (M : BasedChart u Λ B) (a : L) :
    ((M.bar σ hσu ⟨M.monomial a, M.monomial_mem_range a⟩ : M.eval.range) : B) =
      M.monomial a := by
  have hmem : (⟨M.monomial a, M.monomial_mem_range a⟩ : M.eval.range) =
      ⟨M.eval (QuantumTorus.monomial u Λ a), M.eval.mem_range_self _⟩ :=
    Subtype.ext (M.eval_monomial a).symm
  rw [hmem, val_bar_eval, QuantumTorus.bar_monomial, M.eval_monomial]

@[simp]
theorem bar_one (M : BasedChart u Λ B) : M.bar σ hσu 1 = 1 :=
  congrArg MulOpposite.unop (M.barHom σ hσu).map_one

@[simp]
theorem bar_zero (M : BasedChart u Λ B) : M.bar σ hσu 0 = 0 :=
  congrArg MulOpposite.unop (M.barHom σ hσu).map_zero

@[simp]
theorem bar_add (M : BasedChart u Λ B) (x y : M.eval.range) :
    M.bar σ hσu (x + y) = M.bar σ hσu x + M.bar σ hσu y :=
  congrArg MulOpposite.unop ((M.barHom σ hσu).map_add x y)

@[simp]
theorem bar_mul (M : BasedChart u Λ B) (x y : M.eval.range) :
    M.bar σ hσu (x * y) = M.bar σ hσu y * M.bar σ hσu x := by
  simp only [bar_def, map_mul, MulOpposite.unop_mul]

@[simp]
theorem val_bar_smul (M : BasedChart u Λ B) (r : R) (x : M.eval.range) :
    ((M.bar σ hσu (r • x) : M.eval.range) : B) = σ r • (M.bar σ hσu x : B) := by
  obtain ⟨f, hf⟩ := x.property
  have hf' : M.eval f = (x : B) := hf
  have hr : M.eval (r • f) = (r • x : M.eval.range) := by
    rw [map_smul, hf']
    rfl
  rw [val_bar_of_eval_eq hσu M hr, val_bar_of_eval_eq hσu M hf',
    QuantumTorus.bar_smul, map_smul]

@[simp]
theorem bar_algebraMap (M : BasedChart u Λ B) (r : R) :
    M.bar σ hσu (algebraMap R M.eval.range r) = algebraMap R M.eval.range (σ r) := by
  apply Subtype.ext
  rw [Algebra.algebraMap_eq_smul_one, val_bar_smul, bar_one, Subalgebra.coe_one,
    ← Algebra.algebraMap_eq_smul_one, Subalgebra.coe_algebraMap]

@[simp]
theorem barHom_algebraMap (M : BasedChart u Λ B) (r : R) :
    M.barHom σ hσu (algebraMap R M.eval.range r) =
      algebraMap R (M.eval.range)ᵐᵒᵖ (σ r) := by
  rw [← op_bar, bar_algebraMap, MulOpposite.algebraMap_apply]

private theorem bar_comp (M : BasedChart u Λ B) {τ : R →+* R}
    (hτu : QuantumTorus.BarCondition τ u Λ) (hcomp : ∀ r, τ (σ r) = r)
    (x : M.eval.range) : M.bar τ hτu (M.bar σ hσu x) = x := by
  obtain ⟨f, hf⟩ := x.property
  have hf' : M.eval f = (x : B) := hf
  apply Subtype.ext
  rw [val_bar_of_eval_eq hτu M (val_bar_of_eval_eq hσu M hf').symm,
    QuantumTorus.bar_bar_of_comp hσu hτu hcomp, hf']

/-- When `σ` is involutive, `M.bar σ` is an involution on `M.eval.range`. -/
@[simp]
theorem bar_bar (M : BasedChart u Λ B) (hσ : Function.Involutive σ) (x : M.eval.range) :
    M.bar σ hσu (M.bar σ hσu x) = x :=
  M.bar_comp hσu hσu hσ x

@[simp]
theorem toRingHom_barRingEquiv (M : BasedChart u Λ B) (σ : R ≃+* R)
    (hσu : QuantumTorus.BarCondition σ u Λ) :
    (M.barRingEquiv σ hσu : M.eval.range →+* (M.eval.range)ᵐᵒᵖ) = M.barHom σ.toRingHom hσu := by
  ext x
  simp [barRingEquiv, barHom]

@[simp]
theorem barRingEquiv_apply (M : BasedChart u Λ B) (σ : R ≃+* R)
    (hσu : QuantumTorus.BarCondition σ u Λ)
    (x : M.eval.range) :
    M.barRingEquiv σ hσu x = MulOpposite.op (M.bar σ.toRingHom hσu x) := by
  rw [← RingEquiv.coe_toRingHom, toRingHom_barRingEquiv]
  exact (op_bar (σ := σ.toRingHom) hσu M x).symm

end RangeBar

section SubalgebraBar

variable {S : Type*} [SetLike S L] [AddSubmonoidClass S L]

/-- The chart bar preserves every subalgebra generated by an additive submonoid of exponents. -/
theorem bar_mem_subalgebra (M : BasedChart u Λ B) (N : S) {σ : R →+* R}
    (hσu : QuantumTorus.BarCondition σ u Λ)
    {x : B} (hx : x ∈ M.subalgebra N) :
    (M.bar σ hσu ⟨x, M.subalgebra_le_range N hx⟩ : B) ∈ M.subalgebra N := by
  obtain ⟨f, hf⟩ := M.subalgebra_le_range N hx
  have hf' : M.eval f = x := hf
  rw [M.val_bar_of_eval_eq hσu hf', M.eval_mem_subalgebra_iff]
  rw [← hf', M.eval_mem_subalgebra_iff] at hx
  intro a ha
  rw [Finset.mem_coe, Finsupp.mem_support_iff, QuantumTorus.basis_repr_bar] at ha
  have hfa : ((QuantumTorus.basis u Λ).repr f) a ≠ 0 := fun h0 ↦ ha (by rw [h0, map_zero])
  exact hx (Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr hfa))

/-- Restrict the chart bar anti-homomorphism to any exponent-submonoid subalgebra. -/
noncomputable def subalgebraBarHom (M : BasedChart u Λ B) (N : S) (σ : R →+* R)
    (hσu : QuantumTorus.BarCondition σ u Λ) :
    M.subalgebra N →+* (M.subalgebra N)ᵐᵒᵖ :=
  Subalgebra.restrictOpHom (M.subalgebra N) (M.subalgebra_le_range N) (M.barHom σ hσu)
    (fun x ↦ M.bar_mem_subalgebra N hσu x.property)

/-- The unopped `σ`-semilinear bar map on `M.subalgebra N`. -/
noncomputable def subalgebraBar (M : BasedChart u Λ B) (N : S) (σ : R →+* R)
    (hσu : QuantumTorus.BarCondition σ u Λ)
    (x : M.subalgebra N) : M.subalgebra N :=
  MulOpposite.unop (M.subalgebraBarHom N σ hσu x)

theorem subalgebraBar_def (M : BasedChart u Λ B) (N : S) {σ : R →+* R}
    (hσu : QuantumTorus.BarCondition σ u Λ) (x : M.subalgebra N) :
    M.subalgebraBar N σ hσu x = MulOpposite.unop (M.subalgebraBarHom N σ hσu x) :=
  (rfl)

@[simp]
theorem val_subalgebraBar (M : BasedChart u Λ B) (N : S) {σ : R →+* R}
    (hσu : QuantumTorus.BarCondition σ u Λ) (x : M.subalgebra N) :
    ((M.subalgebraBar N σ hσu x : M.subalgebra N) : B) =
      (M.bar σ hσu ⟨x.val, M.subalgebra_le_range N x.property⟩ : B) :=
  Subalgebra.val_unop_restrictOpHom (M.subalgebra N) (M.subalgebra_le_range N)
    (M.barHom σ hσu) (fun y ↦ M.bar_mem_subalgebra N hσu y.property) x

/-- When `σ` is a ring automorphism, `subalgebraBarHom` upgrades to an anti-automorphism
`M.subalgebra N ≃+* (M.subalgebra N)ᵐᵒᵖ`. -/
noncomputable def subalgebraBarRingEquiv (M : BasedChart u Λ B) (N : S) (σ : R ≃+* R)
    (hσu : QuantumTorus.BarCondition σ u Λ) :
    M.subalgebra N ≃+* (M.subalgebra N)ᵐᵒᵖ :=
  let hsymm := QuantumTorus.barCondition_symm hσu
  Subalgebra.restrictOpEquiv (M.subalgebra N) (M.subalgebra_le_range N)
    (M.barHom σ.toRingHom hσu) (M.barHom σ.symm.toRingHom hsymm)
    (fun x ↦ M.bar_mem_subalgebra N hσu x.property)
    (fun x ↦ M.bar_mem_subalgebra N hsymm x.property)
    (M.bar_comp hσu hsymm σ.left_inv) (M.bar_comp hsymm hσu σ.right_inv)

variable {σ : R →+* R} (hσu : QuantumTorus.BarCondition σ u Λ)

theorem val_subalgebraBar_monomial (M : BasedChart u Λ B) (N : S) {a : L} (ha : a ∈ N) :
    ((M.subalgebraBar N σ hσu ⟨M.monomial a, M.monomial_mem_subalgebra ha⟩ :
        M.subalgebra N) : B) = M.monomial a := by
  rw [val_subalgebraBar]
  exact M.val_bar_monomial hσu a

@[simp]
theorem subalgebraBar_one (M : BasedChart u Λ B) (N : S) :
    M.subalgebraBar N σ hσu 1 = 1 :=
  congrArg MulOpposite.unop (M.subalgebraBarHom N σ hσu).map_one

@[simp]
theorem subalgebraBar_zero (M : BasedChart u Λ B) (N : S) :
    M.subalgebraBar N σ hσu 0 = 0 :=
  congrArg MulOpposite.unop (M.subalgebraBarHom N σ hσu).map_zero

@[simp]
theorem subalgebraBar_add (M : BasedChart u Λ B) (N : S) (x y : M.subalgebra N) :
    M.subalgebraBar N σ hσu (x + y) =
      M.subalgebraBar N σ hσu x + M.subalgebraBar N σ hσu y :=
  congrArg MulOpposite.unop ((M.subalgebraBarHom N σ hσu).map_add x y)

@[simp]
theorem subalgebraBar_mul (M : BasedChart u Λ B) (N : S) (x y : M.subalgebra N) :
    M.subalgebraBar N σ hσu (x * y) =
      M.subalgebraBar N σ hσu y * M.subalgebraBar N σ hσu x := by
  simp only [subalgebraBar_def, map_mul, MulOpposite.unop_mul]

theorem val_subalgebraBar_smul (M : BasedChart u Λ B) (N : S) (r : R) (x : M.subalgebra N) :
    ((M.subalgebraBar N σ hσu (r • x) : M.subalgebra N) : B) =
      σ r • ((M.subalgebraBar N σ hσu x : M.subalgebra N) : B) := by
  rw [val_subalgebraBar, val_subalgebraBar]
  exact M.val_bar_smul hσu r ⟨x.val, M.subalgebra_le_range N x.property⟩

@[simp]
theorem subalgebraBar_algebraMap (M : BasedChart u Λ B) (N : S) (r : R) :
    M.subalgebraBar N σ hσu (algebraMap R (M.subalgebra N) r) =
      algebraMap R (M.subalgebra N) (σ r) := by
  apply Subtype.ext
  rw [Algebra.algebraMap_eq_smul_one, val_subalgebraBar_smul, subalgebraBar_one, Subalgebra.coe_one,
    ← Algebra.algebraMap_eq_smul_one, Subalgebra.coe_algebraMap]

@[simp]
theorem subalgebraBarHom_algebraMap (M : BasedChart u Λ B) (N : S) (r : R) :
    M.subalgebraBarHom N σ hσu (algebraMap R (M.subalgebra N) r) =
      algebraMap R (M.subalgebra N)ᵐᵒᵖ (σ r) := by
  rw [MulOpposite.algebraMap_apply, ← subalgebraBar_algebraMap hσu M N r, subalgebraBar_def,
    MulOpposite.op_unop]

@[simp]
theorem subalgebraBar_subalgebraBar (M : BasedChart u Λ B) (N : S) (hσ : Function.Involutive σ)
    (x : M.subalgebra N) :
    M.subalgebraBar N σ hσu (M.subalgebraBar N σ hσu x) = x :=
  Subalgebra.restrictOpHom_leftInverse (M.subalgebra N) (M.subalgebra_le_range N)
    (M.barHom σ hσu) (M.barHom σ hσu) (fun y ↦ M.bar_mem_subalgebra N hσu y.property)
    (fun y ↦ M.bar_mem_subalgebra N hσu y.property) (M.bar_bar hσu hσ) x

@[simp]
theorem toRingHom_subalgebraBarRingEquiv (M : BasedChart u Λ B) (N : S) (σ : R ≃+* R)
    (hσu : QuantumTorus.BarCondition σ u Λ) :
    (M.subalgebraBarRingEquiv N σ hσu : M.subalgebra N →+* (M.subalgebra N)ᵐᵒᵖ) =
      M.subalgebraBarHom N σ.toRingHom hσu := by
  ext x
  exact Subalgebra.restrictOpEquiv_apply ..

@[simp]
theorem subalgebraBarRingEquiv_apply (M : BasedChart u Λ B) (N : S) (σ : R ≃+* R)
    (hσu : QuantumTorus.BarCondition σ u Λ)
    (x : M.subalgebra N) :
    M.subalgebraBarRingEquiv N σ hσu x =
      MulOpposite.op (M.subalgebraBar N σ.toRingHom hσu x) := by
  rw [← RingEquiv.coe_toRingHom, toRingHom_subalgebraBarRingEquiv]
  exact (MulOpposite.op_unop _).symm

end SubalgebraBar

section MapBar

private theorem linearCombination_mapBar_eq {u : Rˣ} {Λ : LinearMap.BilinForm ℤ L}
    (M : BasedChart u Λ B) (σ : R ≃+* R) (j : B →+* Bᵐᵒᵖ)
    (hj_alg : ∀ r, j (algebraMap R B r) = algebraMap R Bᵐᵒᵖ (σ r)) (c : L →₀ R) :
    MulOpposite.op (Finsupp.linearCombination R
        (fun a ↦ ((Units.opEquiv (Units.map j.toMonoidHom (M.monomial a))).unop : B)) c) =
      j (M.eval ((QuantumTorus.basis u Λ).repr.symm (c.mapRange σ.symm (map_zero _)))) := by
  induction c using Finsupp.induction with
  | zero => simp
  | single_add a r c _ _ hc =>
    have hsingle : (QuantumTorus.basis u Λ).repr.symm
        (Finsupp.single a (σ.symm r)) = σ.symm r • QuantumTorus.monomial u Λ a := by
      rw [← QuantumTorus.basis_apply, Module.Basis.repr_symm_single]
    rw [map_add, MulOpposite.op_add, hc,
      Finsupp.mapRange_add (fun _ _ ↦ map_add σ.symm _ _), Finsupp.mapRange_single,
      map_add, map_add, map_add, hsingle]
    simp only [Finsupp.linearCombination_single, Algebra.smul_def, map_mul, AlgHom.commutes,
      hj_alg, RingEquiv.apply_symm_apply, MulOpposite.algebraMap_apply, M.eval_monomial,
      Units.coe_unop_opEquiv, Units.coe_map, MulOpposite.op_mul, MulOpposite.op_unop]
    rw [← MulOpposite.algebraMap_apply]
    exact congrArg (· + _) (Algebra.commutes r (j ↑(M.monomial a))).symm

/-- Transport a based chart along an injective `σ`-semilinear anti-homomorphism `j : B →+* Bᵐᵒᵖ`
of the ambient algebra, keeping the same `(R, u, Λ)`. -/
noncomputable def mapBar (M : BasedChart u Λ B) (σ : R ≃+* R)
    (hσu : QuantumTorus.BarCondition σ u Λ)
    (j : B →+* Bᵐᵒᵖ) (hj_inj : Function.Injective j)
    (hj_alg : ∀ r, j (algebraMap R B r) = algebraMap R Bᵐᵒᵖ (σ r)) :
    BasedChart u Λ B where
  monomial a := (Units.opEquiv (Units.map j.toMonoidHom (M.monomial a))).unop
  monomial_zero := by
    apply Units.ext
    simp
  monomial_mul a b := by
    apply Units.ext
    simp only [Units.val_mul, Units.coe_unop_opEquiv, Units.coe_map, MonoidHom.coe_ofClass]
    have hmul := congrArg MulOpposite.unop (congrArg j (M.val_monomial_mul b a))
    rw [map_mul, MulOpposite.unop_mul, Algebra.smul_def, map_mul, hj_alg,
      MulOpposite.algebraMap_apply, MulOpposite.unop_mul, MulOpposite.unop_op,
      ← Algebra.commutes] at hmul
    have hcond := hσu b a
    rw [← Algebra.smul_def, hcond] at hmul
    rw [Algebra.smul_def, add_comm b a] at hmul
    exact hmul
  linearIndependent := by
    refine linearIndependent_iff_injective_finsuppLinearCombination.mpr fun c₁ c₂ h ↦ ?_
    have hop := congrArg MulOpposite.op h
    rw [linearCombination_mapBar_eq M σ j hj_alg c₁,
      linearCombination_mapBar_eq M σ j hj_alg c₂] at hop
    have heq := (QuantumTorus.basis u Λ).repr.symm.injective (M.eval_injective (hj_inj hop))
    ext a
    have ha := congrArg (fun f : L →₀ R ↦ f a) heq
    simp only [Finsupp.mapRange_apply] at ha
    exact σ.symm.injective ha

@[simp]
theorem val_mapBar_monomial (M : BasedChart u Λ B) (σ : R ≃+* R)
    (hσu : QuantumTorus.BarCondition σ u Λ)
    (j : B →+* Bᵐᵒᵖ) (hj_inj : Function.Injective j)
    (hj_alg : ∀ r, j (algebraMap R B r) = algebraMap R Bᵐᵒᵖ (σ r)) (a : L) :
    ((M.mapBar σ hσu j hj_inj hj_alg).monomial a : B) = MulOpposite.unop (j (M.monomial a)) :=
  (rfl)

/-- Applying the anti-homomorphism `j` to a chart evaluation agrees with evaluating the
bar-twisted polynomial in `M.mapBar`. -/
theorem unop_apply_eval_eq_eval_mapBar (M : BasedChart u Λ B) (σ : R ≃+* R)
    (hσu : QuantumTorus.BarCondition σ u Λ)
    (j : B →+* Bᵐᵒᵖ) (hj_inj : Function.Injective j)
    (hj_alg : ∀ r, j (algebraMap R B r) = algebraMap R Bᵐᵒᵖ (σ r))
    (f : QuantumTorus R L u Λ) :
    MulOpposite.unop (j (M.eval f)) =
      (M.mapBar σ hσu j hj_inj hj_alg).eval (QuantumTorus.bar σ.toRingHom hσu f) := by
  obtain ⟨c, rfl⟩ := (QuantumTorus.basis u Λ).repr.symm.surjective f
  induction c using Finsupp.induction with
  | zero => simp
  | single_add a r c _ _ hc =>
    have hsingle : (QuantumTorus.basis u Λ).repr.symm (Finsupp.single a r) =
        algebraMap R (QuantumTorus R L u Λ) r * QuantumTorus.monomial u Λ a := by
      rw [← Algebra.smul_def, ← QuantumTorus.basis_apply, Module.Basis.repr_symm_single]
    simp only [map_add, QuantumTorus.bar_add (σ := σ.toRingHom) hσu, MulOpposite.unop_add,
      hsingle, hc]
    simp only [map_mul, M.eval_monomial, QuantumTorus.bar_mul (σ := σ.toRingHom) hσu,
      QuantumTorus.bar_monomial (σ := σ.toRingHom) hσu,
      QuantumTorus.bar_algebraMap (σ := σ.toRingHom) hσu, AlgHom.commutes,
      hj_alg, MulOpposite.algebraMap_apply, MulOpposite.unop_mul,
      MulOpposite.unop_op, (M.mapBar σ hσu j hj_inj hj_alg).eval_monomial,
      val_mapBar_monomial]
    rw [show σ.toRingHom r = σ r from rfl]

/-- If `j` fixes every monomial of `M`, then `j` agrees with `M.bar` on `M.eval.range`. -/
theorem unop_apply_eq_bar_of_mapBar_eq_self (M : BasedChart u Λ B) (σ : R ≃+* R)
    (hσu : QuantumTorus.BarCondition σ u Λ)
    (j : B →+* Bᵐᵒᵖ) (hj_inj : Function.Injective j)
    (hj_alg : ∀ r, j (algebraMap R B r) = algebraMap R Bᵐᵒᵖ (σ r))
    (hfix : ∀ a, MulOpposite.unop (j (M.monomial a)) = M.monomial a)
    (x : M.eval.range) :
    MulOpposite.unop (j (x : B)) = (M.bar σ.toRingHom hσu x : B) := by
  obtain ⟨f, hf⟩ := x.property
  have hf' : M.eval f = (x : B) := hf
  have hmap : M.mapBar σ hσu j hj_inj hj_alg = M :=
    BasedChart.ext fun a ↦ Units.ext (hfix a)
  rw [M.val_bar_of_eval_eq (σ := σ.toRingHom) hσu hf', ← hf',
    M.unop_apply_eval_eq_eval_mapBar σ hσu j hj_inj hj_alg f, hmap]

end MapBar

end Semiring

section OreBar

variable {R L : Type*} [CommRing R] [IsDomain R] [AddCommGroup L] [Module.IsTorsionFree ℤ L]
  {u : Rˣ} {Λ : LinearMap.BilinForm ℤ L}

/-- The canonical bar anti-automorphism on the skew field of fractions of
`QuantumTorus R L u Λ`. -/
noncomputable def oreBarRingEquiv (u : Rˣ) (Λ : LinearMap.BilinForm ℤ L) (σ : R ≃+* R)
    (hσu : QuantumTorus.BarCondition σ u Λ) :
    OreLocalization (QuantumTorus R L u Λ)⁰ (QuantumTorus R L u Λ) ≃+*
      (OreLocalization (QuantumTorus R L u Λ)⁰ (QuantumTorus R L u Λ))ᵐᵒᵖ :=
  OreLocalization.ringEquivOp (QuantumTorus.barRingEquiv σ hσu)

/-- The unopped bar map on the skew field of fractions of `QuantumTorus R L u Λ`. -/
noncomputable def oreBar (u : Rˣ) (Λ : LinearMap.BilinForm ℤ L) (σ : R ≃+* R)
    (hσu : QuantumTorus.BarCondition σ u Λ)
    (x : OreLocalization (QuantumTorus R L u Λ)⁰ (QuantumTorus R L u Λ)) :
    OreLocalization (QuantumTorus R L u Λ)⁰ (QuantumTorus R L u Λ) :=
  MulOpposite.unop (oreBarRingEquiv u Λ σ hσu x)

variable {σ : R ≃+* R} (hσu : QuantumTorus.BarCondition σ u Λ)

theorem oreBar_def (x : OreLocalization (QuantumTorus R L u Λ)⁰ (QuantumTorus R L u Λ)) :
    oreBar u Λ σ hσu x = MulOpposite.unop (oreBarRingEquiv u Λ σ hσu x) :=
  (rfl)

@[simp]
theorem op_oreBar (x : OreLocalization (QuantumTorus R L u Λ)⁰ (QuantumTorus R L u Λ)) :
    MulOpposite.op (oreBar u Λ σ hσu x) = oreBarRingEquiv u Λ σ hσu x :=
  MulOpposite.op_unop _

@[simp]
theorem oreBarRingEquiv_oreDiv_one (f : QuantumTorus R L u Λ) :
    oreBarRingEquiv u Λ σ hσu (f /ₒ 1) =
      MulOpposite.op (QuantumTorus.bar σ.toRingHom hσu f /ₒ 1) := by
  rw [oreBarRingEquiv, OreLocalization.ringEquivOp_oreDiv_one,
    QuantumTorus.barRingEquiv_apply, MulOpposite.unop_op]

@[simp]
theorem oreBar_oreDiv_one (f : QuantumTorus R L u Λ) :
    oreBar u Λ σ hσu (f /ₒ 1) = QuantumTorus.bar σ.toRingHom hσu f /ₒ 1 := by
  rw [oreBar_def, oreBarRingEquiv_oreDiv_one, MulOpposite.unop_op]

theorem oreBar_monomial (a : L) :
    oreBar u Λ σ hσu ((oreLocalization u Λ).monomial a :
        OreLocalization (QuantumTorus R L u Λ)⁰ (QuantumTorus R L u Λ)) =
      (oreLocalization u Λ).monomial a := by
  rw [val_oreLocalization_monomial, numeratorHom_apply, oreBar_oreDiv_one,
    QuantumTorus.bar_monomial (σ := σ.toRingHom) hσu]

@[simp]
theorem oreBar_algebraMap (r : R) :
    oreBar u Λ σ hσu (algebraMap R
        (OreLocalization (QuantumTorus R L u Λ)⁰ (QuantumTorus R L u Λ)) r) =
      algebraMap R (OreLocalization (QuantumTorus R L u Λ)⁰ (QuantumTorus R L u Λ)) (σ r) := by
  have h : ∀ t : R,
      algebraMap R (OreLocalization (QuantumTorus R L u Λ)⁰ (QuantumTorus R L u Λ)) t =
        algebraMap R (QuantumTorus R L u Λ) t /ₒ 1 := fun t ↦ by
    rw [← numeratorHom_apply, ← numeratorAlgHom_apply R (S := (QuantumTorus R L u Λ)⁰)]
    exact ((numeratorAlgHom R (S := (QuantumTorus R L u Λ)⁰)).commutes t).symm
  rw [h r, oreBar_oreDiv_one, QuantumTorus.bar_algebraMap (σ := σ.toRingHom) hσu r]
  exact (h (σ r)).symm

@[simp]
theorem oreBarRingEquiv_algebraMap (r : R) :
    oreBarRingEquiv u Λ σ hσu (algebraMap R
        (OreLocalization (QuantumTorus R L u Λ)⁰ (QuantumTorus R L u Λ)) r) =
      algebraMap R (OreLocalization (QuantumTorus R L u Λ)⁰ (QuantumTorus R L u Λ))ᵐᵒᵖ (σ r) := by
  rw [← op_oreBar, oreBar_algebraMap, MulOpposite.algebraMap_apply]

@[simp]
theorem oreBar_one : oreBar u Λ σ hσu 1 = 1 :=
  congrArg MulOpposite.unop (oreBarRingEquiv u Λ σ hσu).map_one

@[simp]
theorem oreBar_zero : oreBar u Λ σ hσu 0 = 0 :=
  congrArg MulOpposite.unop (oreBarRingEquiv u Λ σ hσu).map_zero

@[simp]
theorem oreBar_mul
    (x y : OreLocalization (QuantumTorus R L u Λ)⁰ (QuantumTorus R L u Λ)) :
    oreBar u Λ σ hσu (x * y) = oreBar u Λ σ hσu y * oreBar u Λ σ hσu x := by
  rw [oreBar_def, (oreBarRingEquiv u Λ σ hσu).map_mul x y, MulOpposite.unop_mul]
  rfl

@[simp]
theorem oreBar_add
    (x y : OreLocalization (QuantumTorus R L u Λ)⁰ (QuantumTorus R L u Λ)) :
    oreBar u Λ σ hσu (x + y) = oreBar u Λ σ hσu x + oreBar u Λ σ hσu y :=
  congrArg MulOpposite.unop ((oreBarRingEquiv u Λ σ hσu).map_add x y)

@[simp]
theorem oreBar_oreBar (hσ : Function.Involutive σ)
    (x : OreLocalization (QuantumTorus R L u Λ)⁰ (QuantumTorus R L u Λ)) :
    oreBar u Λ σ hσu (oreBar u Λ σ hσu x) = x := by
  refine OreLocalization.unop_ringEquivOp_unop_ringEquivOp (QuantumTorus.barRingEquiv σ hσu) ?_ x
  intro f
  rw [QuantumTorus.barRingEquiv_apply, MulOpposite.unop_op,
    QuantumTorus.barRingEquiv_apply, MulOpposite.unop_op]
  exact QuantumTorus.bar_bar (σ := σ.toRingHom) hσu hσ f

@[simp]
theorem mapBar_oreLocalization :
    (oreLocalization u Λ).mapBar σ hσu (oreBarRingEquiv u Λ σ hσu)
        (fun _ _ h ↦ (oreBarRingEquiv u Λ σ hσu).injective h) (oreBarRingEquiv_algebraMap hσu) =
      oreLocalization u Λ := by
  apply BasedChart.ext
  intro a
  apply Units.ext
  exact oreBar_monomial hσu a

end OreBar

end TauCeti.BasedChart
