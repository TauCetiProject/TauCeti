/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.QuantumTorus.Bar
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
an involutive bar anti-automorphism `BasedChart.oreBarRingEquiv` fixing all normalized
monomials.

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

/-- Every normalized monomial lies in the range of `M.eval`. -/
theorem monomial_mem_range (M : BasedChart u Λ B) (a : L) :
    (M.monomial a : B) ∈ M.eval.range :=
  ⟨QuantumTorus.monomial u Λ a, M.eval_monomial a⟩

/-- Every exponent-submonoid subalgebra lies in the range of `M.eval`. -/
theorem subalgebra_le_range {S : Type*} [SetLike S L] (M : BasedChart u Λ B) (N : S) :
    M.subalgebra N ≤ M.eval.range := by
  rw [M.subalgebra_eq_adjoin N]
  refine Algebra.adjoin_le ?_
  rintro _ ⟨a, _, rfl⟩
  exact M.monomial_mem_range a

/-- The `σ`-semilinear bar anti-homomorphism on the range `M.eval.range` of a based chart. -/
noncomputable def barHom (M : BasedChart u Λ B) (σ : R →+* R)
    (hσu : ∀ a b, σ ((u ^ Λ a b : Rˣ) : R) = ((u ^ Λ b a : Rˣ) : R)) :
    M.eval.range →+* (M.eval.range)ᵐᵒᵖ :=
  let e := AlgEquiv.ofInjective M.eval M.eval_injective
  e.toRingEquiv.toRingHom.op.comp ((QuantumTorus.barHom σ hσu).comp e.symm.toRingEquiv.toRingHom)

/-- The unopped `σ`-semilinear bar map on `M.eval.range`. -/
noncomputable def bar (M : BasedChart u Λ B) (σ : R →+* R)
    (hσu : ∀ a b, σ ((u ^ Λ a b : Rˣ) : R) = ((u ^ Λ b a : Rˣ) : R))
    (x : M.eval.range) : M.eval.range :=
  MulOpposite.unop (M.barHom σ hσu x)

/-- When `σ` is a ring automorphism, `barHom` upgrades to an anti-automorphism
`M.eval.range ≃+* (M.eval.range)ᵐᵒᵖ`. -/
noncomputable def barRingEquiv (M : BasedChart u Λ B) (σ : R ≃+* R)
    (hσu : ∀ a b, σ ((u ^ Λ a b : Rˣ) : R) = ((u ^ Λ b a : Rˣ) : R)) :
    M.eval.range ≃+* (M.eval.range)ᵐᵒᵖ :=
  let e := AlgEquiv.ofInjective M.eval M.eval_injective
  e.symm.toRingEquiv.trans ((QuantumTorus.barRingEquiv σ hσu).trans (RingEquiv.op e.toRingEquiv))

variable {σ : R →+* R} (hσu : ∀ a b, σ ((u ^ Λ a b : Rˣ) : R) = ((u ^ Λ b a : Rˣ) : R))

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
  rw [bar_def, map_mul, MulOpposite.unop_mul]
  rfl

@[simp]
theorem val_bar_smul (M : BasedChart u Λ B) (r : R) (x : M.eval.range) :
    ((M.bar σ hσu (r • x) : M.eval.range) : B) = σ r • (M.bar σ hσu x : B) := by
  obtain ⟨f, hf⟩ := x.property
  have hfx : M.eval f = x.val := hf
  have hx : x = ⟨M.eval f, M.eval.mem_range_self f⟩ := Subtype.ext hfx.symm
  have hrx : r • x = ⟨M.eval (r • f), M.eval.mem_range_self (r • f)⟩ :=
    Subtype.ext (by simp [hx])
  rw [hrx, hx, val_bar_eval, val_bar_eval, QuantumTorus.bar_smul, map_smul]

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

/-- When `σ` is involutive, `M.bar σ` is an involution on `M.eval.range`. -/
@[simp]
theorem bar_bar (M : BasedChart u Λ B) (hσ : Function.Involutive σ) (x : M.eval.range) :
    M.bar σ hσu (M.bar σ hσu x) = x := by
  obtain ⟨f, hf⟩ := x.property
  have hfx : M.eval f = x.val := hf
  have hx : x = ⟨M.eval f, M.eval.mem_range_self f⟩ := Subtype.ext hfx.symm
  have hbar :
      M.bar σ hσu ⟨M.eval f, M.eval.mem_range_self f⟩ =
        ⟨M.eval (QuantumTorus.bar σ hσu f),
          M.eval.mem_range_self (QuantumTorus.bar σ hσu f)⟩ :=
    Subtype.ext (val_bar_eval hσu M f)
  apply Subtype.ext
  rw [hx, hbar, val_bar_eval, QuantumTorus.bar_bar hσu hσ f]

@[simp]
theorem toRingHom_barRingEquiv (M : BasedChart u Λ B) (σ : R ≃+* R)
    (hσu : ∀ a b, σ ((u ^ Λ a b : Rˣ) : R) = ((u ^ Λ b a : Rˣ) : R)) :
    (M.barRingEquiv σ hσu : M.eval.range →+* (M.eval.range)ᵐᵒᵖ) = M.barHom σ.toRingHom hσu := by
  ext x
  simp [barRingEquiv, barHom]

@[simp]
theorem barRingEquiv_apply (M : BasedChart u Λ B) (σ : R ≃+* R)
    (hσu : ∀ a b, σ ((u ^ Λ a b : Rˣ) : R) = ((u ^ Λ b a : Rˣ) : R))
    (x : M.eval.range) :
    M.barRingEquiv σ hσu x = MulOpposite.op (M.bar σ.toRingHom hσu x) := by
  rw [← RingEquiv.coe_toRingHom, toRingHom_barRingEquiv]
  exact (op_bar (σ := σ.toRingHom) hσu M x).symm

end RangeBar

section SubalgebraBar

variable {S : Type*} [SetLike S L] [AddSubmonoidClass S L]

/-- The chart bar preserves every subalgebra generated by an additive submonoid of exponents. -/
theorem bar_mem_subalgebra (M : BasedChart u Λ B) (N : S) {σ : R →+* R}
    (hσu : ∀ a b, σ ((u ^ Λ a b : Rˣ) : R) = ((u ^ Λ b a : Rˣ) : R))
    {x : B} (hx : x ∈ M.subalgebra N) :
    (M.bar σ hσu ⟨x, M.subalgebra_le_range N hx⟩ : B) ∈ M.subalgebra N := by
  obtain ⟨f, hf⟩ := M.subalgebra_le_range N hx
  have hf' : M.eval f = x := hf
  have hsub : (⟨x, M.subalgebra_le_range N hx⟩ : M.eval.range) =
      ⟨M.eval f, M.eval.mem_range_self f⟩ :=
    Subtype.ext hf'.symm
  rw [hsub, val_bar_eval, M.eval_mem_subalgebra_iff]
  rw [← hf', M.eval_mem_subalgebra_iff] at hx
  intro a ha
  rw [Finset.mem_coe, Finsupp.mem_support_iff, QuantumTorus.basis_repr_bar] at ha
  have hfa : ((QuantumTorus.basis u Λ).repr f) a ≠ 0 := fun h0 ↦ ha (by rw [h0, map_zero])
  exact hx (Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr hfa))

/-- Restrict the chart bar anti-homomorphism to any exponent-submonoid subalgebra. -/
noncomputable def subalgebraBarHom (M : BasedChart u Λ B) (N : S) (σ : R →+* R)
    (hσu : ∀ a b, σ ((u ^ Λ a b : Rˣ) : R) = ((u ^ Λ b a : Rˣ) : R)) :
    M.subalgebra N →+* (M.subalgebra N)ᵐᵒᵖ where
  toFun x := MulOpposite.op ⟨M.bar σ hσu ⟨x.val, M.subalgebra_le_range N x.property⟩,
    M.bar_mem_subalgebra N hσu x.property⟩
  map_one' := by
    apply MulOpposite.unop_injective
    apply Subtype.ext
    dsimp only [MulOpposite.unop_op, MulOpposite.unop_one, OneMemClass.coe_one]
    have h1 : (⟨(1 : B), M.subalgebra_le_range N (1 : M.subalgebra N).property⟩ : M.eval.range) =
        1 := Subtype.ext rfl
    rw [h1, M.bar_one]
    rfl
  map_mul' x y := by
    apply MulOpposite.unop_injective
    apply Subtype.ext
    simp only [MulOpposite.unop_op, MulOpposite.unop_mul, Subalgebra.coe_mul]
    exact congrArg Subtype.val (M.bar_mul hσu ⟨x.val, M.subalgebra_le_range N x.property⟩
      ⟨y.val, M.subalgebra_le_range N y.property⟩)
  map_zero' := by
    apply MulOpposite.unop_injective
    apply Subtype.ext
    dsimp only [MulOpposite.unop_op, MulOpposite.unop_zero, ZeroMemClass.coe_zero]
    have h0 : (⟨(0 : B), M.subalgebra_le_range N (0 : M.subalgebra N).property⟩ : M.eval.range) =
        0 := Subtype.ext rfl
    rw [h0, M.bar_zero]
    rfl
  map_add' x y := by
    apply MulOpposite.unop_injective
    apply Subtype.ext
    simp only [MulOpposite.unop_op, MulOpposite.unop_add, Subalgebra.coe_add]
    exact congrArg Subtype.val (M.bar_add hσu ⟨x.val, M.subalgebra_le_range N x.property⟩
      ⟨y.val, M.subalgebra_le_range N y.property⟩)

/-- The unopped `σ`-semilinear bar map on `M.subalgebra N`. -/
noncomputable def subalgebraBar (M : BasedChart u Λ B) (N : S) (σ : R →+* R)
    (hσu : ∀ a b, σ ((u ^ Λ a b : Rˣ) : R) = ((u ^ Λ b a : Rˣ) : R))
    (x : M.subalgebra N) : M.subalgebra N :=
  MulOpposite.unop (M.subalgebraBarHom N σ hσu x)

theorem subalgebraBar_def (M : BasedChart u Λ B) (N : S) {σ : R →+* R}
    (hσu : ∀ a b, σ ((u ^ Λ a b : Rˣ) : R) = ((u ^ Λ b a : Rˣ) : R)) (x : M.subalgebra N) :
    M.subalgebraBar N σ hσu x = MulOpposite.unop (M.subalgebraBarHom N σ hσu x) :=
  (rfl)

@[simp]
theorem val_subalgebraBar (M : BasedChart u Λ B) (N : S) {σ : R →+* R}
    (hσu : ∀ a b, σ ((u ^ Λ a b : Rˣ) : R) = ((u ^ Λ b a : Rˣ) : R)) (x : M.subalgebra N) :
    ((M.subalgebraBar N σ hσu x : M.subalgebra N) : B) =
      (M.bar σ hσu ⟨x.val, M.subalgebra_le_range N x.property⟩ : B) :=
  (rfl)

private theorem subalgebraBar_comp (M : BasedChart u Λ B) (N : S) {σ₁ σ₂ : R →+* R}
    (h₁ : ∀ a b, σ₁ ((u ^ Λ a b : Rˣ) : R) = ((u ^ Λ b a : Rˣ) : R))
    (h₂ : ∀ a b, σ₂ ((u ^ Λ a b : Rˣ) : R) = ((u ^ Λ b a : Rˣ) : R))
    (hcomp : ∀ r, σ₂ (σ₁ r) = r) (x : M.subalgebra N) :
    M.subalgebraBar N σ₂ h₂ (M.subalgebraBar N σ₁ h₁ x) = x := by
  apply Subtype.ext
  obtain ⟨f, hf⟩ := M.subalgebra_le_range N x.property
  have hf' : M.eval f = x.val := hf
  have hx : (⟨x.val, M.subalgebra_le_range N x.property⟩ : M.eval.range) =
      ⟨M.eval f, M.eval.mem_range_self f⟩ := Subtype.ext hf'.symm
  have h1 : (⟨(M.subalgebraBar N σ₁ h₁ x : B),
        M.subalgebra_le_range N (M.subalgebraBar N σ₁ h₁ x).property⟩ : M.eval.range) =
      ⟨M.eval (QuantumTorus.bar σ₁ h₁ f), M.eval.mem_range_self _⟩ := by
    apply Subtype.ext
    rw [val_subalgebraBar, hx, val_bar_eval]
  rw [val_subalgebraBar, h1, val_bar_eval, QuantumTorus.bar_bar_of_comp h₁ h₂ hcomp f, hf']

/-- When `σ` is a ring automorphism, `subalgebraBarHom` upgrades to an anti-automorphism
`M.subalgebra N ≃+* (M.subalgebra N)ᵐᵒᵖ`. -/
noncomputable def subalgebraBarRingEquiv (M : BasedChart u Λ B) (N : S) (σ : R ≃+* R)
    (hσu : ∀ a b, σ ((u ^ Λ a b : Rˣ) : R) = ((u ^ Λ b a : Rˣ) : R)) :
    M.subalgebra N ≃+* (M.subalgebra N)ᵐᵒᵖ where
  toFun := M.subalgebraBarHom N σ.toRingHom hσu
  invFun x := M.subalgebraBar N σ.symm.toRingHom (QuantumTorus.barCondition_symm hσu)
    (MulOpposite.unop x)
  left_inv x :=
    M.subalgebraBar_comp N hσu (QuantumTorus.barCondition_symm hσu) (fun r ↦ σ.left_inv r) x
  right_inv x := by
    obtain ⟨y, rfl⟩ := MulOpposite.op_surjective x
    exact congrArg MulOpposite.op <|
      M.subalgebraBar_comp N (QuantumTorus.barCondition_symm hσu) hσu (fun r ↦ σ.right_inv r) y
  map_mul' x y := (M.subalgebraBarHom N σ.toRingHom hσu).map_mul x y
  map_add' x y := (M.subalgebraBarHom N σ.toRingHom hσu).map_add x y

variable {σ : R →+* R} (hσu : ∀ a b, σ ((u ^ Λ a b : Rˣ) : R) = ((u ^ Λ b a : Rˣ) : R))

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
  rw [subalgebraBar_def, map_mul, MulOpposite.unop_mul]
  rfl

theorem val_subalgebraBar_smul (M : BasedChart u Λ B) (N : S) (r : R) (x : M.subalgebra N) :
    ((M.subalgebraBar N σ hσu (r • x) : M.subalgebra N) : B) =
      σ r • ((M.subalgebraBar N σ hσu x : M.subalgebra N) : B) :=
  M.val_bar_smul hσu r ⟨x.val, M.subalgebra_le_range N x.property⟩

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
  rw [MulOpposite.algebraMap_apply, ← subalgebraBar_algebraMap hσu M N r]
  rfl

@[simp]
theorem subalgebraBar_subalgebraBar (M : BasedChart u Λ B) (N : S) (hσ : Function.Involutive σ)
    (x : M.subalgebra N) :
    M.subalgebraBar N σ hσu (M.subalgebraBar N σ hσu x) = x :=
  M.subalgebraBar_comp N hσu hσu hσ x

@[simp]
theorem toRingHom_subalgebraBarRingEquiv (M : BasedChart u Λ B) (N : S) (σ : R ≃+* R)
    (hσu : ∀ a b, σ ((u ^ Λ a b : Rˣ) : R) = ((u ^ Λ b a : Rˣ) : R)) :
    (M.subalgebraBarRingEquiv N σ hσu : M.subalgebra N →+* (M.subalgebra N)ᵐᵒᵖ) =
      M.subalgebraBarHom N σ.toRingHom hσu :=
  (rfl)

@[simp]
theorem subalgebraBarRingEquiv_apply (M : BasedChart u Λ B) (N : S) (σ : R ≃+* R)
    (hσu : ∀ a b, σ ((u ^ Λ a b : Rˣ) : R) = ((u ^ Λ b a : Rˣ) : R))
    (x : M.subalgebra N) :
    M.subalgebraBarRingEquiv N σ hσu x =
      MulOpposite.op (M.subalgebraBar N σ.toRingHom hσu x) :=
  (rfl)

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
    (hσu : ∀ a b, σ ((u ^ Λ a b : Rˣ) : R) = ((u ^ Λ b a : Rˣ) : R))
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
    (hσu : ∀ a b, σ ((u ^ Λ a b : Rˣ) : R) = ((u ^ Λ b a : Rˣ) : R))
    (j : B →+* Bᵐᵒᵖ) (hj_inj : Function.Injective j)
    (hj_alg : ∀ r, j (algebraMap R B r) = algebraMap R Bᵐᵒᵖ (σ r)) (a : L) :
    ((M.mapBar σ hσu j hj_inj hj_alg).monomial a : B) = MulOpposite.unop (j (M.monomial a)) :=
  (rfl)

/-- Applying the anti-homomorphism `j` to a chart evaluation agrees with evaluating the
bar-twisted polynomial in `M.mapBar`. -/
theorem unop_apply_eval_eq_eval_mapBar (M : BasedChart u Λ B) (σ : R ≃+* R)
    (hσu : ∀ a b, σ ((u ^ Λ a b : Rˣ) : R) = ((u ^ Λ b a : Rˣ) : R))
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
    rw [map_mul, M.eval.commutes, M.eval_monomial,
      QuantumTorus.bar_mul (σ := σ.toRingHom) hσu,
      QuantumTorus.bar_monomial (σ := σ.toRingHom) hσu,
      QuantumTorus.bar_algebraMap (σ := σ.toRingHom) hσu, map_mul, map_mul,
      (M.mapBar σ hσu j hj_inj hj_alg).eval.commutes,
      (M.mapBar σ hσu j hj_inj hj_alg).eval_monomial, hj_alg,
      MulOpposite.algebraMap_apply, MulOpposite.unop_mul, MulOpposite.unop_op,
      val_mapBar_monomial]
    rfl

/-- If `j` fixes every monomial of `M`, then `j` agrees with `M.bar` on `M.eval.range`. -/
theorem unop_apply_eq_bar_of_mapBar_eq_self (M : BasedChart u Λ B) (σ : R ≃+* R)
    (hσu : ∀ a b, σ ((u ^ Λ a b : Rˣ) : R) = ((u ^ Λ b a : Rˣ) : R))
    (j : B →+* Bᵐᵒᵖ) (hj_inj : Function.Injective j)
    (hj_alg : ∀ r, j (algebraMap R B r) = algebraMap R Bᵐᵒᵖ (σ r))
    (hfix : ∀ a, MulOpposite.unop (j (M.monomial a)) = M.monomial a)
    (x : M.eval.range) :
    MulOpposite.unop (j (x : B)) = (M.bar σ.toRingHom hσu x : B) := by
  obtain ⟨f, hf⟩ := x.property
  have hf' : M.eval f = x.val := hf
  have hx : x = ⟨M.eval f, M.eval.mem_range_self f⟩ := Subtype.ext hf'.symm
  have hmap : M.mapBar σ hσu j hj_inj hj_alg = M :=
    BasedChart.ext fun a ↦ Units.ext (hfix a)
  rw [hx]
  dsimp only
  rw [M.unop_apply_eval_eq_eval_mapBar σ hσu j hj_inj hj_alg f, hmap,
    val_bar_eval (σ := σ.toRingHom) hσu]

end MapBar

end Semiring

section OreBar

variable {R L : Type*} [CommRing R] [IsDomain R] [AddCommGroup L] [Module.IsTorsionFree ℤ L]
  {u : Rˣ} {Λ : LinearMap.BilinForm ℤ L}

/-- The canonical involutive bar anti-automorphism on the skew field of fractions of
`QuantumTorus R L u Λ`. -/
noncomputable def oreBarRingEquiv (u : Rˣ) (Λ : LinearMap.BilinForm ℤ L) (σ : R ≃+* R)
    (hσu : ∀ a b, σ ((u ^ Λ a b : Rˣ) : R) = ((u ^ Λ b a : Rˣ) : R)) :
    OreLocalization (QuantumTorus R L u Λ)⁰ (QuantumTorus R L u Λ) ≃+*
      (OreLocalization (QuantumTorus R L u Λ)⁰ (QuantumTorus R L u Λ))ᵐᵒᵖ :=
  OreLocalization.ringEquivOp (QuantumTorus.barRingEquiv σ hσu)

/-- The unopped bar map on the skew field of fractions of `QuantumTorus R L u Λ`. -/
noncomputable def oreBar (u : Rˣ) (Λ : LinearMap.BilinForm ℤ L) (σ : R ≃+* R)
    (hσu : ∀ a b, σ ((u ^ Λ a b : Rˣ) : R) = ((u ^ Λ b a : Rˣ) : R))
    (x : OreLocalization (QuantumTorus R L u Λ)⁰ (QuantumTorus R L u Λ)) :
    OreLocalization (QuantumTorus R L u Λ)⁰ (QuantumTorus R L u Λ) :=
  MulOpposite.unop (oreBarRingEquiv u Λ σ hσu x)

variable {σ : R ≃+* R} (hσu : ∀ a b, σ ((u ^ Λ a b : Rˣ) : R) = ((u ^ Λ b a : Rˣ) : R))

theorem oreBar_def (x : OreLocalization (QuantumTorus R L u Λ)⁰ (QuantumTorus R L u Λ)) :
    oreBar u Λ σ hσu x = MulOpposite.unop (oreBarRingEquiv u Λ σ hσu x) :=
  (rfl)

@[simp]
theorem op_oreBar (x : OreLocalization (QuantumTorus R L u Λ)⁰ (QuantumTorus R L u Λ)) :
    MulOpposite.op (oreBar u Λ σ hσu x) = oreBarRingEquiv u Λ σ hσu x :=
  MulOpposite.op_unop _

theorem oreBarRingEquiv_numeratorHom (f : QuantumTorus R L u Λ) :
    oreBarRingEquiv u Λ σ hσu (numeratorHom f) =
      MulOpposite.op (numeratorHom (QuantumTorus.bar σ.toRingHom hσu f)) := by
  rw [oreBarRingEquiv, OreLocalization.ringEquivOp_numeratorHom,
    QuantumTorus.barRingEquiv_apply, MulOpposite.unop_op]

theorem oreBar_numeratorHom (f : QuantumTorus R L u Λ) :
    oreBar u Λ σ hσu (numeratorHom f) =
      numeratorHom (QuantumTorus.bar σ.toRingHom hσu f) := by
  rw [oreBar_def, oreBarRingEquiv_numeratorHom, MulOpposite.unop_op]

theorem oreBar_monomial (a : L) :
    oreBar u Λ σ hσu ((oreLocalization u Λ).monomial a :
        OreLocalization (QuantumTorus R L u Λ)⁰ (QuantumTorus R L u Λ)) =
      (oreLocalization u Λ).monomial a := by
  rw [val_oreLocalization_monomial, oreBar_numeratorHom,
    QuantumTorus.bar_monomial (σ := σ.toRingHom) hσu]

@[simp]
theorem oreBar_algebraMap (r : R) :
    oreBar u Λ σ hσu (algebraMap R
        (OreLocalization (QuantumTorus R L u Λ)⁰ (QuantumTorus R L u Λ)) r) =
      algebraMap R (OreLocalization (QuantumTorus R L u Λ)⁰ (QuantumTorus R L u Λ)) (σ r) := by
  have h : ∀ t : R,
      algebraMap R (OreLocalization (QuantumTorus R L u Λ)⁰ (QuantumTorus R L u Λ)) t =
        numeratorHom (algebraMap R (QuantumTorus R L u Λ) t) := fun t ↦ by
    rw [← numeratorAlgHom_apply R (S := (QuantumTorus R L u Λ)⁰)]
    exact ((numeratorAlgHom R (S := (QuantumTorus R L u Λ)⁰)).commutes t).symm
  rw [h r, oreBar_numeratorHom, QuantumTorus.bar_algebraMap (σ := σ.toRingHom) hσu r]
  exact (h (σ r)).symm

@[simp]
theorem oreBarRingEquiv_algebraMap (r : R) :
    oreBarRingEquiv u Λ σ hσu (algebraMap R
        (OreLocalization (QuantumTorus R L u Λ)⁰ (QuantumTorus R L u Λ)) r) =
      algebraMap R (OreLocalization (QuantumTorus R L u Λ)⁰ (QuantumTorus R L u Λ))ᵐᵒᵖ (σ r) := by
  rw [← op_oreBar, oreBar_algebraMap, MulOpposite.algebraMap_apply]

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
  refine OreLocalization.ringEquivOp_involutive (QuantumTorus.barRingEquiv σ hσu) ?_ x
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
