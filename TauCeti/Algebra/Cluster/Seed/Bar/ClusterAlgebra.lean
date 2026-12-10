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

In any division ring containing a seed, the canonical bar involution on the skew field of fractions
restricts unconditionally to an involutive bar anti-automorphism on `s.clusterAlgebra S` whenever
the exchange data is fixed by the corresponding coefficient map, fixing every normalized cluster
monomial. Moreover, any realization homomorphism `realizeClusterAlgebra` intertwines the canonical
bar with any `σ`-semilinear anti-homomorphism on the ambient algebra fixing the initial cluster
and frozen coordinates. Finally, both the upper cluster bar and the division-ring cluster bar
specialize unconditionally to ordinary quantum seeds over `ℤ[v; v⁻¹]` with `σ(v) = v⁻¹`.

## References

* A. Berenstein and A. Zelevinsky, *Quantum cluster algebras*, Advances in Mathematics
  195 (2005), §6, especially (6.2) and Proposition 6.2.
-/

public section

open nonZeroDivisors OreLocalization

namespace TauCeti.Seed

section DivisionRingBar

variable {𝕂 R I K D : Type*} [CommMonoidWithZero 𝕂] [CommRing R] [IsDomain R] [Fintype I]
  [DecidableEq I] [DivisionRing D] [Algebra R D]
  {c : CoefficientSystem 𝕂 R} {row : K ↪ I} {u : Rˣ}

/-- The canonical involutive bar anti-automorphism on the generated skew field
`s.chart.liftOreLocalization.range` of a seed in a division ring `D`. -/
noncomputable def skewFieldBarRingEquiv (s : Seed c row u D) (σ : R ≃+* R)
    (hσu : ∀ a b, σ ((u ^ s.form a b : Rˣ) : R) = ((u ^ s.form b a : Rˣ) : R)) :
    s.chart.liftOreLocalization.range ≃+* (s.chart.liftOreLocalization.range)ᵐᵒᵖ :=
  let e := AlgEquiv.ofInjective s.chart.liftOreLocalization (RingHom.injective _)
  e.symm.toRingEquiv.trans
    ((BasedChart.oreBarRingEquiv u s.form σ hσu).trans (RingEquiv.op e.toRingEquiv))

/-- The unopped canonical bar map on `s.chart.liftOreLocalization.range`. -/
noncomputable def skewFieldBar (s : Seed c row u D) (σ : R ≃+* R)
    (hσu : ∀ a b, σ ((u ^ s.form a b : Rˣ) : R) = ((u ^ s.form b a : Rˣ) : R))
    (x : s.chart.liftOreLocalization.range) : s.chart.liftOreLocalization.range :=
  MulOpposite.unop (s.skewFieldBarRingEquiv σ hσu x)

@[simp]
theorem skewFieldBarRingEquiv_apply (s : Seed c row u D) (σ : R ≃+* R)
    (hσu : ∀ a b, σ ((u ^ s.form a b : Rˣ) : R) = ((u ^ s.form b a : Rˣ) : R))
    (x : s.chart.liftOreLocalization.range) :
    s.skewFieldBarRingEquiv σ hσu x = MulOpposite.op (s.skewFieldBar σ hσu x) :=
  (MulOpposite.op_unop _).symm

@[simp]
theorem val_skewFieldBar_liftOreLocalization (s : Seed c row u D) (σ : R ≃+* R)
    (hσu : ∀ a b, σ ((u ^ s.form a b : Rˣ) : R) = ((u ^ s.form b a : Rˣ) : R))
    (x : OreLocalization (QuantumTorus R (I →₀ ℤ) u s.form)⁰
      (QuantumTorus R (I →₀ ℤ) u s.form)) :
    ((s.skewFieldBar σ hσu ⟨s.chart.liftOreLocalization x,
        s.chart.liftOreLocalization.mem_range_self x⟩ :
        s.chart.liftOreLocalization.range) : D) =
      s.chart.liftOreLocalization (BasedChart.oreBar u s.form σ hσu x) := by
  have he : (AlgEquiv.ofInjective s.chart.liftOreLocalization (RingHom.injective _)).symm
      ⟨s.chart.liftOreLocalization x, s.chart.liftOreLocalization.mem_range_self x⟩ = x := by
    apply (AlgEquiv.ofInjective s.chart.liftOreLocalization (RingHom.injective _)).injective
    apply Subtype.ext
    simp [AlgEquiv.apply_symm_apply]
  simp [skewFieldBar, skewFieldBarRingEquiv, he, BasedChart.oreBar_def]

@[simp]
theorem skewFieldBar_skewFieldBar (s : Seed c row u D) (σ : R ≃+* R)
    (hσu : ∀ a b, σ ((u ^ s.form a b : Rˣ) : R) = ((u ^ s.form b a : Rˣ) : R))
    (hσ : Function.Involutive σ) (x : s.chart.liftOreLocalization.range) :
    s.skewFieldBar σ hσu (s.skewFieldBar σ hσu x) = x := by
  obtain ⟨y, hy⟩ := x.property
  have hy' : s.chart.liftOreLocalization y = x.val := hy
  have hx : x = ⟨s.chart.liftOreLocalization y, s.chart.liftOreLocalization.mem_range_self y⟩ :=
    Subtype.ext hy'.symm
  have h1 : s.skewFieldBar σ hσu
      ⟨s.chart.liftOreLocalization y, s.chart.liftOreLocalization.mem_range_self y⟩ =
      ⟨s.chart.liftOreLocalization (BasedChart.oreBar u s.form σ hσu y),
        s.chart.liftOreLocalization.mem_range_self _⟩ :=
    Subtype.ext (s.val_skewFieldBar_liftOreLocalization σ hσu y)
  apply Subtype.ext
  rw [hx, h1, val_skewFieldBar_liftOreLocalization, BasedChart.oreBar_oreBar hσu hσ]

theorem skewFieldBarRingEquiv_algebraMap (s : Seed c row u D) (σ : R ≃+* R)
    (hσu : ∀ a b, σ ((u ^ s.form a b : Rˣ) : R) = ((u ^ s.form b a : Rˣ) : R)) (r : R) :
    s.skewFieldBarRingEquiv σ hσu (algebraMap R s.chart.liftOreLocalization.range r) =
      algebraMap R (s.chart.liftOreLocalization.range)ᵐᵒᵖ (σ r) := by
  have hr : algebraMap R s.chart.liftOreLocalization.range r =
      ⟨s.chart.liftOreLocalization (algebraMap R _ r),
        s.chart.liftOreLocalization.mem_range_self _⟩ := Subtype.ext (AlgHom.commutes _ r).symm
  rw [skewFieldBarRingEquiv_apply, hr, MulOpposite.algebraMap_apply]
  apply congrArg MulOpposite.op
  apply Subtype.ext
  rw [val_skewFieldBar_liftOreLocalization, BasedChart.oreBar_algebraMap hσu r, AlgHom.commutes]
  rfl

/-- Every normalized monomial of a reachable seed lies in the generated skew field
`s.chart.liftOreLocalization.range`. -/
theorem Reachable.monomial_mem_liftOreLocalization_range [DecidableEq K] {s t : Seed c row u D}
    (h : s.Reachable t) (a : I →₀ ℤ) :
    (t.chart.monomial a : D) ∈ s.chart.liftOreLocalization.range := by
  obtain ⟨v, ⟨_, hv, _⟩, _⟩ := h.existsUnique_toOreLocalization
  have hmv : s.chart.liftOreLocalization (v.chart.monomial a :
      OreLocalization (QuantumTorus R (I →₀ ℤ) u s.form)⁰
        (QuantumTorus R (I →₀ ℤ) u s.form)) = t.chart.monomial a := by
    rw [← hv, Seed.map_monomial]
    rfl
  exact ⟨v.chart.monomial a, hmv⟩

/-- Every cluster algebra `s.clusterAlgebra S` in a division ring `D` lies in the generated skew
field `s.chart.liftOreLocalization.range`. -/
theorem clusterAlgebra_le_liftOreLocalization_range [DecidableEq K] (s : Seed c row u D)
    (S : Set {i : I // i ∉ Set.range row}) :
    s.clusterAlgebra S ≤ s.chart.liftOreLocalization.range := by
  refine (s.clusterAlgebra_le_iff S _).mpr ⟨fun t ht k ↦ ?_, fun j ↦ ?_, fun j _ ↦ ?_⟩
  · exact ht.monomial_mem_liftOreLocalization_range (Finsupp.single (row k) 1)
  · exact (Reachable.refl s).monomial_mem_liftOreLocalization_range (Finsupp.single j.val 1)
  · rw [s.chart.monomial_inv s.isAlt]
    exact (Reachable.refl s).monomial_mem_liftOreLocalization_range (-Finsupp.single j.val 1)

/-- In a division ring, when `ψ` fixes `s.state`, the skew-field bar fixes every reachable
normalized monomial. -/
theorem Reachable.val_skewFieldBar_monomial [DecidableEq K] {s t : Seed c row u D}
    (h : s.Reachable t) (σ : R ≃+* R)
    (hσu : ∀ a b, σ ((u ^ s.form a b : Rˣ) : R) = ((u ^ s.form b a : Rˣ) : R))
    (ψ : 𝕂 →*₀ 𝕂) (hψ_norm : ∀ H, (c.normalize H).map ψ = c.normalize (H.map ψ))
    (hψ_scalar : ∀ a, c.toScalar (ψ a) = σ (c.toScalar a))
    (hstate : s.state.map ψ = s.state) (a : I →₀ ℤ) :
    ((s.skewFieldBar σ hσu ⟨t.chart.monomial a,
        h.monomial_mem_liftOreLocalization_range a⟩ :
        s.chart.liftOreLocalization.range) : D) = t.chart.monomial a := by
  obtain ⟨v, ⟨_, hv, hreach⟩, _⟩ := h.existsUnique_toOreLocalization
  have hmv : s.chart.liftOreLocalization (v.chart.monomial a :
      OreLocalization (QuantumTorus R (I →₀ ℤ) u s.form)⁰
        (QuantumTorus R (I →₀ ℤ) u s.form)) = t.chart.monomial a := by
    rw [← hv, Seed.map_monomial]
    rfl
  have heq : (⟨(t.chart.monomial a : D), h.monomial_mem_liftOreLocalization_range a⟩ :
        s.chart.liftOreLocalization.range) =
      ⟨s.chart.liftOreLocalization (v.chart.monomial a),
        s.chart.liftOreLocalization.mem_range_self _⟩ := Subtype.ext hmv.symm
  have hfixv := hreach.unop_apply_monomial_eq_self σ
    (fun a b ↦ by rw [s.toOreLocalization_form]; exact hσu a b) ψ hψ_norm hψ_scalar
    (BasedChart.oreBarRingEquiv u s.form σ hσu).toRingHom
    (fun _ _ h ↦ (BasedChart.oreBarRingEquiv u s.form σ hσu).injective h)
    (BasedChart.oreBarRingEquiv_algebraMap hσu) (by rw [s.toOreLocalization_state]; exact hstate)
    (fun b ↦ by
      rw [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, ← BasedChart.oreBar_def,
        s.val_toOreLocalization_monomial, BasedChart.oreBar_numeratorHom,
        QuantumTorus.bar_monomial (σ := σ.toRingHom) hσu]) a
  rw [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, ← BasedChart.oreBar_def] at hfixv
  rw [heq, val_skewFieldBar_liftOreLocalization, hfixv, hmv]

private def clusterSkewInvariantSubalgebra [DecidableEq K] (s : Seed c row u D)
    (S : Set {i : I // i ∉ Set.range row}) (σ : R ≃+* R)
    (hσu : ∀ a b, σ ↑(u ^ s.form a b) = ↑(u ^ s.form b a)) : Subalgebra R D where
  carrier := {y : D | ∃ hy : y ∈ s.chart.liftOreLocalization.range,
    (s.skewFieldBar σ hσu ⟨y, hy⟩ : D) ∈ s.clusterAlgebra S}
  one_mem' := ⟨one_mem _, by
    have hop : ((s.skewFieldBar σ hσu 1 : s.chart.liftOreLocalization.range) : D) = 1 :=
      congrArg (fun z : s.chart.liftOreLocalization.range ↦ (z : D))
        (congrArg MulOpposite.unop (s.skewFieldBarRingEquiv σ hσu).map_one)
    have h1 : (⟨(1 : D), one_mem _⟩ : s.chart.liftOreLocalization.range) = 1 := rfl
    rw [h1, hop]; exact one_mem _⟩
  mul_mem' := fun ⟨ha, haC⟩ ⟨hb, hbC⟩ ↦ ⟨mul_mem ha hb, by
    have hm : (⟨_ * _, mul_mem ha hb⟩ : s.chart.liftOreLocalization.range) =
        ⟨_, ha⟩ * ⟨_, hb⟩ := rfl
    rw [hm, skewFieldBar, map_mul, MulOpposite.unop_mul]; exact mul_mem hbC haC⟩
  zero_mem' := ⟨zero_mem _, by
    have hop : ((s.skewFieldBar σ hσu 0 : s.chart.liftOreLocalization.range) : D) = 0 :=
      congrArg (fun z : s.chart.liftOreLocalization.range ↦ (z : D))
        (congrArg MulOpposite.unop (s.skewFieldBarRingEquiv σ hσu).map_zero)
    have h0 : (⟨(0 : D), zero_mem _⟩ : s.chart.liftOreLocalization.range) = 0 := rfl
    rw [h0, hop]; exact zero_mem _⟩
  add_mem' := fun ⟨ha, haC⟩ ⟨hb, hbC⟩ ↦ ⟨add_mem ha hb, by
    have ha' : (⟨_ + _, add_mem ha hb⟩ : s.chart.liftOreLocalization.range) =
        ⟨_, ha⟩ + ⟨_, hb⟩ := rfl
    rw [ha', skewFieldBar, map_add, MulOpposite.unop_add]; exact add_mem haC hbC⟩
  algebraMap_mem' r := ⟨algebraMap_mem _ r, by
    have hr : (⟨algebraMap R D r, algebraMap_mem _ r⟩ : s.chart.liftOreLocalization.range) =
        algebraMap R s.chart.liftOreLocalization.range r := rfl
    rw [hr, skewFieldBar, s.skewFieldBarRingEquiv_algebraMap σ hσu r, MulOpposite.algebraMap_apply,
      MulOpposite.unop_op]
    exact algebraMap_mem (s.clusterAlgebra S) (σ r)⟩

/-- In a division ring, `skewFieldBar` preserves `s.clusterAlgebra S` whenever `s.state` is fixed
by `ψ`. -/
theorem skewFieldBar_mem_clusterAlgebra [DecidableEq K] (s : Seed c row u D)
    (S : Set {i : I // i ∉ Set.range row}) (σ : R ≃+* R)
    (hσu : ∀ a b, σ ((u ^ s.form a b : Rˣ) : R) = ((u ^ s.form b a : Rˣ) : R))
    (ψ : 𝕂 →*₀ 𝕂) (hψ_norm : ∀ H, (c.normalize H).map ψ = c.normalize (H.map ψ))
    (hψ_scalar : ∀ a, c.toScalar (ψ a) = σ (c.toScalar a))
    (hstate : s.state.map ψ = s.state) {x : D} (hx : x ∈ s.clusterAlgebra S) :
    (s.skewFieldBar σ hσu ⟨x, s.clusterAlgebra_le_liftOreLocalization_range S hx⟩ : D) ∈
      s.clusterAlgebra S := by
  have hle : s.clusterAlgebra S ≤ s.clusterSkewInvariantSubalgebra S σ hσu := by
    refine (s.clusterAlgebra_le_iff S _).mpr ⟨fun t ht k ↦ ?_, fun j ↦ ?_, fun j hj ↦ ?_⟩
    · refine ⟨ht.monomial_mem_liftOreLocalization_range _, ?_⟩
      rw [ht.val_skewFieldBar_monomial σ hσu ψ hψ_norm hψ_scalar hstate]
      exact s.mutable_coordinate_mem_clusterAlgebra ht S k
    · refine ⟨(Reachable.refl s).monomial_mem_liftOreLocalization_range _, ?_⟩
      rw [(Reachable.refl s).val_skewFieldBar_monomial σ hσu ψ hψ_norm hψ_scalar hstate]
      exact s.frozen_coordinate_mem_clusterAlgebra S j
    · have hinv : (((s.chart.monomial (Finsupp.single j.val 1))⁻¹ : Dˣ) : D) =
          (s.chart.monomial (-Finsupp.single j.val 1) : D) :=
        congrArg Units.val (s.chart.monomial_inv s.isAlt _)
      have hm := (Reachable.refl s).monomial_mem_liftOreLocalization_range
        (-Finsupp.single j.val 1)
      have heq : (⟨(((s.chart.monomial (Finsupp.single j.val 1))⁻¹ : Dˣ) : D),
            hinv.symm ▸ hm⟩ : s.chart.liftOreLocalization.range) =
          ⟨(s.chart.monomial (-Finsupp.single j.val 1) : D), hm⟩ := Subtype.ext hinv
      refine ⟨hinv.symm ▸ hm, ?_⟩
      rw [heq, (Reachable.refl s).val_skewFieldBar_monomial σ hσu ψ hψ_norm hψ_scalar hstate,
        ← hinv]
      exact s.inv_frozen_mem_clusterAlgebra S hj
  exact (hle hx).2

/-- The canonical `σ`-semilinear bar anti-homomorphism on `s.clusterAlgebra S` in a division
ring `D`. -/
noncomputable def clusterAlgebraBarHom [DecidableEq K] (s : Seed c row u D)
    (S : Set {i : I // i ∉ Set.range row}) (σ : R ≃+* R)
    (hσu : ∀ a b, σ ((u ^ s.form a b : Rˣ) : R) = ((u ^ s.form b a : Rˣ) : R))
    (ψ : 𝕂 →*₀ 𝕂) (hψ_norm : ∀ H, (c.normalize H).map ψ = c.normalize (H.map ψ))
    (hψ_scalar : ∀ a, c.toScalar (ψ a) = σ (c.toScalar a))
    (hstate : s.state.map ψ = s.state) :
    s.clusterAlgebra S →+* (s.clusterAlgebra S)ᵐᵒᵖ where
  toFun x := MulOpposite.op ⟨(s.skewFieldBar σ hσu
      ⟨x.val, s.clusterAlgebra_le_liftOreLocalization_range S x.property⟩ : D),
    s.skewFieldBar_mem_clusterAlgebra S σ hσu ψ hψ_norm hψ_scalar hstate x.property⟩
  map_one' := MulOpposite.unop_injective <| Subtype.ext <| by
    have h1 : (⟨(1 : D), s.clusterAlgebra_le_liftOreLocalization_range S
        (1 : s.clusterAlgebra S).property⟩ : s.chart.liftOreLocalization.range) = 1 := rfl
    have hop := congrArg MulOpposite.unop (s.skewFieldBarRingEquiv σ hσu).map_one
    dsimp only [MulOpposite.unop_op, MulOpposite.unop_one, OneMemClass.coe_one]
    rw [h1]; exact congrArg Subtype.val hop
  map_mul' x y := MulOpposite.unop_injective <| Subtype.ext <| by
    have hm : (⟨((x * y : s.clusterAlgebra S) : D), s.clusterAlgebra_le_liftOreLocalization_range S
        (x * y).property⟩ : s.chart.liftOreLocalization.range) =
        ⟨x.val, s.clusterAlgebra_le_liftOreLocalization_range S x.property⟩ *
          ⟨y.val, s.clusterAlgebra_le_liftOreLocalization_range S y.property⟩ := rfl
    have hop := congrArg MulOpposite.unop ((s.skewFieldBarRingEquiv σ hσu).map_mul
      ⟨x.val, s.clusterAlgebra_le_liftOreLocalization_range S x.property⟩
      ⟨y.val, s.clusterAlgebra_le_liftOreLocalization_range S y.property⟩)
    dsimp only [MulOpposite.unop_op, MulOpposite.unop_mul, Subalgebra.coe_mul] at hm hop ⊢
    rw [hm]; exact congrArg Subtype.val hop
  map_zero' := MulOpposite.unop_injective <| Subtype.ext <| by
    have h0 : (⟨(0 : D), s.clusterAlgebra_le_liftOreLocalization_range S
        (0 : s.clusterAlgebra S).property⟩ : s.chart.liftOreLocalization.range) = 0 := rfl
    have hop := congrArg MulOpposite.unop (s.skewFieldBarRingEquiv σ hσu).map_zero
    dsimp only [MulOpposite.unop_op, MulOpposite.unop_zero, ZeroMemClass.coe_zero]
    rw [h0]; exact congrArg Subtype.val hop
  map_add' x y := MulOpposite.unop_injective <| Subtype.ext <| by
    have ha : (⟨((x + y : s.clusterAlgebra S) : D), s.clusterAlgebra_le_liftOreLocalization_range S
        (x + y).property⟩ : s.chart.liftOreLocalization.range) =
        ⟨x.val, s.clusterAlgebra_le_liftOreLocalization_range S x.property⟩ +
          ⟨y.val, s.clusterAlgebra_le_liftOreLocalization_range S y.property⟩ := rfl
    have hop := congrArg MulOpposite.unop ((s.skewFieldBarRingEquiv σ hσu).map_add
      ⟨x.val, s.clusterAlgebra_le_liftOreLocalization_range S x.property⟩
      ⟨y.val, s.clusterAlgebra_le_liftOreLocalization_range S y.property⟩)
    dsimp only [MulOpposite.unop_op, MulOpposite.unop_add, Subalgebra.coe_add] at ha hop ⊢
    rw [ha]; exact congrArg Subtype.val hop

/-- The unopped canonical bar map on `s.clusterAlgebra S` in a division ring `D`. -/
noncomputable def clusterAlgebraBar [DecidableEq K] (s : Seed c row u D)
    (S : Set {i : I // i ∉ Set.range row}) (σ : R ≃+* R)
    (hσu : ∀ a b, σ ((u ^ s.form a b : Rˣ) : R) = ((u ^ s.form b a : Rˣ) : R))
    (ψ : 𝕂 →*₀ 𝕂) (hψ_norm : ∀ H, (c.normalize H).map ψ = c.normalize (H.map ψ))
    (hψ_scalar : ∀ a, c.toScalar (ψ a) = σ (c.toScalar a))
    (hstate : s.state.map ψ = s.state)
    (x : s.clusterAlgebra S) : s.clusterAlgebra S :=
  MulOpposite.unop (s.clusterAlgebraBarHom S σ hσu ψ hψ_norm hψ_scalar hstate x)

@[simp]
theorem val_clusterAlgebraBar [DecidableEq K] (s : Seed c row u D)
    (S : Set {i : I // i ∉ Set.range row}) (σ : R ≃+* R)
    (hσu : ∀ a b, σ ((u ^ s.form a b : Rˣ) : R) = ((u ^ s.form b a : Rˣ) : R))
    (ψ : 𝕂 →*₀ 𝕂) (hψ_norm : ∀ H, (c.normalize H).map ψ = c.normalize (H.map ψ))
    (hψ_scalar : ∀ a, c.toScalar (ψ a) = σ (c.toScalar a))
    (hstate : s.state.map ψ = s.state) (x : s.clusterAlgebra S) :
    ((s.clusterAlgebraBar S σ hσu ψ hψ_norm hψ_scalar hstate x : s.clusterAlgebra S) : D) =
      (s.skewFieldBar σ hσu
        ⟨x.val, s.clusterAlgebra_le_liftOreLocalization_range S x.property⟩ : D) :=
  (rfl)

@[simp]
theorem clusterAlgebraBarHom_algebraMap [DecidableEq K] (s : Seed c row u D)
    (S : Set {i : I // i ∉ Set.range row}) (σ : R ≃+* R)
    (hσu : ∀ a b, σ ((u ^ s.form a b : Rˣ) : R) = ((u ^ s.form b a : Rˣ) : R))
    (ψ : 𝕂 →*₀ 𝕂) (hψ_norm : ∀ H, (c.normalize H).map ψ = c.normalize (H.map ψ))
    (hψ_scalar : ∀ a, c.toScalar (ψ a) = σ (c.toScalar a))
    (hstate : s.state.map ψ = s.state) (r : R) :
    s.clusterAlgebraBarHom S σ hσu ψ hψ_norm hψ_scalar hstate
        (algebraMap R (s.clusterAlgebra S) r) =
      algebraMap R (s.clusterAlgebra S)ᵐᵒᵖ (σ r) := by
  rw [MulOpposite.algebraMap_apply]
  refine congrArg MulOpposite.op (Subtype.ext ?_)
  have hr : (⟨(algebraMap R (s.clusterAlgebra S) r : D),
      s.clusterAlgebra_le_liftOreLocalization_range S
        (algebraMap R (s.clusterAlgebra S) r).property⟩ : s.chart.liftOreLocalization.range) =
      algebraMap R s.chart.liftOreLocalization.range r := rfl
  change (s.skewFieldBar σ hσu _ : D) = (algebraMap R (s.clusterAlgebra S) (σ r) : D)
  rw [hr, skewFieldBar, s.skewFieldBarRingEquiv_algebraMap σ hσu r, MulOpposite.algebraMap_apply,
    MulOpposite.unop_op]; rfl

theorem Reachable.val_clusterAlgebraBar_monomial [DecidableEq K] {s t : Seed c row u D}
    (ht : s.Reachable t) (S : Set {i : I // i ∉ Set.range row}) (σ : R ≃+* R)
    (hσu : ∀ a b, σ ((u ^ s.form a b : Rˣ) : R) = ((u ^ s.form b a : Rˣ) : R))
    (ψ : 𝕂 →*₀ 𝕂) (hψ_norm : ∀ H, (c.normalize H).map ψ = c.normalize (H.map ψ))
    (hψ_scalar : ∀ a, c.toScalar (ψ a) = σ (c.toScalar a))
    (hstate : s.state.map ψ = s.state) {a : I →₀ ℤ}
    (ha : (t.chart.monomial a : D) ∈ s.clusterAlgebra S) :
    ((s.clusterAlgebraBar S σ hσu ψ hψ_norm hψ_scalar hstate
        ⟨t.chart.monomial a, ha⟩ : s.clusterAlgebra S) : D) = t.chart.monomial a := by
  rw [val_clusterAlgebraBar]
  exact ht.val_skewFieldBar_monomial σ hσu ψ hψ_norm hψ_scalar hstate a

/-- Whenever `σ` is involutive, `s.clusterAlgebraBar` is an involution on `s.clusterAlgebra S`. -/
@[simp]
theorem clusterAlgebraBar_clusterAlgebraBar [DecidableEq K] (s : Seed c row u D)
    (S : Set {i : I // i ∉ Set.range row}) (σ : R ≃+* R)
    (hσu : ∀ a b, σ ((u ^ s.form a b : Rˣ) : R) = ((u ^ s.form b a : Rˣ) : R))
    (ψ : 𝕂 →*₀ 𝕂) (hψ_norm : ∀ H, (c.normalize H).map ψ = c.normalize (H.map ψ))
    (hψ_scalar : ∀ a, c.toScalar (ψ a) = σ (c.toScalar a))
    (hstate : s.state.map ψ = s.state) (hσ : Function.Involutive σ)
    (x : s.clusterAlgebra S) :
    s.clusterAlgebraBar S σ hσu ψ hψ_norm hψ_scalar hstate
      (s.clusterAlgebraBar S σ hσu ψ hψ_norm hψ_scalar hstate x) = x := by
  apply Subtype.ext
  have h1 : (⟨(s.clusterAlgebraBar S σ hσu ψ hψ_norm hψ_scalar hstate x : D),
      s.clusterAlgebra_le_liftOreLocalization_range S
        (s.clusterAlgebraBar S σ hσu ψ hψ_norm hψ_scalar hstate x).property⟩ :
        s.chart.liftOreLocalization.range) =
      s.skewFieldBar σ hσu
        ⟨x.val, s.clusterAlgebra_le_liftOreLocalization_range S x.property⟩ :=
    Subtype.ext (val_clusterAlgebraBar s S σ hσu ψ hψ_norm hψ_scalar hstate x)
  rw [val_clusterAlgebraBar, h1]
  exact congrArg Subtype.val (s.skewFieldBar_skewFieldBar σ hσu hσ _)

/-- The canonical involutive bar anti-automorphism `s.clusterAlgebra S ≃+* (s.clusterAlgebra S)ᵐᵒᵖ`
in a division ring `D` when `σ` is involutive. -/
noncomputable def clusterAlgebraBarRingEquiv [DecidableEq K] (s : Seed c row u D)
    (S : Set {i : I // i ∉ Set.range row}) (σ : R ≃+* R)
    (hσu : ∀ a b, σ ((u ^ s.form a b : Rˣ) : R) = ((u ^ s.form b a : Rˣ) : R))
    (hσ : Function.Involutive σ)
    (ψ : 𝕂 →*₀ 𝕂) (hψ_norm : ∀ H, (c.normalize H).map ψ = c.normalize (H.map ψ))
    (hψ_scalar : ∀ a, c.toScalar (ψ a) = σ (c.toScalar a))
    (hstate : s.state.map ψ = s.state) :
    s.clusterAlgebra S ≃+* (s.clusterAlgebra S)ᵐᵒᵖ where
  toFun := s.clusterAlgebraBarHom S σ hσu ψ hψ_norm hψ_scalar hstate
  invFun x := s.clusterAlgebraBar S σ hσu ψ hψ_norm hψ_scalar hstate (MulOpposite.unop x)
  left_inv x := s.clusterAlgebraBar_clusterAlgebraBar S σ hσu ψ hψ_norm hψ_scalar hstate hσ x
  right_inv x := by
    obtain ⟨y, rfl⟩ := MulOpposite.op_surjective x
    exact congrArg MulOpposite.op
      (s.clusterAlgebraBar_clusterAlgebraBar S σ hσu ψ hψ_norm hψ_scalar hstate hσ y)
  map_mul' x y := (s.clusterAlgebraBarHom S σ hσu ψ hψ_norm hψ_scalar hstate).map_mul x y
  map_add' x y := (s.clusterAlgebraBarHom S σ hσu ψ hψ_norm hψ_scalar hstate).map_add x y

/-- Every normalized cluster monomial is fixed by `s.clusterAlgebraBar`. -/
theorem val_clusterAlgebraBar_of_mem_clusterMonomials [DecidableEq K] (s : Seed c row u D)
    (S : Set {i : I // i ∉ Set.range row}) (σ : R ≃+* R)
    (hσu : ∀ a b, σ ((u ^ s.form a b : Rˣ) : R) = ((u ^ s.form b a : Rˣ) : R))
    (ψ : 𝕂 →*₀ 𝕂) (hψ_norm : ∀ H, (c.normalize H).map ψ = c.normalize (H.map ψ))
    (hψ_scalar : ∀ a, c.toScalar (ψ a) = σ (c.toScalar a))
    (hstate : s.state.map ψ = s.state) {v : D} (hv : v ∈ s.clusterMonomials) :
    ((s.clusterAlgebraBar S σ hσu ψ hψ_norm hψ_scalar hstate
        ⟨v, s.clusterMonomials_subset_clusterAlgebra S hv⟩ : s.clusterAlgebra S) : D) = v := by
  obtain ⟨t, ht, a, _, _, rfl⟩ := (s.mem_clusterMonomials_iff).mp hv
  exact ht.val_clusterAlgebraBar_monomial S σ hσu ψ hψ_norm hψ_scalar hstate _

/-- Every element of `s.chart.eval.range` lies in `s.chart.liftOreLocalization.range`. -/
theorem chart_eval_range_le_liftOreLocalization_range (s : Seed c row u D) :
    s.chart.eval.range ≤ s.chart.liftOreLocalization.range := by
  rintro x ⟨f, hf⟩
  have hf' : s.chart.eval f = x := hf
  have hcomp : s.chart.liftOreLocalization (numeratorHom f) = s.chart.eval f := by
    simpa only [AlgHom.comp_apply, OreLocalization.numeratorAlgHom_apply] using
      AlgHom.congr_fun (BasedChart.liftOreLocalization_comp_numeratorAlgHom s.chart) f
  exact ⟨numeratorHom f, by simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hf'] using hcomp⟩

/-- On `s.chart.eval.range`, `skewFieldBar` agrees with `s.chart.bar`. -/
theorem val_skewFieldBar_eq_chart_bar (s : Seed c row u D) (σ : R ≃+* R)
    (hσu : ∀ a b, σ ((u ^ s.form a b : Rˣ) : R) = ((u ^ s.form b a : Rˣ) : R))
    {x : D} (hx : x ∈ s.chart.eval.range) :
    ((s.skewFieldBar σ hσu ⟨x, s.chart_eval_range_le_liftOreLocalization_range hx⟩ :
        s.chart.liftOreLocalization.range) : D) =
      (s.chart.bar σ.toRingHom hσu ⟨x, hx⟩ : D) := by
  obtain ⟨f, hf⟩ := hx
  have hf' : s.chart.eval f = x := hf
  have hlift : s.chart.liftOreLocalization (numeratorHom f) = x := by
    rw [← hf']
    simpa only [AlgHom.comp_apply, OreLocalization.numeratorAlgHom_apply] using
      AlgHom.congr_fun (BasedChart.liftOreLocalization_comp_numeratorAlgHom s.chart) f
  have h1 : (⟨x, s.chart_eval_range_le_liftOreLocalization_range
        (hf' ▸ s.chart.eval.mem_range_self f)⟩ : s.chart.liftOreLocalization.range) =
      ⟨s.chart.liftOreLocalization (numeratorHom f),
        s.chart.liftOreLocalization.mem_range_self _⟩ := Subtype.ext hlift.symm
  have h2 : (⟨x, (hf' ▸ s.chart.eval.mem_range_self f)⟩ : s.chart.eval.range) =
      ⟨s.chart.eval f, s.chart.eval.mem_range_self f⟩ := Subtype.ext hf'.symm
  rw [h1, val_skewFieldBar_liftOreLocalization, BasedChart.oreBar_numeratorHom,
    ← OreLocalization.numeratorAlgHom_apply R, ← AlgHom.comp_apply,
    BasedChart.liftOreLocalization_comp_numeratorAlgHom, h2,
    s.chart.val_bar_eval (σ := σ.toRingHom) hσu]

/-- On `s.chartAlgebra S`, `skewFieldBar` agrees with `s.chartBar`. -/
theorem val_skewFieldBar_eq_chartBar (s : Seed c row u D)
    (S : Set {i : I // i ∉ Set.range row}) (σ : R ≃+* R)
    (hσu : ∀ a b, σ ((u ^ s.form a b : Rˣ) : R) = ((u ^ s.form b a : Rˣ) : R))
    {x : D} (hx : x ∈ s.chartAlgebra S) :
    ((s.skewFieldBar σ hσu ⟨x, s.chart_eval_range_le_liftOreLocalization_range
        (s.chartAlgebra_le_range S hx)⟩ : s.chart.liftOreLocalization.range) : D) =
      (s.chartBar S σ.toRingHom hσu ⟨x, hx⟩ : D) :=
  (s.val_skewFieldBar_eq_chart_bar σ hσu (s.chartAlgebra_le_range S hx)).trans
    (s.val_chartBar S hσu ⟨x, hx⟩).symm

end DivisionRingBar

section RealizeIntertwine

variable {𝕂 R I K A B : Type*} [CommMonoidWithZero 𝕂] [CommSemiring R] [Fintype I]
  [DecidableEq I] [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]
  {c : CoefficientSystem 𝕂 R} {row : K ↪ I} {u : Rˣ}

private def adjoinBarEqualizer (s : Seed c row u B) (ι : A →ₐ[R] B)
    {σ : R →+* R} (hσu : ∀ a b, σ ((u ^ s.form a b : Rˣ) : R) = ((u ^ s.form b a : Rˣ) : R))
    (j : A →+* Aᵐᵒᵖ) (hj_alg : ∀ r, j (algebraMap R A r) = algebraMap R Aᵐᵒᵖ (σ r)) :
    Subalgebra R A where
  carrier := {a : A | ∃ ha : ι a ∈ s.chart.eval.range,
    ι (MulOpposite.unop (j a)) = (s.chart.bar σ hσu ⟨ι a, ha⟩ : B)}
  one_mem' := ⟨by rw [map_one]; exact one_mem _, by
    have h1 : (⟨ι 1, by rw [map_one]; exact one_mem _⟩ : s.chart.eval.range) = 1 :=
      Subtype.ext (map_one ι)
    rw [map_one j, MulOpposite.unop_one, h1, s.chart.bar_one, OneMemClass.coe_one, map_one ι]⟩
  mul_mem' := fun ⟨ha, ha_eq⟩ ⟨hb, hb_eq⟩ ↦ ⟨by rw [map_mul]; exact mul_mem ha hb, by
    have hm : (⟨ι (_ * _), by rw [map_mul]; exact mul_mem ha hb⟩ : s.chart.eval.range) =
        ⟨ι _, ha⟩ * ⟨ι _, hb⟩ := Subtype.ext (map_mul ι _ _)
    rw [map_mul j, MulOpposite.unop_mul, map_mul ι, hm, s.chart.bar_mul,
      Subalgebra.coe_mul, ha_eq, hb_eq]⟩
  zero_mem' := ⟨by rw [map_zero]; exact zero_mem _, by
    have h0 : (⟨ι 0, by rw [map_zero]; exact zero_mem _⟩ : s.chart.eval.range) = 0 :=
      Subtype.ext (map_zero ι)
    rw [map_zero j, MulOpposite.unop_zero, h0, s.chart.bar_zero, ZeroMemClass.coe_zero, map_zero ι]⟩
  add_mem' := fun ⟨ha, ha_eq⟩ ⟨hb, hb_eq⟩ ↦ ⟨by rw [map_add]; exact add_mem ha hb, by
    have hadd : (⟨ι (_ + _), by rw [map_add]; exact add_mem ha hb⟩ : s.chart.eval.range) =
        ⟨ι _, ha⟩ + ⟨ι _, hb⟩ := Subtype.ext (map_add ι _ _)
    rw [map_add j, MulOpposite.unop_add, map_add ι, hadd, s.chart.bar_add,
      Subalgebra.coe_add, ha_eq, hb_eq]⟩
  algebraMap_mem' r := ⟨by rw [ι.commutes]; exact algebraMap_mem _ r, by
    have hr : (⟨ι (algebraMap R A r), by rw [ι.commutes]; exact algebraMap_mem _ r⟩ :
        s.chart.eval.range) = algebraMap R s.chart.eval.range r := Subtype.ext (ι.commutes r)
    rw [hj_alg r, MulOpposite.algebraMap_apply, MulOpposite.unop_op, ι.commutes,
      hr, s.chart.bar_algebraMap]; rfl⟩

private theorem unop_apply_eq_bar_on_adjoin (s : Seed c row u B) (ι : A →ₐ[R] B)
    {σ : R →+* R} (hσu : ∀ a b, σ ((u ^ s.form a b : Rˣ) : R) = ((u ^ s.form b a : Rˣ) : R))
    (j : A →+* Aᵐᵒᵖ) (hj_alg : ∀ r, j (algebraMap R A r) = algebraMap R Aᵐᵒᵖ (σ r))
    {coords : I → A} (hcoords : ∀ i, ι (coords i) = s.chart.monomial (Finsupp.single i 1))
    (hfix_coords : ∀ i, MulOpposite.unop (j (coords i)) = coords i)
    {x : A} (hx : x ∈ Algebra.adjoin R (Set.range coords)) :
    ∃ hxr : ι x ∈ s.chart.eval.range,
      ι (MulOpposite.unop (j x)) = (s.chart.bar σ hσu ⟨ι x, hxr⟩ : B) := by
  have hle : Algebra.adjoin R (Set.range coords) ≤ adjoinBarEqualizer s ι hσu j hj_alg := by
    apply Algebra.adjoin_le
    rintro _ ⟨i, rfl⟩
    refine ⟨by rw [hcoords i]; exact s.chart.monomial_mem_range _, ?_⟩
    have hi : (⟨ι (coords i), by rw [hcoords i]; exact s.chart.monomial_mem_range _⟩ :
        s.chart.eval.range) =
        ⟨(s.chart.monomial (Finsupp.single i 1) : B), s.chart.monomial_mem_range _⟩ :=
      Subtype.ext (hcoords i)
    rw [hfix_coords i, hi, s.chart.val_bar_monomial, hcoords i]
  exact hle hx

/-- If `j` fixes preimages of every initial coordinate of `t`, then `j` fixes the preimage of
every nonnegative-exponent normalized monomial of `t`. -/
theorem unop_apply_eq_self_of_apply_eq_monomial_of_nonneg (t : Seed c row u B)
    (ι : A →ₐ[R] B) (hι : Function.Injective ι)
    {σ : R →+* R} (hσu : ∀ a b, σ ((u ^ t.form a b : Rˣ) : R) = ((u ^ t.form b a : Rˣ) : R))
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
  have hrange : (Set.range fun i : I ↦ (t.chart.monomial (Finsupp.single i 1) : B)) =
      ι '' Set.range coords := by
    ext z
    simp [Set.mem_image, hcoords_eq]
  rw [hrange, ← AlgHom.map_adjoin] at hmem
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
    (hσu : ∀ a b, σ ((u ^ t.form a b : Rˣ) : R) = ((u ^ t.form b a : Rˣ) : R))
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
  have hrange : (Set.range fun r : I ↦ (t.chart.monomial (Finsupp.single r 1) : B)) =
      ι '' Set.range coords := by ext z; simp [Set.mem_image, hcoords_eq]
  rw [hrange, ← AlgHom.map_adjoin] at hprod_mem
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
    (hσu : ∀ a b, σ ((u ^ t.form a b : Rˣ) : R) = ((u ^ t.form b a : Rˣ) : R))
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
    {σ : R →+* R} (hσu : ∀ a b, σ ((u ^ s.form a b : Rˣ) : R) = ((u ^ s.form b a : Rˣ) : R))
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

private def realizeIntertwineSubalgebra [DecidableEq K] (s : Seed c row u B)
    (S : Set {i : I // i ∉ Set.range row}) (ι : A →ₐ[R] B) (hι : Function.Injective ι)
    (hvar : s.clusterVariables ⊆ ι.range)
    (hfr : ∀ f : {i : I // i ∉ Set.range row},
      (s.chart.monomial (Finsupp.single f.val 1) : B) ∈ ι.range)
    (hinv : ∀ f ∈ S, (((s.chart.monomial (Finsupp.single f.val 1))⁻¹ : Bˣ) : B) ∈ ι.range)
    {σ : R →+* R} (j : A →+* Aᵐᵒᵖ)
    (hj_alg : ∀ r, j (algebraMap R A r) = algebraMap R Aᵐᵒᵖ (σ r))
    (barCA : s.clusterAlgebra S →+* (s.clusterAlgebra S)ᵐᵒᵖ)
    (hbar_alg : ∀ r, barCA (algebraMap R (s.clusterAlgebra S) r) =
      algebraMap R (s.clusterAlgebra S)ᵐᵒᵖ (σ r)) : Subalgebra R B where
  carrier := {y : B | ∃ hy : y ∈ s.clusterAlgebra S,
    j (s.realizeClusterAlgebra S ι hι hvar hfr hinv ⟨y, hy⟩) =
      MulOpposite.op (s.realizeClusterAlgebra S ι hι hvar hfr hinv
        (MulOpposite.unop (barCA ⟨y, hy⟩)))}
  one_mem' := ⟨one_mem _, by
    have h1 : (⟨1, one_mem _⟩ : s.clusterAlgebra S) = 1 := rfl
    simp [h1]⟩
  mul_mem' := by
    rintro a b ⟨ha, ha_eq⟩ ⟨hb, hb_eq⟩
    refine ⟨mul_mem ha hb, by
      have hm : (⟨a * b, mul_mem ha hb⟩ : s.clusterAlgebra S) = ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
      rw [hm, map_mul, map_mul j, map_mul barCA, MulOpposite.unop_mul,
        map_mul, MulOpposite.op_mul, ha_eq, hb_eq]⟩
  zero_mem' := ⟨zero_mem _, by
    have h0 : (⟨0, zero_mem _⟩ : s.clusterAlgebra S) = 0 := rfl
    simp [h0]⟩
  add_mem' := by
    rintro a b ⟨ha, ha_eq⟩ ⟨hb, hb_eq⟩
    refine ⟨add_mem ha hb, by
      have ha' : (⟨a + b, add_mem ha hb⟩ : s.clusterAlgebra S) = ⟨a, ha⟩ + ⟨b, hb⟩ := rfl
      rw [ha', map_add, map_add j, map_add barCA, MulOpposite.unop_add,
        map_add, MulOpposite.op_add, ha_eq, hb_eq]⟩
  algebraMap_mem' r := ⟨algebraMap_mem _ r, by
    have hr : (⟨algebraMap R B r, algebraMap_mem _ r⟩ : s.clusterAlgebra S) =
        algebraMap R (s.clusterAlgebra S) r := rfl
    rw [hr, AlgHom.commutes, hj_alg, hbar_alg, MulOpposite.algebraMap_apply,
      MulOpposite.algebraMap_apply, MulOpposite.unop_op, AlgHom.commutes]⟩

private theorem unop_apply_inv_eq_self (ι : A →ₐ[R] B) (hι : Function.Injective ι)
    (j : A →+* Aᵐᵒᵖ) {uB : Bˣ} {a b : A} (ha : ι a = uB) (ha_fix : MulOpposite.unop (j a) = a)
    (hb : ι.toRingHom b = (uB⁻¹ : Bˣ)) : MulOpposite.unop (j b) = b := by
  have hb' : ι b = (uB⁻¹ : Bˣ) := hb
  have hba : b * a = 1 := hι (by rw [map_mul, hb', ha, Units.inv_mul, map_one])
  have h1 := congrArg MulOpposite.unop (congrArg j hba)
  rw [map_mul, MulOpposite.unop_mul, ha_fix, map_one, MulOpposite.unop_one] at h1
  have hι1 := congrArg ι h1
  rw [map_mul, ha, map_one] at hι1
  exact hι (uB.isUnit.mul_left_cancel (hι1.trans (Units.mul_inv uB).symm |>.trans (by rw [← hb'])))

/-- Any realization homomorphism `s.realizeClusterAlgebra` intertwines any `σ`-semilinear
anti-homomorphism `barCA` on `s.clusterAlgebra S` fixing all reachable coordinates and selected
frozen inverses with any `σ`-semilinear anti-homomorphism `j : A →+* Aᵐᵒᵖ` fixing the initial
coordinate preimages. -/
theorem realizeClusterAlgebra_intertwine_bar [DecidableEq K] (s : Seed c row u B)
    (S : Set {i : I // i ∉ Set.range row}) (ι : A →ₐ[R] B) (hι : Function.Injective ι)
    (hvar : s.clusterVariables ⊆ ι.range)
    (hfr : ∀ f : {i : I // i ∉ Set.range row},
      (s.chart.monomial (Finsupp.single f.val 1) : B) ∈ ι.range)
    (hinv : ∀ f ∈ S, (((s.chart.monomial (Finsupp.single f.val 1))⁻¹ : Bˣ) : B) ∈ ι.range)
    {σ : R →+* R} (hσu : ∀ a b, σ ((u ^ s.form a b : Rˣ) : R) = ((u ^ s.form b a : Rˣ) : R))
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
    · refine ⟨s.mutable_coordinate_mem_clusterAlgebra ht S k, ?_⟩
      obtain ⟨b, hb, hb_fix⟩ :=
        ht.unop_apply_eq_self_of_apply_eq_coordinate ι hι hσu hfix j hj_alg hvar hcoords (row k)
      rw [hbar_mut t ht k, s.realizeClusterAlgebra_eq_of_apply_eq S ι hι hvar hfr hinv hb,
        ← MulOpposite.op_unop (j b), hb_fix]
    · refine ⟨s.frozen_coordinate_mem_clusterAlgebra S f, ?_⟩
      obtain ⟨a, ha, ha_fix⟩ := hcoords f.val
      rw [hbar_fr f, s.realizeClusterAlgebra_eq_of_apply_eq S ι hι hvar hfr hinv ha,
        ← MulOpposite.op_unop (j a), ha_fix]
    · refine ⟨s.inv_frozen_mem_clusterAlgebra S hf, ?_⟩
      obtain ⟨a, ha, ha_fix⟩ := hcoords f.val
      obtain ⟨b, hb⟩ := hinv f hf
      rw [hbar_inv f hf, s.realizeClusterAlgebra_eq_of_apply_eq S ι hι hvar hfr hinv hb,
        ← MulOpposite.op_unop (j b), unop_apply_inv_eq_self ι hι j ha ha_fix hb]
  exact (hle x.property).2

end RealizeIntertwine

section OrdinaryQuantum

variable {I K D : Type*} [Fintype I] [DecidableEq I] [Semiring D]
  [Algebra (LaurentPolynomial ℤ) D] {row : K ↪ I}

/-- Every ordinary quantum seed over `ℤ[v; v⁻¹]` satisfies the bar compatibility condition for
the inversion involution `v ↦ v⁻¹`. -/
theorem IsOrdinaryQuantum.barCondition
    (s : Seed (CoefficientSystem.trivial (LaurentPolynomial ℤ)) row
      (LaurentPolynomial.genericUnit ℤ) D) (a b : I →₀ ℤ) :
    (LaurentPolynomial.invert (R := ℤ)) ((LaurentPolynomial.genericUnit ℤ ^ s.form a b :
        (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) =
      ((LaurentPolynomial.genericUnit ℤ ^ s.form b a : (LaurentPolynomial ℤ)ˣ) :
        LaurentPolynomial ℤ) :=
  QuantumTorus.laurentBarCondition s.isAlt a b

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
  s.upperClusterAlgebraBarRingEquiv S (LaurentPolynomial.invert (R := ℤ)).toRingHom
    (barCondition s) (fun _ ht ↦ hs.reachable_isBarFixed ht) LaurentPolynomial.involutive_invert

/-- In a division ring `B`, an ordinary quantum seed carries a canonical involutive bar
anti-automorphism on `s.clusterAlgebra S` fixing every normalized cluster monomial. -/
noncomputable def IsOrdinaryQuantum.clusterAlgebraBarRingEquiv [DecidableEq K] {B : Type*}
    [DivisionRing B] [Algebra (LaurentPolynomial ℤ) B]
    {s : Seed (CoefficientSystem.trivial (LaurentPolynomial ℤ)) row
      (LaurentPolynomial.genericUnit ℤ) B} (hs : s.IsOrdinaryQuantum)
    (S : Set {i : I // i ∉ Set.range row}) :
    s.clusterAlgebra S ≃+* (s.clusterAlgebra S)ᵐᵒᵖ :=
  s.clusterAlgebraBarRingEquiv S (LaurentPolynomial.invert (R := ℤ)).toRingEquiv (barCondition s)
    LaurentPolynomial.involutive_invert
    (LaurentPolynomial.invert (R := ℤ)).toRingEquiv.toMonoidWithZeroHom
    (fun _ ↦ by simp) (fun _ ↦ by simp) ((isBarFixed_trivial_iff _).mp hs.isBarFixed)

end OrdinaryQuantum

end TauCeti.Seed
