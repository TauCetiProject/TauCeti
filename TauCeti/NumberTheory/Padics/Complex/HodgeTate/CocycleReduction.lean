/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.NumberTheory.Padics.Complex.HodgeTate.Frame
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Basic
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Algebra.Monoid
import TauCeti.NumberTheory.Cyclotomic.CyclotomicCharacter

/-!
# Reduction modulo `p ^ m` and corestriction of Hodge–Tate cocycles

For a `1`-cocycle `c : Γ → T` of a finite free `ℤ_[p]`-representation `ρ` occurring as the
off-diagonal block of an extension `σ` on `T × ℤ_[p]` with a column Hodge–Tate frame
(`PadicComplex.IsHodgeTateFrame`), `c g` is eventually divisible by `p ^ m` near `1` along
`j : Γ →* Gal(PadicAlgCl p / ℚ_[p])`. Reducing `c` by a `Γ`-equivariant map `q : T →+ V`
with kernel `p ^ m • T` yields a locally constant continuous `1`-cocycle in
`TauCeti.ContCohomology.Z1 Γ V`, with kernel `p ^ m • Z` on any `p`-saturated submodule `Z`.
Surjective equivariant reduction hits all coboundaries, and transversal corestriction preserves
period-trivialized cocycles in `B ⊗[R] T` while intertwining `q` with
`TauCeti.ContCohomology.cochainsCor1` and its Shapiro lift on `Γ ⧸ U → V`.

## References

* S. Bloch and K. Kato, *L-functions and Tamagawa numbers of motives*, in *The Grothendieck
  Festschrift*, Vol. I, Progr. Math. **86** (1990), 333–400, §3.8.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/PadicHodge/BlochKato.lean` (`New.Period.crysCocycles.eventually_eq_pow_smul`,
`New.Period.crysCocycles.continuous_comp`, `New.Period.IsPotentiallyCrystalline.comp_mem_Z1`,
`New.Period.IsPotentiallyCrystalline.ker_reducedCocycle`,
`New.Period.IsPotentiallyCrystalline.holdsCorestrictions`).
-/

public section

open Topology Filter Module Matrix TensorProduct
open scoped TensorProduct

namespace PadicComplex

section Divisibility

variable {p : ℕ} [hp : Fact p.Prime] {Γ T ι : Type*} [Monoid Γ]
  [AddCommGroup T] [Module ℤ_[p] T] [Fintype ι] [DecidableEq ι]
  {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)}

/-- A column Hodge–Tate frame `P` of weights `k` for `ρ` in a finite basis `e` expresses
`((ρ g).toMatrix e e).map γ` near `1` as `P * diagonal (χ(j g) ^ (-k l)) * j g • P⁻¹`. -/
theorem toMatrix_eq_of_isHodgeTateFrame {R M κ : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] [Fintype κ] [DecidableEq κ] {ρ : Representation R Γ M} {γ : R →+* ℂ_[p]}
    {e : Basis κ R M} {P : Matrix κ κ ℂ_[p]} {k : κ → ℤ}
    (hP : IsHodgeTateFrame j ρ γ e P k) :
    ∀ᶠ g in comap j (𝓝 1), ((ρ g).toMatrix e e).map γ =
      P * Matrix.diagonal (fun l ↦ twist (-k l) (j g).toRingEquiv) *
        P⁻¹.map (MulSemiringAction.toRingHom _ ℂ_[p] (j g)) := by
  obtain ⟨hP_unit, h_cols⟩ := (isHodgeTateFrame_iff _ P k).mp hP
  filter_upwards [h_cols] with g hg
  let φ := MulSemiringAction.toRingHom (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) ℂ_[p] (j g)
  have hAP : ((ρ g).toMatrix e e).map γ * P.map φ =
      P * Matrix.diagonal (fun l ↦ twist (-k l) (j g).toRingEquiv) := by
    ext a r
    have hcol : (P.map φ).col r = j g • P.col r := by ext l; simp [φ]
    have hmv : (((ρ g).toMatrix e e).map γ * P.map φ) a r =
        (((ρ g).toMatrix e e).map γ *ᵥ (j g • P.col r)) a := by
      rw [← hcol, ← Matrix.col_mul_eq_mulVec_col, Matrix.col_apply]
    rw [hmv, hg r, Pi.smul_apply, Matrix.col_apply, smul_eq_mul, Matrix.mul_diagonal,
      mul_comm (P a r)]
  have hPmap : P.map φ * P⁻¹.map φ = 1 := by
    simpa [IsUnit.unit_spec] using
      Matrix.GeneralLinearGroup.coe_map_mul_map_inv (f := φ) hP_unit.unit
  calc ((ρ g).toMatrix e e).map γ
      = ((ρ g).toMatrix e e).map γ * (P.map φ * P⁻¹.map φ) := by rw [hPmap, Matrix.mul_one]
    _ = (((ρ g).toMatrix e e).map γ * P.map φ) * P⁻¹.map φ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hAP]

/-- If an extension representation `σ` on `T × ℤ_[p]` with `(σ g (0, 1)).fst = c g` admits a
column Hodge–Tate frame `P` of weights `k` in `e.prod (Basis.singleton Unit ℤ_[p])`, then for
every `m : ℕ`, `c g` is divisible by `p ^ m` in `T` for all `g` near `1` along `j`. -/
theorem eventually_exists_pow_smul_of_isHodgeTateFrame
    (e : Basis ι ℤ_[p] T) {c : Γ → T} (σ : Representation ℤ_[p] Γ (T × ℤ_[p]))
    (hc : ∀ g : Γ, (σ g (0, 1)).fst = c g) {P : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ_[p]}
    {k : ι ⊕ Unit → ℤ}
    (hP : IsHodgeTateFrame j σ ((algebraMap ℚ_[p] ℂ_[p]).comp (algebraMap ℤ_[p] ℚ_[p]))
      (e.prod (Basis.singleton Unit ℤ_[p])) P k) (m : ℕ) :
    ∀ᶠ g in comap j (𝓝 1), ∃ y : T, c g = (p : ℤ_[p]) ^ m • y := by
  obtain ⟨hP_unit, -⟩ := (isHodgeTateFrame_iff _ P k).mp hP
  have hdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP_unit
  let entry (i : ι) (τ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) : ℂ_[p] :=
    ∑ l : ι ⊕ Unit, P (.inl i) l * (twist (-k l) τ.toRingEquiv * τ • P⁻¹ l (.inr ()))
  have h_cont (i : ι) : Continuous (entry i) := by
    have hterm (l : ι ⊕ Unit) : Continuous fun τ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p ↦
        P (.inl i) l * (twist (-k l) τ.toRingEquiv * τ • P⁻¹ l (.inr ())) := by
      have hchi := cyclotomicCharacter.continuous p ℚ_[p] (PadicAlgCl p)
      have halg : Continuous (algebraMap ℚ_[p] ℂ_[p]) :=
        (AddMonoidHomClass.isometry_of_norm (algebraMap ℚ_[p] ℂ_[p])
          (norm_algebraMap' ℂ_[p])).continuous
      have htw : Continuous fun τ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p ↦
          twist (-k l) τ.toRingEquiv := by
        simp_rw [twist_def]
        exact halg.comp <| (continuous_subtypeVal (p := fun x : ℚ_[p] ↦ ‖x‖ ≤ 1)).comp <|
          (Units.continuous_val (M := ℤ_[p])).comp (hchi.zpow (-k l))
      exact continuous_const.mul
        (htw.mul (continuous_smul.comp (continuous_id.prodMk continuous_const)))
    fun_prop
  have h_small (i : ι) : ∀ᶠ τ in 𝓝 (1 : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p),
      ‖entry i τ‖ ≤ (p : ℝ) ^ (-(m : ℤ)) := by
    have h1 : entry i 1 = 0 := by
      have h0 : (P * P⁻¹) (.inl i) (.inr ()) = 0 := by simp [Matrix.mul_nonsing_inv P hdet]
      have h1_eq : (1 : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p).toRingEquiv = 1 := rfl
      simpa [entry, twist_def, h1_eq, Matrix.mul_apply] using h0
    have hlim : Tendsto (fun τ ↦ ‖entry i τ‖) (𝓝 1) (𝓝 0) := by
      simpa [h1] using ((h_cont i).norm.continuousAt (x := 1)).tendsto
    exact (hlim.eventually (gt_mem_nhds (zpow_pos (Nat.cast_pos.mpr hp.out.pos) _))).mono
      fun _ h ↦ h.le
  filter_upwards [toMatrix_eq_of_isHodgeTateFrame hP,
    eventually_all.mpr fun i ↦ (h_small i).comap j] with g hg hg_small
  have h_dvd (i : ι) : (p : ℤ_[p]) ^ m ∣ e.repr (c g) i := by
    have h1 := hg_small i
    have hentry : entry i (j g) = algebraMap ℚ_[p] ℂ_[p] (e.repr (c g) i) := by
      have hAi := congrFun (congrFun hg (.inl i)) (.inr ())
      rw [Matrix.mul_apply] at hAi
      simp only [Matrix.mul_diagonal, Matrix.map_apply, MulSemiringAction.toRingHom_apply,
        mul_assoc] at hAi
      simpa [entry, LinearMap.toMatrix_apply, hc g] using hAi.symm
    rw [hentry, norm_algebraMap'] at h1
    exact Ideal.mem_span_singleton.mp ((PadicInt.norm_le_pow_iff_mem_span_pow _ m).mp h1)
  choose y hy using h_dvd
  exact ⟨e.equivFun.symm y, e.ext_elem fun i ↦ by simp [hy, Finsupp.single_apply]⟩

end Divisibility

section Reduction

variable {p : ℕ} [Fact p.Prime] {Γ T V : Type*} [AddCommGroup T] [Module ℤ_[p] T] [AddCommGroup V]

/-- If `c : Γ → T` is a `1`-cocycle eventually divisible by `p ^ m` near `1` and `q : T →+ V`
is killed by `p ^ m`, then `q ∘ c` is locally constant. -/
theorem isLocallyConstant_comp_of_eventually_pow_smul
    [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    (ρ : Representation ℤ_[p] Γ T) {c : Γ → T} (hc : ∀ g h : Γ, c (g * h) = c g + ρ g (c h))
    (m : ℕ) (hdiv : ∀ᶠ g in 𝓝 (1 : Γ), ∃ y : T, c g = (p : ℤ_[p]) ^ m • y)
    (q : T →+ V) (hq : ∀ y : T, p ^ m • q y = 0) :
    IsLocallyConstant (q ∘ c) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  have hmul : Filter.Tendsto (fun h : Γ ↦ g⁻¹ * h) (𝓝 g) (𝓝 1) := by
    simpa using ((continuous_const_mul g⁻¹).continuousAt (x := g)).tendsto
  filter_upwards [hmul.eventually hdiv] with h ⟨y, hy⟩
  have hgh : h = g * (g⁻¹ * h) := by simp
  rw [Function.comp_apply, Function.comp_apply, hgh, hc, map_add, hy, map_smul, ← Nat.cast_pow,
    Nat.cast_smul_eq_nsmul, map_nsmul, hq, add_zero]

/-- An equivariant reduction modulo `p ^ m` of an eventually `p ^ m`-divisible `1`-cocycle
lies in `TauCeti.ContCohomology.Z1 Γ V`. -/
theorem comp_mem_Z1_of_eventually_pow_smul
    [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [DistribMulAction Γ V]
    (ρ : Representation ℤ_[p] Γ T) {c : Γ → T} (hc : ∀ g h : Γ, c (g * h) = c g + ρ g (c h))
    (m : ℕ) (hdiv : ∀ᶠ g in 𝓝 (1 : Γ), ∃ y : T, c g = (p : ℤ_[p]) ^ m • y)
    (q : T →+ V) (hq_eq : ∀ (g : Γ) (x : T), q (ρ g x) = g • q x)
    (hq : ∀ y : T, p ^ m • q y = 0) :
    q ∘ c ∈ TauCeti.ContCohomology.Z1 Γ V := by
  rw [TauCeti.ContCohomology.mem_Z1_iff]
  exact ⟨(isLocallyConstant_comp_of_eventually_pow_smul ρ hc m hdiv q hq).continuous,
    fun g h ↦ by simp [hc g h, hq_eq, add_comm]⟩

/-- On a `p`-saturated `ℤ_[p]`-submodule `Z ≤ (Γ → T)`, a map `c ∈ Z` is killed by `q : T →+ V`
with kernel `p ^ m • T` if and only if `c ∈ p ^ m • Z`. -/
theorem comp_eq_zero_iff_exists_pow_smul
    {Z : Submodule ℤ_[p] (Γ → T)} (hZ : ∀ c : Γ → T, (p : ℤ_[p]) • c ∈ Z → c ∈ Z)
    {m : ℕ} {q : T →+ V}
    (hq : q.ker = (LinearMap.lsmul ℤ_[p] T ((p : ℤ_[p]) ^ m)).range.toAddSubgroup)
    {c : Γ → T} (hc : c ∈ Z) :
    q ∘ c = 0 ↔ ∃ b ∈ Z, (p : ℤ_[p]) ^ m • b = c := by
  have hsat : ∀ k : ℕ, ∀ b : Γ → T, (p : ℤ_[p]) ^ k • b ∈ Z → b ∈ Z := by
    intro k; induction k with
    | zero => intro b hb; simpa using hb
    | succ k ih => intro b hb; rw [pow_succ', mul_smul] at hb; exact ih b (hZ _ hb)
  constructor
  · intro h0
    have hdiv : ∀ g : Γ, ∃ y : T, (p : ℤ_[p]) ^ m • y = c g := fun g ↦ by
      have hg : c g ∈ q.ker := congrFun h0 g; rwa [hq] at hg
    choose b hb using hdiv
    have hbc : (p : ℤ_[p]) ^ m • b = c := funext hb
    exact ⟨b, hsat m b (hbc.symm ▸ hc), hbc⟩
  · rintro ⟨b, -, rfl⟩
    refine funext fun g ↦ ?_
    have hg : ((p : ℤ_[p]) ^ m • b) g ∈ q.ker := by rw [hq]; exact ⟨b g, rfl⟩
    exact hg

/-- Surjective `Γ`-equivariant reduction sends coboundaries of `ρ` onto all coboundaries of `V`. -/
theorem d0_mem_image_comp [Group Γ] [DistribMulAction Γ V]
    (ρ : Representation ℤ_[p] Γ T) {Z : Set (Γ → T)}
    (hZ : ∀ x : T, (fun g : Γ ↦ ρ g x - x) ∈ Z)
    {q : T →+ V} (hq_eq : ∀ (g : Γ) (x : T), q (ρ g x) = g • q x)
    (hq_surj : Function.Surjective q) (v : V) :
    TauCeti.ContCohomology.d0 Γ V v ∈ (fun c ↦ q ∘ c) '' Z := by
  obtain ⟨x, rfl⟩ := hq_surj v
  exact ⟨fun g ↦ ρ g x - x, hZ x, funext fun g ↦ by simp [TauCeti.ContCohomology.d0_apply, hq_eq]⟩

end Reduction

section Corestriction

variable {R Γ B T V : Type*} [CommRing R] [Group Γ] [CommRing B] [Algebra R B]
  [MulSemiringAction Γ B] [SMulCommClass Γ R B] [AddCommGroup T] [Module R T]
  [AddCommGroup V] [DistribMulAction Γ V]

/-- Transversal corestriction sends a `B`-trivialized cocycle of a finite-index subgroup `U ≤ Γ`
with period `Y ∈ B ⊗[R] T` to a `B`-trivialized cocycle of `Γ` with period `∑ x, (t x) • Y`. -/
theorem one_tmul_corestriction_eq_sub
    (ρ : Representation R Γ T) (U : Subgroup Γ) [Fintype (Γ ⧸ U)]
    (t : Γ ⧸ U → Γ) (ht : ∀ x : Γ ⧸ U, (QuotientGroup.mk (t x) : Γ ⧸ U) = x)
    {c' : U → T} {Y : B ⊗[R] T}
    (hY : ∀ u : U, (1 : B) ⊗ₜ[R] c' u =
      TensorProduct.map (MulSemiringAction.toAlgHom R B u.val).toLinearMap (ρ u.val) Y - Y)
    (g : Γ) :
    (1 : B) ⊗ₜ[R] (∑ x : Γ ⧸ U,
      ρ (t x) (c' ⟨TauCeti.lWord U t x g, TauCeti.lWord_mem U t ht x g⟩)) =
    TensorProduct.map (MulSemiringAction.toAlgHom R B g).toLinearMap (ρ g)
      (∑ x : Γ ⧸ U,
        TensorProduct.map (MulSemiringAction.toAlgHom R B (t x)).toLinearMap (ρ (t x)) Y) -
      ∑ x : Γ ⧸ U,
        TensorProduct.map (MulSemiringAction.toAlgHom R B (t x)).toLinearMap (ρ (t x)) Y := by
  let act (a : Γ) : B ⊗[R] T →ₗ[R] B ⊗[R] T :=
    TensorProduct.map (MulSemiringAction.toAlgHom R B a).toLinearMap (ρ a)
  have hcomp (a b : Γ) (z : B ⊗[R] T) : act a (act b z) = act (a * b) z := by
    induction z using TensorProduct.inductionOn with
    | tmul r v => simp [act, mul_smul, map_mul]
    | add _ _ hz₁ hz₂ => simp [hz₁, hz₂]
  have hsum : (1 : B) ⊗ₜ[R] (∑ x : Γ ⧸ U,
      ρ (t x) (c' ⟨TauCeti.lWord U t x g, TauCeti.lWord_mem U t ht x g⟩)) =
      ∑ x : Γ ⧸ U, act (t x)
        ((1 : B) ⊗ₜ[R] c' ⟨TauCeti.lWord U t x g, TauCeti.lWord_mem U t ht x g⟩) := by
    rw [TensorProduct.tmul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [act]
  have hreindex : ∑ x : Γ ⧸ U, act g (act (t x) Y) = ∑ x : Γ ⧸ U, act g (act (t (g⁻¹ • x)) Y) :=
    ((MulAction.bijective g⁻¹).sum_comp _).symm
  rw [hsum, map_sum, hreindex, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [hY ⟨TauCeti.lWord U t x g, TauCeti.lWord_mem U t ht x g⟩, map_sub, hcomp, hcomp,
    TauCeti.transversal_mul_lWord]

/-- Equivariant reduction `q : T →+ V` intertwines `T`-level transversal corestriction with
`TauCeti.ContCohomology.cochainsCor1`. -/
theorem cochainsCor1_comp_eq
    (ρ : Representation R Γ T) (U : Subgroup Γ) [U.FiniteIndex] [Fintype (Γ ⧸ U)]
    (t : Γ ⧸ U → Γ) (ht : ∀ x : Γ ⧸ U, (QuotientGroup.mk (t x) : Γ ⧸ U) = x)
    (q : T →+ V) (hq_eq : ∀ (g : Γ) (x : T), q (ρ g x) = g • q x) (c' : U → T) :
    (fun g : Γ ↦ q (∑ x : Γ ⧸ U,
      ρ (t x) (c' ⟨TauCeti.lWord U t x g, TauCeti.lWord_mem U t ht x g⟩))) =
    TauCeti.ContCohomology.cochainsCor1 Γ V U t ht (q ∘ c') := by
  ext g
  rw [map_sum, TauCeti.ContCohomology.cochainsCor1_apply]
  exact Finset.sum_congr (by ext; simp) fun x _ ↦ hq_eq (t x) _

/-- For an open finite-index subgroup `U ≤ Γ` with normalized transversal `t` (`t ⟦1⟧ = 1`),
the Shapiro cochain `g ↦ (x ↦ t x • f (ℓᵗ_x g))` attached to `f ∈ Z1 U V` is continuous,
satisfies the `1`-cocycle law for `(g • F) x = g • F (g⁻¹ • x)`, evaluates on `U` at `⟦1⟧`
to `f`, and sums over `Γ ⧸ U` to `cochainsCor1 Γ V U t ht f`. -/
theorem shapiroCocycle_spec
    [TopologicalSpace Γ] [SeparatelyContinuousMul Γ] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul Γ V]
    (U : Subgroup Γ) (hU : IsOpen (U : Set Γ)) [U.FiniteIndex] [Fintype (Γ ⧸ U)]
    (t : Γ ⧸ U → Γ) (ht : ∀ x : Γ ⧸ U, (QuotientGroup.mk (t x) : Γ ⧸ U) = x)
    (ht1 : t (QuotientGroup.mk 1) = 1)
    {f : U → V} (hf : f ∈ TauCeti.ContCohomology.Z1 U V) :
    let F : Γ → (Γ ⧸ U → V) :=
      fun g x ↦ t x • f ⟨TauCeti.lWord U t x g, TauCeti.lWord_mem U t ht x g⟩
    Continuous F ∧
    (∀ g h : Γ, ∀ x : Γ ⧸ U, F (g * h) x = F g x + g • F h (g⁻¹ • x)) ∧
    (∀ u : U, F u.val (QuotientGroup.mk 1) = f u) ∧
    (∀ g : Γ, ∑ x : Γ ⧸ U, F g x = TauCeti.ContCohomology.cochainsCor1 Γ V U t ht f g) := by
  obtain ⟨hf_cont, hf_coc⟩ := TauCeti.ContCohomology.mem_Z1_iff.mp hf
  refine ⟨continuous_pi fun x ↦ (continuous_const_smul (t x)).comp <|
      hf_cont.comp ((TauCeti.continuous_lWord U t hU x).subtype_mk _),
    fun g h x ↦ ?_, fun u ↦ ?_, fun g ↦ ?_⟩
  · dsimp only
    have hmul : (⟨TauCeti.lWord U t x (g * h), TauCeti.lWord_mem U t ht x (g * h)⟩ : U) =
        ⟨TauCeti.lWord U t x g, TauCeti.lWord_mem U t ht x g⟩ *
        ⟨TauCeti.lWord U t (g⁻¹ • x) h, TauCeti.lWord_mem U t ht (g⁻¹ • x) h⟩ := by
      ext; exact (TauCeti.lWord_mul_lWord U t x g h).symm
    have hsmul : (⟨TauCeti.lWord U t x g, TauCeti.lWord_mem U t ht x g⟩ : U) •
          f ⟨TauCeti.lWord U t (g⁻¹ • x) h, TauCeti.lWord_mem U t ht (g⁻¹ • x) h⟩ =
        TauCeti.lWord U t x g •
          f ⟨TauCeti.lWord U t (g⁻¹ • x) h, TauCeti.lWord_mem U t ht (g⁻¹ • x) h⟩ := rfl
    rw [hmul, hf_coc, hsmul, smul_add, add_comm (t x • f _), ← mul_smul,
      TauCeti.transversal_mul_lWord, mul_smul]
  · have hu : (⟨TauCeti.lWord U t (QuotientGroup.mk 1) u.val,
        TauCeti.lWord_mem U t ht (QuotientGroup.mk 1) u.val⟩ : U) = u := by
      ext
      have hcos : u.val⁻¹ • (QuotientGroup.mk 1 : Γ ⧸ U) = QuotientGroup.mk 1 := by
        simp [U.inv_mem u.property]
      simp [TauCeti.lWord_def, ht1, hcos]
    simp [ht1, hu]
  · rw [TauCeti.ContCohomology.cochainsCor1_apply]
    exact Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl

end Corestriction

end PadicComplex
