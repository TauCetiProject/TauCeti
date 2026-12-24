/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Tower.Coefficients
public import TauCeti.LinearAlgebra.Eigenspace.FilteredLift
import TauCeti.LinearAlgebra.Submodule.Quotient

/-!
# Completion of a filtration with separated scalar actions

For a fixed lower bound, take the limit of all finite intervals of a decreasing filtration.
When an endomorphism acts by scalars with pairwise unit differences on the graded pieces,
the limit is naturally the product of those pieces. The expansion recovers each coefficient
by subtraction of an image of the corresponding shifted endomorphism.
-/

public section

namespace Module.End

open TauCeti.ModuleTower

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
variable {F : ℤ → Submodule R M} {T : Module.End R M} {μ : ℤ → R} {a : ℤ}

/-- Starting at a fixed lower bound, the completion admits an expansion in graded pieces.
Each coefficient is computed from any representative at the next precision, which uniquely
determines the expansion even on elements outside the image of the original module. -/
theorem exists_equiv_gradedCompletion (hF : Antitone F)
    (hT : ∀ i ≥ a, ∀ x ∈ F i, T x - μ i • x ∈ F (i + 1))
    (hu : ∀ i ≥ a, ∀ j ∈ Set.Ico a i, IsUnit (μ j - μ i)) :
    let G := fun n : ℕ ↦ (F (a + n)).comap (F a).subtype
    let hG : Antitone G := fun _ _ h ↦ Submodule.comap_mono (hF (by omega))
    ∃! E : (quotients G hG).lim ≃ₗ[R] ∀ n : ℕ, (F (a + n)).map (F (a + n + 1)).mkQ,
      ∀ (x : (quotients G hG).lim) (n : ℕ) (w y : F a),
        quotientsπ G hG (n + 1) w = (quotients G hG).limπ (n + 1) x →
        w.val - (T - μ (a + n) • 1) y.val ∈ F (a + n) →
        (E x n).val =
          (F (a + n + 1)).mkQ (w.val - (T - μ (a + n) • 1) y.val) := by
  intro G hG
  choose C hC using fun n : ℕ ↦ exists_gradedCoefficient_map (T := T) (μ := μ)
    (b := a + n) hF (by omega) (fun i hi ↦ hT i hi.1) (hu _ (by omega))
  have he (n : ℕ) (x : F a) (hx : x ∈ G n) :
      (C n x).val = (F (a + n + 1)).mkQ x.val := by
    simpa using hC n x 0 (by simpa using (show x.val ∈ F (a + n) from hx))
  have hk (n : ℕ) (x : F a) (hx : x ∈ G n) : C n x = 0 ↔ x ∈ G (n + 1) := by
    rw [← Subtype.val_inj, he n x hx, Submodule.coe_zero, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    simp [G, ← add_assoc]
  have hs (n : ℕ) (z : (F (a + n)).map (F (a + n + 1)).mkQ) :
      ∃ x ∈ G n, C n x = z := by
    obtain ⟨y, hy, hz⟩ := z.property
    let x : F a := ⟨y, hF (by omega) hy⟩
    exact ⟨x, hy, Subtype.ext ((he n x hy).trans hz)⟩
  have h0 : G 0 = ⊤ := by simp [G]
  refine ⟨limQuotientsCoefficientsEquiv hG C h0 hs hk, ?_, ?_⟩
  · intro x n w y hw hy
    rw [limQuotientsCoefficientsEquiv_apply,
      limQuotientsCoefficients_apply hG C hk (Nat.lt_succ_self n) hw]
    exact hC n w y hy
  intro E hE
  apply LinearEquiv.ext
  intro x
  funext n
  obtain ⟨w, hw⟩ := quotientsπ_surjective G hG (n + 1) ((quotients G hG).limπ _ x)
  obtain ⟨y, hy⟩ := exists_graded_residual (T := T) (μ := μ) (b := a + n)
    hF (by omega) (fun i hi ↦ hT i hi.1) (hu _ (by omega)) w
  rw [limQuotientsCoefficientsEquiv_apply,
    limQuotientsCoefficients_apply hG C hk (Nat.lt_succ_self n) hw]
  exact Subtype.ext ((hE x n w y hw hy).trans (hC n w y hy).symm)

/-- Representatives for each graded piece can be taken from any submodule spanning
the corresponding level modulo the next. The chosen submodules need not be nested
or invariant under the endomorphism. -/
theorem exists_equiv_gradedCompletion_of_sup_eq (hF : Antitone F)
    (hT : ∀ i ≥ a, ∀ x ∈ F i, T x - μ i • x ∈ F (i + 1))
    (hu : ∀ i ≥ a, ∀ j ∈ Set.Ico a i, IsUnit (μ j - μ i))
    (S : ℕ → Submodule R M) (hS : ∀ n : ℕ, F (a + n + 1) ⊔ S n = F (a + n)) :
    let G := fun n : ℕ ↦ (F (a + n)).comap (F a).subtype
    let hG : Antitone G := fun _ _ h ↦ Submodule.comap_mono (hF (by omega))
    ∃ E : (quotients G hG).lim ≃ₗ[R] ∀ n : ℕ, S n ⧸ (F (a + n + 1)).comap (S n).subtype,
      ∀ (x : (quotients G hG).lim) (n : ℕ) (w y : F a) (z : S n),
        quotientsπ G hG (n + 1) w = (quotients G hG).limπ (n + 1) x →
        w.val - (T - μ (a + n) • 1) y.val - z.val ∈ F (a + n + 1) →
        E x n = Submodule.Quotient.mk z := by
  intro G hG
  obtain ⟨E, hE, -⟩ := exists_equiv_gradedCompletion hF hT hu
  have he (n : ℕ) : (F (a + n)).map (F (a + n + 1)).mkQ =
      (S n).map (F (a + n + 1)).mkQ := by
    rw [← hS n, Submodule.map_sup]
    simp
  let e (n : ℕ) := (S n).quotientComapSubtypeEquivMapMkQ (F (a + n + 1))
  refine ⟨E.trans (LinearEquiv.piCongrRight fun n ↦
    (LinearEquiv.ofEq _ _ (he n)).trans (e n).symm), ?_⟩
  intro x n w y z hw hz
  have hz' : z.val ∈ F (a + n) := (le_sup_right.trans_eq (hS n)) z.property
  have hx := (F (a + n)).add_mem (hF (by omega : a + n ≤ a + n + 1) hz) hz'
  rw [sub_add_cancel] at hx
  simp only [LinearEquiv.trans_apply, LinearEquiv.piCongrRight_apply]
  apply (e n).injective
  rw [LinearEquiv.apply_symm_apply]
  apply Subtype.ext
  rw [LinearEquiv.coe_ofEq_apply, hE x n w y hw hx]
  simpa only [e, Submodule.coe_quotientComapSubtypeEquivMapMkQ_mk, Submodule.mkQ_apply,
    Submodule.Quotient.eq] using hz


section

variable (hF : Antitone F) (hT : ∀ i ≥ a, ∀ x ∈ F i, T x - μ i • x ∈ F (i + 1))
    (hu : ∀ i ≥ a, ∀ j ∈ Set.Ico a i, IsUnit (μ j - μ i))

include hF hT in
/-- Acting by scalars on the graded pieces implies preservation of the filtration. -/
theorem mem_of_scalar_on_graded (i : ℤ) (hi : a ≤ i) (x : M) (hx : x ∈ F i) :
    T x ∈ F i := by
  simpa only [sub_add_cancel] using (F i).add_mem
    (hF (by omega : i ≤ i + 1) (hT i hi x hx)) ((F i).smul_mem (μ i) hx)

include hF hT hu in
/-- The completed operator acts diagonally in the expansion, and its leading coefficient
agrees with ordinary reduction modulo the next filtration step. -/
theorem exists_equiv_gradedCompletion_map :
    let G := fun n : ℕ ↦ (F (a + n)).comap (F a).subtype
    let hG : Antitone G := fun _ _ h ↦ Submodule.comap_mono (hF (by omega))
    let S := T.restrict (p := F a) (fun x hx ↦ mem_of_scalar_on_graded hF hT a le_rfl x hx)
    let hS : ∀ n, ∃ m, G m ≤ (G n).comap S :=
      fun n ↦ ⟨n, fun x hx ↦ mem_of_scalar_on_graded hF hT _ (by omega : a ≤ a + n) x.val hx⟩
    ∃ E : (quotients G hG).lim ≃ₗ[R] ∀ n : ℕ, (F (a + n)).map (F (a + n + 1)).mkQ,
      (∀ x n, E (limQuotientsMap hG hG S hS x) n = μ (a + n) • E x n) ∧
      ∀ x y, E x 0 = E y 0 ↔ (quotients G hG).limπ 1 x = (quotients G hG).limπ 1 y := by
  intro G hG S hS
  obtain ⟨E, hE, -⟩ := exists_equiv_gradedCompletion hF hT hu
  refine ⟨E, ?_, ?_⟩
  · intro x n
    obtain ⟨w, hw⟩ := quotientsπ_surjective G hG (n + 1) ((quotients G hG).limπ _ x)
    obtain ⟨y, hy⟩ := exists_graded_residual (T := T) (μ := μ) (b := a + n)
      hF (by omega) (fun i hi ↦ hT i hi.1) (hu _ (by omega)) w
    have hm : G (n + 1) ≤ (G (n + 1)).comap S :=
      fun z hz ↦ mem_of_scalar_on_graded hF hT _ (by omega : a ≤ a + ↑(n + 1 : ℕ)) z.val hz
    let c := μ (a + n)
    have hd : (S w).val - (T - c • 1) (w + c • y).val =
        c • (w.val - (T - c • 1) y.val) := by
      change T w.val - (T - c • 1) (w.val + c • y.val) = _
      rw [map_add, map_smul, ← sub_sub, LinearMap.sub_apply, LinearMap.smul_apply,
        one_apply_eq_self, sub_sub_cancel, smul_sub]
    apply Subtype.ext
    rw [hE _ n (S w) (w + c • y) (limπ_limQuotientsMap hG hG S hS hm hw).symm
      (hd.symm ▸ (F (a + n)).smul_mem c hy), Submodule.coe_smul_of_tower,
      hE x n w y hw hy, hd, map_smul]
  · intro x y
    obtain ⟨w, hw⟩ := quotientsπ_surjective G hG 1 ((quotients G hG).limπ 1 x)
    obtain ⟨z, hz⟩ := quotientsπ_surjective G hG 1 ((quotients G hG).limπ 1 y)
    rw [← Subtype.val_inj, hE x 0 w 0 hw (by simp),
      hE y 0 z 0 hz (by simp), ← hw, ← hz, quotientsπ_eq_quotientsπ_iff]
    simp [G, Submodule.Quotient.eq]

include hF hT hu in
/-- Each leading class has a unique eigenvector lift in the completion. The eigenvector
equation is tested on every representative at every finite precision. -/
theorem existsUnique_eigenvector_completion (z : F a) :
    let G := fun n : ℕ ↦ (F (a + n)).comap (F a).subtype
    let hG : Antitone G := fun _ _ h ↦ Submodule.comap_mono (hF (by omega))
    ∃! x : (quotients G hG).lim, (quotients G hG).limπ 1 x = quotientsπ G hG 1 z ∧
      ∀ n (w : F a), quotientsπ G hG n w = (quotients G hG).limπ n x →
        T w.val - μ a • w.val ∈ F (a + n) := by
  intro G hG
  let S := T.restrict (p := F a) (fun x hx ↦ mem_of_scalar_on_graded hF hT a le_rfl x hx)
  have hm (n : ℕ) : G n ≤ (G n).comap S :=
    fun w hw ↦ mem_of_scalar_on_graded hF hT _ (by omega : a ≤ a + n) w.val hw
  have hS : ∀ n, ∃ m, G m ≤ (G n).comap S := fun n ↦ ⟨n, hm n⟩
  obtain ⟨E, hE, h0⟩ := exists_equiv_gradedCompletion_map hF hT hu
  let x := E.symm (Pi.single 0 (E (toLimQuotients G hG z) 0))
  have hx : limQuotientsMap hG hG S hS x = μ a • x := by
    apply E.injective
    funext n
    rw [hE, map_smul, Pi.smul_apply]
    by_cases hn : n = 0
    · simp [hn]
    simp [x, hn]
  have hw (n : ℕ) (w : F a) (h : quotientsπ G hG n w = (quotients G hG).limπ n x) :
      T w.val - μ a • w.val ∈ F (a + n) := by
    have e := limπ_limQuotientsMap hG hG S hS (hm n) h
    rw [hx, map_smul, ← h, ← map_smul, eq_comm, quotientsπ_eq_quotientsπ_iff] at e
    exact e
  have he : (quotients G hG).limπ 1 x = quotientsπ G hG 1 z := by
    exact ((h0 x (toLimQuotients G hG z)).mp (by simp [x])).trans
      (by rw [limπ_apply, coe_toLimQuotients_apply])
  refine ⟨x, ⟨he, hw⟩, ?_⟩
  rintro y ⟨hy, ht⟩
  apply E.injective
  funext n
  by_cases hn : n = 0
  · subst n
    exact (h0 y x).mpr (hy.trans he.symm)
  have hy' : limQuotientsMap hG hG S hS y = μ a • y := by
    apply Subtype.ext
    funext i
    obtain ⟨w, h⟩ := quotientsπ_surjective G hG i ((quotients G hG).limπ i y)
    rw [← limπ_apply, ← limπ_apply]
    rw [limπ_limQuotientsMap hG hG S hS (hm i) h, map_smul, ← h, ← map_smul,
      quotientsπ_eq_quotientsπ_iff]
    exact ht i w h
  have hunit := hu (a + n) (by omega) a ⟨le_rfl, by omega⟩
  have zero (w : (quotients G hG).lim) (h : limQuotientsMap hG hG S hS w = μ a • w) :
      E w n = 0 := by
    rw [← hunit.smul_eq_zero, sub_smul, sub_eq_zero, ← hE, h, map_smul, Pi.smul_apply]
  exact (zero y hy').trans (zero x hx).symm

/-- Formal constant reduction with identity constant term. For a matrix algebra filtered
by order in the local parameter, dilation acts by powers of `q` on the graded pieces.
If left multiplication by `A - 1` raises order, the normalized equation `σ H = A H`
has a unique solution to all orders. -/
theorem existsUnique_dilation_completion {B : Type*} [Ring B] [Algebra R B]
    {F : ℤ → Submodule R B} (hF : Antitone F) (h1 : (1 : B) ∈ F 0)
    (σ : B →ₗ[R] B) (A : B) (q : Rˣ)
    (hσ : ∀ i ≥ (0 : ℤ), ∀ x ∈ F i, σ x - (↑(q ^ i) : R) • x ∈ F (i + 1))
    (hA : ∀ i ≥ (0 : ℤ), ∀ x ∈ F i, (A - 1) * x ∈ F (i + 1))
    (hu : ∀ n : ℕ, 0 < n → IsUnit (1 - (q : R) ^ n)) :
    let G := fun n : ℕ ↦ (F (0 + n)).comap (F 0).subtype
    let hG : Antitone G := fun _ _ h ↦ Submodule.comap_mono (hF (by omega))
    ∃! x : (quotients G hG).lim, (quotients G hG).limπ 1 x = quotientsπ G hG 1 ⟨1, h1⟩ ∧
      ∀ n (w : F 0), quotientsπ G hG n w = (quotients G hG).limπ n x →
        σ w.val - A * w.val ∈ F (0 + n) := by
  let T := σ - LinearMap.mulLeft R (A - 1)
  have ht (i : ℤ) (hi : 0 ≤ i) (x : B) (hx : x ∈ F i) :
      T x - (↑(q ^ i) : R) • x ∈ F (i + 1) := by
    rw [show T x = σ x - (A - 1) * x from rfl, sub_right_comm]
    exact (F _).sub_mem (hσ i hi x hx) (hA i hi x hx)
  have hs (i : ℤ) (_ : 0 ≤ i) (j : ℤ) (hj : j ∈ Set.Ico 0 i) :
      IsUnit ((↑(q ^ j) : R) - ↑(q ^ i)) := by
    have hji := hj.2
    let n := (i - j).toNat
    have hi : q ^ i = q ^ j * q ^ n := by
      conv_lhs => rw [show i = j + (n : ℤ) by omega, zpow_add, zpow_natCast]
    rw [hi, Units.val_mul, Units.val_pow_eq_pow_val, ← mul_one_sub]
    exact (q ^ j).isUnit.mul (hu n (by omega))
  have he (x : B) : T x - x = σ x - A * x := by
    rw [show T x = σ x - (A - 1) * x from rfl, sub_mul, one_mul, ← sub_add_eq_sub_sub,
      sub_add_cancel]
  simpa only [zpow_zero, Units.val_one, one_smul, he] using
    existsUnique_eigenvector_completion (μ := fun i ↦ ↑(q ^ i)) hF ht hs ⟨1, h1⟩

end
end Module.End
