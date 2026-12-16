/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.PosDef.ShortVectors
public import TauCeti.NumberTheory.NumberField.CMField.Trace
public import TauCeti.NumberTheory.NumberField.Global.Orders.Discriminant
import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.ToQuadraticForm
import TauCeti.NumberTheory.NumberField.InfinitePlace.Trace

/-!
# Short independent vectors over CM orders

For a Hermitian lattice stable under a CM order, we find a basis of the ambient
space in the lattice and bound both its conjugate Gram entries and the index of its
order span. The latter can be greater than one, even in rank one.

The argument uses `TauCeti.IntegralLattice.IsPosDef.exists_basis_mem_norm_le` twice.
For the order, the positive trace pairing has determinant the absolute discriminant.
For the given lattice, `TauCeti.SignedHermitianSpace.traceForm` supplies the rational
pairing. Multiplying the two short bases gives a full family to which Hadamard's
index bound applies.

## Main results

These results live in `TauCeti.GlobalNumberFields.NumberFieldOrder`.

* `exists_basis_mem_trace_mul_star_le` bounds the trace lengths of a rational basis
  contained in the order.
* `exists_basis_mem_norm_embedding_le_and_relIndex_sq_le` gives separate bounds for
  the Gram entries and the squared index, starting from a bundled integral lattice.
* `exists_basis_mem_norm_embedding_le_and_relIndex_le` takes integrality of the
  scaled trace pairing on a full lattice and gives a common polynomial bound.

## References

* J. Pila and J. Tsimerman, *The André–Oort conjecture for the moduli space of
  Abelian surfaces*, [Lemma 3.7](https://arxiv.org/pdf/1106.4023v1#page=9) and its proof
  for the independent vectors.
-/

public section

open Module NumberField NumberField.IsCMField
open scoped nonZeroDivisors

namespace TauCeti.GlobalNumberFields.NumberFieldOrder

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

/-- Twisting the second argument of the trace pairing by complex conjugation preserves
the absolute Gram determinant, since the twisting map is an involution. -/
private theorem abs_det_traceForm_compRight_complexConj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℚ E) :
    |(((Algebra.traceForm ℚ E).compRight
      ((complexConj E).restrictScalars ℚ).toLinearMap).toMatrix b).det| =
      |Algebra.discr ℚ b| := by
  let f := ((complexConj E).restrictScalars ℚ).toLinearMap
  have hf : f * f = 1 := LinearMap.ext fun x ↦ complexConj_apply_apply E x
  have hd : |LinearMap.det f| = 1 := by
    rw [← abs_one (α := ℚ), ← sq_eq_sq_iff_abs_eq_abs, sq, ← map_mul, hf, map_one, one_pow]
  rw [LinearMap.BilinForm.toMatrix_compRight, Matrix.det_mul, abs_mul,
    LinearMap.det_toMatrix, hd, mul_one, Algebra.discr_def, Algebra.traceMatrix_of_basis]

/-- An order in a CM field contains a rational basis whose squared trace lengths are
bounded in terms of the degree and the absolute discriminant of the order. The order
need not be stable under complex conjugation. -/
theorem exists_basis_mem_trace_mul_star_le (O : NumberFieldOrder E) :
    ∃ b : Basis (Fin (finrank ℚ E)) ℚ E, ∀ i, b i ∈ O.toSubalgebra ∧
      Algebra.trace ℚ E (b i * star (b i)) ≤ (finrank ℚ E : ℚ) ^ finrank ℚ E * |(O.discr : ℚ)| := by
  classical
  let f := (complexConj E).restrictScalars ℚ
  let B := (Algebra.traceForm ℚ E).compRight f.toLinearMap
  have he (x y : E) : B x y = Algebra.trace ℚ E (x * star y) := by
    rw [LinearMap.BilinForm.compRight_apply, Algebra.traceForm_apply, star_eq_complexConj,
      AlgEquiv.toLinearMap_apply, AlgEquiv.restrictScalars_apply]
  have hs : B.IsSymm := by
    refine ⟨fun x y ↦ ?_⟩
    rw [he, he, ← Algebra.trace_eq_of_algEquiv f (x * star y)]
    rw [AlgEquiv.restrictScalars_apply, ← star_eq_complexConj, star_mul, star_star]
  let a := Free.chooseBasis ℤ O.toSubalgebra
  let b := a.localizationLocalization ℚ ℤ⁰ E
  have hb (i) : b i ∈ O.toSubalgebra := by
    rw [Basis.localizationLocalization_apply]
    exact (a i).property
  have hi (i j) : B (b i) (b j) ∈ (1 : Submodule ℤ ℚ) := by
    rw [he]
    obtain ⟨z, hz⟩ :=
      exists_intCast_trace_mul_star (O.isIntegral ⟨_, hb i⟩) (O.isIntegral ⟨_, hb j⟩)
    exact Submodule.mem_one.mpr ⟨z, hz.symm⟩
  let L := IntegralLattice.ofBasis b B hs hi
  let c := IntegralLattice.ofBasis.basis b B hs hi
  have hf : L.form = B := IntegralLattice.ofBasis_form ..
  have hp : L.IsPosDef := L.isPosDef_iff.mpr fun x hx ↦ by
    rw [hf, he]
    exact trace_mul_star_pos hx
  have hd : (L.determinant : ℚ) = |(O.discr : ℚ)| := by
    rw [← abs_of_pos (Int.cast_pos.mpr hp.determinant_pos : (0 : ℚ) < L.determinant),
      L.determinant_eq_gramDet c, L.gramDet_def, Int.cast_det, ← O.discr_eq_discr a,
      ← eq_intCast (algebraMap ℤ ℚ), ← Algebra.discr_localizationLocalization ℤ ℤ⁰ E,
      ← abs_det_traceForm_compRight_complexConj]
    refine congrArg abs (congrArg Matrix.det (Matrix.ext fun i j ↦ ?_))
    rw [Matrix.map_apply, L.intCast_gramMatrix_apply, hf, LinearMap.BilinForm.toMatrix_apply]
    exact congrArg₂ (fun x y ↦ B x y) (IntegralLattice.ofBasis.coe_basis b B hs hi i)
      (IntegralLattice.ofBasis.coe_basis b B hs hi j)
  have hle : L.carrier ≤ O.toSubalgebra.toSubmodule := by
    rw [IntegralLattice.ofBasis_carrier]
    exact Submodule.span_le.mpr (Set.range_subset_iff.mpr hb)
  obtain ⟨w, hw⟩ := hp.exists_basis_mem_norm_le ℚ
  refine ⟨w, fun i ↦ ⟨hle (hw i).1, ?_⟩⟩
  simpa only [IntegralLattice.norm_apply, hf, he, hd] using (hw i).2

end TauCeti.GlobalNumberFields.NumberFieldOrder

open scoped ComplexOrder

namespace NumberField.IsCMField

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

/-- If all conjugates of `x` have nonnegative real part, the trace of
`star a * a * x` is at most the product of the traces of `star a * a` and `x`. -/
theorem trace_star_mul_mul_le {x : E} (hx : ∀ σ : E →+* ℂ, 0 ≤ (σ x).re) (a : E) :
    Algebra.trace ℚ E (star a * a * x) ≤
      Algebra.trace ℚ E (a * star a) * Algebra.trace ℚ E x := by
  rw [← Rat.cast_le (K := ℝ), Rat.cast_mul, mul_comm a (star a)]
  simp only [← TauCeti.NumberField.sum_re_embeddings_eq_trace, Finset.sum_mul]
  refine Finset.sum_le_sum fun σ hσ ↦ ?_
  rw [map_mul, σ.map_star_mul_self, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (fun τ _ ↦ hx τ) hσ) (sq_nonneg _)

end NumberField.IsCMField

namespace LinearMap.IsSymm

variable {E V : Type*} [Field E] [NumberField E] [IsCMField E] [AddCommGroup V] [Module E V]
  {h : V →ₗ⋆[E] V →ₗ[E] E}

/-- **Cauchy–Schwarz at a complex embedding of a CM field.** Orthogonal projection
can be performed over the field itself, without extending the Hermitian space to
the complex numbers. -/
theorem norm_embedding_sq_le (hs : h.IsSymm) (σ : E →+* ℂ)
    (hp : ∀ x : V, x ≠ 0 → 0 < σ (h x x)) (x y : V) :
    ‖σ (h x y)‖ ^ 2 ≤ (σ (h x x)).re * (σ (h y y)).re := by
  by_cases hx : x = 0
  · simp [hx]
  have hx0 : h x x ≠ 0 := (map_ne_zero σ).mp (hp x hx).ne'
  let z := y - (h x y / h x x) • x
  have hxz : h x z = 0 := by
    rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hx0, sub_self]
  have hz : 0 ≤ σ (h z z) := by
    by_cases hz : z = 0
    · simp [hz]
    exact (hp z hz).le
  have hid : h x x * h z z = h x x * h y y - star (h x y) * h x y := by
    have hzz : h z z = h y z := by
      rw [map_sub h, LinearMap.sub_apply, map_smulₛₗ, LinearMap.smul_apply, hxz,
        smul_zero, sub_zero]
    have hyx : h y x = star (h x y) := (hs.eq x y).symm
    rw [hzz, map_sub, map_smul, smul_eq_mul, hyx]
    field_simp
  have hle := mul_nonneg (hp x hx).le hz
  rw [← map_mul, hid, map_sub, sub_nonneg, σ.map_star_mul_self, map_mul] at hle
  have hr := (Complex.le_def.mp hle).1
  rwa [Complex.ofReal_re, Complex.mul_re, ← (Complex.pos_iff.mp (hp x hx)).2,
    zero_mul, sub_zero] at hr

end LinearMap.IsSymm

namespace TauCeti.GlobalNumberFields.NumberFieldOrder

variable {E V : Type*} [Field E] [NumberField E] [IsCMField E] [AddCommGroup V]
  [Module E V]
  {h : V →ₗ⋆[E] V →ₗ[E] E}

private theorem embedding_nonneg (hp : ∀ (σ : E →+* ℂ) (x : V), x ≠ 0 → 0 < σ (h x x))
    (x : V) (σ : E →+* ℂ) : 0 ≤ σ (h x x) := by
  by_cases hx : x = 0
  · simp [hx]
  exact (hp σ x hx).le

variable [Module ℚ V] {L : IntegralLattice V} {N : ℕ}

private theorem isPosDef_of_trace (hp : ∀ (σ : E →+* ℂ) (x : V), x ≠ 0 → 0 < σ (h x x))
    (hN : 0 < N) (hq : ∀ x, L.norm x = N * Algebra.trace ℚ E (h x x)) :
    L.IsPosDef := by
  refine L.isPosDef_iff.mpr fun x hx ↦ ?_
  rw [← IntegralLattice.norm_apply, hq]
  refine mul_pos (by positivity) ?_
  rw [← Rat.cast_pos (K := ℝ), ← TauCeti.NumberField.sum_re_embeddings_eq_trace]
  exact Finset.sum_pos (fun σ _ ↦ (Complex.pos_iff.mp (hp σ x hx)).1) Finset.univ_nonempty

private theorem re_embedding_le_norm (hp : ∀ (σ : E →+* ℂ) (x : V), x ≠ 0 → 0 < σ (h x x))
    (hN : 0 < N) (hq : ∀ x, L.norm x = N * Algebra.trace ℚ E (h x x))
    (σ : E →+* ℂ) (x : V) : (σ (h x x)).re ≤ (L.norm x : ℝ) := by
  rw [hq, Rat.cast_mul, Rat.cast_natCast, ← TauCeti.NumberField.sum_re_embeddings_eq_trace]
  have hn (τ : E →+* ℂ) := (Complex.nonneg_iff.mp (embedding_nonneg hp x τ)).1
  refine (Finset.single_le_sum (f := fun τ : E →+* ℂ ↦ (τ (h x x)).re)
    (fun τ _ ↦ hn τ) (Finset.mem_univ σ)).trans ?_
  exact le_mul_of_one_le_left (Finset.sum_nonneg fun τ _ ↦ hn τ) (by exact_mod_cast hN)

private theorem norm_smul_le_trace_mul_norm
    (hp : ∀ (σ : E →+* ℂ) (x : V), x ≠ 0 → 0 < σ (h x x))
    (hq : ∀ x, L.norm x = N * Algebra.trace ℚ E (h x x)) (a : E) (x : V) :
    L.norm (a • x) ≤ Algebra.trace ℚ E (a * star a) * L.norm x := by
  rw [hq, hq, map_smulₛₗ h, LinearMap.smul_apply, map_smul (h x), smul_eq_mul,
    smul_eq_mul, starRingEnd_apply, ← mul_assoc, mul_left_comm (Algebra.trace ℚ E _)]
  exact mul_le_mul_of_nonneg_left (trace_star_mul_mul_le
    (fun σ ↦ (Complex.nonneg_iff.mp (embedding_nonneg hp x σ)).1) a) (by positivity)

variable [IsScalarTower ℚ E V]

omit [IsCMField E] in
/-- The index of the order span of an `E`-basis is controlled by the squared lengths
of the products with a rational basis in the order. Taking the integral span of these
products can only increase the index. -/
private theorem relIndex_span_sq_le_pow (O : NumberFieldOrder E) (hL : L.IsPosDef)
    {ι κ : Type*} (w : Basis ι ℚ E) (hw : ∀ i, w i ∈ O.toSubalgebra)
    (b : Basis κ E V) (hb : ∀ i j, w i • b j ∈ L.carrier) {C : ℚ}
    (hC : ∀ i j, L.norm (w i • b j) ≤ C) :
    let S := (Submodule.span O.toSubalgebra (Set.range b)).toAddSubgroup
    0 < S.relIndex L.carrier.toAddSubgroup ∧
      (S.relIndex L.carrier.toAddSubgroup : ℚ) ^ 2 ≤ C ^ finrank ℚ V := by
  let c := w.smulTower b
  have := L.finiteDimensional
  let := FiniteDimensional.fintypeBasisIndex c
  let M := Submodule.span ℤ (Set.range c)
  let S := Submodule.span O.toSubalgebra (Set.range b)
  have hle : M ≤ S.restrictScalars ℤ := by
    refine Submodule.span_le.mpr (Set.range_subset_iff.mpr fun ij ↦ ?_)
    rw [SetLike.mem_coe, Submodule.restrictScalars_mem, Basis.smulTower_apply]
    exact S.smul_mem (⟨w ij.1, hw ij.1⟩ : O.toSubalgebra)
      (Submodule.subset_span (Set.mem_range_self ij.2))
  have hsub : M.toAddSubgroup ≤ S.toAddSubgroup := hle
  have : M.IsFullLattice ℚ := c.isFullLattice_span_range
  have hm : M.toAddSubgroup.relIndex L.carrier.toAddSubgroup ≠ 0 :=
    Submodule.IsFullLattice.relIndex_ne_zero
  refine ⟨Nat.pos_of_ne_zero (fun hz ↦ hm (AddSubgroup.relIndex_eq_zero_of_le_left hsub hz)), ?_⟩
  have hc (ij) : c ij ∈ L.carrier := by rw [Basis.smulTower_apply]; exact hb _ _
  refine le_trans (pow_le_pow_left₀ (by positivity)
    (Nat.cast_le.mpr (AddSubgroup.relIndex_le_of_le_left hsub hm)) 2)
    ((hL.relIndex_span_sq_le_prod_norm c hc).trans ?_)
  rw [finrank_eq_card_basis c, ← Finset.card_univ, ← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun ij _ ↦ ?_) fun ij _ ↦ ?_
  · rw [IntegralLattice.norm_apply]
    exact hL.nonneg _
  rw [Basis.smulTower_apply]
  exact hC _ _

/-- **Short independent vectors over a CM order.** Let `L` carry the integral
scaled trace form of a Hermitian form positive definite at every embedding.
Write `m` for the rational dimension and `d` for the degree of the field.
There is an `E`-basis in `L` with every conjugate Gram entry bounded in absolute
value by `B = m ^ m * det L`. Its span over the order is a finite-index subgroup
of `L`, of squared index at most `(d ^ d * |disc O| * B) ^ m`.

Only the diagonal of the trace form is needed. In particular, the assertion applies
to any full lattice on which `N * Tr (h x y)` is integral. -/
theorem exists_basis_mem_norm_embedding_le_and_relIndex_sq_le (O : NumberFieldOrder E)
    (hs : h.IsSymm) (hp : ∀ (σ : E →+* ℂ) (x : V), x ≠ 0 → 0 < σ (h x x))
    (hN : 0 < N) (hq : ∀ x, L.norm x = N * Algebra.trace ℚ E (h x x))
    (hstable : ∀ a ∈ O.toSubalgebra, ∀ x ∈ L.carrier, a • x ∈ L.carrier) :
    ∃ b : Basis (Fin (finrank E V)) E V,
      (∀ i, b i ∈ L.carrier) ∧
      (∀ (σ : E →+* ℂ) i j, ‖σ (h (b i) (b j))‖ ≤
        (finrank ℚ V : ℝ) ^ finrank ℚ V * L.determinant) ∧
      let S := (Submodule.span O.toSubalgebra (Set.range b)).toAddSubgroup
      S ≤ L.carrier.toAddSubgroup ∧ 0 < S.relIndex L.carrier.toAddSubgroup ∧
        (S.relIndex L.carrier.toAddSubgroup : ℚ) ^ 2 ≤
          ((finrank ℚ E : ℚ) ^ finrank ℚ E * |(O.discr : ℚ)| *
            ((finrank ℚ V : ℚ) ^ finrank ℚ V * L.determinant)) ^ finrank ℚ V := by
  have hL := isPosDef_of_trace hp hN hq
  obtain ⟨b, hb⟩ := hL.exists_basis_mem_norm_le E
  refine ⟨b, fun i ↦ (hb i).1, ?_, ?_, ?_⟩
  · intro σ i j
    have hd := hL.determinant_pos
    have hle (k) : (σ (h (b k) (b k))).re ≤
        (finrank ℚ V : ℝ) ^ finrank ℚ V * L.determinant := by
      refine (re_embedding_le_norm hp hN hq σ (b k)).trans ?_
      exact_mod_cast (hb k).2
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [sq ((finrank ℚ V : ℝ) ^ _ * _)]
    exact (hs.norm_embedding_sq_le σ (hp σ) _ _).trans (mul_le_mul (hle i) (hle j)
      (Complex.nonneg_iff.mp (embedding_nonneg hp _ _)).1 (by positivity))
  · intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact (hb i).1
    | zero => exact L.carrier.zero_mem
    | add _ _ _ _ hx hy => exact L.carrier.add_mem hx hy
    | smul a x _ hx => exact hstable a a.property x hx
  · obtain ⟨w, hw⟩ := O.exists_basis_mem_trace_mul_star_le
    refine O.relIndex_span_sq_le_pow hL w (fun i ↦ (hw i).1) b
      (fun i j ↦ hstable _ (hw i).1 _ (hb j).1) fun i j ↦ ?_
    refine (norm_smul_le_trace_mul_norm hp hq _ _).trans
      (mul_le_mul (hw i).2 (hb j).2 ?_ (by positivity))
    rw [IntegralLattice.norm_apply]
    exact hL.nonneg _

/-- Package the scaled trace pairing on the given lattice, retaining the determinant
in the caller's integral basis. -/
private theorem exists_integralLattice_of_trace {M : Submodule ℤ V} [M.IsFullLattice ℚ]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (e : Basis ι ℤ M)
    (hs : h.IsSymm) (hp : ∀ (σ : E →+* ℂ) (x : V), x ≠ 0 → 0 < σ (h x x))
    (hi : ∀ x y : M, (N : ℚ) * Algebra.trace ℚ E (h x y) ∈ (1 : Submodule ℤ ℚ)) :
    ∃ L : IntegralLattice V, L.carrier = M ∧
      (∀ x, L.norm x = N * Algebra.trace ℚ E (h x x)) ∧
      (L.determinant : ℚ) =
        (Matrix.of fun i j ↦ (N : ℚ) * Algebra.trace ℚ E (h (e i) (e j))).det := by
  let f := (complexConj E).restrictScalars ℚ
  -- The underlying ring homomorphism of f is the CM star.
  let H : SignedHermitianSpace E V (f : E →+* E) 1 :=
    { form := h
      form_swap := fun x y ↦ by rw [one_smul]; exact (hs.eq x y).symm
      separatingLeft := fun x hx ↦ by
        by_contra hne
        obtain ⟨σ⟩ := (inferInstance : Nonempty (E →+* ℂ))
        exact (hp σ x hne).ne' ((congrArg σ (hx x)).trans (map_zero σ)) }
  let B := (N : ℚ) • H.traceForm (Algebra.trace ℚ E) f.commutes
  have he (x y : V) : B x y = (N : ℚ) * Algebra.trace ℚ E (h x y) := by
    rw [LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul]
    exact congrArg ((N : ℚ) * ·) (H.traceForm_apply (Algebra.trace ℚ E) f.commutes x y)
  have hB : B.IsSymm := by
    refine ⟨fun x y ↦ ?_⟩
    simp only [B, LinearMap.smul_apply, H.isSymm_traceForm_trace.eq x y]
  have hle : M ≤ B.dualSubmodule M := by
    intro x hx y hy
    rw [he]
    exact hi ⟨x, hx⟩ ⟨y, hy⟩
  let L : IntegralLattice V := ⟨M, B, inferInstance, hB, hle⟩
  refine ⟨L, rfl, fun x ↦ (L.norm_apply x).trans (he x x), ?_⟩
  rw [L.determinant_eq_gramDet e, L.gramDet_def, Int.cast_det]
  exact congrArg Matrix.det (Matrix.ext fun i j ↦
    (L.intCast_gramMatrix_apply e i j).trans (he _ _))

private theorem polynomial_bounds {d m : ℕ} (hd : 0 < d) (hm : 2 ∣ m)
    {D : ℝ} (hD : 1 ≤ D) :
    let B := ((d : ℝ) ^ d * (m : ℝ) ^ m) ^ (m / 2) * D ^ m
    (0 < m → (m : ℝ) ^ m * D ≤ B) ∧
      ((d : ℝ) ^ d * D * ((m : ℝ) ^ m * D)) ^ m = B ^ 2 := by
  constructor
  · intro hm'
    have := Nat.le_of_dvd hm' hm
    have hd' : 1 ≤ (d : ℝ) ^ d := one_le_pow₀ (by exact_mod_cast hd)
    have hm₁ : 1 ≤ (m : ℝ) ^ m := one_le_pow₀ (by exact_mod_cast hm')
    refine mul_le_mul ?_ (le_self_pow₀ hD hm'.ne') (by positivity) (by positivity)
    exact (le_mul_of_one_le_left (by positivity) hd').trans
      (le_self_pow₀ (one_le_mul_of_one_le_of_one_le hd' hm₁) (by omega))
  · rw [mul_pow _ _ 2, ← pow_mul, Nat.div_mul_cancel hm, pow_right_comm D, ← mul_pow]
    congr 1
    ring

/-- **Polynomial bound for short independent vectors and their index.** Let `M` be a
full lattice stable under an order `O` in a CM field of degree `d`. Suppose `N * Tr h`
is integral on `M`, where `h` is Hermitian and positive definite at every embedding.
For any common upper bound `D` on the absolute discriminant of `O` and the Gram
determinant of this scaled trace form, there is a basis over the field in `M` for
which both the absolute values of all conjugate Gram entries and the index of the
order span are at most `(d ^ d * m ^ m) ^ (m / 2) * D ^ m`, with `m` the rational
dimension. One may compute the determinant in any integral basis `e` of `M`. -/
theorem exists_basis_mem_norm_embedding_le_and_relIndex_le (O : NumberFieldOrder E)
    {M : Submodule ℤ V} [M.IsFullLattice ℚ] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : Basis ι ℤ M) (hstable : ∀ a ∈ O.toSubalgebra, ∀ x ∈ M, a • x ∈ M)
    (hs : h.IsSymm) (hp : ∀ (σ : E →+* ℂ) (x : V), x ≠ 0 → 0 < σ (h x x))
    (hN : 0 < N) (hi : ∀ x y : M, (N : ℚ) * Algebra.trace ℚ E (h x y) ∈ (1 : Submodule ℤ ℚ))
    {D : ℝ} (hdisc : |(O.discr : ℝ)| ≤ D)
    (hdet : ((Matrix.of fun i j ↦ (N : ℚ) * Algebra.trace ℚ E (h (e i) (e j))).det : ℝ) ≤ D) :
    let d := finrank ℚ E
    let m := finrank ℚ V
    let B := ((d : ℝ) ^ d * (m : ℝ) ^ m) ^ (m / 2) * D ^ m
    ∃ b : Basis (Fin (finrank E V)) E V,
      (∀ i, b i ∈ M) ∧ (∀ (σ : E →+* ℂ) i j, ‖σ (h (b i) (b j))‖ ≤ B) ∧
      let S := (Submodule.span O.toSubalgebra (Set.range b)).toAddSubgroup
      S ≤ M.toAddSubgroup ∧ 0 < S.relIndex M.toAddSubgroup ∧
        (S.relIndex M.toAddSubgroup : ℝ) ≤ B := by
  obtain ⟨L, hM, hq, hdetL⟩ := exists_integralLattice_of_trace e hs hp hi
  rw [← hdetL, Rat.cast_intCast] at hdet
  rw [← hM] at hstable ⊢
  obtain ⟨b, hb, hg, hsub, hpos, hidx⟩ :=
    O.exists_basis_mem_norm_embedding_le_and_relIndex_sq_le hs hp hN hq hstable
  have hd := finrank_pos (R := ℚ) (M := E)
  have hm : 2 ∣ finrank ℚ V := by
    rw [← finrank_mul_finrank ℚ E V, ← finrank_mul_finrank ℚ (maximalRealSubfield E) E,
      Algebra.IsQuadraticExtension.finrank_eq_two (maximalRealSubfield E) E]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hL := (isPosDef_of_trace hp hN hq).determinant_pos
  have h1 : (1 : ℝ) ≤ L.determinant := by exact_mod_cast hL
  have hD := h1.trans hdet
  obtain ⟨hgram, hsq⟩ := polynomial_bounds hd hm hD
  refine ⟨b, hb, fun σ i j ↦ (hg σ i j).trans ?_, hsub, hpos, ?_⟩
  · have hm' : 0 < finrank ℚ V := by
      rw [← finrank_mul_finrank ℚ E V]
      exact mul_pos hd i.pos
    exact (mul_le_mul_of_nonneg_left hdet (by positivity)).trans (hgram hm')
  · refine le_of_sq_le_sq ?_ (by positivity)
    rw [← hsq]
    have hidx' := (Rat.cast_le (K := ℝ)).mpr hidx
    push_cast at hidx'
    refine hidx'.trans ?_
    gcongr

end TauCeti.GlobalNumberFields.NumberFieldOrder
