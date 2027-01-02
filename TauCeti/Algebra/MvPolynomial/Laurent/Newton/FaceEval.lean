/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MvPolynomial.Laurent.Newton.Graded
public import TauCeti.Algebra.MvPolynomial.Laurent.Nondegenerate
import TauCeti.Algebra.Group.Submonoid.GroupCompletion
import TauCeti.Algebra.Module.Projective.Saturation
import TauCeti.Algebra.MvPolynomial.Laurent.Newton.FiniteType

/-!
# Points of the Newton graded ring

Let `φ` be a Laurent polynomial over `R` with Newton polytope `Δ` and Newton height
`h = gauge Δ`, and let `gr` be the associated graded ring of the Newton filtration of the cone
algebra (`TauCeti.LaurentRing.NewtonGraded`). It has a basis of monomials `x^m`, indexed by the
lattice points `m` of the cone over `Δ`, with `x^m x^{m'} = x^{m+m'}` if
`h(m + m') = h(m) + h(m')` and `x^m x^{m'} = 0` otherwise. This file describes the points of its
spectrum with values in a field.

Let `l` be a linear functional which is at most `1` on the exponents of `φ`. It cuts out the face
`σ = {x ∈ Δ | l x = 1}` of `Δ`, which does not contain the origin and may be empty, and `l ≤ h` on
the cone over `Δ`, with equality exactly on the cone over `σ`. For a point `z` of the torus, the
linear map with `x^m ↦ z^m` if `l(m) = h(m)` and `x^m ↦ 0` otherwise is multiplicative
(`Module.Dual.faceEval`). On the symbol in degree `a` of a Laurent polynomial `f` it is the value at
`z` of the part of `f` supported on the points `x` of `a Δ` with `l x = a`
(`Module.Dual.faceEval_newtonSymbol`). For `a = 1` this is the face polynomial `f_σ`
(`Module.Dual.faceEval_newtonSymbol_one`).

Every point of `gr` with values in a field arises in this way (`AlgHom.exists_eq_faceEval`).
Geometrically, `Spec gr` is the union over the faces of `Δ` not containing the origin of the affine
toric varieties of the cones over them.

## Proof of the classification

Let `χ` be a point, and let `S` be the set of lattice points `m` of the cone with `χ(x^m) ≠ 0`. It
is a submonoid on which `h` is additive. If `m ∈ S` and `m = ∑ b_t t` is a combination of exponents
of `φ` realizing the height of `m`, then every `t` with `b_t > 0` is in `S`: some multiple `x^{nm}`
is divisible by `x^t`. Let `E` be the set of exponents of `φ` of height `1` in `S`. Linear
programming duality, applied to the point `∑_{t ∈ E} t`, provides a functional `l ≤ 1` for which
the exponents with `l(t) = 1` are exactly those in `E`, and then `S` consists of the lattice points
with `l(m) = h(m)`. Finally `χ` restricts to a character of `S` with values in the units of the
field. As `S` consists of the lattice points of a cone, the subgroup it generates is saturated in
the lattice `ℤ^(K)`, and only finitely many variables occur in it, so it is a direct summand. Hence
the character extends to the lattice, that is, to a point `z` of the torus.

## References

* A. G. Kouchnirenko, *Polyèdres de Newton et nombres de Milnor*, Invent. Math. 32 (1976), §2,
  for the graded ring and its decomposition along the faces of the Newton polytope.
* A. Adolphson and S. Sperber, *On twisted de Rham cohomology*, Nagoya Math. J. 146 (1997), §2.
-/

public section

open AddMonoidAlgebra Finset
open scoped Pointwise

namespace TauCeti.LaurentRing

variable {R K : Type*} [CommRing R] {φ : LaurentRing R K}

namespace NewtonGraded

/-! ### Evaluation at a torus point along a face -/

section FaceEval

variable {A : Type*} [CommSemiring A] [Algebra R A] (l : Module.Dual ℝ (K → ℝ))
  (hl : ∀ t ∈ φ.coeff.support, l (latticePoint t) ≤ 1) (z : K → Aˣ)

/-- The linear map underlying `faceEval`. -/
private noncomputable def faceEvalLinear : NewtonGraded φ →ₗ[R] A :=
  (basis φ).constr R fun m ↦
    if l (latticePoint (m : K →₀ ℤ)) = gauge (newtonPolytope φ) (latticePoint (m : K →₀ ℤ)) then
      aeval z (single (m : K →₀ ℤ) 1 : LaurentRing R K) else 0

private theorem faceEvalLinear_basis (m : newtonConeMonoid φ) :
    faceEvalLinear l z (basis φ m) =
      if l (latticePoint (m : K →₀ ℤ)) = gauge (newtonPolytope φ) (latticePoint (m : K →₀ ℤ)) then
        aeval z (single (m : K →₀ ℤ) 1 : LaurentRing R K) else 0 := by
  rw [faceEvalLinear, Module.Basis.constr_basis]

include hl in
private theorem faceEvalLinear_mul (x y : NewtonGraded φ) :
    faceEvalLinear l z (x * y) = faceEvalLinear l z x * faceEvalLinear l z y := by
  refine (LinearMap.map_mul_iff (faceEvalLinear l z)).2
    ((basis φ).ext fun m ↦ (basis φ).ext fun m' ↦ ?_) x y
  have hm := apply_le_gauge_newtonPolytope hl (mem_newtonConeMonoid.1 m.property)
  have hm' := apply_le_gauge_newtonPolytope hl (mem_newtonConeMonoid.1 m'.property)
  have hadd := apply_le_gauge_newtonPolytope hl (mem_newtonConeMonoid.1 (m + m').property)
  have hsub := gauge_add_le_of_mem_hull (convex_newtonPolytope φ)
    (mem_newtonConeMonoid.1 m.property) (mem_newtonConeMonoid.1 m'.property)
  have hz : aeval z (single ((m : K →₀ ℤ) + m') 1 : LaurentRing R K) =
      aeval z (single (m : K →₀ ℤ) 1 : LaurentRing R K) *
        aeval z (single (m' : K →₀ ℤ) 1 : LaurentRing R K) := by
    rw [← map_mul, single_mul_single, one_mul]
  simp only [LinearMap.compr₂_apply, LinearMap.compl₂_apply, LinearMap.comp_apply,
    LinearMap.mul_apply', faceEvalLinear_basis, basis_mul, apply_ite (faceEvalLinear l z), map_zero]
  simp only [AddSubmonoid.coe_add, map_add] at hadd ⊢
  rw [← ite_and, ite_zero_mul_ite_zero, hz]
  exact if_congr ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun h ↦ ⟨by linarith, by linarith⟩⟩ rfl rfl

/-- **Evaluation of the Newton graded ring at a torus point along a face.** Let `l` be a linear
functional which is at most `1` on the exponents of `φ`, so that `l = 1` cuts out a face `σ` of
`Δ(φ)` not containing the origin, possibly empty, and let `z` be a point of the torus. The algebra
map sends the monomial `x^m` to `z^m` if `l(m) = h(m)`, that is, if `m` lies in the cone over `σ`,
and to `0` otherwise. -/
noncomputable def _root_.Module.Dual.faceEval : NewtonGraded φ →ₐ[R] A :=
  AlgHom.ofLinearMap (faceEvalLinear l z)
    (by rw [← basis_zero, faceEvalLinear_basis]; simp) (faceEvalLinear_mul l hl z)

@[simp]
theorem _root_.Module.Dual.faceEval_basis (m : newtonConeMonoid φ) :
    l.faceEval hl z (basis φ m) =
      if l (latticePoint (m : K →₀ ℤ)) = gauge (newtonPolytope φ) (latticePoint (m : K →₀ ℤ)) then
        aeval z (single (m : K →₀ ℤ) 1 : LaurentRing R K) else 0 := by
  rw [Module.Dual.faceEval, AlgHom.ofLinearMap_apply, faceEvalLinear_basis]

/-- The monomial `x^m` does not vanish under evaluation at a torus point along the face `l = 1`
exactly when `l(m) = h(m)`. -/
theorem _root_.Module.Dual.faceEval_basis_ne_zero_iff [Nontrivial A] {m : newtonConeMonoid φ} :
    l.faceEval hl z (basis φ m) ≠ 0 ↔
      l (latticePoint (m : K →₀ ℤ)) = gauge (newtonPolytope φ) (latticePoint (m : K →₀ ℤ)) := by
  rw [Module.Dual.faceEval_basis]
  split_ifs with h <;> simp [h]

/-- **Evaluation of symbols.** Let `l` cut out the face `σ = {x ∈ Δ(φ) | l x = 1}`. Evaluation at a
torus point `z` along `σ` takes the symbol in degree `a` of `f` to the value at `z` of the part of
`f` supported on `{x ∈ a • Δ(φ) | l x = a}`, which is `a • σ` when `a ≠ 0`. -/
@[simp]
theorem _root_.Module.Dual.faceEval_newtonSymbol {a : ℝ} (f : newtonFiltration φ a) :
    l.faceEval hl z (newtonSymbol φ a f) =
      aeval z (facePolynomial (f : LaurentRing R K) {x | x ∈ a • newtonPolytope φ ∧ l x = a}) := by
  classical
  obtain ⟨f, hf⟩ := f
  have hf' := mem_newtonFiltration_iff.1 hf
  have hsum : (⟨f, hf⟩ : newtonFiltration φ a) = ∑ m ∈ f.coeff.support.attach,
      ⟨single m (f.coeff m), single_mem_newtonFiltration _ (hf' m m.property).1
        (hf' m m.property).2⟩ := by
    refine Subtype.ext ?_
    rw [AddSubmonoidClass.coe_finsetSum]
    exact (sum_coeff_single f).symm.trans (sum_attach _ fun m ↦ single m (f.coeff m)).symm
  have hface (σ : Set (K → ℝ)) : facePolynomial f σ =
      ∑ m ∈ f.coeff.support.attach, facePolynomial (single (m : K →₀ ℤ) (f.coeff m)) σ := by
    rw [sum_attach _ fun m ↦ facePolynomial (single m (f.coeff m)) σ]
    conv_lhs => rw [← sum_coeff_single f]
    exact map_sum (AddMonoidHom.mk' (facePolynomial · σ) fun _ _ ↦ facePolynomial_add) _ _
  rw [hsum, map_sum, map_sum, ← hsum, hface, map_sum]
  refine sum_congr rfl fun ⟨m, hm⟩ _ ↦ ?_
  have hmC := mem_newtonConeMonoid.2 (hf' m hm).1
  have hle := apply_le_gauge_newtonPolytope hl (hf' m hm).1
  have hiff : (latticePoint m ∈ {x | x ∈ a • newtonPolytope φ ∧ l x = a}) ↔
      gauge (newtonPolytope φ) (latticePoint m) = a ∧
        l (latticePoint m) = gauge (newtonPolytope φ) (latticePoint m) :=
    ⟨fun h ↦ ⟨(hf' m hm).2.antisymm (h.2 ▸ hle), h.2.trans <|
      ((hf' m hm).2.antisymm (h.2 ▸ hle)).symm⟩,
      fun h ↦ ⟨(mem_newtonFiltration_iff_mem_smul.1 hf m hm).2, h.2.trans h.1⟩⟩
  rw [newtonSymbol_single hmC (hf' m hm).2, facePolynomial_single, if_congr hiff rfl rfl, ite_and]
  split_ifs with h₁ h₂
  · rw [map_smul, Module.Dual.faceEval_basis, ite_eq_left h₂, ← map_smul, smul_single,
      smul_eq_mul, mul_one]
  · rw [map_smul, Module.Dual.faceEval_basis, ite_eq_right h₂, smul_zero, map_zero]
  · rw [map_zero, map_zero]

/-- **Evaluation of symbols of degree one.** Evaluation at a torus point `z` along the face
`σ = {x ∈ Δ(φ) | l x = 1}` takes the symbol in degree one of `f` to the value `f_σ(z)` of the face
polynomial. -/
theorem _root_.Module.Dual.faceEval_newtonSymbol_one (f : newtonFiltration φ 1) :
    l.faceEval hl z (newtonSymbol φ 1 f) =
      aeval z (facePolynomial (f : LaurentRing R K) {x | x ∈ newtonPolytope φ ∧ l x = 1}) := by
  simpa only [one_smul] using l.faceEval_newtonSymbol hl z f

end FaceEval

/-! ### Classification of the points -/

section Classification

variable {Ω : Type*} [Field Ω] [Algebra R Ω] (χ : NewtonGraded φ →ₐ[R] Ω)

/-- If `x^m` and `x^{m'}` do not vanish at a point of `gr`, then the Newton height is additive on
`m` and `m'`, and hence `x^m x^{m'} = x^{m + m'}`. -/
private theorem gauge_add_of_ne_zero {m m' : newtonConeMonoid φ} (hm : χ (basis φ m) ≠ 0)
    (hm' : χ (basis φ m') ≠ 0) :
    gauge (newtonPolytope φ) (latticePoint ((m + m' : newtonConeMonoid φ) : K →₀ ℤ)) =
        gauge (newtonPolytope φ) (latticePoint (m : K →₀ ℤ)) +
          gauge (newtonPolytope φ) (latticePoint (m' : K →₀ ℤ)) ∧
      χ (basis φ (m + m')) = χ (basis φ m) * χ (basis φ m') := by
  have h := mul_ne_zero hm hm'
  rw [← map_mul, basis_mul] at h ⊢
  split_ifs at h ⊢ with h'
  · exact ⟨h', rfl⟩
  · simp at h

/-- The lattice points `m` such that `x^m` does not vanish at a given point of `gr`. -/
private def nonvanishing : AddSubmonoid (newtonConeMonoid φ) where
  carrier := {m | χ (basis φ m) ≠ 0}
  zero_mem' := by simp [basis_zero]
  add_mem' hm hm' := by
    rw [Set.mem_ofPred_eq, (gauge_add_of_ne_zero χ hm hm').2]
    exact mul_ne_zero hm hm'

private theorem mem_nonvanishing {m : newtonConeMonoid φ} :
    m ∈ nonvanishing χ ↔ χ (basis φ m) ≠ 0 := Iff.rfl

/-- The Newton height is additive on the lattice points whose monomials do not vanish. -/
private theorem gauge_sum_of_mem_nonvanishing {ι : Type*} (s : Finset ι)
    {m : ι → newtonConeMonoid φ} (hm : ∀ i ∈ s, m i ∈ nonvanishing χ) :
    gauge (newtonPolytope φ) (latticePoint ((∑ i ∈ s, m i : newtonConeMonoid φ) : K →₀ ℤ)) =
      ∑ i ∈ s, gauge (newtonPolytope φ) (latticePoint (m i : K →₀ ℤ)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi, (gauge_add_of_ne_zero χ
      ((mem_nonvanishing χ).1 (hm i (mem_insert_self i s)))
      ((mem_nonvanishing χ).1 (sum_mem fun j hj ↦ hm j (mem_insert_of_mem hj)))).1,
      ih fun j hj ↦ hm j (mem_insert_of_mem hj)]

/-- An exponent of `φ` occurring in a combination which realizes the height of a point `m` of
`S` is itself in `S`, and has height `1`. -/
private theorem mem_nonvanishing_of_pos {m t : newtonConeMonoid φ} (hm : m ∈ nonvanishing χ)
    {b : (K →₀ ℤ) → ℝ} (hb : ∀ i ∈ φ.coeff.support, 0 ≤ b i)
    (hbm : ∑ i ∈ φ.coeff.support, b i • latticePoint i = latticePoint (m : K →₀ ℤ))
    (hbg : ∑ i ∈ φ.coeff.support, b i = gauge (newtonPolytope φ) (latticePoint (m : K →₀ ℤ)))
    (ht : (t : K →₀ ℤ) ∈ φ.coeff.support) (hbt : 0 < b t) :
    t ∈ nonvanishing χ ∧ gauge (newtonPolytope φ) (latticePoint (t : K →₀ ℤ)) = 1 := by
  obtain ⟨n, hn⟩ := Archimedean.arch 1 hbt
  have hnm : n • m ∈ nonvanishing χ := nsmul_mem hm n
  obtain ⟨h1, m', -, -, h⟩ := exists_basis_eq_basis_mul_basis_of_one_le (m := n • m) (t := t)
    (b := fun i ↦ n • b i) (fun i hi ↦ nsmul_nonneg (hb i hi) n)
    (by simp only [smul_assoc, ← smul_sum, hbm, AddSubmonoidClass.coe_nsmul, map_nsmul])
    (by rw [← smul_sum, hbg, AddSubmonoidClass.coe_nsmul, gauge_newtonPolytope_nsmul]) ht hn
  rw [mem_nonvanishing, h, map_mul] at hnm
  exact ⟨left_ne_zero_of_mul hnm, h1⟩

/-- There is a functional `l ≤ 1` for which the exponents of `φ` with `l = 1` are the exponents of
height `1` in `S`. -/
private theorem exists_dual_eq_one_iff :
    ∃ l : Module.Dual ℝ (K → ℝ), (∀ t ∈ φ.coeff.support, l (latticePoint t) ≤ 1) ∧
      ∀ t : newtonConeMonoid φ, (t : K →₀ ℤ) ∈ φ.coeff.support →
        (l (latticePoint (t : K →₀ ℤ)) = 1 ↔
          t ∈ nonvanishing χ ∧ gauge (newtonPolytope φ) (latticePoint (t : K →₀ ℤ)) = 1) := by
  classical
  let E : Finset (newtonConeMonoid φ) := {t ∈ φ.coeff.support.subtype (· ∈ newtonConeMonoid φ) |
    t ∈ nonvanishing χ ∧ gauge (newtonPolytope φ) (latticePoint (t : K →₀ ℤ)) = 1}
  have hE {t : newtonConeMonoid φ} : t ∈ E ↔ (t : K →₀ ℤ) ∈ φ.coeff.support ∧
      t ∈ nonvanishing χ ∧ gauge (newtonPolytope φ) (latticePoint (t : K →₀ ℤ)) = 1 := by
    simp [E]
  have hS : ∑ t ∈ E, t ∈ nonvanishing χ := sum_mem fun t ht ↦ (hE.1 ht).2.1
  obtain ⟨l, b, hl, hlg, hb, hbm, hbg, hpos⟩ := exists_dual_apply_eq_gauge_newtonPolytope
    (mem_newtonConeMonoid.1 (∑ t ∈ E, t).property)
  refine ⟨l, hl, fun t ht ↦
    ⟨fun h ↦ mem_nonvanishing_of_pos χ hS hb hbm hbg ht (hpos t ht h), fun h ↦ ?_⟩⟩
  -- `l` has the value `∑_{t ∈ E} 1` at `∑_{t ∈ E} t`, and `l ≤ 1` on `E`
  rw [gauge_sum_of_mem_nonvanishing χ E fun t ht ↦ (hE.1 ht).2.1,
    sum_congr rfl fun t ht ↦ (hE.1 ht).2.2, AddSubmonoid.coe_finsetSum, map_sum, map_sum] at hlg
  exact (sum_eq_sum_iff_of_le fun (t : newtonConeMonoid φ) ht ↦ hl t (hE.1 ht).1).1 hlg t
    (hE.2 ⟨ht, h⟩)

/-- If `m = ∑ b_t t` realizes the height of `m`, then `l(m) = h(m)` means that `l(t) = 1` whenever
`b_t > 0`. -/
private theorem apply_eq_gauge_iff {l : Module.Dual ℝ (K → ℝ)}
    (hl : ∀ t ∈ φ.coeff.support, l (latticePoint t) ≤ 1) {m : newtonConeMonoid φ}
    {b : (K →₀ ℤ) → ℝ} (hb : ∀ i ∈ φ.coeff.support, 0 ≤ b i)
    (hbm : ∑ i ∈ φ.coeff.support, b i • latticePoint i = latticePoint (m : K →₀ ℤ))
    (hbg : ∑ i ∈ φ.coeff.support, b i = gauge (newtonPolytope φ) (latticePoint (m : K →₀ ℤ))) :
    l (latticePoint (m : K →₀ ℤ)) = gauge (newtonPolytope φ) (latticePoint (m : K →₀ ℤ)) ↔
      ∀ t ∈ φ.coeff.support, b t * l (latticePoint t) = b t := by
  rw [← hbg, ← hbm, map_sum]
  simp only [map_smul, smul_eq_mul]
  exact sum_eq_sum_iff_of_le fun t ht ↦ mul_le_of_le_one_right (hb t ht) (hl t ht)

/-- If every exponent of `φ` with `l = 1` is in `S` and has height `1`, then every lattice point `m`
of the cone with `l(m) = h(m)` is in `S`: its monomial divides a power of the product of the
monomials of these exponents. -/
private theorem mem_nonvanishing_of_apply_eq_gauge {l : Module.Dual ℝ (K → ℝ)}
    (hl : ∀ t ∈ φ.coeff.support, l (latticePoint t) ≤ 1)
    (h : ∀ t : newtonConeMonoid φ, (t : K →₀ ℤ) ∈ φ.coeff.support →
      l (latticePoint (t : K →₀ ℤ)) = 1 →
        t ∈ nonvanishing χ ∧ gauge (newtonPolytope φ) (latticePoint (t : K →₀ ℤ)) = 1)
    {m : newtonConeMonoid φ} (hm : l (latticePoint (m : K →₀ ℤ)) =
      gauge (newtonPolytope φ) (latticePoint (m : K →₀ ℤ))) : m ∈ nonvanishing χ := by
  classical
  obtain ⟨-, b, -, -, hb, hbm, hbg, -⟩ := exists_dual_apply_eq_gauge_newtonPolytope
    (mem_newtonConeMonoid.1 m.property)
  let E : Finset (newtonConeMonoid φ) := {t ∈ φ.coeff.support.subtype (· ∈ newtonConeMonoid φ) |
    l (latticePoint (t : K →₀ ℤ)) = 1}
  have hE {t : newtonConeMonoid φ} (ht : t ∈ E) :
      t ∈ nonvanishing χ ∧ gauge (newtonPolytope φ) (latticePoint (t : K →₀ ℤ)) = 1 := by
    simp only [E, mem_filter, mem_subtype] at ht
    exact h t ht.1 ht.2
  have hS : ∑ t ∈ E, t ∈ nonvanishing χ := sum_mem fun t ht ↦ (hE ht).1
  obtain ⟨n, hn⟩ := exists_nat_ge (∑ t ∈ φ.coeff.support, b t)
  let c : (K →₀ ℤ) → ℝ := fun t ↦ if l (latticePoint t) = 1 then n else 0
  have hbc : ∀ t ∈ φ.coeff.support, b t ≤ c t := fun t ht ↦ by
    dsimp only [c]
    split_ifs with h1
    · exact (single_le_sum hb ht).trans hn
    · by_contra! h0
      exact h1 ((mul_eq_left₀ h0.ne').1 ((apply_eq_gauge_iff hl hb hbm hbg).1 hm t ht))
  have hcm : ∑ t ∈ φ.coeff.support, c t • latticePoint t =
      latticePoint ((n • ∑ t ∈ E, t : newtonConeMonoid φ) : K →₀ ℤ) := by
    rw [← sum_subtype_of_mem (fun t ↦ c t • latticePoint t)
      fun t ht ↦ mem_newtonConeMonoid_of_mem_support ht]
    simp only [c, ite_smul, zero_smul]
    rw [← sum_filter, AddSubmonoidClass.coe_nsmul, map_nsmul, AddSubmonoid.coe_finsetSum, map_sum,
      smul_sum]
    simp only [Nat.cast_smul_eq_nsmul, E]
  have hcg : ∑ t ∈ φ.coeff.support, c t = gauge (newtonPolytope φ)
      (latticePoint ((n • ∑ t ∈ E, t : newtonConeMonoid φ) : K →₀ ℤ)) := by
    rw [AddSubmonoidClass.coe_nsmul, gauge_newtonPolytope_nsmul,
      gauge_sum_of_mem_nonvanishing χ E fun t ht ↦ (hE ht).1,
      sum_congr rfl fun t ht ↦ (hE ht).2,
      ← sum_subtype_of_mem c fun t ht ↦ mem_newtonConeMonoid_of_mem_support ht]
    simp only [c]
    rw [← sum_filter, smul_sum]
    simp only [nsmul_eq_mul, mul_one, E]
  obtain ⟨-, m', -, -, hmul⟩ := exists_basis_eq_basis_mul_basis hb hbc hcm hcg hbm
  have hnS := nsmul_mem hS n
  rw [mem_nonvanishing, hmul, map_mul] at hnS
  exact left_ne_zero_of_mul hnS

/-- For the functional `l` of `exists_dual_eq_one_iff`, the monomials not vanishing at `χ` are those
with `l(m) = h(m)`. -/
private theorem mem_nonvanishing_iff_apply_eq_gauge {l : Module.Dual ℝ (K → ℝ)}
    (hl : ∀ t ∈ φ.coeff.support, l (latticePoint t) ≤ 1)
    (h : ∀ t : newtonConeMonoid φ, (t : K →₀ ℤ) ∈ φ.coeff.support →
      (l (latticePoint (t : K →₀ ℤ)) = 1 ↔
        t ∈ nonvanishing χ ∧ gauge (newtonPolytope φ) (latticePoint (t : K →₀ ℤ)) = 1))
    (m : newtonConeMonoid φ) : m ∈ nonvanishing χ ↔
      l (latticePoint (m : K →₀ ℤ)) = gauge (newtonPolytope φ) (latticePoint (m : K →₀ ℤ)) := by
  refine ⟨fun hm ↦ ?_, mem_nonvanishing_of_apply_eq_gauge χ hl fun t ht ↦ (h t ht).1⟩
  obtain ⟨-, b, -, -, hb, hbm, hbg, -⟩ := exists_dual_apply_eq_gauge_newtonPolytope
    (mem_newtonConeMonoid.1 m.property)
  refine (apply_eq_gauge_iff hl hb hbm hbg).2 fun t ht ↦ ?_
  obtain h0 | h0 := (hb t ht).eq_or_lt
  · rw [← h0, zero_mul]
  · rw [(h ⟨t, mem_newtonConeMonoid_of_mem_support ht⟩ ht).2
      (mem_nonvanishing_of_pos χ hm hb hbm hbg ht h0), mul_one]

/-- The inclusion of `S` in the exponent lattice. -/
private noncomputable def nonvanishingHom : nonvanishing χ →+ (K →₀ ℤ) :=
  (newtonConeMonoid φ).subtype.comp (nonvanishing χ).subtype

private theorem nonvanishingHom_apply (m : nonvanishing χ) :
    nonvanishingHom χ m = ((m : newtonConeMonoid φ) : K →₀ ℤ) := (rfl)

/-- The span of `S` is finitely generated: only the variables occurring in `φ` occur in `S`. -/
private theorem fg_span_range_nonvanishingHom :
    (Submodule.span ℤ (Set.range (nonvanishingHom χ))).FG := by
  classical
  let J : Finset K := φ.coeff.support.biUnion Finsupp.support
  have hJ : (Finsupp.supported ℤ ℤ (J : Set K)).FG := by
    rw [Finsupp.supported_eq_span_single]
    exact Submodule.fg_span (J.finite_toSet.image _)
  refine hJ.of_le (Submodule.span_le.2 ?_)
  rintro _ ⟨m, rfl⟩ i hi
  by_contra hiJ
  refine Finsupp.mem_support_iff.1 hi ?_
  have h0 := apply_eq_zero_of_mem_hull_newtonPolytope (φ := φ) (i := i)
    (fun t ht ↦ Finsupp.notMem_support_iff.1 fun h ↦ hiJ (mem_biUnion.2 ⟨t, ht, h⟩))
    (mem_newtonConeMonoid.1 m.val.property)
  rw [latticePoint_apply] at h0
  rw [nonvanishingHom_apply]
  exact_mod_cast h0

/-- The span of `S` is saturated in the exponent lattice, since `S` consists of the lattice points
of a cone. -/
private theorem isTorsionFree_quotient_span_range_nonvanishingHom :
    Module.IsTorsionFree ℤ ((K →₀ ℤ) ⧸ Submodule.span ℤ (Set.range (nonvanishingHom χ))) := by
  set f := nonvanishingHom χ
  have hf (m : nonvanishing χ) : f m = ((m : newtonConeMonoid φ) : K →₀ ℤ) :=
    nonvanishingHom_apply χ m
  -- the elements of the span are the differences of two elements of `S`
  have hdiff (x : K →₀ ℤ) (hx : x ∈ Submodule.span ℤ (Set.range f)) :
      ∃ a b, x = f a - f b := by
    rw [← Submodule.mem_toAddSubgroup, Submodule.span_int_eq_addSubgroupClosure,
      ← AddMonoidHom.coe_mrange, AddSubmonoid.mem_groupClosure_iff] at hx
    obtain ⟨⟨_, a, rfl⟩, ⟨_, b, rfl⟩, rfl⟩ := hx
    exact ⟨a, b, rfl⟩
  refine Submodule.isClosed_saturation_nonZeroDivisors_iff.1
    (Submodule.isClosed_saturation_iff.2 fun r hr x hx ↦ ?_)
  obtain ⟨n, hn⟩ : ∃ n, r.natAbs = n + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Int.natAbs_ne_zero.2 (nonZeroDivisors.ne_zero hr))
  have hnx : (n + 1) • x ∈ Submodule.span ℤ (Set.range f) := by
    rw [← hn, ← natCast_zsmul]
    obtain h | h := Int.natAbs_eq r
    · rwa [← h]
    · rw [← neg_eq_iff_eq_neg.2 h, neg_smul]
      exact neg_mem hx
  obtain ⟨a, b, hab⟩ := hdiff _ hnx
  -- `(n + 1) (x + b) = a + n b` is in `S`, hence so is `x + b`
  have hy : f (a + n • b) = (n + 1) • (x + f b) := by
    rw [map_add, map_nsmul, smul_add, hab, succ_nsmul]
    abel
  have hyR : latticePoint (f (a + n • b)) = ((n + 1 : ℕ) : ℝ) • latticePoint (x + f b) := by
    rw [hy, map_nsmul, Nat.cast_smul_eq_nsmul]
  have hpos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have hyC : x + f b ∈ newtonConeMonoid φ := by
    rw [mem_newtonConeMonoid, ← (ConvexCone.hull ℝ (newtonPolytope φ)).smul_mem_iff hpos, ← hyR, hf]
    exact mem_newtonConeMonoid.1 (a + n • b : nonvanishing χ).val.property
  have hyS : (⟨x + f b, hyC⟩ : newtonConeMonoid φ) ∈ nonvanishing χ := by
    have hny : (n + 1) • (⟨x + f b, hyC⟩ : newtonConeMonoid φ) = (a + n • b : nonvanishing χ) :=
      Subtype.ext (by rw [AddSubmonoidClass.coe_nsmul, ← hf, hy])
    have h := (mem_nonvanishing χ).1 (a + n • b : nonvanishing χ).property
    rw [← hny, basis_nsmul, map_pow, pow_ne_zero_iff n.succ_ne_zero] at h
    exact (mem_nonvanishing χ).2 h
  rw [← add_sub_cancel_right x (f b)]
  exact sub_mem (Submodule.subset_span ⟨⟨_, hyS⟩, hf _⟩) (Submodule.subset_span ⟨b, rfl⟩)

/-- **Classification of the points of the Newton graded ring.** Every point of `gr` with values in a
field is the evaluation at a point `z` of the torus along the face of `Δ(φ)` cut out by `l = 1`, for
some linear functional `l` which is at most `1` on the exponents of `φ`. -/
theorem _root_.AlgHom.exists_eq_faceEval :
    ∃ (l : Module.Dual ℝ (K → ℝ)) (hl : ∀ t ∈ φ.coeff.support, l (latticePoint t) ≤ 1)
      (z : K → Ωˣ), χ = l.faceEval hl z := by
  obtain ⟨l, hl, h⟩ := exists_dual_eq_one_iff χ
  have hS := mem_nonvanishing_iff_apply_eq_gauge χ hl h
  have hf : Function.Injective (nonvanishingHom χ) :=
    fun a b h ↦ Subtype.ext (Subtype.ext (by simpa only [nonvanishingHom_apply] using h))
  let u : nonvanishing χ →+ Additive Ωˣ :=
    { toFun m := .ofMul (Units.mk0 (χ (basis φ m)) ((mem_nonvanishing χ).1 m.property))
      map_zero' := congrArg Additive.ofMul (Units.ext (by simp [basis_zero]))
      map_add' m m' := congrArg Additive.ofMul
        (Units.ext (gauge_add_of_ne_zero χ ((mem_nonvanishing χ).1 m.property)
          ((mem_nonvanishing χ).1 m'.property)).2) }
  have := isTorsionFree_quotient_span_range_nonvanishingHom χ
  obtain ⟨ψ, hψ⟩ := AddMonoidHom.exists_comp_eq_of_injective_of_isTorsionFree hf
    (fg_span_range_nonvanishingHom χ) u
  refine ⟨l, hl, freeAbelianCharEquiv (AddMonoidHom.toMultiplicativeLeft ψ),
    AlgHom.toLinearMap_injective <| (basis φ).ext fun m ↦ ?_⟩
  rw [AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, Module.Dual.faceEval_basis]
  split_ifs with hm
  · have hmem := (hS m).2 hm
    have hu := DFunLike.congr_fun hψ ⟨m, hmem⟩
    have hum : u ⟨m, hmem⟩ = .ofMul (Units.mk0 (χ (basis φ m)) ((mem_nonvanishing χ).1 hmem)) := by
      simp only [u, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [AddMonoidHom.comp_apply, nonvanishingHom_apply, hum] at hu
    rw [aeval_single, one_smul, ← freeAbelianCharEquiv_symm_apply_ofAdd,
      MulEquiv.symm_apply_apply, AddMonoidHom.toMultiplicativeLeft_apply_apply, toAdd_ofAdd, hu,
      toMul_ofMul, Units.val_mk0]
  · exact not_not.1 fun h ↦ hm ((hS m).1 h)

end Classification

end NewtonGraded

end TauCeti.LaurentRing
