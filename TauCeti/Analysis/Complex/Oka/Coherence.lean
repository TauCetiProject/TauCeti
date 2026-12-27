/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Oka.Relations
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import TauCeti.Analysis.Analytic.Uniqueness
import TauCeti.Analysis.Complex.Weierstrass
import TauCeti.Analysis.Polynomial.Order
import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Weierstrass

/-!
# Oka's coherence theorem

Let `E` be a finite-dimensional complex normed space and `f₁, …, f_k` functions analytic at
`x ∈ E`. **Oka's coherence theorem** says that there are finitely many relations
`∑ i, r_(j,i) f_i = 0`, analytic near `x`, whose germs generate the module of germs of relations
`∑ i, a_i f_i = 0` at every point near `x` (`TauCeti.oka_coherence`). Equivalently, the sheaf of
relations of finitely many holomorphic functions is of finite type, which makes the structure sheaf
of a complex manifold a coherent sheaf of rings. More generally the same holds for tuples with
values in a finite-dimensional space, that is for the kernel of a matrix of holomorphic functions
(`TauCeti.relationsFGAt_of_analyticAt`).

## Proof

The proof is by induction on the dimension, following Oka's original argument as presented by
Demailly. In dimension zero the relations form the kernel of a linear map. For the inductive step
write the space as `E × ℂ`, where the statement holds on `E`, also for systems of equations by
`TauCeti.relationsFGAt_of_forall_fin`. After a linear change of coordinates every `f_i` whose germ
at `x` is not zero has a vertical slice of finite order, so by Weierstrass preparation `f_i` is a
unit times a monic polynomial `P_i` in the last variable with coefficients analytic on `E`. Let
`P_(i₀)` be one of them, of degree `p`, and let `D` bound the degrees of all `P_i`.

At every point `y` near `x` a relation germ of the `P_i` is a combination of relations which are
polynomials of degree at most `N = 2p + D` in the last variable. Indeed, at `y` the polynomial
`P_(i₀)` is the Weierstrass polynomial of `y` times a unit, which is itself a polynomial `T` in the
last variable. Dividing the entries `a_i`, `i ≠ i₀`, of a relation by `P_(i₀)` subtracts multiples
of the trivial relations `P_(i₀) e_i - P_i e_(i₀)` and leaves a relation `b` whose entries
`b_i`, `i ≠ i₀`, are polynomials; then `T b` is a polynomial relation, by uniqueness of Weierstrass
division at `y`. Finally, polynomial relations of degree at most `N` are the solutions of a linear
system over the analytic functions on `E` in their coefficients, which has finitely generated
solutions by the induction hypothesis.

## Main results

* `TauCeti.relationsFGAt_of_analyticAt`: the relation germs of a finite tuple of analytic functions
  on a finite-dimensional space, with values in a finite-dimensional space, are finitely generated
  near every point.
* `TauCeti.oka_coherence`: **Oka's coherence theorem** for finitely many scalar holomorphic
  functions, with a neighbourhood on which the generating relations are holomorphic.

## References

* K. Oka, *Sur les fonctions analytiques de plusieurs variables. VII. Sur quelques notions
  arithmétiques*, Bull. Soc. Math. France 78 (1950), 1–27.
* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter II, (3.19)–(3.21).
* L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, Theorem 6.4.1.
-/

public section

open Filter Polynomial Topology

namespace TauCeti

section Polynomials

/-! ### Polynomials with analytic coefficients -/

section Eval

variable {E : Type*}

/-- Evaluation at `z` of a polynomial whose coefficients are functions on `E`: the coefficients
are evaluated at `z.1` and the variable at `z.2`. -/
private noncomputable def evalAt (z : E × ℂ) : (E → ℂ)[X] →+* ℂ :=
  (evalRingHom z.2).comp (mapRingHom (Pi.evalRingHom (fun _ : E ↦ ℂ) z.1))

private theorem evalAt_apply (z : E × ℂ) (P : (E → ℂ)[X]) :
    evalAt z P = (P.map (Pi.evalRingHom (fun _ : E ↦ ℂ) z.1)).eval z.2 :=
  rfl

@[simp] private theorem evalAt_C (z : E × ℂ) (g : E → ℂ) : evalAt z (C g) = g z.1 := by
  simp [evalAt_apply]

@[simp] private theorem evalAt_X (z : E × ℂ) : evalAt z (X : (E → ℂ)[X]) = z.2 := by
  simp [evalAt_apply]

private theorem evalAt_taylor (z : E × ℂ) (P : (E → ℂ)[X]) (w : ℂ) :
    evalAt z (taylor (fun _ ↦ w) P) = evalAt (z.1, z.2 + w) P := by
  simp [evalAt_apply, taylor_eval]

end Eval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The functions analytic at `y`, as a subring of all functions. -/
private def analyticAtSubring (y : E) : Subring (E → ℂ) where
  carrier := {g | AnalyticAt ℂ g y}
  mul_mem' ha hb := AnalyticAt.mul ha hb
  one_mem' := analyticAt_const
  add_mem' ha hb := AnalyticAt.add ha hb
  zero_mem' := analyticAt_const
  neg_mem' ha := AnalyticAt.neg ha

private theorem mem_analyticAtSubring {y : E} {g : E → ℂ} :
    g ∈ analyticAtSubring y ↔ AnalyticAt ℂ g y :=
  Iff.rfl

/-- The polynomials whose coefficients are analytic at `y`. -/
private noncomputable def anCoeffs (y : E) : Subring (E → ℂ)[X] :=
  liftsRing (analyticAtSubring y).subtype

private theorem mem_anCoeffs {y : E} {P : (E → ℂ)[X]} :
    P ∈ anCoeffs y ↔ ∀ n, AnalyticAt ℂ (P.coeff n) y := by
  rw [anCoeffs, ← lifts_iff_liftsRing, lifts_iff_coeff_lifts]
  refine forall_congr' fun n ↦ ⟨fun ⟨g, hg⟩ ↦ hg ▸ g.property, fun h ↦ ⟨⟨_, h⟩, rfl⟩⟩

private theorem C_mem_anCoeffs {y : E} {g : E → ℂ} (hg : AnalyticAt ℂ g y) :
    C g ∈ anCoeffs y :=
  mem_anCoeffs.2 fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · simpa using hg
    · rw [coeff_C_of_ne_zero hn]
      exact analyticAt_const

private theorem X_mem_anCoeffs (y : E) : (X : (E → ℂ)[X]) ∈ anCoeffs y :=
  mem_anCoeffs.2 fun n ↦ by
    rw [coeff_X]
    split_ifs <;> exact analyticAt_const

private theorem divByMonic_mem_anCoeffs {y : E} {P Q : (E → ℂ)[X]} (hP : P ∈ anCoeffs y)
    (hQ : Q ∈ anCoeffs y) (hQm : Q.Monic) :
    P /ₘ Q ∈ anCoeffs y ∧ P %ₘ Q ∈ anCoeffs y := by
  rw [anCoeffs, ← lifts_iff_liftsRing] at hP hQ ⊢
  obtain ⟨Q', hQ', -, hQ'm⟩ := lifts_and_natDegree_eq_and_monic hQ hQm
  obtain ⟨P', rfl⟩ := (mem_lifts P).1 hP
  rw [← hQ', ← map_divByMonic _ hQ'm, ← map_modByMonic _ hQ'm]
  exact ⟨(mem_lifts _).2 ⟨_, rfl⟩, (mem_lifts _).2 ⟨_, rfl⟩⟩

private theorem taylor_mem_anCoeffs {y : E} {P : (E → ℂ)[X]} (hP : P ∈ anCoeffs y) (w : ℂ) :
    taylor (fun _ ↦ w) P ∈ anCoeffs y := by
  rw [anCoeffs, ← lifts_iff_liftsRing] at hP ⊢
  obtain ⟨P', rfl⟩ := (mem_lifts _).1 hP
  have : taylor (fun _ ↦ w) (P'.map (analyticAtSubring y).subtype) =
      (taylor ⟨fun _ ↦ w, analyticAt_const⟩ P').map (analyticAtSubring y).subtype := by
    rw [map_taylor]; rfl
  rw [this]
  exact (mem_lifts _).2 ⟨_, rfl⟩

private theorem monicOfCoeff_mem_anCoeffs {y : E} {d : ℕ} {c : Fin d → E → ℂ}
    (hc : ∀ i, AnalyticAt ℂ (c i) y) : Polynomial.monicOfCoeff c ∈ anCoeffs y := by
  rw [anCoeffs, ← lifts_iff_liftsRing]
  refine (mem_lifts _).2 ⟨Polynomial.monicOfCoeff fun i ↦
    (⟨c i, mem_analyticAtSubring.2 (hc i)⟩ : analyticAtSubring y), ?_⟩
  rw [Polynomial.map_monicOfCoeff]
  rfl

/-- A polynomial with analytic coefficients evaluates to an analytic function. -/
private theorem analyticAt_evalAt {y : E × ℂ} {P : (E → ℂ)[X]} (hP : P ∈ anCoeffs y.1) :
    AnalyticAt ℂ (fun z ↦ evalAt z P) y := by
  have h (z : E × ℂ) :
      evalAt z P = ∑ n ∈ Finset.range (P.natDegree + 1), P.coeff n z.1 * z.2 ^ n := by
    rw [evalAt_apply, eval_eq_sum_range' (lt_of_le_of_lt (natDegree_map_le) (Nat.lt_succ_self _))]
    simp
  simp_rw [h]
  exact Finset.analyticAt_fun_sum _ fun n _ ↦
    ((mem_anCoeffs.1 hP n).comp analyticAt_fst).mul (analyticAt_snd.pow n)

/-- Having coefficients analytic at a point is an open condition. -/
private theorem eventually_mem_anCoeffs {x : E} {P : (E → ℂ)[X]} (hP : P ∈ anCoeffs x) :
    ∀ᶠ y in 𝓝 x, P ∈ anCoeffs y := by
  have h : ∀ᶠ y in 𝓝 x, ∀ n ∈ Finset.range (P.natDegree + 1), AnalyticAt ℂ (P.coeff n) y :=
    (eventually_all_finset _).2 fun n _ ↦ (mem_anCoeffs.1 hP n).eventually_analyticAt
  filter_upwards [h] with y hy
  refine mem_anCoeffs.2 fun n ↦ ?_
  by_cases hn : n ≤ P.natDegree
  · exact hy n (Finset.mem_range.2 (Nat.lt_succ_of_le hn))
  · rw [coeff_eq_zero_of_natDegree_lt (not_le.1 hn)]
    exact analyticAt_const

/-- A polynomial with analytic coefficients of degree less than `d`, expanded around `w₀`. -/
private theorem exists_evalAt_eq_sum {d : ℕ} {y : E} {R : (E → ℂ)[X]} (hR : R ∈ anCoeffs y)
    (hRd : R.degree < d) (w₀ : ℂ) :
    ∃ r : Fin d → E → ℂ, (∀ i, AnalyticAt ℂ (r i) y) ∧
      ∀ z : E × ℂ, evalAt z R = ∑ i, r i z.1 * (z.2 - w₀) ^ (i : ℕ) := by
  set R₁ := taylor (fun _ ↦ w₀) R
  have hR₁ : R₁ ∈ anCoeffs y := taylor_mem_anCoeffs hR w₀
  refine ⟨fun i ↦ R₁.coeff i, fun i ↦ mem_anCoeffs.1 hR₁ i, fun z ↦ ?_⟩
  have h₁ : evalAt z R = evalAt (z.1, z.2 - w₀) R₁ := by
    rw [evalAt_taylor, sub_add_cancel]
  have hdeg : (R₁.map (Pi.evalRingHom (fun _ : E ↦ ℂ) z.1)).degree < d :=
    (degree_map_le).trans_lt (by rwa [degree_taylor])
  rw [h₁, evalAt_apply, eval_eq_sum, ← sum_fin (fun e a ↦ a * (z.2 - w₀) ^ e) (by simp) hdeg]
  simp

/-! ### Division by a monic polynomial near a point -/

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
/-- The polynomial `P_c(X - w₀)`, where `P_c = X ^ d + ∑ i, c i X ^ i`, evaluates as expected. -/
private theorem evalAt_taylor_monicOfCoeff {d : ℕ} (c : Fin d → E → ℂ) (w₀ : ℂ) (z : E × ℂ) :
    evalAt z (taylor (fun _ ↦ -w₀) (Polynomial.monicOfCoeff c)) =
      (Polynomial.monicOfCoeff fun i ↦ c i z.1).eval (z.2 - w₀) := by
  rw [evalAt_taylor, evalAt_apply, Polynomial.map_monicOfCoeff, ← sub_eq_add_neg]
  rfl

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
private theorem monic_taylor_monicOfCoeff {d : ℕ} (c : Fin d → E → ℂ) (w₀ : ℂ) :
    (taylor (fun _ ↦ -w₀) (Polynomial.monicOfCoeff c)).Monic := by
  rw [Monic, leadingCoeff_taylor]
  exact Polynomial.monic_monicOfCoeff c

omit [NormedSpace ℂ E] in
private theorem degree_taylor_monicOfCoeff {d : ℕ} (c : Fin d → E → ℂ) (w₀ : ℂ) :
    (taylor (fun _ ↦ -w₀) (Polynomial.monicOfCoeff c)).degree = d := by
  rw [degree_taylor, degree_eq_natDegree (Polynomial.monic_monicOfCoeff c).ne_zero,
    Polynomial.natDegree_monicOfCoeff]

variable [FiniteDimensional ℂ E]

/-- **Weierstrass preparation of a monic polynomial at any point.** Near any point `y`, a monic
polynomial `Q` in the last variable with coefficients analytic at `y.1` is a Weierstrass polynomial
at `y`, of degree at most that of `Q`, times a unit. -/
private theorem exists_weierstrassPreparation_of_monic {Q : (E → ℂ)[X]} (hQm : Q.Monic)
    {y : E × ℂ} (hQ : Q ∈ anCoeffs y.1) :
    ∃ (d : ℕ) (c : Fin d → E → ℂ) (u : E × ℂ → ℂ), (∀ i, AnalyticAt ℂ (c i) y.1) ∧
      (∀ i, c i y.1 = 0) ∧ AnalyticAt ℂ u y ∧ u y ≠ 0 ∧ d ≤ Q.natDegree ∧
      (fun z ↦ evalAt z Q) =ᶠ[𝓝 y] fun z ↦
        evalAt z (taylor (fun _ ↦ -y.2) (Polynomial.monicOfCoeff c)) * u z := by
  obtain ⟨y', w⟩ := y
  set q := Q.map (Pi.evalRingHom (fun _ : E ↦ ℂ) y')
  have hqm : q.Monic := hQm.map _
  have hd : analyticOrderAt (fun t ↦ evalAt (y', t) Q) w = (q.rootMultiplicity w : ℕ∞) :=
    Polynomial.analyticOrderAt_eval hqm.ne_zero w
  obtain ⟨c, u, hc, hc0, hu, hu0, hprep⟩ :=
    (analyticAt_evalAt (y := (y', w)) hQ).exists_weierstrassPreparation hd
  refine ⟨_, c, u, hc, hc0, hu, hu0, ?_, ?_⟩
  · classical
    calc q.rootMultiplicity w = q.roots.count w := (count_roots q).symm
      _ ≤ Multiset.card q.roots := Multiset.count_le_card _ _
      _ ≤ q.natDegree := card_roots' q
      _ = Q.natDegree := hQm.natDegree_map _
  · filter_upwards [hprep] with z hz
    rw [hz, evalAt_taylor_monicOfCoeff]

omit [FiniteDimensional ℂ E] in
/-- **Uniqueness of Weierstrass division**, for remainders given as polynomials of small degree in
the last variable. -/
private theorem eventuallyEq_of_evalAt_div {d : ℕ} {c : Fin d → E → ℂ} {y : E × ℂ}
    (hc : ∀ i, AnalyticAt ℂ (c i) y.1) (hc0 : ∀ i, c i y.1 = 0) {q q' : E × ℂ → ℂ}
    (hq : AnalyticAt ℂ q y) (hq' : AnalyticAt ℂ q' y) {R R' : (E → ℂ)[X]}
    (hR : R ∈ anCoeffs y.1) (hR' : R' ∈ anCoeffs y.1) (hRd : R.degree < d)
    (hR'd : R'.degree < d)
    (h : (fun z ↦ evalAt z (taylor (fun _ ↦ -y.2) (Polynomial.monicOfCoeff c)) * q z +
        evalAt z R) =ᶠ[𝓝 y]
      fun z ↦ evalAt z (taylor (fun _ ↦ -y.2) (Polynomial.monicOfCoeff c)) * q' z +
        evalAt z R') :
    q =ᶠ[𝓝 y] q' := by
  obtain ⟨y', w⟩ := y
  obtain ⟨r, hr, hRr⟩ := exists_evalAt_eq_sum hR hRd w
  obtain ⟨r', hr', hRr'⟩ := exists_evalAt_eq_sum hR' hR'd w
  refine (eventuallyEq_of_weierstrassDivision hc hc0 hq hr hq' hr' ?_).1
  filter_upwards [h] with z hz
  simpa only [evalAt_taylor_monicOfCoeff, hRr, hRr'] using hz

/-- **Division by a monic polynomial at any point.** Near any point `y`, every function analytic at
`y` is a multiple of a monic polynomial `Q` with coefficients analytic at `y.1`, plus a polynomial
in the last variable of degree at most that of `Q`. -/
private theorem exists_eq_evalAt_mul_add {Q : (E → ℂ)[X]} (hQm : Q.Monic) {y : E × ℂ}
    (hQ : Q ∈ anCoeffs y.1) {g : E × ℂ → ℂ} (hg : AnalyticAt ℂ g y) :
    ∃ (q : E × ℂ → ℂ) (R : (E → ℂ)[X]), AnalyticAt ℂ q y ∧ R ∈ anCoeffs y.1 ∧
      R.natDegree ≤ Q.natDegree ∧ g =ᶠ[𝓝 y] fun z ↦ evalAt z Q * q z + evalAt z R := by
  obtain ⟨d, c, u, hc, hc0, hu, hu0, hdQ, hprep⟩ := exists_weierstrassPreparation_of_monic hQm hQ
  obtain ⟨y', w⟩ := y
  obtain ⟨q₀, r, hq₀, hr, hdiv⟩ := hg.exists_weierstrassDivision_monicOfCoeff hc hc0
  refine ⟨fun z ↦ q₀ z / u z, taylor (fun _ ↦ -w) (∑ i : Fin d, C (r i) * X ^ (i : ℕ)),
    hq₀.div hu hu0, taylor_mem_anCoeffs (sum_mem fun i _ ↦
      mul_mem (C_mem_anCoeffs (hr i)) (pow_mem (X_mem_anCoeffs _) _)) _, ?_, ?_⟩
  · rw [natDegree_taylor, natDegree_le_iff_degree_le]
    exact (degree_sum_fin_lt _).le.trans (by exact_mod_cast hdQ)
  · filter_upwards [hprep, hdiv, hu.continuousAt.eventually_ne hu0] with z hz hgz huz
    rw [hgz, hz, evalAt_taylor_monicOfCoeff, mul_assoc, mul_div_cancel₀ _ huz]
    simp [map_sum, sub_eq_add_neg]

/-- **The cofactor of the Weierstrass polynomial.** Near any point `y`, a monic polynomial `Q` with
coefficients analytic at `y.1` is the Weierstrass polynomial of `y` times a polynomial `T` which
does not vanish at `y`; consequently, if a polynomial `H` is a multiple `b Q` of `Q` near `y`, then
`T b` is a polynomial of degree at most that of `H` near `y`. -/
private theorem exists_cofactor_of_monic {Q : (E → ℂ)[X]} (hQm : Q.Monic) {y : E × ℂ}
    (hQ : Q ∈ anCoeffs y.1) :
    ∃ T : (E → ℂ)[X], T ∈ anCoeffs y.1 ∧ T.natDegree ≤ Q.natDegree ∧ evalAt y T ≠ 0 ∧
      ∀ (H : (E → ℂ)[X]) (b : E × ℂ → ℂ), H ∈ anCoeffs y.1 → AnalyticAt ℂ b y →
        (fun z ↦ evalAt z H) =ᶠ[𝓝 y] (fun z ↦ b z * evalAt z Q) →
        ∃ S : (E → ℂ)[X], S ∈ anCoeffs y.1 ∧ S.natDegree ≤ H.natDegree ∧
          (fun z ↦ evalAt z T * b z) =ᶠ[𝓝 y] fun z ↦ evalAt z S := by
  obtain ⟨d, c, u, hc, hc0, hu, hu0, -, hprep⟩ := exists_weierstrassPreparation_of_monic hQm hQ
  set W := taylor (fun _ ↦ -y.2) (Polynomial.monicOfCoeff c)
  have hWm : W.Monic := monic_taylor_monicOfCoeff c y.2
  have hW : W ∈ anCoeffs y.1 := taylor_mem_anCoeffs (monicOfCoeff_mem_anCoeffs hc) _
  -- the quotient by `W` of a polynomial which is a multiple of `W` near `y` is that multiple
  have key (H : (E → ℂ)[X]) (b : E × ℂ → ℂ) (hH : H ∈ anCoeffs y.1) (hb : AnalyticAt ℂ b y)
      (hHb : (fun z ↦ evalAt z H) =ᶠ[𝓝 y] fun z ↦ evalAt z W * b z) :
      b =ᶠ[𝓝 y] fun z ↦ evalAt z (H /ₘ W) := by
    obtain ⟨hdiv, hmod⟩ := divByMonic_mem_anCoeffs hH hW hWm
    refine eventuallyEq_of_evalAt_div (R := 0) (R' := H %ₘ W) hc hc0 hb
      (analyticAt_evalAt hdiv) (zero_mem _) hmod (by rw [degree_zero]; exact WithBot.bot_lt_coe d)
      (degree_taylor_monicOfCoeff c y.2 ▸ degree_modByMonic_lt _ hWm) ?_
    filter_upwards [hHb] with z hz
    rw [map_zero, add_zero, ← hz]
    conv_lhs => rw [← modByMonic_add_div H W]
    rw [map_add, map_mul, add_comm]
  have hT := key Q u hQ hu hprep
  obtain ⟨hTmem, -⟩ := divByMonic_mem_anCoeffs hQ hW hWm
  refine ⟨Q /ₘ W, hTmem, natDegree_divByMonic Q hWm ▸ Nat.sub_le _ _, ?_,
    fun H b hH hb hHb ↦ ?_⟩
  · rw [← hT.eq_of_nhds]
    exact hu0
  · obtain ⟨hS, -⟩ := divByMonic_mem_anCoeffs hH hW hWm
    refine ⟨H /ₘ W, hS, natDegree_divByMonic H hWm ▸ Nat.sub_le _ _, ?_⟩
    have hub := key H (fun z ↦ u z * b z) hH (hu.mul hb) (by
      filter_upwards [hHb, hprep] with z hz hz'
      rw [hz, hz']
      ring)
    filter_upwards [hT, hub] with z hz hz'
    rw [← hz', ← hz]

/-! ### Relations of polynomials -/

section Relations

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [DecidableEq ι] in
private theorem natDegree_le_sum (P : ι → (E → ℂ)[X]) (k : ι) :
    (P k).natDegree ≤ ∑ k, (P k).natDegree :=
  Finset.single_le_sum (f := fun k ↦ (P k).natDegree) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)

/-- The trivial relation `P_(i₀) e_i - P_i e_(i₀)` between the polynomials `P_k`. -/
private noncomputable def koszul (P : ι → (E → ℂ)[X]) (i₀ i k : ι) : (E → ℂ)[X] :=
  (if k = i then P i₀ else 0) - (if k = i₀ then P i else 0)

omit [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] in
private theorem sum_koszul (P : ι → (E → ℂ)[X]) (i₀ i : ι) (z : E × ℂ) :
    ∑ k, evalAt z (koszul P i₀ i k) * evalAt z (P k) = 0 := by
  simp only [koszul, map_sub, sub_mul, Finset.sum_sub_distrib, apply_ite (evalAt z), map_zero,
    ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

omit [FiniteDimensional ℂ E] [Fintype ι] in
private theorem koszul_mem {P : ι → (E → ℂ)[X]} {y : E} (hP : ∀ i, P i ∈ anCoeffs y)
    (i₀ i k : ι) : koszul P i₀ i k ∈ anCoeffs y :=
  sub_mem (by split_ifs; exacts [hP _, zero_mem _]) (by split_ifs; exacts [hP _, zero_mem _])

omit [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] in
private theorem natDegree_koszul_le (P : ι → (E → ℂ)[X]) (i₀ i k : ι) :
    (koszul P i₀ i k).natDegree ≤ (P i₀).natDegree + ∑ k, (P k).natDegree := by
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · split_ifs
    · exact Nat.le_add_right _ _
    · simp
  · split_ifs
    · exact (natDegree_le_sum P i).trans (Nat.le_add_left _ _)
    · simp

omit [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [DecidableEq ι] in
private theorem sum_ite_eq_sub (g : ι → ℂ) (i₀ : ι) [DecidableEq ι] :
    ∑ k, (if k = i₀ then 0 else g k) = ∑ k, g k - g i₀ := by
  have : g i₀ = ∑ k, if k = i₀ then g k else 0 := by simp
  rw [eq_sub_iff_add_eq, this, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp

/-- **Reduction of a relation by a monic entry.** A relation germ `a` at `y` of polynomials `P_k`
with `P_(i₀)` monic differs by a combination of trivial relations from a relation germ `b` whose
entries `b_k`, `k ≠ i₀`, are polynomials of degree at most that of `P_(i₀)`. -/
private theorem exists_relation_sub_koszul {P : ι → (E → ℂ)[X]} {i₀ : ι}
    (hmonic : (P i₀).Monic) {y : E × ℂ} (hP : ∀ i, P i ∈ anCoeffs y.1)
    {a : ι → E × ℂ → ℂ} (ha : ∀ i, AnalyticAt ℂ (a i) y)
    (hrel : (fun z ↦ ∑ i, a i z * evalAt z (P i)) =ᶠ[𝓝 y] 0) :
    ∃ (q : ι → E × ℂ → ℂ) (R : ι → (E → ℂ)[X]), (∀ i, AnalyticAt ℂ (q i) y) ∧
      (∀ i, R i ∈ anCoeffs y.1) ∧ (∀ i, (R i).natDegree ≤ (P i₀).natDegree) ∧
      (fun z ↦ ∑ k, (a k z - ∑ i, q i z * evalAt z (koszul P i₀ i k)) * evalAt z (P k))
        =ᶠ[𝓝 y] 0 ∧
      ∀ k, k ≠ i₀ → (fun z ↦ a k z - ∑ i, q i z * evalAt z (koszul P i₀ i k))
        =ᶠ[𝓝 y] fun z ↦ evalAt z (R k) := by
  choose q R hq hR hRd hdiv using fun i ↦ exists_eq_evalAt_mul_add hmonic (hP i₀) (ha i)
  refine ⟨q, R, hq, hR, hRd, ?_, fun k hk ↦ ?_⟩
  · filter_upwards [hrel] with z hz
    simp only [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, sum_koszul, mul_zero, Finset.sum_const_zero, sub_zero]
    simpa using hz
  · filter_upwards [hdiv k] with z hz
    simp only [koszul, hk, ite_false, map_zero, sub_zero, apply_ite (evalAt z), mul_ite,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, hz]
    ring

omit [DecidableEq ι] in
/-- **Clearing the denominator of a reduced relation.** Let `b` be a relation germ at `y` of
polynomials `P_k` with `P_(i₀)` monic, whose entries `b_k`, `k ≠ i₀`, are polynomials of degree at
most that of `P_(i₀)`. Then there is a polynomial `T` not vanishing at `y` such that `T b` is a
polynomial relation whose entries have degree at most `2 deg P_(i₀) + ∑ k, deg P_k`. -/
private theorem exists_polynomial_relation_mul {P : ι → (E → ℂ)[X]} {i₀ : ι}
    (hmonic : (P i₀).Monic) {y : E × ℂ} (hP : ∀ i, P i ∈ anCoeffs y.1)
    {b : ι → E × ℂ → ℂ} (hb : AnalyticAt ℂ (b i₀) y) {R : ι → (E → ℂ)[X]}
    (hR : ∀ i, R i ∈ anCoeffs y.1) (hRd : ∀ i, (R i).natDegree ≤ (P i₀).natDegree)
    (hbrel : (fun z ↦ ∑ k, b k z * evalAt z (P k)) =ᶠ[𝓝 y] 0)
    (hbR : ∀ k, k ≠ i₀ → b k =ᶠ[𝓝 y] fun z ↦ evalAt z (R k)) :
    ∃ (T : (E → ℂ)[X]) (σ : ι → (E → ℂ)[X]), T ∈ anCoeffs y.1 ∧ evalAt y T ≠ 0 ∧
      (∀ k, σ k ∈ anCoeffs y.1) ∧
      (∀ k, (σ k).natDegree ≤ 2 * (P i₀).natDegree + ∑ k, (P k).natDegree) ∧
      (fun z ↦ ∑ k, evalAt z (σ k) * evalAt z (P k)) =ᶠ[𝓝 y] 0 ∧
      ∀ k, (fun z ↦ evalAt z (σ k)) =ᶠ[𝓝 y] fun z ↦ evalAt z T * b k z := by
  classical
  obtain ⟨T, hT, hTd, hTy, hTS⟩ := exists_cofactor_of_monic hmonic (hP i₀)
  have hbR' : ∀ᶠ z in 𝓝 y, ∀ k, k ≠ i₀ → b k z = evalAt z (R k) :=
    eventually_all.2 fun k ↦ if hk : k = i₀ then .of_forall fun _ h ↦ absurd hk h
      else (hbR k hk).mono fun _ hz _ ↦ hz
  -- `b i₀ P_(i₀)` is the polynomial `H = -∑ k ≠ i₀, R k P k`
  set H : (E → ℂ)[X] := -∑ k, if k = i₀ then 0 else R k * P k
  have hHmem : H ∈ anCoeffs y.1 :=
    neg_mem (sum_mem fun k _ ↦ by split_ifs <;> simp [mul_mem, hR, hP])
  have hH : (fun z ↦ evalAt z H) =ᶠ[𝓝 y] fun z ↦ b i₀ z * evalAt z (P i₀) := by
    filter_upwards [hbrel, hbR'] with z hz hz'
    have h1 : ∑ k, (if k = i₀ then 0 else evalAt z (R k) * evalAt z (P k)) =
        ∑ k, (if k = i₀ then 0 else b k z * evalAt z (P k)) :=
      Finset.sum_congr rfl fun k _ ↦ by
        split_ifs with hk
        · rfl
        · rw [hz' k hk]
    have hz2 : ∑ k, b k z * evalAt z (P k) = 0 := hz
    simp only [H, map_neg, map_sum, apply_ite (evalAt z), map_zero, map_mul]
    rw [h1, sum_ite_eq_sub (fun k ↦ b k z * evalAt z (P k)), hz2]
    ring
  obtain ⟨S, hS, hSd, hTbS⟩ := hTS H (b i₀) hHmem hb hH
  have hHd : H.natDegree ≤ (P i₀).natDegree + ∑ k, (P k).natDegree := by
    rw [natDegree_neg]
    refine natDegree_sum_le_of_forall_le _ _ fun k _ ↦ ?_
    split_ifs
    · simp
    · exact (natDegree_mul_le).trans (add_le_add (hRd k) (natDegree_le_sum P k))
  set σ : ι → (E → ℂ)[X] := fun k ↦ if k = i₀ then S else T * R k
  have hσb (k : ι) : (fun z ↦ evalAt z (σ k)) =ᶠ[𝓝 y] fun z ↦ evalAt z T * b k z := by
    filter_upwards [hTbS, hbR'] with z hz hz'
    by_cases hk : k = i₀
    · subst hk
      simp only [σ, ↓reduceIte, hz]
    · simp only [σ, hk, ↓reduceIte, map_mul, hz' k hk]
  refine ⟨T, σ, hT, hTy, fun k ↦ ?_, fun k ↦ ?_, ?_, hσb⟩
  · by_cases hk : k = i₀ <;> simp [σ, hk, hS, mul_mem, hT, hR]
  · by_cases hk : k = i₀
    · simp only [σ, hk, ↓reduceIte]
      exact hSd.trans (hHd.trans (by omega))
    · simp only [σ, hk, ↓reduceIte]
      exact (natDegree_mul_le).trans (by have := hRd k; omega)
  · filter_upwards [hbrel, eventually_all.2 hσb] with z hz hz'
    simp only [Pi.zero_apply] at hz ⊢
    simp only [hz', mul_assoc, ← Finset.mul_sum, hz, mul_zero]

omit [DecidableEq ι] in
/-- **Relations of polynomials are generated by polynomial relations of bounded degree.** Let
`P_k` be polynomials in the last variable with coefficients analytic at `y.1`, with `P_(i₀)` monic.
Every relation germ of the `P_k` at `y` is a combination of finitely many polynomial relations whose
entries have degree at most `2 deg P_(i₀) + ∑ k, deg P_k`. -/
private theorem exists_polynomial_relations {P : ι → (E → ℂ)[X]} {i₀ : ι}
    (hmonic : (P i₀).Monic) {y : E × ℂ} (hP : ∀ i, P i ∈ anCoeffs y.1)
    {a : ι → E × ℂ → ℂ} (ha : ∀ i, AnalyticAt ℂ (a i) y)
    (hrel : (fun z ↦ ∑ i, a i z * evalAt z (P i)) =ᶠ[𝓝 y] 0) :
    ∃ A : Option ι → ι → (E → ℂ)[X], (∀ t i, A t i ∈ anCoeffs y.1) ∧
      (∀ t i, (A t i).natDegree ≤ 2 * (P i₀).natDegree + ∑ k, (P k).natDegree) ∧
      (∀ t, (fun z ↦ ∑ i, evalAt z (A t i) * evalAt z (P i)) =ᶠ[𝓝 y] 0) ∧
      IsAnalyticCombinationAt (fun t i z ↦ evalAt z (A t i)) y a := by
  classical
  obtain ⟨q, R, hq, hR, hRd, hbrel, hbR⟩ := exists_relation_sub_koszul hmonic hP ha hrel
  have hb : AnalyticAt ℂ (fun z ↦ a i₀ z - ∑ i, q i z * evalAt z (koszul P i₀ i i₀)) y :=
    (ha i₀).sub (Finset.analyticAt_fun_sum _ fun i _ ↦
      (hq i).mul (analyticAt_evalAt (koszul_mem hP i₀ i i₀)))
  obtain ⟨T, σ, hT, hTy, hσ, hσd, hσrel, hσb⟩ := exists_polynomial_relation_mul
    (b := fun k z ↦ a k z - ∑ i, q i z * evalAt z (koszul P i₀ i k)) hmonic hP hb hR hRd hbrel hbR
  have hTne : ∀ᶠ z in 𝓝 y, evalAt z T ≠ 0 := (analyticAt_evalAt hT).continuousAt.eventually_ne hTy
  refine ⟨fun t ↦ t.elim σ fun i ↦ koszul P i₀ i, fun t i ↦ ?_, fun t i ↦ ?_, fun t ↦ ?_,
    isAnalyticCombinationAt_iff.2
      ⟨fun t z ↦ t.elim (evalAt z T)⁻¹ fun i ↦ q i z, fun t ↦ ?_, fun k ↦ ?_⟩⟩
  · cases t with
    | none => exact hσ i
    | some j => exact koszul_mem hP i₀ j i
  · cases t with
    | none => exact hσd i
    | some j => exact (natDegree_koszul_le P i₀ j i).trans (by omega)
  · cases t with
    | none => exact hσrel
    | some j => exact .of_forall fun z ↦ sum_koszul P i₀ j z
  · cases t with
    | none => exact (analyticAt_evalAt hT).inv hTy
    | some j => exact hq j
  · filter_upwards [hσb k, hTne] with z hz hTz
    simp only [Fintype.sum_option, Option.elim, hz, inv_mul_cancel_left₀ hTz]
    ring

omit [FiniteDimensional ℂ E] [Fintype ι] [DecidableEq ι] [NormedSpace ℂ E] in
/-- If a polynomial in the last variable vanishes near `y`, its coefficients vanish near `y.1`. -/
private theorem coeff_eventuallyEq_zero {H : (E → ℂ)[X]} {y : E × ℂ}
    (h : (fun z ↦ evalAt z H) =ᶠ[𝓝 y] 0) (m : ℕ) : H.coeff m =ᶠ[𝓝 y.1] 0 := by
  obtain ⟨y', w⟩ := y
  rw [nhds_prod_eq] at h
  obtain ⟨pa, hpa, pb, hpb, hab⟩ := eventually_prod_iff.1 h
  filter_upwards [hpa] with z' hz'
  have hroot : H.map (Pi.evalRingHom (fun _ : E ↦ ℂ) z') = 0 :=
    eq_zero_of_infinite_isRoot _ ((infinite_of_mem_nhds w hpb).mono fun t ht ↦ hab hz' ht)
  simpa using congrArg (fun q ↦ q.coeff m) hroot

omit [FiniteDimensional ℂ E] [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E]
  [NormedSpace ℂ E] in
/-- A polynomial in the last variable whose coefficients of degree less than a bound `M` for its
degree vanish at `z.1` vanishes at `z`. -/
private theorem evalAt_eq_zero_of_coeff {H : (E → ℂ)[X]} {M : ℕ} (hH : H.natDegree < M)
    {z : E × ℂ} (h : ∀ m < M, H.coeff m z.1 = 0) : evalAt z H = 0 := by
  have : H.map (Pi.evalRingHom (fun _ : E ↦ ℂ) z.1) = 0 := by
    ext m
    rw [coeff_map, coeff_zero]
    by_cases hm : m < M
    · exact h m hm
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      rfl
  rw [evalAt_apply, this, eval_zero]

/-- The polynomials `∑ j ≤ N, α (i, j) X ^ j` with coefficient tuple `α`. -/
private noncomputable def polyOfCoeffs (N : ℕ) (α : ι × Fin (N + 1) → E → ℂ) (i : ι) :
    (E → ℂ)[X] :=
  ∑ j : Fin (N + 1), C (α (i, j)) * X ^ (j : ℕ)

omit [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [Fintype ι]
  [DecidableEq ι] in
private theorem evalAt_polyOfCoeffs (N : ℕ) (α : ι × Fin (N + 1) → E → ℂ) (i : ι) (z : E × ℂ) :
    evalAt z (polyOfCoeffs N α i) = ∑ j : Fin (N + 1), α (i, j) z.1 * z.2 ^ (j : ℕ) := by
  simp [polyOfCoeffs, map_sum]

omit [FiniteDimensional ℂ E] [Fintype ι] [DecidableEq ι] in
private theorem polyOfCoeffs_mem {N : ℕ} {y : E} {α : ι × Fin (N + 1) → E → ℂ}
    (hα : ∀ ij, AnalyticAt ℂ (α ij) y) (i : ι) : polyOfCoeffs N α i ∈ anCoeffs y :=
  sum_mem fun _ _ ↦ mul_mem (C_mem_anCoeffs (hα _)) (pow_mem (X_mem_anCoeffs y) _)

omit [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [Fintype ι]
  [DecidableEq ι] in
private theorem natDegree_polyOfCoeffs_le (N : ℕ) (α : ι × Fin (N + 1) → E → ℂ) (i : ι) :
    (polyOfCoeffs N α i).natDegree ≤ N :=
  natDegree_sum_le_of_forall_le _ _ fun j _ ↦
    (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 j.isLt)

omit [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [Fintype ι]
  [DecidableEq ι] in
/-- A polynomial of degree at most `N` is recovered from its coefficient tuple. -/
private theorem polyOfCoeffs_coeff {N : ℕ} {A : ι → (E → ℂ)[X]} (hA : ∀ i, (A i).natDegree ≤ N)
    (i : ι) : polyOfCoeffs N (fun ij ↦ (A ij.1).coeff ij.2) i = A i := by
  conv_rhs => rw [(A i).as_sum_range' (N + 1) (Nat.lt_succ_of_le (hA i))]
  rw [← Fin.sum_univ_eq_sum_range]
  simp [polyOfCoeffs, C_mul_X_pow_eq_monomial]

omit [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [DecidableEq ι] in
/-- The first `M` coefficients of `∑ i, polyOfCoeffs N α i * P i` depend linearly on `α`. -/
private theorem sum_smul_coeff_X_pow_mul (P : ι → (E → ℂ)[X]) (N M : ℕ)
    (α : ι × Fin (N + 1) → E → ℂ) (z : E) :
    ∑ ij : ι × Fin (N + 1), α ij z • (fun m : Fin M ↦ (X ^ (ij.2 : ℕ) * P ij.1).coeff m z) =
      fun m : Fin M ↦ (∑ i, polyOfCoeffs N α i * P i).coeff m z := by
  ext m
  simp [polyOfCoeffs, Finset.sum_apply, Finset.sum_mul, coeff_C_mul, mul_assoc,
    Fintype.sum_prod_type]

omit [DecidableEq ι] in
/-- **Finitely generated relations of polynomials.** Let `P_k` be polynomials in the last variable
with coefficients analytic at `x`, one of them monic. If finite systems of analytic equations on
`E` have finitely generated relations at `x`, then the `P_k` have finitely generated relations at
every point `(x, w₀)`. The generators are polynomial relations of bounded degree, given by the
generators of the linear system satisfied by their coefficients. -/
private theorem relationsFGAt_evalAt {x : E}
    (hE : ∀ (m q : ℕ) (g : Fin m → E → Fin q → ℂ), (∀ i, AnalyticAt ℂ (g i) x) →
      RelationsFGAt g x)
    {P : ι → (E → ℂ)[X]} (hP : ∀ i, P i ∈ anCoeffs x) {i₀ : ι} (hmonic : (P i₀).Monic)
    (w₀ : ℂ) : RelationsFGAt (fun i z ↦ evalAt z (P i)) (x, w₀) := by
  classical
  set D := ∑ k, (P k).natDegree
  set N := 2 * (P i₀).natDegree + D
  set M := N + D + 1
  have hdeg (α : ι × Fin (N + 1) → E → ℂ) : (∑ i, polyOfCoeffs N α i * P i).natDegree < M :=
    Nat.lt_succ_of_le (natDegree_sum_le_of_forall_le _ _ fun i _ ↦
      natDegree_mul_le.trans (add_le_add (natDegree_polyOfCoeffs_le N α i) (natDegree_le_sum P i)))
  -- the linear system satisfied by the coefficients of a polynomial relation
  let g : ι × Fin (N + 1) → E → Fin M → ℂ := fun ij z m ↦ (X ^ (ij.2 : ℕ) * P ij.1).coeff m z
  have hg (ij : ι × Fin (N + 1)) : AnalyticAt ℂ (g ij) x := analyticAt_pi_iff.2 fun m ↦
    mem_anCoeffs.1 (mul_mem (pow_mem (X_mem_anCoeffs x) _) (hP ij.1)) m
  have hsum (α : ι × Fin (N + 1) → E → ℂ) (z' : E) :
      ∑ ij, α ij z' • g ij z' = fun m : Fin M ↦ (∑ i, polyOfCoeffs N α i * P i).coeff m z' :=
    sum_smul_coeff_X_pow_mul P N M α z'
  obtain ⟨m, ρ, hρ, hρrel, hρgen⟩ := relationsFGAt_iff.1 (by
    let e := Fintype.equivFin (ι × Fin (N + 1))
    simpa using (hE _ _ (fun k ↦ g (e.symm k)) fun k ↦ hg _).comp_equiv e)
  have hfst : Tendsto Prod.fst (𝓝 (x, w₀)) (𝓝 x) := continuous_fst.tendsto _
  refine relationsFGAt_iff.2 ⟨m, fun l i z ↦ evalAt z (polyOfCoeffs N (ρ l) i),
    fun l i ↦ analyticAt_evalAt (polyOfCoeffs_mem (hρ l) i), fun l ↦ ?_, ?_⟩
  · filter_upwards [hfst.eventually (hρrel l)] with z hz
    have h0 : (fun m' : Fin M ↦ (∑ i, polyOfCoeffs N (ρ l) i * P i).coeff m' z.1) = 0 := by
      rw [← hsum]
      exact hz
    have := evalAt_eq_zero_of_coeff (hdeg (ρ l)) fun m' hm' ↦ congrFun h0 ⟨m', hm'⟩
    simpa [map_sum] using this
  · filter_upwards [hfst.eventually hρgen,
      hfst.eventually (eventually_all.2 fun i ↦ eventually_mem_anCoeffs (hP i))]
      with y hyg hyP a ha hrel
    obtain ⟨A, hAmem, hAdeg, hArel, hcomb⟩ :=
      exists_polynomial_relations hmonic hyP ha (by simpa using hrel)
    refine hcomb.trans fun t ↦ ?_
    -- each polynomial relation `A t` is a combination of the generators
    set α : ι × Fin (N + 1) → E → ℂ := fun ij ↦ (A t ij.1).coeff ij.2
    have hpolyα (i : ι) : polyOfCoeffs N α i = A t i := polyOfCoeffs_coeff (hAdeg t) i
    have hαrel : (fun z' ↦ ∑ ij, α ij z' • g ij z') =ᶠ[𝓝 y.1] 0 := by
      have hc (m' : Fin M) := coeff_eventuallyEq_zero (H := ∑ i, A t i * P i)
        (by simpa [map_sum] using hArel t) m'
      filter_upwards [eventually_all.2 hc] with z' hz'
      rw [hsum]
      ext m'
      simpa [hpolyα] using hz' m'
    obtain ⟨β, hβ, hαβ⟩ := isAnalyticCombinationAt_iff.1
      (hyg α (fun ij ↦ mem_anCoeffs.1 (hAmem t ij.1) _) hαrel)
    refine isAnalyticCombinationAt_iff.2 ⟨fun l z ↦ β l z.1, fun l ↦ (hβ l).comp analyticAt_fst,
      fun i ↦ ?_⟩
    filter_upwards [(continuous_fst.tendsto y).eventually (eventually_all.2 hαβ)] with z hz
    rw [← hpolyα i]
    simp only [evalAt_polyOfCoeffs, hz, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm

end Relations

end Polynomials
/-! ### Generic coordinates -/

section Generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Germs of analytic functions have no zero divisors. -/
private theorem eventuallyEq_zero_or_of_mul {f g : E → ℂ} {x : E} (hf : AnalyticAt ℂ f x)
    (hg : AnalyticAt ℂ g x) (hfg : (fun z ↦ f z * g z) =ᶠ[𝓝 x] 0) :
    f =ᶠ[𝓝 x] 0 ∨ g =ᶠ[𝓝 x] 0 := by
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.1
    (hf.eventually_analyticAt.and (hg.eventually_analyticAt.and hfg))
  rcases AnalyticOnNhd.eqOn_zero_or_eqOn_zero_of_mul_eq_zero (fun z hz ↦ (h z hz).1)
    (fun z hz ↦ (h z hz).2.1) (convex_ball x r).isPreconnected Metric.isOpen_ball
    (fun z hz ↦ (h z hz).2.2) with h' | h'
  exacts [.inl (eventuallyEq_of_mem (Metric.ball_mem_nhds x hr) h'),
    .inr (eventuallyEq_of_mem (Metric.ball_mem_nhds x hr) h')]

/-- A finite product of nonzero germs of analytic functions is nonzero. -/
private theorem not_eventuallyEq_zero_prod {ι : Type*} {s : Finset ι} {f : ι → E → ℂ} {x : E}
    (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) x) (h : ∀ i ∈ s, ¬f i =ᶠ[𝓝 x] 0) :
    ¬(fun z ↦ ∏ i ∈ s, f i z) =ᶠ[𝓝 x] 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact fun h0 ↦ one_ne_zero h0.self_of_nhds
  | insert i s hi ih =>
    intro h0
    simp only [Finset.prod_insert hi] at h0
    have hs (j : ι) (hj : j ∈ s) : j ∈ insert i s := Finset.mem_insert_of_mem hj
    rcases eventuallyEq_zero_or_of_mul (hf i (s.mem_insert_self i))
      (Finset.analyticAt_fun_prod _ fun j hj ↦ hf j (hs j hj)) h0 with h1 | h1
    exacts [h i (s.mem_insert_self i) h1,
      ih (fun j hj ↦ hf j (hs j hj)) (fun j hj ↦ h j (hs j hj)) h1]

/-- **Generic directions.** If finitely many functions analytic at `x` have nonzero germs at `x`,
then for some direction `v` with nonzero last coordinate their restrictions to the line through
`x` in direction `v` have nonzero germs at `0`. -/
private theorem exists_direction {ι : Type*} {s : Finset ι} {f : ι → E × ℂ → ℂ} {x : E × ℂ}
    (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) x) (h : ∀ i ∈ s, ¬f i =ᶠ[𝓝 x] 0) :
    ∃ v : E × ℂ, v.2 ≠ 0 ∧ ∀ i ∈ s, ¬(fun t : ℂ ↦ f i (x + t • v)) =ᶠ[𝓝 0] 0 := by
  have hl : AnalyticAt ℂ (fun z : E × ℂ ↦ z.2 - x.2) x := analyticAt_snd.sub analyticAt_const
  have hp : AnalyticAt ℂ (fun z ↦ ∏ i ∈ s, f i z) x := Finset.analyticAt_fun_prod _ hf
  have hG : ¬(fun z ↦ (z.2 - x.2) * ∏ i ∈ s, f i z) =ᶠ[𝓝 x] 0 := by
    refine fun h0 ↦ (eventuallyEq_zero_or_of_mul hl hp h0).elim (fun h1 ↦ ?_)
      (not_eventuallyEq_zero_prod hf h)
    -- the last coordinate is not constant near `x`
    have hline : Tendsto (fun t : ℂ ↦ x + t • ((0 : E), (1 : ℂ))) (𝓝[≠] 0) (𝓝 x) :=
      ((continuous_const.add (continuous_id.smul continuous_const)).tendsto' 0 x
        (by simp)).mono_left nhdsWithin_le_nhds
    obtain ⟨t, ht, ht0⟩ := ((hline.eventually h1).and self_mem_nhdsWithin).exists
    exact ht0 (by simpa using ht)
  obtain ⟨v, hv⟩ := not_forall.1
    (mt (hl.mul hp).eventuallyEq_zero_iff_forall_eventuallyEq_zero_comp_add_smul.2 hG)
  refine ⟨v, fun hv2 ↦ hv (.of_forall fun t ↦ by simp [hv2]), fun i hi hi0 ↦ hv ?_⟩
  filter_upwards [hi0] with t ht
  exact mul_eq_zero_of_right _ (Finset.prod_eq_zero hi ht)

/-- **A shear.** For `v` with nonzero last coordinate, the linear change of coordinates
`(z, t) ↦ (z, 0) + t • v` maps the vertical lines onto the lines in direction `v`. -/
private theorem exists_shear {v : E × ℂ} (hv : v.2 ≠ 0) :
    ∃ L : (E × ℂ) ≃L[ℂ] E × ℂ, ∀ z, L z = (z.1, 0) + z.2 • v :=
  ⟨.ofContinuousLinearMap
    (.inl ℂ E ℂ ∘L .fst ℂ E ℂ + (ContinuousLinearMap.snd ℂ E ℂ).smulRight v)
    (.inl ℂ E ℂ ∘L .fst ℂ E ℂ + (ContinuousLinearMap.snd ℂ E ℂ).smulRight (v.2⁻¹ • (-v.1, 1)))
    (by ext z <;> simp [hv]) (by ext z <;> simp [hv, smul_smul]), fun z ↦ by simp⟩

end Generic

/-! ### The induction on the dimension -/

section Induction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

/-- **Weierstrass preparation of a function with a nonzero vertical slice.** If the vertical slice
through `p` of a function `g` analytic at `p` has a nonzero germ at `p.2`, then near `p` the
function `g` is a unit times a monic polynomial in the last variable with coefficients analytic at
`p.1`. -/
private theorem exists_monic_of_slice {g : E × ℂ → ℂ} {p : E × ℂ} (hg : AnalyticAt ℂ g p)
    (hslice : ¬(fun t ↦ g (p.1, t)) =ᶠ[𝓝 p.2] 0) :
    ∃ (P : (E → ℂ)[X]) (u : E × ℂ → ℂ), P ∈ anCoeffs p.1 ∧ P.Monic ∧ AnalyticAt ℂ u p ∧
      u p ≠ 0 ∧ g =ᶠ[𝓝 p] fun z ↦ u z • evalAt z P := by
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.1 (mt analyticOrderAt_eq_top.1 hslice)
  obtain ⟨c, u, hc, -, hu, hu0, hprep⟩ := hg.exists_weierstrassPreparation hd.symm
  refine ⟨taylor (fun _ ↦ -p.2) (Polynomial.monicOfCoeff c), u,
    taylor_mem_anCoeffs (monicOfCoeff_mem_anCoeffs hc) _, monic_taylor_monicOfCoeff c _, hu, hu0,
    ?_⟩
  filter_upwards [hprep] with z hz
  rw [hz, evalAt_taylor_monicOfCoeff, smul_eq_mul, mul_comm]

/-- **The inductive step of Oka's theorem.** If finite systems of analytic equations on `E` have
finitely generated relations at every point, then so do finitely many analytic functions on
`E × ℂ`. After a shear, the functions with nonzero germs are units times monic polynomials in the
last variable, whose relations are handled by `relationsFGAt_evalAt`. -/
private theorem relationsFGAt_prod
    (hE : ∀ (x : E) (m q : ℕ) (g : Fin m → E → Fin q → ℂ), (∀ i, AnalyticAt ℂ (g i) x) →
      RelationsFGAt g x)
    {m : ℕ} {f : Fin m → E × ℂ → ℂ} {x : E × ℂ} (hf : ∀ i, AnalyticAt ℂ (f i) x) :
    RelationsFGAt f x := by
  classical
  by_cases h0 : ∀ i, f i =ᶠ[𝓝 x] 0
  · exact (relationsFGAt_zero ℂ (Fin m) x).congr fun i ↦ (h0 i).symm
  obtain ⟨i₀, hi₀⟩ := not_forall.1 h0
  set s := Finset.univ.filter fun i ↦ ¬f i =ᶠ[𝓝 x] 0
  obtain ⟨v, hv, hvs⟩ := exists_direction (s := s) (fun i _ ↦ hf i)
    fun i hi ↦ (Finset.mem_filter.1 hi).2
  obtain ⟨L, hL⟩ := exists_shear hv
  set p := L.symm x
  have hLp (t : ℂ) : L (p.1, t) = x + (t - p.2) • v := by
    conv_rhs => rw [← L.apply_symm_apply x, hL]
    rw [hL, sub_smul]
    abel
  have hLt : Tendsto L (𝓝 p) (𝓝 x) := by simpa [p] using L.continuous.tendsto p
  -- each `f i ∘ L` is a unit times a polynomial, monic when the germ of `f i` is not zero
  have hfac (i : Fin m) : ∃ (P : (E → ℂ)[X]) (u : E × ℂ → ℂ), P ∈ anCoeffs p.1 ∧
      (i ∈ s → P.Monic) ∧ AnalyticAt ℂ u p ∧ u p ≠ 0 ∧
      f i ∘ L =ᶠ[𝓝 p] fun z ↦ u z • evalAt z P := by
    by_cases hi : i ∈ s
    · have hg : AnalyticAt ℂ (f i ∘ L) p :=
        (hf i).comp_of_eq ((L : (E × ℂ) →L[ℂ] E × ℂ).analyticAt p) (by simp [p])
      have hslice : ¬(fun t ↦ (f i ∘ L) (p.1, t)) =ᶠ[𝓝 p.2] 0 := fun h ↦ hvs i hi <| by
        have htr : Tendsto (fun t : ℂ ↦ t + p.2) (𝓝 0) (𝓝 p.2) := by
          simpa using (tendsto_id (x := 𝓝 (0 : ℂ))).add_const p.2
        filter_upwards [htr.eventually h] with t ht
        simpa [hLp] using ht
      obtain ⟨P, u, hP, hPm, hu, hu0, hgP⟩ := exists_monic_of_slice hg hslice
      exact ⟨P, u, hP, fun _ ↦ hPm, hu, hu0, hgP⟩
    · refine ⟨0, 1, zero_mem _, fun h ↦ (hi h).elim, analyticAt_const, one_ne_zero, ?_⟩
      filter_upwards [hLt.eventually (not_not.1 (hi ∘ fun h ↦ Finset.mem_filter.2
        ⟨Finset.mem_univ _, h⟩))] with z hz
      simpa using hz
  choose P u hP hPm hu hu0 hfP using hfac
  have hi₀s : i₀ ∈ s := Finset.mem_filter.2 ⟨Finset.mem_univ _, hi₀⟩
  have h := ((relationsFGAt_evalAt (hE p.1) hP (hPm i₀ hi₀s) p.2).smul hu hu0).congr
    fun i ↦ (hfP i).symm
  simpa [p, Function.comp_def] using h.comp_continuousLinearEquiv L.symm

end Induction

section Main

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F] {ι : Type*} [Fintype ι]

/-- Transport of finitely generated relations along a linear change of coordinates. -/
private theorem RelationsFGAt.of_comp_symm {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {f : ι → E → F} {x : E} (L : E ≃L[ℂ] G) (h : RelationsFGAt (fun i ↦ f i ∘ L.symm) (L x)) :
    RelationsFGAt f x := by
  simpa [Function.comp_def] using h.comp_continuousLinearEquiv L

/-- Oka's theorem on `Fin n → ℂ`, by induction on `n`. -/
private theorem relationsFGAt_fin (n : ℕ) :
    ∀ (x : Fin n → ℂ) (m : ℕ) (g : Fin m → (Fin n → ℂ) → ℂ), (∀ i, AnalyticAt ℂ (g i) x) →
      RelationsFGAt g x := by
  induction n with
  | zero => exact fun x _ g _ ↦ relationsFGAt_of_subsingleton g x
  | succ n ih =>
    intro x m g hg
    let L : (Fin (n + 1) → ℂ) ≃L[ℂ] (Fin n → ℂ) × ℂ := .ofFinrankEq (by simp)
    refine .of_comp_symm L (relationsFGAt_prod
      (fun y m q ↦ relationsFGAt_pi_of_forall_fin (ih y) q m)
      fun i ↦ (hg i).comp_of_eq (by exact L.symm.toContinuousLinearMap.analyticAt _)
        (by simp))

/-- **Oka's coherence theorem**, for tuples. The relation germs of finitely many functions on a
finite-dimensional complex normed space, analytic at `x` and with values in a finite-dimensional
space, are finitely generated near `x`: there are finitely many relations analytic at `x` whose
germs generate the module of relation germs at every point near `x`. -/
theorem relationsFGAt_of_analyticAt [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
    {f : ι → E → F} {x : E} (hf : ∀ i, AnalyticAt ℂ (f i) x) : RelationsFGAt f x := by
  let L : E ≃L[ℂ] (Fin (Module.finrank ℂ E) → ℂ) := .ofFinrankEq (by simp)
  refine relationsFGAt_of_forall_fin (fun m g hg ↦ .of_comp_symm L (relationsFGAt_fin _ _ m _
    fun i ↦ (hg i).comp_of_eq (by exact L.symm.toContinuousLinearMap.analyticAt _)
      (by simp))) hf

/-- **Oka's coherence theorem.** Let `f_i`, `i ∈ ι`, be finitely many functions on a
finite-dimensional complex normed space, analytic at `x`. Then there are a neighbourhood `V` of
`x` and finitely many relations `∑ i, r_(j,i) f_i = 0` on `V`, with `r_(j,i)` analytic on `V`,
whose germs generate the relation germs of the `f_i` at every point of `V`: every tuple `a` of
functions analytic at `y ∈ V` with `∑ i, a_i f_i = 0` near `y` is, near `y`, a combination of the
tuples `r_j` with coefficients analytic at `y`. In other words the sheaf of relations of the `f_i`
is of finite type, so that the sheaf of holomorphic functions is coherent. -/
theorem oka_coherence [FiniteDimensional ℂ E] {f : ι → E → ℂ} {x : E}
    (hf : ∀ i, AnalyticAt ℂ (f i) x) :
    ∃ V ∈ 𝓝 x, ∃ (m : ℕ) (r : Fin m → ι → E → ℂ), (∀ j i, AnalyticOnNhd ℂ (r j i) V) ∧
      (∀ j, ∀ y ∈ V, ∑ i, r j i y * f i y = 0) ∧
      ∀ y ∈ V, ∀ a : ι → E → ℂ, (∀ i, AnalyticAt ℂ (a i) y) →
        (fun z ↦ ∑ i, a i z * f i z) =ᶠ[𝓝 y] 0 →
        ∃ b : Fin m → E → ℂ, (∀ j, AnalyticAt ℂ (b j) y) ∧
          ∀ i, a i =ᶠ[𝓝 y] fun z ↦ ∑ j, b j z * r j i z := by
  obtain ⟨m, r, hr, hrel, hgen⟩ := relationsFGAt_iff.1 (relationsFGAt_of_analyticAt hf)
  have hV : ∀ᶠ y in 𝓝 x, (∀ j i, AnalyticAt ℂ (r j i) y) ∧
      (∀ j, ∑ i, r j i y * f i y = 0) ∧
      ∀ a : ι → E → ℂ, (∀ i, AnalyticAt ℂ (a i) y) →
        (fun z ↦ ∑ i, a i z * f i z) =ᶠ[𝓝 y] 0 → IsAnalyticCombinationAt r y a :=
    (eventually_all.2 fun j ↦ eventually_all.2 fun i ↦ (hr j i).eventually_analyticAt).and
      ((eventually_all.2 hrel).and hgen)
  exact ⟨_, hV, m, r, fun j i y hy ↦ hy.1 j i, fun j y hy ↦ hy.2.1 j,
    fun y hy a ha hrel ↦ isAnalyticCombinationAt_iff.1 (hy.2.2 a ha hrel)⟩

end Main

end TauCeti
