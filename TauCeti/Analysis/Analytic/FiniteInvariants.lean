/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Operations
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Algebra.Polynomial.GroupRingAction
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import Mathlib.Topology.Algebra.MvPolynomial
import TauCeti.Analysis.Analytic.IntegralCoordinates
import TauCeti.Analysis.Polynomial.Monic.RootBound
import TauCeti.Analysis.Polynomial.Order
import TauCeti.RingTheory.Invariant.Orbit.Separation

/-!
# Invariant analytic functions of a finite group are analytic functions of the invariants

Let a finite group `G` act on a commutative `ℂ`-algebra `A` and on a space `E` of `ℂ`-points of
`A`, compatibly with evaluation, and let `f₁, …, fₘ` generate the invariant algebra `A^G`. Write
`F = (f₁, …, fₘ) : E → ℂᵐ`. This file proves that a holomorphic function `u` of finitely many
elements of `A` which, near a point `x₀`, is invariant under the stabilizer of `x₀` is of the form
`u = Γ ∘ F` near `x₀`, with `Γ` holomorphic at `F x₀`. So the ring of invariant germs at `x₀` is a
quotient of a ring of convergent power series: it is the analytic algebra which is the local ring
of the quotient `E / G` at the image of `x₀`.

The space `E` carries only a topology for which the elements of `A` are continuous functions. For
`A` the polynomial functions on a complex vector space `V` on which `G` acts linearly, and `E = V`,
see `Representation.exists_analyticAt_eventually_eq_comp_invariants`. Taking for `E` a `G`-stable
subset of `V` covers the holomorphic functions on a singular invariant subspace.

The proof has two steps. Every `a : A` is a root of the orbit polynomial `∏ (X - g • a)`
(Mathlib's `prodXSubSMul`), whose coefficients are invariant and so are polynomials in `F`. Hence
Weierstrass division (`AnalyticAt.exists_eventually_eq_sum_mul_prod_pow`) writes `u` as a
combination of finitely many elements of `A` with coefficients which are holomorphic functions of
`F`, and averaging over the stabilizer `S` of `x₀` makes these elements `S`-invariant. Secondly,
an `S`-invariant `p : A` whose value at `x₀` differs from its values at the other points of the
orbit is a *simple* root of its orbit polynomial at `x₀`, and so is a holomorphic function of `F`
by the implicit function theorem. Separating the orbit by an invariant of `S` reduces an arbitrary
`S`-invariant element to this case.

## Main results

* `TauCeti.exists_analyticAt_eventually_eq_of_smul_eq`: near `x₀`, an element of `A` fixed by the
  stabilizer of `x₀` is a holomorphic function of the invariants of the whole group.
* `TauCeti.exists_analyticAt_eventually_eq_comp_invariants`: the same for every holomorphic
  function of elements of `A` which is invariant under the stabilizer of `x₀`.
* `TauCeti.exists_forall_norm_le_of_norm_invariants_le`: a bound on finitely many invariants at a
  point bounds every element of `A` at that point, which makes `F` a proper map.

## References

* H. Cartan, *Quotient d'un espace analytique par un groupe d'automorphismes*, in *Algebraic
  Geometry and Topology*, Princeton University Press (1957), 90–102.
-/

public section

open Filter MulAction MvPolynomial
open scoped Topology Polynomial

namespace TauCeti

variable {G A : Type*} [Group G] [CommRing A] [Algebra ℂ A] [MulSemiringAction G A]
  [SMulCommClass G ℂ A] {ι : Type*} {f : ι → A}

section OrbitPolynomial

/-- If `f` generates the invariants, the orbit polynomial `∏ (X - g • a)` of every `a` has
coefficients which are polynomials in `f`. -/
private theorem exists_map_aeval_eq_prodXSubSMul [Fintype G]
    (hf : Algebra.adjoin ℂ (Set.range f) = FixedPoints.subalgebra ℂ A G) (a : A) :
    ∃ P : (MvPolynomial ι ℂ)[X], P.map (aeval (R := ℂ) f : MvPolynomial ι ℂ →+* A) =
      prodXSubSMul G A a := by
  refine (Polynomial.mem_lifts _).1 ((Polynomial.lifts_iff_coeff_lifts _).2 fun n ↦ ?_)
  have h := hf.ge (FixedPoints.mem_subalgebra.2 fun g ↦ prodXSubSMul.coeff G A a g n)
  rw [Algebra.adjoin_range_eq_range_aeval] at h
  exact h

omit [SMulCommClass G ℂ A] in
/-- At every point `χ`, the value of `a` is a root of the specialized orbit polynomial of `a`. -/
private theorem isRoot_map_prodXSubSMul [Fintype G] (χ : A →ₐ[ℂ] ℂ) (a : A) :
    ((prodXSubSMul G A a).map (χ : A →+* ℂ)).IsRoot (χ a) := by
  rw [Polynomial.IsRoot, Polynomial.eval_map]
  exact (Polynomial.eval₂_at_apply (χ : A →+* ℂ) a).trans (by rw [prodXSubSMul.eval, map_zero])

/-- Specializing the coefficients of a lift of a polynomial over `A` at the values of `f` at a
point `χ` gives the specialization of that polynomial at `χ`. -/
private theorem map_eval_eq_map {P : (MvPolynomial ι ℂ)[X]} {Q : A[X]}
    (hP : P.map (aeval (R := ℂ) f : MvPolynomial ι ℂ →+* A) = Q) (χ : A →ₐ[ℂ] ℂ) :
    P.map (eval fun i ↦ χ (f i)) = Q.map (χ : A →+* ℂ) := by
  rw [← hP, Polynomial.map_map]
  congr 1
  ext <;> simp

/-- The value of a polynomial with polynomial coefficients is jointly analytic in the parameters
and the variable. -/
private theorem analyticAt_eval_map_eval [Fintype ι] (P : (MvPolynomial ι ℂ)[X])
    (q : (ι → ℂ) × ℂ) : AnalyticAt ℂ (fun q : (ι → ℂ) × ℂ ↦ (P.map (eval q.1)).eval q.2) q := by
  simp only [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  refine Finset.analyticAt_fun_sum _ fun n _ ↦ ?_
  exact ((AnalyticOnNhd.eval_mvPolynomial (P.coeff n) q.1 trivial).comp analyticAt_fst).mul
    (analyticAt_snd.pow n)

/-- **The invariants bound every element.** If the family `f` generates the invariants of the
finite group `G` on `A`, then for every `a : A` there are finitely many of the `f i` such that a
bound `R` for their values at a point `χ` of `A` gives a bound for `χ a` which does not depend on
`χ`. -/
theorem exists_forall_norm_le_of_norm_invariants_le [Finite G]
    (hf : Algebra.adjoin ℂ (Set.range f) = FixedPoints.subalgebra ℂ A G) (a : A) :
    ∃ s : Finset ι, ∀ R : ℝ, ∃ C : ℝ, ∀ χ : A →ₐ[ℂ] ℂ, (∀ i ∈ s, ‖χ (f i)‖ ≤ R) → ‖χ a‖ ≤ C := by
  classical
  have := Fintype.ofFinite G
  obtain ⟨P, hP⟩ := exists_map_aeval_eq_prodXSubSMul hf a
  let N := (prodXSubSMul G A a).natDegree
  -- Only the variables of the coefficients of the orbit polynomial matter.
  let s := (Finset.range N).biUnion fun n ↦ vars (P.coeff n)
  refine ⟨s, fun R ↦ ?_⟩
  -- These coefficients are bounded on the polydisc of radius `|R|`.
  have hK : IsCompact (Set.univ.pi fun _ : ι ↦ Metric.closedBall (0 : ℂ) |R|) :=
    isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 |R|
  choose B hB using fun n ↦ hK.exists_bound_of_continuousOn
    (f := fun m : ι → ℂ ↦ eval m (P.coeff n)) (continuous_eval _).continuousOn
  refine ⟨∑ n ∈ Finset.range N, |B n| + 1, fun χ hχ ↦ ?_⟩
  have hmonic := (prodXSubSMul.monic G A a).map (χ : A →+* ℂ)
  refine (Polynomial.IsRoot.norm_lt_add_one hmonic (fun n hn ↦ ?_)
    (isRoot_map_prodXSubSMul χ a)).le
  rw [(prodXSubSMul.monic G A a).natDegree_map] at hn
  have heval : eval (fun i ↦ χ (f i)) (P.coeff n) =
      eval (fun i ↦ if i ∈ s then χ (f i) else 0) (P.coeff n) :=
    eval₂Hom_congr' rfl (fun i hi _ ↦ (ite_eq_left (Finset.mem_biUnion.2
      ⟨n, Finset.mem_range.2 hn, hi⟩)).symm) rfl
  rw [← map_eval_eq_map hP χ, Polynomial.coeff_map, heval]
  refine (hB n _ fun i _ ↦ mem_closedBall_zero_iff.2 ?_).trans ((le_abs_self _).trans ?_)
  · split_ifs with hi
    · exact (hχ i hi).trans (le_abs_self R)
    · simp
  · exact Finset.single_le_sum (f := fun n ↦ |B n|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_range.2 hn)

end OrbitPolynomial

variable [Finite G] [Fintype ι] {E : Type*} [TopologicalSpace E] [MulAction G E]
  {ev : E → A →ₐ[ℂ] ℂ} {x₀ : E}

section Stabilizer

/-- A stabilizer-invariant element which takes at `x₀` a value different from its values at the
other points of the orbit is a simple root of its orbit polynomial, and hence a holomorphic
function of the invariants. -/
private theorem exists_analyticAt_eventually_eq_of_forall_ne
    (hf : Algebra.adjoin ℂ (Set.range f) = FixedPoints.subalgebra ℂ A G)
    (hev : ∀ (g : G) x a, ev (g • x) (g • a) = ev x a)
    (hcont : ∀ a, ContinuousAt (fun x ↦ ev x a) x₀) {p : A}
    (hp : ∀ g ∈ stabilizer G x₀, g • p = p)
    (hne : ∀ g ∉ stabilizer G x₀, ev (g • x₀) p ≠ ev x₀ p) :
    ∃ Γ : (ι → ℂ) → ℂ, AnalyticAt ℂ Γ (fun i ↦ ev x₀ (f i)) ∧
      ∀ᶠ x in 𝓝 x₀, ev x p = Γ fun i ↦ ev x (f i) := by
  classical
  have := Fintype.ofFinite G
  obtain ⟨P, hP⟩ := exists_map_aeval_eq_prodXSubSMul hf p
  refine exists_analyticAt_eventually_eq_comp (F := fun x i ↦ ev x (f i))
    (P := fun q ↦ (P.map (eval q.1)).eval q.2) (tendsto_pi_nhds.2 fun i ↦ hcont (f i)) (hcont p)
    (analyticAt_eval_map_eval P _) ?_ (.of_forall fun x ↦ ?_)
  · simp only [map_eval_eq_map hP]
    have hmonic := (prodXSubSMul.monic G A p).map (ev x₀ : A →+* ℂ)
    rw [Polynomial.analyticOrderAt_eval hmonic.ne_zero, ← Polynomial.count_roots, prodXSubSMul,
      Polynomial.map_prod]
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    have hroots := Polynomial.roots_multiset_prod_X_sub_C
      (Finset.univ.val.map fun t ↦ ev x₀ (ofQuotientStabilizer G p t))
    rw [Multiset.map_map] at hroots
    refine (congrArg (fun s ↦ ((Multiset.count (ev x₀ p) s : ℕ) : ℕ∞)) hroots).trans ?_
    rw [Multiset.count_map]
    -- Only the coset of `1` gives a translate of `p` with the same value at `x₀` as `p`.
    refine Nat.cast_eq_one.2 (Finset.card_eq_one (s := Finset.univ.filter _) |>.2
      ⟨QuotientGroup.mk 1, Finset.ext fun t ↦ ?_⟩)
    induction t using QuotientGroup.induction_on with | H g => ?_
    simp only [Finset.mem_filter_univ, Finset.mem_singleton, ofQuotientStabilizer_mk]
    have hg : ev x₀ (g • p) = ev (g⁻¹ • x₀) p := by
      rw [← hev g⁻¹ x₀ (g • p), inv_smul_smul]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hmem : g ∈ stabilizer G x₀ :=
        inv_mem_iff.1 (by_contra fun h' ↦ hne _ h' (hg.symm.trans h.symm))
      exact QuotientGroup.eq.2 (by simpa using hp g hmem)
    · have h' : g • p = p := by simpa using QuotientGroup.eq.1 h
      exact congrArg (ev x₀) h'.symm
  · simpa only [map_eval_eq_map hP] using (isRoot_map_prodXSubSMul (G := G) (ev x) p).eq_zero

/-- **Elements fixed by a stabilizer are holomorphic functions of the invariants.** Let the finite
family `f` generate the invariants of the finite group `G` on `A`, and let `x₀` be a point of `E`
whose stabilizer fixes `a : A`. Then near `x₀` the function `a` is a holomorphic function of the
`f i`, although `a` need not be invariant under `G`. -/
theorem exists_analyticAt_eventually_eq_of_smul_eq
    (hf : Algebra.adjoin ℂ (Set.range f) = FixedPoints.subalgebra ℂ A G)
    (hev : ∀ (g : G) x a, ev (g • x) (g • a) = ev x a) (hinj : Function.Injective ev)
    (hcont : ∀ a, ContinuousAt (fun x ↦ ev x a) x₀) {a : A}
    (ha : ∀ g ∈ stabilizer G x₀, g • a = a) :
    ∃ Γ : (ι → ℂ) → ℂ, AnalyticAt ℂ Γ (fun i ↦ ev x₀ (f i)) ∧
      ∀ᶠ x in 𝓝 x₀, ev x a = Γ fun i ↦ ev x (f i) := by
  classical
  have := Fintype.ofFinite G
  -- An invariant `q` of the stabilizer which is `1` at `x₀` and `0` on the rest of the orbit.
  have hsep (h : G) : ∃ q ∈ FixedPoints.subalgebra ℂ A (stabilizer G x₀), ev x₀ q = 1 ∧
      (h ∉ stabilizer G x₀ → ev (h • x₀) q = 0) := by
    by_cases hh : h ∈ stabilizer G x₀
    · exact ⟨1, one_mem _, map_one _, fun h' ↦ absurd hh h'⟩
    have hne (s : stabilizer G x₀) :
        (ev (h • x₀)).comp (MulSemiringAction.toAlgHom ℂ A s) ≠ ev x₀ := fun hs ↦ hh <| by
      have hx : (s : G)⁻¹ • h • x₀ = x₀ := hinj <| AlgHom.ext fun b ↦ by
        rw [← hs, ← hev (s : G), smul_inv_smul]
        rfl
      rw [mem_stabilizer_iff, inv_smul_eq_iff.1 hx]
      exact s.property
    obtain ⟨q, hq, h0, h1⟩ := FixedPoints.exists_mem_subalgebra_eq_zero_and_eq_one hne
    exact ⟨q, hq, h1, fun _ ↦ h0⟩
  choose q hq hq1 hq0 using hsep
  let Q := ∏ h, q h
  have hQ : ∀ g ∈ stabilizer G x₀, g • Q = Q := fun g hg ↦
    (Subalgebra.prod_mem (FixedPoints.subalgebra ℂ A (stabilizer G x₀)) fun h _ ↦ hq h) ⟨g, hg⟩
  have hQ1 : ev x₀ Q = 1 := by simp [Q, hq1]
  have hQ0 (g : G) (hg : g ∉ stabilizer G x₀) : ev (g • x₀) Q = 0 := by
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ g) (hq0 g hg)
  -- Both `Q` and `Q * (a + c)`, where `a + c` is nonzero at `x₀`, separate `x₀` from its orbit.
  obtain ⟨Γ₁, hΓ₁, h₁⟩ := exists_analyticAt_eventually_eq_of_forall_ne hf hev hcont hQ
    fun g hg ↦ by rw [hQ0 g hg, hQ1]; exact zero_ne_one
  let c : ℂ := 1 - ev x₀ a
  obtain ⟨Γ₂, hΓ₂, h₂⟩ := exists_analyticAt_eventually_eq_of_forall_ne hf hev hcont
    (p := Q * (a + algebraMap ℂ A c)) (fun g hg ↦ by simp [hQ g hg, ha g hg, smul_algebraMap])
    fun g hg ↦ by simp [hQ0 g hg, hQ1, c]
  have h0 : Γ₁ (fun i ↦ ev x₀ (f i)) ≠ 0 := by
    rw [← h₁.self_of_nhds, hQ1]
    exact one_ne_zero
  refine ⟨fun m ↦ Γ₂ m / Γ₁ m - c, (hΓ₂.fun_div hΓ₁ h0).fun_sub analyticAt_const, ?_⟩
  filter_upwards [h₁, h₂, (hcont Q).eventually_ne (hQ1.trans_ne one_ne_zero)] with x hx₁ hx₂ hx
  rw [← hx₁, ← hx₂, map_mul, mul_div_cancel_left₀ _ hx, map_add, AlgHom.commutes,
    Algebra.algebraMap_self_apply, add_sub_cancel_right]

end Stabilizer

/-- **Module generation.** A holomorphic function `u` of the elements `z j` of `A` is near `x₀` a
combination of finitely many elements `m α` of `A`, with coefficients which are holomorphic
functions of the invariants `f i`. The same expansion is valid near `x₀` at all translates by the
stabilizer of `x₀`. -/
private theorem exists_eventually_eq_sum_mul
    (hf : Algebra.adjoin ℂ (Set.range f) = FixedPoints.subalgebra ℂ A G)
    (hev : ∀ (g : G) x a, ev (g • x) (g • a) = ev x a)
    (hcont : ∀ a, ContinuousAt (fun x ↦ ev x a) x₀) {n : ℕ} {z : Fin n → A}
    {u : (Fin n → ℂ) → ℂ} (hu : AnalyticAt ℂ u fun j ↦ ev x₀ (z j)) :
    ∃ (κ : Type) (_ : Fintype κ) (m : κ → A) (c : κ → (ι → ℂ) → ℂ),
      (∀ α, AnalyticAt ℂ (c α) fun i ↦ ev x₀ (f i)) ∧
      ∀ s : stabilizer G x₀, ∀ᶠ x in 𝓝 x₀,
        u (fun j ↦ ev (s • x) (z j)) = ∑ α, c α (fun i ↦ ev (s • x) (f i)) * ev (s • x) (m α) := by
  have := Fintype.ofFinite G
  choose P hP using fun j ↦ exists_map_aeval_eq_prodXSubSMul hf (z j)
  -- The evaluations at the translates of `x` by the stabilizer tend to the evaluation at `x₀`.
  have htrans (s : stabilizer G x₀) (a : A) :
      Tendsto (fun x ↦ ev (s • x) a) (𝓝 x₀) (𝓝 (ev x₀ a)) := by
    have h (x : E) : ev (s • x) a = ev x ((s : G)⁻¹ • a) :=
      (hev (s : G)⁻¹ ((s : G) • x) a).symm.trans (by rw [inv_smul_smul])
    have h₀ : ev x₀ ((s : G)⁻¹ • a) = ev x₀ a :=
      (h x₀).symm.trans (congrArg (ev · a) s.property)
    rw [← h₀]
    simpa only [h] using (hcont ((s : G)⁻¹ • a)).tendsto
  -- Divide `u` by the orbit polynomials of the `z j`, near `x₀` along all these translates.
  obtain ⟨c, hc, hdiv⟩ := AnalyticAt.exists_eventually_eq_sum_mul_prod_pow
    (l := ⨆ s : stabilizer G x₀, map (s • ·) (𝓝 x₀))
    (F := fun x i ↦ ev x (f i)) (z := fun x j ↦ ev x (z j)) (u := fun q ↦ u q.2)
    (P := fun j q ↦ ((P j).map (eval q.1)).eval q.2)
    (d := fun j ↦ ((prodXSubSMul G A (z j)).map (ev x₀ : A →+* ℂ)).rootMultiplicity (ev x₀ (z j)))
    (hu.comp_of_eq analyticAt_snd rfl)
    (tendsto_iSup.2 fun s ↦ tendsto_map'_iff.2 (tendsto_pi_nhds.2 fun i ↦ htrans s (f i)))
    (tendsto_iSup.2 fun s ↦ tendsto_map'_iff.2 (tendsto_pi_nhds.2 fun j ↦ htrans s (z j)))
    (fun j ↦ analyticAt_eval_map_eval (P j) _)
    (fun j ↦ by
      simp only [map_eval_eq_map (hP j)]
      exact Polynomial.analyticOrderAt_eval
        ((prodXSubSMul.monic G A (z j)).map (ev x₀ : A →+* ℂ)).ne_zero _)
    (fun j ↦ .of_forall fun x ↦ by
      simpa only [map_eval_eq_map (hP j)] using
        (isRoot_map_prodXSubSMul (G := G) (ev x) (z j)).eq_zero)
  simp only [eventually_iSup, eventually_map] at hdiv
  exact ⟨_, inferInstance, fun α ↦ ∏ j, (z j - algebraMap ℂ A (ev x₀ (z j))) ^ (α j : ℕ), c, hc,
    by simpa using hdiv⟩

/-- **Invariant analytic functions are analytic functions of the invariants.** Let a finite group
`G` act on a commutative `ℂ`-algebra `A` and on a space `E` of points of `A`, and let the finite
family `f` generate the invariants of `A`. Let `u` be a holomorphic function of finitely many
elements `z j` of `A` which near `x₀ : E` is invariant under the stabilizer of `x₀`. Then near `x₀`
it is a holomorphic function of the `f i`. -/
theorem exists_analyticAt_eventually_eq_comp_invariants
    (hf : Algebra.adjoin ℂ (Set.range f) = FixedPoints.subalgebra ℂ A G)
    (hev : ∀ (g : G) x a, ev (g • x) (g • a) = ev x a) (hinj : Function.Injective ev)
    (hcont : ∀ a, ContinuousAt (fun x ↦ ev x a) x₀) {n : ℕ} {z : Fin n → A}
    {u : (Fin n → ℂ) → ℂ} (hu : AnalyticAt ℂ u fun j ↦ ev x₀ (z j))
    (hinv : ∀ g ∈ stabilizer G x₀,
      ∀ᶠ x in 𝓝 x₀, u (fun j ↦ ev (g • x) (z j)) = u fun j ↦ ev x (z j)) :
    ∃ Γ : (ι → ℂ) → ℂ, AnalyticAt ℂ Γ (fun i ↦ ev x₀ (f i)) ∧
      ∀ᶠ x in 𝓝 x₀, u (fun j ↦ ev x (z j)) = Γ fun i ↦ ev x (f i) := by
  classical
  have := Fintype.ofFinite G
  obtain ⟨κ, _, m, c, hc, hdiv⟩ := exists_eventually_eq_sum_mul hf hev hcont hu
  -- The sums of the `m α` over the stabilizer are functions of the invariants.
  choose Γ hΓ hmΓ using fun α ↦ exists_analyticAt_eventually_eq_of_smul_eq (x₀ := x₀)
    (a := ∑ s : stabilizer G x₀, (s : G) • m α) hf hev hinj hcont fun g hg ↦ by
      rw [Finset.smul_sum]
      exact Fintype.sum_equiv (Equiv.mulLeft (⟨g, hg⟩ : stabilizer G x₀)) _ _
        fun s ↦ by simp [mul_smul]
  have hcard : (Fintype.card (stabilizer G x₀) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  refine ⟨fun y ↦ (Fintype.card (stabilizer G x₀) : ℂ)⁻¹ * ∑ α, c α y * Γ α y,
    analyticAt_const.mul (Finset.analyticAt_fun_sum _ fun α _ ↦ (hc α).mul (hΓ α)), ?_⟩
  filter_upwards [eventually_all.2 fun s : stabilizer G x₀ ↦ hdiv s⁻¹,
    eventually_all.2 fun s : stabilizer G x₀ ↦ hinv _ s⁻¹.property,
    eventually_all.2 hmΓ] with x hx hxu hxΓ
  have key (s : stabilizer G x₀) : u (fun j ↦ ev x (z j)) =
      ∑ α, c α (fun i ↦ ev x (f i)) * ev x ((s : G) • m α) := by
    have hfx (i : ι) : ev (s⁻¹ • x) (f i) = ev x (f i) := by
      have hi : (s : G) • f i = f i := hf.le (Algebra.subset_adjoin ⟨i, rfl⟩) s
      rw [← hev (s : G), hi]
      exact congrArg (ev · (f i)) (smul_inv_smul s x)
    rw [← hxu s]
    refine (hx s).trans ?_
    simp only [hfx]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [← hev (s : G) (s⁻¹ • x) (m α)]
    exact congrArg (fun y ↦ _ * ev y _) (smul_inv_smul s x)
  rw [eq_inv_mul_iff_mul_eq₀ hcard, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const,
    Finset.sum_congr rfl fun s _ ↦ key s, Finset.sum_comm]
  simp only [← Finset.mul_sum, ← map_sum, hxΓ]

end TauCeti
