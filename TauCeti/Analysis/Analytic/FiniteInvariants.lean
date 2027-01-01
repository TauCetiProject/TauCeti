/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Operations
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic
import TauCeti.Analysis.Analytic.IntegralCoordinates
import TauCeti.Analysis.Analytic.Inverse
import TauCeti.Analysis.Analytic.Order
import TauCeti.Analysis.Analytic.Polynomial.Basic
import TauCeti.Analysis.Polynomial.Order
import TauCeti.RingTheory.Invariant.Orbit.Polynomial
import TauCeti.RingTheory.Invariant.Orbit.Separation

/-!
# Invariant analytic functions of a finite group are analytic functions of the invariants

Let a finite group `G` act on a commutative `ℂ`-algebra `A` and on a space `E` of `ℂ`-points of
`A`, compatibly with evaluation, and let `f₁, …, fₘ` generate the invariant algebra `A^G`. Write
`F = (f₁, …, fₘ) : E → ℂᵐ`. This file proves that a holomorphic function `u` of finitely many
elements of `A` which, near a point `x₀`, is invariant under the stabilizer of `x₀` is of the form
`u = Γ ∘ F` near `x₀`, with `Γ` holomorphic at `F x₀`. So the ring of invariant germs at `x₀` is a
quotient of a ring of convergent power series.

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
by the implicit root theorem (`AnalyticAt.exists_analyticAt_eventually_eq_zero_iff`). Separating
the orbit by an invariant of `S` reduces an arbitrary `S`-invariant element to this case. This
second step is valid, and stated, over every complete nontrivially normed field; only the first
one, which uses Weierstrass division, is specific to `ℂ`.

## Main results

* `TauCeti.exists_analyticAt_eventually_eq_of_smul_eq`: near `x₀`, an element of `A` fixed by the
  stabilizer of `x₀` is an analytic function of the invariants of the whole group. Here `ℂ` may be
  replaced by any complete nontrivially normed field.
* `TauCeti.exists_analyticAt_eventually_eq_comp_invariants`: over `ℂ`, the same for every
  holomorphic function of elements of `A` which is invariant under the stabilizer of `x₀`.

## References

* H. Cartan, *Quotient d'un espace analytique par un groupe d'automorphismes*, in *Algebraic
  Geometry and Topology*, Princeton University Press (1957), 90–102.
-/

public section

open Filter MulAction MvPolynomial
open scoped Topology Polynomial

namespace TauCeti

variable {G A ι E : Type*} [Group G] [CommRing A] [MulSemiringAction G A] {f : ι → A}
  [MulAction G E] {x₀ : E}

section Stabilizer

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [Algebra 𝕜 A] {ev : E → A →ₐ[𝕜] 𝕜}

/-- Specializing the coefficients of a lift of a polynomial over `A` at the values of `f` at a
point `χ` gives the specialization of that polynomial at `χ`. -/
private theorem map_eval_eq_map {P : (MvPolynomial ι 𝕜)[X]} {Q : A[X]}
    (hP : P.map (aeval (R := 𝕜) f : MvPolynomial ι 𝕜 →+* A) = Q) (χ : A →ₐ[𝕜] 𝕜) :
    P.map (eval fun i ↦ χ (f i)) = Q.map (χ : A →+* 𝕜) := by
  rw [← hP, Polynomial.map_map]
  congr 1
  ext <;> simp

/-- The value of `a` at a translate of `x` is the value at `x` of the inverse translate of `a`. -/
private theorem apply_smul_eq (hev : ∀ (g : G) x a, ev (g • x) (g • a) = ev x a) (g : G) (x : E)
    (a : A) : ev (g • x) a = ev x (g⁻¹ • a) := by
  rw [← hev g x, smul_inv_smul]

variable [CompleteSpace 𝕜] [SMulCommClass G 𝕜 A] [Finite G] [Fintype ι] [TopologicalSpace E]

/-- A stabilizer-invariant element which takes at `x₀` a value different from its values at the
other points of the orbit is a simple root of its orbit polynomial, and hence an analytic
function of the invariants. -/
private theorem exists_analyticAt_eventually_eq_of_forall_ne
    (hf : Algebra.adjoin 𝕜 (Set.range f) = FixedPoints.subalgebra 𝕜 A G)
    (hev : ∀ (g : G) x a, ev (g • x) (g • a) = ev x a)
    (hcont : ∀ a, ContinuousAt (fun x ↦ ev x a) x₀) {p : A}
    (hp : ∀ g ∈ stabilizer G x₀, g • p = p)
    (hne : ∀ g ∉ stabilizer G x₀, ev (g • x₀) p ≠ ev x₀ p) :
    ∃ Γ : (ι → 𝕜) → 𝕜, AnalyticAt 𝕜 Γ (fun i ↦ ev x₀ (f i)) ∧
      ∀ᶠ x in 𝓝 x₀, ev x p = Γ fun i ↦ ev x (f i) := by
  have := Fintype.ofFinite G
  obtain ⟨P, hP⟩ := prodXSubSMul.exists_map_aeval_eq hf p
  -- The value of `p` at `x₀` is a simple root of the specialized orbit polynomial.
  have hord :
      analyticOrderAt (fun w ↦ (P.map (eval fun i ↦ ev x₀ (f i))).eval w) (ev x₀ p) = 1 := by
    simp only [map_eval_eq_map hP]
    rw [Polynomial.analyticOrderAt_eval
      ((prodXSubSMul.monic G A p).map (ev x₀ : A →+* 𝕜)).ne_zero]
    refine Nat.cast_eq_one.2 (prodXSubSMul.rootMultiplicity_map_eq_one fun g hg ↦ ?_)
    -- A translate of `p` with the same value at `x₀` as `p` is `p`, as `g` fixes `x₀`.
    by_contra hgp
    refine hne g⁻¹ (fun h ↦ hgp (hp g (inv_mem_iff.1 h))) ?_
    rw [apply_smul_eq hev, inv_inv]
    exact hg
  obtain ⟨-, hzero, hderiv⟩ := analyticOrderAt_eq_one_iff.1 hord
  obtain ⟨Γ, hΓ, -, -, hiff⟩ := (analyticAt_fst.eval_map_eval analyticAt_snd P
    (x := (fun i ↦ ev x₀ (f i), ev x₀ p))).exists_analyticAt_eventually_eq_zero_iff hzero hderiv
  refine ⟨Γ, hΓ, ?_⟩
  have hF : Tendsto (fun x i ↦ ev x (f i)) (𝓝 x₀) (𝓝 fun i ↦ ev x₀ (f i)) :=
    tendsto_pi_nhds.2 fun i ↦ hcont (f i)
  filter_upwards [(hF.prodMk_nhds (hcont p)).eventually hiff] with x hx
  refine (hx.1 ?_).symm
  simp only [map_eval_eq_map hP]
  exact Polynomial.IsRoot.map (ev x : A →+* 𝕜) (prodXSubSMul.eval G A p)

/-- **Elements fixed by a stabilizer are analytic functions of the invariants.** Let the finite
group `G` act on a commutative algebra `A` over a complete nontrivially normed field and on a space
`E` of points of `A`. Let the finite family `f` generate the invariants of `A`, and let `x₀` be a
point of `E` whose stabilizer fixes `a : A`. Then near `x₀` the function `a` is an analytic function
of the `f i`, although `a` need not be invariant under `G`. -/
theorem exists_analyticAt_eventually_eq_of_smul_eq
    (hf : Algebra.adjoin 𝕜 (Set.range f) = FixedPoints.subalgebra 𝕜 A G)
    (hev : ∀ (g : G) x a, ev (g • x) (g • a) = ev x a) (hinj : Function.Injective ev)
    (hcont : ∀ a, ContinuousAt (fun x ↦ ev x a) x₀) {a : A}
    (ha : ∀ g ∈ stabilizer G x₀, g • a = a) :
    ∃ Γ : (ι → 𝕜) → 𝕜, AnalyticAt 𝕜 Γ (fun i ↦ ev x₀ (f i)) ∧
      ∀ᶠ x in 𝓝 x₀, ev x a = Γ fun i ↦ ev x (f i) := by
  classical
  have := Fintype.ofFinite G
  -- An invariant `q` of the stabilizer which is `1` at `x₀` and `0` on the rest of the orbit.
  have hsep (h : G) : ∃ q ∈ FixedPoints.subalgebra 𝕜 A (stabilizer G x₀), ev x₀ q = 1 ∧
      (h ∉ stabilizer G x₀ → ev (h • x₀) q = 0) := by
    by_cases hh : h ∈ stabilizer G x₀
    · exact ⟨1, one_mem _, map_one _, fun h' ↦ absurd hh h'⟩
    have hne (s : stabilizer G x₀) :
        (ev (h • x₀)).comp (MulSemiringAction.toAlgHom 𝕜 A s) ≠ ev x₀ := fun hs ↦ hh <| by
      have hx : (s : G)⁻¹ • h • x₀ = x₀ := hinj <| AlgHom.ext fun b ↦ by
        rw [apply_smul_eq hev, inv_inv, ← hs, AlgHom.comp_apply, MulSemiringAction.toAlgHom_apply,
          Subgroup.smul_def]
      rw [mem_stabilizer_iff, inv_smul_eq_iff.1 hx]
      exact mem_stabilizer_iff.1 s.property
    obtain ⟨q, hq, h0, h1⟩ := FixedPoints.exists_mem_subalgebra_eq_zero_and_eq_one hne
    exact ⟨q, hq, h1, fun _ ↦ h0⟩
  choose q hq hq1 hq0 using hsep
  let Q := ∏ h, q h
  have hQ : ∀ g ∈ stabilizer G x₀, g • Q = Q := fun g hg ↦ by
    have h : Q ∈ FixedPoints.subalgebra 𝕜 A (stabilizer G x₀) :=
      Subalgebra.prod_mem _ fun h _ ↦ hq h
    simpa only [Subgroup.smul_def] using FixedPoints.mem_subalgebra.1 h ⟨g, hg⟩
  have hQ1 : ev x₀ Q = 1 := by simp [Q, hq1]
  have hQ0 (g : G) (hg : g ∉ stabilizer G x₀) : ev (g • x₀) Q = 0 := by
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ g) (hq0 g hg)
  -- Both `Q` and `Q * (a + c)`, where `a + c` is nonzero at `x₀`, separate `x₀` from its orbit.
  obtain ⟨Γ₁, hΓ₁, h₁⟩ := exists_analyticAt_eventually_eq_of_forall_ne hf hev hcont hQ
    fun g hg ↦ by rw [hQ0 g hg, hQ1]; exact zero_ne_one
  let c : 𝕜 := 1 - ev x₀ a
  obtain ⟨Γ₂, hΓ₂, h₂⟩ := exists_analyticAt_eventually_eq_of_forall_ne hf hev hcont
    (p := Q * (a + algebraMap 𝕜 A c)) (fun g hg ↦ by simp [hQ g hg, ha g hg, smul_algebraMap])
    fun g hg ↦ by simp [hQ0 g hg, hQ1, c]
  have h0 : Γ₁ (fun i ↦ ev x₀ (f i)) ≠ 0 := by
    rw [← h₁.self_of_nhds, hQ1]
    exact one_ne_zero
  refine ⟨fun m ↦ Γ₂ m / Γ₁ m - c, (hΓ₂.fun_div hΓ₁ h0).fun_sub analyticAt_const, ?_⟩
  filter_upwards [h₁, h₂, (hcont Q).eventually_ne (hQ1.trans_ne one_ne_zero)] with x hx₁ hx₂ hx
  rw [← hx₁, ← hx₂, map_mul, mul_div_cancel_left₀ _ hx, map_add, AlgHom.commutes,
    Algebra.algebraMap_self_apply, add_sub_cancel_right]

end Stabilizer

variable [Algebra ℂ A] [SMulCommClass G ℂ A] [Finite G] [Fintype ι] [TopologicalSpace E]
  {ev : E → A →ₐ[ℂ] ℂ}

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
        u (fun j ↦ ev ((s : G) • x) (z j)) =
          ∑ α, c α (fun i ↦ ev ((s : G) • x) (f i)) * ev ((s : G) • x) (m α) := by
  have := Fintype.ofFinite G
  choose P hP using fun j ↦ prodXSubSMul.exists_map_aeval_eq hf (z j)
  -- The evaluations at the translates of `x` by the stabilizer tend to the evaluation at `x₀`.
  have htrans (s : stabilizer G x₀) (a : A) :
      Tendsto (fun x ↦ ev ((s : G) • x) a) (𝓝 x₀) (𝓝 (ev x₀ a)) := by
    have h₀ : ev x₀ ((s : G)⁻¹ • a) = ev x₀ a := by
      rw [← apply_smul_eq hev, mem_stabilizer_iff.1 s.property]
    rw [← h₀]
    simpa only [apply_smul_eq hev] using (hcont ((s : G)⁻¹ • a)).tendsto
  -- Divide `u` by the orbit polynomials of the `z j`, near `x₀` along all these translates.
  obtain ⟨c, hc, hdiv⟩ := AnalyticAt.exists_eventually_eq_sum_mul_prod_pow
    (l := ⨆ s : stabilizer G x₀, map ((s : G) • ·) (𝓝 x₀))
    (F := fun x i ↦ ev x (f i)) (z := fun x j ↦ ev x (z j)) (u := fun q ↦ u q.2)
    (P := fun j q ↦ ((P j).map (eval q.1)).eval q.2)
    (d := fun j ↦ ((prodXSubSMul G A (z j)).map (ev x₀ : A →+* ℂ)).rootMultiplicity (ev x₀ (z j)))
    (hu.comp_of_eq analyticAt_snd rfl)
    (tendsto_iSup.2 fun s ↦ tendsto_map'_iff.2 (tendsto_pi_nhds.2 fun i ↦ htrans s (f i)))
    (tendsto_iSup.2 fun s ↦ tendsto_map'_iff.2 (tendsto_pi_nhds.2 fun j ↦ htrans s (z j)))
    (fun j ↦ analyticAt_fst.eval_map_eval analyticAt_snd (P j))
    (fun j ↦ by
      simp only [map_eval_eq_map (hP j)]
      exact Polynomial.analyticOrderAt_eval
        ((prodXSubSMul.monic G A (z j)).map (ev x₀ : A →+* ℂ)).ne_zero _)
    (fun j ↦ .of_forall fun x ↦ by
      simp only [map_eval_eq_map (hP j)]
      exact Polynomial.IsRoot.map (ev x : A →+* ℂ) (prodXSubSMul.eval G A (z j)))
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
    have hfx (i : ι) : ev (((s⁻¹ : stabilizer G x₀) : G) • x) (f i) = ev x (f i) := by
      have hi : (s : G) • f i = f i :=
        FixedPoints.mem_subalgebra.1 (hf.le (Algebra.subset_adjoin ⟨i, rfl⟩)) s
      rw [apply_smul_eq hev, Subgroup.coe_inv, inv_inv, hi]
    rw [← hxu s, hx s]
    simp only [hfx]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [apply_smul_eq hev, Subgroup.coe_inv, inv_inv]
  rw [eq_inv_mul_iff_mul_eq₀ hcard, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const,
    Finset.sum_congr rfl fun s _ ↦ key s, Finset.sum_comm]
  simp only [← Finset.mul_sum, ← map_sum, hxΓ]

end TauCeti
